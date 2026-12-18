#!/usr/bin/env python3
"""Print the compiler's checked tree (`goose --ast-json`) as Lean terms of `GS.E`.

The printer decides nothing: each JSON node becomes one constructor, and a node
outside the subset `proof/Supervisor/GooseSem.lean` gives meaning to is refused.
The two judgements it makes are read off the tree's own types: an integer
operation is checked at the width of its type, and a reference used where a value
is wanted is read through (`E.val`), as the checker's implicit dereference does.

    ast2lean.py PREFIX.opt.json MODULE NAMESPACE FILE SPEC_NAME... > Out.lean
"""
import json
import sys

WIDTH = {"i8": 8, "i16": 16, "i32": 32, "i64": 64}
BOPS = {"+": "add", "-": "sub", "*": "mul", "<": "lt", "<=": "le", ">": "gt", ">=": "ge",
        "==": "eq", "!=": "ne"}
ARITH = {"+", "-", "*"}


class Refused(Exception):
    pass


def width(t):
    if t not in WIDTH:
        raise Refused(f"not a signed integer type: {t}")
    return WIDTH[t]


def is_ref(t):
    return isinstance(t, str) and t.endswith("&")


class Printer:
    def __init__(self, doc):
        self.vars = {v["id"]: v for v in doc["vars"]}
        self.specs = {s["id"]: s for s in doc["specs"]}
        self.bodies = []      # (name, term): loop bodies, each its own definition
        self.nbodies = 0
        self.prefix = ""

    def body(self, n):
        """A loop body, printed as a definition of its own so that a proof can name it."""
        name = f"{self.prefix}_b{self.nbodies}"
        self.nbodies += 1
        self.bodies.append((name, self.e(n)))     # after any body nested in it
        return name

    def value(self, n):
        """`n` where a value is wanted."""
        e = self.e(n)
        return f"(.val {e})" if n and n.get("k") == "Ident" and is_ref(n.get("t")) else e

    def list(self, ns, f=None):
        return "[" + ", ".join((f or self.e)(n) for n in ns) + "]"

    def e(self, n):
        if n is None:
            return "(.lit .unit)"
        if n.get("unsupported"):
            raise Refused(f"node kind {n['k']}")
        k, t = n["k"], n.get("t")
        m = getattr(self, "n_" + k, None)
        if m is None:
            raise Refused(f"node kind {k}")
        return m(n, t)

    def n_IntLit(self, n, t):
        if n["uns"]:
            raise Refused("unsigned literal")
        return f"(.lit (.int ({n['v']} : Int)))"

    def n_BoolLit(self, n, t):
        return f"(.lit (.bool {'true' if n['v'] else 'false'}))"

    def n_Ident(self, n, t):
        if n["var"] is None:
            raise Refused(f"function value {n['fn']}")
        return f"(.var {n['var']})"

    def n_Dot(self, n, t):
        if n["variant"] >= 0:
            return f"(.mk {n['variant']} [])"
        if n["member"] == "len":
            return f"(.len {self.e(n['obj'])})"
        if n["member"] is not None or n["field"] < 0:
            raise Refused(f"member {n['name']}")
        return f"(.fld {self.e(n['obj'])} {n['field']})"

    def n_Index(self, n, t):
        chk = "false" if n["nobc"] else "true"
        return f"(.idx {self.e(n['obj'])} {self.e(n['idx'])} {chk})"

    def n_Binary(self, n, t):
        op = n["op"]
        if op == "&&":
            return f"(.and {self.e(n['a'])} {self.e(n['b'])})"
        if op == "||":
            return f"(.or {self.e(n['a'])} {self.e(n['b'])})"
        if op not in BOPS:
            raise Refused(f"operator {op}")
        w = width(t) if op in ARITH else 0
        return f"(.bin .{BOPS[op]} {w} {self.e(n['a'])} {self.e(n['b'])})"

    def n_Unary(self, n, t):
        op = n["op"]
        if op == "!":
            return f"(.not {self.e(n['a'])})"
        if op == "-":
            return f"(.neg {width(t)} {self.e(n['a'])})"
        if op == "&":
            return f"(.addr {self.e(n['a'])})"
        raise Refused(f"unary {op}")

    def n_AsCast(self, n, t):
        if n["unchecked"]:
            raise Refused("as!")
        chk = "false" if n["nobc"] else "true"
        return f"(.cast {width(n['to'])} {chk} {self.e(n['a'])})"

    def n_StructLit(self, n, t):
        if n["defaultall"]:
            raise Refused("defaulted fields")
        fields = sorted(zip(n["fields"], n["inits"]), key=lambda p: p[0])
        if [i for i, _ in fields] != list(range(len(fields))):
            raise Refused("struct literal missing fields")
        tag = max(n["variant"], 0)
        return f"(.mk {tag} {self.list([v for _, v in fields], self.value)})"

    def n_ArrayLit(self, n, t):
        if n["fill"] or n["count"] or n["cap"]:
            raise Refused("array fill or capacity literal")
        return f"(.arrLit {self.list(n['elems'], self.value)})"

    def args(self, n, spec):
        params = self.specs[spec]["params"] if spec in self.specs else []
        out = []
        for i, a in enumerate(n["args"]):
            p = self.vars.get(params[i]) if i < len(params) else None
            out.append(self.e(a) if p and is_ref(p["type"]) else self.value(a))
        return "[" + ", ".join(out) + "]"

    def n_Call(self, n, t):
        b = n["builtin"]
        if b == "assert":
            return f"(.assert {self.e(n['args'][0])})"
        if b is not None or n["fnval"]:
            raise Refused(f"builtin {b}" if b else "function value call")
        if n["dispatch"]:
            sps = n["dispatch"]
            return f"(.disp {n['dispatcharg']} {sps} {self.args(n, sps[0])})".replace(",", ", ")
        if n["spec"] is None:
            raise Refused("unresolved call")
        return f"(.call {n['spec']} {self.args(n, n['spec'])})"

    def n_Block(self, n, t):
        return f"(.blk {self.list(n['stmts'])} {self.e(n['tail'])})"

    def n_IfExpr(self, n, t):
        return f"(.ite {self.e(n['cond'])} {self.e(n['then'])} {self.e(n['else'])})"

    def n_MatchExpr(self, n, t):
        arms = []
        for a in n["arms"]:
            if a["byref"]:
                raise Refused("binding by reference")
            pat = (".wild" if a["wild"] else
                   f"(.tags {a['variants']})" if a["variants"] else
                   "(.ints [" + ", ".join(f"(({lo} : Int), ({hi} : Int))" for lo, hi in a["ranges"]) + "])")
            b = f"(some {a['binder']})" if a["binder"] is not None else "none"
            arms.append(f"({pat}, {b}, {self.e(a['body'])})")
        return f"(.mtch {self.value(n['scrut'])} [{', '.join(arms)}])"

    def n_ForLoop(self, n, t):
        if n["byref"] or n["ivar"] is not None:
            raise Refused("for by reference or with an index")
        it = n["iter"]
        if it["k"] == "RangeExpr" or it.get("t") in WIDTH:
            if it["k"] == "RangeExpr":
                raise Refused("for over a range with a lower bound")
            return f"(.forN {n['var']} {self.e(it)} {self.body(n['body'])})"
        return f"(.forA {n['var']} {self.e(it)} {self.body(n['body'])})"

    def n_Return(self, n, t):
        if n["from"]:
            raise Refused("return from")
        return f"(.ret {n['target']} {self.list(n['vals'], self.value)})"

    def n_Break(self, n, t):
        if n["val"] is not None:
            raise Refused("break with a value")
        return ".brk"

    def n_Continue(self, n, t):
        return ".cont"

    def n_VarDecl(self, n, t):
        if len(n["inits"]) != 1:
            raise Refused("declaration without exactly one initializer")
        init = n["inits"][0]
        keep = len(n["defs"]) == 1 and is_ref(self.vars[n["defs"][0]]["type"])
        return f"(.decl {n['defs']} {self.e(init) if keep else self.value(init)})"

    def n_Assign(self, n, t):
        if n["op"] != "=":
            raise Refused(f"assignment {n['op']}")
        return f"(.asg {self.e(n['lval'])} {self.value(n['rhs'])})"

    def n_IncDec(self, n, t):
        d = {"++": 1, "--": -1}[n["op"]]
        return f"(.inc {width(n['lval']['t'])} ({d} : Int) {self.e(n['lval'])})"

    def n_InlineBlock(self, n, t):
        return f"(.inl {n['spec']} {self.e(n['body'])})"


def main(path, module, ns, file, *names):
    doc = json.load(open(path))
    pr = Printer(doc)
    specs = [s for s in doc["specs"] if s["file"] == file and s["name"] in names]
    missing = set(names) - {s["name"] for s in specs}
    if missing:
        raise Refused(f"no specialization of {sorted(missing)}")
    out = [f"import Supervisor.GooseSem", "",
           f"/-! Generated by tools/ast2lean.py from `goose --ast-json` ({doc['stage']}) of `{file}`;",
           "do not edit. Each definition is one specialization: its parameters and body. -/", "",
           f"namespace {ns}", "open GS", ""]
    for s in specs:
        pr.prefix, pr.bodies, pr.nbodies = f"sp{s['id']}", [], 0
        body = pr.e(s["body"])
        for name, term in pr.bodies:
            out += [f"/-- A loop body of specialization {s['id']}. -/", f"def {name} : E :=", f"  {term}", ""]
        out += [f"/-- `{s['name']}`, specialization {s['id']}. -/",
                f"def sp{s['id']} : List Nat × E :=", f"  ({s['params']}, {body})", ""]
    out += ["/-- The program: every specialization above, by id. -/", "def prog : Prog",
            *[f"  | {s['id']} => some sp{s['id']}" for s in specs], "  | _ => none", "",
            f"end {ns}", ""]
    sys.stdout.write("\n".join(out))


if __name__ == "__main__":
    try:
        main(*sys.argv[1:])
    except Refused as r:
        sys.exit(f"ast2lean: refused: {r}")
