#!/usr/bin/env python3
"""Print the compiler's checked tree (`goose --ast-json`) as Lean terms of `GS.E`.

The printer decides nothing: each JSON node becomes one constructor, and a node
outside the subset `proof/Supervisor/GooseSem.lean` gives meaning to is refused.
The two judgements it makes are read off the tree's own types: an integer
operation is checked at the width of its type, and a reference used where a value
is wanted is read through (`E.val`), as the checker's implicit dereference does.

    ast2lean.py PREFIX.opt.json MODULE NAMESPACE FILE SPEC_NAME... > Out.lean

`--inline=HOST:FN` also prints FN where the optimizer left it only as a block inlined
into HOST: the block as it stands, its parameters the variables it reads from HOST.
`--segment=HOST:FN:LAST` prints HOST's own statements from the one whose value is FN's
inlined block through LAST's, under HOST's id, with parameters as above. What they
declare is their result, read off the store.
"""
import json
from pathlib import Path
import sys

WIDTH = {"i8": 8, "i16": 16, "i32": 32, "i64": 64}
BOPS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem", "<": "lt", "<=": "le", ">": "gt", ">=": "ge",
        "==": "eq", "!=": "ne"}
ARITH = {"+", "-", "*", "/", "%"}
# The operating system's functions (`stdlib/os.goose`, declared without a body), by name.
EXTERNS = {"arg_count": "argc", "arg": "arg", "write_file": "write"}
# Builtins on evaluated values: how each is printed.
VALUED = {"print": "print", "exit": "exit", "abort": "abort", "str": "str"}
QUEUES = []          # message types, in queue order (--queues=A,B)


class Refused(Exception):
    pass


def width(t):
    if t not in WIDTH:
        raise Refused(f"not a signed integer type: {t}")
    return WIDTH[t]


def fkey(f):
    """A file as the options name it: the program's own by its path, the standard library's
    as `stdlib/<name>`, wherever the compiler is installed."""
    return f if f.startswith("src/") else "stdlib/" + Path(f).name


def is_ref(t):
    return isinstance(t, str) and t.endswith("&")


class Printer:
    def __init__(self, doc):
        self.vars = {v["id"]: v for v in doc["vars"]}
        self.specs = {s["id"]: s for s in doc["specs"]}
        self.externs = {s["id"]: s["name"] for s in doc["specs"]
                        if s.get("body", 0) is None and fkey(s["file"]) == "stdlib/os.goose"}
        self.bodies = []      # (name, term): loop bodies, each its own definition
        self.nbodies = 0
        self.prefix = ""
        self.ren = None       # original id -> printed id; None: collect the ids used
        self.seen = []        # (file of the specialization printing it, id)
        self.file = None
        self.printed = {}     # a block printed as a definition of its own: node -> its name
        self.named = {}       # a loop body printed as a definition: id -> (node, its name)
        self.whiles = {}      # a `while` as `loop { if c { b } else { break } }`: id -> (node, that)

    def v(self, i):
        """A variable id as printed: renumbered densely from --varbase, in order of id."""
        if self.ren is None:
            self.seen.append((self.file, i))
            return i
        return self.ren[i]

    def vs(self, ids):
        return "[" + ", ".join(str(self.v(i)) for i in ids) + "]"

    def body(self, n):
        """A loop body, printed as a definition of its own so that a proof can name it; a body
        already printed (a part of one specialization that another contains) by its name."""
        if id(n) in self.named:
            return self.named[id(n)][1]
        name = f"{self.prefix}_b{self.nbodies}"
        self.named[id(n)] = (n, name)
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
        return f"(.var {self.v(n['var'])})"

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
        if n["fill"] or n["count"]:
            raise Refused("array fill literal")
        return f"(.arrLit {self.list(n['elems'], self.value)})"

    def args(self, n, spec):
        params = self.specs[spec]["params"] if spec in self.specs else []
        out = []
        for i, a in enumerate(n["args"]):
            p = self.vars.get(params[i]) if i < len(params) else None
            out.append(self.e(a) if p and is_ref(p["type"]) else self.value(a))
        return "[" + ", ".join(out) + "]"

    def n_Call(self, n, t):
        b, a = n["builtin"], n["args"]
        if b == "assert":
            return f"(.assert {self.e(a[0])})"
        if b == "push" and n["cap"] < 0 and a[0]["t"].rstrip("&").endswith("[>..]"):
            return f"(.pushU {self.e(a[0])} {self.value(a[1])})"
        if b == "push":
            return f"(.push {self.cap(n)} {self.e(a[0])} {self.value(a[1])})"
        if b == "clear":
            self.cap(n)
            return f"(.clear {self.e(a[0])})"
        if b == "qput":
            return f"(.eff (.qput {self.queue(a[0]['t'])}) [{self.value(a[0])}])"
        if b == "qget":
            return f"(.eff (.qget {self.queue(t)}) [])"
        if b in ("thread_spawn", "thread_spawn_contained"):
            if a[0].get("k") != "Ident" or a[0]["var"] is not None or n["spec"] is None:
                raise Refused("spawn of a function value")
            f = "spawn" if b == "thread_spawn" else "spawnC"
            return f"(.eff (.{f} {n['spec']}) {self.list(a[1:], self.value)})"
        if b == "thread_wait":
            if len(a) != 1:
                raise Refused("thread_wait with a message")
            return f"(.eff .wait [{self.e(a[0])}])"
        if b in VALUED:
            return f"(.eff .{VALUED[b]} {self.list(a, self.value)})"
        if b == "to_bytes":
            if len(a) != 2 or any(e not in WIDTH for e in n["elems"]):
                raise Refused("to_bytes other than appended, of integers or records of them")
            lay = [WIDTH[e] // 8 for e in n["elems"]]
            return f"(.eff (.toBytes {lay}) [{self.value(a[0])}, (.addr {self.e(a[1])})])"
        if b is None and n["spec"] is not None and self.externs.get(n["spec"]) in EXTERNS:
            return f"(.eff .{EXTERNS[self.externs[n['spec']]]} {self.args(n, n['spec'])})"
        if b is not None or n["fnval"]:
            raise Refused(f"builtin {b}" if b else "function value call")
        if n["dispatch"]:
            sps = n["dispatch"]
            return f"(.disp {n['dispatcharg']} {sps} {self.args(n, sps[0])})".replace(",", ", ")
        if n["spec"] is None:
            raise Refused("unresolved call")
        return f"(.call {n['spec']} {self.args(n, n['spec'])})"

    def cap(self, n):
        if n["cap"] < 0:
            raise Refused(f"{n['builtin']} on an array of unknown capacity")
        return n["cap"]

    def queue(self, t):
        if t not in QUEUES:
            raise Refused(f"queue of type {t}")
        return QUEUES.index(t)

    def n_While(self, n, t):
        if n["hoists"] or n["countdown"]:
            raise Refused("while with hoisted reads or counting down")
        if id(n) not in self.whiles:
            self.whiles[id(n)] = (n, {"k": "IfExpr", "t": None, "cond": n["cond"], "then": n["body"],
                                      "else": {"k": "Break", "t": None, "val": None}})
        return f"(.loopE {self.body(self.whiles[id(n)][1])})"

    def n_StrLit(self, n, t):
        return "(.lit (.arr [" + ", ".join(f"(.int {b})" for b in n["v"].encode()) + "]))"

    def n_LoopExpr(self, n, t):
        if n["hoists"]:
            raise Refused("loop with hoisted reads")
        return f"(.loopE {self.body(n['body'])})"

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
            b = f"(some {self.v(a['binder'])})" if a["binder"] is not None else "none"
            arms.append(f"({pat}, {b}, {self.e(a['body'])})")
        return f"(.mtch {self.value(n['scrut'])} [{', '.join(arms)}])"

    def n_ForLoop(self, n, t):
        if n["byref"] or n["ivar"] is not None:
            raise Refused("for by reference or with an index")
        it = n["iter"]
        if it["k"] == "RangeExpr" or it.get("t") in WIDTH:
            if it["k"] == "RangeExpr":
                raise Refused("for over a range with a lower bound")
            return f"(.forN {self.v(n['var'])} {self.e(it)} {self.body(n['body'])})"
        return f"(.forA {self.v(n['var'])} {self.e(it)} {self.body(n['body'])})"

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
        return f"(.decl {self.vs(n['defs'])} {self.e(init) if keep else self.value(init)})"

    def n_Assign(self, n, t):
        lv, op = n["lval"], n["op"]
        if op == "=":
            return f"(.asg {self.e(lv)} {self.value(n['rhs'])})"
        if op[:-1] not in ARITH or lv["k"] != "Ident" or is_ref(lv["t"]):
            raise Refused(f"assignment {op} to other than a variable")
        return f"(.asg {self.e(lv)} (.bin .{BOPS[op[:-1]]} {width(lv['t'])} {self.e(lv)} {self.value(n['rhs'])}))"

    def n_IncDec(self, n, t):
        d = {"++": 1, "--": -1}[n["op"]]
        return f"(.inc {width(n['lval']['t'])} ({d} : Int) {self.e(n['lval'])})"

    def n_InlineBlock(self, n, t):
        if id(n) in self.printed:
            return self.printed[id(n)]
        return f"(.inl {n['spec']} {self.e(n['body'])})"


def nodes(n):
    """Every node of a tree, outermost first."""
    if isinstance(n, dict):
        yield n
        n = list(n.values())
    if isinstance(n, list):
        for x in n:
            yield from nodes(x)


def closed(doc, host, what, part):
    """The variables `part` of `host` reads but does not declare: its parameters. A part that
    could change what it does not declare is refused: it may read those variables only by
    value, and may not write them."""
    ns, types = list(nodes(part)), {v["id"]: v["type"] for v in doc["vars"]}
    bound = {i for n in ns for i in (*n.get("defs", ()), *(n[k] for k in ("binder",) if k in n),
                                     *((n["var"], n["ivar"]) if n.get("k") == "ForLoop" else ()))}
    params = sorted({n["var"] for n in ns if n.get("k") == "Ident" and n["var"] is not None} - bound)
    if any(types[i] not in (*WIDTH, "bool") for i in params):
        raise Refused(f"{what} reads {host}'s variables other than by value")
    places = [n["lval"] for n in ns if "lval" in n] + [n["a"] for n in ns if n.get("k") == "Unary" and n["op"] == "&"]
    if any(m.get("var") in params for p in places for m in nodes(p)):
        raise Refused(f"{what} may write {host}'s variables")
    return params


def segment(doc, host, first, last):
    """`host`'s statements from the declaration by `first`'s inlined block through `last`'s."""
    def at(ss, fn):
        return [i for i, s in enumerate(ss) if s.get("k") == "VarDecl" and s["inits"]
                and s["inits"][0].get("k") == "InlineBlock" and s["inits"][0]["fn"] == fn]
    found = [(s, n["stmts"][i:j + 1]) for s in doc["specs"] if s["name"] == host for n in nodes(s["body"])
             if n.get("k") == "Block" for i in at(n["stmts"], first) for j in at(n["stmts"], last) if i <= j]
    if len(found) != 1:
        raise Refused(f"{len(found)} segments of {host} from {first} through {last}")
    [(s, stmts)] = found
    body = {"k": "Block", "t": None, "stmts": stmts, "tail": None}
    return {"id": s["id"], "name": f"{host}, from {first} through {last}", "file": s["file"],
            "params": closed(doc, host, f"{first} through {last}", body), "body": body}


def inlined(doc, host, fn):
    """The one block of `fn` inlined into `host`, as a specialization."""
    found = [(s, n) for s in doc["specs"] if s["name"] == host
             for n in nodes(s["body"]) if n.get("k") == "InlineBlock" and n["fn"] == fn]
    if len(found) != 1:
        raise Refused(f"{len(found)} copies of {fn} inlined into {host}")
    [(s, block)] = found
    if block["spec"] in {x["id"] for x in doc["specs"]}:
        raise Refused(f"{fn} is also a specialization of its own")
    return {"id": block["spec"], "name": f"{fn}, inlined into {host}", "file": s["file"],
            "params": closed(doc, host, fn, block), "body": block}


def main(path, module, ns, file, *names):
    opt = {k: v for k, _, v in (x[2:].partition("=") for x in names if x.startswith("--"))}
    names = [x for x in names if not x.startswith("--")]
    QUEUES[:] = opt["queues"].split(",") if "queues" in opt else []
    base = opt.get("base")      # Module:Namespace whose `prog` serves every other id
    doc = json.load(open(path))
    pr = Printer(doc)
    files = file.split(",")
    specs = [s for s in doc["specs"] if fkey(s["file"]) in files and s["name"] in names]
    missing = set(names) - {s["name"] for s in specs}
    if missing:
        raise Refused(f"no specialization of {sorted(missing)}")
    specs += [inlined(doc, *opt["inline"].split(":"))] if "inline" in opt else []
    specs += [segment(doc, *opt["segment"].split(":"))] if "segment" in opt else []
    # --whole=FN:BASE: FN entire as `FN_whole`, its variables numbered as the parts above
    # number them and the rest densely from BASE, so that it contains their terms.
    whole = opt["whole"].split(":") if "whole" in opt else None
    wspec = None
    if whole:
        [wspec] = [s for s in doc["specs"] if s["name"] == whole[0] and fkey(s["file"]) in files] or [None]
        if wspec is None:
            raise Refused(f"no specialization of {whole[0]}")
    out = [f"import Supervisor.{base.split(':')[0] if base else 'GooseSem'}", "",
           f"/-! Generated by tools/ast2lean.py from `goose --ast-json` ({doc['stage']}) of `{file}`;",
           "do not edit. Each definition is one specialization: its parameters and body. -/", "",
           f"namespace {ns}", "open GS", ""]

    def ids(ss):                  # a first pass: the variable ids `ss` use, with their files
        pr.ren, pr.seen = None, []
        for s in ss:
            pr.prefix, pr.bodies, pr.nbodies, pr.file = "", [], 0, fkey(s["file"])
            pr.vs(s["params"]), pr.e(s["body"])
        pr.named, pr.whiles = {}, {}
        return pr.seen
    if "varbase" in opt:          # renumbered densely per file: FILE:BASE,... (or one BASE for all)
        seen = ids(specs)
        bases = dict(x.rsplit(":", 1) for x in opt["varbase"].split(",")) if ":" in opt["varbase"] \
            else {f: opt["varbase"] for f in files}
        ren = {}
        for f in files:
            fids = sorted({i for g, i in seen if g == f})
            ren.update({i: int(bases[f]) + k for k, i in enumerate(fids)})
        if whole:
            rest = sorted({i for _, i in ids([wspec])} - set(ren))
            ren.update({i: int(whole[1]) + k for k, i in enumerate(rest)})
        pr.ren = ren
    else:
        pr.ren = {i: i for i in doc and (v["id"] for v in doc["vars"])}
    for s in specs:
        pr.prefix, pr.bodies, pr.nbodies = f"sp{s['id']}", [], 0
        body = pr.e(s["body"])
        pr.printed[id(s["body"])] = f"sp{s['id']}.2"      # where a later one contains it
        for name, term in pr.bodies:
            out += [f"/-- A loop body of specialization {s['id']}. -/", f"def {name} : E :=", f"  {term}", ""]
        out += [f"/-- `{s['name']}`, specialization {s['id']}. -/",
                f"def sp{s['id']} : List Nat × E :=", f"  ({pr.vs(s['params'])}, {body})", ""]
    if whole:
        pr.prefix, pr.bodies, pr.nbodies = f"{whole[0]}_whole", [], 0
        body = pr.e(wspec["body"])
        for name, term in pr.bodies:
            out += [f"/-- A loop body of `{whole[0]}`. -/", f"def {name} : E :=", f"  {term}", ""]
        out += [f"/-- `{whole[0]}` entire, specialization {wspec['id']}. -/",
                f"def {whole[0]}_whole : List Nat × E :=", f"  ({pr.vs(wspec['params'])}, {body})", ""]
    out += ["/-- The program: every specialization above, by id. -/", "def prog : Prog",
            *[f"  | {s['id']} => some sp{s['id']}" for s in specs],
            f"  | n => {base.split(':')[1]}.prog n" if base else "  | _ => none", "",
            f"end {ns}", ""]
    sys.stdout.write("\n".join(out))


if __name__ == "__main__":
    try:
        main(*sys.argv[1:])
    except Refused as r:
        sys.exit(f"ast2lean: refused: {r}")
