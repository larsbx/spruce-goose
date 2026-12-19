#!/usr/bin/env python3
"""Translate the functional core of a Goose program into a shallow Lean 4
embedding, for the subset src/core.goose uses; anything else is refused.

  python3 tools/goose2lean.py <dump> <decl>... > Core.lean

Input is the compiler's own parse printed back (`goose --dump`), so precedence
and desugaring (e.g. `guard`) are the compiler's, not this script's. Only the
named declarations are translated; the rest of the dump (std) is skipped.

Semantics (the translator's, stated once; the runtime is proof/Supervisor/GooseRt.lean):
  a function with a by-reference parameter `x: T&` is a computation in
  `StateT T Option` (the reference is the state; a call passes it through, so
  the argument must be that same reference, or one of its fields, which the
  call runs on and writes back); any other function is in `Option`.
  `none` is an abort: a failed assert, an index out of bounds.
  integers -> Int, every signed + - * and `as` checked at its width (`ckI w`:
  a debug build aborts on overflow, and so does the model); bool -> Bool;
  T[..N] -> List T, push -> `pushc N` (aborts at capacity); a[i] -> idx,
  a[i] = v -> setAt (both abort out of bounds); x.len -> length; clear -> [];
  ++ -> + 1 (checked). An operation on constants alone is folded, unchecked.
  A reference the body never writes is passed by value; at most one is written.
  && and || short-circuit; == / != on any type -> decide (=) / decide (≠).
  struct -> structure; enum -> inductive whose fielded variants carry a
  structure `E_V`; `f(e: E.V, ..)` overloads -> `f_V`, plus a dispatcher `f`.
  match on an int against named constants -> an if-chain; on an enum -> match.
  let/var/return/break/for/if map to Lean `do` notation; `for i in n` ranges
  over 0..n-1; tuples -> products.
"""
import re
import sys

TOKEN = re.compile(r"""\s*(?:(//[^\n]*)|("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')|(0x[0-9A-Fa-f]+|\d+)|([A-Za-z_][A-Za-z_0-9]*(?:::[A-Za-z_]\w*)*)|"""
                   r'(\+\+|--|==|!=|>=|<=|&&|\|\||->|=>|\.\.|[{}()\[\],;:.=<>+\-*/%!&|?@#$^~]))')
INT_TYPES = {"i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "isize", "usize"}
WIDTH = {"i8": 8, "i16": 16, "i32": 32, "i64": 64, "isize": 64}
CMP = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤", ">": ">", "<": "<"}
ARITH = {"+", "-", "*"}
LEAN_RESERVED = {"rec", "recOn", "casesOn", "noConfusion", "mk", "brecOn", "below", "ibelow", "binductionOn", "ndrec"}


class Refused(Exception):
    pass


def tokens(src):
    out, pos = [], 0
    while pos < len(src):
        m = TOKEN.match(src, pos)
        if not m or m.end() == pos:
            if src[pos:].strip() == "":
                break
            raise Refused(f"cannot lex at {src[pos:pos + 20]!r}")
        pos = m.end()
        if not m.group(1):
            out.append(next(g for g in m.groups()[1:] if g))
    return out


# ---- parser: declarations as tuples -------------------------------------------------

class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0
        self.threads = set()

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def eat(self, want=None):
        tok = self.peek()
        if want is not None and tok != want:
            raise Refused(f"expected {want!r}, found {tok!r} near {' '.join(self.t[self.i:self.i + 10])}")
        self.i += 1
        return tok

    def ident(self):
        tok = self.eat()
        if not re.fullmatch(r"[A-Za-z_]\w*", tok or ""):
            raise Refused(f"expected an identifier, found {tok!r}")
        return tok

    def sep(self, close, item):
        out = []
        while self.peek() != close:
            out.append(item())
            if self.peek() == ",":
                self.eat()
        self.eat(close)
        return out

    def decls(self):
        """Every top-level declaration; ones outside the subset become ("skipped", name)."""
        out = []
        while self.peek() is not None:
            start = self.i
            try:
                out.append(self.decl())
            except Refused as err:
                self.i = start
                name = self.t[start + 1] if start + 1 < len(self.t) else "?"
                self.skip()
                out.append(("skipped", name, str(err)))
        return out

    def skip(self):
        depth = 0
        while self.peek() is not None:
            tok = self.eat()
            depth += tok in "{([" if len(tok) == 1 else 0
            depth -= tok in "})]" if len(tok) == 1 else 0
            if depth == 0 and (tok == ";" or (tok == "}" and self.peek() != ",")):
                return

    def decl(self):
        kw = self.peek()
        if kw == "let":
            self.eat(); n = self.ident(); self.eat("="); e = self.expr(); self.eat(";")
            return ("const", n, e)
        if kw == "struct":
            self.eat(); n = self.ident(); self.eat("{")
            return ("struct", n, self.sep("}", self.field))
        if kw == "enum":
            self.eat(); n = self.ident(); self.eat("{")
            return ("enum", n, self.sep("}", self.variant))
        if kw in ("fn", "thread_fn"):
            self.eat(); n = self.ident()
            if kw == "thread_fn":
                self.threads.add(n)
            if self.peek() == "<":
                raise Refused("generic function")
            self.eat("(")
            params = self.sep(")", self.field)
            rets = []
            if self.peek() == "->":
                self.eat(); rets = [self.type()]
                while self.peek() == ",":
                    self.eat(); rets.append(self.type())
            return ("fn", n, params, rets, self.block())
        raise Refused(f"declaration {kw!r}")

    def field(self):
        n = self.ident(); self.eat(":")
        if n in LEAN_RESERVED:
            raise Refused(f"field {n}: Lean generates a declaration of that name")
        return (n, self.type())

    def variant(self):
        v = self.ident()
        if self.peek() == "{":
            self.eat()
            return (v, self.sep("}", self.field))
        return (v, None)

    def type(self):
        n = self.ident()
        if self.peek() == "." and self.peek(1) != ".":
            self.eat(); n = ("variant", n, self.ident())
        if self.peek() == "[":
            self.eat(); self.eat(".."); cap = self.expr(); self.eat("]")
            n = ("array", n, cap)
        if self.peek() == "&":
            self.eat(); n = ("ref", n)
        return n

    def block(self):
        self.eat("{")
        stmts = []
        while self.peek() != "}":
            stmts.append(self.stmt())
        self.eat("}")
        return stmts

    def stmt(self):
        k = self.peek()
        if k in ("let", "var"):
            self.eat(); names = [self.ident()]; ty = None
            if self.peek() == ":":
                self.eat(); ty = self.type()
            while self.peek() == ",":
                self.eat(); names.append(self.ident())
            self.eat("="); e = self.expr(); self.eat(";")
            return (k, names, ty, e)
        if k == "return":
            self.eat(); vals = [] if self.peek() == ";" else [self.expr()]
            while self.peek() == ",":
                self.eat(); vals.append(self.expr())
            self.eat(";")
            return ("return", vals)
        if k in ("break", "continue"):
            self.eat(); self.eat(";")
            return (k,)
        if k == "loop":
            self.eat()
            return ("loop", self.block())
        if k == "for":
            self.eat(); v = self.ident(); self.eat("in"); it = self.expr()
            return ("for", v, it, self.block())
        e = self.expr()
        if self.peek() == "=":
            self.eat(); v = self.expr(); self.eat(";")
            return ("assign", e, v)
        if self.peek() in ("++", "--"):
            op = self.eat(); self.eat(";")
            return ("incr", e, op)
        if self.peek() == ";":
            self.eat()
            return ("do", e)
        if self.peek() == "," and e[0] == "match":     # a match arm's block body
            return ("value", e)
        return ("value", e)

    def expr(self):
        k = self.peek()
        if k == "if":
            self.eat(); c = self.expr(); th = self.block(); el = None
            if self.peek() == "else":
                self.eat()
                el = [("value", self.expr())] if self.peek() == "if" else self.block()
            return ("if", c, th, el)
        if k == "match":
            self.eat(); x = self.expr(); self.eat("{")
            return ("match", x, self.sep("}", self.arm))
        return self.postfix(self.atom())

    def arm(self):
        pat = self.ident(); bind = None
        if self.peek() != "=>":
            bind = self.ident()
        self.eat("=>")
        body = self.block() if self.peek() == "{" else [("value", self.expr())]
        return (pat, bind, body)

    def atom(self):
        k = self.peek()
        if k == "(":
            self.eat()
            a = self.expr()
            if self.peek() == ")":
                self.eat()
                return a
            if self.peek() == "as":
                self.eat(); t = self.type(); self.eat(")")
                return ("as", a, t)
            op = self.eat(); b = self.expr(); self.eat(")")
            return ("bin", op, a, b)
        if k == "-":
            self.eat()
            return ("neg", self.postfix(self.atom()))
        if k == "!":
            self.eat()
            return ("not", self.postfix(self.atom()))
        if k == "[":
            self.eat()
            return ("list", self.sep("]", self.expr))
        if re.fullmatch(r"0x[0-9A-Fa-f]+|\d+", k or ""):
            self.eat()
            return ("int", int(k, 0))
        if k in ("true", "false"):
            self.eat()
            return ("bool", k == "true")
        n = self.ident()
        if n == "qget" and self.peek() == "<":
            self.eat(); t = self.type(); self.eat(">")
            return ("tyapp", n, t)
        if self.peek() == "." and self.peek(2) == "{" and self.peek(1)[0].isupper():
            self.eat(); v = self.ident()
            return ("lit", n, v, self.lit_fields())
        if self.peek() == "{" and n[0].isupper():
            return ("lit", n, None, self.lit_fields())
        return ("name", n)

    def lit_fields(self):
        self.eat("{")

        def one():
            f = self.ident(); self.eat(":")
            return (f, self.expr())
        return self.sep("}", one)

    def postfix(self, e):
        while True:
            k = self.peek()
            if k == "(":
                self.eat(); e = ("call", e, self.sep(")", self.expr))
            elif k == "[":
                self.eat(); i = self.expr(); self.eat("]"); e = ("index", e, i)
            elif k == "." and self.peek(1) != ".":
                self.eat(); e = ("field", e, self.ident())
            else:
                return e


# ---- translation ----------------------------------------------------------------------

class Tr:
    def __init__(self, decls, names):
        by = {}
        for d in decls:
            by.setdefault(d[1], []).append(d)
        missing = [n for n in names if n not in by]
        if missing:
            raise Refused(f"not in the dump: {missing}")
        self.sel = [d for n in names for d in by[n]]
        bad = [d for d in self.sel if d[0] == "skipped"]
        if bad:
            raise Refused(f"outside the subset: {bad[0][1]}: {bad[0][2]}")
        self.consts = {d[1]: d[2] for d in self.sel if d[0] == "const"}
        self.structs = {d[1]: d[2] for d in self.sel if d[0] == "struct"}
        self.enums = {d[1]: d[2] for d in self.sel if d[0] == "enum"}
        self.fns = {}
        for d in self.sel:
            if d[0] == "fn":
                self.fns[self.fname(d)] = d
        self.overloaded = {d[1] for d in self.fns.values() if self.variant_param(d)}
        self.names_fn = {d[1]: d for d in self.fns.values()}
        self.n = 0

    @staticmethod
    def variant_param(d):
        return d[2] and isinstance(d[2][0][1], tuple) and d[2][0][1][0] == "variant"

    def fname(self, d):
        return f"{d[1]}_{d[2][0][1][2]}" if self.variant_param(d) else d[1]

    # -- types
    def ty(self, t):
        if isinstance(t, tuple):
            if t[0] == "array":
                return f"List {self.ty(t[1])}"
            if t[0] == "variant":
                if dict(self.enums.get(t[1], [])).get(t[2]) is None:
                    raise Refused(f"{t[1]}.{t[2]} is not a variant with fields")
                return f"{t[1]}_{t[2]}"
            raise Refused(f"type {t}")
        if t in INT_TYPES:
            return "Int"
        if t == "bool":
            return "Bool"
        if t in self.structs or t in self.enums:
            return t
        raise Refused(f"type {t}")

    def ref_of(self, d):
        """The reference that is the state. With several references, the one the body
        writes; the others are only read, so they are passed by value."""
        refs = [p for p, t in d[2] if isinstance(t, tuple) and t[0] == "ref"]
        if len(refs) <= 1:
            return refs[0] if refs else None
        written = [r for r in refs if r in self.written(d[4])]
        if len(written) != 1:
            raise Refused(f"{d[1]}: {len(written)} written reference parameters, expected 1")
        return written[0]

    def written(self, body):
        """Roots of assignment targets, increments, push/clear receivers, and arguments
        passed to a callee's state reference."""
        out = set()

        def root(e):
            while e[0] in ("field", "index"):
                e = e[1]
            return e[1] if e[0] == "name" else None

        def walk(x):
            if isinstance(x, tuple) and x:
                if x[0] in ("assign", "incr"):
                    out.add(root(x[1]))
                if x[0] == "call" and x[1][0] == "field" and x[1][2] in ("push", "clear"):
                    out.add(root(x[1][1]))
                if x[0] == "call" and x[1][0] == "name" and x[1][1] in self.names_fn:
                    d = self.names_fn[x[1][1]]
                    for (p, t), a in zip(d[2], x[2]):
                        if isinstance(t, tuple) and t[0] == "ref" and len([q for q, u in d[2] if isinstance(u, tuple) and u[0] == "ref"]) == 1:
                            out.add(root(a))
                for y in x:
                    walk(y)
            elif isinstance(x, list):
                for y in x:
                    walk(y)
        walk(body)
        return out

    # -- the type of an expression, as far as dispatch and loops need it
    def tyof(self, e, env):
        k = e[0]
        if k == "name":
            if e[1] in env:
                return env[e[1]]
            if e[1] in self.consts:
                return "i64"
            raise Refused(f"unknown name {e[1]}")
        if k in ("int", "neg"):
            return "i64"
        if k == "bool" or (k == "bin" and e[1] in CMP or e[1] in ("&&", "||") if k == "bin" else False) or k == "not":
            return "bool"
        if k == "bin":
            if e[1] in ARITH:
                return self.arith_ty(e, env) or "i64"
            return self.tyof(e[2], env)
        if k == "as":
            return e[2]
        if k == "field" and e[1][0] == "name" and e[1][1] in self.enums:
            return e[1][1]
        if k == "field":
            base = self.tyof(e[1], env)
            base = base[1] if isinstance(base, tuple) and base[0] == "ref" else base
            if e[2] == "len":
                return "i64"
            fields = self.structs.get(base) if isinstance(base, str) else None
            if isinstance(base, tuple) and base[0] == "variant":
                fields = dict(self.enums[base[1]])[base[2]]
            if fields is None and isinstance(base, str) and base in self.enums:
                return None
            if fields is None:
                raise Refused(f"field {e[2]} of {base}")
            return dict(fields)[e[2]]
        if k == "index":
            t = self.tyof(e[1], env)
            return t[1] if isinstance(t, tuple) and t[0] == "array" else None
        if k == "call":
            d = self.callee(e, env)
            return d[3][0] if len(d[3]) == 1 else ("tuple", d[3]) if d[3] else None
        if k == "lit":
            return e[1] if e[2] is None else e[1]
        return None

    def const_expr(self, e):
        """An integer expression of literals and named constants: it adapts to its use."""
        if e[0] == "int":
            return True
        if e[0] == "neg":
            return self.const_expr(e[1])
        if e[0] == "name":
            return e[1] in self.consts
        if e[0] == "bin" and e[1] in ARITH:
            return self.const_expr(e[2]) and self.const_expr(e[3])
        return False

    def arith_ty(self, e, env):
        """The type an arithmetic operation runs at: its operands' common (widest) type;
        None when both are constants (folded at compile time)."""
        ts = [self.tyof(x, env) for x in (e[2], e[3]) if not self.const_expr(x)]
        if not ts:
            return None
        if any(t not in WIDTH for t in ts):
            raise Refused(f"arithmetic at {ts}: only signed integers are modelled")
        return max(ts, key=lambda t: WIDTH[t])

    def callee(self, e, env):
        if e[1][0] != "name":
            raise Refused("call of a non-name")
        n = e[1][1]
        if n in self.overloaded:
            t = self.tyof(e[2][0], env)
            key = f"{n}_{t[2]}" if isinstance(t, tuple) and t[0] == "variant" else None
            if key in self.fns:
                return self.fns[key]
            # dispatch over the whole enum: any overload has the signature
            return next(d for d in self.fns.values() if d[1] == n)
        if n not in self.fns:
            raise Refused(f"call of {n}, not selected")
        return self.fns[n]

    # -- expressions: (statements, term); statements bind effectful parts
    def fresh(self):
        self.n += 1
        return f"t{self.n}"

    def ex(self, e, cx):
        k = e[0]
        if k == "int":
            return [], f"({e[1]} : Int)"
        if k == "bool":
            return [], "true" if e[1] else "false"
        if k == "neg":
            s, t = self.ex(e[1], cx)
            return s, f"(-{t})"
        if k == "not":
            s, t = self.ex(e[1], cx)
            return s, f"(!{t})"
        if k == "as":
            if e[2] not in WIDTH:
                raise Refused(f"cast to {e[2]}: only signed integers are modelled")
            s, t = self.ex(e[1], cx)
            v = self.fresh()
            return s + [f"let {v} ← ckI {WIDTH[e[2]]} {t}"], v
        if k == "name":
            n = e[1]
            if n == cx["ref"]:
                return [f"let {n} ← get"], n
            if n in cx["env"]:
                return [], n
            if n in self.consts:
                return [], n
            raise Refused(f"unknown name {n}")
        if k == "list":
            if e[1]:
                raise Refused("non-empty list literal")
            return [], "[]"
        if k == "field" and e[1][0] == "name" and e[1][1] in self.enums:
            if dict(self.enums[e[1][1]]).get(e[2], 0) is not None:
                raise Refused(f"{e[1][1]}.{e[2]} is not a unit variant")
            return [], f"{e[1][1]}.{e[2]}"
        if k == "field":
            s, t = self.ex(e[1], cx)
            if e[2] == "len":
                return s, f"({t}.length : Int)"
            return s, f"{t}.{e[2]}"
        if k == "index":
            s1, a = self.ex(e[1], cx)
            s2, i = self.ex(e[2], cx)
            v = self.fresh()
            return s1 + s2 + [f"let {v} ← idx {a} {i}"], v
        if k == "bin":
            op = e[1]
            s1, a = self.ex(e[2], cx)
            s2, b = self.ex(e[3], cx)
            if op in ("&&", "||"):
                if not s2:
                    return s1, f"({a} {op} {b})"
                v = self.fresh()
                inner = "\n".join(["do"] + [f"  {x}" for x in s2] + [f"  pure {b}"])
                th, el = (inner, "pure false") if op == "&&" else ("pure true", inner)
                return s1 + [f"let {v} ← if {a} then {self.indent(th, 2)}\n  else {self.indent(el, 2)}"], v
            if op in CMP:
                return s1 + s2, f"(decide ({a} {CMP[op]} {b}))"
            if op in ARITH:
                at = self.arith_ty(e, cx["env"])
                if at is None:
                    return s1 + s2, f"({a} {op} {b})"
                v = self.fresh()
                return s1 + s2 + [f"let {v} ← ckI {WIDTH[at]} ({a} {op} {b})"], v
            if op == "%":
                v = self.fresh()
                return s1 + s2 + [f"let {v} ← emod {a} {b}"], v
            raise Refused(f"operator {op}")
        if k == "lit":
            fields = ", ".join
            ss, parts = [], []
            for f, v in e[3]:
                s, t = self.ex(v, cx)
                ss += s
                parts.append(f"{f} := {t}")
            body = "{ " + ", ".join(parts) + " }" if parts else "{}"
            if e[2] is None:
                return ss, f"({body} : {e[1]})"
            return ss, f"({e[1]}.{e[2]} ({body} : {e[1]}_{e[2]}))"
        if k == "call":
            d = self.callee(e, cx["env"])
            ref = self.ref_of(d)
            ss, args, sub = [], [], None
            for (p, _), a in zip(d[2], e[2]):
                if p == ref:
                    if a[0] == "field" and a[1] == ("name", cx["ref"]) and cx["ref"]:
                        sub = a[2]
                    elif a != ("name", cx["ref"]):
                        raise Refused(f"{d[1]}: the reference argument must be the caller's own reference or one of its fields")
                    continue
                s, t = self.ex(a, cx)
                ss += s
                args.append(t)
            if ref and not cx["ref"]:
                raise Refused(f"call of {d[1]} without a reference in scope")
            name = self.fname(d) if self.overloaded and d[1] in self.overloaded and self.tyof(e[2][0], cx["env"]) != "Ev_whole" else d[1]
            t0 = self.tyof(e[2][0], cx["env"]) if e[2] else None
            if d[1] in self.overloaded and not (isinstance(t0, tuple) and t0[0] == "variant"):
                name = d[1]
            v = self.fresh()
            if sub:
                # a field of the caller's reference as the callee's: run there, write it back
                cur, st = self.fresh(), self.fresh()
                return ss + [f"let {cur} ← get",
                             f"let ({v}, {st}) ← StateT.lift (({' '.join([name] + args)}).run {cur}.{sub})",
                             f"set ({{ {cur} with {sub} := {st} }} : {self.ty(cx['ref_ty'])})"], v
            return ss + [f"let {v} ← {' '.join([name] + args)}"], v
        if k in ("if", "match"):
            v = self.fresh()
            return [f"let {v} ← do\n  " + self.indent(self.block([("value", e)], cx, tail=True), 2)], v
        raise Refused(f"expression {k}")

    @staticmethod
    def indent(text, n):
        pad = " " * n
        return "\n".join(pad + x if x else x for x in text.split("\n")).lstrip() if False else \
            "\n".join((pad + x) if i else x for i, x in enumerate(text.split("\n")))

    # -- statements; tail: the block's value is the function's or arm's value
    def block(self, stmts, cx, tail):
        cx = dict(cx, env=dict(cx["env"]))
        lines = []
        for i, st in enumerate(stmts):
            last = i == len(stmts) - 1
            for ln in self.stmt(st, cx, tail and last):
                if not (lines and ln == lines[-1] and ln.startswith("let ") and ln.endswith(" ← get")):
                    lines.append(ln)
        if tail and (not stmts or stmts[-1][0] not in ("value", "return")) and not self.ends(stmts):
            lines.append("pure ()")
        if not lines:
            lines.append("pure ()")
        return "\n".join(lines)

    @staticmethod
    def ends(stmts):
        return bool(stmts) and stmts[-1][0] == "return"

    def branch(self, stmts, cx, tail):
        return "do\n  " + self.indent(self.block(stmts, cx, tail), 2)

    def stmt(self, st, cx, tail):
        k = st[0]
        env = cx["env"]
        if k in ("let", "var"):
            _, names, ty, e = st
            s, t = self.ex(e, cx)
            et = ty or self.tyof(e, env)
            if len(names) == 1:
                env[names[0]] = et
                kw = "let mut" if k == "var" else "let"
                return s + [f"{kw} {names[0]} := {t}"]
            if not (isinstance(et, tuple) and et[0] == "tuple" and len(et[1]) == len(names)):
                raise Refused("tuple binding of a non-tuple")
            for n, nt in zip(names, et[1]):
                env[n] = nt
            if k == "var":
                raise Refused("var tuple binding")
            return s + [f"let ({', '.join(names)}) := {t}"]
        if k == "return":
            ss, ts = [], []
            for v in st[1]:
                s, t = self.ex(v, cx)
                ss += s
                ts.append(t)
            val = "()" if not ts else ts[0] if len(ts) == 1 else f"({', '.join(ts)})"
            return ss + [f"return {val}"]
        if k == "break":
            return ["break"]
        if k == "for":
            _, v, it, body = st
            s, t = self.ex(it, cx)
            itt = self.tyof(it, env)
            if isinstance(itt, tuple) and itt[0] == "array":
                env2 = dict(env, **{v: itt[1]})
                rng = t
            elif itt in INT_TYPES:
                env2 = dict(env, **{v: "i64"})
                rng = f"((List.range {t}.toNat).map Int.ofNat)"
            else:
                raise Refused(f"for over {itt}")
            inner = self.block(body, dict(cx, env=env2), False)
            return s + [f"for {v} in {rng} do\n  " + self.indent(inner, 2)]
        if k == "assign":
            return self.assign(st[1], st[2], cx)
        if k == "incr":
            one = ("int", 1)
            return self.assign(st[1], ("bin", "+" if st[2] == "++" else "-", st[1], one), cx)
        if k == "do":
            e = st[1]
            if e[0] == "call" and e[1] == ("name", "assert"):
                s, t = self.ex(e[2][0], cx)
                return s + [f"unless {t} do failure"]
            if e[0] == "call" and e[1][0] == "field" and e[1][2] == "push":
                return self.assign(e[1][1], ("push", e[1][1], e[2][0]), cx)
            if e[0] == "call" and e[1][0] == "field" and e[1][2] == "clear" and not e[2]:
                return self.assign(e[1][1], ("list", []), cx)
            if e[0] in ("if", "match"):
                return self.control(e, cx, False)
            s, t = self.ex(e, cx)
            return s + [f"let _ := {t}"] if s else []
        if k == "value":
            e = st[1]
            if e[0] in ("if", "match"):
                return self.control(e, cx, tail)
            s, t = self.ex(e, cx)
            if not tail:
                raise Refused("value in non-tail position")
            return s + [f"pure {t}"]
        raise Refused(f"statement {k}")

    def control(self, e, cx, tail):
        if e[0] == "if":
            _, c, th, el = e
            s, t = self.ex(c, cx)
            out = f"if {t} then\n  " + self.indent(self.branch(th, cx, tail), 2)
            if el is not None:
                out += "\nelse\n  " + self.indent(self.branch(el, cx, tail), 2)
            elif tail:
                out += "\nelse\n  pure ()"
            return s + [out]
        _, x, arms = e
        s, t = self.ex(x, cx)
        xt = self.tyof(x, cx["env"])
        enum = xt if isinstance(xt, str) and xt in self.enums else None
        if enum:
            out = [f"match {t} with"]
            for pat, bind, body in arms:
                fielded = pat != "_" and dict(self.enums[enum])[pat] is not None
                env2 = dict(cx["env"])
                if bind:
                    env2[bind] = ("variant", enum, pat)
                p = "_" if pat == "_" else f".{pat} {bind or '_'}" if fielded else f".{pat}"
                out.append(f"| {p} =>\n    " + self.indent(self.branch(body, dict(cx, env=env2), tail), 4))
            return s + ["\n".join(out)]
        # an int against named constants
        chain, default = [], None
        for pat, bind, body in arms:
            if bind:
                raise Refused("binding in an int match")
            if pat == "_":
                default = body
            elif pat in self.consts:
                chain.append((pat, body))
            else:
                raise Refused(f"int match pattern {pat}")
        if default is None:
            raise Refused("int match without a default arm")
        out = ""
        for i, (pat, body) in enumerate(chain):
            out += ("" if i == 0 else "\nelse ") + f"if {t} = {pat} then\n  " + self.indent(self.branch(body, cx, tail), 2)
        out += "\nelse\n  " + self.indent(self.branch(default, cx, tail), 2)
        return s + [out]

    def assign(self, lhs, rhs, cx):
        """lhs is x, x.f, x.f[i] or x[i]; x a local or the reference."""
        if rhs[0] == "push":
            s, cur = self.ex(rhs[1], cx)
            s2, v = self.ex(rhs[2], cx)
            at = self.tyof(rhs[1], cx["env"])
            at = at[1] if isinstance(at, tuple) and at[0] == "ref" else at
            if not (isinstance(at, tuple) and at[0] == "array" and len(at) == 3):
                raise Refused("push onto a non-array")
            s3, cap = self.ex(at[2], cx)
            nv = self.fresh()
            val_s, val = s + s2 + s3 + [f"let {nv} ← pushc {cap} {cur} {v}"], nv
        else:
            val_s, val = self.ex(rhs, cx)
        path = []
        e = lhs
        while e[0] != "name":
            if e[0] == "field":
                path.append(("field", e[2]))
                e = e[1]
            elif e[0] == "index":
                path.append(("index", e[2]))
                e = e[1]
            else:
                raise Refused("assignment target")
        root = e[1]
        path.reverse()
        is_ref = root == cx["ref"]
        if not is_ref and root not in cx["env"]:
            raise Refused(f"assignment to {root}")
        lines = list(val_s)
        if is_ref:
            lines.append(f"let {root} ← get")
        # rebuild from the innermost component outwards
        def build(base, steps, v):
            if not steps:
                return [], v
            kind, arg = steps[0]
            if kind == "field":
                s, inner = build(f"{base}.{arg}", steps[1:], v)
                return s, f"{{ {base} with {arg} := {inner} }}"
            si, i = self.ex(arg, cx)
            s, inner = build(f"t_elem", steps[1:], v) if steps[1:] else ([], v)
            if steps[1:]:
                raise Refused("nested update below an index")
            t = self.fresh()
            return si + s + [f"let {t} ← setAt {base} {i} {inner}"], t
        s, new = build(root, path, val)
        lines += s
        lines.append(f"set ({new} : {self.ty(cx['ref_ty'])})" if is_ref else f"{root} := {new}")
        return lines

    # -- declarations
    def decl_lean(self, d):
        k = d[0]
        if k == "const":
            s, t = self.ex(d[2], {"ref": None, "env": {}})
            if s:
                raise Refused(f"constant {d[1]} is not a pure expression")
            return f"def {d[1]} : Int := {t}"
        if k == "struct":
            fs = "\n".join(f"  {n} : {self.ty(t)}" for n, t in d[2])
            return f"structure {d[1]} where\n{fs}\n  deriving DecidableEq, Repr, Inhabited"
        if k == "enum":
            out = []
            for v, fields in d[2]:
                if fields is not None:
                    fs = "\n".join(f"  {n} : {self.ty(t)}" for n, t in fields)
                    out.append(f"structure {d[1]}_{v} where\n{fs}\n  deriving DecidableEq, Repr, Inhabited")
            ctors = "\n".join(f"  | {v}" + (f" (x : {d[1]}_{v})" if f is not None else "") for v, f in d[2])
            out.append(f"inductive {d[1]} where\n{ctors}\n  deriving DecidableEq, Repr, Inhabited")
            return "\n\n".join(out)
        raise Refused(k)

    def fn_lean(self, d):
        _, name, params, rets, body = d
        ref = self.ref_of(d)
        env = {p: t for p, t in params}
        ref_ty = next((t[1] for p, t in params if p == ref), None)
        args = " ".join(f"({p} : {self.ty(t[1] if isinstance(t, tuple) and t[0] == 'ref' else t)})"
                        for p, t in params if p != ref)
        r = "Unit" if not rets else self.ty(rets[0]) if len(rets) == 1 else "(" + " × ".join(self.ty(t) for t in rets) + ")"
        st = self.ty(ref_ty) if ref else None
        m = f"StateT {f'({st})' if st and ' ' in st else st} Option {r}" if ref else f"Option {r}"
        cx = {"ref": ref, "ref_ty": ref_ty, "env": env}
        self.n = 0
        text = self.block(body, cx, True)
        return f"def {' '.join([self.fname(d)] + ([args] if args else []))} : {m} := do\n  " + self.indent(text, 2)

    def dispatcher(self, n):
        ovs = [d for d in self.fns.values() if d[1] == n and self.variant_param(d)]
        enum = ovs[0][2][0][1][1]
        variants = [v for v, _ in self.enums[enum]]
        have = {d[2][0][1][2]: d for d in ovs}
        if set(have) != set(variants):
            raise Refused(f"{n}: overloads do not cover {enum}")
        d0 = ovs[0]
        ref = self.ref_of(d0)
        ref_ty = next((t[1] for p, t in d0[2] if p == ref), None)
        r = self.ty(d0[3][0]) if len(d0[3]) == 1 else "Unit"
        m = f"StateT {self.ty(ref_ty)} Option {r}" if ref else f"Option {r}"
        arms = "\n".join(f"  | .{v} x => {n}_{v} x" for v in variants)
        return f"def {n} : {enum} → {m}\n{arms}"

    def calls(self, body):
        """Called names in first-call order (deterministic output)."""
        out = []

        def walk(x):
            if isinstance(x, tuple):
                if x and x[0] == "call" and x[1][0] == "name" and x[1][1] not in out:
                    out.append(x[1][1])
                for y in x:
                    walk(y)
            elif isinstance(x, list):
                for y in x:
                    walk(y)
        walk(body)
        return out

    def module(self, ns):
        parts = ["import Supervisor.GooseRt", "",
                 "/-! Generated by tools/goose2lean.py from `goose --dump src/core.goose`; do not edit. -/", "", "set_option linter.unusedVariables false",
                 "", f"namespace {ns}", "open GooseRt", ""]
        for d in self.sel:
            if d[0] != "fn":
                parts += [self.decl_lean(d), ""]
        # functions in dependency order; an overloaded name's dispatcher after its overloads
        done, order = set(), []
        names = list(self.fns) + sorted(self.overloaded)

        def deps(key):
            if key in self.overloaded:
                return [k for k, d in self.fns.items() if d[1] == key and k != key]
            return [c for c in self.calls(self.fns[key][4]) if c in self.fns or c in self.overloaded]

        def visit(key, stack=()):
            if key in done:
                return
            if key in stack:
                raise Refused(f"recursion through {key}")
            for c in deps(key):
                visit(c, stack + (key,))
            done.add(key)
            order.append(key)
        for k in names:
            visit(k)
        for k in order:
            parts += [self.dispatcher(k) if k in self.overloaded and k not in self.fns else self.fn_lean(self.fns[k]), ""]
        parts.append(f"end {ns}")
        return "\n".join(parts) + "\n"


# ---- threads: effectful code as a machine of program points ------------------------

class Th(Tr):
    """A thread function (and the effectful functions it calls, inlined) as a
    machine: one constructor of `<f>Pc` per program point, a structure `<f>L` of
    all its locals, and `<f>_at pc l : Option (Act St Msg)`, the thread's next
    atomic action from that point. A point's code runs locally up to one effect
    (qput, qget, thread_spawn), a jump to a loop head or a join, or the end.
    The effects mean what GooseRt.Run says. The translator's semantics of the
    local code is the one above; a contained worker's result is
    `contained (f args)`: true iff its (effect-free) body does not abort."""

    def __init__(self, decls, names, threads, machines, inline):
        super().__init__(decls, names)
        self.thread_fns = threads
        self.machines, self.inline = machines, inline
        self.msgs = []

    # locals live in `l`, a mutable structure
    def ex(self, e, cx):
        if cx.get("machine"):
            if e[0] == "name" and e[1] in self.locals:
                return [], f"l.{e[1]}"
            if e[0] == "call" and e[1][0] == "name" and e[1][1] in self.fns:
                d = self.callee(e, cx["env"])
                ref = self.ref_of(d)
                if ref:
                    return self.call_on_local(d, ref, e, cx)
        return super().ex(e, cx)

    def path(self, a):
        """`x`, `x.f`, `x.f.g` with x a local: (x, [f, g])."""
        fs = []
        while a[0] == "field":
            fs.insert(0, a[2])
            a = a[1]
        if a[0] != "name" or a[1] not in self.locals:
            raise Refused("a reference argument must be a local or a field of one")
        return a[1], fs

    @staticmethod
    def put_path(base, fs, v):
        if not fs:
            return v
        return f"{{ {base} with {fs[0]} := {Th.put_path(f'{base}.{fs[0]}', fs[1:], v)} }}"

    def call_on_local(self, d, ref, e, cx):
        ss, args, target = [], [], None
        for (p_, _), a in zip(d[2], e[2]):
            if p_ == ref:
                target = self.path(a)
                continue
            s_, t = self.ex(a, cx)
            ss += s_
            args.append(t)
        x, fs = target
        v, st = self.fresh(), self.fresh()
        cur = ".".join(["l", x] + fs)
        return ss + [f"let ({v}, {st}) ← ({' '.join([self.fname(d)] + args)}).run {cur}",
                     f"l := {self.put_path('l', [x] + fs, st)}"], v

    def assign(self, lhs, rhs, cx):
        if not cx.get("machine"):
            return super().assign(lhs, rhs, cx)
        if rhs[0] == "push":
            raise Refused("push in a thread")
        val_s, val = self.ex(rhs, cx)
        x, fs = self.path(lhs)
        return val_s + [f"l := {self.put_path('l', [x] + fs, val)}"]

    def bind(self, name, ty):
        t = self.ty(ty)
        if self.locals.get(name, ty) != ty and self.ty(self.locals[name]) != t:
            raise Refused(f"local {name} rebound at another type")
        self.locals[name] = ty

    # statements that are neither effects nor control are the core's
    def simple(self, st, cx):
        k = st[0]
        if k in ("let", "var"):
            _, names, ty, e = st
            s_, t = self.ex(e, cx)
            et = ty or self.tyof(e, cx["env"])
            if len(names) == 1:
                self.bind(names[0], et)
                return s_ + [f"l := {{ l with {names[0]} := {t} }}"]
            if not (isinstance(et, tuple) and et[0] == "tuple" and len(et[1]) == len(names)):
                raise Refused("tuple binding of a non-tuple")
            v = self.fresh()
            out = s_ + [f"let {v} := {t}"]
            for i, (n, nt) in enumerate(zip(names, et[1])):
                self.bind(n, nt)
                proj = v + ".2" * i + (".1" if i < len(names) - 1 else "")
                out.append(f"l := {{ l with {n} := {proj} }}")
            return out
        if k in ("assign", "incr"):
            return self.stmt(st, cx, False)
        if k == "do" and st[1][0] == "call" and st[1][1] == ("name", "assert"):
            return self.stmt(st, cx, False)
        if k == "do" and st[1][0] == "call" and st[1][1][0] == "name" and st[1][1][1] in self.fns:
            s_, _ = self.ex(st[1], cx)          # a call for its effect on a local
            return s_
        raise Refused(f"statement {k} in a thread")

    # -- effects
    def effect(self, st):
        """('put', e) / ('get', x, T) / ('spawn', f, args) / ('contained', x, f, args) / ('inline', f, args)"""
        e = st[1] if st[0] in ("do", "value") else st[3] if st[0] in ("let", "var") else None
        if e is None or e[0] != "call":
            return None
        f = e[1]
        if f[0] == "tyapp" and st[0] in ("let", "var") and len(st[1]) == 1:
            return ("get", st[1][0], f[2])
        if f[0] != "name":
            return None
        if f[1] == "qput" and st[0] == "do":
            return ("put", e[2][0])
        if f[1] == "thread_spawn" and st[0] in ("do", "value"):
            return ("spawn", e[2][0][1], e[2][1:])
        if (f[1] == "thread_wait" and st[0] == "let" and len(st[1]) == 1 and e[2][0][0] == "call"
                and e[2][0][1] == ("name", "thread_spawn_contained")):
            return ("contained", st[1][0], e[2][0][2][0][1], e[2][0][2][1:])
        if f[1] in self.inline and st[0] == "do":
            return ("inline", f[1], e[2])
        return None

    def msg(self, ty):
        if ty not in self.msgs:
            self.msgs.append(ty)
        return self.msgs.index(ty)

    def to(self, k, l="l"):
        return ".exit" if k is None else f".next (.{self.m} .{k} {l})"

    def new_point(self, code_fn):
        name = f"p{len(self.points)}"
        self.points.append([name, None])
        idx = len(self.points) - 1
        self.points[idx][1] = code_fn(name)
        return name

    def point_for(self, stmts, k, loops, cx):
        """The point that runs `stmts` then goes to `k`; no new point for a bare jump."""
        if not stmts:
            return k
        if stmts == [("continue",)]:
            return loops[0]
        if stmts == [("break",)]:
            return loops[1]
        if stmts[0][0] == "loop":                   # the point is the loop's head
            return self.loop_head(stmts[0][1], self.point_for(stmts[1:], k, loops, cx), cx)
        return self.new_point(lambda _: self.gen(stmts, k, loops, cx))

    def loop_head(self, body, after, cx):
        head = f"p{len(self.points)}"
        self.points.append([head, None])
        idx = len(self.points) - 1
        self.points[idx][1] = self.gen(body, head, (head, after), cx)
        return head

    @staticmethod
    def falls(stmts):
        """Control can reach the end of `stmts`."""
        return not (stmts and stmts[-1][0] in ("break", "continue", "return"))

    def effectful(self, st):
        def has(x):
            if isinstance(x, tuple):
                if x and x[0] in ("break", "continue", "loop"):
                    return True
                if x and x[0] in ("do", "let", "var", "value") and self.effect(x):
                    return True
                return any(has(y) for y in x)
            if isinstance(x, list):
                return any(has(y) for y in x)
            return False
        return has(st)

    def gen(self, stmts, k, loops, cx):
        lines = []
        for i, st in enumerate(stmts):
            rest = stmts[i + 1:]
            eff = self.effect(st)
            if eff and eff[0] == "inline":
                return lines + self.inline_call(eff, rest, k, loops, cx)
            if eff and eff[0] == "contained":
                _, x, f, args = eff
                ss, ts = [], []
                for a in args:
                    s_, t = self.ex(a, cx)
                    ss += s_
                    ts.append(t)
                self.bind(x, "bool")
                lines += ss + [f"l := {{ l with {x} := contained ({' '.join([f] + ts)}) }}"]
                continue
            if eff:
                if eff[0] == "get":
                    self.bind(eff[1], eff[2])
                nxt = self.point_for(rest, k, loops, cx)
                return lines + self.effect_lines(eff, nxt, cx)
            if st[0] == "break":
                return lines + [f"return {self.to(loops[1])}"]
            if st[0] == "continue":
                return lines + [f"return {self.to(loops[0])}"]
            if st[0] == "loop":
                head = self.loop_head(st[1], self.point_for(rest, k, loops, cx), cx)
                return lines + [f"return {self.to(head)}"]
            if st[0] == "for" and self.effectful(st):
                _, v, it, body = st
                if self.tyof(it, cx["env"]) not in INT_TYPES:
                    raise Refused("a for with effects over a non-range")
                s_, n = self.ex(it, cx)
                i_, end = f"{v}_i", f"{v}_end"
                for nm in (i_, end, v):
                    self.bind(nm, "i64")
                after = self.point_for(rest, k, loops, cx)
                head = f"p{len(self.points)}"
                self.points.append([head, None])
                idx = len(self.points) - 1
                step = ([f"if l.{i_} < l.{end} then",
                         f"  l := {{ l with {v} := l.{i_}, {i_} := l.{i_} + 1 }}"] +
                        ["  " + x for x in "\n".join(self.gen(body, head, (head, after), cx)).split("\n")] +
                        [f"else", f"  return {self.to(after)}"])
                self.points[idx][1] = step
                return lines + s_ + [f"l := {{ l with {i_} := 0, {end} := {n} }}", f"return {self.to(head)}"]
            if st[0] in ("do", "value") and st[1][0] == "if":
                _, c, th, el = st[1]
                el = el or []
                s_, t = self.ex(c, cx)
                if self.falls(th) and self.falls(el):     # both continue: join at a point
                    j = self.point_for(rest, k, loops, cx)
                    th, el, kk = th, el, j
                else:                                     # at most one does: it runs the rest
                    th, el, kk = (th + rest if self.falls(th) else th), (el + rest if self.falls(el) else el), k
                out = s_ + [f"if {t} then"] + ["  " + x for x in "\n".join(self.gen(th, kk, loops, cx)).split("\n")]
                out += ["else"] + ["  " + x for x in "\n".join(self.gen(el, kk, loops, cx)).split("\n")]
                return lines + out
            if self.effectful(st):
                raise Refused(f"control flow in {st[0]}")
            lines += self.simple(st, cx)
        return lines + [f"return {self.to(k)}"]

    def effect_lines(self, eff, nxt, cx):
        if eff[0] == "put":
            s_, t = self.ex(eff[1], cx)
            ty = self.tyof(eff[1], cx["env"])
            self.msg(ty)
            return s_ + [f"return .put (.{ty} {t}) {self.state(nxt)}"]
        if eff[0] == "get":
            _, x, ty = eff
            self.msg(ty)
            self.bind(x, ty)
            return [f"return .get {self.msgs.index(ty)} (fun m => match m with",
                    f"  | .{ty} v => some {self.state(nxt, f'{{ l with {x} := v }}')}",
                    f"  | _ => none)"]
        if eff[0] == "spawn":
            _, f, args = eff
            if f not in self.machines:
                raise Refused(f"spawn of {f}, not translated")
            d = self.fns[f]
            ss, sets = [], []
            for (p_, _), a in zip(d[2], args):
                s_, t = self.ex(a, cx)
                ss += s_
                sets.append(f"{p_} := {t}")
            start = f"(.{f} .p0 {{ (default : {f}L) with {', '.join(sets)} }})"
            return ss + [f"return .spawn {start} {self.state(nxt)}"]
        raise Refused(f"effect {eff[0]}")

    def state(self, k, l="l"):
        """The thread at `k`; after its last effect, at a point that only returns."""
        if k is None:
            if self.exit_pt is None:
                self.exit_pt = self.new_point(lambda _: ["return .exit"])
            k = self.exit_pt
        return f"(.{self.m} .{k} {l})"

    def inline_call(self, eff, rest, k, loops, cx):
        _, f, args = eff
        d = self.fns[f]
        if any(isinstance(x, tuple) and x[0] == "return" for x in d[4]):
            raise Refused(f"inlined {f} returns early")
        ren = {p_: f"{f}_{p_}" for p_, _ in d[2]}

        def names_bound(x, out):
            if isinstance(x, tuple):
                if x and x[0] in ("let", "var"):
                    out.update(x[1])
                for y in x:
                    names_bound(y, out)
            elif isinstance(x, list):
                for y in x:
                    names_bound(y, out)
        bound = set()
        names_bound(d[4], bound)
        ren.update({n: f"{f}_{n}" for n in bound})

        def rn(x):
            if isinstance(x, tuple):
                if x and x[0] == "name" and x[1] in ren:
                    return ("name", ren[x[1]])
                if x and x[0] in ("let", "var"):
                    return (x[0], [ren.get(n, n) for n in x[1]], x[2], rn(x[3]))
                return tuple(rn(y) for y in x)
            if isinstance(x, list):
                return [rn(y) for y in x]
            return x
        binds = []
        for (p_, t), a in zip(d[2], args):
            t = t[1] if isinstance(t, tuple) and t[0] == "ref" else t
            binds.append(("let", [ren[p_]], t, a))
        return self.gen(binds + rn(d[4]) + rest, k, loops, cx)

    # -- a machine
    def machine(self, f):
        d = self.fns[f]
        self.m, self.points, self.locals, self.exit_pt = f, [], {}, None
        for p_, t in d[2]:
            self.bind(p_, t)
        cx = {"ref": None, "ref_ty": None, "env": self.locals, "machine": True}
        self.n = 0
        self.points.append(["p0", None])
        self.points[0][1] = self.gen(d[4], None, None, cx)
        fields = "\n".join(f"  {n} : {self.ty(t)}" for n, t in self.locals.items())
        out = [f"structure {f}L where\n{fields}\n  deriving DecidableEq, Repr, Inhabited", ""]
        out.append(f"inductive {f}Pc where\n" + "\n".join(f"  | {n}" for n, _ in self.points) +
                   "\n  deriving DecidableEq, Repr")
        return out, [(n, code) for n, code in self.points]

    def module_threads(self, ns, own):
        parts = ["import Supervisor.Core", "",
                 "/-! Generated by tools/goose2lean.py from `goose --dump src/shell.goose`; do not edit. -/", "",
                 "set_option linter.unusedVariables false", "", f"namespace {ns}", "open GooseRt Core", ""]
        for d in self.sel:
            if d[1] in own and d[0] != "fn":
                parts += [self.decl_lean(d), ""]
        for d in self.sel:
            if d[1] in own and d[0] == "fn" and d[1] not in self.machines and d[1] not in self.inline:
                parts += [self.fn_lean(d), ""]
        machines = {}
        for f in self.machines:
            decls, pts = self.machine(f)
            machines[f] = pts
            parts += decls + [""]
        parts.append("inductive Msg where\n" + "\n".join(f"  | {t} (x : {t})" for t in self.msgs) +
                     "\n  deriving DecidableEq, Repr")
        parts += ["", "/-- The queue a message goes to: one per type. -/",
                  "def Msg.q : Msg → Nat\n" + "\n".join(f"  | .{t} _ => {i}" for i, t in enumerate(self.msgs)), ""]
        parts.append("/-- A running thread: which function, at which point, with which locals. -/")
        parts.append("inductive St where\n" + "\n".join(f"  | {f} (pc : {f}Pc) (l : {f}L)" for f in self.machines))
        parts.append("")
        for f, pts in machines.items():
            arms = []
            for n, code in pts:
                body = "\n".join("    " + x for x in "\n".join(code).split("\n"))
                arms.append(f"  | .{n}, l => do\n    let mut l := l\n{body}")
            parts.append(f"def {f}_at : {f}Pc → {f}L → Option (Act St Msg)\n" + "\n".join(arms))
            parts.append("")
        parts.append("/-- A thread's next atomic action. -/")
        parts.append("def prog : St → Option (Act St Msg)\n" +
                     "\n".join(f"  | .{f} pc l => {f}_at pc l" for f in self.machines))
        parts += ["", f"end {ns}"]
        return "\n".join(parts) + "\n"

def main(argv):
    """goose2lean.py <dump> <decl>...                         -> namespace Core
       goose2lean.py <dump> --threads <machines> <inline> <own> <decl>...  -> namespace Threads
    (<machines>, <inline>, <own>: comma-separated; <decl>: everything they use)"""
    src = open(argv[1]).read() if argv[1] != "-" else sys.stdin.read()
    p = Parser(tokens(src))
    decls = p.decls()
    if argv[2:3] == ["--threads"]:
        machines, inline, own = (x.split(",") for x in argv[3:6])
        t = Th(decls, argv[6:], p.threads, machines, inline)
        sys.stdout.write(t.module_threads("Threads", set(own) | set(machines)))
        return
    sys.stdout.write(Tr(decls, argv[2:]).module("Core"))


if __name__ == "__main__":
    try:
        main(sys.argv)
    except Refused as err:
        sys.exit(f"goose2lean: refused: {err}")
