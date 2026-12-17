#!/usr/bin/env python3
"""Translate a Quint module's JSON IR (`quint compile --target=json`) into a
shallow Lean 4 embedding, for the fragment spec/supervisor.qnt uses. Anything
outside the fragment is refused, not approximated.

  python3 tools/qnt2lean.py <ir.json | -> <module> <root-op>... > Quint.lean

Representation (the translator's semantics, stated once):
  int -> Int; bool -> Prop (classical decidability);
  a sum type -> an inductive; variant/matchVariant -> constructor/match;
  a const Set[int] -> `List Int` (a field of `Consts`; assumed duplicate-free);
  a var Set[int] -> `Int → Prop`; Set() / union / exclude / contains on it pointwise;
  filter over a const -> List.filter; size only of such a list (its length);
  forall over a const -> bounded ∀; mapBy -> a total function, set/get -> update/apply
  (maps are total: Quint's domain errors are not modelled; the spec guards every
  get/set by WORKERS.contains);
  an action -> a relation on (s, s'): actionAll -> ∧, actionAny -> ∨,
  assign(x, e) -> s'.x = e, nondet x = oneOf(C) in A -> ∃ x ∈ C, A.
"""
import json
import sys
from pathlib import Path

BIN = {"iadd": "+", "isub": "-", "igte": "≥", "igt": ">", "ilte": "≤", "ilt": "<", "eq": "="}


class Refused(Exception):
    pass


def bound(name: str) -> str:
    """A Quint-bound name, kept apart from the translator's own `c`, `s`, `s'`, `y`."""
    return "q_" + name


class Tr:
    def __init__(self, module: dict):
        self.decls = {d["name"]: d for d in module["declarations"] if "name" in d}
        self.consts = [n for n, d in self.decls.items() if d["kind"] == "const"]
        self.vars = {n: d for n, d in self.decls.items() if d["kind"] == "var"}
        self.sums = {n: d for n, d in self.decls.items() if d["kind"] == "typedef" and d["type"]["kind"] == "sum"}
        self.ctor = {f["fieldName"]: n for n, d in self.sums.items() for f in d["type"]["fields"]["fields"]}

    # ---- types ----------------------------------------------------------------
    def ty(self, t: dict) -> str:
        k = t["kind"]
        if k == "int":
            return "Int"
        if k == "bool":
            return "Prop"
        if k == "const" and t["name"] in self.sums:
            return t["name"]
        if k == "sum":
            names = [f["fieldName"] for f in t["fields"]["fields"]]
            for n, d in self.sums.items():
                if [f["fieldName"] for f in d["type"]["fields"]["fields"]] == names:
                    return n
        if k == "set" and t["elem"]["kind"] == "int":
            return "Int → Prop"
        if k == "fun":
            return f"{self.ty(t['arg'])} → {self.ty(t['res'])}"
        raise Refused(f"type {k}")

    # ---- expressions ----------------------------------------------------------
    def is_list(self, e: dict) -> bool:
        """A constant set, a filter of one, or a definition whose body is either."""
        if e["kind"] == "name":
            return e["name"] in self.consts
        if e["kind"] != "app":
            return False
        if e["opcode"] == "filter":
            return self.is_list(e["args"][0])
        d = self.decls.get(e["opcode"])
        if d and d["kind"] == "def":
            body = d["expr"]["expr"] if d["expr"]["kind"] == "lambda" else d["expr"]
            return self.is_list(body)
        return False

    def lam(self, e: dict) -> tuple[list[str], dict]:
        if e["kind"] != "lambda":
            raise Refused("expected a lambda")
        return [bound(p["name"]) for p in e["params"]], e["expr"]

    def ex(self, e: dict, primed: bool = False) -> str:
        k = e["kind"]
        if k == "int":
            return f"({e['value']} : Int)"
        if k == "bool":
            return "True" if e["value"] else "False"
        if k == "name":
            n = e["name"]
            if n in self.consts:
                return f"c.{n}"
            if n in self.vars:
                return f"s.{n}"
            if n in self.decls and self.decls[n]["kind"] == "def":
                return f"({n} c s)"
            return bound(n)
        if k == "let":
            od = e["opdef"]
            x = od["expr"]
            if x["kind"] == "app" and x["opcode"] == "oneOf" and self.is_list(x["args"][0]):
                v = bound(od["name"])
                return f"(∃ {v}, {v} ∈ {self.ex(x['args'][0])} ∧ {self.ex(e['expr'], primed)})"
            raise Refused("let other than nondet oneOf")
        if k != "app":
            raise Refused(f"expression kind {k}")
        op, a = e["opcode"], e["args"]
        x = lambda i: self.ex(a[i], primed)
        if op in self.decls and self.decls[op]["kind"] == "def":
            d = self.decls[op]
            pre = "c s s'" if d["qualifier"] == "action" else "c s"
            return "(" + " ".join([op, pre, *(x(i) for i in range(len(a)))]) + ")"
        if op in BIN:
            return f"({x(0)} {BIN[op]} {x(1)})"
        if op == "iuminus":
            return f"(-{x(0)})"
        if op in ("and", "actionAll"):
            return "(" + " ∧ ".join(x(i) for i in range(len(a))) + ")" if a else "True"
        if op == "actionAny":
            return "(" + " ∨ ".join(x(i) for i in range(len(a))) + ")" if a else "False"
        if op == "not":
            return f"(¬{x(0)})"
        if op == "ite":
            return f"(if {x(0)} then {x(1)} else {x(2)})"
        if op == "assign":
            if a[0]["kind"] != "name" or a[0]["name"] not in self.vars:
                raise Refused("assign to a non-variable")
            return f"(s'.{a[0]['name']} = {x(1)})"
        if op == "Set":
            if not a:
                return "(fun _ => False)"
            return "(fun y => " + " ∨ ".join(f"y = {x(i)}" for i in range(len(a))) + ")"
        if op == "union":
            return f"(fun y => {x(0)} y ∨ {x(1)} y)"
        if op == "exclude":
            return f"(fun y => {x(0)} y ∧ ¬{x(1)} y)"
        if op == "contains":
            return f"({x(1)} ∈ {x(0)})" if self.is_list(a[0]) else f"({x(0)} {x(1)})"
        if op == "filter":
            if not self.is_list(a[0]):
                raise Refused("filter over a non-constant set")
            (v,), body = self.lam(a[1])
            return f"({x(0)}.filter (fun {v} => decide {self.ex(body, primed)}))"
        if op == "size":
            if not self.is_list(a[0]):
                raise Refused("size of a non-constant set")
            return f"(({x(0)}).length : Int)"
        if op == "forall":
            if not self.is_list(a[0]):
                raise Refused("forall over a non-constant set")
            (v,), body = self.lam(a[1])
            return f"(∀ {v} ∈ {x(0)}, {self.ex(body, primed)})"
        if op == "mapBy":
            (v,), body = self.lam(a[1])
            return f"(fun {v} => {self.ex(body, primed)})"
        if op == "get":
            return f"({x(0)} {x(1)})"
        if op == "set":
            return f"(fun y => if y = {x(1)} then {x(2)} else {x(0)} y)"
        if op == "variant":
            label = a[0]["value"]
            arg = a[1]
            unit = arg["kind"] == "app" and arg["opcode"] == "Tup" and not arg["args"]
            return f"{self.ctor[label]}.{label}" if unit else f"({self.ctor[label]}.{label} {x(1)})"
        if op == "matchVariant":
            arms = []
            for i in range(1, len(a), 2):
                label = a[i]["value"]
                (v,), body = self.lam(a[i + 1])
                pat = "_" if label == "_" else f".{label}" + ("" if self.unit_ctor(label) else f" {v}")
                arms.append(f"| {pat} => {self.ex(body, primed)}")
            return f"(match {x(0)} with " + " ".join(arms) + ")"
        raise Refused(f"operator {op}")

    def unit_ctor(self, label: str) -> bool:
        for f in self.sums[self.ctor[label]]["type"]["fields"]["fields"]:
            if f["fieldName"] == label:
                return f["fieldType"]["kind"] == "tup" and not f["fieldType"]["fields"]["fields"]
        raise Refused(f"constructor {label}")

    # ---- declarations ---------------------------------------------------------
    def deps(self, roots: list[str]) -> list[str]:
        order, seen = [], set()

        def walk(e):
            if e["kind"] == "app":
                if e["opcode"] in self.decls and e["opcode"] not in seen:
                    visit(e["opcode"])
                for y in e["args"]:
                    walk(y)
            elif e["kind"] == "name" and e["name"] in self.decls and e["name"] not in seen:
                visit(e["name"])
            elif e["kind"] == "lambda":
                walk(e["expr"])
            elif e["kind"] == "let":
                walk(e["opdef"]["expr"]); walk(e["expr"])

        def visit(n):
            seen.add(n)
            if self.decls[n]["kind"] == "def":
                walk(self.decls[n]["expr"])
                order.append(n)

        for r in roots:
            visit(r)
        return order

    def decl(self, n: str) -> str:
        d = self.decls[n]
        e, params = d["expr"], []
        if e["kind"] == "lambda":
            params, e = [bound(p["name"]) for p in e["params"]], e["expr"]
        ann = d.get("typeAnnotation")
        tys = [self.ty(t) for t in ann["args"]] if ann and ann["kind"] == "oper" else ["_"] * len(params)
        binders = "".join(f" ({p} : {t})" for p, t in zip(params, tys))
        if d["qualifier"] == "action":
            return f"def {n} (c : Consts) (s s' : QState){binders} : Prop :=\n  {self.ex(e)}"
        return f"def {n} (c : Consts) (s : QState){binders} :=\n  {self.ex(e)}"

    def module(self, ns: str, roots: list[str]) -> str:
        out = [f"/-! Generated by tools/qnt2lean.py from the Quint IR of `{ns}`. Do not edit. -/",
               "", "set_option linter.unusedVariables false", "", f"namespace Quint.{ns}", "", "open Classical", "", "noncomputable section", ""]
        for n, d in self.sums.items():
            out.append(f"inductive {n} where")
            for f in d["type"]["fields"]["fields"]:
                arg = "" if self.unit_ctor(f["fieldName"]) else f" (v : {self.ty(f['fieldType'])})"
                out.append(f"  | {f['fieldName']}{arg}")
            out.append("  deriving DecidableEq, Repr\n")
        out.append("structure Consts where")
        out += [f"  {n} : List Int" for n in self.consts]
        out.append("")
        out.append("structure QState where")
        out += [f"  {n} : {self.ty(d['typeAnnotation'])}" for n, d in self.vars.items()]
        out.append("")
        for n in self.deps(roots):
            if self.decls[n]["kind"] == "def":
                out += [self.decl(n), ""]
        out += ["end", "", f"end Quint.{ns}"]
        return "\n".join(out) + "\n"


def main() -> int:
    ir, name, *roots = sys.argv[1:]
    data = json.load(sys.stdin) if ir == "-" else json.loads(Path(ir).read_text())
    module = next(m for m in data["modules"] if m["name"] == name)
    try:
        sys.stdout.write(Tr(module).module(name, roots))
    except Refused as r:
        print(f"qnt2lean: outside the supported fragment: {r}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
