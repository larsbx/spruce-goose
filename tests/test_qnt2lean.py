"""The Quint-to-Lean translator: what it emits, and what it refuses."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import qnt2lean as Q  # noqa: E402

INT = {"kind": "int"}
SET = {"kind": "set", "elem": INT}


def name(n):
    return {"kind": "name", "name": n}


def app(op, *args):
    return {"kind": "app", "opcode": op, "args": list(args)}


def module(*decls):
    base = [{"kind": "const", "name": "C", "typeAnnotation": SET},
            {"kind": "var", "name": "x", "typeAnnotation": SET}]
    return {"name": "m", "declarations": base + list(decls)}


def define(n, expr, qualifier="def"):
    return {"kind": "def", "name": n, "qualifier": qualifier, "expr": expr}


def lam(p, body):
    return {"kind": "lambda", "params": [{"name": p}], "expr": body}


class Translate(unittest.TestCase):
    def tr(self, *decls, roots=("d",)):
        return Q.Tr(module(*decls)).module("m", list(roots))

    def test_action_is_a_relation_on_s_and_primed_s(self):
        out = self.tr(define("d", app("actionAll", app("contains", name("C"), {"kind": "int", "value": 1}),
                                      app("assign", name("x"), app("union", name("x"), app("Set", {"kind": "int", "value": 1})))),
                             "action"))
        self.assertIn("def d (c : Consts) (s s' : QState) : Prop :=", out)
        self.assertIn("((1 : Int) ∈ c.C)", out)
        self.assertIn("(s'.x = (fun y => s.x y ∨ (fun y => y = (1 : Int)) y))", out)

    def test_bound_names_cannot_capture_the_translators_own(self):
        out = self.tr(define("d", lam("s", app("contains", name("x"), name("s")))))
        self.assertIn("def d (c : Consts) (s : QState) (q_s : _) :=", out)
        self.assertIn("(s.x q_s)", out)

    def test_size_only_of_a_constant_set(self):
        out = self.tr(define("d", app("size", app("filter", name("C"), lam("v", app("contains", name("x"), name("v")))))))
        self.assertIn("(((c.C.filter (fun q_v => decide (s.x q_v)))).length : Int)", out)
        with self.assertRaisesRegex(Q.Refused, "size of a non-constant set"):
            self.tr(define("d", app("size", name("x"))))

    def test_unknown_operators_are_refused(self):
        with self.assertRaisesRegex(Q.Refused, "operator powerset"):
            self.tr(define("d", app("powerset", name("C"))))

    def test_only_nondet_oneOf_lets(self):
        let = {"kind": "let", "opdef": {"name": "v", "expr": {"kind": "int", "value": 0}}, "expr": name("v")}
        with self.assertRaisesRegex(Q.Refused, "let other than nondet oneOf"):
            self.tr(define("d", let))


if __name__ == "__main__":
    unittest.main()
