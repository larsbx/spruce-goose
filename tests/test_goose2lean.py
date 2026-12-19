"""The Goose-to-Lean translator: what it emits, and what it refuses."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import goose2lean as G  # noqa: E402

PRELUDE = """
struct S { a: i32[..4], n: i32, }
enum E { A, B { x: i32, }, }
enum F { C { y: i32, }, D { z: i32, }, }
"""


def tr(src, *names):
    return G.Tr(G.Parser(G.tokens(PRELUDE + src)).decls(), ["S", "E", "F", *names]).module("T")


class Translate(unittest.TestCase):
    def test_reference_parameter_is_the_state(self):
        out = tr("fn bump(s: S&) -> bool { s.n++; true }", "bump")
        self.assertIn("def bump : StateT S Option Bool := do", out)
        self.assertIn("← ckI 32 (s.n + (1 : Int))", out)
        self.assertRegex(out, r"set \(\{ s with n := t\d+ \} : S\)")

    def test_arithmetic_is_checked_at_its_width(self):
        out = tr("struct L { v: i64, } fn g(l: L&) -> bool { l.v = (l.v + 2); true }", "L", "g")
        self.assertIn("← ckI 64 (l.v + (2 : Int))", out)

    def test_push_is_checked_against_capacity(self):
        out = tr("fn p(s: S&) -> bool { s.a.push(3); true }", "p")
        self.assertIn("← pushc (4 : Int) s.a (3 : Int)", out)

    def test_field_of_the_reference_is_a_callee_state(self):
        out = tr("struct W { s: S, k: i32, } fn bump(s: S&) -> bool { s.n++; true } "
                 "fn g(w: W&) -> bool { bump(w.s) }", "W", "bump", "g")
        self.assertIn("def g : StateT W Option Bool := do", out)
        self.assertIn("StateT.lift ((bump).run t2.s)", out)
        self.assertIn("set ({ t2 with s := t3 } : W)", out)

    def test_a_field_of_a_local_is_not_a_callee_state(self):
        with self.assertRaises(G.Refused):
            tr("fn bump(s: S&) -> bool { s.n++; true } fn g(s: S&) -> bool { var t = s; bump(t.a) }", "bump", "g")

    def test_index_and_update_go_through_the_runtime(self):
        out = tr("fn f(s: S&, i: i32) -> i32 { s.a[i] = 1; s.a[i] }", "f")
        self.assertIn("← setAt s.a i (1 : Int)", out)
        self.assertIn("← idx s.a i", out)

    def test_and_short_circuits_around_effects(self):
        out = tr("fn f(s: S&, i: i32) -> bool { ((i >= 0) && (s.a[i] == 0)) }", "f")
        guard, read = out.index("if (decide (i ≥ (0 : Int))) then"), out.index("idx s.a i")
        self.assertLess(guard, read)

    def test_fielded_variant_carries_a_structure(self):
        out = tr("fn g(e: E) -> i32 { match e { B b => b.x, _ => 0, } }", "g")
        self.assertIn("structure E_B where\n  x : Int", out)
        self.assertIn("| B (x : E_B)", out)
        self.assertIn("| .B b =>", out)

    def test_overloads_get_a_dispatcher(self):
        out = tr("fn h(e: F.C) -> i32 { e.y } fn h(e: F.D) -> i32 { e.z }", "h")
        self.assertIn("def h : F → Option Int\n  | .C x => h_C x\n  | .D x => h_D x", out)

    def test_not_applies_to_the_whole_call(self):
        out = tr("fn z(x: i32) -> bool { (x == 0) } fn f(x: i32) -> bool { !z(x) }", "z", "f")
        self.assertIn("let t1 ← z x\n  pure (!t1)", out)

    def test_output_is_deterministic(self):
        src = "fn a() -> i32 { 1 } fn b() -> i32 { 2 } fn c() -> i32 { (b() + a()) }"
        self.assertEqual(len({tr(src, "a", "b", "c") for _ in range(5)}), 1)


class Refuse(unittest.TestCase):
    def refused(self, src, *names):
        with self.assertRaises(G.Refused):
            tr(src, *names)

    def test_division(self):
        self.refused("fn f(x: i32) -> i32 { (x / 2) }", "f")

    def test_recursion(self):
        self.refused("fn f(x: i32) -> i32 { f(x) }", "f")

    def test_another_reference(self):
        self.refused("fn f(s: S&, t: S&) { }", "f")

    def test_a_generic_function(self):
        self.refused("fn f<T>(x: T) -> T { x }", "f")

    def test_an_overload_on_a_unit_variant(self):
        self.refused("fn h(e: E.A) -> i32 { 1 } fn h(e: E.B) -> i32 { e.x }", "h")

    def test_an_undeclared_name(self):
        self.refused("fn f() -> i32 { y }", "f")


if __name__ == "__main__":
    unittest.main()
