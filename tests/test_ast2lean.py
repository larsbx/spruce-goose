"""The optimized-AST printer: what it emits, and what it refuses."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import ast2lean as A  # noqa: E402

VARS = [{"id": 1, "type": "S&"}, {"id": 2, "type": "i32"}]
SPECS = [{"id": 7, "name": "f", "file": "x.goose", "params": [1, 2]}]


def pr():
    return A.Printer({"vars": VARS, "specs": SPECS})


def var(i, t):
    return {"k": "Ident", "var": i, "t": t}


def lit(v, t="i32"):
    return {"k": "IntLit", "v": v, "uns": False, "t": t}


class Print(unittest.TestCase):
    def test_arithmetic_carries_its_width_comparison_none(self):
        p = pr()
        self.assertEqual(p.e({"k": "Binary", "op": "+", "a": var(2, "i32"), "b": lit(1), "t": "i32"}),
                         "(.bin .add 32 (.var 2) (.lit (.int (1 : Int))))")
        self.assertEqual(p.e({"k": "Binary", "op": "<", "a": var(2, "i32"), "b": lit(4), "t": "bool"}),
                         "(.bin .lt 0 (.var 2) (.lit (.int (4 : Int))))")

    def test_bounds_check_follows_bce(self):
        idx = {"k": "Index", "obj": var(1, "S&"), "idx": var(2, "i32"), "t": "i32"}
        self.assertTrue(pr().e({**idx, "nobc": False}).endswith(" true)"))
        self.assertTrue(pr().e({**idx, "nobc": True}).endswith(" false)"))

    def test_reference_argument_stays_a_reference(self):
        call = {"k": "Call", "builtin": None, "fnval": False, "dispatch": None, "spec": 7,
                "args": [var(1, "S&"), var(1, "S&")], "t": "bool"}
        self.assertEqual(pr().e(call), "(.call 7 [(.var 1), (.val (.var 1))])")

    def test_loop_body_is_named(self):
        p = pr()
        p.prefix = "sp7"
        loop = {"k": "ForLoop", "byref": False, "ivar": None, "var": 3, "iter": var(2, "i32"),
                "body": {"k": "Continue"}}
        self.assertEqual(p.e(loop), "(.forN 3 (.var 2) sp7_b0)")
        self.assertEqual(p.bodies, [("sp7_b0", ".cont")])

    def test_refusals(self):
        for n in ({"k": "Binary", "op": "/", "a": lit(1), "b": lit(1), "t": "i32"},
                  {"k": "IntLit", "v": 1, "uns": True, "t": "u32"},
                  {"k": "Assign", "op": "+=", "lval": var(2, "i32"), "rhs": lit(1)},
                  {"k": "Lambda"},
                  {"k": "Block", "unsupported": True}):
            with self.assertRaises(A.Refused):
                pr().e(n)


class Inlined(unittest.TestCase):
    """`--inline`: a block the optimizer left inside another function, printed on its own."""

    def doc(self, *stmts, spec=6, host=1):
        block = {"k": "InlineBlock", "spec": spec, "fn": "g", "t": "i32",
                 "body": {"k": "Block", "stmts": [{"k": "VarDecl", "defs": [3], "inits": [var(2, "i32")]}, *stmts],
                          "tail": var(3, "i32")}}
        return {"vars": [*VARS, {"id": 3, "type": "i32"}],
                "specs": [{"id": 0, "name": "main", "file": "m.goose", "params": [],
                           "body": {"k": "Block", "stmts": [block] * host, "tail": None}}, *SPECS]}

    def test_parameters_are_the_variables_read_from_the_host(self):
        s = A.inlined(self.doc(), "main", "g")
        self.assertEqual((s["id"], s["params"], s["file"], s["body"]["k"]), (6, [2], "m.goose", "InlineBlock"))

    def test_refusals(self):
        write = {"k": "Assign", "op": "=", "lval": var(2, "i32"), "rhs": lit(1)}
        borrow = {"k": "Unary", "op": "&", "a": var(2, "i32"), "t": "i32&"}
        for doc in (self.doc(host=0), self.doc(host=2),          # not exactly one copy
                    self.doc(spec=7),                            # also emitted on its own
                    self.doc(var(1, "S&")),                      # reads a reference
                    self.doc(write), self.doc(borrow)):          # could change the host
            with self.assertRaises(A.Refused):
                A.inlined(doc, "main", "g")


if __name__ == "__main__":
    unittest.main()
