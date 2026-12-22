import sys
import subprocess
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import spruce  # noqa: E402

T = spruce.Trace(2, 3, ((0, -1, 2, 1), (1, 0, 2, 1)),
                 ((0, 0, -1, -1, 0, 0, 0), (0, 0, -1, -1, 0, 0, 1), (0, 0, 2, -1, 0, 0, 2)))


class Wire(unittest.TestCase):
    def test_uleb(self):
        self.assertEqual(spruce.uleb(0), b"\x00")
        self.assertEqual(spruce.uleb(24), b"\x18")
        self.assertEqual(spruce.uleb(300), b"\xac\x02")

    def test_roundtrip(self):
        self.assertEqual(spruce.decode(spruce.encode(T)), T)

    def test_goose_layout(self):
        # The bytes Goose's to_bytes produced for [Rec{1,-2,300}, Rec{4,5,6}]
        # (3 x i32, little-endian, ULEB byte-count prefix), observed at the pin.
        goose = bytes.fromhex("1801000000feffffff2c010000040000000500000006000000")
        body, end = spruce.unframe(goose, 0)
        self.assertEqual(end, len(goose))
        self.assertEqual(spruce.i32s(body), (1, -2, 300, 4, 5, 6))

    def test_rejects_corruption(self):
        b = spruce.encode(T)
        for bad in (b[:-1], b + b"\x00", b"\x00" + b, b[:3]):
            with self.assertRaises(ValueError):
                spruce.decode(bad)

    def test_state_count(self):
        with self.assertRaises(ValueError):
            spruce.decode(spruce.encode(spruce.Trace(2, 3, T.steps, T.states[:2])))


class Itf(unittest.TestCase):
    def test_actions_and_picks(self):
        some = lambda n: {"tag": "Some", "value": {"#bigint": str(n)}}
        idle = {"tag": "Idle", "value": {"#tup": []}}
        itf = {"vars": ["m::supervisor::slot"], "states": [
            {"m::supervisor::slot": {"#map": [[{"#bigint": "0"}, idle], [{"#bigint": "1"}, idle]]}},
            {"mbt::actionTaken": "Submit", "mbt::nondetPicks": {"w": some(1), "j": some(2)}},
            {"mbt::actionTaken": "Crash", "mbt::nondetPicks": {"w": some(0), "j": some(0)}},
        ]}
        t = spruce.from_itf(itf, jobs=3)
        self.assertEqual((t.workers, t.jobs), (2, 3))
        self.assertEqual(t.steps, ((0, 1, 2, 1), (3, 0, 0, 1)))
        p = spruce.from_itf(itf, jobs=3, probes=2, seed=9)
        self.assertEqual(len(p.steps), 2 + 3 * 2)
        self.assertEqual(p.steps[2], (0, 1, 2, 1))
        self.assertEqual(p, spruce.from_itf(itf, jobs=3, probes=2, seed=9))       # deterministic
        for kind, w, j, _ in p.steps[:2]:
            self.assertTrue(spruce.PROBE <= kind < spruce.PROBE + 5 and -1 <= w <= 2 and -1 <= j <= 3)


class Quint(unittest.TestCase):
    def test_replay_module(self):
        q = spruce.to_quint(T, "../spec/supervisor")
        self.assertIn('import supervisor(WORKERS = Set(0, 1), JOBS = Set(0, 1, 2)).* from "../spec/supervisor"', q)
        self.assertIn("then(expect(init, alpha == [0, 0, -1, -1, 0, 0, 0] and inv), "
                      "then(expect(Submit(2), alpha == [0, 0, -1, -1, 0, 0, 1] and inv), "
                      "expect(Take(0, 2), alpha == [0, 0, 2, -1, 0, 0, 2] and inv)))", q)

    def test_live_replay_adds_fairness_obligations(self):
        q = spruce.to_quint(T, "../spec/supervisor", live=True)
        self.assertIn("expect(init, alpha == [0, 0, -1, -1, 0, 0, 0] and inv and not(takeEnabled))", q)
        self.assertIn("expect(Submit(2), alpha == [0, 0, -1, -1, 0, 0, 1] and inv), ", q)  # a Take follows
        self.assertIn("expect(Take(0, 2), alpha == [0, 0, 2, -1, 0, 0, 2] and inv and not(takeEnabled) "
                      "and settled)", q)
        self.assertNotIn("takeEnabled", spruce.to_quint(T, "../spec/supervisor"))

    def test_probes_attach_to_previous_state(self):
        p = spruce.PROBE
        t = spruce.Trace(2, 3, ((p + 1, 0, 2, 0), (0, -1, 2, 1), (p + 0, -1, 2, 0), (p + 1, 1, 2, 1)),
                         (T.states[0], T.states[0], T.states[1], T.states[1], T.states[1]))
        q = spruce.to_quint(t, "../spec/supervisor")
        self.assertIn("expect(init, alpha == [0, 0, -1, -1, 0, 0, 0] and inv and not(canTake(0, 2)))", q)
        self.assertIn("expect(Submit(2), alpha == [0, 0, -1, -1, 0, 0, 1] and inv "
                      "and not(canSubmit(2)) and canTake(1, 2))", q)

    def test_refused_probe_is_an_answer(self):
        t = spruce.Trace(2, 3, ((spruce.PROBE + 3, 0, -1, 0),), (T.states[0], T.states[0]))
        self.assertIn("not(canCrash(0))", spruce.to_quint(t, "../spec/supervisor"))

    def test_balanced_depth(self):
        runs = [f"r{i}" for i in range(1000)]
        tree = spruce.balanced(runs)
        depth = max_depth = 0
        for c in tree:
            depth += (c == "(") - (c == ")")
            max_depth = max(max_depth, depth)
        self.assertLessEqual(max_depth, 10)
        self.assertEqual([x.strip("then(), ") for x in tree.split(", ")][:2], ["r0", "r1"])

    def test_refused_step_is_not_a_behavior(self):
        bad = spruce.Trace(2, 3, ((0, -1, 2, 0),), T.states[:2])
        with self.assertRaisesRegex(ValueError, "refused"):
            spruce.to_quint(bad, "../spec/supervisor")


class Partial(unittest.TestCase):
    def test_observer_view_drops_hidden_events_and_states(self):
        p = spruce.PROBE
        t = spruce.Trace(2, 3, ((0, -1, 1, 1), (1, 0, 1, 1), (p + 2, 0, 1, 0), (3, 0, -1, 1),
                                (4, 0, -1, 1), (1, 1, 1, 1), (2, 1, 1, 1)), ())
        self.assertEqual(spruce.observe(t), [(3, 0, -1), (2, 1, 1)])

    def test_module_shape(self):
        q = spruce.to_partial([(3, 0, -1), (2, 1, 1)], 2, 3, "../spec/supervisor")
        self.assertIn("pure val OBS: List[(int, int, int)] = [(3, 0, -1), (2, 1, 1)]", q)
        self.assertIn("all { primed, expected(2, w, j), Complete(w, j), idx' = idx + 1 }", q)
        self.assertIn("all { primed, focus(w), Take(w, j), idx' = idx }", q)

    def test_canonical_order(self):
        T = lambda *steps: spruce.Trace(2, 2, tuple((k, w, j, 1) for k, w, j in steps), ())
        self.assertTrue(spruce.canonical(T((0, -1, 0), (0, -1, 1), (1, 0, 0), (2, 0, 0), (1, 1, 1), (3, 1, -1))))
        self.assertFalse(spruce.canonical(T((0, -1, 0), (1, 0, 0), (0, -1, 1), (2, 0, 0))))   # late Submit
        self.assertFalse(spruce.canonical(T((0, -1, 0), (0, -1, 1), (1, 0, 0), (1, 1, 1),
                                            (2, 1, 1), (2, 0, 0))))                     # early Take on 0
        self.assertFalse(spruce.canonical(T((0, -1, 0), (1, 0, 0))))                    # dangling Take

    def test_mutants(self):
        m = spruce.partial_mutants([(3, 0, -1), (2, 1, 1)], 2)
        self.assertEqual(m["completed-twice"][-1], (2, 1, 1))
        self.assertEqual(m["unknown-worker"][0], (2, 2, 1))


class Coverage(unittest.TestCase):
    def test_goals_parsed_from_spec(self):
        g = spruce.goals()
        self.assertIn("quiescent", g)
        self.assertEqual(len(g), len(set(g)))
        text = (spruce.SPEC / "coverage.qnt").read_text()
        for goal in g:
            self.assertIn(f"val {goal}: bool =", text)

class Tlc(unittest.TestCase):
    def verdict(self, code, out):
        real = spruce.quint
        spruce.quint = lambda *a, **k: subprocess.CompletedProcess(a, code, out, "")
        try:
            return spruce.tlc("x.qnt")[0]
        finally:
            spruce.quint = real

    def test_verdicts(self):
        self.assertTrue(self.verdict(1, "[violation] Found an issue (9ms).\nerror: found a counterexample"))
        self.assertFalse(self.verdict(0, "[ok] No violation found (9ms)."))
        self.assertIsNone(self.verdict(1, "error: Apalache JAR not found"))
        self.assertIsNone(self.verdict(0, "[violation] Found an issue"))       # inconsistent exit code


class Controls(unittest.TestCase):
    ROWS = ([(n, f"src/{f}", o, r) for n, f, o, r, _ in spruce.MUTANTS]
            + [(n, f"proof/{f}", o, r) for n, f, o, r, _ in spruce.LEAN_MUTANTS]
            + [*spruce.REFINEMENT_MUTANTS, *spruce.CORE_MUTANTS])

    def test_every_anchor_occurs_once_and_changes(self):
        for name, file, old, new in self.ROWS:
            with self.subTest(name):
                self.assertEqual((spruce.ROOT / file).read_text().count(old), 1)
                self.assertNotEqual(old, new)

    def test_names_are_distinct(self):          # each names its own work directory
        names = [r[0] for r in self.ROWS]
        self.assertEqual(len(names), len(set(names)))


class Witnesses(unittest.TestCase):
    def test_requires_structured_violation_and_trace(self):
        result = {"stage": "running", "errors": [], "status": "violation", "trace": [{}]}
        self.assertEqual(spruce.classify_witness(1, result), "violated")
        self.assertEqual(spruce.classify_witness(1, dict(result, trace=[])), "infrastructure-failure")
        self.assertEqual(spruce.classify_witness(1, dict(result, errors=[{"message": "unavailable"}])),
                         "infrastructure-failure")
        self.assertEqual(spruce.classify_witness(1, dict(result, stage="typechecking")),
                         "infrastructure-failure")
        self.assertEqual(spruce.classify_witness(124, result), "infrastructure-failure")
        self.assertEqual(spruce.classify_witness(0, dict(result, status="ok")), "not-violated")



if __name__ == "__main__":
    unittest.main()
