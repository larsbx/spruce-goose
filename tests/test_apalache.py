import copy
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import fetch_apalache as fetch  # noqa: E402
import check_apalache as solver  # noqa: E402


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Installer(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.archive = self.base / "fixture.tgz"
        self.home = self.base / "quint"
        self.pin = fetch.load_pin()
        # Harmless miniature release, not software to execute. Exercise exactly
        # the same manifest and install logic without network or a JVM.
        self.data = {name: ("fixture: " + name).encode() for name in fetch.FILE_MODES}
        self.pin["files"] = {
            name: {"size": len(data), "sha256": digest(data), "mode": fetch.FILE_MODES[name]}
            for name, data in self.data.items()
        }
        self.make_archive()

    def make_archive(self, *, omit=None, extra=False, duplicate=False, directory_instead=None):
        with tarfile.open(self.archive, "w:gz", format=tarfile.USTAR_FORMAT) as tar:
            for name in ("apalache", "apalache/bin", "apalache/lib"):
                member = tarfile.TarInfo(name)
                member.type = tarfile.DIRTYPE
                tar.addfile(member)

            def add(name, data):
                member = tarfile.TarInfo("apalache/" + name)
                if name == directory_instead:
                    member.type = tarfile.DIRTYPE
                    tar.addfile(member)
                else:
                    member.size = len(data)
                    tar.addfile(member, io.BytesIO(data))

            for name, data in self.data.items():
                if name != omit:
                    add(name, data)
            if extra:
                add("NOTICE", b"ordinary extra file")
            if duplicate:
                add("LICENSE", self.data["LICENSE"])
        self.pin["archive_size"] = self.archive.stat().st_size
        self.pin["archive_sha256"] = digest(self.archive.read_bytes())

    @property
    def tree(self):
        return self.home / ("apalache-dist-" + self.pin["version"]) / "apalache"

    def install(self):
        return fetch.ensure_install(self.home, self.pin, archive=self.archive)

    def assert_refused(self, pattern):
        with self.assertRaisesRegex(fetch.InstallError, pattern):
            self.install()
        self.assertFalse(self.tree.exists())
        self.assertFalse(list(self.tree.parent.glob("verified-*")))

    def test_cold_then_warm_revalidates_all_files(self):
        launcher = self.install()
        self.assertEqual(launcher, self.tree / "bin/apalache-mc")
        self.assertEqual(launcher.read_bytes(), self.data["bin/apalache-mc"])
        self.assertEqual(launcher.stat().st_mode & 0o777, 0o755)
        with patch.object(fetch, "download", side_effect=AssertionError("warm cache must not download")):
            self.assertEqual(fetch.ensure_install(self.home, self.pin), launcher)
            self.assertEqual(fetch.ensure_install(self.home, self.pin, check_only=True), launcher)

    def test_cold_download_path_still_checks_pin(self):
        def download(archive, pin):
            archive.write_bytes(self.archive.read_bytes())
        with patch.object(fetch, "download", side_effect=download) as mock:
            fetch.ensure_install(self.home, self.pin)
        mock.assert_called_once()
        fetch.verify_tree(self.tree, self.pin)

    def test_offline_only_missing(self):
        with patch.object(fetch, "download", side_effect=AssertionError("must not download")):
            with self.assertRaisesRegex(fetch.InstallError, "missing"):
                fetch.ensure_install(self.home, self.pin, check_only=True)
        self.assertFalse(self.home.exists())

    def test_archive_hash_refused_before_extraction(self):
        self.pin["archive_sha256"] = "0" * 64
        with patch.object(fetch.tarfile, "open", side_effect=AssertionError("unverified bytes parsed")):
            self.assert_refused("archive hash mismatch")

    def test_archive_size_refused(self):
        self.pin["archive_size"] += 1
        self.assert_refused("archive size mismatch")

    def test_inner_file_hash_refused(self):
        self.pin["files"]["lib/apalache.jar"]["sha256"] = "0" * 64
        self.assert_refused("archive file hash mismatch")

    def test_extra_regular_file_refused(self):
        self.make_archive(extra=True)
        self.assert_refused("unexpected or duplicate")

    def test_duplicate_regular_file_refused(self):
        self.make_archive(duplicate=True)
        self.assert_refused("unexpected or duplicate")

    def test_missing_file_refused(self):
        self.make_archive(omit="LICENSE")
        self.assert_refused("incomplete release manifest")

    def test_wrong_file_type_refused(self):
        self.make_archive(directory_instead="LICENSE")
        self.assert_refused("invalid archive file type")

    def test_warm_cache_hash_mismatch_not_replaced(self):
        self.install()
        jar = self.tree / "lib/apalache.jar"
        original = jar.read_bytes()
        altered = bytes([original[0] ^ 1]) + original[1:]
        jar.write_bytes(altered)
        with patch.object(fetch, "download", side_effect=AssertionError("must refuse damaged cache")):
            with self.assertRaisesRegex(fetch.InstallError, "installed hash mismatch"):
                fetch.ensure_install(self.home, self.pin)
        self.assertEqual(jar.read_bytes(), altered)

    def test_warm_cache_extra_file_refused(self):
        self.install()
        (self.tree / "NOTICE").write_text("unexpected")
        with self.assertRaisesRegex(fetch.InstallError, "unexpected or missing installed entries"):
            fetch.ensure_install(self.home, self.pin, check_only=True)

    def test_warm_cache_nonregular_file_refused(self):
        launcher = self.install()
        fixture = self.base / "not-the-launcher"
        fixture.write_bytes(launcher.read_bytes())
        launcher.unlink()
        launcher.symlink_to(fixture)
        with self.assertRaisesRegex(fetch.InstallError, "not a plain installed file"):
            fetch.ensure_install(self.home, self.pin, check_only=True)

    def test_shared_writable_cache_refused(self):
        self.install()
        self.tree.chmod(0o777)
        with self.assertRaisesRegex(fetch.InstallError, "not group/world-writable"):
            fetch.ensure_install(self.home, self.pin, check_only=True)
        self.tree.chmod(0o700)

    def test_concurrent_cold_installs_publish_one_verified_tree(self):
        with ThreadPoolExecutor(max_workers=2) as workers:
            results = list(workers.map(lambda _: self.install(), range(2)))
        self.assertEqual(results[0], results[1])
        fetch.verify_tree(self.tree, self.pin)
        self.assertFalse(list(self.tree.parent.glob("verified-*")))

    def test_quint_package_and_default_pin_must_match(self):
        spec = self.base / "spec"
        package = spec / "node_modules/@informalsystems/quint"
        (package / "dist/src").mkdir(parents=True)
        (spec / "package.json").write_text(json.dumps({"dependencies": {"@informalsystems/quint": self.pin["quint_version"]}}))
        (spec / "package-lock.json").write_text(json.dumps({"packages": {
            "node_modules/@informalsystems/quint": {"version": self.pin["quint_version"]}
        }}))
        (package / "package.json").write_text(json.dumps({"version": self.pin["quint_version"]}))
        default = package / "dist/src/apalache.js"
        default.write_text(f"exports.DEFAULT_APALACHE_VERSION_TAG = '{self.pin['version']}';\n")
        fetch.check_quint(self.pin, spec)
        default.write_text("exports.DEFAULT_APALACHE_VERSION_TAG = '0.0.0';\n")
        with self.assertRaisesRegex(fetch.InstallError, "default Apalache version"):
            fetch.check_quint(self.pin, spec)
        default.write_text(f"exports.DEFAULT_APALACHE_VERSION_TAG = '{self.pin['version']}';\n")
        (package / "package.json").write_text(json.dumps({"version": "0.0.0"}))
        with self.assertRaisesRegex(fetch.InstallError, "installed Quint version"):
            fetch.check_quint(self.pin, spec)


def bigint(i):
    return {"#bigint": str(i)}


def state(index, ready=(), held=None, down=False, submitted=(), crashes=0, restarts=0):
    def slot(w):
        if w == 0 and down:
            return {"tag": "Down", "value": {"tag": "UNIT"}}
        if w == 0 and held is not None:
            return {"tag": "Busy", "value": bigint(held)}
        return {"tag": "Idle", "value": {"tag": "UNIT"}}
    values = {"ready": {"#set": [bigint(j) for j in ready]},
              "slot": {"#map": [[bigint(w), slot(w)] for w in (0, 1)]},
              "done": {"#set": []}, "submitted": {"#set": [bigint(j) for j in submitted]},
              "crashes": bigint(crashes), "restarts": bigint(restarts)}
    return {"#meta": {"index": index}, **{"small::supervisor::" + k: v for k, v in values.items()}}


class SolverResults(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.trace = Path(self.temp.name) / "violation1.itf.json"
        self.case = solver.Case("test", "small", "partition", 3)
        self.success = ("".join(f"State {i}: state invariant 0 holds.     I@22:00:00\n" for i in range(4)) +
                        "The outcome is: NoError     I@22:00:00\n"
                        "Checker reports no error up to computation length 3     I@22:00:00\nEXITCODE: OK\n")
        self.violation = "State 3: state invariant 0 violated.     I@22:00:00\nThe outcome is: Error     I@22:00:00\nEXITCODE: ERROR (12)\n"
        self.states = [state(0), state(1, ready=(0,), submitted=(0,)),
                       state(2, held=0, submitted=(0,)),
                       state(3, down=True, submitted=(0,), crashes=1)]

    def write_trace(self, states):
        self.trace.write_text(json.dumps({"#meta": {"format": "ITF"},
                                         "vars": list(k for k in states[0] if k != "#meta"),
                                         "states": states}))

    def classify(self, code, log):
        return solver.classify(code, log, self.trace, self.case)[0]

    def test_completed_requested_bound(self):
        self.assertEqual(self.classify(0, self.success), solver.SAFE)

    def test_short_bound_or_bare_success_is_not_success(self):
        for log in ("EXITCODE: OK\n", self.success.replace("length 3", "length 2"),
                    self.success.replace("State 3: state invariant 0 holds.     I@22:00:00\n", "")):
            self.assertEqual(self.classify(0, log), solver.INFRA)

    def test_counterexample_with_fresh_falsifying_trace(self):
        self.write_trace(self.states)
        self.assertEqual(self.classify(12, self.violation), solver.COUNTEREXAMPLE)
        self.assertEqual(solver.classify(12, self.violation, self.trace, self.case)[2], 3)

    def test_counterexample_requires_trace_and_correct_exit(self):
        self.assertEqual(self.classify(12, self.violation), solver.INFRA)
        self.write_trace(self.states)
        for code in (0, 1, 124, 255, -9):
            self.assertEqual(self.classify(code, self.violation), solver.INFRA)

    def test_counterexample_must_actually_falsify_invariant(self):
        states = copy.deepcopy(self.states)
        states[-1] = state(3, ready=(0,), down=True, submitted=(0,), crashes=1)
        self.write_trace(states)
        self.assertEqual(self.classify(12, self.violation), solver.INFRA)

    def test_truncated_or_invalid_trace_is_infrastructure(self):
        self.write_trace(self.states[:-1])
        self.assertEqual(self.classify(12, self.violation), solver.INFRA)
        self.trace.write_text("{")
        self.assertEqual(self.classify(12, self.violation), solver.INFRA)

    def test_deadlock_or_invalid_config_is_not_counterexample(self):
        self.assertEqual(self.classify(12, self.violation.replace("outcome is: Error", "outcome is: Deadlock")), solver.INFRA)
        self.assertEqual(self.classify(255, "Configuration error\nEXITCODE: ERROR (255)\n"), solver.INFRA)

    def test_actual_smt_timeout_can_exit_zero_and_claim_no_error(self):
        timed_out = self.success.replace("NoError", "SmtTimeout")
        self.assertEqual(self.classify(0, timed_out), solver.INFRA)
        self.assertEqual(self.classify(0, "State 3: state invariant 0 => TIMEOUT. Assuming it holds true.\n" +
                                      self.success), solver.INFRA)

    def test_no_counterexample_with_a_trace_is_untrusted(self):
        self.write_trace(self.states)
        self.assertEqual(self.classify(0, self.success), solver.INFRA)

    def test_compilation_binding_and_domain(self):
        def name(n):
            return {"kind": "name", "name": n}

        def decl(n, q, expr):
            return {"kind": "def", "name": n, "qualifier": q, "expr": expr}

        def number_set(n):
            return {"kind": "app", "opcode": "Set", "args": [{"kind": "int", "value": i} for i in range(n)]}

        prefix = "small::supervisor::"
        declarations = [
            decl("q::init", "action", name(prefix + "init")),
            decl("q::step", "action", name(prefix + "step")),
            decl("q::inv", "val", {"kind": "app", "opcode": "and", "args": [name(prefix + "partition")]}),
            decl(prefix + "WORKERS", "pureval", number_set(2)), decl(prefix + "JOBS", "pureval", number_set(3)),
        ]
        ir = {"stage": "compiling", "main": "small", "errors": [],
              "modules": [{"name": "small", "declarations": declarations}]}
        path = self.trace.parent / "model.qnt.json"
        path.write_text(json.dumps(ir))
        solver.check_compiled(path, self.case)
        declarations[2]["expr"]["args"][0]["name"] = prefix + "accounting"
        path.write_text(json.dumps(ir))
        with self.assertRaisesRegex(solver.EvidenceError, "wrong solver invariant binding"):
            solver.check_compiled(path, self.case)
        declarations[2]["expr"]["args"][0]["name"] = prefix + "partition"
        declarations[4]["expr"] = number_set(4)
        path.write_text(json.dumps(ir))
        with self.assertRaisesRegex(solver.EvidenceError, "unexpected concrete worker/job domain"):
            solver.check_compiled(path, self.case)

    def test_mutation_must_change_exactly_one_anchor(self):
        self.assertEqual(solver.mutate_source("old", ("old", "new")), "new")
        for source in ("unrelated", "old old"):
            with self.assertRaises(solver.EvidenceError):
                solver.mutate_source(source, ("old", "new"))

    def test_targets_have_separate_invariants_and_explicit_controls(self):
        for inv in solver.INVARIANTS:
            cases = solver.cases_for(inv)
            self.assertEqual({c.instance for c in cases}, set(solver.INSTANCES))
            self.assertEqual({c.invariant for c in cases}, {inv})
            self.assertTrue(all(c.expected == solver.SAFE for c in cases))
        self.assertEqual(len(solver.cases_for("all")), 8)
        self.assertTrue(all(c.expected == solver.COUNTEREXAMPLE for c in solver.CONTROLS))


if __name__ == "__main__":
    unittest.main()
