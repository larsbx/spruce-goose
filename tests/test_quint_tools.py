"""Offline integrity controls: only inert fixture bytes are installed; no fixture runs."""
import copy
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import quint_tools as qt  # noqa: E402


class PlatformPins(unittest.TestCase):
    def test_host_aliases_and_unchanged_asset_selection(self):
        pins = json.loads((qt.ROOT / "spec" / "quint-tools.json").read_text())["tools"]
        for os_name in ("linux", "darwin"):
            for machine, arch in (("x86_64", "x64"), ("AMD64", "x64"),
                                  ("aarch64", "arm64"), ("arm64", "arm64")):
                with self.subTest(os=os_name, machine=machine), patch.object(qt.sys, "platform", os_name), \
                        patch.object(qt.platform, "machine", return_value=machine):
                    key = f"{os_name}-{arch}"
                    self.assertEqual(qt.host(), key)
                    self.assertIs(qt.asset(pins["evaluator"], key), pins["evaluator"]["assets"][key])
        self.assertIsNone(qt.asset(pins["evaluator"], "win32-x64"))
        self.assertEqual(set(pins), {"evaluator"})  # Apalache has its own installer
        for name, tool in pins.items():
            for key, a in tool["assets"].items():
                with self.subTest(tool=name, asset=key):
                    qt.expected_tree(tool, a)          # every selected asset has a complete pin


@unittest.skipUnless(os.name == "posix" and shutil.which("tar"), "requires POSIX and system tar")
class CacheIntegrity(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.home = self.work / "home"
        self.archive = self.work / "fixture.tgz"
        self.probe = "tool/bin/runner"
        self.support = "tool/lib/support.dat"
        self.files = {
            self.probe: (b"inert runner fixture", 0o755),
            self.support: (b"inert support fixture", 0o644),
            "tool/LICENSE": (b"inert license fixture", 0o644),
        }
        self.tree = {".": {"type": "dir", "mode": "0755"}}
        with tarfile.open(self.archive, "w:gz") as tf:
            for rel in ("tool", "tool/bin", "tool/lib"):
                member = tarfile.TarInfo(rel)
                member.type = tarfile.DIRTYPE
                member.mode = 0o755
                tf.addfile(member)
                self.tree[rel] = {"type": "dir", "mode": "0755"}
            for rel, (data, mode) in self.files.items():
                member = tarfile.TarInfo(rel)
                member.mode = mode
                member.size = len(data)
                tf.addfile(member, io.BytesIO(data))
                self.tree[rel] = {"type": "file", "mode": f"{mode:04o}", "size": len(data),
                                  "sha256": hashlib.sha256(data).hexdigest()}
        self.pin = {
            "url": "fixture://release",
            "archive_sha256": hashlib.sha256(self.archive.read_bytes()).hexdigest(),
            "installed_tree": copy.deepcopy(self.tree),
        }
        self.tool = {
            "version": "fixture-v1", "quint_constant": ["unused", "UNUSED"],
            "dir": "tool-fixture-v1", "probe": self.probe, "assets": {"linux-x64": self.pin},
        }
        self.dest = self.home / self.tool["dir"]
        self.calls = []
        self.transport_archive = self.archive
        self.download_failure = False
        self.tar_failure = False
        real_run = subprocess.run

        def transport(cmd, **kwargs):
            self.calls.append(cmd[0])
            if cmd[0] == "curl":
                self.assertEqual(cmd[-1], self.pin["url"])
                if self.download_failure:
                    raise subprocess.CalledProcessError(1, cmd)
                shutil.copyfile(self.transport_archive, cmd[cmd.index("-o") + 1])
                return subprocess.CompletedProcess(cmd, 0)
            if cmd[0] == "tar":
                if self.tar_failure:
                    raise subprocess.CalledProcessError(2, cmd)
                return real_run(cmd, **kwargs)
            self.fail(f"unexpected command {cmd[0]}: fixtures must never be executed")

        for patcher in (patch.object(qt, "quint_wants", return_value=self.tool["version"]),
                        patch.object(qt.subprocess, "run", side_effect=transport)):
            patcher.start()
            self.addCleanup(patcher.stop)

    def install(self):
        self.calls.clear()
        with redirect_stderr(io.StringIO()):
            return qt.install("fixture", self.tool, self.home, "linux-x64")

    def install_and_check(self):
        self.assertIn("installed tree verified", self.install())
        self.assertEqual(self.calls, ["curl", "tar"])
        qt.verify_tree(self.dest, qt.expected_tree(self.tool, self.pin))

    def initial_cache(self):
        self.install_and_check()
        self.assertEqual((self.dest / qt.MARKER).read_text(), self.pin["archive_sha256"] + "\n")

    def assert_repaired(self):
        # The changed fixture never executes; only the authenticated archive repairs it.
        with self.assertRaises((qt.IntegrityError, OSError)):
            qt.verify_tree(self.dest, qt.expected_tree(self.tool, self.pin))
        self.install_and_check()
        self.assertIn("present", self.install())
        self.assertEqual(self.calls, [])

    def test_archive_pin_derivation_is_from_release_not_cache(self):
        self.assertEqual(qt.archive_manifest(self.archive, self.pin["archive_sha256"], self.probe),
                         self.tree)
        with patch.object(qt.tarfile, "open", side_effect=AssertionError("must check SHA-256 first")):
            with self.assertRaisesRegex(qt.IntegrityError, "archive hash"):
                qt.archive_manifest(self.archive, "0" * 64, self.probe)

    def test_authentic_cache_is_reused_without_network_or_replacement(self):
        self.initial_cache()
        before = (self.dest / self.probe).stat()
        self.assertIn("present (installed tree verified)", self.install())
        self.assertEqual(self.calls, [])
        after = (self.dest / self.probe).stat()
        self.assertEqual((before.st_ino, before.st_mtime_ns), (after.st_ino, after.st_mtime_ns))

    def test_modified_bytes_with_original_marker(self):
        self.initial_cache()
        for rel in (self.probe, self.support):
            with self.subTest(rel=rel):
                # Same size and mode, unchanged archive marker.
                path = self.dest / rel
                path.write_bytes(b"X" * path.stat().st_size)
                self.assertEqual((self.dest / qt.MARKER).read_text().strip(), self.pin["archive_sha256"])
                self.assert_repaired()

    def test_alternate_asset_tree_with_selected_archive_marker(self):
        # Make a second authenticated, inert platform fixture from the same layout.
        other_archive = self.work / "alternate.tgz"
        with tarfile.open(self.archive, "r:gz") as source, tarfile.open(other_archive, "w:gz") as out:
            for member in source:
                if member.name == self.probe:
                    out.addfile(member, io.BytesIO(b"Y" * member.size))
                elif member.isfile():
                    with source.extractfile(member) as f:
                        out.addfile(member, f)
                else:
                    out.addfile(member)
        other_hash = hashlib.sha256(other_archive.read_bytes()).hexdigest()
        other = {"url": self.pin["url"], "archive_sha256": other_hash,
                 "installed_tree": qt.archive_manifest(other_archive, other_hash, self.probe)}
        self.tool["assets"] = {"linux-x64": self.pin, "darwin-arm64": other}
        self.transport_archive = other_archive
        with redirect_stderr(io.StringIO()):
            qt.install("fixture", self.tool, self.home, "darwin-arm64")
        qt.verify_tree(self.dest, qt.expected_tree(self.tool, other))
        # The selected Linux fixture must never accept even genuine other-asset bytes.
        self.transport_archive = self.archive
        (self.dest / qt.MARKER).write_text(self.pin["archive_sha256"] + "\n")
        self.assert_repaired()

    def test_missing_extra_and_untrusted_metadata_entries(self):
        self.initial_cache()
        changes = {
            "deleted support file": lambda: (self.dest / self.support).unlink(),
            "extra file": lambda: (self.dest / "tool/lib/extra.dat").write_bytes(b"extra fixture"),
            "extra empty directory": lambda: (self.dest / "tool/extra").mkdir(),
            "missing marker": lambda: (self.dest / qt.MARKER).unlink(),
            "wrong marker": lambda: (self.dest / qt.MARKER).write_text("0" * 64 + "\n"),
            "local manifest": lambda: (self.dest / "installed-tree.json").write_text(json.dumps(self.tree)),
        }
        for label, change in changes.items():
            with self.subTest(label=label):
                change()
                self.assert_repaired()

    def test_permission_changes_are_detected(self):
        self.initial_cache()
        for rel, mode in ((self.probe, 0o644), ("tool/lib", 0o777), (".", 0o777)):
            with self.subTest(rel=rel):
                (self.dest / rel).chmod(mode)
                self.assert_repaired()

    def test_restrictive_umask_does_not_change_pinned_modes(self):
        old = os.umask(0o077)
        try:
            self.initial_cache()
            self.assertIn("present", self.install())
            self.assertEqual(self.calls, [])
        finally:
            os.umask(old)

    def test_file_symlink_to_matching_fixture_is_refused_without_following(self):
        self.initial_cache()
        outside = self.work / "outside-file"
        shutil.copy2(self.dest / self.probe, outside)
        (self.dest / self.probe).unlink()
        (self.dest / self.probe).symlink_to(outside)
        # The verifier must not read the target; it checks the directory entry first.
        real_hash = qt.sha256

        def checked_hash(path):
            self.assertFalse(path.is_symlink())
            self.assertNotEqual(path, outside)
            return real_hash(path)

        with patch.object(qt, "sha256", side_effect=checked_hash):
            self.assert_repaired()
        self.assertEqual(outside.read_bytes(), self.files[self.probe][0])

    def test_directory_symlink_to_matching_fixture_is_refused(self):
        self.initial_cache()
        outside = self.work / "outside-lib"
        (self.dest / "tool/lib").rename(outside)
        (self.dest / "tool/lib").symlink_to(outside, target_is_directory=True)
        self.assert_repaired()
        self.assertEqual((outside / "support.dat").read_bytes(), self.files[self.support][0])

    def test_versioned_root_symlink_is_replaced_not_traversed(self):
        self.initial_cache()
        outside = self.work / "outside-tree"
        self.dest.rename(outside)
        self.dest.symlink_to(outside, target_is_directory=True)
        self.assert_repaired()
        self.assertFalse(self.dest.is_symlink())
        qt.verify_tree(outside, qt.expected_tree(self.tool, self.pin))

    def test_hardlink_to_matching_fixture_is_not_accepted(self):
        self.initial_cache()
        outside = self.work / "outside-file"
        shutil.copy2(self.dest / self.support, outside)
        (self.dest / self.support).unlink()
        os.link(outside, self.dest / self.support)
        self.assert_repaired()
        self.assertEqual(outside.stat().st_nlink, 1)
        self.assertEqual(outside.read_bytes(), self.files[self.support][0])

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires FIFO support")
    def test_special_file_is_not_read(self):
        self.initial_cache()
        (self.dest / self.support).unlink()
        os.mkfifo(self.dest / self.support)
        real_hash = qt.sha256

        def checked_hash(path):
            self.assertTrue(path.is_file(), "must reject special files before hashing")
            return real_hash(path)

        with patch.object(qt, "sha256", side_effect=checked_hash):
            self.assert_repaired()

    def test_failed_download_does_not_accept_or_replace_unverified_tree(self):
        self.initial_cache()
        (self.dest / self.support).write_bytes(b"inert changed data")
        self.download_failure = True
        with self.assertRaises(subprocess.CalledProcessError):
            self.install()
        self.assertEqual(self.calls, ["curl"])
        self.assertEqual((self.dest / self.support).read_bytes(), b"inert changed data")

    def test_wrong_archive_hash_stops_before_extraction_or_replacement(self):
        self.initial_cache()
        (self.dest / self.support).write_bytes(b"inert changed data")
        self.transport_archive = self.work / "other.tgz"
        self.transport_archive.write_bytes(b"inert wrong archive")
        with self.assertRaisesRegex(SystemExit, "archive hash"):
            self.install()
        self.assertEqual(self.calls, ["curl"])
        self.assertEqual((self.dest / self.support).read_bytes(), b"inert changed data")

    def test_valid_archive_with_wrong_tree_pin_never_promotes_stage(self):
        self.initial_cache()
        self.pin["installed_tree"][self.support]["sha256"] = "0" * 64
        before = (self.dest / self.probe).stat().st_ino
        with self.assertRaisesRegex(SystemExit, "content mismatch"):
            self.install()
        self.assertEqual(self.calls, ["curl", "tar"])
        self.assertEqual((self.dest / self.probe).stat().st_ino, before)

    def test_failed_extraction_never_replaces_installed_tree(self):
        self.initial_cache()
        (self.dest / self.support).write_bytes(b"inert changed data")
        self.tar_failure = True
        with self.assertRaises(subprocess.CalledProcessError):
            self.install()
        self.assertEqual(self.calls, ["curl", "tar"])
        self.assertEqual((self.dest / self.support).read_bytes(), b"inert changed data")

    def test_missing_manifest_cannot_fall_back_to_probe_and_marker(self):
        self.initial_cache()
        self.pin.pop("installed_tree")
        with self.assertRaisesRegex(SystemExit, "installed-tree pin"):
            self.install()
        self.assertEqual(self.calls, [])

    def test_version_pin_mismatch_stops_before_cache_or_network(self):
        with patch.object(qt, "quint_wants", return_value="different-version"):
            with self.assertRaisesRegex(SystemExit, "locked Quint wants"):
                self.install()
        self.assertEqual(self.calls, [])
        self.assertFalse(self.home.exists())

    def test_unpinned_platform_preserves_explicit_unverified_fallback(self):
        self.tool["assets"] = {"linux-x64": self.pin}
        message = qt.install("fixture", self.tool, self.home, "win32-x64")
        self.assertIn("no pinned asset", message)
        self.assertIn("not verified here", message)
        self.assertEqual(self.calls, [])
        self.assertFalse(self.home.exists())

    def test_invalid_versioned_directory_pin_is_refused(self):
        self.tool["dir"] = "../outside"
        with self.assertRaisesRegex(SystemExit, "invalid versioned directory pin"):
            self.install()
        self.assertEqual(self.calls, [])
        self.assertFalse(self.home.exists())

    def test_cache_home_symlink_is_refused(self):
        outside = self.work / "outside-home"
        outside.mkdir()
        self.home.symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(SystemExit, "ordinary directory"):
            self.install()
        self.assertEqual(self.calls, [])
        self.assertEqual(list(outside.iterdir()), [])

    def test_relative_or_empty_cache_home_cannot_select_other_tree(self):
        for home in (Path("."), Path("relative"), self.work / "ambiguous" / ".." / "home"):
            with self.subTest(home=home), self.assertRaisesRegex(SystemExit, "must be absolute"):
                qt.install("fixture", self.tool, home, "linux-x64")
        self.assertEqual(self.calls, [])


if __name__ == "__main__":
    unittest.main()
