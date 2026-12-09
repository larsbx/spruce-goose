#!/usr/bin/env python3
"""Install and authenticate Quint's Rust evaluator from a pinned release.

Quint would otherwise fetch the evaluator through the rate-limited GitHub API.
Apalache and the TLC it ships have their own verified installer:
tools/fetch_apalache.py. Do not duplicate that acquisition path here.

Both the archive SHA-256 and complete installed-tree manifest live in
spec/quint-tools.json. The latter is derived from the authenticated release
archive, not from a cache. Every reuse checks the tree (including permissions
on POSIX); every repair checks the archive before extraction and the staged
tree before replacing the versioned directory. The archive marker is only
metadata, never sufficient evidence of authenticity.

Archives are pinned per platform, as Quint selects them. On a host with no
pin the existing unverified Quint fallback remains. Run after npm ci in spec/.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
QUINT = ROOT / "spec" / "node_modules" / "@informalsystems" / "quint"
MARKER = ".spruce-archive-sha256"
ROOT_ENTRY = {"type": "dir", "mode": "0755"}


class IntegrityError(ValueError):
    """A pin or a tree does not meet the installed-tree contract."""


def sha256(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def is_sha256(value) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def quint_wants(file: str, constant: str) -> str:
    m = re.search(rf"^exports\.{constant} = '([^']+)';$", (QUINT / file).read_text(), re.M)
    if not m:
        raise SystemExit(f"{constant} not found in {file}: is Quint installed (npm ci in spec/)?")
    return m.group(1)


def host() -> str:
    """This machine as Quint's asset table names it: <os>-<arch>, node style."""
    arch = {"x86_64": "x64", "amd64": "x64", "aarch64": "arm64", "arm64": "arm64"}
    return f"{sys.platform}-{arch.get(platform.machine().lower(), platform.machine())}"


def asset(t: dict, where: str) -> dict | None:
    return t["assets"].get(where)


def mode_string(mode: int) -> str:
    return f"{stat.S_IMODE(mode):04o}"


def validate_manifest(tree: dict, probe: str) -> None:
    """Require an explicit root and parents, ordinary files/dirs, and an executable probe."""
    if not isinstance(tree, dict) or tree.get(".") != ROOT_ENTRY or MARKER in tree:
        raise IntegrityError("missing or invalid installed-tree pin")
    for rel, entry in tree.items():
        path = PurePosixPath(rel)
        if (path.is_absolute() or ".." in path.parts or path.as_posix() != rel
                or "\\" in rel or not isinstance(entry, dict)):
            raise IntegrityError(f"invalid installed-tree entry {rel!r}")
        mode = entry.get("mode")
        if not isinstance(mode, str) or not re.fullmatch(r"0[0-7]{3}", mode):
            raise IntegrityError(f"invalid permission pin for {rel!r}")
        parent = tree.get(path.parent.as_posix())
        if rel != "." and (not isinstance(parent, dict) or parent.get("type") != "dir"):
            raise IntegrityError(f"missing pinned parent for {rel!r}")
        if entry.get("type") == "dir" and set(entry) == {"type", "mode"}:
            continue
        if (entry.get("type") != "file" or set(entry) != {"type", "mode", "size", "sha256"}
                or type(entry["size"]) is not int or entry["size"] < 0 or not is_sha256(entry["sha256"])):
            raise IntegrityError(f"invalid regular-file pin for {rel!r}")
    p = tree.get(probe, {})
    if p.get("type") != "file" or not int(p["mode"], 8) & 0o111:
        raise IntegrityError(f"missing executable probe pin {probe!r}")


def expected_tree(t: dict, a: dict) -> dict:
    """The expected tree comes ONLY from the checked-in pins and the marker format."""
    if not is_sha256(a.get("archive_sha256")):
        raise IntegrityError("missing or invalid archive hash pin")
    tree = a.get("installed_tree")
    validate_manifest(tree, t["probe"])
    marker_bytes = (a["archive_sha256"] + "\n").encode("ascii")
    return {**tree, MARKER: {"type": "file", "mode": "0644", "size": len(marker_bytes),
                            "sha256": hashlib.sha256(marker_bytes).hexdigest()}}


def is_reparse(info: os.stat_result) -> bool:
    # Windows junctions and other reparse points are not ordinary directories.
    return bool(getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT)


def verify_tree(root: Path, expected: dict) -> None:
    """Check the exact pinned namespace, file types, modes, sizes and bytes.

    Use lstat before entering any directory or reading any file. Links (even
    to matching bytes) and special files are not part of these releases.
    As with the consumer, this assumes no concurrent writer to the cache.
    """
    pending = [(root, ".")]
    seen = set()
    while pending:
        path, rel = pending.pop()
        entry = expected.get(rel)
        if entry is None:
            raise IntegrityError(f"unexpected installed entry {rel!r}")
        info = path.lstat()
        if is_reparse(info):
            raise IntegrityError(f"reparse point at {rel!r}")
        kind = entry["type"]
        if kind == "dir":
            if not stat.S_ISDIR(info.st_mode):
                raise IntegrityError(f"not an ordinary directory: {rel!r}")
        elif not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
            raise IntegrityError(f"not a singly linked regular file: {rel!r}")
        if os.name == "posix" and mode_string(info.st_mode) != entry["mode"]:
            raise IntegrityError(f"permission mismatch at {rel!r}")
        seen.add(rel)
        if kind == "dir":
            for child in path.iterdir():
                child_rel = child.name if rel == "." else f"{rel}/{child.name}"
                pending.append((child, child_rel))
        else:
            if info.st_size != entry["size"] or sha256(path) != entry["sha256"]:
                raise IntegrityError(f"content mismatch at {rel!r}")
    if missing := expected.keys() - seen:
        raise IntegrityError(f"missing installed entries: {', '.join(map(repr, sorted(missing)))}")


def check_archive(archive: Path, pinned: str) -> None:
    actual = sha256(archive)
    if actual != pinned:
        raise IntegrityError(f"archive hash {actual} differs from the pin")


def archive_manifest(archive: Path, pinned: str, probe: str) -> dict:
    """Derive a candidate pin from an already pinned release, without extracting or executing it.

    These releases contain only ordinary directories and files and explicitly
    list their parent directories. The installer adds the root and marker.
    Refuse ambiguous names, links, special files and nonportable permission
    bits rather than silently creating a different manifest.
    """
    if not is_sha256(pinned):
        raise IntegrityError("missing or invalid archive hash pin")
    check_archive(archive, pinned)
    tree = {".": dict(ROOT_ENTRY)}
    with tarfile.open(archive, "r:gz") as tf:
        for member in tf:
            rel = member.name
            if rel in tree or rel == MARKER:
                raise IntegrityError(f"duplicate or reserved archive entry {rel!r}")
            mode = mode_string(member.mode)
            if member.isdir():
                tree[rel] = {"type": "dir", "mode": mode}
            elif member.isfile() and not member.issparse():
                with tf.extractfile(member) as f:
                    digest = hashlib.file_digest(f, "sha256").hexdigest()
                tree[rel] = {"type": "file", "mode": mode, "size": member.size, "sha256": digest}
            else:
                raise IntegrityError(f"unsupported archive entry {rel!r}")
    validate_manifest(tree, probe)
    return tree


def require_home(home: Path) -> None:
    # Quint's commands run from spec/, whereas this installer runs from ROOT.
    # An empty or relative QUINT_HOME could make them use different trees.
    if not home.is_absolute() or ".." in home.parts:
        raise IntegrityError("QUINT_HOME must be absolute, without '..'")
    try:
        info = home.lstat()
    except FileNotFoundError:
        home.mkdir(parents=True, exist_ok=True)
        info = home.lstat()
    if not stat.S_ISDIR(info.st_mode) or is_reparse(info):
        raise IntegrityError("QUINT_HOME must be an ordinary directory")


def remove_cache_entry(dest: Path) -> None:
    try:
        info = dest.lstat()
    except FileNotFoundError:
        return
    if is_reparse(info):
        raise IntegrityError(f"refusing to remove reparse point at {dest}")
    if stat.S_ISDIR(info.st_mode):
        shutil.rmtree(dest)                           # only this tool's versioned directory
    else:
        dest.unlink()                                 # unlink a substitution, never its target


def install(name: str, t: dict, home: Path, where: str) -> str:
    wanted = quint_wants(*t["quint_constant"])
    if wanted != t["version"]:
        raise SystemExit(f"{name}: pinned {t['version']}, but the locked Quint wants {wanted}")
    a = asset(t, where)
    if a is None:
        return f"{name}: no pinned asset for {where}; Quint will fetch its own (not verified here)"
    try:
        expected = expected_tree(t, a)
        directory = t["dir"]
        if (not isinstance(directory, str) or directory in {"", ".", ".."}
                or Path(directory).name != directory or "\\" in directory):
            raise IntegrityError("invalid versioned directory pin")
        require_home(home)
    except (IntegrityError, OSError) as exc:
        raise SystemExit(f"{name}: {exc}") from exc
    dest = home / directory
    try:
        verify_tree(dest, expected)
    except (IntegrityError, OSError) as exc:
        print(f"{name}: installed tree missing or unverified ({exc}); restoring from pinned archive",
              file=sys.stderr)
    else:
        return f"{name} {t['version']} present (installed tree verified)"

    with tempfile.TemporaryDirectory(dir=home, prefix=f".{name}-") as tmp:
        archive, stage = Path(tmp) / "archive.tgz", Path(tmp) / "stage"
        subprocess.run(["curl", "-fsSL", "--retry", "4", "--retry-delay", "5", "-o", str(archive), a["url"]],
                       check=True)
        try:
            check_archive(archive, a["archive_sha256"])
            stage.mkdir()
            stage.chmod(0o755)
            # Preserve the pinned POSIX modes regardless of the caller's umask.
            # Extract only authenticated bytes, into a new private staging tree.
            subprocess.run(["tar", "xzpf", str(archive), "-C", str(stage), "--no-same-owner"], check=True)
            with (stage / MARKER).open("xb") as f:
                f.write((a["archive_sha256"] + "\n").encode("ascii"))
            (stage / MARKER).chmod(0o644)
            verify_tree(stage, expected)
            remove_cache_entry(dest)
            stage.rename(dest)
        except (IntegrityError, OSError) as exc:
            raise SystemExit(f"{name}: cannot install verified tree: {exc}") from exc
    return f"{name} {t['version']} installed in {dest} (installed tree verified)"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree-pin", nargs=3, metavar=("TOOL", "ASSET", "ARCHIVE"),
                        help="print a candidate installed_tree from an archive matching its existing SHA-256 pin")
    args = parser.parse_args(argv)
    tools = json.loads((ROOT / "spec" / "quint-tools.json").read_text())["tools"]
    if args.tree_pin:
        name, where, path = args.tree_pin
        try:
            t = tools[name]
            a = t["assets"][where]                   # exact asset key, not host
            tree = archive_manifest(Path(path), a["archive_sha256"], t["probe"])
        except (KeyError, IntegrityError, OSError, tarfile.TarError) as exc:
            parser.exit(1, f"cannot derive installed-tree pin: {exc}\n")
        print(json.dumps(tree, indent=2, sort_keys=True))
        return 0
    configured = os.environ.get("QUINT_HOME")
    home = Path(configured) if configured is not None else Path.home() / ".quint"
    where = host()
    for name, t in tools.items():
        print(install(name, t, home, where))
    return 0


if __name__ == "__main__":
    sys.exit(main())
