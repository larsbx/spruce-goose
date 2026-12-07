#!/usr/bin/env python3
"""Install and revalidate the pinned POSIX Apalache distribution, without npm tar.

QUINT_HOME follows Quint's cache convention. The whole release is checked
before parsing; only the pinned directory and regular-file manifest is
materialized, with fixed modes. Neither archive names nor metadata select
installation paths or permissions. A private staging tree is published only
after verification; a damaged existing installation is never used or erased.
"""
from __future__ import annotations

import argparse
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "spec"
PIN = SPEC / "apalache-pin.json"
DIRS = {"", "bin", "lib"}
FILE_MODES = {
    "LICENSE": "0644",
    "bin/apalache-mc": "0755",
    "bin/apalache-mc.bat": "0755",
    "lib/apalache.jar": "0644",
}
CHUNK = 1024 * 1024
MAX_BYTES = 512 * CHUNK


class InstallError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise InstallError(message)


def read_json(path):
    return json.loads(path.read_text())


def load_pin(path=PIN):
    pin = read_json(path)
    version = pin["version"]
    require(re.fullmatch(r"\d+\.\d+\.\d+", version), "invalid Apalache version")
    require(pin["url"] == f"https://github.com/apalache-mc/apalache/releases/download/v{version}/apalache.tgz",
            "release URL does not match the version")
    require(type(pin["archive_size"]) is int and 0 < pin["archive_size"] <= MAX_BYTES,
            "invalid archive size")
    require(re.fullmatch(r"[a-f0-9]{64}", pin["archive_sha256"]), "invalid archive digest")
    require(set(pin["files"]) == FILE_MODES.keys(), "unexpected release file manifest")
    for name, info in pin["files"].items():
        require(info["mode"] == FILE_MODES[name], f"unexpected pinned mode for {name}")
        require(type(info["size"]) is int and 0 < info["size"] <= MAX_BYTES,
                f"invalid pinned size for {name}")
        require(re.fullmatch(r"[a-f0-9]{64}", info["sha256"]), f"invalid pinned digest for {name}")
    require(sum(info["size"] for info in pin["files"].values()) <= MAX_BYTES,
            "release content too large")
    return pin


def check_quint(pin, spec=SPEC):
    package = spec / "node_modules/@informalsystems/quint"
    version = pin["quint_version"]
    require(read_json(spec / "package.json")["dependencies"]["@informalsystems/quint"] == version,
            "Quint package pin changed; revisit the Apalache pin")
    require(read_json(spec / "package-lock.json")["packages"]["node_modules/@informalsystems/quint"]["version"] == version,
            "Quint lock does not match the Apalache pin")
    require(read_json(package / "package.json")["version"] == version,
            "installed Quint version does not match the pin")
    wanted = re.findall(r"^exports\.DEFAULT_APALACHE_VERSION_TAG = '([^']+)';$",
                        (package / "dist/src/apalache.js").read_text(), re.MULTILINE)
    require(wanted == [pin["version"]], "Quint's default Apalache version does not match the pin")


def quint_home():
    return Path(os.environ.get("QUINT_HOME", str(Path.home() / ".quint"))).expanduser().absolute()


def plain_dir(path):
    st = path.lstat()
    require(stat.S_ISDIR(st.st_mode), f"not a plain directory: {path}")
    require(st.st_uid == os.getuid() and not st.st_mode & 0o022,
            f"cache directory must be owned by this user and not group/world-writable: {path}")


def dir_present(path):
    # lstat, not exists(): a dangling symlink is also an invalid installation.
    try:
        plain_dir(path)
    except FileNotFoundError:
        return False
    return True


def verify_tree(tree, pin):
    expected = {"": {"LICENSE", "bin", "lib"}, "bin": {"apalache-mc", "apalache-mc.bat"},
                "lib": {"apalache.jar"}}
    for directory, names in expected.items():
        path = tree / directory
        plain_dir(path)
        require({entry.name for entry in path.iterdir()} == names,
                f"unexpected or missing installed entries in {path}")
    for name, info in pin["files"].items():
        path = tree / name
        st = path.lstat()
        require(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, f"not a plain installed file: {path}")
        require(st.st_uid == os.getuid(), f"installed file not owned by this user: {path}")
        require(st.st_size == info["size"], f"installed size mismatch: {path}")
        require(stat.S_IMODE(st.st_mode) == int(info["mode"], 8), f"installed mode mismatch: {path}")
        with path.open("rb") as source:
            require(hashlib.file_digest(source, "sha256").hexdigest() == info["sha256"],
                    f"installed hash mismatch: {path}")


def verify_archive(source, pin):
    st = os.fstat(source.fileno())
    require(stat.S_ISREG(st.st_mode), "archive must be a regular file")
    require(st.st_size == pin["archive_size"], "Apalache archive size mismatch")
    require(hashlib.file_digest(source, "sha256").hexdigest() == pin["archive_sha256"],
            "Apalache archive hash mismatch")
    source.seek(0)


def extract_verified(archive, tree, pin):
    """Extract only the exact manifest, after checking the compressed bytes."""
    with archive.open("rb") as source:
        verify_archive(source, pin)
        tree.mkdir(mode=0o700)
        for directory in sorted(DIRS - {""}):
            (tree / directory).mkdir(mode=0o755)
        directories = {"apalache" if d == "" else "apalache/" + d for d in DIRS}
        files = {"apalache/" + name: (name, info) for name, info in pin["files"].items()}
        expected = directories | files.keys()
        seen = set()
        with tarfile.open(fileobj=source, mode="r|gz") as archive_tar:
            for member in archive_tar:
                require(member.name in expected and member.name not in seen,
                        "unexpected or duplicate archive member")
                require(not member.pax_headers and not member.sparse,
                        "unexpected extended archive metadata")
                seen.add(member.name)
                if member.name in directories:
                    require(member.type == tarfile.DIRTYPE and member.size == 0,
                            "invalid archive directory")
                    continue
                name, info = files[member.name]
                require(member.type == tarfile.REGTYPE and member.size == info["size"],
                        "invalid archive file type or size")
                with archive_tar.extractfile(member) as content, (tree / name).open("xb") as target:
                    remainder = info["size"]
                    digest = hashlib.sha256()
                    while remainder:
                        block = content.read(min(CHUNK, remainder))
                        require(block, "truncated archive file")
                        target.write(block)
                        digest.update(block)
                        remainder -= len(block)
                require(digest.hexdigest() == info["sha256"], f"archive file hash mismatch: {name}")
                (tree / name).chmod(int(info["mode"], 8))
        require(seen == expected, "incomplete release manifest")
    verify_tree(tree, pin)


def download(archive, pin):
    subprocess.run([
        "curl", "--disable", "--fail", "--silent", "--show-error", "--location",
        "--proto", "=https", "--proto-redir", "=https",
        "--retry", "4", "--retry-delay", "5", "--retry-max-time", "300", "--connect-timeout", "20",
        "--max-time", "300", "--max-filesize", str(pin["archive_size"]),
        "--output", str(archive), pin["url"],
    ], check=True, timeout=360)


def ensure_install(home, pin, *, archive=None, check_only=False):
    """Return the checked launcher; never let Quint perform a fallback download."""
    home = home.absolute()
    dist = home / f"apalache-dist-{pin['version']}"
    tree = dist / "apalache"
    if dir_present(home) and dir_present(dist) and dir_present(tree):
        verify_tree(tree, pin)
        if archive is not None:
            with archive.open("rb") as source:
                verify_archive(source, pin)
        return tree / "bin/apalache-mc"
    require(not check_only, f"verified Apalache distribution missing: {tree}")
    home.mkdir(parents=True, exist_ok=True, mode=0o700)
    plain_dir(home)
    dist.mkdir(exist_ok=True, mode=0o700)
    plain_dir(dist)
    # A separate temp directory per install, on the destination filesystem.
    # A concurrent successful installer may win; validate its tree as well.
    with tempfile.TemporaryDirectory(prefix="verified-", dir=dist) as tmp:
        stage = Path(tmp)
        if archive is None:
            archive = stage / "release.tgz"
            download(archive, pin)
        incoming = stage / "apalache"
        extract_verified(archive, incoming, pin)
        if not dir_present(tree):
            try:
                incoming.rename(tree)
            except OSError as error:
                if error.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                    raise
        verify_tree(tree, pin)
    return tree / "bin/apalache-mc"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--archive", type=Path, help="use an already acquired release (same required digest)")
    choice.add_argument("--check", action="store_true", help="verify existing cache only; never download")
    args = parser.parse_args()
    try:
        require(os.name == "posix", "this installer supports POSIX launchers")
        pin = load_pin()
        check_quint(pin)
        launcher = ensure_install(quint_home(), pin, archive=args.archive, check_only=args.check)
    except (InstallError, OSError, ValueError, KeyError, TypeError, tarfile.TarError, subprocess.SubprocessError) as error:
        print(f"Apalache installation refused: {error}", file=sys.stderr)
        return 2
    print(f"Apalache {pin['version']} verified: {launcher}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
