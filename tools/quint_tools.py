#!/usr/bin/env python3
"""Install the tools Quint would otherwise download, from pinned, hash-verified URLs.

Quint fetches its Rust evaluator through the unauthenticated GitHub API (rate
limited on shared CI runners) and unpacks Apalache with node `tar`, which is
overridden to 8.x in spec/package.json because 7.x carries security advisories
and 8.x breaks Quint's unpack call. Quint uses an install it finds in place, so
pre-installing both means neither download path ever runs.

Each archive is checked against spec/quint-tools.json before extraction, and
unpacked with the system `tar` into $QUINT_HOME (default ~/.quint), exactly
where Quint looks. A marker file holding the archive hash makes reruns no-ops.
Run after `npm ci` in spec/.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
QUINT = ROOT / "spec" / "node_modules" / "@informalsystems" / "quint"
MARKER = ".spruce-archive-sha256"


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def quint_wants(file: str, constant: str) -> str:
    m = re.search(rf"^exports\.{constant} = '([^']+)';$", (QUINT / file).read_text(), re.M)
    if not m:
        raise SystemExit(f"{constant} not found in {file}: is Quint installed (npm ci in spec/)?")
    return m.group(1)


def install(name: str, t: dict, home: Path) -> str:
    wanted = quint_wants(*t["quint_constant"])
    if wanted != t["version"]:
        raise SystemExit(f"{name}: pinned {t['version']}, but the locked Quint wants {wanted}")
    dest = home / t["dir"]
    marker = dest / MARKER
    if (dest / t["probe"]).exists() and marker.exists() and marker.read_text().strip() == t["archive_sha256"]:
        return f"{name} {t['version']} present"
    home.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=home, prefix=f".{name}-") as tmp:
        archive, stage = Path(tmp) / "archive.tgz", Path(tmp) / "stage"
        subprocess.run(["curl", "-fsSL", "--retry", "4", "--retry-delay", "5", "-o", str(archive), t["url"]],
                       check=True)
        actual = sha256(archive)
        if actual != t["archive_sha256"]:
            raise SystemExit(f"{name}: archive hash {actual} differs from the pin")
        stage.mkdir()
        subprocess.run(["tar", "xzf", str(archive), "-C", str(stage), "--no-same-owner"], check=True)
        if not (stage / t["probe"]).exists():
            raise SystemExit(f"{name}: archive has no {t['probe']}")
        (stage / MARKER).write_text(t["archive_sha256"] + "\n")
        shutil.rmtree(dest, ignore_errors=True)        # only this tool's versioned directory
        stage.rename(dest)
    return f"{name} {t['version']} installed in {dest}"


def main() -> int:
    tools = json.loads((ROOT / "spec" / "quint-tools.json").read_text())["tools"]
    home = Path(os.environ.get("QUINT_HOME") or Path.home() / ".quint")
    for name, t in tools.items():
        print(install(name, t, home))
    return 0


if __name__ == "__main__":
    sys.exit(main())
