#!/bin/sh
# Fetch and verify the pinned Lean toolchain (lean, lake) outside this repository.
#   sh tools/fetch_lean.sh /absolute/path/to/new-dir
# then: export PATH=/absolute/path/to/new-dir/bin:$PATH
set -eu
[ "$#" -eq 1 ] || { echo "usage: $0 /absolute/path/to/new-dir" >&2; exit 2; }
case "$1" in /*) ;; *) echo "destination must be absolute" >&2; exit 2 ;; esac
[ ! -e "$1" ] || { echo "destination exists" >&2; exit 2; }
here=$(dirname "$0")
pin=$here/lean-pin.json
field() { python3 -c "import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])" "$pin" "$1"; }
[ "$(cat "$here/../proof/lean-toolchain")" = "$(field toolchain)" ] || { echo "proof/lean-toolchain and lean-pin.json disagree" >&2; exit 1; }
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "pinned for $(field platform)" >&2; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
curl -fsSL --retry 3 -o "$tmp/lean.tar.zst" "$(field url)"
actual=$(sha256sum "$tmp/lean.tar.zst" | cut -d' ' -f1)
[ "$actual" = "$(field sha256)" ] || { echo "archive hash mismatch: $actual" >&2; exit 1; }
mkdir -p "$1"
tar --zstd -xf "$tmp/lean.tar.zst" -C "$1" --strip-components=1
"$1/bin/lean" --version
echo "export PATH=$1/bin:\$PATH"
