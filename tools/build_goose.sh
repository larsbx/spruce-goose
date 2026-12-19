#!/bin/sh
# Fetch, verify and build the pinned Goose compiler outside this repository.
#   sh tools/build_goose.sh /absolute/path/to/new-checkout
# then: export GOOSE=/absolute/path/to/new-checkout/build/goose
set -eu
[ "$#" -eq 1 ] || { echo "usage: $0 /absolute/path/to/new-checkout" >&2; exit 2; }
case "$1" in /*) ;; *) echo "destination must be absolute" >&2; exit 2 ;; esac
[ ! -e "$1" ] || { echo "destination exists" >&2; exit 2; }
pin=$(dirname "$0")/goose-pin.json
field() { python3 -c "import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])" "$pin" "$1"; }
git clone --quiet --no-checkout "$(field repository)" "$1"
git -C "$1" checkout --quiet --detach "$(field revision)"
actual=$(git -C "$1" archive --format=tar HEAD | sha256sum | cut -d' ' -f1)
[ "$actual" = "$(field archive_sha256)" ] || { echo "archive hash mismatch: $actual" >&2; exit 1; }
# This repository's patches, each verified against its pinned hash before it is applied.
root=$(cd "$(dirname "$0")/.." && pwd)
python3 -c "import json,sys; [print(p['file'], p['sha256']) for p in json.load(open(sys.argv[1])).get('patches', [])]" "$pin" |
while read -r file sum; do
  got=$(sha256sum "$root/$file" | cut -d' ' -f1)
  [ "$got" = "$sum" ] || { echo "patch hash mismatch: $file" >&2; exit 1; }
  git -C "$1" apply "$root/$file"
done
cmake -S "$1" -B "$1/build" -DCMAKE_BUILD_TYPE=Release >/dev/null
cmake --build "$1/build" -j"$(nproc 2>/dev/null || echo 2)"
echo "export GOOSE=$1/build/goose"
