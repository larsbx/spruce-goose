#!/bin/sh
# Pre-install Quint's Rust evaluator (linux x86_64) where Quint looks for it,
# from the plain release-download URL and verified against spec/quint-evaluator.json.
# Quint would otherwise fetch it through the unauthenticated GitHub API, which
# shared CI runners exhaust (HTTP 403 "rate limit exceeded").
# Run after `npm ci` in spec/. Honors QUINT_HOME like Quint does.
set -eu
cd "$(dirname "$0")/.."
field() { python3 -c "import json,sys; print(json.load(open('spec/quint-evaluator.json'))[sys.argv[1]])" "$1"; }
version=$(field version)
wanted=$(sed -n "s/^exports.QUINT_EVALUATOR_VERSION = '\(.*\)';$/\1/p" \
  spec/node_modules/@informalsystems/quint/dist/src/rust/binaryManager.js)
[ "$version" = "$wanted" ] || { echo "pin $version, but Quint wants $wanted" >&2; exit 1; }
dir=${QUINT_HOME:-$HOME/.quint}/rust-evaluator-$version
check() { [ "$(sha256sum "$1" | cut -d' ' -f1)" = "$2" ]; }
if [ -x "$dir/quint_evaluator" ] && check "$dir/quint_evaluator" "$(field executable_sha256)"; then
  echo "Quint evaluator $version present"; exit 0
fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
curl -fsSL --retry 4 --retry-delay 5 -o "$tmp/e.tar.gz" "$(field url)"
check "$tmp/e.tar.gz" "$(field archive_sha256)" || { echo "archive hash mismatch" >&2; exit 1; }
tar xzf "$tmp/e.tar.gz" -C "$tmp" quint_evaluator
check "$tmp/quint_evaluator" "$(field executable_sha256)" || { echo "executable hash mismatch" >&2; exit 1; }
mkdir -p "$dir" && install -m 0755 "$tmp/quint_evaluator" "$dir/quint_evaluator"
echo "Quint evaluator $version installed in $dir"
