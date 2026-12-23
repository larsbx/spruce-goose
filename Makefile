# Requires: GOOSE (the pinned compiler, see tools/build_goose.sh), gcc, node + npm,
# curl, tar, and Java 21+ (Apalache and TLC: verify, ptv, controls, solver).
export GOOSE ?= goose
export CC ?= gcc
QUINT = cd spec && npx --no-install quint
SRC = $(wildcard src/*.goose)

.PHONY: all quint-tools quint-tools-test fetch-apalache spec verify live live-large build unit mbt cover tv ptv proof controls checks check clean \
        solver solver-partition solver-accounting solver-controls

all: check

spec/node_modules: spec/package.json spec/package-lock.json
	cd spec && npm ci --ignore-scripts --no-audit --no-fund

# Quint's Rust evaluator for this platform, pinned and hash-verified, so Quint
# never downloads it itself on pinned hosts. Every cache reuse authenticates
# the complete installed tree against checked-in pins; mismatches are repaired.
quint-tools: spec/node_modules
	python3 tools/quint_tools.py

# Offline evaluator cache-integrity controls (also included in unit).
quint-tools-test:
	python3 -m unittest discover -s tests -p test_quint_tools.py -v

# Apalache (and the TLC it ships), from its verified installer: the only
# Apalache acquisition path, never Quint's own download (node tar).
fetch-apalache: spec/node_modules
	python3 tools/fetch_apalache.py

# $(call violated,<command>,<label>): the command must fail, i.e. find a violation.
violated = if ($(1)) >/dev/null 2>&1; then echo "$(2) was not violated"; exit 1; \
           else echo "$(2) violated, as required"; fi

# Model: typecheck, unit runs, bounded invariant simulation, vacuity witnesses
# (each witness must be violated, proving the run reaches restarts / completion).
spec: quint-tools
	$(QUINT) typecheck instances.qnt
	$(QUINT) test supervisor_test.qnt
	$(QUINT) run instances.qnt --main=small  --invariant=inv --max-steps=40 --max-samples=3000 --seed=1
	$(QUINT) run instances.qnt --main=medium --invariant=inv --max-steps=60 --max-samples=3000 --seed=1
	python3 tools/spruce.py witnesses

# Bounded model checking with Apalache: inv holds for every behavior up to the
# bound, and the restart witness is reachable within it. Runs under tar 8, which
# cannot unpack Apalache for Quint: passing shows the pinned install was used.
verify: quint-tools fetch-apalache
	$(QUINT) verify instances.qnt --main=small --invariant=inv --max-steps=8
	@$(call violated,cd spec && npx --no-install quint verify instances.qnt --main=small \
	  --invariant=neverRestarts --max-steps=8,verify witness neverRestarts)

# Liveness under fairness (spec/liveness.qnt), exhaustively with TLC; each
# fairness condition dropped, and a model mutant, must break it.
live: quint-tools fetch-apalache
	python3 tools/spruce.py live

# Opt-in, not in check: three larger instances, about 17 minutes in total.
live-large: quint-tools fetch-apalache
	python3 tools/spruce.py live --large

# Independent bounded SMT checks (tools/check_apalache.py), offline/cache-only.
solver-partition: fetch-apalache
	python3 tools/check_apalache.py partition

solver-accounting: fetch-apalache
	python3 tools/check_apalache.py accounting

solver-controls: fetch-apalache
	python3 tools/check_apalache.py controls

solver: fetch-apalache
	python3 tools/check_apalache.py all

build/%: src/%.goose $(SRC) tools/spruce.py
	python3 tools/spruce.py build $< $@

build: build/mbt build/system build/core_test

unit: build/core_test
	python3 -m unittest discover -s tests -v
	build/core_test

mbt: build/mbt quint-tools
	python3 tools/spruce.py mbt --instance=small  --jobs=3 --runs=10 --seed=1  --steps=30
	python3 tools/spruce.py mbt --instance=medium --jobs=5 --runs=20 --seed=100 --steps=60

# One targeted trace per goal in spec/coverage.qnt; a goal no run reaches fails.
cover: build/mbt quint-tools
	python3 tools/spruce.py cover --instance=medium --jobs=5 --steps=100

tv: build/system quint-tools
	python3 tools/spruce.py tv 1:1:0 1:5:1 2:3:2 3:5:2 4:12:3 8:40:4 16:64:2

# The same live runs, seen only through their outcomes: TLC must find the hidden steps.
ptv: build/system quint-tools fetch-apalache
	python3 tools/spruce.py ptv 1:1:0 1:5:1 2:3:2 3:5:2 4:12:3 8:40:4 16:64:2

# Every mutant of the code and of a valid trace must be detected.
proof: build/mbt quint-tools
	cd proof && lake build
	python3 tools/spruce.py lean --instance=small  --jobs=3 --runs=5  --seed=1   --steps=30
	python3 tools/spruce.py lean --instance=medium --jobs=5 --runs=10 --seed=100 --steps=60

controls: build/mbt build/system quint-tools fetch-apalache proof
	python3 tools/spruce.py controls --instance=small --jobs=3 --runs=6 --seed=1 --steps=30

# CI runs the two halves side by side.
checks: spec verify live unit mbt cover tv ptv proof
check: checks controls

clean:
	rm -rf build
