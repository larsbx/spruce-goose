# Requires: GOOSE (the pinned compiler, see tools/build_goose.sh), gcc, node + npm.
# The independent solver targets additionally require Java 21+ and curl.
export GOOSE ?= goose
export CC ?= gcc
QUINT = cd spec && npx --no-install quint
SRC = $(wildcard src/*.goose)

.PHONY: all spec build unit mbt tv controls check clean fetch-apalache solver solver-partition solver-accounting solver-controls

all: check

spec/node_modules: spec/package.json spec/package-lock.json
	cd spec && npm ci --ignore-scripts --no-audit --no-fund

# Model: typecheck, unit runs, bounded invariant simulation, vacuity witnesses
# (each witness must be violated, proving the run reaches restarts / completion).
spec: spec/node_modules
	$(QUINT) typecheck instances.qnt
	$(QUINT) test supervisor_test.qnt
	$(QUINT) run instances.qnt --main=small  --invariant=inv --max-steps=40 --max-samples=3000 --seed=1
	$(QUINT) run instances.qnt --main=medium --invariant=inv --max-steps=60 --max-samples=3000 --seed=1
	python3 tools/spruce.py witnesses

# Independent bounded SMT checks: keep make check's existing layers intact.
# The solver runner itself is offline/cache-only; provision through our
# verified installer, never through Quint's automatic Apalache download.
fetch-apalache: spec/node_modules
	python3 tools/fetch_apalache.py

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

mbt: build/mbt spec/node_modules
	python3 tools/spruce.py mbt --instance=small  --jobs=3 --runs=10 --seed=1  --steps=30
	python3 tools/spruce.py mbt --instance=medium --jobs=5 --runs=20 --seed=100 --steps=60

tv: build/system spec/node_modules
	python3 tools/spruce.py tv 1:1:0 2:3:2 3:5:2 4:12:3 8:40:4 16:64:2

# Every mutant of the code and of a valid trace must be detected.
controls: build/mbt spec/node_modules
	python3 tools/spruce.py controls --instance=small --jobs=3 --runs=6 --seed=1 --steps=30

check: spec unit mbt tv controls

clean:
	rm -rf build
