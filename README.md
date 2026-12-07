# spruce-goose

A supervised worker pool in [Goose](https://aardappel.github.io/goose/),
checked against a [Quint](https://quint-lang.org/) model in both directions:

| Direction | Mechanism | What it establishes |
|---|---|---|
| model → code | **MBT**: `quint run --mbt` → ITF → `build/mbt` replays each step through the real supervisor actor and queues, plus **refusal probes** | On generated paths, implementation and model agree on the state (via α) and on which events are enabled |
| code → model | **Trace validation**: `build/system` runs real contained workers with injected crashes; the supervisor's event log replays in Quint | Each observed live run is a behavior of the model |
| code → model, partial | **Partial-log validation**: the same live runs reduced to the monitors' outcomes (Complete, Crash); TLC searches for model behaviors that emit them | Each observed outcome sequence has a model explanation, with Submit, Take and Restart unobserved |
| inside the code | Model invariants `partition`, `accounting` as `assert`s after every step | A violation is a clean abort on the step that causes it |
| of the checks | **Controls**: 7 code mutants, 3 trace mutants, 3 partial-log mutants, 1 unreachable coverage goal | Every check above can fail |

There is no proof layer. Goose has no Perennial/Rocq path, so the method here is testing and
nothing in this repository proves a refinement. [docs/design.md](docs/design.md) gives the
architecture, the α mapping, the assumptions, and what has been found so far.

## Layout

| Path | Contents |
|---|---|
| `spec/supervisor.qnt` | Model: state, guards `can*`, actions, `alpha`, invariants, vacuity witnesses |
| `spec/supervisor_test.qnt` | Unit runs, scenario by scenario |
| `spec/coverage.qnt` | Coverage goals: state predicates that targeted MBT traces must reach |
| `spec/instances.qnt` | Closed instances `small` (2w×3j) and `medium` (3w×5j) |
| `src/core.goose` | Functional core: `Sup`, `Ev`, one case function per action, `check`, `alpha` |
| `src/shell.goose` | Actors: supervisor, monitor (link), contained worker; the probe path |
| `src/wire.goose` | `spruce-trace-v1`, the single file format used in both directions |
| `src/mbt.goose`, `src/system.goose` | Executable roots: the MBT harness and the live system |
| `src/core_test.goose` | Core unit tests, mirroring `supervisor_test.qnt` |
| `tools/spruce.py` | Bridge: build, ITF→steps, trace→Quint replay, `mbt`/`tv`/`controls` |
| `tests/test_spruce.py` | Bridge tests (codec, ITF, replay generation) |

## Run

You need Python 3.11+, gcc, cmake, and Node 22+. Quint 0.33.1 is pinned in
`spec/package-lock.json`. Quint's Rust evaluator and Apalache are installed by
`tools/quint_tools.py` (run by `make spec`/`make verify`) from pinned, hash-verified URLs in
`spec/quint-tools.json`, so Quint never downloads them itself. `make verify` needs Java 17+.

```sh
sh tools/build_goose.sh /abs/path/goose      # pinned compiler, hash-verified, built outside the repo
export GOOSE=/abs/path/goose/build/goose

make spec       # typecheck, 11 unit runs, bounded simulation of inv, vacuity witnesses
make verify     # Apalache bounded model checking: inv to depth 8, restart witness reachable
make unit       # bridge tests + Goose core tests
make mbt        # 30 seeds (small and medium instances), 3 probes per model step
make cover      # one targeted MBT trace per coverage goal (spec/coverage.qnt); unreached fails
make tv         # live runs: 1w×1j … 16w×64j, poison moduli 0–4 (1: every first attempt crashes)
make ptv        # the same live runs as outcome-only logs, explained by TLC
make controls   # every mutant must be detected
make check      # all of the above
```

Artifacts go to `build/evidence/`: the ITF, the steps, the traces, and the generated `*_replay.qnt`.
CI (`.github/workflows/check.yml`) runs `make check` on every push to `main` and every PR,
using a compiler built by `tools/build_goose.sh` and cached by its pin. It uploads `build/evidence/`.
To rerun one failing replay, use `cd spec && npx quint test ../build/evidence/<name>_replay.qnt`.
