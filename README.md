# spruce-goose

A supervised worker pool in [Goose](https://aardappel.github.io/goose/),
checked against a [Quint](https://quint-lang.org/) model in both directions:

| Direction | Mechanism | What it establishes |
|---|---|---|
| model → solver | **Bounded safety**: compile the pinned Quint source to JSON and check `partition` and `accounting` separately with a hash-verified Apalache/Z3 | No violating model execution was found **within the stated bound**, if the solver completed it |
| model → code | **MBT**: `quint run --mbt` → ITF → `build/mbt` replays each step through the real supervisor actor and queues, plus **refusal probes** | On generated paths, implementation and model agree on the state (via α) and on which events are enabled |
| code → model | **Trace validation**: `build/system` runs real contained workers with injected crashes; the supervisor's event log replays in Quint, with the shell's fairness obligations | Each observed live run is a behavior of the model, dispatches eagerly, and ends settled |
| code → model, partial | **Partial-log validation**: the same live runs reduced to the monitors' outcomes (Complete, Crash); TLC searches for model behaviors that emit them | Each observed outcome sequence has a model explanation, with Submit, Take and Restart unobserved |
| model, liveness | **TLC**: `spec/liveness.qnt`, `Fair ⇒ ∀j. submitted(j) ~> done(j)` with finitely many crashes per job, on both instances | Under the stated fairness the model loses no job forever; each fairness condition is necessary |
| model, all sizes | **Lean 4 proofs** (`proof/`): the model restated as an executable `apply`; `partition ∧ accounting` on every reachable state, for every W and J; with a worker, any unfinished submitted job leaves some event enabled; under weak fairness of take, complete and restart and finitely many crashes, every submitted job is eventually done; and dropping the worker, the fairness or the crash bound each has a counterexample | Safety and liveness are unbounded theorems, not bounded searches. Each proof is re-checked by `leanchecker` and the independent `nanoda` kernel. The hand-written model is **proved equal to the Quint spec**: `tools/qnt2lean.py` translates `supervisor.qnt` (via Quint's own JSON IR) to Lean, and `reach_iff` shows the two reach the same states step for step; so Quint's own `inv` holds at every size (`quint_inv`). The Lean model is also an MBT target whose traces must equal Goose's byte for byte |
| code → model, all sizes | **Lean proof of the Goose core**: `tools/goose2lean.py` translates `src/core.goose` (as the Goose compiler parses it, `goose --dump`) into Lean; `CoreRefines.lean` proves, for every W and J and every state the core reaches from `sup_new`, that `step` never aborts (no assert, bounds, overflow or capacity check fires, short of 2³¹ − 1 crashes) and moves α exactly as the model's wire step does; that the code's `alpha` is the Lean α; and that `next_take` proposes only enabled takes, and none only when no take is enabled | The whole functional core refines the model, at every size: each accepted record is a model step, each refused one is refused by the model, and no `assert` or bounds check ever fires (`core_refines`, `core_inv`, `core_never_aborts`, `core_step`). α is proved, not just tested (`core_alpha`); the shell's dispatch is sound and eager at the core (`next_take_accepted`, `next_take_eager`), and `all_done` means every job is done (`all_done_iff`) |
| code → model, the live system | **Lean proof of the shell**: the supervisor thread only performs effects; its decisions (`finished`, `receive`, `dispatch`) are translated with the core. `Shell.lean` states the live system (supervisor, FIFO `Rec` queue, monitors) as a transition system, one step per atomic action of `shell.goose` | For every W and J: the supervisor never refuses an event and no check fires (`shell_safe`); its log is a model run (`shell_refines`); short of done, something can act (`shell_progress`); when it stops, every job is done and nothing is in flight (`shell_settled`); with finitely many crashes every run ends (`shell_terminates`, `shell_infinite_runs_crash`) |
| code → model, the whole program | **Lean proof from the threads' code**: `goose2lean.py` also translates `shell.goose`'s threads (`start`, supervisor, monitor) into machines over a stated runtime (`GooseRt.Run`: interleaving at effects, FIFO queues); `System.lean` proves every run of them is matched by the shell's step relation. `i32`/`i64` overflow and array capacity are modelled as the debug build's checks | For every `nw`, `nj` `shell_new` accepts and `pm` in `i64`, under any interleaving: nothing ever aborts, overflow and capacity included (`sys_safe`); the output is INIT then a model run, each record with α of the model's state after it (`sys_refines`); every run is finite (`sys_terminates`), each job crashing at most once (proved, not assumed); nothing deadlocks (`sys_progress`); and the end is INIT, a model run, END, with all work done (`sys_settled`) |
| optimized code → source, the core | **Lean proof of the optimized tree**: a hash-pinned patch adds `goose --ast-json`, the typed AST after the optimizer and bounds-check elimination; `tools/ast2lean.py` prints it into a deep embedding with a big-step semantics (`GooseSem.lean`), where an elided bounds check out of range is undefined behaviour | For each core specialization the `-O2` build emits (`decode`, `apply`, `check`, `next_take`, `receive`, `dispatch`), on every reachable state: same result and same state as the translated source, nothing outside its frame touched, no check fires, and **every elided bounds check is in range** (`OptRefines.lean`, `OptCalls.lean`) |
| optimized code → source, the running threads | **Lean proof of the composition**: `OptSup.lean` and `OptStart.lean` show each optimized thread requests what its source machine requests; `GooseLift.lean` proves that such threads, interleaved by the same runtime, simulate each other step for step; `OptSystem.lean` instantiates it; `OptWhole.lean` adds `main` itself, from the inlined `start` through `collect`, draining the output queue.; `OptArgs.lean` covers `main` entire, as a function of its arguments and the answers to its requests | For every `nw`, `nj` `shell_new` accepts and `pm` in `i64`, under any interleaving of the optimized entry thread, supervisor and monitors: every `sys_*` result above (`opt_safe`, `opt_refines`, `opt_settled`, `opt_terminates`, `opt_progress`), and no out-of-range elided check, stuck term or spent loop bound (`opt_no_fault`). With `main` draining the queue: still no abort, infinite run or deadlock (`main_safe`, `main_terminates`, `main_progress`), and the steps it goes on to write are the log of a finished model run, none refused, and the states are α of that run's model states (`main_trace`) |
| inside the code | Model invariants `partition`, `accounting` as `assert`s after every step | A violation is a clean abort on the step that causes it |
| of the checks | **Controls**: 7 code mutants, 6 Lean mutants (model, fairness, α, a `sorry` in each of three layers), 18 mutants of the optimized supervisor, `start` and `collect` (each breaks its proof and also differs when executed), 2 refinement mutants (spec, translator), 13 code-to-model mutants (core, its `check`, `next_take`, `alpha`, three shell decisions, two capacities, an overflow, two of the threads, the Goose translator), 3 trace mutants, 3 partial-log mutants, 1 unreachable coverage goal, 5 liveness controls, 2 fairness mutants of the shell; model outcome logs for the partial-log reduction | Every check above can fail, and the reduction rejects no valid log on the sampled behaviors |

The Lean proofs reach the whole program's source: the functional core, which holds every
decision, and the threads that drive it. Goose has no Perennial/Rocq path, so the source is proved
through this repository's own translator and runtime model, whose semantics for the subset is
stated and trusted. The compiler, gcc and the runtime's implementation are established only by
tests: MBT, trace validation and the Lean–Goose differential, all on the paths they run. [docs/design.md](docs/design.md) gives the
architecture, the α mapping, the assumptions, and what has been found so far.

## Layout

| Path | Contents |
|---|---|
| `spec/supervisor.qnt` | Model: state, guards `can*`, actions, `alpha`, invariants, vacuity witnesses |
| `spec/supervisor_test.qnt` | Unit runs, scenario by scenario |
| `spec/liveness.qnt` | Liveness under fairness: per-job crash budget, fairness conditions, the property and its controls |
| `spec/coverage.qnt` | Coverage goals: state predicates that targeted MBT traces must reach |
| `spec/instances.qnt` | Closed instances `small` (2w×3j) and `medium` (3w×5j) |
| `src/core.goose` | Functional core: `Sup`, `Ev`, one case function per action, `check`, `alpha`; the shell's decisions `finished`, `receive`, `dispatch` |
| `src/shell.goose` | Actors: supervisor (effects only), monitor (link), contained worker; the probe path |
| `src/wire.goose` | `spruce-trace-v1`, the single file format used in both directions |
| `src/mbt.goose`, `src/system.goose` | Executable roots: the MBT harness and the live system |
| `src/core_test.goose` | Core unit tests, mirroring `supervisor_test.qnt` |
| `tools/spruce.py` | Bridge: build, ITF→steps, trace→Quint replay, `mbt`/`tv`/`controls` |
| `tests/test_spruce.py` | Bridge and simulation-witness tests (codec, ITF, replay generation) |
| `spec/quint-tools.json`, `tools/quint_tools.py` | Per-platform evaluator archive and installed-tree authentication |
| `tests/test_quint_tools.py` | Offline evaluator cache-integrity and platform-selection controls |
| `spec/apalache-pin.json`, `tools/fetch_apalache.py` | Release and complete installed-file manifest; verified acquisition and cache checks |
| `proof/Supervisor/Model.lean` | The model in Lean: `State`, `Ev`, `apply`, `Reachable`, `partition`, `accounting` |
| `proof/Supervisor/Invariant.lean`, `Progress.lean` | Proofs: `reachable_inv`, `progress`, `stuck_without_workers` |
| `tools/qnt2lean.py`, `proof/Supervisor/Quint.lean` | Quint-IR-to-Lean translator for the spec's fragment, and its output for `spec/supervisor.qnt` (generated; `make proof` fails if stale) |
| `proof/Supervisor/Refinement.lean` | The model and the translated spec as one transition system: `init_iff`, `step_forward`, `step_backward`, `reach_iff`, `quint_inv` |
| `proof/Supervisor/Liveness.lean` | Executions, weak fairness, `liveness`, and the counterexamples `stall_without_fairness`, `livelock_without_crash_bound` |
| `tools/goose2lean.py`, `proof/Supervisor/GooseRt.lean`, `proof/Supervisor/Core.lean` | Goose-to-Lean translator for the core's subset, its runtime (`idx`, `setAt`), and its output for `src/core.goose` (generated; `make proof` fails if stale) |
| `proof/Supervisor/CoreRefines.lean` | The code refines the model: `abs` (Lean twin of α), `step_spec`, `check_ok`, `core_refines`, `core_never_aborts`, `core_step` |
| `proof/Supervisor/CoreDriver.lean` | The rest of the core: `core_alpha`, `next_take_accepted`, `next_take_eager`, `all_done_iff` |
| `proof/Supervisor/Shell.lean` | The live system: `Cfg`, `Step`, `Reach`, the token invariant `Good`; `shell_safe`, `shell_refines`, `shell_progress`, `shell_settled`, `shell_terminates`, `shell_infinite_runs_crash` |
| `proof/Supervisor/Threads.lean` | `shell.goose`'s threads translated (generated; `make proof` fails if stale) |
| `proof/Supervisor/Crash.lean` | The crash potential `Ψ`: each job crashes at most once |
| `proof/Supervisor/System.lean`, `Terminate.lean` | The threads simulate `Step`: `sys_safe`, `sys_refines`, `sys_settled`, `sys_terminates`, `sys_no_infinite_run`, `sys_progress` |
| `tools/goose-patches/ast-json.patch`, `tools/ast2lean.py`, `proof/Supervisor/GooseSem.lean`, `CoreOpt.lean` | `goose --ast-json`, its printer, the Goose subset's semantics, and the optimized core (generated; `make proof` fails if stale) |
| `proof/Supervisor/OptRefines.lean`, `OptCalls.lean` | The optimized core equals its source: `decode_ok`, `apply_*`, `check_ok'`, `next_take_ok`, `receive_ok`, `dispatch_ok` |
| `proof/Supervisor/OptThreads.lean`, `OptSup.lean` | Each optimized thread's requests are its machine's: `monitor_obs`, `sup_obs` |
| `proof/Supervisor/OptStart.lean` | The entry thread, from the block of `start` inlined into the optimized `main`: `start_obs` |
| `proof/Supervisor/GooseLift.lean` | Generic: threads that act alike one at a time act alike under `GooseRt.Run` (`lift_reach`, `lift_step`) |
| `proof/Supervisor/OptSystem.lean` | The optimized threads running together: `opt_sim`, `opt_fuel` and the `sys_*` theorems transferred, `opt_*` |
| `proof/Supervisor/OptMain.lean`, `OptWhole.lean` | The optimized `main` from `start` through `collect`, alone (`main_done`) and in the running system (`main_safe`, `main_trace`, `main_progress`, …) |
| `proof/Supervisor/OptArgs.lean` | The optimized `main` entire: `parse_int` (`parse_ev`), bad usage (`main_usage`), a bad argument (`main_badarg`), and a run's requests through the trace file's exact bytes (`main_runs`) |
| `proof/Supervisor/OptWire.lean` | The bytes `main` writes are the checker's trace file: header, steps and states framed as `Wire.lean` frames them (`trace_wire`, `main_file`) |
| `proof/Supervisor/OptFinal.lean` | `main`'s join and write as steps of the running system: no abort, no infinite run, no deadlock, every run ends, and the file written is the checker's file of a finished model run (`final_*`); restated with no translated code (`safe`, `terminates`, `no_deadlock`, `ends`, `writes`), so `goose2lean.py` is not trusted for them |
| `proof/OptDiff.lean` | Executes the optimized supervisor, `start` and `main` against what is expected of them on scripted messages (a test, not a proof) |
| `proof/Supervisor/Wire.lean`, `proof/Main.lean` | `lean_model`: the Lean model as an MBT target over `spruce-trace-v1` |
| `tools/lean-pin.json`, `tools/fetch_lean.sh` | Pinned Lean toolchain archive and its hash-verified fetch |
| `tools/check_apalache.py`, `tests/test_apalache.py` | Independent bounded SMT checks, controls and evidence-classifier tests |

## Run

You need Python 3.11+, gcc, cmake, Node 22+, and Lean 4 (`proof/lean-toolchain`: via elan, or `sh tools/fetch_lean.sh /abs/dir` on x86_64 Linux, then put its `bin` on `PATH`). Quint 0.33.1 is pinned in
`spec/package-lock.json`. For pinned platforms the Rust evaluator comes from
`tools/quint_tools.py` (per-platform pins in `spec/quint-tools.json`), and Apalache,
with the TLC it ships, from `tools/fetch_apalache.py` (`spec/apalache-pin.json`).
Both authenticate their complete installed trees before use. The evaluator repairs
a mismatched tree only from a hash-verified archive and authenticated stage;
Apalache retains its stricter refusal of damaged caches. The evaluator's
`QUINT_HOME`, if set, must be absolute, without `..`, and an ordinary directory.
`make verify`, `ptv`, `controls` and `solver` need Java 21+.

```sh
sh tools/build_goose.sh /abs/path/goose      # pinned compiler, hash-verified, built outside the repo
export GOOSE=/abs/path/goose/build/goose

make spec       # typecheck, 11 unit runs, bounded simulation of inv, vacuity witnesses
make verify     # Apalache bounded model checking: inv to depth 8, restart witness reachable
make live       # TLC: under fairness every submitted job is eventually done; 5 controls must fail
make live-large # opt-in: the same property on 4w×5j, 3w×6j and 3w×5j with budget 2 (~17 min)
make quint-tools-test  # offline evaluator cache-integrity controls
make unit       # Python bridge and integrity/solver tests + Goose core tests
make mbt        # 30 seeds (small and medium instances), 3 probes per model step
make cover      # one targeted MBT trace per coverage goal (spec/coverage.qnt); unreached fails
make tv         # live runs: 1w×1j … 16w×64j, poison moduli 0–4 (1: every first attempt crashes)
make ptv        # the same live runs as outcome-only logs, explained by TLC
make proof      # all translations (spec, Goose core, shell threads, optimized core) up to date, lake build (the proofs), axiom audit, leanchecker + nanoda re-check, then the Lean model as MBT target: 15 seeds, Quint-valid and = Goose
make controls   # every mutant must be detected
make check      # all of the above (unchanged runtime/model-testing coverage)
```

### Independent bounded solver checks

These need Java 21+, curl, Python 3.11+ and the locked Quint installation, but
**not** Goose, the Rust evaluator, a running Apalache server or a change to the
npm dependency tree. The installer honors `QUINT_HOME` (default `~/.quint`).

```sh
make solver-partition   # small: 8 steps; medium: 7 steps
make solver-accounting  # small: 10 steps; medium: 10 steps
make solver-controls    # real counterexamples for model mutations and reachability witnesses
make solver             # all eight checks in sequence
```

Each Make target provisions the pinned distribution through the verified
installer. After installation the runner is cache-only; it cannot trigger
Quint's automatic Apalache download. For example:

```sh
python3 tools/fetch_apalache.py --archive /path/to/apalache.tgz  # exact pinned release, offline
python3 tools/fetch_apalache.py --check                        # no download
python3 tools/check_apalache.py partition --instance small --steps 8
```

The runner returns 0 only when every requested expectation is met, 1 for a
confirmed unexpected counterexample or missing required witness, and 2 for
infrastructure failure/inconclusive solving. The Make targets fail on either
nonzero status. Each case saves its source snapshot and hashes, flattened JSON,
exact commands, solver log, result JSON and any counterexample in a fresh
`build/evidence/solver/` subdirectory. A damaged cache is refused, not repaired
or silently replaced; use a fresh private `QUINT_HOME` to reinstall.

The default bounds are deliberately modest: they cover paths with all five
actions, including crashes and restarts, while keeping partition SMT queries
tractable. The completion control checks a nine-step all-done path. The
checks concern bounded **model** safety only: they do not check deadlock
(terminal all-done quiescence is expected), liveness, unbounded correctness,
or implementation refinement.

### Evidence and CI

Artifacts go to `build/evidence/`: the ITF, the steps, the traces, and the generated `*_replay.qnt`.
CI (`.github/workflows/check.yml`) runs `make check` on every push to `main` and every PR,
as two jobs side by side (`make checks`, `make controls`), using a compiler built by `tools/build_goose.sh` and cached by its pin. It uploads `build/evidence/`.
A separate Java 21 solver job runs `make solver` and uploads its evidence even on failure;
no job runs Quint's automatic Apalache acquisition. To rerun one failing replay, use `make quint-tools && cd spec && npx --no-install quint test ../build/evidence/<name>_replay.qnt`.
