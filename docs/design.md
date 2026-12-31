# Design

## The system

The pool has *W* workers and *J* jobs. The supervisor hands a ready job to an idle worker, and
the worker then completes it or crashes while holding it. A crash returns the job to the ready set
and leaves the worker `Down` until a separate `Restart`.

```
main ──Rec(SUBMIT)──▶ supervisor ──spawn(w, job)──▶ monitor ──spawn_contained──▶ worker(job)
                       ▲   │                          │
                       │   └──Logged──▶ main          │ thread_wait: true  → Rec(COMPLETE)
                       └──────Rec(COMPLETE / CRASH)───┘              false → Rec(CRASH)
```

* **Functional core and actor shell.** `src/core.goose` holds the pure step function
  `step : Sup × Rec → Sup × bool`, the dispatch policy `next_take`, and every decision of the
  supervisor thread (`finished`, `receive`, `dispatch`). `src/shell.goose` only runs the effects:
  it receives, logs, spawns a monitor per `Take` and sends `RESTART` to itself.
* **One serialization point.** The supervisor is the only consumer of `Rec`. Its processing order
  is a total order of all events, and that order is the trace. Message-level interleaving is the
  only concurrency there is, because Goose threads share no memory.
* **Ownership at dispatch.** `Take` is the supervisor's own decision. It commits `Take(w, j)` and
  only then spawns `monitor(w, j)`, which runs job *j* in a worker contained for that job alone. So
  the supervisor knows who holds a job before any worker code runs.
* **Exactly one outcome per `Take`.** The monitor turns `thread_wait` into `Rec(COMPLETE)` when it
  returns `true` and `Rec(CRASH)` when it returns `false`, which is the BEAM link pattern. An abort
  anywhere in the worker, on any line, becomes the `CRASH` of the `Take` that started it.
* **Restart as a self-message.** Because of it, `Crash` and `Restart` are separate events in the
  log, and other events can fall between them, exactly as in the model.

## Spec ↔ code correspondence

| Spec (`spec/supervisor.qnt`) | Code (`src/core.goose`) |
|---|---|
| `type Slot = Idle \| Busy(int) \| Down` | `enum Slot { Idle, Busy { job }, Down }` |
| `ready`, `done`, `submitted` (sets) | `job: JobSt[..MAXJ]` with one status per job; the sets are its level sets |
| `canX(...)` (one per action) | the `guard` of `fn apply(e: Ev.X, s: Sup&)` |
| action `X` | the body of `apply(Ev.X)`. Case functions make `Ev` exhaustive at compile time |
| `partition`, `accounting` | `check(s)`: `assert`s after every `step`, probe copies included |
| `alpha : List[int]` | `alpha(s, out)` |

**α.** The vector is `[crashes, restarts, slot_0..slot_{W-1}, job_0..job_{J-1}]`. Slot codes are
Idle −1, Down −2, Busy(j) ↦ j. Job codes are 0 unsubmitted, 1 ready, 2 running, 3 done. Under
`partition`, α is injective on model states, so checking `alpha == v` at a step checks the whole
state. α is defined once on each side, in Quint and in Goose. The Python bridge never computes it.

## How each direction is checked

**MBT (model → code).**
1. `quint run --mbt` produces an ITF file.
2. `spruce.py` takes the action and its `nondetPicks` from each step and writes `spruce-trace-v1`
   steps. After each step it inserts *k* refusal probes, drawn uniformly over the 5 kinds and over
   identities one beyond each end of the valid ranges.
3. `build/mbt` loads the file with `from_bytes`, which verifies it, and feeds every step through
   the real `supervisor` thread and its queues.
4. The supervisor commits model steps. It answers each probe by stepping a *copy* of `Sup`; since
   `Sup` is a flat value, the copy is a plain assignment.
5. The supervisor's own log, which holds the states and probe answers, is then validated like any
   other trace.

**Trace validation (code → model).** `spruce.py` turns a trace into a Quint run:
- `init` is checked against `alpha == v0 and inv`.
- Each committed step becomes `expect(X(args), alpha == v and inv)`.
- Each probe adds `canX(args)` or `not(canX(args))` to the preceding condition, plus a check that
  the state did not change.

So the check covers both directions of enabledness: accepted ⟺ enabled. A refused *committed* step
is never a model behavior and fails before Quint runs.

The run is emitted as a **balanced `then` tree**. `then` is associative. A left-nested chain nests
as deep as the trace is long and exceeds the Rust evaluator's recursion limit at roughly 150 steps.
The tree nests only ⌈log₂ n⌉ deep.

## Assumptions (stated, not checked)

1. **Completion means normal termination.** A worker that returns has done its job; the monitor
   reports `COMPLETE` only then. Work with external effects would need those effects to be
   idempotent, because a crash after an effect re-runs the job (at-least-once).
2. **The model ends when the work does.** The live supervisor stops once every job is done and no
   restart is pending. Since the shell-fairness checks, this is **checked on every live trace**
   rather than assumed: the replay requires `settled` in the final state (all submitted work
   done, no worker held or Down), so a run cannot end early, and a run that does not end times out
   and fails `make tv`. Process exit after the supervisor stops is still outside the model.

An earlier design had long-lived workers pulling from a shared `Assign` queue and reporting
`TAKE` themselves. A worker that died between dequeuing and reporting lost its job silently, and
the spec could not see it. Moving `Take` into the supervisor and making workers one-per-job
removed that window by construction, with no change to the spec.
3. **The trusted base** is the Goose compiler (~30k lines of C++, written largely by AI), gcc, and
   the Goose runtime's queues and threads. MBT and trace validation run the compiled binary, so they
   test compiler and code together, on the paths they visit. The whole program's *source* (core,
   shell decisions, and the threads of `shell.goose`) is proved against the model (see "The live
   system, from its code"), through `tools/goose2lean.py` and the runtime model `GooseRt.lean`; its
   compiled code is not.
4. **Coverage is bounded.** MBT covers the seeds it is given, at 30–60 steps on 2w×3j and 3w×5j.
   Trace validation covers whatever schedules the OS produced. Neither gives exhaustive coverage of
   the implementation's state space.

## Findings

* **Why `ready` is a set.** In the earlier pull design, workers dequeued in FIFO order, but their
  `TAKE` reports reached the supervisor in thread order, so a FIFO model rejected correct live
  traces. With dispatch in the supervisor, the set now has a better reason: it leaves the dispatch
  policy open, and `next_take` (lowest idle worker, lowest ready job) is one refinement of it.
* **Bug found by refusal probes.** `Complete(w, −1)` on an idle worker passed the guard, because
  `held(Idle) = −1 = job`, and then indexed `job[−1]`. Goose's bounds check made this a clean abort.
  The guard now requires `has_j` first. The regression is pinned in `core_test.goose`, in
  `guardsTotalTest`, and as the control `complete-idle-regression`. Positive-only MBT could not have
  found it, because the model never generates a disabled event.
* **Goose pitfall: variant-typed queue messages.** `qput(Ev.Fine { … })` enqueues on the queue for
  the *variant* type `Ev.Fine`, so `qget<Ev>()` never receives it and blocks forever. A
  single-thread reproducer hangs at the pinned revision. Every cross-thread message here is
  therefore a plain struct (`Rec`, `Logged`).
* **Rust evaluator recursion limit.** This is what the balanced `then` tree works around (see
  above).

## Dependency risk resolved: `tar` in Quint

`@informalsystems/quint` 0.33.1 requires `tar` ^7.5.13. Every 7.x release carries security
advisories (20 Dependabot alerts on 7.5.24), fixed only from 8.0.2 on. On 2026-12-05 these were
first accepted, then removed as follows.

* **Override.** `spec/package.json` sets `"overrides": { "tar": "8.1.3" }`, and `npm audit` is
  clean. But Quint's only use of `tar`, `pipeline(res.body, tar.extract({ … }))` when it unpacks a
  downloaded Apalache, fails under 8.x with `ERR_MISSING_ARGS`.
* **Pinned Make targets avoid that download path.** `fetchApalache` uses an existing
  `$QUINT_HOME/apalache-dist-<version>/apalache/bin/apalache-mc` without downloading anything.
  That slot is filled only by `tools/fetch_apalache.py` (`spec/apalache-pin.json`, see "Bounded
  solver layer"), which `make verify`, `ptv`, `controls` and `solver` depend on. The Rust
  evaluator, which Quint would otherwise fetch through the rate-limited GitHub API, is installed by
  `tools/quint_tools.py` from per-platform pinned URLs in `spec/quint-tools.json`, extracted with
  the system `tar`. Both refuse to run if their pinned version differs from the constant in the
  locked Quint (`DEFAULT_APALACHE_VERSION_TAG`, `QUINT_EVALUATOR_VERSION`).
* **Evidence.** `make verify` runs `quint verify` under `tar` 8. Starting from an empty
  `QUINT_HOME`, the same command fails while unpacking unless the verified install is in place, so
  a passing run shows node `tar` was not used.
* **Evaluator installed-tree authenticity.** The archive marker is metadata, not an
  authentication of the executable. Each asset in `spec/quint-tools.json` has an
  `installed_tree` manifest derived directly from the archive matching its existing SHA-256
  pin. The complete path set, types, regular-file sizes and SHA-256s, and POSIX modes
  (including the versioned root and marker) must match on every reuse. Unexpected, missing,
  linked, nonregular or modified entries are not authenticated hits. A repair checks the
  pinned archive before extracting with system tar into private staging and checks the
  resulting tree before replacing the versioned directory. Failure stops the dependent
  target before invoking Quint. The separate Apalache installer remains the sole
  Apalache acquisition path and continues to refuse a damaged existing distribution.
  Standalone MBT/TV now also require the evaluator gate; the separate solver targets
  remain independent of it. The CI cache key contains architecture, pin files and both
  verifier sources, but is not itself evidence of authenticity. The offline tests
  (`make quint-tools-test`, also in `make unit`) use inert fixtures, never executed.
* **Upgrading Quint.** Update `spec/apalache-pin.json` and `spec/quint-tools.json`. Both
  installers refuse to run while they disagree with the locked Quint. To derive an evaluator
  candidate manifest after reviewing the new archive SHA-256 pin, run
  `python3 tools/quint_tools.py --tree-pin evaluator linux-x64 /absolute/path/to/archive.tgz`
  for each exact asset key. It first checks the archive pin, then prints the candidate from
  ordinary tar members without installing, changing pins or executing an asset. Review the
  manifest and run the offline tests, fresh/warm installation and `make check`.
  A changed release layout must be reviewed; links and special files are not silently
  accepted. Keep the Apalache pin/installer and bounded solver protocol separate. Drop the
  override once a Quint release supports `tar` 8
  ([quint-co/quint#2110](https://github.com/quint-co/quint/issues/2110)).
* **Residual boundary.** Integrity is against trusted repository pins at verification
  time, not against a concurrent cache writer, compromised host or arbitrary runtime
  injection. The evaluator keeps the exact Linux/macOS x64/arm64 selection and explicit
  unverified fallback on unpinned hosts. On POSIX, file modes are checked, not ACLs or
  extended attributes. For evaluator-guarded Make targets, `QUINT_HOME` must be absolute,
  without `..`, and not a link so the consumer uses the checked directory. Direct
  Quint/bridge invocations without preflight are outside this guarantee. Calling
  `quint verify` with an `--apalache-version` other than the pinned one invokes Quint's
  own download path, incompatible with the tar 8 override.

## Bounded solver layer (2026-12-06)

**Acquisition and compatibility.** `spec/apalache-pin.json` pins the exact POSIX archive
`v0.62.4/apalache.tgz` (asset 633378609, 192038403 bytes); the SHA-256 agrees with the
[release checksums](https://github.com/apalache-mc/apalache/releases/download/v0.62.4/sha256sum.txt),
the [release API](https://api.github.com/repos/apalache-mc/apalache/releases/tags/v0.62.4)
and the downloaded file. This is a content pin, not a claim that the release tag is immutable
or an independent signature. The installer checks Quint's manifest, lock, installed version
and actual default Apalache tag before using the pin. It downloads over HTTPS into a private
staging directory (or accepts the same archive from disk), verifies the entire compressed file
before reading it, then copies only the exact manifest of directories and regular files.
Archive metadata never chooses filesystem destinations or file modes. Each installed file is
checked by size, mode and digest; the finished tree is moved into Quint's
`QUINT_HOME/apalache-dist-<version>/apalache` slot atomically. Warm installs and solver
preflight check the entire tree again. A missing or changed entry fails closed rather than
falling back to a download from Quint. Cache directories must be owned by the operator and
not group/world-writable. This is not a sandbox against a compromised local account,
Java runtime or trusted release.

**Source binding.** `tools/check_apalache.py` snapshots the exact
`instances.qnt` and `supervisor.qnt`, then calls the pinned local Quint compiler with
`--target=json --flatten=true --init=init --step=step --invariant=<name>`. It checks the
flattened module, concrete worker/job sets and all three generated aliases (`q::init`,
`q::step`, `q::inv`) before invoking the hash-checked JAR locally. Apalache reads this
Quint JSON directly. No Quint-managed server, unverified existing server, or automatic
download is used; the JAR, config, init, step, invariant, solver and bound are explicit.
The JAR digest is also checked before and after each case. The run uses an empty explicit
config, isolated Java temporary/home directories, incremental Z3, and a fixed
invariant-checking mode. No random transitions are requested.

| Check | small (2 workers, 3 jobs) | medium (3 workers, 5 jobs) |
|---|---:|---:|
| `partition` | 8 steps | 7 steps |
| `accounting` | 10 steps | 10 steps |

Each query has a 60-second SMT limit and each check a 300-second wall limit. Bounds can be
raised explicitly through the runner; an inconclusive check remains a failure. Deadlock
checking is explicitly disabled: the existing model naturally becomes quiescent when all
jobs finish. This is **safety only**, not a deadlock or liveness theorem, and it says nothing
about unbounded runs or implementation refinement.

**Outcome contract.** Exit 0 from Apalache is insufficient. In the December 6 deeper
partition trial, Apalache returned 0, printed the requested bound's no-error message, but
reported `SmtTimeout` and assumed unresolved queries held. The runner requires
`NoError`, the actual requested length, invariant checks at each state depth from zero
through the bound, and the OK exit marker, with no timeout or violation evidence.
A real invariant violation must have exit 12, the `Error` outcome,
a matching state-invariant violation message and a fresh, parseable ITF trace.
The runner checks the ITF's variables, initial state, step count and falsified predicate
independently; it is not an independent proof of trace reachability. Missing certificates,
ambiguous logs, invalid inputs, timeouts, deadlock or failed Java/setup are infrastructure
failures, never accepted negative controls. Evidence records sources, SHA-256s, exact
commands, exit codes, logs, and the actual bound and outcome. A separate CI job checks
the solver layer without the compiler/runtime job; the existing `make check` remains.

**Negative solver controls.** Two one-anchor model mutations on private source copies
remove crash requeue and restart accounting, respectively. They must find genuine
`partition` and `accounting` counterexamples within 3 and 4 steps. The unchanged
model's `neverRestarts` and `neverAllDone` must also be violated within 4 and 9 steps.
These are additional to, not replacements for, the existing code/trace mutants and
simulated vacuity witnesses. The simulation witnesses now also require Quint's
structured `violation` status and a nonempty trace, rather than accepting any nonzero exit.


## Controls

`make controls` mutates the code and the traces. Each mutant must be detected:

| Mutant | Detected by |
|---|---|
| `crash-loses-job` | `partition` assert |
| `take-ignores-busy` | an accepted probe, then the `partition` assert on the probe copy |
| `restart-uncounted` | `accounting` assert |
| `resubmit-allowed` | probe disagreement |
| `alpha-idle-down-swapped` | state mismatch in the replay |
| `complete-idle-regression` | probe, out-of-bounds abort |
| `lean-crash-loses-job` (Lean model: a crash drops the job) | `lake build` fails in `Invariant.lean` |
| `lean-restart-unfair` (restart dropped from the fair events) | `lake build` fails in `Liveness.lean` |
| `spec-crash-drops-job` (`supervisor.qnt`: a crash no longer requeues) | re-translated, `Refinement.lean` fails |
| `qnt2lean-exclude-as-union` (translator) | re-translated, `Refinement.lean` fails |
| `lean-sorry` (the induction step of `reachable_inv` replaced by `sorry`) | axiom audit (`sorryAx`) and `nanoda`, each on its own |
| `lean-alpha-idle-down-swapped` (Lean α) | `lake build` fails in `CoreDriver.lean`: the code's α is proved equal to the Lean α (`alpha_spec`) |
| `core-crash-forgets-job` (`core.goose`: a crash no longer requeues) | re-translated, `CoreRefines.lean` fails |
| `core-check-off-by-one` (`core.goose`: the accounting assert off by one) | re-translated, `CoreRefines.lean` fails (`check_ok`) |
| `goose2lean-eager-and` (translator: `&&` evaluates both sides) | re-translated, `CoreRefines.lean` fails: an unguarded index can abort |
| `core-next-take-any-live-worker` (`next_take` picks a busy worker too) | re-translated, `CoreDriver.lean` fails (`next_take_spec`) |
| `core-alpha-counters-swapped` (`alpha` emits restarts before crashes) | re-translated, `CoreDriver.lean` fails (`alpha_spec`) |
| `shell-crash-not-restarted` (`receive` names no worker to restart) | re-translated, `Shell.lean` fails |
| `shell-pending-not-counted` (`receive` does not count the pending restart) | re-translated, `Shell.lean` fails |
| `shell-finished-ignores-restarts` (the loop guard ignores pending restarts) | re-translated, `Shell.lean` fails |
| `core-alpha-out-one-short` (`K_MAX` one less: `alpha`'s last push overflows `out`) | re-translated, `CoreDriver.lean` fails (`alpha_run`) |
| `core-jobs-past-capacity` (`sup_new` admits `MAXJ + 1` jobs: the last push overflows `job`) | re-translated, `CoreRefines.lean` fails (`sup_new_eq`) |
| `shell-pending-overflows` (`pending = pending + 2147483647 - 2147483646`: same value, `i32` overflow on the way) | re-translated, `Shell.lean` fails (`receive_spec`) |
| `thread-outcome-from-wrong-worker` (`shell.goose`: the monitor reports worker 0) | `Threads.lean` re-translated, `System.lean` fails |
| `thread-take-snapshot-stale` (`shell.goose`: a take is logged with the state from before it) | `Threads.lean` re-translated, `System.lean` fails |
| `outcome-from-wrong-worker` (shell) | live refusal: `Complete(0, j)` while worker 0 holds another job |
| trace: state bit flipped, step dropped, probe answer flipped | Quint replay rejects each |
| partial log: an outcome repeated, a crash after all work is done, an unknown worker | TLC finds no explaining behavior for any |
| liveness (`make live`): each fairness condition dropped, none at all, model crash drops the job | TLC finds a violating behavior for each |
| shell fairness: dispatch deferred after a Complete, RESTART never sent (the books closed without it) | live replay fails while the safety replay passes |
| partial-log reduction: outcome logs of unconstrained, non-canonical model behaviors | each must be *accepted* |
| optimized core: printer reads `i32` as 16 bits, or `<` as `≤`; core forgets a crashed job; `sorry` in `receive_ok` | `OptRefines.lean` / `OptCalls.lean` fail to build; the `sorry` is refused by the axiom audit and nanoda |
| `lean-lift-sorry` (`sorry` in `local_sup`, the lifting's premise) | axiom audit and `nanoda`, each on its own |
| `opt-*`: nine edits of the optimized supervisor, three of `start` and six of `collect` in `CoreOpt.lean`, source unchanged (listed under "The optimized threads, running together" and "`main` draining the Logged queue") | `OptSup.lean`, `OptStart.lean` or `OptMain.lean` fails to build, *and* `OptDiff.lean` executes a run on which the mutant differs from what is expected |

A mutant's anchor text must occur exactly once. Otherwise a refactor could silently turn a mutant
back into the unmutated program.

## Targeted coverage

Uniform `oneOf` simulation reaches some situations only by luck. Using `--witnesses` over the
`make mbt` budget for `medium` (20 traces × 60 steps), the two completion goals were reached in
0/20, 2/20 and 1/20 traces at seeds 100, 200 and 300. The `make mbt` seeds start at 100, so its
runs never finished all the work in the presence of crashes.

`spec/coverage.qnt` names goals as state predicates:

| Goal | Holds when |
|---|---|
| `allDown` | every worker is Down |
| `crashBesideBusy` | one worker is Down while another holds a job |
| `restartWithBacklog` | after a restart, no worker is Down and two or more jobs are ready |
| `allBusy` | every worker holds a job |
| `doneDespiteCrashes` | all jobs are done after at least 3 crashes |
| `quiescent` | all jobs are done, and every crash has been restarted |

For each goal, `make cover` asks the simulator for a behavior that violates `not(goal)`, so the
trace ends where the goal holds. It then replays that trace through `build/mbt` with probes and
validates the result like any other MBT trace. A goal that no run reaches within the sample budget
fails the target, and `make controls` checks that failure with an unreachable goal. The approach is
the same as for the vacuity witnesses, applied to the implementation instead of only the model.

## Coverage of one `make check`

| | Submit | Take | Complete | Crash | Restart |
|---|---|---|---|---|---|
| MBT committed steps (30 runs) | 130 | 480 | 43 | 415 | 390 |
| MBT probes: accepted / refused | 52 / 858 | 74 / 826 | 24 / 845 | 164 / 687 | 144 / 790 |
| Live trace validation steps (6 runs) | 125 | 174 | 125 | 49 | 49 |

Uniform `oneOf` makes MBT runs crash-heavy, and live runs make up for the thin completion paths.
Both answers of every guard are exercised.

## Partial-log trace validation

Full-state replay assumes the log carries α after every step. A production log usually would not.
`make ptv` keeps only what the monitors report, the sequence of `Complete(w, j)` and `Crash(w)`,
and asks whether **some** behavior of the model emits exactly that sequence. Submit, Take and
Restart, the dispatch choices and all states are hidden, so the checker has to solve for them.

`tools/spruce.py` generates a module `partial` over the supervisor instance. It adds a cursor
`idx` into the observation list `OBS`. Hidden actions leave `idx` unchanged, an observed action
is enabled only if it equals `OBS[idx]` and then advances `idx`, and the invariant
`unmatched = idx < length(OBS)` is violated exactly when some behavior has emitted the whole log.
A counterexample means accept, and "no violation" means reject.

**Backend.** Apalache (SMT, bounded) needed more than 9 minutes on 3 workers × 5 jobs at the
bound 4·|OBS|. TLC (explicit state, through Quint's `--backend=tlc`, using the jar in the pinned
Apalache install) is exhaustive on a finite space and needs no bound.

**Reduction.** Even under TLC the unreduced space explodes: the 4×12 run did not finish in 9
minutes, because hidden Submits and Takes interleave freely. The generated module therefore
searches only canonical behaviors, defined as follows:

* all jobs are submitted first, in ascending order (`lowest`, `primed`);
* `Take(w, _)` and `Restart(w)` happen only when `OBS[idx]` is w's event (`focus`).

This is complete for the existence question. Every guard is monotone in `submitted` and `ready`;
`Take(w, _)` and `Restart(w)` write only w's slot, `ready` and `restarts`, which no guard reads;
and in the original behavior no other worker can take the job w holds. So any explaining behavior
can be reordered into a canonical one: submit everything early, and push each hidden step on w
forward to just before w's next observation. The reduction is also sound, since canonical
behaviors are behaviors of the model. With it, all seven live configurations, up to 16 × 64, are
explained in under a minute in total.

What this adds over full-state replay: the outcome stream alone is consistent with the protocol.
That is the check an operator could run on a deployed pool that logs only results. Its strength is
bounded by the observation, so a log that drops a Take but keeps every outcome is still explained,
whereas the full-state replay (`step-dropped`) catches it.

**Completeness, empirically.** `make controls` also generates unconstrained model behaviors
(`quint run --mbt`), whose hidden steps fall in arbitrary order, projects each to its outcome log,
and requires every log to be explained. It also requires at least one of those behaviors to be
non-canonical (`canonical` in `tools/spruce.py`), so the control cannot pass vacuously. On the
first run, all 12 sampled behaviors (6 small, 6 medium) were non-canonical and every log was
explained.

## Liveness

Safety says no job is ever in two places; it does not say a job is ever done. `spec/liveness.qnt`
states the progress property and the assumptions it needs, and TLC checks it exhaustively:

    live  ≜  Fair ⇒ ∀ j ∈ JOBS. submitted(j) ~> done(j)
    Fair  ≜  WF(dispatch) ∧ ∀ w. WF(Complete(w, ·)) ∧ ∀ w. WF(Restart(w))

**Assumptions, and who discharges them.**

| Assumption | In the model | In the shell |
|---|---|---|
| Finitely many crashes per job | each job may crash its worker at most `B` times (2 small, 1 medium), counted in `jobCrashes` beside the model; the only change to `step` | an environment assumption: a job that crashes its worker forever is never done. The fault injection meets it with `B` = 1: a poisoned job crashes on its first attempt only |
| WF(dispatch) | some Take happens while one stays enabled | stronger: `next_take` runs after every event until no Take is enabled |
| WF(Complete(w, ·)) | a busy worker eventually reports | the worker terminates (a job's own obligation); the monitor's `thread_wait` turns any end into exactly one report |
| WF(Restart(w)) | a Down worker is eventually restarted | every committed CRASH self-sends RESTART |

Quint's TLC configuration has `INIT` and `NEXT` but no `SPECIFICATION`, so the fairness has to
appear as the antecedent of the property rather than in the spec. That is the same thing for
checking, and it keeps every assumption visible in one formula.

The budget is per job, not global, so it admits every behavior in which each job crashes up to
`B` times, including all jobs crashing at once. An earlier global budget (at most `B` crashes in
total) checked a strictly smaller set of behaviors. The fairness actions (`dispatch`, `report`,
`restart`) leave `jobCrashes` unchanged, as their steps in `liveStep` do; TLC requires `WF_vars(A)`
to fix every variable in `vars`.

**Results.** `live` holds on small (3,254 distinct states, complete) and medium (156,153 states,
about 45 s). Five controls must each be violated, and are:

* `withoutDispatch`, `withoutReports`, `withoutRestarts`: dropping any one fairness condition
  allows a behavior that stutters with a job pending, so every condition is necessary;
* `unfair`: no fairness at all;
* a model mutant in which a crash drops the job instead of requeueing it.

**The shell's side, checked on traces.** Two of the fairness conditions are the shell's own
obligations, and every live trace (`make tv`) now checks them as model predicates in the replay
(`to_quint(live=True)`):

* `not(takeEnabled)` holds in the state before every event that is not a Take, and at the end:
  the supervisor takes its next event from the queue only once no Take is enabled. This *eager
  dispatch* implies WF(dispatch) on the run.
* `settled` holds at the end: all submitted work is done, and no worker is held or Down. Every
  crash was followed by its restart (WF(Restart)), and every Take by its report.

Eager dispatch is the same as one Take per event. An event adds at most one idle worker or one
ready job, so after eager dispatch at most one Take is ever enabled. A "one Take per event" mutant
is therefore equivalent to the original and is not a control.

Two shell mutants stay safe but break an obligation. `make controls` counts one as caught only on
a run that ends, passes the safety replay and fails the live one, so a hang never counts:

| Fairness mutant | Breaks | Caught on |
|---|---|---|
| `dispatch-deferred-after-complete`: after a Complete, skip dispatch while another worker is busy | eager dispatch | 3:9:1, 4:12:3 (15/15 repeated runs) |
| `restart-never-sent`: no RESTART self-message for a crash | `settled` (a Down worker at the end) | 3:9:4, 4:12:4 (10/10) |

Each mutant runs on configurations where it terminates. Forgetting dispatch outright, or
restarts where crashes reach the worker count, makes runs hang, and so do the first attempts
`dispatch-skipped-after-complete` and `stops-before-restarts`. The second of those never even
fired: the self-sent RESTART always overtook the last completion.

**Larger instances (`make live-large`, opt-in).** `live` also holds on three instances that are
too slow for `make check`. The cost grows with the number of crash patterns, not only with
size:

| Instance | Budget per job | Distinct states | Time |
|---|---|---|---|
| 3 workers × 5 jobs (`make live`) | 1 | 156,153 | ~45 s |
| 4 workers × 5 jobs | 1 | 508,329 | ~3.5 min |
| 3 workers × 5 jobs | 2 | 998,103 | ~5 min |
| 3 workers × 6 jobs | 1 | 1,083,313 | ~8.5 min |

The controls run on the small instance only. They show that the check can fail, and that does
not depend on size.

Scope: the worker's termination (WF(Complete)) remains the job's obligation, and the per-job crash
budget the environment's. The trace checks cover the runs that were made, not all schedules.

## Proofs (Lean 4)

`proof/` restates the model in Lean 4 (core only, no Mathlib) as one executable function
`apply : Ev → State → Option State`, with `none` for a refused event, and proves, for **every**
number of workers W and jobs J:

| Theorem | Statement |
|---|---|
| `reachable_inv` | `Reachable W J s → partition s ∧ accounting s` |
| `progress` | `Reachable W J s → 0 < W → submitted j → ¬done j → ∃ e, (apply e s).isSome` |
| `stuck_without_workers` | with W = 0 and J = 1, after `submit 0` no event is enabled, so `0 < W` is needed |
| `liveness` | for an execution `x : Exec W J` with `0 < W`, crashes bounded by some C, and `WF e` for every fair `e`: `submitted j` at n ⇒ `done j` at some m ≥ n |
| `stall_without_fairness` | an execution with no crashes that submits and then stutters forever: fairness is needed |
| `livelock_without_crash_bound` | a weakly fair execution that takes, crashes and restarts one job forever: the crash bound is needed |

`reachable_inv` is the unbounded counterpart of the Apalache depth-8 check and the simulations.
It goes by induction over `Reachable`, with a strengthened invariant `Inv`: the two invariants,
plus no state outside the id ranges, plus every busy slot holding an in-range job. Each of the
five events preserves `Inv`. `progress` rules out deadlock with unfinished work.

**Liveness** (`Liveness.lean`) is about executions: `Exec W J` is a sequence of states from `init`
in which each step is an event or a stutter. The fair events are the supervisor's own (take,
complete, restart); submit is the client and crash the environment. `WF e` says that if `e`
stays enabled from some point on, it is eventually taken. The proof has three steps:
1. while crashes stay at most C, every event strictly lowers
   `3·(C − crashes) + 2·#unsubmitted + #ready + #not-done + #down`, a natural number;
2. so every execution eventually stutters forever (`Exec.quiesces`);
3. in that last state, any enabled fair event would be enabled forever and never taken, against
   `WF`. A fair event always changes the state, so a stutter is not one. By `fair_progress`
   (`progress` with the enabled event always fair), every submitted job is then done.

This is the unbounded counterpart of `make live`. The hypotheses compare with TLC's as follows:
- **crashes:** TLC gives each job its own crash budget, which bounds the total; the theorem needs
  only that the total is bounded, so the TLC setting is a special case;
- **fairness:** TLC states weak fairness per action group (dispatch; `Complete(w, ·)` per worker;
  `Restart(w)` per worker), the theorem per concrete event. Both are used only at a state that
  never changes again, where every grouping amounts to the same thing: a fair event cannot stay
  enabled there.

The three hypotheses are each needed: `stuck_without_workers`, `stall_without_fairness` and
`livelock_without_crash_bound` are counterexamples for dropping each one. They are the Lean
counterparts of the TLC liveness controls.

**How the restatement differs from Quint:**
- ids are naturals: negative wire ids decode to no event, which the model refuses, as Goose does;
- sets are characteristic functions over `0..W-1` and `0..J-1`, counted with `count`;
- `accounting` is stated over Nat as `crashes = restarts + downCount`.

**The model is the Quint spec** (`Refinement.lean`). `tools/qnt2lean.py` translates
`spec/supervisor.qnt` into Lean (`Supervisor/Quint.lean`), working from the JSON IR that Quint's
own parser and type checker produce. `abs` maps a model state to a translated Quint state: Nat
ids become Ints, Bool-valued sets become Int predicates, and slots map constructor by
constructor. For `0 < W` and `0 < J`:

| Theorem | Statement |
|---|---|
| `init_iff` | the Quint initial state is `abs (init W J)`, and only it |
| `step_forward` | every model step from a reachable state is a Quint `step` between the abstractions |
| `step_backward` | every Quint `step` from `abs s`, with s reachable, is the abstraction of a model step |
| `reach_iff` | the Quint-reachable states are exactly the abstractions of model-reachable states |
| `quint_inv` | every Quint-reachable state satisfies `inv` exactly as `supervisor.qnt` states it |

`quint_inv` is the unbounded counterpart of `make verify` (Apalache, depth 8). The hand
restatement is no longer trusted: only the translator is.

**The translator** handles just the fragment the spec uses and refuses anything else. Its
semantics, stated in its header:
- int becomes `Int`, bool becomes `Prop`, and the sum type becomes an inductive;
- constant sets become lists, and variable sets become predicates;
- `size`, `filter` and `forall` are supported only over constant sets;
- maps become total functions;
- actions become relations between `s` and `s'`, and `nondet x = oneOf(C)` becomes `∃ x ∈ C`.

Two simplifications are assumed, not checked:
- Quint's map-domain errors are not modelled. The spec guards every `get` and `set` with
  `WORKERS.contains`.
- Constants are duplicate-free lists; `consts` builds them from `List.range`.

`make proof` regenerates the translation and fails if it differs from the committed file.
Controls:
- a spec mutant (a crash drops the job) breaks `Refinement.lean` once re-translated;
- a translator mutant (`exclude` read as union) does too.

**Finding.** The positivity hypotheses come from the spec. Its `step` draws a worker and a job
with `oneOf` before choosing an action, so with no workers (or no jobs) nothing is enabled, not
even `Submit`. The model has no such coupling, and `stuck_without_workers` uses W = 0. The two
systems coincide exactly when both sets are nonempty, which is every instance checked.

**Tying the Lean model to Goose.** `lean_model` reads `steps.bin`, applies `apply`, answers
probes, and writes `trace.bin` with α. `make proof` then requires, for 15 generated paths with
probes:
- the Lean trace passes the Quint replay, as the Goose `mbt` trace must; and
- the Lean trace is byte-identical to Goose's on the same steps.

So, on the paths run, the proved model, the Quint model and the implementation agree on α and on
which events are enabled. Since `reach_iff`, the Quint-replay half re-checks the wire codec and α
rather than the model; the byte equality with Goose is the part that tests the implementation.

**Trusted base:**
- the Lean 4.37.0 kernel and its three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
  `make proof` audits each theorem's axioms, so a `sorry` fails the target rather than only
  warning;
- less than the Lean kernel alone, because `make proof` re-checks the proofs twice outside the
  elaborator:
  - `leanchecker` replays every module in Lean's kernel;
  - `nanoda`, an independent kernel written in Rust and shipped in the pinned toolchain, checks the
    exported closure of every audited theorem (`AUDITED` in `tools/spruce.py`; 6,103 declarations) with only the standard
    axioms permitted, so a `sorry` fails there as well. `lean4lean`, also shipped, cannot read
    this Lean version's `.olean` files, so it is not used;
- the wire codec in `Wire.lean`, which is not proved; conformance exercises it.

**Controls:**
- a model mutant (a crash drops the job) breaks the build in `Invariant.lean`;
- dropping restart from the fair events breaks the build in `Liveness.lean`;
- a `sorry` in the induction step is caught by the audit and by `nanoda`, each on its own;
- a spec mutant and a translator mutant each break `Refinement.lean`;
- an α mutant now breaks `CoreDriver.lean`, since the code's α is proved equal to the Lean α.

The toolchain comes from `tools/fetch_lean.sh`: a pinned release archive with its SHA-256 in
`tools/lean-pin.json`, cached in CI on that pin.

## The Goose core, proved

`tools/goose2lean.py` translates the functional core, `src/core.goose`, into a shallow Lean
embedding (`proof/Supervisor/Core.lean`). It reads the compiler's own parse, printed back by
`goose --dump`, so precedence and desugaring (`guard`, compound conditions) are the compiler's,
and it refuses anything outside the subset the core uses rather than approximating it. Its
semantics, stated once in its header and in `GooseRt.lean`:
- a function with a reference parameter `s: Sup&` is a computation in `StateT Sup Option`; any
  other is in `Option`; `none` is an abort (a failed `assert`, an index out of bounds);
- `a[i]` and `a[i] = v` abort outside `0 ≤ i < len`, as Goose does; `&&`, `||` short-circuit;
- integers are `Int`; enums with fields carry a structure per variant; the `apply(e: Ev.V, ..)`
  overloads become `apply_V` and a dispatcher `apply`.

`CoreRefines.lean` relates that code to the model through `abs : Sup → State`, the Lean twin of
α (a job is ready, done or submitted by its `JobSt`; a slot maps to the model's slot). `GReach nw
nj` is every state the code reaches from `sup_new nw nj` by `step` on **any** records. For every
`nw`, `nj` and every such state `g`:

| Theorem | Statement |
|---|---|
| `core_refines` | `Reachable nw nj (abs g)`, so `core_inv`: the model's `partition ∧ accounting` hold of `abs g` |
| `core_never_aborts` | `(step r).run g ≠ none` for every record `r`: no `assert` fires (in `check` or `sup_new`), no index is out of bounds |
| `core_step` | for `r.kind < PROBE`, `step r` returns `(b, g')` with `Wire.step (abs g) r = (abs g', b)`: the code accepts exactly what the model accepts and moves the abstraction exactly as the model does; a refusal leaves `g` unchanged |

The proof goes event by event (`submit_spec` … `restart_spec`: each guard is equivalent to the
model's, each update maps to the model's under `abs`), then `check_ok`: on a well-formed state
whose abstraction satisfies the model's inductive invariant, `check`'s three loops count exactly
the model's `downCount` and `holders`, so every assert holds. The core's runtime asserts are thus
proved never to fire; in the live system they remain as a guard on what the proof does not cover.

**Trusted, for this layer:**
- `tools/goose2lean.py` and `GooseRt.lean`: their reading of the subset is Goose's semantics.
  The code-to-model mutants show that the proof depends on what they emit, not that they are
  right; the MBT byte equality between `lean_model` and Goose tests the same reading indirectly;
- the compiler's parse (`--dump`), and everything after it: the C it emits, gcc, the runtime;
- since "Overflow and capacity" below, integer overflow and array capacity are modelled and
  proved not to fire, but for one stated case: `crashes++` at 2³¹ − 1 (`core_never_aborts`).

`CoreDriver.lean` covers the rest of the core, what the shell calls besides `step`:

| Theorem | Statement |
|---|---|
| `core_alpha` | on every reachable `g`, `alpha` leaves exactly `Wire.alpha (abs g)` in `out`, whatever it held: the code's α is the Lean α that `lean_model` emits and the Quint replay checks |
| `next_take_accepted` | on every reachable `g`, a take `(w, j)` with `w ≥ 0` from `next_take` is accepted by `step`, so the shell's `abort("next_take proposed a disabled Take")` never fires |
| `next_take_eager` | `next_take` returns `w < 0` only when the model enables no take at all |
| `all_done_iff` | `all_done` returns true exactly when every job is done in the model |

`next_take_eager` is the core half of the eager-dispatch obligation the liveness proof assumes
(weak fairness of take): the shell loops on `next_take` until it proposes nothing, and by this
theorem that is exactly when no take is enabled. The loop itself is the shell's, and stays
checked on live traces. `alpha` pushes `2 + W + J` values onto `out`, of capacity
`K_MAX = 2 + MAXW + MAXJ`; `alpha_run` proves they fit.

## The shell, proved

The supervisor thread in `src/shell.goose` only performs effects. What it decides is in
`src/core.goose`, translated with the rest of the core:
- `finished(sh)`: every job is done and no restart is pending (the loop guard);
- `receive(sh, r)`: commit `r` with `step`; on an accepted CRASH, count the job's attempt and a
  pending restart and name the worker to restart; on an accepted RESTART, uncount it;
- `dispatch(sh)`: commit the Take that `next_take` proposes (an `assert` if refused), and return it
  with the job's attempt number.

The translator gained one construct for this: a call may pass a field of the caller's reference
(`step(sh.s, r)`); the callee runs on that field, and the result is written back.

`Shell.lean` first specifies the three decisions against the model (`finished_spec`,
`receive_spec`, `dispatch_spec`). It then states the live system as a transition system. A
configuration holds:
- the supervisor's `Shell` and its program counter: `wait` at the loop head, `disp` in the
  dispatch loop, `done`, `halted`, `aborted`;
- the `Rec` queue, as a FIFO list;
- the running monitors;
- the committed log, and the number of crashes reported.

`Step` has one constructor per atomic action of the supervisor or of a monitor, each naming the
lines of `shell.goose` it stands for. That includes the actions that should never happen: a STOP,
a probe, a refused event, a runtime abort. `Reach nw nj` starts where `main` does, with one
SUBMIT per job queued.

The invariant `Good` treats each message in flight and each running monitor as a token for
something the model state owes, and the model state owes exactly the tokens in flight:
- an unsubmitted job owes its SUBMIT;
- a busy worker owes exactly one of its monitor, its COMPLETE or its CRASH;
- a Down worker owes its RESTART;
- nothing else is in flight.

This is `tok`, which counts `keys` against `want`. Alongside it, `Good` records:
- a COMPLETE in flight, and a running monitor, name the job their worker holds (`cm`, `mm`);
- `pending = crashes − restarts`;
- at the loop head no Take is enabled (`eager`);
- the log replays in the model.

From these, the head of the queue always names an enabled event, so `receive` never refuses.

| Theorem | Statement, for every `nw`, `nj` and every reachable configuration `c` |
|---|---|
| `shell_safe` | `c.pc ≠ halted ∧ c.pc ≠ aborted`: the live supervisor never refuses an event, never receives a STOP or a probe, and no runtime check fires (`check`, the bounds checks, the `assert` in `dispatch`, the attempts index) |
| `shell_refines` | `Replays (init W J) c.log (abs c.sh.s)`: the committed log, in order, is a run of the model that ends in the supervisor's state |
| `shell_progress` | `c.pc ≠ done → ∃ c', Step c c'`: until it is done, the supervisor or some monitor can act |
| `shell_settled` | at `done`: every job is done, the queue is empty, no monitor runs, every worker is idle, and nothing is pending |
| `shell_terminates` | for every `B`, `Step` restricted to runs with at most `B` crashes is well-founded from `c` |
| `shell_infinite_runs_crash` | every infinite run reports more than `B` crashes, for every `B` |

Together: with finitely many crashes, every run of the live system ends, and ends settled with all
work done. The proof needs no fairness assumption on the supervisor. Its steps are deterministic,
and each one lowers a measure `μ` (weighted messages, monitors, ready jobs and the program
counter); only a monitor's crash raises it. So the shell's fairness obligations, checked on
traces since the shell-fairness work, are now proved for the step relation as well: eager
dispatch is `eager`, and "settled at the end" is `shell_settled`.

**Assumed about the environment**, not proved:
- a running monitor eventually acts, because its worker terminates. `shell_progress` counts a
  monitor's step as always enabled; a job that never ends still hangs its worker;
- the `Rec` queue is a FIFO that loses and duplicates nothing, and `qput` is never refused (no
  `qlimit` is set);
- a monitor reports COMPLETE when its contained worker ended normally and CRASH when it aborted.
  The step relation lets any monitor do either, which covers both;
- `main` queues every SUBMIT before it spawns the supervisor.

**Trusted, for this layer**, when it was written: `Step` was written by hand from `shell.goose`.
"The live system, from its code" below now proves it an abstraction of the translated threads,
and discharges the environment assumptions above but the FIFO queue, which is the runtime model's.
The probe path runs only in driven (MBT) mode, so it is outside the live system and stays tested
by MBT.

**Controls:** three mutants of the shell's decisions, each caught by `Shell.lean` once the core
is re-translated:
- a crash that names no worker to restart (`shell-crash-not-restarted`);
- a restart that is not counted as pending (`shell-pending-not-counted`);
- a loop guard that ignores pending restarts (`shell-finished-ignores-restarts`).

The fairness mutants of the driver (`make controls`, above) still apply to `shell.goose` itself,
and are caught by trace validation. The proof does not see them: they change the supervisor's
loop, whose translation the proof treats as given, while trace validation runs the binary.

## The live system, from its code

`tools/goose2lean.py` also translates the threads of `src/shell.goose` (`start`, `supervisor`,
`monitor`; the worker inlined as an effect-free computation) into `Threads.lean`: each thread a
machine whose program points are its effects (`qput`, `qget`, `thread_spawn`, return). The
runtime is `GooseRt.Run`: threads interleave whole actions, each queue is a FIFO per message
type, a spawned thread starts with copies of its arguments, and an abort outside a contained
worker ends the program.

`System.lean` proves that every run of that system is matched, step for step or by a stutter, by a
run of `Live.Step`: a simulation `Corr` between a system configuration and an abstract one, with
the supervisor's local variables, the queue's contents, the running monitors and the Logged
output each related. The output relation (`LogIs`) covers a message's event, its verdict and its
snapshot: `snaps s₀ evs` lists α of the model's state after each event, INIT and END changing
nothing, and `alpha_spec` equates that with what the supervisor's code computes. `Step` is therefore no longer trusted: it is an abstraction of the
translated code, and the shell's theorems carry over.

`Crash.lean` proves the crash bound from the code. A worker aborts only when
`poisoned(pm, job, attempt)`, which needs `attempt == 0`; the supervisor counts each job's crashes
in `attempts`. Call a job *fresh* while its count is 0 and no CRASH for its worker is in flight,
and `Ψ` the number of fresh jobs. Then `crashes + Ψ ≤ nj` is invariant: only a first-attempt crash
changes `crashes`, and it lowers `Ψ` by one; no other step raises `Ψ`.

| Theorem | Statement, for every `nw`, `nj` that `shell_new` accepts and `pm` in `i64` |
|---|---|
| `sys_safe` | no reachable configuration has aborted: no assert, bounds check, overflow, capacity check or refused event fires, in any interleaving |
| `sys_refines` | the Logged queue (what `main` writes) is empty, or INIT, then a run the model accepts, then at most one more record; each comes with α of the model's state after it |
| `sys_settled` | once every thread has returned: the output is INIT, a model run, END, each with α of the model's state after it; every job is done, every worker idle, no message left |
| `sys_terminates` | `SStep` is well-founded from `sys0`: every run is finite |
| `sys_no_infinite_run` | no infinite sequence of steps starts at `sys0` |
| `sys_progress` | until every thread has returned, some thread can step: no deadlock |

Termination is lexicographic: the abstract run is well-founded with `B = nj` crashes
(`shell_terminates`), between abstract steps the threads take finitely many silent steps (a weight
`ω` on program points), and before the supervisor starts, `start` takes finitely many (`bμ`).

So the environment assumptions of "The shell, proved" are discharged. Each job crashes at most once
(a theorem, not a budget); the monitor reports exactly its worker's outcome (translated); `main`
queues every SUBMIT before the supervisor's first `qget` (translated). That a running monitor
eventually acts needs no assumption either: its worker is an effect-free computation, so a
monitor's step is always enabled.

### Overflow and capacity

The translator emits the checks Goose's debug build performs (the build uses `GS_DEBUG=1`):
- signed `+`, `-`, `*` and every `as` cast go through `ckI w`, which aborts outside `[−2^(w−1), 2^(w−1))`;
- `push` onto a limited array `T[..k]` goes through `pushc k`, which aborts when the array is full.

Unsigned arithmetic, which wraps, is refused by the translator. Arithmetic on constants alone is
left unchecked: the compiler folds it. So is the loop counter of `for i in n`: it is below `n`,
itself a checked value.

The proofs then show no check fires:
- **core:** `WF` also bounds `crashes ≤ 2³¹ − 1`, `|slot| ≤ 16` and `|job| ≤ 64`. `restarts++`
  fits because a down worker means `restarts < crashes`. The counts in `check` are at most 16. The
  casts in `next_take` are below 64. `alpha`'s pushes total `2 + W + J ≤ K_MAX`, and `sup_new`'s
  pushes are within `MAXW`, `MAXJ`. One check can fire: `crashes++` at 2³¹ − 1.
  `core_never_aborts` now says exactly that: on a reachable state, `step` aborts only if the
  crash counter is at its maximum;
- **shell:** `Good` adds three facts. Every job's attempt count is at most `crashes`. Counted
  crashes plus CRASH records in flight are at most the environment's crashes. Those fit an `i32`.
  `pending = crashes − restarts` already held. Together they bound `attempts[j] + 1` and
  `pending ± 1`;
- **system:** the abstract crash step now requires `crashes < 2³¹ − 1`. `System.lean` discharges
  it from `crashes + Ψ ≤ nj ≤ 64`, which is now part of the system invariant. `start`'s
  `j as i32` is below `nj`. The worker's `pm − 1` is evaluated only when `pm > 0` (`&&` short-circuits),
  and fits because `pm` is the `i64` the command line parses it into: the theorems take `pm ≤ 2⁶³ − 1` as a hypothesis, the one fact about the
  arguments that `shell_new` does not check.

**Trusted, for the whole program:**
- `tools/goose2lean.py`: its reading of Goose's subset;
- `GooseRt.lean`: interleaving at effects, FIFO queues, contained workers, and `ckI`/`pushc` as
  the debug build's checks;
- the compiler's parse, the C it emits, gcc and the runtime's implementation.

The release build checks nothing: Goose permits the optimizer to assume no overflow occurs. The
proof shows none does, so both builds agree on every reachable path. Runtime failures outside the
language (stack exhaustion, guard pages) are outside the model.

**Controls:** four mutants, each re-translated from source:
- `alpha`'s buffer one short and `sup_new` admitting one job too many (capacity);
- an increment through an overflowing intermediate (overflow);
- a monitor reporting the wrong worker, re-translated through `shell.goose` (threads).

Each breaks the proof in the file that covers it (table under "Controls").

## The optimized core, proved

The proofs above read Goose source as the compiler parses it. The C that gets compiled comes
from a different tree: the one the optimizer (inlining, constant folding, tail recursion,
reassociation, loop shaping) and bounds-check elimination leave behind. This layer proves that
tree, for the core's six specializations that code generation emits on their own in the live
`-O2` build (`decode`, `apply` and its five per-event specializations, `check`, `next_take`,
`receive`, `dispatch`).

**The AST.** `tools/goose-patches/ast-json.patch` (hash-pinned in `tools/goose-pin.json`,
applied by `tools/build_goose.sh`) adds `goose --ast-json PREFIX`. It writes the typed tree as
JSON before the optimizer (`PREFIX.src.json`) and after BCE (`PREFIX.opt.json`, live
specializations only). Each index carries BCE's verdict (`nobc`), each node its resolved type,
each call its specialization id or dispatch table. `tools/ast2lean.py` prints the optimized tree
as `GS.E` terms (`proof/Supervisor/CoreOpt.lean`, generated; `make proof` fails if stale). It
refuses anything outside the subset below rather than guess.

**The semantics** (`proof/Supervisor/GooseSem.lean`): a deep embedding with a big-step
interpreter.
- Values are untyped (`int`, `bool`, `unit`, tuples, tagged variants, references into a flat
  store `Nat → V`). Calls share the store; parameters are bound by id.
- Arithmetic of width w is the debug build's check: a result outside `[−2^(w−1), 2^(w−1))` aborts.
- An index with its check kept aborts when out of range. One BCE elided is **undefined
  behaviour** (`.ub`), a distinct fault, so a proof that no `.ub` arises is a proof that every
  elision was sound.
- Calls are fuel-indexed; `forN k` iterates `0 … k−1`; `return`, `break` and `continue` are
  control outcomes, not exceptions.

**Theorems** (`OptRefines.lean`, `OptCalls.lean`). On every state with `WF ∧ Inv`, which the
earlier layers show every reachable state has, each specialization run on the encoded shell
returns exactly what the translated source returns, leaves the encoded shell exactly as the
source's state monad does, touches nothing outside its own frame, and never faults (no abort,
no `.ub`):

| Theorem | Specialization |
|---|---|
| `decode_ok` | `decode` |
| `apply_submit`, `apply_take`, `apply_complete`, `apply_crash`, `apply_restart` | `apply`, per event |
| `check_ok'` | `check`, including the elided `job[j]` index |
| `next_take_ok` | `next_take`: both find-first loops, elided indices included |
| `receive_ok` | `receive`, through decode, apply, check and the crash bookkeeping |
| `dispatch_ok` | `dispatch`, through `next_take` and the `step` it inlines |

Calls compose through summaries (`Does`): a callee's effect as a closed-form store, so a caller's
proof uses its callee's theorem instead of re-running it. All ten theorems use only Lean's
standard axioms and are in the audit and the nanoda re-check.

**Trusted, for this layer:**
- the patch's dump: that the JSON is the tree code generation then reads;
- `ast2lean.py`'s printing, and `GooseSem` as Goose's meaning for this subset;
- code generation from that tree, gcc and the runtime.

**The threads after optimization** (`OptThreads.lean`, `OptSup.lean`). `GooseRt.Run` sees a
thread only through its requests: put, get, spawn, then exit or abort. So each thread is stated as
an observation. Given the records it receives `O` and a budget `b` of requests, what does it
request, in order, and how does it end? The optimized tree runs under `GooseSem`, whose effects
log the request and halt when the budget or the messages run out. The theorems state that this
log equals the `Threads` machine's (`mobs`), up to what an abort erases:

| Theorem | Thread |
|---|---|
| `monitor_obs` | the monitor, with the worker run contained inside it |
| `emit_call`, `alpha_ev` | `emit` and the inlined `alpha` |
| `sup_obs` | the supervisor: the inlined `shell_new` (its bounds `assert` and three push loops), the INIT emit, the receive loop (`outer`), the dispatch loop (`inner`) and the END emit |

`sup_obs` holds for any `O` whose records are not probes and that hold fewer than 2³¹ − 1 crashes,
and for any budget below the loop bound `F`. The unbounded `loop`s run on fuel `F`, and a run
that uses `b < F` requests never exhausts it.

**The entry thread** (`OptStart.lean`). The optimizer leaves `start` only as a block inlined into
`main`. That block is closed: it reads three of `main`'s variables, by value, and writes none.
`ast2lean.py --inline=main:start` prints it as it stands, with those three as its parameters. It
refuses a block that is not the only copy, or that reads the host's variables through a reference
or could write them. `start_obs` shows the block makes the requests of the machine `start`: a
SUBMIT per job, then the supervisor's spawn. It has no hypotheses: where `j as i32` aborts, both
sides abort.

**Not covered here:** what `main` does before and after the block. `OptMain.lean` continues through
`collect` (see "`main` draining the Logged queue"), and `OptArgs.lean` covers `main` entire (see
"`main` entire"). And the source tree (`src.json`) is
not yet related to `Core.lean` directly: source ≡ `Core` still rests on `goose2lean.py`.

**Controls:** each breaks `OptRefines.lean` or `OptCalls.lean`:
- the printer reading `i32` as 16 bits, and `<` as `≤`;
- the core forgetting a crashed job, now also re-translated through the optimizer;
- a `sorry` in `receive_ok`, refused by the axiom audit and by nanoda.

## The optimized threads, running together

`sup_obs`, `monitor_obs` and `start_obs` speak of one thread and a fixed list of messages.
`OptSystem.lean` runs the optimized threads together under `GooseRt.Run`, the runtime `System.lean` uses,
unchanged.

**The optimized system** (`OStep`). A code thread is a specialization, its arguments, the
records `O` it has received, and the number `k` of requests it has made. Its next action is
request `k + 1` of `oobs` on `O`, run on loop fuel `φ k`. A return is `exit`. *Everything else is
`none`, the runtime's abort*: a failed check, an elided check out of range, a stuck term, or fuel
spent without a request. So a proof that the system never aborts excludes them all.

The queues hold the same `Msg` as the source system's, so the `sys_*` statements transfer word
for word. A record that code puts on a queue is decoded to `Msg` by `decMsg`. That is not
trusted: `decMsg_sound` shows it accepts only exact encodings, and anything else aborts.

**The lifting** (`GooseLift.lean`) is generic, and imports only `GooseRt`. Its premise `Local`
relates one thread of each system, in any context the machine system can reach:
- `act`: either the machine takes a silent step and the threads stay related, or both take the
  same action into related threads (whatever record a `get` delivers), or both abort;
- `fin`: a related machine thread takes finitely many silent steps in a row;
- `inv`: the invariant is kept by machine steps.

From it, for thread lists of any length and any interleaving:

| Theorem | Statement |
|---|---|
| `lift_reach` | every run of the first system is matched by a run of the machines, ending with related threads, equal queues and equal abort flag |
| `lift_reach_conv` | and conversely |
| `lift_acc` | if the machines terminate, so does the first system |
| `lift_step` | if a related machine configuration can step, so can the first system's |

Each runtime case is covered once, here: FIFO `put` and `get`, `spawn` (the child is related
too), `exit`, `abort`, and a `get` on an empty queue, which blocks both sides because the queues
are equal. Silent steps occur only in the machines, which is why `fin` is needed.

**The instance** (`local_sup`) discharges `sup_obs`'s hypotheses about `O` instead of assuming
them. `Hist` ties each supervisor's received records to the machine system's own invariant: they
are records and not probes, and their crashes number at most `nj ≤ 64`, far below 2³¹ − 1.

| Theorem | Statement, for every `nw`, `nj` that `shell_new` accepts and `pm` in `i64` |
|---|---|
| `opt_sim`, `opt_sim_conv` | each system's runs are matched by the other's, with the same queues |
| `opt_safe` | nothing aborts, in any interleaving |
| `opt_no_fault` | every running thread has a next action: no `.ub`, no stuck term, no spent fuel |
| `opt_refines`, `opt_settled` | the output is a model run, as `sys_refines` and `sys_settled` |
| `opt_terminates`, `opt_no_infinite_run`, `opt_progress` | every run is finite and none deadlocks |
| `opt_fuel` | the fuel does not matter: any two schedules reach the same configurations |

**Premises.** `nw`, `nj` and `pm` are as in the `sys_*` theorems. The one new hypothesis is
`∀ k, k < φ k`: request `k + 1` gets more than `k` units of loop fuel. `φ k = k + 1` meets it, and
by `opt_fuel` every other such choice gives the same system. Call depth is `d + 2` for any `d`.

**Trust.** The lifting adds no axiom. It rests on:
- the entry: the process starts as `main`'s inlined `start` block, on `nw`, `nj` and `pm`. That
  `main` reaches the block once, on the arguments it parsed and with no request before it, is
  `OptArgs.main_runs` (see "`main` entire"). These theorems describe the Logged queue as the sequence of messages
  put on it, as `sys_*` do; the next section adds `main` taking them off;
- `ast2lean.py` (with `--inline`), the patch's dump, `GooseSem` and `GooseRt`; code generation,
  gcc and the runtime;
- `goose2lean.py`, but for less than before. No translated *code* occurs in these statements,
  except in two places: the premise that `shell_new` accepts the sizes, which `accepts_iff` turns
  into `1 ≤ nw ≤ 16 ∧ 1 ≤ nj ≤ 64`, and `opt_settled`, which speaks of the core's final state. The
  others use only the declarations of the message types and `INIT`. An error in the translated
  code could make the proofs fail, but not make these statements say something else;
- one modelling choice in `OStep`: a thread's next action is its next *logged* request, replayed
  from the start on the records received. This is sound for a thread that shares no memory with
  others, which `GooseRt` already assumes (arguments are copied, queues carry values).

**Controls.** Nine mutants edit the optimized supervisor and leave the source alone, as if the
optimizer or the printer had erred: a restart not sent, or sent only after dispatching; the loop
guard ignoring pending restarts; the spawn's worker and job swapped, or the spawn dropped; a take
logged as refused, or with the snapshot from before it; a refusal logged as accepted; END logged as
STOP. Three more edit the entry
thread: the supervisor spawned before the SUBMITs, every SUBMIT naming job 0, and `nw` and `nj`
swapped in the spawn.

`OptSup.lean` and `OptStart.lean` name the shape of the tree, so they would reject an equivalent
rewriting too, and their failure alone shows little. Each mutant must therefore also *differ*:
`OptDiff.lean` executes both sides of `sup_obs` on nine scripts, and of `start_obs` on three
sizes, at every budget (164 observations, all equal on the real tree), and must find a run on
which they disagree. A last control puts a `sorry` in `local_sup`.

## `main` draining the Logged queue

In `OptSystem.lean` the entry thread returns after `start`, and nobody takes from the Logged queue.
In the program that thread is `main`, which goes on to `collect`. `OptWhole.lean` runs it.

**The term.** `ast2lean.py --segment=main:start:collect` prints `main`'s own statements from
`let sup = start(…)` through `let refused = collect(steps, states)` (`CoreOpt.sp0`, which contains
`sp6`). Its parameters are the variables it reads from outside, under the rule of `--inline`: by
value only, and never written. `steps` and `states` are declared inside it, so `collect`'s
references stay within the term. `collect` pushes onto growable arrays (`T[>..]`), which `GooseSem`
now has as `pushU`: such a push always succeeds, so *running out of memory is outside the model*.

**`main` alone** (`OptMain.lean`), on any accepted messages:

| Theorem | Statement |
|---|---|
| `main_start` | its first requests are `start`'s |
| `main_gets` | while it has no END, its next request is one more `Logged` |
| `main_done` | on END it leaves `collect`: `steps` has one entry per message but INIT and END, `states` every snapshot but END's, in order, and `refused` is 0 |

**The system** (`WStep`) has two kinds of thread, `main` and `OptSystem`'s, because `main` receives
`Logged` where the others receive `Rec`. Both read a request off the tree by the same `nextAct`.
Each state is related (`W`) to one of `OptSystem`'s in which the messages `main` has taken are still
queued. So a step of `main` in `collect` is no step there, but shortens the queue; every other step
is the same step. The `opt_*` theorems then apply as they stand, under the same premises:

| Theorem | Statement |
|---|---|
| `main_safe` | nothing aborts, `main` included |
| `main_trace` | where `main` leaves `collect`, `steps` is exactly the log of a finished run of the live shell, which the model accepts, every entry marked accepted; all jobs are done, all workers idle; `states` is α of the model's initial state, then of its state after each event of that log; `refused` is 0 |
| `main_terminates`, `main_no_infinite_run`, `main_progress` | every run is finite and none deadlocks: `main` never waits for a message that does not come |
| `main_settled` | when every thread has returned, both queues are empty |

**Not covered:**
- the rest of `main`: argument parsing before the term; `thread_wait(sup)`, the trace file, the
  printed summary and the exit code after it. In the model `main` returns where the term ends.
  That the term is reached once, with no request before it, is read off the tree;
- a proof that the source's `collect` does the same. `goose2lean.py` does not translate `collect`;
  `main_done` states what the optimized code computes, as lists.

**Controls.** Six mutants edit `collect` in the optimized tree: it takes from the wrong queue, does
not stop at END, records INIT as a step, swaps a step's worker and job, swaps the two arrays, or
counts accepted events as refused. Each must break `OptMain.lean` *and* differ in `OptDiff.lean`,
which runs the term against `mainRef`, the same result written as list operations, at every budget
on three message lists (28 observations). One list has a refused event and a refused probe. The
proof shows the system never sends either, so only this test covers the count of refusals.

## `main` entire (`OptArgs.lean`)

The translator now prints `main` whole (`main_whole`, `--whole=main:600`), `parse_int` (`sp4`), and
the operating-system effects `main` uses. `GooseSem` gains them:

| effect | meaning |
|---|---|
| `arg_count()`, `arg(i, out)` | read `ARGV`, an array of byte arrays; nothing is logged |
| `thread_wait(t)` | the request `rqJoin t`, answered by the next of `ANS` |
| `write_file(p, b)` | the request `rqWrite p b`, answered by the next of `ANS` |
| `print(…)` | the request `rqPrint` of its argument values (text is not modelled) |
| `exit(c)` | logs `rqExit c` and halts |
| `abort(…)` | the fault `abort` |
| `to_bytes(a, out)` | appends `image lay a`: a ULEB128 byte count, then each element's fields little-endian |
| `/` | truncating; division by zero, and `MIN / -1` at the width, abort |

Each step from `σw args ans O b F` (arguments, the system's answers, the Logged messages,
budget and loop bound) is a theorem:

| theorem | statement |
|---|---|
| `parse_ev` | `parse_int(s, 10)` returns `(v, true)` iff `s` is an optional `+`/`-` then one or more decimal digits whose value `v` fits `i64`, else `(0, false)`; it writes only its own variables |
| `arg_ev` | `let x = arg_int(k)` binds `x` to that value, or aborts |
| `main_usage` | not four arguments: it logs `print(usage)` and `exit(2)` |
| `main_badarg` | an argument that is not an integer: it aborts, having logged nothing |
| `seg_done` (`OptMain`) | from any such store, `start` through `collect` logs `start`'s requests and one `get` per message, and changes nothing outside its own variables |
| `save_ev` | `save_trace` makes one request: to write `traceBytes` to the path; its answer is the result |
| `trace_some` | `traceBytes` exists for every run: the header `[MAGIC, 1, nw, nj]`, then the steps, then the states, each as `to_bytes` writes it |
| `main_runs` | on integer arguments, once END has come: `start`'s requests, the `get`s, the join, the write of exactly those bytes, then `print`; it ends normally if the write succeeded, and exits with 1 if not |

`main_runs` takes `nj < 2^31` (so `nj as i32` holds) and `fits 32 nw`. Both follow from `shell_new`
accepting them, as `OptWhole` assumes. `main_done` is now `seg_done` at `mainRun`'s store, and
`OptWhole` is unchanged.

**The file is the checker's** (`OptWire.lean`). `trace_wire` proves `traceBytes` equal, byte for
byte, to `traceFile`: `Wire.frame (Wire.ints [MAGIC, VERSION, nw, nj]) ++ Wire.frame (Wire.ints
steps) ++ Wire.frame (Wire.ints states)`. That is the format the Lean model's `Wire.replay` writes
and the trace checker reads, built with `ByteArray`, `putI32` and `Wire.uleb`. The lemmas behind it
are `uleb_eq` (the two ULEB128 encoders), `putI32_eq` (`le 4` is two's-complement little-endian),
`ints_eq` and `frame_eq`. `main_file` restates `main_runs` with `traceFile` in place of
`traceBytes`. A sixth control, `GooseSem`'s `uleb` breaking one byte early, must break `OptWire`.
Equality with `Wire.replay`'s *output* on the same steps is not stated: `replay` decodes with
`unframe`, a `partial def`, which Lean cannot unfold.

## `main` to the end, in the running system (`OptFinal.lean`)

`OptWhole` ends `main` at END. The rest of `main` makes two requests that touch no queue:
`thread_wait(sup)` and `write_file`. `FSys` is `OptWhole`'s system with `main`'s remaining
requests as steps:

| step | when | effect |
|---|---|---|
| `sys` | any step of `OptWhole` that leaves `main` in place, before `halt` | as there |
| `leave` | `main`'s exit at END, holding `args` and messages `O` | `main` leaves; `post := joining args O` |
| `join` | no thread is the supervisor (specialization 7) | `post := writing args O` |
| `write w` | | `post := done args O w`, for either answer `w` |
| `halt` | `main` has written | `post := exited args O w`: the process ends, and no thread steps again |

`thread_wait` waits for one thread, the supervisor, so the join's guard reads the whole thread
list. `GooseRt.Run` has no such action, so `FStep` adds it beside `Run` rather than changing it:
every `sys` and `leave` step is a `Run` step (`fstep_w`), and `join`/`write` leave the threads and
queues as they are.

| theorem | statement |
|---|---|
| `final_safe` | no thread aborts |
| `final_terminates` | every run is finite: `(rank post, OptWhole's measure)` decreases lexicographically |
| `final_progress` | until `main` returns, some step is enabled; in particular the join is not waited on forever |
| `final_ends` | from every reachable state, a run reaches `main`'s return |
| `final_file` | once `main` is past END with `O' ++ [e]`, there is a finished state `c` of the live shell (all done, all idle, its log replayed by the model). For any answers to the join and the write, `main`'s code makes `start`'s requests, a `get` per message, the join, then the write of `traceFile nw nj (logInts c.log) (α init :: snaps init c.log).flatten`, then its report |

`final_file` puts the pieces together:
- `main_trace`'s run, through `ended`;
- `main_runs`, `main`'s code, given its arguments and the answers;
- `trace_wire`, the checker's byte format.

So the file a finished process writes is `Wire.replay`'s format for a run the model accepts,
every event accepted and every state α of the model's.

Supporting lemmas:
- `one_main`: there is at most one `main`;
- `no_main`: once `main` has gone, it does not come back;
- `drop_main`: only `main`'s exit removes it.

**Control:** `main` skipping `thread_wait` (`lean-main-skips-join`) breaks `OptArgs`. Its requests
no longer begin with the join that `final_file` relates to the `join` step.

**The process ending.** When `main` returns, Goose ends the process, and threads still running
(monitors past their last request) stop. `halt` is that step: after it, `sys` is disabled. The
file is fixed once `main` passes END (`final_file`), so stopping the others cannot change it.

**Controls**, each of which must break `OptArgs.lean`:
- `parse_int` accepts no `9`;
- it skips the check for `i64::MIN`;
- `save_trace` writes `nj` before `nw`;
- it drops the states;
- `main` exits 0 on bad usage.

### Reuse of Lean-Goose

`larsbx/lean-goose` (read at `0a9d412`) was examined as a source of Goose semantics. It has none
to import. Its Lean files formalize the *Lean kernel's* expressions (scope, substitution, typing,
conversion) as a specification for a checker written in Goose. They have no semantics of Goose
programs, queues or threads.

Reuse is possible in the other direction, and is acyclic: `GooseRt.lean` and `GooseSem.lean`
import nothing, `GooseLift.lean` imports only `GooseRt`, and all three compile as they stand on
Lean-Goose's toolchain (Lean 4.34.1; this repository pins 4.37.0). `ast2lean.py` prints 6 of the
25 functions in the optimized tree of its `reference/checker.goose`. Most others need string
literals; a few need `while`, `-=` or slices, which `GooseSem` does not model either.

Two dependencies would be circular, and are ruled out:
- importing Lean-Goose here while it imports these modules;
- using its checker in place of `nanoda`. That checker is compiled by the same Goose compiler
  whose output these proofs are about, so it would not be independent evidence.

## Next

The earlier lists are done: ownership at dispatch (assumption 1), targeted coverage,
partial-log validation, liveness with per-job crash budgets, the empirical check of the
reduction, trace checks of the shell's fairness, assumption 2 checked on traces, and larger
liveness instances (`make live-large`). Nothing is outstanding.

Beyond `make live-large`, larger instances need either more time or a different method. TLC's
symmetry reduction is unsound for liveness. The Lean layer now covers every size instead: safety,
progress and liveness are proved for all W and J, and re-checked by an independent kernel.

The model ↔ spec link is now a proof (`reach_iff`), resting on `tools/qnt2lean.py` and its
stated semantics for the fragment. What remains is outside the model:
- the translator's semantics agreeing with Quint's own tools on this fragment. Against the
  **evaluator** this is tested, through a chain:
  - `reach_iff` proves the translation equal to the Lean `apply`;
  - `make proof` tests `apply` against the evaluator. Every Lean conformance trace must pass the
    Quint replay, step for step with α, and every refusal probe must agree on enabledness.

  So a disagreement between the translator's reading and the evaluator, on any state or step the
  15 seeds visit, fails `make proof`. Agreement with **Apalache and TLC**, which read the spec
  through its TLA+ translation, is not tested, only argued in the translator's header;
- refinement from Goose to the model: proved for the tree code generation reads. That covers all
  of `main`, its join and write, and the supervisor and monitors running together
  (`OptFinal.safe`, `terminates`, `no_deadlock`, `ends`, `writes`). It rests on:
  - the patch's dump and `ast2lean.py`'s printing;
  - `GooseSem` and `GooseRt` as Goose's meaning.

  Code generation, gcc and the runtime stay tested (MBT, trace validation, and the Lean–Goose byte
  equality). Outside the formal claim: stack exhaustion and other failures outside the language.
- **`goose2lean.py` is out of the trusted base for the compiled program.** The `OptFinal` theorems
  above state no translated code: sizes are bounds, the end is a state of the model, and the only
  declaration they use from `Core.lean` is the record `Core.Rec` (three integers). `Core.lean` is
  still used *in* the proofs, as a lemma the optimized tree is shown equal to, so an error in
  `goose2lean.py` could make them fail, but could not change what they state. `goose2lean.py` is
  still trusted only for the earlier source-level layers (`CoreRefines`, `Shell`, `Threads`), which
  describe the source text, not what is compiled. Proving `src.json ≡ Core` would remove even
  that; nothing about the compiled program depends on it.
