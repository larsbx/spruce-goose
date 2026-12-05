# Design

## The system

The pool has *W* workers and *J* jobs. A worker takes a ready job and then completes it, or it
crashes while holding the job. A crash returns the job to the ready set and leaves the worker
`Down` until a separate `Restart`.

```
main ──Rec(SUBMIT)──▶ supervisor ──Assign──▶ worker  (thread_spawn_contained)
                       ▲   │  ▲                  │
                       │   │  └─Rec(TAKE/COMPLETE)┘
                       │   └──Logged──▶ main (logger: collects the trace)
         monitor ──Rec(CRASH/EXITED)──┘   (thread_wait on its contained worker)
```

* **Functional core and actor shell.** `src/core.goose` holds the pure step function
  `step : Sup × Rec → Sup × bool`. `src/shell.goose` runs the effects: it enqueues `Assign`s,
  sends `RESTART` to itself, and spawns monitors.
* **One serialization point.** The supervisor is the only consumer of `Rec`. Its processing order
  is a total order of all events, and that order is the trace. Message-level interleaving is the
  only concurrency there is, because Goose threads share no memory.
* **Crash as a value.** A worker started with `thread_spawn_contained` aborts alone. Its monitor
  turns `thread_wait == false` into `Rec(CRASH)`, which is the BEAM link pattern.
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

1. **The fault point follows the `TAKE` report.** The injected fault (`assert` in `worker`) comes
   after `qput(TAKE)`. If a worker aborts between `qget<Assign>` and `qput(TAKE)`, the supervisor
   cannot know which job was lost. In live mode the supervisor refuses that `CRASH` and stops. The
   `crash-before-take` control is this case, and the system detects it. Real code would need an
   acknowledgement or a lease here, and the model does not cover that.
2. **The model starts after spawn and ends before shutdown.** `EXITED`, stop messages, and process
   exit are protocol traffic the model does not see.
3. **The trusted base** is the Goose compiler (~30k lines of C++, written largely by AI), gcc, and
   the Goose runtime's queues and threads. MBT and trace validation run the compiled binary, so they
   test compiler and code together, on the paths they visit.
4. **Coverage is bounded.** MBT covers the seeds it is given, at 30–60 steps on 2w×3j and 3w×5j.
   Trace validation covers whatever schedules the OS produced. Neither gives exhaustive coverage of
   the implementation's state space.

## Findings

* **Why `ready` is a set.** Workers dequeue `Assign` in FIFO order, but their `TAKE` reports reach
  the supervisor in whatever order the threads run. A FIFO model would reject correct live traces.
  Trace validation forced the weaker abstraction.
* **Bug found by refusal probes.** `Complete(w, −1)` on an idle worker passed the guard, because
  `held(Idle) = −1 = job`, and then indexed `job[−1]`. Goose's bounds check made this a clean abort.
  The guard now requires `has_j` first. The regression is pinned in `core_test.goose`, in
  `guardsTotalTest`, and as the control `complete-idle-regression`. Positive-only MBT could not have
  found it, because the model never generates a disabled event.
* **Goose pitfall: variant-typed queue messages.** `qput(Ev.Fine { … })` enqueues on the queue for
  the *variant* type `Ev.Fine`, so `qget<Ev>()` never receives it and blocks forever. A
  single-thread reproducer hangs at the pinned revision. Every cross-thread message here is
  therefore a plain struct (`Rec`, `Assign`, `Logged`).
* **Rust evaluator recursion limit.** This is what the balanced `then` tree works around (see
  above).

## Accepted dependency risk: `tar` in Quint

`@informalsystems/quint` 0.33.1 depends on `tar` ^7.5.13 and locks 7.5.24. Dependabot reports 20
advisories against it: symlink escapes, PAX header injection, and resource exhaustion, affecting
every version up to and including 8.0.1. As of 2026-12-05 this risk is **accepted, not fixed**.

* **Exposure.** Quint uses `tar` in one place: unpacking the Apalache release it downloads from
  GitHub over HTTPS for `quint verify`. `make check` and CI never run `quint verify`. The Rust
  evaluator is unpacked without `tar`, and CI installs it from a pinned, hash-verified URL anyway
  (`tools/fetch_quint_evaluator.sh`). Exploiting the advisories would require a malicious archive
  served in place of Quint's own Apalache release.
* **Why not override.** With `"overrides": { "tar": "8.1.3" }` the audit is clean, but Quint's
  `pipeline(res.body, tar.extract({ … }))` fails with `ERR_MISSING_ARGS`, so `quint verify` cannot
  unpack Apalache. With 7.5.24 the same command succeeds. No Quint release up to 0.35.0 moves past
  `tar` ^7.5.13.
* **Upstream:** [quint-co/quint#2110](https://github.com/quint-co/quint/issues/2110) tracks the
  upgrade to `tar` 8 and the change to the extraction call.
* **Revisit** when a Quint release supports `tar` ≥ 8.0.2 (bump the pin and drop this note), or
  before any `quint verify` or Apalache work in CI. In that case, pre-install and hash-verify
  Apalache the same way as the evaluator, so `tar` never handles a downloaded archive.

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
| `crash-before-take` (shell) | live refusal of `CRASH` from an idle worker; trace validation fails |
| trace: state bit flipped, step dropped, probe answer flipped | Quint replay rejects each |

A mutant's anchor text must occur exactly once. Otherwise a refactor could silently turn a mutant
back into the unmutated program.

## Coverage of one `make check`

| | Submit | Take | Complete | Crash | Restart |
|---|---|---|---|---|---|
| MBT committed steps (30 runs) | 130 | 480 | 43 | 415 | 390 |
| MBT probes: accepted / refused | 52 / 858 | 74 / 826 | 24 / 845 | 164 / 687 | 144 / 790 |
| Live trace validation steps (6 runs) | 125 | 174 | 125 | 49 | 49 |

Uniform `oneOf` makes MBT runs crash-heavy, and live runs make up for the thin completion paths.
Both answers of every guard are exercised.

## Next

* Generate MBT runs with Apalache or by guided simulation, to target action coverage such as
  crash and restart in the same state, instead of relying on uniform `oneOf`.
* Validate traces with Apalache or TLC for partial logs, where states are unobserved and
  nondeterminism has to be solved, rather than only for full-state replay.
* Model the lease or acknowledgement that would discharge assumption 1.
