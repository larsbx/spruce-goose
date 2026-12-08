// Supervised worker pool: the reference model for src/.
//
// The supervisor hands ready jobs to idle workers (Take). A worker completes
// its job or crashes while holding it. A crash returns the job to the ready
// set and leaves the worker Down until a separate Restart. `ready` is a set,
// not a FIFO: which ready job goes to which idle worker is left open, so any
// dispatch policy refines the model (src/core.goose `next_take` is one).
module supervisor {
  const WORKERS: Set[int]
  const JOBS: Set[int]

  type Slot = Idle | Busy(int) | Down

  var ready: Set[int]
  var slot: int -> Slot
  var done: Set[int]
  var submitted: Set[int]
  var crashes: int
  var restarts: int

  // ---- derived views ------------------------------------------------------

  pure def holds(s: Slot, j: int): bool = match s { | Busy(k) => k == j | _ => false }
  pure def held(s: Slot): int = match s { | Busy(j) => j | _ => -1 }
  pure def isDown(s: Slot): bool = match s { | Down => true | _ => false }

  def holders(j: int): Set[int] = WORKERS.filter(w => holds(slot.get(w), j))
  def running: Set[int] = JOBS.filter(j => holders(j).size() > 0)
  def downCount: int = WORKERS.filter(w => isDown(slot.get(w))).size()

  // ---- abstraction: the observation vector shared with src/core.goose ------
  // [crashes, restarts, slot code per worker, job code per job], workers and
  // jobs in ascending order. Slot: Idle -1, Down -2, Busy(j) j.
  // Job: 0 unsubmitted, 1 ready, 2 running, 3 done.

  pure def slotCode(s: Slot): int = match s { | Idle => -1 | Down => -2 | Busy(j) => j }
  // `a.to(b)` is a Set with no iteration order; `range` is a List.
  pure def ordered(s: Set[int]): List[int] =
    range(0, s.fold(0, (m, x) => if (x > m) x else m) + 1).select(i => s.contains(i))
  def jobCode(j: int): int =
    if (done.contains(j)) 3 else if (running.contains(j)) 2 else if (ready.contains(j)) 1 else 0
  def alpha: List[int] =
    [crashes, restarts]
      .concat(ordered(WORKERS).foldl([], (acc, w) => acc.append(slotCode(slot.get(w)))))
      .concat(ordered(JOBS).foldl([], (acc, j) => acc.append(jobCode(j))))

  // ---- enabling conditions ------------------------------------------------
  // One predicate per action (TLA+'s ENABLED, written out). Total over all
  // integers, so refusal probes may ask about out-of-range identities.

  def canSubmit(j: int): bool = JOBS.contains(j) and not(submitted.contains(j))
  def canTake(w: int, j: int): bool =
    if (WORKERS.contains(w)) slot.get(w) == Idle and ready.contains(j) else false
  def canComplete(w: int, j: int): bool =
    if (WORKERS.contains(w)) slot.get(w) == Busy(j) else false
  def canCrash(w: int): bool = if (WORKERS.contains(w)) held(slot.get(w)) >= 0 else false
  def canRestart(w: int): bool = if (WORKERS.contains(w)) isDown(slot.get(w)) else false

  // ---- actions --------------------------------------------------------------

  action init = all {
    ready' = Set(),
    slot' = WORKERS.mapBy(_ => Idle),
    done' = Set(),
    submitted' = Set(),
    crashes' = 0,
    restarts' = 0,
  }

  action Submit(j: int): bool = all {
    canSubmit(j),
    ready' = ready.union(Set(j)),
    submitted' = submitted.union(Set(j)),
    slot' = slot, done' = done, crashes' = crashes, restarts' = restarts,
  }

  action Take(w: int, j: int): bool = all {
    canTake(w, j),
    ready' = ready.exclude(Set(j)),
    slot' = slot.set(w, Busy(j)),
    done' = done, submitted' = submitted, crashes' = crashes, restarts' = restarts,
  }

  action Complete(w: int, j: int): bool = all {
    canComplete(w, j),
    slot' = slot.set(w, Idle),
    done' = done.union(Set(j)),
    ready' = ready, submitted' = submitted, crashes' = crashes, restarts' = restarts,
  }

  action Crash(w: int): bool = all {
    canCrash(w),
    ready' = ready.union(Set(held(slot.get(w)))),
    slot' = slot.set(w, Down),
    crashes' = crashes + 1,
    done' = done, submitted' = submitted, restarts' = restarts,
  }

  action Restart(w: int): bool = all {
    canRestart(w),
    slot' = slot.set(w, Idle),
    restarts' = restarts + 1,
    ready' = ready, done' = done, submitted' = submitted, crashes' = crashes,
  }

  // Every step picks w and j, so MBT traces carry both in mbt::nondetPicks.
  action step = {
    nondet w = WORKERS.oneOf()
    nondet j = JOBS.oneOf()
    any { Submit(j), Take(w, j), Complete(w, j), Crash(w), Restart(w) }
  }

  // ---- invariants (ported to src/core.goose as asserts) --------------------

  // Every submitted job is in exactly one place; unsubmitted jobs in none.
  val partition: bool = JOBS.forall(j =>
    (if (ready.contains(j)) 1 else 0) + holders(j).size() + (if (done.contains(j)) 1 else 0)
      == (if (submitted.contains(j)) 1 else 0))

  // Each crash is either restarted or still Down.
  val accounting: bool = crashes - restarts == downCount

  val inv: bool = partition and accounting

  // ---- shell obligations, checked on live traces (docs/design.md, "Liveness") --
  // Eager dispatch: the shell takes its next event only once no Take is enabled.
  val takeEnabled: bool = WORKERS.exists(w => JOBS.exists(j => canTake(w, j)))
  // A live run ends settled: all submitted work done, no worker held or Down.
  val settled: bool = done == submitted and WORKERS.forall(w => slot.get(w) == Idle)

  // ---- vacuity witnesses: each must be VIOLATED by a bounded run -----------
  val neverRestarts: bool = restarts == 0
  val neverAllDone: bool = done != JOBS
}
