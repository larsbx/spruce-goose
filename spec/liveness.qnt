// Liveness: every submitted job is eventually done.
//
//   live  ≜  Fair ⇒ ∀ j ∈ JOBS. submitted(j) ~> done(j)
//   Fair  ≜  WF(dispatch) ∧ ∀ w. WF(Complete(w, ·)) ∧ ∀ w. WF(Restart(w))
//
// Two assumptions, each an obligation on the environment or the shell:
//   * finitely many crashes per job: each job may crash its worker at most B
//     times (`jobCrashes`, kept here beside the model); the only change to `step`;
//   * fairness: dispatch is not withheld forever (the shell's next_take loop),
//     a busy worker eventually reports (workers terminate; the monitor reports
//     their end), and a Down worker is eventually restarted (the self-sent
//     RESTART). Checked with TLC (`make live`); the `without*` properties drop
//     one fairness condition each and must be violated, so every one is needed.
module liveness {
  const WS: Set[int]
  const JS: Set[int]
  const B: int

  import supervisor(WORKERS = WS, JOBS = JS).* from "./supervisor"

  // How often each job has crashed its worker: the environment's budget, not
  // supervisor state, so it lives here rather than in supervisor.qnt.
  var jobCrashes: int -> int

  action liveInit = all { init, jobCrashes' = JOBS.mapBy(_ => 0) }

  // A crash charged to the job the worker held, within that job's budget.
  action budgetedCrash(w: int): bool = all {
    canCrash(w),
    val j = held(slot.get(w))
    all { jobCrashes.get(j) < B, Crash(w), jobCrashes' = jobCrashes.set(j, jobCrashes.get(j) + 1) },
  }

  // `step` with each job's crashes bounded by its budget; otherwise unchanged.
  action liveStep = {
    nondet w = WORKERS.oneOf()
    nondet j = JOBS.oneOf()
    any {
      all { any { Submit(j), Take(w, j), Complete(w, j), Restart(w) }, jobCrashes' = jobCrashes },
      budgetedCrash(w),
    }
  }

  val vars = (ready, slot, done, submitted, crashes, restarts, jobCrashes)

  // Fairness actions fix every variable in `vars`, as TLC's WF_vars requires;
  // jobCrashes is unchanged by each, exactly as in liveStep.
  action dispatch = {
    nondet w = WORKERS.oneOf()
    nondet j = JOBS.oneOf()
    all { Take(w, j), jobCrashes' = jobCrashes }
  }
  action report(w: int): bool = {
    nondet j = JOBS.oneOf()
    all { Complete(w, j), jobCrashes' = jobCrashes }
  }
  action restart(w: int): bool = all { Restart(w), jobCrashes' = jobCrashes }

  temporal dispatchFair = weakFair(dispatch, vars)
  temporal workersReport = WORKERS.forall(w => weakFair(report(w), vars))
  temporal restartsHappen = WORKERS.forall(w => weakFair(restart(w), vars))

  temporal eventuallyDone = JOBS.forall(j => submitted.contains(j).leadsTo(done.contains(j)))

  temporal live = and(dispatchFair, workersReport, restartsHappen).implies(eventuallyDone)

  // Controls: each must be violated.
  temporal withoutDispatch = and(workersReport, restartsHappen).implies(eventuallyDone)
  temporal withoutReports = and(dispatchFair, restartsHappen).implies(eventuallyDone)
  temporal withoutRestarts = and(dispatchFair, workersReport).implies(eventuallyDone)
  temporal unfair = eventuallyDone
}

module liveSmall {
  import liveness(WS = Set(0, 1), JS = Set(0, 1, 2), B = 2).* from "./liveness"
}
module liveMedium {
  import liveness(WS = Set(0, 1, 2), JS = Set(0, 1, 2, 3, 4), B = 1).* from "./liveness"
}

// Larger instances for `make live-large` (opt-in: about 17 minutes in total).
module live4w5j {
  import liveness(WS = Set(0, 1, 2, 3), JS = Set(0, 1, 2, 3, 4), B = 1).* from "./liveness"
}
module live3w6j {
  import liveness(WS = Set(0, 1, 2), JS = Set(0, 1, 2, 3, 4, 5), B = 1).* from "./liveness"
}
module live3w5jB2 {
  import liveness(WS = Set(0, 1, 2), JS = Set(0, 1, 2, 3, 4), B = 2).* from "./liveness"
}
