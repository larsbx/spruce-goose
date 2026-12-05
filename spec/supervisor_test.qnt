// Unit runs for the model. Each run is a hand-written scenario; `.fail()`
// asserts that an action is disabled (the model refuses the event).
module supervisor_test {
  import supervisor(WORKERS = Set(0, 1), JOBS = Set(0, 1, 2)).* from "./supervisor"

  run initAlphaTest = init.expect(alpha == [0, 0, -1, -1, 0, 0, 0])

  run happyPathTest =
    init
      .then(Submit(0)).expect(alpha == [0, 0, -1, -1, 1, 0, 0])
      .then(Take(1, 0)).expect(alpha == [0, 0, -1, 0, 2, 0, 0])
      .then(Complete(1, 0)).expect(alpha == [0, 0, -1, -1, 3, 0, 0] and inv)

  run crashRequeuesAndRestartsTest =
    init
      .then(Submit(2))
      .then(Take(0, 2))
      .then(Crash(0)).expect(alpha == [1, 0, -2, -1, 0, 0, 1] and inv)
      .then(Take(1, 2)).expect(alpha == [1, 0, -2, 2, 0, 0, 2] and inv)
      .then(Restart(0)).expect(alpha == [1, 1, -1, 2, 0, 0, 2] and inv)
      .then(Complete(1, 2)).expect(done == Set(2) and inv)

  run noDoubleSubmitTest = init.then(Submit(0)).then(Submit(0)).fail()
  run noTakeUnsubmittedTest = init.then(Take(0, 1)).fail()
  run noTakeWhileBusyTest = init.then(Submit(0)).then(Submit(1)).then(Take(0, 0)).then(Take(0, 1)).fail()
  run noCompleteWrongJobTest = init.then(Submit(0)).then(Take(0, 0)).then(Complete(0, 1)).fail()
  run noCrashWhenIdleTest = init.then(Crash(0)).fail()
  run noTakeWhileDownTest = init.then(Submit(0)).then(Take(0, 0)).then(Crash(0)).then(Take(0, 0)).fail()
  // Guards are total: out-of-range identities are simply not enabled.
  run guardsTotalTest = init.expect(
    not(canSubmit(-1) or canSubmit(3) or canTake(-1, 0) or canTake(2, 0) or canComplete(5, 0)
        or canComplete(0, -1) or canCrash(-1) or canRestart(2)))
  run noRestartWhenUpTest = init.then(Restart(1)).fail()
}
