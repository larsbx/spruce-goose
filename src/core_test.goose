// Unit tests for the core, mirroring spec/supervisor_test.qnt run for run:
// the same scenarios, the same expected alpha vectors, the same refusals.
import core;

fn ev(kind: i64, w: i64, job: i64) -> Rec { Rec { kind: kind as i32, w: w as i32, job: job as i32 } }

fn expect(s: Sup&, want: i32[:], what: u8[:]) {
    var v: i32[..K_MAX] = [];
    alpha(s, v);
    guard v[..] == want else { abort(str(what, ": alpha ", v, " != ", want)); }
}

fn accepts(s: Sup&, r: Rec, what: u8[:]) { guard step(s, r) else { abort(str(what, ": refused ", r)); } }

// Refusal must also leave the state untouched.
fn refuses(s: Sup&, r: Rec, what: u8[:]) {
    var before: i32[..K_MAX] = [];
    alpha(s, before);
    guard !step(s, r) else { abort(str(what, ": accepted ", r)); }
    expect(s, before[..], what);
}

fn main() {
    block {
        var s = sup_new(2, 3);
        expect(s, [0, 0, -1, -1, 0, 0, 0], "initAlpha");
    }
    block {
        var s = sup_new(2, 3);
        accepts(s, ev(SUBMIT, 0, 0), "happyPath");    expect(s, [0, 0, -1, -1, 1, 0, 0], "happyPath 1");
        accepts(s, ev(TAKE, 1, 0), "happyPath");      expect(s, [0, 0, -1, 0, 2, 0, 0], "happyPath 2");
        accepts(s, ev(COMPLETE, 1, 0), "happyPath");  expect(s, [0, 0, -1, -1, 3, 0, 0], "happyPath 3");
    }
    block {
        var s = sup_new(2, 3);
        accepts(s, ev(SUBMIT, 0, 2), "crash");
        accepts(s, ev(TAKE, 0, 2), "crash");
        accepts(s, ev(CRASH, 0, -1), "crash");     expect(s, [1, 0, -2, -1, 0, 0, 1], "crash 1");
        accepts(s, ev(TAKE, 1, 2), "crash");       expect(s, [1, 0, -2, 2, 0, 0, 2], "crash 2");
        accepts(s, ev(RESTART, 0, -1), "crash");   expect(s, [1, 1, -1, 2, 0, 0, 2], "crash 3");
        accepts(s, ev(COMPLETE, 1, 2), "crash");   expect(s, [1, 1, -1, -1, 0, 0, 3], "crash 4");
    }
    block { var s = sup_new(2, 3); accepts(s, ev(SUBMIT, 0, 0), "x"); refuses(s, ev(SUBMIT, 0, 0), "noDoubleSubmit"); }
    block { var s = sup_new(2, 3); refuses(s, ev(TAKE, 0, 1), "noTakeUnsubmitted"); }
    block {
        var s = sup_new(2, 3);
        accepts(s, ev(SUBMIT, 0, 0), "x"); accepts(s, ev(SUBMIT, 0, 1), "x"); accepts(s, ev(TAKE, 0, 0), "x");
        refuses(s, ev(TAKE, 0, 1), "noTakeWhileBusy");
    }
    block {
        var s = sup_new(2, 3);
        accepts(s, ev(SUBMIT, 0, 0), "x"); accepts(s, ev(TAKE, 0, 0), "x");
        refuses(s, ev(COMPLETE, 0, 1), "noCompleteWrongJob");
    }
    block { var s = sup_new(2, 3); refuses(s, ev(CRASH, 0, -1), "noCrashWhenIdle"); }
    block {
        var s = sup_new(2, 3);
        accepts(s, ev(SUBMIT, 0, 0), "x"); accepts(s, ev(TAKE, 0, 0), "x"); accepts(s, ev(CRASH, 0, -1), "x");
        refuses(s, ev(TAKE, 0, 0), "noTakeWhileDown");
    }
    block { var s = sup_new(2, 3); refuses(s, ev(RESTART, 1, -1), "noRestartWhenUp"); }
    // Implementation-only: out-of-range identities and protocol kinds are refused.
    block {
        var s = sup_new(2, 3);
        refuses(s, ev(SUBMIT, 0, 3), "jobOutOfRange");
        refuses(s, ev(SUBMIT, 0, -1), "negativeJob");
        accepts(s, ev(SUBMIT, 0, 0), "x");
        refuses(s, ev(TAKE, 2, 0), "workerOutOfRange");
        refuses(s, ev(STOP, 0, -1), "protocolKind");
        refuses(s, ev(COMPLETE, 1, -1), "completeIdleWithNoJob");   // found by MBT probes
    }
    // next_take proposes only enabled Takes, lowest idle worker and ready job first.
    block {
        var s = sup_new(2, 3);
        let w0, j0 = next_take(s);
        guard w0 == -1 && j0 == -1 else { abort("next_take on empty"); }
        accepts(s, ev(SUBMIT, 0, 2), "x"); accepts(s, ev(SUBMIT, 0, 1), "x");
        let w1, j1 = next_take(s);
        guard w1 == 0 && j1 == 1 else { abort(str("next_take ", w1, " ", j1)); }
        accepts(s, ev(TAKE, w1, j1), "x");
        accepts(s, ev(TAKE, 1, 2), "x");
        let w2, j2 = next_take(s);
        guard w2 == -1 else { abort("next_take with no idle worker"); }
    }
    print("core_test: all passed");
}
