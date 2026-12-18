// The supervisor's functional core: state, events, the step function, the
// abstraction alpha and the model invariants. No threads, no queues, no IO.
// Mirrors spec/supervisor.qnt; the names below follow the spec's.
import std;

let MAXW = 16;
let MAXJ = 64;
let K_MAX = 2 + MAXW + MAXJ;           // longest observation vector

// Event kinds on the wire and in the supervisor's inbox. 0..4 are the spec's
// actions; the rest are protocol messages the model does not see.
let INIT = -1;
let SUBMIT = 0;
let TAKE = 1;
let COMPLETE = 2;
let CRASH = 3;
let RESTART = 4;
let STOP = 6;                          // driven mode: end of input
let END = 7;                           // end of a log
let PROBE = 8;                         // PROBE + k: "would you accept k?", never committed

struct Rec { kind: i32, w: i32, job: i32 }

// ---- state -------------------------------------------------------------------

enum Slot { Idle, Busy { job: i32 }, Down }               // = spec type Slot
enum JobSt { Unsubmitted, Ready, Running, Done }          // spec sets, per job

struct Sup {
    slot: Slot[..MAXW],
    job: JobSt[..MAXJ],
    crashes: i32,
    restarts: i32,
}

fn sup_new(nw: i64, nj: i64) -> Sup {
    assert(nw >= 1 && nw <= MAXW && nj >= 1 && nj <= MAXJ);
    var s = Sup { slot: [], job: [], crashes: 0, restarts: 0 };
    for i in nw { s.slot.push(Slot.Idle); }
    for i in nj { s.job.push(JobSt.Unsubmitted); }
    return s;
}

fn held(x: Slot) -> i32 { match x { Busy b => b.job, _ => -1 } }
fn is_idle(x: Slot) -> bool { match x { Idle => true, _ => false } }
fn is_down(x: Slot) -> bool { match x { Down => true, _ => false } }
fn has_w(s: Sup&, w: i32) -> bool { w >= 0 && w < s.slot.len }
fn has_j(s: Sup&, j: i32) -> bool { j >= 0 && j < s.job.len }

// The lowest idle worker and the lowest ready job, or -1, -1: a Take the
// model enables, chosen deterministically (the live dispatch policy).
fn next_take(s: Sup&) -> i32, i32 {
    var w: i32 = -1;
    for i in s.slot.len { if is_idle(s.slot[i]) { w = i as i32; break; } }
    guard w >= 0 else { return -1, -1; }
    for j in s.job.len { if s.job[j] == JobSt.Ready { return w, j as i32; } }
    return -1, -1;
}

fn all_done(s: Sup&) -> bool {
    for x in s.job { if x != JobSt.Done { return false; } }
    true
}

// ---- events and the step function -------------------------------------------
// One case function per spec action. The guard is the action's enabling
// condition, the body its update; `false` means disabled, state untouched.
// Adding a variant to Ev is a compile error until it has its own case.

enum Ev {
    Submit { job: i32 },
    Take { w: i32, job: i32 },
    Complete { w: i32, job: i32 },
    Crash { w: i32 },
    Restart { w: i32 },
}

fn apply(e: Ev.Submit, s: Sup&) -> bool {
    guard has_j(s, e.job) && s.job[e.job] == JobSt.Unsubmitted else { return false; }
    s.job[e.job] = JobSt.Ready;
    true
}

fn apply(e: Ev.Take, s: Sup&) -> bool {
    guard has_w(s, e.w) && is_idle(s.slot[e.w]) && has_j(s, e.job) && s.job[e.job] == JobSt.Ready
    else { return false; }
    s.slot[e.w] = Slot.Busy { job: e.job };
    s.job[e.job] = JobSt.Running;
    true
}

fn apply(e: Ev.Complete, s: Sup&) -> bool {
    // has_j first: held(Idle) is -1, so Complete(w, -1) would match an idle worker.
    guard has_w(s, e.w) && has_j(s, e.job) && held(s.slot[e.w]) == e.job else { return false; }
    s.slot[e.w] = Slot.Idle;
    s.job[e.job] = JobSt.Done;
    true
}

fn apply(e: Ev.Crash, s: Sup&) -> bool {
    guard has_w(s, e.w) else { return false; }
    let j = held(s.slot[e.w]);
    guard j >= 0 else { return false; }
    s.slot[e.w] = Slot.Down;
    s.job[j] = JobSt.Ready;
    s.crashes++;
    true
}

fn apply(e: Ev.Restart, s: Sup&) -> bool {
    guard has_w(s, e.w) && is_down(s.slot[e.w]) else { return false; }
    s.slot[e.w] = Slot.Idle;
    s.restarts++;
    true
}

// A wire record as an event; `false` for kinds that are not spec actions.
fn decode(r: Rec) -> Ev, bool {
    match r.kind {
        SUBMIT => { return Ev.Submit { job: r.job }, true; },
        TAKE => { return Ev.Take { w: r.w, job: r.job }, true; },
        COMPLETE => { return Ev.Complete { w: r.w, job: r.job }, true; },
        CRASH => { return Ev.Crash { w: r.w }, true; },
        RESTART => { return Ev.Restart { w: r.w }, true; },
        _ => { return Ev.Submit { job: -1 }, false; },
    }
}

// Decode and apply, then re-establish the invariants. `false`: refused.
fn step(s: Sup&, r: Rec) -> bool {
    let e, known = decode(r);
    guard known else { return false; }
    let ok = apply(e, s);
    check(s);
    ok
}

// ---- invariants: spec `partition` and `accounting` --------------------------

fn check(s: Sup&) {
    var down = 0;
    for x in s.slot {
        if is_down(x) { down++; }
        let j = held(x);
        if j >= 0 { assert(has_j(s, j) && s.job[j] == JobSt.Running); }
    }
    for j in s.job.len {
        var holders = 0;
        for x in s.slot { if held(x) == j { holders++; } }
        assert(holders == (if s.job[j] == JobSt.Running { 1 } else { 0 }));   // partition
    }
    assert(s.crashes - s.restarts == down);                                    // accounting
}

// ---- abstraction: identical to spec `alpha` ---------------------------------

fn slot_code(x: Slot) -> i32 { match x { Idle => -1, Down => -2, Busy b => b.job } }

fn job_code(x: JobSt) -> i32 {
    match x { Unsubmitted => 0, Ready => 1, Running => 2, Done => 3 }
}

fn alpha(s: Sup&, out: i32[..K_MAX]&) {
    out.clear();
    out.push(s.crashes);
    out.push(s.restarts);
    for x in s.slot { out.push(slot_code(x)); }
    for x in s.job { out.push(job_code(x)); }
}

// ---- the shell's decisions ----------------------------------------------------
// Everything the live supervisor decides, as functions of its state; the
// thread in shell.goose only receives, logs, sends and spawns as told.

struct Shell {
    s: Sup,
    attempts: i32[..MAXJ],             // attempts[j]: crashes of job j so far
    pending: i32,                      // RESTART self-messages in flight
}

fn shell_new(nw: i64, nj: i64) -> Shell {
    var sh = Shell { s: sup_new(nw, nj), attempts: [], pending: 0 };
    for j in nj { sh.attempts.push(0); }
    sh
}

// The live supervisor stops once every job is done and no restart is in flight.
fn finished(sh: Shell&) -> bool { all_done(sh.s) && sh.pending == 0 }

// Commit a received event: whether the model accepts it, and the worker to
// restart (by self-message) or -1.
fn receive(sh: Shell&, r: Rec) -> bool, i32 {
    let lost = if r.kind == CRASH && r.w >= 0 && r.w < sh.s.slot.len { held(sh.s.slot[r.w]) } else { -1 };
    let ok = step(sh.s, r);
    guard ok else { return false, -1; }
    if r.kind == CRASH {
        sh.attempts[lost]++;
        sh.pending++;
        return true, r.w;
    }
    if r.kind == RESTART { sh.pending--; }
    return true, -1;
}

// Commit the next Take the model enables: worker, job and attempt, or -1s.
fn dispatch(sh: Shell&) -> i32, i32, i32 {
    let w, j = next_take(sh.s);
    guard w >= 0 else { return -1, -1, -1; }
    let ok = step(sh.s, Rec { kind: TAKE, w: w, job: j });
    assert(ok);
    return w, j, sh.attempts[j];
}
