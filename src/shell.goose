// The supervisor's imperative shell: actors and typed queues around core.goose.
//
//   main ──Rec(SUBMIT)──▶ supervisor ──spawn(w, job)──▶ monitor ──spawn_contained──▶ worker
//                          ▲   │                          │
//                          │   └──Logged──▶ main          │ thread_wait: true  → COMPLETE
//                          └──────Rec(COMPLETE / CRASH)───┘              false → CRASH
//
// Ownership is recorded before any worker code runs: the supervisor commits
// Take(w, j) itself and only then spawns the monitor that runs job j in a
// worker contained for that one job. The monitor reports exactly one outcome
// per Take, whatever line the worker dies on, so no job can be lost
// (docs/design.md, "Ownership at dispatch").
//
// The supervisor is the only consumer of Rec, so its processing order is a
// total order of all events: that order is the trace. In driven mode (MBT)
// the harness supplies every Rec, TAKE included, and the supervisor performs
// no effects. Probes (kind >= PROBE) are answered from a copy of the state.
import core;
import wire;
import std;

struct Logged { ev: Rec, ok: bool, v: i32[..K_MAX] }

// Fault injection: job j crashes its worker on its first attempt iff
// pm > 0 and j % pm == pm - 1.
fn poisoned(pm: i64, job: i32, attempt: i32) -> bool {
    pm > 0 && job % pm == pm - 1 && attempt == 0
}

// One job, start to finish. Any abort here, before or after the fault, ends
// only this worker and becomes CRASH for the Take that started it.
thread_fn worker(job: i32, attempt: i32, pm: i64) {
    assert(!poisoned(pm, job, attempt));                    // the injected fault
}

// The link (BEAM-style): the contained worker's end is the job's outcome.
thread_fn monitor(w: i32, job: i32, attempt: i32, pm: i64) {
    let ok = thread_wait(thread_spawn_contained(worker, job, attempt, pm));
    qput(Rec { kind: if ok { COMPLETE } else { CRASH }, w: w, job: if ok { job } else { -1 } });
}

fn emit(r: Rec, ok: bool, s: Sup&) {
    var m = Logged { ev: r, ok: ok, v: [] };
    alpha(s, m.v);
    qput(m);
}

thread_fn supervisor(nw: i64, nj: i64, live: bool, pm: i64) {
    var sh = shell_new(nw, nj);
    emit(Rec { kind: INIT, w: -1, job: -1 }, true, sh.s);
    loop {
        guard !(live && finished(sh)) else { break; }
        let r = qget<Rec>();
        if r.kind == STOP { break; }
        if r.kind >= PROBE {
            var t = sh.s;                                      // Sup is a flat value: a copy
            emit(r, step(t, Rec { kind: r.kind - PROBE, w: r.w, job: r.job }), sh.s);
            continue;
        }
        let ok, restart = receive(sh, r);
        emit(r, ok, sh.s);
        guard live else { continue; }
        // Live, a refused event means the shell broke the protocol the model
        // describes: stop now and hand over the trace that shows it.
        guard ok else { break; }
        if restart >= 0 { qput(Rec { kind: RESTART, w: restart, job: -1 }); }
        // Dispatch: Take is the supervisor's own decision, committed before
        // the spawn that acts on it.
        loop {
            let w, j, a = dispatch(sh);
            guard w >= 0 else { break; }
            emit(Rec { kind: TAKE, w: w, job: j }, true, sh.s);
            thread_spawn(monitor, w, j, a, pm);
        }
    }
    emit(Rec { kind: END, w: -1, job: -1 }, true, sh.s);
}

// main's share of the protocol: every job is queued before the supervisor
// starts. Returns the supervisor's id, for main to wait on.
fn start(nw: i64, nj: i64, pm: i64) -> i64 {
    for j in nj { qput(Rec { kind: SUBMIT, w: -1, job: j as i32 }); }
    thread_spawn(supervisor, nw, nj, true, pm)
}

// Drain Logged messages until END into the trace arrays. Returns the number
// of refused events; a refused probe is an answer, not a refusal.
fn collect(steps: Step[>..]&, states: i32[>..]&) -> i64 {
    var refused = 0;
    loop {
        let m = qget<Logged>();
        guard m.ev.kind != END else { return refused; }
        if m.ev.kind != INIT {
            steps.push(Step { kind: m.ev.kind, w: m.ev.w, job: m.ev.job, ok: if m.ok { 1 } else { 0 } });
            if !m.ok && m.ev.kind < PROBE { refused++; }
        }
        for x in m.v { states.push(x); }
    }
}
