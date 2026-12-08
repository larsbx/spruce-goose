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

struct Logged { rec: Rec, ok: bool, v: i32[..K_MAX] }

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
    var m = Logged { rec: r, ok: ok, v: [] };
    alpha(s, m.v);
    qput(m);
}

// Commit r and log it; false if the model refuses it.
fn commit(s: Sup&, r: Rec) -> bool {
    let ok = step(s, r);
    emit(r, ok, s);
    ok
}

thread_fn supervisor(nw: i64, nj: i64, live: bool, pm: i64) {
    var s = sup_new(nw, nj);
    var attempts: i32[..MAXJ] = [];
    for j in nj { attempts.push(0); }
    var restarts_pending = 0;
    emit(Rec { kind: INIT, w: -1, job: -1 }, true, s);
    loop {
        guard !(live && all_done(s) && restarts_pending == 0) else { break; }
        let r = qget<Rec>();
        if r.kind == STOP { break; }
        if r.kind >= PROBE {
            var t = s;                                         // Sup is a flat value: a copy
            emit(r, step(t, Rec { kind: r.kind - PROBE, w: r.w, job: r.job }), s);
            continue;
        }
        let lost = if r.kind == CRASH && has_w(s, r.w) { held(s.slot[r.w]) } else { -1 };
        let ok = commit(s, r);
        guard live else { continue; }
        // Live, a refused event means the shell broke the protocol the model
        // describes: stop now and hand over the trace that shows it.
        guard ok else { break; }
        if r.kind == CRASH {
            attempts[lost]++;
            restarts_pending++;
            qput(Rec { kind: RESTART, w: r.w, job: -1 });     // restart via self-message
        }
        if r.kind == RESTART { restarts_pending--; }
        // Dispatch: Take is the supervisor's own decision, committed before
        // the spawn that acts on it.
        loop {
            let w, j = next_take(s);
            guard w >= 0 else { break; }
            let take = Rec { kind: TAKE, w: w, job: j };
            guard commit(s, take) else { abort("next_take proposed a disabled Take"); }
            thread_spawn(monitor, w, j, attempts[j], pm);
        }
    }
    emit(Rec { kind: END, w: -1, job: -1 }, true, s);
}

// Drain Logged messages until END into the trace arrays. Returns the number
// of refused events; a refused probe is an answer, not a refusal.
fn collect(steps: Step[>..]&, states: i32[>..]&) -> i64 {
    var refused = 0;
    loop {
        let m = qget<Logged>();
        guard m.rec.kind != END else { return refused; }
        if m.rec.kind != INIT {
            steps.push(Step { kind: m.rec.kind, w: m.rec.w, job: m.rec.job, ok: if m.ok { 1 } else { 0 } });
            if !m.ok && m.rec.kind < PROBE { refused++; }
        }
        for x in m.v { states.push(x); }
    }
}
