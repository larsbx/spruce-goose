// The supervisor's imperative shell: actors and typed queues around core.goose.
//
//   main ──Rec(SUBMIT)──▶ supervisor ──Assign──▶ worker (contained, one per monitor)
//                          ▲   │  ▲                  │
//                          │   │  └──Rec(TAKE/COMPLETE)┘
//                          │   └──Logged──▶ main (the logger)
//            monitor ──Rec(CRASH/EXITED)──┘   (thread_wait on its contained worker)
//
// The supervisor is the only consumer of Rec, so its processing order is a
// total order of all events: that order is the trace. In driven mode (MBT)
// the harness supplies every Rec, including CRASH and RESTART, and the
// supervisor performs no effects. Probes (kind >= PROBE) are answered from a
// copy of the state and change nothing.
import core;
import wire;
import std;

struct Assign { job: i32, attempt: i32 }        // job < 0: stop
struct Logged { rec: Rec, ok: bool, v: i32[..K_MAX] }

// Fault injection: job j crashes its worker on its first attempt iff
// pm > 0 and j % pm == pm - 1. Called only after TAKE is reported, so the
// supervisor always knows what a crashed worker held (docs/design.md).
fn poisoned(pm: i64, job: i32, attempt: i32) -> bool {
    pm > 0 && job % pm == pm - 1 && attempt == 0
}

thread_fn worker(w: i32, pm: i64) {
    loop {
        let a = qget<Assign>();
        guard a.job >= 0 else { return; }
        qput(Rec { kind: TAKE, w: w, job: a.job });
        assert(!poisoned(pm, a.job, a.attempt));            // the injected fault
        qput(Rec { kind: COMPLETE, w: w, job: a.job });
    }
}

// The link: turns a contained worker's end into a message (BEAM-style).
thread_fn monitor(w: i32, pm: i64) {
    let ok = thread_wait(thread_spawn_contained(worker, w, pm));
    qput(Rec { kind: if ok { EXITED } else { CRASH }, w: w, job: -1 });
}

fn emit(r: Rec, ok: bool, s: Sup&) {
    var m = Logged { rec: r, ok: ok, v: [] };
    alpha(s, m.v);
    qput(m);
}

thread_fn supervisor(nw: i64, nj: i64, live: bool, pm: i64) {
    var s = sup_new(nw, nj);
    var attempts: i32[..MAXJ] = [];
    for j in nj { attempts.push(0); }
    emit(Rec { kind: INIT, w: -1, job: -1 }, true, s);
    if live { for w in nw { thread_spawn(monitor, w as i32, pm); } }
    var stopping = false;
    var exited = 0;
    loop {
        let r = qget<Rec>();
        if r.kind == STOP { break; }
        if r.kind == EXITED {
            exited++;
            if exited == nw { break; }
            continue;
        }
        if r.kind >= PROBE {
            var t = s;                                         // Sup is a flat value: a copy
            emit(r, step(t, Rec { kind: r.kind - PROBE, w: r.w, job: r.job }), s);
            continue;
        }
        let lost = if r.kind == CRASH && has_w(s, r.w) { held(s.slot[r.w]) } else { -1 };
        let ok = step(s, r);
        emit(r, ok, s);
        guard live else { continue; }
        // Live, a refused event means the shell broke the protocol the model
        // describes: stop now and hand over the trace that shows it.
        guard ok else { break; }
        // Effects: the shell's half of each action.
        if r.kind == SUBMIT { qput(Assign { job: r.job, attempt: attempts[r.job] }); }
        if r.kind == CRASH {
            attempts[lost]++;
            qput(Assign { job: lost, attempt: attempts[lost] });
            qput(Rec { kind: RESTART, w: r.w, job: -1 });     // restart via self-message
        }
        if r.kind == RESTART { thread_spawn(monitor, r.w, pm); }
        if !stopping && all_done(s) {
            stopping = true;
            for w in nw { qput(Assign { job: -1, attempt: 0 }); }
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
