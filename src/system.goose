// The live system: real workers, real crashes, real restarts. Writes the
// supervisor's trace for validation against the spec (tools/spruce.py tv).
//   system <workers> <jobs> <poison-modulus> <trace-out>
import shell;
import os;

fn arg_int(i: i64) -> i64 {
    var a: u8[>..] = [];
    arg(i, a);
    let v, ok = parse_int(a);
    guard ok else { abort(str("not an integer: ", a)); }
    v
}

fn main() {
    guard arg_count() == 5 else { print("usage: system <workers> <jobs> <poison-modulus> <trace-out>"); exit(2); }
    let nw = arg_int(1);
    let nj = arg_int(2);
    let pm = arg_int(3);
    var out: u8[>..] = [];
    arg(4, out);
    for j in nj { qput(Rec { kind: SUBMIT, w: -1, job: j as i32 }); }
    let sup = thread_spawn(supervisor, nw, nj, true, pm);
    var steps: Step[>..] = [];
    var states: i32[>..] = [];
    let refused = collect(steps, states);
    thread_wait(sup);
    guard save_trace(out, nw, nj, steps, states) else { print("cannot write ", out); exit(1); }
    print("system: ", steps.len, " events, ", refused, " refused -> ", out);
    if refused > 0 { exit(1); }
}
