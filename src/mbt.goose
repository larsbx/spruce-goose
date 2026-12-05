// Model-based test harness: replays a model-generated event sequence through
// the real supervisor actor and its real queues, records the supervisor's
// trace, and fails on the first event the implementation refuses.
//   mbt <steps-in> <trace-out>
import shell;
import os;

fn main() {
    guard arg_count() == 3 else { print("usage: mbt <steps-in> <trace-out>"); exit(2); }
    var inp: u8[>..] = [];
    var out: u8[>..] = [];
    arg(1, inp);
    arg(2, out);
    var file: u8[>..] = [];
    guard read_file(inp, file) else { print("cannot read ", inp); exit(2); }
    let e0 = frame_end(file, 0);
    guard e0 > 0 else { print("bad meta frame"); exit(2); }
    let meta, mok = from_bytes<i32[>..]>(file[0..e0]);
    guard mok && meta.len == 4 && meta[0] == MAGIC && meta[1] == VERSION else { print("bad header"); exit(2); }
    let e1 = frame_end(file, e0);
    guard e1 > 0 else { print("bad steps frame"); exit(2); }
    let input, iok = from_bytes<Step[>..]>(file[e0..e1]);
    guard iok else { print("steps image rejected by from_bytes"); exit(2); }
    let nw: i64 = meta[2];
    let nj: i64 = meta[3];

    let sup = thread_spawn(supervisor, nw, nj, false, 0);
    for st in input { qput(Rec { kind: st.kind, w: st.w, job: st.job }); }
    qput(Rec { kind: STOP, w: -1, job: -1 });
    var steps: Step[>..] = [];
    var states: i32[>..] = [];
    let refused = collect(steps, states);
    thread_wait(sup);
    guard save_trace(out, nw, nj, steps, states) else { print("cannot write ", out); exit(1); }
    print("mbt: ", steps.len, " events replayed, ", refused, " refused -> ", out);
    if refused > 0 { exit(1); }
}
