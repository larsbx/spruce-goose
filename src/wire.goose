// spruce-trace-v1: the one file format for both directions.
//   MBT input   (tools/spruce.py itf -> mbt):        steps only, no states
//   trace output (mbt or system -> tools/spruce.py):  steps and states
// Three framed images back to back, as `to_bytes` writes them:
//   i32[>..]  meta   = [MAGIC, VERSION, workers, jobs]
//   Step[>..] steps  = one per event, in processing order
//   i32[>..]  states = alpha after init, then after each step (K = 2+workers+jobs each)
// Every image is verified by `from_bytes` on load; tools/spruce.py mirrors this.
import core;
import os;

let MAGIC = 0x31545053;               // "SPT1" little-endian
let VERSION = 1;

struct Step { kind: i32, w: i32, job: i32, ok: i32 }

fn save_trace(path: u8[:], nw: i64, nj: i64, steps: Step[>..]&, states: i32[>..]&) -> bool {
    var meta: i32[>..] = [];
    meta.push(MAGIC); meta.push(VERSION); meta.push(nw as i32); meta.push(nj as i32);
    var out: u8[>..] = [];
    meta.to_bytes(out);
    steps.to_bytes(out);
    states.to_bytes(out);
    write_file(path, out)
}

// End of the framed image starting at `pos`, or -1 if it does not fit.
fn frame_end(b: u8[:], pos: i64) -> i64 {
    guard pos < b.len else { return -1; }
    let n, k = parse_uleb(b[pos..]);
    guard k > 0 && pos + k + n <= b.len else { return -1; }
    pos + k + n
}
