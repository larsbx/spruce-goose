import Supervisor
import Supervisor.Wire

/-- `lean_model <steps-in> <trace-out>`: the proved model as an MBT target. -/
def main : List String → IO UInt32
  | [inp, out] => do
    match Supervisor.Wire.replay (← IO.FS.readBinFile inp) with
    | .error e => IO.eprintln e; return 2
    | .ok (img, refused) =>
      IO.FS.writeBinFile out img
      IO.println s!"lean_model: {refused} refused -> {out}"
      return if refused > 0 then 1 else 0
  | _ => do IO.eprintln "usage: lean_model <steps-in> <trace-out>"; return 2
