import Supervisor.OptThreads

/-!
# The optimized threads against what they should do, executed

`lake env lean --run OptDiff.lean` runs the two sides of `OptSup.sup_obs`, on scripted
messages, and of `OptStart.start_obs`, and `main` through `collect` against `mainRef`, each
at every budget, and prints the first observation that differs. It proves nothing. `make controls` uses it on mutants of the optimized tree: a mutant must break the
proof *and* differ here, because the proof names the tree's shape and would also reject an
equivalent rewriting of it. It imports nothing that a mutant breaks.
-/

open GS OptThreads Threads

/-- What a run shows: its requests, where the machine reads them, and its end. -/
def showObs : Option (List V × Fin) → String
  | some x => let y := norm x; s!"{y.1.length} requests, {repr y.2}: {repr y.1}"
  | none => "undefined"

def sub (j : Int) : Core.Rec := ⟨Core.SUBMIT, -1, j⟩
def ok (w j : Int) : Core.Rec := ⟨Core.COMPLETE, w, j⟩
def crash (w : Int) : Core.Rec := ⟨Core.CRASH, w, -1⟩
def restart (w : Int) : Core.Rec := ⟨Core.RESTART, w, -1⟩

/-- Workers, jobs, and the records received. Most are live runs to the end; one record is
refused, and the last two sizes are ones `shell_new` rejects. -/
def scripts : List (Int × Int × List Core.Rec) :=
  [(1, 1, [sub 0, ok 0 0]),
   (1, 1, [sub 0, crash 0, restart 0, ok 0 0]),
   (2, 1, [sub 0, ok 0 0]),
   (1, 2, [sub 0, sub 1, ok 0 0, ok 0 1]),
   -- the last job is done while a restart is pending: the supervisor must still wait for it
   (2, 1, [sub 0, crash 0, ok 1 0, restart 0]),
   -- a completion by a worker that holds nothing: refused
   (2, 1, [sub 0, ok 1 0]),
   (2, 3, [sub 0, sub 1, sub 2, ok 1 1, crash 0, restart 0, ok 1 2, ok 0 0]),
   (0, 1, []), (1, 65, [])]

/-- An optimized thread against its machine: name, specialization, arguments, machine, records. -/
def threads : List (String × Nat × List V × St × List Core.Rec) :=
  (scripts.map fun (nw, nj, O) => (s!"supervisor, {nw} workers, {nj} jobs, {O.length} records", 7,
    [.int nw, .int nj, .bool true, .int 2], .supervisor .p0 { (default : supervisorL) with nw, nj, live := true, pm := 2 }, O))
  ++ [(2, 3), (1, 1), (3, 0)].map fun (nw, nj) => (s!"start, {nw} workers, {nj} jobs", 6,
    [.int nw, .int nj, .int 5], .start .p0 { (default : startL) with nw, nj, pm := 5 }, [])

def lg (k w j : Int) (ok : Bool) (v : List Int) : Logged := ⟨⟨k, w, j⟩, ok, v⟩

/-- Messages for `main`: a run to END, with more queued after it; one cut short; and one with a
refused event, a refused probe and an accepted probe. `OptWhole.lean` proves that the system
sends no such message, so only this test covers the count of refusals. -/
def logs : List (List Logged) :=
  let i := lg INIT (-1) (-1) true [10, 11]
  let e := lg END (-1) (-1) true [90]
  [[i, lg 0 (-1) 0 true [20], lg 1 2 0 true [], lg 2 2 0 true [30, 31, 32], e, i],
   [i, lg 0 (-1) 1 true [20]],
   [i, lg 2 1 0 false [40], lg 9 0 1 false [50], lg 8 0 0 true [60], e]]

/-- `main` from `start` through `collect`, as lists: its requests, and once it has END the
steps, the states and the count of refused events. -/
def mainRef (nw nj pm : Int) (O : List Logged) (b : Nat) : String :=
  let start := (List.range nj.toNat).map (fun j : Nat => rqPut 0 (encMsg (.Rec (sub j)))) ++
    [rqSpawn 7 [.int nw, .int nj, .bool true, .int pm]]
  let body := O.takeWhile (·.ev.kind ≠ END)
  let taken := O.take (body.length + 1)
  if body.length < O.length ∧ start.length + taken.length ≤ b then
    let steps := (body.filter (·.ev.kind ≠ INIT)).map fun m =>
      V.tag 0 [.int m.ev.kind, .int m.ev.w, .int m.ev.job, .int (if m.ok then 1 else 0)]
    let refused := body.countP fun m => !m.ok && m.ev.kind < PROBE
    s!"done: {repr (V.arr steps)}, {repr (V.arr (body.flatMap (·.v.map .int)))}, {repr (V.int refused)}"
  else s!"waits: {repr (V.arr ((start ++ List.replicate (taken.length + 1) (rqGet 1)).take (b + 1)))}"

def showMain (r : Option Res) : String :=
  match r with
  | some (.ok (.halt, σ)) => s!"waits: {repr (σ LOG)}"
  | some (.ok (.v _, σ)) => s!"done: {repr (σ 408)}, {repr (σ 409)}, {repr (σ 410)}"
  | _ => "undefined"

/-- What is compared: a name, the budgets, and what each side shows at a budget. -/
def runs : List (String × Nat × (Nat → String) × (Nat → String)) :=
  threads.map (fun (name, sp, args, s, O) => (name, 4 * O.length + 5,
    fun b => showObs (oobs 4 sp args O b (b + 1)), fun b => showObs (mobs 200 s O b))) ++
  logs.map fun O => (s!"main, {O.length} messages", 2 + O.length + 3,
    fun b => showMain (mainRun 4 [.int 3, .int 2, .int 5] O b (b + 1)), mainRef 3 2 5 O)

def main : IO UInt32 := do
  let mut n := 0
  for (name, budgets, opt, ref) in runs do
    for b in List.range budgets do
      if opt b = "undefined" ∨ opt b ≠ ref b then
        IO.println s!"differs: {name}, budget {b}\n  optimized {opt b}\n  expected  {ref b}"
        return 1
      n := n + 1
  IO.println s!"optimized threads as expected on {n} observations"
  return 0
