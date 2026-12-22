import Supervisor.OptThreads

/-!
# The optimized supervisor and entry thread against their machines, executed

`lake env lean --run OptDiff.lean` runs the two sides of `OptSup.sup_obs`, on scripted
messages, and of `OptStart.start_obs`, at every budget, and prints the first observation that differs. It proves
nothing. `make controls` uses it on mutants of the optimized tree: a mutant must break the
proof *and* differ here, because the proof names the tree's shape and would also reject an
equivalent rewriting of it. It imports nothing that a mutant of these two breaks.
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

/-- What is compared: a specialization on its arguments, its machine, and the records. -/
def runs : List (String × Nat × List V × St × List Core.Rec) :=
  (scripts.map fun (nw, nj, O) => (s!"supervisor, {nw} workers, {nj} jobs, {O.length} records", 7,
    [.int nw, .int nj, .bool true, .int 2], .supervisor .p0 { (default : supervisorL) with nw, nj, live := true, pm := 2 }, O))
  ++ [(2, 3), (1, 1), (3, 0)].map fun (nw, nj) => (s!"start, {nw} workers, {nj} jobs", 6,
    [.int nw, .int nj, .int 5], .start .p0 { (default : startL) with nw, nj, pm := 5 }, [])

def main : IO UInt32 := do
  let mut n := 0
  for (name, sp, args, s, O) in runs do
    for b in List.range (4 * O.length + 5) do
      let opt := showObs (oobs 4 sp args O b (b + 1))
      let mach := showObs (mobs 200 s O b)
      if opt = "undefined" ∨ opt ≠ mach then
        IO.println s!"differs: {name}, budget {b}\n  optimized {opt}\n  machine   {mach}"
        return 1
      n := n + 1
  IO.println s!"optimized threads = machines on {n} observations"
  return 0
