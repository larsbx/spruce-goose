import Supervisor.OptSup

/-!
# The optimized entry thread

The optimizer leaves `start` only as a block inlined into `main`. `tools/ast2lean.py`
prints that block as it stands (`CoreOpt.sp6`), its parameters the three variables of
`main` it reads. `start_obs` shows that, run as a thread, it makes the requests of the
machine `start` in `Threads.lean`: a SUBMIT for each job, then the supervisor's spawn.
There is no hypothesis: on arguments that make `j as i32` abort, both sides abort.

`OptMain.lean` continues `main` after the block, through `collect`. Parsing the arguments and
writing the trace are not covered.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptStart
open GS GooseRt Threads OptRefines OptThreads OptSup

def startSt (nw nj pm : Int) : St := .start .p0 { (default : startL) with nw := nw, nj := nj, pm := pm }

/-- SUBMIT for job `j`, as `start` queues it. -/
def submit (j : Int) : Msg := .Rec ⟨Core.SUBMIT, -1, j⟩

/-- The jobs `i, …, i + m - 1`. -/
def jobs (i m : Nat) : List V := (List.range' i m).map fun j : Nat => .int (j : Int)

/-- What follows the loop: the supervisor's spawn, as the block's value. -/
def spawnE : E := .eff (.spawn 7) [.var 404, .var 405, .lit (.bool true), .var 406]

/-- The block's variables and the thread's reserved slots. -/
structure SS (nw nj pm : Int) (b : Nat) (pre : List V) (σ : Store) : Prop where
  nw : σ 404 = .int nw
  nj : σ 405 = .int nj
  pm : σ 406 = .int pm
  bud : σ BUDGET = .int b
  log : σ LOG = .arr pre

/-- What one iteration, for job `j`, does: the cast's check, then the put. -/
def Iter (nw nj pm : Int) (pre : List V) (j : Int) (r : Res) : Option Int → Nat → Prop
  | none, _ => r = .error .abort
  | some _, 0 => ∃ σ', r = .ok (.halt, σ') ∧ σ' LOG = .arr (pre ++ [rqPut 0 (encMsg (submit j))])
  | some _, b + 1 => ∃ σ', r = .ok (.v .unit, σ') ∧ SS nw nj pm b (pre ++ [rqPut 0 (encMsg (submit j))]) σ'

theorem body_ev (c : Calls) {nw nj pm : Int} {b : Nat} {pre : List V} {σ : Store} (h : SS nw nj pm b pre σ) (j : Int)
    {o : Option Int} (ho : ckI 32 j = o) : Iter nw nj pm pre j (ev c CoreOpt.sp6_b0 (GS.upd σ 407 (.int j))) o b := by
  subst ho
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  by_cases hf : -(2 ^ 31 : Int) ≤ j ∧ j < 2 ^ 31
  · have hf' : -2147483648 ≤ j ∧ j < 2147483648 := by omega
    cases b <;>
      simp [Iter, ckI, hf', CoreOpt.sp6_b0, ev, seqS, seqL, seqV, need, ret1, deref, asInt, fits, effect, perform,
        logs, GS.upd, h4, h5, LOG, BUDGET, encMsg, encRec, submit, Core.SUBMIT]
    exact ⟨by simp [GS.upd, h1], by simp [GS.upd, h2], by simp [GS.upd, h3], by simp [GS.upd, BUDGET], by simp [GS.upd, LOG]⟩
  · have hf' : ¬(-2147483648 ≤ j ∧ j < 2147483648) := by omega
    simp [Iter, ckI, hf', CoreOpt.sp6_b0, ev, seqS, seqL, seqV, need, ret1, deref, asInt, fits, GS.upd]

/-- The loop from job `i`, then the spawn, against the machine at the head of its loop. The
body is any that does `Iter`: the kernel then never unfolds the evaluator here. -/
theorem loop_sim (c : Calls) (O : List Core.Rec) {nw nj pm : Int} {body : V → Store → Res}
    (hB : ∀ {b pre σ}, SS nw nj pm b pre σ → ∀ j {o}, ckI 32 j = o → Iter nw nj pm pre j (body (.int j) σ) o b) :
    ∀ (m i b : Nat) (σ : Store) (pre : List V) (l : startL), i + m = nj.toNat → SS nw nj pm b pre σ →
      l.nw = nw → l.nj = nj → l.pm = pm → l.j_i = i → l.j_end = nj →
      Sim (seqV (loop body (jobs i m) σ) fun _ σ => ev c spawnE σ)
        pre (.start .p3 l) O b
  | 0, i, b, σ, pre, l, hi, h, e1, e2, e3, e4, e5 => by
    refine sim_next (s' := .start .p1 l) (by simp [prog, start_at, e4, e5]; omega) ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨2, ?_⟩
    cases b <;>
      simp [jobs, loop, seqV, ret1, spawnE, ev, seqL, effect, perform, logs, h1, h2, h3, h4, h5, obsR, mobs, prog,
        start_at, spawnReq, Eqv, norm, cat, GS.upd, asArr, LOG, BUDGET, e1, e2, e3]
  | m + 1, i, b, σ, pre, l, hi, h, e1, e2, e3, e4, e5 => by
    have hlt : (i : Int) < l.j_end := by omega
    rw [show jobs i (m + 1) = .int (i : Int) :: jobs (i + 1) m by simp [jobs, List.range'_succ], loop]
    cases hc : ckI 32 (i : Int) with
    | none =>
      have hb := hB h _ hc
      simp only [Iter] at hb
      have hp : prog (.start .p3 l) = none := by simp [prog, start_at, hlt, e4, hc]
      simp only [hb, seqV]
      exact ⟨1, _, (pre, .abort), rfl, by simp [mobs, hp, cat], rfl⟩
    | some x =>
      have hb := hB h _ hc
      have hx : x = i := by simp only [ckI] at hc; split at hc <;> simp_all
      subst hx

      have hp : prog (.start .p3 l) = some (.put (submit i) (.start .p3 { l with j := i, j_i := i + 1 })) := by
        simp [prog, start_at, hlt, e4, hc, submit, Core.SUBMIT]
      cases b with
      | zero =>
        obtain ⟨σ', he, hl⟩ := hb
        simp only [he, seqV]
        exact sim_put0 hp (by simp [obsR, hl, asArr, submit, Msg.q])
      | succ b =>
        obtain ⟨σ', he, hs⟩ := hb
        simp only [he]
        exact sim_put hp (loop_sim c O hB m (i + 1) b σ' _ _ (by omega) hs e1 e2 e3 (by simp) e5)

/-- A block's own return, caught: nothing to catch where the run is observable. -/
def caught (sp : Nat) : Res → Res
  | .ok (.ret t x, σ) => if t = sp then ret1 σ x else .ok (.ret t x, σ)
  | r => r

theorem obsR_caught {sp : Nat} {r : Res} {x : List V × Fin} (h : obsR r = some x) : obsR (caught sp r) = some x := by
  rcases r with f | ⟨o, σ⟩
  · exact h
  · cases o <;> first | exact h | cases h

/-- **The optimized `start` is its machine**, on any arguments, messages, budget and call depth. -/
theorem start_obs (n F : Nat) (nw nj pm : Int) (O : List Core.Rec) (b : Nat) :
    ∃ N, Eqv (oobs n 6 [.int nw, .int nj, .int pm] O b F) (mobs N (startSt nw nj pm) O b) := by
  let σ1 : Store := GS.upd (GS.upd (GS.upd (σ0 O b F) 400 (.int nw)) 401 (.int nj)) 402 (.int pm)
  let σ2 : Store := GS.upd (GS.upd (GS.upd σ1 404 (.int nw)) 405 (.int nj)) 406 (.int pm)
  let l : startL := { (default : startL) with nw := nw, nj := nj, pm := pm, j_i := 0, j_end := nj }
  obtain ⟨N, x, y, hx, hy, hn⟩ := sim_next (s := startSt nw nj pm) (s' := .start .p3 l) rfl
    (loop_sim (nw := nw) (nj := nj) (pm := pm)
      (body := fun v σ => ev (calls CoreOpt.prog n) CoreOpt.sp6_b0 (GS.upd σ 407 v)) (calls CoreOpt.prog n) O
      (fun h j _ ho => body_ev _ h j ho) nj.toNat 0 b σ2 [] l (by omega)
      ⟨by simp [σ2, GS.upd], by simp [σ2, GS.upd], by simp [σ2, GS.upd],
        by simp [σ2, σ1, σ0, GS.upd, BUDGET, LOG, ORC], by simp [σ2, σ1, σ0, GS.upd, LOG]⟩ rfl rfl rfl rfl rfl)
  have hj : (iota nj).map V.int = jobs 0 nj.toNat := by simp [iota, jobs, List.range_eq_range']
  have he : ev (calls CoreOpt.prog n) CoreOpt.sp6.2 σ1 = caught 6 (seqV (loop (fun v σ =>
      ev (calls CoreOpt.prog n) CoreOpt.sp6_b0 (GS.upd σ 407 v)) (jobs 0 nj.toNat) σ2)
        fun _ σ => ev (calls CoreOpt.prog n) spawnE σ) := by
    rw [← hj]; rfl
  refine ⟨N, x, y, ?_, by simpa [cat] using hy, hn⟩
  rw [← obsR_caught hx, ← he]
  simp only [oobs, show CoreOpt.prog 6 = some CoreOpt.sp6 from rfl, CoreOpt.sp6, argv, bindAll, List.length,
    List.zip, List.zipWith, List.foldl, ite_true, σ1]
  generalize ev _ _ _ = r
  rcases r with f | ⟨o, σ'⟩
  · cases f <;> rfl
  · cases o <;> rfl

end OptStart
