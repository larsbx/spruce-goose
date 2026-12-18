import Supervisor.CoreOpt
import Supervisor.Shell

/-!
# The optimized core refines the translated core

`CoreOpt.lean` is the core as code generation receives it: `goose -O2 --ast-json`
after inlining, constant propagation, folding and bounds-check elimination,
printed node for node. `GooseSem.lean` gives it meaning. This file proves that
meaning equals `Core.lean`'s, the definitions every earlier theorem is about:

* each specialization returns what its `Core` function returns, leaves the state
  as it does, and aborts exactly when it fails;
* it never reaches `ub`: every bounds or cast check that BCE removed was one that
  could not fire;
* it changes nothing but its caller's `Shell` and its own locals (a frame).

The specializations are proved in the context the program calls them in: the
supervisor's `Shell` held in a root variable `R`, and `&sh.s` passed down as the
reference `R.0`.
-/

namespace OptRefines
open GS Supervisor.CoreRefines

/-! ## Encodings: how `Core`'s typed values are `GS` values -/

def encSlot : Core.Slot → V
  | .Idle => .tag 0 []
  | .Busy b => .tag 1 [.int b.job]
  | .Down => .tag 2 []

def encJob : Core.JobSt → V
  | .Unsubmitted => .tag 0 []
  | .Ready => .tag 1 []
  | .Running => .tag 2 []
  | .Done => .tag 3 []

def encSup (s : Core.Sup) : V :=
  .tag 0 [.arr (s.slot.map encSlot), .arr (s.job.map encJob), .int s.crashes, .int s.restarts]

def encShell (sh : Core.Shell) : V :=
  .tag 0 [encSup sh.s, .arr (sh.attempts.map .int), .int sh.pending]

def encRec (r : Core.Rec) : V := .tag 0 [.int r.kind, .int r.w, .int r.job]

def encEv : Core.Ev → V
  | .Submit x => .tag 0 [.int x.job]
  | .Take x => .tag 1 [.int x.w, .int x.job]
  | .Complete x => .tag 2 [.int x.w, .int x.job]
  | .Crash x => .tag 3 [.int x.w]
  | .Restart x => .tag 4 [.int x.w]

/-- The root holding the supervisor's `Shell`: its variable `sh` in the optimized program (no core variable). -/
abbrev R : Nat := 204

/-- A specialization's result: its value, from falling off the end or returning. -/
def outVal (sp : Nat) : Out → Option V
  | .v x => some x
  | .ret t x => if t = sp then some x else none
  | _ => none

/-- `r`, the meaning of specialization `sp`'s body from `σ0`, agrees with `core`: both
abort, or both return `a` and leave the `Shell` at `R` as `sh'`, and `r` writes no
variable outside `lo..hi` but `R`. -/
def Ag {α : Type} (sp lo hi : Nat) (encA : α → V) (σ0 : Store) (r : Res)
    (core : Option (α × Core.Shell)) : Prop :=
  match core, r with
  | none, .error .abort => True
  | some (a, sh'), .ok (o, σ') => outVal sp o = some (encA a) ∧ σ' R = encShell sh' ∧
      ∀ j, j ≠ R → (j < lo ∨ hi < j) → σ' j = σ0 j
  | _, _ => False

/-- `Core`'s `StateT Sup` result, in the `Shell` it is run on. -/
def onShell {α : Type} (sh : Core.Shell) (x : Option (α × Core.Sup)) : Option (α × Core.Shell) :=
  x.map fun (a, s) => (a, { sh with s := s })

/-! ## Evaluation -/

/-- Unfold the semantics and `Core`'s `StateT` on both sides. -/
syntax "gs" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| gs) => `(tactic| gs [])
  | `(tactic| gs [$xs,*]) => `(tactic| simp [ev, ret, seqV, seqS, seqL, seqP, arm, need, ret1, inRange,
      bindAll, deref, getAt, setAt, asInt, asBool, asArr, asTag, fits, bop, veq, Pat.hit, upd, Ag, outVal,
      onShell, StateT.bind, StateT.get, StateT.set, StateT.pure, StateT.lift, StateT.map, StateT.run,
      bind, pure, get, set, getThe, MonadStateOf.get, MonadStateOf.set, Functor.map, held_eq, ite_app,
      liftM, monadLift, MonadLift.monadLift, Option.bind, GooseRt.idx, GooseRt.setAt, GooseRt.ckI,
      encShell, encSup, encSlot, encJob, encEv, encRec, R, List.map_set, $xs,*])

theorem ite_ne {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) : (if p then a else b) = b := by
  simp [h]

/-- Close what `gs` leaves: a frame (`σ' j = σ j` under `upd`s of other variables) or arithmetic. -/
macro "fin" : tactic => `(tactic| first
  | omega
  | (intro j hj hr; repeat rw [ite_ne (by omega)]
     try first | rfl | (apply_assumption <;> assumption)
     done)
  | (refine ⟨rfl, ?_⟩; intro j hj hr; repeat rw [ite_ne (by omega)]
     try first | rfl | (apply_assumption <;> assumption)
     done))

/-- The store a specialization's body starts from, the `Shell` reference passed as `R.0`. -/
structure Ctx (σ : Store) (sh : Core.Shell) : Prop where
  root : σ R = encShell sh

/-! ## `apply`, one specialization per event variant -/

theorem apply_crash (c : Calls) (sh : Core.Shell) (w : Int) (σ : Store)
    (h1 : σ 76 = .tag 3 [.int w]) (h2 : σ 77 = .ref R [0]) (hR : σ R = encShell sh) :
    Ag 25 76 82 V.bool σ (ev c CoreOpt.sp25.2 σ) (onShell sh ((Core.apply_Crash ⟨w⟩).run sh.s)) := by
  obtain ⟨s, att, pen⟩ := sh
  by_cases h0 : 0 ≤ w
  · by_cases hl : w < s.slot.length
    · have hl' : w.toNat < s.slot.length := by omega
      generalize hx : s.slot[w.toNat] = x
      cases x with
      | Busy k =>
        by_cases h3 : 0 ≤ k.job <;> by_cases h4 : k.job < s.job.length <;>
          by_cases h5 : s.crashes + 1 < 2147483648 <;> by_cases h6 : -2147483648 ≤ s.crashes + 1 <;>
          gs [CoreOpt.sp25, Core.apply_Crash, Core.has_w, Core.held, h1, h2, hR, h0, hl, hl', hx,
            h3, h4, h5, h6] <;> fin
      | _ => gs [CoreOpt.sp25, Core.apply_Crash, Core.has_w, Core.held, h1, h2, hR, h0, hl, hl', hx] <;> fin
    · gs [CoreOpt.sp25, Core.apply_Crash, Core.has_w, Core.held, h1, h2, hR, h0, hl] <;> fin
  · gs [CoreOpt.sp25, Core.apply_Crash, Core.has_w, Core.held, h1, h2, hR, h0] <;> fin

theorem apply_submit (c : Calls) (sh : Core.Shell) (j : Int) (σ : Store)
    (h1 : σ 57 = .tag 0 [.int j]) (h2 : σ 58 = .ref R [0]) (hR : σ R = encShell sh) :
    Ag 18 57 60 V.bool σ (ev c CoreOpt.sp18.2 σ) (onShell sh ((Core.apply_Submit ⟨j⟩).run sh.s)) := by
  obtain ⟨s, att, pen⟩ := sh
  by_cases h0 : 0 ≤ j
  · by_cases hl : j < s.job.length
    · have hl' : j.toNat < s.job.length := by omega
      generalize hy : s.job[j.toNat] = y
      cases y <;> gs [CoreOpt.sp18, Core.apply_Submit, Core.has_j, h1, h2, hR, h0, hl, hl', hy] <;> fin
    · gs [CoreOpt.sp18, Core.apply_Submit, Core.has_j, h1, h2, hR, h0, hl] <;> fin
  · gs [CoreOpt.sp18, Core.apply_Submit, Core.has_j, h1, h2, hR, h0] <;> fin

theorem apply_take (c : Calls) (sh : Core.Shell) (w j : Int) (σ : Store)
    (h1 : σ 61 = .tag 1 [.int w, .int j]) (h2 : σ 62 = .ref R [0]) (hR : σ R = encShell sh) :
    Ag 20 61 67 V.bool σ (ev c CoreOpt.sp20.2 σ) (onShell sh ((Core.apply_Take ⟨w, j⟩).run sh.s)) := by
  obtain ⟨s, att, pen⟩ := sh
  by_cases h0 : 0 ≤ w
  · by_cases hl : w < s.slot.length
    · have hl' : w.toNat < s.slot.length := by omega
      generalize hx : s.slot[w.toNat] = x
      cases x with
      | Idle =>
        by_cases h3 : 0 ≤ j
        · by_cases h4 : j < s.job.length
          · have h4' : j.toNat < s.job.length := by omega
            generalize hy : s.job[j.toNat] = y
            cases y <;> gs [CoreOpt.sp20, Core.apply_Take, Core.has_w, Core.has_j, Core.is_idle, h1, h2, hR,
              h0, hl, hl', hx, h3, h4, h4', hy] <;> fin
          · gs [CoreOpt.sp20, Core.apply_Take, Core.has_w, Core.has_j, Core.is_idle, h1, h2, hR, h0, hl, hl',
              hx, h3, h4] <;> fin
        · gs [CoreOpt.sp20, Core.apply_Take, Core.has_w, Core.has_j, Core.is_idle, h1, h2, hR, h0, hl, hl',
            hx, h3] <;> fin
      | _ => gs [CoreOpt.sp20, Core.apply_Take, Core.has_w, Core.has_j, Core.is_idle, h1, h2, hR, h0, hl, hl',
          hx] <;> fin
    · gs [CoreOpt.sp20, Core.apply_Take, Core.has_w, h1, h2, hR, h0, hl] <;> fin
  · gs [CoreOpt.sp20, Core.apply_Take, Core.has_w, h1, h2, hR, h0] <;> fin

theorem apply_complete (c : Calls) (sh : Core.Shell) (w j : Int) (σ : Store)
    (h1 : σ 68 = .tag 2 [.int w, .int j]) (h2 : σ 69 = .ref R [0]) (hR : σ R = encShell sh) :
    Ag 23 68 75 V.bool σ (ev c CoreOpt.sp23.2 σ) (onShell sh ((Core.apply_Complete ⟨w, j⟩).run sh.s)) := by
  obtain ⟨s, att, pen⟩ := sh
  by_cases h0 : 0 ≤ w
  · by_cases hl : w < s.slot.length
    · have hl' : w.toNat < s.slot.length := by omega
      by_cases h3 : 0 ≤ j
      · by_cases h4 : j < s.job.length
        · have h4' : j.toNat < s.job.length := by omega
          generalize hx : s.slot[w.toNat] = x
          cases x with
          | Busy k =>
            by_cases h5 : k.job = j <;> gs [CoreOpt.sp23, Core.apply_Complete, Core.has_w, Core.has_j,
              Core.held, h1, h2, hR, h0, hl, hl', h3, h4, h4', hx, h5] <;> fin
          | _ =>
            have hm : ¬ (-1 : Int) = j := by omega
            gs [CoreOpt.sp23, Core.apply_Complete, Core.has_w, Core.has_j, Core.held, h1, h2, hR, h0, hl,
              hl', h3, h4, h4', hx, hm] <;> fin
        · gs [CoreOpt.sp23, Core.apply_Complete, Core.has_w, Core.has_j, h1, h2, hR, h0, hl, hl', h3, h4] <;> fin
      · gs [CoreOpt.sp23, Core.apply_Complete, Core.has_w, Core.has_j, h1, h2, hR, h0, hl, hl', h3] <;> fin
    · gs [CoreOpt.sp23, Core.apply_Complete, Core.has_w, h1, h2, hR, h0, hl] <;> fin
  · gs [CoreOpt.sp23, Core.apply_Complete, Core.has_w, h1, h2, hR, h0] <;> fin

theorem apply_restart (c : Calls) (sh : Core.Shell) (w : Int) (σ : Store)
    (h1 : σ 83 = .tag 4 [.int w]) (h2 : σ 84 = .ref R [0]) (hR : σ R = encShell sh) :
    Ag 26 83 87 V.bool σ (ev c CoreOpt.sp26.2 σ) (onShell sh ((Core.apply_Restart ⟨w⟩).run sh.s)) := by
  obtain ⟨s, att, pen⟩ := sh
  by_cases h0 : 0 ≤ w
  · by_cases hl : w < s.slot.length
    · have hl' : w.toNat < s.slot.length := by omega
      generalize hx : s.slot[w.toNat] = x
      cases x with
      | Down =>
        by_cases h5 : s.restarts + 1 < 2147483648 <;> by_cases h6 : -2147483648 ≤ s.restarts + 1 <;>
          gs [CoreOpt.sp26, Core.apply_Restart, Core.has_w, Core.is_down, h1, h2, hR, h0, hl, hl', hx,
            h5, h6] <;> fin
      | _ => gs [CoreOpt.sp26, Core.apply_Restart, Core.has_w, Core.is_down, h1, h2, hR, h0, hl, hl', hx] <;> fin
    · gs [CoreOpt.sp26, Core.apply_Restart, Core.has_w, h1, h2, hR, h0, hl] <;> fin
  · gs [CoreOpt.sp26, Core.apply_Restart, Core.has_w, h1, h2, hR, h0] <;> fin

/-! ## `decode` -/

theorem decode_ok (c : Calls) (sh : Core.Shell) (r : Core.Rec) (σ : Store)
    (h1 : σ 56 = encRec r) (hR : σ R = encShell sh) :
    Ag 17 56 56 (fun (p : Core.Ev × Bool) => .tup [encEv p.1, .bool p.2]) σ (ev c CoreOpt.sp17.2 σ)
      ((Core.decode r).map (·, sh)) := by
  obtain ⟨k, w, j⟩ := r
  by_cases k0 : k = 0
  · subst k0; gs [CoreOpt.sp17, Core.decode, Core.SUBMIT, h1, hR] <;> fin
  by_cases k1 : k = 1
  · subst k1; gs [CoreOpt.sp17, Core.decode, Core.SUBMIT, Core.TAKE, h1, hR] <;> fin
  by_cases k2 : k = 2
  · subst k2; gs [CoreOpt.sp17, Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, h1, hR] <;> fin
  by_cases k3 : k = 3
  · subst k3; gs [CoreOpt.sp17, Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, h1, hR] <;> fin
  by_cases k4 : k = 4
  · subst k4
    gs [CoreOpt.sp17, Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART, h1, hR] <;> fin
  have e : ∀ n : Int, n ≤ 4 → 0 ≤ n → ¬ (n ≤ k ∧ k ≤ n) := by omega
  gs [CoreOpt.sp17, Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART, h1, hR,
    k0, k1, k2, k3, k4, e 0, e 1, e 2, e 3, e 4] <;> fin

/-! ## Loops -/

/-- A `for` whose body continues (preserving `I`) or stops at the first element where
`stop` holds (establishing `J` of it): the deep counterpart of `forIn_find`. -/
theorem loop_first {α : Type} (l : List α) (enc : α → V) (body : V → Store → Res)
    (I : Store → Prop) (J : α → Store → Prop) (stop : α → Bool) (out : α → Out)
    (hout : ∀ a, out a = .brk ∨ ∃ t x, out a = .ret t x)
    (h : ∀ a ∈ l, ∀ σ, I σ → ∃ σ', body (enc a) σ = .ok (if stop a then out a else .v .unit, σ') ∧
      (if stop a then J a σ' else I σ')) :
    ∀ σ, I σ → ∃ σ', loop body (l.map enc) σ =
      .ok ((l.find? stop).elim (.v .unit) (fun a => match out a with | .brk => .v .unit | o => o), σ') ∧
      (l.find? stop).elim (I σ') (fun a => J a σ') := by
  induction l with
  | nil => intro σ hI; exact ⟨σ, rfl, hI⟩
  | cons a as ih =>
    intro σ hI
    obtain ⟨σ1, hb, hJ⟩ := h a (by simp) σ hI
    cases hs : stop a
    · simp only [hs, Bool.false_eq_true, ite_false] at hb hJ
      obtain ⟨σ2, hl, hI2⟩ := ih (fun b hb σ hσ => h b (by simp [hb]) σ hσ) σ1 hJ
      exact ⟨σ2, by simp [loop, hb, hl, hs], by simpa [hs] using hI2⟩
    · simp only [hs, ite_true] at hb hJ
      refine ⟨σ1, ?_, by simpa [hs] using hJ⟩
      rcases hout a with ho | ⟨t, x, ho⟩ <;> simp [loop, hb, hs, ho, ret1]

/-! ## `next_take` -/

/-- `next_take`'s locals so far: its `&sh.s`, `w`, and nothing else changed. -/
def NT (sh : Core.Shell) (σ0 : Store) (w : Int) (σ : Store) : Prop :=
  σ 122 = .ref R [0] ∧ σ R = encShell sh ∧ σ 123 = .int w ∧ ∀ j, j ≠ R → (j < 122 ∨ 126 < j) → σ j = σ0 j

theorem nt_b1 (c : Calls) (sh : Core.Shell) (σ0 σ : Store) (x : Int) (h0 : 0 ≤ x)
    (hi : x < sh.s.slot.length) (hf : x < 2147483648) (hI : NT sh σ0 (-1) σ) :
    ∃ σ', ev c CoreOpt.sp31_b0 (upd σ 124 (.int x)) =
      .ok (if decide (sh.s.slot[x.toNat]? = some .Idle) then .brk else .v .unit, σ') ∧
      (if decide (sh.s.slot[x.toNat]? = some .Idle) then NT sh σ0 x σ' else NT sh σ0 (-1) σ') := by
  obtain ⟨h1, hR, h3, hfr⟩ := hI
  obtain ⟨s, att, pen⟩ := sh
  simp only at hi ⊢
  have hn : x.toNat < s.slot.length := by omega
  have hlo : -2147483648 ≤ x := by omega
  generalize hx : s.slot[x.toNat] = y
  have hg : s.slot[x.toNat]? = some y := by rw [List.getElem?_eq_getElem hn, hx]
  cases y <;> gs [CoreOpt.sp31_b0, NT, h1, hR, h3, hi, h0, hx, hg, hf, hlo] <;> fin

theorem nt_b2 (c : Calls) (sh : Core.Shell) (σ0 σ : Store) (w x : Int) (h0 : 0 ≤ x)
    (hj : x < sh.s.job.length) (hf : x < 2147483648) (hI : NT sh σ0 w σ) :
    ∃ σ', ev c CoreOpt.sp31_b1 (upd σ 126 (.int x)) =
      .ok (if decide (sh.s.job[x.toNat]? = some .Ready) then .ret 31 (.tup [.int w, .int x]) else .v .unit, σ') ∧
      NT sh σ0 w σ' := by
  obtain ⟨h1, hR, h3, hfr⟩ := hI
  obtain ⟨s, att, pen⟩ := sh
  simp only at hj ⊢
  have hn : x.toNat < s.job.length := by omega
  have hlo : -2147483648 ≤ x := by omega
  generalize hy : s.job[x.toNat] = y
  have hg : s.job[x.toNat]? = some y := by rw [List.getElem?_eq_getElem hn, hy]
  cases y <;> gs [CoreOpt.sp31_b1, NT, h1, hR, h3, hj, h0, hy, hg, hf, hlo] <;> fin

theorem find_iota (n : Nat) (q : Nat → Bool) :
    (iota n).find? (fun x => q x.toNat) = ((List.range n).find? q).map Int.ofNat := by
  simp only [iota, List.find?_map, Int.toNat_natCast]
  rfl

/-- The optimized `next_take` is `nextTake`, the lowest idle worker and lowest ready job. -/
theorem next_take_ok (c : Calls) (sh : Core.Shell) (σ : Store) (h1 : σ 122 = .ref R [0])
    (hR : σ R = encShell sh) (hL : sh.s.slot.length ≤ 16 ∧ sh.s.job.length ≤ 64) :
    Ag 31 122 126 (fun (p : Int × Int) => .tup [.int p.1, .int p.2]) σ (ev c CoreOpt.sp31.2 σ)
      (some (nextTake sh.s, sh)) := by
  have hI0 : NT sh σ (-1) (upd σ 123 (.int (-1))) := ⟨by gs [h1], by gs [hR], by gs, by intro j _ _; gs; omega⟩
  obtain ⟨σ1, hl1, hJ1⟩ := loop_first (iota sh.s.slot.length) V.int
    (fun v σ => ev c CoreOpt.sp31_b0 (upd σ 124 v)) (NT sh σ (-1)) (fun x => NT sh σ x)
    (fun x => decide (sh.s.slot[x.toNat]? = some .Idle)) (fun _ => .brk) (fun _ => .inl rfl)
    (fun x hx σ' h => by
      have := mem_iota.mp hx; exact nt_b1 c sh σ σ' x this.1 this.2 (by omega) h) _ hI0
  rw [find_iota _ (fun i => decide (sh.s.slot[i]? = some .Idle))] at hl1 hJ1
  obtain ⟨s, att, pen⟩ := sh
  simp only at hl1 hJ1 hL ⊢
  cases hw : (List.range s.slot.length).find? (fun i => decide (s.slot[i]? = some .Idle)) with
  | none =>
    simp only [hw, Option.map_none, Option.elim] at hl1 hJ1
    obtain ⟨h1', hR', h3', hfr⟩ := hJ1
    gs [CoreOpt.sp31, nextTake, hw, h1, hR, hl1, h3']
    exact ⟨hR', hfr⟩
  | some w =>
    simp only [hw, Option.map_some, Option.elim] at hl1 hJ1
    have hwl := List.mem_range.mp (List.mem_of_find?_eq_some hw)
    obtain ⟨σ2, hl2, hJ2⟩ := loop_first (iota s.job.length) V.int
      (fun v σ' => ev c CoreOpt.sp31_b1 (upd σ' 126 v)) (NT ⟨s, att, pen⟩ σ w) (fun _ => NT ⟨s, att, pen⟩ σ w)
      (fun x => decide (s.job[x.toNat]? = some .Ready)) (fun x => .ret 31 (.tup [.int w, .int x]))
      (fun _ => .inr ⟨_, _, rfl⟩)
      (fun x hx σ' h => by
        have := mem_iota.mp hx
        obtain ⟨σ'', e, hN⟩ := nt_b2 c ⟨s, att, pen⟩ σ σ' w x this.1 this.2 (by omega) h
        exact ⟨σ'', e, by split <;> exact hN⟩) σ1 hJ1
    rw [find_iota _ (fun j => decide (s.job[j]? = some .Ready))] at hl2 hJ2
    obtain ⟨h1', hR', h3', hfr⟩ := hJ1
    cases hj : (List.range s.job.length).find? (fun j => decide (s.job[j]? = some .Ready)) with
    | none =>
      simp only [hj, Option.map_none, Option.elim] at hl2 hJ2
      obtain ⟨-, hR'', -, hfr'⟩ := hJ2
      gs [CoreOpt.sp31, nextTake, hw, hj, h1, hR, hl1, h1', hR', h3', hl2]
      exact ⟨hR'', hfr'⟩
    | some j =>
      simp only [hj, Option.map_some, Option.elim] at hl2 hJ2
      obtain ⟨-, hR'', -, hfr'⟩ := hJ2
      gs [CoreOpt.sp31, nextTake, hw, hj, h1, hR, hl1, h1', hR', h3', hl2]
      exact ⟨hR'', hfr'⟩

/-- A `for` whose body always continues, carrying `P k` to `P (k+1)` at element `k`. -/
theorem loop_inv {α : Type} (l : List α) (enc : α → V) (body : V → Store → Res)
    (P : Nat → Store → Prop)
    (h : ∀ k (hk : k < l.length) σ, P k σ → ∃ σ', body (enc l[k]) σ = .ok (.v .unit, σ') ∧ P (k + 1) σ') :
    ∀ σ, P 0 σ → ∃ σ', loop body (l.map enc) σ = .ok (.v .unit, σ') ∧ P l.length σ' := by
  induction l generalizing P with
  | nil => intro σ hP; exact ⟨σ, rfl, hP⟩
  | cons a as ih =>
    intro σ hP
    obtain ⟨σ1, hb, hP1⟩ := h 0 (by simp) σ hP
    simp only [List.getElem_cons_zero] at hb
    obtain ⟨σ2, hl, hP2⟩ := ih (fun k => P (k + 1))
      (fun k hk σ hσ => by
        have := h (k + 1) (by simp; omega) σ hσ
        rwa [List.getElem_cons_succ] at this) σ1 (by simpa using hP1)
    exact ⟨σ2, by simpa [loop, hb] using hl, by simpa using hP2⟩

/-! ## `check` -/

theorem cnt_le (n : Nat) (p : Nat → Bool) : Supervisor.count n p ≤ n := by
  induction n with
  | zero => simp [Supervisor.count]
  | succ n ih => simp only [Supervisor.count]; split <;> omega

/-- Down slots among the first `k`. -/
def downK (s : Core.Sup) (k : Nat) : Nat :=
  Supervisor.count k (fun i => (s.slot[i]?.map (fun x => decide (x = .Down))).getD false)

/-- `check`'s first loop after `k` slots. -/
def CK0 (sh : Core.Shell) (σ0 : Store) (k : Nat) (σ : Store) : Prop :=
  σ 88 = .ref R [0] ∧ σ R = encShell sh ∧ (∃ d : Int, σ 89 = .int d ∧ d = downK sh.s k) ∧
    ∀ j, j ≠ R → (j < 88 ∨ 101 < j) → σ j = σ0 j

theorem ck_b0 (c : Calls) (sh : Core.Shell) (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) (σ0 σ : Store) (k : Nat)
    (hk : k < sh.s.slot.length) (hP : CK0 sh σ0 k σ) :
    ∃ σ', ev c CoreOpt.sp28_b0 (upd σ 90 (encSlot sh.s.slot[k])) = .ok (.v .unit, σ') ∧ CK0 sh σ0 (k + 1) σ' := by
  obtain ⟨h1, hR, ⟨d, h2, hd⟩, hfr⟩ := hP
  have hb := fun b => busy_running hW hI hk (b := b)
  have hwl := hW.2.2.2.2.1
  have hdk := cnt_le k (fun i => (sh.s.slot[i]?.map (fun x => decide (x = .Down))).getD false)
  obtain ⟨s, att, pen⟩ := sh
  simp only [downK] at hb hd hdk hk hwl ⊢
  have hlo : -9223372036854775808 ≤ d + 1 := by omega
  have hhi : d + 1 < 9223372036854775808 := by omega
  have hc : Supervisor.count (k + 1) (fun i => (s.slot[i]?.map (fun x => decide (x = .Down))).getD false) =
      Supervisor.count k (fun i => (s.slot[i]?.map (fun x => decide (x = .Down))).getD false) +
        (if s.slot[k] = .Down then 1 else 0) := by
    simp [Supervisor.count, List.getElem?_eq_getElem hk]
  generalize hx : s.slot[k] = y at hb hc
  cases y with
  | Idle => gs [CoreOpt.sp28_b0, CK0, downK, h1, hR, h2, hc] <;> (refine ⟨by omega, ?_⟩; fin)
  | Down => gs [CoreOpt.sp28_b0, CK0, downK, h1, hR, h2, hc, hlo, hhi] <;> (refine ⟨by omega, ?_⟩; fin)
  | Busy b =>
    obtain ⟨hj0, hjl, hjr⟩ := hb b rfl
    have hjl' : b.job < s.job.length := by omega
    have hjr' : s.job[b.job.toNat] = .Running := by simpa [hjl] using hjr
    gs [CoreOpt.sp28_b0, CK0, downK, h1, hR, h2, hc, hj0, hjl, hjl', hjr'] <;> (refine ⟨by omega, ?_⟩; fin)

/-- Slots among the first `k` holding job `x`. -/
def heldK (s : Core.Sup) (x : Int) (k : Nat) : Nat :=
  Supervisor.count k (fun i => (s.slot[i]?.map (fun y => decide (heldI y = x))).getD false)

/-- `check`'s inner loop at job `x` after `k` slots, the down count `dd` kept. -/
def CK2 (sh : Core.Shell) (σ0 : Store) (dd x : Int) (k : Nat) (σ : Store) : Prop :=
  σ 88 = .ref R [0] ∧ σ R = encShell sh ∧ σ 89 = .int dd ∧ σ 97 = .int x ∧
    (∃ h : Int, σ 98 = .int h ∧ h = heldK sh.s x k) ∧ ∀ j, j ≠ R → (j < 88 ∨ 101 < j) → σ j = σ0 j

theorem ck_b2 (c : Calls) (sh : Core.Shell) (hW : WF sh.s) (σ0 σ : Store) (dd x : Int) (k : Nat)
    (hk : k < sh.s.slot.length) (hP : CK2 sh σ0 dd x k σ) :
    ∃ σ', ev c CoreOpt.sp28_b2 (upd σ 99 (encSlot sh.s.slot[k])) = .ok (.v .unit, σ') ∧
      CK2 sh σ0 dd x (k + 1) σ' := by
  obtain ⟨h1, hR, h2, h3, ⟨h, h4, hh⟩, hfr⟩ := hP
  have hwl := hW.2.2.2.2.1
  have hhk := cnt_le k (fun i => (sh.s.slot[i]?.map (fun y => decide (heldI y = x))).getD false)
  obtain ⟨s, att, pen⟩ := sh
  simp only [heldK] at hh hhk hk hwl ⊢
  have hlo : -9223372036854775808 ≤ h + 1 := by omega
  have hhi : h + 1 < 9223372036854775808 := by omega
  have hc : Supervisor.count (k + 1) (fun i => (s.slot[i]?.map (fun y => decide (heldI y = x))).getD false) =
      Supervisor.count k (fun i => (s.slot[i]?.map (fun y => decide (heldI y = x))).getD false) +
        (if heldI s.slot[k] = x then 1 else 0) := by
    simp [Supervisor.count, List.getElem?_eq_getElem hk]
  generalize s.slot[k] = y at hc
  cases y with
  | Idle =>
    have e : heldI .Idle = -1 := rfl
    by_cases hx : (-1 : Int) = x <;>
      gs [CoreOpt.sp28_b2, CK2, heldK, e, h1, hR, h2, h3, h4, hc, hx, hlo, hhi] <;> (refine ⟨by omega, ?_⟩; fin)
  | Down =>
    have e : heldI .Down = -1 := rfl
    by_cases hx : (-1 : Int) = x <;>
      gs [CoreOpt.sp28_b2, CK2, heldK, e, h1, hR, h2, h3, h4, hc, hx, hlo, hhi] <;> (refine ⟨by omega, ?_⟩; fin)
  | Busy b =>
    have e : heldI (.Busy b) = b.job := rfl
    by_cases hx : b.job = x <;>
      gs [CoreOpt.sp28_b2, CK2, heldK, e, h1, hR, h2, h3, h4, hc, hx, hlo, hhi] <;> (refine ⟨by omega, ?_⟩; fin)

/-- `check`'s outer job loop: the down count `dd` in hand, nothing else changed. -/
def CK1 (sh : Core.Shell) (σ0 : Store) (dd : Int) (σ : Store) : Prop :=
  σ 88 = .ref R [0] ∧ σ R = encShell sh ∧ σ 89 = .int dd ∧ ∀ j, j ≠ R → (j < 88 ∨ 101 < j) → σ j = σ0 j

/-- One job of `check`'s second loop; its unchecked `job[x]` is in bounds. -/
theorem ck_b1 (c : Calls) (sh : Core.Shell) (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) (σ0 σ : Store)
    (dd x : Int) (h0 : 0 ≤ x) (hx : x < sh.s.job.length) (hP : CK1 sh σ0 dd σ) :
    ∃ σ', ev c CoreOpt.sp28_b1 (upd σ 97 (.int x)) = .ok (.v .unit, σ') ∧ CK1 sh σ0 dd σ' := by
  obtain ⟨h1, hR, h2, hfr⟩ := hP
  obtain ⟨σb, hl, hb1, hbR, hb2, hb3, ⟨h, hb4, hh⟩, hbfr⟩ :=
    loop_inv sh.s.slot encSlot (fun v σ => ev c CoreOpt.sp28_b2 (upd σ 99 v)) (CK2 sh σ0 dd x)
      (fun k hk σ h => ck_b2 c sh hW σ0 σ dd x k hk h) (upd (upd σ 97 (.int x)) 98 (.int 0))
      ⟨by gs [h1], by gs [hR], by gs [h2], by gs, ⟨0, by gs, by simp [heldK, Supervisor.count]⟩,
        by intro j hj hr; simp only [upd]; repeat rw [ite_ne (by omega)]
           exact hfr j hj hr⟩
  have hxl : x.toNat < sh.s.job.length := by omega
  have hho : heldK sh.s x sh.s.slot.length = if sh.s.job[x.toNat] = .Running then 1 else 0 := by
    have e := holders_eq sh.s hW x.toNat
    rw [Int.toNat_of_nonneg h0] at e
    rw [heldK, e, holders_running hI hxl]
  rw [hho] at hh
  obtain ⟨s, att, pen⟩ := sh
  simp only at hxl hx hh hl hbR ⊢
  generalize hy : s.job[x.toNat] = y at hh
  cases y <;> gs [CoreOpt.sp28_b1, CK1, h1, hR, hl, hy, hb1, hbR, hb2, hb3, hb4, hh, h0, hx, hxl] <;> fin

/-- The optimized `check` passes on every well-formed state satisfying the invariant, its
elided bounds check included, and changes nothing outside its locals. -/
theorem check_ok' (c : Calls) (sh : Core.Shell) (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) (σ : Store)
    (h1 : σ 88 = .ref R [0]) (hR : σ R = encShell sh) :
    ∃ σ', ev c CoreOpt.sp28.2 σ = .ok (.v .unit, σ') ∧ σ' R = encShell sh ∧
      ∀ j, j ≠ R → (j < 88 ∨ 101 < j) → σ' j = σ j := by
  obtain ⟨σb, hl1, hb1, hbR, ⟨d, hb2, hd⟩, hbfr⟩ :=
    loop_inv sh.s.slot encSlot (fun v σ => ev c CoreOpt.sp28_b0 (upd σ 90 v)) (CK0 sh σ)
      (fun k hk σ' h => ck_b0 c sh hW hI σ σ' k hk h) (upd σ 89 (.int 0))
      ⟨by gs [h1], by gs [hR], ⟨0, by gs, by simp [downK, Supervisor.count]⟩,
        by intro j hj hr; simp only [upd]; rw [ite_ne (by omega)]⟩
  obtain ⟨σc, hl2, hc1, hcR, hc2, hcfr⟩ :=
    loop_inv (iota sh.s.job.length) V.int (fun v σ => ev c CoreOpt.sp28_b1 (upd σ 97 v)) (fun _ => CK1 sh σ d)
      (fun k hk σ' h => by
        have := mem_iota.mp (List.getElem_mem hk)
        exact ck_b1 c sh hW hI σ σ' d _ this.1 this.2 h) σb ⟨hb1, hbR, hb2, hbfr⟩
  have hdc : d = sh.s.crashes - sh.s.restarts := by
    have e := down_eq sh.s
    have hc : sh.s.crashes.toNat = sh.s.restarts.toNat + Supervisor.downCount (abs sh.s) := hI.2.1
    have := hW.2.1; have := hW.2.2.1
    simp only [downK] at hd; rw [e] at hd; omega
  have hc0 := hW.2.1; have hr0 := hW.2.2.1; have hcm := hW.2.2.2.1
  obtain ⟨s, att, pen⟩ := sh
  simp only at hdc hc0 hr0 hcm hl2 hcR hbR ⊢
  have hlo : -9223372036854775808 ≤ s.crashes - s.restarts := by omega
  have hhi : s.crashes - s.restarts < 9223372036854775808 := by omega
  gs [CoreOpt.sp28, h1, hR, hl1, hb1, hbR, hl2, hc1, hcR, hc2, hdc, hlo, hhi]
  exact hcfr

end OptRefines
