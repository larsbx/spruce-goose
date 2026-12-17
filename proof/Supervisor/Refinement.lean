import Supervisor.Progress
import Supervisor.Quint

/-!
# The proved model is the Quint spec

`Supervisor/Quint.lean` is generated from `spec/supervisor.qnt` by
`tools/qnt2lean.py` (Quint's own parser and type checker produce the IR; the
translator maps it to Lean). Here `abs` maps a state of the hand-written model
to a state of the translation, and the two transition systems are shown to
correspond step for step, in both directions, on reachable states:

* `init_iff`: the Quint initial state is `abs (init W J)`, and only it;
* `step_forward`: each model step is a Quint step between the abstractions;
* `step_backward`: each Quint step from `abs s` is the abstraction of a model step;
* `reach_iff`: Quint-reachable states are exactly the abstractions of
  model-reachable states (for `0 < W` and `0 < J`).

The positivity hypotheses are Quint's: its `step` draws a worker and a job with
`oneOf` before choosing the action, so with no workers (or no jobs) nothing,
not even `Submit`, is enabled. The model has no such coupling; the two agree
exactly when both sets are nonempty.
-/

namespace Supervisor

open Quint.supervisor (QState)

def consts (W J : Nat) : Quint.supervisor.Consts :=
  ⟨(List.range W).map Int.ofNat, (List.range J).map Int.ofNat⟩

def slotQ : Slot → Quint.supervisor.Slot
  | .idle => .Idle
  | .busy j => .Busy j
  | .down => .Down

/-- A set of naturals as a set of integers. -/
def lift (f : Nat → Bool) : Int → Prop := fun i => 0 ≤ i ∧ f i.toNat = true

def abs (s : State) : QState where
  ready := lift s.ready
  done := lift s.done
  submitted := lift s.submitted
  crashes := s.crashes
  restarts := s.restarts
  slot := fun i => if 0 ≤ i then slotQ (s.slot i.toNat) else .Idle

-- ---- membership and the lifted sets ----------------------------------------------

theorem mem_range_int {x : Int} {n : Nat} : x ∈ (List.range n).map Int.ofNat ↔ 0 ≤ x ∧ x.toNat < n := by
  simp only [List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by simpa using hk⟩
  · rintro ⟨h0, h⟩; exact ⟨x.toNat, h, by omega⟩

theorem mem_range_nat {k n : Nat} : (k : Int) ∈ (List.range n).map Int.ofNat ↔ k < n := by
  rw [mem_range_int]; simp

theorem lift_nat (f : Nat → Bool) (k : Nat) : lift f k ↔ f k = true := by simp [lift]

theorem lift_union (f : Nat → Bool) (j : Nat) :
    lift (upd f j true) = fun y => lift f y ∨ y = (j : Int) := by
  funext y
  apply propext
  simp only [lift, upd]
  by_cases hy : y = (j : Int)
  · subst hy; simp
  · have : y.toNat ≠ j ∨ y < 0 := by omega
    rcases this with h | h
    · simp [h, hy]
    · simp [hy]; omega

theorem lift_exclude (f : Nat → Bool) (j : Nat) :
    lift (upd f j false) = fun y => lift f y ∧ ¬y = (j : Int) := by
  funext y
  apply propext
  simp only [lift, upd]
  by_cases hy : y = (j : Int)
  · subst hy; simp
  · have : y.toNat ≠ j ∨ y < 0 := by omega
    rcases this with h | h
    · simp [h, hy]
    · simp [hy]; intro h1; omega

theorem slot_set (s : State) (w : Nat) (v : Slot) :
    (fun i : Int => if 0 ≤ i then slotQ (upd s.slot w v i.toNat) else Quint.supervisor.Slot.Idle)
      = fun y => if y = (w : Int) then slotQ v else (abs s).slot y := by
  funext y
  simp only [abs, upd]
  by_cases hy : y = (w : Int)
  · subst hy; simp
  · by_cases h0 : 0 ≤ y
    · have : y.toNat ≠ w := by omega
      simp [h0, this, hy]
    · simp [h0, hy]

theorem QState_ext {q r : QState} (h1 : q.ready = r.ready) (h2 : q.done = r.done)
    (h3 : q.submitted = r.submitted) (h4 : q.crashes = r.crashes) (h5 : q.restarts = r.restarts)
    (h6 : q.slot = r.slot) : q = r := by
  cases q; cases r; simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl

-- ---- each event, forward ----------------------------------------------------------

section
open Quint.supervisor (Submit Take Complete Crash Restart canSubmit canTake canComplete canCrash
  canRestart held isDown)

theorem submit_fwd {s t : State} {j : Nat} (h : apply (.submit j) s = some t) :
    Submit (consts s.W s.J) (abs s) (abs t) j := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain rfl := Option.some.inj h
    refine ⟨⟨mem_range_nat.mpr hg.1, by simp [abs, lift, hg.2]⟩, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · show lift (upd s.ready j true) = _; rw [lift_union]; rfl
    · show lift (upd s.submitted j true) = _; rw [lift_union]; rfl
  · cases h

theorem take_fwd {s t : State} {w j : Nat} (h : apply (.take w j) s = some t) :
    Take (consts s.W s.J) (abs s) (abs t) w j := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain rfl := Option.some.inj h
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · simp [canTake, consts, mem_range_nat.mpr hg.1, abs, lift, hg.2.1, hg.2.2, slotQ,
        Quint.supervisor.Idle]
    · show lift (upd s.ready j false) = _; rw [lift_exclude]; rfl
    · show (fun i : Int => if 0 ≤ i then slotQ (upd s.slot w (.busy j) i.toNat) else _) = _
      rw [slot_set]; rfl
  · cases h

theorem complete_fwd {s t : State} {w j : Nat} (h : apply (.complete w j) s = some t) :
    Complete (consts s.W s.J) (abs s) (abs t) w j := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain rfl := Option.some.inj h
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · simp [canComplete, consts, mem_range_nat.mpr hg.1, abs, hg.2, slotQ, Quint.supervisor.Busy]
    · show (fun i : Int => if 0 ≤ i then slotQ (upd s.slot w .idle i.toNat) else _) = _
      rw [slot_set]; rfl
    · show lift (upd s.done j true) = _; rw [lift_union]; rfl
  · cases h

theorem crash_fwd {s t : State} {w : Nat} (h : apply (.crash w) s = some t) :
    Crash (consts s.W s.J) (abs s) (abs t) w := by
  simp only [apply] at h
  split at h
  · rename_i j hbusy
    split at h
    · rename_i hw
      obtain rfl := Option.some.inj h
      have hh : held (consts s.W s.J) (abs s) ((abs s).slot w) = j := by
        simp [held, abs, hbusy, slotQ]
      refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · unfold canCrash; rw [hh]; simp [consts, mem_range_nat.mpr hw]
      · show lift (upd s.ready j true) = _; rw [hh, lift_union]; rfl
      · show (fun i : Int => if 0 ≤ i then slotQ (upd s.slot w .down i.toNat) else _) = _
        rw [slot_set]; rfl
      · show ((s.crashes + 1 : Nat) : Int) = (s.crashes : Int) + 1; omega
    · cases h
  · cases h

theorem restart_fwd {s t : State} {w : Nat} (h : apply (.restart w) s = some t) :
    Restart (consts s.W s.J) (abs s) (abs t) w := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain rfl := Option.some.inj h
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · simp [canRestart, consts, mem_range_nat.mpr hg.1, abs, hg.2, slotQ, isDown]
    · show (fun i : Int => if 0 ≤ i then slotQ (upd s.slot w .idle i.toNat) else _) = _
      rw [slot_set]; rfl
    · show ((s.restarts + 1 : Nat) : Int) = (s.restarts : Int) + 1; omega
  · cases h

end

-- ---- each Quint action fixes the next state ------------------------------------------

section
open Quint.supervisor (Submit Take Complete Crash Restart canSubmit canTake canComplete canCrash
  canRestart held isDown)
variable {c : Quint.supervisor.Consts} {a q q' : QState}

theorem submit_det {j : Int} (h : Submit c a q j) (h' : Submit c a q' j) : q = q' :=
  QState_ext (h.2.1.trans h'.2.1.symm) (h.2.2.2.2.1.trans h'.2.2.2.2.1.symm)
    (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm)
    (h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.symm) (h.2.2.2.1.trans h'.2.2.2.1.symm)

theorem take_det {w j : Int} (h : Take c a q w j) (h' : Take c a q' w j) : q = q' :=
  QState_ext (h.2.1.trans h'.2.1.symm) (h.2.2.2.1.trans h'.2.2.2.1.symm)
    (h.2.2.2.2.1.trans h'.2.2.2.2.1.symm) (h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm)
    (h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.symm) (h.2.2.1.trans h'.2.2.1.symm)

theorem complete_det {w j : Int} (h : Complete c a q w j) (h' : Complete c a q' w j) : q = q' :=
  QState_ext (h.2.2.2.1.trans h'.2.2.2.1.symm) (h.2.2.1.trans h'.2.2.1.symm)
    (h.2.2.2.2.1.trans h'.2.2.2.2.1.symm) (h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm)
    (h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.symm) (h.2.1.trans h'.2.1.symm)

theorem crash_det {w : Int} (h : Crash c a q w) (h' : Crash c a q' w) : q = q' :=
  QState_ext (h.2.1.trans h'.2.1.symm) (h.2.2.2.2.1.trans h'.2.2.2.2.1.symm)
    (h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm) (h.2.2.2.1.trans h'.2.2.2.1.symm)
    (h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.symm) (h.2.2.1.trans h'.2.2.1.symm)

theorem restart_det {w : Int} (h : Restart c a q w) (h' : Restart c a q' w) : q = q' :=
  QState_ext (h.2.2.2.1.trans h'.2.2.2.1.symm) (h.2.2.2.2.1.trans h'.2.2.2.2.1.symm)
    (h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm) (h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.symm)
    (h.2.2.1.trans h'.2.2.1.symm) (h.2.1.trans h'.2.1.symm)

end

-- ---- the two transition systems --------------------------------------------------

theorem slotQ_idle {x : Slot} : slotQ x = .Idle ↔ x = .idle := by cases x <;> simp [slotQ]
theorem slotQ_busy {x : Slot} {j : Nat} : slotQ x = .Busy (j : Int) ↔ x = .busy j := by
  cases x <;> simp [slotQ] <;> omega

theorem abs_slot (s : State) (n : Nat) : (abs s).slot n = slotQ (s.slot n) := by simp [abs]

open Quint.supervisor in
/-- The Quint initial state is the abstraction of the model's, and only it. -/
theorem init_iff (W J : Nat) (q r : QState) :
    Quint.supervisor.init (consts W J) q r ↔ r = abs (Supervisor.init W J) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine QState_ext ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h1]; funext i; simp [abs, lift, Supervisor.init]
    · rw [h3]; funext i; simp [abs, lift, Supervisor.init]
    · rw [h4]; funext i; simp [abs, lift, Supervisor.init]
    · rw [h5]; rfl
    · rw [h6]; rfl
    · rw [h2]; funext i; simp [abs, Supervisor.init, slotQ, Idle]
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
    · funext i; simp [abs, lift, Supervisor.init]
    · funext i; simp [abs, Supervisor.init, slotQ, Idle]
    · funext i; simp [abs, lift, Supervisor.init]
    · funext i; simp [abs, lift, Supervisor.init]

/-- **Forward simulation.** Every model step is a Quint step between the abstractions. -/
theorem step_forward {W J : Nat} {s t : State} {e : Ev} (hr : Reachable W J s) (hW : 0 < W)
    (hJ : 0 < J) (h : apply e s = some t) : Quint.supervisor.step (consts W J) (abs s) (abs t) := by
  obtain ⟨hsW, hsJ⟩ := reachable_dims hr
  have hI := reachable_Inv hr
  have w0 : ((0 : Nat) : Int) ∈ (consts W J).WORKERS := mem_range_nat.mpr hW
  have j0 : ((0 : Nat) : Int) ∈ (consts W J).JOBS := mem_range_nat.mpr hJ
  cases e with
  | submit j =>
    have hq := submit_fwd h; rw [hsW, hsJ] at hq
    exact ⟨_, w0, _, hq.1.1, .inl hq⟩
  | take w j =>
    have hq := take_fwd h; rw [hsW, hsJ] at hq
    have hg : w < s.W ∧ s.slot w = .idle ∧ s.ready j = true := by
      simp only [apply] at h; split at h
      · assumption
      · cases h
    have hj := ready_in hI hg.2.2
    exact ⟨_, mem_range_nat.mpr (hsW ▸ hg.1), _, mem_range_nat.mpr (hsJ ▸ hj), .inr (.inl hq)⟩
  | complete w j =>
    have hq := complete_fwd h; rw [hsW, hsJ] at hq
    have hg : w < s.W ∧ s.slot w = .busy j := by
      simp only [apply] at h; split at h
      · assumption
      · cases h
    have hj := hI.2.2.2 w j hg.1 hg.2
    exact ⟨_, mem_range_nat.mpr (hsW ▸ hg.1), _, mem_range_nat.mpr (hsJ ▸ hj),
      .inr (.inr (.inl hq))⟩
  | crash w =>
    have hq := crash_fwd h; rw [hsW, hsJ] at hq
    have hw : w < s.W := by
      simp only [apply] at h; split at h
      · split at h
        · assumption
        · cases h
      · cases h
    exact ⟨_, mem_range_nat.mpr (hsW ▸ hw), _, j0, .inr (.inr (.inr (.inl hq)))⟩
  | restart w =>
    have hq := restart_fwd h; rw [hsW, hsJ] at hq
    have hw : w < s.W := by
      simp only [apply] at h; split at h
      · rename_i hg; exact hg.1
      · cases h
    exact ⟨_, mem_range_nat.mpr (hsW ▸ hw), _, j0, .inr (.inr (.inr (.inr hq)))⟩

theorem nat_of_mem {x : Int} {n : Nat} (h : x ∈ (List.range n).map Int.ofNat) :
    ∃ k, k < n ∧ x = (k : Int) := by
  obtain ⟨h0, hk⟩ := mem_range_int.mp h; exact ⟨x.toNat, hk, by omega⟩

/-- **Backward simulation.** Every Quint step from an abstracted reachable state is
the abstraction of a model step. -/
theorem step_backward {W J : Nat} {s : State} {q : QState} (hr : Reachable W J s)
    (h : Quint.supervisor.step (consts W J) (abs s) q) : ∃ e t, apply e s = some t ∧ q = abs t := by
  obtain ⟨hsW, hsJ⟩ := reachable_dims hr
  obtain ⟨w, hw, j, hj, hq⟩ := h
  obtain ⟨n, hn, rfl⟩ := nat_of_mem hw
  obtain ⟨m, hm, rfl⟩ := nat_of_mem hj
  rw [← hsW, ← hsJ] at hq
  rcases hq with hq | hq | hq | hq | hq
  · have hg := hq.1
    simp only [Quint.supervisor.canSubmit, abs, lift_nat] at hg
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
      (show (apply (.submit m) s).isSome = true by simp [apply, hsJ, hm, hg.2])
    exact ⟨_, t, ht, submit_det hq (submit_fwd ht)⟩
  · have hg := hq.1
    simp [Quint.supervisor.canTake, consts, mem_range_nat, hsW, hn, slotQ_idle,
      Quint.supervisor.Idle, abs, lift_nat] at hg
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
      (show (apply (.take n m) s).isSome = true by simp [apply, hsW, hn, hg.1, hg.2])
    exact ⟨_, t, ht, take_det hq (take_fwd ht)⟩
  · have hg := hq.1
    simp [Quint.supervisor.canComplete, consts, mem_range_nat, hsW, hn, abs_slot, slotQ_busy,
      Quint.supervisor.Busy] at hg
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
      (show (apply (.complete n m) s).isSome = true by simp [apply, hsW, hn, hg])
    exact ⟨_, t, ht, complete_det hq (complete_fwd ht)⟩
  · have hg := hq.1
    simp only [Quint.supervisor.canCrash, consts, mem_range_nat, hsW, hn, ite_true, abs_slot] at hg
    cases hsl : s.slot n with
    | busy k =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
        (show (apply (.crash n) s).isSome = true by simp [apply, hsl, hsW, hn])
      exact ⟨_, t, ht, crash_det hq (crash_fwd ht)⟩
    | idle => simp [hsl, slotQ, Quint.supervisor.held] at hg
    | down => simp [hsl, slotQ, Quint.supervisor.held] at hg
  · have hg := hq.1
    simp only [Quint.supervisor.canRestart, consts, mem_range_nat, hsW, hn, ite_true, abs_slot] at hg
    cases hsl : s.slot n with
    | down =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
        (show (apply (.restart n) s).isSome = true by simp [apply, hsl, hsW, hn])
      exact ⟨_, t, ht, restart_det hq (restart_fwd ht)⟩
    | idle => simp [hsl, slotQ, Quint.supervisor.isDown] at hg
    | busy k => simp [hsl, slotQ, Quint.supervisor.isDown] at hg

/-- Reachability in the translated Quint spec: an initial state, then `step`s. -/
inductive QReach (c : Quint.supervisor.Consts) : QState → Prop where
  | init {q r : QState} : Quint.supervisor.init c q r → QReach c r
  | step {q r : QState} : QReach c q → Quint.supervisor.step c q r → QReach c r

/-- **The same transition system.** With at least one worker and one job, the
states the Quint spec reaches are exactly the abstractions of the states the
proved model reaches. -/
theorem reach_iff {W J : Nat} (hW : 0 < W) (hJ : 0 < J) (q : QState) :
    QReach (consts W J) q ↔ ∃ s, Reachable W J s ∧ q = abs s := by
  constructor
  · intro h
    induction h with
    | init hi => exact ⟨_, .init, (init_iff W J _ _).mp hi⟩
    | step _ hs ih =>
      obtain ⟨s, hr, rfl⟩ := ih
      obtain ⟨e, t, ht, rfl⟩ := step_backward hr hs
      exact ⟨t, .step e hr ht, rfl⟩
  · rintro ⟨s, hr, rfl⟩
    induction hr with
    | init => exact .init ((init_iff W J (abs (Supervisor.init W J)) _).mpr rfl)
    | step e hr' ht ih => exact .step ih (step_forward hr' hW hJ ht)

-- ---- Quint's own invariant, for every size -----------------------------------------

theorem length_filter_range (n : Nat) (P : Int → Prop) [DecidablePred P] :
    (((List.range n).map Int.ofNat).filter (fun w => decide (P w))).length
      = count n (fun k => decide (P (k : Int))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
    by_cases h : P (n : Int) <;> simp [count, h]

theorem length_filter_workers (n m : Nat) (P : Int → Prop) [DecidablePred P] :
    ((consts n m).WORKERS.filter (fun w => decide (P w))).length
      = count n (fun k => decide (P (k : Int))) := length_filter_range n P

theorem holds_abs (s : State) (k j : Nat) :
    Quint.supervisor.holds (consts s.W s.J) (abs s) ((abs s).slot k) j ↔ s.slot k = .busy j := by
  rw [abs_slot]
  cases s.slot k <;> simp [Quint.supervisor.holds, slotQ] <;> omega

theorem isDown_abs (s : State) (k : Nat) :
    Quint.supervisor.isDown (consts s.W s.J) (abs s) ((abs s).slot k) ↔ s.slot k = .down := by
  rw [abs_slot]
  cases s.slot k <;> simp [Quint.supervisor.isDown, slotQ]

theorem b2n_lift (f : Nat → Bool) (j : Nat) [Decidable (lift f j)] :
    (if lift f j then (1 : Int) else 0) = (b2n (f j) : Int) := by
  cases h : f j <;> simp [lift, h, b2n]

open Classical in
/-- `inv` exactly as `spec/supervisor.qnt` states it holds on the abstraction of
every reachable model state. -/
theorem quint_inv_abs {W J : Nat} {s : State} (hr : Reachable W J s) :
    Quint.supervisor.inv (consts W J) (abs s) := by
  obtain ⟨hsW, hsJ⟩ := reachable_dims hr
  obtain ⟨hp, ha⟩ := reachable_inv hr
  subst hsW hsJ
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := nat_of_mem hx
    have hpj := hp j hj
    have hl := length_filter_workers s.W s.J
      (fun w => Quint.supervisor.holds (consts s.W s.J) (abs s) ((abs s).slot w) (j : Int))
    simp only [Quint.supervisor.holders]
    rw [hl]
    have hc : count s.W (fun k => decide (Quint.supervisor.holds (consts s.W s.J) (abs s)
        ((abs s).slot (k : Int)) (j : Int))) = holders s j := by
      unfold holders
      exact count_congr fun k _ => by simp only [holds_abs]
    rw [hc]
    show (if lift s.ready j then (1 : Int) else 0) + _ + (if lift s.done j then (1 : Int) else 0)
      = (if lift s.submitted j then (1 : Int) else 0)
    rw [b2n_lift, b2n_lift, b2n_lift]
    omega
  · show ((s.crashes : Int) - s.restarts) = _
    have hl := length_filter_workers s.W s.J
      (fun w => Quint.supervisor.isDown (consts s.W s.J) (abs s) ((abs s).slot w))
    simp only [Quint.supervisor.downCount]
    rw [hl]
    have hc : count s.W (fun k => decide (Quint.supervisor.isDown (consts s.W s.J) (abs s)
        ((abs s).slot (k : Int)))) = downCount s := by
      unfold downCount
      exact count_congr fun k _ => by simp only [isDown_abs]
    rw [hc]
    have : s.crashes = s.restarts + downCount s := ha
    omega

/-- **Quint's invariant for every size.** Every state the Quint spec reaches, with
any positive numbers of workers and jobs, satisfies its `inv`. Apalache checks
this to depth 8 on fixed instances; this covers all depths and sizes. -/
theorem quint_inv {W J : Nat} (hW : 0 < W) (hJ : 0 < J) {q : QState}
    (h : QReach (consts W J) q) : Quint.supervisor.inv (consts W J) q := by
  obtain ⟨s, hr, rfl⟩ := (reach_iff hW hJ q).mp h
  exact quint_inv_abs hr

end Supervisor
