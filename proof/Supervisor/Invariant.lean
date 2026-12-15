import Supervisor.Model

/-!
# Safety for every instance

`partition ∧ accounting` holds in every reachable state, for every number of
workers `W` and jobs `J`. The Quint checks establish it for the instances they
run (simulation; Apalache to a bound; TLC for liveness on fixed sizes); this
proof covers all of them at once.
-/

namespace Supervisor

-- ---- counting -------------------------------------------------------------------

theorem count_congr {n : Nat} {p q : Nat → Bool} (h : ∀ i, i < n → p i = q i) :
    count n p = count n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Changing `p` at one point `x < n` changes the count by the difference there. -/
theorem count_upd {n x : Nat} {p q : Nat → Bool} (hx : x < n) (h : ∀ i, i ≠ x → p i = q i) :
    count n q + b2n (p x) = count n p + b2n (q x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = x
    · subst hn
      have hc : count n p = count n q := count_congr (fun i hi => h i (by omega))
      simp only [count, b2n, hc]
      omega
    · have := ih (by omega)
      simp only [count, h n hn]
      omega

theorem count_pos {n x : Nat} {p : Nat → Bool} (hx : x < n) (h : p x = true) : 1 ≤ count n p := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [count]
    by_cases hn : n = x
    · subst hn; simp [h]
    · have := ih (by omega); omega

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]
theorem b2n_t : b2n true = 1 := rfl
theorem b2n_f : b2n false = 0 := rfl

theorem count_zero {n : Nat} {p : Nat → Bool} (h : ∀ i, i < n → p i = false) : count n p = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem upd_eq {α : Type} (f : Nat → α) (x : Nat) (v : α) : upd f x v x = v := by simp [upd]
theorem upd_ne {α : Type} (f : Nat → α) {x y : Nat} (v : α) (h : y ≠ x) : upd f x v y = f y := by
  simp [upd, h]

-- Slot comparisons, evaluated.
theorem d_idle_busy (k : Nat) : decide (Slot.idle = .busy k) = false := by simp
theorem d_down_busy (k : Nat) : decide (Slot.down = .busy k) = false := by simp
theorem d_busy_down (k : Nat) : decide (Slot.busy k = .down) = false := by simp
theorem d_idle_down : decide (Slot.idle = .down) = false := by simp
theorem d_down_down : decide (Slot.down = .down) = true := by simp
theorem d_busy_self (k : Nat) : decide (Slot.busy k = .busy k) = true := by simp
theorem d_busy_ne {j k : Nat} (h : k ≠ j) : decide (Slot.busy j = .busy k) = false :=
  decide_eq_false (fun e => h (Slot.busy.inj e).symm)

-- ---- the inductive strengthening ------------------------------------------------

/-- Nothing outside `JOBS` is ever ready, done or submitted. -/
def outside (s : State) : Prop :=
  ∀ j, s.J ≤ j → s.ready j = false ∧ s.done j = false ∧ s.submitted j = false

/-- A busy worker holds a job of `JOBS`. -/
def busyIn (s : State) : Prop := ∀ w j, w < s.W → s.slot w = .busy j → j < s.J

def Inv (s : State) : Prop := partition s ∧ accounting s ∧ outside s ∧ busyIn s

theorem Inv.inv {s : State} (h : Inv s) : inv s := ⟨h.1, h.2.1⟩

theorem init_Inv (W J : Nat) : Inv (init W J) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j _
    have h0 : holders (init W J) j = 0 := count_zero (fun _ _ => by simp [init])
    rw [h0]; rfl
  · have h0 : downCount (init W J) = 0 := count_zero (fun _ _ => by simp [init])
    show 0 = 0 + downCount (init W J)
    rw [h0]
  · intro j _; exact ⟨rfl, rfl, rfl⟩
  · intro w j _ h; cases h

-- How one slot update moves the two counts. `holders`, `downCount` stay folded
-- in the per-event proofs, so `omega` treats them as atoms.
theorem holders_slot {s t : State} {w : Nat} {v : Slot} (hW : t.W = s.W)
    (hs : t.slot = upd s.slot w v) (hw : w < s.W) (k : Nat) :
    holders t k + b2n (decide (s.slot w = .busy k)) = holders s k + b2n (decide (v = .busy k)) := by
  unfold holders
  rw [hW, hs]
  have := count_upd (p := fun i => decide (s.slot i = .busy k))
    (q := fun i => decide (upd s.slot w v i = .busy k)) hw (fun i hi => by simp [upd, hi])
  simp only [upd_eq] at this
  exact this

theorem down_slot {s t : State} {w : Nat} {v : Slot} (hW : t.W = s.W)
    (hs : t.slot = upd s.slot w v) (hw : w < s.W) :
    downCount t + b2n (decide (s.slot w = .down)) = downCount s + b2n (decide (v = .down)) := by
  unfold downCount
  rw [hW, hs]
  have := count_upd (p := fun i => decide (s.slot i = .down))
    (q := fun i => decide (upd s.slot w v i = .down)) hw (fun i hi => by simp [upd, hi])
  simp only [upd_eq] at this
  exact this

theorem holders_same {s t : State} (hW : t.W = s.W) (hs : t.slot = s.slot) (k : Nat) :
    holders t k = holders s k := by unfold holders; rw [hW, hs]

theorem down_same {s t : State} (hW : t.W = s.W) (hs : t.slot = s.slot) :
    downCount t = downCount s := by unfold downCount; rw [hW, hs]

/-- A held job has exactly one holder and is neither ready nor done. -/
theorem held_alone {s : State} (hI : Inv s) {w j : Nat} (hw : w < s.W) (hb : s.slot w = .busy j) :
    j < s.J ∧ holders s j = 1 ∧ s.ready j = false ∧ s.done j = false ∧ s.submitted j = true := by
  have hj := hI.2.2.2 w j hw hb
  have hp := hI.1 j hj
  have h1 : 1 ≤ holders s j := count_pos hw (by simp [hb])
  refine ⟨hj, ?_⟩
  revert hp
  cases s.ready j <;> cases s.done j <;> cases s.submitted j <;> simp [b2n] <;> omega

/-- A ready job is in `JOBS`. -/
theorem ready_in {s : State} (hI : Inv s) {j : Nat} (hr : s.ready j = true) : j < s.J := by
  by_cases hJ : s.J ≤ j
  · have := (hI.2.2.1 j hJ).1; simp_all
  · omega

-- ---- preservation, one event at a time -------------------------------------------

theorem submit_Inv {s t : State} {j : Nat} (hI : Inv s) (h : apply (.submit j) s = some t) :
    Inv t := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain ⟨hj, hns⟩ := hg
    have e := Option.some.inj h
    have hW : t.W = s.W := by rw [← e]
    have hJ : t.J = s.J := by rw [← e]
    have hr : t.ready = upd s.ready j true := by rw [← e]
    have hsl : t.slot = s.slot := by rw [← e]
    have hd : t.done = s.done := by rw [← e]
    have hu : t.submitted = upd s.submitted j true := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have hre : t.restarts = s.restarts := by rw [← e]
    obtain ⟨hp, ha, ho, hb⟩ := hI
    have h0 := hp j hj
    rw [hns, b2n_f] at h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hJ] at hk
      rw [hr, hd, hu, holders_same hW hsl]
      by_cases hkj : k = j
      · subst hkj; rw [upd_eq, upd_eq, b2n_t]; omega
      · rw [upd_ne _ _ hkj, upd_ne _ _ hkj]; exact hp k hk
    · show t.crashes = t.restarts + downCount t
      rw [hc, hre, down_same hW hsl]; exact ha
    · intro k hk
      rw [hJ] at hk
      have hkj : k ≠ j := by omega
      rw [hr, hd, hu, upd_ne _ _ hkj, upd_ne _ _ hkj]; exact ho k hk
    · intro x k hx hxk
      rw [hW] at hx; rw [hJ]; rw [hsl] at hxk; exact hb x k hx hxk
  · cases h

theorem take_Inv {s t : State} {w j : Nat} (hI : Inv s) (h : apply (.take w j) s = some t) :
    Inv t := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain ⟨hw, hidle, hrj⟩ := hg
    have hj := ready_in hI hrj
    have e := Option.some.inj h
    have hW : t.W = s.W := by rw [← e]
    have hJ : t.J = s.J := by rw [← e]
    have hr : t.ready = upd s.ready j false := by rw [← e]
    have hsl : t.slot = upd s.slot w (.busy j) := by rw [← e]
    have hd : t.done = s.done := by rw [← e]
    have hu : t.submitted = s.submitted := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have hre : t.restarts = s.restarts := by rw [← e]
    obtain ⟨hp, ha, ho, hb⟩ := hI
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hJ] at hk
      have hh := holders_slot hW hsl hw k
      have hpk := hp k hk
      rw [hidle, d_idle_busy, b2n_f] at hh
      rw [hr, hd, hu]
      by_cases hkj : k = j
      · subst hkj
        rw [d_busy_self, b2n_t] at hh
        rw [hrj, b2n_t] at hpk
        rw [upd_eq, b2n_f]
        have := b2n_le (s.submitted k)
        omega
      · rw [d_busy_ne hkj, b2n_f] at hh
        rw [upd_ne _ _ hkj]
        omega
    · show t.crashes = t.restarts + downCount t
      have hdc := down_slot hW hsl hw
      rw [hidle, d_idle_down, d_busy_down, b2n_f] at hdc
      rw [hc, hre]; show s.crashes = s.restarts + downCount t
      have : s.crashes = s.restarts + downCount s := ha
      omega
    · intro k hk
      rw [hJ] at hk
      have hkj : k ≠ j := by omega
      rw [hr, hd, hu, upd_ne _ _ hkj]; exact ho k hk
    · intro x k hx hxk
      rw [hW] at hx; rw [hJ]; rw [hsl] at hxk
      by_cases hxw : x = w
      · subst hxw; rw [upd_eq] at hxk; cases hxk; exact hj
      · rw [upd_ne _ _ hxw] at hxk; exact hb x k hx hxk
  · cases h

theorem complete_Inv {s t : State} {w j : Nat} (hI : Inv s) (h : apply (.complete w j) s = some t) :
    Inv t := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain ⟨hw, hbusy⟩ := hg
    obtain ⟨hj, h1, hrj, hdj, hsj⟩ := held_alone hI hw hbusy
    have e := Option.some.inj h
    have hW : t.W = s.W := by rw [← e]
    have hJ : t.J = s.J := by rw [← e]
    have hr : t.ready = s.ready := by rw [← e]
    have hsl : t.slot = upd s.slot w .idle := by rw [← e]
    have hd : t.done = upd s.done j true := by rw [← e]
    have hu : t.submitted = s.submitted := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have hre : t.restarts = s.restarts := by rw [← e]
    obtain ⟨hp, ha, ho, hb⟩ := hI
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hJ] at hk
      have hh := holders_slot hW hsl hw k
      have hpk := hp k hk
      rw [hbusy, d_idle_busy, b2n_f] at hh
      rw [hr, hd, hu]
      by_cases hkj : k = j
      · subst hkj
        rw [d_busy_self, b2n_t] at hh
        rw [upd_eq, hrj, hsj, b2n_t, b2n_f]
        omega
      · rw [d_busy_ne hkj, b2n_f] at hh
        rw [upd_ne _ _ hkj]
        omega
    · show t.crashes = t.restarts + downCount t
      have hdc := down_slot hW hsl hw
      rw [hbusy, d_idle_down, d_busy_down, b2n_f] at hdc
      rw [hc, hre]
      have : s.crashes = s.restarts + downCount s := ha
      omega
    · intro k hk
      rw [hJ] at hk
      have hkj : k ≠ j := by omega
      rw [hr, hd, hu, upd_ne _ _ hkj]; exact ho k hk
    · intro x k hx hxk
      rw [hW] at hx; rw [hJ]; rw [hsl] at hxk
      by_cases hxw : x = w
      · subst hxw; rw [upd_eq] at hxk; cases hxk
      · rw [upd_ne _ _ hxw] at hxk; exact hb x k hx hxk
  · cases h

theorem crash_Inv {s t : State} {w : Nat} (hI : Inv s) (h : apply (.crash w) s = some t) :
    Inv t := by
  simp only [apply] at h
  split at h
  · rename_i j hbusy
    split at h
    · rename_i hw
      obtain ⟨hj, h1, hrj, hdj, hsj⟩ := held_alone hI hw hbusy
      have e := Option.some.inj h
      have hW : t.W = s.W := by rw [← e]
      have hJ : t.J = s.J := by rw [← e]
      have hr : t.ready = upd s.ready j true := by rw [← e]
      have hsl : t.slot = upd s.slot w .down := by rw [← e]
      have hd : t.done = s.done := by rw [← e]
      have hu : t.submitted = s.submitted := by rw [← e]
      have hc : t.crashes = s.crashes + 1 := by rw [← e]
      have hre : t.restarts = s.restarts := by rw [← e]
      obtain ⟨hp, ha, ho, hb⟩ := hI
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [hJ] at hk
        have hh := holders_slot hW hsl hw k
        have hpk := hp k hk
        rw [hbusy, d_down_busy, b2n_f] at hh
        rw [hr, hd, hu]
        by_cases hkj : k = j
        · subst hkj
          rw [d_busy_self, b2n_t] at hh
          rw [upd_eq, hdj, hsj, b2n_t, b2n_f]
          omega
        · rw [d_busy_ne hkj, b2n_f] at hh
          rw [upd_ne _ _ hkj]
          omega
      · show t.crashes = t.restarts + downCount t
        have hdc := down_slot hW hsl hw
        rw [hbusy, d_busy_down, d_down_down, b2n_f, b2n_t] at hdc
        rw [hc, hre]
        have : s.crashes = s.restarts + downCount s := ha
        omega
      · intro k hk
        rw [hJ] at hk
        have hkj : k ≠ j := by omega
        rw [hr, hd, hu, upd_ne _ _ hkj]; exact ho k hk
      · intro x k hx hxk
        rw [hW] at hx; rw [hJ]; rw [hsl] at hxk
        by_cases hxw : x = w
        · subst hxw; rw [upd_eq] at hxk; cases hxk
        · rw [upd_ne _ _ hxw] at hxk; exact hb x k hx hxk
    · cases h
  · cases h

theorem restart_Inv {s t : State} {w : Nat} (hI : Inv s) (h : apply (.restart w) s = some t) :
    Inv t := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain ⟨hw, hdown⟩ := hg
    have e := Option.some.inj h
    have hW : t.W = s.W := by rw [← e]
    have hJ : t.J = s.J := by rw [← e]
    have hr : t.ready = s.ready := by rw [← e]
    have hsl : t.slot = upd s.slot w .idle := by rw [← e]
    have hd : t.done = s.done := by rw [← e]
    have hu : t.submitted = s.submitted := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have hre : t.restarts = s.restarts + 1 := by rw [← e]
    obtain ⟨hp, ha, ho, hb⟩ := hI
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hJ] at hk
      have hh := holders_slot hW hsl hw k
      rw [hdown, d_down_busy, d_idle_busy, b2n_f] at hh
      rw [hr, hd, hu]
      have := hp k hk
      omega
    · show t.crashes = t.restarts + downCount t
      have hdc := down_slot hW hsl hw
      rw [hdown, d_down_down, d_idle_down, b2n_f, b2n_t] at hdc
      rw [hc, hre]
      have : s.crashes = s.restarts + downCount s := ha
      omega
    · intro k hk
      rw [hJ] at hk
      rw [hr, hd, hu]; exact ho k hk
    · intro x k hx hxk
      rw [hW] at hx; rw [hJ]; rw [hsl] at hxk
      by_cases hxw : x = w
      · subst hxw; rw [upd_eq] at hxk; cases hxk
      · rw [upd_ne _ _ hxw] at hxk; exact hb x k hx hxk
  · cases h

theorem apply_Inv {e : Ev} {s t : State} (hI : Inv s) (h : apply e s = some t) : Inv t := by
  cases e with
  | submit j => exact submit_Inv hI h
  | take w j => exact take_Inv hI h
  | complete w j => exact complete_Inv hI h
  | crash w => exact crash_Inv hI h
  | restart w => exact restart_Inv hI h

/-- **Safety, for every instance**: `partition ∧ accounting` in every reachable state. -/
theorem reachable_inv {W J : Nat} {s : State} (h : Reachable W J s) : inv s := by
  suffices Inv s from this.inv
  induction h with
  | init => exact init_Inv W J
  | step e _ hs ih => exact apply_Inv ih hs

end Supervisor
