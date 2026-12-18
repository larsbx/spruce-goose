import Supervisor.Core
import Supervisor.Invariant
import Supervisor.Liveness
import Supervisor.Wire

/-!
# The Goose core refines the model

`Core.lean` is `src/core.goose` translated by `tools/goose2lean.py`. Here its
`step` is related to the model's `apply` through an abstraction `abs`, the Lean
twin of the code's `alpha`.
-/

namespace Supervisor.CoreRefines

open GooseRt

-- ---- the abstraction ----------------------------------------------------------

def absSlot : Core.Slot → Slot
  | .Idle => .idle
  | .Busy b => .busy b.job.toNat
  | .Down => .down

def abs (g : Core.Sup) : State where
  W := g.slot.length
  J := g.job.length
  ready j := decide (g.job[j]? = some .Ready)
  done j := decide (g.job[j]? = some .Done)
  submitted j := decide (g.job[j]? ≠ none ∧ g.job[j]? ≠ some .Unsubmitted)
  slot w := (g.slot[w]?.map absSlot).getD .idle
  crashes := g.crashes.toNat
  restarts := g.restarts.toNat

/-- Well-formed: held jobs and counters are non-negative, the crash counter fits its
`i32`, and the arrays are within their capacities `MAXW = 16`, `MAXJ = 64`. -/
def WF (g : Core.Sup) : Prop :=
  (∀ i (h : i < g.slot.length) b, g.slot[i] = .Busy b → 0 ≤ b.job) ∧ 0 ≤ g.crashes ∧ 0 ≤ g.restarts ∧
    g.crashes ≤ 2147483647 ∧ g.slot.length ≤ 16 ∧ g.job.length ≤ 64

/-- A Goose event as a model event; `none` for a negative identity. -/
def evOf : Core.Ev → Option Ev
  | .Submit e => if 0 ≤ e.job then some (.submit e.job.toNat) else none
  | .Take e => if 0 ≤ e.w ∧ 0 ≤ e.job then some (.take e.w.toNat e.job.toNat) else none
  | .Complete e => if 0 ≤ e.w ∧ 0 ≤ e.job then some (.complete e.w.toNat e.job.toNat) else none
  | .Crash e => if 0 ≤ e.w then some (.crash e.w.toNat) else none
  | .Restart e => if 0 ≤ e.w then some (.restart e.w.toNat) else none

/-- What one Goose `apply` must do: accept exactly the model's moves and map
the new state to the model's, or refuse exactly when the model does and leave
the state alone. -/
def Agrees (e : Core.Ev) (g : Core.Sup) (b : Bool) (g' : Core.Sup) : Prop :=
  if b then ∃ m, evOf e = some m ∧ apply m (abs g) = some (abs g')
  else g' = g ∧ ∀ m, evOf e = some m → apply m (abs g) = none

set_option linter.unusedSimpArgs false

attribute [local simp] liftM monadLift MonadLift.monadLift idx setAt

-- ---- abs of an update ---------------------------------------------------------

theorem upd_self {α : Type} (f : Nat → α) (x : Nat) : upd f x (f x) = f := by
  funext y; by_cases h : y = x <;> simp [upd, h]

theorem abs_setJob (g : Core.Sup) {j : Nat} (hj : j < g.job.length) (v : Core.JobSt) :
    abs { g with job := g.job.set j v } =
      { abs g with ready := upd (abs g).ready j (decide (v = .Ready)),
                   done := upd (abs g).done j (decide (v = .Done)),
                   submitted := upd (abs g).submitted j (decide (v ≠ .Unsubmitted)) } := by
  apply state_eq <;> (try intro i) <;> simp [abs, upd, List.getElem?_set]
  all_goals by_cases h : j = i
  all_goals first | (subst h; simp [hj]) | (simp [h, Ne.symm h]; done) |
    (simp [h, Ne.symm h]; by_cases hi : g.job.length ≤ i <;> simp [hi] <;> omega)

theorem abs_setSlot (g : Core.Sup) {w : Nat} (hw : w < g.slot.length) (v : Core.Slot) :
    abs { g with slot := g.slot.set w v } = { abs g with slot := upd (abs g).slot w (absSlot v) } := by
  apply state_eq <;> (try intro i) <;> simp [abs, upd, List.getElem?_set]
  all_goals by_cases h : w = i
  all_goals first | (subst h; simp [hw]) | simp [h, Ne.symm h]

theorem submit_spec (g : Core.Sup) (j : Int) :
    ∃ b g', (Core.apply_Submit ⟨j⟩).run g = some (b, g') ∧ Agrees (.Submit ⟨j⟩) g b g' ∧
      (WF g → WF g') := by
  by_cases hg : 0 ≤ j ∧ j < g.job.length ∧ g.job[j.toNat]? = some .Unsubmitted
  · obtain ⟨h0, hl, hu⟩ := hg
    have hl' : j.toNat < g.job.length := by omega
    have hu' : g.job[j.toNat] = .Unsubmitted := by simpa [hl'] using hu
    refine ⟨true, { g with job := g.job.set j.toNat .Ready }, ?_, ?_,
      fun ⟨hb, hc, hrs⟩ => ⟨hb, hc, by simpa using hrs⟩⟩
    · simp [Core.apply_Submit, Core.has_j, h0, hl, hu']
    · refine ⟨.submit j.toNat, by simp [evOf, h0], ?_⟩
      rw [abs_setJob g hl']
      simp only [apply, abs, hl', hu]
      simp [hu']
      funext i; by_cases h : i = j.toNat <;> simp [upd, h, hu]
  · refine ⟨false, g, ?_, ⟨rfl, ?_⟩, fun h => h⟩
    · simp only [Core.apply_Submit, Core.has_j]
      by_cases h0 : 0 ≤ j
      · by_cases hl : j < g.job.length
        · have hl' : j.toNat < g.job.length := by omega
          have hu : g.job[j.toNat] ≠ .Unsubmitted := fun e => hg ⟨h0, hl, by simp [hl', e]⟩
          simp [h0, hl, hu]
        · simp [h0, hl]
      · simp [h0]
    · intro m hm
      simp only [evOf] at hm
      split at hm
      · cases hm
        rename_i h0
        simp only [apply, abs]
        refine ite_eq_right fun ⟨hl', hc⟩ => hg ⟨h0, by omega, ?_⟩
        simp [hl'] at hc ⊢; exact hc
      · cases hm

theorem upd_same {α : Type} {f : Nat → α} {x : Nat} {v : α} (h : f x = v) : upd f x v = f := by
  rw [← h, upd_self]

theorem lt_of_getElem? {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : k < l.length := by
  by_cases hk : k < l.length
  · exact hk
  · simp [List.getElem?_eq_none (by omega : l.length ≤ k)] at h

/-- A busy slot holds a running job of `JOBS`. -/
theorem busy_running {g : Core.Sup} (hW : WF g) (hI : Inv (abs g)) {w : Nat} (hw : w < g.slot.length)
    {b : Core.Slot_Busy} (hb : g.slot[w] = .Busy b) :
    0 ≤ b.job ∧ b.job.toNat < g.job.length ∧ g.job[b.job.toNat]? = some .Running := by
  have h0 := hW.1 w hw b hb
  have hs : (abs g).slot w = .busy b.job.toNat := by simp [abs, hw, hb, absSlot]
  obtain ⟨hj, -, hr, hd, hu⟩ := held_alone hI hw hs
  refine ⟨h0, hj, ?_⟩
  simp only [abs] at hr hd hu hj
  revert hr hd hu
  cases g.job[b.job.toNat]? with
  | none => simp
  | some x => cases x <;> simp

theorem take_spec (g : Core.Sup) (w j : Int) :
    ∃ b g', (Core.apply_Take ⟨w, j⟩).run g = some (b, g') ∧ Agrees (.Take ⟨w, j⟩) g b g' ∧
      (WF g → WF g') := by
  by_cases hg : 0 ≤ w ∧ w < g.slot.length ∧ g.slot[w.toNat]? = some .Idle ∧
      0 ≤ j ∧ j < g.job.length ∧ g.job[j.toNat]? = some .Ready
  · obtain ⟨hw0, hwl, hi, hj0, hjl, hr⟩ := hg
    have hwl' : w.toNat < g.slot.length := by omega
    have hjl' : j.toNat < g.job.length := by omega
    have hi' : g.slot[w.toNat] = .Idle := by simpa [hwl'] using hi
    have hr' : g.job[j.toNat] = .Ready := by simpa [hjl'] using hr
    refine ⟨true, { g with slot := g.slot.set w.toNat (.Busy ⟨j⟩), job := g.job.set j.toNat .Running },
      ?_, ?_, ?_⟩
    · simp [Core.apply_Take, Core.has_w, Core.has_j, Core.is_idle, hw0, hwl, hj0, hjl, hi', hr']
    · refine ⟨.take w.toNat j.toNat, by simp [evOf, hw0, hj0], ?_⟩
      have e : ({ g with slot := g.slot.set w.toNat (.Busy ⟨j⟩), job := g.job.set j.toNat .Running } : Core.Sup)
          = { ({ g with slot := g.slot.set w.toNat (.Busy ⟨j⟩) } : Core.Sup) with job := g.job.set j.toNat .Running } := rfl
      rw [e, abs_setJob _ (by simpa using hjl'), abs_setSlot _ hwl']
      simp only [apply, abs, hwl', hi', hr]
      simp [absSlot, hr']
      refine ⟨by simp [hwl', hi', absSlot], ?_, ?_⟩ <;> funext i <;> by_cases h : i = j.toNat <;>
        simp [upd, h, hr, hr', hjl']
    · rintro ⟨hb, hc, hrs⟩
      refine ⟨fun i hi b hb' => ?_, hc, by simpa using hrs⟩
      simp only [List.getElem_set] at hb'
      split at hb'
      · cases hb'; exact hj0
      · exact hb i (by simpa using hi) b hb'
  · refine ⟨false, g, ?_, ⟨rfl, ?_⟩, fun h => h⟩
    · simp only [Core.apply_Take, Core.has_w, Core.has_j, Core.is_idle]
      by_cases hw0 : 0 ≤ w
      case neg => simp [hw0]
      by_cases hwl : w < g.slot.length
      case neg => simp [hw0, hwl]
      have hwl' : w.toNat < g.slot.length := by omega
      cases hx : g.slot[w.toNat] with
      | Busy _ => simp [hw0, hwl, hwl', hx]
      | Down => simp [hw0, hwl, hwl', hx]
      | Idle =>
        by_cases hj0 : 0 ≤ j
        case neg => simp [hw0, hwl, hwl', hx, hj0]
        by_cases hjl : j < g.job.length
        case neg => simp [hw0, hwl, hwl', hx, hj0, hjl]
        have hjl' : j.toNat < g.job.length := by omega
        have hr : g.job[j.toNat] ≠ .Ready := fun e => hg ⟨hw0, hwl, by simp [hwl', hx], hj0, hjl, by simp [hjl', e]⟩
        simp [hw0, hwl, hwl', hx, hj0, hjl, hjl', hr]
    · intro m hm
      simp only [evOf] at hm
      split at hm
      · cases hm
        rename_i h0
        simp only [apply]
        refine ite_eq_right fun ⟨hwl', hi, hr⟩ => hg ⟨h0.1, by simp [abs] at hwl'; omega, ?_, h0.2, ?_, ?_⟩
        · simp only [abs] at hwl' hi; simp [hwl'] at hi ⊢
          revert hi; cases g.slot[w.toNat] <;> simp [absSlot]
        · simp only [abs] at hr
          have := lt_of_getElem? (by simpa using hr)
          omega
        · simpa [abs] using hr
      · cases hm

theorem complete_spec (g : Core.Sup) (hW : WF g) (hI : Inv (abs g)) (w j : Int) :
    ∃ b g', (Core.apply_Complete ⟨w, j⟩).run g = some (b, g') ∧ Agrees (.Complete ⟨w, j⟩) g b g' ∧
      WF g' := by
  by_cases hg : 0 ≤ w ∧ w < g.slot.length ∧ 0 ≤ j ∧ j < g.job.length ∧
      g.slot[w.toNat]? = some (.Busy ⟨j⟩)
  · obtain ⟨hw0, hwl, hj0, hjl, hb⟩ := hg
    have hwl' : w.toNat < g.slot.length := by omega
    have hjl' : j.toNat < g.job.length := by omega
    have hb' : g.slot[w.toNat] = .Busy ⟨j⟩ := by simpa [hwl'] using hb
    have hr := (busy_running hW hI hwl' hb').2.2
    have hr' : g.job[j.toNat] = .Running := by simpa [hjl'] using hr
    refine ⟨true, { g with slot := g.slot.set w.toNat .Idle, job := g.job.set j.toNat .Done },
      ?_, ?_, ?_⟩
    · simp [Core.apply_Complete, Core.has_w, Core.has_j, Core.held, hw0, hwl, hj0, hjl, hb']
    · refine ⟨.complete w.toNat j.toNat, by simp [evOf, hw0, hj0], ?_⟩
      have e : ({ g with slot := g.slot.set w.toNat .Idle, job := g.job.set j.toNat .Done } : Core.Sup)
          = { ({ g with slot := g.slot.set w.toNat .Idle } : Core.Sup) with job := g.job.set j.toNat .Done } := rfl
      rw [e, abs_setJob _ (by simpa using hjl'), abs_setSlot _ hwl']
      simp only [apply, abs, hwl', hb', absSlot]
      simp [hr', absSlot]
      refine ⟨by simp [hwl', hb', absSlot], ?_, ?_⟩ <;> funext i <;> by_cases h : i = j.toNat <;>
        simp [upd, h, hr, hr', hjl']
    · obtain ⟨hb0, hc, hrs⟩ := hW
      refine ⟨fun i hi b hb'' => ?_, hc, by simpa using hrs⟩
      simp only [List.getElem_set] at hb''
      split at hb''
      · cases hb''
      · exact hb0 i (by simpa using hi) b hb''
  · refine ⟨false, g, ?_, ⟨rfl, ?_⟩, hW⟩
    · simp only [Core.apply_Complete, Core.has_w, Core.has_j, Core.held]
      by_cases hw0 : 0 ≤ w
      case neg => simp [hw0]
      by_cases hwl : w < g.slot.length
      case neg => simp [hw0, hwl]
      have hwl' : w.toNat < g.slot.length := by omega
      by_cases hj0 : 0 ≤ j
      case neg => simp [hw0, hwl, hj0]
      by_cases hjl : j < g.job.length
      case neg => simp [hw0, hwl, hj0, hjl]
      cases hx : g.slot[w.toNat] with
      | Idle => simp [hw0, hwl, hwl', hx, hj0, hjl, show (-1 : Int) ≠ j by omega]
      | Down => simp [hw0, hwl, hwl', hx, hj0, hjl, show (-1 : Int) ≠ j by omega]
      | Busy b =>
        have hne : b.job ≠ j := fun e => hg ⟨hw0, hwl, hj0, hjl, by simp [hwl', hx, ← e]⟩
        simp [hw0, hwl, hwl', hx, hj0, hjl, hne]
    · intro m hm
      simp only [evOf] at hm
      split at hm
      · cases hm
        rename_i h0
        simp only [apply]
        refine ite_eq_right fun ⟨hwl', hs⟩ => hg ?_
        simp only [abs] at hwl' hs
        simp only [List.getElem?_eq_getElem hwl', Option.map_some, Option.getD_some] at hs
        cases hx : g.slot[w.toNat] with
        | Idle => simp [hx, absSlot] at hs
        | Down => simp [hx, absSlot] at hs
        | Busy b =>
          simp only [hx, absSlot, Slot.busy.injEq] at hs
          have hb0 := hW.1 _ hwl' b hx
          have hbj : b.job = j := by omega
          have := (busy_running hW hI hwl' hx).2.1
          refine ⟨h0.1, by omega, h0.2, by rw [← hbj]; omega, ?_⟩
          simp [hwl', hx, ← hbj]
      · cases hm

theorem abs_crashes (g : Core.Sup) (c : Int) :
    abs { g with crashes := c } = { abs g with crashes := c.toNat } := rfl

theorem abs_restarts (g : Core.Sup) (c : Int) :
    abs { g with restarts := c } = { abs g with restarts := c.toNat } := rfl

/-- A crash the model accepts either moves the code as the model does, or, with the
crash counter at the `i32` maximum, aborts on the overflow check of `crashes++`. -/
theorem crash_spec (g : Core.Sup) (hW : WF g) (hI : Inv (abs g)) (w : Int) :
    (∃ b g', (Core.apply_Crash ⟨w⟩).run g = some (b, g') ∧ Agrees (.Crash ⟨w⟩) g b g' ∧ WF g') ∨
      ((Core.apply_Crash ⟨w⟩).run g = none ∧ g.crashes = 2147483647) := by
  by_cases hg : 0 ≤ w ∧ w < g.slot.length ∧ ∃ k, g.slot[w.toNat]? = some (.Busy k)
  · obtain ⟨hw0, hwl, k, hb⟩ := hg
    have hwl' : w.toNat < g.slot.length := by omega
    have hb' : g.slot[w.toNat] = .Busy k := by simpa [hwl'] using hb
    obtain ⟨hk0, hkl, hr⟩ := busy_running hW hI hwl' hb'
    have hr' : g.job[k.job.toNat] = .Running := by simpa [hkl] using hr
    let g1 : Core.Sup := { g with slot := g.slot.set w.toNat .Down }
    let g2 : Core.Sup := { g1 with job := g.job.set k.job.toNat .Ready }
    have hc0 := hW.2.1; have hcm := hW.2.2.2.1
    by_cases hB : g.crashes < 2147483647
    case neg =>
      refine Or.inr ⟨?_, by omega⟩
      have : ckI 32 (g.crashes + 1) = none := by simp only [ckI]; rw [if_neg (by simp; omega)]
      simp [Core.apply_Crash, Core.has_w, Core.held, hw0, hwl, hb', hk0, show k.job < g.job.length by omega,
        this]
    refine Or.inl ⟨true, { g2 with crashes := g.crashes + 1 }, ?_, ?_, ?_⟩
    · simp [Core.apply_Crash, Core.has_w, Core.held, hw0, hwl, hb', hk0, show k.job < g.job.length by omega, g2, g1,
        ckI_32 (show -2147483648 ≤ g.crashes + 1 ∧ g.crashes + 1 < 2147483648 by omega)]
    · refine ⟨.crash w.toNat, by simp [evOf, hw0], ?_⟩
      rw [abs_crashes g2, abs_setJob g1 (by simpa [g1] using hkl), abs_setSlot g hwl']
      have hs : (abs g).slot w.toNat = .busy k.job.toNat := by simp [abs, hwl', hb', absSlot]
      have hwW : w.toNat < (abs g).W := hwl'
      simp only [apply, hs, hwW, ite_true]
      simp [abs, hr', absSlot, hwl']
      have hc := hW.2.1
      refine ⟨?_, ?_, by omega⟩ <;> funext i <;> by_cases h : i = k.job.toNat <;>
        simp [upd, h, hr, hr', hkl]
    · obtain ⟨hb0, hc, hrs⟩ := hW
      refine ⟨fun i hi b hb'' => ?_, show 0 ≤ g.crashes + 1 by omega, hrs.1, show g.crashes + 1 ≤ 2147483647 by omega,
        by simpa [g2, g1] using hrs.2.2⟩
      simp only [g2, g1, List.getElem_set] at hb''
      split at hb''
      · cases hb''
      · exact hb0 i (by simpa [g2, g1] using hi) b hb''
  · refine Or.inl ⟨false, g, ?_, ⟨rfl, ?_⟩, hW⟩
    · simp only [Core.apply_Crash, Core.has_w, Core.held]
      by_cases hw0 : 0 ≤ w
      case neg => simp [hw0]
      by_cases hwl : w < g.slot.length
      case neg => simp [hw0, hwl]
      have hwl' : w.toNat < g.slot.length := by omega
      cases hx : g.slot[w.toNat] with
      | Idle => simp [hw0, hwl, hwl', hx]
      | Down => simp [hw0, hwl, hwl', hx]
      | Busy b => exact absurd ⟨hw0, hwl, b, by simp [hwl', hx]⟩ hg
    · intro m hm
      simp only [evOf] at hm
      split at hm
      · cases hm
        rename_i h0
        simp only [apply]
        split
        · rename_i k hs
          refine ite_eq_right fun hwl' => hg ?_
          simp only [abs] at hwl' hs
          simp only [List.getElem?_eq_getElem hwl', Option.map_some, Option.getD_some] at hs
          cases hx : g.slot[w.toNat] with
          | Idle => simp [hx, absSlot] at hs
          | Down => simp [hx, absSlot] at hs
          | Busy b => exact ⟨h0, by omega, b, by simp [hwl', hx]⟩
        · rfl
      · cases hm

theorem restart_spec (g : Core.Sup) (hW : WF g) (hI : Inv (abs g)) (w : Int) :
    ∃ b g', (Core.apply_Restart ⟨w⟩).run g = some (b, g') ∧ Agrees (.Restart ⟨w⟩) g b g' ∧ WF g' := by
  by_cases hg : 0 ≤ w ∧ w < g.slot.length ∧ g.slot[w.toNat]? = some .Down
  · obtain ⟨hw0, hwl, hd⟩ := hg
    have hwl' : w.toNat < g.slot.length := by omega
    have hd' : g.slot[w.toNat] = .Down := by simpa [hwl'] using hd
    let g1 : Core.Sup := { g with slot := g.slot.set w.toNat .Idle }
    -- a down worker means `restarts < crashes ≤ i32 max`: `restarts++` fits
    have hdc : 1 ≤ downCount (abs g) :=
      count_pos (x := w.toNat) hwl' (by simp [abs, hwl', hd', absSlot])
    have hacc : g.crashes.toNat = g.restarts.toNat + downCount (abs g) := hI.2.1
    have hrs0 := hW.2.2.1; have hcm := hW.2.2.2.1
    refine ⟨true, { g1 with restarts := g.restarts + 1 }, ?_, ?_, ?_⟩
    · simp [Core.apply_Restart, Core.has_w, Core.is_down, hw0, hwl, hd', g1,
        ckI_32 (show -2147483648 ≤ g.restarts + 1 ∧ g.restarts + 1 < 2147483648 by omega)]
    · refine ⟨.restart w.toNat, by simp [evOf, hw0], ?_⟩
      rw [abs_restarts g1, abs_setSlot g hwl']
      simp only [apply, abs, hwl', hd', absSlot]
      simp [absSlot, hwl', hd']
      have := hW.2.2; omega
    · obtain ⟨hb0, hc, hrs⟩ := hW
      refine ⟨fun i hi b hb'' => ?_, hc, show 0 ≤ g.restarts + 1 by omega, hrs.2.1,
        by simpa [g1] using hrs.2.2⟩
      simp only [g1, List.getElem_set] at hb''
      split at hb''
      · cases hb''
      · exact hb0 i (by simpa [g1] using hi) b hb''
  · refine ⟨false, g, ?_, ⟨rfl, ?_⟩, hW⟩
    · simp only [Core.apply_Restart, Core.has_w, Core.is_down]
      by_cases hw0 : 0 ≤ w
      case neg => simp [hw0]
      by_cases hwl : w < g.slot.length
      case neg => simp [hw0, hwl]
      have hwl' : w.toNat < g.slot.length := by omega
      cases hx : g.slot[w.toNat] with
      | Idle => simp [hw0, hwl, hwl', hx]
      | Busy _ => simp [hw0, hwl, hwl', hx]
      | Down => exact absurd ⟨hw0, hwl, by simp [hwl', hx]⟩ hg
    · intro m hm
      simp only [evOf] at hm
      split at hm
      · cases hm
        rename_i h0
        simp only [apply]
        refine ite_eq_right fun ⟨hwl', hs⟩ => hg ⟨h0, by simp [abs] at hwl'; omega, ?_⟩
        simp only [abs] at hwl' hs
        simp only [List.getElem?_eq_getElem hwl', Option.map_some, Option.getD_some] at hs
        revert hs; cases hx : g.slot[w.toNat] <;> simp [absSlot, hwl', hx]
      · cases hm

-- ---- `check` never fires on an invariant state -----------------------------------

/-- A loop whose body only reads the state is a fold. -/
theorem forIn_pure {α β σ : Type} (l : List α) (b : β) (f : α → β → StateT σ Option (ForInStep β))
    (g : σ) (F : β → α → β) (h : ∀ x ∈ l, ∀ acc, (f x acc).run g = some (.yield (F acc x), g)) :
    (forIn l b f).run g = some (l.foldl F b, g) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, StateT.run_bind, h x (by simp) b, Option.bind_some, List.foldl_cons]
    exact ih (F b x) (fun y hy acc => h y (by simp [hy]) acc)

/-- A counting loop whose increment is overflow-checked: while the count cannot pass
`N`, the checks pass and the loop is the pure count. -/
theorem forIn_count {α σ : Type} (l : List α) (c N : Int) (p : α → Bool)
    (f : α → Int → StateT σ Option (ForInStep Int)) (g : σ) (hc : 0 ≤ c) (hN : c + l.length ≤ N)
    (h : ∀ x ∈ l, ∀ acc, 0 ≤ acc → acc + 1 ≤ N →
      (f x acc).run g = some (.yield (if p x then acc + 1 else acc), g)) :
    (forIn l c f).run g = some (l.foldl (fun acc x => if p x then acc + 1 else acc) c, g) := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons] at hN
    simp only [List.forIn_cons, StateT.run_bind, h x (by simp) c hc (by omega), Option.bind_some, List.foldl_cons]
    exact ih _ (by split <;> omega) (by split <;> omega) (fun y hy acc => h y (by simp [hy]) acc)

theorem count_succ' (n : Nat) (p : Nat → Bool) :
    count (n + 1) p = (if p 0 then 1 else 0) + count n (fun i => p (i + 1)) := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, ih]; simp only [count]; omega

theorem foldl_count {α : Type} (l : List α) (p : α → Bool) (c : Int) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) c =
      c + (count l.length (fun i => (l[i]?.map p).getD false) : Int) := by
  induction l generalizing c with
  | nil => simp [count]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.length_cons, count_succ']
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ]
    split <;> simp <;> omega

/-- `held`, pure. -/
def heldI : Core.Slot → Int
  | .Busy b => b.job
  | _ => -1

theorem busy_mem {g : Core.Sup} (hW : WF g) (hI : Inv (abs g)) {x : Core.Slot} (hx : x ∈ g.slot)
    {b : Core.Slot_Busy} (hb : x = .Busy b) :
    0 ≤ b.job ∧ b.job.toNat < g.job.length ∧ g.job[b.job.toNat]? = some .Running := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact busy_running hW hI hi hb

theorem down_eq (g : Core.Sup) :
    count g.slot.length (fun i => (g.slot[i]?.map (fun x => decide (x = .Down))).getD false) =
      downCount (abs g) := by
  unfold downCount
  apply count_congr
  intro i hi
  simp only [abs, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  cases g.slot[i] <;> simp [absSlot]

theorem holders_eq (g : Core.Sup) (hW : WF g) (a : Nat) :
    count g.slot.length (fun i => (g.slot[i]?.map (fun x => decide (heldI x = ↑a))).getD false) =
      holders (abs g) a := by
  unfold holders
  apply count_congr
  intro i hi
  simp only [abs, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  cases hx : g.slot[i] with
  | Idle => simp [heldI, absSlot]
  | Down => simp [heldI, absSlot]
  | Busy b =>
    have := hW.1 i hi b hx
    have e : (b.job = ↑a) ↔ (b.job.toNat = a) := by omega
    simp [heldI, absSlot, e]

theorem holders_running {g : Core.Sup} (hI : Inv (abs g)) {a : Nat} (ha : a < g.job.length) :
    holders (abs g) a = if g.job[a] = .Running then 1 else 0 := by
  have hp := hI.1 a ha
  generalize holders (abs g) a = h at hp ⊢
  simp only [abs, List.getElem?_eq_getElem ha] at hp
  revert hp
  cases g.job[a] <;> simp [b2n] <;> omega

theorem check_ok (g : Core.Sup) (hW : WF g) (hI : Inv (abs g)) : Core.check.run g = some ((), g) := by
  have hc0 := hW.2.1; have hr0 := hW.2.2.1; have hcm := hW.2.2.2.1; have hwl := hW.2.2.2.2.1
  have ck : ∀ acc : Int, 0 ≤ acc → acc + 1 ≤ 16 → ckI 64 (acc + 1) = some (acc + 1) :=
    fun acc h0 h1 => ckI_64 (by omega)
  simp only [Core.check, Core.has_j, Core.held, Core.is_down]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [forIn_count g.slot 0 16 (fun x => decide (x = .Down)) _ g (Int.le_refl 0) (by simp; omega)]
  · simp only [Option.bind_eq_bind, Option.bind_some]
    rw [forIn_pure _ _ _ g (fun _ _ => PUnit.unit)]
    · simp only [Option.bind_some, foldl_count, down_eq]
      have hc : g.crashes.toNat = g.restarts.toNat + downCount (abs g) := hI.2.1
      have e : g.crashes - g.restarts = ↑(downCount (abs g)) := by omega
      simp [e, ckI_32 (show -2147483648 ≤ (downCount (abs g) : Int) ∧ (downCount (abs g) : Int) < 2147483648 by omega)]
    · intro a' ha _
      obtain ⟨a, hn, rfl⟩ := List.mem_map.mp ha
      have ha' : a < g.job.length := by simpa using List.mem_range.mp hn
      simp only [Int.ofNat_eq_coe]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      rw [forIn_count g.slot 0 16 (fun x => decide (heldI x = ↑a)) _ g (Int.le_refl 0) (by simp; omega)]
      · simp only [foldl_count, holders_eq g hW, holders_running hI ha']
        split <;> simp [*]
      · intro x _ acc h0 h1
        cases x <;> simp [heldI]
        split <;> simp [*, ck acc h0 h1]
  · intro x hx acc h0 h1
    have hb := fun b => busy_mem hW hI hx (b := b)
    cases x with
    | Idle => simp
    | Down => simp [ck acc h0 h1]
    | Busy b =>
      obtain ⟨h0, hl, hr⟩ := hb b rfl
      have hl' : b.job < g.job.length := by omega
      have hr' : g.job[b.job.toNat] = .Running := by simpa [hl] using hr
      simp [h0, hl', hr', hl]

-- ---- one step ---------------------------------------------------------------------

/-- Every event moves the code as the model does, but for the one runtime check that
can fire: an accepted crash with the crash counter at the `i32` maximum. -/
theorem apply_spec (g : Core.Sup) (hW : WF g) (hI : Inv (abs g)) (e : Core.Ev) :
    (∃ b g', (Core.apply e).run g = some (b, g') ∧ Agrees e g b g' ∧ WF g') ∨
      ((∃ x, e = .Crash x) ∧ (Core.apply e).run g = none ∧ g.crashes = 2147483647) := by
  cases e with
  | Submit x =>
    obtain ⟨b, g', h1, h2, h3⟩ := submit_spec g x.job
    exact .inl ⟨b, g', h1, h2, h3 hW⟩
  | Take x =>
    obtain ⟨b, g', h1, h2, h3⟩ := take_spec g x.w x.job
    exact .inl ⟨b, g', h1, h2, h3 hW⟩
  | Complete x => exact .inl (complete_spec g hW hI x.w x.job)
  | Crash x =>
    rcases crash_spec g hW hI x.w with h | h
    · exact .inl h
    · exact .inr ⟨⟨x, rfl⟩, h⟩
  | Restart x => exact .inl (restart_spec g hW hI x.w)

theorem toNat?_of (x : Int) : x.toNat? = if 0 ≤ x then some x.toNat else none := by
  cases x <;> simp [Int.toNat?]

/-- The record a Goose `decode` reads, as the model's wire decoder reads it. -/
theorem decode_toEv (r : Core.Rec) :
    match Core.decode r with
    | some (e, true) => Wire.toEv r.kind r.w r.job = evOf e
    | some (_, false) => Wire.toEv r.kind r.w r.job = none
    | none => False := by
  obtain ⟨k, w, j⟩ := r
  simp only [Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART]
  by_cases h0 : k = 0
  · subst h0; by_cases hj : 0 ≤ j <;> simp [Wire.toEv, toNat?_of, evOf, hj]
  by_cases h1 : k = 1
  · subst h1; by_cases hw : 0 ≤ w <;> by_cases hj : 0 ≤ j <;> simp [Wire.toEv, toNat?_of, evOf, hw, hj]
  by_cases h2 : k = 2
  · subst h2; by_cases hw : 0 ≤ w <;> by_cases hj : 0 ≤ j <;> simp [Wire.toEv, toNat?_of, evOf, hw, hj]
  by_cases h3 : k = 3
  · subst h3; by_cases hw : 0 ≤ w <;> simp [Wire.toEv, toNat?_of, evOf, hw]
  by_cases h4 : k = 4
  · subst h4; by_cases hw : 0 ≤ w <;> simp [Wire.toEv, toNat?_of, evOf, hw]
  simp [h0, h1, h2, h3, h4, Wire.toEv]

theorem agrees_wire {e : Core.Ev} {g g' : Core.Sup} {b : Bool} (r : Core.Rec) (hk : r.kind < Wire.PROBE)
    (he : Wire.toEv r.kind r.w r.job = evOf e) (h : Agrees e g b g') :
    Wire.step (abs g) r.kind r.w r.job = (abs g', b) := by
  simp only [Wire.step, show ¬ r.kind ≥ Wire.PROBE by omega, ite_false, he]
  cases b
  · obtain ⟨rfl, hn⟩ := h
    cases hm : evOf e with
    | none => rfl
    | some m => simp [hn m hm]
  · obtain ⟨m, hm, ha⟩ := h
    simp [hm, ha]

/-- **Refinement, one step.** From a well-formed state whose abstraction is an
invariant state, the code's `step` never aborts (no assert fires, no index is out
of bounds), and it does exactly what the model's wire step does to the abstraction. -/
theorem step_spec (g : Core.Sup) (hW : WF g) (hI : Inv (abs g)) (r : Core.Rec)
    (hk : r.kind < Wire.PROBE) :
    (∃ b g', (Core.step r).run g = some (b, g') ∧ Wire.step (abs g) r.kind r.w r.job = (abs g', b) ∧
      WF g' ∧ Inv (abs g')) ∨
      (r.kind = Core.CRASH ∧ (Core.step r).run g = none ∧ g.crashes = 2147483647) := by
  have hd := decode_toEv r
  revert hd
  cases hdec : Core.decode r with
  | none => simp
  | some p =>
    obtain ⟨e, known⟩ := p
    cases known with
    | false =>
      intro hn
      refine .inl ⟨false, g, ?_, ?_, hW, hI⟩
      · simp [Core.step, hdec]
      · simp only [Wire.step, show ¬ r.kind ≥ Wire.PROBE by omega, ite_false, hn, Option.bind_none]
    | true =>
      intro he
      rcases apply_spec g hW hI e with ⟨b, g', h1, h2, hW'⟩ | ⟨⟨x, rfl⟩, h1, hm⟩
      case inr =>
        refine .inr ⟨?_, by simp [Core.step, hdec, StateT.run_bind, h1], hm⟩
        simp only [Core.decode] at hdec
        by_cases h1 : r.kind = Core.SUBMIT <;> by_cases h2 : r.kind = Core.TAKE <;>
          by_cases h3 : r.kind = Core.COMPLETE <;> by_cases h4 : r.kind = Core.CRASH <;>
          by_cases h5 : r.kind = Core.RESTART <;> simp_all
      refine .inl ?_
      have hI' : Inv (abs g') := by
        cases b
        · rw [h2.1]; exact hI
        · obtain ⟨m, -, ha⟩ := h2; exact apply_Inv hI ha
      refine ⟨b, g', ?_, agrees_wire r hk he h2, hW', hI'⟩
      simp [Core.step, hdec, StateT.run_bind, h1, check_ok g' hW' hI']

-- ---- the initial state ------------------------------------------------------------

/-- What `sup_new` builds. -/
def sup0 (nw nj : Nat) : Core.Sup where
  slot := List.replicate nw Core.Slot.Idle
  job := List.replicate nj Core.JobSt.Unsubmitted
  crashes := 0
  restarts := 0

theorem forIn_range_yield {β : Type} (n : Nat) (b : β) (F : β → β) :
    forIn (List.range n) b (fun _ y => (some (.yield (F y)) : Option (ForInStep β))) = some (Nat.repeat F n b) := by
  have hf : ∀ n, (List.range n).foldl (fun y _ => F y) b = Nat.repeat F n b := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, List.foldl_append, ih, Nat.repeat]
  rw [← hf]
  exact List.forIn_pure_yield_eq_foldl (m := Option) _ _

theorem repeat_slot (n : Nat) (y : Core.Sup) :
    Nat.repeat (fun y : Core.Sup => { y with slot := y.slot ++ [Core.Slot.Idle] }) n y =
      { y with slot := y.slot ++ List.replicate n .Idle } := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => simp [Nat.repeat, ih, List.replicate_succ']

theorem repeat_job (n : Nat) (y : Core.Sup) :
    Nat.repeat (fun y : Core.Sup => { y with job := y.job ++ [Core.JobSt.Unsubmitted] }) n y =
      { y with job := y.job ++ List.replicate n .Unsubmitted } := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => simp [Nat.repeat, ih, List.replicate_succ']

theorem repeat_shift {β : Type} (f : β → β) (n : Nat) (b : β) :
    Nat.repeat f n (f b) = Nat.repeat f (n + 1) b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat] at ih ⊢; rw [ih]

/-- `n` pushes onto a limited array that has room for them: no capacity check fires. -/
theorem forIn_pushc {β γ : Type} (l : List Nat) (b : β) (K : Int) (sel : β → List γ) (put : β → List γ → β)
    (v : γ) (hput : ∀ y t, sel (put y t) = t) (h : ((sel b).length + l.length : Int) ≤ K) :
    forIn l b (fun _ y => (pushc K (sel y) v).bind fun t => some (.yield (put y t))) =
      some (Nat.repeat (fun y => put y (sel y ++ [v])) l.length b) := by
  induction l generalizing b with
  | nil => simp [Nat.repeat]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    simp only [List.forIn_cons, pushc_ok (show ((sel b).length : Int) < K by omega), Option.bind_eq_bind,
      Option.bind_some]
    rw [ih _ (by rw [hput]; simp; omega), List.length_cons, repeat_shift]

theorem sup_new_eq {nw nj : Int} (hw : 1 ≤ nw ∧ nw ≤ Core.MAXW) (hj : 1 ≤ nj ∧ nj ≤ Core.MAXJ) :
    Core.sup_new nw nj = some (sup0 nw.toNat nj.toNat) := by
  have hw' : 1 ≤ nw ∧ nw ≤ 16 := hw; have hj' : 1 ≤ nj ∧ nj ≤ 64 := hj
  have h1 := forIn_pushc (List.range nw.toNat) ({ slot := [], job := [], crashes := 0, restarts := 0 } : Core.Sup)
    Core.MAXW (·.slot) (fun y t => { y with slot := t }) .Idle (fun _ _ => rfl) (by simp [Core.MAXW]; omega)
  simp only [List.length_range, repeat_slot, List.nil_append] at h1
  have h2 := forIn_pushc (List.range nj.toNat)
    ({ slot := List.replicate nw.toNat .Idle, job := [], crashes := 0, restarts := 0 } : Core.Sup)
    Core.MAXJ (·.job) (fun y t => { y with job := t }) .Unsubmitted (fun _ _ => rfl) (by simp [Core.MAXJ]; omega)
  simp only [List.length_range, repeat_job, List.nil_append] at h2
  simp [Core.sup_new, hw.1, hw.2, hj.1, hj.2, h1, h2, sup0]

theorem sup_new_bounds {nw nj : Int} {g : Core.Sup} (h : Core.sup_new nw nj = some g) :
    (1 ≤ nw ∧ nw ≤ 16) ∧ (1 ≤ nj ∧ nj ≤ 64) := by
  by_cases hb : (1 ≤ nw ∧ nw ≤ 16) ∧ (1 ≤ nj ∧ nj ≤ 64)
  · exact hb
  exfalso
  simp only [Core.sup_new] at h
  have : ¬((decide (nw ≥ 1) && decide (nw ≤ Core.MAXW)) && decide (nj ≥ 1) && decide (nj ≤ Core.MAXJ)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; simp only [Core.MAXW, Core.MAXJ]; omega
  simp [this] at h
  exact absurd h (by simp [failure])

theorem sup_new_some {nw nj : Int} {g : Core.Sup} (h : Core.sup_new nw nj = some g) :
    g = sup0 nw.toNat nj.toNat := by
  have hb := sup_new_bounds h
  rw [sup_new_eq (by simp [Core.MAXW]; omega) (by simp [Core.MAXJ]; omega)] at h
  exact (Option.some.inj h).symm

theorem abs_sup0 (W J : Nat) : abs (sup0 W J) = init W J := by
  apply state_eq <;> (try intro i) <;> simp [abs, sup0, init, List.getElem?_replicate] <;>
    split <;> simp [absSlot]

theorem WF_sup0 {W J : Nat} (hW : W ≤ 16) (hJ : J ≤ 64) : WF (sup0 W J) := by
  refine ⟨fun i hi b hb => ?_, by simp [sup0], by simp [sup0], by simp [sup0], by simp [sup0, hW, hJ]⟩
  simp [sup0] at hb

theorem step_probe (g : Core.Sup) (r : Core.Rec) (hk : Wire.PROBE ≤ r.kind) :
    (Core.step r).run g = some (false, g) := by
  have h : ∀ n : Int, n ∈ [0, 1, 2, 3, 4] → r.kind ≠ n := by
    intro n hn; simp at hn; simp [Wire.PROBE] at hk; omega
  simp [Core.step, Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART,
    h 0 (by simp), h 1 (by simp), h 2 (by simp), h 3 (by simp), h 4 (by simp)]

theorem wire_step_reach {s t : State} {k w j : Int} {b : Bool} (hk : k < Wire.PROBE)
    (h : Wire.step s k w j = (t, b)) : t = s ∨ ∃ e, apply e s = some t := by
  simp only [Wire.step, show ¬ k ≥ Wire.PROBE by omega, ite_false] at h
  split at h
  · rename_i t' ht
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    cases he : Wire.toEv k w j with
    | none => simp [he] at ht
    | some e => exact Or.inr ⟨e, by simpa [he] using ht⟩
  · exact Or.inl (Prod.mk.inj h).1.symm

/-- The states the code reaches from `sup_new nw nj`, by `step` on any records. -/
inductive GReach (nw nj : Int) : Core.Sup → Prop where
  | init {g : Core.Sup} : Core.sup_new nw nj = some g → GReach nw nj g
  | step {g g' : Core.Sup} {b : Bool} (r : Core.Rec) :
      GReach nw nj g → (Core.step r).run g = some (b, g') → GReach nw nj g'

theorem greach {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) :
    WF g ∧ Inv (abs g) ∧ Reachable nw.toNat nj.toNat (abs g) := by
  induction h with
  | init h =>
    have hb := sup_new_bounds h
    rw [sup_new_some h, abs_sup0]
    exact ⟨WF_sup0 (by omega) (by omega), init_Inv _ _, .init⟩
  | step r _ hs ih =>
    obtain ⟨hW, hI, hR⟩ := ih
    by_cases hk : r.kind < Wire.PROBE
    · obtain ⟨b', g'', h1, h2, hW', hI'⟩ := (step_spec _ hW hI r hk).resolve_right (by simp [hs])
      rw [hs] at h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      refine ⟨hW', hI', ?_⟩
      rcases wire_step_reach hk h2 with he | ⟨e, he⟩
      · rw [he]; exact hR
      · exact .step e hR he
    · rw [step_probe _ r (by omega)] at hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ⟨hW, hI, hR⟩

theorem greach_nj {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) : 1 ≤ nj ∧ nj ≤ 64 := by
  induction h with
  | init h => exact (sup_new_bounds h).2
  | step _ _ _ ih => exact ih

-- ---- the results --------------------------------------------------------------------

/-- **The code refines the model.** Every state the Goose core reaches abstracts
to a reachable model state, so the model's invariants hold of it. -/
theorem core_refines {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) :
    Reachable nw.toNat nj.toNat (abs g) := (greach h).2.2

theorem core_inv {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) : inv (abs g) :=
  reachable_inv (core_refines h)

/-- **No runtime check fires** but one. On every reachable state, `step` on any
record returns: no `assert` (in `check` or elsewhere) fails, no index is out of
bounds, no array overflows its capacity, and no `i32`/`i64` arithmetic overflows,
except `crashes++` once `2³¹ − 1` crashes have been counted. -/
theorem core_never_aborts {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) (r : Core.Rec) :
    (Core.step r).run g = none → g.crashes = 2147483647 := by
  obtain ⟨hW, hI, -⟩ := greach h
  by_cases hk : r.kind < Wire.PROBE
  · rcases step_spec g hW hI r hk with ⟨b, g', h1, -⟩ | ⟨-, -, hm⟩
    · simp [h1]
    · exact fun _ => hm
  · simp [step_probe g r (by omega)]

/-- **Step for step.** The code accepts a record exactly when the model does, and
moves the abstraction exactly as the model's wire step does. -/
theorem core_step {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) (r : Core.Rec)
    (hk : r.kind < Wire.PROBE) (hB : g.crashes < 2147483647) :
    ∃ b g', (Core.step r).run g = some (b, g') ∧ Wire.step (abs g) r.kind r.w r.job = (abs g', b) := by
  obtain ⟨hW, hI, -⟩ := greach h
  obtain ⟨b, g', h1, h2, -⟩ := (step_spec g hW hI r hk).resolve_right (by omega)
  exact ⟨b, g', h1, h2⟩

end Supervisor.CoreRefines
