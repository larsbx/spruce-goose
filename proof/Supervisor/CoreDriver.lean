import Supervisor.CoreRefines

/-!
# The rest of the Goose core: `all_done`, `next_take`, `alpha`

What the shell relies on, proved of the translated code against the model
through the same abstraction `abs`.
-/

namespace Supervisor.CoreRefines

open GooseRt

set_option linter.unusedSimpArgs false

attribute [local simp] liftM monadLift MonadLift.monadLift idx setAt

/-- A loop that stops at the first match: a `find?`. -/
theorem forIn_find {α β σ : Type} (l : List α) (b : β) (f : α → β → StateT σ Option (ForInStep β))
    (g : σ) (p : α → Bool) (D : α → β)
    (h : ∀ x ∈ l, (f x b).run g = some (if p x then .done (D x) else .yield b, g)) :
    (forIn l b f).run g = some ((l.find? p).elim b D, g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, StateT.run_bind, h x (by simp), Option.bind_some, List.find?_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ite_false]
      exact ih (fun y hy => h y (by simp [hy]))
    · simp

/-- A loop that appends one value per element: a `map`. -/
theorem forIn_map {α : Type} (l : List α) (f : α → PUnit → StateT (List Int) Option (ForInStep PUnit))
    (C : α → Int) (K : Nat)
    (h : ∀ x ∈ l, ∀ out : List Int, out.length < K → (f x ()).run out = some (.yield (), out ++ [C x]))
    (out : List Int) (hK : out.length + l.length ≤ K) : (forIn l () f).run out = some ((), out ++ l.map C) := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons] at hK
    simp only [List.forIn_cons, StateT.run_bind, h x (by simp) out (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun y hy => h y (by simp [hy])) _ (by simp only [List.length_append, List.length_singleton]; omega)]
    simp

-- ---- all_done ----------------------------------------------------------------------

theorem all_done_spec (g : Core.Sup) :
    Core.all_done.run g = some (decide (∀ j, j < (abs g).J → (abs g).done j = true), g) := by
  simp only [Core.all_done]
  simp
  rw [forIn_find g.job _ _ g (fun x => decide (x ≠ .Done)) (fun _ => (some false, ()))]
  · cases hf : g.job.find? (fun x => decide (x ≠ .Done)) with
    | none =>
      have := List.find?_eq_none.mp hf
      simp [abs]
      intro j hj
      simpa [hj] using this g.job[j] (List.getElem_mem hj)
    | some x =>
      have hx := List.find?_some hf
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
      simp [abs]
      exact ⟨j, hj, by simpa [hj] using hx⟩
  · intro x _
    by_cases h : x = .Done <;> simp [h]

-- ---- next_take ----------------------------------------------------------------------

/-- The lowest idle worker and the lowest ready job, if both exist. -/
def nextTake (g : Core.Sup) : Int × Int :=
  match (List.range g.slot.length).find? (fun i => decide (g.slot[i]? = some .Idle)),
        (List.range g.job.length).find? (fun j => decide (g.job[j]? = some .Ready)) with
  | some w, some j => ((w : Int), (j : Int))
  | _, _ => (-1, -1)

theorem next_take_spec (g : Core.Sup) (hW : WF g) : Core.next_take.run g = some (nextTake g, g) := by
  have hwl := hW.2.2.2.2.1; have hjl := hW.2.2.2.2.2
  simp only [Core.next_take]
  simp
  rw [forIn_find _ (-1 : Int) _ g (fun i : Nat => decide (g.slot[i]? = some .Idle)) (fun i => (i : Int))]
  · simp only [Option.bind_some]
    cases hw : (List.range g.slot.length).find? (fun i => decide (g.slot[i]? = some .Idle)) with
    | none => simp [nextTake, hw]
    | some w =>
      simp only [Option.elim]
      simp
      rw [forIn_find _ ((none : Option (Int × Int)), ()) _ g (fun j : Nat => decide (g.job[j]? = some .Ready))
        (fun j => (some ((w : Int), (j : Int)), ()))]
      · cases hj : (List.range g.job.length).find? (fun j => decide (g.job[j]? = some .Ready)) <;>
          simp [nextTake, hw, hj]
      · intro j hj
        have hj' := List.mem_range.mp hj
        by_cases h : g.job[j] = .Ready <;>
          simp [hj', h, ckI_32 (show -2147483648 ≤ (j : Int) ∧ (j : Int) < 2147483648 by omega)]
  · intro i hi
    have hi' := List.mem_range.mp hi
    cases h : g.slot[i] <;>
      simp [hi', h, Core.is_idle, ckI_32 (show -2147483648 ≤ (i : Int) ∧ (i : Int) < 2147483648 by omega)]

/-- What `next_take` proposes is enabled in the model. -/
theorem next_take_enabled (g : Core.Sup) {w j : Int} (h : nextTake g = (w, j)) (hw : 0 ≤ w) :
    0 ≤ j ∧ (apply (.take w.toNat j.toNat) (abs g)).isSome := by
  unfold nextTake at h
  split at h
  · rename_i w' j' hw' hj'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hwi := List.find?_some hw'
    have hji := List.find?_some hj'
    have hwl := List.mem_range.mp (List.mem_of_find?_eq_some hw')
    simp only [decide_eq_true_eq] at hwi hji
    have hwi' : g.slot[w'] = .Idle := by simpa [hwl] using hwi
    refine ⟨by omega, ?_⟩
    simp [apply, abs, hwl, hwi', hji, absSlot]
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h; omega

/-- When `next_take` proposes nothing, no take is enabled in the model: the shell's
dispatch loop stops exactly when the model's `take` is disabled (eager dispatch). -/
theorem next_take_none (g : Core.Sup) {w j : Int} (h : nextTake g = (w, j)) (hw : w < 0) :
    ∀ w' j', apply (.take w' j') (abs g) = none := by
  intro w' j'
  unfold nextTake at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h; omega
  · rename_i hn
    simp only [apply]
    refine ite_eq_right fun ⟨hwl, hi, hr⟩ => ?_
    simp only [abs] at hwl hi hr
    simp only [List.getElem?_eq_getElem hwl, Option.map_some, Option.getD_some] at hi
    have hidle : g.slot[w'] = .Idle := by revert hi; cases g.slot[w'] <;> simp [absSlot]
    have hready : g.job[j']? = some .Ready := by simpa using hr
    have hjl := lt_of_getElem? hready
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun i : Nat => decide (g.slot[i]? = some Core.Slot.Idle))).mpr
        ⟨w', List.mem_range.mpr hwl, by simp [hwl, hidle]⟩)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun j : Nat => decide (g.job[j]? = some Core.JobSt.Ready))).mpr
        ⟨j', List.mem_range.mpr hjl, by simpa using hready⟩)
    exact hn a b ha hb

-- ---- alpha ----------------------------------------------------------------------------

def slotC : Core.Slot → Int
  | .Idle => -1
  | .Down => -2
  | .Busy b => b.job

def jobC : Core.JobSt → Int
  | .Unsubmitted => 0
  | .Ready => 1
  | .Running => 2
  | .Done => 3

/-- `alpha` within the capacity `K_MAX = 2 + MAXW + MAXJ` of `out`. -/
theorem alpha_run (g : Core.Sup) (hL : g.slot.length ≤ 16 ∧ g.job.length ≤ 64) (out : List Int) :
    (Core.alpha g).run out = some ((), [g.crashes, g.restarts] ++ g.slot.map slotC ++ g.job.map jobC) := by
  simp only [Core.alpha]
  simp [Core.K_MAX, Core.MAXW, Core.MAXJ, pushc_ok]
  rw [forIn_map _ _ slotC 82 _ _ (by simp; omega)]
  · simp only [Option.bind_eq_bind, Option.bind_some]
    simp
    rw [forIn_map _ _ jobC 82 _ _ (by simp; omega)]
    · simp
    · intro x _ o ho; cases x <;> simp [Core.job_code, jobC, pushc_ok (show (o.length : Int) < 82 by omega)]
  · intro x _ o ho; cases x <;> simp [Core.slot_code, slotC, pushc_ok (show (o.length : Int) < 82 by omega)]

/-- **The code's α is the Lean α** that `lean_model` emits and the Quint replay checks:
whatever `out` held, `alpha` leaves exactly `Wire.alpha (abs g)` in it. -/
theorem alpha_spec (g : Core.Sup) (hW : WF g) (out : List Int) :
    (Core.alpha g).run out = some ((), Wire.alpha (abs g)) := by
  rw [alpha_run g ⟨hW.2.2.2.2.1, hW.2.2.2.2.2⟩]
  obtain ⟨hb, hc, hr, -⟩ := hW
  simp only [Wire.alpha, abs, List.cons_append, List.nil_append, List.append_assoc]
  rw [Int.toNat_of_nonneg hc, Int.toNat_of_nonneg hr]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, true_and]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hi : i < g.slot.length := by simpa using h1
    simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    cases hx : g.slot[i] with
    | Idle => simp [slotC, absSlot]
    | Down => simp [slotC, absSlot]
    | Busy b => have := hb i hi b hx; simp [slotC, absSlot]; omega
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < g.job.length := by simpa using h1
    simp only [List.getElem?_eq_getElem hi]
    cases g.job[i] <;> simp [jobC]

-- ---- on every reachable state -------------------------------------------------------

/-- On every reachable state the code's α is the Lean α. -/
theorem core_alpha {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) (out : List Int) :
    (Core.alpha g).run out = some ((), Wire.alpha (abs g)) :=
  alpha_spec g (greach h).1 out

/-- **The shell's dispatch is sound.** A take that `next_take` proposes is accepted by
`step`, so the shell's `abort("next_take proposed a disabled Take")` never fires. -/
theorem next_take_accepted {nw nj : Int} {g : Core.Sup} (h : GReach nw nj g) {w j : Int}
    (hn : Core.next_take.run g = some ((w, j), g)) (hw : 0 ≤ w) :
    ∃ g', (Core.step ⟨Core.TAKE, w, j⟩).run g = some (true, g') := by
  obtain ⟨hW, hI, -⟩ := greach h
  rw [next_take_spec g hW] at hn
  have ht : nextTake g = (w, j) := (Prod.mk.inj (Option.some.inj hn)).1
  obtain ⟨hj, hen⟩ := next_take_enabled g ht hw
  obtain ⟨b, g', h1, h2, -⟩ := (step_spec g hW hI ⟨Core.TAKE, w, j⟩ (by simp [Core.TAKE, Wire.PROBE])).resolve_right
    (fun h0 => by simp [Core.TAKE, Core.CRASH] at h0)
  obtain ⟨t, ht'⟩ := Option.isSome_iff_exists.mp hen
  have hev : Wire.toEv Core.TAKE w j = some (.take w.toNat j.toNat) := by
    simp [Wire.toEv, Core.TAKE, toNat?_of, hw, hj]
  simp only [Wire.step, show ¬ Core.TAKE ≥ Wire.PROBE by simp [Core.TAKE, Wire.PROBE], ite_false,
    hev, Option.bind_some, ht'] at h2
  exact ⟨g', by rw [h1, ← (Prod.mk.inj h2).2]⟩

/-- **The shell's dispatch is eager.** `next_take` proposes nothing only when no take is
enabled in the model: the fair-dispatch condition the liveness proof assumes. -/
theorem next_take_eager (g : Core.Sup) (hW : WF g) {w j : Int}
    (hn : Core.next_take.run g = some ((w, j), g)) (hw : w < 0) :
    ∀ w' j', apply (.take w' j') (abs g) = none := by
  rw [next_take_spec g hW] at hn
  exact next_take_none g (Prod.mk.inj (Option.some.inj hn)).1 hw

/-- `all_done` is the model's "every job is done". -/
theorem all_done_iff (g : Core.Sup) {b : Bool} (h : Core.all_done.run g = some (b, g)) :
    b = true ↔ ∀ j, j < (abs g).J → (abs g).done j = true := by
  rw [all_done_spec] at h
  have := (Prod.mk.inj (Option.some.inj h)).1
  subst this; simp

end Supervisor.CoreRefines
