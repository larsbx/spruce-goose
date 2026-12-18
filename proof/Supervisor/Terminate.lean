import Supervisor.System

/-!
# The live system terminates

No hypothesis: every run of `system <nw> <nj> <pm>`, under any interleaving, is
finite. Each job crashes at most once (`Crash.lean`), so the abstract run makes
finitely many crash steps and `Live.shell_terminates` applies with `B = nj`; between
abstract steps the threads take finitely many silent steps (`ω`); before the
supervisor starts, `start` takes finitely many (`bμ`).
-/

namespace Supervisor.Sys

open GooseRt Threads Supervisor.CoreRefines Supervisor.Live

/-- The system's steps, as a relation from successor to predecessor. -/
def SR (p' p : Sys) : Prop := SStep p p'

theorem reachable_J {W J : Nat} {s : State} (h : Reachable W J s) : s.J = J := by
  induction h with
  | init => rfl
  | step e _ ha ih => rw [(apply_frame ha).2.1, ih]

theorem reach_J {nw nj : Int} {c : Cfg} (h : Live.Reach nw nj c) : (abs c.sh.s).J = nj.toNat :=
  reachable_J (greach (reach_good h).reach).2.2

theorem reach_attnn {nw nj : Int} {c : Cfg} (h : Live.Reach nw nj c) : AttNN c := by
  induction h with
  | init h0 => intro a ha; rw [(shell_new_spec h0).2.2.2 a ha]; exact Int.le_refl 0
  | @step c c' hr hs ih =>
    by_cases hcr : c'.crashes = c.crashes
    · have hok := shell_safe (Live.Reach.step hr hs)
      exact (psi_step (reach_good hr) ih hs hok hcr).2.1
    · cases hs <;> first | exact ih | simp at hcr

/-- What holds between a reachable system and the configuration it stands for: the
crashes so far and the jobs that can still crash are at most `nj`. -/
structure TI (nw nj pm : Int) (p : Sys) (c : Cfg) : Prop where
  reach : Live.Reach nw nj c
  corr : Corr pm p c
  bound : c.crashes + Ψ c ≤ nj.toNat

theorem ti_step {nw nj pm : Int} {p p' : Sys} {c : Cfg} (hT : TI nw nj pm p c) (h : SStep p p') :
    ∃ c', TI nw nj pm p' c' ∧ ((Live.Step c c' ∧ c'.crashes ≤ nj.toNat) ∨ (c' = c ∧ ω p' < ω p)) := by
  obtain ⟨c', hR', hC', hS⟩ := corr_step hT.reach hT.corr h
  rcases hS with ⟨S, hcr⟩ | ⟨hc, hω⟩
  · have hb : c'.crashes + Ψ c' ≤ nj.toNat := by
      rcases hcr with hcr | ⟨hcr, hψ⟩
      · have := (psi_step (reach_good hT.reach) (reach_attnn hT.reach) S (shell_safe hR') hcr).2.2.1
        have := hT.bound; omega
      · have := hT.bound; omega
    exact ⟨c', ⟨hR', hC', hb⟩, Or.inl ⟨S, by omega⟩⟩
  · exact ⟨c', ⟨hR', hC', by rw [hc]; exact hT.bound⟩, Or.inr ⟨hc, hω⟩⟩

theorem acc_corr {nw nj pm : Int} (c : Cfg) (hacc : Acc (fun c' c => Live.Step c c' ∧ c'.crashes ≤ nj.toNat) c) :
    ∀ n (p : Sys), ω p ≤ n → TI nw nj pm p c → Acc SR p := by
  induction hacc with
  | intro c _ ihc =>
    intro n
    induction n with
    | zero =>
      intro p hω hT; constructor; intro p' hs
      obtain ⟨c', hT', hS⟩ := ti_step hT hs
      rcases hS with hS | ⟨-, hlt⟩
      · exact ihc c' hS _ p' (Nat.le_refl _) hT'
      · omega
    | succ n ihn =>
      intro p hω hT; constructor; intro p' hs
      obtain ⟨c', hT', hS⟩ := ti_step hT hs
      rcases hS with hS | ⟨rfl, hlt⟩
      · exact ihc c' hS _ p' (Nat.le_refl _) hT'
      · exact ihn p' (by omega) hT'

theorem acc_boot {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) :
    ∀ n (p : Sys), bμ p.threads ≤ n → p.aborted = false → Boot nw nj pm p → Acc SR p := by
  intro n
  induction n with
  | zero =>
    intro p hb hok hB; constructor; intro p' hs
    rcases boot_step h0 hok hB hs with ⟨-, -, hlt⟩ | ⟨sh, hsh, hC⟩
    · omega
    · have hR := Live.Reach.init hsh
      exact acc_corr _ (shell_terminates nj.toNat hR) _ p' (Nat.le_refl _)
        ⟨hR, hC, by have := count_le (abs sh.s).J (fresh (cfg0 nj sh)); have := reach_J hR
                    simp only [Ψ, cfg0] at *; omega⟩
  | succ n ih =>
    intro p hb hok hB; constructor; intro p' hs
    rcases boot_step h0 hok hB hs with ⟨hok', hB', hlt⟩ | ⟨sh, hsh, hC⟩
    · exact ih p' (by omega) hok' hB'
    · have hR := Live.Reach.init hsh
      exact acc_corr _ (shell_terminates nj.toNat hR) _ p' (Nat.le_refl _)
        ⟨hR, hC, by have := count_le (abs sh.s).J (fresh (cfg0 nj sh)); have := reach_J hR
                    simp only [Ψ, cfg0] at *; omega⟩

/-- **Termination.** Every run of the live system, under any interleaving of its
threads, is finite: there is no infinite chain of steps from `main`'s start. -/
theorem sys_terminates {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) :
    Acc SR (sys0 nw nj pm) :=
  acc_boot h0 _ _ (Nat.le_refl _) rfl (.s0 rfl rfl rfl rfl ⟨rfl, fun _ _ => rfl⟩)

/-- **No infinite run.** -/
theorem sys_no_infinite_run {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (f : Nat → Sys) (hf0 : f 0 = sys0 nw nj pm) (hf : ∀ i, SStep (f i) (f (i + 1))) : False :=
  acc_no_chain (sys_terminates h0) f hf0 hf

/-! ## No deadlock -/

theorem step_of {p : Sys} {l₁ l₂ : List St} {s : St} (hok : p.aborted = false) (hs : p.threads = l₁ ++ s :: l₂)
    (hng : ∀ q k, prog s ≠ some (.get q k)) : ∃ p', SStep p p' := by
  cases h : prog s with
  | none => exact ⟨_, Run.abort hok hs h⟩
  | some a =>
    cases a with
    | next s' => exact ⟨_, Run.next hok hs h⟩
    | put m s' => exact ⟨_, Run.put hok hs h⟩
    | get q k => exact absurd h (hng q k)
    | spawn t s' => exact ⟨_, Run.spawn hok hs h⟩
    | exit => exact ⟨_, Run.exit hok hs h⟩

theorem start_ng (pc : startPc) (l : startL) (q : Nat) (k : Msg → Option St) :
    prog (.start pc l) ≠ some (.get q k) := by
  cases pc <;> simp only [prog, start_at] <;> (try split) <;> simp

theorem mon_ng (pc : monitorPc) (l : monitorL) (q : Nat) (k : Msg → Option St) :
    prog (.monitor pc l) ≠ some (.get q k) := by
  cases pc
  · rw [monitor_p0]; simp
  · simp [prog, monitor_at]

/-- The supervisor, alone, can step: it waits on an empty queue only when nothing is in flight,
and then `finished` holds. -/
theorem sup_step {nw nj pm : Int} {p : Sys} {c : Cfg} (hR : Live.Reach nw nj c) (hC : Corr pm p c)
    {l₁ l₂ : List St} {pc : supervisorPc} {l : supervisorL} (hs : p.threads = l₁ ++ .supervisor pc l :: l₂)
    (hmo : monsOf p.threads = []) : ∃ p', SStep p p' := by
  have hok := hC.ok
  obtain ⟨h1, h2⟩ := sup_alone (hs ▸ hC.one)
  have hsv : supv p.threads = some (pc, l) := by rw [hs]; exact supv_at h1 h2 pc l
  have hloc := hC.loc; rw [hsv] at hloc
  have hq := hC.queue; rw [hsv] at hq
  have hm := hC.mons; rw [hsv, hmo] at hm
  obtain ⟨hlive, -, hloc⟩ := hloc
  cases pc with
  | p0 => exact hloc.elim
  | p3 =>
    obtain ⟨hpc, hsh⟩ := hloc
    have hp := sup_p3 l hlive
    cases hf : Core.finished.run l.sh with
    | none => exact step_of hok hs (fun q k => by rw [hp, hf]; simp)
    | some x =>
      obtain ⟨b, sh'⟩ := x
      cases b with
      | true => exact step_of hok hs (fun q k => by rw [hp, hf]; simp)
      | false =>
        rw [hf] at hp; simp only [Option.bind_some, Bool.false_eq_true, ite_false] at hp
        simp only [front, List.map_nil, List.nil_append] at hq
        cases hin : c.inbox with
        | cons r rest =>
          rw [hin] at hq; simp only [List.map_cons] at hq
          exact ⟨_, Run.get hok hs hp hq.symm rfl⟩
        | nil =>
          exfalso
          have hmn : c.mons = [] := by simpa [pend] using hm.symm
          obtain ⟨c', S⟩ := shell_progress hR (by rw [hpc]; simp)
          have hsh' := finished_same hf; subst hsh'
          cases S <;> simp_all
  | p4 =>
    obtain ⟨hpc, hsh, hf⟩ := hloc
    simp only [front, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hq
    obtain ⟨r, rest, hin, -, hr0⟩ : ∃ r rest, c.inbox = r :: rest ∧ rest.map .Rec = p.queues 0 ∧ r = l.r := by
      cases h : c.inbox with
      | nil => simp [h] at hq
      | cons r rest => simp [h] at hq; exact ⟨r, rest, rfl, hq.2, hq.1⟩
    subst hr0
    refine step_of hok hs (fun q k => ?_)
    rw [sup_p4 l (head_kind (reach_good hR) hin)]
    cases (Core.receive l.r).run l.sh <;> simp
  | p5 =>
    obtain ⟨-, -, -, -, -, hokl⟩ := hloc
    refine step_of hok hs (fun q k => ?_)
    rw [sup_p5 l hlive hokl]; split <;> simp
  | p6 =>
    refine step_of hok hs (fun q k => ?_)
    rw [sup_p6 l]; cases Core.dispatch.run l.sh <;> simp; split <;> simp
  | p7 => exact step_of hok hs (fun q k => by rw [sup_p7 l]; simp)
  | p1 => exact step_of hok hs (fun q k => by rw [sup_p1 l]; simp)
  | p2 => exact step_of hok hs (fun q k => by rw [sup_p2 l]; simp)

/-- **No deadlock.** Until every thread has returned, some thread can take a step. With
`sys_terminates`, every run ends with no thread left, which `sys_settled` describes. -/
theorem sys_progress {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) {p : Sys}
    (h : SReach nw nj pm p) (hne : p.threads ≠ []) : ∃ p', SStep p p' := by
  rcases reach_inv h0 h with ⟨hok, hB⟩ | ⟨c, hR, hC⟩
  · cases hB with
    | s0 ht => exact step_of (l₁ := []) hok ht (start_ng _ _)
    | s3 ht => exact step_of (l₁ := []) hok ht (start_ng _ _)
    | s1 ht => exact step_of (l₁ := []) hok ht (start_ng _ _)
    | s2 ht => exact step_of (l₁ := []) hok ht (start_ng _ _)
    | s4 ht =>
      refine step_of (l₁ := []) hok ht (fun q k => ?_)
      rw [sup_p0]; cases Core.shell_new _ _ <;> simp
  · by_cases hx : ∃ t ∈ p.threads, isSup t = false
    · obtain ⟨t, ht, hst⟩ := hx
      obtain ⟨l₁, l₂, hs⟩ := List.append_of_mem ht
      cases t with
      | start pc ls => exact step_of hC.ok hs (start_ng _ _)
      | monitor pc lm => exact step_of hC.ok hs (mon_ng _ _)
      | supervisor => simp [isSup] at hst
    · have hall : ∀ t ∈ p.threads, isSup t = true := fun t ht => by
        by_cases e : isSup t = true
        · exact e
        · exact absurd ⟨t, ht, by simpa using e⟩ hx
      have hmo : monsOf p.threads = [] := by
        apply List.filterMap_eq_nil_iff.mpr; intro t ht
        have := hall t ht; cases t <;> simp_all [isSup, monOf]
      obtain ⟨t, rest, hts⟩ : ∃ t rest, p.threads = t :: rest := by
        cases e : p.threads with
        | nil => exact absurd e hne
        | cons t rest => exact ⟨t, rest, rfl⟩
      have := hall t (by rw [hts]; simp)
      cases t with
      | supervisor pc l => exact sup_step hR hC (l₁ := []) hts hmo
      | _ => simp [isSup] at this

end Supervisor.Sys
