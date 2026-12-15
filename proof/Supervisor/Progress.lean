import Supervisor.Invariant

/-!
# Progress: no reachable state is stuck while work remains

The step-wise half of liveness: whenever a submitted job is not done, some
event is enabled, given at least one worker. With zero workers that fails, and
`stuck_without_workers` exhibits the stuck state, so the hypothesis is needed.
Liveness proper (every job is eventually done under fairness and finitely many
crashes per job) is checked by TLC on fixed instances (`make live`), not here.
-/

namespace Supervisor

theorem apply_dims {e : Ev} {s t : State} (h : apply e s = some t) : t.W = s.W ∧ t.J = s.J := by
  cases e <;> simp only [apply] at h
  all_goals
    repeat' split at h
    all_goals first
      | (have e := Option.some.inj h; exact ⟨by rw [← e], by rw [← e]⟩)
      | cases h

theorem reachable_dims {W J : Nat} {s : State} (h : Reachable W J s) : s.W = W ∧ s.J = J := by
  induction h with
  | init => exact ⟨rfl, rfl⟩
  | step _ _ hs ih => have := apply_dims hs; exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩

theorem reachable_Inv {W J : Nat} {s : State} (h : Reachable W J s) : Inv s := by
  induction h with
  | init => exact init_Inv W J
  | step _ _ hs ih => exact apply_Inv ih hs

theorem count_exists {n : Nat} {p : Nat → Bool} (h : 1 ≤ count n p) : ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [count] at h
  | succ n ih =>
    by_cases hn : p n = true
    · exact ⟨n, by omega, hn⟩
    · simp only [count, hn] at h
      obtain ⟨i, hi, hp⟩ := ih (by simpa using h)
      exact ⟨i, by omega, hp⟩

/-- **Progress.** With at least one worker, a reachable state in which some
submitted job is not done always has an enabled event. -/
theorem progress {W J : Nat} {s : State} (h : Reachable W J s) (hW : 0 < W) {j : Nat}
    (hsub : s.submitted j = true) (hnd : s.done j = false) : ∃ e, (apply e s).isSome := by
  have hI := reachable_Inv h
  have hWs : 0 < s.W := by rw [(reachable_dims h).1]; exact hW
  by_cases hJ : j < s.J
  · cases hr : s.ready j
    · -- not ready, not done, submitted: held by some worker
      have hp := hI.1 j hJ
      rw [hr, hnd, hsub, b2n_f, b2n_t] at hp
      obtain ⟨x, hx, hb⟩ := count_exists (p := fun w => decide (s.slot w = .busy j))
        (show 1 ≤ holders s j by omega)
      exact ⟨.complete x j, by simp [apply, hx, of_decide_eq_true hb]⟩
    · -- ready: worker 0 takes it, or is busy or down and can move anyway
      match h0 : s.slot 0 with
      | .idle => exact ⟨.take 0 j, by simp [apply, hWs, h0, hr]⟩
      | .busy k => exact ⟨.complete 0 k, by simp [apply, hWs, h0]⟩
      | .down => exact ⟨.restart 0, by simp [apply, hWs, h0]⟩
  · have := (hI.2.2.1 j (by omega)).2.2
    simp_all

/-- The worker hypothesis is needed: with no workers, submitting the only job
reaches a state that is stuck with that job pending. -/
theorem stuck_without_workers :
    ∃ s, Reachable 0 1 s ∧ s.submitted 0 = true ∧ s.done 0 = false ∧ ∀ e, apply e s = none := by
  refine ⟨{ init 0 1 with ready := upd (init 0 1).ready 0 true,
                          submitted := upd (init 0 1).submitted 0 true }, ?_, rfl, rfl, ?_⟩
  · exact .step (.submit 0) .init (by simp [apply, init])
  · intro e
    cases e <;> simp [apply, init, upd] <;> omega

end Supervisor
