import Supervisor.Progress

/-!
# Liveness for every instance

Under weak fairness of the supervisor's own events (take, complete, restart) and
finitely many crashes, every submitted job is eventually done, for every number
of workers `W > 0` and jobs `J`. This is the unbounded counterpart of the TLC
check in `spec/liveness.qnt` (fixed instances, per-job crash budgets; a per-job
budget bounds the total, so it is a special case of the hypothesis here).

The argument:
1. while crashes stay `≤ C`, every step strictly decreases
   `3·(C − crashes) + 2·#unsubmitted + #ready + #not-done + #down`;
2. so every execution eventually stutters forever;
3. in that last state, fairness rules out an enabled fair event, and
   `fair_progress` then leaves no submitted job undone.
-/

namespace Supervisor

-- ---- the measure ---------------------------------------------------------------

def phi (s : State) : Nat :=
  2 * count s.J (fun i => !s.submitted i) + count s.J s.ready + count s.J (fun i => !s.done i)
    + downCount s

def measure (C : Nat) (s : State) : Nat := 3 * (C - s.crashes) + phi s

theorem count_set {n x : Nat} (f : Nat → Bool) (v : Bool) (hx : x < n) :
    count n (upd f x v) + b2n (f x) = count n f + b2n v := by
  have := count_upd (p := f) (q := upd f x v) hx (fun i hi => by simp [upd, hi])
  rwa [upd_eq] at this

theorem count_set_not {n x : Nat} (f : Nat → Bool) (v : Bool) (hx : x < n) :
    count n (fun i => !upd f x v i) + b2n (!f x) = count n (fun i => !f i) + b2n (!v) := by
  have := count_upd (p := fun i => !f i) (q := fun i => !upd f x v i) hx (fun i hi => by simp [upd, hi])
  rwa [upd_eq] at this

theorem submit_dec {C : Nat} {s t : State} {j : Nat} (hI : Inv s) (h : apply (.submit j) s = some t) :
    measure C t < measure C s := by
  simp only [apply] at h
  split at h
  · rename_i hg
    have e := Option.some.inj h
    have hJ : t.J = s.J := by rw [← e]
    have hW : t.W = s.W := by rw [← e]
    have hr : t.ready = upd s.ready j true := by rw [← e]
    have hu : t.submitted = upd s.submitted j true := by rw [← e]
    have hd : t.done = s.done := by rw [← e]
    have hsl : t.slot = s.slot := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have hp := hI.1 j hg.1
    rw [hg.2, b2n_f] at hp
    have hrj : s.ready j = false := by revert hp; cases s.ready j <;> simp [b2n]
    have h1 := count_set_not s.submitted true hg.1
    have h2 := count_set s.ready true hg.1
    rw [hg.2] at h1; rw [hrj] at h2
    simp only [Bool.not_false, Bool.not_true, b2n_t, b2n_f] at h1 h2
    unfold measure phi
    rw [hJ, hr, hu, hd, hc, down_same hW hsl]
    omega
  · cases h

theorem take_dec {C : Nat} {s t : State} {w j : Nat} (hI : Inv s) (h : apply (.take w j) s = some t) :
    measure C t < measure C s := by
  simp only [apply] at h
  split at h
  · rename_i hg
    have e := Option.some.inj h
    have hJ : t.J = s.J := by rw [← e]
    have hW : t.W = s.W := by rw [← e]
    have hr : t.ready = upd s.ready j false := by rw [← e]
    have hu : t.submitted = s.submitted := by rw [← e]
    have hd : t.done = s.done := by rw [← e]
    have hsl : t.slot = upd s.slot w (.busy j) := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have hj := ready_in hI hg.2.2
    have h2 := count_set s.ready false hj
    have hdc := down_slot hW hsl hg.1
    rw [hg.2.2, b2n_t, b2n_f] at h2
    rw [hg.2.1, d_idle_down, d_busy_down, b2n_f] at hdc
    unfold measure phi
    rw [hJ, hr, hu, hd, hc]
    omega
  · cases h

theorem complete_dec {C : Nat} {s t : State} {w j : Nat} (hI : Inv s)
    (h : apply (.complete w j) s = some t) : measure C t < measure C s := by
  simp only [apply] at h
  split at h
  · rename_i hg
    obtain ⟨hj, -, -, hdj, -⟩ := held_alone hI hg.1 hg.2
    have e := Option.some.inj h
    have hJ : t.J = s.J := by rw [← e]
    have hW : t.W = s.W := by rw [← e]
    have hr : t.ready = s.ready := by rw [← e]
    have hu : t.submitted = s.submitted := by rw [← e]
    have hd : t.done = upd s.done j true := by rw [← e]
    have hsl : t.slot = upd s.slot w .idle := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have h3 := count_set_not s.done true hj
    have hdc := down_slot hW hsl hg.1
    rw [hdj] at h3
    simp only [Bool.not_false, Bool.not_true, b2n_t, b2n_f] at h3
    rw [hg.2, d_busy_down, d_idle_down, b2n_f] at hdc
    unfold measure phi
    rw [hJ, hr, hu, hd, hc]
    omega
  · cases h

theorem crash_dec {C : Nat} {s t : State} {w : Nat} (hI : Inv s) (hC : t.crashes ≤ C)
    (h : apply (.crash w) s = some t) : measure C t < measure C s := by
  simp only [apply] at h
  split at h
  · rename_i j hbusy
    split at h
    · rename_i hw
      obtain ⟨hj, -, hrj, -, -⟩ := held_alone hI hw hbusy
      have e := Option.some.inj h
      have hJ : t.J = s.J := by rw [← e]
      have hW : t.W = s.W := by rw [← e]
      have hr : t.ready = upd s.ready j true := by rw [← e]
      have hu : t.submitted = s.submitted := by rw [← e]
      have hd : t.done = s.done := by rw [← e]
      have hsl : t.slot = upd s.slot w .down := by rw [← e]
      have hc : t.crashes = s.crashes + 1 := by rw [← e]
      have h2 := count_set s.ready true hj
      have hdc := down_slot hW hsl hw
      rw [hrj, b2n_t, b2n_f] at h2
      rw [hbusy, d_busy_down, d_down_down, b2n_f, b2n_t] at hdc
      unfold measure phi
      rw [hJ, hr, hu, hd, hc]
      rw [hc] at hC
      omega
    · cases h
  · cases h

theorem restart_dec {C : Nat} {s t : State} {w : Nat} (h : apply (.restart w) s = some t) :
    measure C t < measure C s := by
  simp only [apply] at h
  split at h
  · rename_i hg
    have e := Option.some.inj h
    have hJ : t.J = s.J := by rw [← e]
    have hW : t.W = s.W := by rw [← e]
    have hr : t.ready = s.ready := by rw [← e]
    have hu : t.submitted = s.submitted := by rw [← e]
    have hd : t.done = s.done := by rw [← e]
    have hsl : t.slot = upd s.slot w .idle := by rw [← e]
    have hc : t.crashes = s.crashes := by rw [← e]
    have hdc := down_slot hW hsl hg.1
    rw [hg.2, d_down_down, d_idle_down, b2n_t, b2n_f] at hdc
    unfold measure phi
    rw [hJ, hr, hu, hd, hc]
    omega
  · cases h

/-- Every step strictly decreases the measure while crashes stay within `C`. -/
theorem apply_dec {C : Nat} {e : Ev} {s t : State} (hI : Inv s) (hC : t.crashes ≤ C)
    (h : apply e s = some t) : measure C t < measure C s := by
  cases e with
  | submit j => exact submit_dec hI h
  | take w j => exact take_dec hI h
  | complete w j => exact complete_dec hI h
  | crash w => exact crash_dec hI hC h
  | restart w => exact restart_dec h

-- ---- fair events --------------------------------------------------------------

/-- The supervisor's own events, the ones the shell must not postpone forever.
Submit (the client) and crash (the environment) carry no fairness. -/
def fair : Ev → Bool
  | .take .. | .complete .. | .restart _ => true
  | .submit _ | .crash _ => false

/-- `progress`, sharpened: the enabled event can always be a fair one. -/
theorem fair_progress {W J : Nat} {s : State} (h : Reachable W J s) (hW : 0 < W) {j : Nat}
    (hsub : s.submitted j = true) (hnd : s.done j = false) :
    ∃ e, fair e = true ∧ (apply e s).isSome := by
  have hI := reachable_Inv h
  have hWs : 0 < s.W := by rw [(reachable_dims h).1]; exact hW
  by_cases hJ : j < s.J
  · cases hr : s.ready j
    · have hp := hI.1 j hJ
      rw [hr, hnd, hsub, b2n_f, b2n_t] at hp
      obtain ⟨x, hx, hb⟩ := count_exists (p := fun w => decide (s.slot w = .busy j))
        (show 1 ≤ holders s j by omega)
      exact ⟨.complete x j, rfl, by simp [apply, hx, of_decide_eq_true hb]⟩
    · match h0 : s.slot 0 with
      | .idle => exact ⟨.take 0 j, rfl, by simp [apply, hWs, h0, hr]⟩
      | .busy k => exact ⟨.complete 0 k, rfl, by simp [apply, hWs, h0]⟩
      | .down => exact ⟨.restart 0, rfl, by simp [apply, hWs, h0]⟩
  · have := (hI.2.2.1 j (by omega)).2.2
    simp_all

/-- A fair event always changes the state, so a stuttering step is not one. -/
theorem fair_moves {e : Ev} {s t : State} (hf : fair e = true) (h : apply e s = some t) : t ≠ s := by
  intro heq
  subst heq
  cases e with
  | take w j =>
    simp only [apply] at h; split at h
    · rename_i hg
      have := congrArg (fun u => u.slot w) (Option.some.inj h)
      simp [upd, hg.2.1] at this
    · cases h
  | complete w j =>
    simp only [apply] at h; split at h
    · rename_i hg
      have := congrArg (fun u => u.slot w) (Option.some.inj h)
      simp [upd, hg.2] at this
    · cases h
  | restart w =>
    simp only [apply] at h; split at h
    · rename_i hg
      have := congrArg (fun u => u.slot w) (Option.some.inj h)
      simp [upd, hg.2] at this
    · cases h
  | submit _ | crash _ => simp [fair] at hf

theorem apply_submitted {e : Ev} {s t : State} {j : Nat} (h : apply e s = some t)
    (hs : s.submitted j = true) : t.submitted j = true := by
  cases e <;> simp only [apply] at h
  all_goals
    repeat' split at h
    all_goals first
      | (have e := Option.some.inj h; rw [← e]; simp [upd, hs])
      | cases h

theorem apply_done {e : Ev} {s t : State} {j : Nat} (h : apply e s = some t)
    (hs : s.done j = true) : t.done j = true := by
  cases e <;> simp only [apply] at h
  all_goals
    repeat' split at h
    all_goals first
      | (have e := Option.some.inj h; rw [← e]; simp [upd, hs])
      | cases h

-- ---- executions -----------------------------------------------------------------

/-- An execution: starts in `init`, and each step is an event or a stutter. -/
structure Exec (W J : Nat) where
  σ : Nat → State
  start : σ 0 = init W J
  next : ∀ n, σ (n + 1) = σ n ∨ ∃ e, apply e (σ n) = some (σ (n + 1))

/-- Weak fairness of one event: if it stays enabled from some point on, it is
eventually taken. -/
def Exec.WF {W J : Nat} (x : Exec W J) (e : Ev) : Prop :=
  ∀ N, (∀ n, N ≤ n → (apply e (x.σ n)).isSome) → ∃ n, N ≤ n ∧ apply e (x.σ n) = some (x.σ (n + 1))

theorem Exec.reachable {W J : Nat} (x : Exec W J) (n : Nat) : Reachable W J (x.σ n) := by
  induction n with
  | zero => rw [x.start]; exact .init
  | succ n ih =>
    rcases x.next n with h | ⟨e, h⟩
    · rw [h]; exact ih
    · exact .step e ih h

theorem Exec.forward {W J : Nat} (x : Exec W J) (P : State → Prop)
    (hP : ∀ {e s t}, apply e s = some t → P s → P t) {n : Nat} (h : P (x.σ n)) :
    ∀ d, P (x.σ (n + d)) := by
  intro d
  induction d with
  | zero => exact h
  | succ d ih =>
    rcases x.next (n + d) with h' | ⟨e, h'⟩
    · rw [← Nat.add_assoc, h']; exact ih
    · rw [← Nat.add_assoc]; exact hP h' ih

/-- With finitely many crashes, every execution eventually stutters forever. -/
theorem Exec.quiesces {W J : Nat} (x : Exec W J) {C : Nat} (hC : ∀ n, (x.σ n).crashes ≤ C) :
    ∃ N, ∀ n, N ≤ n → x.σ (n + 1) = x.σ n := by
  have mono : ∀ n, measure C (x.σ (n + 1)) ≤ measure C (x.σ n) := fun n => by
    rcases x.next n with h | ⟨e, h⟩
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_of_lt (apply_dec (reachable_Inv (x.reachable n)) (hC (n + 1)) h)
  have mono' : ∀ k d, measure C (x.σ (k + d)) ≤ measure C (x.σ k) := fun k d => by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (mono (k + d)) ih
  suffices ∀ m k, measure C (x.σ k) = m → ∃ N, ∀ n, N ≤ n → x.σ (n + 1) = x.σ n from
    this _ 0 rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hk
    by_cases hall : ∀ n, k ≤ n → x.σ (n + 1) = x.σ n
    · exact ⟨k, hall⟩
    · obtain ⟨n, hn⟩ := Classical.not_forall.mp hall
      have hkn : k ≤ n := Classical.byContradiction fun h => hn fun h' => absurd h' h
      have hne : x.σ (n + 1) ≠ x.σ n := fun h => hn fun _ => h
      rcases x.next n with h | ⟨e, h⟩
      · exact absurd h hne
      · have hlt := apply_dec (reachable_Inv (x.reachable n)) (hC (n + 1)) h
        have hle := mono' k (n - k)
        rw [Nat.add_sub_cancel' hkn] at hle
        exact ih _ (by omega) (n + 1) rfl

/-- **Liveness.** With at least one worker, finitely many crashes, and weak
fairness of take, complete and restart, every submitted job is eventually done. -/
theorem liveness {W J : Nat} (x : Exec W J) (hW : 0 < W) {C : Nat}
    (hC : ∀ n, (x.σ n).crashes ≤ C) (hwf : ∀ e, fair e = true → x.WF e)
    {n j : Nat} (hs : (x.σ n).submitted j = true) : ∃ m, n ≤ m ∧ (x.σ m).done j = true := by
  obtain ⟨N, hN⟩ := x.quiesces hC
  have const : ∀ d, x.σ (n + N + d) = x.σ (n + N) := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, hN _ (by omega), ih]
  have hsm : (x.σ (n + N)).submitted j = true := x.forward _ apply_submitted hs N
  cases hd : (x.σ (n + N)).done j
  · obtain ⟨e, hf, hen⟩ := fair_progress (x.reachable (n + N)) hW hsm hd
    obtain ⟨k, hk, hstep⟩ := hwf e hf (n + N) fun k hk => by
      rw [← Nat.add_sub_cancel' hk, const]; exact hen
    have hk1 : x.σ (k + 1) = x.σ k := hN k (by omega)
    rw [hk1] at hstep
    exact absurd rfl (fair_moves hf hstep)
  · exact ⟨n + N, by omega, hd⟩

-- ---- each hypothesis is needed ---------------------------------------------------

/-- The state after submitting the only job, with nothing else happening. -/
def submitted1 : State :=
  { init 1 1 with ready := upd (init 1 1).ready 0 true, submitted := upd (init 1 1).submitted 0 true }

/-- Without fairness: submit, then stutter forever. No crashes, job never done. -/
theorem stall_without_fairness :
    ∃ x : Exec 1 1, (∀ n, (x.σ n).crashes ≤ 0) ∧ (x.σ 1).submitted 0 = true ∧
      ∀ m, (x.σ m).done 0 = false := by
  refine ⟨⟨fun n => if n = 0 then init 1 1 else submitted1, rfl, fun n => ?_⟩, ?_, rfl, ?_⟩
  · cases n with
    | zero => exact .inr ⟨.submit 0, by simp [apply, init, submitted1]⟩
    | succ n => exact .inl (by simp)
  · intro n; by_cases h : n = 0 <;> simp [h, init, submitted1]
  · intro m; by_cases h : m = 0 <;> simp [h, init, submitted1]

/-- Phase `p` (0 ready, 1 running, 2 down with the job requeued) of round `k` of take, crash, restart. -/
def cyc (k p : Nat) : State where
  W := 1
  J := 1
  ready := fun i => decide (i = 0 ∧ p ≠ 1)
  slot := fun i => if i = 0 then (if p = 0 then .idle else if p = 1 then .busy 0 else .down) else .idle
  done := fun _ => false
  submitted := fun i => decide (i = 0)
  crashes := k + (if p = 2 then 1 else 0)
  restarts := k

theorem state_eq {s t : State} (hW : s.W = t.W) (hJ : s.J = t.J) (hr : ∀ i, s.ready i = t.ready i)
    (hs : ∀ i, s.slot i = t.slot i) (hd : ∀ i, s.done i = t.done i)
    (hu : ∀ i, s.submitted i = t.submitted i) (hc : s.crashes = t.crashes)
    (hre : s.restarts = t.restarts) : s = t := by
  cases s; cases t
  simp only [State.mk.injEq]
  exact ⟨hW, hJ, funext hr, funext hs, funext hd, funext hu, hc, hre⟩

theorem cyc_eq {s : State} (k p : Nat) (hW : s.W = 1) (hJ : s.J = 1)
    (hr : ∀ i, s.ready i = decide (i = 0 ∧ p ≠ 1))
    (hs : ∀ i, s.slot i = if i = 0 then (if p = 0 then .idle else if p = 1 then .busy 0 else .down) else .idle)
    (hd : ∀ i, s.done i = false) (hu : ∀ i, s.submitted i = decide (i = 0))
    (hc : s.crashes = k + (if p = 2 then 1 else 0)) (hre : s.restarts = k) : s = cyc k p :=
  state_eq hW hJ hr hs hd hu hc hre

theorem cyc_submit : apply (.submit 0) (init 1 1) = some (cyc 0 0) := by
  simp only [apply, init]
  split
  · refine congrArg some (cyc_eq 0 0 rfl rfl ?_ ?_ ?_ ?_ rfl rfl) <;> intro i <;>
      by_cases hi : i = 0 <;> simp [upd, hi]
  · rename_i h; exact absurd (by decide) h

theorem cyc_take (k : Nat) : apply (.take 0 0) (cyc k 0) = some (cyc k 1) := by
  simp only [apply]
  split
  · refine congrArg some (cyc_eq k 1 rfl rfl ?_ ?_ ?_ ?_ (by simp [cyc]) rfl) <;> intro i <;>
      by_cases hi : i = 0 <;> simp [cyc, upd, hi]
  · rename_i h; exact absurd (by simp [cyc]) h

theorem cyc_crash (k : Nat) : apply (.crash 0) (cyc k 1) = some (cyc k 2) := by
  have h : (cyc k 1).slot 0 = .busy 0 := rfl
  simp only [apply, h]
  split
  · refine congrArg some (cyc_eq k 2 rfl rfl ?_ ?_ ?_ ?_ (by simp [cyc]) rfl) <;> intro i <;>
      by_cases hi : i = 0 <;> simp [cyc, upd, hi]
  · rename_i h; exact absurd (by simp [cyc]) h

theorem cyc_restart (k : Nat) : apply (.restart 0) (cyc k 2) = some (cyc (k + 1) 0) := by
  simp only [apply]
  split
  · refine congrArg some (cyc_eq (k + 1) 0 rfl rfl ?_ ?_ ?_ ?_ (by simp [cyc]) rfl) <;> intro i <;>
      by_cases hi : i = 0 <;> simp [cyc, upd, hi]
  · rename_i h; exact absurd (by simp [cyc]) h

/-- Without a crash bound: one worker takes, crashes and restarts forever. -/
def livelock : Exec 1 1 where
  σ := fun n => match n with
    | 0 => init 1 1
    | n + 1 => cyc (n / 3) (n % 3)
  start := rfl
  next := fun n => .inr (match n with
    | 0 => ⟨.submit 0, cyc_submit⟩
    | n + 1 => by
        show ∃ e, apply e (cyc (n / 3) (n % 3)) = some (cyc ((n + 1) / 3) ((n + 1) % 3))
        have h3 : n % 3 < 3 := Nat.mod_lt _ (by omega)
        by_cases h0 : n % 3 = 0
        · rw [h0, show (n + 1) / 3 = n / 3 by omega, show (n + 1) % 3 = 1 by omega]
          exact ⟨_, cyc_take _⟩
        · by_cases h1 : n % 3 = 1
          · rw [h1, show (n + 1) / 3 = n / 3 by omega, show (n + 1) % 3 = 2 by omega]
            exact ⟨_, cyc_crash _⟩
          · rw [show n % 3 = 2 by omega, show (n + 1) / 3 = n / 3 + 1 by omega,
              show (n + 1) % 3 = 0 by omega]
            exact ⟨_, cyc_restart _⟩)

theorem livelock_at (k p : Nat) (hp : p < 3) : livelock.σ (3 * k + p + 1) = cyc k p := by
  show cyc ((3 * k + p) / 3) ((3 * k + p) % 3) = cyc k p
  rw [show (3 * k + p) / 3 = k by omega, show (3 * k + p) % 3 = p by omega]

/-- The livelock is weakly fair: no fair event stays enabled through a round. -/
theorem livelock_fair : ∀ e, fair e = true → livelock.WF e := by
  intro e hf N hen
  exfalso
  have off : ∀ p, p < 3 → (apply e (cyc N p)).isSome = false → False := fun p hp h => by
    have := hen (3 * N + p + 1) (by omega)
    rw [livelock_at N p hp, h] at this
    cases this
  cases e with
  | take w j =>
    exact off 1 (by omega) (by simp only [apply, cyc]; split <;> simp_all)
  | complete w j =>
    exact off 0 (by omega) (by simp only [apply, cyc]; split <;> simp_all)
  | restart w =>
    exact off 0 (by omega) (by simp only [apply, cyc]; split <;> simp_all)
  | submit _ | crash _ => simp [fair] at hf

theorem livelock_never_done : ∀ m, (livelock.σ m).done 0 = false := by
  intro m; cases m <;> rfl

/-- Without finitely many crashes, a weakly fair execution can keep a submitted
job from ever being done. -/
theorem livelock_without_crash_bound :
    ∃ x : Exec 1 1, (∀ e, fair e = true → x.WF e) ∧ (x.σ 1).submitted 0 = true ∧
      ∀ m, (x.σ m).done 0 = false :=
  ⟨livelock, livelock_fair, rfl, livelock_never_done⟩

end Supervisor
