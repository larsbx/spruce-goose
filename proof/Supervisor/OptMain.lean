import Supervisor.OptStart

/-!
# The optimized `main`, from `start` through `collect`

`tools/ast2lean.py --segment` prints `main`'s statements from `let sup = start(…)` through
`let refused = collect(steps, states)` as one term (`CoreOpt.sp0`); the block of `start`
in it is `CoreOpt.sp6`. This file says what the term does with the Logged messages `O` it
receives: which requests it makes, and what it leaves in `steps`, `states` and `refused`.

* `main_start`: its first requests are `start`'s, a SUBMIT for each job, then the spawn;
* `main_gets`: while no END has come, its next request is another Logged message;
* `main_done`: on END it stops, with one step for each message but INIT and END, the
  snapshots of all but END in order, and nothing refused.

The last two assume every message is an accepted one, which `OptWhole.lean` proves of the
running system.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptMain
open GS GooseRt Threads OptRefines OptThreads OptSup OptStart

/-! ## What `main` computes -/

/-- A step of the trace, as `collect` pushes it. -/
def stepV (m : Logged) : V := .tag 0 [.int m.ev.kind, .int m.ev.w, .int m.ev.job, .int (if m.ok then 1 else 0)]

def stepsV (O : List Logged) : List V := (O.filter fun m => m.ev.kind ≠ INIT).map stepV

def statesV (O : List Logged) : List V := O.flatMap fun m => m.v.map .int

/-- `start`'s requests for `J` jobs. -/
def puts (i m : Nat) : List V := (List.range' i m).map fun j : Nat => rqPut 0 (encMsg (submit j))

def reqs (nw : Int) (J : Nat) (pm : Int) : List V :=
  puts 0 J ++ [rqSpawn 7 [.int nw, .int J, .bool true, .int pm]]

/-! ## `start`'s block, with what it leaves -/

/-- One iteration of `start`'s loop, for a job that is an `i32`. -/
def Submits (body : V → Store → Res) : Prop :=
  ∀ {b : Nat} {pre : List V} {σ : Store} {j : Int}, σ BUDGET = .int b → σ LOG = .arr pre → -2147483648 ≤ j →
    j < 2147483648 → ∃ σ', body (.int j) σ = .ok (if b = 0 then .halt else .v .unit, σ') ∧
      σ' LOG = .arr (pre ++ [rqPut 0 (encMsg (submit j))]) ∧ (b ≠ 0 → σ' BUDGET = .int (b - 1 : Nat)) ∧
      ∀ i, (i ≠ 407 ∧ i ≠ LOG ∧ i ≠ BUDGET) → σ' i = σ i

theorem submit_ev (c : Calls) : Submits fun v σ => ev c CoreOpt.sp6_b0 (GS.upd σ 407 v) := by
  intro b pre σ j hb hl h1 h2
  cases b with
  | zero =>
    refine ⟨GS.upd (GS.upd σ 407 (.int j)) LOG (.arr (pre ++ [rqPut 0 (encMsg (submit j))])), ?_, su_eq _ _ _,
      fun h => absurd rfl h, fun i hi => by rw [su_ne _ _ hi.2.1, su_ne _ _ hi.1]⟩
    simp [h1, h2, CoreOpt.sp6_b0, ev, seqS, seqL, seqV, need, ret1, deref, asInt, fits, effect, perform,
      logs, GS.upd, hb, hl, LOG, BUDGET, encMsg, encRec, submit, Core.SUBMIT]
  | succ b =>
    refine ⟨GS.upd (GS.upd (GS.upd σ 407 (.int j)) LOG (.arr (pre ++ [rqPut 0 (encMsg (submit j))]))) BUDGET (.int b),
      ?_, by rw [su_ne _ _ (by simp [LOG, BUDGET]), su_eq], fun _ => by rw [su_eq]; rfl,
      fun i hi => by rw [su_ne _ _ hi.2.2, su_ne _ _ hi.2.1, su_ne _ _ hi.1]⟩
    simp [h1, h2, CoreOpt.sp6_b0, ev, seqS, seqL, seqV, need, ret1, deref, asInt, fits, effect, perform,
      logs, GS.upd, hb, hl, LOG, BUDGET, encMsg, encRec, submit, Core.SUBMIT]

/-- What `start`'s loop may change. -/
def Own (j : Nat) : Prop := (404 ≤ j ∧ j ≤ 407) ∨ j = LOG ∨ j = BUDGET

theorem submits_ev {body : V → Store → Res} (hB : Submits body) :
    ∀ (m i b : Nat) (σ : Store) (pre : List V), i + m ≤ 2147483648 → σ BUDGET = .int b → σ LOG = .arr pre →
      if b < m then ∃ σ', loop body (jobs i m) σ = .ok (.halt, σ') ∧ σ' LOG = .arr (pre ++ puts i (b + 1))
      else ∃ σ', loop body (jobs i m) σ = .ok (.v .unit, σ') ∧ σ' LOG = .arr (pre ++ puts i m) ∧
        σ' BUDGET = .int (b - m : Nat) ∧ ∀ j, (j ≠ 407 ∧ j ≠ LOG ∧ j ≠ BUDGET) → σ' j = σ j
  | 0, i, b, σ, pre, _, hb, hl => by
    simp only [Nat.not_lt_zero, ite_false]
    exact ⟨σ, rfl, by simp [hl, puts], by simp [hb], fun _ _ => rfl⟩
  | m + 1, i, b, σ, pre, hi, hb, hl => by
    obtain ⟨σ1, h1, hL, hB', hF⟩ := hB (j := i) hb hl (by omega) (by omega)
    have hp : ∀ n, puts i (n + 1) = rqPut 0 (encMsg (submit i)) :: puts (i + 1) n := fun n => by
      simp [puts, List.range'_succ]
    rw [show jobs i (m + 1) = .int (i : Int) :: jobs (i + 1) m by simp [jobs, List.range'_succ], loop, h1]
    cases b with
    | zero =>
      simp only [Nat.zero_lt_succ, ite_true]
      exact ⟨_, rfl, by rw [hL, hp]; simp [puts]⟩
    | succ b =>
      have ih := submits_ev hB m (i + 1) b σ1 _ (by omega) (hB' (by omega)) hL
      simp only [Nat.succ_lt_succ_iff, Nat.add_sub_add_right, hp, Nat.succ_ne_zero, ite_false]
      simp only [List.append_assoc, List.singleton_append] at ih
      split at ih
      · rename_i h; simp only [h, ite_true]; exact ih
      · rename_i h; simp only [h, ite_false]
        obtain ⟨σ', h1, h2, h3, h4⟩ := ih
        exact ⟨σ', h1, h2, h3, fun j hj => by rw [h4 j hj, hF j hj]⟩

/-- `start`'s block: stopped among its requests, or done with all of them made. -/
theorem start_ev (c : Calls) (nw pm : Int) {J b : Nat} {σ : Store} (hJ : J ≤ 2147483648) (h0 : σ 400 = .int nw)
    (h1 : σ 401 = .int J) (h2 : σ 402 = .int pm) (hb : σ BUDGET = .int b) (hl : σ LOG = .arr []) :
    if b ≤ J then ∃ σ', ev c CoreOpt.sp6.2 σ = .ok (.halt, σ') ∧ σ' LOG = .arr ((reqs nw J pm).take (b + 1))
    else ∃ σ', ev c CoreOpt.sp6.2 σ = .ok (.v (.int 0), σ') ∧ σ' LOG = .arr (reqs nw J pm) ∧
      σ' BUDGET = .int (b - (J + 1) : Nat) ∧ ∀ j, ¬Own j → σ' j = σ j := by
  let σ2 : Store := GS.upd (GS.upd (GS.upd σ 404 (.int nw)) 405 (.int J)) 406 (.int pm)
  have he : ev c CoreOpt.sp6.2 σ = caught 6 (seqV (loop (fun v σ => ev c CoreOpt.sp6_b0 (GS.upd σ 407 v))
      (jobs 0 J) σ2) fun _ σ => ev c spawnE σ) := by
    have hj : (iota (J : Int)).map V.int = jobs 0 J := by simp [iota, jobs, List.range_eq_range']
    rw [← hj]
    simp only [CoreOpt.sp6, ev, seqS, seqV, need, ret1, bindAll, h0, deref, asInt, bind, Option.bind]
    simp [GS.upd, h1, h2, deref, asInt, σ2]
    rfl
  have hb2 : σ2 BUDGET = .int b := by simp [σ2, GS.upd, BUDGET, hb]
  have hl2 : σ2 LOG = .arr [] := by simp [σ2, GS.upd, LOG, hl]
  have h := submits_ev (body := fun v σ => ev c CoreOpt.sp6_b0 (GS.upd σ 407 v)) (submit_ev c) J 0 b σ2 [] (by omega) hb2 hl2
  have hlen : (puts 0 J).length = J := by simp [puts]
  by_cases hlt : b < J
  · simp only [hlt, ite_true, Nat.le_of_lt hlt] at h ⊢
    obtain ⟨σ', hr, hL⟩ := h
    refine ⟨σ', by rw [he, hr]; rfl, ?_⟩
    rw [hL, reqs, List.take_append_of_le_length (by omega), List.nil_append]
    simp only [puts, ← List.map_take, ← List.range_eq_range', List.take_range,
      Nat.min_eq_left (show b + 1 ≤ J by omega)]
  · simp only [hlt, ite_false] at h
    obtain ⟨σ', hr, hL, hB, hF⟩ := h
    have v4 : σ' 404 = .int nw := by rw [hF _ (by simp [LOG, BUDGET])]; simp [σ2, GS.upd]
    have v5 : σ' 405 = .int J := by rw [hF _ (by simp [LOG, BUDGET])]; simp [σ2, GS.upd]
    have v6 : σ' 406 = .int pm := by rw [hF _ (by simp [LOG, BUDGET])]; simp [σ2, GS.upd]
    have hs : ev c spawnE σ' = perform σ' (rqSpawn 7 [.int nw, .int J, .bool true, .int pm]) fun σ => ret1 σ (.int 0) := by
      simp [spawnE, ev, seqL, seqV, ret1, effect, v4, v5, v6]
    rw [List.nil_append] at hL
    by_cases hJb : b = J
    · subst hJb
      simp only [Nat.le_refl, ite_true]
      refine ⟨GS.upd σ' LOG (.arr (reqs nw b pm)), ?_, ?_⟩
      · rw [he, hr]; simp only [seqV, hs, perform, hB, logs, hL]; simp [caught, reqs]
      · rw [su_eq, List.take_of_length_le (by simp [reqs, hlen])]
    · have hgt : ¬b ≤ J := by omega
      simp only [hgt, ite_false]
      refine ⟨GS.upd (GS.upd σ' LOG (.arr (reqs nw J pm))) BUDGET (.int (b - (J + 1) : Nat)), ?_, ?_, su_eq _ _ _, ?_⟩
      · have h1 : (0 : Int) < (b - J : Nat) := by omega
        have h2 : ((b - J : Nat) : Int) - 1 = (b - (J + 1) : Nat) := by omega
        rw [he, hr]; simp only [seqV, hs, perform, hB, logs, hL, h1, ite_true, h2]; simp [caught, reqs, ret1]
      · rw [su_ne _ _ (by simp [LOG, BUDGET]), su_eq]
      · intro j hj
        simp only [Own, not_or, not_and] at hj
        rw [su_ne _ _ hj.2.2, su_ne _ _ hj.2.1, hF j ⟨by omega, hj.2.1, hj.2.2⟩]
        simp only [σ2]; rw [su_ne _ _ (by omega), su_ne _ _ (by omega), su_ne _ _ (by omega)]

/-! ## `collect`'s loop -/

/-- What `collect`'s loop leaves alone: all but its arrays, its message and element, and the
oracle's slots. -/
def Fr (j : Nat) : Prop := (j < 408 ∨ 415 < j) ∧ j ≠ LOG ∧ j ≠ BUDGET ∧ j ≠ ORC

/-- `collect`'s variables, on the arrays so far. -/
structure CS (xs ys pre : List V) (O : List Logged) (b : Nat) (σ : Store) : Prop where
  r1 : σ 411 = .ref 408 []
  r2 : σ 412 = .ref 409 []
  ref : σ 413 = .int 0
  steps : σ 408 = .arr xs
  states : σ 409 = .arr ys
  orc : σ ORC = .arr (O.map encL)
  bud : σ BUDGET = .int b
  log : σ LOG = .arr pre

/-- `for x in m.v { states.push(x); }` -/
theorem snap_loop (c : Calls) : ∀ (vs : List Int) (ys : List V) (σ : Store), σ 412 = .ref 409 [] → σ 409 = .arr ys →
    ∃ σ', loop (fun v σ => ev c CoreOpt.sp0_b1 (GS.upd σ 415 v)) (vs.map .int) σ = .ok (.v .unit, σ') ∧
      σ' 409 = .arr (ys ++ vs.map .int) ∧ ∀ j, j ≠ 409 → j ≠ 415 → σ' j = σ j
  | [], ys, σ, _, h => ⟨σ, rfl, by simp [h], fun _ _ _ => rfl⟩
  | x :: vs, ys, σ, hr, h => by
    have h1 : ev c CoreOpt.sp0_b1 (GS.upd σ 415 (.int x)) =
        .ok (.v .unit, GS.upd (GS.upd σ 415 (.int x)) 409 (.arr (ys ++ [.int x]))) := by
      simp [CoreOpt.sp0_b1, ev, seqS, seqV, seqP, need, ret1, deref, asArr, getAt, GS.setAt, GS.upd, hr, h]
    obtain ⟨σ', e, h2, h3⟩ := snap_loop c vs (ys ++ [.int x]) (GS.upd (GS.upd σ 415 (.int x)) 409 (.arr (ys ++ [.int x])))
      (by simp [GS.upd, hr]) (su_eq _ _ _)
    refine ⟨σ', by simp only [List.map_cons, loop, h1]; exact e, by simp [h2], fun j a b => ?_⟩
    rw [h3 j a b, su_ne _ _ a, su_ne _ _ b]

/-- An accepted message that is not END: a step unless it is INIT, and its snapshot. -/
theorem msg_ev (c : Calls) {xs ys pre : List V} {m : Logged} {O : List Logged} {b : Nat} {σ : Store}
    (h : CS xs ys pre (m :: O) (b + 1) σ) (hok : m.ok = true) (hk : m.ev.kind ≠ END) :
    ∃ σ', ev c CoreOpt.sp0_b0 σ = .ok (.v .unit, σ') ∧
      CS (xs ++ stepsV [m]) (ys ++ m.v.map .int) (pre ++ [rqGet 1]) O b σ' ∧ ∀ j, Fr j → σ' j = σ j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hk7 : m.ev.kind ≠ 7 := hk
  let σa : Store := GS.upd (GS.upd (GS.upd (GS.upd σ LOG (.arr (pre ++ [rqGet 1]))) BUDGET (.int b)) ORC
    (.arr (O.map encL))) 414 (encL m)
  let σb : Store := if m.ev.kind = -1 then σa else GS.upd σa 408 (.arr (xs ++ [stepV m]))
  obtain ⟨σ', e, s1, s2⟩ := snap_loop c m.v ys σb (by simp only [σb]; split <;> simp [σa, GS.upd, LOG, BUDGET, ORC, h2])
    (by simp only [σb]; split <;> simp [σa, GS.upd, LOG, BUDGET, ORC, h5])
  have he : ev c CoreOpt.sp0_b0 σ = loop (fun v σ => ev c CoreOpt.sp0_b1 (GS.upd σ 415 v)) (m.v.map .int) σb := by
    have hg : effect c (.qget 1) [] σ = .ok (.v (encL m), GS.upd (GS.upd (GS.upd σ LOG (.arr (pre ++ [rqGet 1])))
        BUDGET (.int b)) ORC (.arr (O.map encL))) := by
      have : (0 : Int) < (b : Int) + 1 := by omega
      simp [effect, h6, perform, h7, logs, h8, ret1, this]
    simp only [CoreOpt.sp0_b0, ev, seqS, seqL, seqV, hg, need, bindAll, ret1]
    by_cases hi : m.ev.kind = -1 <;>
      simp [hi, hk7, INIT, σa, σb, encL, encMsg, encRec, ev, seqS, seqL, seqV, seqP, need, ret1, deref, asTag, asBool, asInt,
        asArr, getAt, GS.setAt, bop, GS.upd, hok, h1, h4, stepV, LOG, BUDGET, ORC]
  have hs : ∀ j, j ≠ 409 → j ≠ 415 → j ≠ 408 → σ' j = σa j := fun j a b d => by
    rw [s2 j a b]; simp only [σb]; split
    · rfl
    · exact su_ne _ _ d
  refine ⟨σ', he.trans e, ⟨?_, ?_, ?_, ?_, s1, ?_, ?_, ?_⟩, fun j ⟨hj, hL, hB, hO⟩ => ?_⟩
  case refine_8 =>
    rw [hs j (by omega) (by omega) (by omega)]
    simp only [σa]; rw [su_ne _ _ (by omega), su_ne _ _ hO, su_ne _ _ hB, su_ne _ _ hL]
  · rw [hs _ (by omega) (by omega) (by omega)]; simp [σa, GS.upd, LOG, BUDGET, ORC, h1]
  · rw [hs _ (by omega) (by omega) (by omega)]; simp [σa, GS.upd, LOG, BUDGET, ORC, h2]
  · rw [hs _ (by omega) (by omega) (by omega)]; simp [σa, GS.upd, LOG, BUDGET, ORC, h3]
  · rw [s2 _ (by omega) (by omega)]; simp only [σb]
    by_cases hi : m.ev.kind = -1
    · simp [hi, stepsV, INIT, σa, GS.upd, LOG, BUDGET, ORC, h4]
    · simp [hi, stepsV, INIT, GS.upd]
  · rw [hs _ (by simp [ORC]) (by simp [ORC]) (by simp [ORC])]; simp [σa, GS.upd, ORC]
  · rw [hs _ (by simp [BUDGET]) (by simp [BUDGET]) (by simp [BUDGET])]; simp [σa, GS.upd, ORC, BUDGET]
  · rw [hs _ (by simp [LOG]) (by simp [LOG]) (by simp [LOG])]; simp [σa, GS.upd, ORC, BUDGET, LOG]

/-- No message left: the next request is another. -/
theorem wait_ev (c : Calls) {xs ys pre : List V} {b : Nat} {σ : Store} (h : CS xs ys pre [] b σ) :
    ∃ σ', ev c CoreOpt.sp0_b0 σ = .ok (.halt, σ') ∧ σ' LOG = .arr (pre ++ [rqGet 1]) := by
  refine ⟨GS.upd σ LOG (.arr (pre ++ [rqGet 1])), ?_, su_eq _ _ _⟩
  simp [CoreOpt.sp0_b0, ev, seqS, seqL, seqV, effect, h.orc, logs, h.log]

/-- END: `collect` returns the count of refusals. -/
theorem end_ev (c : Calls) {xs ys pre : List V} {m : Logged} {O : List Logged} {b : Nat} {σ : Store}
    (h : CS xs ys pre (m :: O) (b + 1) σ) (hk : m.ev.kind = END) :
    ∃ σ', ev c CoreOpt.sp0_b0 σ = .ok (.ret 35 (.int 0), σ') ∧ σ' 408 = .arr xs ∧ σ' 409 = .arr ys ∧
      σ' LOG = .arr (pre ++ [rqGet 1]) ∧ σ' BUDGET = .int b ∧ ∀ j, Fr j → σ' j = σ j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hk7 : m.ev.kind = 7 := hk
  have hb : (0 : Int) < (b : Int) + 1 := by omega
  refine ⟨GS.upd (GS.upd (GS.upd (GS.upd σ LOG (.arr (pre ++ [rqGet 1]))) BUDGET (.int b)) ORC (.arr (O.map encL)))
    414 (encL m), ?_, by simp [GS.upd, LOG, BUDGET, ORC, h4], by simp [GS.upd, LOG, BUDGET, ORC, h5],
    by simp [GS.upd, LOG, BUDGET, ORC], by simp [GS.upd, LOG, BUDGET, ORC],
    fun j ⟨hj, hL, hB, hO⟩ => by rw [su_ne _ _ (by omega), su_ne _ _ hO, su_ne _ _ hB, su_ne _ _ hL]⟩
  simp [CoreOpt.sp0_b0, ev, seqS, seqL, seqV, effect, h6, perform, h7, hb, logs, h8, ret1, need, bindAll, encL, encMsg,
    encRec, deref, asTag, asBool, bop, GS.upd, hk7, h3, LOG, BUDGET, ORC]

theorem steps_app (O O' : List Logged) : stepsV (O ++ O') = stepsV O ++ stepsV O' := by simp [stepsV]

/-- `collect`'s loop with budget for the messages there are and `x` more: with no END it stops
at the request for the next message, with END last it returns, having changed only its own. -/
theorem drain {body : Store → Res}
    (hM : ∀ {xs ys pre m O b σ}, CS xs ys pre (m :: O) (b + 1) σ → m.ok = true → m.ev.kind ≠ END →
      ∃ σ', body σ = .ok (.v .unit, σ') ∧ CS (xs ++ stepsV [m]) (ys ++ m.v.map .int) (pre ++ [rqGet 1]) O b σ' ∧
        ∀ j, Fr j → σ' j = σ j)
    (hW : ∀ {xs ys pre b σ}, CS xs ys pre [] b σ → ∃ σ', body σ = .ok (.halt, σ') ∧ σ' LOG = .arr (pre ++ [rqGet 1]))
    (hE : ∀ {xs ys pre m O b σ}, CS xs ys pre (m :: O) (b + 1) σ → m.ev.kind = END →
      ∃ σ', body σ = .ok (.ret 35 (.int 0), σ') ∧ σ' 408 = .arr xs ∧ σ' 409 = .arr ys ∧
        σ' LOG = .arr (pre ++ [rqGet 1]) ∧ σ' BUDGET = .int b ∧ ∀ j, Fr j → σ' j = σ j) (x : Nat) :
    ∀ (O : List Logged) (F : Nat) (xs ys pre : List V) (σ : Store), O.length < F → (∀ m ∈ O, m.ok = true) →
      (∀ m ∈ O, m.ev.kind ≠ END) →
      (CS xs ys pre O (O.length + x) σ →
        ∃ σ', loopF body F σ = .ok (.halt, σ') ∧ σ' LOG = .arr (pre ++ List.replicate (O.length + 1) (rqGet 1))) ∧
      ∀ e : Logged, e.ev.kind = END → CS xs ys pre (O ++ [e]) (O.length + 1 + x) σ →
        ∃ σ', loopF body F σ = .ok (.ret 35 (.int 0), σ') ∧ σ' 408 = .arr (xs ++ stepsV O) ∧
          σ' 409 = .arr (ys ++ statesV O) ∧ σ' LOG = .arr (pre ++ List.replicate (O.length + 1) (rqGet 1)) ∧
          σ' BUDGET = .int x ∧ ∀ j, Fr j → σ' j = σ j
  | [], F + 1, xs, ys, pre, σ, _, _, _ => by
    constructor
    · intro h
      obtain ⟨σ', h1, h2⟩ := hW h
      exact ⟨σ', by rw [loopF_s, h1], by simpa using h2⟩
    · intro e he h
      obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := hE (by simpa [Nat.add_comm] using h) he
      exact ⟨σ', by rw [loopF_s, h1], by simpa [stepsV] using h2, by simpa [statesV] using h3, by simpa using h4,
        h5, h6⟩
  | m :: O, F + 1, xs, ys, pre, σ, hF, ho, hk => by
    have ih := fun xs ys pre σ => drain hM hW hE x O F xs ys pre σ (by simpa using hF)
      (fun x hx => ho x (by simp [hx])) (fun x hx => hk x (by simp [hx]))
    constructor
    · intro h
      obtain ⟨σ1, h1, hc, -⟩ := hM (by simpa [Nat.add_right_comm] using h) (ho m (by simp)) (hk m (by simp))
      obtain ⟨σ', h2, h3⟩ := (ih _ _ _ _).1 hc
      exact ⟨σ', by rw [loopF_s, h1]; exact h2, by rw [h3]; simp [List.replicate_succ]⟩
    · intro e he h
      obtain ⟨σ1, h1, hc, f1⟩ := hM (by simpa [Nat.add_right_comm] using h) (ho m (by simp)) (hk m (by simp))
      obtain ⟨σ', h2, h3, h4, h5, h6, f2⟩ := (ih _ _ _ _).2 e he (by simpa [Nat.add_right_comm] using hc)
      refine ⟨σ', by rw [loopF_s, h1]; exact h2, ?_, ?_, by rw [h5]; simp [List.replicate_succ], h6,
        fun j hj => (f2 j hj).trans (f1 j hj)⟩
      · rw [h3, show m :: O = [m] ++ O from rfl, steps_app]; simp
      · rw [h4]; simp [statesV]

/-! ## The whole segment -/

/-- `collect`'s block, as `main` declares `refused` by it. -/
def collectE : E := .inl 35 (.blk [(.decl [411] (.addr (.var 408))), (.decl [412] (.addr (.var 409))),
  (.decl [413] (.lit (.int (0 : Int))))] (.loopE CoreOpt.sp0_b0))

/-- What `main` does once `start` has returned. -/
def after (c : Calls) (v : V) (σ : Store) : Res :=
  seqV (ev c collectE (GS.upd (GS.upd (GS.upd σ 403 v) 408 (.arr [])) 409 (.arr []))) fun v σ => ret1 (GS.upd σ 410 v) .unit

theorem sp0_ev (c : Calls) (σ : Store) : ev c CoreOpt.sp0.2 σ = seqV (ev c CoreOpt.sp6.2 σ) (after c) := by
  rw [show CoreOpt.sp0.2 = .blk [.decl [403] CoreOpt.sp6.2, .decl [408] (.arrLit []), .decl [409] (.arrLit []),
    .decl [410] collectE] (.lit .unit) from rfl]
  simp only [ev, seqS]
  generalize ev c CoreOpt.sp6.2 σ = r
  rcases r with f | ⟨o, σ'⟩
  · rfl
  · cases o <;> simp only [seqV, need, bindAll, after, seqL, ret1]
    generalize ev c collectE _ = r
    rcases r with f | ⟨o, σ'⟩
    · rfl
    · cases o <;> rfl

theorem collect_ev (c : Calls) (σ : Store) {F : Nat} (hF : σ FUEL = .int F) (h1 : σ 408 = .arr [])
    (h2 : σ 409 = .arr []) : ev c collectE σ = caught 35 (loopF (ev c CoreOpt.sp0_b0) F
      (GS.upd (GS.upd (GS.upd σ 411 (.ref 408 [])) 412 (.ref 409 [])) 413 (.int 0))) := by
  simp [collectE, ev, seqS, seqV, seqP, need, ret1, bindAll, GS.upd, FUEL, hF, deref, asInt, h1, h2]
  rfl

theorem mainRun_eq (n : Nat) (nw nj pm : Int) (O : List Logged) (b F : Nat) :
    mainRun n [.int nw, .int nj, .int pm] O b F = some (ev (calls CoreOpt.prog n) CoreOpt.sp0.2
      (GS.upd (GS.upd (GS.upd (σm O b F) 400 (.int nw)) 401 (.int nj)) 402 (.int pm))) := by
  simp only [mainRun, show CoreOpt.prog 0 = some CoreOpt.sp0 from rfl]
  rfl

/-- What `main` shows: its requests, and how it ends. -/
def mainObs (n : Nat) (args : List V) (O : List Logged) (b F : Nat) : Option (List V × Fin) :=
  (mainRun n args O b F).bind obsR

section
variable {n F : Nat} {nw pm : Int} {J : Nat}

/-- **First, `start`'s requests**, whatever is queued. -/
theorem main_start (hJ : J ≤ 2147483648) (O : List Logged) {b : Nat} (hb : b ≤ J) :
    mainObs n [.int nw, .int J, .int pm] O b F = some ((reqs nw J pm).take (b + 1), .halt) := by
  have h := start_ev (calls CoreOpt.prog n) nw pm (b := b) (J := J)
    (σ := GS.upd (GS.upd (GS.upd (σm O b F) 400 (.int nw)) 401 (.int J)) 402 (.int pm)) hJ
    (by simp [GS.upd]) (by simp [GS.upd]) (by simp [GS.upd])
    (by simp [GS.upd, σm, σ0, BUDGET, LOG, ORC]) (by simp [GS.upd, σm, σ0, LOG, ORC])
  simp only [hb, ite_true] at h
  obtain ⟨σ', h1, h2⟩ := h
  rw [mainObs, mainRun_eq, sp0_ev, h1]
  simp [seqV, obsR, h2, asArr]

/-- From any store with `start`'s arguments, budget past its requests, and nothing logged:
after `start`'s requests, `main` is at the head of `collect`'s loop, all but `start`'s and
`collect`'s own variables as they were. -/
theorem seg_loop (c : Calls) (hJ : J ≤ 2147483648) (O : List Logged) {b : Nat} (hb : J < b) {σ : Store}
    (h0 : σ 400 = .int nw) (h1 : σ 401 = .int J) (h2 : σ 402 = .int pm) (hB : σ BUDGET = .int b)
    (hL : σ LOG = .arr []) (hO : σ ORC = .arr (O.map encL)) (hU : σ FUEL = .int F) :
    ∃ σ', ev c CoreOpt.sp0.2 σ = seqV (caught 35 (loopF (ev c CoreOpt.sp0_b0) F σ'))
        (fun v σ => ret1 (GS.upd σ 410 v) .unit) ∧
      CS [] [] (reqs nw J pm) O (b - (J + 1)) σ' ∧ σ' 403 = .int 0 ∧
      ∀ j, ¬Own j → (j < 403 ∨ 413 < j) → σ' j = σ j := by
  have h := start_ev c nw pm (b := b) (J := J) (σ := σ) hJ h0 h1 h2 hB hL
  simp only [show ¬b ≤ J by omega, ite_false] at h
  obtain ⟨σ', e1, e2, e3, e4⟩ := h
  have hO' : σ' ORC = .arr (O.map encL) := by rw [e4 _ (by simp [Own, ORC, LOG, BUDGET])]; exact hO
  have hU' : σ' FUEL = .int F := by rw [e4 _ (by simp [Own, FUEL, LOG, BUDGET])]; exact hU
  refine ⟨_, by rw [sp0_ev, e1]; simp only [seqV, after]; rw [collect_ev _ _ (F := F)
    (by simpa [GS.upd, FUEL] using hU')
    (by simp [GS.upd]) (by simp [GS.upd])], ?_, by simp [GS.upd], fun j hj hr => ?_⟩
  · constructor <;> simp [GS.upd, ORC, LOG, BUDGET] <;> first | exact hO' | exact e3 | exact e2
  · simp only [Own, not_or] at hj
    rw [su_ne _ _ (by omega), su_ne _ _ (by omega), su_ne _ _ (by omega), su_ne _ _ (by omega), su_ne _ _ (by omega),
      su_ne _ _ (by omega), e4 j (by simp only [Own, not_or]; exact hj)]

/-- What `main` from `start` through `collect` leaves alone. -/
def Keep (j : Nat) : Prop := ¬Own j ∧ (j < 403 ∨ 415 < j) ∧ j ≠ ORC

/-- **From any such store, on accepted messages and END**, `main` ends `collect` with a step
for each message but INIT and END, every snapshot, no refusal, `start`'s requests and one
`get` per message logged, the budget past them left, and the rest of the store as it was. -/
theorem seg_done (c : Calls) (hJ : J ≤ 2147483648) {O : List Logged} {e : Logged} (hok : ∀ m ∈ O, m.ok = true)
    (hk : ∀ m ∈ O, m.ev.kind ≠ END) (he : e.ev.kind = END) (hF : O.length < F) (x : Nat) {σ : Store}
    (h0 : σ 400 = .int nw) (h1 : σ 401 = .int J) (h2 : σ 402 = .int pm)
    (hB : σ BUDGET = .int (J + 1 + (O.length + 1) + x)) (hL : σ LOG = .arr [])
    (hO : σ ORC = .arr ((O ++ [e]).map encL)) (hU : σ FUEL = .int F) :
    ∃ σ', ev c CoreOpt.sp0.2 σ = .ok (.v .unit, σ') ∧ σ' 403 = .int 0 ∧
      σ' 408 = .arr (stepsV O) ∧ σ' 409 = .arr (statesV O) ∧ σ' 410 = .int 0 ∧
      σ' LOG = .arr (reqs nw J pm ++ List.replicate (O.length + 1) (rqGet 1)) ∧ σ' BUDGET = .int x ∧
      ∀ j, Keep j → σ' j = σ j := by
  obtain ⟨σ1, e1, c1, s1, f1⟩ := seg_loop c hJ (O ++ [e]) (b := J + 1 + (O.length + 1) + x) (by omega) h0 h1 h2 hB hL hO hU
  rw [show J + 1 + (O.length + 1) + x - (J + 1) = O.length + 1 + x by omega] at c1
  obtain ⟨σ', h3, h4, h5, h6, h7, f2⟩ := (drain (msg_ev _) (wait_ev _) (end_ev _) x O F [] [] _ σ1 hF hok hk).2 e he c1
  refine ⟨GS.upd σ' 410 (.int 0), by rw [e1, h3]; simp [caught, seqV, ret1], ?_, ?_, ?_, su_eq _ _ _, ?_, ?_,
    fun j ⟨hj, hr, hO⟩ => ?_⟩
  · rw [su_ne _ _ (by omega), f2 403 ⟨by omega, by simp [LOG], by simp [BUDGET], by simp [ORC]⟩, s1]
  · rw [su_ne _ _ (by omega), h4]; simp
  · rw [su_ne _ _ (by omega), h5]; simp
  · rw [su_ne _ _ (by simp [LOG]), h6]
  · rw [su_ne _ _ (by simp [BUDGET]), h7]
  · simp only [Own, not_or] at hj
    rw [su_ne _ _ (by omega), f2 j ⟨by omega, hj.2.1, hj.2.2, hO⟩, f1 j (by simp only [Own, not_or]; exact hj) (by omega)]

/-- The store `mainRun` starts from, as `seg_loop` needs it. -/
theorem σm_facts (O : List Logged) (b F : Nat) (nw J pm : Int) :
    let σ := GS.upd (GS.upd (GS.upd (σm O b F) 400 (.int nw)) 401 (.int J)) 402 (.int pm)
    σ 400 = .int nw ∧ σ 401 = .int J ∧ σ 402 = .int pm ∧ σ BUDGET = .int b ∧ σ LOG = .arr [] ∧
      σ ORC = .arr (O.map encL) ∧ σ FUEL = .int F := by
  simp [GS.upd, σm, σ0, BUDGET, LOG, ORC, FUEL]

/-- After `start`'s requests, `main` is at the head of `collect`'s loop. -/
theorem main_loop (hJ : J ≤ 2147483648) (O : List Logged) {b : Nat} (hb : J < b) :
    ∃ σ, mainRun n [.int nw, .int J, .int pm] O b F = some (seqV (caught 35 (loopF
        (ev (calls CoreOpt.prog n) CoreOpt.sp0_b0) F σ)) fun v σ => ret1 (GS.upd σ 410 v) .unit) ∧
      CS [] [] (reqs nw J pm) O (b - (J + 1)) σ := by
  obtain ⟨a0, a1, a2, aB, aL, aO, aU⟩ := σm_facts O b F nw J pm
  obtain ⟨σ, e, h, -, -⟩ := seg_loop (calls CoreOpt.prog n) hJ O hb a0 a1 a2 aB aL aO aU
  exact ⟨σ, by rw [mainRun_eq, e], h⟩

/-- **While no END has come**, the next request is one more message. -/
theorem main_gets (hJ : J ≤ 2147483648) {O : List Logged} (hok : ∀ m ∈ O, m.ok = true)
    (hk : ∀ m ∈ O, m.ev.kind ≠ END) (hF : O.length < F) :
    mainObs n [.int nw, .int J, .int pm] O (J + 1 + O.length) F =
      some (reqs nw J pm ++ List.replicate (O.length + 1) (rqGet 1), .halt) := by
  obtain ⟨σ, h1, h2⟩ := main_loop (n := n) (F := F) (nw := nw) (pm := pm) hJ O (b := J + 1 + O.length) (by omega)
  rw [show J + 1 + O.length - (J + 1) = O.length by omega] at h2
  obtain ⟨σ', h3, h4⟩ := (drain (msg_ev _) (wait_ev _) (end_ev _) 0 O F [] [] _ σ hF hok hk).1 h2
  rw [mainObs, h1, h3]
  simp [caught, seqV, obsR, h4, asArr]

/-- **On END** it is done: a step for each message but INIT and END, every snapshot, and no
refusal. -/
theorem main_done (hJ : J ≤ 2147483648) {O : List Logged} {e : Logged} (hok : ∀ m ∈ O, m.ok = true)
    (hk : ∀ m ∈ O, m.ev.kind ≠ END) (he : e.ev.kind = END) (hF : O.length < F) :
    ∃ σ, mainRun n [.int nw, .int J, .int pm] (O ++ [e]) (J + 1 + (O.length + 1)) F = some (.ok (.v .unit, σ)) ∧
      σ 408 = .arr (stepsV O) ∧ σ 409 = .arr (statesV O) ∧ σ 410 = .int 0 ∧ ∃ l, σ LOG = .arr l := by
  obtain ⟨a0, a1, a2, aB, aL, aO, aU⟩ := σm_facts (O ++ [e]) (J + 1 + (O.length + 1)) F nw J pm
  obtain ⟨σ, e1, -, h1, h2, h3, h4, -⟩ := seg_done (calls CoreOpt.prog n) hJ hok hk he hF 0 a0 a1 a2 (by simpa using aB) aL aO aU
  exact ⟨σ, by rw [mainRun_eq, e1], h1, h2, h3, _, h4⟩

end

end OptMain
