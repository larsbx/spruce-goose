import Supervisor.OptMain
import Supervisor.OptSystem

/-!
# The live system with `main` draining the Logged queue

`OptSystem` starts at the block of `start` and leaves the Logged queue to grow. Here the
entry thread is `main` from `start` through `collect`, as the optimizer left it: it queues
the jobs, spawns the supervisor, then takes Logged messages until END, while the other
threads run. It ends with the arrays that `main` writes to the trace.

`main` receives a different kind of message from the other threads, so it is a second kind
of thread; both read a request off the tree in the same way (`OptSystem.nextAct`).

The proof relates each state to one of `OptSystem`'s in which nobody has taken the messages
`main` has (`W`). A step of `main` in `collect` is no step there, but shortens the queue; every
other step is the same step. So the `opt_*` theorems apply, and none of them is proved again.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptWhole
open GS GooseRt GooseLift Threads OptRefines OptThreads OptSup OptStart OptMain OptSystem Supervisor
  Supervisor.CoreRefines Supervisor.Live Supervisor.Sys

/-! ## The program -/

/-- `main`, on `args`, having received `O` and made `k` requests; or another thread. -/
inductive WSt where
  | main (args : List V) (O : List Logged) (k : Nat)
  | thr (o : OSt)

def Act.map {σ τ M : Type} (f : σ → τ) : Act σ M → Act τ M
  | .next s => .next (f s)
  | .put m s => .put m (f s)
  | .get q k => .get q fun m => (k m).map f
  | .spawn t s => .spawn (f t) (f s)
  | .exit => .exit

/-- `main` on receiving a message: it takes only a `Logged`. -/
def gotL (args : List V) (O : List Logged) (k : Nat) : Msg → Option WSt
  | .Logged m => some (.main args (O ++ [m]) k)
  | _ => none

def wprog (d : Nat) (φ : Nat → Nat) : WSt → Option (Act WSt Msg)
  | .main args O k => nextAct .thr (mainObs (d + 2) args O k (φ k)) k (.main args O (k + 1)) (gotL args O (k + 1))
  | .thr o => (oprog d φ o).map (Act.map .thr)

abbrev WSys := Proc WSt Msg

def WStep (d : Nat) (φ : Nat → Nat) (p p' : WSys) : Prop := Run (wprog d φ) Msg.q p p'

/-- `main` at `let sup = start(nw, nj, pm)`; nothing else is queued or running. -/
def wsys0 (nw nj pm : Int) : WSys :=
  { threads := [.main [.int nw, .int nj, .int pm] [] 0], queues := fun _ => [], aborted := false }

def WReach (d : Nat) (φ : Nat → Nat) (nw nj pm : Int) : WSys → Prop := Reach (wprog d φ) Msg.q (wsys0 nw nj pm)

/-! ## What `main` has received -/

/-- Accepted messages, none of them END. -/
def Open (O : List Logged) : Prop := (∀ m ∈ O, m.ok = true) ∧ ∀ m ∈ O, m.ev.kind ≠ END

/-- Accepted messages up to END. -/
def Ended (O : List Logged) : Prop := ∃ O' e, O = O' ++ [e] ∧ Open O' ∧ e.ev.kind = END

theorem Open.snoc {O : List Logged} {m : Logged} (h : Open O) (hm : m.ok = true) :
    Open (O ++ [m]) ∨ Ended (O ++ [m]) := by
  by_cases hk : m.ev.kind = END
  · exact Or.inr ⟨O, m, rfl, h, hk⟩
  · refine Or.inl ⟨?_, ?_⟩ <;> intro x hx <;> rcases List.mem_append.mp hx with hx | hx
    · exact h.1 x hx
    · simp only [List.mem_singleton] at hx; exact hx ▸ hm
    · exact h.2 x hx
    · simp only [List.mem_singleton] at hx; exact hx ▸ hk

theorem logged_inj {L L' : List Logged} (h : L.map Msg.Logged = L'.map .Logged) : L = L' :=
  (List.map_inj_right fun _ _ h => by cases h; rfl).mp h

/-! ## The actions of `main`, and of `start` alone -/

section
variable {d : Nat} {φ : Nat → Nat} {nw pm : Int} {J : Nat}

/-- `main`'s arguments. -/
abbrev margs (nw : Int) (J : Nat) (pm : Int) : List V := [.int nw, .int J, .int pm]

theorem puts_len (J : Nat) : (puts 0 J).length = J := by simp [puts]

theorem reqs_put {k : Nat} (h : k < J) : ((reqs nw J pm).take (k + 1)).drop k = [rqPut 0 (encMsg (submit k))] := by
  have hl : k < (reqs nw J pm).length := by simp [reqs, puts_len]; omega
  rw [List.take_succ_eq_append_getElem hl, List.drop_left' (by simp; omega)]
  simp [reqs, List.getElem_append_left (show k < (puts 0 J).length by rw [puts_len]; exact h)]
  simp [puts]

theorem reqs_spawn : ((reqs nw J pm).take (J + 1)).drop J = [rqSpawn 7 [.int nw, .int J, .bool true, .int pm]] := by
  rw [List.take_of_length_le (by simp [reqs, puts_len]), reqs, List.drop_left' (puts_len J)]

/-- What `start` alone shows. -/
theorem start_oobs (hJ : J ≤ 2147483648) (n b F : Nat) : oobs n 6 (margs nw J pm) [] b F =
    if b ≤ J then some ((reqs nw J pm).take (b + 1), .halt) else some (reqs nw J pm, .exit) := by
  have h := start_ev (calls CoreOpt.prog n) nw pm (b := b) (J := J)
    (σ := GS.upd (GS.upd (GS.upd (σ0 [] b F) 400 (.int nw)) 401 (.int J)) 402 (.int pm)) hJ
    (by simp [GS.upd]) (by simp [GS.upd]) (by simp [GS.upd])
    (by simp [GS.upd, σ0, BUDGET, LOG, ORC]) (by simp [GS.upd, σ0, LOG, ORC])
  have he : oobs n 6 (margs nw J pm) [] b F = obsR (ev (calls CoreOpt.prog n) CoreOpt.sp6.2
      (GS.upd (GS.upd (GS.upd (σ0 [] b F) 400 (.int nw)) 401 (.int J)) 402 (.int pm))) := by
    simp only [oobs, show CoreOpt.prog 6 = some CoreOpt.sp6 from rfl, CoreOpt.sp6, argv, bindAll, List.length,
      List.zip, List.zipWith, List.foldl, ite_true]
    generalize ev _ _ _ = r
    rcases r with f | ⟨o, σ'⟩
    · cases f <;> rfl
    · cases o <;> rfl
  rw [he]
  split <;> rename_i hb <;> simp only [hb, ite_true, ite_false] at h
  · obtain ⟨σ', h1, h2⟩ := h; rw [h1]; simp [obsR, h2, asArr]
  · obtain ⟨σ', h1, h2, -⟩ := h; rw [h1]; simp [obsR, h2, asArr]

/-- The supervisor, as `start` spawns it. -/
def supT (nw : Int) (J : Nat) (pm : Int) : OSt := .code 7 [.int nw, .int J, .bool true, .int pm] [] 0

theorem request_put {σ : Type} (t : OSt → σ) (s : σ) (r : Msg → Option σ) (j : Int) :
    request t s r (rqPut 0 (encMsg (submit j))) = some (.put (submit j) s) := by
  simp only [request, rqPut, decMsg_enc]; rfl

variable (hJ : J ≤ 2147483648)
include hJ

theorem start_put {k : Nat} (h : k < J) : oprog d φ (.code 6 (margs nw J pm) [] k) =
    some (.put (submit k) (.code 6 (margs nw J pm) [] (k + 1))) := by
  simp only [oprog, codeAct, start_oobs hJ, Nat.le_of_lt h, ite_true, nextAct, reqs_put h, request_put]

theorem start_spawn : oprog d φ (.code 6 (margs nw J pm) [] J) =
    some (.spawn (supT nw J pm) (.code 6 (margs nw J pm) [] (J + 1))) := by
  simp only [oprog, codeAct, start_oobs hJ, Nat.le_refl, ite_true, nextAct, reqs_spawn]; rfl

theorem start_exit : oprog d φ (.code 6 (margs nw J pm) [] (J + 1)) = some .exit := by
  simp only [oprog, codeAct, start_oobs hJ, show ¬J + 1 ≤ J by omega, ite_false, nextAct]

theorem wmain_put {k : Nat} (h : k < J) : wprog d φ (.main (margs nw J pm) [] k) =
    some (.put (submit k) (.main (margs nw J pm) [] (k + 1))) := by
  simp only [wprog, main_start hJ [] (Nat.le_of_lt h), nextAct, reqs_put h, request_put]

theorem wmain_spawn : wprog d φ (.main (margs nw J pm) [] J) =
    some (.spawn (.thr (supT nw J pm)) (.main (margs nw J pm) [] (J + 1))) := by
  simp only [wprog, main_start hJ [] (Nat.le_refl J), nextAct, reqs_spawn]; rfl

theorem wmain_get (hφ : ∀ k, k < φ k) {O : List Logged} (hO : Open O) :
    wprog d φ (.main (margs nw J pm) O (J + 1 + O.length)) =
      some (.get 1 (gotL (margs nw J pm) O (J + 1 + O.length + 1))) := by
  have hF := hφ (J + 1 + O.length)
  have hd : (reqs nw J pm ++ List.replicate (O.length + 1) (rqGet 1)).drop (J + 1 + O.length) = [rqGet 1] := by
    rw [show J + 1 + O.length = (reqs nw J pm).length + O.length by simp [reqs, puts_len], List.drop_append]
    simp
  simp only [wprog, main_gets hJ hO.1 hO.2 (show O.length < φ (J + 1 + O.length) by omega), nextAct, hd]
  rfl

theorem wmain_exit (hφ : ∀ k, k < φ k) {O : List Logged} (hO : Ended O) :
    wprog d φ (.main (margs nw J pm) O (J + 1 + O.length)) = some .exit := by
  obtain ⟨O', e, rfl, h, he⟩ := hO
  have hF := hφ (J + 1 + (O' ++ [e]).length)
  rw [List.length_append, List.length_singleton] at hF ⊢
  obtain ⟨σ, h1, -, -, -, l, hl⟩ := main_done (n := d + 2) (nw := nw) (pm := pm) hJ h.1 h.2 he
    (show O'.length < φ (J + 1 + (O'.length + 1)) by omega)
  simp [wprog, mainObs, h1, obsR, hl, asArr, nextAct]

end

/-! ## The Logged queue of `OptSystem` -/

section
variable {d : Nat} {φ : Nat → Nat} {nw nj pm : Int}

/-- A kind that is no event and no probe is in no log the model accepts. -/
theorem replays_kind {s t : State} {l : List Core.Rec} (h : Replays s l t) {n : Int}
    (hn : n < Wire.PROBE ∧ ∀ w j, Wire.toEv n w j = none) : ∀ r ∈ l, r.kind ≠ n := by
  induction h with
  | nil => simp
  | snoc _ hs ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · intro hk
      rw [← List.mem_singleton.mp hx, hk] at hs
      simp [Wire.step, hn.2, show ¬n ≥ Wire.PROBE by omega] at hs

theorem replays_no_end {s t : State} {l : List Core.Rec} (h : Replays s l t) : ∀ r ∈ l, r.kind ≠ END :=
  replays_kind h ⟨by decide, fun _ _ => by simp [Wire.toEv, END]⟩

theorem replays_no_init {s t : State} {l : List Core.Rec} (h : Replays s l t) : ∀ r ∈ l, r.kind ≠ INIT :=
  replays_kind h ⟨by decide, fun _ _ => by simp [Wire.toEv, INIT]⟩

variable (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
include hφ h0 hpm

/-- Every message in it is an accepted `Logged`. -/
theorem logged {q : OSys} (hq : OReach d φ nw nj pm q) : ∀ m ∈ q.queues 1, ∃ l : Logged, m = .Logged l ∧ l.ok = true := by
  rcases opt_refines hφ h0 hpm hq with h | ⟨log, t, evs, -, ⟨L, h, -, hL, -⟩, -⟩
  · simp [h]
  · intro m hm; rw [h] at hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    exact ⟨l, rfl, hL l hl⟩

/-- Nothing follows END. -/
theorem end_last {q : OSys} (hq : OReach d φ nw nj pm q) {A : List Logged} {e : Logged} {rest : List Msg}
    (h : q.queues 1 = A.map .Logged ++ .Logged e :: rest) (he : e.ev.kind = END) : rest = [] := by
  rcases opt_refines hφ h0 hpm hq with h' | ⟨log, t, evs, hr, ⟨L, h', hL, -⟩, hn⟩
  · simp [h'] at h
  · rw [h'] at h
    obtain ⟨L₁, L₂, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
    obtain ⟨e', L₃, rfl, h3, h4⟩ := List.map_eq_cons_iff.mp h2
    cases h3
    have hno : ∀ r ∈ INITr :: log, r.kind ≠ END := by
      intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp [INITr, INIT, END]
      · exact replays_no_end hr r hr'
    rw [List.map_append, List.map_cons] at hL
    rcases List.append_eq_append_iff.mp hL with ⟨as, h5, h6⟩ | ⟨bs, h5, h6⟩
    · cases as with
      | nil =>
        have := congrArg List.length h6
        simp at this
        have : L₃ = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; exact h4.symm
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at h6
        exact absurd he (h6.1 ▸ hno a (by rw [h5]; simp))
    · have := congrArg List.length h6
      simp at this
      have : L₃ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact h4.symm

omit hφ h0 hpm in
/-- No other thread takes a `Logged`. -/
theorem get_rec {o : OSt} {n : Nat} {k : Msg → Option OSt} (h : oprog d φ o = some (.get n k)) (l : Logged) :
    k (.Logged l) = none := by
  obtain ⟨sp, args, O, i⟩ := o
  simp only [oprog, codeAct, nextAct] at h
  split at h
  · split at h
    · rename_i rq _
      unfold request at h
      split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
      · cases h; rfl
      · cases h
    · cases h
  · cases h
  · cases h

/-- So the Logged queue only grows, and ends where it has END. -/
theorem q1_mono {q q' : OSys} (hq : OReach d φ nw nj pm q) (hs : OStep d φ q q') : ∃ l, q'.queues 1 = q.queues 1 ++ l := by
  obtain ⟨l₁, o, l₂, -, -, hd⟩ := run_iff.mp hs
  cases ho : oprog d φ o with
  | none => rw [ho] at hd; cases hd; exact ⟨[], by simp⟩
  | some a =>
    rw [ho] at hd
    cases a with
    | next s => cases hd; exact ⟨[], by simp⟩
    | spawn t s => cases hd; exact ⟨[], by simp⟩
    | exit => cases hd; exact ⟨[], by simp⟩
    | put m s =>
      cases hd; simp only [Proc.push]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨[], by simp⟩
    | get n k =>
      obtain ⟨m, rest, s', h1, h2, hd⟩ := hd; cases hd
      by_cases hn : n = 1
      · subst hn
        obtain ⟨l, rfl, -⟩ := logged hφ h0 hpm hq m (by simp [h1])
        rw [get_rec ho] at h2; cases h2
      · exact ⟨[], by simp [Proc.pop, Ne.symm hn]⟩

/-- Every state goes on to one where all threads have returned, its Logged queue extended. -/
theorem settles {q : OSys} (hq : OReach d φ nw nj pm q) :
    ∃ q', OReach d φ nw nj pm q' ∧ q'.threads = [] ∧ ∃ l, q'.queues 1 = q.queues 1 ++ l := by
  have ha : Acc (fun q' q => OStep d φ q q') q := by
    induction hq with
    | init => exact opt_terminates hφ h0 hpm
    | step _ hs ih => exact ih.inv hs
  induction ha with
  | intro q _ ih =>
    by_cases hn : q.threads = []
    · exact ⟨q, hq, hn, [], by simp⟩
    · obtain ⟨q', hs⟩ := opt_progress hφ h0 hpm hq hn
      obtain ⟨q'', h1, h2, l, h3⟩ := ih q' hs (.step hq hs)
      obtain ⟨l', h4⟩ := q1_mono hφ h0 hpm hq hs
      exact ⟨q'', h1, h2, l' ++ l, by rw [h3, h4, List.append_assoc]⟩

end

/-! ## The relation -/

/-- `main`'s thread, once `start` has returned: waiting for a message, at END, or gone. -/
inductive Main (nw : Int) (J : Nat) (pm : Int) (O : List Logged) : List WSt → Prop where
  | wait : Open O → Main nw J pm O [.main (margs nw J pm) O (J + 1 + O.length)]
  | full : Ended O → Main nw J pm O [.main (margs nw J pm) O (J + 1 + O.length)]
  | gone : Ended O → Main nw J pm O []

/-- `p` with `main` in it, against `q` of `OptSystem`: the same threads otherwise, and in `q`'s
Logged queue what `main` has received, then what is queued in `p`. -/
inductive W (nw : Int) (J : Nat) (pm : Int) : WSys → OSys → Prop where
  | starting {k : Nat} {qs : Nat → List Msg} : k ≤ J →
      W nw J pm ⟨[.main (margs nw J pm) [] k], qs, false⟩ ⟨[.code 6 (margs nw J pm) [] k], qs, false⟩
  | running {O : List Logged} {ms : List WSt} {ts : List OSt} {qs qs' : Nat → List Msg} : Main nw J pm O ms →
      qs' 1 = O.map .Logged ++ qs 1 → (∀ i, i ≠ 1 → qs' i = qs i) →
      W nw J pm ⟨ms ++ ts.map .thr, qs, false⟩ ⟨ts, qs', false⟩

/-- What a step of `main` in `collect` shortens. -/
def size (p : WSys) : Nat := (p.queues 1).length + p.threads.length

/-- The acting thread is `main`, or one of the others. -/
theorem who {O : List Logged} {nw pm : Int} {J : Nat} {ms : List WSt} {ts : List OSt} {l₁ l₂ : List WSt} {s : WSt}
    (hM : Main nw J pm O ms) (h : ms ++ ts.map .thr = l₁ ++ s :: l₂) :
    (ms = [s] ∧ l₁ = [] ∧ l₂ = ts.map .thr) ∨
      ∃ t₁ o t₂, s = .thr o ∧ ts = t₁ ++ o :: t₂ ∧ l₁ = ms ++ t₁.map .thr ∧ l₂ = t₂.map .thr := by
  have others : ∀ {a l₂ : List WSt}, ts.map WSt.thr = a ++ s :: l₂ →
      ∃ t₁ o t₂, s = .thr o ∧ ts = t₁ ++ o :: t₂ ∧ a = t₁.map .thr ∧ l₂ = t₂.map .thr := by
    intro a l₂ h
    obtain ⟨t₁, t', rfl, rfl, h1⟩ := List.map_eq_append_iff.mp h
    obtain ⟨o, t₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h1
    exact ⟨t₁, o, t₂, rfl, rfl, rfl, rfl⟩
  have one : ∀ {x : WSt}, [x] ++ ts.map WSt.thr = l₁ ++ s :: l₂ → ([x] = [s] ∧ l₁ = [] ∧ l₂ = ts.map .thr) ∨
      ∃ t₁ o t₂, s = .thr o ∧ ts = t₁ ++ o :: t₂ ∧ l₁ = [x] ++ t₁.map .thr ∧ l₂ = t₂.map .thr := by
    intro x h
    cases l₁ with
    | nil => simp only [List.singleton_append, List.nil_append, List.cons.injEq] at h; exact Or.inl ⟨by rw [h.1], rfl, h.2.symm⟩
    | cons y l₁ =>
      simp only [List.singleton_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨t₁, o, t₂, h1, h2, h3, h4⟩ := others h.2
      exact Or.inr ⟨t₁, o, t₂, h1, h2, by rw [← h.1, h3]; rfl, h4⟩
  cases hM with
  | wait _ => exact one h
  | full _ => exact one h
  | gone _ =>
    obtain ⟨t₁, o, t₂, h1, h2, h3, h4⟩ := others (by simpa using h)
    exact Or.inr ⟨t₁, o, t₂, h1, h2, by simpa using h3, h4⟩

section
variable {d : Nat} {φ : Nat → Nat} {nw pm : Int} {J : Nat}
variable (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw (J : Int) = some sh) (hpm : pm ≤ 9223372036854775807)
include hφ h0 hpm

/-- **One step.** A step of the system with `main` is the same step without it (two, where
`start` returns), or `main` taking a message or returning. -/
theorem w_step {p p' : WSys} {q : OSys} (hq : OReach d φ nw J pm q) (hW : W nw J pm p q) (h : WStep d φ p p') :
    (∃ q', Relation.TransGen (OStep d φ) q q' ∧ W nw J pm p' q') ∨ (W nw J pm p' q ∧ size p' < size p) := by
  have hJ : J ≤ 2147483648 := by have := (accepts_iff.mp h0).2; omega
  obtain ⟨l₁, s, l₂, -, hs, hd⟩ := run_iff.mp h
  cases hW with
  | @starting k qs hk =>
    left
    obtain ⟨rfl, rfl, rfl⟩ : l₁ = [] ∧ s = .main (margs nw J pm) [] k ∧ l₂ = [] := by
      cases l₁ with
      | nil => simp at hs; exact ⟨rfl, hs.1.symm, hs.2⟩
      | cons => simp at hs
    by_cases hlt : k < J
    · rw [wmain_put hJ hlt] at hd; cases hd
      exact ⟨_, .single (.put (l₁ := []) (l₂ := []) rfl rfl (start_put hJ hlt)), .starting hlt⟩
    · obtain rfl : k = J := by omega
      rw [wmain_spawn hJ] at hd; cases hd
      refine ⟨_, .tail (.single (.spawn (l₁ := []) (l₂ := []) rfl rfl (start_spawn hJ)))
        (.exit (l₁ := []) (l₂ := [supT nw k pm]) rfl rfl (start_exit hJ)), ?_⟩
      exact .running (O := []) (ts := [supT nw k pm]) (.wait ⟨by simp, by simp⟩) rfl (fun _ _ => rfl)
  | @running O ms ts qs qs' hM h1 h2 =>
    rcases who hM hs with ⟨rfl, rfl, rfl⟩ | ⟨t₁, o, t₂, rfl, rfl, rfl, rfl⟩
    · right
      cases hM with
      | wait hO =>
        rw [wmain_get hJ hφ hO] at hd
        obtain ⟨m, rest, s', h3, h4, hd⟩ := hd; cases hd
        have h3 : qs 1 = m :: rest := h3
        obtain ⟨l, rfl, hl⟩ := logged hφ h0 hpm hq m (by simp [h1, h3])
        cases h4
        have hlen : J + 1 + O.length + 1 = J + 1 + (O ++ [l]).length := by simp; omega
        refine ⟨?_, by simp [size, Proc.pop, h3]⟩
        rw [hlen]
        exact .running (O := O ++ [l]) (ms := [_]) (hO.snoc hl |>.elim .wait .full) (by simp [Proc.pop, h1, h3])
          (fun i hi => by simp [Proc.pop, hi, h2 i hi])
      | full hO =>
        rw [wmain_exit hJ hφ hO] at hd; cases hd
        exact ⟨.running (ms := []) (.gone hO) h1 h2, by simp [size]⟩
    · left
      have mid : ∀ s, ms ++ t₁.map WSt.thr ++ .thr s :: t₂.map .thr = ms ++ (t₁ ++ s :: t₂).map .thr := by simp
      have hex : ∀ {q'}, Does Msg.q ⟨t₁ ++ o :: t₂, qs', false⟩ q' t₁ t₂ (oprog d φ o) →
          Run (oprog d φ) Msg.q ⟨t₁ ++ o :: t₂, qs', false⟩ q' := fun h => run_iff.mpr ⟨_, _, _, rfl, rfl, h⟩
      cases ho : oprog d φ o with
      | none => cases opt_safe hφ h0 hpm (.step hq (hex (by rw [ho]; rfl)))
      | some a =>
        rw [ho] at hex
        simp only [wprog, ho, Option.map_some] at hd
        cases a with
        | next s =>
          cases hd
          exact ⟨_, .single (hex rfl), by rw [mid]; exact .running hM h1 h2⟩
        | put m s =>
          cases hd
          refine ⟨_, .single (hex rfl), ?_⟩
          rw [mid]; refine .running hM ?_ ?_
          · simp only [Proc.push]; split <;> simp [h1]
          · intro i hi; simp only [Proc.push]; rw [h2 i hi]
        | spawn t s =>
          cases hd
          exact ⟨_, .single (hex rfl), by simpa using W.running (ts := t₁ ++ s :: t₂ ++ [t]) hM h1 h2⟩
        | exit =>
          cases hd
          exact ⟨_, .single (hex rfl), by simpa using W.running (ts := t₁ ++ t₂) hM h1 h2⟩
        | get n k =>
          obtain ⟨m, rest, s', h3, h4, hd⟩ := hd; cases hd
          obtain ⟨s, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
          by_cases hn : n = 1
          · subst hn
            obtain ⟨l, rfl, -⟩ := logged hφ h0 hpm hq m (by simp [h1, show qs 1 = _ from h3])
            rw [get_rec ho] at h5; cases h5
          · refine ⟨_, .single (hex ⟨m, rest, s, (h2 n hn).trans h3, h5, rfl⟩), ?_⟩
            rw [mid]; refine .running hM ?_ ?_
            · simp [Proc.pop, Ne.symm hn, h1]
            · intro i hi; simp only [Proc.pop]; rw [h2 i hi]

/-- **Every state** the system with `main` reaches is related to one `OptSystem` reaches. -/
theorem w_reach {p : WSys} (h : WReach d φ nw J pm p) : ∃ q, OReach d φ nw J pm q ∧ W nw J pm p q := by
  induction h with
  | init => exact ⟨_, .init, .starting (Nat.zero_le J)⟩
  | step _ hs ih =>
    obtain ⟨q, hq, hW⟩ := ih
    rcases w_step hφ h0 hpm hq hW hs with ⟨q', ht, hW'⟩ | ⟨hW', -⟩
    · exact ⟨q', hq.trans ht, hW'⟩
    · exact ⟨q, hq, hW'⟩

/-- When `main` has END, its messages are the whole output of a finished run, and no more come. -/
theorem ended {q : OSys} (hq : OReach d φ nw J pm q) {O' : List Logged} {e : Logged} {rest : List Msg}
    (he : e.ev.kind = END) (h : q.queues 1 = (O' ++ [e]).map .Logged ++ rest) :
    rest = [] ∧ ∃ c, Live.Reach nw J c ∧ O'.map (·.ev) = INITr :: c.log ∧
      O'.map (·.v) = snaps (init nw.toNat J) (INITr :: c.log) ∧ allDone (abs c.sh.s) ∧
      ∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle := by
  have h' : q.queues 1 = O'.map .Logged ++ .Logged e :: rest := by simpa using h
  refine ⟨end_last hφ h0 hpm hq h' he, ?_⟩
  obtain ⟨q', hq', hn, l, hl⟩ := settles hφ h0 hpm hq
  obtain ⟨c, hc, ⟨L, h1, h2, -, h5⟩, -, h3, h4⟩ := opt_settled hφ h0 hpm hq' hn
  have hr : rest ++ l = [] := end_last hφ h0 hpm hq' (A := O') (by rw [hl, h']; simp) he
  have hL : L = O' ++ [e] := by
    apply logged_inj
    rw [← h1, hl, h, List.append_assoc, hr, List.append_nil]
  rw [hL, List.map_append] at h2 h5
  rw [snaps_snoc] at h5
  exact ⟨c, hc, (List.append_inj' h2 rfl).1, (List.append_inj' h5 rfl).1, h3, h4⟩

end

/-! ## The theorems -/

section
variable {d : Nat} {φ : Nat → Nat} {nw nj pm : Int}

theorem nat_jobs (h0 : ∃ sh, Core.shell_new nw nj = some sh) : ∃ J : Nat, nj = J :=
  ⟨nj.toNat, by have := (accepts_iff.mp h0).2; omega⟩

/-- **Safety.** No thread aborts, `main` included. -/
theorem main_safe (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : WSys} (h : WReach d φ nw nj pm p) : p.aborted = false := by
  obtain ⟨J, rfl⟩ := nat_jobs h0
  obtain ⟨q, -, hW⟩ := w_reach hφ h0 hpm h
  cases hW <;> rfl

/-- **The trace.** Where `main` leaves `collect`, all jobs are done and all workers idle in a
state `c` the live shell reaches, and what `main` goes on to write is `c`'s run: `steps` is its
log, each event accepted; `states` is α of the model's state at the start and after each event of
that log, in order; `refused` is 0. -/
theorem main_trace (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : WSys} (h : WReach d φ nw nj pm p) {args : List V} {O : List Logged} {k : Nat}
    (hm : .main args O k ∈ p.threads) (hx : wprog d φ (.main args O k) = some .exit) :
    ∃ c O' e σ, Live.Reach nw nj c ∧ allDone (abs c.sh.s) ∧
      (∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle) ∧
      Replays (init nw.toNat nj.toNat) c.log (abs c.sh.s) ∧
      O = O' ++ [e] ∧ O'.map (·.ev) = INITr :: c.log ∧ e.ev.kind = END ∧
      mainRun (d + 2) args O k (φ k) = some (.ok (.v .unit, σ)) ∧
      σ 408 = .arr (c.log.map fun r => .tag 0 [.int r.kind, .int r.w, .int r.job, .int 1]) ∧
      σ 409 = .arr ((Wire.alpha (init nw.toNat nj.toNat) :: snaps (init nw.toNat nj.toNat) c.log).flatten.map .int) ∧
      σ 410 = .int 0 := by
  obtain ⟨J, rfl⟩ := nat_jobs h0
  have hJ : J ≤ 2147483648 := by have := (accepts_iff.mp h0).2; omega
  obtain ⟨q, hq, hW⟩ := w_reach hφ h0 hpm h
  cases hW with
  | @starting k' qs hk =>
    simp only [List.mem_singleton, WSt.main.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
    by_cases hlt : k < J
    · rw [wmain_put hJ hlt] at hx; cases hx
    · obtain rfl : k = J := by omega
      rw [wmain_spawn hJ] at hx; cases hx
  | @running P ms ts qs qs' hM h1 h2 =>
    have hmem : ∀ {x}, .main args O k ∈ [x] ++ ts.map WSt.thr → WSt.main args O k = x := fun h => by simpa using h
    cases hM with
    | gone _ => simp at hm
    | wait hO => cases hmem hm; rw [wmain_get hJ hφ hO] at hx; cases hx
    | full hO =>
      cases hmem hm
      obtain ⟨O', e, rfl, hO', he⟩ := hO
      obtain ⟨-, c, hc, h3, hv, h4, h5⟩ := ended hφ h0 hpm hq he h1
      have hF := hφ (J + 1 + (O' ++ [e]).length)
      rw [List.length_append, List.length_singleton] at hF ⊢
      obtain ⟨σ, h6, h7, h8, h9, -⟩ := main_done (n := d + 2) (nw := nw) (pm := pm) hJ hO'.1 hO'.2 he
        (show O'.length < φ (J + 1 + (O'.length + 1)) by omega)
      refine ⟨c, O', e, σ, hc, h4, h5, shell_refines hc, rfl, h3, he, h6, ?_, ?_, h9⟩
      case refine_2 =>
        rw [snaps, next_init] at hv
        rw [h8, Int.toNat_natCast, ← hv]; simp [statesV, List.flatMap_def, List.map_flatten, Function.comp_def]
      rw [h7]
      -- the first message is INIT, no other is
      obtain ⟨i, L, rfl, hi, hL⟩ := List.map_eq_cons_iff.mp h3
      have hno : ∀ m ∈ L, m.ev.kind ≠ INIT := by
        intro m hm hk
        have := replays_no_init (shell_refines hc) m.ev (by rw [← hL]; exact List.mem_map_of_mem hm)
        exact this hk
      have hok : ∀ m ∈ L, m.ok = true := fun m hm => hO'.1 m (by simp [hm])
      rw [← hL, stepsV, List.filter_cons_of_neg (by simp [hi, INITr]), List.filter_eq_self.mpr (by simpa using hno), List.map_map]
      congr 1
      exact List.map_congr_left fun m hm => by simp [stepV, hok m hm]

theorem swap {α : Type} {r : α → α → Prop} {a b : α} (h : Relation.TransGen r a b) :
    Relation.TransGen (fun b a => r a b) b a := by
  induction h with
  | single h => exact .single h
  | tail _ h ih => exact Relation.TransGen.trans (.single h) ih

/-- **Termination.** -/
theorem main_terminates (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) : Acc (fun p' p => WStep d φ p p') (wsys0 nw nj pm) := by
  obtain ⟨J, rfl⟩ := nat_jobs h0
  have key : ∀ q, Acc (Relation.TransGen fun q' q => OStep d φ q q') q → OReach d φ nw J pm q →
      ∀ n p, size p = n → W nw J pm p q → Acc (fun p' p => WStep d φ p p') p := by
    intro q ha
    induction ha with
    | intro q _ ih =>
      intro hq n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        intro p hn hW; constructor; intro p' hs
        rcases w_step hφ h0 hpm hq hW hs with ⟨q', ht, hW'⟩ | ⟨hW', hlt⟩
        · exact ih q' (swap ht) (hq.trans ht) _ p' rfl hW'
        · exact ihn _ (hn ▸ hlt) p' rfl hW'
  exact key _ (opt_terminates hφ h0 hpm).transGen .init _ _ rfl (.starting (Nat.zero_le J))

/-- **No infinite run.** -/
theorem main_no_infinite_run (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) (f : Nat → WSys) (hf0 : f 0 = wsys0 nw nj pm)
    (hf : ∀ i, WStep d φ (f i) (f (i + 1))) : False :=
  acc_no_chain (main_terminates hφ h0 hpm) f hf0 hf

/-- **No deadlock.** Until every thread has returned, one can step: `main` never waits for a
message that does not come. -/
theorem main_progress (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : WSys} (h : WReach d φ nw nj pm p) (hne : p.threads ≠ []) :
    ∃ p', WStep d φ p p' := by
  obtain ⟨J, rfl⟩ := nat_jobs h0
  have hJ : J ≤ 2147483648 := by have := (accepts_iff.mp h0).2; omega
  obtain ⟨q, hq, hW⟩ := w_reach hφ h0 hpm h
  cases hW with
  | @starting k qs hk =>
    by_cases hlt : k < J
    · exact ⟨_, .put (l₁ := []) (l₂ := []) rfl rfl (wmain_put hJ hlt)⟩
    · obtain rfl : k = J := by omega
      exact ⟨_, .spawn (l₁ := []) (l₂ := []) rfl rfl (wmain_spawn hJ)⟩
  | @running O ms ts qs qs' hM h1 h2 =>
    -- a step of another thread is a step here
    have other : ts ≠ [] → ∃ p', WStep d φ ⟨ms ++ ts.map .thr, qs, false⟩ p' := by
      intro hts
      obtain ⟨q', hs⟩ := opt_progress hφ h0 hpm hq hts
      obtain ⟨t₁, o, t₂, -, ht, hd⟩ := run_iff.mp hs
      cases ht
      have hex : ∀ {p'}, Does Msg.q ⟨ms ++ (t₁ ++ o :: t₂).map .thr, qs, false⟩ p' (ms ++ t₁.map .thr) (t₂.map .thr)
          ((oprog d φ o).map (Act.map .thr)) → ∃ p', WStep d φ ⟨ms ++ (t₁ ++ o :: t₂).map .thr, qs, false⟩ p' :=
        fun h => ⟨_, run_iff.mpr ⟨_, .thr o, _, rfl, by simp, h⟩⟩
      cases ho : oprog d φ o with
      | none => rw [ho] at hex; exact hex rfl
      | some a =>
        rw [ho] at hex hd
        cases a with
        | get n k =>
          obtain ⟨m, rest, s, h3, h4, -⟩ := hd
          by_cases hn : n = 1
          · subst hn
            obtain ⟨l, rfl, -⟩ := logged hφ h0 hpm hq m (by simp [show qs' 1 = _ from h3])
            rw [get_rec ho] at h4; cases h4
          · exact hex ⟨m, rest, .thr s, (h2 n hn).symm.trans h3, by simp [h4], rfl⟩
        | _ => exact hex rfl
    cases hM with
    | full hO => exact ⟨_, .exit (l₁ := []) rfl rfl (wmain_exit hJ hφ hO)⟩
    | gone _ => exact other (fun h => hne (by simp [h]))
    | wait hO =>
      cases hc : qs 1 with
      | cons m rest =>
        obtain ⟨l, rfl, -⟩ := logged hφ h0 hpm hq m (by simp [h1, hc])
        exact ⟨_, .get (l₁ := []) rfl rfl (wmain_get hJ hφ hO) hc rfl⟩
      | nil =>
        refine other fun hts => ?_
        subst hts
        obtain ⟨c, -, ⟨L, h3, h4, -⟩, -⟩ := opt_settled hφ h0 hpm hq rfl
        have hL : L = O := by
          apply logged_inj
          rw [← h3]; simpa [hc] using h1
        obtain ⟨m, hm, he⟩ := List.mem_map.mp (show ENDr ∈ L.map (·.ev) by rw [h4]; simp)
        exact hO.2 m (hL ▸ hm) (by rw [he]; rfl)

/-- **The end.** When every thread has returned, no message is left in either queue. -/
theorem main_settled (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : WSys} (h : WReach d φ nw nj pm p) (hend : p.threads = []) :
    p.queues 0 = [] ∧ p.queues 1 = [] := by
  obtain ⟨J, rfl⟩ := nat_jobs h0
  obtain ⟨q, hq, hW⟩ := w_reach hφ h0 hpm h
  cases hW with
  | starting _ => cases hend
  | @running O ms ts qs qs' hM h1 h2 =>
    obtain ⟨rfl, hts⟩ := List.append_eq_nil_iff.mp hend
    obtain rfl := List.map_eq_nil_iff.mp hts
    cases hM with
    | gone hO =>
      obtain ⟨O', e, rfl, -, he⟩ := hO
      obtain ⟨c, -, -, h3, -⟩ := opt_settled hφ h0 hpm hq rfl
      exact ⟨(h2 0 (by omega)).symm.trans h3, (ended hφ h0 hpm hq he h1).1⟩

end

end OptWhole
