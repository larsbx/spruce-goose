import Supervisor.OptSup
import Supervisor.System

/-!
# The optimized threads in the runtime: `GooseRt.Run` over code threads

`OptThreads` and `OptSup` prove each optimized thread equal to its machine, one thread at
a time, as an observation: on the records it receives and a budget of requests, the
requests it makes. Here those threads run in `GooseRt.Run` itself.

* A **code thread** is a specialization, its arguments, the records it has received and
  the number of requests it has made. Its next action is the last request of its own
  observation with exactly that budget: the request at which the budget runs out.
* The **mixed system** runs `start` as its machine (it is inlined into `main`, which this
  layer does not cover) and every thread it spawns as code.
* `R F s c`: the code thread `c` and the machine state `s` make the same requests from here
  on, for every admissible future of received records and every budget below `F`.

The step lemma (`code_step`) turns `R` into one matching action: the machine reaches the
code thread's next action through silent steps, and `R` holds again after it.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptSys
open GS GooseRt Threads OptRefines OptThreads OptSup Supervisor.Live

/-! ## Code threads -/

structure CT where
  sp : Nat
  args : List V
  rx : List Core.Rec
  k : Nat

inductive TT where
  | mach (s : St)
  | code (c : CT)

def decMsg : V → Option Msg
  | .tag 0 [.int a, .int b, .int c] => some (.Rec ⟨a, b, c⟩)
  | .tag 0 [.tag 0 [.int a, .int b, .int c], .bool ok, .arr xs] =>
      (xs.mapM asInt).map fun vs => .Logged ⟨⟨a, b, c⟩, ok, vs⟩
  | _ => none

theorem mapM_asInt (l : List Int) : (l.map V.int).mapM asInt = some l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, asInt, ih]

theorem decMsg_enc (m : Msg) : decMsg (encMsg m) = some m := by
  cases m with
  | Rec r => rfl
  | Logged x =>
    have h := mapM_asInt x.v
    simp only [encMsg, encRec, decMsg, h, Option.map_some]

/-- A thread that can never act: no step of `Run` moves it. -/
def stuck : Option (Act TT Msg) := some (.get 0 fun _ => none)

/-- The code thread's next action, read off its observation with budget `c.k`. -/
def nextAct (F : Nat) (c : CT) : Option (Act TT Msg) :=
  if c.k + 1 < F then
    match oobs 2 c.sp c.args c.rx c.k F with
    | some (l, .halt) => match l.getLast? with
      | some (.tag 0 [.int _, v]) => match decMsg v with
        | some m => some (.put m (.code { c with k := c.k + 1 }))
        | none => stuck
      | some (.tag 2 [.int q]) => some (.get q.toNat fun m => match m with
          | .Rec r => some (.code { c with rx := c.rx ++ [r], k := c.k + 1 })
          | _ => none)
      | some (.tag 1 [.int sp, .tup vs]) =>
          some (.spawn (.code ⟨sp.toNat, vs, [], 0⟩) (.code { c with k := c.k + 1 }))
      | _ => stuck
    | some (_, .exit) => some .exit
    | some (_, .abort) => none
    | none => stuck
  else stuck

/-- A spawned machine state, as the thread it starts. -/
def codeOf : St → TT
  | .supervisor .p0 l => .code ⟨7, [.int l.nw, .int l.nj, .bool l.live, .int l.pm], [], 0⟩
  | .monitor .p0 l => .code ⟨32, [.int l.w, .int l.job, .int l.attempt, .int l.pm], [], 0⟩
  | s => .mach s

def liftA : Act St Msg → Act TT Msg
  | .next s => .next (.mach s)
  | .put m s => .put m (.mach s)
  | .get q k => .get q fun m => (k m).map .mach
  | .spawn t s => .spawn (codeOf t) (.mach s)
  | .exit => .exit

def tprog (F : Nat) : TT → Option (Act TT Msg)
  | .mach s => (prog s).map liftA
  | .code c => nextAct F c

/-! ## The relation -/

/-- Records a thread may receive: no probes, and fewer than `2³¹ - 1` crashes. -/
def Adm (O : List Core.Rec) : Prop := (∀ r ∈ O, r.kind < Supervisor.Wire.PROBE) ∧ (ncr O : Int) < 2147483647

def R (F : Nat) (s : St) (c : CT) : Prop :=
  ∃ P : List V, P.length = c.k ∧ ∀ O b, Adm (c.rx ++ O) → c.k + b < F →
    ∃ N, Eqv (oobs 2 c.sp c.args (c.rx ++ O) (c.k + b) F) ((mobs N s O b).map (cat P))

theorem R_next {F : Nat} {s s' : St} {c : CT} (hp : prog s = some (.next s')) (h : R F s c) : R F s' c := by
  obtain ⟨P, hP, hR⟩ := h
  refine ⟨P, hP, fun O b hA hb => ?_⟩
  obtain ⟨N, x, y, hx, hy, hn⟩ := hR O b hA hb
  cases N with
  | zero => simp [mobs] at hy
  | succ N => exact ⟨N, x, y, hx, by simpa [mobs, hp] using hy, hn⟩

/-- Silent steps of a machine thread. -/
inductive Nexts : St → St → Prop where
  | refl (s : St) : Nexts s s
  | step {s s' t : St} : prog s = some (.next s') → Nexts s' t → Nexts s t

theorem eqv_halt {x y : List V × Fin} (h : Eqv (some x) (some y)) (hy : y.2 ≠ .abort) : x = y := by
  obtain ⟨a, b, ha, hb, hn⟩ := h
  cases ha; cases hb
  by_cases hx : x.2 = .abort
  · simp [norm, hx, hy] at hn; exact absurd (congrArg Prod.snd hn).symm (by simpa using hy)
  · simpa [norm, hx, hy] using hn

theorem eqv_abort {x y : List V × Fin} (h : Eqv (some x) (some y)) (hy : y.2 = .abort) : x.2 = .abort := by
  obtain ⟨a, b, ha, hb, hn⟩ := h
  cases ha; cases hb
  by_cases hx : x.2 = .abort
  · exact hx
  · simp [norm, hx, hy] at hn; rw [hn]

/-- What the code thread `c` does next, matched by the machine at `s`. -/
def Matches (F : Nat) (s : St) (c : CT) : Prop :=
  (prog s = none ∧ nextAct F c = none) ∨
  (prog s = some .exit ∧ nextAct F c = some .exit) ∨
  (∃ m s', prog s = some (.put m s') ∧ nextAct F c = some (.put m (.code { c with k := c.k + 1 })) ∧
    R F s' { c with k := c.k + 1 }) ∨
  (∃ q kk, prog s = some (.get q kk) ∧
    nextAct F c = some (.get q fun m => match m with
      | .Rec r => some (.code { c with rx := c.rx ++ [r], k := c.k + 1 })
      | _ => none) ∧
    ∀ r, Adm (c.rx ++ [r]) → ∃ s', kk (.Rec r) = some s' ∧ R F s' { c with rx := c.rx ++ [r], k := c.k + 1 }) ∨
  (∃ t s', prog s = some (.spawn t s') ∧ (spawnReq t).isSome ∧
    nextAct F c = some (.spawn (codeOf t) (.code { c with k := c.k + 1 })) ∧ R F s' { c with k := c.k + 1 })

theorem codeOf_req {t : St} {rq : V} (h : spawnReq t = some rq) :
    ∃ sp vs, rq = .tag 1 [.int (sp : Nat), .tup vs] ∧ codeOf t = .code ⟨sp, vs, [], 0⟩ := by
  rcases t with ⟨pc, l⟩ | ⟨pc, l⟩ | ⟨pc, l⟩ <;> cases pc <;> simp [spawnReq] at h <;> subst h <;>
    exact ⟨_, _, rfl, rfl⟩

theorem map_cat (o : Option (List V × Fin)) (P : List V) (rq : V) :
    (o.map fun (z : List V × Fin) => (rq :: z.1, z.2)).map (cat P) = o.map (cat (P ++ [rq])) := by
  cases o <;> simp [cat]

/-- After a request `rq` that the machine makes from `s` and then continues as `s'`. -/
theorem R_after {F : Nat} {s s' : St} {c : CT} {P : List V} {rq : V} (hP : P.length = c.k)
    (hO : ∀ O b, Adm (c.rx ++ O) → c.k + b < F →
      ∃ N, Eqv (oobs 2 c.sp c.args (c.rx ++ O) (c.k + b) F) ((mobs N s O b).map (cat P)))
    (hs : ∀ M O b, mobs (M + 1) s O (b + 1) = (mobs M s' O b).map fun z => (rq :: z.1, z.2)) :
    R F s' { c with k := c.k + 1 } := by
  refine ⟨P ++ [rq], by simp [hP], fun O b hA hb => ?_⟩
  obtain ⟨M, x, y, hx, hy, hn⟩ := hO O (b + 1) hA (by simp at hb; omega)
  cases M with
  | zero => simp [mobs] at hy
  | succ M =>
    refine ⟨M, x, y, by simpa [Nat.add_assoc, Nat.add_comm 1 b] using hx, ?_, hn⟩
    rw [hs, map_cat] at hy; exact hy

/-- **One action of a code thread**: the machine reaches it through silent steps. -/
theorem code_step {F : Nat} {s : St} {c : CT} (hR : R F s c) (hA : Adm c.rx) (hk : c.k + 1 < F) :
    ∃ s1, Nexts s s1 ∧ Matches F s1 c := by
  obtain ⟨P, hP, hO⟩ := hR
  obtain ⟨N, hN⟩ := hO [] 0 (by simpa using hA) (by omega)
  simp only [List.append_nil, Nat.add_zero] at hN
  induction N generalizing s with
  | zero => obtain ⟨_, _, _, h, _⟩ := hN; simp [mobs] at h
  | succ N ih =>
    -- the code's observation with budget `k`, on what it has received
    obtain ⟨x, y, hx, hy, hn⟩ := hN
    have hE : Eqv (some x) (some y) := ⟨x, y, rfl, rfl, hn⟩
    have hnx : nextAct F c = (match oobs 2 c.sp c.args c.rx c.k F with
      | some (l, .halt) => match l.getLast? with
        | some (.tag 0 [.int _, v]) => match decMsg v with
          | some m => some (.put m (.code { c with k := c.k + 1 }))
          | none => stuck
        | some (.tag 2 [.int q]) => some (.get q.toNat fun m => match m with
            | .Rec r => some (.code { c with rx := c.rx ++ [r], k := c.k + 1 })
            | _ => none)
        | some (.tag 1 [.int sp, .tup vs]) =>
            some (.spawn (.code ⟨sp.toNat, vs, [], 0⟩) (.code { c with k := c.k + 1 }))
        | _ => stuck
      | some (_, .exit) => some .exit
      | some (_, .abort) => none
      | none => stuck) := by simp [nextAct, hk]
    rw [hx] at hnx
    -- the next request after `P`, and the code's observations one request further
    cases hp : prog s with
    | none =>
      simp only [mobs, hp, Option.map_some, Option.some.injEq] at hy; subst hy
      have := eqv_abort hE (by simp [cat])
      obtain ⟨l, f⟩ := x; simp only at this; subst this
      exact ⟨s, .refl s, Or.inl ⟨hp, by simp [hnx]⟩⟩
    | some a =>
    cases a with
    | next s' =>
      simp only [mobs, hp] at hy
      have hO' : ∀ O b, Adm (c.rx ++ O) → c.k + b < F →
          ∃ N, Eqv (oobs 2 c.sp c.args (c.rx ++ O) (c.k + b) F) ((mobs N s' O b).map (cat P)) := by
        intro O b hA hb
        obtain ⟨M, x, y, hx, hy, hn⟩ := hO O b hA hb
        cases M with
        | zero => simp [mobs] at hy
        | succ M => exact ⟨M, x, y, hx, by simpa [mobs, hp] using hy, hn⟩
      obtain ⟨s1, h1, h2⟩ := ih hO' ⟨x, y, hx, hy, hn⟩
      exact ⟨s1, .step hp h1, h2⟩
    | exit =>
      simp only [mobs, hp, Option.map_some, Option.some.injEq] at hy; subst hy
      have := eqv_halt hE (by simp [cat]); subst this
      exact ⟨s, .refl s, Or.inr (Or.inl ⟨hp, by simp [hnx, cat]⟩)⟩
    | put m s' =>
      simp only [mobs, hp, Option.map_some, Option.some.injEq] at hy; subst hy
      have := eqv_halt hE (by simp [cat]); subst this
      refine ⟨s, .refl s, Or.inr (Or.inr (Or.inl ⟨m, s', hp, ?_, R_after (rq := rqPut m.q (encMsg m)) hP hO (fun M O b => by simp [mobs, hp])⟩))⟩
      simp [hnx, cat, rqPut, decMsg_enc]
    | spawn t s' =>
      cases hq : spawnReq t with
      | none => simp [mobs, hp, hq] at hy
      | some rq =>
      simp only [mobs, hp, hq, Option.map_some, Option.some.injEq] at hy; subst hy
      have := eqv_halt hE (by simp [cat]); subst this
      obtain ⟨sp, vs, rfl, hct⟩ := codeOf_req hq
      refine ⟨s, .refl s, Or.inr (Or.inr (Or.inr (Or.inr ⟨t, s', hp, by simp [hq], ?_,
        R_after (rq := .tag 1 [.int (sp : Nat), .tup vs]) hP hO (fun M O b => by simp [mobs, hp, hq])⟩)))⟩
      simp [hnx, cat, hct]
    | get q kk =>
      simp only [mobs, hp, Option.map_some, Option.some.injEq] at hy; subst hy
      have := eqv_halt hE (by simp [cat]); subst this
      refine ⟨s, .refl s, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, kk, hp, by simp [hnx, cat, rqGet], ?_⟩)))⟩
      intro r hr
      obtain ⟨M, x1, y1, hx1, hy1, hn1⟩ := hO [r] 1 hr (by omega)
      cases M with
      | zero => simp [mobs] at hy1
      | succ M =>
      cases hkr : kk (.Rec r) with
      | none => simp [mobs, hp, hkr] at hy1
      | some s' =>
      refine ⟨s', rfl, P ++ [rqGet q], by simp [hP], fun O b hA hb => ?_⟩
      obtain ⟨M, x, y, hx, hy, hn⟩ := hO (r :: O) (b + 1) (by simpa using hA) (by simp at hb; omega)
      cases M with
      | zero => simp [mobs] at hy
      | succ M =>
      refine ⟨M, x, y, by simpa [Nat.add_assoc, Nat.add_comm 1 b] using hx, ?_, hn⟩
      simp only [mobs, hp, hkr] at hy
      rw [map_cat] at hy; exact hy

/-! ## How many crashes the supervisor can receive -/

/-- Every CRASH record logged or in flight was counted when a monitor sent it, and every
record in flight is an event (no probe). -/
theorem reach_ncr {nw nj : Int} {c : Cfg} (h : Supervisor.Live.Reach nw nj c) :
    ncr c.log + ncr c.inbox ≤ c.crashes ∧ ∀ r ∈ c.inbox, r.kind < Supervisor.Wire.PROBE := by
  induction h with
  | init _ =>
    refine ⟨?_, ?_⟩
    · simp [cfg0, ncr, submits, List.countP_eq_zero, Core.SUBMIT, Core.CRASH]
    · simp [cfg0, submits, Core.SUBMIT, Supervisor.Wire.PROBE]
  | step _ hs ih =>
    obtain ⟨h1, h2⟩ := ih
    cases hs with
    | finish => exact ⟨h1, h2⟩
    | finishFault => exact ⟨h1, h2⟩
    | stop _ _ hin _ =>
      rw [hin] at h1 h2
      exact ⟨by simp [ncr, List.countP_cons] at h1 ⊢; split at h1 <;> omega, fun r hr => h2 r (by simp [hr])⟩
    | probe _ _ hin _ _ =>
      rw [hin] at h1 h2
      exact ⟨by simp [ncr, List.countP_cons] at h1 ⊢; split at h1 <;> omega, fun r hr => h2 r (by simp [hr])⟩
    | refuse _ _ hin _ _ _ =>
      rw [hin] at h1 h2
      exact ⟨by simp [ncr, List.countP_cons] at h1 ⊢; split at h1 <;> omega, fun r hr => h2 r (by simp [hr])⟩
    | recvFault => exact ⟨h1, h2⟩
    | @recv _ _ _ _ x _ _ hin _ _ _ =>
      rw [hin] at h1 h2
      refine ⟨?_, ?_⟩
      · simp only [ncr, List.countP_append, List.countP_cons, List.countP_nil] at h1 ⊢
        have : List.countP (fun r => decide (r.kind = Core.CRASH)) (restartMsg x) = 0 := by
          simp only [restartMsg]; split <;> simp [Core.RESTART, Core.CRASH]
        rw [this]; split at h1 <;> simp_all <;> omega
      · intro r hr
        simp only [List.mem_append] at hr
        rcases hr with hr | hr
        · exact h2 r (by simp [hr])
        · simp [restartMsg] at hr; obtain ⟨-, rfl⟩ := hr; simp [Core.RESTART, Supervisor.Wire.PROBE]
    | idle => exact ⟨h1, h2⟩
    | spawn =>
      refine ⟨?_, h2⟩
      simp [ncr, List.countP_append, Core.TAKE, Core.CRASH] at h1 ⊢; omega
    | dispFault => exact ⟨h1, h2⟩
    | complete =>
      refine ⟨?_, fun r hr => ?_⟩
      · simp [ncr, List.countP_append, Core.COMPLETE, Core.CRASH] at h1 ⊢; omega
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h2 r hr
        · simp [Core.COMPLETE, Supervisor.Wire.PROBE]
    | crash =>
      refine ⟨?_, fun r hr => ?_⟩
      · simp [ncr, List.countP_append] at h1 ⊢; omega
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h2 r hr
        · simp [Core.CRASH, Supervisor.Wire.PROBE]

/-! ## Machine facts the relation needs -/

/-- The events of the Logged messages in a queue. -/
def evsOf (q : List Msg) : List Core.Rec :=
  q.filterMap fun m => match m with | .Logged x => some x.ev | _ => none

/-- A crash the supervisor has taken from the queue but not yet logged. -/
def pend : St → Nat
  | .supervisor .p4 l => ncr [l.r]
  | _ => 0

theorem ncr_append (a b : List Core.Rec) : ncr (a ++ b) = ncr a + ncr b := by
  simp [ncr, List.countP_append]

theorem evsOf_append (a b : List Msg) : evsOf (a ++ b) = evsOf a ++ evsOf b := by
  simp [evsOf, List.filterMap_append]

theorem evsOf_logged (L : List Logged) : evsOf (L.map .Logged) = L.map (·.ev) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [evsOf] at ih ⊢; exact ih

theorem pend_le (s : St) : pend s ≤ 1 := by
  unfold pend; split
  · simp [ncr, List.countP_cons]; split <;> simp
  · omega

theorem ite_eq' {α : Type} {c : Prop} [Decidable c] {a b x : α} :
    (if c then a else b) = x ↔ (c ∧ a = x) ∨ (¬c ∧ b = x) := by
  by_cases h : c <;> simp [h]

/-- Take apart a thread's action: its ifs and its `Option` binds. -/
macro "unwind " h:ident : tactic => `(tactic|
  repeat' (first
    | (simp only [Option.some.injEq, reduceCtorEq, Act.next.injEq, Act.put.injEq, Act.spawn.injEq,
        Act.get.injEq, false_and, and_false] at $h:ident; done)
    | split at $h:ident
    | (rw [ite_eq'] at $h:ident; rcases $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩)
    | (rw [Option.bind_eq_some_iff] at $h:ident; obtain ⟨_, _, $h:ident⟩ := $h:ident)))

attribute [local simp] Threads.supervisor_at Threads.monitor_at Threads.start_at Threads.prog

theorem ncr_one {r : Core.Rec} (h : r.kind ≠ Core.CRASH) : ncr [r] = 0 := by simp [ncr, h]

theorem next_pend {s s' : St} (h : prog s = some (.next s')) : pend s' = 0 ∧ pend s = 0 := by
  rcases s with ⟨pc, l⟩ | ⟨pc, l⟩ | ⟨pc, l⟩ <;> cases pc <;> simp [pend] at h ⊢ <;>
    unwind h <;> (try simp only [Option.some.injEq, Act.next.injEq] at h) <;> (try subst h) <;> simp [pend, ncr] at * <;> (try omega) <;> (rename_i hh; rw [hh]; decide)

theorem put_pend {s s' : St} {m : Msg} (h : prog s = some (.put m s')) :
    pend s' = 0 ∧ pend s ≤ ncr (evsOf [m]) := by
  rcases s with ⟨pc, l⟩ | ⟨pc, l⟩ | ⟨pc, l⟩ <;> cases pc <;> simp [pend] at h ⊢ <;>
    unwind h <;> (try simp only [Option.some.injEq, Act.put.injEq] at h) <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> simp_all [pend, ncr, evsOf]

theorem get_shape {s : St} {q : Nat} {kk : Msg → Option St} (h : prog s = some (.get q kk)) :
    q = 0 ∧ pend s = 0 ∧ ∀ m s', kk m = some s' → ∃ r, m = .Rec r ∧ pend s' = ncr [r] := by
  rcases s with ⟨pc, l⟩ | ⟨pc, l⟩ | ⟨pc, l⟩ <;> cases pc <;> simp [pend] at h ⊢ <;>
    unwind h <;> (try simp only [Option.some.injEq, Act.get.injEq] at h) <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> (try simp at h) <;> (try simp only [true_and]) <;>
    intro m s' hm <;> cases m <;> simp at hm <;> subst hm <;> simp [pend]

theorem spawn_shape {s s' t : St} (h : prog s = some (.spawn t s')) :
    pend s' = 0 ∧ pend s = 0 ∧
      ((∃ nw nj pm, t = supSt nw nj true pm) ∨ (∃ w j a pm, t = monSt w j a pm)) := by
  rcases s with ⟨pc, l⟩ | ⟨pc, l⟩ | ⟨pc, l⟩ <;> cases pc <;> simp [pend] at h ⊢ <;>
    unwind h <;> (try simp only [Option.some.injEq, Act.spawn.injEq] at h) <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> simp_all [pend, supSt, monSt]

/-! ## What a reachable machine system holds -/

open Supervisor.Sys Supervisor Supervisor.CoreRefines in
/-- In a reachable system every record queued is an event (no probe), at most `nj + 1 ≤ 65`
crashes have been logged, and every monitor carries the system's `pm`. -/
theorem reach_facts {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : Sys} (h : SReach nw nj pm p) :
    (∀ q r, Msg.Rec r ∈ p.queues q → r.kind < Supervisor.Wire.PROBE) ∧
    ncr (evsOf (p.queues 1)) ≤ 65 ∧ (∀ pc l, St.monitor pc l ∈ p.threads → l.pm = pm) := by
  rcases reach_inv h0 hpm h with ⟨-, hB⟩ | ⟨c, ⟨hR, hC, hb⟩⟩
  · have hO : ∀ n, OnlyRecs p (submits n) → (∀ q r, Msg.Rec r ∈ p.queues q → r.kind < Supervisor.Wire.PROBE) ∧
        ncr (evsOf (p.queues 1)) ≤ 65 := by
      intro n ⟨hq0, hqi⟩
      refine ⟨fun q r hr => ?_, by rw [hqi 1 (by omega)]; simp [evsOf, ncr]⟩
      by_cases hq : q = 0
      · subst hq; rw [hq0] at hr
        simp [submits] at hr; obtain ⟨_, _, rfl⟩ := hr; simp [Core.SUBMIT, Supervisor.Wire.PROBE]
      · rw [hqi q hq] at hr; simp at hr
    cases hB with
    | s0 ht _ _ _ hO0 => exact ⟨(hO 0 (by simpa [submits] using hO0)).1, (hO 0 (by simpa [submits] using hO0)).2,
        by intro pc l hm; rw [ht] at hm; simp at hm⟩
    | s3 ht _ _ _ _ _ _ hO' => exact ⟨(hO _ hO').1, (hO _ hO').2, by intro pc l hm; rw [ht] at hm; simp at hm⟩
    | s1 ht _ _ _ hO' => exact ⟨(hO _ hO').1, (hO _ hO').2, by intro pc l hm; rw [ht] at hm; simp at hm⟩
    | s2 ht hO' => exact ⟨(hO _ hO').1, (hO _ hO').2, by intro pc l hm; rw [ht] at hm; simp at hm⟩
    | s4 ht hO' => exact ⟨(hO _ hO').1, (hO _ hO').2, by intro pc l hm; rw [ht] at hm; simp at hm⟩
  · obtain ⟨hcl, hk⟩ := reach_ncr hR
    obtain ⟨L, hL, hev, -⟩ := hC.log
    refine ⟨fun q r hr => ?_, ?_, hC.mpm⟩
    · rcases Nat.lt_or_ge q 2 with hq | hq
      · rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
        · have hm : Msg.Rec r ∈ c.inbox.map Msg.Rec := by rw [hC.queue]; simp [hr]
          simp at hm; exact hk r hm
        · rw [hL] at hr; simp at hr
      · rw [hC.other q hq] at hr; simp at hr
    · rw [hL, evsOf_logged, hev]
      have h1 : ncr (tail (supv p.threads)) ≤ 1 := by
        unfold tail; split <;> simp [ncr, List.countP_cons] <;> split <;> simp
      have h2 := reach_nj hR
      have h3 : ncr (INITr :: c.log ++ tail (supv p.threads)) = ncr c.log + ncr (tail (supv p.threads)) := by
        simp [ncr, List.countP_cons, List.countP_append, INITr, INIT, Core.CRASH]
      rw [h3]; omega

/-! ## The relation between the two systems -/

/-- Two lists related element by element. -/
inductive All2 {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : All2 r [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : r a b → All2 r as bs → All2 r (a :: as) (b :: bs)

theorem All2.append {α β : Type} {r : α → β → Prop} {a c : List α} {b d : List β}
    (h : All2 r a b) (h' : All2 r c d) : All2 r (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => exact .cons hx ih

theorem All2.mono {α β : Type} {r r' : α → β → Prop} (hr : ∀ a b, r a b → r' a b) {as : List α} {bs : List β}
    (h : All2 r as bs) : All2 r' as bs := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hr _ _ hx) ih

theorem All2.split {α β : Type} {r : α → β → Prop} {l₁ l₂ : List α} {t : α} {ms : List β}
    (h : All2 r (l₁ ++ t :: l₂) ms) :
    ∃ m₁ s m₂, ms = m₁ ++ s :: m₂ ∧ All2 r l₁ m₁ ∧ r t s ∧ All2 r l₂ m₂ := by
  induction l₁ generalizing ms with
  | nil => cases h with | cons hx hr => exact ⟨[], _, _, rfl, .nil, hx, hr⟩
  | cons a l₁ ih =>
    cases h with
    | cons hx hr =>
      obtain ⟨m₁, s, m₂, rfl, h1, h2, h3⟩ := ih hr
      exact ⟨_ :: m₁, s, m₂, rfl, .cons hx h1, h2, h3⟩

theorem All2.nil_left {α β : Type} {r : α → β → Prop} {ms : List β} (h : All2 r [] ms) : ms = [] := by
  cases h; rfl

theorem All2.nil_right {α β : Type} {r : α → β → Prop} {ts : List α} (h : All2 r ts []) : ts = [] := by
  cases h; rfl

/-- A thread of the mixed system stands for a machine thread: a machine thread for itself, a
code thread by `R`, with what it has received admissible: no probe, and no more crashes
than `e` (the crashes logged) and the one it is about to log. -/
def TR (F e : Nat) : TT → St → Prop
  | .mach s', s => s' = s
  | .code c, s => R F s c ∧ (∀ r ∈ c.rx, r.kind < Supervisor.Wire.PROBE) ∧ ncr c.rx ≤ e + pend s

theorem TR.mono {F e e' : Nat} (he : e ≤ e') {t : TT} {s : St} (h : TR F e t s) : TR F e' t s := by
  cases t with
  | mach => exact h
  | code c => exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩

abbrev MSys := Proc TT Msg

/-- The mixed system: one action of one thread, machine or code. -/
def MStep (F : Nat) (a a' : MSys) : Prop := Run (tprog F) Msg.q a a'

def msys0 (nw nj pm : Int) : MSys :=
  { threads := [.mach (.start .p0 { (default : startL) with nw, nj, pm })], queues := fun _ => [], aborted := false }

inductive MReach (F : Nat) (nw nj pm : Int) : MSys → Prop where
  | init : MReach F nw nj pm (msys0 nw nj pm)
  | step {a a' : MSys} : MReach F nw nj pm a → MStep F a a' → MReach F nw nj pm a'

/-- The mixed system `a` stands for the machine system `p`. -/
def Rel (F : Nat) (a : MSys) (p : Supervisor.Sys.Sys) : Prop :=
  a.queues = p.queues ∧ a.aborted = p.aborted ∧ All2 (TR F (ncr (evsOf (p.queues 1)))) a.threads p.threads

/-! ## Spawned threads -/

theorem R_sup (F : Nat) (nw nj : Int) (live : Bool) (pm : Int) :
    R F (supSt nw nj live pm) ⟨7, [.int nw, .int nj, .bool live, .int pm], [], 0⟩ := by
  refine ⟨[], rfl, fun O b hA hb => ?_⟩
  simp only [List.nil_append, Nat.zero_add] at hA hb ⊢
  obtain ⟨N, hN⟩ := sup_obs 0 F nw nj live pm O b hb hA.1 hA.2
  refine ⟨N, ?_⟩
  have : ∀ o : Option (List V × Fin), o.map (cat []) = o := fun o => by cases o <;> simp [cat]
  rw [this]; exact hN

theorem R_mon (F : Nat) (w j a pm : Int) (hpm : pm < 2 ^ 63) :
    R F (monSt w j a pm) ⟨32, [.int w, .int j, .int a, .int pm], [], 0⟩ := by
  refine ⟨[], rfl, fun O b _ _ => ⟨3, ?_⟩⟩
  have : ∀ o : Option (List V × Fin), o.map (cat []) = o := fun o => by cases o <;> simp [cat]
  rw [this]; simpa using monitor_obs w j a pm hpm O b F

theorem TR_spawn {F e : Nat} {t : St}
    (ht : (∃ nw nj pm, t = supSt nw nj true pm) ∨ (∃ w j a pm, t = monSt w j a pm))
    (hpm : ∀ pc l, t = St.monitor pc l → l.pm < 2 ^ 63) : TR F e (codeOf t) t := by
  rcases ht with ⟨nw, nj, pm, rfl⟩ | ⟨w, j, a, pm, rfl⟩
  · exact ⟨R_sup F nw nj true pm, by simp, by simp [ncr]⟩
  · have := hpm _ _ rfl
    exact ⟨R_mon F w j a pm (by simpa using this), by simp, by simp [ncr]⟩

/-! ## One step, either system -/

/-- The successor `p'` of `p` when the thread between `l₁` and `l₂` does `a`. -/
def Aft {σ : Type} (p p' : Proc σ Msg) (l₁ l₂ : List σ) : Option (Act σ Msg) → Prop
  | none => p' = { p with aborted := true }
  | some (.next s') => p' = { p with threads := l₁ ++ s' :: l₂ }
  | some (.put m s') => p' = { p with threads := l₁ ++ s' :: l₂, queues := p.push m.q m }
  | some (.get q k) => ∃ m rest s', p.queues q = m :: rest ∧ k m = some s' ∧
      p' = { p with threads := l₁ ++ s' :: l₂, queues := p.pop q rest }
  | some (.spawn t s') => p' = { p with threads := l₁ ++ s' :: l₂ ++ [t] }
  | some .exit => p' = { p with threads := l₁ ++ l₂ }

theorem run_cases {σ : Type} {pr : σ → Option (Act σ Msg)} {p p' : Proc σ Msg} (h : Run pr Msg.q p p') :
    ∃ l₁ s l₂, p.aborted = false ∧ p.threads = l₁ ++ s :: l₂ ∧ Aft p p' l₁ l₂ (pr s) := by
  cases h with
  | next hab ht hs => exact ⟨_, _, _, hab, ht, by rw [hs]; rfl⟩
  | put hab ht hs => exact ⟨_, _, _, hab, ht, by rw [hs]; rfl⟩
  | get hab ht hs hq hk => exact ⟨_, _, _, hab, ht, by rw [hs]; exact ⟨_, _, _, hq, hk, rfl⟩⟩
  | spawn hab ht hs => exact ⟨_, _, _, hab, ht, by rw [hs]; rfl⟩
  | exit hab ht hs => exact ⟨_, _, _, hab, ht, by rw [hs]; rfl⟩
  | abort hab ht hs => exact ⟨_, _, _, hab, ht, by rw [hs]; rfl⟩

theorem run_of {σ : Type} {pr : σ → Option (Act σ Msg)} {p p' : Proc σ Msg} {l₁ l₂ : List σ} {s : σ}
    (hab : p.aborted = false) (ht : p.threads = l₁ ++ s :: l₂) (h : Aft p p' l₁ l₂ (pr s)) :
    Run pr Msg.q p p' := by
  cases hs : pr s with
  | none => rw [hs] at h; subst h; exact .abort hab ht hs
  | some a =>
    rw [hs] at h
    cases a with
    | next => subst h; exact .next hab ht hs
    | put => subst h; exact .put hab ht hs
    | get => obtain ⟨_, _, _, hq, hk, rfl⟩ := h; exact .get hab ht hs hq hk
    | spawn => subst h; exact .spawn hab ht hs
    | exit => subst h; exact .exit hab ht hs

theorem evs_push {σ : Type} (p : Proc σ Msg) (m : Msg) :
    evsOf ((p.push m.q m) 1) = evsOf (p.queues 1) ++ evsOf [m] := by
  cases m <;> simp [Proc.push, Msg.q, evsOf, List.filterMap_append]

theorem evs_pop0 {σ : Type} (p : Proc σ Msg) (rest : List Msg) : (p.pop 0 rest) 1 = p.queues 1 := by
  simp [Proc.pop]

/-! ## Silent machine steps -/

theorem nexts_R {F : Nat} {s t : St} {c : CT} (hN : Nexts s t) (hR : R F s c) : R F t c := by
  induction hN with
  | refl => exact hR
  | step hp _ ih => exact ih (R_next hp hR)

theorem nexts_pend {s t : St} (hN : Nexts s t) : pend s ≤ pend t := by
  induction hN with
  | refl => exact Nat.le_refl _
  | step hp _ ih => have := next_pend hp; omega

theorem nexts_run {nw nj pm : Int} {s t : St} (hN : Nexts s t) : ∀ {p : Supervisor.Sys.Sys} {m₁ m₂ : List St},
    Supervisor.Sys.SReach nw nj pm p → p.aborted = false → p.threads = m₁ ++ s :: m₂ →
    ∃ p1, Supervisor.Sys.SReach nw nj pm p1 ∧ p1.threads = m₁ ++ t :: m₂ ∧ p1.queues = p.queues ∧
      p1.aborted = false := by
  induction hN with
  | refl => intro p m₁ m₂ hp hab ht; exact ⟨p, hp, ht, rfl, hab⟩
  | @step s₀ s₁ _ hs _ ih =>
    intro p m₁ m₂ hp hab ht
    have hS : Supervisor.Sys.SStep p { p with threads := m₁ ++ s₁ :: m₂ } := Run.next hab ht hs
    obtain ⟨p1, h1, h2, h3, h4⟩ := ih (p := { p with threads := m₁ ++ s₁ :: m₂ }) (Supervisor.Sys.SReach.step hp hS) hab rfl
    exact ⟨p1, h1, h2, h3, h4⟩

/-! ## The simulation -/

section sim
variable {F : Nat} {nw nj pm : Int}

local notation "SR" => Supervisor.Sys.SReach nw nj pm

theorem pm_lt (hpm : pm ≤ 9223372036854775807) (h0 : ∃ sh, Core.shell_new nw nj = some sh) {p : Supervisor.Sys.Sys}
    (hp : SR p) (t : St) (ht : t ∈ p.threads) : ∀ pc l, t = St.monitor pc l → l.pm < 2 ^ 63 := by
  intro pc l rfl
  have := (reach_facts h0 hpm hp).2.2 pc l ht
  have h2 : (2 : Int) ^ 63 = 9223372036854775808 := by rfl
  rw [this, h2]; omega

/-- A machine thread of the mixed system steps: the machine system does the same. -/
theorem sim_mach (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {a a' : MSys} {p : Supervisor.Sys.Sys} (hp : SR p) (hq : a.queues = p.queues) (hab : a.aborted = false)
    (habp : p.aborted = false)
    {l₁ l₂ : List TT} {m₁ m₂ : List St} {s : St} (ht : a.threads = l₁ ++ .mach s :: l₂)
    (hpt : p.threads = m₁ ++ s :: m₂)
    (h1 : All2 (TR F (ncr (evsOf (p.queues 1)))) l₁ m₁) (h2 : All2 (TR F (ncr (evsOf (p.queues 1)))) l₂ m₂)
    (hA : Aft a a' l₁ l₂ ((prog s).map liftA)) : ∃ p', SR p' ∧ Rel F a' p' := by
  have hall : ∀ {e : Nat} {x : TT} {y : St}, ncr (evsOf (p.queues 1)) ≤ e → TR F e x y →
      All2 (TR F e) l₁ m₁ ∧ All2 (TR F e) l₂ m₂ := fun he _ =>
    ⟨h1.mono fun _ _ h => h.mono he, h2.mono fun _ _ h => h.mono he⟩
  cases hps : prog s with
  | none =>
    rw [hps] at hA; subst hA
    let p' : Supervisor.Sys.Sys := { p with aborted := true }
    have hS : Supervisor.Sys.SStep p p' := run_of habp hpt (by rw [hps]; rfl)
    refine ⟨p', .step hp hS, by simp [p', hq], rfl, ?_⟩
    simp only [p', ht, hpt]; exact h1.append (.cons rfl h2)
  | some act =>
    rw [hps] at hA
    cases act with
    | next s1 =>
      subst hA
      let p' : Supervisor.Sys.Sys := { p with threads := m₁ ++ s1 :: m₂ }
      have hS : Supervisor.Sys.SStep p p' := run_of habp hpt (by rw [hps]; rfl)
      exact ⟨p', .step hp hS, by simp [p', hq], by simp [p', habp, hab], h1.append (.cons rfl h2)⟩
    | put m s1 =>
      subst hA
      let p' : Supervisor.Sys.Sys := { p with threads := m₁ ++ s1 :: m₂, queues := p.push m.q m }
      have hS : Supervisor.Sys.SStep p p' := run_of habp hpt (by rw [hps]; rfl)
      have he : ncr (evsOf (p.queues 1)) ≤ ncr (evsOf (p'.queues 1)) := by
        simp only [p', evs_push, ncr_append]; omega
      obtain ⟨g1, g2⟩ := hall he (x := .mach s1) (y := s1) rfl
      refine ⟨p', .step hp hS, ?_, by simp [p', habp, hab], g1.append (.cons rfl g2)⟩
      funext i; simp [p', Proc.push, hq]
    | get q kk =>
      obtain ⟨m, rest, s'', hqm, hk, rfl⟩ := hA
      simp only [liftA, Option.map_eq_some_iff] at hk
      obtain ⟨s1, hk, rfl⟩ := hk
      have hq0 := (get_shape hps).1; subst hq0
      let p' : Supervisor.Sys.Sys := { p with threads := m₁ ++ s1 :: m₂, queues := p.pop 0 rest }
      have hS : Supervisor.Sys.SStep p p' := run_of habp hpt (by rw [hps]; exact ⟨m, rest, s1, by rw [← hq]; exact hqm, hk, rfl⟩)
      have he : ncr (evsOf (p.queues 1)) ≤ ncr (evsOf (p'.queues 1)) := by simp [p', evs_pop0]
      obtain ⟨g1, g2⟩ := hall he (x := .mach s1) (y := s1) rfl
      refine ⟨p', .step hp hS, ?_, by simp [p', habp, hab], g1.append (.cons rfl g2)⟩
      funext i; simp [p', Proc.pop, hq]
    | spawn t s1 =>
      subst hA
      let p' : Supervisor.Sys.Sys := { p with threads := m₁ ++ s1 :: m₂ ++ [t] }
      have hS : Supervisor.Sys.SStep p p' := run_of habp hpt (by rw [hps]; rfl)
      have hp' : SR p' := .step hp hS
      have hT : TR F (ncr (evsOf (p'.queues 1))) (codeOf t) t :=
        TR_spawn (spawn_shape hps).2.2 (pm_lt hpm h0 hp' t (by simp [p']))
      refine ⟨p', hp', by simp [p', hq], by simp [p', habp, hab], ?_⟩
      have hm : TR F (ncr (evsOf (p.queues 1))) (.mach s1) s1 := rfl
      exact (h1.append (.cons hm h2)).append (.cons hT .nil)
    | exit =>
      subst hA
      let p' : Supervisor.Sys.Sys := { p with threads := m₁ ++ m₂ }
      have hS : Supervisor.Sys.SStep p p' := run_of habp hpt (by rw [hps]; rfl)
      exact ⟨p', .step hp hS, by simp [p', hq], by simp [p', habp, hab], h1.append h2⟩

/-- A code thread of the mixed system steps: the machine system takes the twin's silent
steps, then the same action. -/
theorem sim_code (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {a a' : MSys} {p : Supervisor.Sys.Sys} (hp : SR p) (hq : a.queues = p.queues) (hab : a.aborted = false)
    (habp : p.aborted = false)
    {l₁ l₂ : List TT} {m₁ m₂ : List St} {s : St} {c : CT} (ht : a.threads = l₁ ++ .code c :: l₂)
    (hpt : p.threads = m₁ ++ s :: m₂)
    (h1 : All2 (TR F (ncr (evsOf (p.queues 1)))) l₁ m₁) (h2 : All2 (TR F (ncr (evsOf (p.queues 1)))) l₂ m₂)
    (hT : TR F (ncr (evsOf (p.queues 1))) (.code c) s)
    (hA : Aft a a' l₁ l₂ (nextAct F c)) : ∃ p', SR p' ∧ Rel F a' p' := by
  obtain ⟨hR, hkd, hcnt⟩ := hT
  have hall : ∀ {e : Nat}, ncr (evsOf (p.queues 1)) ≤ e → All2 (TR F e) l₁ m₁ ∧ All2 (TR F e) l₂ m₂ := fun he =>
    ⟨h1.mono fun _ _ h => h.mono he, h2.mono fun _ _ h => h.mono he⟩
  have hE := (reach_facts h0 hpm hp).2.1
  have hps1 := pend_le s
  have hk : c.k + 1 < F := Classical.byContradiction fun hk => by
    simp only [nextAct, hk, ite_false, stuck, Aft] at hA
    obtain ⟨_, _, _, _, h, _⟩ := hA; simp at h
  have hAd : Adm c.rx := ⟨hkd, by omega⟩
  obtain ⟨s1, hN, hM⟩ := code_step hR hAd hk
  obtain ⟨p1, hp1, hpt1, hq1, hab1⟩ := nexts_run hN hp habp hpt
  have hpe := nexts_pend hN
  rcases hM with ⟨hps, hna⟩ | ⟨hps, hna⟩ | ⟨m, s', hps, hna, hR'⟩ | ⟨q, kk, hps, hna, hget⟩ |
      ⟨t, s', hps, -, hna, hR'⟩
  · -- abort
    rw [hna] at hA; subst hA
    let p' : Supervisor.Sys.Sys := { p1 with aborted := true }
    have hS : Supervisor.Sys.SStep p1 p' := run_of hab1 hpt1 (by rw [hps]; rfl)
    refine ⟨p', .step hp1 hS, by simp [p', hq, hq1], rfl, ?_⟩
    simp only [p', ht, hpt1, hq1]
    exact h1.append (.cons ⟨nexts_R hN hR, hkd, by omega⟩ h2)
  · -- exit
    rw [hna] at hA; subst hA
    let p' : Supervisor.Sys.Sys := { p1 with threads := m₁ ++ m₂ }
    have hS : Supervisor.Sys.SStep p1 p' := run_of hab1 hpt1 (by rw [hps]; rfl)
    refine ⟨p', .step hp1 hS, by simp [p', hq, hq1], by simp [p', hab, hab1], ?_⟩
    simp only [p', hq1]; exact h1.append h2
  · -- put
    rw [hna] at hA; subst hA
    let p' : Supervisor.Sys.Sys := { p1 with threads := m₁ ++ s' :: m₂, queues := p1.push m.q m }
    have hS : Supervisor.Sys.SStep p1 p' := run_of hab1 hpt1 (by rw [hps]; rfl)
    have he : ncr (evsOf (p'.queues 1)) = ncr (evsOf (p.queues 1)) + ncr (evsOf [m]) := by
      simp only [p', evs_push, ncr_append, hq1]
    obtain ⟨g1, g2⟩ := hall (e := ncr (evsOf (p'.queues 1))) (by omega)
    have hpp := put_pend hps
    refine ⟨p', .step hp1 hS, ?_, by simp [p', hab, hab1], g1.append (.cons ⟨hR', hkd, ?_⟩ g2)⟩
    · funext i; simp [p', Proc.push, hq, hq1]
    · show ncr c.rx ≤ _ + pend s'; omega
  · -- get
    rw [hna] at hA
    obtain ⟨m, rest, s'', hqm, hk', rfl⟩ := hA
    obtain ⟨hq0, hp0, hkk⟩ := get_shape hps
    subst hq0
    cases m with
    | Logged _ => simp at hk'
    | Rec r =>
      simp only [Option.some.injEq] at hk'; subst hk'
      have hr : Msg.Rec r ∈ p1.queues 0 := by rw [hq1, ← hq, hqm]; simp
      have hrk := (reach_facts h0 hpm hp1).1 0 r hr
      have hr1 : ncr [r] ≤ 1 := by simp [ncr, List.countP_cons]; split <;> simp
      have hAd' : Adm (c.rx ++ [r]) := ⟨by
          intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hkd x hx
          · exact hrk, by rw [ncr_append]; omega⟩
      obtain ⟨s', hks, hR'⟩ := hget r hAd'
      obtain ⟨r', hr', hpr⟩ := hkk _ _ hks
      cases hr'
      let p' : Supervisor.Sys.Sys := { p1 with threads := m₁ ++ s' :: m₂, queues := p1.pop 0 rest }
      have hS : Supervisor.Sys.SStep p1 p' :=
        run_of hab1 hpt1 (by rw [hps]; exact ⟨.Rec r, rest, s', by rw [hq1, ← hq]; exact hqm, hks, rfl⟩)
      have he : ncr (evsOf (p'.queues 1)) = ncr (evsOf (p.queues 1)) := by simp [p', evs_pop0, hq1]
      obtain ⟨g1, g2⟩ := hall (e := ncr (evsOf (p'.queues 1))) (by omega)
      refine ⟨p', .step hp1 hS, ?_, by simp [p', hab, hab1], g1.append (.cons ⟨hR', ?_, ?_⟩ g2)⟩
      · funext i; simp [p', Proc.pop, hq, hq1]
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hkd x hx
        · exact hrk
      · show ncr (c.rx ++ [r]) ≤ _ + pend s'; rw [ncr_append]; omega
  · -- spawn
    rw [hna] at hA; subst hA
    let p' : Supervisor.Sys.Sys := { p1 with threads := m₁ ++ s' :: m₂ ++ [t] }
    have hS : Supervisor.Sys.SStep p1 p' := run_of hab1 hpt1 (by rw [hps]; rfl)
    have hp' : SR p' := .step hp1 hS
    obtain ⟨hs0, hs1, hsh⟩ := spawn_shape hps
    have hTs : TR F (ncr (evsOf (p'.queues 1))) (codeOf t) t := TR_spawn hsh (pm_lt hpm h0 hp' t (by simp [p']))
    have he : ncr (evsOf (p'.queues 1)) = ncr (evsOf (p.queues 1)) := by simp [p', hq1]
    obtain ⟨g1, g2⟩ := hall (e := ncr (evsOf (p'.queues 1))) (by omega)
    refine ⟨p', hp', by simp [p', hq, hq1], by simp [p', hab, hab1], ?_⟩
    have hTc : TR F (ncr (evsOf (p'.queues 1))) (.code { c with k := c.k + 1 }) s' :=
      ⟨hR', hkd, by show ncr c.rx ≤ _ + pend s'; omega⟩
    exact (g1.append (.cons hTc g2)).append (.cons hTs .nil)

/-- **The simulation.** Every step of the mixed system is matched by steps of the machine
system, and the relation is kept. -/
theorem sim (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {a a' : MSys} {p : Supervisor.Sys.Sys} (hp : SR p) (hr : Rel F a p) (hs : MStep F a a') :
    ∃ p', SR p' ∧ Rel F a' p' := by
  obtain ⟨hq, habe, hall⟩ := hr
  obtain ⟨l₁, t, l₂, hab, ht, hA⟩ := run_cases hs
  rw [ht] at hall
  obtain ⟨m₁, s, m₂, hpt, h1, hT, h2⟩ := hall.split
  have habp : p.aborted = false := by rw [← habe]; exact hab
  cases t with
  | mach s0 =>
    cases hT
    exact sim_mach h0 hpm hp hq hab habp ht hpt h1 h2 hA
  | code c => exact sim_code h0 hpm hp hq hab habp ht hpt h1 h2 hT hA

theorem mreach_rel (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {a : MSys} (h : MReach F nw nj pm a) : ∃ p, SR p ∧ Rel F a p := by
  induction h with
  | init => exact ⟨_, .init, rfl, rfl, .cons rfl .nil⟩
  | step _ hs ih =>
    obtain ⟨p, hp, hr⟩ := ih
    exact sim h0 hpm hp hr hs

/-! ## The system theorems, for the optimized threads -/

open Supervisor.Sys Supervisor Supervisor.CoreRefines in
/-- **Safety, optimized.** No thread of the system whose supervisor, monitors and workers run
as compiled at `-O2` ever aborts the program. -/
theorem opt_safe (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {a : MSys} (h : MReach F nw nj pm a) : a.aborted = false := by
  obtain ⟨p, hp, -, hab, -⟩ := mreach_rel h0 hpm h
  rw [hab]; exact sys_safe h0 hpm hp

open Supervisor.Sys Supervisor Supervisor.CoreRefines in
/-- **The output is a model behaviour, optimized.** -/
theorem opt_refines (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {a : MSys} (h : MReach F nw nj pm a) : a.queues 1 = [] ∨ ∃ log t evs, Replays (init nw.toNat nj.toNat) log t ∧
      LogIs (a.queues 1) (INITr :: log ++ evs) ∧ evs.length ≤ 1 := by
  obtain ⟨p, hp, hq, -, -⟩ := mreach_rel h0 hpm h
  rw [hq]; exact sys_refines h0 hpm hp

open Supervisor.Sys Supervisor Supervisor.CoreRefines in
/-- **The end, optimized.** When every thread has returned, the trace is INIT, a model run,
END; every job is done, no worker is busy or down, and no message is left. -/
theorem opt_settled (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {a : MSys} (h : MReach F nw nj pm a) (hend : a.threads = []) : ∃ c, Supervisor.Live.Reach nw nj c ∧
      LogIs (a.queues 1) (INITr :: c.log ++ [ENDr]) ∧ a.queues 0 = [] ∧
      allDone (abs c.sh.s) ∧ ∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle := by
  obtain ⟨p, hp, hq, -, hall⟩ := mreach_rel h0 hpm h
  rw [hend] at hall
  rw [hq]; exact sys_settled h0 hpm hp hall.nil_left

end sim

end OptSys
