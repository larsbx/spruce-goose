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
  Core.STOP Core.CRASH Supervisor.Wire.PROBE

theorem next_pend {s s' : St} (h : prog s = some (.next s')) : pend s' ≤ pend s := by
  rcases s with ⟨pc, l⟩ | ⟨pc, l⟩ | ⟨pc, l⟩ <;> cases pc <;> simp [pend] at h ⊢ <;>
    unwind h <;> (try simp only [Option.some.injEq, Act.next.injEq] at h) <;> (try subst h) <;> simp [pend, ncr] at *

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

end OptSys
