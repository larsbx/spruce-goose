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

end OptSys
