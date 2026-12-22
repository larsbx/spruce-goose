import Supervisor.Threads
import Supervisor.OptCalls
import Supervisor.CoreDriver

/-!
# The optimized threads, observed as `GooseRt.Run` observes a thread

`GooseRt.Run` sees a thread only through its atomic actions: put, get, spawn, exit,
abort. A thread is therefore determined by the function from the messages it has
received to its next action. Both sides are given as that function here, with a
budget `b` of actions and the received messages `O`:

* `mobs`: the machine of `Threads.lean` (`Threads.prog`), action by action;
* `oobs`: the optimized tree (`CoreOpt.lean`) under `GooseSem`, whose effects log
  their requests and halt when the budget or the messages run out.

`Eqv` says the two agree: the same requests in the same order, ending the same way
(an abort's requests before it are irrelevant: the program ends).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptThreads
open GS GooseRt Threads OptRefines Supervisor.CoreRefines

inductive Fin where
  | exit | abort | halt
  deriving DecidableEq, Repr

/-- A message as the optimized code holds it. -/
def encMsg : Msg → V
  | .Rec r => encRec r
  | .Logged m => .tag 0 [encRec m.ev, .bool m.ok, .arr (m.v.map .int)]

/-- A spawn's request: the specialization the new thread runs, and its arguments. -/
def spawnReq : St → Option V
  | .monitor .p0 l => some (rqSpawn 32 [.int l.w, .int l.job, .int l.attempt, .int l.pm])
  | .supervisor .p0 l => some (rqSpawn 7 [.int l.nw, .int l.nj, .bool l.live, .int l.pm])
  | _ => none

/-- The machine's requests with budget `b` on messages `O`, within `n` steps. -/
def mobs : Nat → St → List Core.Rec → Nat → Option (List V × Fin)
  | 0, _, _, _ => none
  | n + 1, s, O, b =>
    match prog s with
    | none => some ([], .abort)
    | some (.next s') => mobs n s' O b
    | some (.put m s') => match b with
      | 0 => some ([rqPut m.q (encMsg m)], .halt)
      | b + 1 => (mobs n s' O b).map fun (l, f) => (rqPut m.q (encMsg m) :: l, f)
    | some (.get q k) => match b, O with
      | b + 1, r :: O' => match k (.Rec r) with
        | some s' => (mobs n s' O' b).map fun (l, f) => (rqGet q :: l, f)
        | none => none
      | _, _ => some ([rqGet q], .halt)
    | some (.spawn t s') => match spawnReq t with
      | none => none
      | some rq => match b with
        | 0 => some ([rq], .halt)
        | b + 1 => (mobs n s' O b).map fun (l, f) => (rq :: l, f)
    | some .exit => some ([], .exit)

/-- The store a thread starts on: an empty log, the messages it will receive, its budget,
and the iteration bound of its unbounded loops. -/
def σ0 (O : List Core.Rec) (b F : Nat) : Store := fun j =>
  if j = LOG then .arr [] else if j = ORC then .arr (O.map encRec)
  else if j = BUDGET then .int b else if j = FUEL then .int F else .unit

/-- The optimized thread `sp` on `args`: its log and how it ended; `none` if it is stuck
or undefined (a theorem's job to exclude). -/
def oobs (n sp : Nat) (args : List V) (O : List Core.Rec) (b F : Nat) : Option (List V × Fin) :=
  match CoreOpt.prog sp with
  | none => none
  | some (ps, body) =>
    match bindAll (σ0 O b F) ps (argv args) with
    | none => none
    | some σ =>
      match ev (calls CoreOpt.prog n) body σ with
      | .ok (.halt, σ') => (asArr (σ' LOG)).map (·, .halt)
      | .ok (.v _, σ') => (asArr (σ' LOG)).map (·, .exit)
      | .ok _ => none
      | .error .abort => some ([], .abort)
      | .error _ => none

def encL (m : Logged) : V := encMsg (.Logged m)

/-- The store `main`'s segment starts on: the Logged messages it will receive, its budget
and the bound of its loop. -/
def σm (O : List Logged) (b F : Nat) : Store := GS.upd (σ0 [] b F) ORC (.arr (O.map encL))

/-- The segment on `args`, run with budget `b` and loop bound `F`. -/
def mainRun (n : Nat) (args : List V) (O : List Logged) (b F : Nat) : Option Res :=
  match CoreOpt.prog 0 with
  | none => none
  | some (ps, body) => (bindAll (σm O b F) ps (argv args)).map (ev (calls CoreOpt.prog n) body)

def norm (r : List V × Fin) : List V × Fin := if r.2 = .abort then ([], .abort) else r

/-- Both defined, and the same actions. -/
def Eqv (a b : Option (List V × Fin)) : Prop := ∃ x y, a = some x ∧ b = some y ∧ norm x = norm y

/-! ## The worker, contained, and its monitor -/

/-- The monitor's machine state on spawn, as the supervisor builds it. -/
def monSt (w job attempt pm : Int) : St :=
  .monitor .p0 { (default : monitorL) with w := w, job := job, attempt := attempt, pm := pm }

/-- The simp set that runs a thread on both sides. -/
syntax "tr" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tr) => `(tactic| tr [])
  | `(tactic| tr [$xs,*]) => `(tactic| simp [Eqv, norm, oobs, mobs, prog, monitor_at, worker, poisoned,
      contained, emod, ckI, CoreOpt.prog, CoreOpt.sp32, CoreOpt.sp33, CoreOpt.prog, calls, σ0,
      argv, bindAll, effect, perform, logs, rqPut, encMsg, encRec, Msg.q, ev, seqV, seqS, seqL, seqP, need,
      ret1, deref, asBool, asInt, asArr, bop, fits, upd, LOG, ORC, BUDGET, FUEL, Core.COMPLETE, Core.CRASH, failure, Alternative.failure, $xs,*])

theorem monitor_obs (n : Nat) (w job attempt pm : Int) (hpm : pm < 2 ^ 63) (O : List Core.Rec) (b F : Nat) :
    Eqv (oobs (n + 2) 32 [.int w, .int job, .int attempt, .int pm] O b F)
        (mobs 3 (monSt w job attempt pm) O b) := by
  by_cases hp : 0 < pm
  · have h0 : pm ≠ 0 := by omega
    have h1 : -9223372036854775808 ≤ pm - 1 ∧ pm - 1 < 9223372036854775808 := by omega
    by_cases hq : job % pm = pm - 1 ∧ attempt = 0
    · cases b <;> tr [monSt, hp, h0, h1, hq]
    · by_cases hm : job % pm = pm - 1
      · have ha : attempt ≠ 0 := fun h => hq ⟨hm, h⟩
        cases b <;> tr [monSt, hp, h0, h1, hm, ha]
      · cases b <;> tr [monSt, hp, h0, h1, hm]
  · cases b <;> tr [monSt, hp]

/-! ## `alpha`, inlined: one term for every copy

The optimizer inlines `alpha` into `emit` and `emit` into the supervisor, so its body
appears once per call site, with fresh variable ids. `alphaE` is that body as a
function of its ids; each copy is `alphaE` at its ids by `rfl`, and `alpha_ev` gives
its meaning once. -/

def slotArms (xb : Nat) : List (Pat × Option Nat × E) :=
  [((.tags [0]), none, (.lit (.int (-1 : Int)))), ((.tags [2]), none, (.lit (.int (-2 : Int)))),
   ((.tags [1]), (some xb), (.fld (.var xb) 0))]

def jobArms : List (Pat × Option Nat × E) :=
  [((.tags [0]), none, (.lit (.int (0 : Int)))), ((.tags [1]), none, (.lit (.int (1 : Int)))),
   ((.tags [2]), none, (.lit (.int (2 : Int)))), ((.tags [3]), none, (.lit (.int (3 : Int))))]

def alphaB0 (o x xd xb : Nat) : E :=
  .blk [.push 82 (.var o) (.inl 12 (.blk [.decl [xd] (.var x)] (.mtch (.var xd) (slotArms xb))))] (.lit .unit)

def alphaB1 (o y yd : Nat) : E :=
  .blk [.push 82 (.var o) (.inl 13 (.blk [.decl [yd] (.var y)] (.mtch (.var yd) jobArms)))] (.lit .unit)

def alphaE (src sr m o x xd xb y yd : Nat) : E :=
  .inl 11 (.blk [.decl [sr] (.var src), .decl [o] (.addr (.fld (.var m) 2)), .clear (.var o),
    .push 82 (.var o) (.fld (.var sr) 2), .push 82 (.var o) (.fld (.var sr) 3),
    .forA x (.fld (.var sr) 0) (alphaB0 o x xd xb)] (.forA y (.fld (.var sr) 1) (alphaB1 o y yd)))

theorem sp10_alpha : CoreOpt.sp10.2 = .blk [.decl [278] (.mk 0 [.var 275, .var 276, .arrLit []]),
    alphaE 277 279 278 280 281 282 283 284 285, .eff (.qput 1) [.var 278]] (.lit .unit) := rfl

/-- `alpha`'s output for `g`. -/
def alist (g : Core.Sup) : List Int := [g.crashes, g.restarts] ++ g.slot.map slotC ++ g.job.map jobC

/-- What `alpha` leaves: the message's third field holds `alist g`, and only `alpha`'s own
variables and the message changed. -/
def AlphaPost (m e1 e2 : V) (g : Core.Sup) (ids : List Nat) (mid : Nat) (σ σ' : Store) : Prop :=
  σ' mid = .tag 0 [e1, e2, .arr ((alist g).map .int)] ∧ ∀ j, j ∉ ids → j ≠ mid → σ' j = σ j

/-- The slot loop's body, for one slot: one code pushed, and only the body's variables
and the message changed. -/
theorem alpha_b0 (c : Calls) (o x xd xb m : Nat) (σ : Store) (s : Core.Slot) (e1 e2 : V) (zs : List Int)
    (hx : x ≠ o) (hxd : xd ≠ o) (hxb : xb ≠ o) (hxdx : xd ≠ x) (hmo : m ≠ o)
    (hmx : m ≠ x) (hmxd : m ≠ xd) (hmxb : m ≠ xb)
    (ho : σ o = .ref m [2]) (hm : σ m = .tag 0 [e1, e2, .arr (zs.map .int)]) (hz : zs.length < 82) :
    ∃ σ', ev c (alphaB0 o x xd xb) (upd σ x (encSlot s)) = .ok (.v .unit, σ') ∧
      σ' m = .tag 0 [e1, e2, .arr ((zs ++ [slotC s]).map .int)] ∧ σ' o = σ o ∧
      ∀ j, j ≠ x → j ≠ xd → j ≠ xb → j ≠ m → σ' j = σ j := by
  cases s <;>
  simp [alphaB0, slotArms, encSlot, slotC, ev, ret, seqV, seqS, seqL, seqP, arm, need, ret1, bindAll, deref,
    getAt, GS.setAt, asInt, asBool, asArr, asTag, Pat.hit, upd, ho, hm, hz, hx, hxd, hxb, hxdx, hmo, hmx, hmxd,
    hmxb, hmo.symm, hmx.symm, hmxd.symm, hmxb.symm, hx.symm, hxd.symm, hxdx.symm, hxb.symm] <;>
  first | omega | (intro j h1 h2 h3 h4; simp [h1, h2, h3, h4]) | skip

/-- The job loop's body, for one job. -/
theorem alpha_b1 (c : Calls) (o y yd m : Nat) (σ : Store) (s : Core.JobSt) (e1 e2 : V) (zs : List Int)
    (hy : y ≠ o) (hyd : yd ≠ o) (hydy : yd ≠ y) (hmo : m ≠ o) (hmy : m ≠ y) (hmyd : m ≠ yd)
    (ho : σ o = .ref m [2]) (hm : σ m = .tag 0 [e1, e2, .arr (zs.map .int)]) (hz : zs.length < 82) :
    ∃ σ', ev c (alphaB1 o y yd) (upd σ y (encJob s)) = .ok (.v .unit, σ') ∧
      σ' m = .tag 0 [e1, e2, .arr ((zs ++ [jobC s]).map .int)] ∧ σ' o = σ o ∧
      ∀ j, j ≠ y → j ≠ yd → j ≠ m → σ' j = σ j := by
  cases s <;>
  simp [alphaB1, jobArms, encJob, jobC, ev, seqV, seqS, seqP, arm, need, ret1, bindAll, deref,
    getAt, GS.setAt, asArr, asTag, Pat.hit, upd, ho, hm, hz, hy, hyd, hydy, hmo, hmy, hmyd,
    hmo.symm, hmy.symm, hmyd.symm, hy.symm, hyd.symm, hydy.symm] <;>
  (intro j h1 h2 h3; simp [h1, h2, h3])

theorem take_succ_map {α β : Type} (l : List α) (f : α → β) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).map f = (l.take k).map f ++ [f l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil]

/-- The slot loop, whole. -/
theorem alpha_loop0 (c : Calls) (o x xd xb m : Nat) (σ : Store) (sl : List Core.Slot) (e1 e2 : V) (pre : List Int)
    (hx : x ≠ o) (hxd : xd ≠ o) (hxb : xb ≠ o) (hxdx : xd ≠ x) (hmo : m ≠ o)
    (hmx : m ≠ x) (hmxd : m ≠ xd) (hmxb : m ≠ xb)
    (ho : σ o = .ref m [2]) (hm : σ m = .tag 0 [e1, e2, .arr (pre.map .int)]) (hz : pre.length + sl.length ≤ 82) :
    ∃ σ', loop (fun v σ => ev c (alphaB0 o x xd xb) (upd σ x v)) (sl.map encSlot) σ = .ok (.v .unit, σ') ∧
      σ' m = .tag 0 [e1, e2, .arr ((pre ++ sl.map slotC).map .int)] ∧ σ' o = σ o ∧
      ∀ j, j ≠ x → j ≠ xd → j ≠ xb → j ≠ m → σ' j = σ j := by
  have := loop_inv sl encSlot (fun v σ => ev c (alphaB0 o x xd xb) (upd σ x v))
    (fun k σ' => σ' m = .tag 0 [e1, e2, .arr ((pre ++ (sl.take k).map slotC).map .int)] ∧ σ' o = σ o ∧
      ∀ j, j ≠ x → j ≠ xd → j ≠ xb → j ≠ m → σ' j = σ j)
    (fun k hk σ1 ⟨h1, h2, h3⟩ => by
      obtain ⟨σ2, hb, hm2, ho2, hf2⟩ := alpha_b0 c o x xd xb m σ1 sl[k] e1 e2 (pre ++ (sl.take k).map slotC)
        hx hxd hxb hxdx hmo hmx hmxd hmxb (h2.trans ho) (by simpa using h1)
        (by simp [List.length_take]; omega)
      refine ⟨σ2, hb, ?_, ho2.trans h2, fun j a b c d => (hf2 j a b c d).trans (h3 j a b c d)⟩
      rw [hm2, take_succ_map _ _ _ hk]; simp)
    σ ⟨by simpa using hm, rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨σ', h, h1, h2, h3⟩ := this
  exact ⟨σ', h, by simpa using h1, h2, h3⟩

/-- The job loop, whole. -/
theorem alpha_loop1 (c : Calls) (o y yd m : Nat) (σ : Store) (jl : List Core.JobSt) (e1 e2 : V) (pre : List Int)
    (hy : y ≠ o) (hyd : yd ≠ o) (hydy : yd ≠ y) (hmo : m ≠ o) (hmy : m ≠ y) (hmyd : m ≠ yd)
    (ho : σ o = .ref m [2]) (hm : σ m = .tag 0 [e1, e2, .arr (pre.map .int)]) (hz : pre.length + jl.length ≤ 82) :
    ∃ σ', loop (fun v σ => ev c (alphaB1 o y yd) (upd σ y v)) (jl.map encJob) σ = .ok (.v .unit, σ') ∧
      σ' m = .tag 0 [e1, e2, .arr ((pre ++ jl.map jobC).map .int)] ∧ σ' o = σ o ∧
      ∀ j, j ≠ y → j ≠ yd → j ≠ m → σ' j = σ j := by
  have := loop_inv jl encJob (fun v σ => ev c (alphaB1 o y yd) (upd σ y v))
    (fun k σ' => σ' m = .tag 0 [e1, e2, .arr ((pre ++ (jl.take k).map jobC).map .int)] ∧ σ' o = σ o ∧
      ∀ j, j ≠ y → j ≠ yd → j ≠ m → σ' j = σ j)
    (fun k hk σ1 ⟨h1, h2, h3⟩ => by
      obtain ⟨σ2, hb, hm2, ho2, hf2⟩ := alpha_b1 c o y yd m σ1 jl[k] e1 e2 (pre ++ (jl.take k).map jobC)
        hy hyd hydy hmo hmy hmyd (h2.trans ho) (by simpa using h1)
        (by simp [List.length_take]; omega)
      refine ⟨σ2, hb, ?_, ho2.trans h2, fun j a b c => (hf2 j a b c).trans (h3 j a b c)⟩
      rw [hm2, take_succ_map _ _ _ hk]; simp)
    σ ⟨by simpa using hm, rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨σ', h, h1, h2, h3⟩ := this
  exact ⟨σ', h, by simpa using h1, h2, h3⟩

/-- **`alpha`, inlined anywhere.** On the `Sup` that `src` refers to, it leaves `alist g`
in the message's third field, and changes nothing but its own variables and the message. -/
theorem alpha_ev (c : Calls) (src sr m o x xd xb y yd rt : Nat) (pth : List Nat) (σ : Store) (g : Core.Sup)
    (e1 e2 : V) (zs0 : List V)
    (hd : [rt, m, sr, o, x, xd, xb, y, yd].Nodup)
    (hsrc : σ src = .ref rt pth) (hg : getAt (σ rt) pth = some (encSup g))
    (hm : σ m = .tag 0 [e1, e2, .arr zs0]) (hL : g.slot.length ≤ 16 ∧ g.job.length ≤ 64) :
    ∃ σ', ev c (alphaE src sr m o x xd xb y yd) σ = .ok (.v .unit, σ') ∧
      σ' m = .tag 0 [e1, e2, .arr ((alist g).map .int)] ∧
      ∀ j, j ∉ [sr, o, x, xd, xb, y, yd, m] → σ' j = σ j := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hd
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, ⟨m1, m2, m3, m4, m5, m6, m7⟩, ⟨s1, s2, s3, s4, s5, s6⟩,
    ⟨o1, o2, o3, o4, o5⟩, ⟨x1, x2, x3, x4⟩, ⟨d1, d2, d3⟩, ⟨b1, b2⟩, y1, -⟩ := hd
  simp [alphaE, ev, seqV, seqS, seqL, seqP, need, ret1, bindAll, deref, getAt, GS.setAt, asArr, asTag,
    asInt, upd, hsrc, hm, hg, encSup, r1, r2, r3, r4, r5, r6, r7, r8, m1, m2, m3, m4, m5, m6, m7, s1, s2, s3, s4, s5, s6, o1, o2, o3, o4, o5, x1, x2, x3, x4, d1, d2, d3, b1, b2, y1, (Ne.symm r1), (Ne.symm r2), (Ne.symm r3), (Ne.symm r4), (Ne.symm r5), (Ne.symm r6), (Ne.symm r7), (Ne.symm r8), (Ne.symm m1), (Ne.symm m2), (Ne.symm m3), (Ne.symm m4), (Ne.symm m5), (Ne.symm m6), (Ne.symm m7), (Ne.symm s1), (Ne.symm s2), (Ne.symm s3), (Ne.symm s4), (Ne.symm s5), (Ne.symm s6), (Ne.symm o1), (Ne.symm o2), (Ne.symm o3), (Ne.symm o4), (Ne.symm o5), (Ne.symm x1), (Ne.symm x2), (Ne.symm x3), (Ne.symm x4), (Ne.symm d1), (Ne.symm d2), (Ne.symm d3), (Ne.symm b1), (Ne.symm b2), (Ne.symm y1)]
  have hz := hL
  obtain ⟨σ6, hl0, hm6, ho6, hf6⟩ := alpha_loop0 c o x xd xb m
    (upd (upd (upd (upd (upd σ sr (V.ref rt pth)) o (V.ref m [2])) m (V.tag 0 [e1, e2, V.arr []])) m
      (V.tag 0 [e1, e2, V.arr [V.int g.crashes]])) m (V.tag 0 [e1, e2, V.arr [V.int g.crashes, V.int g.restarts]]))
    g.slot e1 e2 [g.crashes, g.restarts] (Ne.symm o1) (Ne.symm o2) (Ne.symm o3) (Ne.symm x1) m2 m3 m4 m5
    (by simp [upd, m2, m1, Ne.symm m2, Ne.symm m1, Ne.symm s1]) (by simp [upd]) (by simp; omega)
  have hsr6 : σ6 sr = .ref rt pth := by
    rw [hf6 sr s2 s3 s4 (Ne.symm m1)]; simp [upd, m1, s1, Ne.symm m1, Ne.symm s1]
  have hrt6 : σ6 rt = σ rt := by
    rw [hf6 rt r4 r5 r6 r1]; simp [upd, r1, r2, r3]
  rw [hl0]
  simp [hsr6, hrt6, hg, encSup, deref, asTag, asArr, Option.bind]
  obtain ⟨σ7, hl1, hm7, ho7, hf7⟩ := alpha_loop1 c o y yd m σ6 g.job e1 e2
    ([g.crashes, g.restarts] ++ g.slot.map slotC) (Ne.symm o4) (Ne.symm o5) (Ne.symm y1) m2 m6 m7
    (by rw [ho6]; simp [upd, m2, Ne.symm m2, Ne.symm s1]) (by rw [hm6]) (by simp; omega)
  refine ⟨σ7, by simp [hl1], by rw [hm7]; simp [alist], fun j h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  rw [hf7 j h6 h7 h8, hf6 j h3 h4 h5 h8]
  simp [upd, h1, h2, h8]

/-- A `Logged` message as the optimized code builds it. -/
def logged (r : Core.Rec) (ok : Bool) (g : Core.Sup) : Msg := .Logged ⟨r, ok, alist g⟩

/-- **`emit`, called.** On the `Sup` at `rt`/`pth` (outside emit's variables), it puts the
`Logged` message of `r`, `ok` and `alist g` on queue 1 and changes nothing else but its own
variables (`perform`: with no budget left, the put is the thread's next action). -/
theorem emit_call (n : Nat) (r : Core.Rec) (ok : Bool) (g : Core.Sup) (rt : Nat) (pth : List Nat)
    (σ : Store) (hrt : rt < 275 ∨ 285 < rt) (hg : getAt (σ rt) pth = some (encSup g))
    (hL : g.slot.length ≤ 16 ∧ g.job.length ≤ 64) :
    ∃ σ', (∀ j, (j < 275 ∨ 285 < j) → σ' j = σ j) ∧
      calls CoreOpt.prog (n + 1) 10 [encRec r, .bool ok, .ref rt pth] σ =
        perform σ' (rqPut 1 (encMsg (logged r ok g))) (fun σ => .ok (.v .unit, σ)) := by
  have hn : rt ≠ 275 ∧ rt ≠ 276 ∧ rt ≠ 277 ∧ rt ≠ 278 := by omega
  obtain ⟨σ', ha, hm', hf'⟩ := alpha_ev (calls CoreOpt.prog n) 277 279 278 280 281 282 283 284 285 rt pth
    (upd (upd (upd (upd σ 275 (encRec r)) 276 (.bool ok)) 277 (.ref rt pth)) 278
      (.tag 0 [encRec r, .bool ok, .arr []])) g (encRec r) (.bool ok) []
    (by simp [List.nodup_cons]; omega) (by simp [upd]) (by simp [upd, hn, hg]) (by simp [upd]) hL
  refine ⟨σ', fun j hj => ?_, ?_⟩
  · have : j ≠ 275 ∧ j ≠ 276 ∧ j ≠ 277 ∧ j ≠ 278 := by omega
    rw [hf' j (by simp; omega)]; simp [upd, this]
  · have hp : CoreOpt.sp10.1 = [275, 276, 277] := rfl
    simp only [calls, CoreOpt.prog, sp10_alpha, hp, argv, bindAll]
    simp [ev, seqS, seqV, seqL, need, ret1, upd, effect]
    simp only [bindAll, ha, hm', deref]
    simp only [encMsg, logged, perform]
    cases σ' BUDGET <;> simp
    rename_i b; by_cases h : 0 < b <;> simp [h]

end OptThreads
