import Supervisor.OptRefines

/-!
# Calls between optimized specializations

`OptRefines` proves each leaf specialization against `Core` for any `Calls`. Here a
call through `calls CoreOpt.prog` is summarized once (`Does`): for every caller store
holding `sh` at `R`, the call returns a fixed value, leaves `sh'` at `R`, and writes
nothing outside the callee's locals. `receive` and `dispatch` are then proved from
these summaries.
-/

namespace OptCalls
open GS OptRefines Supervisor.CoreRefines

/-- A call of `sp` on `vs` from any store holding `sh` at `R`: it returns `x`, leaves
`sh'`, and changes nothing outside `lo..hi` but `R`. `f` gives the store it leaves. -/
def Does (n sp : Nat) (vs : List V) (lo hi : Nat) (sh : Core.Shell) (x : V) (sh' : Core.Shell) : Prop :=
  ∃ f : Store → Store, ∀ σ, σ R = encShell sh →
    calls CoreOpt.prog (n + 1) sp vs σ = .ok (.v x, f σ) ∧ f σ R = encShell sh' ∧
      ∀ j, j ≠ R → (j < lo ∨ hi < j) → f σ j = σ j

theorem Does.mono {n sp vs lo hi lo' hi' sh x sh'} (h : Does n sp vs lo hi sh x sh')
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : Does n sp vs lo' hi' sh x sh' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun σ hσ => have ⟨a, b, c⟩ := hf σ hσ; ⟨a, b, fun j hj hr => c j hj (by omega)⟩⟩

/-- The store a call leaves: `x` at the root, the callee's locals `lo..hi` as in `g`, the
rest as in `σ`. -/
def over (σ : Store) (lo hi : Nat) (x : V) (g : Store) : Store :=
  fun j => if j = R then x else if lo ≤ j ∧ j ≤ hi then g j else σ j

/-- A summary as one rewrite whose only side condition is the root. -/
theorem Does.eq {n sp vs lo hi sh x sh'} (h : Does n sp vs lo hi sh x sh') :
    ∃ g : Store → Store, ∀ σ, σ R = encShell sh →
      calls CoreOpt.prog (n + 1) sp vs σ = .ok (.v x, over σ lo hi (encShell sh') (g σ)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun σ hσ => ?_⟩
  obtain ⟨e, hR, hfr⟩ := hf σ hσ
  rw [e]
  congr 2
  funext j
  simp only [over]
  split
  · subst j; exact hR
  · split
    · rfl
    · exact hfr j (by assumption) (by omega)

/-- Rewrite with call summaries, discharging their side conditions (the root holds the
shell; a variable lies outside the callee's frame) with `ds`. -/
syntax "calls!" "[" Lean.Parser.Tactic.simpLemma,* "]" "using" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| calls! [$xs,*] using [$ds,*]) => `(tactic| simp (disch := simp [upd, over, R, encShell, encSup, $ds,*]) only [$xs,*])

/-- The specialization `apply`'s dispatch picks for an event. -/
def spOf : Core.Ev → Nat
  | .Submit _ => 18 | .Take _ => 20 | .Complete _ => 23 | .Crash _ => 25 | .Restart _ => 26

/-- The variant index of an event. -/
def tagOf : Core.Ev → Nat
  | .Submit _ => 0 | .Take _ => 1 | .Complete _ => 2 | .Crash _ => 3 | .Restart _ => 4

/-- An event's fields. -/
def fieldsOf (e : Core.Ev) : List V :=
  match encEv e with | .tag _ fs => fs | _ => []

/-- Reading an event's tag, and the dispatcher's table at it. -/
theorem asTag_encEv (e : Core.Ev) : asTag (encEv e) = some (tagOf e, fieldsOf e) := by
  cases e <;> rfl

theorem table_tagOf (e : Core.Ev) : [18, 20, 23, 25, 26][tagOf e]? = some (spOf e) := by
  cases e <;> rfl

/-- Close a frame goal: every variable outside the frame keeps its value. -/
macro "frame!" : tactic =>
  `(tactic| (intro j hj hr; (try simp only [upd, over]); repeat rw [ite_ne (by omega)]))

open Classical in
/-- A call summary from the callee's `Ag` on the store its parameters are bound in. -/
theorem does_of {α : Type} {n sp lo hi : Nat} {ps : List Nat} {body : E}
    (hP : CoreOpt.prog sp = some (ps, body)) (vs : List V) (encA : α → V) (a : α) (sh sh' : Core.Shell)
    (h : ∀ σ, σ R = encShell sh → ∃ σ1, bindAll σ ps (argv vs) = some σ1 ∧
      (∀ j, j ≠ R → (j < lo ∨ hi < j) → σ1 j = σ j) ∧
      Ag sp lo hi encA σ1 (ev (calls CoreOpt.prog n) body σ1) (some (a, sh'))) :
    Does n sp vs lo hi sh (encA a) sh' := by
  have e : ∀ σ, σ R = encShell sh → ∃ σ', calls CoreOpt.prog (n + 1) sp vs σ = .ok (.v (encA a), σ') ∧
      σ' R = encShell sh' ∧ ∀ j, j ≠ R → (j < lo ∨ hi < j) → σ' j = σ j := by
    intro σ hσ
    obtain ⟨σ1, hb, hf1, hag⟩ := h σ hσ
    simp only [Ag] at hag
    generalize hr : ev (calls CoreOpt.prog n) body σ1 = r at hag
    rcases r with f | ⟨o, σ'⟩
    · cases f <;> simp at hag
    obtain ⟨ho, hR', hf'⟩ := hag
    refine ⟨σ', ?_, hR', fun j hj hl => (hf' j hj hl).trans (hf1 j hj hl)⟩
    simp only [calls, hP]
    rw [hb]
    simp only [hr]
    cases o with
    | v x => simp [outVal] at ho; simp [ho]
    | ret t x =>
      simp only [outVal] at ho
      split at ho
      · subst t; simp at ho; simp [ho]
      · simp at ho
    | brk => simp [outVal] at ho
    | cont => simp [outVal] at ho
    | halt => simp [outVal] at ho
  refine ⟨fun σ => if hσ : σ R = encShell sh then Classical.choose (e σ hσ) else σ, fun σ hσ => ?_⟩
  show _ ∧ _ ∧ _
  simp only [hσ, dite_true]
  exact Classical.choose_spec (e σ hσ)

theorem decode_does (n : Nat) (sh : Core.Shell) (r : Core.Rec) {p : Core.Ev × Bool}
    (hd : Core.decode r = some p) :
    Does n 17 [encRec r] 56 56 sh (.tup [encEv p.1, .bool p.2]) sh := by
  refine does_of (ps := [56]) (body := CoreOpt.sp17.2) rfl _ (fun (p : Core.Ev × Bool) => .tup [encEv p.1, .bool p.2]) p sh sh
    fun σ hσ => ⟨upd σ 56 (encRec r), by simp [argv, bindAll], fun j _ hl => by simp [upd]; omega, ?_⟩
  have := decode_ok (calls CoreOpt.prog n) sh r (upd σ 56 (encRec r)) (by simp [upd]) (by simp [upd, R, hσ])
  rwa [hd] at this

/-- An `apply` call, through the dispatcher's table, as `Core.apply`. -/
theorem apply_does (n : Nat) (sh : Core.Shell) (e : Core.Ev) {b : Bool} {g' : Core.Sup}
    (h : (Core.apply e).run sh.s = some (b, g')) :
    Does n (spOf e) [encEv e, .ref R [0]] 57 87 sh (.bool b) { sh with s := g' } := by
  have os : onShell sh (some (b, g')) = some (b, { sh with s := g' }) := rfl
  have fr : ∀ (σ : Store) (x y : V) (p q : Nat), 57 ≤ p → q = p + 1 → ∀ hi, q ≤ hi →
      ∀ j, j ≠ R → (j < p ∨ hi < j) → upd (upd σ p x) q y j = σ j := by
    intro σ x y p q hp hq hi hqi j _ hj; simp only [upd]; rw [ite_ne (by omega), ite_ne (by omega)]
  cases e with
  | Submit x =>
    refine (does_of (ps := [57, 58]) (body := CoreOpt.sp18.2) (lo := 57) (hi := 60) rfl _ V.bool b sh _
      fun σ hσ => ⟨upd (upd σ 57 (encEv (.Submit x))) 58 (.ref R [0]), by simp [argv, bindAll],
        fun j hj hl => fr σ _ _ 57 58 (by omega) rfl 60 (by omega) j hj hl, ?_⟩).mono (by omega) (by omega)
    have := apply_submit (calls CoreOpt.prog n) sh x.job (upd (upd σ 57 (encEv (.Submit x))) 58 (.ref R [0])) (by simp [upd, encEv]) (by simp [upd]) (by simp [upd, R, hσ])
    rwa [show (Core.apply_Submit ⟨x.job⟩).run sh.s = some (b, g') from h, os] at this
  | Take x =>
    refine (does_of (ps := [61, 62]) (body := CoreOpt.sp20.2) (lo := 61) (hi := 67) rfl _ V.bool b sh _
      fun σ hσ => ⟨upd (upd σ 61 (encEv (.Take x))) 62 (.ref R [0]), by simp [argv, bindAll],
        fun j hj hl => fr σ _ _ 61 62 (by omega) rfl 67 (by omega) j hj hl, ?_⟩).mono (by omega) (by omega)
    have := apply_take (calls CoreOpt.prog n) sh x.w x.job (upd (upd σ 61 (encEv (.Take x))) 62 (.ref R [0])) (by simp [upd, encEv]) (by simp [upd]) (by simp [upd, R, hσ])
    rwa [show (Core.apply_Take ⟨x.w, x.job⟩).run sh.s = some (b, g') from h, os] at this
  | Complete x =>
    refine (does_of (ps := [68, 69]) (body := CoreOpt.sp23.2) (lo := 68) (hi := 75) rfl _ V.bool b sh _
      fun σ hσ => ⟨upd (upd σ 68 (encEv (.Complete x))) 69 (.ref R [0]), by simp [argv, bindAll],
        fun j hj hl => fr σ _ _ 68 69 (by omega) rfl 75 (by omega) j hj hl, ?_⟩).mono (by omega) (by omega)
    have := apply_complete (calls CoreOpt.prog n) sh x.w x.job (upd (upd σ 68 (encEv (.Complete x))) 69 (.ref R [0])) (by simp [upd, encEv]) (by simp [upd])
      (by simp [upd, R, hσ])
    rwa [show (Core.apply_Complete ⟨x.w, x.job⟩).run sh.s = some (b, g') from h, os] at this
  | Crash x =>
    refine (does_of (ps := [76, 77]) (body := CoreOpt.sp25.2) (lo := 76) (hi := 82) rfl _ V.bool b sh _
      fun σ hσ => ⟨upd (upd σ 76 (encEv (.Crash x))) 77 (.ref R [0]), by simp [argv, bindAll],
        fun j hj hl => fr σ _ _ 76 77 (by omega) rfl 82 (by omega) j hj hl, ?_⟩).mono (by omega) (by omega)
    have := apply_crash (calls CoreOpt.prog n) sh x.w (upd (upd σ 76 (encEv (.Crash x))) 77 (.ref R [0])) (by simp [upd, encEv]) (by simp [upd]) (by simp [upd, R, hσ])
    rwa [show (Core.apply_Crash ⟨x.w⟩).run sh.s = some (b, g') from h, os] at this
  | Restart x =>
    refine (does_of (ps := [83, 84]) (body := CoreOpt.sp26.2) (lo := 83) (hi := 87) rfl _ V.bool b sh _
      fun σ hσ => ⟨upd (upd σ 83 (encEv (.Restart x))) 84 (.ref R [0]), by simp [argv, bindAll],
        fun j hj hl => fr σ _ _ 83 84 (by omega) rfl 87 (by omega) j hj hl, ?_⟩).mono (by omega) (by omega)
    have := apply_restart (calls CoreOpt.prog n) sh x.w (upd (upd σ 83 (encEv (.Restart x))) 84 (.ref R [0])) (by simp [upd, encEv]) (by simp [upd]) (by simp [upd, R, hσ])
    rwa [show (Core.apply_Restart ⟨x.w⟩).run sh.s = some (b, g') from h, os] at this

/-- A `check` call on a well-formed state satisfying the invariant: it passes. -/
theorem check_does (n : Nat) (sh : Core.Shell) (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) :
    Does n 28 [.ref R [0]] 88 101 sh .unit sh := by
  refine does_of (ps := [88]) (body := CoreOpt.sp28.2) rfl _ (fun (_ : Unit) => V.unit) () sh sh
    fun σ hσ => ⟨upd σ 88 (.ref R [0]), by simp [argv, bindAll], fun j _ hl => by simp [upd]; omega, ?_⟩
  obtain ⟨σ', e, hR', hf⟩ := check_ok' (calls CoreOpt.prog n) sh hW hI (upd σ 88 (.ref R [0])) (by simp [upd]) (by simp [upd, R, hσ])
  simp only [Ag, e, outVal]
  exact ⟨trivial, hR', hf⟩

/-- `Core.step` taken apart: `decode`, then for a known kind `apply` and a passing `check`. -/
theorem step_parts (g : Core.Sup) (hW : WF g) (hI : Supervisor.Inv (abs g)) (r : Core.Rec)
    (hB : r.kind = Core.CRASH → g.crashes < 2147483647) :
    ∃ e known, Core.decode r = some (e, known) ∧
      (known = false → (Core.step r).run g = some (false, g)) ∧
      (known = true → ∃ b g', (Core.apply e).run g = some (b, g') ∧ WF g' ∧ Supervisor.Inv (abs g') ∧
        (Core.step r).run g = some (b, g')) := by
  have hd := decode_toEv r
  revert hd
  cases hdec : Core.decode r with
  | none => simp
  | some p =>
    obtain ⟨e, known⟩ := p
    intro he
    refine ⟨e, known, rfl, fun hk => by subst hk; simp [Core.step, hdec], fun hk => ?_⟩
    subst hk
    rcases apply_spec g hW hI e with ⟨b, g', h1, h2, hW'⟩ | ⟨⟨x, rfl⟩, h1, hm⟩
    case inr =>
      exfalso
      have : r.kind = Core.CRASH := by
        simp only [Core.decode] at hdec
        by_cases h1 : r.kind = Core.SUBMIT <;> by_cases h2 : r.kind = Core.TAKE <;>
          by_cases h3 : r.kind = Core.COMPLETE <;> by_cases h4 : r.kind = Core.CRASH <;>
          by_cases h5 : r.kind = Core.RESTART <;> simp_all
      have := hB this; omega
    have hI' : Supervisor.Inv (abs g') := by
      cases b
      · rw [h2.1]; exact hI
      · obtain ⟨m, -, ha⟩ := h2; exact Supervisor.apply_Inv hI ha
    refine ⟨b, g', h1, hW', hI', ?_⟩
    simp [Core.step, hdec, StateT.run_bind, h1, check_ok g' hW' hI']

/-- The common context of `receive`'s cases: the shell at the root, `&sh` and the record
in its parameters, and `Core.step` known to succeed. -/
structure RecvCtx (sh : Core.Shell) (r : Core.Rec) (σ : Store) : Prop where
  wf : WF sh.s
  inv : Supervisor.Inv (abs sh.s)
  sb : SB sh
  len : sh.attempts.length = sh.s.job.length
  p1 : σ 102 = .ref R []
  p2 : σ 103 = encRec r
  root : σ R = encShell sh

/-- The result `receive` agrees with. -/
def RecvAg (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) : Prop :=
  Ag 29 56 112 (fun (p : Bool × Int) => .tup [.bool p.1, .int p.2]) σ
    (ev (calls CoreOpt.prog (n + 1)) CoreOpt.sp29.2 σ) ((Core.receive r).run sh)

set_option maxHeartbeats 1000000 in
/-- `receive` on a record of unknown kind: `step` refuses it. -/
theorem recv_unknown (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) (C : RecvCtx sh r σ)
    (e : Core.Ev) (hd : Core.decode r = some (e, false)) (hs : Core.step r sh.s = some (false, sh.s)) :
    RecvAg n sh r σ := by
  obtain ⟨-, -, -, -, h1, h2, hR⟩ := C
  obtain ⟨gd, kd⟩ := (decode_does n sh r hd).eq
  have hk3 : r.kind ≠ 3 := by
    intro h; simp [Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, h] at hd
  have hk4 : r.kind ≠ 4 := by
    intro h; simp [Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART, h] at hd
  obtain ⟨s, att, pen⟩ := sh
  simp only [R, encRec, encShell, encSup] at hR kd h2
  gs [RecvAg, CoreOpt.sp29, Core.receive, Core.CRASH, Core.RESTART, hk3, hk4, h1, h2, hR, hs, argv]
  calls! [kd] using [hR]
  gs [argv, over]
  frame!

set_option maxHeartbeats 1000000 in
/-- `receive` on a known kind that is neither CRASH nor RESTART: no bookkeeping. -/
theorem recv_plain (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) (C : RecvCtx sh r σ)
    (hc : r.kind ≠ 3) (hr : r.kind ≠ 4) (e : Core.Ev) (hd : Core.decode r = some (e, true))
    {b : Bool} {g' : Core.Sup} (ha : (Core.apply e).run sh.s = some (b, g')) (hW' : WF g')
    (hI' : Supervisor.Inv (abs g')) (hs : Core.step r sh.s = some (b, g')) :
    RecvAg n sh r σ := by
  obtain ⟨-, -, -, -, h1, h2, hR⟩ := C
  obtain ⟨gd, kd⟩ := (decode_does n sh r hd).eq
  obtain ⟨ga, ka⟩ := (apply_does n sh e ha).eq
  obtain ⟨gc, kc⟩ := (check_does n { sh with s := g' } hW' hI').eq
  obtain ⟨s, att, pen⟩ := sh
  simp only [R, encRec, encShell, encSup] at hR kd ka kc h2
  cases e <;> cases b <;>
  · simp only [spOf, encEv] at ka
    gs [RecvAg, CoreOpt.sp29, Core.receive, Core.CRASH, Core.RESTART, hc, hr, h1, h2, hR, hs, argv]
    calls! [kd] using [hR]
    gs [argv, over, Core.CRASH, Core.RESTART, hc, h1, h2, hR, hr]
    calls! [ka] using [hR]
    gs [argv, over, Core.CRASH, Core.RESTART, hc, h1, h2, hR, hr]
    calls! [kc] using [hR]
    gs [argv, over, Core.CRASH, Core.RESTART, hc, h1, h2, hR, hr]
    frame!

set_option maxHeartbeats 1000000 in
/-- `receive` on RESTART: an accepted one takes one from `pending`. -/
theorem recv_restart (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) (C : RecvCtx sh r σ)
    (hr : r.kind = 4) (hd : Core.decode r = some (.Restart ⟨r.w⟩, true))
    {b : Bool} {g' : Core.Sup} (ha : (Core.apply (.Restart ⟨r.w⟩)).run sh.s = some (b, g')) (hW' : WF g')
    (hI' : Supervisor.Inv (abs g')) (hs : Core.step r sh.s = some (b, g')) :
    RecvAg n sh r σ := by
  obtain ⟨hW, hI, hS, -, h1, h2, hR⟩ := C
  have hpf : -2147483648 ≤ sh.pending - 1 ∧ sh.pending - 1 < 2147483648 := by
    have := sb_cnt hW hI; have := hW.2.2.1; have := hW.2.2.2.1; have := hS.1; omega
  have hc : r.kind ≠ 3 := by omega
  obtain ⟨gd, kd⟩ := (decode_does n sh r hd).eq
  obtain ⟨ga, ka⟩ := (apply_does n sh _ ha).eq
  obtain ⟨gc, kc⟩ := (check_does n { sh with s := g' } hW' hI').eq
  obtain ⟨s, att, pen⟩ := sh
  have hp : (pen + -1 : Int) = pen - 1 := by omega
  simp only [R, encRec, encShell, encSup, spOf, encEv, hr] at hR kd ka kc h2
  cases b <;>
  · gs [RecvAg, CoreOpt.sp29, Core.receive, Core.CRASH, Core.RESTART, hc, hr, h1, h2, hR, hs, argv]
    calls! [kd] using [hR]
    gs [argv, over, Core.CRASH, Core.RESTART, hc, h1, h2, hR, hr, hp, hpf]
    calls! [ka] using [hR]
    gs [argv, over, Core.CRASH, Core.RESTART, hc, h1, h2, hR, hr, hp, hpf]
    calls! [kc] using [hR]
    gs [argv, over, Core.CRASH, Core.RESTART, hc, h1, h2, hR, hr, hp, hpf]
    frame!

set_option maxHeartbeats 1000000 in
/-- `receive` on CRASH: an accepted one counts an attempt of the lost job and a pending restart. -/
theorem recv_crash (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) (C : RecvCtx sh r σ)
    (hc : r.kind = 3) (hB : sh.s.crashes < 2147483647) (hd : Core.decode r = some (.Crash ⟨r.w⟩, true))
    {b : Bool} {g' : Core.Sup} (ha : (Core.apply (.Crash ⟨r.w⟩)).run sh.s = some (b, g')) (hW' : WF g')
    (hI' : Supervisor.Inv (abs g')) (hs : Core.step r sh.s = some (b, g'))
    (hws : Supervisor.Wire.step (abs sh.s) Core.CRASH r.w r.job = (abs g', b)) :
    RecvAg n sh r σ := by
  obtain ⟨hW, hI, hS, hA, h1, h2, hR⟩ := C
  obtain ⟨gd, kd⟩ := (decode_does n sh r hd).eq
  obtain ⟨ga, ka⟩ := (apply_does n sh _ ha).eq
  obtain ⟨gc, kc⟩ := (check_does n { sh with s := g' } hW' hI').eq
  cases b with
  | false =>
    obtain ⟨s, att, pen⟩ := sh
    simp only [R, encRec, encShell, encSup, spOf, encEv, hc] at hR kd ka kc h2
    by_cases hw0 : 0 ≤ r.w <;> by_cases hwl : r.w < s.slot.length
    · have hl : r.w.toNat < s.slot.length := by omega
      generalize hy : s.slot[r.w.toNat] = y
      cases y <;>
      · gs [RecvAg, CoreOpt.sp29, Core.receive, Core.CRASH, Core.RESTART, hc, hw0, hwl, hl, hy, h1, h2, hR, hs, argv]
        calls! [kd] using [hR]
        gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl, hl, hy]
        calls! [ka] using [hR]
        gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl, hl, hy]
        calls! [kc] using [hR]
        gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl, hl, hy]
        frame!
    all_goals
      gs [RecvAg, CoreOpt.sp29, Core.receive, Core.CRASH, Core.RESTART, hc, hw0, hwl, h1, h2, hR, hs, argv]
      calls! [kd] using [hR]
      gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl]
      calls! [ka] using [hR]
      gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl]
      calls! [kc] using [hR]
      gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl]
      frame!
  | true =>
    obtain ⟨hl, hw0, hj0, hjl⟩ := crash_held hW hI hws
    have hwl : r.w < sh.s.slot.length := by omega
    have hal : (heldI sh.s.slot[r.w.toNat]).toNat < sh.attempts.length := by omega
    have hal' : heldI sh.s.slot[r.w.toNat] < sh.attempts.length := by omega
    have hat := hS.2 _ (List.getElem_mem hal)
    have hp := hS.1
    have hrc := sb_cnt hW hI; have hr0 := hW.2.2.1
    generalize hy : sh.s.slot[r.w.toNat] = y at hj0 hjl hal hal' hat
    obtain ⟨s, att, pen⟩ := sh
    simp only at hl hwl hy hj0 hal hal' hat hp hB hrc hr0 ⊢
    cases y with
    | Idle => simp [heldI] at hj0
    | Down => simp [heldI] at hj0
    | Busy x =>
      simp only [heldI] at hj0 hal hal' hat
      have hx1 : -2147483648 ≤ att[x.job.toNat] + 1 ∧ att[x.job.toNat] + 1 < 2147483648 := by omega
      have hx2 : -2147483648 ≤ pen + 1 ∧ pen + 1 < 2147483648 := by omega
      have hga : att[x.job.toNat]? = some att[x.job.toNat] := List.getElem?_eq_getElem hal
      simp only [R, encRec, encShell, encSup, spOf, encEv, hc] at hR kd ka kc h2
      gs [RecvAg, CoreOpt.sp29, Core.receive, Core.CRASH, Core.RESTART, hc, hw0, hwl, hl, hy, h1, h2, hR, hs, argv]
      calls! [kd] using [hR]
      gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl, hl, hy]
      calls! [ka] using [hR]
      gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl, hl, hy]
      calls! [kc] using [hR]
      gs [argv, over, Core.CRASH, Core.RESTART, h1, h2, hR, hc, hw0, hwl, hl, hy, hj0, hal, hal', hx1, hx2, heldI, hga]
      frame!

/-- The optimized `receive` is `Core.receive` on every well-formed state satisfying the
invariant where a CRASH cannot overflow the counter: it aborts exactly when `Core.receive`
fails, otherwise returns the same pair and leaves the same shell, writing only its own and
its callees' locals (`56..112`); none of its elided checks can fire. -/
theorem receive_ok (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) (C : RecvCtx sh r σ)
    (hk : r.kind < Supervisor.Wire.PROBE) (hB : r.kind = Core.CRASH → sh.s.crashes < 2147483647) :
    RecvAg n sh r σ := by
  obtain ⟨e, known, hd, hf, ht⟩ := step_parts sh.s C.wf C.inv r hB
  cases known with
  | false => exact recv_unknown n sh r σ C e hd (hf rfl)
  | true =>
    obtain ⟨b, g', ha, hW', hI', hs⟩ := ht rfl
    have hdec := hd
    by_cases hc : r.kind = 3
    · simp [Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, hc] at hdec
      subst hdec
      obtain ⟨b2, g2, hs2, hw2, -⟩ := (step_spec sh.s C.wf C.inv r hk).resolve_right
        (fun h0 => by have := hB h0.1; have := h0.2.2; omega)
      rw [hs] at hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs2)
      rw [hc] at hw2
      exact recv_crash n sh r σ C hc (hB hc) hd ha hW' hI' hs hw2
    · by_cases hr : r.kind = 4
      · simp [Core.decode, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART, hr] at hdec
        subst hdec
        exact recv_restart n sh r σ C hr hd ha hW' hI' hs
      · exact recv_plain n sh r σ C hc hr e hd ha hW' hI' hs

/-! ## `dispatch` -/

/-- A `next_take` call proposes `nextTake`. -/
theorem nt_does (n : Nat) (sh : Core.Shell) (hW : WF sh.s) :
    Does n 31 [.ref R [0]] 122 126 sh (.tup [.int (nextTake sh.s).1, .int (nextTake sh.s).2]) sh :=
  does_of (ps := [122]) (body := CoreOpt.sp31.2) rfl _ (fun (p : Int × Int) => V.tup [.int p.1, .int p.2])
    (nextTake sh.s) sh sh fun σ hσ =>
      ⟨upd σ 122 (.ref R [0]), by simp [argv, bindAll], fun j _ hl => by simp [upd]; omega,
        next_take_ok _ sh _ (by simp [upd]) (by simp [upd, R, hσ]) ⟨hW.2.2.2.2.1, hW.2.2.2.2.2⟩⟩

/-- What `nextTake` proposes, when it proposes a take, is in bounds. -/
theorem nt_bounds {g : Core.Sup} {w j : Int} (h : nextTake g = (w, j)) (hw : 0 ≤ w) :
    0 ≤ j ∧ j.toNat < g.job.length := by
  unfold nextTake at h
  split at h
  · rename_i w' j' _ hj'
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    have := List.mem_range.mp (List.mem_of_find?_eq_some hj')
    omega
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h; omega

set_option maxHeartbeats 1000000 in
/-- The optimized `dispatch` is `Core.dispatch` on every well-formed state satisfying the
invariant, writing only its own and its callees' locals (`56..126`). -/
theorem dispatch_ok (n : Nat) (sh : Core.Shell) (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s))
    (hA : sh.attempts.length = sh.s.job.length) (σ : Store) (h1 : σ 113 = .ref R []) (hR : σ R = encShell sh) :
    Ag 30 56 126 (fun (p : Int × Int × Int) => .tup [.int p.1, .int p.2.1, .int p.2.2]) σ
      (ev (calls CoreOpt.prog (n + 1)) CoreOpt.sp30.2 σ) (Core.dispatch.run sh) := by
  have hn := next_take_spec sh.s hW
  simp only [StateT.run] at hn
  obtain ⟨gn, kn⟩ := (nt_does n sh hW).eq
  generalize ht : nextTake sh.s = p at hn kn
  obtain ⟨w, j⟩ := p
  by_cases hw : 0 ≤ w
  · obtain ⟨hj0, hjl⟩ := nt_bounds ht hw
    let r : Core.Rec := ⟨Core.TAKE, w, j⟩
    obtain ⟨e, known, hd, -, hk⟩ := step_parts sh.s hW hI r (by simp [r, Core.TAKE, Core.CRASH])
    have he : Core.decode r = some (.Take ⟨w, j⟩, true) := by simp [r, Core.decode, Core.SUBMIT, Core.TAKE]
    rw [he] at hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨b, g', ha, hW', hI', hs⟩ := hk rfl
    simp only [StateT.run] at hs
    obtain ⟨gd, kd⟩ := (decode_does n sh r he).eq
    obtain ⟨ga, ka⟩ := (apply_does n sh _ ha).eq
    obtain ⟨gc, kc⟩ := (check_does n { sh with s := g' } hW' hI').eq
    obtain ⟨s, att, pen⟩ := sh
    simp only at hA hjl
    have hga : att[j.toNat]? = some att[j.toNat] := List.getElem?_eq_getElem (by omega)
    have hjl' : j < att.length := by omega
    simp only [r, R, encRec, encShell, encSup, spOf, encEv, Core.TAKE] at hR kd ka kc kn hs
    cases b <;>
    · gs [CoreOpt.sp30, Core.dispatch, Core.TAKE, h1, hR, hn, hw, hs, argv]
      calls! [kn] using [hR]
      gs [argv, over, Core.TAKE, h1, hR, hw]
      calls! [kd] using [hR]
      gs [argv, over, Core.TAKE, h1, hR, hw]
      calls! [ka] using [hR]
      gs [argv, over, Core.TAKE, h1, hR, hw]
      calls! [kc] using [hR]
      gs [argv, over, Core.TAKE, h1, hR, hw, hj0, hjl', hga, failure, StateT.failure, Alternative.failure]
      try frame!
  · obtain ⟨s, att, pen⟩ := sh
    simp only [R, encShell, encSup] at hR kn
    gs [CoreOpt.sp30, Core.dispatch, h1, hR, hn, hw, argv]
    calls! [kn] using [hR]
    gs [argv, over, Core.TAKE, h1, hR, hw]
    frame!

end OptCalls
