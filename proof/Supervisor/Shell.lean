import Supervisor.CoreDriver

/-!
# The shell, proved

`src/shell.goose` is a thin thread around three translated decisions of
`src/core.goose`: `finished`, `receive` and `dispatch`. This file states what
each decision does (against the model, through `abs`), then the live system as
a transition system and its theorems.
-/

namespace Supervisor.CoreRefines

open GooseRt

set_option linter.unusedSimpArgs false

attribute [local simp] liftM monadLift MonadLift.monadLift idx setAt

/-- "every job is done" in the model. -/
def allDone (s : State) : Prop := ∀ j, j < s.J → s.done j = true

instance (s : State) : Decidable (allDone s) := by unfold allDone; infer_instance

theorem finished_spec (sh : Core.Shell) :
    Core.finished.run sh = some (decide (allDone (abs sh.s)) && decide (sh.pending = 0), sh) := by
  have h := all_done_spec sh.s
  simp only [Core.finished, StateT.run_bind, StateT.run_get, StateT.lift]
  simp only [bind, StateT.bind, Option.bind] 
  simp [h, allDone]
  split <;> simp_all [StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.bind]
  rename_i hn; obtain ⟨x, hx, hd⟩ := hn; intro ha; simp_all

theorem held_eq (x : Core.Slot) : Core.held x = some (heldI x) := by
  cases x <;> simp [Core.held, heldI]

theorem ite_app {α β : Type} (c : Prop) [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by split <;> rfl

syntax "st" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| st) => `(tactic| simp [StateT.bind, StateT.get, StateT.set, StateT.pure, StateT.lift,
      StateT.map, StateT.run, bind, pure, get, set, getThe, MonadStateOf.get, MonadStateOf.set, Functor.map,
      held_eq, ite_app])
  | `(tactic| st [$xs,*]) => `(tactic| simp [StateT.bind, StateT.get, StateT.set, StateT.pure, StateT.lift,
      StateT.map, StateT.run, bind, pure, get, set, getThe, MonadStateOf.get, MonadStateOf.set, Functor.map,
      held_eq, ite_app, $xs,*])

theorem toEv_crash (w j : Int) : Wire.toEv 3 w j = if w < 0 then none else some (.crash w.toNat) := by
  by_cases hw : 0 ≤ w <;> by_cases hj : 0 ≤ j <;> simp [Wire.toEv, toNat?_of, hw, hj] <;> omega

/-- A crash the model accepts is of a valid worker that holds a valid job. -/
theorem crash_held {g : Core.Sup} (hW : WF g) (hI : Inv (abs g)) {w j : Int} {t : State}
    (h : Wire.step (abs g) Core.CRASH w j = (t, true)) :
    ∃ (hl : w.toNat < g.slot.length), 0 ≤ w ∧ 0 ≤ heldI g.slot[w.toNat] ∧
      (heldI g.slot[w.toNat]).toNat < g.job.length := by
  simp only [Wire.step, Core.CRASH, Wire.PROBE, show ¬ (3 : Int) ≥ 8 by omega, ite_false,
    toEv_crash] at h
  by_cases hw : w < 0
  · simp [hw] at h
  simp only [hw, ite_false, Option.bind_some] at h
  split at h
  · rename_i t' hk
    simp only [apply] at hk
    split at hk
    · rename_i k hsk
      by_cases hwW : w.toNat < (abs g).W
      · have hwl : w.toNat < g.slot.length := hwW
        refine ⟨hwl, by omega, ?_⟩
        have hs : (g.slot[w.toNat]?.map absSlot).getD .idle = .busy k := hsk
        rw [List.getElem?_eq_getElem hwl] at hs
        simp only [Option.map_some, Option.getD_some] at hs
        have hk' := hI.2.2.2 w.toNat k hwW hsk
        revert hs
        cases hx : g.slot[w.toNat] with
        | Idle => simp [absSlot]
        | Down => simp [absSlot]
        | Busy b0 =>
          intro hs
          have h0 := hW.1 w.toNat hwl b0 hx
          simp only [absSlot, Slot.busy.injEq] at hs
          simp only [heldI]
          refine ⟨h0, ?_⟩
          have : (abs g).J = g.job.length := rfl
          omega
      · simp [hwW] at hk
    · simp at hk
  · simp at h

/-- The shell's counters fit their `i32`s: `pending` is the number of restarts owed,
and no job has more attempts than there were crashes. -/
def SB (sh : Core.Shell) : Prop :=
  sh.pending = sh.s.crashes - sh.s.restarts ∧ ∀ a ∈ sh.attempts, 0 ≤ a ∧ a ≤ sh.s.crashes

theorem sb_cnt {sh : Core.Shell} (hW : WF sh.s) (hI : Inv (abs sh.s)) : sh.s.restarts ≤ sh.s.crashes := by
  have h : sh.s.crashes.toNat = sh.s.restarts.toNat + downCount (abs sh.s) := hI.2.1
  have := hW.2.1; have := hW.2.2.1; omega

theorem receive_spec (sh : Core.Shell) (hW : WF sh.s) (hI : Inv (abs sh.s))
    (hA : sh.attempts.length = sh.s.job.length) (hS : SB sh) (r : Core.Rec) (hk : r.kind < Wire.PROBE)
    (hB : r.kind = Core.CRASH → sh.s.crashes < 2147483647) :
    ∃ b g' att, (Core.step r).run sh.s = some (b, g') ∧
      Wire.step (abs sh.s) r.kind r.w r.job = (abs g', b) ∧ WF g' ∧ Inv (abs g') ∧
      att.length = sh.attempts.length ∧
      (Core.receive r).run sh = some ((b, if b && decide (r.kind = Core.CRASH) then r.w else -1),
        { s := g', attempts := att,
          pending := sh.pending + (if b && decide (r.kind = Core.CRASH) then 1 else 0)
            - (if b && decide (r.kind = Core.RESTART) then 1 else 0) }) := by
  obtain ⟨b, g', h1, h2, hW', hI'⟩ := (step_spec sh.s hW hI r hk).resolve_right
    (fun h0 => by have := hB h0.1; have := h0.2.2; omega)
  have hrc := sb_cnt hW hI; have hr0 := hW.2.2.1; have hcm := hW.2.2.2.1
  have ckR : ckI 32 (sh.pending - 1) = some (sh.pending - 1) := ckI_32 (by rw [hS.1]; omega)
  refine ⟨b, g', ?_⟩
  simp only [StateT.run] at h1
  by_cases hc : r.kind = Core.CRASH
  · cases b
    · refine ⟨sh.attempts, h1, h2, hW', hI', rfl, ?_⟩
      by_cases hw0 : 0 ≤ r.w <;> by_cases hwl : r.w < sh.s.slot.length
      · have hl : r.w.toNat < sh.s.slot.length := by omega
        st [Core.receive, hc, h1, hw0, hwl, hl]
      all_goals st [Core.receive, hc, h1, hw0, hwl]
    · have h2' := h2; rw [hc] at h2'
      obtain ⟨hl, hw0, hj0, hjl⟩ := crash_held hW hI h2'
      have hwl : r.w < sh.s.slot.length := by omega
      have hal : (heldI sh.s.slot[r.w.toNat]).toNat < sh.attempts.length := by omega
      refine ⟨sh.attempts.set (heldI sh.s.slot[r.w.toNat]).toNat
        (sh.attempts[(heldI sh.s.slot[r.w.toNat]).toNat] + 1), h1, h2, hW', hI', by simp, ?_⟩
      have hal' : heldI sh.s.slot[r.w.toNat] < sh.attempts.length := by omega
      have hB' := hB hc
      have ha := hS.2 _ (List.getElem_mem hal)
      have ck1 : ckI 32 (sh.attempts[(heldI sh.s.slot[r.w.toNat]).toNat] + 1) =
          some (sh.attempts[(heldI sh.s.slot[r.w.toNat]).toNat] + 1) := ckI_32 (by omega)
      have ck2 : ckI 32 (sh.pending + 1) = some (sh.pending + 1) := ckI_32 (by rw [hS.1]; omega)
      st [Core.receive, hc, h1, hw0, hwl, hl, hj0, hal, hal', Core.RESTART, Core.CRASH, ck1, ck2]
  · refine ⟨sh.attempts, h1, h2, hW', hI', rfl, ?_⟩
    st [Core.receive, hc, h1]
    cases b <;> by_cases hr : r.kind = Core.RESTART <;> st [hr, ckR]

/-- `receive` changes the attempts only on an accepted CRASH: the lost job's, by one. -/
theorem receive_att (sh : Core.Shell) (hW : WF sh.s) (hI : Inv (abs sh.s))
    (hA : sh.attempts.length = sh.s.job.length) (hS : SB sh) (r : Core.Rec) (hk : r.kind < Wire.PROBE)
    (hB : r.kind = Core.CRASH → sh.s.crashes < 2147483647) {b : Bool} {x : Int}
    {sh' : Core.Shell} (h : (Core.receive r).run sh = some ((b, x), sh')) :
    (b = true ∧ r.kind = Core.CRASH ∧ ∃ j0 : Nat, 0 ≤ r.w ∧ (abs sh.s).slot r.w.toNat = .busy j0 ∧
      j0 < sh.attempts.length ∧ sh'.attempts = sh.attempts.set j0 (sh.attempts.getD j0 0 + 1)) ∨
    ((b = false ∨ r.kind ≠ Core.CRASH) ∧ sh'.attempts = sh.attempts) := by
  obtain ⟨b1, g', h1, h2, hW', hI'⟩ := (step_spec sh.s hW hI r hk).resolve_right
    (fun h0 => by have := hB h0.1; have := h0.2.2; omega)
  have hrc := sb_cnt hW hI; have hr0 := hW.2.2.1; have hcm := hW.2.2.2.1
  have ckR : ckI 32 (sh.pending - 1) = some (sh.pending - 1) := ckI_32 (by rw [hS.1]; omega)
  simp only [StateT.run] at h1
  by_cases hc : r.kind = Core.CRASH
  · cases b1
    · have e : (Core.receive r).run sh = some ((false, -1), { sh with s := g' }) := by
        by_cases hw0 : 0 ≤ r.w <;> by_cases hwl : r.w < sh.s.slot.length
        · have hl : r.w.toNat < sh.s.slot.length := by omega
          st [Core.receive, hc, h1, hw0, hwl, hl]
        all_goals st [Core.receive, hc, h1, hw0, hwl]
      rw [e] at h; obtain ⟨⟨rfl, -⟩, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Or.inr ⟨Or.inl rfl, rfl⟩
    · have h2' := h2; rw [hc] at h2'
      obtain ⟨hl, hw0, hj0, hjl⟩ := crash_held hW hI h2'
      have hwl : r.w < sh.s.slot.length := by omega
      have hal : (heldI sh.s.slot[r.w.toNat]).toNat < sh.attempts.length := by omega
      have hal' : heldI sh.s.slot[r.w.toNat] < sh.attempts.length := by omega
      have hB' := hB hc
      have ha := hS.2 _ (List.getElem_mem hal)
      have ck1 : ckI 32 (sh.attempts[(heldI sh.s.slot[r.w.toNat]).toNat] + 1) =
          some (sh.attempts[(heldI sh.s.slot[r.w.toNat]).toNat] + 1) := ckI_32 (by omega)
      have ck2 : ckI 32 (sh.pending + 1) = some (sh.pending + 1) := ckI_32 (by rw [hS.1]; omega)
      have e : (Core.receive r).run sh = some ((true, r.w), ⟨g', sh.attempts.set (heldI sh.s.slot[r.w.toNat]).toNat
            (sh.attempts[(heldI sh.s.slot[r.w.toNat]).toNat] + 1), sh.pending + 1⟩) := by
        st [Core.receive, hc, h1, hw0, hwl, hl, hj0, hal, hal', Core.RESTART, Core.CRASH, ck1, ck2]
      rw [e] at h; obtain ⟨⟨rfl, -⟩, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine Or.inl ⟨rfl, hc, (heldI sh.s.slot[r.w.toNat]).toNat, hw0, ?_, hal, ?_⟩
      · have hs : (abs sh.s).slot r.w.toNat = absSlot sh.s.slot[r.w.toNat] := by
          simp [abs, List.getElem?_eq_getElem hl]
        rw [hs]
        cases hx : sh.s.slot[r.w.toNat] with
        | Busy b0 => simp [absSlot, heldI]
        | Idle => simp [hx, heldI] at hj0
        | Down => simp [hx, heldI] at hj0
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hal]
  · have e : (Core.receive r).run sh =
        some ((b1, -1), ⟨g', sh.attempts, sh.pending - (if b1 && decide (r.kind = Core.RESTART) then 1 else 0)⟩) := by
      st [Core.receive, hc, h1]
      cases b1 <;> by_cases hr : r.kind = Core.RESTART <;> st [hr, ckR]
    rw [e] at h; obtain ⟨⟨-, -⟩, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inr ⟨Or.inr hc, rfl⟩

theorem toEv_take {w j : Int} (hw : 0 ≤ w) (hj : 0 ≤ j) :
    Wire.toEv 1 w j = some (.take w.toNat j.toNat) := by
  simp [Wire.toEv, toNat?_of, hw, hj]

theorem dispatch_spec (sh : Core.Shell) (hW : WF sh.s) (hI : Inv (abs sh.s))
    (hA : sh.attempts.length = sh.s.job.length) :
    (Core.dispatch.run sh = some ((-1, -1, -1), sh) ∧ ∀ w j, apply (.take w j) (abs sh.s) = none) ∨
    ∃ w j g', 0 ≤ w ∧ 0 ≤ j ∧ (Core.step ⟨Core.TAKE, w, j⟩).run sh.s = some (true, g') ∧
      Wire.step (abs sh.s) Core.TAKE w j = (abs g', true) ∧ WF g' ∧ Inv (abs g') ∧
      ∃ a, sh.attempts[j.toNat]? = some a ∧ Core.dispatch.run sh = some ((w, j, a), { sh with s := g' }) := by
  have hn := next_take_spec sh.s hW
  simp only [StateT.run] at hn
  cases ht : nextTake sh.s with
  | mk w j =>
    by_cases hw : 0 ≤ w
    · right
      obtain ⟨hj, hen⟩ := next_take_enabled sh.s ht hw
      obtain ⟨b, g', h1, h2, hW', hI'⟩ := (step_spec sh.s hW hI ⟨Core.TAKE, w, j⟩
        (by simp [Core.TAKE, Wire.PROBE])).resolve_right (fun h0 => by simp [Core.TAKE, Core.CRASH] at h0)
      obtain ⟨t, hta⟩ := Option.isSome_iff_exists.mp hen
      have h2' := h2
      simp only [Wire.step, Core.TAKE, Wire.PROBE, show ¬ (1 : Int) ≥ 8 by omega, ite_false,
        toEv_take hw hj, Option.bind_some, hta] at h2'
      obtain ⟨-, rfl⟩ := Prod.mk.inj h2'
      have hjJ : j.toNat < sh.s.job.length := by
        have := hta; simp only [apply] at this
        split at this
        · rename_i hc; exact ready_in hI hc.2.2
        · simp at this
      have hjl : j < sh.attempts.length := by omega
      refine ⟨w, j, g', hw, hj, h1, h2, hW', hI', sh.attempts[j.toNat]'(by omega), by simp [List.getElem?_eq_getElem (show j.toNat < sh.attempts.length by omega)], ?_⟩
      simp only [StateT.run] at h1
      st [Core.dispatch, hn, ht, hw, hj, h1, hjl]
    · left
      have hneg := next_take_none sh.s ht (by omega)
      refine ⟨?_, hneg⟩
      have hw1 : w = -1 := by
        unfold nextTake at ht; split at ht
        · obtain ⟨rfl, -⟩ := Prod.mk.inj ht; omega
        · exact (Prod.mk.inj ht).1.symm
      st [Core.dispatch, hn, ht, hw, hw1]

/-- `dispatch` returns the attempts of the job it takes, and changes none. -/
theorem dispatch_att (sh : Core.Shell) (hW : WF sh.s) (hI : Inv (abs sh.s))
    (hA : sh.attempts.length = sh.s.job.length) {w j a : Int} {sh' : Core.Shell}
    (h : Core.dispatch.run sh = some ((w, j, a), sh')) :
    sh'.attempts = sh.attempts ∧ (0 ≤ w → 0 ≤ j ∧ sh.attempts[j.toNat]? = some a) := by
  rcases dispatch_spec sh hW hI hA with ⟨h', -⟩ | ⟨w', j', g', hw0, hj0, h1, h2, hW', hI', a', ha, h'⟩
  · rw [h'] at h; obtain ⟨e1, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, -⟩ := Prod.mk.inj e1; exact ⟨rfl, fun h => by omega⟩
  · rw [h'] at h; obtain ⟨e1, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    exact ⟨rfl, fun _ => ⟨hj0, ha⟩⟩

theorem shell_new_spec {nw nj : Int} {sh : Core.Shell} (h : Core.shell_new nw nj = some sh) :
    Core.sup_new nw nj = some sh.s ∧ sh.attempts.length = sh.s.job.length ∧ sh.pending = 0 ∧
      ∀ a ∈ sh.attempts, a = 0 := by
  simp only [Core.shell_new] at h
  cases hs : Core.sup_new nw nj with
  | none => simp [hs] at h
  | some g =>
    have hg := sup_new_some hs
    have hb := sup_new_bounds hs
    have hrep : ∀ n (y : Core.Shell), Nat.repeat (fun y : Core.Shell => { y with attempts := y.attempts ++ [(0 : Int)] }) n y =
        { y with attempts := y.attempts ++ List.replicate n 0 } := by
      intro n y; induction n with
      | zero => simp [Nat.repeat]
      | succ n ih => simp [Nat.repeat, ih, List.replicate_succ']
    have hl := forIn_pushc (List.range nj.toNat) ({ s := g, attempts := [], pending := 0 } : Core.Shell) Core.MAXJ
      (·.attempts) (fun y t => { y with attempts := t }) (0 : Int) (fun _ _ => rfl) (by simp [Core.MAXJ]; omega)
    simp only [List.length_range, hrep, List.nil_append] at hl
    simp [hs, hl] at h
    subst h
    have hj : (sup0 nw.toNat nj.toNat).job.length = nj.toNat := by simp [sup0]
    simp [hg, hj, List.mem_replicate]

end Supervisor.CoreRefines

namespace Supervisor.Live

open CoreRefines

/-! ## The live system

One configuration of `system.goose` running live: the supervisor thread's state
and program counter, the `Rec` queue (FIFO; `qput` appends, the supervisor's
`qget` takes the head), the running monitors, the committed log, and how many
times a monitor has reported a crash. Each `Step` constructor is one atomic
action of `supervisor` (shell.goose) or of one `monitor`; the comment on each
names the lines it stands for. -/

inductive Pc where
  | wait      -- at the loop head: `guard !(live && finished(sh))`, then `qget`
  | disp      -- in the dispatch loop
  | done      -- left the loop: finished
  | halted    -- left the loop otherwise: STOP, or a refused event
  | aborted   -- a runtime check fired
  deriving DecidableEq, Repr

structure Cfg where
  sh : Core.Shell
  pc : Pc
  inbox : List Core.Rec
  mons : List (Int × Int)
  log : List Core.Rec
  crashes : Nat

def submits (n : Nat) : List Core.Rec := (List.range n).map (fun j : Nat => ⟨Core.SUBMIT, -1, (j : Int)⟩)

/-- `main` queues one SUBMIT per job, then spawns the supervisor. -/
def cfg0 (nj : Int) (sh : Core.Shell) : Cfg :=
  { sh, pc := .wait, inbox := submits nj.toNat, mons := [],
    log := [], crashes := 0 }

/-- `if restart >= 0 { qput(Rec { kind: RESTART, w: restart, job: -1 }); }` -/
def restartMsg (x : Int) : List Core.Rec := if 0 ≤ x then [⟨Core.RESTART, x, -1⟩] else []

inductive Step : Cfg → Cfg → Prop where
  /-- `guard !(live && finished(sh)) else { break; }` -/
  | finish {c : Cfg} {sh : Core.Shell} : c.pc = .wait → Core.finished.run c.sh = some (true, sh) →
      Step c { c with sh := sh, pc := .done }
  | finishFault {c : Cfg} : c.pc = .wait → Core.finished.run c.sh = none →
      Step c { c with pc := .aborted }
  /-- `let r = qget<Rec>(); if r.kind == STOP { break; }` -/
  | stop {c : Cfg} {sh : Core.Shell} {r : Core.Rec} {rest : List Core.Rec} : c.pc = .wait →
      Core.finished.run c.sh = some (false, sh) → c.inbox = r :: rest → r.kind = Core.STOP →
      Step c { c with sh := sh, pc := .halted, inbox := rest }
  /-- `if r.kind >= PROBE { ...; continue; }`: answered from a copy, state unchanged -/
  | probe {c : Cfg} {sh : Core.Shell} {r : Core.Rec} {rest : List Core.Rec} : c.pc = .wait →
      Core.finished.run c.sh = some (false, sh) → c.inbox = r :: rest → r.kind ≠ Core.STOP →
      Wire.PROBE ≤ r.kind → Step c { c with sh := sh, inbox := rest }
  /-- `let ok, restart = receive(sh, r); emit(..); guard ok else { break; }; if restart >= 0 { qput(..) }` -/
  | recv {c : Cfg} {sh sh' : Core.Shell} {r : Core.Rec} {rest : List Core.Rec} {x : Int} : c.pc = .wait →
      Core.finished.run c.sh = some (false, sh) → c.inbox = r :: rest → r.kind ≠ Core.STOP →
      r.kind < Wire.PROBE → (Core.receive r).run sh = some ((true, x), sh') →
      Step c { c with sh := sh', pc := .disp, inbox := rest ++ restartMsg x, log := c.log ++ [r] }
  | refuse {c : Cfg} {sh sh' : Core.Shell} {r : Core.Rec} {rest : List Core.Rec} {x : Int} : c.pc = .wait →
      Core.finished.run c.sh = some (false, sh) → c.inbox = r :: rest → r.kind ≠ Core.STOP →
      r.kind < Wire.PROBE → (Core.receive r).run sh = some ((false, x), sh') →
      Step c { c with sh := sh', pc := .halted, inbox := rest }
  | recvFault {c : Cfg} {sh : Core.Shell} {r : Core.Rec} {rest : List Core.Rec} : c.pc = .wait →
      Core.finished.run c.sh = some (false, sh) → c.inbox = r :: rest → r.kind ≠ Core.STOP →
      r.kind < Wire.PROBE → (Core.receive r).run sh = none →
      Step c { c with pc := .aborted }
  /-- `let w, j, a = dispatch(sh); guard w >= 0 else { break; }` -/
  | idle {c : Cfg} {sh : Core.Shell} {w j a : Int} : c.pc = .disp →
      Core.dispatch.run c.sh = some ((w, j, a), sh) → w < 0 → Step c { c with sh := sh, pc := .wait }
  /-- `emit(Take..); thread_spawn(monitor, w, j, a, pm);` -/
  | spawn {c : Cfg} {sh : Core.Shell} {w j a : Int} : c.pc = .disp →
      Core.dispatch.run c.sh = some ((w, j, a), sh) → 0 ≤ w →
      Step c { c with sh := sh, mons := c.mons ++ [(w, j)], log := c.log ++ [⟨Core.TAKE, w, j⟩] }
  | dispFault {c : Cfg} : c.pc = .disp → Core.dispatch.run c.sh = none →
      Step c { c with pc := .aborted }
  /-- monitor: the worker ended normally, `qput(Rec { kind: COMPLETE, w: w, job: job })` -/
  | complete {c : Cfg} {l₁ l₂ : List (Int × Int)} {w j : Int} : c.mons = l₁ ++ (w, j) :: l₂ →
      Step c { c with mons := l₁ ++ l₂, inbox := c.inbox ++ [⟨Core.COMPLETE, w, j⟩] }
  /-- monitor: the worker aborted, `qput(Rec { kind: CRASH, w: w, job: -1 })`; the
  environment's crashes fit an `i32` (the live system bounds them by the job count) -/
  | crash {c : Cfg} {l₁ l₂ : List (Int × Int)} {w j : Int} : c.mons = l₁ ++ (w, j) :: l₂ →
      c.crashes < 2147483647 → Step c { c with mons := l₁ ++ l₂, inbox := c.inbox ++ [⟨Core.CRASH, w, -1⟩], crashes := c.crashes + 1 }

/-- The configurations of `system <nw> <nj> ..`. -/
inductive Reach (nw nj : Int) : Cfg → Prop where
  | init {sh : Core.Shell} : Core.shell_new nw nj = some sh → Reach nw nj (cfg0 nj sh)
  | step {c c' : Cfg} : Reach nw nj c → Step c c' → Reach nw nj c'

/-- A log the model accepts event by event, from `s` to `t`. -/
inductive Replays : State → List Core.Rec → State → Prop where
  | nil (s : State) : Replays s [] s
  | snoc {s t u : State} {l : List Core.Rec} {r : Core.Rec} :
      Replays s l t → Wire.step t r.kind r.w r.job = (u, true) → Replays s (l ++ [r]) u

-- ---- tokens: who is accountable for what --------------------------------------

/-- What a message or monitor stands for: a job still to submit, a busy worker's
outcome, a down worker's restart. -/
inductive Key where
  | sub (j : Int)
  | wk (w : Int)
  | rst (w : Int)
  | junk
  deriving DecidableEq

def keyOf (r : Core.Rec) : Key :=
  if r.kind = Core.SUBMIT then .sub r.job
  else if r.kind = Core.COMPLETE ∨ r.kind = Core.CRASH then .wk r.w
  else if r.kind = Core.RESTART then .rst r.w
  else .junk

def keys (c : Cfg) : List Key := c.inbox.map keyOf ++ c.mons.map (fun m => Key.wk m.1)

/-- How many tokens each key must have, by the model state. -/
def want (s : State) : Key → Nat
  | .sub j => if 0 ≤ j ∧ j.toNat < s.J ∧ s.submitted j.toNat = false then 1 else 0
  | .wk w => if 0 ≤ w ∧ w.toNat < s.W ∧ isBusy (s.slot w.toNat) = true then 1 else 0
  | .rst w => if 0 ≤ w ∧ w.toNat < s.W ∧ s.slot w.toNat = .down then 1 else 0
  | .junk => 0

theorem toNat_eq_iff {a : Int} {b : Nat} (ha : 0 ≤ a) : a.toNat = b ↔ a = (b : Int) := by omega

theorem want_submit {s t : State} {j : Nat} (h : apply (.submit j) s = some t) (k : Key) :
    want t k + (if k = .sub (j : Int) then 1 else 0) = want s k := by
  simp only [apply] at h
  split at h
  · rename_i hc
    obtain ⟨hj, hns⟩ := hc
    cases (Option.some.inj h)
    cases k with
    | sub j' =>
      by_cases he : j' = (j : Int)
      · subst he; simp [want, upd, hj, hns]
      · by_cases h0 : 0 ≤ j'
        · have : j'.toNat ≠ j := by omega
          simp [want, upd, he, this]
        · simp [want, h0, he]
    | wk w => simp [want]
    | rst w => simp [want]
    | junk => simp [want]
  · simp at h

/-- Case split on whether an integer key is the event's identity `x`. -/
macro "keycase" y:ident x:term : tactic => `(tactic| (
  by_cases he : $y = (($x : Nat) : Int)
  · subst he; simp [want, upd, isBusy, *]
  · by_cases h0 : 0 ≤ $y
    · have hne : ($y).toNat ≠ $x := by omega
      simp [want, upd, isBusy, he, hne, *]
    · simp [want, h0, he]))

theorem want_take {s t : State} {w j : Nat} (h : apply (.take w j) s = some t) (k : Key) :
    want t k = want s k + (if k = .wk (w : Int) then 1 else 0) := by
  simp only [apply] at h
  split at h
  · rename_i hc
    obtain ⟨hw, hi, hr⟩ := hc
    cases (Option.some.inj h)
    cases k with
    | sub y => simp [want]
    | wk y => keycase y w
    | rst y => keycase y w
    | junk => simp [want]
  · simp at h

theorem want_complete {s t : State} {w j : Nat} (h : apply (.complete w j) s = some t) (k : Key) :
    want t k + (if k = .wk (w : Int) then 1 else 0) = want s k := by
  simp only [apply] at h
  split at h
  · rename_i hc
    obtain ⟨hw, hb⟩ := hc
    cases (Option.some.inj h)
    cases k with
    | sub y => simp [want]
    | wk y => keycase y w
    | rst y => keycase y w
    | junk => simp [want]
  · simp at h

theorem want_crash {s t : State} {w : Nat} (h : apply (.crash w) s = some t) (k : Key) :
    want t k + (if k = .wk (w : Int) then 1 else 0) = want s k + (if k = .rst (w : Int) then 1 else 0) := by
  simp only [apply] at h
  split at h
  · rename_i j hb
    split at h
    · rename_i hw
      cases (Option.some.inj h)
      cases k with
      | sub y => simp [want]
      | wk y => keycase y w
      | rst y => keycase y w
      | junk => simp [want]
    · simp at h
  · simp at h

theorem want_restart {s t : State} {w : Nat} (h : apply (.restart w) s = some t) (k : Key) :
    want t k + (if k = .rst (w : Int) then 1 else 0) = want s k := by
  simp only [apply] at h
  split at h
  · rename_i hc
    obtain ⟨hw, hd⟩ := hc
    cases (Option.some.inj h)
    cases k with
    | sub y => simp [want]
    | wk y => keycase y w
    | rst y => keycase y w
    | junk => simp [want]
  · simp at h

-- ---- model facts used below -------------------------------------------------------

/-- The worker an event touches. -/
def evW : Ev → Option Nat
  | .submit _ => none
  | .take w _ => some w
  | .complete w _ => some w
  | .crash w => some w
  | .restart w => some w

theorem apply_frame {ev : Ev} {s t : State} (h : apply ev s = some t) :
    t.W = s.W ∧ t.J = s.J ∧ t.submitted = (match ev with | .submit j => upd s.submitted j true | _ => s.submitted) ∧
    (∀ y, evW ev ≠ some y → t.slot y = s.slot y) ∧
    t.crashes = s.crashes + (match ev with | .crash _ => 1 | _ => 0) ∧
    t.restarts = s.restarts + (match ev with | .restart _ => 1 | _ => 0) := by
  cases ev <;> simp only [apply] at h <;> (repeat' split at h) <;> (try simp at h) <;> (try subst h) <;>
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> (try intro y hy) <;> simp_all [evW, upd] <;> omega

theorem step_accept {s t : State} {k w j : Int} (hk : k < Wire.PROBE) (h : Wire.step s k w j = (t, true)) :
    ∃ ev, Wire.toEv k w j = some ev ∧ apply ev s = some t := by
  simp only [Wire.step, show ¬ k ≥ Wire.PROBE by omega, ite_false] at h
  split at h
  · rename_i t' ht
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    cases he : Wire.toEv k w j with
    | none => simp [he] at ht
    | some e => exact ⟨e, rfl, by simpa [he] using ht⟩
  · simp at h

theorem toEv_cases {k w j : Int} {ev : Ev} (h : Wire.toEv k w j = some ev) :
    (k = Core.SUBMIT ∧ 0 ≤ j ∧ ev = .submit j.toNat) ∨
    (k = Core.TAKE ∧ 0 ≤ w ∧ 0 ≤ j ∧ ev = .take w.toNat j.toNat) ∨
    (k = Core.COMPLETE ∧ 0 ≤ w ∧ 0 ≤ j ∧ ev = .complete w.toNat j.toNat) ∨
    (k = Core.CRASH ∧ 0 ≤ w ∧ ev = .crash w.toNat) ∨
    (k = Core.RESTART ∧ 0 ≤ w ∧ ev = .restart w.toNat) := by
  unfold Wire.toEv at h
  simp only [toNat?_of] at h
  by_cases hw : 0 ≤ w <;> by_cases hj : 0 ≤ j <;> simp only [hw, hj, ite_true, ite_false] at h <;>
    (try split at h) <;> simp_all [Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART] <;> omega

-- ---- the invariant -------------------------------------------------------------------

/-- The CRASH records in a queue. -/
def ncr (l : List Core.Rec) : Nat := l.countP (fun r => decide (r.kind = Core.CRASH))

theorem ncr_append (a b : List Core.Rec) : ncr (a ++ b) = ncr a + ncr b := List.countP_append ..

theorem ncr_restart (x : Int) : ncr (restartMsg x) = 0 := by
  unfold restartMsg; split <;> simp [ncr, Core.RESTART, Core.CRASH]

/-- What holds of every configuration the live system reaches. -/
structure Good (nw nj : Int) (c : Cfg) : Prop where
  reach : GReach nw nj c.sh.s
  att : c.sh.attempts.length = c.sh.s.job.length
  pend : c.sh.pending = c.sh.s.crashes - c.sh.s.restarts
  /-- every token the model state calls for is in flight exactly once, and nothing else is -/
  tok : ∀ k, (keys c).count k = want (abs c.sh.s) k
  /-- a COMPLETE in flight, and a running monitor, name the job their worker holds -/
  cm : ∀ r ∈ c.inbox, r.kind = Core.COMPLETE →
    0 ≤ r.w ∧ 0 ≤ r.job ∧ (abs c.sh.s).slot r.w.toNat = .busy r.job.toNat
  mm : ∀ m ∈ c.mons, 0 ≤ m.1 ∧ 0 ≤ m.2 ∧ (abs c.sh.s).slot m.1.toNat = .busy m.2.toNat
  pc : c.pc = .wait ∨ c.pc = .disp ∨ c.pc = .done
  /-- back at the loop head, the dispatch loop has taken every enabled Take -/
  eager : c.pc = .wait → ∀ w j, apply (.take w j) (abs c.sh.s) = none
  fin : c.pc = .done → allDone (abs c.sh.s) ∧ c.sh.pending = 0
  replay : Replays (init nw.toNat nj.toNat) c.log (abs c.sh.s)
  wpos : 0 < c.sh.s.slot.length
  /-- no job has more attempts than there were crashes -/
  attb : ∀ a ∈ c.sh.attempts, 0 ≤ a ∧ a ≤ c.sh.s.crashes
  /-- every crash counted, or in flight, happened; and they fit an `i32` -/
  ccnt : c.sh.s.crashes + (ncr c.inbox : Int) ≤ (c.crashes : Int)
  cmax : c.crashes ≤ 2147483647

theorem Good.sb {nw nj : Int} {c : Cfg} (hG : Good nw nj c) : SB c.sh := ⟨hG.pend, hG.attb⟩

/-- A CRASH at the head of the queue leaves room to count it. -/
theorem Good.room {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {r : Core.Rec} {rest : List Core.Rec}
    (hin : c.inbox = r :: rest) : r.kind = Core.CRASH → c.sh.s.crashes < 2147483647 := by
  intro hk
  have h1 := hG.ccnt; have h2 := hG.cmax
  rw [hin] at h1; simp [ncr, List.countP_cons, hk] at h1
  omega

theorem sup_new_pos {nw nj : Int} {g : Core.Sup} (h : Core.sup_new nw nj = some g) : 1 ≤ nw := by
  by_cases hn : 1 ≤ nw
  · exact hn
  · exfalso
    simp only [Core.sup_new] at h
    have : ¬((decide (nw ≥ 1) && decide (nw ≤ Core.MAXW)) && decide (nj ≥ 1) && decide (nj ≤ Core.MAXJ)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp [this] at h
    exact absurd h (by simp [failure])

theorem count_submits (n : Nat) (k : Key) :
    ((submits n).map keyOf).count k =
      match k with
      | .sub y => if 0 ≤ y ∧ y.toNat < n then 1 else 0
      | _ => 0 := by
  induction n with
  | zero => cases k <;> simp [submits]
  | succ n ih =>
    have : (submits (n + 1)).map keyOf = (submits n).map keyOf ++ [Key.sub (n : Int)] := by
      simp [submits, List.range_succ, keyOf]
    rw [this, List.count_append, ih]
    cases k with
    | sub y =>
      simp only [List.count_singleton, beq_iff_eq, Key.sub.injEq]
      by_cases h1 : y = (n : Int)
      · subst h1; simp
      · by_cases h2 : 0 ≤ y ∧ y.toNat < n
        · have : 0 ≤ y ∧ y.toNat < n + 1 := ⟨h2.1, by omega⟩
          simp [h2, this, Ne.symm h1]
        · have : ¬(0 ≤ y ∧ y.toNat < n + 1) := by omega
          simp only [h2, this, ite_false, Ne.symm h1]
    | wk y => simp
    | rst y => simp
    | junk => simp

theorem good_init {nw nj : Int} {sh : Core.Shell} (h : Core.shell_new nw nj = some sh) :
    Good nw nj (cfg0 nj sh) := by
  obtain ⟨hs, ha, hp, h0⟩ := shell_new_spec h
  have hg := sup_new_some hs
  have hpos := sup_new_pos hs
  have habs : abs sh.s = init nw.toNat nj.toNat := by rw [hg, abs_sup0]
  refine ⟨.init hs, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [cfg0]⟩
  rotate_left 9
  · intro a ha'; rw [h0 a ha']; simp [cfg0, hg, sup0]
  · show sh.s.crashes + (ncr (submits nj.toNat) : Int) ≤ 0
    have : ncr (submits nj.toNat) = 0 := by simp [ncr, submits, List.countP_eq_zero, Core.SUBMIT, Core.CRASH]
    rw [this, hg]; simp [sup0]
  · show sh.pending = sh.s.crashes - sh.s.restarts
    rw [hp, hg]; simp [sup0]
  · intro k
    show ((submits nj.toNat).map keyOf ++ []).count k = _
    rw [List.append_nil, count_submits, show (cfg0 nj sh).sh = sh from rfl, habs]
    cases k <;> simp [want, init, isBusy]
  · intro r hr hk
    simp only [cfg0, submits, List.mem_map] at hr
    obtain ⟨j, -, rfl⟩ := hr
    simp [Core.SUBMIT, Core.COMPLETE] at hk
  · intro m hm; simp [cfg0] at hm
  · simp [cfg0]
  · intro _ w j; rw [show (cfg0 nj sh).sh = sh from rfl, habs]; simp [apply, init]
  · intro hd; simp [cfg0] at hd
  · simp only [cfg0, habs]; exact .nil _
  · show 0 < sh.s.slot.length
    rw [hg]; simp [sup0]; omega

-- ---- preservation ------------------------------------------------------------------

theorem want_le (s : State) (k : Key) : want s k ≤ 1 := by
  cases k <;> simp only [want] <;> (try split) <;> omega

theorem count_keys_cons {c : Cfg} {r : Core.Rec} {rest : List Core.Rec} (h : c.inbox = r :: rest) (k : Key) :
    (keys c).count k = (rest.map keyOf ++ c.mons.map (fun m => Key.wk m.1)).count k +
      (if keyOf r = k then 1 else 0) := by
  simp only [keys, h, List.map_cons, List.cons_append, List.count_cons, beq_iff_eq]

theorem count_pos_of_mem {k : Key} {l : List Key} (h : k ∈ l) : 1 ≤ l.count k :=
  List.count_pos_iff.mpr h

/-- A busy slot an event does not touch stays busy with the same job. -/
theorem frame_busy {ev : Ev} {s t : State} (ha : apply ev s = some t) {y j : Nat}
    (hb : s.slot y = .busy j) (hy : evW ev ≠ some y) : t.slot y = .busy j := by
  rw [(apply_frame ha).2.2.2.1 y hy, hb]

/-- After an event that touches only a worker no entry names (its slot is not busy,
or its one token is the record being consumed), every entry still names its job. -/
theorem frame_entries {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {ev : Ev} {t : State}
    (ha : apply ev (abs c.sh.s) = some t) (inbox' : List Core.Rec) (hsub : ∀ r ∈ inbox', r ∈ c.inbox)
    (hev : ∀ y, evW ev = some y → isBusy ((abs c.sh.s).slot y) = false ∨
      ((keys c).count (.wk (y : Int)) = 1 ∧ ∀ r ∈ inbox', keyOf r ≠ .wk (y : Int)) ∧
      ∀ m ∈ c.mons, m.1 ≠ (y : Int)) :
    (∀ r ∈ inbox', r.kind = Core.COMPLETE → 0 ≤ r.w ∧ 0 ≤ r.job ∧ t.slot r.w.toNat = .busy r.job.toNat) ∧
    (∀ m ∈ c.mons, 0 ≤ m.1 ∧ 0 ≤ m.2 ∧ t.slot m.1.toNat = .busy m.2.toNat) := by
  constructor
  · intro r hr hk
    obtain ⟨hw, hj, hb⟩ := hG.cm r (hsub r hr) hk
    refine ⟨hw, hj, frame_busy ha hb ?_⟩
    intro he
    rcases hev _ he with hn | ⟨⟨-, hno⟩, -⟩
    · simp [hb, isBusy] at hn
    · apply hno r hr
      simp [keyOf, hk, Core.COMPLETE, Core.SUBMIT]; omega
  · intro m hm
    obtain ⟨hw, hj, hb⟩ := hG.mm m hm
    refine ⟨hw, hj, frame_busy ha hb ?_⟩
    intro he
    rcases hev _ he with hn | ⟨-, hno⟩
    · simp [hb, isBusy] at hn
    · exact hno m hm (by omega)

theorem keyOf_kind {r : Core.Rec} :
    (r.kind = Core.SUBMIT → keyOf r = .sub r.job) ∧ (r.kind = Core.COMPLETE → keyOf r = .wk r.w) ∧
    (r.kind = Core.CRASH → keyOf r = .wk r.w) ∧ (r.kind = Core.RESTART → keyOf r = .rst r.w) ∧
    (r.kind = Core.TAKE → keyOf r = .junk) ∧ (6 ≤ r.kind → keyOf r = .junk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold keyOf <;>
    simp only [Core.SUBMIT, Core.COMPLETE, Core.CRASH, Core.RESTART, Core.TAKE] at * <;>
    by_cases a : r.kind = 0 <;> by_cases b : r.kind = 2 <;> by_cases d : r.kind = 3 <;>
    by_cases e : r.kind = 4 <;> simp [a, b, d, e] <;> omega

theorem finished_same {sh sh' : Core.Shell} {b : Bool} (h : Core.finished.run sh = some (b, sh')) : sh' = sh := by
  rw [finished_spec] at h; exact ((Prod.mk.inj (Option.some.inj h)).2).symm

theorem int_of_nat_eq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a.toNat = b.toNat + 1) : a = b + 1 := by omega

/-- **Receiving.** The head of the queue is always accepted, and the invariant holds after. -/
theorem good_recv {nw nj : Int} {c : Cfg} {sh sh' : Core.Shell} {r : Core.Rec} {rest : List Core.Rec}
    {x : Int} {b : Bool} (hG : Good nw nj c) (hin : c.inbox = r :: rest)
    (hf : Core.finished.run c.sh = some (false, sh)) (hkp : r.kind < Wire.PROBE)
    (hr : (Core.receive r).run sh = some ((b, x), sh')) :
    b = true ∧ Good nw nj { c with sh := sh', pc := .disp, inbox := rest ++ restartMsg x, log := c.log ++ [r] } := by
  have hsh := finished_same hf; subst hsh
  obtain ⟨hW, hI, hR⟩ := greach hG.reach
  have hroom := hG.room hin
  have hra := receive_att c.sh hW hI hG.att hG.sb r hkp hroom hr
  obtain ⟨b', g', att, h1, h2, hW', hI', hatt, hrecv⟩ := receive_spec c.sh hW hI hG.att hG.sb r hkp hroom
  -- the head's token is there exactly once
  have hc := count_keys_cons hin
  have hk1 := hc (keyOf r)
  simp only [ite_true] at hk1
  have hwl := want_le (abs c.sh.s) (keyOf r)
  rw [hG.tok] at hk1
  have hpos : 1 ≤ want (abs c.sh.s) (keyOf r) := by omega
  have hnone : (rest.map keyOf ++ c.mons.map (fun m => Key.wk m.1)).count (keyOf r) = 0 := by omega
  -- the model accepts it, and what that does to tokens, counters and slots
  have hsr : 0 ≤ (abs c.sh.s).crashes ∧ True := ⟨Nat.zero_le _, trivial⟩
  have hev : b' = true ∧ (∀ k, want (abs g') k + (if keyOf r = k then 1 else 0) =
        want (abs c.sh.s) k + ((restartMsg (if r.kind = Core.CRASH then r.w else -1)).map keyOf).count k) ∧
      (g'.crashes = c.sh.s.crashes + (if r.kind = Core.CRASH then 1 else 0) ∧
        g'.restarts = c.sh.s.restarts + (if r.kind = Core.RESTART then 1 else 0)) ∧
      (∃ ev, apply ev (abs c.sh.s) = some (abs g') ∧ ∀ y, evW ev = some y →
        isBusy ((abs c.sh.s).slot y) = false ∨ keyOf r = .wk (y : Int)) := by
    obtain ⟨hks, hkc, hkr, hkt, hkk, hkj⟩ := keyOf_kind (r := r)
    have hW0 := hW.2.1; have hW1 := hW.2.2; have hW0' := hW'.2.1; have hW1' := hW'.2.2
    -- accepted, given an enabled event
    have acc : ∀ ev t, Wire.toEv r.kind r.w r.job = some ev → apply ev (abs c.sh.s) = some t →
        b' = true ∧ abs g' = t := by
      intro ev t he ha
      simp only [Wire.step, show ¬ r.kind ≥ Wire.PROBE by omega, ite_false, he, Option.bind_some, ha] at h2
      exact ⟨(Prod.mk.inj h2).2.symm, (Prod.mk.inj h2).1.symm⟩
    have hcr : (abs c.sh.s).crashes = c.sh.s.crashes.toNat := rfl
    have hcr' : (abs g').crashes = g'.crashes.toNat := rfl
    have hre : (abs c.sh.s).restarts = c.sh.s.restarts.toNat := rfl
    have hre' : (abs g').restarts = g'.restarts.toNat := rfl
    by_cases k0 : r.kind = Core.SUBMIT
    · have hkey := hks k0
      rw [hkey] at hpos
      simp only [want] at hpos
      split at hpos
      · rename_i hc0
        obtain ⟨hj0, hjJ, hns⟩ := hc0
        have he : Wire.toEv r.kind r.w r.job = some (.submit r.job.toNat) := by
          simp [k0, Core.SUBMIT, Wire.toEv, toNat?_of, hj0]
        have ha : (apply (.submit r.job.toNat) (abs c.sh.s)).isSome := by simp [apply, hjJ, hns]
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ha
        obtain ⟨rfl, rfl⟩ := acc _ _ he ht
        have hf := apply_frame ht
        refine ⟨rfl, ?_, ?_, ⟨_, ht, fun y hy => by simp [evW] at hy⟩⟩
        · intro k
          have := want_submit ht k
          simp only [k0, show Core.SUBMIT ≠ Core.CRASH by decide, ite_false, restartMsg,
            show ¬ (0 : Int) ≤ -1 by omega, List.map_nil, List.count_nil, hkey]
          rw [show ((r.job.toNat : Nat) : Int) = r.job by omega] at this
          by_cases hk : k = .sub r.job
          · subst hk; simp at this ⊢; omega
          · simp [hk, Ne.symm hk] at this ⊢; omega
        · have := hf.2.2.2.2; simp only at this
          simp [k0, Core.SUBMIT, Core.CRASH, Core.RESTART]; omega
      · omega
    by_cases k2 : r.kind = Core.COMPLETE
    · have hkey := hkc k2
      obtain ⟨hw0, hj0, hb⟩ := hG.cm r (by simp [hin]) k2
      rw [hkey] at hpos
      simp only [want] at hpos
      split at hpos
      · rename_i hc0
        obtain ⟨-, hwW, -⟩ := hc0
        have he : Wire.toEv r.kind r.w r.job = some (.complete r.w.toNat r.job.toNat) := by
          simp [k2, Core.COMPLETE, Wire.toEv, toNat?_of, hj0, hw0]
        have ha : (apply (.complete r.w.toNat r.job.toNat) (abs c.sh.s)).isSome := by simp [apply, hwW, hb]
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ha
        obtain ⟨rfl, rfl⟩ := acc _ _ he ht
        have hf := apply_frame ht
        refine ⟨rfl, ?_, ?_, ⟨_, ht, fun y hy => Or.inr ?_⟩⟩
        · intro k
          have := want_complete ht k
          simp only [k2, show Core.COMPLETE ≠ Core.CRASH by decide, ite_false, restartMsg,
            show ¬ (0 : Int) ≤ -1 by omega, List.map_nil, List.count_nil, hkey]
          rw [show ((r.w.toNat : Nat) : Int) = r.w by omega] at this
          by_cases hk : k = .wk r.w
          · subst hk; simp at this ⊢; omega
          · simp [hk, Ne.symm hk] at this ⊢; omega
        · have := hf.2.2.2.2; simp only at this
          simp [k2, Core.COMPLETE, Core.CRASH, Core.RESTART]; omega
        · simp [evW] at hy; rw [hkey, ← hy]; congr 1; omega
      · omega
    by_cases k3 : r.kind = Core.CRASH
    · have hkey := hkr k3
      rw [hkey] at hpos
      simp only [want] at hpos
      split at hpos
      · rename_i hc0
        obtain ⟨hw0, hwW, hbz⟩ := hc0
        obtain ⟨j, hb⟩ : ∃ j, (abs c.sh.s).slot r.w.toNat = .busy j := by
          revert hbz; cases (abs c.sh.s).slot r.w.toNat <;> simp [isBusy]
        have he : Wire.toEv r.kind r.w r.job = some (.crash r.w.toNat) := by
          simp [k3, Core.CRASH, Wire.toEv, toNat?_of, hw0]
        have ha : (apply (.crash r.w.toNat) (abs c.sh.s)).isSome := by simp [apply, hwW, hb]
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ha
        obtain ⟨rfl, rfl⟩ := acc _ _ he ht
        have hf := apply_frame ht
        refine ⟨rfl, ?_, ?_, ⟨_, ht, fun y hy => Or.inr ?_⟩⟩
        · intro k
          have := want_crash ht k
          simp only [k3, ite_true, restartMsg, hw0, List.map_cons, List.map_nil, hkey]
          rw [show ((r.w.toNat : Nat) : Int) = r.w by omega] at this
          have hrk : keyOf ⟨Core.RESTART, r.w, -1⟩ = .rst r.w := by simp [keyOf, Core.RESTART, Core.SUBMIT, Core.COMPLETE, Core.CRASH]
          rw [hrk]
          by_cases hk : k = .wk r.w
          · subst hk; simp at this ⊢; omega
          · by_cases hk' : k = .rst r.w
            · subst hk'; simp at this ⊢; omega
            · simp [hk, Ne.symm hk, hk', Ne.symm hk'] at this ⊢; omega
        · have := hf.2.2.2.2; simp only at this
          simp [k3, Core.CRASH, Core.RESTART]; omega
        · simp [evW] at hy; rw [hkey, ← hy]; congr 1; omega
      · omega
    by_cases k4 : r.kind = Core.RESTART
    · have hkey := hkt k4
      rw [hkey] at hpos
      simp only [want] at hpos
      split at hpos
      · rename_i hc0
        obtain ⟨hw0, hwW, hd⟩ := hc0
        have he : Wire.toEv r.kind r.w r.job = some (.restart r.w.toNat) := by
          simp [k4, Core.RESTART, Wire.toEv, toNat?_of, hw0]
        have ha : (apply (.restart r.w.toNat) (abs c.sh.s)).isSome := by simp [apply, hwW, hd]
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ha
        obtain ⟨rfl, rfl⟩ := acc _ _ he ht
        have hf := apply_frame ht
        refine ⟨rfl, ?_, ?_, ⟨_, ht, fun y hy => Or.inl ?_⟩⟩
        · intro k
          have := want_restart ht k
          simp only [k4, show Core.RESTART ≠ Core.CRASH by decide, ite_false, restartMsg,
            show ¬ (0 : Int) ≤ -1 by omega, List.map_nil, List.count_nil, hkey]
          rw [show ((r.w.toNat : Nat) : Int) = r.w by omega] at this
          by_cases hk : k = .rst r.w
          · subst hk; simp at this ⊢; omega
          · simp [hk, Ne.symm hk] at this ⊢; omega
        · have := hf.2.2.2.2; simp only at this
          simp [k4, Core.CRASH, Core.RESTART]; omega
        · simp [evW] at hy; rw [← hy, hd]; rfl
      · omega
    -- any other kind has no token
    exfalso
    have : keyOf r = .junk := by
      unfold keyOf; simp only [Core.SUBMIT, Core.COMPLETE, Core.CRASH, Core.RESTART] at *; simp [k0, k2, k3, k4]
    rw [this] at hpos; simp [want] at hpos
  obtain ⟨hb', htk, hpd, ev, hap, hevw⟩ := hev
  subst hb'
  rw [hrecv] at hr
  obtain ⟨hbx, hsh'⟩ := Prod.mk.inj (Option.some.inj hr)
  obtain ⟨hbt, hx⟩ := Prod.mk.inj hbx
  subst hbt hsh' hx
  have hf := apply_frame hap
  have hJ : g'.job.length = c.sh.s.job.length := hf.2.1
  have hWl : g'.slot.length = c.sh.s.slot.length := hf.1
  have hA := hG.att
  have hwp := hG.wpos
  have hfr := frame_entries hG hap rest (fun r' hr' => by simp [hin, hr'])
    (fun y hy => by
      rcases hevw y hy with h | h
      · exact Or.inl h
      · rw [h] at hnone
        have hz := List.count_eq_zero.mp hnone
        simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hz
        refine Or.inr ⟨⟨by rw [← h, hG.tok]; omega, fun r' hr' he => hz.1 r' hr' he⟩, fun m hm he => hz.2 m hm (by rw [he])⟩)
  have hc0 := hW.2.1
  refine ⟨rfl, .step r hG.reach h1, by simp only; omega, ?_, ?_, ?_, hfr.2, by simp, by simp, by simp,
    .snoc hG.replay h2, by simp only; omega, ?_, ?_, hG.cmax⟩
  rotate_left 3
  · intro a ha
    dsimp only at ha ⊢
    have hcr : c.sh.s.crashes ≤ g'.crashes := by rw [hpd.1]; split <;> omega
    rcases hra with ⟨-, hk3, j0, -, -, hjl, he⟩ | ⟨-, he⟩
    · simp only at he; rw [he] at ha
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · have := hG.attb a ha; omega
      · rw [hpd.1, if_pos hk3]
        have := hG.attb _ (List.getElem_mem hjl)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]; omega
    · simp only at he; rw [he] at ha; have := hG.attb a ha; omega
  · show g'.crashes + (ncr (rest ++ restartMsg _) : Int) ≤ (c.crashes : Int)
    have h0 := hG.ccnt
    rw [hin] at h0
    rw [ncr_append, ncr_restart, hpd.1]
    simp only [ncr, List.countP_cons] at h0 ⊢
    by_cases k3 : r.kind = Core.CRASH <;> simp only [k3, decide_true, decide_false, ite_true, ite_false] at h0 ⊢ <;>
      omega
  · show _ = g'.crashes - g'.restarts
    rw [hpd.1, hpd.2, hG.pend]
    by_cases k3 : r.kind = Core.CRASH <;> by_cases k4 : r.kind = Core.RESTART <;>
      simp [k3, k4] <;> omega
  · intro k
    have e : (rest.map keyOf ++ c.mons.map (fun m => Key.wk m.1)).count k + (if keyOf r = k then 1 else 0) =
        want (abs c.sh.s) k := by rw [← hc k]; exact hG.tok k
    have h1 := htk k
    show ((rest ++ _).map keyOf ++ c.mons.map (fun m => Key.wk m.1)).count k = _
    simp only [Bool.true_and, decide_eq_true_eq, List.map_append, List.count_append] at e h1 ⊢
    by_cases hk : keyOf r = k <;> simp only [hk, ite_true, ite_false] at e h1 <;> omega
  · intro r' hr' hk
    simp only [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact hfr.1 r' hr' hk
    · simp only [restartMsg] at hr'
      split at hr' <;> simp at hr'
      rw [hr'.2] at hk; simp [Core.RESTART, Core.COMPLETE] at hk

/-- The head of the queue carries a token, so it is a SUBMIT, COMPLETE, CRASH or RESTART. -/
theorem head_kind {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {r : Core.Rec} {rest : List Core.Rec}
    (hin : c.inbox = r :: rest) : r.kind < Core.STOP := by
  have h := hG.tok (keyOf r)
  have : 1 ≤ (keys c).count (keyOf r) := count_pos_of_mem (by simp [keys, hin])
  obtain ⟨-, -, -, -, hkk, hkj⟩ := keyOf_kind (r := r)
  by_cases h6 : 6 ≤ r.kind
  · rw [hkj h6] at h this; simp [want] at h; omega
  · by_cases h1 : r.kind = Core.TAKE
    · rw [hkk h1] at h this; simp [want] at h; omega
    · simp only [Core.STOP]; omega

/-- **The invariant is inductive**, and no step leads to `halted` or `aborted`. -/
theorem good_step {nw nj : Int} {c c' : Cfg} (hG : Good nw nj c) (hs : Step c c') : Good nw nj c' := by
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  cases hs with
  | finish hp hf =>
    have hsh := finished_same hf; subst hsh
    rw [finished_spec] at hf
    have hb := (Prod.mk.inj (Option.some.inj hf)).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact { hG with pc := by simp, eager := by simp, fin := fun _ => hb }
  | finishFault hp hf => rw [finished_spec] at hf; simp at hf
  | stop hp hf hin hk => have := head_kind hG hin; omega
  | probe hp hf hin hk hpr => have := head_kind hG hin; simp [Wire.PROBE, Core.STOP] at *; omega
  | recv hp hf hin hk hpr hr => exact (good_recv hG hin hf hpr hr).2
  | refuse hp hf hin hk hpr hr => have := (good_recv hG hin hf hpr hr).1; simp at this
  | recvFault hp hf hin hk hpr hr =>
    have hsh := finished_same hf; subst hsh
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := receive_spec c.sh hW hI hG.att hG.sb _ hpr (hG.room hin)
    rw [h] at hr; simp at hr
  | idle hp hd hw =>
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, hneg⟩ | ⟨w, j, g', hw0, -, -, -, -, -, a, -, h⟩
    · rw [h] at hd
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
      exact { hG with pc := by simp, eager := fun _ => hneg, fin := by simp }
    · rw [h] at hd
      have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hd)).1).1; omega
  | dispFault hp hd =>
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, -, h⟩ <;>
      rw [h] at hd <;> simp at hd
  | spawn hp hd hw =>
    rename_i sh w j a
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, -⟩ | ⟨w', j', g', hw0, hj0, h1, h2, hW', hI', a', -, h⟩
    · rw [h] at hd; have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hd)).1).1; omega
    rw [h] at hd
    obtain ⟨hwja, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, hja⟩ := Prod.mk.inj hwja
    obtain ⟨rfl, -⟩ := Prod.mk.inj hja
    obtain ⟨ev, hte, hap⟩ := step_accept (by simp [Core.TAKE, Wire.PROBE]) h2
    rw [show Core.TAKE = 1 from rfl, toEv_take hw0 hj0] at hte
    cases (Option.some.inj hte)
    have hf := apply_frame hap
    have hidle : (abs c.sh.s).slot w'.toNat = .idle := by
      simp only [apply] at hap; split at hap
      · rename_i hc; exact hc.2.1
      · simp at hap
    have hfr := frame_entries hG hap c.inbox (fun r hr => hr)
      (fun y hy => Or.inl (by simp [evW] at hy; rw [← hy, hidle]; rfl))
    have hA := hG.att; have hwp := hG.wpos
    have hJ : g'.job.length = c.sh.s.job.length := hf.2.1
    have hWl : g'.slot.length = c.sh.s.slot.length := hf.1
    have hcc : g'.crashes = c.sh.s.crashes := by
      have hc := hf.2.2.2.2.1; simp only at hc
      have e1 : (abs g').crashes = g'.crashes.toNat := rfl
      have e2 : (abs c.sh.s).crashes = c.sh.s.crashes.toNat := rfl
      have := hW.2.1; have := hW'.2.1; omega
    refine ⟨.step _ hG.reach h1, by simp only; omega, ?_, ?_, hfr.1, ?_, by simp [hp], by simp [hp], by simp [hp],
      .snoc hG.replay h2, by simp only; omega, fun a ha => by rw [hcc]; exact hG.attb a ha,
      by simp only [hcc]; exact hG.ccnt, hG.cmax⟩
    · show c.sh.pending = g'.crashes - g'.restarts
      have hc := hf.2.2.2.2; simp only at hc
      have e1 : (abs g').crashes = g'.crashes.toNat := rfl
      have e2 : (abs c.sh.s).crashes = c.sh.s.crashes.toNat := rfl
      have e3 : (abs g').restarts = g'.restarts.toNat := rfl
      have e4 : (abs c.sh.s).restarts = c.sh.s.restarts.toNat := rfl
      have := hG.pend; have := hW.2.1; have := hW.2.2; have := hW'.2.1; have := hW'.2.2
      omega
    · intro k
      have := hG.tok k
      have hw' := want_take hap k
      rw [show ((w'.toNat : Nat) : Int) = w' by omega] at hw'
      show (c.inbox.map keyOf ++ (c.mons ++ [(w', j')]).map (fun m => Key.wk m.1)).count k = _
      simp only [keys, List.map_append, List.count_append, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, beq_iff_eq] at this ⊢
      by_cases hk : k = .wk w'
      · subst hk; simp at hw' this ⊢; omega
      · simp [hk, Ne.symm hk] at hw' this ⊢; omega
    · intro m hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hfr.2 m hm
      · refine ⟨hw0, hj0, ?_⟩
        simp only [apply] at hap; split at hap
        · rw [← Option.some.inj hap]; simp [upd]
        · simp at hap
  | complete hm =>
    rename_i l₁ l₂ w j
    obtain ⟨hw0, hj0, hb⟩ := hG.mm (w, j) (by simp [hm])
    refine { hG with tok := ?_, cm := ?_, mm := ?_, ccnt := ?_ }
    rotate_left 3
    · show _ + (ncr (c.inbox ++ _) : Int) ≤ _
      have := hG.ccnt; simp [ncr_append, ncr, Core.COMPLETE, Core.CRASH] at this ⊢; omega
    · intro k
      have := hG.tok k
      simp only [keys, hm] at this
      show ((c.inbox ++ _).map keyOf ++ _).count k = _
      simp only [List.map_append, List.count_append, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, beq_iff_eq] at this ⊢
      have hkey : keyOf ⟨Core.COMPLETE, w, j⟩ = .wk w := by simp [keyOf, Core.COMPLETE, Core.SUBMIT]
      rw [hkey]; omega
    · intro r hr hk
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hG.cm r hr hk
      · exact ⟨hw0, hj0, hb⟩
    · intro m hm'
      exact hG.mm m (by rw [hm]; simp only [List.mem_append, List.mem_cons] at hm' ⊢; rcases hm' with h | h <;> simp [h])
  | crash hm hlt =>
    rename_i l₁ l₂ w j
    refine { hG with tok := ?_, cm := ?_, mm := ?_, ccnt := ?_, cmax := by simp only; omega }
    rotate_left 3
    · show _ + (ncr (c.inbox ++ _) : Int) ≤ ((c.crashes + 1 : Nat) : Int)
      have := hG.ccnt; simp [ncr_append, ncr, Core.CRASH] at this ⊢; omega
    · intro k
      have := hG.tok k
      simp only [keys, hm] at this
      show ((c.inbox ++ _).map keyOf ++ _).count k = _
      simp only [List.map_append, List.count_append, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, beq_iff_eq] at this ⊢
      have hkey : keyOf ⟨Core.CRASH, w, -1⟩ = .wk w := by
        simp [keyOf, Core.COMPLETE, Core.SUBMIT, Core.CRASH]
      rw [hkey]; omega
    · intro r hr hk
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hG.cm r hr hk
      · simp [Core.CRASH, Core.COMPLETE] at hk
    · intro m hm'
      exact hG.mm m (by rw [hm]; simp only [List.mem_append, List.mem_cons] at hm' ⊢; rcases hm' with h | h <;> simp [h])

-- ---- the results -----------------------------------------------------------------

theorem reach_good {nw nj : Int} {c : Cfg} (h : Reach nw nj c) : Good nw nj c := by
  induction h with
  | init h => exact good_init h
  | step _ hs ih => exact good_step ih hs

/-- **Safety.** The live supervisor never refuses an event (so never stops early with
a trace the model rejects) and never trips a runtime check. -/
theorem shell_safe {nw nj : Int} {c : Cfg} (h : Reach nw nj c) : c.pc ≠ .halted ∧ c.pc ≠ .aborted := by
  rcases (reach_good h).pc with h | h | h <;> simp [h]

/-- **The log is a model behaviour.** Every event the supervisor commits is one the
model accepts, in order, from the initial state to the abstraction of its state. -/
theorem shell_refines {nw nj : Int} {c : Cfg} (h : Reach nw nj c) :
    Replays (init nw.toNat nj.toNat) c.log (abs c.sh.s) := (reach_good h).replay

theorem count_exists {n : Nat} {p : Nat → Bool} (h : 1 ≤ count n p) : ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [count] at h
  | succ n ih =>
    simp only [count] at h
    by_cases hp : p n = true
    · exact ⟨n, by omega, hp⟩
    · simp [hp] at h; obtain ⟨i, hi, hpi⟩ := ih h; exact ⟨i, by omega, hpi⟩

theorem keys_nil {c : Cfg} (h : ∀ k, (keys c).count k = 0) : c.inbox = [] ∧ c.mons = [] := by
  cases hk : keys c with
  | nil => simp [keys] at hk; exact hk
  | cons k l => have := h k; rw [hk] at this; simp at this

/-- **Settled.** When the supervisor leaves its loop it has finished every job, and
nothing is left behind: no message in flight, no monitor running, every worker idle,
no restart pending. -/
theorem shell_settled {nw nj : Int} {c : Cfg} (h : Reach nw nj c) (hd : c.pc = .done) :
    allDone (abs c.sh.s) ∧ c.inbox = [] ∧ c.mons = [] ∧ c.sh.pending = 0 ∧
      ∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle := by
  have hG := reach_good h
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  obtain ⟨hall, hp⟩ := hG.fin hd
  have hdown : downCount (abs c.sh.s) = 0 := by
    have hacc := hI.2.1
    have := hG.pend
    have e1 : (abs c.sh.s).crashes = c.sh.s.crashes.toNat := rfl
    have e2 : (abs c.sh.s).restarts = c.sh.s.restarts.toNat := rfl
    unfold accounting at hacc
    have := hW.2.1; have := hW.2.2
    omega
  have hidle : ∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle := by
    intro w hw
    cases hs : (abs c.sh.s).slot w with
    | idle => rfl
    | busy j =>
      obtain ⟨hj, -, -, hdn, -⟩ := held_alone hI hw hs
      have := hall j hj; simp_all
    | down =>
      have : 1 ≤ downCount (abs c.sh.s) := count_pos (n := (abs c.sh.s).W) hw (by simp [hs])
      omega
  have hz : ∀ k, (keys c).count k = 0 := by
    intro k; rw [hG.tok k]
    cases k with
    | sub j =>
      simp only [want]; split
      · rename_i hc
        obtain ⟨-, hj, hns⟩ := hc
        have := hI.1 j.toNat hj
        have hdn := hall j.toNat hj
        simp [hns, hdn, b2n] at this
      · rfl
    | wk w =>
      simp only [want]; split
      · rename_i hc; obtain ⟨-, hw, hb⟩ := hc
        have := hidle w.toNat hw; simp [this, isBusy] at hb
      · rfl
    | rst w =>
      simp only [want]; split
      · rename_i hc; obtain ⟨-, hw, hb⟩ := hc
        have := hidle w.toNat hw; simp [this] at hb
      · rfl
    | junk => rfl
  obtain ⟨h1, h2⟩ := keys_nil hz
  exact ⟨hall, h1, h2, hp, hidle⟩

/-- **Progress.** Short of `done`, some thread can always act: the supervisor, or a
monitor whose worker ends. The system cannot deadlock with work outstanding. -/
theorem shell_progress {nw nj : Int} {c : Cfg} (h : Reach nw nj c) (hd : c.pc ≠ .done) :
    ∃ c', Step c c' := by
  have hG := reach_good h
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  rcases hG.pc with hp | hp | hp
  · -- at the loop head
    cases hf : Core.finished.run c.sh with
    | none => rw [finished_spec] at hf; simp at hf
    | some p =>
      obtain ⟨b, sh⟩ := p
      have hsh := finished_same hf; subst hsh
      cases b with
      | true => exact ⟨_, .finish hp hf⟩
      | false =>
        cases hm : c.mons with
        | cons m l => exact ⟨_, .complete (l₁ := []) (l₂ := l) (w := m.1) (j := m.2) (by simp [hm])⟩
        | nil =>
          cases hin : c.inbox with
          | cons r rest =>
            have hk := head_kind hG hin
            have hk' : r.kind < Wire.PROBE := by simp [Core.STOP, Wire.PROBE] at *; omega
            have hk'' : r.kind ≠ Core.STOP := by omega
            obtain ⟨b', _, _, _, _, _, _, _, hrec⟩ := receive_spec c.sh hW hI hG.att hG.sb r hk' (hG.room hin)
            cases b' with
            | true => exact ⟨_, .recv hp hf hin hk'' hk' hrec⟩
            | false => exact ⟨_, .refuse hp hf hin hk'' hk' hrec⟩
          | nil =>
            -- nothing in flight: then nothing is owed, so `finished` holds
            exfalso
            have hz : ∀ k, want (abs c.sh.s) k = 0 := by
              intro k; rw [← hG.tok k]; simp [keys, hin, hm]
            rw [finished_spec] at hf
            have hb := (Prod.mk.inj (Option.some.inj hf)).1
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hb
            have e1 : (abs c.sh.s).crashes = c.sh.s.crashes.toNat := rfl
            have e2 : (abs c.sh.s).restarts = c.sh.s.restarts.toNat := rfl
            have hacc := hI.2.1; unfold accounting at hacc
            have := hG.pend; have := hW.2.1; have := hW.2.2
            -- a down worker would owe a RESTART
            have hnd : ∀ w, w < (abs c.sh.s).W → (abs c.sh.s).slot w ≠ .down := by
              intro w hw hdn
              have := hz (.rst (w : Int)); simp [want, hw, hdn] at this
            -- a busy worker would owe an outcome
            have hnb : ∀ w j, w < (abs c.sh.s).W → (abs c.sh.s).slot w ≠ .busy j := by
              intro w j hw hb
              have := hz (.wk (w : Int)); simp [want, hw, hb, isBusy] at this
            rcases hb with hb | hb
            · obtain ⟨j, hjJ, hjd⟩ : ∃ j, j < (abs c.sh.s).J ∧ (abs c.sh.s).done j ≠ true := by
                by_cases h' : ∃ j, j < (abs c.sh.s).J ∧ (abs c.sh.s).done j ≠ true
                · exact h'
                · exfalso; apply hb; intro j hj
                  by_cases hdj : (abs c.sh.s).done j = true
                  · exact hdj
                  · exact absurd ⟨j, hj, hdj⟩ h'
              have hpart := hI.1 j hjJ
              have hsub : (abs c.sh.s).submitted j = true := by
                cases hs : (abs c.sh.s).submitted j
                · have := hz (.sub (j : Int)); simp [want, hjJ, hs] at this
                · rfl
              have hho : holders (abs c.sh.s) j = 0 := by
                by_cases hne : holders (abs c.sh.s) j = 0
                · exact hne
                exfalso
                obtain ⟨w, hw, hwb⟩ := count_exists (show 1 ≤ holders (abs c.sh.s) j by omega)
                exact hnb w j hw (by simpa using hwb)
              have hrd : (abs c.sh.s).ready j = true := by
                cases hr : (abs c.sh.s).ready j <;> simp_all [b2n]
              -- worker 0 is neither busy nor down, so it is idle and Take(0, j) is enabled
              have h0 : 0 < (abs c.sh.s).W := hG.wpos
              have hi : (abs c.sh.s).slot 0 = .idle := by
                cases hs : (abs c.sh.s).slot 0 with
                | idle => rfl
                | busy k => exact absurd hs (hnb 0 k h0)
                | down => exact absurd hs (hnd 0 h0)
              have := hG.eager hp 0 j
              simp [apply, h0, hi, hrd] at this
            · have : downCount (abs c.sh.s) ≠ 0 := by omega
              obtain ⟨w, hw, hwd⟩ := count_exists (show 1 ≤ downCount (abs c.sh.s) by omega)
              exact hnd w hw (by simpa using hwd)
  · -- in the dispatch loop
    obtain ⟨hW, hI, -⟩ := greach hG.reach
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, -⟩ | ⟨w, j, g', hw0, -, -, -, -, -, a, -, h⟩
    · exact ⟨_, .idle hp h (by omega)⟩
    · exact ⟨_, .spawn hp h hw0⟩
  · exact absurd hp hd

-- ---- termination ---------------------------------------------------------------------

/-- What is left to do, weighted so that every step but a monitor's crash lowers it:
a SUBMIT becomes a ready job (6 → 4 + the dispatch phase), a ready job a monitor
(4 → 3), a monitor a COMPLETE (3 → 2), a COMPLETE or RESTART nothing (2 → the
dispatch phase); a CRASH (8) becomes a ready job and a RESTART (4 + 2 + 1). -/
def wt (r : Core.Rec) : Nat :=
  if r.kind = Core.SUBMIT then 6 else if r.kind = Core.COMPLETE then 2
  else if r.kind = Core.CRASH then 8 else if r.kind = Core.RESTART then 2 else 1

def pcw : Pc → Nat
  | .wait => 1
  | .disp => 2
  | _ => 0

def readyCount (s : State) : Nat := count s.J s.ready

def μ (c : Cfg) : Nat := (c.inbox.map wt).sum + 3 * c.mons.length + 4 * readyCount (abs c.sh.s) + pcw c.pc

theorem ready_delta {ev : Ev} {s t : State} (hI : Inv s) (h : apply ev s = some t) :
    readyCount t + (match ev with | .take .. => 1 | _ => 0) =
      readyCount s + (match ev with | .submit _ => 1 | .crash _ => 1 | _ => 0) := by
  unfold readyCount
  cases ev with
  | submit j =>
    simp only [apply] at h; split at h
    · rename_i hc
      cases (Option.some.inj h)
      have hp := hI.1 j hc.1
      have hr : s.ready j = false := by
        revert hp; rw [hc.2]; cases s.ready j <;> simp [b2n]
      have := count_upd (n := s.J) (p := s.ready) (q := upd s.ready j true) hc.1
        (fun i hi => by simp [upd, hi])
      simp [upd, hr, b2n] at this ⊢; omega
    · simp at h
  | take w j =>
    simp only [apply] at h; split at h
    · rename_i hc
      cases (Option.some.inj h)
      have hj := ready_in hI hc.2.2
      have := count_upd (n := s.J) (p := s.ready) (q := upd s.ready j false) hj
        (fun i hi => by simp [upd, hi])
      simp [upd, hc.2.2, b2n] at this ⊢; omega
    · simp at h
  | complete w j =>
    simp only [apply] at h; split at h
    · cases (Option.some.inj h); simp
    · simp at h
  | crash w =>
    simp only [apply] at h; split at h
    · rename_i j hb
      split at h
      · rename_i hw
        cases (Option.some.inj h)
        obtain ⟨hj, -, hr, -, -⟩ := held_alone hI hw hb
        have := count_upd (n := s.J) (p := s.ready) (q := upd s.ready j true) hj
          (fun i hi => by simp [upd, hi])
        simp [upd, hr, b2n] at this ⊢; omega
      · simp at h
    · simp at h
  | restart w =>
    simp only [apply] at h; split at h
    · cases (Option.some.inj h); simp
    · simp at h

theorem sum_cons (r : Core.Rec) (l : List Core.Rec) : ((r :: l).map wt).sum = wt r + (l.map wt).sum := by
  simp

/-- Every step either is a monitor reporting a crash, or lowers `μ`. -/
theorem measure_step {nw nj : Int} {c c' : Cfg} (hG : Good nw nj c) (hs : Step c c') :
    c'.crashes = c.crashes + 1 ∨ (c'.crashes = c.crashes ∧ μ c' < μ c) := by
  have hG' := good_step hG hs
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  cases hs with
  | finish hp hf =>
    have hsh := finished_same hf; subst hsh
    right; simp [μ, pcw, hp]
  | finishFault => exact absurd hG'.pc (by simp)
  | stop => exact absurd hG'.pc (by simp)
  | probe hp hf hin hk hpr => have := head_kind hG hin; simp [Wire.PROBE, Core.STOP] at *; omega
  | refuse => exact absurd hG'.pc (by simp)
  | recvFault => exact absurd hG'.pc (by simp)
  | dispFault => exact absurd hG'.pc (by simp)
  | idle hp hd hw =>
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, -⟩ | ⟨w, j, g', hw0, -, -, -, -, -, a, -, h⟩
    · rw [h] at hd; obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
      right; simp [μ, pcw, hp]
    · rw [h] at hd; have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hd)).1).1; omega
  | spawn hp hd hw =>
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, -⟩ | ⟨w', j', g', hw0, hj0, h1, h2, hW', hI', a', -, h⟩
    · rw [h] at hd; have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hd)).1).1; omega
    rw [h] at hd
    obtain ⟨hwja, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, hja⟩ := Prod.mk.inj hwja
    obtain ⟨rfl, -⟩ := Prod.mk.inj hja
    obtain ⟨ev, hte, hap⟩ := step_accept (by simp [Core.TAKE, Wire.PROBE]) h2
    rw [show Core.TAKE = 1 from rfl, toEv_take hw0 hj0] at hte
    cases (Option.some.inj hte)
    have := ready_delta hI hap
    right; refine ⟨rfl, ?_⟩
    simp only [μ, pcw, hp, List.length_append, List.length_singleton] at this ⊢
    omega
  | complete hm =>
    rename_i l₁ l₂ w j
    right; refine ⟨rfl, ?_⟩
    simp only [μ, hm, List.length_append, List.length_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp [wt, Core.COMPLETE, Core.SUBMIT]; omega
  | crash hm _ => left; rfl
  | recv hp hf hin hk hpr hr =>
    right; refine ⟨rfl, ?_⟩
    have hsh := finished_same hf; subst hsh
    obtain ⟨b', g', att, h1, h2, hW', hI', -, hrecv⟩ := receive_spec c.sh hW hI hG.att hG.sb _ hpr (hG.room hin)
    rw [hrecv] at hr
    obtain ⟨hbx, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbx
    obtain ⟨ev, hte, hap⟩ := step_accept hpr h2
    have hd := ready_delta hI hap
    simp only [μ, hin, pcw, hp, sum_cons, List.map_append, List.sum_append] at hd ⊢
    rcases toEv_cases hte with ⟨hk', -, rfl⟩ | ⟨hk', -, -, rfl⟩ | ⟨hk', -, -, rfl⟩ | ⟨hk', hw0, rfl⟩ | ⟨hk', -, rfl⟩ <;>
      simp [hk', wt, restartMsg, Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART] at hd ⊢ <;>
      (try simp [hw0, wt, Core.SUBMIT, Core.COMPLETE, Core.CRASH, Core.RESTART]) <;> omega

theorem acc_of_good {nw nj : Int} (B : Nat) : ∀ n m (c : Cfg), B - c.crashes ≤ n → μ c ≤ m → Good nw nj c →
    Acc (fun c' c => Step c c' ∧ c'.crashes ≤ B) c := by
  intro n
  induction n with
  | zero =>
    intro m
    induction m with
    | zero =>
      intro c _ hm hG; constructor; intro c' ⟨hs, hb⟩
      rcases measure_step hG hs with h | ⟨-, h⟩ <;> omega
    | succ m ihm =>
      intro c hn hm hG; constructor; intro c' ⟨hs, hb⟩
      rcases measure_step hG hs with h | ⟨h, hμ⟩
      · omega
      · exact ihm c' (by omega) (by omega) (good_step hG hs)
  | succ n ihn =>
    intro m
    induction m with
    | zero =>
      intro c hn hm hG; constructor; intro c' ⟨hs, hb⟩
      rcases measure_step hG hs with h | ⟨-, h⟩
      · exact ihn (μ c') c' (by omega) (Nat.le_refl _) (good_step hG hs)
      · omega
    | succ m ihm =>
      intro c hn hm hG; constructor; intro c' ⟨hs, hb⟩
      rcases measure_step hG hs with h | ⟨h, hμ⟩
      · exact ihn (μ c') c' (by omega) (Nat.le_refl _) (good_step hG hs)
      · exact ihm c' (by omega) (by omega) (good_step hG hs)

/-- **Termination.** With at most `B` crashes reported, there is no infinite run:
the relation "one step, crash count still within `B`" is well-founded from every
reachable configuration. -/
theorem shell_terminates {nw nj : Int} (B : Nat) {c : Cfg} (h : Reach nw nj c) :
    Acc (fun c' c => Step c c' ∧ c'.crashes ≤ B) c :=
  acc_of_good B _ _ c (Nat.le_refl _) (Nat.le_refl _) (reach_good h)

theorem acc_no_chain {α : Type} {R : α → α → Prop} {x : α} (h : Acc R x) :
    ∀ f : Nat → α, f 0 = x → (∀ i, R (f (i + 1)) (f i)) → False := by
  induction h with
  | intro x _ ih =>
    intro f h0 hf
    exact ih (f 1) (h0 ▸ hf 0) (fun i => f (i + 1)) rfl (fun i => hf (i + 1))

/-- **Every run completes.** An infinite run reports unboundedly many crashes; and a
run that stops, stops at `done` (`shell_progress`), settled (`shell_settled`). So
with finitely many crashes, every run of the live system ends with all jobs done. -/
theorem shell_infinite_runs_crash {nw nj : Int} (f : Nat → Cfg) (h0 : Reach nw nj (f 0))
    (hf : ∀ i, Step (f i) (f (i + 1))) (B : Nat) : ∃ i, B < (f i).crashes := by
  by_cases hc : ∃ i, B < (f i).crashes
  · exact hc
  · exfalso
    refine acc_no_chain (shell_terminates B h0) f rfl (fun i => ⟨hf i, ?_⟩)
    by_cases h' : B < (f (i + 1)).crashes
    · exact absurd ⟨_, h'⟩ hc
    · omega

end Supervisor.Live
