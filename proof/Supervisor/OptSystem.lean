import Supervisor.GooseLift
import Supervisor.OptStart
import Supervisor.Terminate

/-!
# The live system, running the optimized threads

`OptThreads` and `OptSup` show, one thread at a time, that the tree code generation
receives makes the requests its machine makes. This file runs those trees under
`GooseRt.Run`, the same runtime as `System.lean`: a thread is a specialization, its
arguments, the messages it has received and the number of requests it has made, and its
next action is the request `GooseSem` logs next. No thread is assumed to behave like its
machine: `Threads.prog` does not occur in the definition. The process starts as the block
of `start` that the optimizer inlines into `main`; `OptWhole.lean` adds `main`'s `collect`.

`local_sup` proves the premise of `GooseLift`, one thread at a time, so its simulations
apply to every interleaving; the `opt_*` theorems are the `sys_*` theorems about the
optimized system.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptSystem
open GS GooseRt GooseLift Threads OptRefines OptThreads OptSup OptStart Supervisor Supervisor.CoreRefines Supervisor.Live
  Supervisor.Sys

/-! ## Reading a request -/

def decRec : V → Option Core.Rec
  | .tag 0 [.int k, .int w, .int j] => some ⟨k, w, j⟩
  | _ => none

def decInts : List V → Option (List Int)
  | [] => some []
  | .int i :: vs => (decInts vs).map (i :: ·)
  | _ => none

def decMsg : V → Option Msg
  | .tag 0 [e, .bool ok, .arr vs] => match decRec e, decInts vs with
      | some r, some xs => some (.Logged ⟨r, ok, xs⟩)
      | _, _ => none
  | v => (decRec v).map .Rec

theorem decInts_enc (xs : List Int) : decInts (xs.map .int) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [decInts, ih]

theorem decMsg_enc (m : Msg) : decMsg (encMsg m) = some m := by
  cases m with
  | Rec r => rfl
  | Logged m => simp [encMsg, encRec, decMsg, decRec, decInts_enc]

theorem decInts_sound : ∀ {vs : List V} {xs : List Int}, decInts vs = some xs → vs = xs.map .int
  | [], xs, h => by cases h; rfl
  | v :: vs, xs, h => by
    cases v <;> simp only [decInts, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨ys, hy, rfl⟩ := h
    rw [decInts_sound hy]; rfl

theorem decRec_sound {v : V} {r : Core.Rec} (h : decRec v = some r) : v = encRec r := by
  unfold decRec at h; split at h
  · cases h; rfl
  · cases h

/-- Decoding is not trusted: it accepts only what `encMsg` produces. -/
theorem decMsg_sound {v : V} {m : Msg} (h : decMsg v = some m) : v = encMsg m := by
  unfold decMsg at h; split at h
  · split at h
    · rename_i hr hx; cases h; rw [decRec_sound hr, decInts_sound hx]; rfl
    · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h; exact decRec_sound hr

/-! ## The optimized threads as a program for `GooseRt.Run` -/

/-- A thread of the optimized system: specialization `sp` on `args`, having received `O`
and made `k` requests. -/
inductive OSt where
  | code (sp : Nat) (args : List V) (O : List Core.Rec) (k : Nat)

/-- The action a logged request asks for, by a thread that goes on as `s`, or as `r m` on
receiving `m`. A spawn starts the specialization it names, on the arguments it gives. -/
def request {σ : Type} (t : OSt → σ) (s : σ) (r : Msg → Option σ) : V → Option (Act σ Msg)
  | .tag 0 [.int q, v] => match decMsg v with
      | some m => if (m.q : Int) = q then some (.put m s) else none
      | none => none
  | .tag 1 [.int sp, .tup vs] => some (.spawn (t (.code sp.toNat vs [] 0)) s)
  | .tag 2 [.int q] => some (.get q.toNat r)
  | _ => none

/-- The next action of a thread that has made `k` requests and, run with that budget, shows
`x`: the request after the `k`-th. Everything else that is not a return is `none`, which ends
the program: an abort, undefined behaviour, a stuck term, and a run that spends its loop
bound with no request. So a proof that the system never aborts excludes all of them. -/
def nextAct {σ : Type} (t : OSt → σ) (x : Option (List V × Fin)) (k : Nat) (s : σ) (r : Msg → Option σ) :
    Option (Act σ Msg) :=
  match x with
  | some (log, .halt) => match log.drop k with
      | [rq] => request t s r rq
      | _ => none
  | some (_, .exit) => some .exit
  | _ => none

/-- `code sp args O k` on receiving a message: it takes only a `Rec`. -/
def got (sp : Nat) (args : List V) (O : List Core.Rec) (k : Nat) : Msg → Option OSt
  | .Rec x => some (.code sp args (O ++ [x]) k)
  | _ => none

/-- The next action of `code sp args O k`: run the tree on the messages `O` with a budget
of `k` requests, call depth `d` and loop bound `F`. -/
def codeAct (d F sp : Nat) (args : List V) (O : List Core.Rec) (k : Nat) : Option (Act OSt Msg) :=
  nextAct id (oobs d sp args O k F) k (.code sp args O (k + 1)) (got sp args O (k + 1))

/-- The optimized system's program, at call depth `d + 2` and loop bound `φ k` for a
thread's `k+1`-th request. -/
def oprog (d : Nat) (φ : Nat → Nat) : OSt → Option (Act OSt Msg)
  | .code sp args O k => codeAct (d + 2) (φ k) sp args O k

abbrev OSys := Proc OSt Msg

/-- One atomic action of one thread of the optimized system. -/
def OStep (d : Nat) (φ : Nat → Nat) (p p' : OSys) : Prop := Run (oprog d φ) Msg.q p p'

/-- `main` runs its inlined `start(nw, nj, pm)`; nothing else is queued or running. -/
def osys0 (nw nj pm : Int) : OSys :=
  { threads := [.code 6 [.int nw, .int nj, .int pm] [] 0], queues := fun _ => [], aborted := false }

def OReach (d : Nat) (φ : Nat → Nat) (nw nj pm : Int) : OSys → Prop := Reach (oprog d φ) Msg.q (osys0 nw nj pm)

/-! ## A machine's history

`Path s₀ O pre s`: from `s₀`, having received `O` and made the requests `pre`, the machine
is at `s`. Its silent steps leave `O` and `pre` alone. -/

inductive Path (s₀ : St) : List Core.Rec → List V → St → Prop where
  | init : Path s₀ [] [] s₀
  | next {O pre s s'} : Path s₀ O pre s → prog s = some (.next s') → Path s₀ O pre s'
  | put {O pre s s' m} : Path s₀ O pre s → prog s = some (.put m s') →
      Path s₀ O (pre ++ [rqPut m.q (encMsg m)]) s'
  | get {O pre s s' q k r} : Path s₀ O pre s → prog s = some (.get q k) → k (.Rec r) = some s' →
      Path s₀ (O ++ [r]) (pre ++ [rqGet q]) s'
  | spawn {O pre s s' t rq} : Path s₀ O pre s → prog s = some (.spawn t s') → spawnReq t = some rq →
      Path s₀ O (pre ++ [rq]) s'

theorem map_cat_nil (x : Option (List V × Fin)) : x.map (cat []) = x := by cases x <;> simp [cat]

/-- An observation from `s₀` that covers the path is the path, then an observation from `s`. -/
theorem path_obs {s₀ s : St} {O : List Core.Rec} {pre : List V} (h : Path s₀ O pre s) :
    ∀ (N : Nat) (O' : List Core.Rec) (b : Nat) (y : List V × Fin), mobs N s₀ (O ++ O') (pre.length + b) = some y →
      ∃ N' z, mobs N' s O' b = some z ∧ y = cat pre z := by
  induction h with
  | init => intro N O' b y h; exact ⟨N, y, by simpa using h, by simp [cat]⟩
  | next _ hp ih =>
    intro N O' b y h
    obtain ⟨N', z, hz, rfl⟩ := ih N O' b y h
    cases N' with
    | zero => cases hz
    | succ n => exact ⟨n, z, by simpa [mobs, hp] using hz, rfl⟩
  | put _ hp ih =>
    intro N O' b y h
    obtain ⟨N', z, hz, rfl⟩ := ih N O' (b + 1) y (by simpa [Nat.add_assoc, Nat.add_comm 1 b] using h)
    cases N' with
    | zero => cases hz
    | succ n =>
      simp only [mobs, hp, Option.map_eq_some_iff] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact ⟨n, z', hz', by simp [cat]⟩
  | @get O pre s s' q k r _ hp hk ih =>
    intro N O' b y h
    obtain ⟨N', z, hz, rfl⟩ := ih N (r :: O') (b + 1) y (by simpa [Nat.add_assoc, Nat.add_comm 1 b] using h)
    cases N' with
    | zero => cases hz
    | succ n =>
      simp only [mobs, hp, hk, Option.map_eq_some_iff] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact ⟨n, z', hz', by simp [cat]⟩
  | spawn _ hp ht ih =>
    intro N O' b y h
    obtain ⟨N', z, hz, rfl⟩ := ih N O' (b + 1) y (by simpa [Nat.add_assoc, Nat.add_comm 1 b] using h)
    cases N' with
    | zero => cases hz
    | succ n =>
      simp only [mobs, hp, ht, Option.map_eq_some_iff] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact ⟨n, z', hz', by simp [cat]⟩

/-- An observation bounds the silent steps from where it starts. -/
theorem mobs_acc : ∀ {n : Nat} {s : St} {O : List Core.Rec} {b : Nat} {y : List V × Fin},
    mobs n s O b = some y → Acc (Sil prog) s
  | 0, _, _, _, _, h => by cases h
  | n + 1, s, O, b, y, h => by
    constructor; intro s' hs
    have hs : prog s = some (.next s') := hs
    simp only [mobs, hs] at h; exact mobs_acc h

/-! ## One thread, related -/

/-- The machine a specialization starts as: `start` on `main`'s arguments, the supervisor on
`start`'s, a monitor on the supervisor's. -/
inductive Starts : Nat → List V → St → Prop where
  | entry (nw nj pm : Int) : Starts 6 [.int nw, .int nj, .int pm] (startSt nw nj pm)
  | sup (nw nj pm : Int) : Starts 7 [.int nw, .int nj, .bool true, .int pm] (supSt nw nj true pm)
  | mon (w j a pm : Int) : pm < 2 ^ 63 → Starts 32 [.int w, .int j, .int a, .int pm] (monSt w j a pm)

/-- What `sup_obs` asks of the messages received so far, and what carries it to the next
receive: every crash received has been counted, but one just received. The others receive
nothing. -/
def Hist (O : List Core.Rec) : St → Prop
  | .supervisor pc l => (∀ r ∈ O, r.kind < Wire.PROBE) ∧ (ncr O : Int) < 2147483647 ∧
      (pc ≠ .p2 → (ncr O : Int) ≤ (if pc = .p0 then 0 else l.sh.s.crashes) +
        (if pc = .p4 ∧ l.r.kind = Core.CRASH then 1 else 0))
  | .monitor _ _ => O = []
  | .start _ _ => O = []

/-- An optimized thread and the machine it stands for. -/
inductive TR : OSt → St → Prop where
  | code {sp : Nat} {args : List V} {O : List Core.Rec} {pre : List V} {s₀ s : St} :
      Starts sp args s₀ → Path s₀ O pre s → Hist O s → TR (.code sp args O pre.length) s

/-- The per-thread theorems, as one: a spawned specialization observes its machine. -/
theorem obs_eq {sp : Nat} {args : List V} {s₀ : St} (h : Starts sp args s₀) (d F : Nat) (O : List Core.Rec) (b : Nat)
    (hF : b < F) (hO : sp = 7 → (∀ r ∈ O, r.kind < Wire.PROBE) ∧ (ncr O : Int) < 2147483647) :
    ∃ N, Eqv (oobs (d + 2) sp args O b F) (mobs N s₀ O b) := by
  cases h with
  | entry nw nj pm => exact start_obs (d + 2) F nw nj pm O b
  | sup nw nj pm => exact sup_obs d F nw nj true pm O b hF (hO rfl).1 (hO rfl).2
  | mon w j a pm hpm => exact ⟨3, monitor_obs d w j a pm hpm O b F⟩

/-! ## The premises of `sup_obs`, from what the machine system guarantees -/

theorem inv_of {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {q : Sys} (h : SReach nw nj pm q) {pc : supervisorPc} {l : supervisorL}
    (hm : St.supervisor pc l ∈ q.threads) :
    pc = .p0 ∨ ∃ c, TI nw nj pm q c ∧ supv q.threads = some (pc, l) := by
  rcases reach_inv h0 hpm h with ⟨-, hB⟩ | ⟨c, hT⟩
  · left; cases hB <;> rename_i ht _ <;> simp_all
  · right
    obtain ⟨l₁, l₂, hs⟩ := List.append_of_mem hm
    obtain ⟨h1, h2⟩ := sup_alone (hs ▸ hT.corr.one)
    exact ⟨c, hT, by rw [hs]; exact supv_at h1 h2 pc l⟩

/-- The supervisor's shell invariants, where the code is about to use them. -/
theorem good_si {nw nj : Int} {c : Cfg} (hR : Live.Reach nw nj c) : SI c.sh := by
  have hG := reach_good hR
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  exact ⟨hW, hI, hG.sb, hG.att⟩

/-- At `.p4` the record the supervisor holds is the abstract queue's head. -/
theorem p4_head {nw nj pm : Int} {q : Sys} {c : Cfg} (hT : TI nw nj pm q c) {l : supervisorL}
    (hsv : supv q.threads = some (.p4, l)) : ∃ rest, c.inbox = l.r :: rest := by
  have hq := hT.corr.queue; rw [hsv] at hq
  simp only [front, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hq
  cases h : c.inbox with
  | nil => simp [h] at hq
  | cons r rest => simp [h] at hq; exact ⟨rest, by rw [hq.1]⟩

theorem ncr_snoc (O : List Core.Rec) (r : Core.Rec) :
    (ncr (O ++ [r]) : Int) = ncr O + (if r.kind = Core.CRASH then 1 else 0) := by
  rw [ncr_append]; by_cases h : r.kind = Core.CRASH <;> simp [ncr, h]

theorem hist_same {O : List Core.Rec} {pc pc' : supervisorPc} {l l' : supervisorL} (h : Hist O (.supervisor pc l))
    (h0 : pc ≠ .p0) (h2 : pc ≠ .p2) (h4 : pc ≠ .p4) (h0' : pc' ≠ .p0) (h4' : pc' ≠ .p4)
    (hc : l'.sh.s.crashes = l.sh.s.crashes) : Hist O (.supervisor pc' l') := by
  refine ⟨h.1, h.2.1, fun _ => ?_⟩
  have := h.2.2 h2; simp only [h0, h4, h0', h4', false_and, ite_false, hc] at this ⊢; exact this

/-- What a step of the supervisor other than a receive leaves of its history. -/
theorem hist_step {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {q : Sys} (h : SReach nw nj pm q) {pc : supervisorPc} {l : supervisorL} {s' : St}
    (hm : St.supervisor pc l ∈ q.threads) {O : List Core.Rec} (hH : Hist O (.supervisor pc l))
    (hp : prog (.supervisor pc l) = some (.next s') ∨ (∃ m, prog (.supervisor pc l) = some (.put m s')) ∨
      ∃ t, prog (.supervisor pc l) = some (.spawn t s')) : Hist O s' := by
  rcases inv_of h0 hpm h hm with rfl | ⟨c, hT, hsv⟩
  · rw [sup_p0] at hp
    cases hn : Core.shell_new l.nw l.nj with
    | none => simp [hn] at hp
    | some sh =>
      simp [hn] at hp; subst hp
      have hz : sh.s.crashes = 0 := by rw [sup_new_some (shell_new_spec hn).1]; rfl
      refine ⟨hH.1, hH.2.1, fun _ => ?_⟩
      have := hH.2.2 (by decide); simpa [hz] using this
  · have hloc := hT.corr.loc; rw [hsv] at hloc
    obtain ⟨hlive, -, hloc⟩ := hloc
    have hG := reach_good hT.reach
    have hS := good_si hT.reach
    cases pc with
    | p0 => exact hloc.elim
    | p3 =>
      rw [sup_p3 l hlive] at hp
      cases hf : Core.finished.run l.sh with
      | none => simp [hf] at hp
      | some x =>
        obtain ⟨b, sh'⟩ := x
        have := finished_same hf; subst this
        cases b <;> simp [hf] at hp
        subst hp; exact hist_same hH (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    | p4 =>
      obtain ⟨hpc, hsh, hf⟩ := hloc
      obtain ⟨rest, hin⟩ := p4_head hT hsv
      have h6 := head_kind hG hin
      have hp8 : l.r.kind < Wire.PROBE := by simp [Core.STOP, Wire.PROBE] at h6 ⊢; omega
      have hn6 : l.r.kind ≠ Core.STOP := by simp [Core.STOP] at h6 ⊢; omega
      rw [sup_p4 l h6 (by rw [← hsh]; exact recv_lb hG hin hp8)] at hp
      cases hr : (Core.receive l.r).run l.sh with
      | none => simp [hr] at hp
      | some x =>
        obtain ⟨⟨ok, x⟩, sh'⟩ := x
        simp [hr] at hp; subst hp
        cases ok with
        | false => exact (no_bad hT.reach (.refuse hpc (hsh ▸ hf) hin hn6 hp8 (hsh ▸ hr)) (Or.inl rfl)).elim
        | true =>
          obtain ⟨b', g', att, -, h2, hW', -, -, hr'⟩ := receive_spec c.sh hS.wf hS.inv hS.len hS.sb l.r hp8 (hG.room hin)
          rw [hsh, hr] at hr'
          obtain ⟨⟨rfl, -⟩, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
          have hc := (step_counts hp8 h2).1
          have e1 : (abs g').crashes = g'.crashes.toNat := rfl
          have e2 : (abs c.sh.s).crashes = c.sh.s.crashes.toNat := rfl
          have w1 := hS.wf.2.1; have w3 := hW'.2.1
          refine ⟨hH.1, hH.2.1, fun _ => ?_⟩
          have hb := hH.2.2 (by decide)
          rw [e1, e2] at hc; rw [← hsh] at hb
          simp only [reduceCtorEq, false_and, true_and, ite_false, ite_true] at hb hc ⊢
          split at hb <;> split at hc <;> simp_all <;> omega
    | p5 =>
      obtain ⟨-, -, -, -, -, hok⟩ := hloc
      rw [sup_p5 l hlive hok] at hp
      split at hp <;> simp at hp <;> subst hp <;>
        exact hist_same hH (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    | p6 =>
      obtain ⟨-, hsh⟩ := hloc
      rw [sup_p6 l (by rw [← hsh]; exact disp_lb hG)] at hp
      cases hd : Core.dispatch.run l.sh with
      | none => simp [hd] at hp
      | some x =>
        obtain ⟨⟨w, j, a⟩, sh'⟩ := x
        have hc := (disp_si (hsh ▸ hS) hd).2.1
        by_cases hw : 0 ≤ w <;> simp [hd, hw] at hp <;> subst hp <;>
          exact hist_same hH (by decide) (by decide) (by decide) (by decide) (by decide) hc
    | p7 =>
      rw [sup_p7 l] at hp; simp at hp; subst hp
      exact hist_same hH (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    | p1 =>
      rw [sup_p1 l (by rw [← hloc.2]; exact wf_lb hS.wf)] at hp; simp at hp; subst hp
      exact ⟨hH.1, hH.2.1, fun h => absurd rfl h⟩
    | p2 => rw [sup_p2 l] at hp; simp at hp

/-- A receive: the message is a record, not a probe, and crashes received stay below the bound:
each was counted, or is this one, and there are at most `nj ≤ 64`. -/
theorem hist_get {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {q : Sys} (h : SReach nw nj pm q) {l : supervisorL} (hm : St.supervisor .p3 l ∈ q.threads) {O : List Core.Rec}
    (hH : Hist O (.supervisor .p3 l)) {r : Core.Rec} {rest : List Msg} (hq : q.queues 0 = .Rec r :: rest) :
    Hist (O ++ [r]) (.supervisor .p4 { l with r := r }) := by
  rcases inv_of h0 hpm h hm with h | ⟨c, hT, hsv⟩
  · cases h
  have hloc := hT.corr.loc; rw [hsv] at hloc
  obtain ⟨hlive, -, hloc⟩ := hloc
  have hG := reach_good hT.reach
  have hin := hT.corr.queue; rw [hsv, hq] at hin
  obtain ⟨rs, hin⟩ : ∃ rs, c.inbox = r :: rs := by
    cases h : c.inbox with
    | nil => simp [h, front] at hin
    | cons r' rs => simp [h, front] at hin; exact ⟨rs, by rw [hin.1]⟩
  have h6 := head_kind hG hin
  have hcc := hG.ccnt; rw [hin] at hcc
  have hb := hH.2.2 (by decide)
  have hnj := (reach_nj hT.reach).2
  have hbd := hT.bound
  have hn := ncr_snoc O r
  have hin1 : (ncr (r :: rs) : Int) = ncr rs + (if r.kind = Core.CRASH then 1 else 0) := by
    rw [show r :: rs = [r] ++ rs from rfl, ncr_append]
    by_cases h : r.kind = Core.CRASH <;> simp [ncr, h] <;> omega
  rw [hloc.2] at hcc
  simp only [reduceCtorEq, false_and, ite_false] at hb
  refine ⟨fun x hx => ?_, by omega, fun _ => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hH.1 x hx
    · simp at hx; subst hx; simp [Core.STOP, Wire.PROBE] at h6 ⊢; omega
  · simp only [reduceCtorEq, true_and, ite_false]; rw [hn]; omega

/-- Only `.p3` receives and only `.p7` spawns. -/
theorem sup_quiet {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {q : Sys} (h : SReach nw nj pm q) {pc : supervisorPc} {l : supervisorL}
    (hm : St.supervisor pc l ∈ q.threads) (h3 : pc ≠ .p3) (h7 : pc ≠ .p7) :
    (∀ i k, prog (.supervisor pc l) ≠ some (.get i k)) ∧ ∀ t s', prog (.supervisor pc l) ≠ some (.spawn t s') := by
  rcases inv_of h0 hpm h hm with rfl | ⟨c, hT, hsv⟩
  · rw [sup_p0]; cases Core.shell_new l.nw l.nj <;> simp
  · have hloc := hT.corr.loc; rw [hsv] at hloc
    obtain ⟨hlive, -, hloc⟩ := hloc
    have hG := reach_good hT.reach
    cases pc with
    | p0 => exact hloc.elim
    | p3 => exact absurd rfl h3
    | p7 => exact absurd rfl h7
    | p4 =>
      obtain ⟨rest, hin⟩ := p4_head hT hsv
      have h6 := head_kind hG hin
      rw [sup_p4 l h6 (by rw [← hloc.2.1]; exact recv_lb hG hin (by simp [Core.STOP, Wire.PROBE] at h6 ⊢; omega))]
      cases (Core.receive l.r).run l.sh <;> simp
    | p5 => rw [sup_p5 l hlive hloc.2.2.2.2.2]; split <;> simp
    | p6 =>
      rw [sup_p6 l (by rw [← hloc.2]; exact disp_lb hG)]
      cases Core.dispatch.run l.sh with
      | none => simp
      | some x => by_cases hw : 0 ≤ x.1.1 <;> simp [hw]
    | p1 => rw [sup_p1 l (by rw [← hloc.2]; exact wf_lb (good_si hT.reach).wf)]; simp
    | p2 => rw [sup_p2 l]; simp

/-- The supervisor's one receive. -/
theorem sup_gets {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {q : Sys} (h : SReach nw nj pm q) {pc : supervisorPc} {l : supervisorL} (hm : St.supervisor pc l ∈ q.threads)
    {i : Nat} {k : Msg → Option St} (hp : prog (.supervisor pc l) = some (.get i k)) :
    pc = .p3 ∧ i = 0 ∧ (∃ c, TI nw nj pm q c ∧ supv q.threads = some (.p3, l)) ∧ k = fun m => match m with
      | .Rec v => some (.supervisor .p4 { l with r := v })
      | _ => none := by
  have h3 : pc = .p3 := by
    by_cases h3 : pc = .p3
    · exact h3
    · by_cases h7 : pc = .p7
      · subst h7; rw [sup_p7 l] at hp; simp at hp
      · exact absurd hp ((sup_quiet h0 hpm h hm h3 h7).1 i k)
  subst h3
  rcases inv_of h0 hpm h hm with h | ⟨c, hT, hsv⟩
  · cases h
  have hloc := hT.corr.loc; rw [hsv] at hloc
  rw [sup_p3 l hloc.1] at hp
  cases hf : Core.finished.run l.sh with
  | none => simp [hf] at hp
  | some x =>
    obtain ⟨b, sh'⟩ := x
    have := finished_same hf; subst this
    cases b <;> simp [hf] at hp
    exact ⟨rfl, hp.1.symm, ⟨c, hT, hsv⟩, hp.2.symm⟩

/-! ## One thread at a time -/

theorem starts_hist {sp : Nat} {args : List V} {s : St} (h : Starts sp args s) : Hist [] s := by
  cases h with
  | sup => exact ⟨by simp, by simp [ncr], fun _ => by simp [ncr]⟩
  | entry => rfl
  | mon => rfl

/-- How a thread's observation from where it stands reads as its next action. -/
theorem next_obs {sp : Nat} {args : List V} {O : List Core.Rec} {pre : List V} {s₀ s : St}
    (hI : Starts sp args s₀) (hP : Path s₀ O pre s) (hH : Hist O s) (d F : Nat) (hF : pre.length < F) :
    ∃ x n z, oobs (d + 2) sp args O pre.length F = some x ∧ mobs (n + 1) s [] 0 = some z ∧
      norm x = norm (cat pre z) := by
  have hO : sp = 7 → (∀ r ∈ O, r.kind < Wire.PROBE) ∧ (ncr O : Int) < 2147483647 := by
    intro _
    cases s with
    | start => cases (show O = [] from hH); simp [ncr]
    | monitor => cases (show O = [] from hH); simp [ncr]
    | supervisor => exact ⟨hH.1, hH.2.1⟩
  obtain ⟨N, x, y, hx, hy, hn⟩ := obs_eq hI d F O pre.length hF hO
  obtain ⟨N', z, hz, rfl⟩ := path_obs hP N [] 0 y (by simpa using hy)
  cases N' with
  | zero => cases hz
  | succ n => exact ⟨x, n, z, hx, hz, hn⟩

theorem norm_abort {x : List V × Fin} {l : List V} (h : norm x = norm (l, .abort)) : x.2 = .abort := by
  unfold norm at h; split at h
  · assumption
  · rw [h]; rfl

theorem norm_ne {x : List V × Fin} {l : List V} {f : Fin} (hf : f ≠ .abort) (h : norm x = norm (l, f)) : x = (l, f) := by
  simp only [norm, hf, ite_false] at h
  split at h
  · cases h; exact absurd rfl hf
  · exact h

theorem act_halt {d F sp : Nat} {args : List V} {O : List Core.Rec} {pre : List V} {rq : V}
    (h : oobs d sp args O pre.length F = some (pre ++ [rq], .halt)) : codeAct d F sp args O pre.length =
      request id (.code sp args O (pre.length + 1)) (got sp args O (pre.length + 1)) rq := by
  simp [codeAct, nextAct, h]

/-- The machine starts a thread only as `Starts` says. -/
theorem spawn_starts {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {q : Sys} (h : SReach nw nj pm q) {s s' t : St} (hm : s ∈ q.threads) (hp : prog s = some (.spawn t s')) :
    ∃ sp args, spawnReq t = some (rqSpawn sp args) ∧ Starts sp args t := by
  cases s with
  | start pc l =>
    cases pc with
    | p1 =>
      simp only [prog, start_at] at hp; cases hp
      exact ⟨7, _, rfl, .sup l.nw l.nj l.pm⟩
    | p0 => simp [prog, start_at] at hp
    | p2 => simp [prog, start_at] at hp
    | p3 =>
      simp only [prog, start_at] at hp
      split at hp
      · cases hc : ckI 32 l.j_i <;> simp [hc] at hp
      · simp at hp
  | monitor pc l =>
    cases pc with
    | p0 => rw [monitor_p0] at hp; cases hp
    | p1 => cases hp
  | supervisor pc l =>
    have key : pc = .p7 := by
      by_cases h7 : pc = .p7
      · exact h7
      · by_cases h3 : pc = .p3
        · subst h3
          rcases inv_of h0 hpm h hm with h | ⟨c, hT, hsv⟩
          · cases h
          have hloc := hT.corr.loc; rw [hsv] at hloc
          rw [sup_p3 l hloc.1] at hp
          cases hf : Core.finished.run l.sh with
          | none => simp [hf] at hp
          | some x => obtain ⟨b, sh'⟩ := x; cases b <;> simp [hf] at hp
        · exact absurd hp ((sup_quiet h0 hpm h hm h3 h7).2 t s')
    subst key
    have hlp : l.pm = pm := by
      rcases inv_of h0 hpm h hm with h | ⟨c, hT, hsv⟩
      · cases h
      · have hloc := hT.corr.loc; rw [hsv] at hloc; exact hloc.2.1
    rw [sup_p7 l] at hp; cases hp
    exact ⟨32, _, rfl, .mon l.w l.j l.a l.pm (by omega)⟩

/-- `start` goes on as `start`, and never receives. -/
theorem start_stays {pc : startPc} {l : startL} {s' : St}
    (hp : prog (.start pc l) = some (.next s') ∨ (∃ m, prog (.start pc l) = some (.put m s')) ∨
      ∃ t, prog (.start pc l) = some (.spawn t s')) : ∃ pc' l', s' = .start pc' l' := by
  cases pc <;> simp only [prog, start_at] at hp
  case p3 =>
    split at hp
    · cases hc : ckI 32 l.j_i <;> simp [hc] at hp; exact ⟨_, _, hp.symm⟩
    · simp at hp; exact ⟨_, _, hp.symm⟩
  all_goals simp at hp; try exact ⟨_, _, hp.symm⟩

theorem start_ng (pc : startPc) (l : startL) (i : Nat) (k : Msg → Option St) : prog (.start pc l) ≠ some (.get i k) := by
  cases pc <;> simp only [prog, start_at] <;> try simp
  split
  · cases ckI 32 l.j_i <;> simp
  · simp

theorem hist_run {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {q : Sys} (h : SReach nw nj pm q) {s s' : St} (hm : s ∈ q.threads) {O : List Core.Rec} (hH : Hist O s)
    (hp : prog s = some (.next s') ∨ (∃ m, prog s = some (.put m s')) ∨ ∃ t, prog s = some (.spawn t s')) :
    Hist O s' := by
  cases s with
  | start => obtain ⟨_, _, rfl⟩ := start_stays hp; exact hH
  | supervisor pc l => exact hist_step h0 hpm h hm hH hp
  | monitor pc l =>
    cases pc with
    | p0 => simp [monitor_p0] at hp; subst hp; exact hH
    | p1 => simp [prog, monitor_at] at hp

/-- **The premise of the lifting, for the optimized threads**: `obs_eq`, read as one action. -/
theorem local_sup (d : Nat) (φ : Nat → Nat) (hφ : ∀ k, k < φ k) {nw nj pm : Int}
    (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807) :
    Local (oprog d φ) prog Msg.q (SReach nw nj pm) TR where
  inv h hs := .step h hs
  fin {q o s} h hm hr := by
    cases hr with
    | code hI hP hH =>
      obtain ⟨_, _, z, -, hz, -⟩ := next_obs hI hP hH 0 _ (Nat.lt_succ_self _)
      exact mobs_acc hz
  act {q l₁ l₂ o s} h hok hs hr := by
    have hm : s ∈ q.threads := by rw [hs]; simp
    cases hr with
    | @code sp args O pre s₀ _ hI hP hH =>
      obtain ⟨x, n, z, hx, hz, hn⟩ := next_obs hI hP hH d (φ pre.length) (hφ _)
      cases hp : prog s with
      | none =>
        simp only [mobs, hp] at hz; cases hz
        have := norm_abort hn
        obtain ⟨x1, x2⟩ := x; cases this
        right; simp only [oprog, codeAct, nextAct, hx]; exact .abort
      | some a =>
        cases a with
        | next s' =>
          exact Or.inl ⟨s', rfl, .code hI (.next hP hp) (hist_run h0 hpm h hm hH (.inl hp))⟩
        | put m s' =>
          simp only [mobs, hp] at hz; cases hz
          have := norm_ne (by simp) hn; subst this
          right; simp only [oprog]; rw [act_halt hx]
          simp only [request, rqPut, decMsg_enc, ite_true]
          have := TR.code hI (.put hP hp) (hist_run h0 hpm h hm hH (.inr (.inl ⟨_, hp⟩)))
          simp only [List.length_append, List.length_singleton] at this
          exact .put this
        | get i k =>
          simp only [mobs, hp] at hz; cases hz
          have := norm_ne (by simp) hn; subst this
          right; simp only [oprog]; rw [act_halt hx]
          simp only [request, rqGet, Int.toNat_natCast]
          refine .get fun m rest hq => ?_
          cases s with
          | start pc l => exact absurd hp (start_ng pc l i k)
          | monitor pc l => exact absurd hp (mon_ng pc l i k)
          | supervisor pc l =>
            obtain ⟨rfl, rfl, -, rfl⟩ := sup_gets h0 hpm h hm hp
            cases m with
            | Logged m => exact Or.inl ⟨rfl, rfl⟩
            | Rec r =>
              have hs' : (fun m => match m with
                | Msg.Rec v => some (St.supervisor .p4 { l with r := v })
                | _ => none) (Msg.Rec r) = some (.supervisor .p4 { l with r := r }) := rfl
              refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
              have := TR.code hI (.get hP hp hs') (hist_get h0 hpm h hm hH hq)
              simpa only [List.length_append, List.length_singleton] using this
        | spawn t s' =>
          obtain ⟨sp', args', hrq, hst⟩ := spawn_starts h0 hpm h hm hp
          simp only [mobs, hp, hrq] at hz; cases hz
          have := norm_ne (by simp) hn; subst this
          right; simp only [oprog]; rw [act_halt hx]
          simp only [request, rqSpawn, Int.toNat_natCast]
          have := TR.code hI (.spawn hP hp hrq) (hist_run h0 hpm h hm hH (.inr (.inr ⟨_, hp⟩)))
          simp only [List.length_append, List.length_singleton] at this
          exact .spawn (.code (pre := []) hst .init (starts_hist hst)) this
        | exit =>
          simp only [mobs, hp] at hz; cases hz
          have := norm_ne (by simp) hn; subst this
          right; simp only [oprog, codeAct, nextAct, hx]; exact .exit

/-! ## The loop bound and the call depth are immaterial -/

theorem mobs_mono : ∀ {n : Nat} {s : St} {O : List Core.Rec} {b : Nat} {y : List V × Fin},
    mobs n s O b = some y → mobs (n + 1) s O b = some y
  | 0, _, _, _, _, h => by cases h
  | n + 1, s, O, b, y, h => by
    rw [mobs] at h ⊢
    cases hp : prog s with
    | none => simpa [hp] using h
    | some a =>
      cases a with
      | next s' => simp only [hp] at h ⊢; exact mobs_mono h
      | exit => simpa [hp] using h
      | put m s' =>
        cases b with
        | zero => simpa [hp] using h
        | succ b =>
          simp only [hp, Option.map_eq_some_iff] at h ⊢
          obtain ⟨z, hz, rfl⟩ := h; exact ⟨z, mobs_mono hz, rfl⟩
      | get q k =>
        cases b with
        | zero => simpa [hp] using h
        | succ b =>
          cases O with
          | nil => simpa [hp] using h
          | cons r O =>
            cases hk : k (.Rec r) with
            | none => simp [hp, hk] at h
            | some s' =>
              simp only [hp, hk, Option.map_eq_some_iff] at h ⊢
              obtain ⟨z, hz, rfl⟩ := h; exact ⟨z, mobs_mono hz, rfl⟩
      | spawn t s' =>
        cases ht : spawnReq t with
        | none => simp [hp, ht] at h
        | some rq =>
          cases b with
          | zero => simpa [hp, ht] using h
          | succ b =>
            simp only [hp, ht, Option.map_eq_some_iff] at h ⊢
            obtain ⟨z, hz, rfl⟩ := h; exact ⟨z, mobs_mono hz, rfl⟩

theorem mobs_le {n m : Nat} (hnm : n ≤ m) {s : St} {O : List Core.Rec} {b : Nat} {y : List V × Fin}
    (h : mobs n s O b = some y) : mobs m s O b = some y := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact mobs_mono ih

theorem mobs_det {n m : Nat} {s : St} {O : List Core.Rec} {b : Nat} {y z : List V × Fin}
    (h : mobs n s O b = some y) (h' : mobs m s O b = some z) : y = z :=
  Option.some.inj ((mobs_le (Nat.le_max_left n m) h).symm.trans (mobs_le (Nat.le_max_right n m) h'))

theorem codeAct_norm {d d' F F' sp k : Nat} {args : List V} {O : List Core.Rec} {x x' : List V × Fin}
    (h : oobs d sp args O k F = some x) (h' : oobs d' sp args O k F' = some x') (hn : norm x = norm x') :
    codeAct d F sp args O k = codeAct d' F' sp args O k := by
  obtain ⟨l, f⟩ := x
  by_cases hf : f = .abort
  · subst hf
    have := norm_abort hn.symm
    obtain ⟨l', f'⟩ := x'; cases this; simp only [codeAct, nextAct, h, h']
  · have := norm_ne hf hn.symm; subst this; simp only [codeAct, nextAct, h, h']

/-- A related thread acts the same at every call depth from 2 and every loop bound above
the requests it has made. -/
theorem act_fuel {d d' : Nat} {φ φ' : Nat → Nat} (hφ : ∀ k, k < φ k) (hφ' : ∀ k, k < φ' k) {o : OSt} {s : St}
    (h : TR o s) : oprog d φ o = oprog d' φ' o := by
  cases h with
  | code hI hP hH =>
    obtain ⟨x, n, z, hx, hz, hn⟩ := next_obs hI hP hH d _ (hφ _)
    obtain ⟨x', n', z', hx', hz', hn'⟩ := next_obs hI hP hH d' _ (hφ' _)
    cases mobs_det hz hz'
    exact codeAct_norm hx hx' (hn.trans hn'.symm)

/-! ## The optimized live system

For every `nw`, `nj` that `shell_new` accepts and `pm` in `i64` (as for `sys_*`), every
call depth from 2, and every loop bound `φ` above the number of requests made. -/

/-- `shell_new` accepts exactly the sizes `sup_new` asserts. -/
theorem accepts_iff {nw nj : Int} :
    (∃ sh, Core.shell_new nw nj = some sh) ↔ (1 ≤ nw ∧ nw ≤ 16) ∧ 1 ≤ nj ∧ nj ≤ 64 := by
  constructor
  · rintro ⟨sh, h⟩; exact sup_new_bounds (shell_new_spec h).1
  · rintro ⟨hW, hJ⟩
    obtain ⟨W, rfl⟩ : ∃ W : Nat, nw = W := ⟨nw.toNat, by omega⟩
    obtain ⟨J, rfl⟩ : ∃ J : Nat, nj = J := ⟨nj.toNat, by omega⟩
    exact ⟨_, shell_new_eq (by omega) (by omega)⟩

section
variable {d : Nat} {φ : Nat → Nat} {nw nj pm : Int}

theorem pr0 : PR (SReach nw nj pm) TR (osys0 nw nj pm) (sys0 nw nj pm) :=
  ⟨.init, rfl, rfl, [(_, _)], rfl, rfl, by
    intro x hx; simp at hx; subst hx
    exact .code (pre := []) (.entry nw nj pm) .init rfl⟩

/-- **The lifting.** Every configuration the optimized system reaches, under any
interleaving, stands for one the machine system reaches: the same queues, no abort in one
without the other, and thread for thread the same history. -/
theorem opt_sim (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : OSys} (h : OReach d φ nw nj pm p) :
    ∃ q, SReach nw nj pm q ∧ PR (SReach nw nj pm) TR p q := by
  obtain ⟨q, -, hP⟩ := lift_reach (local_sup d φ hφ h0 hpm) pr0 h
  exact ⟨q, hP.inv, hP⟩

/-- **Conversely**, every configuration the machine system reaches stands for one the
optimized system reaches: optimization loses no behaviour. -/
theorem opt_sim_conv (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {q : Sys} (h : SReach nw nj pm q) :
    ∃ p, OReach d φ nw nj pm p ∧ PR (SReach nw nj pm) TR p q := by
  have h' : Reach prog Msg.q (sys0 nw nj pm) q := by
    induction h with
    | init => exact .init
    | step _ hs ih => exact .step ih hs
  exact lift_reach_conv (local_sup d φ hφ h0 hpm) pr0 h'

/-- The loop bound and the call depth change no run. -/
theorem opt_fuel {d' : Nat} {φ' : Nat → Nat} (hφ : ∀ k, k < φ k) (hφ' : ∀ k, k < φ' k)
    (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807) {p : OSys}
    (h : OReach d φ nw nj pm p) : OReach d' φ' nw nj pm p := by
  induction h with
  | init => exact .init
  | step hr hs ih =>
    obtain ⟨q, -, hP⟩ := opt_sim hφ h0 hpm hr
    obtain ⟨l₁, o, l₂, hok, ht, hd⟩ := run_iff.mp hs
    obtain ⟨_, s, _, hA⟩ := hP.at₁ ht
    exact .step ih (run_iff.mpr ⟨l₁, o, l₂, hok, ht, by rw [← act_fuel (d := d) hφ hφ' hA.rel]; exact hd⟩)

/-- **Safety of the optimized system.** No interleaving of the optimized threads aborts. -/
theorem opt_safe (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : OSys} (h : OReach d φ nw nj pm p) : p.aborted = false := by
  obtain ⟨q, hq, hP⟩ := opt_sim hφ h0 hpm h
  exact hP.abo.trans (sys_safe h0 hpm hq)

/-- **No fault.** Every running thread has a next action. So no elided bounds check is ever
out of range (`.ub`), no term is stuck, and no loop spends its bound without a request. -/
theorem opt_no_fault (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : OSys} (h : OReach d φ nw nj pm p) {o : OSt} (hm : o ∈ p.threads) :
    ∃ a, oprog d φ o = some a := by
  cases ha : oprog d φ o with
  | some a => exact ⟨a, rfl⟩
  | none =>
    obtain ⟨l₁, l₂, hs⟩ := List.append_of_mem hm
    have := opt_safe hφ h0 hpm (.step h (.abort (opt_safe hφ h0 hpm h) hs ha))
    cases this

/-- **The output is a model behaviour** (`sys_refines`): empty, or INIT, a run the model
accepts, and at most one more record. -/
theorem opt_refines (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : OSys} (h : OReach d φ nw nj pm p) :
    p.queues 1 = [] ∨ ∃ log t evs, Replays (init nw.toNat nj.toNat) log t ∧
      LogIs (init nw.toNat nj.toNat) (p.queues 1) (INITr :: log ++ evs) ∧ evs.length ≤ 1 := by
  obtain ⟨q, hq, hP⟩ := opt_sim hφ h0 hpm h
  rw [hP.que]; exact sys_refines h0 hpm hq

/-- **The end** (`sys_settled`): when every thread has returned, the output is INIT, a model
run, END; every job is done, every worker idle, no message left. -/
theorem opt_settled (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : OSys} (h : OReach d φ nw nj pm p) (hend : p.threads = []) :
    ∃ c, Live.Reach nw nj c ∧ LogIs (init nw.toNat nj.toNat) (p.queues 1) (INITr :: c.log ++ [ENDr]) ∧ p.queues 0 = [] ∧
      allDone (abs c.sh.s) ∧ ∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle := by
  obtain ⟨q, hq, hP⟩ := opt_sim hφ h0 hpm h
  rw [hP.que]; exact sys_settled h0 hpm hq (hP.nil hend)

/-- **Termination** (`sys_terminates`): every run of the optimized system is finite. -/
theorem opt_terminates (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) : Acc (fun p' p => OStep d φ p p') (osys0 nw nj pm) :=
  lift_acc (local_sup d φ hφ h0 hpm) (sys_terminates h0 hpm) pr0

/-- **No infinite run.** -/
theorem opt_no_infinite_run (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) (f : Nat → OSys) (hf0 : f 0 = osys0 nw nj pm)
    (hf : ∀ i, OStep d φ (f i) (f (i + 1))) : False :=
  acc_no_chain (opt_terminates hφ h0 hpm) f hf0 hf

/-- **No deadlock** (`sys_progress`): until every thread has returned, some thread can step,
so no receive blocks for ever. -/
theorem opt_progress (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : OSys} (h : OReach d φ nw nj pm p) (hne : p.threads ≠ []) :
    ∃ p', OStep d φ p p' := by
  obtain ⟨q, hq, hP⟩ := opt_sim hφ h0 hpm h
  refine lift_step (local_sup d φ hφ h0 hpm) ?_ (fun q' hq' hne' => sys_progress h0 hpm hq' hne') hP hne
  clear hP h hne
  induction hq with
  | init => exact sys_terminates h0 hpm
  | step _ hs ih => exact ih.inv hs

end

end OptSystem
