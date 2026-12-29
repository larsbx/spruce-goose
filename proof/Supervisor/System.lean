import Supervisor.Crash
import Supervisor.Threads

/-!
# The live system, from its code

`Threads.lean` is `src/shell.goose` translated: `start` (main's share), the
supervisor and the monitor, each a machine of program points, with the worker
inlined as an effect-free computation. `GooseRt.Run` is the runtime: threads
interleave whole actions, queues are FIFO per type.

This file proves that every run of that system is matched, step for step or by
a stutter, by a run of `Live.Step`. So the hand-written step relation of
`Shell.lean` is no longer trusted: it is an abstraction of the translated code,
and its theorems carry over.
-/

namespace Supervisor.Sys

open GooseRt Threads Supervisor.CoreRefines Supervisor.Live

set_option linter.unusedSimpArgs false
attribute [local simp] liftM monadLift MonadLift.monadLift

abbrev Sys := Proc St Msg

/-- One atomic action of one thread of the live system. -/
def SStep (p p' : Sys) : Prop := Run prog Msg.q p p'

/-- `main` runs `start(nw, nj, pm)`; nothing else is queued or running. -/
def sys0 (nw nj pm : Int) : Sys :=
  { threads := [.start .p0 { (default : startL) with nw, nj, pm }], queues := fun _ => [], aborted := false }

inductive SReach (nw nj pm : Int) : Sys → Prop where
  | init : SReach nw nj pm (sys0 nw nj pm)
  | step {p p' : Sys} : SReach nw nj pm p → SStep p p' → SReach nw nj pm p'

/-! ## What one step does -/

/-- The successor of `p` when the thread `s` between `l₁` and `l₂` does `a`. -/
def After (p p' : Sys) (l₁ l₂ : List St) : Option (Act St Msg) → Prop
  | none => p' = { p with aborted := true }
  | some (.next s') => p' = { p with threads := l₁ ++ s' :: l₂ }
  | some (.put m s') => p' = { p with threads := l₁ ++ s' :: l₂, queues := p.push m.q m }
  | some (.get q k) => ∃ m rest s', p.queues q = m :: rest ∧ k m = some s' ∧
      p' = { p with threads := l₁ ++ s' :: l₂, queues := p.pop q rest }
  | some (.spawn t s') => p' = { p with threads := l₁ ++ s' :: l₂ ++ [t] }
  | some .exit => p' = { p with threads := l₁ ++ l₂ }

theorem step_cases {p p' : Sys} (h : SStep p p') :
    ∃ l₁ s l₂, p.aborted = false ∧ p.threads = l₁ ++ s :: l₂ ∧ After p p' l₁ l₂ (prog s) := by
  cases h with
  | next ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
  | put ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
  | get ha hs hp hq hk => exact ⟨_, _, _, ha, hs, by rw [hp]; exact ⟨_, _, _, hq, hk, rfl⟩⟩
  | spawn ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
  | exit ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
  | abort ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩

/-! ## Views of a configuration -/

def isSup : St → Bool
  | .supervisor _ _ => true
  | _ => false

def isStart : St → Bool
  | .start _ _ => true
  | _ => false

/-- A monitor that has not reported yet: its worker and job. -/
def monOf : St → Option (Int × Int)
  | .monitor .p0 l => some (l.w, l.job)
  | _ => none

def monsOf (ts : List St) : List (Int × Int) := ts.filterMap monOf

def INITr : Core.Rec := ⟨INIT, -1, -1⟩
def ENDr : Core.Rec := ⟨END, -1, -1⟩

/-- The model's state after an event. INIT and END are no events of the model: they leave it. -/
def next (s : State) (r : Core.Rec) : State := (Wire.step s r.kind r.w r.job).1

/-- What the model's state looks like, as α shows it, after each of these events from `s`. -/
def snaps : State → List Core.Rec → List (List Int)
  | _, [] => []
  | s, r :: rs => Wire.alpha (next s r) :: snaps (next s r) rs

theorem snaps_snoc (r : Core.Rec) : ∀ (evs : List Core.Rec) (s : State),
    snaps s (evs ++ [r]) = snaps s evs ++ [Wire.alpha (next (evs.foldl next s) r)]
  | [], s => rfl
  | e :: evs, s => by simp [snaps, snaps_snoc r evs]

/-- The Logged queue holds, in order, an accepted message for each of these events, with the
model's state after it, from `s₀`. -/
def LogIs (s₀ : State) (q : List Msg) (evs : List Core.Rec) : Prop :=
  ∃ L : List Logged, q = L.map .Logged ∧ L.map (·.ev) = evs ∧ (∀ m ∈ L, m.ok = true) ∧ L.map (·.v) = snaps s₀ evs

/-- The supervisor thread, if it is still running. -/
def supv (ts : List St) : Option (supervisorPc × supervisorL) :=
  match ts.filter isSup with
  | [.supervisor pc l] => some (pc, l)
  | _ => none

/-- Events the supervisor has taken from the queue but the abstraction has not yet
received: the abstraction takes an event when the supervisor commits its effects. -/
def front : Option (supervisorPc × supervisorL) → List Core.Rec
  | some (.p4, l) => [l.r]
  | some (.p5, l) => [l.r]
  | _ => []

/-- A monitor the abstraction has spawned and the supervisor is about to. -/
def pend : Option (supervisorPc × supervisorL) → List (Int × Int)
  | some (.p7, l) => [(l.w, l.j)]
  | _ => []

/-- Logged messages the abstraction does not have: an event being received, END. -/
def tail : Option (supervisorPc × supervisorL) → List Core.Rec
  | some (.p5, l) => [l.r]
  | some (.p2, _) => [ENDr]
  | none => [ENDr]
  | _ => []

/-- What the supervisor's point and locals say about the abstract configuration. -/
def Local (pm : Int) (c : Cfg) : Option (supervisorPc × supervisorL) → Prop
  | none => c.pc = .done
  | some (pc, l) => l.live = true ∧ l.pm = pm ∧
    match pc with
    | .p3 => c.pc = .wait ∧ c.sh = l.sh
    | .p4 => c.pc = .wait ∧ c.sh = l.sh ∧ Core.finished.run l.sh = some (false, l.sh)
    | .p5 => c.pc = .wait ∧ Core.finished.run c.sh = some (false, c.sh) ∧ l.r.kind ≠ Core.STOP ∧
        l.r.kind < Wire.PROBE ∧ (Core.receive l.r).run c.sh = some ((true, l.restart), l.sh) ∧ l.ok = true
    | .p6 => c.pc = .disp ∧ c.sh = l.sh
    | .p7 => c.pc = .disp ∧ c.sh = l.sh ∧ 0 ≤ l.w ∧ l.sh.attempts[l.j.toNat]? = some l.a
    | .p1 => c.pc = .done ∧ c.sh = l.sh
    | .p2 => c.pc = .done
    | .p0 => False

/-- The system `p` stands for the abstract configuration `c`. -/
structure Corr (s₀ : State) (pm : Int) (p : Sys) (c : Cfg) : Prop where
  ok : p.aborted = false
  other : ∀ i, 2 ≤ i → p.queues i = []
  starts : ∀ t ∈ p.threads, isStart t = true → ∃ ls, t = .start .p2 ls
  mpm : ∀ pc l, St.monitor pc l ∈ p.threads → l.pm = pm
  one : (p.threads.filter isSup).length ≤ 1
  queue : c.inbox.map .Rec = (front (supv p.threads)).map .Rec ++ p.queues 0
  mons : monsOf p.threads ++ pend (supv p.threads) = c.mons
  log : LogIs s₀ (p.queues 1) (INITr :: c.log ++ tail (supv p.threads))
  loc : Local pm c (supv p.threads)
  /-- a running monitor's attempt is its job's count -/
  matt : ∀ l, St.monitor .p0 l ∈ p.threads → c.sh.attempts[l.job.toNat]? = some l.attempt

/-- How many silent steps a thread can still take before the abstraction moves: each
step that leaves the abstract configuration as it is lowers this. -/
def ωs : St → Nat
  | .supervisor .p3 _ => 2
  | .supervisor .p4 _ => 1
  | .supervisor .p7 _ => 1
  | .supervisor .p1 _ => 2
  | .supervisor .p2 _ => 1
  | .supervisor _ _ => 0
  | .monitor .p0 _ => 0
  | .monitor .p1 _ => 1
  | .start _ _ => 1

def ω (p : Sys) : Nat := (p.threads.map ωs).sum

/-! ## Lists of threads -/

theorem filter_mid (f : St → Bool) (l₁ l₂ : List St) (s : St) :
    (l₁ ++ s :: l₂).filter f = l₁.filter f ++ (if f s then [s] else []) ++ l₂.filter f := by
  simp [List.filter_append, List.filter_cons]; split <;> simp

theorem monsOf_mid (l₁ l₂ : List St) (s : St) :
    monsOf (l₁ ++ s :: l₂) = monsOf l₁ ++ (monOf s).toList ++ monsOf l₂ := by
  simp only [monsOf, List.filterMap_append, List.filterMap_cons]
  cases monOf s <;> simp

/-- A step of a thread other than the supervisor leaves it where it is. -/
theorem supv_other {l₁ l₂ : List St} {s s' : St} (hs : isSup s = false) (hs' : isSup s' = false) :
    supv (l₁ ++ s' :: l₂) = supv (l₁ ++ s :: l₂) := by
  simp only [supv, filter_mid, hs, hs']; rfl

theorem supv_spawn {l₁ l₂ : List St} {s s' t : St} (hs : isSup s = false) (hs' : isSup s' = false)
    (ht : isSup t = false) : supv (l₁ ++ s' :: l₂ ++ [t]) = supv (l₁ ++ s :: l₂) := by
  simp only [supv, List.append_assoc, List.cons_append, List.filter_append, List.filter_cons, hs, hs', ht]
  simp

theorem supv_exit {l₁ l₂ : List St} {s : St} (hs : isSup s = false) :
    supv (l₁ ++ l₂) = supv (l₁ ++ s :: l₂) := by
  simp [supv, List.filter_append, List.filter_cons, hs]

/-- The supervisor is the only one. -/
theorem sup_alone {l₁ l₂ : List St} {pc : supervisorPc} {l : supervisorL}
    (h : ((l₁ ++ St.supervisor pc l :: l₂).filter isSup).length ≤ 1) :
    l₁.filter isSup = [] ∧ l₂.filter isSup = [] := by
  rw [filter_mid] at h; simp [isSup] at h
  constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)

theorem supv_at {l₁ l₂ : List St}
    (h1 : l₁.filter isSup = []) (h2 : l₂.filter isSup = []) (pc' : supervisorPc) (l' : supervisorL) :
    supv (l₁ ++ St.supervisor pc' l' :: l₂) = some (pc', l') := by
  simp [supv, List.filter_append, List.filter_cons, h1, h2, isSup]

theorem supv_gone {l₁ l₂ : List St} (h1 : l₁.filter isSup = []) (h2 : l₂.filter isSup = []) :
    supv (l₁ ++ l₂) = none := by
  simp [supv, List.filter_append, h1, h2]


/-! ## Steps of the other threads -/

/-- What the monitor reports: its worker's outcome. -/
def report (l : monitorL) : Core.Rec :=
  if contained (worker l.job l.attempt l.pm) then ⟨Core.COMPLETE, l.w, l.job⟩ else ⟨Core.CRASH, l.w, -1⟩

theorem monitor_p0 (l : monitorL) :
    prog (.monitor .p0 l) = some (.put (.Rec (report l))
      (.monitor .p1 { l with ok := contained (worker l.job l.attempt l.pm) })) := by
  simp only [prog, monitor_at, report]
  cases contained (worker l.job l.attempt l.pm) <;> rfl

theorem push_ne {p : Sys} {q i : Nat} {m : Msg} (h : i ≠ q) : p.push q m i = p.queues i := by
  simp [Proc.push, h]

theorem push_eq {p : Sys} {q : Nat} {m : Msg} : p.push q m q = p.queues q ++ [m] := by
  simp [Proc.push]

/-- A worker aborts only on its job's first attempt: given the `i64` the command line
parses `pm` into, `pm - 1` does not overflow. -/
theorem worker_crash {job attempt pm : Int} (hpm : pm ≤ 9223372036854775807)
    (h : contained (worker job attempt pm) = false) : attempt = 0 := by
  by_cases ha : attempt = 0
  · exact ha
  · exfalso; revert h
    simp only [contained, worker, poisoned, emod]
    by_cases hp : pm > 0
    · simp [hp, ha, show pm ≠ 0 by omega, ckI_64 (show -9223372036854775808 ≤ pm - 1 ∧ pm - 1 < 9223372036854775808 by omega)]
    · simp [hp, ha]

theorem reachable_J {W J : Nat} {s : State} (h : Reachable W J s) : s.J = J := by
  induction h with
  | init => rfl
  | step e _ ha ih => rw [(apply_frame ha).2.1, ih]

theorem reach_J {nw nj : Int} {c : Cfg} (h : Live.Reach nw nj c) : (abs c.sh.s).J = nj.toNat :=
  reachable_J (greach (reach_good h).reach).2.2

theorem reach_nj {nw nj : Int} {c : Cfg} (h : Live.Reach nw nj c) : 1 ≤ nj ∧ nj ≤ 64 :=
  greach_nj (reach_good h).reach

/-- A monitor reports: the abstraction's `complete` or `crash`. -/
theorem corr_monitor {nw nj pm : Int} {p p' : Sys} {c : Cfg} (hR : Live.Reach nw nj c) (hC : Corr (init nw.toNat nj.toNat) pm p c)
    (hb : c.crashes + Ψ c ≤ nj.toNat) (hpm : pm ≤ 9223372036854775807) {l₁ l₂ : List St} {l : monitorL} (hs : p.threads = l₁ ++ St.monitor .p0 l :: l₂)
    (hA : After p p' l₁ l₂ (prog (.monitor .p0 l))) :
    ∃ c', Live.Reach nw nj c' ∧ Corr (init nw.toNat nj.toNat) pm p' c' ∧ ((Live.Step c c' ∧ (c'.crashes = c.crashes ∨ (c'.crashes = c.crashes + 1 ∧ Ψ c' + 1 ≤ Ψ c))) ∨
      (c' = c ∧ ω p' < ω p)) := by
  rw [monitor_p0] at hA; simp only [After] at hA; subst hA
  have hsup : supv (l₁ ++ St.monitor .p1 { l with ok := contained (worker l.job l.attempt l.pm) } :: l₂) =
      supv p.threads := by rw [hs]; exact supv_other rfl rfl
  have hmons : monsOf p.threads = monsOf l₁ ++ (l.w, l.job) :: monsOf l₂ := by
    rw [hs, monsOf_mid]; simp [monOf]
  have hmons' : monsOf (l₁ ++ St.monitor .p1 { l with ok := contained (worker l.job l.attempt l.pm) } :: l₂) =
      monsOf l₁ ++ monsOf l₂ := by rw [monsOf_mid]; simp [monOf]
  have hc := hC.mons; rw [hmons] at hc
  have hq : ∀ i, i ≠ 0 → p.push (Msg.Rec (report l)).q (.Rec (report l)) i = p.queues i := fun i hi =>
    push_ne (by simpa [Msg.q] using hi)
  have hthreads : ∀ t ∈ l₁ ++ St.monitor .p1 { l with ok := contained (worker l.job l.attempt l.pm) } :: l₂,
      t ∈ p.threads ∨ t = St.monitor .p1 { l with ok := contained (worker l.job l.attempt l.pm) } := by
    intro t ht; rw [hs]; simp at ht ⊢
    rcases ht with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr h))
  -- the abstraction's step
  have hG := reach_good hR
  obtain ⟨c', hr, hcr, hm, hi, hp, hsh, hl⟩ : ∃ c' : Cfg, Live.Step c c' ∧
      (c'.crashes = c.crashes ∨ (c'.crashes = c.crashes + 1 ∧ Ψ c' + 1 ≤ Ψ c)) ∧
      c'.mons = monsOf l₁ ++ (monsOf l₂ ++ pend (supv p.threads)) ∧ c'.inbox = c.inbox ++ [report l] ∧
      c'.pc = c.pc ∧ c'.sh = c.sh ∧ c'.log = c.log := by
    have hsplit : c.mons = monsOf l₁ ++ (l.w, l.job) :: (monsOf l₂ ++ pend (supv p.threads)) := by
      rw [← hC.mons, hmons]; simp
    unfold report
    cases hk : contained (worker l.job l.attempt l.pm)
    · have h0 : c.sh.attempts.getD l.job.toNat 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, hC.matt l (by rw [hs]; simp),
          worker_crash (by rw [hC.mpm .p0 l (by rw [hs]; simp)]; exact hpm) hk]; rfl
      have hψ := psi_crash hG hsplit h0
      have := reach_nj hR
      exact ⟨_, .crash hsplit (by omega), Or.inr ⟨rfl, hψ⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, .complete hsplit, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨c', .step hR hr, ⟨hC.ok, fun i hi2 => by dsimp only; rw [hq i (by omega)]; exact hC.other i hi2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inl ⟨hr, hcr⟩⟩
  · intro t ht hst
    rcases hthreads t ht with h | h
    · exact hC.starts t h hst
    · subst h; simp [isStart] at hst
  · intro pc' l' ht
    rcases hthreads _ ht with h | h
    · exact hC.mpm pc' l' h
    · cases h; exact hC.mpm .p0 l (by rw [hs]; simp)
  · have := hC.one; rw [hs] at this; simp only [filter_mid] at this ⊢; simpa [isSup] using this
  · simp only [hsup, hi, List.map_append, hC.queue, List.append_assoc]; simp [Msg.q, Proc.push]
  · simp only [hsup, hmons', hm, List.append_assoc]
  · simp only [hsup]; rw [hq 1 (by omega), hl]; exact hC.log
  · simp only [hsup]
    have := hC.loc
    cases h : supv p.threads with
    | none => simp [h, Local] at this ⊢; rw [hp]; exact this
    | some x =>
      obtain ⟨pc', l'⟩ := x
      simp [h, Local] at this ⊢
      refine ⟨this.1, this.2.1, ?_⟩
      rw [hp, hsh]; exact this.2.2
  · intro l' ht; rw [hsh]
    rcases hthreads _ ht with h | h
    · exact hC.matt l' h
    · cases h


/-- A thread that only returns. -/
theorem corr_exit {s₀ : State} {pm : Int} {p p' : Sys} {c : Cfg} (hC : Corr s₀ pm p c) {l₁ l₂ : List St} {s : St}
    (hs : p.threads = l₁ ++ s :: l₂) (hsup : isSup s = false) (hmon : monOf s = none)
    (hA : p' = { p with threads := l₁ ++ l₂ }) : Corr s₀ pm p' c := by
  subst hA
  have hsv : supv (l₁ ++ l₂) = supv p.threads := by rw [hs]; exact supv_exit hsup
  have hmo : monsOf (l₁ ++ l₂) = monsOf p.threads := by rw [hs, monsOf_mid, hmon]; simp [monsOf]
  have hmem : ∀ t ∈ l₁ ++ l₂, t ∈ p.threads := by
    intro t ht; rw [hs]; simp at ht ⊢
    rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  refine ⟨hC.ok, hC.other, fun t ht => hC.starts t (hmem t ht), fun pc l ht => hC.mpm pc l (hmem _ ht), ?_,
    ?_, ?_, ?_, ?_, fun l ht => hC.matt l (hmem _ ht)⟩
  · have := hC.one; rw [hs, filter_mid] at this; simp only [List.filter_append] at this ⊢
    split at this <;> simp at this ⊢ <;> omega
  · simp only [hsv]; exact hC.queue
  · simp only [hsv, hmo]; exact hC.mons
  · simp only [hsv]; exact hC.log
  · simp only [hsv]; exact hC.loc

/-- The supervisor moves: it may leave, and may start a monitor. -/
theorem corr_move {s₀ : State} {pm : Int} {p p' : Sys} {c c' : Cfg} (hC : Corr s₀ pm p c) {l₁ l₂ : List St}
    {pc : supervisorPc} {l : supervisorL} (hs : p.threads = l₁ ++ .supervisor pc l :: l₂)
    {new extra : List St} (hth : p'.threads = l₁ ++ new ++ l₂ ++ extra)
    (hnew : new = [] ∨ ∃ pc' l', new = [.supervisor pc' l'])
    (hext : extra = [] ∨ ∃ lm : monitorL, extra = [.monitor .p0 lm] ∧ lm.pm = pm ∧
      c'.sh.attempts[lm.job.toNat]? = some lm.attempt)
    (hmt : ∀ l, St.monitor .p0 l ∈ p.threads → c'.sh.attempts[l.job.toNat]? = some l.attempt)
    (hok : p'.aborted = false) (hoth : ∀ i, 2 ≤ i → p'.queues i = p.queues i)
    (hq : c'.inbox.map .Rec = (front (supv p'.threads)).map .Rec ++ p'.queues 0)
    (hm : monsOf p.threads ++ monsOf extra ++ pend (supv p'.threads) = c'.mons)
    (hlog : LogIs s₀ (p'.queues 1) (INITr :: c'.log ++ tail (supv p'.threads)))
    (hloc : Local pm c' (supv p'.threads)) : Corr s₀ pm p' c' := by
  obtain ⟨h1, h2⟩ := sup_alone (hs ▸ hC.one)
  have hmem : ∀ t ∈ p'.threads, t ∈ p.threads ∨ t ∈ new ∨ t ∈ extra := by
    intro t ht; rw [hth] at ht; rw [hs]; simp at ht ⊢
    rcases ht with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr h)
  have hmo : monsOf p'.threads = monsOf p.threads ++ monsOf extra := by
    rw [hth, hs]; simp only [monsOf, List.filterMap_append, List.filterMap_cons]
    rcases hnew with h | ⟨pc', l', h⟩ <;> subst h <;> simp [monOf]
  refine ⟨hok, fun i hi => by rw [hoth i hi]; exact hC.other i hi, ?_, ?_, ?_, hq, by rw [hmo]; exact hm, hlog, hloc, ?_⟩
  · intro t ht hst
    rcases hmem t ht with h | h | h
    · exact hC.starts t h hst
    · rcases hnew with e | ⟨_, _, e⟩ <;> subst e <;> simp at h; subst h; simp [isStart] at hst
    · rcases hext with e | ⟨_, e, _, _⟩ <;> subst e <;> simp at h; subst h; simp [isStart] at hst
  · intro pc' l' ht
    rcases hmem _ ht with h | h | h
    · exact hC.mpm pc' l' h
    · rcases hnew with e | ⟨_, _, e⟩ <;> subst e <;> simp at h
    · rcases hext with e | ⟨_, e, hp, _⟩ <;> subst e <;> simp at h; obtain ⟨-, rfl⟩ := h; exact hp
  · rw [hth]; simp only [List.filter_append, h1, h2, List.nil_append, List.append_nil, List.length_append]
    rcases hnew with e | ⟨_, _, e⟩ <;> subst e <;> rcases hext with e | ⟨_, e, _, _⟩ <;> subst e <;> simp [List.filter, isSup]
  · intro l ht
    rcases hmem _ ht with h | h | h
    · exact hmt l h
    · rcases hnew with e | ⟨_, _, e⟩ <;> subst e <;> simp at h
    · rcases hext with e | ⟨_, e, _, ha⟩ <;> subst e <;> simp at h; subst h; exact ha


/-! ## The supervisor's steps -/

/-- A step to `halted` or `aborted` from a reachable configuration is impossible. -/
theorem no_bad {nw nj : Int} {c c' : Cfg} (hR : Live.Reach nw nj c) (hs : Live.Step c c')
    (hb : c'.pc = .halted ∨ c'.pc = .aborted) : False := by
  have := shell_safe (Live.Reach.step hR hs); rcases hb with h | h <;> simp [h] at this

theorem LogIs.snoc {s₀ : State} {q : List Msg} {evs : List Core.Rec} (h : LogIs s₀ q evs) (m : Logged)
    (hm : m.ok = true) (hv : m.v = Wire.alpha (next (evs.foldl next s₀) m.ev)) :
    LogIs s₀ (q ++ [.Logged m]) (evs ++ [m.ev]) := by
  obtain ⟨L, hq, he, hok, hs⟩ := h
  refine ⟨L ++ [m], by simp [hq], by simp [he], ?_, by rw [snaps_snoc, ← hs, ← hv]; simp⟩
  intro x hx; simp at hx; rcases hx with hx | hx
  · exact hok x hx
  · subst hx; exact hm

theorem replays_foldl {s t : State} {l : List Core.Rec} (h : Replays s l t) : l.foldl next s = t := by
  induction h with
  | nil => rfl
  | snoc _ hs ih => rw [List.foldl_append, ih]; simp [next, hs]

theorem next_init (s : State) : next s INITr = s := by simp [next, Wire.step, Wire.PROBE, Wire.toEv, INITr, INIT]
theorem next_end (s : State) : next s ENDr = s := by simp [next, Wire.step, Wire.PROBE, Wire.toEv, ENDr, END]

/-- INIT and the log take the model to the abstraction of the shell's state. -/
theorem log_state {nw nj : Int} {c : Cfg} (hR : Live.Reach nw nj c) :
    (INITr :: c.log).foldl next (init nw.toNat nj.toNat) = abs c.sh.s := by
  rw [List.foldl_cons, next_init]; exact replays_foldl (shell_refines hR)

/-! What each point of the supervisor does, read off the generated code. -/

/-- The Logged message `emit(r, ok, s)` sends. -/
def logm (r : Core.Rec) (ok : Bool) (g : Core.Sup) : Logged :=
  ⟨r, ok, [g.crashes, g.restarts] ++ g.slot.map CoreRefines.slotC ++ g.job.map CoreRefines.jobC⟩

/-- Its snapshot is α of the model's state. -/
theorem logm_v {nw nj : Int} {c : Cfg} (hR : Live.Reach nw nj c) (r : Core.Rec) (ok : Bool) :
    (logm r ok c.sh.s).v = Wire.alpha (abs c.sh.s) := by
  have hW := (greach (reach_good hR).reach).1
  have h := alpha_spec c.sh.s hW []
  rw [alpha_run _ ⟨hW.2.2.2.2.1, hW.2.2.2.2.2⟩] at h
  exact (Prod.mk.inj (Option.some.inj h)).2

/-- The snapshot sent with the event that took the shell to `c`. -/
theorem snap_ev {nw nj : Int} {c : Cfg} (hR : Live.Reach nw nj c) {l : List Core.Rec} {r : Core.Rec} (ok : Bool)
    (hl : c.log = l ++ [r]) :
    (logm r ok c.sh.s).v = Wire.alpha (next ((INITr :: l).foldl next (init nw.toNat nj.toNat)) r) := by
  rw [logm_v hR, ← log_state hR, hl]; simp

theorem sup_p3 (l : supervisorL) (hl : l.live = true) :
    prog (.supervisor .p3 l) = (Core.finished.run l.sh).bind (fun x =>
      if x.1 then some (.next (.supervisor .p1 { l with sh := x.2 }))
      else some (.get 0 (fun m => match m with
        | .Rec v => some (.supervisor .p4 { l with sh := x.2, r := v })
        | _ => none))) := by
  simp only [prog, supervisor_at, hl]
  cases Core.finished.run l.sh with
  | none => rfl
  | some x => obtain ⟨b, sh⟩ := x; cases b <;> rfl

/-- The supervisor's arrays are within their capacities, so `alpha` fits `out`. -/
def Lb (g : Core.Sup) : Prop := g.slot.length ≤ 16 ∧ g.job.length ≤ 64

theorem wf_lb {g : Core.Sup} (h : WF g) : Lb g := ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem recv_lb {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {r : Core.Rec} {rest : List Core.Rec}
    (hin : c.inbox = r :: rest) (hk : r.kind < Wire.PROBE) :
    ∀ x, (Core.receive r).run c.sh = some x → Lb x.2.s := by
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  obtain ⟨b, g', att, -, -, hW', -, -, hrecv⟩ := receive_spec c.sh hW hI hG.att hG.sb r hk (hG.room hin)
  intro x hx; rw [hrecv] at hx; cases Option.some.inj hx; exact wf_lb hW'

theorem disp_lb {nw nj : Int} {c : Cfg} (hG : Good nw nj c) :
    ∀ x, Core.dispatch.run c.sh = some x → Lb x.2.s := by
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  intro x hx
  rcases dispatch_spec c.sh hW hI hG.att with hl | hr
  · rw [hl.1] at hx; cases Option.some.inj hx; exact wf_lb hW
  · obtain ⟨_, _, g', _, _, _, _, hW', _, _, _, hd⟩ := hr
    rw [hd] at hx; cases Option.some.inj hx; exact wf_lb hW'

theorem sup_p4 (l : supervisorL) (h6 : l.r.kind < Core.STOP)
    (hL : ∀ x, (Core.receive l.r).run l.sh = some x → Lb x.2.s) :
    prog (.supervisor .p4 l) = ((Core.receive l.r).run l.sh).bind (fun x =>
      some (.put (.Logged (logm l.r x.1.1 x.2.s)) (.supervisor .p5
        { l with sh := x.2, ok := x.1.1, restart := x.1.2, emit_r := l.r, emit_ok := x.1.1, emit_s := x.2.s,
                 emit_m := logm l.r x.1.1 x.2.s }))) := by
  have h1 : decide (l.r.kind = Core.STOP) = false := by
    rw [decide_eq_false_iff_not]; simp only [Core.STOP] at h6 ⊢; omega
  have h2 : decide (l.r.kind ≥ Threads.PROBE) = false := by
    rw [decide_eq_false_iff_not]; simp only [Core.STOP, Threads.PROBE] at h6 ⊢; omega
  simp only [prog, supervisor_at, h1, h2]
  cases h : (Core.receive l.r).run l.sh with
  | none => rfl
  | some x => simp [alpha_run _ (hL x h), logm]

theorem sup_p5 (l : supervisorL) (hl : l.live = true) (hok : l.ok = true) :
    prog (.supervisor .p5 l) = some (if 0 ≤ l.restart
      then .put (.Rec ⟨Core.RESTART, l.restart, -1⟩) (.supervisor .p6 l) else .next (.supervisor .p6 l)) := by
  simp only [prog, supervisor_at, hl, hok]; by_cases h : 0 ≤ l.restart <;> simp [h]

theorem sup_p6 (l : supervisorL) (hL : ∀ x, Core.dispatch.run l.sh = some x → Lb x.2.s) :
    prog (.supervisor .p6 l) = (Core.dispatch.run l.sh).bind (fun x =>
      if 0 ≤ x.1.1 then some (.put (.Logged (logm ⟨Core.TAKE, x.1.1, x.1.2.1⟩ true x.2.s)) (.supervisor .p7
        { l with sh := x.2, w := x.1.1, j := x.1.2.1, a := x.1.2.2, emit_r := ⟨Core.TAKE, x.1.1, x.1.2.1⟩,
                 emit_ok := true, emit_s := x.2.s, emit_m := logm ⟨Core.TAKE, x.1.1, x.1.2.1⟩ true x.2.s }))
      else some (.next (.supervisor .p3 { l with sh := x.2, w := x.1.1, j := x.1.2.1, a := x.1.2.2 }))) := by
  simp only [prog, supervisor_at]
  cases h : Core.dispatch.run l.sh with
  | none => rfl
  | some x =>
    have := alpha_run _ (hL x h)
    obtain ⟨⟨w, j, a⟩, sh⟩ := x; by_cases hw : 0 ≤ w <;> simp_all [logm]

theorem sup_p7 (l : supervisorL) :
    prog (.supervisor .p7 l) =
      some (.spawn (.monitor .p0 { (default : monitorL) with w := l.w, job := l.j, attempt := l.a, pm := l.pm })
        (.supervisor .p6 l)) := rfl

theorem sup_p1 (l : supervisorL) (hL : Lb l.sh.s) :
    prog (.supervisor .p1 l) = some (.put (.Logged (logm ENDr true l.sh.s)) (.supervisor .p2
      { l with emit_r := ENDr, emit_ok := true, emit_s := l.sh.s, emit_m := logm ENDr true l.sh.s })) := by
  simp [prog, supervisor_at, alpha_run _ hL, logm, ENDr]

theorem sup_p2 (l : supervisorL) : prog (.supervisor .p2 l) = some .exit := rfl

theorem supv_spawned {l₁ l₂ : List St} (h1 : l₁.filter isSup = []) (h2 : l₂.filter isSup = [])
    (pc' : supervisorPc) (l' : supervisorL) (lm : monitorL) :
    supv (l₁ ++ St.supervisor pc' l' :: (l₂ ++ [St.monitor .p0 lm])) = some (pc', l') := by
  simp [supv, List.filter_append, List.filter_cons, h1, h2, isSup]

/-- The supervisor at a point. -/
theorem corr_sup {nw nj pm : Int} {p p' : Sys} {c : Cfg} (hR : Live.Reach nw nj c) (hC : Corr (init nw.toNat nj.toNat) pm p c)
    {l₁ l₂ : List St} {pc : supervisorPc} {l : supervisorL} (hs : p.threads = l₁ ++ .supervisor pc l :: l₂)
    (hA : After p p' l₁ l₂ (prog (.supervisor pc l))) :
    ∃ c', Live.Reach nw nj c' ∧ Corr (init nw.toNat nj.toNat) pm p' c' ∧ ((Live.Step c c' ∧ (c'.crashes = c.crashes ∨ (c'.crashes = c.crashes + 1 ∧ Ψ c' + 1 ≤ Ψ c))) ∨
      (c' = c ∧ ω p' < ω p)) := by
  obtain ⟨h1, h2⟩ := sup_alone (hs ▸ hC.one)
  have hsv : supv p.threads = some (pc, l) := by rw [hs]; exact supv_at h1 h2 pc l
  have hloc := hC.loc; rw [hsv] at hloc
  have hq := hC.queue; rw [hsv] at hq
  have hm := hC.mons; rw [hsv] at hm
  have hlog := hC.log; rw [hsv] at hlog
  obtain ⟨hlive, hpm, hloc⟩ := hloc
  have hG := reach_good hR
  have ωmv : ∀ {pc' : supervisorPc} {l' : supervisorL} {qs : Nat → List Msg},
      p' = { p with threads := l₁ ++ .supervisor pc' l' :: l₂, queues := qs } →
      ωs (.supervisor pc' l') < ωs (.supervisor pc l) → ω p' < ω p := by
    intro pc' l' qs he hlt; subst he; simp only [ω, hs, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]; omega
  -- the supervisor moves to `pc'` with locals `l'`, the queues being `qs`
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  have monmem : ∀ l', St.monitor .p0 l' ∈ p.threads → (l'.w, l'.job) ∈ c.mons := by
    intro l' h; rw [← hC.mons]; exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  have mv : ∀ {c' : Cfg} {pc' : supervisorPc} {l' : supervisorL} {qs : Nat → List Msg},
      (∀ l, St.monitor .p0 l ∈ p.threads → c'.sh.attempts[l.job.toNat]? = some l.attempt) →
      p' = { p with threads := l₁ ++ .supervisor pc' l' :: l₂, queues := qs } → (∀ i, 2 ≤ i → qs i = p.queues i) →
      c'.inbox.map .Rec = (front (some (pc', l'))).map .Rec ++ qs 0 →
      monsOf p.threads ++ pend (some (pc', l')) = c'.mons →
      LogIs (init nw.toNat nj.toNat) (qs 1) (INITr :: c'.log ++ tail (some (pc', l'))) → Local pm c' (some (pc', l')) →
      Corr (init nw.toNat nj.toNat) pm p' c' := by
    intro c' pc' l' qs hmt he ho hq' hm' hl' hc'
    subst he
    exact corr_move hC hs (new := [.supervisor pc' l']) (extra := []) (by simp) (Or.inr ⟨_, _, rfl⟩) (Or.inl rfl)
      hmt hC.ok ho (by rw [supv_at h1 h2]; exact hq') (by rw [supv_at h1 h2]; simpa [monsOf] using hm')
      (by rw [supv_at h1 h2]; exact hl') (by rw [supv_at h1 h2]; exact hc')
  cases pc with
  | p0 => exact hloc.elim
  | p3 =>
    obtain ⟨hpc, hsh⟩ := hloc
    rw [sup_p3 l hlive] at hA
    cases hf : Core.finished.run l.sh with
    | none => exact (no_bad hR (.finishFault hpc (hsh ▸ hf)) (Or.inr rfl)).elim
    | some x =>
      obtain ⟨b, sh'⟩ := x
      have hsh' := finished_same hf; subst hsh'
      cases b with
      | true =>
        simp only [hf, Option.bind_some, if_true, After] at hA
        have S := Live.Step.finish hpc (hsh ▸ hf)
        exact ⟨_, .step hR S, mv (fun l' h => by dsimp only; first | exact hC.matt l' h | (rw [← hsh]; exact hC.matt l' h)) hA (fun _ _ => rfl) (by simpa [front] using hq)
          (by simpa [pend] using hm) (by simpa [tail] using hlog) ⟨hlive, hpm, rfl, hsh⟩, Or.inl ⟨S, Or.inl rfl⟩⟩
      | false =>
        simp only [hf, Option.bind_some, Bool.false_eq_true, if_false, After] at hA
        obtain ⟨m, rest, s', h0, hk, hA⟩ := hA
        cases m with
        | Logged x => simp at hk
        | Rec r =>
          simp only [Option.some.injEq] at hk; subst hk
          refine ⟨c, hR, mv hC.matt hA (fun i hi => by simp [Proc.pop]; omega) ?_ (by simpa [pend] using hm)
            (by simpa [tail, Proc.pop] using hlog) ⟨hlive, hpm, hpc, hsh, hf⟩,
            Or.inr ⟨rfl, ωmv hA (by simp [ωs])⟩⟩
          simp only [front, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Proc.pop, if_true]
          simp only [front, List.map_nil, List.nil_append] at hq; rw [hq, h0]
  | p4 =>
    obtain ⟨hpc, hsh, hf⟩ := hloc
    simp only [front, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hq
    obtain ⟨r, rest, hin, hrest, hr0⟩ : ∃ r rest, c.inbox = r :: rest ∧ rest.map .Rec = p.queues 0 ∧ r = l.r := by
      cases h : c.inbox with
      | nil => simp [h] at hq
      | cons r rest => simp [h] at hq; exact ⟨r, rest, rfl, hq.2, hq.1⟩
    subst hr0
    have h6 := head_kind hG hin
    have hp8 : l.r.kind < Wire.PROBE := by simp [Core.STOP, Wire.PROBE] at h6 ⊢; omega
    have hn6 : l.r.kind ≠ Core.STOP := by simp [Core.STOP] at h6 ⊢; omega
    rw [sup_p4 l h6 (by rw [← hsh]; exact recv_lb hG hin hp8)] at hA
    cases hr : (Core.receive l.r).run l.sh with
    | none => exact (no_bad hR (.recvFault hpc (hsh ▸ hf) hin hn6 hp8 (hsh ▸ hr)) (Or.inr rfl)).elim
    | some x =>
      obtain ⟨⟨ok, x⟩, sh'⟩ := x
      cases ok with
      | false => exact (no_bad hR (.refuse hpc (hsh ▸ hf) hin hn6 hp8 (hsh ▸ hr)) (Or.inl rfl)).elim
      | true =>
        simp only [hr, Option.bind_some, After] at hA
        refine ⟨c, hR, mv hC.matt hA (fun i hi => push_ne (by simp [Msg.q]; omega)) ?_ (by simpa [pend] using hm) ?_
          ⟨hlive, hpm, hpc, hsh ▸ hf, hn6, hp8, hsh ▸ hr, rfl⟩, Or.inr ⟨rfl, ωmv hA (by simp [ωs])⟩⟩
        · simp [front, hin, Proc.push, Msg.q, hrest]
        · have := LogIs.snoc (by simpa [tail] using hlog) (logm l.r true sh'.s) rfl
            (snap_ev (.step hR (.recv hpc (hsh ▸ hf) hin hn6 hp8 (hsh ▸ hr))) true rfl)
          simpa [tail, Proc.push, Msg.q, logm] using this
  | p5 =>
    obtain ⟨hpc, hf, hn6, hp8, hr, hok⟩ := hloc
    simp only [front, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hq
    obtain ⟨rest, hin, hrest⟩ : ∃ rest, c.inbox = l.r :: rest ∧ rest.map .Rec = p.queues 0 := by
      cases h : c.inbox with
      | nil => simp [h] at hq
      | cons r rest => simp [h] at hq; obtain ⟨rfl, hq⟩ := hq; exact ⟨rest, rfl, hq⟩
    rw [sup_p5 l hlive hok] at hA
    have hst := Live.Step.recv hpc hf hin hn6 hp8 hr
    refine ⟨_, .step hR hst, ?_, Or.inl ⟨hst, Or.inl rfl⟩⟩
    by_cases h0 : 0 ≤ l.restart
    · simp only [h0, if_true, After] at hA
      refine mv (fun l' h => by dsimp only; rw [att_recv hG hin hp8 hr _ (monmem l' h)]; exact hC.matt l' h) hA (fun i hi => push_ne (by simp [Msg.q]; omega)) ?_ (by simpa [pend] using hm) ?_ ?_
      · simp [front, restartMsg, h0, Proc.push, Msg.q, hrest]
      · simpa [tail, Proc.push, Msg.q] using hlog
      · exact ⟨hlive, hpm, rfl, rfl⟩
    · simp only [h0, if_false, After] at hA
      refine mv (fun l' h => by dsimp only; rw [att_recv hG hin hp8 hr _ (monmem l' h)]; exact hC.matt l' h) hA (fun _ _ => rfl) ?_ (by simpa [pend] using hm) ?_ ?_
      · simp [front, restartMsg, h0, hrest]
      · simpa [tail] using hlog
      · exact ⟨hlive, hpm, rfl, rfl⟩
  | p6 =>
    obtain ⟨hpc, hsh⟩ := hloc
    rw [sup_p6 l (by rw [← hsh]; exact disp_lb hG)] at hA
    cases hd : Core.dispatch.run l.sh with
    | none => exact (no_bad hR (.dispFault hpc (hsh ▸ hd)) (Or.inr rfl)).elim
    | some x =>
      obtain ⟨⟨w, j, a⟩, sh'⟩ := x
      by_cases hw : 0 ≤ w
      · simp only [hd, Option.bind_some, hw, if_true, After] at hA
        have S := Live.Step.spawn hpc (hsh ▸ hd) hw
        refine ⟨_, .step hR S, mv (fun l' h => by dsimp only; rw [(dispatch_att c.sh hW hI hG.att (hsh ▸ hd)).1]; exact hC.matt l' h) hA (fun i hi => push_ne (by simp [Msg.q]; omega)) ?_ ?_ ?_ ?_, Or.inl ⟨S, Or.inl rfl⟩⟩
        · simpa [front, Proc.push, Msg.q] using hq
        · simp [pend]; simpa [pend] using hm
        · have := LogIs.snoc (by simpa [tail] using hlog) (logm ⟨Core.TAKE, w, j⟩ true sh'.s) rfl
            (snap_ev (.step hR S) true rfl)
          simpa [tail, Proc.push, Msg.q, logm] using this
        · obtain ⟨hatt, hja⟩ := dispatch_att c.sh hW hI hG.att (hsh ▸ hd)
          exact ⟨hlive, hpm, hpc, rfl, hw, by rw [hatt]; exact (hja hw).2⟩
      · simp only [hd, Option.bind_some, hw, if_false, After] at hA
        have S := Live.Step.idle hpc (hsh ▸ hd) (by omega)
        refine ⟨_, .step hR S, mv (fun l' h => by dsimp only; rw [(dispatch_att c.sh hW hI hG.att (hsh ▸ hd)).1]; exact hC.matt l' h) hA (fun _ _ => rfl) ?_ ?_ ?_ ?_, Or.inl ⟨S, Or.inl rfl⟩⟩
        · simpa [front] using hq
        · simpa [pend] using hm
        · simpa [tail] using hlog
        · exact ⟨hlive, hpm, rfl, rfl⟩
  | p7 =>
    obtain ⟨hpc, hsh, hw, h7⟩ := hloc
    rw [sup_p7 l] at hA; simp only [After] at hA; subst hA
    refine ⟨c, hR, corr_move hC hs (new := [.supervisor .p6 l])
      (extra := [.monitor .p0 { (default : monitorL) with w := l.w, job := l.j, attempt := l.a, pm := l.pm }])
      (by simp) (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, rfl, hpm, by rw [hsh]; exact h7⟩) hC.matt hC.ok (fun _ _ => rfl) ?_ ?_ ?_ ?_,
      Or.inr ⟨rfl, (by simp only [ω, hs, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, ωs]; omega)⟩⟩
    all_goals simp only [List.append_assoc, List.cons_append, List.singleton_append]
    all_goals rw [supv_spawned h1 h2]
    · simpa [front] using hq
    · simpa [pend, monsOf, monOf] using hm
    · simpa [tail] using hlog
    · exact ⟨hlive, hpm, hpc, hsh⟩
  | p1 =>
    rw [sup_p1 l (by rw [← hloc.2]; exact wf_lb hW)] at hA; simp only [After] at hA
    refine ⟨c, hR, mv hC.matt hA (fun i hi => push_ne (by simp [Msg.q]; omega)) ?_ ?_ ?_ ?_,
      Or.inr ⟨rfl, ωmv hA (by simp [ωs])⟩⟩
    · simpa [front, Proc.push, Msg.q] using hq
    · simpa [pend] using hm
    · have := LogIs.snoc (by simpa [tail] using hlog) (logm ENDr true l.sh.s) rfl
        (by rw [← hloc.2, logm_v hR, ← log_state hR]; exact congrArg _ (next_end _).symm)
      simpa [tail, Proc.push, Msg.q, logm] using this
    · exact ⟨hlive, hpm, hloc.1⟩
  | p2 =>
    rw [sup_p2 l] at hA; simp only [After] at hA; subst hA
    refine ⟨c, hR, corr_move hC hs (new := []) (extra := []) (by simp) (Or.inl rfl) (Or.inl rfl) hC.matt hC.ok
      (fun _ _ => rfl) ?_ ?_ ?_ ?_, Or.inr ⟨rfl, (by simp only [ω, hs, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, ωs]; omega)⟩⟩
    all_goals rw [supv_gone h1 h2]
    · simpa [front] using hq
    · simpa [pend, monsOf] using hm
    · simpa [tail] using hlog
    · exact hloc

/-! ## Before the supervisor runs: `start` -/

theorem sup_p0 (l : supervisorL) :
    prog (.supervisor .p0 l) = (Core.shell_new l.nw l.nj).bind (fun sh =>
      some (.put (.Logged (logm INITr true sh.s)) (.supervisor .p3
        { l with sh := sh, emit_r := INITr, emit_ok := true, emit_s := sh.s, emit_m := logm INITr true sh.s }))) := by
  simp only [prog, supervisor_at]
  cases h : Core.shell_new l.nw l.nj with
  | none => rfl
  | some sh =>
    have hb := sup_new_bounds (shell_new_spec h).1
    have hL : Lb sh.s := by rw [sup_new_some (shell_new_spec h).1]; simp [Lb, CoreRefines.sup0]; omega
    simp [alpha_run _ hL, logm, INITr]

/-- The supervisor `start` spawns. -/
def sup0 (nw nj pm : Int) : supervisorL := { (default : supervisorL) with nw, nj, live := true, pm }

/-- Only Rec messages, these, are queued. -/
def OnlyRecs (p : Sys) (rs : List Core.Rec) : Prop := p.queues 0 = rs.map .Rec ∧ ∀ i, i ≠ 0 → p.queues i = []

/-- `start` queues the jobs, then spawns the supervisor, which has not run yet. -/
inductive Boot (nw nj pm : Int) (p : Sys) : Prop where
  | s0 {l : startL} : p.threads = [.start .p0 l] → l.nw = nw → l.nj = nj → l.pm = pm → OnlyRecs p [] → Boot nw nj pm p
  | s3 {l : startL} : p.threads = [.start .p3 l] → l.nw = nw → l.nj = nj → l.pm = pm → l.j_end = nj → 0 ≤ l.j_i →
      (l.j_i ≤ nj ∨ l.j_i = 0) → OnlyRecs p (submits l.j_i.toNat) → Boot nw nj pm p
  | s1 {l : startL} : p.threads = [.start .p1 l] → l.nw = nw → l.nj = nj → l.pm = pm →
      OnlyRecs p (submits nj.toNat) → Boot nw nj pm p
  | s2 {ls : startL} : p.threads = [.start .p2 ls, .supervisor .p0 (sup0 nw nj pm)] →
      OnlyRecs p (submits nj.toNat) → Boot nw nj pm p
  | s4 : p.threads = [.supervisor .p0 (sup0 nw nj pm)] → OnlyRecs p (submits nj.toNat) → Boot nw nj pm p

theorem submits_succ (n : Nat) : submits (n + 1) = submits n ++ [⟨Core.SUBMIT, -1, (n : Int)⟩] := by
  simp [submits, List.range_succ]

/-- The supervisor has run its first step: the abstraction starts, at `cfg0`. -/
def BootNext (nw nj pm : Int) (p : Sys) : Prop := ∃ sh, Core.shell_new nw nj = some sh ∧ Corr (init nw.toNat nj.toNat) pm p (cfg0 nj sh)

/-- Steps left before the supervisor starts. -/
def bμ : List St → Nat
  | [.start .p0 l] => l.nj.toNat + 5
  | [.start .p3 l] => (l.j_end - l.j_i).toNat + 4
  | [.start .p1 _] => 3
  | [.start .p2 _, .supervisor .p0 _] => 2
  | [.supervisor .p0 _] => 1
  | _ => 0

/-- The supervisor's first step: the abstraction starts, at `cfg0`. -/
theorem boot_sup {nw nj pm : Int} {p p' : Sys} {sh : Core.Shell} (h0 : Core.shell_new nw nj = some sh)
    (hok : p.aborted = false) (hq : OnlyRecs p (submits nj.toNat)) {pre : List St}
    (hs : p.threads = pre ++ [.supervisor .p0 (sup0 nw nj pm)]) (hpre : ∀ t ∈ pre, ∃ ls, t = .start .p2 ls)
    (hA : After p p' pre [] (prog (.supervisor .p0 (sup0 nw nj pm)))) : BootNext nw nj pm p' := by
  rw [sup_p0] at hA; simp only [sup0, h0, Option.bind_some, After] at hA; subst hA
  have hpre' : pre.filter isSup = [] := by
    apply List.filter_eq_nil_iff.mpr; intro t ht; obtain ⟨ls, rfl⟩ := hpre t ht; simp [isSup]
  have hmo : monsOf pre = [] := by
    apply List.filterMap_eq_nil_iff.mpr; intro t ht; obtain ⟨ls, rfl⟩ := hpre t ht; rfl
  have hsv := supv_at hpre' (l₂ := []) rfl .p3
    { sup0 nw nj pm with sh := sh, emit_r := INITr, emit_ok := true, emit_s := sh.s, emit_m := logm INITr true sh.s }
  refine ⟨sh, h0, ⟨hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi; have h1 : i ≠ 1 := by omega
    simp [Proc.push, Msg.q, h1]; exact hq.2 i (by omega)
  · intro t ht hst; simp at ht; rcases ht with ht | ht
    · exact hpre t ht
    · subst ht; simp [isStart] at hst
  · intro pc l ht; rw [List.mem_append, List.mem_singleton] at ht; rcases ht with ht | ht
    · obtain ⟨ls, h⟩ := hpre _ ht; cases h
    · cases ht
  · simp [List.filter_append, hpre', isSup, List.filter]
  · simp only [sup0] at hsv ⊢; rw [hsv]; simp [front, cfg0, Proc.push, Msg.q, hq.1]
  · simp only [sup0] at hsv ⊢; rw [hsv]; simp only [pend, cfg0, List.append_nil]
    simp only [monsOf] at hmo ⊢; rw [List.filterMap_append, hmo]; rfl
  · simp only [sup0] at hsv ⊢; rw [hsv]
    refine ⟨[logm INITr true sh.s], ?_, by simp [logm, cfg0, tail], by simp [logm], ?_⟩
    · simp [Proc.push, Msg.q, hq.2 1 (by omega)]
    · have hR := Live.Reach.init h0
      have h := logm_v hR INITr true
      rw [← log_state hR] at h
      simpa [snaps, cfg0, tail] using h
  · simp only [sup0] at hsv ⊢; rw [hsv]; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro l ht; rw [List.mem_append, List.mem_singleton] at ht; rcases ht with ht | ht
    · obtain ⟨ls, h⟩ := hpre _ ht; cases h
    · cases ht

theorem boot_step {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) {p p' : Sys}
    (hok : p.aborted = false) (hB : Boot nw nj pm p) (h : SStep p p') :
    (p'.aborted = false ∧ Boot nw nj pm p' ∧ bμ p'.threads < bμ p.threads) ∨ BootNext nw nj pm p' := by
  obtain ⟨l₁, s, l₂, -, hs, hA⟩ := step_cases h
  obtain ⟨sh, hsh⟩ := h0
  have one : ∀ {x : St} {xs : List St}, xs = l₁ ++ s :: l₂ → xs = [x] → l₁ = [] ∧ s = x ∧ l₂ = [] := by
    intro x xs e1 e2; rw [e2] at e1
    cases l₁ with
    | nil => simp at e1; obtain ⟨a, b⟩ := e1; subst a; subst b; exact ⟨rfl, rfl, rfl⟩
    | cons a t => simp at e1
  cases hB with
  | @s0 l ht hnw hnj hpm hq =>
    obtain ⟨rfl, rfl, rfl⟩ := one hs ht
    simp only [prog, start_at, After] at hA; subst hA
    refine Or.inl ⟨hok, .s3 (l := { l with j_i := 0, j_end := l.nj }) rfl hnw hnj hpm hnj (Int.le_refl _) (Or.inr rfl) ⟨by simpa [submits] using hq.1, hq.2⟩, by simp only [ht, List.nil_append, List.cons_append, List.singleton_append, bμ]; omega⟩
  | @s3 l ht hnw hnj hpm hje hi0 hile hq =>
    obtain ⟨rfl, rfl, rfl⟩ := one hs ht
    by_cases hlt : l.j_i < l.j_end
    · have hb := sup_new_bounds (shell_new_spec hsh).1
      simp only [prog, start_at, hlt, if_true, After, bind_pure_comp] at hA
      rw [ckI_32 (show -2147483648 ≤ l.j_i ∧ l.j_i < 2147483648 by omega)] at hA
      try simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hA
      subst hA
      refine Or.inl ⟨hok, .s3 (l := { l with j := l.j_i, j_i := l.j_i + 1 }) rfl hnw hnj hpm hje (by simp; omega)
        (Or.inl (by simp; omega)) ⟨?_, ?_⟩, by simp only [ht, List.nil_append, List.cons_append, List.singleton_append, bμ]; omega⟩
      · have : (l.j_i + 1).toNat = l.j_i.toNat + 1 := by omega
        simp [Proc.push, Msg.q, this, submits_succ, hq.1, Int.toNat_of_nonneg hi0]
      · intro i hi; simp [Proc.push, Msg.q, hi]; exact hq.2 i hi
    · simp only [prog, start_at, hlt, if_false, After] at hA; subst hA
      have : l.j_i.toNat = nj.toNat := by omega
      exact Or.inl ⟨hok, .s1 rfl hnw hnj hpm ⟨hq.1.trans (by rw [this]), hq.2⟩, by simp only [ht, List.nil_append, List.cons_append, List.singleton_append, bμ]; omega⟩
  | @s1 l ht hnw hnj hpm hq =>
    obtain ⟨rfl, rfl, rfl⟩ := one hs ht
    simp only [prog, start_at, After] at hA; subst hA
    refine Or.inl ⟨hok, .s2 (ls := l) ?_ hq, ?_⟩
    · simp [sup0, hnw, hnj, hpm]
    · simp only [ht, List.nil_append, List.cons_append, List.singleton_append, bμ]; omega
  | @s2 ls ht hq =>
    rw [hs] at ht
    cases l₁ with
    | nil =>
      simp at ht; obtain ⟨rfl, rfl⟩ := ht
      simp only [prog, start_at, After] at hA; subst hA
      exact Or.inl ⟨hok, .s4 rfl hq, by rw [hs]; simp only [List.nil_append, List.cons_append, List.singleton_append, bμ]; omega⟩
    | cons a t =>
      simp at ht; obtain ⟨rfl, ht⟩ := ht
      cases t with
      | nil =>
        simp at ht; obtain ⟨rfl, rfl⟩ := ht
        exact Or.inr (boot_sup hsh hok hq (pre := [.start .p2 ls]) hs (by simp) hA)
      | cons b u => simp at ht
  | s4 ht hq =>
    obtain ⟨rfl, rfl, rfl⟩ := one hs ht
    exact Or.inr (boot_sup hsh hok hq (pre := []) hs (by simp) hA)

/-! ## The live system -/

theorem corr_step {nw nj pm : Int} {p p' : Sys} {c : Cfg} (hR : Live.Reach nw nj c) (hC : Corr (init nw.toNat nj.toNat) pm p c)
    (hb : c.crashes + Ψ c ≤ nj.toNat) (hpm : pm ≤ 9223372036854775807) (h : SStep p p') : ∃ c', Live.Reach nw nj c' ∧ Corr (init nw.toNat nj.toNat) pm p' c' ∧ ((Live.Step c c' ∧ (c'.crashes = c.crashes ∨ (c'.crashes = c.crashes + 1 ∧ Ψ c' + 1 ≤ Ψ c))) ∨
      (c' = c ∧ ω p' < ω p)) := by
  obtain ⟨l₁, s, l₂, -, hs, hA⟩ := step_cases h
  have hmem : s ∈ p.threads := by rw [hs]; simp
  cases s with
  | start pc ls =>
    obtain ⟨_, he⟩ := hC.starts _ hmem rfl; cases he
    have hA' : p' = { p with threads := l₁ ++ l₂ } := hA
    exact ⟨c, hR, corr_exit hC hs rfl rfl hA', Or.inr ⟨rfl, (by subst hA'; simp only [ω, hs, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, ωs]; omega)⟩⟩
  | supervisor pc l => exact corr_sup hR hC hs hA
  | monitor pc l =>
    cases pc with
    | p0 => exact corr_monitor hR hC hb hpm hs hA
    | p1 =>
      have hA' : p' = { p with threads := l₁ ++ l₂ } := hA
      exact ⟨c, hR, corr_exit hC hs rfl rfl hA', Or.inr ⟨rfl, (by subst hA'; simp only [ω, hs, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, ωs]; omega)⟩⟩

theorem reach_attnn {nw nj : Int} {c : Cfg} (h : Live.Reach nw nj c) : AttNN c := by
  induction h with
  | init h0 => intro a ha; rw [(shell_new_spec h0).2.2.2 a ha]; exact Int.le_refl 0
  | @step c c' hr hs ih =>
    by_cases hcr : c'.crashes = c.crashes
    · have hok := shell_safe (Live.Reach.step hr hs)
      exact (psi_step (reach_good hr) ih hs hok hcr).2.1
    · cases hs <;> first | exact ih | simp at hcr

/-- What holds between a reachable system and the configuration it stands for: the
crashes so far and the jobs that can still crash are at most `nj`. -/
structure TI (nw nj pm : Int) (p : Sys) (c : Cfg) : Prop where
  reach : Live.Reach nw nj c
  corr : Corr (init nw.toNat nj.toNat) pm p c
  bound : c.crashes + Ψ c ≤ nj.toNat

theorem ti_init {nw nj pm : Int} {p : Sys} {sh : Core.Shell} (hsh : Core.shell_new nw nj = some sh)
    (hC : Corr (init nw.toNat nj.toNat) pm p (cfg0 nj sh)) : TI nw nj pm p (cfg0 nj sh) := by
  have hR := Live.Reach.init hsh
  refine ⟨hR, hC, ?_⟩
  have := count_le (abs sh.s).J (fresh (cfg0 nj sh)); have := reach_J hR
  simp only [Ψ, cfg0] at *; omega

theorem ti_step {nw nj pm : Int} {p p' : Sys} {c : Cfg} (hpm : pm ≤ 9223372036854775807)
    (hT : TI nw nj pm p c) (h : SStep p p') :
    ∃ c', TI nw nj pm p' c' ∧ ((Live.Step c c' ∧ c'.crashes ≤ nj.toNat) ∨ (c' = c ∧ ω p' < ω p)) := by
  obtain ⟨c', hR', hC', hS⟩ := corr_step hT.reach hT.corr hT.bound hpm h
  rcases hS with ⟨S, hcr⟩ | ⟨hc, hω⟩
  · have hb : c'.crashes + Ψ c' ≤ nj.toNat := by
      rcases hcr with hcr | ⟨hcr, hψ⟩
      · have := (psi_step (reach_good hT.reach) (reach_attnn hT.reach) S (shell_safe hR') hcr).2.2.1
        have := hT.bound; omega
      · have := hT.bound; omega
    exact ⟨c', ⟨hR', hC', hb⟩, Or.inl ⟨S, by omega⟩⟩
  · exact ⟨c', ⟨hR', hC', by rw [hc]; exact hT.bound⟩, Or.inr ⟨hc, hω⟩⟩

/-- Every reachable configuration is booting or stands for a reachable abstract one. -/
def Inv (nw nj pm : Int) (p : Sys) : Prop :=
  (p.aborted = false ∧ Boot nw nj pm p) ∨ ∃ c, TI nw nj pm p c

theorem inv_step {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {p p' : Sys} (hI : Inv nw nj pm p) (h : SStep p p') : Inv nw nj pm p' := by
  rcases hI with ⟨hok, hB⟩ | ⟨c, hT⟩
  · rcases boot_step h0 hok hB h with ⟨hok', hB', -⟩ | ⟨sh, hsh, hC'⟩
    · exact Or.inl ⟨hok', hB'⟩
    · exact Or.inr ⟨cfg0 nj sh, ti_init hsh hC'⟩
  · obtain ⟨c', hT', -⟩ := ti_step hpm hT h; exact Or.inr ⟨c', hT'⟩

theorem reach_inv {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
    {p : Sys} (h : SReach nw nj pm p) : Inv nw nj pm p := by
  induction h with
  | init => exact Or.inl ⟨rfl, .s0 rfl rfl rfl rfl ⟨rfl, fun _ _ => rfl⟩⟩
  | step _ hs ih => exact inv_step h0 hpm ih hs

/-- **Safety of the live system.** No thread of `system` ever aborts the program: no
assert, bounds check or refused event, in any interleaving. -/
theorem sys_safe {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : Sys} (h : SReach nw nj pm p) : p.aborted = false := by
  rcases reach_inv h0 hpm h with ⟨hok, -⟩ | ⟨c, ⟨-, hC, -⟩⟩
  · exact hok
  · exact hC.ok

/-- **The output is a model behaviour.** The Logged queue (the trace `main` writes) is empty
until the supervisor starts; then it is INIT, the events of a run the model accepts, all
accepted, and at most one more: the event being committed, or END. Each comes with α of the
model's state after it. -/
theorem sys_refines {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : Sys} (h : SReach nw nj pm p) : p.queues 1 = [] ∨ ∃ log t evs, Replays (init nw.toNat nj.toNat) log t ∧
      LogIs (init nw.toNat nj.toNat) (p.queues 1) (INITr :: log ++ evs) ∧ evs.length ≤ 1 := by
  rcases reach_inv h0 hpm h with ⟨-, hB⟩ | ⟨c, ⟨hR, hC, -⟩⟩
  · left; cases hB <;> rename_i hq <;> exact hq.2 1 (by omega)
  · refine Or.inr ⟨c.log, _, tail (supv p.threads), shell_refines hR, hC.log, ?_⟩
    unfold tail; split <;> simp

/-- **The end.** When every thread has returned, the trace is INIT, a model run, END; every
job is done, no worker is busy or down, and no message is left. -/
theorem sys_settled {nw nj pm : Int} (h0 : ∃ sh, Core.shell_new nw nj = some sh)
    (hpm : pm ≤ 9223372036854775807) {p : Sys} (h : SReach nw nj pm p) (hend : p.threads = []) : ∃ c, Live.Reach nw nj c ∧
      LogIs (init nw.toNat nj.toNat) (p.queues 1) (INITr :: c.log ++ [ENDr]) ∧ p.queues 0 = [] ∧
      allDone (abs c.sh.s) ∧ ∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle := by
  rcases reach_inv h0 hpm h with ⟨-, hB⟩ | ⟨c, ⟨hR, hC, -⟩⟩
  · cases hB <;> simp_all
  · have hsv : supv p.threads = none := by rw [hend]; rfl
    have hloc := hC.loc; rw [hsv] at hloc
    obtain ⟨hall, hin, -, -, hidle⟩ := shell_settled hR hloc
    have hq := hC.queue; rw [hsv, hin] at hq
    refine ⟨c, hR, by simpa [hsv, tail] using hC.log, by simpa [front] using hq.symm, hall, hidle⟩

end Supervisor.Sys
