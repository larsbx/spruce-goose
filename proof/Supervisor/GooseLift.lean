import Supervisor.GooseRt

/-!
# Lifting a per-thread relation to `GooseRt.Run`

Two programs over the same messages: `prog₁` (an implementation) and `prog₂` (a machine
whose theorems are known). `Local` relates one thread of each, with no mention of any
other thread. This file lifts it, once, to whole processes: any number of threads, any
interleaving, FIFO queues, spawn, exit, abort, and a receive blocked on an empty queue.

* `sim_fwd`: a step of `prog₁` is matched by one or more steps of `prog₂`;
* `sim_bwd`: a step of `prog₂` is matched by one step of `prog₁`, or by none when it is
  silent;
* so reachability, termination and progress transfer (`lift_reach`, `lift_acc`,
  `lift_step`).

Nothing here is about the supervisor. The only import is the runtime `GooseRt`, so a
development with its own threads can use this file without this repository's model.
-/

namespace GooseLift
open GooseRt

variable {σ₁ σ₂ M : Type}

/-- One thread's next action against another's, on the queues `Q`: the same request, and
related threads after it. A receive is compared only on the message at the head of its
queue: on an empty queue both block. -/
inductive ActR (R : σ₁ → σ₂ → Prop) (Q : Nat → List M) : Option (Act σ₁ M) → Option (Act σ₂ M) → Prop where
  | abort : ActR R Q none none
  | next {o s} : R o s → ActR R Q (some (.next o)) (some (.next s))
  | put {m o s} : R o s → ActR R Q (some (.put m o)) (some (.put m s))
  | get {q k₁ k₂} : (∀ m rest, Q q = m :: rest →
      (k₁ m = none ∧ k₂ m = none) ∨ ∃ o s, k₁ m = some o ∧ k₂ m = some s ∧ R o s) →
      ActR R Q (some (.get q k₁)) (some (.get q k₂))
  | spawn {t₁ t₂ o s} : R t₁ t₂ → R o s → ActR R Q (some (.spawn t₁ o)) (some (.spawn t₂ s))
  | exit : ActR R Q (some .exit) (some .exit)

/-- `s'` follows `s` by a silent step. -/
def Sil (prog : σ₂ → Option (Act σ₂ M)) (s' s : σ₂) : Prop := prog s = some (.next s')

/-- What must be shown of one thread at a time. `I` is an invariant of the machine's runs
(usually reachability), from which `act` may take what the machine guarantees. -/
structure Local (prog₁ : σ₁ → Option (Act σ₁ M)) (prog₂ : σ₂ → Option (Act σ₂ M)) (qOf : M → Nat)
    (I : Proc σ₂ M → Prop) (R : σ₁ → σ₂ → Prop) : Prop where
  inv : ∀ {q q'}, I q → Run prog₂ qOf q q' → I q'
  /-- the machine takes a silent step that `prog₁` does not see, or both act alike -/
  act : ∀ {q l₁ l₂ o s}, I q → q.aborted = false → q.threads = l₁ ++ s :: l₂ → R o s →
    (∃ s', prog₂ s = some (.next s') ∧ R o s') ∨ ActR R q.queues (prog₁ o) (prog₂ s)
  /-- the machine takes finitely many silent steps in a row -/
  fin : ∀ {q o s}, I q → s ∈ q.threads → R o s → Acc (Sil prog₂) s

/-- Related processes: thread by thread, in order, on equal queues. -/
structure PR (I : Proc σ₂ M → Prop) (R : σ₁ → σ₂ → Prop) (p : Proc σ₁ M) (q : Proc σ₂ M) : Prop where
  inv : I q
  abo : p.aborted = q.aborted
  que : p.queues = q.queues
  thr : ∃ ps : List (σ₁ × σ₂), p.threads = ps.map (·.1) ∧ q.threads = ps.map (·.2) ∧ ∀ x ∈ ps, R x.1 x.2

variable {prog₁ : σ₁ → Option (Act σ₁ M)} {prog₂ : σ₂ → Option (Act σ₂ M)} {qOf : M → Nat}
  {I : Proc σ₂ M → Prop} {R : σ₁ → σ₂ → Prop}

/-! ## A process around one thread -/

/-- Related threads around a pair: what is left of it, it, and what is right of it. -/
structure Around (R : σ₁ → σ₂ → Prop) (p : Proc σ₁ M) (q : Proc σ₂ M) (a₁ a₂ : List σ₁) (o : σ₁)
    (b₁ b₂ : List σ₂) (s : σ₂) : Prop where
  left : p.threads = a₁ ++ o :: a₂
  right : q.threads = b₁ ++ s :: b₂
  rel : R o s
  /-- replacing the pair by any related pairs, and adding related threads, keeps the relation -/
  put : ∀ new ext : List (σ₁ × σ₂), (∀ x ∈ new, R x.1 x.2) → (∀ x ∈ ext, R x.1 x.2) →
    ∃ ps : List (σ₁ × σ₂), a₁ ++ new.map (·.1) ++ a₂ ++ ext.map (·.1) = ps.map (·.1) ∧
      b₁ ++ new.map (·.2) ++ b₂ ++ ext.map (·.2) = ps.map (·.2) ∧ ∀ x ∈ ps, R x.1 x.2

theorem around {p : Proc σ₁ M} {q : Proc σ₂ M} {c₁ c₂ : List (σ₁ × σ₂)} {x : σ₁ × σ₂}
    (hp : p.threads = (c₁ ++ x :: c₂).map (·.1)) (hq : q.threads = (c₁ ++ x :: c₂).map (·.2))
    (hR : ∀ y ∈ c₁ ++ x :: c₂, R y.1 y.2) :
    Around R p q (c₁.map (·.1)) (c₂.map (·.1)) x.1 (c₁.map (·.2)) (c₂.map (·.2)) x.2 where
  left := by simpa using hp
  right := by simpa using hq
  rel := hR x (by simp)
  put new ext hn he := ⟨c₁ ++ new ++ c₂ ++ ext, by simp, by simp, fun y hy => by
    simp only [List.mem_append] at hy
    rcases hy with ((h | h) | h) | h
    · exact hR y (by simp [h])
    · exact hn y h
    · exact hR y (by simp [h])
    · exact he y h⟩

theorem PR.at₁ {p : Proc σ₁ M} {q : Proc σ₂ M} (h : PR I R p q) {a₁ a₂ : List σ₁} {o : σ₁}
    (hs : p.threads = a₁ ++ o :: a₂) : ∃ b₁ s b₂, Around R p q a₁ a₂ o b₁ b₂ s := by
  obtain ⟨ps, h1, h2, h3⟩ := h.thr
  obtain ⟨c₁, c₂', rfl, rfl, hc⟩ := List.map_eq_append_iff.mp (h1.symm.trans hs)
  obtain ⟨x, c₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hc
  exact ⟨_, _, _, around h1 h2 h3⟩

theorem PR.at₂ {p : Proc σ₁ M} {q : Proc σ₂ M} (h : PR I R p q) {b₁ b₂ : List σ₂} {s : σ₂}
    (hs : q.threads = b₁ ++ s :: b₂) : ∃ a₁ o a₂, Around R p q a₁ a₂ o b₁ b₂ s := by
  obtain ⟨ps, h1, h2, h3⟩ := h.thr
  obtain ⟨c₁, c₂', rfl, rfl, hc⟩ := List.map_eq_append_iff.mp (h2.symm.trans hs)
  obtain ⟨x, c₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hc
  exact ⟨_, _, _, around h1 h2 h3⟩

/-- What a thread `s` between `l₁` and `l₂` does to `p` by acting `a`. -/
def Does {σ : Type} (qOf : M → Nat) (p p' : Proc σ M) (l₁ l₂ : List σ) : Option (Act σ M) → Prop
  | none => p' = { p with aborted := true }
  | some (.next s') => p' = { p with threads := l₁ ++ s' :: l₂ }
  | some (.put m s') => p' = { p with threads := l₁ ++ s' :: l₂, queues := p.push (qOf m) m }
  | some (.get q k) => ∃ m rest s', p.queues q = m :: rest ∧ k m = some s' ∧
      p' = { p with threads := l₁ ++ s' :: l₂, queues := p.pop q rest }
  | some (.spawn t s') => p' = { p with threads := l₁ ++ s' :: l₂ ++ [t] }
  | some .exit => p' = { p with threads := l₁ ++ l₂ }

/-- `Run`, read as: some thread acts. -/
theorem run_iff {σ : Type} {prog : σ → Option (Act σ M)} {p p' : Proc σ M} :
    Run prog qOf p p' ↔ ∃ l₁ s l₂, p.aborted = false ∧ p.threads = l₁ ++ s :: l₂ ∧ Does qOf p p' l₁ l₂ (prog s) := by
  constructor
  · intro h
    cases h with
    | next ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
    | put ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
    | get ha hs hp hq hk => exact ⟨_, _, _, ha, hs, by rw [hp]; exact ⟨_, _, _, hq, hk, rfl⟩⟩
    | spawn ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
    | exit ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
    | abort ha hs hp => exact ⟨_, _, _, ha, hs, by rw [hp]; rfl⟩
  · rintro ⟨l₁, s, l₂, ha, hs, hd⟩
    cases hp : prog s with
    | none => rw [hp] at hd; cases hd; exact .abort ha hs hp
    | some a =>
      rw [hp] at hd
      cases a with
      | next s' => cases hd; exact .next ha hs hp
      | put m s' => cases hd; exact .put ha hs hp
      | get q k => obtain ⟨m, rest, s', hq, hk, hd⟩ := hd; cases hd; exact .get ha hs hp hq hk
      | spawn t s' => cases hd; exact .spawn ha hs hp
      | exit => cases hd; exact .exit ha hs hp

/-! ## Matching one action -/

/-- The two threads act alike: whatever one process does, so can the other, and the
results are related (given the invariant of the machine's new state). -/
theorem act_match {p : Proc σ₁ M} {q : Proc σ₂ M} (hP : PR I R p q) {a₁ a₂ : List σ₁} {o : σ₁}
    {b₁ b₂ : List σ₂} {s : σ₂} (hA : Around R p q a₁ a₂ o b₁ b₂ s) {x : Option (Act σ₁ M)} {y : Option (Act σ₂ M)}
    (h : ActR R q.queues x y) :
    (∀ p', Does qOf p p' a₁ a₂ x → ∃ q', Does qOf q q' b₁ b₂ y ∧ (I q' → PR I R p' q')) ∧
    (∀ q', Does qOf q q' b₁ b₂ y → ∃ p', Does qOf p p' a₁ a₂ x ∧ (I q' → PR I R p' q')) := by
  obtain ⟨pt, pq, pa⟩ := p
  obtain ⟨qt, qq, qa⟩ := q
  obtain ⟨-, rfl, rfl, -⟩ := hP
  have one : ∀ {o' s'}, R o' s' → ∃ ps : List (σ₁ × σ₂), a₁ ++ o' :: a₂ = ps.map (·.1) ∧
      b₁ ++ s' :: b₂ = ps.map (·.2) ∧ ∀ x ∈ ps, R x.1 x.2 := fun {o' s'} hr => by
    simpa using hA.put [(o', s')] [] (by simpa using hr) (by simp)
  cases h with
  | abort =>
    have ht : ∃ ps : List (σ₁ × σ₂), pt = ps.map (·.1) ∧ qt = ps.map (·.2) ∧ ∀ x ∈ ps, R x.1 x.2 := by
      rw [show pt = _ from hA.left, show qt = _ from hA.right]; exact one hA.rel
    exact ⟨fun p' hp => ⟨_, rfl, fun hi => by cases hp; exact ⟨hi, rfl, rfl, ht⟩⟩,
      fun q' hq => ⟨_, rfl, fun hi => by cases hq; exact ⟨hi, rfl, rfl, ht⟩⟩⟩
  | next hr =>
    exact ⟨fun p' hp => ⟨_, rfl, fun hi => by cases hp; exact ⟨hi, rfl, rfl, one hr⟩⟩,
      fun q' hq => ⟨_, rfl, fun hi => by cases hq; exact ⟨hi, rfl, rfl, one hr⟩⟩⟩
  | put hr =>
    exact ⟨fun p' hp => ⟨_, rfl, fun hi => by cases hp; exact ⟨hi, rfl, rfl, one hr⟩⟩,
      fun q' hq => ⟨_, rfl, fun hi => by cases hq; exact ⟨hi, rfl, rfl, one hr⟩⟩⟩
  | get hk =>
    constructor
    · rintro p' ⟨m, rest, o', hq, h1, rfl⟩
      rcases hk m rest hq with ⟨h, -⟩ | ⟨o'', s', h, h2, hr⟩
      · rw [h] at h1; cases h1
      · rw [h] at h1; cases h1
        exact ⟨_, ⟨m, rest, s', hq, h2, rfl⟩, fun hi => ⟨hi, rfl, rfl, one hr⟩⟩
    · rintro q' ⟨m, rest, s', hq, h2, rfl⟩
      rcases hk m rest hq with ⟨-, h⟩ | ⟨o', s'', h1, h, hr⟩
      · rw [h] at h2; cases h2
      · rw [h] at h2; cases h2
        exact ⟨_, ⟨m, rest, o', hq, h1, rfl⟩, fun hi => ⟨hi, rfl, rfl, one hr⟩⟩
  | @spawn t₁ t₂ o' s' ht hr =>
    have two : ∃ ps : List (σ₁ × σ₂), a₁ ++ o' :: a₂ ++ [t₁] = ps.map (·.1) ∧
        b₁ ++ s' :: b₂ ++ [t₂] = ps.map (·.2) ∧ ∀ x ∈ ps, R x.1 x.2 := by
      simpa using hA.put [(o', s')] [(t₁, t₂)] (by simpa using hr) (by simpa using ht)
    exact ⟨fun p' hp => ⟨_, rfl, fun hi => by cases hp; exact ⟨hi, rfl, rfl, two⟩⟩,
      fun q' hq => ⟨_, rfl, fun hi => by cases hq; exact ⟨hi, rfl, rfl, two⟩⟩⟩
  | exit =>
    have none' : ∃ ps : List (σ₁ × σ₂), a₁ ++ a₂ = ps.map (·.1) ∧ b₁ ++ b₂ = ps.map (·.2) ∧
        ∀ x ∈ ps, R x.1 x.2 := by simpa using hA.put [] [] (by simp) (by simp)
    exact ⟨fun p' hp => ⟨_, rfl, fun hi => by cases hp; exact ⟨hi, rfl, rfl, none'⟩⟩,
      fun q' hq => ⟨_, rfl, fun hi => by cases hq; exact ⟨hi, rfl, rfl, none'⟩⟩⟩

/-- The machine's thread takes a silent step the other does not see. -/
theorem stutter (L : Local prog₁ prog₂ qOf I R) {p : Proc σ₁ M} {q : Proc σ₂ M} (hP : PR I R p q)
    (hok : q.aborted = false) {a₁ a₂ : List σ₁} {o : σ₁} {b₁ b₂ : List σ₂} {s s' : σ₂}
    (hA : Around R p q a₁ a₂ o b₁ b₂ s) (hs : prog₂ s = some (.next s')) (hr : R o s') :
    Run prog₂ qOf q { q with threads := b₁ ++ s' :: b₂ } ∧ PR I R p { q with threads := b₁ ++ s' :: b₂ } := by
  have hS : Run prog₂ qOf q { q with threads := b₁ ++ s' :: b₂ } := .next hok hA.right hs
  refine ⟨hS, L.inv hP.inv hS, hP.abo, hP.que, ?_⟩
  have := hA.put [(o, s')] [] (by simpa using hr) (by simp)
  rw [hA.left]; simpa using this

/-! ## The simulations -/

/-- **Forward.** Each step of the implementation, by any thread, is one or more steps of
the machine: the same thread's silent steps, then the same action. -/
theorem sim_fwd (L : Local prog₁ prog₂ qOf I R) {p p' : Proc σ₁ M} {q : Proc σ₂ M} (hP : PR I R p q)
    (h : Run prog₁ qOf p p') : ∃ q', Relation.TransGen (Run prog₂ qOf) q q' ∧ PR I R p' q' := by
  obtain ⟨a₁, o, a₂, hok, hs, hd⟩ := run_iff.mp h
  obtain ⟨b₁, s, b₂, hA⟩ := hP.at₁ hs
  have hacc := L.fin hP.inv (by rw [hA.right]; simp) hA.rel
  induction hacc generalizing q with
  | intro s _ ih =>
    have hok2 : q.aborted = false := hP.abo ▸ hok
    rcases L.act hP.inv hok2 hA.right hA.rel with ⟨s', hp, hr⟩ | ha
    · obtain ⟨hS, hP'⟩ := stutter L hP hok2 hA hp hr
      obtain ⟨q', hT, hR⟩ := ih s' hp hP' ⟨hA.left, rfl, hr, hA.put⟩
      exact ⟨q', (Relation.TransGen.single hS).trans hT, hR⟩
    · obtain ⟨q', hq, hR⟩ := (act_match (qOf := qOf) hP hA ha).1 p' hd
      have hS : Run prog₂ qOf q q' := run_iff.mpr ⟨_, _, _, hok2, hA.right, hq⟩
      exact ⟨q', .single hS, hR (L.inv hP.inv hS)⟩

/-- **Backward.** Each step of the machine is a step of the implementation, or one it does
not see. So the implementation blocks, aborts and ends only where the machine does. -/
theorem sim_bwd (L : Local prog₁ prog₂ qOf I R) {p : Proc σ₁ M} {q q' : Proc σ₂ M} (hP : PR I R p q)
    (h : Run prog₂ qOf q q') : PR I R p q' ∨ ∃ p', Run prog₁ qOf p p' ∧ PR I R p' q' := by
  obtain ⟨b₁, s, b₂, hok, hs, hd⟩ := run_iff.mp h
  obtain ⟨a₁, o, a₂, hA⟩ := hP.at₂ hs
  rcases L.act hP.inv hok hA.right hA.rel with ⟨s', hp, hr⟩ | ha
  · rw [hp] at hd; cases hd
    exact Or.inl (stutter L hP hok hA hp hr).2
  · obtain ⟨p', hp, hR⟩ := (act_match (qOf := qOf) hP hA ha).2 q' hd
    exact Or.inr ⟨p', run_iff.mpr ⟨_, _, _, hP.abo.trans hok, hA.left, hp⟩, hR (L.inv hP.inv h)⟩

/-! ## What transfers -/

/-- Runs from `p₀`. -/
inductive Reach {σ : Type} (prog : σ → Option (Act σ M)) (qOf : M → Nat) (p₀ : Proc σ M) : Proc σ M → Prop where
  | init : Reach prog qOf p₀ p₀
  | step {p p' : Proc σ M} : Reach prog qOf p₀ p → Run prog qOf p p' → Reach prog qOf p₀ p'

theorem Reach.trans {σ : Type} {prog : σ → Option (Act σ M)} {p₀ p p' : Proc σ M} (h : Reach prog qOf p₀ p)
    (ht : Relation.TransGen (Run prog qOf) p p') : Reach prog qOf p₀ p' := by
  induction ht with
  | single hs => exact .step h hs
  | tail _ hs ih => exact .step ih hs

/-- **Reachability.** Every state the implementation reaches is related to one the machine
reaches: the same queues, the same abort flag, as many threads. -/
theorem lift_reach (L : Local prog₁ prog₂ qOf I R) {p₀ p : Proc σ₁ M} {q₀ : Proc σ₂ M} (h0 : PR I R p₀ q₀)
    (h : Reach prog₁ qOf p₀ p) : ∃ q, Reach prog₂ qOf q₀ q ∧ PR I R p q := by
  induction h with
  | init => exact ⟨q₀, .init, h0⟩
  | step _ hs ih =>
    obtain ⟨q, hq, hP⟩ := ih
    obtain ⟨q', ht, hP'⟩ := sim_fwd L hP hs
    exact ⟨q', hq.trans ht, hP'⟩

/-- **Reachability, conversely.** Every state the machine reaches is related to one the
implementation reaches, so the implementation loses no behaviour. -/
theorem lift_reach_conv (L : Local prog₁ prog₂ qOf I R) {p₀ : Proc σ₁ M} {q₀ q : Proc σ₂ M} (h0 : PR I R p₀ q₀)
    (h : Reach prog₂ qOf q₀ q) : ∃ p, Reach prog₁ qOf p₀ p ∧ PR I R p q := by
  induction h with
  | init => exact ⟨p₀, .init, h0⟩
  | step _ hs ih =>
    obtain ⟨p, hp, hP⟩ := ih
    rcases sim_bwd L hP hs with hP' | ⟨p', hs', hP'⟩
    · exact ⟨p, hp, hP'⟩
    · exact ⟨p', .step hp hs', hP'⟩

/-- **Termination.** If every run of the machine from `q` is finite, so is every run of the
implementation from a related `p`. -/
theorem lift_acc (L : Local prog₁ prog₂ qOf I R) {q : Proc σ₂ M} (ha : Acc (fun q' q => Run prog₂ qOf q q') q) :
    ∀ {p : Proc σ₁ M}, PR I R p q → Acc (fun p' p => Run prog₁ qOf p p') p := by
  have hT := ha.transGen
  clear ha
  induction hT with
  | intro q _ ih =>
    intro p hP; constructor; intro p' hs
    obtain ⟨q', ht, hP'⟩ := sim_fwd L hP hs
    exact ih q' (by
      clear hP' ih
      induction ht with
      | single h => exact .single h
      | tail _ h ih => exact Relation.TransGen.trans (.single h) ih) hP'

/-- **Progress.** If the machine always can step until its threads have returned, and its
runs are finite, then the implementation can step until its threads have returned. -/
theorem lift_step (L : Local prog₁ prog₂ qOf I R) {q : Proc σ₂ M} (ha : Acc (fun q' q => Run prog₂ qOf q q') q)
    (hp : ∀ q', I q' → q'.threads ≠ [] → ∃ q'', Run prog₂ qOf q' q'') {p : Proc σ₁ M} (hP : PR I R p q)
    (hne : p.threads ≠ []) : ∃ p', Run prog₁ qOf p p' := by
  induction ha with
  | intro q _ ih =>
    have hq : q.threads ≠ [] := by
      obtain ⟨ps, h1, h2, -⟩ := hP.thr
      intro h; apply hne; rw [h] at h2; rw [h1, List.map_eq_nil_iff.mp h2.symm]; rfl
    obtain ⟨q', hs⟩ := hp q hP.inv hq
    rcases sim_bwd L hP hs with hP' | ⟨p', hs', -⟩
    · exact ih q' hs hP'
    · exact ⟨p', hs'⟩

theorem PR.nil {p : Proc σ₁ M} {q : Proc σ₂ M} (h : PR I R p q) (hn : p.threads = []) : q.threads = [] := by
  obtain ⟨ps, h1, h2, -⟩ := h.thr
  rw [hn] at h1; rw [h2, List.map_eq_nil_iff.mp h1.symm]; rfl

end GooseLift
