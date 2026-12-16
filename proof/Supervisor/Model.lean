/-!
# The supervisor model, executable

A transcription of `spec/supervisor.qnt`, one definition per Quint definition,
kept executable: the same `apply` that the theorems in `Invariant.lean` are
about is compiled into `lean_model`, which replays Quint-generated traces and
whose output the Quint replay validates (`make proof`). That conformance run,
not this comment, is what ties the two models together.

Differences from the Quint text, each harmless and argued here:
* Identities are `Nat`. Every Quint guard is false for a negative identity in
  a reachable state (`ready`, `done` and `Busy` only ever hold members of
  `JOBS`, and `WORKERS`, `JOBS` are `0..n-1`), so the wire decoder maps a
  negative identity to a refused event (`Wire.lean`).
* `WORKERS = 0..W-1` and `JOBS = 0..J-1`, as every instance in this repository.
* Sets are characteristic functions; `S.size()` over a filter of `WORKERS` is
  `count W p`, which counts `p` over `0..W-1`.
* `crashes - restarts == downCount` over `Int` is `crashes = restarts + downCount`
  over `Nat`; the two agree because both counters start at 0 and only grow.
-/

namespace Supervisor

inductive Slot where
  | idle
  | busy (j : Nat)
  | down
  deriving DecidableEq, Repr

structure State where
  W : Nat
  J : Nat
  ready : Nat → Bool
  slot : Nat → Slot
  done : Nat → Bool
  submitted : Nat → Bool
  crashes : Nat
  restarts : Nat

/-- `count n p`: how many `i < n` satisfy `p`. -/
def count : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => count n p + (if p n then 1 else 0)

/-- Pointwise update, Quint's `f.set(x, v)` and `S.union(Set(x))`/`S.exclude(Set(x))`. -/
def upd {α : Type} (f : Nat → α) (x : Nat) (v : α) : Nat → α :=
  fun y => if y = x then v else f y

def isBusy : Slot → Bool
  | .busy _ => true
  | _ => false

def holders (s : State) (j : Nat) : Nat := count s.W (fun w => decide (s.slot w = .busy j))
def downCount (s : State) : Nat := count s.W (fun w => decide (s.slot w = .down))

def init (W J : Nat) : State :=
  { W, J, ready := fun _ => false, slot := fun _ => .idle, done := fun _ => false,
    submitted := fun _ => false, crashes := 0, restarts := 0 }

inductive Ev where
  | submit (j : Nat)
  | take (w j : Nat)
  | complete (w j : Nat)
  | crash (w : Nat)
  | restart (w : Nat)
  deriving Repr

/-- One step: `none` when the Quint action's guard is false, else the next state. -/
def apply : Ev → State → Option State
  | .submit j, s =>
    if j < s.J ∧ s.submitted j = false then
      some { s with ready := upd s.ready j true, submitted := upd s.submitted j true }
    else none
  | .take w j, s =>
    if w < s.W ∧ s.slot w = .idle ∧ s.ready j = true then
      some { s with ready := upd s.ready j false, slot := upd s.slot w (.busy j) }
    else none
  | .complete w j, s =>
    if w < s.W ∧ s.slot w = .busy j then
      some { s with slot := upd s.slot w .idle, done := upd s.done j true }
    else none
  | .crash w, s =>
    match s.slot w with
    | .busy j =>
      if w < s.W then
        some { s with ready := upd s.ready j true, slot := upd s.slot w .down,
                      crashes := s.crashes + 1 }
      else none
    | _ => none
  | .restart w, s =>
    if w < s.W ∧ s.slot w = .down then
      some { s with slot := upd s.slot w .idle, restarts := s.restarts + 1 }
    else none

/-- Reachable states of the instance with `W` workers and `J` jobs. Any identity
may be proposed at each step (Quint draws them from `WORKERS`, `JOBS`), so this is
a superset of Quint's behaviors. -/
inductive Reachable (W J : Nat) : State → Prop where
  | init : Reachable W J (init W J)
  | step {s s' : State} (e : Ev) : Reachable W J s → apply e s = some s' → Reachable W J s'

-- ---- the invariants, as in supervisor.qnt -------------------------------------

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Every submitted job is in exactly one place; unsubmitted jobs in none. -/
def partition (s : State) : Prop :=
  ∀ j, j < s.J → b2n (s.ready j) + holders s j + b2n (s.done j) = b2n (s.submitted j)

/-- Each crash is either restarted or still Down. -/
def accounting (s : State) : Prop := s.crashes = s.restarts + downCount s

def inv (s : State) : Prop := partition s ∧ accounting s

end Supervisor
