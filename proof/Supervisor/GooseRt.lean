/-!
# The runtime of the Goose subset `tools/goose2lean.py` translates

Trusted, with the translator: these definitions are what an index, an indexed
update, a remainder, checked arithmetic, a push, an abort, and the threads and
queues mean (goose_spec.md §6.2, §6.3, §9.3, §11.2). Goose aborts the program on
an index outside `0 ≤ i < len`, on a zero divisor, on signed overflow and an
out-of-range `as` (debug builds, which these are), and on a push past capacity;
here that is `none`, as is a failed `assert`.
-/

namespace GooseRt

/-- `a[i]`. -/
def idx {α : Type} (a : List α) (i : Int) : Option α :=
  if 0 ≤ i then a[i.toNat]? else none

/-- `a[i] = v`. -/
def setAt {α : Type} (a : List α) (i : Int) (v : α) : Option (List α) :=
  if 0 ≤ i ∧ i < a.length then some (a.set i.toNat v) else none

/-- `a % b`: Euclidean (`-7 % 3 == 2`), as Lean's; a zero divisor aborts. -/
def emod (a b : Int) : Option Int :=
  if b = 0 then none else some (a % b)

/-- A signed integer operation, or an `as`, at width `w` (§6.2, §6.3): a debug build
aborts when the result does not fit. -/
def ckI (w : Nat) (x : Int) : Option Int :=
  if -(2 ^ (w - 1) : Int) ≤ x ∧ x < 2 ^ (w - 1) then some x else none

/-- `a.push(x)` on a limited array of capacity `k` (§3.10): aborts when full. -/
def pushc {α : Type} (k : Int) (a : List α) (x : α) : Option (List α) :=
  if (a.length : Int) < k then some (a ++ [x]) else none

theorem ckI_32 {x : Int} (h : -2147483648 ≤ x ∧ x < 2147483648) : ckI 32 x = some x := by
  simp only [ckI]; rw [if_pos (by simp; omega)]

theorem ckI_64 {x : Int} (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : ckI 64 x = some x := by
  simp only [ckI]; rw [if_pos (by simp; omega)]

theorem pushc_ok {α : Type} {k : Int} {a : List α} {x : α} (h : (a.length : Int) < k) :
    pushc k a x = some (a ++ [x]) := by simp [pushc, h]

/-! ## Threads and queues (§11.2)

A thread is a machine: `prog s` is its next atomic action from control state `s`,
or `none` if that action aborts. An action is local computation up to at most one
effect. Threads share nothing but the queues, so interleaving whole actions loses
no behaviour: local steps of different threads commute.

* `qput(v)` appends `v` to the queue of its type. No `qlimit` is set, so it is
  never refused.
* `qget<T>()` blocks until the queue of `T` is non-empty, then removes its head.
* `thread_spawn(f, args)` starts `f` with copies of `args`; it runs concurrently.
* A function's return ends its thread.
* An abort outside a contained worker ends the program: `aborted`.
* `thread_wait(thread_spawn_contained(f, args))` is `false` iff `f` aborted. For
  an `f` with no effects, that is whether its body's computation is `none`:
  `contained`. The runtime's own failures (stack exhaustion, guard pages) are
  outside this model.
-/

inductive Act (σ M : Type) where
  | next (s : σ)
  | put (m : M) (s : σ)
  | get (q : Nat) (k : M → Option σ)
  | spawn (t s : σ)
  | exit

/-- `thread_wait(thread_spawn_contained(f, args))` for an effect-free `f`. -/
def contained {α : Type} (x : Option α) : Bool := x.isSome

structure Proc (σ M : Type) where
  threads : List σ
  queues : Nat → List M
  aborted : Bool

def Proc.push {σ M : Type} (p : Proc σ M) (q : Nat) (m : M) : Nat → List M :=
  fun i => if i = q then p.queues i ++ [m] else p.queues i

def Proc.pop {σ M : Type} (p : Proc σ M) (q : Nat) (rest : List M) : Nat → List M :=
  fun i => if i = q then rest else p.queues i

/-- One atomic action of one thread. -/
inductive Run {σ M : Type} (prog : σ → Option (Act σ M)) (qOf : M → Nat) : Proc σ M → Proc σ M → Prop where
  | next {p : Proc σ M} {l₁ l₂ : List σ} {s s' : σ} : p.aborted = false → p.threads = l₁ ++ s :: l₂ →
      prog s = some (.next s') → Run prog qOf p { p with threads := l₁ ++ s' :: l₂ }
  | put {p : Proc σ M} {l₁ l₂ : List σ} {s s' : σ} {m : M} : p.aborted = false → p.threads = l₁ ++ s :: l₂ →
      prog s = some (.put m s') → Run prog qOf p { p with threads := l₁ ++ s' :: l₂, queues := p.push (qOf m) m }
  | get {p : Proc σ M} {l₁ l₂ : List σ} {s s' : σ} {q : Nat} {k : M → Option σ} {m : M} {rest : List M} :
      p.aborted = false → p.threads = l₁ ++ s :: l₂ → prog s = some (.get q k) → p.queues q = m :: rest →
      k m = some s' → Run prog qOf p { p with threads := l₁ ++ s' :: l₂, queues := p.pop q rest }
  | spawn {p : Proc σ M} {l₁ l₂ : List σ} {s s' t : σ} : p.aborted = false → p.threads = l₁ ++ s :: l₂ →
      prog s = some (.spawn t s') → Run prog qOf p { p with threads := l₁ ++ s' :: l₂ ++ [t] }
  | exit {p : Proc σ M} {l₁ l₂ : List σ} {s : σ} : p.aborted = false → p.threads = l₁ ++ s :: l₂ →
      prog s = some .exit → Run prog qOf p { p with threads := l₁ ++ l₂ }
  | abort {p : Proc σ M} {l₁ l₂ : List σ} {s : σ} : p.aborted = false → p.threads = l₁ ++ s :: l₂ →
      prog s = none → Run prog qOf p { p with aborted := true }

end GooseRt
