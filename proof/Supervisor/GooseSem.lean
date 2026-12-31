/-!
# A formal semantics of the Goose subset, over the compiler's own tree

`goose --ast-json` (the patch in `tools/goose-patches/`) writes the checked
program's specializations, and the same specializations as code generation
receives them: after the optimizer (inlining, constant propagation and folding)
and bounds-check elimination. `tools/ast2lean.py` prints each as a term of `E`
below, node for node; it decides nothing. This file gives those terms their
meaning, so that a theorem about `ev` on the optimized tree is a theorem about
what the compiler emits.

Values are untyped: integers (mathematical; each operation checks its width),
booleans, tagged records (a struct is tag 0, a variant its declaration index;
fields by position), arrays, tuples (multiple returns) and references (a root
variable and a path of positions into it). The store maps variable ids to
values; ids are unique per specialization and per inlined copy, and the program
has no recursion, so one store serves every activation.

Faults are of two kinds: `abort`, which the debug build defines (a failed
check: index out of range, overflow, failed `assert`), and `ub`, which it does
not: an index or cast whose check bounds-check elimination removed (`nobc`)
and whose operand is out of range. Running out of memory is neither: `pushU`, a push onto a
growable array, always succeeds. A theorem that a function never yields `ub`
is the statement that each elision was sound.
-/

namespace GS

inductive V where
  | int (i : Int)
  | bool (b : Bool)
  | tag (t : Nat) (fs : List V)
  | arr (xs : List V)
  | tup (xs : List V)
  | ref (root : Nat) (path : List Nat)
  | unit
  deriving Inhabited, Repr

inductive Fault where
  | abort | ub | stuck
  deriving DecidableEq, Repr

abbrev Store := Nat → V

def upd (σ : Store) (k : Nat) (v : V) : Store := fun j => if j = k then v else σ j

/-- The value at `p` inside `v`: field `k` of a record, element `k` of an array. -/
def getAt : V → List Nat → Option V
  | v, [] => some v
  | .tag _ fs, k :: p => fs[k]? >>= (getAt · p)
  | .arr xs, k :: p => xs[k]? >>= (getAt · p)
  | _, _ => none

/-- `v` with the value at `p` replaced by `x`; `none` if `p` leaves `v`. -/
def setAt : V → List Nat → V → Option V
  | _, [], x => some x
  | .tag t fs, k :: p, x => match fs[k]? with
      | some c => (setAt c p x).map fun c' => .tag t (fs.set k c')
      | none => none
  | .arr xs, k :: p, x => match xs[k]? with
      | some c => (setAt c p x).map fun c' => .arr (xs.set k c')
      | none => none
  | _, _, _ => none

/-- Read through a reference. -/
def deref (σ : Store) : V → Option V
  | .ref r p => getAt (σ r) p
  | v => some v

/-- Goose's checked signed arithmetic at width `w` (0: unchecked). -/
def fits (w : Nat) (x : Int) : Bool :=
  w = 0 ∨ (-(2 ^ (w - 1) : Int) ≤ x ∧ x < 2 ^ (w - 1))

inductive Bop where
  | add | sub | mul | div | rem | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

def veq : V → V → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .tag a [], .tag b [] => a == b
  | _, _ => false

/-- A binary operation on values: `none` if ill-typed; arithmetic aborts when it does not fit. -/
def bop (op : Bop) (w : Nat) : V → V → Except Fault V
  | .int x, .int y => match op with
    | .add => if fits w (x + y) then .ok (.int (x + y)) else .error .abort
    | .sub => if fits w (x - y) then .ok (.int (x - y)) else .error .abort
    | .mul => if fits w (x * y) then .ok (.int (x * y)) else .error .abort
    | .div => if y = 0 then .error .abort       -- truncating, as Goose's `/`
        else if fits w (x.tdiv y) then .ok (.int (x.tdiv y)) else .error .abort
    | .rem => if y = 0 then .error .abort else .ok (.int (x % y))   -- Euclidean, as Goose's `%`
    | .lt => .ok (.bool (decide (x < y)))
    | .le => .ok (.bool (decide (x ≤ y)))
    | .gt => .ok (.bool (decide (x > y)))
    | .ge => .ok (.bool (decide (x ≥ y)))
    | .eq => .ok (.bool (x == y))
    | .ne => .ok (.bool (x != y))
  | a, b => match op with
    | .eq => .ok (.bool (veq a b))
    | .ne => .ok (.bool (!veq a b))
    | _ => .error .stuck

inductive Pat where
  | wild
  | tags (ts : List Nat)
  | ints (rs : List (Int × Int))
  deriving Repr

def Pat.hit : Pat → V → Bool
  | .wild, _ => true
  | .tags ts, .tag t _ => ts.contains t
  | .ints rs, .int i => rs.any fun r => decide (r.1 ≤ i ∧ i ≤ r.2)
  | _, _ => false

/-- An effect of the runtime (§11.2): a message to the queue of type `q`, the next
message from it, starting a thread on specialization `sp`, running one contained,
and waiting for a thread. Then the operating system's functions (`os.goose`): the
argument count, appending an argument to an array, and writing a file; and the
builtins that act on evaluated values: `print`, `exit`, `abort(msg)`, `str`, and
`to_bytes(a, out)` for elements laid out as `lay`, the byte width of each field. -/
inductive Fx where
  | qput (q : Nat) | qget (q : Nat) | spawn (sp : Nat) | spawnC (sp : Nat) | wait
  | argc | arg | write | print | exit | abort | str | toBytes (lay : List Nat)
  deriving DecidableEq, Repr

/-- An expression or statement of the checked tree. -/
inductive E where
  | lit (v : V)
  | var (i : Nat)
  | val (e : E)
  | fld (e : E) (k : Nat)
  | len (e : E)
  | idx (a i : E) (chk : Bool)
  | bin (op : Bop) (w : Nat) (a b : E)
  | and (a b : E)
  | or (a b : E)
  | not (a : E)
  | neg (w : Nat) (a : E)
  | cast (w : Nat) (chk : Bool) (a : E)
  | mk (t : Nat) (fs : List E)
  | addr (lv : E)
  | call (sp : Nat) (args : List E)
  | disp (k : Nat) (sps : List Nat) (args : List E)
  | blk (ss : List E) (tl : E)
  | ite (c t f : E)
  | mtch (s : E) (arms : List (Pat × Option Nat × E))
  | forA (x : Nat) (a b : E)
  | forN (x : Nat) (n b : E)
  | ret (t : Nat) (vs : List E)
  | brk
  | cont
  | decl (xs : List Nat) (init : E)
  | asg (lv rhs : E)
  | inc (w : Nat) (d : Int) (lv : E)
  | inl (sp : Nat) (b : E)
  | assert (c : E)
  | arrLit (es : List E)
  | eff (f : Fx) (args : List E)
  | push (cap : Nat) (lv x : E)
  | pushU (lv x : E)
  | clear (lv : E)
  | loopE (b : E)
  deriving Inhabited, Repr

/-- How an expression ends: with a value, or abruptly. -/
inductive Out where
  | v (x : V)
  | ret (t : Nat) (x : V)
  | brk
  | cont
  | halt
  deriving Inhabited, Repr

/-- A result: how the expression ended and the store after it, or a fault. -/
abbrev Res := Except Fault (Out × Store)

/-- Continue with the value, or pass an abrupt end or a fault on. -/
@[inline] def seqV (r : Res) (k : V → Store → Res) : Res :=
  match r with
  | .ok (.v x, σ) => k x σ
  | .ok (o, σ) => .ok (o, σ)
  | .error f => .error f

/-- An `Option` the tree's typing makes `some`: `stuck` otherwise. -/
@[inline] def need {α : Type} (o : Option α) (k : α → Res) : Res :=
  match o with
  | some a => k a
  | none => .error .stuck

@[inline] def ret1 (σ : Store) (v : V) : Res := .ok (.v v, σ)

/-- A bounds check at index `i` of an array of length `n`: kept, it aborts; elided, it is UB. -/
@[inline] def inRange (chk : Bool) (i : Int) (n : Nat) (k : Nat → Res) : Res :=
  if 0 ≤ i ∧ i < n then k i.toNat else .error (if chk then .abort else .ub)

def asInt : V → Option Int
  | .int i => some i
  | _ => none

def asBool : V → Option Bool
  | .bool b => some b
  | _ => none

def asArr : V → Option (List V)
  | .arr xs => some xs
  | _ => none

def asTag : V → Option (Nat × List V)
  | .tag t fs => some (t, fs)
  | _ => none

/-- Bind the declared variables: one, or the components of a tuple. -/
def bindAll (σ : Store) : List Nat → V → Option Store
  | [x], v => some (upd σ x v)
  | xs, .tup vs => if xs.length = vs.length then
      some ((xs.zip vs).foldl (fun σ (x, v) => upd σ x v) σ) else none
  | _, _ => none

/-- A specialization call: given its arguments and the store, its result. -/
abbrev Calls := Nat → List V → Store → Except Fault (Out × Store)

/-- A `for` loop: the body's meaning, run on each element in turn until a `break`
or a `return`. -/
def loop (body : V → Store → Res) : List V → Store → Res
  | [], σ => ret1 σ .unit
  | v :: vs, σ =>
      match body v σ with
      | .ok (.brk, σ) => ret1 σ .unit
      | .ok (.ret t r, σ) => .ok (.ret t r, σ)
      | .ok (.halt, σ) => .ok (.halt, σ)
      | .ok (_, σ) => loop body vs σ
      | .error f => .error f

/-- The indices `0, …, k-1` a counted `for` visits. -/
def iota (k : Int) : List Int := (List.range k.toNat).map Int.ofNat

theorem mem_iota {k x : Int} : x ∈ iota k ↔ 0 ≤ x ∧ x < k := by
  simp only [iota, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; simp only [Int.ofNat_eq_natCast]; omega
  · intro h; exact ⟨x.toNat, by omega, by simp only [Int.ofNat_eq_natCast]; omega⟩

/-! ## Effects

A thread's effects are observed, not performed. The store holds its log of requests
(`LOG`), the messages its `qget`s receive (`ORC`, an oracle), how many more effects it
may perform (`BUDGET`), and the iteration bound of an unbounded `loop` (`FUEL`). An
effect with no budget left, or a `qget` with the oracle exhausted, logs its request
and ends the run with `halt`: the request is the thread's next action. So the run
with the first `k` answers and budget `k` names the thread's `k+1`-th action, which is
what `GooseRt.Run` observes of a thread. Running a contained worker and waiting for it
are local: the worker has no effects. -/

abbrev LOG : Nat := 2000000
abbrev ORC : Nat := 2000001
abbrev FUEL : Nat := 2000002
abbrev BUDGET : Nat := 2000003
/-- The process's arguments, each an array of bytes; and the operating system's answers
to the requests it answers (waiting for a thread, writing a file), in order. -/
abbrev ARGV : Nat := 2000004
abbrev ANS : Nat := 2000005

/-- The requests a thread logs. -/
def rqPut (q : Nat) (v : V) : V := .tag 0 [.int q, v]
def rqSpawn (sp : Nat) (vs : List V) : V := .tag 1 [.int sp, .tup vs]
def rqGet (q : Nat) : V := .tag 2 [.int q]
def rqJoin (id : Int) : V := .tag 3 [.int id]
def rqWrite (path data : V) : V := .tag 4 [path, data]
def rqPrint (vs : List V) : V := .tag 5 [.tup vs]
def rqExit (code : V) : V := .tag 6 [code]

/-! ## Serialization (`to_bytes`)

An array's image is a ULEB128 byte count, then its element region: each element's
fields in order, each little-endian two's complement at its width. The tool prints a
layout only for elements whose fields are all integers of one width, which C lays out
without padding. Bytes are integers in `[0, 256)`. -/

def uleb (n : Nat) : List V :=
  if n < 128 then [.int n] else .int (n % 128 + 128) :: uleb (n / 128)
decreasing_by omega

/-- `x` as `w` bytes, least significant first. -/
def le : Nat → Int → List V
  | 0, _ => []
  | w + 1, x => .int (x % 256) :: le w (x / 256)

def fieldBytes : List Nat → List V → Option (List V)
  | [], [] => some []
  | w :: ws, .int x :: fs => (fieldBytes ws fs).map (le w x ++ ·)
  | _, _ => none

def elemBytes (lay : List Nat) : V → Option (List V)
  | .int x => fieldBytes lay [.int x]
  | .tag _ fs => fieldBytes lay fs
  | _ => none

def region (lay : List Nat) : List V → Option (List V)
  | [] => some []
  | x :: xs => (elemBytes lay x).bind fun a => (region lay xs).map (a ++ ·)

def image (lay : List Nat) (xs : List V) : Option (List V) :=
  (region lay xs).map fun r => uleb r.length ++ r

def logs (σ : Store) (r : V) : Store :=
  upd σ LOG (match σ LOG with | .arr xs => .arr (xs ++ [r]) | _ => .arr [r])

/-- `loop { b }`, at most `n` iterations. -/
def loopF (body : Store → Res) : Nat → Store → Res
  | 0, σ => .ok (.halt, σ)
  | n + 1, σ =>
      match body σ with
      | .ok (.brk, σ) => ret1 σ .unit
      | .ok (.ret t r, σ) => .ok (.ret t r, σ)
      | .ok (.halt, σ) => .ok (.halt, σ)
      | .ok (_, σ) => loopF body n σ
      | .error f => .error f

/-- Perform a request: log it and spend one unit of budget; with none left, it is the
next action. -/
def perform (σ : Store) (r : V) (k : Store → Res) : Res :=
  match σ BUDGET with
  | .int b => if 0 < b then k (upd (logs σ r) BUDGET (.int (b - 1))) else .ok (.halt, logs σ r)
  | _ => .ok (.halt, logs σ r)

/-- A request the operating system answers: performed, then its answer, the next of `ANS`. -/
def answer (σ : Store) (r : V) : Res :=
  match σ ANS with
  | .arr (a :: rest) => perform σ r fun σ => ret1 (upd σ ANS (.arr rest)) a
  | _ => .ok (.halt, logs σ r)

/-- Append `bs` to the array at place `(r, p)`. -/
def append (σ : Store) (r : Nat) (p : List Nat) (bs : List V) : Res :=
  need (getAt (σ r) p >>= asArr) fun xs => need (setAt (σ r) p (.arr (xs ++ bs))) fun v => ret1 (upd σ r v) .unit

/-- Argument `i`, if there is one. -/
def argAt (σ : Store) (i : Int) : List V :=
  match σ ARGV with
  | .arr as => if 0 ≤ i then (match as[i.toNat]? with | some (.arr a) => a | _ => []) else []
  | _ => []

/-- An effect, on its evaluated arguments. Text is not modelled: `print` logs its argument
values, and `abort`'s message (built by `str`) is not observed. -/
def effect (c : Calls) : Fx → List V → Store → Res
  | .qput q, [v], σ => need (deref σ v) fun v => perform σ (rqPut q v) fun σ => ret1 σ (.bool true)
  | .qget q, [], σ => match σ ORC with
      | .arr (m :: rest) => perform σ (rqGet q) fun σ => ret1 (upd σ ORC (.arr rest)) m
      | _ => .ok (.halt, logs σ (rqGet q))
  | .spawn sp, vs, σ => perform σ (rqSpawn sp vs) fun σ => ret1 σ (.int 0)
  | .spawnC sp, vs, σ => match c sp vs σ with
      | .ok (.v _, _) => ret1 σ (.bool true)
      | .ok _ => .error .stuck
      | .error .abort => ret1 σ (.bool false)
      | .error f => .error f
  | .wait, [.bool b], σ => ret1 σ (.bool b)
  | .wait, [.int i], σ => answer σ (rqJoin i)
  | .argc, [], σ => need (asArr (σ ARGV)) fun as => ret1 σ (.int as.length)
  | .arg, [.int i, .ref r p], σ => append σ r p (argAt σ i)
  | .write, [path, data], σ => answer σ (rqWrite path data)
  | .print, vs, σ => perform σ (rqPrint vs) fun σ => ret1 σ .unit
  | .exit, [code], σ => .ok (.halt, logs σ (rqExit code))
  | .abort, [_], _ => .error .abort
  | .str, vs, σ => ret1 σ (.tup vs)
  | .toBytes lay, [a, .ref r p], σ => need (deref σ a >>= asArr) fun xs => need (image lay xs) (append σ r p)
  | _, _, _ => .error .stuck

/-- A call's result, where its caller continues: its value, or a halt passed on. -/
def ret (_ : Calls) : Except Fault (Out × Store) → Res
  | .ok (.v x, σ) => ret1 σ x
  | .ok (.halt, σ) => .ok (.halt, σ)
  | .ok _ => .error .stuck
  | .error f => .error f

mutual
/-- The meaning of an expression, given the meaning of calls. -/
def ev (c : Calls) : E → Store → Res
  | .lit v, σ => ret1 σ v
  | .var i, σ => ret1 σ (σ i)
  | .val e, σ => seqV (ev c e σ) fun v σ => need (deref σ v) (ret1 σ)
  | .fld e k, σ => seqV (ev c e σ) fun v σ =>
      need (deref σ v >>= asTag) fun (_, fs) => need fs[k]? (ret1 σ)
  | .len e, σ => seqV (ev c e σ) fun v σ =>
      need (deref σ v >>= asArr) fun xs => ret1 σ (.int xs.length)
  | .idx a i chk, σ => seqV (ev c a σ) fun av σ => seqV (ev c i σ) fun iv σ =>
      need (deref σ av >>= asArr) fun xs => need (deref σ iv >>= asInt) fun n =>
        inRange chk n xs.length fun n => need xs[n]? (ret1 σ)
  | .bin op w a b, σ => seqV (ev c a σ) fun x σ => seqV (ev c b σ) fun y σ =>
      need (deref σ x) fun x => need (deref σ y) fun y =>
        match bop op w x y with
        | .ok r => ret1 σ r
        | .error f => .error f
  | .and a b, σ => seqV (ev c a σ) fun x σ => need (asBool x) fun x =>
      if x then ev c b σ else ret1 σ (.bool false)
  | .or a b, σ => seqV (ev c a σ) fun x σ => need (asBool x) fun x =>
      if x then ret1 σ (.bool true) else ev c b σ
  | .not a, σ => seqV (ev c a σ) fun x σ => need (asBool x) fun x => ret1 σ (.bool !x)
  | .neg w a, σ => seqV (ev c a σ) fun x σ => need (deref σ x >>= asInt) fun i =>
      if fits w (-i) then ret1 σ (.int (-i)) else .error .abort
  | .cast w chk a, σ => seqV (ev c a σ) fun x σ => need (deref σ x >>= asInt) fun i =>
      if fits w i then ret1 σ (.int i) else .error (if chk then .abort else .ub)
  | .mk t fs, σ => seqL c fs σ fun vs σ => ret1 σ (.tag t vs)
  | .addr lv, σ => seqP c lv σ fun r p σ => ret1 σ (.ref r p)
  | .call sp args, σ => seqL c args σ fun vs σ => ret c (c sp vs σ)
  | .disp k sps args, σ => seqL c args σ fun vs σ =>
      need (deref σ (vs.getD k .unit) >>= asTag) fun (t, _) => need sps[t]? fun sp => ret c (c sp vs σ)
  | .blk ss tl, σ => seqS c ss σ (ev c tl)
  | .ite cd t f, σ => seqV (ev c cd σ) fun x σ => need (asBool x) fun x =>
      if x then ev c t σ else ev c f σ
  | .mtch s arms, σ => seqV (ev c s σ) fun x σ => need (deref σ x) fun x => arm c x arms σ
  | .forA x a b, σ => seqV (ev c a σ) fun av σ => need (deref σ av >>= asArr) fun xs =>
      loop (fun v σ => ev c b (upd σ x v)) xs σ
  | .forN x n b, σ => seqV (ev c n σ) fun nv σ => need (deref σ nv >>= asInt) fun k =>
      loop (fun v σ => ev c b (upd σ x v)) ((iota k).map V.int) σ
  | .ret t vs, σ => seqL c vs σ fun xs σ =>
      .ok (.ret t (match xs with | [x] => x | xs => .tup xs), σ)
  | .brk, σ => .ok (.brk, σ)
  | .cont, σ => .ok (.cont, σ)
  | .decl xs init, σ => seqV (ev c init σ) fun v σ => need (bindAll σ xs v) fun σ => ret1 σ .unit
  | .asg lv rhs, σ => seqV (ev c rhs σ) fun x σ => seqP c lv σ fun r p σ =>
      need (setAt (σ r) p x) fun v => ret1 (upd σ r v) .unit
  | .inc w d lv, σ => seqP c lv σ fun r p σ =>
      need (getAt (σ r) p >>= asInt) fun i =>
        if fits w (i + d) then need (setAt (σ r) p (.int (i + d))) fun v => ret1 (upd σ r v) .unit
        else .error .abort
  | .inl sp b, σ =>
      match ev c b σ with
      | .ok (.ret t x, σ) => if t = sp then ret1 σ x else .ok (.ret t x, σ)
      | r => r
  | .assert cd, σ => seqV (ev c cd σ) fun x σ => need (asBool x) fun x =>
      if x then ret1 σ .unit else .error .abort
  | .arrLit es, σ => seqL c es σ fun vs σ => ret1 σ (.arr vs)
  | .eff f args, σ => seqL c args σ fun vs σ => effect c f vs σ
  | .push cap lv x, σ => seqP c lv σ fun r p σ => seqV (ev c x σ) fun xv σ => need (deref σ xv) fun xv =>
      need (getAt (σ r) p >>= asArr) fun xs =>
        if xs.length < cap then need (setAt (σ r) p (.arr (xs ++ [xv]))) fun v => ret1 (upd σ r v) .unit
        else .error .abort
  | .pushU lv x, σ => seqP c lv σ fun r p σ => seqV (ev c x σ) fun xv σ => need (deref σ xv) fun xv =>
      need (getAt (σ r) p >>= asArr) fun xs =>
        need (setAt (σ r) p (.arr (xs ++ [xv]))) fun v => ret1 (upd σ r v) .unit
  | .clear lv, σ => seqP c lv σ fun r p σ =>
      need (getAt (σ r) p >>= asArr) fun _ => need (setAt (σ r) p (.arr [])) fun v => ret1 (upd σ r v) .unit
  | .loopE b, σ => need (asInt (σ FUEL)) fun n => loopF (ev c b) n.toNat σ

/-- Evaluate a list left to right; `k` receives the values (a reference stays one:
where a value is wanted, the tree says `val`). -/
def seqL (c : Calls) : List E → Store → (List V → Store → Res) → Res
  | [], σ, k => k [] σ
  | e :: es, σ, k => seqV (ev c e σ) fun x σ => seqL c es σ fun xs σ => k (x :: xs) σ

/-- Statements in order, then the tail. -/
def seqS (c : Calls) : List E → Store → (Store → Res) → Res
  | [], σ, k => k σ
  | s :: ss, σ, k => seqV (ev c s σ) fun _ σ => seqS c ss σ k

/-- The place an lvalue names: a root variable and a path. -/
def seqP (c : Calls) : E → Store → (Nat → List Nat → Store → Res) → Res
  | .var i, σ, k => match σ i with
      | .ref r p => k r p σ
      | _ => k i [] σ
  | .fld e f, σ, k => seqP c e σ fun r p σ => k r (p ++ [f]) σ
  | .idx a i chk, σ, k => seqP c a σ fun r p σ => seqV (ev c i σ) fun iv σ =>
      need (getAt (σ r) p >>= asArr) fun xs => need (deref σ iv >>= asInt) fun n =>
        inRange chk n xs.length fun n => k r (p ++ [n]) σ
  | _, _, _ => .error .stuck

def arm (c : Calls) (x : V) : List (Pat × Option Nat × E) → Store → Res
  | [], _ => .error .stuck
  | (pt, b, body) :: rest, σ =>
      if pt.hit x then ev c body (match b with | some i => upd σ i x | none => σ)
      else arm c x rest σ

end

/-- A program: each specialization's parameters and body. -/
abbrev Prog := Nat → Option (List Nat × E)

/-- The value a call binds its parameters from: one argument, or the tuple of them. -/
def argv : List V → V
  | [v] => v
  | vs => .tup vs

/-- The calls of a program, with `n` levels of call depth (it has no recursion). -/
def calls (P : Prog) : Nat → Calls
  | 0 => fun _ _ _ => .error .stuck
  | n + 1 => fun sp vs σ =>
      match P sp with
      | none => .error .stuck
      | some (ps, body) =>
        match bindAll σ ps (argv vs) with
        | none => .error .stuck
        | some σ =>
          match ev (calls P n) body σ with
          | .ok (.v x, σ) => .ok (.v x, σ)
          | .ok (.ret t x, σ) => if t = sp then .ok (.v x, σ) else .error .stuck
          | .ok (.halt, σ) => .ok (.halt, σ)
          | .ok _ => .error .stuck
          | .error f => .error f

end GS
