/-
spruce-trace-v1 for the Lean model: the same steps.bin in and trace.bin out as
the Goose `mbt` driver, so the existing Quint replay validates the proved
`apply` exactly as it validates the implementation.
  frame := uleb(len) ++ payload
  file  := frame(meta: MAGIC VERSION W J) ++ frame(steps: kind w job ok …) ++ frame(states)
-/
import Supervisor.Model

namespace Supervisor.Wire

def MAGIC : Int := 0x31545053
def VERSION : Int := 1
def PROBE : Int := 8

/-- Little-endian two's-complement i32. -/
def getI32 (b : ByteArray) (i : Nat) : Int :=
  let u := (List.range 4).foldl (fun acc k => acc + (b.get! (i + k)).toNat <<< (8 * k)) 0
  if u ≥ 2 ^ 31 then (u : Int) - 2 ^ 32 else u

def putI32 (out : ByteArray) (x : Int) : ByteArray :=
  let u := (x % 2 ^ 32).toNat
  (List.range 4).foldl (fun o k => o.push (UInt8.ofNat ((u >>> (8 * k)) % 256))) out

def i32s (b : ByteArray) : Except String (List Int) :=
  if b.size % 4 ≠ 0 then .error "i32 image length not a multiple of 4"
  else .ok ((List.range (b.size / 4)).map (getI32 b <| 4 * ·))

/-- One frame starting at `pos`: (payload, end). -/
partial def unframe (b : ByteArray) (pos : Nat) : Except String (ByteArray × Nat) :=
  let rec go (i n shift : Nat) : Except String (ByteArray × Nat) :=
    if h : i < b.size then
      let x := b.get i
      let n := n ||| ((x.toNat &&& 0x7F) <<< shift)
      if x.toNat &&& 0x80 = 0 then
        if i + 1 + n ≤ b.size then .ok (b.extract (i + 1) (i + 1 + n), i + 1 + n)
        else .error "truncated frame"
      else go (i + 1) n (shift + 7)
    else .error "unterminated length"
  go pos 0 0

def uleb (n : Nat) : ByteArray :=
  if n < 0x80 then ByteArray.empty.push (UInt8.ofNat n)
  else (ByteArray.empty.push (UInt8.ofNat (n % 0x80 + 0x80))) ++ uleb (n / 0x80)
decreasing_by omega

def frame (payload : ByteArray) : ByteArray := uleb payload.size ++ payload

def ints (xs : List Int) : ByteArray := xs.foldl putI32 ByteArray.empty

/-- A wire record as a model event; `none` for unknown kinds and negative ids,
which the model has no event for and therefore refuses. -/
def toEv (kind w job : Int) : Option Ev :=
  match kind, w.toNat?, job.toNat? with
  | 0, _, some j => some (.submit j)
  | 1, some w, some j => some (.take w j)
  | 2, some w, some j => some (.complete w j)
  | 3, some w, _ => some (.crash w)
  | 4, some w, _ => some (.restart w)
  | _, _, _ => none
where Int.toNat? (x : Int) : Option Nat := if x < 0 then none else some x.toNat

/-- α: crashes, restarts, a slot code per worker, a job code per job. -/
def alpha (s : State) : List Int :=
  let slotCode : Slot → Int | .idle => -1 | .down => -2 | .busy j => j
  let jobCode (j : Nat) : Int :=
    if s.done j then 3 else if s.ready j then 1 else if s.submitted j then 2 else 0
  [(s.crashes : Int), (s.restarts : Int)] ++ (List.range s.W).map (slotCode ∘ s.slot)
    ++ (List.range s.J).map jobCode

/-- A committed step changes the state iff accepted; a probe never does. -/
def step (s : State) (kind w job : Int) : State × Bool :=
  let try_ (k : Int) := (toEv k w job).bind (apply · s)
  if kind ≥ PROBE then (s, (try_ (kind - PROBE)).isSome)
  else match try_ kind with
    | some t => (t, true)
    | none => (s, false)

/-- Replay `steps.bin`: the trace image and the number of refused committed steps. -/
def replay (file : ByteArray) : Except String (ByteArray × Nat) := do
  let (hdr, p) ← unframe file 0
  let m ← i32s hdr
  let [magic, version, W, J] := m | throw "bad header"
  unless magic = MAGIC ∧ version = VERSION ∧ 0 ≤ W ∧ 0 ≤ J do throw "bad header"
  let (raw, _) ← unframe file p
  let xs ← i32s raw
  unless xs.length % 4 = 0 do throw "steps image length not a multiple of the record size"
  let recs := (List.range (xs.length / 4)).map fun i => (xs.drop (4 * i)).take 3
  let s0 := init W.toNat J.toNat
  let (_, out, states, refused) := recs.foldl
    (fun (s, out, states, refused) r =>
      match r with
      | [kind, w, job] =>
        let (t, ok) := step s kind w job
        (t, out ++ [kind, w, job, if ok then 1 else 0], states ++ alpha t,
          refused + (if !ok && kind < PROBE then 1 else 0))
      | _ => (s, out, states, refused))
    (s0, ([] : List Int), alpha s0, 0)
  return (frame (ints m) ++ frame (ints out) ++ frame (ints states), refused)

end Supervisor.Wire
