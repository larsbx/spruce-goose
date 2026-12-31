import Supervisor.OptArgs
import Supervisor.Wire

/-!
# `main`'s trace file is the checker's format

`OptArgs.main_runs` shows `main` asks to write `traceBytes`, built as `to_bytes` builds it
(`GooseSem.image`). Here those bytes are the bytes of the file the trace checker reads, and
the Lean model writes (`Supervisor.Wire.replay`): `frame(ints meta) ++ frame(ints steps) ++ frame(ints states)`,
built with `ByteArray`, `putI32` and `Supervisor.Wire.uleb`.
-/

namespace OptWire
open GS Threads OptMain OptArgs

set_option linter.unusedSimpArgs false

/-- A byte array as the store holds bytes. -/
def bytesOf (b : ByteArray) : List V := b.data.toList.map fun u => .int u.toNat

theorem bytesOf_append (a b : ByteArray) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf, ByteArray.data_append]

theorem bytesOf_push (a : ByteArray) (u : UInt8) : bytesOf (a.push u) = bytesOf a ++ [.int u.toNat] := by
  simp [bytesOf, ByteArray.data_push]

theorem bytesOf_empty : bytesOf ByteArray.empty = [] := rfl

theorem bytesOf_length (b : ByteArray) : (bytesOf b).length = b.size := by simp [bytesOf]

theorem uleb_eq (n : Nat) : bytesOf (Supervisor.Wire.uleb n) = GS.uleb n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Supervisor.Wire.uleb, GS.uleb]
    by_cases h : n < 128
    · simp only [show n < 0x80 from h, h, ite_true, bytesOf_push, bytesOf_empty, List.nil_append]
      simp; omega
    · simp only [show ¬n < 0x80 from h, h, ite_false, bytesOf_append, bytesOf_push, bytesOf_empty,
        List.nil_append, ih (n / 0x80) (by omega)]
      simp; omega

/-- `putI32` appends `x`'s four little-endian two's-complement bytes: `le 4 x`. -/
theorem putI32_eq (out : ByteArray) (x : Int) : bytesOf (Supervisor.Wire.putI32 out x) = bytesOf out ++ GS.le 4 x := by
  simp only [Supervisor.Wire.putI32, List.range, List.range.loop, List.foldl, bytesOf_push, GS.le, List.append_assoc,
    List.singleton_append, Nat.shiftRight_eq_div_pow]
  simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem ints_eq (xs : List Int) (out : ByteArray) :
    bytesOf (xs.foldl Supervisor.Wire.putI32 out) = bytesOf out ++ xs.flatMap (GS.le 4) := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, putI32_eq]

theorem region_ints (xs : List Int) : region [4] (xs.map .int) = some (xs.flatMap (GS.le 4)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [region, elemBytes, fieldBytes, ih]

/-- The steps as the checker reads them: four integers each. -/
def stepInts (O : List Logged) : List Int :=
  (O.filter fun m => m.ev.kind ≠ INIT).flatMap fun m => [m.ev.kind, m.ev.w, m.ev.job, if m.ok then 1 else 0]

def stateInts (O : List Logged) : List Int := O.flatMap (·.v)

theorem region_steps (O : List Logged) : region [4, 4, 4, 4] (stepsV O) = some ((stepInts O).flatMap (GS.le 4)) := by
  simp only [stepsV, stepInts]
  generalize O.filter _ = L
  induction L with
  | nil => rfl
  | cons m L ih => simp [region, elemBytes, fieldBytes, stepV, ih]

theorem frame_eq (b : ByteArray) : bytesOf (Supervisor.Wire.frame b) = GS.uleb (bytesOf b).length ++ bytesOf b := by
  simp [Supervisor.Wire.frame, bytesOf_append, uleb_eq, bytesOf_length]

theorem ints_bytes (xs : List Int) : bytesOf (Supervisor.Wire.ints xs) = xs.flatMap (GS.le 4) := by
  simp [Supervisor.Wire.ints, ints_eq, bytesOf_empty]

theorem statesV_eq (O : List Logged) : statesV O = (stateInts O).map .int := by
  simp [statesV, stateInts, List.map_flatMap]

/-- **The trace file**: what `main` writes is the checker's file, header, steps and states. -/
theorem trace_wire (nw nj : Int) (O : List Logged) :
    traceBytes nw nj (stepsV O) (statesV O) = some (bytesOf
      (Supervisor.Wire.frame (Supervisor.Wire.ints [Supervisor.Wire.MAGIC, Supervisor.Wire.VERSION, nw, nj]) ++ Supervisor.Wire.frame (Supervisor.Wire.ints (stepInts O)) ++
        Supervisor.Wire.frame (Supervisor.Wire.ints (stateInts O)))) := by
  have hm : metaV nw nj = [Supervisor.Wire.MAGIC, Supervisor.Wire.VERSION, nw, nj].map .int := rfl
  simp only [traceBytes, image]
  rw [hm, region_ints, region_steps, statesV_eq, region_ints]
  simp [bytesOf_append, frame_eq, ints_bytes]

/-- The checker's trace file: header, steps, states, each framed. -/
def traceFile (nw nj : Int) (steps states : List Int) : ByteArray :=
  Supervisor.Wire.frame (Supervisor.Wire.ints [Supervisor.Wire.MAGIC, Supervisor.Wire.VERSION, nw, nj]) ++
    Supervisor.Wire.frame (Supervisor.Wire.ints steps) ++ Supervisor.Wire.frame (Supervisor.Wire.ints states)

/-- **`main` writes the checker's file**: `main_runs`, with the bytes it asks to write being
`traceFile` of its steps and states. -/
theorem main_file (n : Nat) {a0 a1 a2 a3 path : List Int} {nw pm : Int} {J : Nat} {O : List Logged} {e : Logged}
    {aj : V} {w : Bool} {F : Nat} (y : Nat) (h1 : Arg F a1) (h2 : Arg F a2) (h3 : Arg F a3)
    (p1 : pint a1 = some nw) (p2 : pint a2 = some (J : Int)) (p3 : pint a3 = some pm) (hJ : J < 2147483648)
    (fw : fits 32 nw) (hok : ∀ m ∈ O, m.ok = true) (hk : ∀ m ∈ O, m.ev.kind ≠ END) (he : e.ev.kind = END)
    (hF : O.length < F) :
    ∃ σ', ev (calls CoreOpt.prog (n + 1)) CoreOpt.main_whole.2
        (σw [a0, a1, a2, a3, path] [aj, .bool w] (O ++ [e]) (J + 1 + (O.length + 1) + (3 + y)) F) =
        (if w then .ok (.v .unit, σ') else .ok (.halt, σ')) ∧
      σ' LOG = .arr (reqs nw J pm ++ List.replicate (O.length + 1) (rqGet 1) ++
        report path (bytesOf (traceFile nw J (stepInts O) (stateInts O))) (stepsV O).length w) := by
  obtain ⟨bs, σ', hb, he', hl⟩ := main_runs n y h1 h2 h3 p1 p2 p3 hJ fw hok hk he hF (a0 := a0) (path := path)
    (aj := aj) (w := w)
  rw [trace_wire, Option.some.injEq] at hb
  refine ⟨σ', he', ?_⟩
  rw [hl, ← hb, traceFile, bytesOf_append, bytesOf_append]

end OptWire
