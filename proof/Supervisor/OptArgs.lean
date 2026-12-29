import Supervisor.OptMain

/-!
# The rest of the optimized `main`: its arguments and the trace file

`tools/ast2lean.py --whole=main` prints `main` entire (`CoreOpt.main_whole`). It contains
the terms of the segment `OptMain.lean` proves (`CoreOpt.sp6.2`, `CoreOpt.sp0_b0`), and
calls the standard library's `parse_int` (`CoreOpt.sp4`). This file proves what that
segment's surroundings do:

* `parse_ev`: `parse_int(s)` returns `pint s`: an optional sign, then one or more decimal
  digits whose value is an `i64`; `(0, false)` for anything else;
* `main_usage`, `main_badarg`: with other than four arguments `main` prints its usage and
  exits 2; with one of the first three not an integer, it aborts;
* `main_whole`: otherwise it runs the segment with the parsed numbers, waits for the
  supervisor, writes `spruce-trace-v1` (the meta, steps and states images, each framed by
  its byte count) to the path in its fourth argument, prints a summary, and exits 1 only if
  the write failed (or a step was refused, which `OptMain.main_done` excludes).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace OptArgs
open GS GooseRt Threads OptThreads OptMain

@[simp] theorem upd_same (σ : Store) (x : Nat) (v : V) : GS.upd σ x v x = v := by simp [GS.upd]
@[simp] theorem upd_other (σ : Store) {x y : Nat} (v : V) (h : y ≠ x) : GS.upd σ x v y = σ y := by
  simp [GS.upd, h]

/-- `fits` is kept folded in the proofs below: unfolded, the kernel re-derives the bounds of
an `i64` by evaluation. -/
theorem fits64 {x : Int} : fits 64 x ↔ -9223372036854775808 ≤ x ∧ x < 9223372036854775808 := by
  simp [fits]

/-! ## `parse_int`, base 10 -/

def dig (c : Int) : Bool := 48 ≤ c ∧ c ≤ 57

/-- Decimal digits' value, most significant first, after `a`. -/
def dv : Int → List Int → Int
  | a, [] => a
  | a, c :: ds => dv (10 * a + (c - 48)) ds

/-- The sign, then the rest. -/
def sign : List Int → Bool × List Int
  | 45 :: ds => (true, ds)
  | 43 :: ds => (false, ds)
  | ds => (false, ds)

/-- What `parse_int(s)` accepts, and its value: an optional `-` or `+`, then one or more
decimal digits, the value an `i64`. -/
def pint (s : List Int) : Option Int :=
  let r := if (sign s).1 then -dv 0 (sign s).2 else dv 0 (sign s).2
  if (sign s).2 ≠ [] ∧ (sign s).2.all dig ∧ fits 64 r then some r else none

/-- `parse_int`'s two results. -/
def res : Option Int → V
  | some r => .tup [.int r, .bool true]
  | none => .tup [.int 0, .bool false]

/-- The loop's accumulator: the digits' value, negated (so that `i64.min` fits). -/
def acc : Int → List Int → Int
  | v, [] => v
  | v, c :: ds => acc (10 * v - (c - 48)) ds

theorem acc_neg (a : Int) (ds : List Int) : acc (-a) ds = -dv a ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons c ds ih => simp only [acc, dv]; rw [← ih]; congr 1; omega

theorem acc_le {v : Int} {ds : List Int} (hd : ds.all dig) (hv : v ≤ 0) : acc v ds ≤ v := by
  induction ds generalizing v with
  | nil => simp [acc]
  | cons c ds ih =>
    simp only [List.all_cons, Bool.and_eq_true, dig, decide_eq_true_eq] at hd
    have := ih hd.2 (v := 10 * v - (c - 48)) (by omega)
    simp only [acc]; omega

/-- `parse_int`'s variables, at the head of its loop. -/
structure PI (s : List Int) (i v : Int) (σ : Store) : Prop where
  arr : σ 700 = .arr (s.map .int)
  base : σ 701 = .int 10
  idx : σ 702 = .int i
  acc : σ 704 = .int v

/-- What one iteration leaves alone. -/
def Keeps (σ σ' : Store) : Prop := ∀ j, (j < 702 ∨ j = 703 ∨ 709 < j) → σ' j = σ j

theorem keeps_refl {σ : Store} : Keeps σ σ := fun _ _ => rfl

theorem keeps_upd {σ σ' : Store} {k : Nat} {x : V} (h : Keeps σ σ') (hk : k = 702 ∨ (704 ≤ k ∧ k ≤ 709)) :
    Keeps σ (GS.upd σ' k x) := fun j hj => by rw [upd_other _ _ (by omega)]; exact h j hj

/-- `Keeps σ σ'` of a chain of updates of the loop's own variables. -/
local macro "keeps" : tactic =>
  `(tactic| repeat (first | exact keeps_refl | refine keeps_upd ?_ (by omega)))

theorem tdiv10 {e : Int} (h0 : 0 ≤ e) (h9 : e ≤ 9) :
    (-9223372036854775808 + e).tdiv 10 = -((9223372036854775808 - e) / 10) := by
  rw [show (-9223372036854775808 + e) = -(9223372036854775808 - e) by omega, Int.neg_tdiv,
    Int.tdiv_eq_ediv_of_nonneg (by omega)]

section iter
variable {c : Calls} {s : List Int} {i v d : Int} {σ : Store}

/-- No byte left: `break`. -/
theorem it_end (h : PI s i v σ) (hi : ¬i < s.length) : ev c CoreOpt.sp4_b0 σ = .ok (.brk, σ) := by
  simp [CoreOpt.sp4_b0, ev, seqV, need, ret1, deref, asArr, asInt, asBool, bop, h.arr, h.idx, hi]

/-- A digit, and the value still an `i64`: the next byte. -/
theorem it_ok (h : PI s i v σ) (hi0 : 0 ≤ i) (hi : s[i.toNat]? = some d) (hd : dig d) (hv : v ≤ 0)
    (hl : s.length < 2 ^ 62) (hov : -9223372036854775808 ≤ 10 * v - (d - 48)) :
    ∃ σ', ev c CoreOpt.sp4_b0 σ = .ok (.v .unit, σ') ∧ PI s (i + 1) (10 * v - (d - 48)) σ' ∧ Keeps σ σ' := by
  obtain ⟨hil, hsi⟩ := List.getElem?_eq_some_iff.1 hi
  simp only [dig, decide_eq_true_eq] at hd
  have f1 : fits 64 d := fits64.2 (by omega)
  have f4 : fits 64 (d - 48) := fits64.2 (by omega)
  have f7 : fits 64 (-9223372036854775808 + (d - 48)) := fits64.2 (by omega)
  have f8 : fits 64 (-((9223372036854775808 - (d - 48)) / 10)) := fits64.2 (by omega)
  have f9 : ¬(v < -((9223372036854775808 - (d - 48)) / 10)) := by omega
  have f10 : fits 64 (v * 10) := fits64.2 (by omega)
  have f11 : fits 64 (v * 10 - (d - 48)) := fits64.2 (by omega)
  have f12 : fits 64 (i + 1) := fits64.2 (by omega)
  have f2 : ¬(97 ≤ d) := by omega
  have f3 : ¬(65 ≤ d) := by omega
  have f5 : ¬(10 ≤ d - 48) := by omega
  have f6 : ¬(d - 48 < 0) := by omega
  have f13 : i < s.length := by omega
  have hq := tdiv10 (e := d - 48) (by omega) (by omega)
  refine ⟨?w, ?heq, ?hpi, ?hk⟩
  case heq =>
    simp (disch := decide) [hq, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hi0, hd.1, hd.2,
      CoreOpt.sp4_b0, ev, seqS, seqL, seqV, seqP, need, ret1, deref, asArr, asInt, asBool, bop, inRange, bindAll,
      getAt, GS.setAt, h.arr, h.base, h.idx, h.acc, hil, hsi, hi]
    exact rfl
  case hpi =>
    exact ⟨by simp (disch := decide) [h.arr], by simp (disch := decide) [h.base], by simp (disch := decide),
      by simp (disch := decide); omega⟩
  case hk => keeps

/-- A digit, but the value no longer an `i64`: `(0, false)`. -/
theorem it_ovf (h : PI s i v σ) (hi0 : 0 ≤ i) (hi : s[i.toNat]? = some d) (hd : dig d) (hv : v ≤ 0)
    (hov : 10 * v - (d - 48) < -9223372036854775808) :
    ∃ σ', ev c CoreOpt.sp4_b0 σ = .ok (.ret 4 (res none), σ') ∧ Keeps σ σ' := by
  obtain ⟨hil, hsi⟩ := List.getElem?_eq_some_iff.1 hi
  simp only [dig, decide_eq_true_eq] at hd
  have f1 : fits 64 d := fits64.2 (by omega)
  have f4 : fits 64 (d - 48) := fits64.2 (by omega)
  have f7 : fits 64 (-9223372036854775808 + (d - 48)) := fits64.2 (by omega)
  have f8 : fits 64 (-((9223372036854775808 - (d - 48)) / 10)) := fits64.2 (by omega)
  have f9 : v < -((9223372036854775808 - (d - 48)) / 10) := by omega
  have f2 : ¬(97 ≤ d) := by omega
  have f3 : ¬(65 ≤ d) := by omega
  have f5 : ¬(10 ≤ d - 48) := by omega
  have f6 : ¬(d - 48 < 0) := by omega
  have f13 : i < s.length := by omega
  have hq := tdiv10 (e := d - 48) (by omega) (by omega)
  simp (disch := decide) [hq, f1, f2, f3, f4, f5, f6, f7, f8, f9, f13, hi0, hd.1, hd.2, res,
    CoreOpt.sp4_b0, ev, seqS, seqL, seqV, seqP, need, ret1, deref, asArr, asInt, asBool, bop, inRange, bindAll,
    getAt, GS.setAt, h.arr, h.base, h.idx, h.acc, hil, hsi, hi]
  keeps

/-- A byte that is not a digit: `(0, false)`. -/
theorem it_bad (h : PI s i v σ) (hi0 : 0 ≤ i) (hi : s[i.toNat]? = some d) (hd : dig d = false)
    (hb : 0 ≤ d ∧ d < 256) : ∃ σ', ev c CoreOpt.sp4_b0 σ = .ok (.ret 4 (res none), σ') ∧ Keeps σ σ' := by
  obtain ⟨hil, hsi⟩ := List.getElem?_eq_some_iff.1 hi
  simp only [dig, decide_eq_false_iff_not] at hd
  have f1 : fits 64 d := fits64.2 (by omega)
  have f2 : fits 64 (d - 97) := fits64.2 (by omega)
  have f3 : fits 64 (d - 97 + 10) := fits64.2 (by omega)
  have f4 : fits 64 (d - 65) := fits64.2 (by omega)
  have f5 : fits 64 (d - 65 + 10) := fits64.2 (by omega)
  have f13 : i < s.length := by omega
  have : d < 48 ∨ (57 < d ∧ d < 65) ∨ (65 ≤ d ∧ d ≤ 90) ∨ (90 < d ∧ d < 97) ∨ (97 ≤ d ∧ d ≤ 122) ∨ 122 < d := by
    omega
  rcases this with hr | hr | hr | hr | hr | hr <;>
  simp (disch := omega) [if_pos, if_neg, f1, f2, f3, f4, f5, f13, hi0, res,
    CoreOpt.sp4_b0, ev, seqS, seqL, seqV, seqP, need, ret1, deref, asArr, asInt, asBool, bop, inRange, bindAll,
    getAt, GS.setAt, h.arr, h.base, h.idx, h.acc, hil, hsi, hi] <;>
  keeps

end iter

theorem drop_cons {s r : List Int} {k : Nat} {d : Int} (hr : s.drop k = d :: r) :
    s[k]? = some d ∧ s.drop (k + 1) = r ∧ d ∈ s := by
  have h1 : s[k]? = some d := by have := congrArg (·[0]?) hr; simpa [List.getElem?_drop] using this
  refine ⟨h1, ?_, List.mem_of_getElem? h1⟩
  rw [← List.drop_drop, hr]; rfl

theorem keeps_trans {σ σ1 σ2 : Store} (h1 : Keeps σ σ1) (h2 : Keeps σ1 σ2) : Keeps σ σ2 :=
  fun j hj => (h2 j hj).trans (h1 j hj)

/-- **`parse_int`'s loop**: over the bytes from `i`, the digits' value negated if all are
digits and it is an `i64`; `(0, false)` otherwise. -/
theorem loop_ev (c : Calls) {s : List Int} (hs : ∀ x ∈ s, 0 ≤ x ∧ x < 256) (hl : s.length < 2 ^ 62) :
    ∀ (r : List Int) (F : Nat) (i v : Int) (σ : Store), PI s i v σ → 0 ≤ i → i ≤ s.length →
      s.drop i.toNat = r → v ≤ 0 → -9223372036854775808 ≤ v → r.length < F →
      if r.all dig ∧ -9223372036854775808 ≤ acc v r then
        ∃ σ', loopF (ev c CoreOpt.sp4_b0) F σ = .ok (.v .unit, σ') ∧ PI s s.length (acc v r) σ' ∧ Keeps σ σ'
      else ∃ σ', loopF (ev c CoreOpt.sp4_b0) F σ = .ok (.ret 4 (res none), σ') ∧ Keeps σ σ'
  | _, 0, _, _, _, _, _, _, _, _, _, hF => absurd hF (Nat.not_lt_zero _)
  | [], F + 1, i, v, σ, h, hi0, hie, hr, hv, hm, hF => by
    have hn : ¬i < s.length := by have : s.length ≤ i.toNat := by simpa using hr
                                  omega
    have hi : i = s.length := by omega
    rw [if_pos (by simp [acc, hm]), OptSup.loopF_s, it_end h hn]
    exact ⟨σ, rfl, hi ▸ h, fun _ _ => rfl⟩
  | d :: r, F + 1, i, v, σ, h, hi0, hie, hr, hv, hm, hF => by
    obtain ⟨hdi, hr', hdm⟩ := drop_cons hr
    have hb := hs d hdm
    have hil : i < s.length := by have := (List.getElem?_eq_some_iff.1 hdi).1; omega
    by_cases hd : dig d
    · have hd' := hd
      simp only [dig, decide_eq_true_eq] at hd'
      by_cases ho : -9223372036854775808 ≤ 10 * v - (d - 48)
      · obtain ⟨σ1, e1, p1, k1⟩ := it_ok (c := c) h hi0 hdi hd hv hl ho
        have ih := loop_ev c hs hl r F (i + 1) (10 * v - (d - 48)) σ1 p1 (by omega) (by omega)
          (by rwa [show (i + 1).toNat = i.toNat + 1 by omega]) (by omega) ho (by simp at hF; omega)
        rw [OptSup.loopF_s, e1]
        simp only [List.all_cons, hd, Bool.true_and, acc]
        split at ih
        · obtain ⟨σ', e2, p2, k2⟩ := ih
          rw [if_pos (by assumption)]
          exact ⟨σ', e2, p2, keeps_trans k1 k2⟩
        · rw [if_neg (by assumption)]
          obtain ⟨σ', e2, k2⟩ := ih
          exact ⟨σ', e2, keeps_trans k1 k2⟩
      · obtain ⟨σ1, e1, k1⟩ := it_ovf (c := c) h hi0 hdi hd hv (by omega)
        rw [OptSup.loopF_s, e1, if_neg]
        · exact ⟨σ1, rfl, k1⟩
        · rintro ⟨ha, hacc⟩
          simp only [List.all_cons, hd, Bool.true_and] at ha
          have := acc_le (v := 10 * v - (d - 48)) ha (by omega)
          simp only [acc] at hacc
          omega
    · obtain ⟨σ1, e1, k1⟩ := it_bad (c := c) h hi0 hdi (by simpa using hd) hb
      rw [OptSup.loopF_s, e1, if_neg]
      · exact ⟨σ1, rfl, k1⟩
      · rintro ⟨ha, _⟩
        simp [List.all_cons, hd] at ha

/-! ### `parse_int` entire -/

def P4 : List E := match CoreOpt.sp4.2 with | .blk ss _ => ss | _ => []
def q (k : Nat) : E := P4.getD k .brk
theorem sp4_eq : CoreOpt.sp4.2 = .blk [q 0, q 1, q 2, q 3, q 4, q 5, .loopE CoreOpt.sp4_b0, q 7, q 8] (.lit .unit) :=
  rfl

theorem seqS_v {c : Calls} {s : E} {ss : List E} {σ σ' : Store} {x : V} {k : Store → Res}
    (h : ev c s σ = .ok (.v x, σ')) : seqS c (s :: ss) σ k = seqS c ss σ' k := by
  simp [seqS, h, seqV]

theorem seqS_cons (c : Calls) (s : E) (ss : List E) (σ : Store) (k : Store → Res) :
    seqS c (s :: ss) σ k = seqV (ev c s σ) fun _ σ => seqS c ss σ k := by simp [seqS]

theorem seqS_r {c : Calls} {s : E} {ss : List E} {σ σ' : Store} {t : Nat} {x : V} {k : Store → Res}
    (h : ev c s σ = .ok (.ret t x, σ')) : seqS c (s :: ss) σ k = .ok (.ret t x, σ') := by
  simp [seqS, h, seqV]

section stmts
variable {c : Calls} {σ : Store}
local macro "crunch" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) [if_pos, if_neg, q, P4, CoreOpt.sp4, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, ev, seqS, seqL, seqV, seqP, need, ret1, deref, asArr, asInt, asBool,
    bop, inRange, bindAll, getAt, GS.setAt, $hs,*])

theorem q0 (h : σ 701 = .int 10) : ev c (q 0) σ = .ok (.v .unit, σ) := by crunch [h]
theorem q1 : ev c (q 1) σ = .ok (.v .unit, GS.upd σ 702 (.int 0)) := by crunch []
theorem q2 : ev c (q 2) σ = .ok (.v .unit, GS.upd σ 703 (.bool false)) := by crunch []
theorem q5 : ev c (q 5) σ = .ok (.v .unit, GS.upd σ 704 (.int 0)) := by crunch []

/-- The sign. -/
theorem q3 {s : List Int} (h : σ 700 = .arr (s.map .int)) (h2 : σ 702 = .int 0) (h3 : σ 703 = .bool false) :
    ev c (q 3) σ = if s.head? = some 45 ∨ s.head? = some 43 then
      .ok (.v .unit, GS.upd (GS.upd σ 703 (.bool (s.head? = some 45))) 702 (.int 1)) else .ok (.v .unit, σ) := by
  rcases s with _ | ⟨x, s⟩
  · crunch [h]
  · by_cases h45 : x = 45
    · subst h45; crunch [h, h2, h3]
    · by_cases h43 : x = 43
      · subst h43; crunch [h, h2, h3]
      · crunch [h, h45, h43]

/-- No digit. -/
theorem q4 {s : List Int} {i : Int} (h : σ 700 = .arr (s.map .int)) (hi : σ 702 = .int i) :
    ev c (q 4) σ = if s.length ≤ i then .ok (.ret 4 (res none), σ) else .ok (.v .unit, σ) := by
  by_cases hl : s.length ≤ i
  · crunch [h, hi, hl, res]
  · crunch [h, hi, hl]

theorem qloop {F : Nat} (h : σ FUEL = .int F) : ev c (.loopE CoreOpt.sp4_b0) σ = loopF (ev c CoreOpt.sp4_b0) F σ := by
  simp [ev, need, asInt, h]

/-- The value's sign. -/
theorem q7 {neg : Bool} {v : Int} (hn : σ 703 = .bool neg) (hv : σ 704 = .int v) (hm : -9223372036854775808 ≤ v)
    (h0 : v ≤ 0) :
    ev c (q 7) σ = if neg then .ok (.v .unit, σ) else if v = -9223372036854775808 then .ok (.ret 4 (res none), σ)
      else .ok (.v .unit, GS.upd σ 704 (.int (-v))) := by
  cases neg
  · by_cases hz : v = -9223372036854775808
    · crunch [hn, hv, hz, res]
    · have f : fits 64 (-v) := fits64.2 (by omega)
      crunch [hn, hv, hz, f]
  · crunch [hn]

theorem q8 {v : Int} (hv : σ 704 = .int v) : ev c (q 8) σ = .ok (.ret 4 (res (some v)), σ) := by
  crunch [hv, res]

end stmts

theorem dv_nonneg {ds : List Int} (hd : ds.all dig) : 0 ≤ dv 0 ds := by
  have := acc_le (v := 0) hd (Int.le_refl _); rw [show (0 : Int) = -0 from rfl, acc_neg] at this; omega

theorem pint_eq {s ds : List Int} {neg : Bool} (h : sign s = (neg, ds)) :
    pint s = if ds ≠ [] ∧ ds.all dig ∧ fits 64 (if neg then -dv 0 ds else dv 0 ds) then
      some (if neg then -dv 0 ds else dv 0 ds) else none := by
  simp only [pint, h]

/-- After the sign: from the first digit `i0` on, `parse_int` returns `pint s`. -/
theorem tail_ev (c : Calls) {s ds : List Int} {neg : Bool} {i0 : Int} {F : Nat} {σ : Store}
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < 256) (hl : s.length < 2 ^ 62) (hsg : sign s = (neg, ds))
    (hd : s.drop i0.toNat = ds) (hi : 0 ≤ i0) (hlen : i0 + ds.length = s.length)
    (h0 : σ 700 = .arr (s.map .int)) (h1 : σ 701 = .int 10) (h2 : σ 702 = .int i0) (h3 : σ 703 = .bool neg)
    (hF : σ FUEL = .int F) (hlF : s.length < F) :
    ∃ σ', seqS c [q 4, q 5, .loopE CoreOpt.sp4_b0, q 7, q 8] σ (ev c (.lit .unit)) = .ok (.ret 4 (res (pint s)), σ') ∧
      ∀ j, (j < 702 ∨ 709 < j) → σ' j = σ j := by
  have e4 := q4 (c := c) h0 h2
  rw [pint_eq hsg]
  by_cases he : ds = []
  · subst he
    rw [if_pos (by simp at hlen ⊢; omega)] at e4
    rw [seqS_r e4]
    exact ⟨σ, by simp, fun _ _ => rfl⟩
  rw [if_neg (by have := List.length_pos_iff.2 he; omega)] at e4
  rw [seqS_v e4, seqS_v q5]
  let σ5 := GS.upd σ 704 (.int 0)
  have p5 : PI s i0 0 σ5 := ⟨by simp [σ5, h0], by simp [σ5, h1], by simp [σ5, h2], by simp [σ5]⟩
  have hL := loop_ev c hs hl ds F i0 0 σ5 p5 hi (by omega) hd (Int.le_refl _) (by decide)
    (by have := List.length_pos_iff.2 he; omega)
  rw [seqS_cons, qloop (σ := σ5) (F := F) (by show GS.upd σ 704 (.int 0) FUEL = _; rw [upd_other _ _ (by decide)]; exact hF)]
  have hacc : acc 0 ds = -dv 0 ds := by simpa using acc_neg 0 ds
  rw [hacc] at hL
  have fr : ∀ σ', Keeps σ5 σ' → ∀ j, (j < 702 ∨ 709 < j) → σ' j = σ j := fun σ' k j hj => by
    rw [k j (by omega)]; show GS.upd σ 704 (.int 0) j = σ j; rw [upd_other _ _ (by omega)]
  split at hL
  · rename_i hc
    obtain ⟨σ6, e6, p6, k6⟩ := hL
    have hn : σ6 703 = .bool neg := by
      rw [k6 703 (by omega)]; show GS.upd σ 704 (.int 0) 703 = _; rw [upd_other _ _ (by decide), h3]
    have hdv := dv_nonneg hc.1
    rw [e6]; simp only [seqV]
    have e7 := q7 (c := c) hn p6.acc (by omega) (by omega)
    cases neg
    · simp only [Bool.false_eq_true, ite_false] at e7 ⊢
      by_cases hz : -dv 0 ds = -9223372036854775808
      · rw [if_pos hz] at e7
        rw [seqS_r e7, if_neg]
        · exact ⟨σ6, rfl, fr σ6 k6⟩
        · rintro ⟨_, _, hf⟩; simp [fits64] at hf; omega
      · rw [if_neg hz] at e7
        rw [seqS_v e7, seqS_r (q8 (v := dv 0 ds) (by simp)), if_pos ⟨he, hc.1, fits64.2 (by omega)⟩]
        refine ⟨_, rfl, fun j hj => ?_⟩
        rw [upd_other _ _ (by omega), fr σ6 k6 j hj]
    · simp only [ite_true] at e7 ⊢
      rw [seqS_v e7, seqS_r (q8 p6.acc), if_pos ⟨he, hc.1, fits64.2 (by omega)⟩]
      exact ⟨σ6, rfl, fr σ6 k6⟩
  · rename_i hc
    obtain ⟨σ6, e6, k6⟩ := hL
    rw [e6]; simp only [seqV]
    rw [if_neg]
    · exact ⟨σ6, rfl, fr σ6 k6⟩
    · rintro ⟨_, ha, hf⟩
      have := dv_nonneg ha
      cases neg <;> simp [fits64] at hf <;> exact hc ⟨ha, by omega⟩

theorem sign_s {x : Int} {ds : List Int} (h : x = 45 ∨ x = 43) : sign (x :: ds) = (decide (x = 45), ds) := by
  rcases h with rfl | rfl <;> rfl

theorem sign_n {s : List Int} (h : ¬(s.head? = some 45 ∨ s.head? = some 43)) : sign s = (false, s) := by
  rcases s with _ | ⟨x, ds⟩
  · rfl
  · simp only [List.head?_cons, Option.some.injEq, not_or] at h
    unfold sign; split <;> simp_all

/-- **`parse_int(s)` is `pint s`**, for any bytes `s`, given fuel for its loop; it changes
only its own variables. -/
theorem parse_ev (n F : Nat) {s : List Int} {σ : Store} (hs : ∀ x ∈ s, 0 ≤ x ∧ x < 256)
    (hl : s.length < 2 ^ 62) (hF : σ FUEL = .int F) (hlF : s.length < F) :
    ∃ σ', calls CoreOpt.prog (n + 1) 4 [.arr (s.map .int), .int 10] σ = .ok (.v (res (pint s)), σ') ∧
      ∀ j, (j < 700 ∨ 709 < j) → σ' j = σ j := by
  let c := calls CoreOpt.prog n
  let σ1 := GS.upd (GS.upd σ 700 (.arr (s.map .int))) 701 (.int 10)
  have e : calls CoreOpt.prog (n + 1) 4 [.arr (s.map .int), .int 10] σ =
      match ev c CoreOpt.sp4.2 σ1 with
      | .ok (.v x, σ) => .ok (.v x, σ)
      | .ok (.ret t x, σ) => if t = 4 then .ok (.v x, σ) else .error .stuck
      | .ok (.halt, σ) => .ok (.halt, σ)
      | .ok _ => .error .stuck
      | .error f => .error f := by
    simp only [calls, show CoreOpt.prog 4 = some CoreOpt.sp4 from rfl]; rfl
  have g1 : σ1 700 = .arr (s.map .int) := by simp [σ1]
  have g2 : σ1 701 = .int 10 := by simp [σ1]
  have gF : σ1 FUEL = .int F := by
    show GS.upd (GS.upd σ 700 _) 701 _ 2000002 = _; rw [upd_other _ _ (by decide), upd_other _ _ (by decide)]; exact hF
  rw [e, sp4_eq]
  simp only [ev]
  rw [seqS_v (q0 g2), seqS_v q1, seqS_v q2]
  let σ2 := GS.upd (GS.upd σ1 702 (.int 0)) 703 (.bool false)
  have e3 := q3 (c := c) (σ := σ2) (s := s) (by simp [σ2, g1]) (by simp [σ2]) (by simp [σ2])
  have fin : ∀ σ3 : Store, (∀ j, (j < 702 ∨ 709 < j) → σ3 j = σ1 j) →
      ∀ r : Res, (∃ σ', r = .ok (.ret 4 (res (pint s)), σ') ∧ ∀ j, (j < 702 ∨ 709 < j) → σ' j = σ3 j) →
      ∃ σ', ((match r with
        | .ok (.v x, σ) => .ok (.v x, σ)
        | .ok (.ret t x, σ) => if t = 4 then .ok (.v x, σ) else .error .stuck
        | .ok (.halt, σ) => .ok (.halt, σ)
        | .ok _ => .error .stuck
        | .error f => .error f : Res)) = .ok (.v (res (pint s)), σ') ∧ ∀ j, (j < 700 ∨ 709 < j) → σ' j = σ j := by
    rintro σ3 h3 r ⟨σ', rfl, h'⟩
    refine ⟨σ', rfl, fun j hj => ?_⟩
    rw [h' j (by omega), h3 j (by omega)]
    show GS.upd (GS.upd σ 700 _) 701 _ j = _; rw [upd_other _ _ (by omega), upd_other _ _ (by omega)]
  have r2 : ∀ k, k < 702 ∨ 703 < k → σ2 k = σ1 k := fun k hk => by
    simp only [σ2]; rw [upd_other _ _ (by omega), upd_other _ _ (by omega)]
  have f2 : σ2 FUEL = .int F := by rw [r2 _ (by decide)]; exact gF
  by_cases hh : s.head? = some 45 ∨ s.head? = some 43
  · rw [if_pos hh] at e3
    rw [seqS_v e3]
    obtain ⟨x, ds, rfl⟩ : ∃ x ds, s = x :: ds := by
      rcases s with _ | ⟨x, ds⟩
      · simp at hh
      · exact ⟨x, ds, rfl⟩
    have hx : x = 45 ∨ x = 43 := by simpa using hh
    let σ3 := GS.upd (GS.upd σ2 703 (.bool (decide ((x :: ds).head? = some 45)))) 702 (.int 1)
    have r3 : ∀ k, k < 702 ∨ 703 < k → σ3 k = σ1 k := fun k hk => by
      simp only [σ3]; rw [upd_other _ _ (by omega), upd_other _ _ (by omega), r2 k hk]
    have t := tail_ev c (σ := σ3) hs hl (sign_s hx) (i0 := 1) rfl (by decide) (by simp; omega)
      (by rw [r3 _ (by decide)]; exact g1) (by rw [r3 _ (by decide)]; exact g2) (by simp [σ3])
      (by simp only [σ3]; rw [upd_other _ _ (by decide), upd_same]; simp)
      (by rw [r3 _ (by decide)]; exact gF) hlF
    exact fin σ3 (fun k hk => r3 k (by omega)) _ t
  · rw [if_neg hh] at e3
    rw [seqS_v e3]
    have t := tail_ev c (σ := σ2) hs hl (sign_n hh) (i0 := 0) rfl (Int.le_refl _) (by simp)
      (by rw [r2 _ (by decide)]; exact g1) (by rw [r2 _ (by decide)]; exact g2)
      (by simp only [σ2]; rw [upd_other _ _ (by decide), upd_same])
      (by simp only [σ2]; rw [upd_same]) f2 hlF
    exact fin σ2 (fun k hk => r2 k (by omega)) _ t

/-! ## `main`'s arguments

`let x = arg_int(k)`, inlined: argument `k` into a fresh array `a`, `parse_int` into `(r, s)`,
then `r`, or abort. -/

def argE (x k a r t : Nat) (msg : V) : E :=
  .decl [x] (.inl 2 (.blk [.decl [a] (.arrLit []), .eff .arg [.lit (.int k), .addr (.var a)],
    .decl [r, t] (.call 4 [.var a, .lit (.int 10)])]
    (.ite (.var t) (.blk [] (.var r)) (.blk [.eff .abort [.eff .str [.lit msg, .var a]]] (.lit .unit)))))

/-- Bytes, as the store holds them. -/
abbrev bytesV (s : List Int) : V := .arr (s.map .int)

/-- What `arg_int` writes: its variable, its array, the pair, and `parse_int`'s. -/
def ArgOwn (x a r t j : Nat) : Prop := j = x ∨ j = a ∨ j = r ∨ j = t ∨ (700 ≤ j ∧ j ≤ 709)

theorem upd_upd (σ : Store) (x : Nat) (v w : V) : GS.upd (GS.upd σ x v) x w = GS.upd σ x w := by
  funext j; simp only [GS.upd]; split <;> rfl

theorem argAt_upd {σ : Store} {x : Nat} {v : V} (h : x ≠ ARGV) (i : Int) : argAt (GS.upd σ x v) i = argAt σ i := by
  simp only [argAt]; rw [upd_other _ _ (Ne.symm h)]

section arg
variable {c : Calls} {σ : Store}

theorem decl_nil (a : Nat) : ev c (.decl [a] (.arrLit [])) σ = .ok (.v .unit, GS.upd σ a (.arr [])) := by
  simp [ev, seqL, seqV, ret1, need, bindAll]

theorem arg_append {a : Nat} {k : Int} {bs : List V} (h0 : σ a = .arr []) (hA : argAt σ k = bs) :
    ev c (.eff .arg [.lit (.int k), .addr (.var a)]) σ = .ok (.v .unit, GS.upd σ a (.arr bs)) := by
  simp [ev, seqL, seqV, seqP, ret1, effect, append, getAt, asArr, GS.setAt, need, h0, hA]

theorem decl_pair {r t : Nat} {e : E} {σ' : Store} {u w : V} (hrt : r ≠ t) (h : ev c e σ = .ok (.v (.tup [u, w]), σ')) :
    ev c (.decl [r, t] e) σ = .ok (.v .unit, GS.upd (GS.upd σ' r u) t w) := by
  simp [ev, seqV, h, need, bindAll, ret1]

theorem call_ev {a : Nat} {vs : V} {r : Res} (ha : σ a = vs) (h : c 4 [vs, .int 10] σ = r) :
    ev c (.call 4 [.var a, .lit (.int 10)]) σ = ret c r := by
  simp [ev, seqL, seqV, ret1, ha, h]

end arg

theorem arg_ev (n F : Nat) {x k a r t : Nat} {msg : V} {s : List Int} {σ : Store}
    (hs : ∀ y ∈ s, 0 ≤ y ∧ y < 256) (hl : s.length < 2 ^ 62) (hF : σ FUEL = .int F) (hlF : s.length < F)
    (hA : argAt σ k = s.map .int) (ha : a < 700) (hr : r < 700) (ht : t < 700) (hrt : r ≠ t) (hx : x < 700) :
    match pint s with
    | some v => ∃ σ', ev (calls CoreOpt.prog (n + 1)) (argE x k a r t msg) σ = .ok (.v .unit, σ') ∧
        σ' x = .int v ∧ ∀ j, ¬ArgOwn x a r t j → σ' j = σ j
    | none => ev (calls CoreOpt.prog (n + 1)) (argE x k a r t msg) σ = .error .abort := by
  let c := calls CoreOpt.prog (n + 1)
  let σ1 := GS.upd σ a (bytesV s)
  have h1 : σ1 FUEL = .int F := by simp only [σ1]; rw [upd_other _ _ (by simp [FUEL]; omega)]; exact hF
  obtain ⟨σ2, e2, f2⟩ := parse_ev n F (σ := σ1) hs hl h1 hlF
  let σ3 := GS.upd (GS.upd σ2 r (match pint s with | some v => .int v | none => .int 0)) t (.bool (pint s).isSome)
  have hpre : ∀ k' : Store → Res, seqS c [.decl [a] (.arrLit []), .eff .arg [.lit (.int k), .addr (.var a)],
      .decl [r, t] (.call 4 [.var a, .lit (.int 10)])] σ k' = k' σ3 := by
    intro k'
    have ea : ev c (.eff .arg [.lit (.int k), .addr (.var a)]) (GS.upd σ a (.arr [])) = .ok (.v .unit, σ1) := by
      rw [arg_append (by simp) (by rw [argAt_upd (by simp [ARGV]; omega), hA]), upd_upd]
    have ec : ev c (.decl [r, t] (.call 4 [.var a, .lit (.int 10)])) σ1 = .ok (.v .unit, σ3) := by
      apply decl_pair hrt
      rw [call_ev (vs := bytesV s) (by simp [σ1]) e2]
      cases h : pint s <;> simp [ret, ret1, res, h]
    rw [seqS_v (decl_nil a), seqS_v ea, seqS_v ec]; rfl
  have fr : ∀ j, ¬ArgOwn x a r t j → σ3 j = σ j := fun j hj => by
    simp only [ArgOwn, not_or, not_and, Nat.not_le] at hj
    have hj7 : j < 700 ∨ 709 < j := by
      by_cases h : 700 ≤ j
      · exact Or.inr (hj.2.2.2.2 h)
      · exact Or.inl (by omega)
    simp only [σ3]; rw [upd_other _ _ hj.2.2.2.1, upd_other _ _ hj.2.2.1, f2 j hj7]
    show GS.upd σ a _ j = _; rw [upd_other _ _ hj.2.1]
  have h3t : σ3 t = .bool (pint s).isSome := by simp [σ3]
  have h3r : σ3 r = (match pint s with | some v => .int v | none => .int 0) := by
    simp only [σ3]; rw [upd_other _ _ hrt, upd_same]
  cases hp : pint s with
  | some v =>
    rw [hp] at h3r h3t
    refine ⟨GS.upd σ3 x (.int v), ?_, by simp, fun j hj => ?_⟩
    · simp only [argE, ev, seqV]
      rw [hpre]
      simp [ev, seqV, ret1, need, asBool, h3t, seqS, h3r, bindAll]
    · simp only [ArgOwn, not_or] at hj; rw [upd_other _ _ hj.1, fr j (by simp only [ArgOwn, not_or]; exact hj)]
  | none =>
    rw [hp] at h3t
    simp only [argE, ev, seqV]
    rw [hpre]
    simp [ev, seqV, seqS, seqL, ret1, need, asBool, h3t, effect]

/-! ## `main`, entire -/

/-- Text, as the program holds it: its bytes. -/
def str (t : String) : V := .arr (t.toList.map fun ch => .int ch.toNat)

def segS : List E := [.decl [403] CoreOpt.sp6.2, .decl [408] (.arrLit []), .decl [409] (.arrLit []), .decl [410] OptMain.collectE]

/-- `save_trace(out, nw, nj, steps, states)`, inlined. -/
def saveE : E := .blk [.decl [610] (.var 609), .decl [611] (.var 400), .decl [612] (.var 401),
  .decl [613] (.addr (.var 408)), .decl [614] (.addr (.var 409)), .decl [615] (.arrLit []),
  .pushU (.var 615) (.lit (.int 827609171)), .pushU (.var 615) (.lit (.int 1)),
  .pushU (.var 615) (.cast 32 true (.var 611)), .pushU (.var 615) (.cast 32 true (.var 612)),
  .decl [616] (.arrLit []), .eff (.toBytes [4]) [.var 615, .addr (.var 616)],
  .eff (.toBytes [4, 4, 4, 4]) [.val (.var 613), .addr (.var 616)],
  .eff (.toBytes [4]) [.val (.var 614), .addr (.var 616)]] (.eff .write [.var 610, .var 616])

def okE : E := .blk [.eff .print [.lit (str "system: "), .len (.var 408), .lit (str " events, "), .var 410,
  .lit (str " refused -> "), .var 609]]
  (.ite (.bin .gt 0 (.var 410) (.lit (.int 0))) (.blk [.eff .exit [.lit (.int 1)]] (.lit .unit)) (.lit .unit))

def failE : E := .blk [.eff .print [.lit (str "cannot write "), .var 609], .eff .exit [.lit (.int 1)]] (.lit .unit)

def usageE : E := .blk [.eff .print [.lit (str "usage: system <workers> <jobs> <poison-modulus> <trace-out>")],
  .eff .exit [.lit (.int 2)]] (.lit .unit)

def NAI : V := str "not an integer: "

/-- After the arguments: the output path, `start` through `collect`, and the wait for the supervisor. -/
def restE : List E := [.decl [609] (.arrLit []), .eff .arg [.lit (.int 4), .addr (.var 609)]] ++ segS ++
  [.eff .wait [.var 403]]

def tailE : E := .ite (.inl 36 saveE) okE failE

/-- `main`, as the optimizer left it. -/
theorem mw_eq : CoreOpt.main_whole.2 = .blk [] (.ite (.bin .eq 0 (.eff .argc []) (.lit (.int 5)))
    (.blk (argE 400 1 600 601 602 NAI :: argE 401 2 603 604 605 NAI :: argE 402 3 606 607 608 NAI :: restE) tailE)
    usageE) := rfl

theorem blk_ev {c : Calls} {ss : List E} {t : E} {σ : Store} : ev c (.blk ss t) σ = seqS c ss σ (ev c t) := by
  simp [ev]

/-- The process's arguments, as `ARGV` holds them. -/
def argvV (args : List (List Int)) : V := .arr (args.map bytesV)

/-- `main`'s store: arguments `args`, the system's answers `ans`, Logged messages `O`,
budget `b` and loop bound `F`. -/
def σw (args : List (List Int)) (ans : List V) (O : List Logged) (b F : Nat) : Store :=
  GS.upd (GS.upd (σm O b F) ARGV (argvV args)) ANS (.arr ans)

theorem seqS_app (c : Calls) (l1 l2 : List E) (σ : Store) (k : Store → Res) :
    seqS c (l1 ++ l2) σ k = seqS c l1 σ fun σ => seqS c l2 σ k := by
  induction l1 generalizing σ with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, seqS]; congr; funext _ σ; exact ih σ

/-- Statements that end normally pass their store to what follows. -/
theorem seqS_done {c : Calls} {l : List E} {σ σ' : Store} (k : Store → Res)
    (h : seqS c l σ (fun σ => ret1 σ .unit) = .ok (.v .unit, σ')) : seqS c l σ k = k σ' := by
  induction l generalizing σ with
  | nil => simp only [seqS, ret1, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rw [h.2]
  | cons s l ih =>
    simp only [seqS] at h ⊢
    rcases e : ev c s σ with f | ⟨o, σ1⟩
    · rw [e] at h; simp [seqV] at h
    · rw [e] at h; cases o <;> simp only [seqV] at h ⊢ <;> first | exact ih h | cases h

theorem blk_nil {c : Calls} {t : E} {σ : Store} : ev c (.blk [] t) σ = ev c t σ := by simp [ev, seqS]

theorem ite_ev {c : Calls} {cd t f : E} {σ σ' : Store} {b : Bool} (h : ev c cd σ = .ok (.v (.bool b), σ')) :
    ev c (.ite cd t f) σ = if b then ev c t σ' else ev c f σ' := by
  simp only [ev, seqV, h, need, asBool]

theorem argc_ev {c : Calls} {σ : Store} {args : List (List Int)} (h : σ ARGV = argvV args) :
    ev c (.bin .eq 0 (.eff .argc []) (.lit (.int 5))) σ = .ok (.v (.bool (decide (args.length = 5))), σ) := by
  simp [ev, seqL, seqV, effect, h, argvV, need, asArr, ret1, deref, bop]
  exact Bool.eq_iff_iff.2 (by simp only [beq_iff_eq, decide_eq_true_eq]; omega)

theorem σw_at (args : List (List Int)) (ans : List V) (O : List Logged) (b F : Nat) :
    σw args ans O b F ARGV = argvV args ∧ σw args ans O b F ANS = .arr ans ∧
      σw args ans O b F BUDGET = .int b ∧ σw args ans O b F LOG = .arr [] ∧
      σw args ans O b F ORC = .arr (O.map encL) ∧ σw args ans O b F FUEL = .int F := by
  simp [σw, GS.upd, σm, σ0, BUDGET, LOG, ORC, FUEL, ARGV, ANS]

/-- **Not four arguments**: `main` prints its usage and exits with 2. -/
theorem main_usage (n : Nat) {args : List (List Int)} (ans : List V) (O : List Logged) {b : Nat} (F : Nat)
    (h : args.length ≠ 5) (hb : 0 < b) :
    ∃ σ', ev (calls CoreOpt.prog (n + 1)) CoreOpt.main_whole.2 (σw args ans O b F) = .ok (.halt, σ') ∧
      σ' LOG = .arr [rqPrint [str "usage: system <workers> <jobs> <poison-modulus> <trace-out>"], rqExit (.int 2)] := by
  obtain ⟨hA, -, hB, hL, -⟩ := σw_at args ans O b F
  rw [mw_eq, blk_nil, ite_ev (argc_ev hA), decide_eq_false h]
  have hb' : (0 : Int) < b := by omega
  let r := rqPrint [str "usage: system <workers> <jobs> <poison-modulus> <trace-out>"]
  refine ⟨logs (GS.upd (logs (σw args ans O b F) r) BUDGET (.int (b - 1))) (rqExit (.int 2)), ?_, ?_⟩
  · simp only [Bool.false_eq_true, ite_false]
    simp [usageE, ev, seqS, seqL, seqV, ret1, effect, perform, hB, hb', hb, r]
  · simp [logs, GS.upd, hL, LOG, BUDGET, r]

theorem seqS_err {c : Calls} {s : E} {ss : List E} {σ : Store} {f : Fault} {k : Store → Res}
    (h : ev c s σ = .error f) : seqS c (s :: ss) σ k = .error f := by
  simp [seqS, h, seqV]

/-- An argument `main` reads as an integer: bytes, shorter than the loop bound. -/
def Arg (F : Nat) (a : List Int) : Prop := (∀ y ∈ a, 0 ≤ y ∧ y < 256) ∧ a.length < 2 ^ 62 ∧ a.length < F

theorem argAt_w {σ : Store} {args : List (List Int)} (h : σ ARGV = argvV args) {i : Nat} {a : List Int}
    (hi : args[i]? = some a) : argAt σ i = a.map .int := by
  simp [argAt, h, argvV, hi]

/-- `let x = arg_int(k)`, followed by more statements. -/
theorem arg_seq (n F : Nat) {x k a r t : Nat} {s : List Int} {σ : Store} {rest : List E} {K : Store → Res}
    (hs : Arg F s) (hF : σ FUEL = .int F) (hA : argAt σ k = s.map .int) (ha : a < 700) (hr : r < 700)
    (ht : t < 700) (hrt : r ≠ t) (hx : x < 700) :
    match pint s with
    | some v => ∃ σ', seqS (calls CoreOpt.prog (n + 1)) (argE x k a r t NAI :: rest) σ K =
        seqS (calls CoreOpt.prog (n + 1)) rest σ' K ∧ σ' x = .int v ∧ ∀ j, ¬ArgOwn x a r t j → σ' j = σ j
    | none => seqS (calls CoreOpt.prog (n + 1)) (argE x k a r t NAI :: rest) σ K = .error .abort := by
  have h := arg_ev n F (x := x) (msg := NAI) hs.1 hs.2.1 hF hs.2.2 hA ha hr ht hrt hx
  cases hp : pint s with
  | some v =>
    rw [hp] at h; obtain ⟨σ', e, h1, h2⟩ := h
    exact ⟨σ', seqS_v e, h1, h2⟩
  | none => rw [hp] at h; exact seqS_err h

/-- **An argument that is not an integer**: `main` aborts, before it has asked for anything. -/
theorem main_badarg (n : Nat) {a0 a1 a2 a3 a4 : List Int} (ans : List V) (O : List Logged) (b F : Nat)
    (h1 : Arg F a1) (h2 : Arg F a2) (h3 : Arg F a3) (h : pint a1 = none ∨ pint a2 = none ∨ pint a3 = none) :
    ev (calls CoreOpt.prog (n + 1)) CoreOpt.main_whole.2 (σw [a0, a1, a2, a3, a4] ans O b F) = .error .abort := by
  obtain ⟨hA, -, -, -, -, hF⟩ := σw_at [a0, a1, a2, a3, a4] ans O b F
  rw [mw_eq, blk_nil, ite_ev (argc_ev hA)]
  simp only [List.length_cons, List.length_nil, decide_true, ite_true, blk_ev]
  have s1 := arg_seq (x := 400) (k := 1) (a := 600) (r := 601) (t := 602) (rest := argE 401 2 603 604 605 NAI ::
    argE 402 3 606 607 608 NAI :: restE) (K := ev (calls CoreOpt.prog (n + 1)) tailE) n F h1 hF
    (argAt_w hA (i := 1) rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
  cases p1 : pint a1 with
  | none => rw [p1] at s1; exact s1
  | some nw =>
    rw [p1] at s1; obtain ⟨σ1, e1, -, f1⟩ := s1
    rw [e1]
    have s2 := arg_seq (x := 401) (k := 2) (σ := σ1) (a := 603) (r := 604) (t := 605) (rest := argE 402 3 606 607 608 NAI :: restE)
      (K := ev (calls CoreOpt.prog (n + 1)) tailE) n F h2
      (by rw [f1 _ (by simp [ArgOwn, FUEL, ARGV])]; exact hF)
      (by rw [argAt, f1 _ (by simp [ArgOwn, FUEL, ARGV])]; exact argAt_w hA (i := 2) rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    cases p2 : pint a2 with
    | none => rw [p2] at s2; exact s2
    | some nj =>
      rw [p2] at s2; obtain ⟨σ2, e2, -, f2⟩ := s2
      rw [e2]
      have s3 := arg_seq (x := 402) (k := 3) (σ := σ2) (a := 606) (r := 607) (t := 608) (rest := restE)
        (K := ev (calls CoreOpt.prog (n + 1)) tailE) n F h3
        (by rw [f2 _ (by simp [ArgOwn, FUEL, ARGV]), f1 _ (by simp [ArgOwn, FUEL, ARGV])]; exact hF)
        (by rw [argAt, f2 _ (by simp [ArgOwn, FUEL, ARGV]), f1 _ (by simp [ArgOwn, FUEL, ARGV])]; exact argAt_w hA (i := 3) rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      cases p3 : pint a3 with
      | none => rw [p3] at s3; exact s3
      | some pm => simp [p1, p2, p3] at h

/-! ### The trace file -/

/-- The header `save_trace` writes: MAGIC, VERSION, `nw`, `nj`. -/
def metaV (nw nj : Int) : List V := [.int 827609171, .int 1, .int nw, .int nj]

/-- The bytes `save_trace` writes: the header, the steps and the states, each an image. -/
def traceBytes (nw nj : Int) (xs ys : List V) : Option (List V) := do
  let m ← image [4] (metaV nw nj)
  let s ← image [4, 4, 4, 4] xs
  let t ← image [4] ys
  pure (m ++ s ++ t)

/-- **`save_trace`**: one request, to write the trace's bytes to `out`; its answer is the result. -/
theorem save_ev (c : Calls) {σ : Store} {path : List Int} {nw nj : Int} {xs ys bs : List V} {w : Bool} {k : Nat}
    (h609 : σ 609 = bytesV path) (h400 : σ 400 = .int nw) (h401 : σ 401 = .int nj) (h408 : σ 408 = .arr xs)
    (h409 : σ 409 = .arr ys) (fw : fits 32 nw) (fj : fits 32 nj) (hT : traceBytes nw nj xs ys = some bs)
    (hA : σ ANS = .arr [.bool w]) (hB : σ BUDGET = .int (k + 1)) :
    ∃ σ', ev c (.inl 36 saveE) σ = .ok (.v (.bool w), σ') ∧
      σ' LOG = (logs σ (rqWrite (bytesV path) (.arr bs))) LOG ∧ σ' BUDGET = .int k ∧
      ∀ j, (j < 610 ∨ 616 < j) → j ≠ LOG → j ≠ BUDGET → j ≠ ANS → σ' j = σ j := by
  simp only [traceBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hT
  obtain ⟨m, hm, s1, h1, s2, h2, rfl⟩ := hT
  have hk : (0 : Int) < (k : Int) + 1 := by omega
  rw [show metaV nw nj = [.int 827609171, .int 1, .int nw, .int nj] from rfl] at hm
  refine ⟨?w, ?heq, ?hl, ?hb, ?hf⟩
  case heq =>
    simp (disch := first | decide | assumption | omega) [saveE, ev, seqS, seqL, seqV, seqP, ret1, need, bindAll, deref, getAt, GS.setAt, asArr, asInt, effect,
      append, answer, perform, h609, h400, h401, h408, h409, fw, fj, hA, hB, hk, hm, h1, h2]
    exact rfl
  case hl => simp (disch := decide) [logs]
  case hb => simp (disch := decide)
  case hf =>
    intro j hj hL hB hA
    simp only [LOG, BUDGET, ANS] at hL hB hA
    simp (disch := omega) [logs]

theorem region_some {lay : List Nat} : ∀ {l : List V}, (∀ x ∈ l, ∃ r, elemBytes lay x = some r) →
    ∃ r, region lay l = some r
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨r, hr⟩ := region_some (l := l) fun y hy => h y (by simp [hy])
    exact ⟨a ++ r, by simp [region, ha, hr]⟩

theorem int_bytes (x : Int) : ∃ r, elemBytes [4] (.int x) = some r := ⟨_, by simp [elemBytes, fieldBytes]; rfl⟩

/-- The trace's bytes exist for every run: each field is an integer. -/
theorem trace_some (nw nj : Int) (O : List Logged) : ∃ bs, traceBytes nw nj (stepsV O) (statesV O) = some bs := by
  obtain ⟨m, hm⟩ := region_some (lay := [4]) (l := metaV nw nj) (by simp [metaV, int_bytes])
  obtain ⟨s, hs⟩ := region_some (lay := [4, 4, 4, 4]) (l := stepsV O) (by
    intro x hx; simp only [stepsV, List.mem_map, List.mem_filter] at hx
    obtain ⟨m, -, rfl⟩ := hx
    exact ⟨_, by simp [stepV, elemBytes, fieldBytes]; rfl⟩)
  obtain ⟨t, ht⟩ := region_some (lay := [4]) (l := statesV O) (by
    intro x hx; simp only [statesV, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, -, y, -, rfl⟩ := hx
    exact int_bytes y)
  exact ⟨_, by simp [traceBytes, image, hm, hs, ht]; rfl⟩

theorem logs_other (σ : Store) (r : V) {j : Nat} (h : j ≠ LOG) : logs σ r j = σ j := upd_other _ _ h

theorem lit_unit (c : Calls) : ev c (.lit .unit) = fun σ => ret1 σ .unit := by funext σ; simp [ev]

theorem seg_eq (c : Calls) (σ : Store) : seqS c segS σ (fun σ => ret1 σ .unit) = ev c CoreOpt.sp0.2 σ := by
  rw [show CoreOpt.sp0.2 = .blk segS (.lit .unit) from rfl, blk_ev, lit_unit]

/-- What `main` logs after `collect`: the join, the write, and its report. -/
def report (path : List Int) (bs : List V) (nsteps : Nat) (w : Bool) : List V :=
  [rqJoin 0, rqWrite (bytesV path) (.arr bs)] ++
    if w then [rqPrint [str "system: ", .int nsteps, str " events, ", .int 0, str " refused -> ", bytesV path]]
    else [rqPrint [str "cannot write ", bytesV path], rqExit (.int 1)]

/-- **`main`, entire, on four integer arguments**: `start`'s requests and one `get` per
message, as `main_done`; then it waits for the supervisor, asks to write the trace's bytes
to the fourth argument, and reports. It ends normally if the write succeeded, and exits
with 1 if not. -/
theorem main_runs (n : Nat) {a0 a1 a2 a3 path : List Int} {nw pm : Int} {J : Nat} {O : List Logged} {e : Logged}
    {aj : V} {w : Bool} {F : Nat} (y : Nat) (h1 : Arg F a1) (h2 : Arg F a2) (h3 : Arg F a3)
    (p1 : pint a1 = some nw) (p2 : pint a2 = some (J : Int)) (p3 : pint a3 = some pm) (hJ : J < 2147483648)
    (fw : fits 32 nw) (hok : ∀ m ∈ O, m.ok = true) (hk : ∀ m ∈ O, m.ev.kind ≠ END) (he : e.ev.kind = END)
    (hF : O.length < F) :
    ∃ bs σ', traceBytes nw J (stepsV O) (statesV O) = some bs ∧
      ev (calls CoreOpt.prog (n + 1)) CoreOpt.main_whole.2
        (σw [a0, a1, a2, a3, path] [aj, .bool w] (O ++ [e]) (J + 1 + (O.length + 1) + (3 + y)) F) =
        (if w then .ok (.v .unit, σ') else .ok (.halt, σ')) ∧
      σ' LOG = .arr (reqs nw J pm ++ List.replicate (O.length + 1) (rqGet 1) ++
        report path bs (stepsV O).length w) := by
  let c := calls CoreOpt.prog (n + 1)
  let σ0 := σw [a0, a1, a2, a3, path] [aj, .bool w] (O ++ [e]) (J + 1 + (O.length + 1) + (3 + y)) F
  obtain ⟨hA, hAns, hB, hL, hO, hU⟩ := σw_at [a0, a1, a2, a3, path] [aj, .bool w] (O ++ [e])
    (J + 1 + (O.length + 1) + (3 + y)) F
  obtain ⟨bs, hbs⟩ := trace_some nw J O
  rw [mw_eq, blk_nil, ite_ev (argc_ev hA)]
  simp only [List.length_cons, List.length_nil, decide_true, ite_true, blk_ev]
  -- the arguments
  have s1 := arg_seq (x := 400) (k := 1) (a := 600) (r := 601) (t := 602) (rest := argE 401 2 603 604 605 NAI ::
    argE 402 3 606 607 608 NAI :: restE) (K := ev c tailE) n F h1 hU
    (argAt_w hA (i := 1) rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [p1] at s1; obtain ⟨σ1, e1, v1, f1⟩ := s1
  have s2 := arg_seq (x := 401) (k := 2) (σ := σ1) (a := 603) (r := 604) (t := 605)
    (rest := argE 402 3 606 607 608 NAI :: restE) (K := ev c tailE) n F h2
    (by rw [f1 _ (by simp [ArgOwn, FUEL, ARGV])]; exact hU)
    (by rw [argAt, f1 _ (by simp [ArgOwn, FUEL, ARGV])]; exact argAt_w hA (i := 2) rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [p2] at s2; obtain ⟨σ2, e2, v2, f2⟩ := s2
  have s3 := arg_seq (x := 402) (k := 3) (σ := σ2) (a := 606) (r := 607) (t := 608) (rest := restE)
    (K := ev c tailE) n F h3
    (by rw [f2 _ (by simp [ArgOwn, FUEL, ARGV]), f1 _ (by simp [ArgOwn, FUEL, ARGV])]; exact hU)
    (by rw [argAt, f2 _ (by simp [ArgOwn, FUEL, ARGV]), f1 _ (by simp [ArgOwn, FUEL, ARGV])]
        exact argAt_w hA (i := 3) rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [p3] at s3; obtain ⟨σ3, e3, v3, f3⟩ := s3
  rw [e1, e2, e3]
  have g3 : ∀ j, (j < 400 ∨ 709 < j) → σ3 j = σ0 j := fun j hj => by
    rw [f3 j (by simp only [ArgOwn]; omega), f2 j (by simp only [ArgOwn]; omega), f1 j (by simp only [ArgOwn]; omega)]
  -- the output path
  let σ4 := GS.upd σ3 609 (bytesV path)
  simp only [restE, List.cons_append, List.nil_append]
  rw [seqS_v (decl_nil 609), seqS_v (arg_append (by simp) (by
    rw [argAt_upd (by decide), argAt, g3 _ (by decide)])), upd_upd]
  have r4 : ∀ j, j ≠ 609 → σ4 j = σ3 j := fun j hj => upd_other _ _ hj
  have g4 : ∀ j, (j < 400 ∨ 709 < j) → σ4 j = σ0 j := fun j hj => by rw [r4 _ (by omega), g3 j hj]
  -- `start` through `collect`
  obtain ⟨σ5, e5, w403, w408, w409, w410, wL, wB, wK⟩ := seg_done c (J := J) (nw := nw) (pm := pm) (by omega) hok hk he hF (3 + y) (σ := σ4)
    (by rw [r4 _ (by decide), f3 _ (by simp [ArgOwn]), f2 _ (by simp [ArgOwn]), v1])
    (by rw [r4 _ (by decide), f3 _ (by simp [ArgOwn]), v2])
    (by rw [r4 _ (by decide), v3]) (by rw [g4 _ (by decide)]; exact hB) (by rw [g4 _ (by decide)]; exact hL)
    (by rw [g4 _ (by decide)]; exact hO) (by rw [g4 _ (by decide)]; exact hU)
  have k5 : ∀ j, (j < 400 ∨ 709 < j) → j ≠ LOG → j ≠ BUDGET → j ≠ ORC → σ5 j = σ0 j := fun j hj hL hB hO => by
    rw [wK j (show Keep j from ⟨by simp only [Own, LOG, BUDGET] at hL hB ⊢; omega, by omega, hO⟩), g4 j hj]
  have k5' : ∀ j, j = 400 ∨ j = 401 ∨ j = 609 → σ5 j = σ4 j := fun j hj =>
    wK j (show Keep j from ⟨by simp only [Own, LOG, BUDGET]; omega, by omega, by simp only [ORC]; omega⟩)
  rw [seqS_app, seqS_done _ (by rw [seg_eq]; exact e5)]
  -- the wait for the supervisor
  have a5 : σ5 ANS = .arr [aj, .bool w] := by rw [k5 _ (by decide) (by decide) (by decide) (by decide)]; exact hAns
  obtain ⟨σ6, e6, l6, b6, a6, k6⟩ : ∃ σ6, ev c (.eff .wait [.var 403]) σ5 = .ok (.v aj, σ6) ∧
      σ6 LOG = .arr (reqs nw J pm ++ List.replicate (O.length + 1) (rqGet 1) ++ [rqJoin 0]) ∧
      σ6 BUDGET = .int ((1 + y : Nat) + 1) ∧ σ6 ANS = .arr [.bool w] ∧
      ∀ j, j ≠ LOG → j ≠ BUDGET → j ≠ ANS → σ6 j = σ5 j := by
    have hb : (0 : Int) < 3 + (y : Int) := by omega
    refine ⟨?st, ?heq, ?_, ?_, ?_, ?_⟩
    case heq =>
      simp [ev, seqL, seqV, ret1, effect, answer, perform, w403, a5, wB, hb]
      exact rfl
    · simp (disch := decide) [logs, wL]
    · simp (disch := decide); omega
    · simp
    · intro j h1 h2 h3; simp (disch := assumption) [logs]
  rw [seqS_v e6]
  rw [show seqS c [] σ6 (ev c tailE) = ev c tailE σ6 from rfl]
  -- the trace file
  have p6 : ∀ j, j = 400 ∨ j = 401 ∨ j = 609 → σ6 j = σ4 j := fun j hj => by
    rw [k6 j (by simp only [LOG]; omega) (by simp only [BUDGET]; omega) (by simp only [ANS]; omega), k5' j hj]
  obtain ⟨σ7, e7, l7, b7, k7⟩ := save_ev c (σ := σ6) (path := path) (nw := nw) (nj := J) (k := 1 + y) (w := w)
    (by rw [p6 _ (by decide)]; simp [σ4])
    (by rw [p6 _ (by decide), r4 _ (by decide), f3 _ (by simp [ArgOwn]), f2 _ (by simp [ArgOwn]), v1])
    (by rw [p6 _ (by decide), r4 _ (by decide), f3 _ (by simp [ArgOwn]), v2])
    (by rw [k6 _ (by decide) (by decide) (by decide), w408])
    (by rw [k6 _ (by decide) (by decide) (by decide), w409]) fw (by simp [fits]; omega)
    hbs a6 b6
  rw [tailE, ite_ev e7]
  have o7 : ∀ j, j = 408 ∨ j = 410 ∨ j = 609 → σ7 j = σ6 j := fun j hj =>
    k7 j (by omega) (by simp only [LOG]; omega) (by simp only [BUDGET]; omega) (by simp only [ANS]; omega)
  have x408 : σ7 408 = .arr (stepsV O) := by rw [o7 _ (by decide), k6 _ (by decide) (by decide) (by decide), w408]
  have x410 : σ7 410 = .int 0 := by rw [o7 _ (by decide), k6 _ (by decide) (by decide) (by decide), w410]
  have x609 : σ7 609 = bytesV path := by rw [o7 _ (by decide), p6 _ (by decide)]; simp [σ4]
  have hL7 : σ7 LOG = .arr (reqs nw J pm ++ List.replicate (O.length + 1) (rqGet 1) ++
      [rqJoin 0, rqWrite (bytesV path) (.arr bs)]) := by rw [l7]; simp [logs, l6]
  have hb7 : (0 : Int) < 1 + (y : Int) := by omega
  cases w
  · refine ⟨bs, ?fA, hbs, ?runA, ?logA⟩
    case runA =>
      simp [failE, ev, seqS, seqL, seqV, ret1, effect, perform, x609, b7, hb7]
      exact rfl
    case logA => simp (disch := decide) [logs, hL7, report]
  · refine ⟨bs, ?fB, hbs, ?runB, ?logB⟩
    case runB =>
      simp (disch := decide) [okE, ev, seqS, seqL, seqV, ret1, effect, perform, x408, x410, x609, b7, hb7, need,
        deref, asArr, bop, asBool, logs_other]
      exact rfl
    case logB => simp (disch := decide) [logs, hL7, report]

end OptArgs
