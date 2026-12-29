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
open GS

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

end OptArgs
