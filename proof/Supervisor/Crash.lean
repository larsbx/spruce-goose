import Supervisor.Shell

/-!
# Each job crashes at most once

A worker crashes only when `poisoned(pm, job, attempt)`, which needs `attempt == 0`;
the supervisor counts a job's crashes in `attempts`. So a job crashes on its first
attempt at most, and the live system reports at most `nj` crashes, in any
interleaving. This turns the crash budget `B` of `Live.shell_terminates` from a
hypothesis into a fact.

The potential: a job is *fresh* while its attempt count is 0 and no CRASH for the
worker holding it is in flight. `crashes + #fresh ≤ J` is invariant: a crash turns
one fresh job stale, and no step makes a stale job fresh.
-/

namespace Supervisor.Live

open GooseRt Supervisor.CoreRefines

-- ---- counting ---------------------------------------------------------------------

theorem count_le (n : Nat) (p : Nat → Bool) : count n p ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => simp only [count]; split <;> omega

theorem count_mono {n : Nat} {p q : Nat → Bool} (h : ∀ i, i < n → p i = true → q i = true) :
    count n p ≤ count n q := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    have := ih (fun i hi => h i (by omega))
    by_cases hp : p n = true
    · simp [hp, h n (by omega) hp]; omega
    · simp at hp; simp [hp]; split <;> omega

theorem count_lt {n : Nat} {p q : Nat → Bool} (h : ∀ i, i < n → p i = true → q i = true) {x : Nat}
    (hx : x < n) (hq : q x = true) (hp : p x = false) : count n p + 1 ≤ count n q := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [count]
    by_cases hxn : x = n
    · subst hxn; simp [hq, hp]; exact count_mono (fun i hi => h i (by omega))
    · have := ih (fun i hi => h i (by omega)) (by omega)
      by_cases hpn : p n = true
      · simp [hpn, h n (by omega) hpn]; omega
      · simp at hpn; simp [hpn]; split <;> omega

theorem count_two {n : Nat} {p : Nat → Bool} {a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (pa : p a = true) (pb : p b = true) : 2 ≤ count n p := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [count]
    by_cases han : a = n
    · subst han; have := count_pos (show b < a by omega) pb; simp [pa]; omega
    · by_cases hbn : b = n
      · subst hbn; have := count_pos (show a < b by omega) pa; simp [pb]; omega
      · have := ih (by omega) (by omega); split <;> omega

-- ---- holders and tokens -------------------------------------------------------------

theorem slot_lt {g : Core.Sup} {y j : Nat} (h : (abs g).slot y = .busy j) : y < (abs g).W := by
  by_cases hy : y < g.slot.length
  · exact hy
  · simp only [abs] at h; rw [List.getElem?_eq_none (by omega)] at h; simp at h

/-- A job has one holder. -/
theorem holder_unique {g : Core.Sup} (hI : Supervisor.Inv (abs g)) {y y' j : Nat} (h : (abs g).slot y = .busy j)
    (h' : (abs g).slot y' = .busy j) : y = y' := by
  by_cases hne : y = y'
  · exact hne
  · exfalso
    have hy := slot_lt h; have hy' := slot_lt h'
    have h1 := (held_alone hI hy h).2.1
    have h2 := count_two (p := fun w => decide ((abs g).slot w = .busy j)) hy hy' hne (by simp [h]) (by simp [h'])
    simp only [holders] at h1; omega

theorem key_crash {r : Core.Rec} (h : r.kind = Core.CRASH) : keyOf r = .wk r.w := (keyOf_kind (r := r)).2.2.1 h

/-- A worker's one token is either in the inbox or a running monitor. -/
theorem inbox_mon {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {r : Core.Rec} (hr : r ∈ c.inbox)
    {m : Int × Int} (hm : m ∈ c.mons) (hk : keyOf r = .wk m.1) : False := by
  have h1 : 1 ≤ (c.inbox.map keyOf).count (.wk m.1) :=
    count_pos_of_mem (List.mem_map.mpr ⟨r, hr, hk⟩)
  have h2 : 1 ≤ (c.mons.map (fun m => Key.wk m.1)).count (.wk m.1) :=
    count_pos_of_mem (List.mem_map.mpr ⟨m, hm, rfl⟩)
  have := hG.tok (.wk m.1); have := want_le (abs c.sh.s) (.wk m.1)
  simp only [keys, List.count_append] at *; omega

/-- The record at the head of the inbox is its key's only token. -/
theorem head_alone {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {r : Core.Rec} {rest : List Core.Rec}
    (hin : c.inbox = r :: rest) : (∀ r' ∈ rest, keyOf r' ≠ keyOf r) ∧ ∀ m ∈ c.mons, Key.wk m.1 ≠ keyOf r := by
  have hc := count_keys_cons hin (keyOf r)
  have := hG.tok (keyOf r); have := want_le (abs c.sh.s) (keyOf r)
  simp only [ite_true] at hc
  have h0 : (rest.map keyOf ++ c.mons.map (fun m => Key.wk m.1)).count (keyOf r) = 0 := by omega
  rw [List.count_eq_zero] at h0
  exact ⟨fun r' hr' he => h0 (List.mem_append_left _ (List.mem_map.mpr ⟨r', hr', he⟩)),
    fun m hm he => h0 (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, he⟩))⟩

-- ---- the potential --------------------------------------------------------------------

/-- A CRASH for the worker holding `j` is in flight. -/
def crashIn (c : Cfg) (j : Nat) : Prop :=
  ∃ r ∈ c.inbox, r.kind = Core.CRASH ∧ 0 ≤ r.w ∧ (abs c.sh.s).slot r.w.toNat = .busy j

open Classical in
/-- `j` has not crashed: no attempt counted, none in flight. -/
noncomputable def fresh (c : Cfg) (j : Nat) : Bool := decide (c.sh.attempts.getD j 0 = 0 ∧ ¬ crashIn c j)

noncomputable def Ψ (c : Cfg) : Nat := count (abs c.sh.s).J (fresh c)

def AttNN (c : Cfg) : Prop := ∀ a ∈ c.sh.attempts, 0 ≤ a

theorem fresh_iff {c : Cfg} {j : Nat} : fresh c j = true ↔ c.sh.attempts.getD j 0 = 0 ∧ ¬ crashIn c j := by
  simp [fresh]

theorem psi_mono {c c' : Cfg} (hJ : (abs c'.sh.s).J = (abs c.sh.s).J)
    (h : ∀ j, c'.sh.attempts.getD j 0 = 0 → c.sh.attempts.getD j 0 = 0 ∧ (crashIn c j → crashIn c' j)) :
    Ψ c' ≤ Ψ c := by
  unfold Ψ; rw [hJ]
  refine count_mono (fun j _ hf => ?_)
  rw [fresh_iff] at hf ⊢
  obtain ⟨h1, h2⟩ := h j hf.1
  exact ⟨h1, fun hc => hf.2 (h2 hc)⟩

/-- Same state, a longer inbox. -/
theorem crashIn_grow {c c' : Cfg} (hsh : c'.sh = c.sh) (hin : ∀ r ∈ c.inbox, r.kind = Core.CRASH → r ∈ c'.inbox)
    {j : Nat} (h : crashIn c j) : crashIn c' j := by
  obtain ⟨r, hr, hk, hw, hb⟩ := h
  exact ⟨r, hin r hr hk, hk, hw, by rw [hsh]; exact hb⟩

theorem att_getD_set {l : List Int} {i j : Nat} {v : Int} :
    (l.set i v).getD j 0 = if i = j ∧ i < l.length then v else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j <;> simp [h]
  by_cases hl : j < l.length <;> simp [hl, List.getElem?_eq_getElem, List.getElem?_eq_none]

/-- Receiving an event changes no running monitor's attempt count: an accepted CRASH
counts one for the job its worker held, and that worker has no monitor. -/
theorem att_recv {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {r : Core.Rec} {rest : List Core.Rec}
    (hin : c.inbox = r :: rest) (hpr : r.kind < Wire.PROBE) {x : Int} {sh' : Core.Shell}
    (hr : (Core.receive r).run c.sh = some ((true, x), sh')) :
    ∀ m ∈ c.mons, sh'.attempts[m.2.toNat]? = c.sh.attempts[m.2.toNat]? := by
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  obtain ⟨-, hml⟩ := head_alone hG hin
  intro m hm
  rcases receive_att c.sh hW hI hG.att hG.sb r hpr (hG.room hin) hr with ⟨-, hkc, j0, hw0, hb0, hj0, hset⟩ | ⟨-, hsame⟩
  · rw [hset, List.getElem?_set]
    split
    · rename_i he
      obtain ⟨hw1, hj1, hb1⟩ := hG.mm m hm
      have := holder_unique hI hb0 (he ▸ hb1)
      exact absurd (by rw [key_crash hkc]; congr 1; omega) (hml m hm)
    · rfl
  · rw [hsame]

/-- **No step but a crash lowers the potential's complement**: every other step keeps
`J`, keeps the attempts non-negative and makes no stale job fresh; and it changes no
running monitor's attempt count. -/
theorem psi_step {nw nj : Int} {c c' : Cfg} (hG : Good nw nj c) (hN : AttNN c) (hs : Step c c')
    (hok : c'.pc ≠ .halted ∧ c'.pc ≠ .aborted) (hcr : c'.crashes = c.crashes) :
    (abs c'.sh.s).J = (abs c.sh.s).J ∧ AttNN c' ∧ Ψ c' ≤ Ψ c ∧
      ∀ m ∈ c'.mons, c'.sh.attempts[m.2.toNat]? = c.sh.attempts[m.2.toNat]? := by
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  -- steps that keep the state and do not shrink the CRASHes in flight
  have same : ∀ {c' : Cfg}, c'.sh = c.sh → (∀ r ∈ c.inbox, r.kind = Core.CRASH → r ∈ c'.inbox) →
      (∀ m ∈ c'.mons, True) →
      (abs c'.sh.s).J = (abs c.sh.s).J ∧ AttNN c' ∧ Ψ c' ≤ Ψ c ∧
        ∀ m ∈ c'.mons, c'.sh.attempts[m.2.toNat]? = c.sh.attempts[m.2.toNat]? := by
    intro c' hsh hin _
    refine ⟨by rw [hsh], by unfold AttNN; rw [hsh]; exact hN, psi_mono (by rw [hsh]) ?_, fun _ _ => by rw [hsh]⟩
    intro j hj; rw [hsh] at hj; exact ⟨hj, crashIn_grow hsh hin⟩
  cases hs with
  | finish hp hf => exact same (finished_same hf) (fun r hr _ => hr) (fun _ _ => trivial)
  | finishFault => exact absurd rfl hok.2
  | stop => exact absurd rfl hok.1
  | refuse => exact absurd rfl hok.1
  | recvFault => exact absurd rfl hok.2
  | dispFault => exact absurd rfl hok.2
  | crash => simp at hcr
  | complete hm => exact same rfl (fun r hr _ => List.mem_append_left _ hr) (fun _ _ => trivial)
  | probe hp hf hin hk hpr =>
    refine same (finished_same hf) (fun r hr hkr => ?_) (fun _ _ => trivial)
    rw [hin] at hr; rcases List.mem_cons.mp hr with h | h
    · subst h; simp [Core.CRASH, Wire.PROBE] at hkr hpr; omega
    · exact h
  | idle hp hd hw =>
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, -⟩ | ⟨w, j, g', hw0, -, -, -, -, -, a, -, h⟩
    · rw [h] at hd; obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
      exact same rfl (fun r hr _ => hr) (fun _ _ => trivial)
    · rw [h] at hd; have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hd)).1).1; omega
  | spawn hp hd hw =>
    rcases dispatch_spec c.sh hW hI hG.att with ⟨h, -⟩ | ⟨w', j', g', hw0, hj0, h1, h2, hW', hI', a', -, h⟩
    · rw [h] at hd; have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hd)).1).1; omega
    rw [h] at hd
    obtain ⟨hwja, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, -⟩ := Prod.mk.inj hwja
    obtain ⟨ev, hte, hap⟩ := step_accept (by simp [Core.TAKE, Wire.PROBE]) h2
    rw [show Core.TAKE = 1 from rfl, toEv_take hw0 hj0] at hte
    cases (Option.some.inj hte)
    have hidle : (abs c.sh.s).slot w'.toNat = .idle := by
      have := hap; simp only [apply] at this; split at this
      · rename_i hc; exact hc.2.1
      · simp at this
    have hfr := apply_frame hap
    refine ⟨hfr.2.1, hN, psi_mono hfr.2.1 (fun j hj => ⟨hj, ?_⟩), fun _ _ => rfl⟩
    rintro ⟨r, hr, hk, hw, hb⟩
    refine ⟨r, hr, hk, hw, ?_⟩
    have hne : r.w.toNat ≠ w'.toNat := by intro he; rw [he, hidle] at hb; simp at hb
    show (abs g').slot r.w.toNat = _
    rw [hfr.2.2.2.1 _ (by simp [evW]; omega)]; exact hb
  | recv hp hf hin hk hpr hr =>
    rename_i sh sh' r rest x
    have hsh := finished_same hf; subst hsh
    obtain ⟨b, g', att, h1, h2, hW', hI', hatt, hrecv⟩ := receive_spec c.sh hW hI hG.att hG.sb r hpr (hG.room hin)
    have hsh' := hr; rw [hrecv] at hsh'
    obtain ⟨hbx, rfl⟩ := Prod.mk.inj (Option.some.inj hsh'); obtain ⟨rfl, -⟩ := Prod.mk.inj hbx
    obtain ⟨ev, hte, hap⟩ := step_accept hpr h2
    have hfr := apply_frame hap
    have hJ : (abs g').J = (abs c.sh.s).J := hfr.2.1
    obtain ⟨hal, hml⟩ := head_alone hG hin
    -- a CRASH in the rest of the inbox is for a worker the event does not touch
    have untouched : ∀ r' ∈ rest, r'.kind = Core.CRASH → 0 ≤ r'.w → ∀ j, (abs c.sh.s).slot r'.w.toNat = .busy j →
        (abs g').slot r'.w.toNat = .busy j := by
      intro r' hr' hk' hw' j hb
      rw [hfr.2.2.2.1]; · exact hb
      intro he
      rcases toEv_cases hte with ⟨-, -, rfl⟩ | ⟨hkt, -, -, rfl⟩ | ⟨hkc, hw0, -, rfl⟩ | ⟨hkc, hw0, rfl⟩ | ⟨hkr, hw0, rfl⟩
      · simp [evW] at he
      · have := (keyOf_kind (r := r)).2.2.2.2.1 hkt
        have h1 := hG.tok .junk; simp [want] at h1
        have : 1 ≤ (keys c).count .junk := count_pos_of_mem (by simp [keys, hin, ← this])
        omega
      · simp [evW] at he
        exact hal r' hr' (by rw [key_crash hk', (keyOf_kind (r := r)).2.1 hkc]; congr 1; omega)
      · simp [evW] at he
        exact hal r' hr' (by rw [key_crash hk', key_crash hkc]; congr 1; omega)
      · simp [evW] at he
        have := hap; simp only [apply] at this; split at this
        · rename_i hc; rw [he] at hc; rw [hc.2] at hb; simp at hb
        · simp at this
    rcases receive_att c.sh hW hI hG.att hG.sb r hpr (hG.room hin) hr with ⟨-, hkc, j0, hw0, hb0, hj0, hset⟩ | ⟨hbk, hsame⟩
    · -- an accepted CRASH: `j0`'s attempts go up by one
      simp only at hset
      refine ⟨hJ, ?_, psi_mono hJ (fun j hj => ?_), fun m hm => ?_⟩
      · intro a ha; simp only at ha; rw [hset] at ha
        rcases List.mem_or_eq_of_mem_set ha with h | h
        · exact hN a h
        · subst h
          have : 0 ≤ c.sh.attempts.getD j0 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0]; exact hN _ (List.getElem_mem _)
          omega
      · simp only at hj; rw [hset, att_getD_set] at hj
        by_cases hjj : j0 = j
        · subst hjj; rw [if_pos ⟨rfl, hj0⟩] at hj
          have : 0 ≤ c.sh.attempts.getD j0 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0]; exact hN _ (List.getElem_mem _)
          omega
        · simp [hjj] at hj
          refine ⟨hj, ?_⟩
          rintro ⟨r', hr', hk', hw', hb⟩
          rw [hin] at hr'; rcases List.mem_cons.mp hr' with h | h
          · subst h; rw [hb0] at hb; simp at hb; omega
          · exact ⟨r', List.mem_append_left _ h, hk', hw', untouched r' h hk' hw' j hb⟩
      · simp only at hm ⊢; rw [hset, List.getElem?_set]
        split
        · rename_i he
          obtain ⟨hw1, hj1, hb1⟩ := hG.mm m hm
          have := holder_unique hI hb0 (he ▸ hb1)
          exact absurd (by rw [key_crash hkc]; congr 1; omega) (hml m hm)
        · rfl
    · simp only at hsame
      refine ⟨hJ, by unfold AttNN; dsimp only; rw [hsame]; exact hN, psi_mono hJ (fun j hj => ?_),
        fun m _ => by dsimp only; rw [hsame]⟩
      simp only at hj; rw [hsame] at hj
      refine ⟨hj, ?_⟩
      rintro ⟨r', hr', hk', hw', hb⟩
      rw [hin] at hr'; rcases List.mem_cons.mp hr' with h | h
      · subst h; rcases hbk with hb | hb
        · simp at hb
        · exact (hb hk').elim
      · exact ⟨r', List.mem_append_left _ h, hk', hw', untouched r' h hk' hw' j hb⟩

/-- **A crash of a first attempt turns one fresh job stale.** -/
theorem psi_crash {nw nj : Int} {c : Cfg} (hG : Good nw nj c) {l₁ l₂ : List (Int × Int)} {w j : Int}
    (hm : c.mons = l₁ ++ (w, j) :: l₂) (h0 : c.sh.attempts.getD j.toNat 0 = 0) :
    Ψ { c with mons := l₁ ++ l₂, inbox := c.inbox ++ [⟨Core.CRASH, w, -1⟩], crashes := c.crashes + 1 } + 1 ≤ Ψ c := by
  obtain ⟨hW, hI, -⟩ := greach hG.reach
  have hmem : (w, j) ∈ c.mons := by rw [hm]; simp
  obtain ⟨hw, hj, hb⟩ := hG.mm _ hmem
  simp only at hw hj hb
  have hjJ := (held_alone hI (slot_lt hb) hb).1
  refine count_lt (fun i _ hf => ?_) hjJ ?_ ?_
  · rw [fresh_iff] at hf ⊢
    exact ⟨hf.1, fun ⟨r, hr, hk, hw, hb⟩ => hf.2 ⟨r, List.mem_append_left _ hr, hk, hw, hb⟩⟩
  · rw [fresh_iff]
    refine ⟨h0, ?_⟩
    rintro ⟨r, hr, hk, hrw, hrb⟩
    have := holder_unique hI hrb hb
    exact inbox_mon hG hr hmem (by rw [key_crash hk]; congr 1; omega)
  · rw [Bool.eq_false_iff]; intro hf; rw [fresh_iff] at hf
    exact hf.2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, hw, hb⟩

end Supervisor.Live
