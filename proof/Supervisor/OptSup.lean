import Supervisor.OptThreads
import Supervisor.Shell

/-!
# The optimized supervisor thread, observed

The supervisor's tree (`CoreOpt.sp7`) against its machine (`Threads.supervisor_at`),
as `OptThreads` relates the other threads: the same requests in the same order.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptSup
open GS GooseRt Threads OptRefines OptThreads Supervisor.CoreRefines OptCalls Supervisor.Live

theorem su_ne (σ : Store) {x y : Nat} (v : V) (h : y ≠ x) : GS.upd σ x v y = σ y := by
  simp [GS.upd, h]

theorem su_eq (σ : Store) (x : Nat) (v : V) : GS.upd σ x v x = v := by simp [GS.upd]

/-- `receive`, called from the supervisor on its `Shell`. -/
theorem recv_call (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) (hR : σ R = encShell sh)
    (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) (hS : SB sh) (hA : sh.attempts.length = sh.s.job.length)
    (hk : r.kind < Supervisor.Wire.PROBE) (hB : r.kind = Core.CRASH → sh.s.crashes < 2147483647)
    {b : Bool} {x : Int} {sh' : Core.Shell} (hr : (Core.receive r).run sh = some ((b, x), sh')) :
    ∃ σ', calls CoreOpt.prog (n + 2) 29 [.ref R [], encRec r] σ = .ok (.v (.tup [.bool b, .int x]), σ') ∧
      σ' R = encShell sh' ∧ ∀ j, j ≠ R → (j < 56 ∨ 112 < j) → σ' j = σ j := by
  have hD : Does (n + 1) 29 [.ref R [], encRec r] 56 112 sh (.tup [.bool b, .int x]) sh' :=
    does_of (ps := [102, 103]) (body := CoreOpt.sp29.2) rfl _ (fun (p : Bool × Int) => V.tup [.bool p.1, .int p.2])
      (b, x) sh sh' fun σ hσ => by
        refine ⟨upd (upd σ 102 (.ref R [])) 103 (encRec r), by simp [argv, bindAll, upd],
          fun j _ hl => by rw [su_ne _ _ (by omega), su_ne _ _ (by omega)], ?_⟩
        have h := receive_ok n sh r (upd (upd σ 102 (.ref R [])) 103 (encRec r)) ⟨hW, hI, hS, hA, by simp [upd], by simp [upd],
          by simp [upd, R, hσ]⟩ hk hB
        simp only [RecvAg, hr] at h; exact h
  obtain ⟨f, hf⟩ := hD
  exact ⟨f σ, hf σ hR⟩

/-- `dispatch`, called from the supervisor on its `Shell`. -/
theorem disp_call (n : Nat) (sh : Core.Shell) (σ : Store) (hR : σ R = encShell sh)
    (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) (hA : sh.attempts.length = sh.s.job.length)
    {w j a : Int} {sh' : Core.Shell} (hd : Core.dispatch.run sh = some ((w, j, a), sh')) :
    ∃ σ', calls CoreOpt.prog (n + 2) 30 [.ref R []] σ = .ok (.v (.tup [.int w, .int j, .int a]), σ') ∧
      σ' R = encShell sh' ∧ ∀ i, i ≠ R → (i < 56 ∨ 126 < i) → σ' i = σ i := by
  have hD : Does (n + 1) 30 [.ref R []] 56 126 sh (.tup [.int w, .int j, .int a]) sh' :=
    does_of (ps := [113]) (body := CoreOpt.sp30.2) rfl _ (fun (p : Int × Int × Int) => V.tup [.int p.1, .int p.2.1, .int p.2.2])
      (w, j, a) sh sh' fun σ hσ => by
        refine ⟨upd σ 113 (.ref R []), by simp [argv, bindAll], fun i _ hl => by rw [su_ne _ _ (by omega)], ?_⟩
        have h := dispatch_ok n sh hW hI hA (upd σ 113 (.ref R [])) (by simp [upd]) (by simp [upd, R, hσ])
        simp only [hd] at h; exact h
  obtain ⟨f, hf⟩ := hD
  exact ⟨f σ, hf σ hR⟩

/-! ## The supervisor's loop body, in named parts -/

/-- "every job is done, and no restart is owed", inlined. -/
def finE : E :=
  (.inl 14 (.blk [(.decl [214] (.addr (.var 204)))] (.and (.inl 15 (.blk [(.decl [215] (.addr (.fld (.var 214) 0))), (.forA 216 (.fld (.var 215) 1) CoreOpt.sp7_b4)] (.lit (.bool true)))) (.bin .eq 0 (.fld (.var 214) 2) (.lit (.int (0 : Int)))))))

/-- The probe branch (no probe reaches the live supervisor's queue). -/
def probeE : E :=
  (.blk [(.decl [218] (.fld (.var 204) 0)), (.inl 10 (.blk [(.decl [219] (.var 217)), (.decl [220] (.inl 16 (.blk [(.decl [221] (.addr (.var 218))), (.decl [222] (.mk 0 [(.bin .sub 32 (.fld (.var 217) 0) (.lit (.int (8 : Int)))), (.fld (.var 217) 1), (.fld (.var 217) 2)])), (.decl [223, 224] (.call 17 [(.var 222)]))] (.ite (.var 224) (.blk [(.decl [225] (.disp 0 [18,  20,  23,  25,  26] [(.var 223),  (.var 221)])), (.inl 28 (.blk [(.decl [226] (.var 221)), (.decl [227] (.lit (.int (0 : Int)))), (.forA 228 (.fld (.var 226) 0) CoreOpt.sp7_b5), (.forN 235 (.len (.fld (.var 226) 1)) CoreOpt.sp7_b6), (.assert (.bin .eq 0 (.bin .sub 64 (.fld (.var 226) 2) (.fld (.var 226) 3)) (.var 227)))] (.lit .unit)))] (.var 225)) (.blk [(.ret 16 [(.lit (.bool false))])] (.lit .unit)))))), (.decl [240] (.addr (.fld (.var 204) 0))), (.decl [241] (.mk 0 [(.var 219), (.var 220), (.arrLit [])])), (.inl 11 (.blk [(.decl [242] (.var 240)), (.decl [243] (.addr (.fld (.var 241) 2))), (.clear (.var 243)), (.push 82 (.var 243) (.fld (.var 242) 2)), (.push 82 (.var 243) (.fld (.var 242) 3)), (.forA 244 (.fld (.var 242) 0) CoreOpt.sp7_b8)] (.forA 247 (.fld (.var 242) 1) CoreOpt.sp7_b9))), (.eff (.qput 1) [(.var 241)])] (.lit .unit))), .cont] (.lit .unit))

def stopS : E := .ite (.bin .eq 0 (.fld (.var 217) 0) (.lit (.int (6 : Int)))) (.blk [.brk] (.lit .unit)) (.lit .unit)
def probeS : E := .ite (.bin .ge 0 (.fld (.var 217) 0) (.lit (.int (8 : Int)))) probeE (.lit .unit)
def recvS : E := .decl [249, 250] (.call 29 [(.addr (.var 204)), (.var 217)])

/-- `emit` inlined at `src`/`m`, with `alpha`'s ids. -/
def emitE (dr dm src m : Nat) (mkr : E) (okE : E) (sr o x xd xb y yd : Nat) : List E :=
  [.decl [src] (.addr (.fld (.var 204) 0)), .decl [m] (.mk 0 [mkr, okE, (.arrLit [])]),
   alphaE src sr m o x xd xb y yd, .eff (.qput 1) [(.var m)]]

def recvEmit : E := .inl 10 (.blk ([.decl [251] (.var 217), .decl [252] (.var 249)] ++
  emitE 0 0 253 254 (.var 251) (.var 252) 255 256 257 258 259 260 261) (.lit .unit))

def restartS : E := .ite (.bin .ge 0 (.var 250) (.lit (.int (0 : Int))))
  (.blk [(.eff (.qput 0) [(.mk 0 [(.lit (.int (4 : Int))), (.var 250), (.lit (.int (-1 : Int)))])])] (.lit .unit)) (.lit .unit)

def tailE : E := .ite (.var 202) (.blk [] (.ite (.var 249) (.blk [restartS] (.loopE CoreOpt.sp7_b12))
  (.blk [.brk] (.lit .unit)))) (.blk [.cont] (.lit .unit))

def bodyE : E := .blk [.decl [217] (.eff (.qget 0) []), stopS, probeS, recvS, recvEmit] tailE

theorem b3_eq : CoreOpt.sp7_b3 = .blk [] (.ite (.not (.and (.var 202) finE)) bodyE (.blk [.brk] (.lit .unit))) := rfl

def takeEmit : E := .inl 10 (.blk ([.decl [265] (.mk 0 [(.lit (.int (1 : Int))), (.var 262), (.var 263)])] ++
  emitE 0 0 266 267 (.var 265) (.lit (.bool true)) 268 269 270 271 272 273 274) (.lit .unit))

def spawnS : E := .eff (.spawn 32) [(.var 262), (.var 263), (.var 264), (.var 203)]

theorem b12_eq : CoreOpt.sp7_b12 = .blk [.decl [262, 263, 264] (.call 30 [(.addr (.var 204))]),
    .ite (.bin .ge 0 (.var 262) (.lit (.int (0 : Int)))) (.blk [takeEmit, spawnS] (.lit .unit))
      (.blk [.brk] (.lit .unit))] (.lit .unit) := rfl

theorem b4_ev (c : Calls) (σ : Store) (x : Core.JobSt) :
    ev c CoreOpt.sp7_b4 (GS.upd σ 216 (encJob x)) =
      if x = .Done then .ok (.v .unit, GS.upd σ 216 (encJob x))
      else .ok (.ret 15 (.bool false), GS.upd σ 216 (encJob x)) := by
  cases x <;> simp [CoreOpt.sp7_b4, ev, seqV, seqS, seqL, need, ret1, deref, bop, encJob, veq, su_eq, asBool]

/-- The all-done loop: it falls through iff every job is `Done`. -/
theorem done_loop (c : Calls) (js : List Core.JobSt) (σ : Store) :
    ∃ σ', (∀ j, j ≠ 216 → σ' j = σ j) ∧
      loop (fun v σ => ev c CoreOpt.sp7_b4 (GS.upd σ 216 v)) (js.map encJob) σ =
        if ∀ x ∈ js, x = .Done then .ok (.v .unit, σ') else .ok (.ret 15 (.bool false), σ') := by
  induction js generalizing σ with
  | nil => exact ⟨σ, fun _ _ => rfl, by simp [loop, ret1]⟩
  | cons x xs ih =>
    obtain ⟨σ', hf, he⟩ := ih (GS.upd σ 216 (encJob x))
    by_cases hx : x = .Done
    · refine ⟨σ', fun j hj => by rw [hf j hj, su_ne _ _ hj], ?_⟩
      simp only [List.map_cons, loop, b4_ev, hx, ite_true]
      rw [← hx, he]; simp [hx]
    · refine ⟨GS.upd σ 216 (encJob x), fun j hj => su_ne _ _ hj, ?_⟩
      simp [loop, b4_ev, hx]

/-- "finished", inlined: every job done and no restart owed. -/
theorem fin_ev (c : Calls) (σ : Store) (sh : Core.Shell) (h : σ 204 = encShell sh) :
    ∃ σ', ev c finE σ = .ok (.v (.bool (decide (∀ x ∈ sh.s.job, x = .Done) && decide (sh.pending = 0))), σ') ∧
      ∀ j, j ≠ 214 → j ≠ 215 → j ≠ 216 → σ' j = σ j := by
  obtain ⟨σ', hf, he⟩ := done_loop c sh.s.job
    (GS.upd (GS.upd σ 214 (.ref 204 [])) 215 (.ref 204 [0]))
  have h1 : σ' 214 = .ref 204 [] := by rw [hf 214 (by decide)]; simp [GS.upd]
  have h2 : σ' 204 = encShell sh := by rw [hf 204 (by decide)]; simp [GS.upd, h]
  refine ⟨σ', ?_, fun j a b d => by rw [hf j d]; simp [GS.upd, a, b]⟩
  simp only [finE, ev, seqV, seqS, seqL, seqP, need, ret1, bindAll, h]
  simp [deref, getAt, asTag, asArr, su_eq, su_ne, h, encShell, encSup, GS.upd]
  rw [he]
  by_cases hd : ∀ x ∈ sh.s.job, x = .Done
  · simp only [eq_true hd, ite_true]
    simp [asBool, h1, h2, getAt, asTag, encShell, bop]
    by_cases hp : sh.pending = 0 <;> simp [hp]
  · simp only [eq_false hd, ite_false]
    simp [asBool, hd]

/-- `shell_new`, inlined. -/
def shellNewE : E :=
  (.inl 8 (.blk [(.decl [205] (.var 200)), (.decl [206] (.var 201)), (.decl [207] (.mk 0 [(.inl 9 (.blk [(.decl [208] (.var 205)), (.decl [209] (.var 206)), (.assert (.and (.and (.and (.bin .ge 0 (.var 208) (.lit (.int (1 : Int)))) (.bin .le 0 (.var 208) (.lit (.int (16 : Int))))) (.bin .ge 0 (.var 209) (.lit (.int (1 : Int))))) (.bin .le 0 (.var 209) (.lit (.int (64 : Int)))))), (.decl [210] (.mk 0 [(.arrLit []), (.arrLit []), (.lit (.int (0 : Int))), (.lit (.int (0 : Int)))])), (.forN 211 (.var 208) CoreOpt.sp7_b0), (.forN 212 (.var 209) CoreOpt.sp7_b1), (.ret 9 [(.var 210)])] (.lit .unit))), (.arrLit []), (.lit (.int (0 : Int)))])), (.forN 213 (.var 206) CoreOpt.sp7_b2)] (.var 207)))

def emitCallE (k : Int) : E := .call 10 [(.mk 0 [(.lit (.int k)), (.lit (.int (-1 : Int))), (.lit (.int (-1 : Int)))]),
  (.lit (.bool true)), (.addr (.fld (.var 204) 0))]

theorem sp7_eq : CoreOpt.sp7 = ([200, 201, 202, 203], .blk [.decl [204] shellNewE, emitCallE (-1),
    .loopE CoreOpt.sp7_b3, emitCallE 7] (.lit .unit)) := rfl

/-! ## Observing a result -/

/-- How a run of the thread's body ends, as `oobs` reads it. -/
def obsR : Res → Option (List V × Fin)
  | .ok (.halt, σ') => (asArr (σ' LOG)).map (·, .halt)
  | .ok (.v _, σ') => (asArr (σ' LOG)).map (·, .exit)
  | .ok _ => none
  | .error .abort => some ([], .abort)
  | .error _ => none

def cat (pre : List V) (x : List V × Fin) : List V × Fin := (pre ++ x.1, x.2)

/-- The code's result `r` shows the machine's requests from `s` on, after `pre`. -/
def Sim (r : Res) (pre : List V) (s : St) (O : List Core.Rec) (b : Nat) : Prop :=
  ∃ N, Eqv (obsR r) ((mobs N s O b).map (cat pre))

/-- The supervisor's variables and the thread's reserved slots, against the machine's `l`. -/
structure SR (l : supervisorL) (O : List Core.Rec) (b F : Nat) (pre : List V) (σ : Store) : Prop where
  live : σ 202 = .bool l.live
  pm : σ 203 = .int l.pm
  sh : σ 204 = encShell l.sh
  orc : σ ORC = .arr (O.map encRec)
  bud : σ BUDGET = .int b
  fuel : σ FUEL = .int F
  log : σ LOG = .arr pre
  wf : WF l.sh.s
  inv : Supervisor.Inv (abs l.sh.s)
  sb : SB l.sh
  len : l.sh.attempts.length = l.sh.s.job.length
  kinds : ∀ r ∈ O, r.kind < Supervisor.Wire.PROBE
  crash : l.sh.s.crashes + (ncr O : Int) < 2147483647

theorem wf_len {g : Core.Sup} (h : WF g) : g.slot.length ≤ 16 ∧ g.job.length ≤ 64 :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- An `emit` call on the supervisor's `Sup`: one put of the `Logged` message. -/
theorem emit_at (n : Nat) (k : Int) (σ : Store) (sh : Core.Shell) (h : σ 204 = encShell sh) (hW : WF sh.s)
    {b : Nat} (hb : σ BUDGET = .int b) {pre : List V} (hl : σ LOG = .arr pre) :
    ∃ σ', (∀ j, (j < 275 ∨ 285 < j) → j ≠ LOG → j ≠ BUDGET → σ' j = σ j) ∧
      ev (calls CoreOpt.prog (n + 2)) (emitCallE k) σ =
        let rq := rqPut 1 (encMsg (logged ⟨k, -1, -1⟩ true sh.s))
        match b with
        | 0 => .ok (.halt, GS.upd σ' LOG (.arr (pre ++ [rq])))
        | b + 1 => .ok (.v .unit, GS.upd (GS.upd σ' LOG (.arr (pre ++ [rq]))) BUDGET (.int b)) := by
  obtain ⟨σ', hf, hc⟩ := emit_call (n + 1) ⟨k, -1, -1⟩ true sh.s 204 [0] σ (by omega)
    (by simp [h, encShell, getAt]) (wf_len hW)
  refine ⟨σ', fun j h1 _ _ => hf j h1, ?_⟩
  have hb' : σ' BUDGET = .int b := by rw [hf _ (by simp [BUDGET])]; exact hb
  have hl' : σ' LOG = .arr pre := by rw [hf _ (by simp [LOG])]; exact hl
  simp only [emitCallE, ev, seqL, seqV, seqP, ret1, h]
  simp [encRec] at hc
  simp only [encShell, List.nil_append]
  rw [show n + 2 = n + 1 + 1 from rfl, hc]
  simp only [perform, hb', logs, hl']
  cases b with
  | zero => simp [ret]
  | succ b => simp [ret, ret1]

/-- The machine's `emit` of `kind` on `l.sh`: its `Logged` message. -/
theorem m_alpha (sh : Core.Shell) (hW : WF sh.s) (out : List Int) :
    (Core.alpha sh.s).run out = some ((), alist sh.s) := by
  rw [alpha_run _ (wf_len hW)]; rfl

/-- After the loop: `emit(END)`, then the thread returns. -/
def Kend (c : Calls) (σ : Store) : Res := seqS c [emitCallE 7] σ (ev c (.lit .unit))

theorem end_sim (n : Nat) (l : supervisorL) (O : List Core.Rec) (b : Nat) (pre : List V) (σ : Store)
    (h : σ 204 = encShell l.sh) (hW : WF l.sh.s) (hb : σ BUDGET = .int b) (hl : σ LOG = .arr pre) :
    Sim (Kend (calls CoreOpt.prog (n + 2)) σ) pre (.supervisor .p1 l) O b := by
  obtain ⟨σ', hf, he⟩ := emit_at n 7 σ l.sh h hW hb hl
  refine ⟨3, ?_⟩
  cases b with
  | zero =>
    simp [Kend, seqS, he, seqV, obsR, mobs, prog, supervisor_at, m_alpha _ hW, Eqv, norm, cat, su_eq,
      asArr, encMsg, logged, Threads.END, Msg.q]
  | succ b =>
    simp [Kend, seqS, he, seqV, obsR, mobs, prog, supervisor_at, m_alpha _ hW, Eqv, norm, cat, su_eq,
      asArr, encMsg, logged, Threads.END, Msg.q, ev, ret1, GS.upd, LOG, BUDGET]

/-! ## One machine action at a time -/

theorem sim_next {r : Res} {pre : List V} {s s' : St} {O : List Core.Rec} {b : Nat}
    (hp : prog s = some (.next s')) (h : Sim r pre s' O b) : Sim r pre s O b := by
  obtain ⟨N, hN⟩ := h; exact ⟨N + 1, by simpa [mobs, hp] using hN⟩

theorem sim_put {r : Res} {pre : List V} {s s' : St} {m : Msg} {O : List Core.Rec} {b : Nat}
    (hp : prog s = some (.put m s')) (h : Sim r (pre ++ [rqPut m.q (encMsg m)]) s' O b) :
    Sim r pre s O (b + 1) := by
  obtain ⟨N, x, y, hx, hy, hn⟩ := h
  refine ⟨N + 1, x, y, hx, ?_, hn⟩
  · simp only [mobs, hp]
    cases hm : mobs N s' O b with
    | none => simp [hm] at hy
    | some z => simp [hm] at hy; subst hy; simp [cat]

theorem sim_put0 {r : Res} {pre : List V} {s s' : St} {m : Msg} {O : List Core.Rec}
    (hp : prog s = some (.put m s')) (h : obsR r = some (pre ++ [rqPut m.q (encMsg m)], .halt)) :
    Sim r pre s O 0 :=
  ⟨1, _, _, h, by simp [mobs, hp, cat], rfl⟩

theorem sim_get {res : Res} {pre : List V} {s s' : St} {q : Nat} {k : Msg → Option St} {r : Core.Rec}
    {O : List Core.Rec} {b : Nat} (hp : prog s = some (.get q k)) (hk : k (.Rec r) = some s')
    (h : Sim res (pre ++ [rqGet q]) s' O b) : Sim res pre s (r :: O) (b + 1) := by
  obtain ⟨N, x, y, hx, hy, hn⟩ := h
  refine ⟨N + 1, x, y, hx, ?_, hn⟩
  · simp only [mobs, hp, hk]
    cases hm : mobs N s' O b with
    | none => simp [hm] at hy
    | some z => simp [hm] at hy; subst hy; simp [cat]

theorem sim_get0 {res : Res} {pre : List V} {s : St} {q : Nat} {k : Msg → Option St}
    {O : List Core.Rec} {b : Nat} (hp : prog s = some (.get q k)) (hb : b = 0 ∨ O = [])
    (h : obsR res = some (pre ++ [rqGet q], .halt)) : Sim res pre s O b := by
  refine ⟨1, _, _, h, ?_, rfl⟩
  rcases hb with rfl | rfl
  · simp [mobs, hp, cat]
  · cases b <;> simp [mobs, hp, cat]

theorem sim_spawn {r : Res} {pre : List V} {s s' t : St} {rq : V} {O : List Core.Rec} {b : Nat}
    (hp : prog s = some (.spawn t s')) (ht : spawnReq t = some rq) (h : Sim r (pre ++ [rq]) s' O b) :
    Sim r pre s O (b + 1) := by
  obtain ⟨N, x, y, hx, hy, hn⟩ := h
  refine ⟨N + 1, x, y, hx, ?_, hn⟩
  · simp only [mobs, hp, ht]
    cases hm : mobs N s' O b with
    | none => simp [hm] at hy
    | some z => simp [hm] at hy; subst hy; simp [cat]

theorem sim_spawn0 {r : Res} {pre : List V} {s s' t : St} {rq : V} {O : List Core.Rec}
    (hp : prog s = some (.spawn t s')) (ht : spawnReq t = some rq) (h : obsR r = some (pre ++ [rq], .halt)) :
    Sim r pre s O 0 :=
  ⟨1, _, _, h, by simp [mobs, hp, ht, cat], rfl⟩

/-- A step of the model adds a crash only on a CRASH record. -/
theorem step_crashes {s t : Supervisor.State} {k w j : Int} {b : Bool} (hk : k < Supervisor.Wire.PROBE)
    (h : Supervisor.Wire.step s k w j = (t, b)) : t.crashes ≤ s.crashes + (if k = Core.CRASH then 1 else 0) := by
  simp only [Supervisor.Wire.step, show ¬ k ≥ Supervisor.Wire.PROBE by omega, ite_false] at h
  cases he : Supervisor.Wire.toEv k w j with
  | none => simp [he] at h; rw [← h.1]; omega
  | some ev =>
    cases ha : Supervisor.apply ev s with
    | none => simp [he, ha] at h; rw [← h.1]; omega
    | some t' =>
      simp [he, ha] at h; rw [← h.1]
      have hf := (apply_frame ha).2.2.2.2.1
      rcases toEv_cases he with ⟨hk, -, rfl⟩ | ⟨hk, -, -, rfl⟩ | ⟨hk, -, -, rfl⟩ | ⟨hk, -, rfl⟩ | ⟨hk, -, rfl⟩ <;>
        simp_all [Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART]

end OptSup
