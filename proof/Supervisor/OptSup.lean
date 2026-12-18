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

/-- What the supervisor keeps of its `Shell` between iterations. -/
structure SI (sh : Core.Shell) : Prop where
  wf : WF sh.s
  inv : Supervisor.Inv (abs sh.s)
  sb : SB sh
  len : sh.attempts.length = sh.s.job.length

/-- The supervisor's variables and the thread's reserved slots, against the machine's `l`. -/
structure SR (l : supervisorL) (O : List Core.Rec) (b F : Nat) (pre : List V) (σ : Store) : Prop where
  live : σ 202 = .bool l.live
  pm : σ 203 = .int l.pm
  sh : σ 204 = encShell l.sh
  orc : σ ORC = .arr (O.map encRec)
  bud : σ BUDGET = .int b
  fuel : σ FUEL = .int F
  log : σ LOG = .arr pre
  si : SI l.sh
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

/-! ## The loop body, piece by piece

`Kp`: the supervisor's parameters and the loop bound, which no piece writes. -/

def Kp (j : Nat) : Prop := (200 ≤ j ∧ j ≤ 203) ∨ j = FUEL

theorem ev_blk (c : Calls) (ss : List E) (tl : E) (σ : Store) : ev c (.blk ss tl) σ = seqS c ss σ (ev c tl) := by
  simp [ev]

theorem ev_ite (c : Calls) (cd t f : E) (σ : Store) : ev c (.ite cd t f) σ =
    seqV (ev c cd σ) fun x σ => need (asBool x) fun x => if x then ev c t σ else ev c f σ := by
  simp [ev]

theorem ev_inl (c : Calls) (sp : Nat) (b : E) (σ : Store) : ev c (.inl sp b) σ =
    match ev c b σ with
    | .ok (.ret t x, σ) => if t = sp then ret1 σ x else .ok (.ret t x, σ)
    | r => r := by
  rw [ev]; generalize ev c b σ = r
  rcases r with _ | ⟨o, _⟩
  · rfl
  · cases o <;> rfl

theorem seqV_ok (x : V) (σ : Store) (k : V → Store → Res) : seqV (.ok (.v x, σ)) k = k x σ := rfl

theorem seqS_v {c : Calls} {s : E} {ss : List E} {σ σ' : Store} {x : V} {k : Store → Res}
    (h : ev c s σ = .ok (.v x, σ')) : seqS c (s :: ss) σ k = seqS c ss σ' k := by
  simp [seqS, seqV, h]

theorem seqS_o {c : Calls} {s : E} {ss : List E} {σ : Store} {r : Res} {k : Store → Res}
    (h : ev c s σ = r) (hr : ∀ x σ', r ≠ .ok (.v x, σ')) : seqS c (s :: ss) σ k = r := by
  simp only [seqS, seqV, h]
  rcases r with f | ⟨o, σ'⟩
  · rfl
  · cases o <;> first | rfl | exact absurd rfl (hr _ _)

/-- Receiving: the oracle's next record, if the budget allows. -/
theorem qget_ev (c : Calls) (σ : Store) (r : Core.Rec) (O : List Core.Rec) (b : Nat)
    (ho : σ ORC = .arr ((r :: O).map encRec)) (hb : σ BUDGET = .int (b + 1)) :
    ev c (.decl [217] (.eff (.qget 0) [])) σ =
      .ok (.v .unit, GS.upd (GS.upd (GS.upd (logs σ (rqGet 0)) BUDGET (.int b)) ORC (.arr (O.map encRec))) 217
        (encRec r)) := by
  simp [ev, seqL, seqV, effect, ho, perform, logs, hb, ret1, need, bindAll, GS.upd, ORC, BUDGET, LOG]

theorem qget_halt (c : Calls) (σ : Store) (O : List Core.Rec) (b : Nat)
    (ho : σ ORC = .arr (O.map encRec)) (hb : σ BUDGET = .int b) (h0 : b = 0 ∨ O = []) :
    ev c (.decl [217] (.eff (.qget 0) [])) σ = .ok (.halt, logs σ (rqGet 0)) := by
  rcases h0 with rfl | rfl
  · cases O <;> simp [ev, seqL, seqV, effect, ho, perform, logs, hb]
  · simp [ev, seqL, seqV, effect, ho]

theorem stop_ev (c : Calls) (σ : Store) (r : Core.Rec) (h : σ 217 = encRec r) :
    ev c stopS σ = if r.kind = 6 then .ok (.brk, σ) else .ok (.v .unit, σ) := by
  by_cases hk : r.kind = 6 <;> simp [stopS, ev, seqV, seqS, need, ret1, deref, asTag, encRec, h, bop, asBool, hk]

theorem probe_ev (c : Calls) (σ : Store) (r : Core.Rec) (h : σ 217 = encRec r) (hk : r.kind < 8) :
    ev c probeS σ = .ok (.v .unit, σ) := by
  simp [probeS, ev, seqV, need, ret1, deref, asTag, encRec, h, bop, asBool, show ¬ r.kind ≥ 8 by omega]

theorem recv_ev (n : Nat) (sh : Core.Shell) (r : Core.Rec) (σ : Store) (h204 : σ 204 = encShell sh)
    (h217 : σ 217 = encRec r)
    (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) (hS : SB sh) (hA : sh.attempts.length = sh.s.job.length)
    (hk : r.kind < Supervisor.Wire.PROBE) (hB : r.kind = Core.CRASH → sh.s.crashes < 2147483647)
    {b : Bool} {x : Int} {sh' : Core.Shell} (hr : (Core.receive r).run sh = some ((b, x), sh')) :
    ∃ σ', ev (calls CoreOpt.prog (n + 2)) recvS σ = .ok (.v .unit, GS.upd (GS.upd σ' 249 (.bool b)) 250 (.int x)) ∧
      σ' 204 = encShell sh' ∧ ∀ j, j ≠ 204 → (j < 56 ∨ 112 < j) → σ' j = σ j := by
  obtain ⟨σ', hc, hR, hf⟩ := recv_call n sh r σ h204 hW hI hS hA hk hB hr
  refine ⟨σ', ?_, hR, hf⟩
  simp only [recvS, ev, seqL, seqV, seqP, h204, encShell, h217]
  simp [R] at hc
  simp [h217, hc, ret, ret1, need, bindAll, GS.upd]

theorem disp_ev (n : Nat) (sh : Core.Shell) (σ : Store) (h204 : σ 204 = encShell sh)
    (hW : WF sh.s) (hI : Supervisor.Inv (abs sh.s)) (hA : sh.attempts.length = sh.s.job.length)
    {w j a : Int} {sh' : Core.Shell} (hd : Core.dispatch.run sh = some ((w, j, a), sh')) :
    ∃ σ', ev (calls CoreOpt.prog (n + 2)) (.decl [262, 263, 264] (.call 30 [(.addr (.var 204))])) σ =
        .ok (.v .unit, GS.upd (GS.upd (GS.upd σ' 262 (.int w)) 263 (.int j)) 264 (.int a)) ∧
      σ' 204 = encShell sh' ∧ ∀ i, i ≠ 204 → (i < 56 ∨ 126 < i) → σ' i = σ i := by
  obtain ⟨σ', hc, hR, hf⟩ := disp_call n sh σ h204 hW hI hA hd
  refine ⟨σ', ?_, hR, hf⟩
  simp only [ev, seqL, seqV, seqP, h204, encShell]
  simp [R] at hc
  simp [hc, ret, ret1, need, bindAll, GS.upd]

theorem seqV_perform (σ : Store) (r : V) (k : Store → Res) (K : V → Store → Res) :
    seqV (perform σ r k) K = perform σ r (fun σ => seqV (k σ) K) := by
  unfold perform; split
  · split <;> rfl
  · rfl

/-- `emit`, inlined: the `Logged` message of `e1`, `e2` and `alpha`, put on queue 1. -/
theorem emit_blk (c : Calls) (src m sr o x xd xb y yd : Nat) (mkr okE : E) (σ : Store) (sh : Core.Shell)
    (e1 e2 : V) (hd : [204, m, sr, o, x, xd, xb, y, yd].Nodup) (hs : src ≠ 204 ∧ src ≠ m)
    (h204 : σ 204 = encShell sh) (hW : WF sh.s)
    (h1 : ev c mkr (GS.upd σ src (.ref 204 [0])) = .ok (.v e1, GS.upd σ src (.ref 204 [0])))
    (h2 : ev c okE (GS.upd σ src (.ref 204 [0])) = .ok (.v e2, GS.upd σ src (.ref 204 [0]))) :
    ∃ σ', (∀ j, j ∉ [src, sr, o, x, xd, xb, y, yd, m] → σ' j = σ j) ∧
      ev c (.blk (emitE 0 0 src m mkr okE sr o x xd xb y yd) (.lit .unit)) σ =
        perform σ' (rqPut 1 (.tag 0 [e1, e2, .arr ((alist sh.s).map .int)])) (fun σ => .ok (.v .unit, σ)) := by
  have hm204 : m ≠ 204 := by intro h; subst h; simp at hd
  obtain ⟨σ', ha, hm', hf'⟩ := alpha_ev c src sr m o x xd xb y yd 204 [0]
    (GS.upd (GS.upd σ src (.ref 204 [0])) m (.tag 0 [e1, e2, .arr []])) sh.s e1 e2 []
    hd (by rw [su_ne _ _ hs.2, su_eq]) (by rw [su_ne _ _ (Ne.symm hm204), su_ne _ _ (Ne.symm hs.1), h204]; rfl)
    (su_eq _ _ _) (wf_len hW)
  refine ⟨σ', fun j hj => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hj
    rw [hf' j (by simp [a1, a2, a3, a4, a5, a6, a7, a8]), su_ne _ _ a8, su_ne _ _ a0]
  · simp only [emitE, ev, seqS, seqV, seqP, seqL, h204, encShell, need, bindAll, ret1, List.nil_append]
    simp only [h1, h2, seqV, seqL, ev, ret1, need, bindAll]
    rw [ha]
    simp only [seqV, seqL, ev, ret1, effect, need, deref, hm']
    simp only [perform]
    cases σ' BUDGET <;> simp
    rename_i b; by_cases h : 0 < b <;> simp [h]

/-! ## The shell's invariants across `receive` and `dispatch` -/

/-- A step of the model counts a crash or a restart exactly when it accepts one. -/
theorem step_counts {s t : Supervisor.State} {k w j : Int} {b : Bool} (hk : k < Supervisor.Wire.PROBE)
    (h : Supervisor.Wire.step s k w j = (t, b)) :
    t.crashes = s.crashes + (if b ∧ k = Core.CRASH then 1 else 0) ∧
    t.restarts = s.restarts + (if b ∧ k = Core.RESTART then 1 else 0) := by
  simp only [Supervisor.Wire.step, show ¬ k ≥ Supervisor.Wire.PROBE by omega, ite_false] at h
  cases he : Supervisor.Wire.toEv k w j with
  | none => simp [he] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | some ev =>
    cases ha : Supervisor.apply ev s with
    | none => simp [he, ha] at h; obtain ⟨rfl, rfl⟩ := h; simp
    | some t' =>
      simp [he, ha] at h; obtain ⟨rfl, rfl⟩ := h
      have hf := (apply_frame ha).2.2.2.2
      rcases toEv_cases he with ⟨hk, -, rfl⟩ | ⟨hk, -, -, rfl⟩ | ⟨hk, -, -, rfl⟩ | ⟨hk, -, rfl⟩ | ⟨hk, -, rfl⟩ <;>
        simp_all [Core.SUBMIT, Core.TAKE, Core.COMPLETE, Core.CRASH, Core.RESTART]

theorem step_J {s t : Supervisor.State} {k w j : Int} {b : Bool} (hk : k < Supervisor.Wire.PROBE)
    (h : Supervisor.Wire.step s k w j = (t, b)) : t.J = s.J := by
  simp only [Supervisor.Wire.step, show ¬ k ≥ Supervisor.Wire.PROBE by omega, ite_false] at h
  cases he : Supervisor.Wire.toEv k w j with
  | none => simp [he] at h; rw [← h.1]
  | some ev =>
    cases ha : Supervisor.apply ev s with
    | none => simp [he, ha] at h; rw [← h.1]
    | some t' => simp [he, ha] at h; rw [← h.1]; exact (apply_frame ha).2.1

theorem recv_si {sh sh' : Core.Shell} (hS : SI sh) (r : Core.Rec) (hk : r.kind < Supervisor.Wire.PROBE)
    (hB : r.kind = Core.CRASH → sh.s.crashes < 2147483647) {b : Bool} {x : Int}
    (hr : (Core.receive r).run sh = some ((b, x), sh')) :
    SI sh' ∧ sh'.s.crashes ≤ sh.s.crashes + (if r.kind = Core.CRASH then 1 else 0) := by
  have hatt := receive_att sh hS.wf hS.inv hS.len hS.sb r hk hB hr
  obtain ⟨b', g', att, -, h2, hW', hI', hl, hr'⟩ := receive_spec sh hS.wf hS.inv hS.len hS.sb r hk hB
  rw [hr] at hr'
  obtain ⟨⟨rfl, -⟩, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
  have hc := step_counts hk h2
  have hJ := step_J hk h2
  have e1 : (abs g').crashes = g'.crashes.toNat := rfl
  have e2 : (abs sh.s).crashes = sh.s.crashes.toNat := rfl
  have e3 : (abs g').restarts = g'.restarts.toNat := rfl
  have e4 : (abs sh.s).restarts = sh.s.restarts.toNat := rfl
  have e5 : (abs g').J = g'.job.length := rfl
  have e6 : (abs sh.s).J = sh.s.job.length := rfl
  have w1 := hS.wf.2.1; have w2 := hS.wf.2.2.1; have w3 := hW'.2.1; have w4 := hW'.2.2.1
  have hcr : g'.crashes = sh.s.crashes + (if b = true ∧ r.kind = Core.CRASH then 1 else 0) := by
    have := hc.1; rw [e1, e2] at this
    by_cases hh : b = true ∧ r.kind = Core.CRASH <;> simp only [hh, and_self, ite_true, ite_false, and_true, true_and, not_false_eq_true] at this ⊢ <;> omega
  have hre : g'.restarts = sh.s.restarts + (if b = true ∧ r.kind = Core.RESTART then 1 else 0) := by
    have := hc.2; rw [e3, e4] at this
    by_cases hh : b = true ∧ r.kind = Core.RESTART <;> simp only [hh, and_self, ite_true, ite_false, and_true, true_and, not_false_eq_true] at this ⊢ <;> omega
  have hp := hS.sb.1
  refine ⟨⟨hW', hI', ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [hcr, hre, hp]
    by_cases hb : b <;> by_cases hc1 : r.kind = Core.CRASH <;> by_cases hc2 : r.kind = Core.RESTART <;>
      simp [hb, hc1, hc2] <;> (try omega) <;> simp_all [Core.CRASH, Core.RESTART]
  · intro a ha
    simp only at ha ⊢
    rcases hatt with ⟨hb, hkc, j0, -, -, hj0, he⟩ | ⟨-, he⟩
    · simp only at he; rw [he] at ha
      have hcr' : g'.crashes = sh.s.crashes + 1 := by simp [hcr, hb, hkc]
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · have := hS.sb.2 a ha; constructor <;> omega
      · have hm : sh.attempts.getD j0 0 ∈ sh.attempts := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0]
        have := hS.sb.2 _ hm; constructor <;> omega
    · simp only at he; rw [he] at ha
      have := hS.sb.2 a ha
      have : sh.s.crashes ≤ g'.crashes := by rw [hcr]; split <;> omega
      constructor <;> omega
  · simp only; rw [hl, hS.len, ← e5, ← e6, hJ]
  · simp only [hcr]; split <;> split <;> simp_all <;> omega

theorem disp_si {sh sh' : Core.Shell} (hS : SI sh) {w j a : Int}
    (hd : Core.dispatch.run sh = some ((w, j, a), sh')) :
    SI sh' ∧ sh'.s.crashes = sh.s.crashes ∧ (w < 0 → sh' = sh) := by
  rcases dispatch_spec sh hS.wf hS.inv hS.len with ⟨h', -⟩ | ⟨w', j', g', hw0, hj0, -, h2, hW', hI', a', -, h'⟩
  · rw [h'] at hd
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
    exact ⟨hS, rfl, fun _ => rfl⟩
  · rw [h'] at hd
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, -⟩ := Prod.mk.inj e1
    have hk : Core.TAKE < Supervisor.Wire.PROBE := by decide
    have hc := step_counts hk h2
    have hJ := step_J hk h2
    have e1 : (abs g').crashes = g'.crashes.toNat := rfl
    have e2 : (abs sh.s).crashes = sh.s.crashes.toNat := rfl
    have e3 : (abs g').restarts = g'.restarts.toNat := rfl
    have e4 : (abs sh.s).restarts = sh.s.restarts.toNat := rfl
    have e5 : (abs g').J = g'.job.length := rfl
    have e6 : (abs sh.s).J = sh.s.job.length := rfl
    have w1 := hS.wf.2.1; have w2 := hS.wf.2.2.1; have w3 := hW'.2.1; have w4 := hW'.2.2.1
    have ht1 : Core.TAKE ≠ Core.CRASH := by decide
    have ht2 : Core.TAKE ≠ Core.RESTART := by decide
    simp only [ht1, ht2, and_false, ite_false, Nat.add_zero, e1, e2, e3, e4] at hc
    have hcr : g'.crashes = sh.s.crashes := by omega
    have hre : g'.restarts = sh.s.restarts := by omega
    refine ⟨⟨hW', hI', ⟨?_, fun x hx => ?_⟩, ?_⟩, hcr, fun h => absurd hw0 (by omega)⟩
    · simp only [hcr, hre]; exact hS.sb.1
    · simp only [hcr]; exact hS.sb.2 x hx
    · simp only; rw [hS.len, ← e5, ← e6, hJ]

theorem seqS_append (c : Calls) (a b : List E) (σ : Store) (k : Store → Res) :
    seqS c (a ++ b) σ k = seqS c a σ (fun σ => seqS c b σ k) := by
  induction a generalizing σ with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, seqS]; congr; funext x σ; exact ih σ

theorem perform_v (σ : Store) (rq : V) (k : Store → Res) (b : Nat) (hb : σ BUDGET = .int (b + 1)) :
    perform σ rq k = k (GS.upd (logs σ rq) BUDGET (.int b)) := by
  simp [perform, hb]

theorem perform_h (σ : Store) (rq : V) (k : Store → Res) (hb : σ BUDGET = .int 0) :
    perform σ rq k = .ok (.halt, logs σ rq) := by
  simp [perform, hb]

/-- `loop`'s step, after an iteration of the outer loop's body. -/
def contL (c : Calls) (k : Nat) : Res → Res
  | .ok (.brk, σ) => ret1 σ .unit
  | .ok (.ret t x, σ) => .ok (.ret t x, σ)
  | .ok (.halt, σ) => .ok (.halt, σ)
  | .ok (_, σ) => loopF (ev c CoreOpt.sp7_b3) k σ
  | .error f => .error f

theorem loopF_b3 (c : Calls) (k : Nat) (σ : Store) :
    loopF (ev c CoreOpt.sp7_b3) (k + 1) σ = contL c k (ev c CoreOpt.sp7_b3 σ) := by
  simp only [loopF, contL]; rfl

/-- The outer loop from `σ` with bound `k`, then `emit(END)`. -/
def Lo (c : Calls) (k : Nat) (σ : Store) : Res :=
  seqV (loopF (ev c CoreOpt.sp7_b3) k σ) (fun _ σ => Kend c σ)

theorem perform_congr (σ : Store) (rq : V) (k k' : Store → Res)
    (h : ∀ b : Int, k (GS.upd (logs σ rq) BUDGET (.int b)) = k' (GS.upd (logs σ rq) BUDGET (.int b))) :
    perform σ rq k = perform σ rq k' := by
  unfold perform; split
  · split
    · exact h _
    · rfl
  · rfl

theorem logs_ne (σ : Store) (rq : V) {i : Nat} (h : i ≠ LOG) : logs σ rq i = σ i := su_ne _ _ h

/-- One iteration of the dispatch loop: no take, and it breaks; or a take, put and spawned. -/
theorem inl_perform (sp : Nat) (σ : Store) (rq : V) :
    (match perform σ rq (fun σ => .ok (.v .unit, σ)) with
      | .ok (.ret t x, σ) => if t = sp then ret1 σ x else .ok (.ret t x, σ)
      | r => r) = perform σ rq (fun σ => .ok (.v .unit, σ)) := by
  simp only [perform]
  cases σ BUDGET <;> simp
  rename_i b; by_cases h : 0 < b <;> simp [h]

def SD (σ : Store) (w j a : Int) : Store := GS.upd (GS.upd (GS.upd σ 262 (.int w)) 263 (.int j)) 264 (.int a)

theorem b12_ev (n : Nat) (sh : Core.Shell) (σ : Store) (h204 : σ 204 = encShell sh) (hS : SI sh)
    {pm : Int} (h203 : σ 203 = .int pm)
    {w j a : Int} {sh' : Core.Shell} (hd : Core.dispatch.run sh = some ((w, j, a), sh')) :
    ∃ σd, σd 204 = encShell sh' ∧ (∀ i, (Kp i ∨ i = LOG ∨ i = BUDGET ∨ i = ORC) → σd i = σ i) ∧
      ev (calls CoreOpt.prog (n + 2)) CoreOpt.sp7_b12 σ =
        if 0 ≤ w then
          perform σd (rqPut 1 (encMsg (logged ⟨1, w, j⟩ true sh'.s))) fun σ1 =>
            perform σ1 (rqSpawn 32 [.int w, .int j, .int a, .int pm]) fun σ2 => .ok (.v .unit, σ2)
        else .ok (.brk, σd) := by
  obtain ⟨hS', -, -⟩ := disp_si hS hd
  obtain ⟨σ', hev, hR, hf⟩ := disp_ev n sh σ h204 hS.wf hS.inv hS.len hd
  have hK : ∀ i, (Kp i ∨ i = LOG ∨ i = BUDGET ∨ i = ORC) → σ' i = σ i := by
    intro i hi; apply hf i <;> simp only [Kp, LOG, BUDGET, ORC, FUEL] at hi <;> omega
  have hcond : ev (calls CoreOpt.prog (n + 2)) (.bin .ge 0 (.var 262) (.lit (.int (0 : Int)))) (SD σ' w j a) = .ok (.v (.bool (decide (w ≥ 0))), SD σ' w j a) := by
    simp [ev, seqV, need, ret1, deref, SD, GS.upd, bop]
  rw [b12_eq, ev_blk, seqS_v hev]
  simp only [seqS]
  rw [show GS.upd (GS.upd (GS.upd σ' 262 (.int w)) 263 (.int j)) 264 (.int a) = SD σ' w j a from rfl,
    ev_ite, hcond]
  by_cases hw0 : 0 ≤ w
  · let σ5 := GS.upd (SD σ' w j a) 265 (.tag 0 [.int 1, .int w, .int j])
    have h5 : σ5 204 = encShell sh' := by simp [σ5, SD, GS.upd, hR]
    obtain ⟨σe, hfe, hee⟩ := emit_blk (calls CoreOpt.prog (n + 2)) 266 267 268 269 270 271 272 273 274
      (.var 265) (.lit (.bool true)) σ5 sh' (encRec ⟨1, w, j⟩) (.bool true) (by decide) (by decide) h5 hS'.wf
      (by simp [ev, ret1, GS.upd, σ5, encRec]) (by simp [ev, ret1])
    have hk : ∀ i, i ∉ [266, 268, 269, 270, 271, 272, 273, 274, 267] → i ≠ 265 → σe i = SD σ' w j a i := by
      intro i h1 h2; rw [hfe i h1]; simp [σ5, GS.upd, h2]
    refine ⟨σe, ?_, fun i hi => ?_, ?_⟩
    · rw [hk 204 (by decide) (by decide)]; simp [SD, GS.upd, hR]
    · have : i ∉ [266, 268, 269, 270, 271, 272, 273, 274, 267] ∧ i ≠ 265 ∧ i ≠ 262 ∧ i ≠ 263 ∧ i ≠ 264 := by
        simp only [Kp, LOG, BUDGET, ORC, FUEL] at hi; simp; omega
      rw [hk i this.1 this.2.1]; simp [SD, GS.upd, this, hK i hi]
    · have e1 : σe 262 = .int w := by rw [hk 262 (by decide) (by decide)]; simp [SD, GS.upd]
      have e2 : σe 263 = .int j := by rw [hk 263 (by decide) (by decide)]; simp [SD, GS.upd]
      have e3 : σe 264 = .int a := by rw [hk 264 (by decide) (by decide)]; simp [SD, GS.upd]
      have e4 : σe 203 = .int pm := by
        rw [hk 203 (by decide) (by decide)]; simp [SD, GS.upd]; rw [hK 203 (by simp [Kp])]; exact h203
      have hd5 : ev (calls CoreOpt.prog (n + 2)) (.decl [265] (.mk 0 [(.lit (.int (1 : Int))), (.var 262), (.var 263)]))
          (SD σ' w j a) = .ok (.v .unit, σ5) := by
        simp [ev, seqL, seqV, ret1, need, bindAll, σ5, SD, GS.upd]
      have hee' : seqS (calls CoreOpt.prog (n + 2)) (emitE 0 0 266 267 (.var 265) (.lit (.bool true)) 268 269 270 271 272 273 274)
          σ5 (ev (calls CoreOpt.prog (n + 2)) (.lit .unit)) =
          perform σe (rqPut 1 (.tag 0 [encRec ⟨1, w, j⟩, .bool true, .arr ((alist sh'.s).map .int)]))
            (fun σ => .ok (.v .unit, σ)) := by rw [← hee, ev_blk]
      have ht : ev (calls CoreOpt.prog (n + 2)) takeEmit (SD σ' w j a) =
          perform σe (rqPut 1 (.tag 0 [encRec ⟨1, w, j⟩, .bool true, .arr ((alist sh'.s).map .int)]))
            (fun σ => .ok (.v .unit, σ)) := by
        rw [takeEmit, ev_inl, ev_blk, seqS_append, seqS_v hd5]
        simp only [seqS]
        rw [hee', inl_perform]
      rw [show decide (w ≥ 0) = true from decide_eq_true hw0, seqV_ok]
      simp only [need, asBool, ite_true]
      rw [ev_blk]
      simp only [seqS]
      rw [ht, seqV_perform, seqV_perform]
      simp only [encMsg, logged, hw0, ite_true]
      apply perform_congr; intro b
      have l1 : ∀ i, i ≠ LOG → i ≠ BUDGET → GS.upd (logs σe (rqPut 1 (.tag 0 [encRec ⟨1, w, j⟩, .bool true,
          .arr ((alist sh'.s).map .int)]))) BUDGET (.int b) i = σe i := by
        intro i h1 h2; rw [su_ne _ _ h2, logs_ne _ _ h1]
      have hsp : ∀ τ : Store, τ 262 = .int w → τ 263 = .int j → τ 264 = .int a → τ 203 = .int pm →
          ev (calls CoreOpt.prog (n + 2)) spawnS τ =
            perform τ (rqSpawn 32 [.int w, .int j, .int a, .int pm]) (fun σ => .ok (.v (.int 0), σ)) := by
        intro τ h1 h2 h3 h4; simp [spawnS, ev, seqL, seqV, ret1, effect, h1, h2, h3, h4]
      rw [seqV_ok, hsp _ (by rw [l1 _ (by decide) (by decide), e1]) (by rw [l1 _ (by decide) (by decide), e2])
        (by rw [l1 _ (by decide) (by decide), e3]) (by rw [l1 _ (by decide) (by decide), e4]),
        seqV_perform, seqV_perform]
      apply perform_congr; intro b'; rfl
  · refine ⟨SD σ' w j a, by simp [SD, GS.upd, hR], fun i hi => ?_, ?_⟩
    · have : i ≠ 262 ∧ i ≠ 263 ∧ i ≠ 264 := by simp only [Kp, LOG, BUDGET, ORC, FUEL] at hi; omega
      simp [SD, GS.upd, this, hK i hi]
    · simp [hw0, need, asBool, seqS, seqV, ev]


theorem loopF_s (body : Store → Res) (k : Nat) (σ : Store) :
    loopF body (k + 1) σ = match body σ with
      | .ok (.brk, σ) => ret1 σ .unit
      | .ok (.ret t r, σ) => .ok (.ret t r, σ)
      | .ok (.halt, σ) => .ok (.halt, σ)
      | .ok (_, σ) => loopF body k σ
      | .error f => .error f := rfl

theorem logs_log (σ : Store) (rq : V) {pre : List V} (h : σ LOG = .arr pre) : logs σ rq LOG = .arr (pre ++ [rq]) := by
  simp [logs, h, GS.upd]

theorem pl_ne (τ : Store) (rq v : V) {i : Nat} (h1 : i ≠ LOG) (h2 : i ≠ BUDGET) :
    GS.upd (logs τ rq) BUDGET v i = τ i := by
  rw [su_ne _ _ h2]; exact su_ne _ _ h1

theorem pl_log (τ : Store) (rq v : V) {pre : List V} (h : τ LOG = .arr pre) :
    GS.upd (logs τ rq) BUDGET v LOG = .arr (pre ++ [rq]) := by
  rw [su_ne _ _ (by decide)]; exact logs_log _ _ h

/-- The `Logged` message of a take, and the supervisor's locals after it. -/
def tkM (w j : Int) (sh : Core.Shell) : Threads.Logged := ⟨⟨Core.TAKE, w, j⟩, true, alist sh.s⟩

def tkL (l : supervisorL) (w j a : Int) (sh : Core.Shell) : supervisorL :=
  let r : Core.Rec := { kind := Core.TAKE, w := w, job := j }
  { l with sh := sh, w := w, j := j, a := a, emit_r := r, emit_ok := true, emit_s := sh.s, emit_m := tkM w j sh }

/-- The dispatch loop, run inside an iteration of the outer loop and continued by it. -/
theorem inner (n F k bmax : Nat)
    (hIH : ∀ b ≤ bmax, ∀ l O pre σ, SR l O b F pre σ →
      Sim (Lo (calls CoreOpt.prog (n + 2)) k σ) pre (.supervisor .p3 l) O b) :
    ∀ ki bi l O pre σ, bi ≤ bmax → bi < ki → SR l O bi F pre σ →
      Sim (seqV (contL (calls CoreOpt.prog (n + 2)) k
          (loopF (ev (calls CoreOpt.prog (n + 2)) CoreOpt.sp7_b12) ki σ))
          (fun _ σ => Kend (calls CoreOpt.prog (n + 2)) σ)) pre (.supervisor .p6 l) O bi := by
  intro ki
  induction ki with
  | zero => intro bi _ _ _ _ _ _ h; omega
  | succ ki ih =>
    intro bi l O pre σ hb hk H
    obtain ⟨⟨w, j, a⟩, sh', hd⟩ : ∃ x sh', Core.dispatch.run l.sh = some (x, sh') := by
      rcases dispatch_spec l.sh H.si.wf H.si.inv H.si.len with ⟨h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ <;>
        exact ⟨_, _, h⟩
    obtain ⟨hS', hcr, hw⟩ := disp_si H.si hd
    obtain ⟨σd, hR, hK, hev⟩ := b12_ev n l.sh σ H.sh H.si H.pm hd
    rw [loopF_s, hev]
    by_cases hw0 : 0 ≤ w
    · simp only [hw0, ite_true]
      have hm6 : prog (.supervisor .p6 l) = some (.put (.Logged (tkM w j sh'))
          (.supervisor .p7 (tkL l w j a sh'))) := by
        simp [prog, supervisor_at, hd, show w ≥ 0 by omega, m_alpha _ hS'.wf, tkM, tkL]
      have hl1 : σd LOG = .arr pre := by rw [hK LOG (by simp)]; exact H.log
      have hb1 : σd BUDGET = .int bi := by rw [hK BUDGET (by simp)]; exact H.bud
      have rq1 : rqPut 1 (encMsg (logged ⟨1, w, j⟩ true sh'.s)) =
          rqPut (Msg.Logged (tkM w j sh')).q (encMsg (.Logged (tkM w j sh'))) := by
        simp [logged, Msg.q, Core.TAKE, tkM]
      cases bi with
      | zero =>
        rw [perform_h _ _ _ hb1]
        refine sim_put0 hm6 ?_
        simp [obsR, seqV, contL, logs_log _ _ hl1, asArr, rq1]
      | succ bi =>
        rw [perform_v _ _ _ _ hb1]
        have hm7 : prog (.supervisor .p7 (tkL l w j a sh')) = some (.spawn (monSt w j a l.pm)
            (.supervisor .p6 (tkL l w j a sh'))) := by
          simp [prog, supervisor_at, tkL, monSt]
        have hsp : spawnReq (monSt w j a l.pm) = some (rqSpawn 32 [.int w, .int j, .int a, .int l.pm]) := by
          simp [spawnReq, monSt]
        have hl2 := pl_log σd (rqPut 1 (encMsg (logged ⟨1, w, j⟩ true sh'.s))) (.int bi) hl1
        have hb2 : GS.upd (logs σd (rqPut 1 (encMsg (logged ⟨1, w, j⟩ true sh'.s)))) BUDGET (.int bi) BUDGET =
            .int bi := su_eq _ _ _
        refine sim_put hm6 ?_
        rw [← rq1]
        cases bi with
        | zero =>
          rw [perform_h _ _ _ hb2]
          refine sim_spawn0 hm7 hsp ?_
          simp only [obsR, seqV, contL]
          rw [logs_log _ _ hl2]; simp [asArr]
        | succ bi =>
          rw [perform_v _ _ _ _ hb2]
          refine sim_spawn hm7 hsp ?_
          refine ih bi _ O _ _ (by omega) (by omega) ?_
          have hk : ∀ i, (Kp i ∨ i = ORC) → i ≠ LOG ∧ i ≠ BUDGET ∧ (Kp i ∨ i = LOG ∨ i = BUDGET ∨ i = ORC) := by
            intro i hi; simp only [Kp, ORC, BUDGET, FUEL, LOG] at hi ⊢; omega
          have hq : ∀ i, (Kp i ∨ i = ORC) → GS.upd (logs (GS.upd (logs σd
              (rqPut 1 (encMsg (logged ⟨1, w, j⟩ true sh'.s)))) BUDGET (.int ((bi + 1 : Nat) : Int)))
              (rqSpawn 32 [.int w, .int j, .int a, .int l.pm])) BUDGET (.int (bi : Int)) i = σ i := by
            intro i hi
            obtain ⟨h1, h2, h3⟩ := hk i hi
            rw [pl_ne _ _ _ h1 h2, pl_ne _ _ _ h1 h2, hK i h3]
          exact ⟨by rw [hq 202 (by simp [Kp])]; simpa [tkL] using H.live,
            by rw [hq 203 (by simp [Kp])]; simpa [tkL] using H.pm,
            by rw [pl_ne _ _ _ (by decide) (by decide), pl_ne _ _ _ (by decide) (by decide), hR]; simp [tkL],
            by rw [hq ORC (by simp)]; exact H.orc, su_eq _ _ _,
            by rw [hq FUEL (by simp [Kp])]; exact H.fuel,
            by rw [pl_log _ _ _ hl2],
            by simpa [tkL] using hS', H.kinds, by simpa [tkL, hcr] using H.crash⟩
    · simp only [hw0, ite_false]
      have hsh := hw (by omega); subst hsh
      have hm : prog (.supervisor .p6 l) =
          some (.next (.supervisor .p3 { l with sh := l.sh, w := w, j := j, a := a })) := by
        simp [prog, supervisor_at, hd, show ¬ w ≥ 0 by omega]
      refine sim_next hm (hIH bi hb _ O pre σd ?_)
      exact ⟨by rw [hK 202 (by simp [Kp])]; exact H.live, by rw [hK 203 (by simp [Kp])]; exact H.pm, hR,
        by rw [hK ORC (by simp)]; exact H.orc, by rw [hK BUDGET (by simp)]; exact H.bud,
        by rw [hK FUEL (by simp [Kp])]; exact H.fuel, by rw [hK LOG (by simp)]; exact H.log, H.si, H.kinds, H.crash⟩

end OptSup
