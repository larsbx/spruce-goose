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

/-! ## The outer loop -/

theorem alldone_iff (g : Core.Sup) : allDone (abs g) ↔ ∀ x ∈ g.job, x = .Done := by
  simp only [allDone, abs, decide_eq_true_eq]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i hi; rw [List.getElem?_eq_getElem hi] at this; simpa using this
  · intro h i hi; rw [List.getElem?_eq_getElem hi]; simp [h _ (List.getElem_mem hi)]

/-- The loop's condition: not (live and finished). -/
theorem cond_ev (c : Calls) (σ : Store) (l : supervisorL) (h202 : σ 202 = .bool l.live)
    (h204 : σ 204 = encShell l.sh) :
    ∃ σf, ev c (.not (.and (.var 202) finE)) σ =
        .ok (.v (.bool (!(l.live && (decide (allDone (abs l.sh.s)) && decide (l.sh.pending = 0))))), σf) ∧
      ∀ j, j ≠ 214 → j ≠ 215 → j ≠ 216 → σf j = σ j := by
  cases hl : l.live
  · exact ⟨σ, by simp [ev, seqV, need, ret1, h202, hl, asBool], fun _ _ _ _ => rfl⟩
  · obtain ⟨σf, he, hf⟩ := fin_ev c σ l.sh h204
    refine ⟨σf, ?_, hf⟩
    have e : decide (allDone (abs l.sh.s)) = decide (∀ x ∈ l.sh.s.job, x = .Done) := by
      simp only [decide_eq_decide]; exact alldone_iff _
    simp [ev, seqV, need, ret1, h202, hl, asBool, he, e]

/-- The `Logged` message of a received record, and the supervisor's locals after it. -/
def rcM (r : Core.Rec) (ok : Bool) (sh : Core.Shell) : Threads.Logged := ⟨r, ok, alist sh.s⟩

def rcL (l : supervisorL) (r : Core.Rec) (sh : Core.Shell) (ok : Bool) (x : Int) : supervisorL :=
  { l with r := r, sh := sh, ok := ok, restart := x, emit_r := r, emit_ok := ok, emit_s := sh.s, emit_m := rcM r ok sh }

theorem m_p3_fin (l : supervisorL) (h : (l.live && (decide (allDone (abs l.sh.s)) && decide (l.sh.pending = 0))) = true) :
    prog (.supervisor .p3 l) = some (.next (.supervisor .p1 l)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases l; simp_all [prog, supervisor_at, finished_spec]

theorem m_p3_get (l : supervisorL) (h : (l.live && (decide (allDone (abs l.sh.s)) && decide (l.sh.pending = 0))) = false) :
    ∃ k, prog (.supervisor .p3 l) = some (.get 0 k) ∧ ∀ r, k (.Rec r) = some (.supervisor .p4 { l with r := r }) := by
  refine ⟨fun m => match m with | .Rec v => some (.supervisor .p4 { l with r := v }) | _ => none, ?_,
    fun r => rfl⟩
  cases hl : l.live
  · simp [prog, supervisor_at, hl]; funext m; cases m <;> rfl
  · simp only [hl, Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    simp [prog, supervisor_at, finished_spec, hl]
    rcases h with h | h <;> simp [h] <;> (funext m; cases m <;> rfl)

theorem m_p4_stop (l : supervisorL) (r : Core.Rec) (h : r.kind = 6) :
    prog (.supervisor .p4 { l with r := r }) = some (.next (.supervisor .p1 { l with r := r })) := by
  simp [prog, supervisor_at, h, Core.STOP]

theorem m_p4_recv (l : supervisorL) (r : Core.Rec) (h6 : r.kind ≠ 6) (h8 : r.kind < 8) {b : Bool} {x : Int}
    {sh' : Core.Shell} (hW : WF sh'.s) (hr : (Core.receive r).run l.sh = some ((b, x), sh')) :
    prog (.supervisor .p4 { l with r := r }) =
      some (.put (.Logged (rcM r b sh')) (.supervisor .p5 (rcL l r sh' b x))) := by
  simp [prog, supervisor_at, h6, Core.STOP, Threads.PROBE, show ¬ r.kind ≥ 8 by omega, hr, m_alpha _ hW, rcM, rcL]

theorem m_p5 (l : supervisorL) (r : Core.Rec) (sh : Core.Shell) (b : Bool) (x : Int) :
    prog (.supervisor .p5 (rcL l r sh b x)) =
      if l.live then
        if b then
          if 0 ≤ x then some (.put (.Rec ⟨Core.RESTART, x, -1⟩) (.supervisor .p6 (rcL l r sh b x)))
          else some (.next (.supervisor .p6 (rcL l r sh b x)))
        else some (.next (.supervisor .p1 (rcL l r sh b x)))
      else some (.next (.supervisor .p3 (rcL l r sh b x))) := by
  cases hl : l.live <;> cases b <;> simp [prog, supervisor_at, rcL, hl, Core.RESTART] <;>
    by_cases hx : 0 ≤ x <;> simp [hx] <;> omega

/-- `emit` of the received record, inlined. -/
theorem recvEmit_ev (c : Calls) (σ : Store) (sh : Core.Shell) (hR : σ 204 = encShell sh) (hW : WF sh.s)
    (r : Core.Rec) (b : Bool) (h217 : σ 217 = encRec r) (h249 : σ 249 = .bool b) :
    ∃ σe, (∀ i, i ∉ [253, 255, 256, 257, 258, 259, 260, 261, 254] → i ≠ 251 → i ≠ 252 → σe i = σ i) ∧
      ev c recvEmit σ = perform σe (rqPut 1 (encMsg (logged r b sh.s))) (fun σ => .ok (.v .unit, σ)) := by
  let σ5 := GS.upd (GS.upd σ 251 (encRec r)) 252 (.bool b)
  have h5 : σ5 204 = encShell sh := by simp [σ5, GS.upd, hR]
  obtain ⟨σe, hfe, hee⟩ := emit_blk c 253 254 255 256 257 258 259 260 261 (.var 251) (.var 252) σ5 sh
    (encRec r) (.bool b) (by decide) (by decide) h5 hW (by simp [ev, ret1, GS.upd, σ5]) (by simp [ev, ret1, GS.upd, σ5])
  refine ⟨σe, fun i h1 h2 h3 => by rw [hfe i h1]; simp [σ5, GS.upd, h2, h3], ?_⟩
  have hd : seqS c [.decl [251] (.var 217), .decl [252] (.var 249)] σ
      (fun σ => seqS c (emitE 0 0 253 254 (.var 251) (.var 252) 255 256 257 258 259 260 261) σ (ev c (.lit .unit))) =
      seqS c (emitE 0 0 253 254 (.var 251) (.var 252) 255 256 257 258 259 260 261) σ5 (ev c (.lit .unit)) := by
    simp [seqS, ev, seqV, ret1, need, bindAll, h217, σ5, su_ne _ _ (show (249 : Nat) ≠ 251 by decide), h249]
  rw [recvEmit, ev_inl, ev_blk, seqS_append, hd, ← ev_blk, hee, inl_perform]
  simp [encMsg, logged]

theorem seqS_one (c : Calls) (s : E) (σ : Store) (k : Store → Res) :
    seqS c [s] σ k = seqV (ev c s σ) (fun _ σ => k σ) := rfl

theorem obs_halt (σ : Store) {l : List V} (h : σ LOG = .arr l) : obsR (.ok (.halt, σ)) = some (l, .halt) := by
  simp [obsR, h, asArr]

/-- `if r >= 0 { q0.put(Rec{RESTART, r, -1}) }`. -/
theorem restart_ev (c : Calls) (σ : Store) (x : Int) (h : σ 250 = .int x) :
    ev c restartS σ = if 0 ≤ x then
      perform σ (rqPut (Msg.Rec ⟨Core.RESTART, x, -1⟩).q (encMsg (.Rec ⟨Core.RESTART, x, -1⟩))) (fun σ => .ok (.v .unit, σ))
    else .ok (.v .unit, σ) := by
  by_cases hx : 0 ≤ x
  · simp [restartS, ev, h, hx, seqS, seqV, seqL, effect, need, asBool, ret1, deref, bop, Msg.q, encMsg, encRec, Core.RESTART]
    simp only [perform]; cases σ BUDGET <;> simp; rename_i b; by_cases hb : 0 < b <;> simp [hb]
  · simp [restartS, ev, h, hx, seqV, need, asBool, ret1, deref, bop]

/-- The outer loop simulates the machine from `p3`: induction on the budget. -/
theorem outer (n F : Nat) : ∀ b k l O pre σ, b < k → b < F → SR l O b F pre σ →
    Sim (Lo (calls CoreOpt.prog (n + 2)) k σ) pre (.supervisor .p3 l) O b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b IH =>
  intro k l O pre σ hk hF H
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold Lo
  rw [loopF_b3, b3_eq, ev_blk]
  simp only [seqS]
  rw [ev_ite]
  obtain ⟨σf, hc, hf⟩ := cond_ev (calls CoreOpt.prog (n + 2)) σ l H.live H.sh
  rw [hc, seqV_ok]
  simp only [need, asBool]
  have F1 : ∀ i, i ≠ 214 → i ≠ 215 → i ≠ 216 → σf i = σ i := hf
  cases hfin : (l.live && (decide (allDone (abs l.sh.s)) && decide (l.sh.pending = 0)))
  · simp only [Bool.not_false, ite_true]
    obtain ⟨kk, hm3, hkk⟩ := m_p3_get l hfin
    have f1 : σf ORC = .arr (O.map encRec) := by rw [F1 _ (by decide) (by decide) (by decide)]; exact H.orc
    have f2 : σf BUDGET = .int b := by rw [F1 _ (by decide) (by decide) (by decide)]; exact H.bud
    have f3 : σf LOG = .arr pre := by rw [F1 _ (by decide) (by decide) (by decide)]; exact H.log
    rw [bodyE, ev_blk]
    have halt : (b = 0 ∨ O = []) →
        Sim (seqV (contL (calls CoreOpt.prog (n + 2)) k (seqS (calls CoreOpt.prog (n + 2))
          [.decl [217] (.eff (.qget 0) []), stopS, probeS, recvS, recvEmit] σf (ev (calls CoreOpt.prog (n + 2)) tailE)))
          (fun _ σ => Kend (calls CoreOpt.prog (n + 2)) σ)) pre (.supervisor .p3 l) O b := by
      intro h0
      rw [seqS_o (qget_halt _ σf O b f1 f2 h0) (by simp)]
      exact sim_get0 hm3 h0 (by simp [contL, seqV, obs_halt _ (logs_log _ _ f3)])
    cases O with
    | nil => exact halt (Or.inr rfl)
    | cons r O =>
    cases b with
    | zero => exact halt (Or.inl rfl)
    | succ b =>
    rw [seqS_v (qget_ev _ σf r O b f1 f2)]
    -- the record received
    have hQ : ∀ i, i ≠ 217 → i ≠ ORC → i ≠ BUDGET → i ≠ LOG →
        GS.upd (GS.upd (GS.upd (logs σf (rqGet 0)) BUDGET (.int b)) ORC (.arr (O.map encRec))) 217 (encRec r) i = σf i := by
      intro i a1 a2 a3 a4; rw [su_ne _ _ a1, su_ne _ _ a2, su_ne _ _ a3, logs_ne _ _ a4]
    have q4 : GS.upd (GS.upd (GS.upd (logs σf (rqGet 0)) BUDGET (.int b)) ORC (.arr (O.map encRec))) 217 (encRec r) LOG
        = .arr (pre ++ [rqGet 0]) := by
      rw [su_ne _ _ (by decide), su_ne _ _ (by decide), su_ne _ _ (by decide), logs_log _ _ f3]
    generalize hσq : GS.upd (GS.upd (GS.upd (logs σf (rqGet 0)) BUDGET (.int b)) ORC (.arr (O.map encRec))) 217
      (encRec r) = σq at hQ q4 ⊢
    have q1 : σq 217 = encRec r := by rw [← hσq]; exact su_eq _ _ _
    have q2 : σq ORC = .arr (O.map encRec) := by rw [← hσq, su_ne _ _ (by decide), su_eq]
    have q3 : σq BUDGET = .int b := by rw [← hσq, su_ne _ _ (by decide), su_ne _ _ (by decide), su_eq]
    have qK : ∀ i, (Kp i ∨ i = 204) → σq i = σ i := by
      intro i hi
      have : i ≠ 217 ∧ i ≠ ORC ∧ i ≠ BUDGET ∧ i ≠ LOG ∧ i ≠ 214 ∧ i ≠ 215 ∧ i ≠ 216 := by
        simp only [Kp, ORC, BUDGET, LOG, FUEL] at hi ⊢; omega
      rw [hQ i this.1 this.2.1 this.2.2.1 this.2.2.2.1, F1 i this.2.2.2.2.1 this.2.2.2.2.2.1 this.2.2.2.2.2.2]
    have qsh : σq 204 = encShell l.sh := by rw [qK 204 (Or.inr rfl)]; exact H.sh
    refine sim_get hm3 (hkk r) ?_
    by_cases h6 : r.kind = 6
    · have hs : ev (calls CoreOpt.prog (n + 2)) stopS σq = .ok (.brk, σq) := by
        rw [stop_ev _ σq r q1]; simp [h6]
      rw [seqS_o hs (by simp)]
      refine sim_next (m_p4_stop l r h6) ?_
      simp only [contL, seqV, ret1]
      exact end_sim n _ O b _ σq qsh H.si.wf q3 q4
    · have hs : ev (calls CoreOpt.prog (n + 2)) stopS σq = .ok (.v .unit, σq) := by
        rw [stop_ev _ σq r q1]; simp [h6]
      have hk8 : r.kind < 8 := H.kinds r (by simp)
      rw [seqS_v hs, seqS_v (probe_ev _ σq r q1 hk8)]
      have hB : r.kind = Core.CRASH → l.sh.s.crashes < 2147483647 := by
        intro hc; have := H.crash; simp [ncr, List.countP_cons, hc] at this; omega
      obtain ⟨b', g', att, -, -, -, -, -, hrv⟩ := receive_spec l.sh H.si.wf H.si.inv H.si.len H.si.sb r hk8 hB
      generalize hrr : (b', if b' && decide (r.kind = Core.CRASH) then r.w else -1) = bx at hrv
      obtain ⟨bv, x⟩ := bx
      generalize hsh : ({ s := g', attempts := att, pending := _ } : Core.Shell) = sh' at hrv
      obtain ⟨hS', hcr⟩ := recv_si H.si r hk8 hB hrv
      obtain ⟨σr, hev, hR, hfr⟩ := recv_ev n l.sh r σq qsh q1 H.si.wf H.si.inv H.si.sb H.si.len hk8 hB hrv
      rw [seqS_v hev]
      have RK : ∀ i, (Kp i ∨ i = ORC ∨ i = BUDGET ∨ i = LOG ∨ i = 217) →
          GS.upd (GS.upd σr 249 (.bool bv)) 250 (.int x) i = σq i := by
        intro i hi
        have : i ≠ 250 ∧ i ≠ 249 ∧ i ≠ 204 ∧ (i < 56 ∨ 112 < i) := by
          simp only [Kp, ORC, BUDGET, LOG, FUEL] at hi ⊢; omega
        rw [su_ne _ _ this.1, su_ne _ _ this.2.1, hfr i this.2.2.1 this.2.2.2]
      obtain ⟨σe, hfe, hre⟩ := recvEmit_ev (calls CoreOpt.prog (n + 2)) (GS.upd (GS.upd σr 249 (.bool bv)) 250 (.int x))
        sh' (by rw [su_ne _ _ (by decide), su_ne _ _ (by decide)]; exact hR) hS'.wf r bv
        (by rw [RK 217 (by simp)]; exact q1) (by rw [su_ne _ _ (by decide), su_eq])
      have EK : ∀ i, (Kp i ∨ i = ORC ∨ i = BUDGET ∨ i = LOG ∨ i = 217) → σe i = σq i := by
        intro i hi
        have : i ∉ [253, 255, 256, 257, 258, 259, 260, 261, 254] ∧ i ≠ 251 ∧ i ≠ 252 := by
          simp only [Kp, ORC, BUDGET, LOG, FUEL] at hi; simp; omega
        rw [hfe i this.1 this.2.1 this.2.2, RK i hi]
      have e204 : σe 204 = encShell sh' := by
        rw [hfe 204 (by decide) (by decide) (by decide), su_ne _ _ (by decide), su_ne _ _ (by decide)]; exact hR
      have e249 : σe 249 = .bool bv := by rw [hfe 249 (by decide) (by decide) (by decide), su_ne _ _ (by decide), su_eq]
      have e250 : σe 250 = .int x := by rw [hfe 250 (by decide) (by decide) (by decide), su_eq]
      have eL : σe LOG = .arr (pre ++ [rqGet 0]) := by rw [EK LOG (by simp)]; exact q4
      have eB : σe BUDGET = .int b := by rw [EK BUDGET (by simp)]; exact q3
      have hW' := hS'.wf
      have hm4 := m_p4_recv l r h6 hk8 hW' hrv
      have rq1 : rqPut 1 (encMsg (logged r bv sh'.s)) = rqPut (Msg.Logged (rcM r bv sh')).q
          (encMsg (.Logged (rcM r bv sh'))) := by simp [logged, rcM, Msg.q]
      rw [seqS_one, hre, seqV_perform]
      cases b with
      | zero =>
        rw [perform_h _ _ _ eB]
        refine sim_put0 hm4 ?_
        simp only [contL, seqV]; rw [obs_halt _ (logs_log _ _ eL), rq1]
      | succ b =>
        rw [perform_v _ _ _ _ eB]
        refine sim_put hm4 ?_
        rw [← rq1]
        simp only [seqV_ok, seqS]
        have mkSR : ∀ τ bb pre', τ 202 = σ 202 → τ 203 = σ 203 → τ 204 = encShell sh' → τ ORC = .arr (O.map encRec) →
            τ BUDGET = .int bb → τ FUEL = σ FUEL → τ LOG = .arr pre' → SR (rcL l r sh' bv x) O bb F pre' τ := by
          intro τ bb pre' a1 a2 a3 a4 a5 a6 a7
          refine ⟨by rw [a1]; simpa [rcL] using H.live, by rw [a2]; simpa [rcL] using H.pm, by simpa [rcL] using a3,
            a4, a5, by rw [a6]; exact H.fuel, a7, by simpa [rcL] using hS', fun r' h => H.kinds r' (by simp [h]), ?_⟩
          have := H.crash; simp only [rcL]
          by_cases hc : r.kind = Core.CRASH <;> simp [ncr, List.countP_cons, hc] at this hcr ⊢ <;> unfold ncr at * <;> omega
        have S1 : ∀ i, i ≠ LOG → i ≠ BUDGET → GS.upd (logs σe (rqPut 1 (encMsg (logged r bv sh'.s)))) BUDGET (.int b) i = σe i :=
          fun i h1 h2 => pl_ne _ _ _ h1 h2
        have s1L := pl_log σe (rqPut 1 (encMsg (logged r bv sh'.s))) (.int b) eL
        generalize hs1 : GS.upd (logs σe (rqPut 1 (encMsg (logged r bv sh'.s)))) BUDGET (.int b) = σ1 at S1 s1L ⊢
        have s1B : σ1 BUDGET = .int b := by rw [← hs1]; exact su_eq _ _ _
        have sE : ∀ i, (Kp i ∨ i = ORC ∨ i = 204 ∨ i = 249 ∨ i = 250) → σ1 i = σe i := by
          intro i hi; apply S1 <;> (simp only [Kp, ORC, BUDGET, LOG, FUEL] at hi ⊢; omega)
        have sK : ∀ i, Kp i → σ1 i = σ i := by
          intro i hi; rw [sE i (Or.inl hi), EK i (Or.inl hi), qK i (Or.inl hi)]
        have s1O : σ1 ORC = .arr (O.map encRec) := by rw [sE ORC (by simp), EK ORC (by simp)]; exact q2
        have s204 : σ1 204 = encShell sh' := by rw [sE 204 (by simp)]; exact e204
        have s249 : σ1 249 = .bool bv := by rw [sE 249 (by simp)]; exact e249
        have s250 : σ1 250 = .int x := by rw [sE 250 (by simp)]; exact e250
        have s202 : σ1 202 = .bool l.live := by rw [sK 202 (by simp [Kp])]; exact H.live
        have hm5 := m_p5 l r sh' bv x
        rw [tailE, ev_ite]
        simp only [ev, s202, seqV_ok, need, asBool]
        have s1F : σ1 FUEL = .int F := by rw [sK FUEL (by simp [Kp])]; exact H.fuel
        have SR1 := mkSR σ1 b _ (sK 202 (by simp [Kp])) (sK 203 (by simp [Kp])) s204 s1O s1B (sK FUEL (by simp [Kp])) s1L
        cases hlv : l.live
        · simp only [hlv, Bool.false_eq_true, ite_false] at hm5
          simp only [ret1, seqV_ok, Bool.false_eq_true, ite_false, seqS, seqV, ev, contL]
          exact sim_next hm5 (IH b (by omega) k _ O _ σ1 (by omega) (by omega) SR1)
        simp only [hlv, ite_true] at hm5
        cases bv
        · simp only [Bool.false_eq_true, ite_false] at hm5
          simp only [ret1, seqV_ok, ite_true, Bool.false_eq_true, ite_false, seqS, seqV, ev, contL, s249]
          exact sim_next hm5 (end_sim n _ O b _ σ1 (by simpa [rcL] using s204) (by simpa [rcL] using hS'.wf) s1B s1L)
        simp only [ite_true] at hm5
        simp only [ret1, seqV_ok, ite_true, seqS, s249, need, asBool]
        rw [restart_ev _ σ1 x s250]
        have hI : ∀ bm, bm ≤ b → bm < k → ∀ τ (bi : Nat) pre', bi ≤ bm → SR (rcL l r sh' true x) O bi F pre' τ →
            Sim (seqV (contL (calls CoreOpt.prog (n + 2)) k (loopF (ev (calls CoreOpt.prog (n + 2)) CoreOpt.sp7_b12) F τ))
              (fun _ σ => Kend (calls CoreOpt.prog (n + 2)) σ)) pre' (.supervisor .p6 (rcL l r sh' true x)) O bi := by
          intro bm hbm hbk τ bi pre' hbi HS
          exact inner n F k bm (fun b0 hb0 l' O' pre'' σ' H' => IH b0 (by omega) k l' O' pre'' σ' (by omega) (by omega) H')
            F bi _ O pre' τ hbi (by omega) HS
        by_cases hx : 0 ≤ x
        · simp only [hx, ite_true] at hm5 ⊢
          cases b with
          | zero =>
            rw [perform_h _ _ _ s1B]
            refine sim_put0 hm5 ?_
            simp only [seqV, contL]; exact obs_halt _ (logs_log _ _ s1L)
          | succ b2 =>
            rw [perform_v _ _ _ _ s1B]
            refine sim_put hm5 ?_
            simp only [seqV_ok]
            have t2L := pl_log σ1 (rqPut (Msg.Rec ⟨Core.RESTART, x, -1⟩).q (encMsg (.Rec ⟨Core.RESTART, x, -1⟩))) (.int b2) s1L
            have t2 : ∀ i, i ≠ LOG → i ≠ BUDGET → GS.upd (logs σ1 (rqPut (Msg.Rec ⟨Core.RESTART, x, -1⟩).q
                (encMsg (.Rec ⟨Core.RESTART, x, -1⟩)))) BUDGET (.int b2) i = σ1 i := fun i h1 h2 => pl_ne _ _ _ h1 h2
            rw [t2 FUEL (by decide) (by decide), s1F]
            simp only [asInt, Int.toNat_natCast]
            refine hI b2 (by omega) (by omega) _ b2 _ (Nat.le_refl _) ?_
            exact mkSR _ b2 _ (by rw [t2 _ (by decide) (by decide)]; exact sK 202 (by simp [Kp]))
              (by rw [t2 _ (by decide) (by decide)]; exact sK 203 (by simp [Kp]))
              (by rw [t2 _ (by decide) (by decide)]; exact s204) (by rw [t2 _ (by decide) (by decide)]; exact s1O)
              (su_eq _ _ _) (by rw [t2 _ (by decide) (by decide)]; exact sK FUEL (by simp [Kp])) t2L
        · simp only [hx, ite_false] at hm5 ⊢
          simp only [seqV_ok, s1F, asInt, Int.toNat_natCast]
          exact sim_next hm5 (hI b (Nat.le_refl _) (by omega) σ1 b _ (Nat.le_refl _) SR1)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine sim_next (m_p3_fin l hfin) ?_
    simp only [ev, seqS, contL, seqV, ret1]
    exact end_sim n l O b pre σf (by rw [F1 _ (by decide) (by decide) (by decide)]; exact H.sh) H.si.wf
      (by rw [F1 _ (by decide) (by decide) (by decide)]; exact H.bud)
      (by rw [F1 _ (by decide) (by decide) (by decide)]; exact H.log)

/-! ## The prologue: `shell_new`, inlined -/

/-- A counted loop whose body pushes the constant `w` onto field `f` of local `v`. -/
theorem push_loop (c : Calls) (v x cap f : Nat) (e : E) (w : V) (he : ∀ σ, ev c e σ = .ok (.v w, σ))
    (hw : ∀ σ, deref σ w = some w) (hvx : v ≠ x) (t : Nat) (fs : List V) (xs : List V) (m : Nat)
    (hf : f < fs.length) (hfx : fs[f] = .arr xs) (hcap : xs.length + m ≤ cap) :
    ∀ σ, σ v = .tag t fs → ∃ σ', loop (fun u σ => ev c (.blk [.push cap (.fld (.var v) f) e] (.lit .unit)) (GS.upd σ x u))
      ((iota m).map V.int) σ = .ok (.v .unit, σ') ∧
      σ' v = .tag t (fs.set f (.arr (xs ++ List.replicate m w))) ∧ (0 < m → σ' x = .int (m - 1 : Nat)) ∧
      ∀ i, i ≠ v → i ≠ x → σ' i = σ i := by
  intro σ hv
  have := loop_inv (iota m) V.int (fun u σ => ev c (.blk [.push cap (.fld (.var v) f) e] (.lit .unit)) (GS.upd σ x u))
    (fun k τ => τ v = .tag t (fs.set f (.arr (xs ++ List.replicate k w))) ∧ (0 < k → τ x = .int (k - 1 : Nat)) ∧
      ∀ i, i ≠ v → i ≠ x → τ i = σ i)
    (by
      rintro k hk τ ⟨h1, -, h2⟩
      have hk' : k < m := by simpa [iota] using hk
      refine ⟨GS.upd (GS.upd τ x (.int (iota m)[k])) v (.tag t (fs.set f (.arr (xs ++ List.replicate (k + 1) w)))), ?_,
        su_eq _ _ _, fun _ => by rw [su_ne _ _ (Ne.symm hvx), su_eq]; simp [iota], ?_⟩
      · have hv' : GS.upd τ x (.int (iota m)[k]) v = .tag t (fs.set f (.arr (xs ++ List.replicate k w))) := by
          rw [su_ne _ _ hvx]; exact h1
        have hl : xs.length + k < cap := by omega
        simp [ev, seqS, seqV, seqP, hv', he, hw, getAt, GS.setAt, hf, asArr, ret1, need, List.getElem_set, hl,
          List.replicate_succ', List.set_set]
      · intro i hi hix; rw [su_ne _ _ hi, su_ne _ _ hix]; exact h2 i hi hix)
    σ ⟨by rw [hv]; simp only [List.replicate_zero, List.append_nil, ← hfx, List.set_getElem_self], by omega,
      fun _ _ _ => rfl⟩
  obtain ⟨σ', h1, h2, h3, h4⟩ := this
  exact ⟨σ', h1, by simpa [iota] using h2, by simpa [iota] using h3, h4⟩

/-- The same loop as a `for i in 0..m`, its exact store after. -/
theorem forN_push (c : Calls) (v x y cap f : Nat) (e : E) (w : V) (he : ∀ σ, ev c e σ = .ok (.v w, σ))
    (hw : ∀ σ, deref σ w = some w) (hvx : v ≠ x) (t : Nat) (fs : List V) (xs : List V) (m : Nat) (hm : 0 < m)
    (hf : f < fs.length) (hfx : fs[f] = .arr xs) (hcap : xs.length + m ≤ cap) (σ : Store)
    (hv : σ v = .tag t fs) (hy : σ y = .int m) :
    ev c (.forN x (.var y) (.blk [.push cap (.fld (.var v) f) e] (.lit .unit))) σ =
      .ok (.v .unit, GS.upd (GS.upd σ x (.int (m - 1 : Nat))) v (.tag t (fs.set f (.arr (xs ++ List.replicate m w))))) := by
  obtain ⟨σ', h1, h2, h3, h4⟩ := push_loop c v x cap f e w he hw hvx t fs xs m hf hfx hcap σ hv
  have : σ' = GS.upd (GS.upd σ x (.int (m - 1 : Nat))) v (.tag t (fs.set f (.arr (xs ++ List.replicate m w)))) := by
    funext i
    by_cases hi : i = v
    · subst hi; rw [su_eq]; exact h2
    by_cases hix : i = x
    · subst hix; rw [su_ne _ _ hi, su_eq]; exact h3 hm
    rw [su_ne _ _ hi, su_ne _ _ hix]; exact h4 i hi hix
  subst this
  rw [ev]; simp only [ev, seqV, hy, need, deref, Option.bind, asInt]
  simp only [ret1, bind, Option.bind, asInt, Int.toNat_natCast]
  exact h1

def shell0 (W J : Nat) : Core.Shell := ⟨sup0 W J, List.replicate J 0, 0⟩

theorem ev_decl1 (c : Calls) (x : Nat) (e : E) (σ : Store) :
    ev c (.decl [x] e) σ = seqV (ev c e σ) (fun v σ => ret1 (GS.upd σ x v) .unit) := by
  simp [ev, bindAll, need]

def supNewE : E := .inl 9 (.blk [(.decl [208] (.var 205)), (.decl [209] (.var 206)), (.assert (.and (.and (.and
      (.bin .ge 0 (.var 208) (.lit (.int (1 : Int)))) (.bin .le 0 (.var 208) (.lit (.int (16 : Int)))))
      (.bin .ge 0 (.var 209) (.lit (.int (1 : Int))))) (.bin .le 0 (.var 209) (.lit (.int (64 : Int)))))),
      (.decl [210] (.mk 0 [(.arrLit []), (.arrLit []), (.lit (.int (0 : Int))), (.lit (.int (0 : Int)))])),
      (.forN 211 (.var 208) CoreOpt.sp7_b0), (.forN 212 (.var 209) CoreOpt.sp7_b1), (.ret 9 [(.var 210)])] (.lit .unit))

theorem shellNew_eq : shellNewE = .inl 8 (.blk [(.decl [205] (.var 200)), (.decl [206] (.var 201)),
    (.decl [207] (.mk 0 [supNewE, (.arrLit []), (.lit (.int (0 : Int)))])), (.forN 213 (.var 206) CoreOpt.sp7_b2)]
    (.var 207)) := rfl

/-- `sup_new`'s body, inlined: after its `return`, `sup0`. -/
theorem supNew_ev (c : Calls) (σ : Store) (W J : Nat) (h0 : σ 205 = .int W) (h1 : σ 206 = .int J)
    (hW : 1 ≤ W ∧ W ≤ 16) (hJ : 1 ≤ J ∧ J ≤ 64) :
    ∃ σ', ev c supNewE σ = .ok (.v (encSup (sup0 W J)), σ') ∧ ∀ i, (i < 208 ∨ 212 < i) → σ' i = σ i := by
  have a1 : (1 : Int) ≤ W := by omega
  have a2 : (W : Int) ≤ 16 := by omega
  have a3 : (1 : Int) ≤ J := by omega
  have a4 : (J : Int) ≤ 64 := by omega
  rw [supNewE, ev_inl, ev_blk]
  simp only [CoreOpt.sp7_b0, CoreOpt.sp7_b1]
  rw [seqS_v (show ev c (.decl [208] (.var 205)) σ = .ok (.v .unit, GS.upd σ 208 (.int W)) by
    simp [ev_decl1, ev, h0, seqV, ret1, bindAll, need])]
  rw [seqS_v (show ev c (.decl [209] (.var 206)) (GS.upd σ 208 (.int W)) =
    .ok (.v .unit, GS.upd (GS.upd σ 208 (.int W)) 209 (.int J)) by
    simp [ev_decl1, ev, h1, seqV, ret1, bindAll, need, su_ne _ _ (show (206 : Nat) ≠ 208 by decide)])]
  rw [seqS_v (show ev c (.assert _) (GS.upd (GS.upd σ 208 (.int W)) 209 (.int J)) =
    .ok (.v .unit, GS.upd (GS.upd σ 208 (.int W)) 209 (.int J)) by
    simp [ev, seqV, ret1, need, deref, bop, asBool, GS.upd, a1, a2, a3, a4])]
  rw [seqS_v (show ev c (.decl [210] _) (GS.upd (GS.upd σ 208 (.int W)) 209 (.int J)) =
    .ok (.v .unit, GS.upd (GS.upd (GS.upd σ 208 (.int W)) 209 (.int J)) 210 (.tag 0 [.arr [], .arr [], .int 0, .int 0])) by
    simp [ev_decl1, ev, seqV, seqL, ret1, bindAll, need])]
  rw [seqS_v (forN_push c 210 211 208 16 0 (.mk 0 []) (.tag 0 []) (fun _ => rfl) (fun _ => rfl) (by decide) 0
    [.arr [], .arr [], .int 0, .int 0] [] W (by omega) (by simp) rfl (by simp; omega) _ (su_eq _ _ _)
    (by simp [GS.upd]))]
  rw [seqS_v (forN_push c 210 212 209 64 1 (.mk 0 []) (.tag 0 []) (fun _ => rfl) (fun _ => rfl) (by decide) 0
    _ [] J (by omega) (by simp) rfl (by simp; omega) _ (su_eq _ _ _) (by simp [GS.upd]))]
  refine ⟨_, by simp [seqS, seqV, seqL, ev, ret1, su_eq, encSup, sup0, encSlot, encJob, List.map_replicate]; rfl, ?_⟩
  intro i hi
  simp only [GS.upd, show i ≠ 208 by omega, show i ≠ 209 by omega, show i ≠ 210 by omega, show i ≠ 211 by omega,
    show i ≠ 212 by omega, ite_false]

theorem shellNew_ev (c : Calls) (σ : Store) (W J : Nat) (h0 : σ 200 = .int W) (h1 : σ 201 = .int J)
    (hW : 1 ≤ W ∧ W ≤ 16) (hJ : 1 ≤ J ∧ J ≤ 64) :
    ∃ σ', ev c shellNewE σ = .ok (.v (encShell (shell0 W J)), σ') ∧ ∀ i, (i < 205 ∨ 213 < i) → σ' i = σ i := by
  rw [shellNew_eq, ev_inl, ev_blk]
  simp only [CoreOpt.sp7_b2]
  rw [seqS_v (show ev c (.decl [205] (.var 200)) σ = .ok (.v .unit, GS.upd σ 205 (.int W)) by
    simp [ev_decl1, ev, h0, seqV, ret1, bindAll, need])]
  rw [seqS_v (show ev c (.decl [206] (.var 201)) (GS.upd σ 205 (.int W)) =
    .ok (.v .unit, GS.upd (GS.upd σ 205 (.int W)) 206 (.int J)) by
    simp [ev_decl1, ev, h1, seqV, ret1, bindAll, need, su_ne _ _ (show (201 : Nat) ≠ 205 by decide)])]
  obtain ⟨σs, hs, hsf⟩ := supNew_ev c (GS.upd (GS.upd σ 205 (.int W)) 206 (.int J)) W J
    (by simp [GS.upd]) (su_eq _ _ _) hW hJ
  rw [seqS_v (show ev c (.decl [207] (.mk 0 [supNewE, (.arrLit []), (.lit (.int (0 : Int)))]))
      (GS.upd (GS.upd σ 205 (.int W)) 206 (.int J)) =
    .ok (.v .unit, GS.upd σs 207 (.tag 0 [encSup (sup0 W J), .arr [], .int 0])) by
    simp [ev_decl1, ev, seqV, seqL, ret1, bindAll, need, hs])]
  have h206 : GS.upd σs 207 (.tag 0 [encSup (sup0 W J), .arr [], .int 0]) 206 = .int J := by
    rw [su_ne _ _ (by decide), hsf 206 (by omega), su_eq]
  rw [seqS_v (forN_push c 207 213 206 64 1 (.lit (.int 0)) (.int 0) (fun _ => rfl) (fun _ => rfl) (by decide) 0
    _ [] J (by omega) (by simp) rfl (by simp; omega) _ (su_eq _ _ _) h206)]
  refine ⟨_, by simp [seqS, ev, ret1, su_eq, encShell, shell0]; rfl, ?_⟩
  intro i hi
  rw [su_ne _ _ (by omega), su_ne _ _ (by omega), su_ne _ _ (by omega), hsf i (by omega)]
  simp only [GS.upd, show i ≠ 205 by omega, show i ≠ 206 by omega, ite_false]

/-- Out-of-range sizes fail `sup_new`'s `assert`. -/
theorem shellNew_abort (c : Calls) (σ : Store) (nw nj : Int) (h0 : σ 200 = .int nw) (h1 : σ 201 = .int nj)
    (hb : ¬((1 ≤ nw ∧ nw ≤ 16) ∧ (1 ≤ nj ∧ nj ≤ 64))) : ev c shellNewE σ = .error .abort := by
  have hs : ev c supNewE (GS.upd (GS.upd σ 205 (.int nw)) 206 (.int nj)) = .error .abort := by
    rw [supNewE, ev_inl, ev_blk]
    rw [seqS_v (show ev c (.decl [208] (.var 205)) _ = .ok (.v .unit, GS.upd (GS.upd (GS.upd σ 205 (.int nw)) 206 (.int nj)) 208 (.int nw)) by
      simp [ev_decl1, ev, seqV, ret1, bindAll, need, GS.upd])]
    rw [seqS_v (show ev c (.decl [209] (.var 206)) _ = .ok (.v .unit, GS.upd (GS.upd (GS.upd (GS.upd σ 205 (.int nw)) 206 (.int nj)) 208 (.int nw)) 209 (.int nj)) by
      simp [ev_decl1, ev, seqV, ret1, bindAll, need, GS.upd])]
    rw [seqS_o (r := .error .abort) (by
      simp only [ev, seqV, ret1, need, deref, bop, asBool, GS.upd]
      by_cases a1 : 1 ≤ nw <;> by_cases a2 : nw ≤ 16 <;> by_cases a3 : 1 ≤ nj <;> by_cases a4 : nj ≤ 64 <;>
        simp [a1, a2, a3, a4, GS.upd] <;> omega) (by simp)]
  rw [shellNew_eq, ev_inl, ev_blk]
  rw [seqS_v (show ev c (.decl [205] (.var 200)) σ = .ok (.v .unit, GS.upd σ 205 (.int nw)) by
    simp [ev_decl1, ev, h0, seqV, ret1, bindAll, need])]
  rw [seqS_v (show ev c (.decl [206] (.var 201)) (GS.upd σ 205 (.int nw)) =
    .ok (.v .unit, GS.upd (GS.upd σ 205 (.int nw)) 206 (.int nj)) by
    simp [ev_decl1, ev, h1, seqV, ret1, bindAll, need, su_ne _ _ (show (201 : Nat) ≠ 205 by decide)])]
  rw [seqS_o (r := .error .abort) (by simp [ev_decl1, ev, seqV, seqL, hs]) (by simp)]

/-! ## The whole thread -/

/-- The supervisor's machine state on spawn. -/
def supSt (nw nj : Int) (live : Bool) (pm : Int) : St :=
  .supervisor .p0 { (default : supervisorL) with nw := nw, nj := nj, live := live, pm := pm }

def p0L (l : supervisorL) (sh : Core.Shell) : supervisorL :=
  let r : Core.Rec := ⟨Threads.INIT, -1, -1⟩
  { l with sh := sh, emit_r := r, emit_ok := true, emit_s := sh.s, emit_m := ⟨r, true, alist sh.s⟩ }

theorem m_p0 (l : supervisorL) (sh : Core.Shell) (h : Core.shell_new l.nw l.nj = some sh) (hW : WF sh.s) :
    ∃ l', prog (.supervisor .p0 l) = some (.put (logged ⟨Threads.INIT, -1, -1⟩ true sh.s) (.supervisor .p3 l')) ∧
      l'.sh = sh ∧ l'.live = l.live ∧ l'.pm = l.pm :=
  ⟨p0L l sh, by simp [prog, supervisor_at, h, m_alpha _ hW, logged, p0L], rfl, rfl, rfl⟩

theorem m_p0_none (l : supervisorL) (h : Core.shell_new l.nw l.nj = none) : prog (.supervisor .p0 l) = none := by
  simp [prog, supervisor_at, h]

theorem SI_shell0 {W J : Nat} (hW : 1 ≤ W ∧ W ≤ 16) (hJ : 1 ≤ J ∧ J ≤ 64) : SI (shell0 W J) :=
  ⟨WF_sup0 (by omega) (by omega), by rw [show (shell0 W J).s = sup0 W J from rfl, abs_sup0]; exact Supervisor.init_Inv W J,
    ⟨by simp [shell0, sup0], by simp [shell0, sup0]⟩, by simp [shell0, sup0]⟩

theorem shell_new_eq {W J : Nat} (hW : 1 ≤ W ∧ W ≤ 16) (hJ : 1 ≤ J ∧ J ≤ 64) :
    Core.shell_new W J = some (shell0 W J) := by
  have hs := sup_new_eq (nw := W) (nj := J) (by simp [Core.MAXW]; omega) (by simp [Core.MAXJ]; omega)
  simp only [Int.toNat_natCast] at hs
  have hrep : ∀ n (y : Core.Shell), Nat.repeat (fun y : Core.Shell => { y with attempts := y.attempts ++ [(0 : Int)] }) n y =
      { y with attempts := y.attempts ++ List.replicate n 0 } := by
    intro n y; induction n with
    | zero => simp [Nat.repeat]
    | succ n ih => simp [Nat.repeat, ih, List.replicate_succ']
  have hl := forIn_pushc (List.range J) ({ s := sup0 W J, attempts := [], pending := 0 } : Core.Shell) Core.MAXJ
    (·.attempts) (fun y t => { y with attempts := t }) (0 : Int) (fun _ _ => rfl) (by simp [Core.MAXJ]; omega)
  simp only [List.length_range, hrep, List.nil_append] at hl
  simp [Core.shell_new, hs, hl, shell0]

/-- The thread's store after binding its parameters. -/
def σI (nw nj : Int) (live : Bool) (pm : Int) (O : List Core.Rec) (b F : Nat) : Store :=
  GS.upd (GS.upd (GS.upd (GS.upd (σ0 O b F) 200 (.int nw)) 201 (.int nj)) 202 (.bool live)) 203 (.int pm)

theorem oobs_sup (n : Nat) (nw nj : Int) (live : Bool) (pm : Int) (O : List Core.Rec) (b F : Nat) :
    oobs n 7 [.int nw, .int nj, .bool live, .int pm] O b F = obsR (ev (calls CoreOpt.prog n) CoreOpt.sp7.2
      (σI nw nj live pm O b F)) := by
  simp only [oobs, show CoreOpt.prog 7 = some CoreOpt.sp7 from rfl, sp7_eq, argv, bindAll]
  simp only [List.length, List.zip, List.zipWith, List.foldl, ite_true, σI]
  generalize ev _ _ _ = r
  rcases r with f | ⟨o, σ'⟩
  · cases f <;> rfl
  · cases o <;> rfl

/-- **The optimized supervisor thread is its machine.** On any messages `O` that are records
(no probes) with fewer than `2³¹ - 1` crashes, and any budget `b` below the loop bound `F`. -/
theorem sup_obs (n F : Nat) (nw nj : Int) (live : Bool) (pm : Int) (O : List Core.Rec) (b : Nat) (hF : b < F)
    (hk : ∀ r ∈ O, r.kind < Supervisor.Wire.PROBE) (hcr : (ncr O : Int) < 2147483647) :
    ∃ N, Eqv (oobs (n + 2) 7 [.int nw, .int nj, .bool live, .int pm] O b F) (mobs N (supSt nw nj live pm) O b) := by
  rw [oobs_sup, sp7_eq]
  suffices h : Sim (ev (calls CoreOpt.prog (n + 2)) (.blk [.decl [204] shellNewE, emitCallE (-1), .loopE CoreOpt.sp7_b3,
      emitCallE 7] (.lit .unit)) (σI nw nj live pm O b F)) [] (supSt nw nj live pm) O b by
    obtain ⟨N, x, y, hx, hy, hn⟩ := h
    refine ⟨N, x, y, hx, ?_, hn⟩
    cases hm : mobs N (supSt nw nj live pm) O b with
    | none => simp [hm] at hy
    | some z =>
      simp only [hm, Option.map_some, cat, List.nil_append, Option.some.injEq] at hy
      rw [← hy]
  have i200 : σI nw nj live pm O b F 200 = .int nw := by simp [σI, GS.upd]
  have i201 : σI nw nj live pm O b F 201 = .int nj := by simp [σI, GS.upd]
  rw [ev_blk]
  by_cases hb' : ¬((1 ≤ nw ∧ nw ≤ 16) ∧ (1 ≤ nj ∧ nj ≤ 64))
  · have hb := hb'
    rw [seqS_o (r := .error .abort) (by rw [ev_decl1, shellNew_abort _ _ nw nj i200 i201 hb]; rfl) (by simp)]
    have hn : Core.shell_new nw nj = none := by
      cases h : Core.shell_new nw nj with
      | none => rfl
      | some sh => exact absurd (sup_new_bounds (shell_new_spec h).1) hb
    exact ⟨1, _, _, rfl, by simp [mobs, supSt, m_p0_none { (default : supervisorL) with nw := nw, nj := nj, live := live, pm := pm } hn, cat], rfl⟩
  have hb : (1 ≤ nw ∧ nw ≤ 16) ∧ (1 ≤ nj ∧ nj ≤ 64) := Classical.not_not.mp hb'
  obtain ⟨W, rfl⟩ : ∃ W : Nat, nw = W := ⟨nw.toNat, by omega⟩
  obtain ⟨J, rfl⟩ : ∃ J : Nat, nj = J := ⟨nj.toNat, by omega⟩
  have hW : 1 ≤ W ∧ W ≤ 16 := by omega
  have hJ : 1 ≤ J ∧ J ≤ 64 := by omega
  obtain ⟨σs, hs, hsf⟩ := shellNew_ev (calls CoreOpt.prog (n + 2)) _ W J i200 i201 hW hJ
  rw [seqS_v (show ev (calls CoreOpt.prog (n + 2)) (.decl [204] shellNewE) (σI W J live pm O b F) =
    .ok (.v .unit, GS.upd σs 204 (encShell (shell0 W J))) by rw [ev_decl1, hs]; rfl)]
  have SI0 := SI_shell0 hW hJ
  have k1 : ∀ i, (i < 204 ∨ 213 < i) → GS.upd σs 204 (encShell (shell0 W J)) i = σI W J live pm O b F i := by
    intro i hi; rw [su_ne _ _ (by omega), hsf i (by omega)]
  obtain ⟨σ', hf, he⟩ := emit_at n (-1) (GS.upd σs 204 (encShell (shell0 W J))) (shell0 W J) (su_eq _ _ _) SI0.wf
    (b := b) (by rw [k1 _ (by simp [BUDGET])]; simp [σI, σ0, GS.upd, BUDGET, LOG, ORC])
    (pre := []) (by rw [k1 _ (by simp [LOG])]; simp [σI, σ0, GS.upd, BUDGET, LOG, ORC])
  have hm : prog (supSt W J live pm) = some (.put (logged ⟨Threads.INIT, -1, -1⟩ true (shell0 W J).s)
      (.supervisor .p3 (p0L { (default : supervisorL) with nw := W, nj := J, live := live, pm := pm } (shell0 W J)))) := by
    simp [supSt, prog, supervisor_at, shell_new_eq hW hJ, m_alpha _ SI0.wf, logged, p0L]
  have rq : rqPut 1 (encMsg (logged ⟨-1, -1, -1⟩ true (shell0 W J).s)) =
      rqPut (logged ⟨Threads.INIT, -1, -1⟩ true (shell0 W J).s).q (encMsg (logged ⟨Threads.INIT, -1, -1⟩ true (shell0 W J).s)) := by
    simp [logged, Msg.q, Threads.INIT]
  have K : ∀ i, (i < 204 ∨ 285 < i) → i ≠ LOG → i ≠ BUDGET → σ' i = σI W J live pm O b F i := by
    intro i hi h1 h2; rw [hf i (by omega) h1 h2, k1 i (by omega)]
  cases b with
  | zero =>
    rw [seqS_o he (by simp)]
    refine sim_put0 hm ?_
    rw [← rq]; simp [obsR, su_eq, asArr]
  | succ b =>
    rw [seqS_v he]
    refine sim_put hm ?_
    rw [← rq]
    generalize hσ2 : GS.upd (GS.upd σ' LOG (.arr ([] ++ [rqPut 1 (encMsg (logged ⟨-1, -1, -1⟩ true (shell0 W J).s))])))
      BUDGET (.int b) = σ2
    have K2 : ∀ i, (i < 204 ∨ 285 < i) → i ≠ LOG → i ≠ BUDGET → σ2 i = σI W J live pm O (b + 1) F i := by
      intro i hi h1 h2; rw [← hσ2, su_ne _ _ h2, su_ne _ _ h1]; exact K i hi h1 h2
    have f2 : σ2 FUEL = .int F := by rw [K2 _ (by simp [FUEL]) (by simp [FUEL, LOG]) (by simp [FUEL, BUDGET])]; simp [σI, σ0, GS.upd, FUEL, LOG, ORC, BUDGET]
    have hLo : seqS (calls CoreOpt.prog (n + 2)) [.loopE CoreOpt.sp7_b3, emitCallE 7] σ2
        (ev (calls CoreOpt.prog (n + 2)) (.lit .unit)) = Lo (calls CoreOpt.prog (n + 2)) F σ2 := by
      simp only [Lo, Kend, seqS, ev, f2, need, asInt, Int.toNat_natCast]
    rw [hLo]
    refine outer n F b F _ O _ σ2 (by omega) (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, SI0, hk, ?_⟩
    · rw [K2 202 (by omega) (by simp [LOG]) (by simp [BUDGET])]; simp [σI, GS.upd, p0L]
    · rw [K2 203 (by omega) (by simp [LOG]) (by simp [BUDGET])]; simp [σI, GS.upd, p0L]
    · rw [← hσ2, su_ne _ _ (by simp [BUDGET]), su_ne _ _ (by simp [LOG]), hf 204 (by omega) (by simp [LOG]) (by simp [BUDGET]), su_eq]
      rfl
    · rw [K2 _ (by simp [ORC]) (by simp [ORC, LOG]) (by simp [ORC, BUDGET])]; simp [σI, σ0, GS.upd, FUEL, LOG, ORC, BUDGET]
    · rw [← hσ2, su_eq]
    · exact f2
    · rw [← hσ2, su_ne _ _ (by simp [BUDGET, LOG]), su_eq]
    · simp [p0L, shell0, sup0]; exact hcr

end OptSup
