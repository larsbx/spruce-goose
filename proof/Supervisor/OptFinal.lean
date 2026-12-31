import Supervisor.OptWhole
import Supervisor.OptWire

/-!
# `main` to the end, in the running system

`OptWhole` runs `main` until `collect` sees END, and there `main` leaves the system. The rest of
`main` makes two requests of the runtime: `thread_wait(sup)`, which returns once the
supervisor has returned, and `write_file`, which the operating system answers with success or
failure (`OptArgs.main_runs`). Neither touches a queue. Here they are steps of the system:
- `leave`: `main` passes END, holding the messages `O` it received;
- `join`: enabled once no supervisor thread is running;
- `write w`: the file is written (`w`) or not;
- `halt`: `main` returns, and the process ends; threads still running stop where they are.

Until `halt` the other threads go on as before. The theorems: no abort, every run finite, no
state stuck before `main` returns, and the file written is the checker's file of a finished model run.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OptFinal
open GS GooseRt GooseLift Threads OptRefines OptThreads OptSup OptStart OptMain OptSystem OptWhole OptArgs
  OptWire Supervisor Supervisor.CoreRefines Supervisor.Live Supervisor.Sys

/-- What `main` does after `collect`: it holds `args` and the messages `O`. -/
inductive Post where
  | collecting
  | joining (args : List V) (O : List Logged)
  | writing (args : List V) (O : List Logged)
  | done (args : List V) (O : List Logged) (w : Bool)
  | exited (args : List V) (O : List Logged) (w : Bool)

def Post.rank : Post → Nat
  | .collecting => 4 | .joining .. => 3 | .writing .. => 2 | .done .. => 1 | .exited .. => 0

/-- The process has ended: `main` returned. -/
def Post.over : Post → Bool
  | .exited .. => true
  | _ => false

structure FSys where
  p : WSys
  post : Post

def isMain : WSt → Bool
  | .main .. => true
  | .thr _ => false

abbrev IsMain (t : WSt) : Prop := isMain t = true

/-- The supervisor: the thread `start` spawned, specialization 7. -/
def IsSup : WSt → Prop
  | .thr (.code sp _ _ _) => sp = 7
  | .main .. => False

def HasMain (p : WSys) : Prop := ∃ t ∈ p.threads, IsMain t

inductive FStep (d : Nat) (φ : Nat → Nat) : FSys → FSys → Prop where
  | sys {p p' : WSys} {post : Post} : WStep d φ p p' → (HasMain p → HasMain p') → post.over = false →
      FStep d φ ⟨p, post⟩ ⟨p', post⟩
  | leave {p : WSys} {l₁ l₂ : List WSt} {args : List V} {O : List Logged} {k : Nat} : p.aborted = false →
      p.threads = l₁ ++ .main args O k :: l₂ → wprog d φ (.main args O k) = some .exit →
      FStep d φ ⟨p, .collecting⟩ ⟨{ p with threads := l₁ ++ l₂ }, .joining args O⟩
  | join {p : WSys} {args : List V} {O : List Logged} : p.aborted = false → (∀ t ∈ p.threads, ¬IsSup t) →
      FStep d φ ⟨p, .joining args O⟩ ⟨p, .writing args O⟩
  | write {p : WSys} {args : List V} {O : List Logged} (w : Bool) : p.aborted = false →
      FStep d φ ⟨p, .writing args O⟩ ⟨p, .done args O w⟩
  /-- `main` returns, and the process ends: the threads still running stop where they are. -/
  | halt {p : WSys} {args : List V} {O : List Logged} {w : Bool} : p.aborted = false →
      FStep d φ ⟨p, .done args O w⟩ ⟨p, .exited args O w⟩

def fsys0 (nw nj pm : Int) : FSys := ⟨wsys0 nw nj pm, .collecting⟩

inductive FReach (d : Nat) (φ : Nat → Nat) (s₀ : FSys) : FSys → Prop where
  | init : FReach d φ s₀ s₀
  | step {s s' : FSys} : FReach d φ s₀ s → FStep d φ s s' → FReach d φ s₀ s'

section
variable {d : Nat} {φ : Nat → Nat} {nw nj pm : Int}

/-- Every step is a step of `OptWhole`, or leaves its state as it is. -/
theorem fstep_w {s s' : FSys} (h : FStep d φ s s') : WStep d φ s.p s'.p ∨ s'.p = s.p := by
  cases h with
  | sys h _ _ => exact .inl h
  | leave ha ht hx => exact .inl (.exit ha ht hx)
  | join => exact .inr rfl
  | write => exact .inr rfl
  | halt => exact .inr rfl

theorem freach_w {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) : WReach d φ nw nj pm s.p := by
  induction h with
  | init => exact .init
  | step _ hs ih => rcases fstep_w hs with h | h
                    · exact .step ih h
                    · rw [h]; exact ih

/-- A thread that is not `main` spawns and becomes only threads that are not `main`. -/
theorem thr_succ {o : OSt} {a : Act WSt Msg} (h : wprog d φ (.thr o) = some a) :
    match a with
    | .next s' => ¬IsMain s' | .put _ s' => ¬IsMain s' | .spawn t s' => ¬IsMain t ∧ ¬IsMain s'
    | .get _ k => ∀ m s', k m = some s' → ¬IsMain s' | .exit => True := by
  simp only [wprog, Option.map_eq_some_iff] at h
  obtain ⟨b, -, rfl⟩ := h
  cases b <;> simp [Act.map, isMain]

/-- Once `main` has gone, it does not come back. -/
theorem no_main {p p' : WSys} (h : WStep d φ p p') (hn : ¬HasMain p) : ¬HasMain p' := by
  have hl : ∀ {l₁ l₂ : List WSt} {s : WSt}, p.threads = l₁ ++ s :: l₂ → ¬IsMain s ∧ ∀ t ∈ l₁ ++ l₂, ¬IsMain t :=
    fun {l₁ l₂ s} ht => ⟨fun hs => hn ⟨s, by simp [ht], hs⟩, fun t ht' hm => hn ⟨t, by rw [ht]; simp at ht' ⊢; rcases ht' with h | h <;> simp [h], hm⟩⟩
  rintro ⟨t, ht, hm⟩
  cases h with
  | @next l₁ l₂ s s' _ hs hp =>
    obtain ⟨hs0, hr⟩ := hl hs
    cases s with
    | main => exact hs0 rfl
    | thr o => have := thr_succ hp; simp at ht; rcases ht with h | h | h
               · exact hr t (by simp [h]) hm
               · subst h; exact this hm
               · exact hr t (by simp [h]) hm
  | @put l₁ l₂ s s' _ _ hs hp =>
    obtain ⟨hs0, hr⟩ := hl hs
    cases s with
    | main => exact hs0 rfl
    | thr o => have := thr_succ hp; simp at ht; rcases ht with h | h | h
               · exact hr t (by simp [h]) hm
               · subst h; exact this hm
               · exact hr t (by simp [h]) hm
  | @get l₁ l₂ s s' _ _ m _ _ hs hp _ hk =>
    obtain ⟨hs0, hr⟩ := hl hs
    cases s with
    | main => exact hs0 rfl
    | thr o => have := thr_succ hp; simp at ht; rcases ht with h | h | h
               · exact hr t (by simp [h]) hm
               · subst h; exact this m t hk hm
               · exact hr t (by simp [h]) hm
  | @spawn l₁ l₂ s s' t' _ hs hp =>
    obtain ⟨hs0, hr⟩ := hl hs
    cases s with
    | main => exact hs0 rfl
    | thr o => have := thr_succ hp; simp at ht; rcases ht with h | h | h | h
               · exact hr t (by simp [h]) hm
               · subst h; exact this.2 hm
               · exact hr t (by simp [h]) hm
               · subst h; exact this.1 hm
  | @exit l₁ l₂ s _ hs _ =>
    exact (hl hs).2 t ht hm
  | abort _ _ _ => exact hn ⟨t, ht, hm⟩

/-- `main`'s actions leave it `main`. -/
theorem main_succ {a : List V} {O : List Logged} {k : Nat} {x : Act WSt Msg} (h : wprog d φ (.main a O k) = some x) :
    match x with
    | .next s' => IsMain s' | .put _ s' => IsMain s' | .spawn _ s' => IsMain s'
    | .get _ r => ∀ m s', r m = some s' → IsMain s' | .exit => True := by
  simp only [wprog, nextAct] at h
  split at h
  · split at h
    · rename_i rq _
      simp only [request] at h
      split at h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · cases h; rfl
      · cases h; intro m s' hm; cases m <;> simp [gotL] at hm; subst hm; rfl
      · cases h
    · cases h
  · cases h; trivial
  · cases h

theorem mid {α : Type} {t x : α} {l₁ l₂ : List α} (h : t ∈ l₁ ++ l₂) : t ∈ l₁ ++ x :: l₂ :=
  List.mem_append.2 ((List.mem_append.1 h).imp id (List.mem_cons_of_mem _))

/-- A step that takes `main` away is `main`'s exit. -/
theorem drop_main {p p' : WSys} (h : WStep d φ p p') (hm : HasMain p) (hn : ¬HasMain p') :
    ∃ l₁ l₂ a O k, p.aborted = false ∧ p.threads = l₁ ++ .main a O k :: l₂ ∧ wprog d φ (.main a O k) = some .exit ∧
      p' = { p with threads := l₁ ++ l₂ } := by
  obtain ⟨t, ht, htm⟩ := hm
  have keep : ∀ {l₁ l₂ : List WSt} {s : WSt}, p.threads = l₁ ++ s :: l₂ → ¬IsMain s → t ∈ l₁ ++ l₂ := by
    intro l₁ l₂ s hs hs'; rw [hs] at ht; simp at ht ⊢; rcases ht with h | h | h
    · exact .inl h
    · subst h; exact absurd htm hs'
    · exact .inr h
  cases h with
  | @next l₁ l₂ s s' ha hs hp =>
    cases s with
    | main a O k => exact absurd ⟨s', by simp, main_succ hp⟩ hn
    | thr o => have := keep hs (fun h => Bool.noConfusion h); exact absurd ⟨t, mid this, htm⟩ hn
  | @put l₁ l₂ s s' m ha hs hp =>
    cases s with
    | main a O k => exact absurd ⟨s', by simp, main_succ hp⟩ hn
    | thr o => have := keep hs (fun h => Bool.noConfusion h); exact absurd ⟨t, mid this, htm⟩ hn
  | @get l₁ l₂ s s' q r m rest ha hs hp hq hk =>
    cases s with
    | main a O k => exact absurd ⟨s', by simp, main_succ hp m s' hk⟩ hn
    | thr o => have := keep hs (fun h => Bool.noConfusion h); exact absurd ⟨t, mid this, htm⟩ hn
  | @spawn l₁ l₂ s s' t' ha hs hp =>
    cases s with
    | main a O k => exact absurd ⟨s', by simp, main_succ hp⟩ hn
    | thr o => have := keep hs (fun h => Bool.noConfusion h); exact absurd ⟨t, List.mem_append_left _ (mid this), htm⟩ hn
  | @exit l₁ l₂ s ha hs hp =>
    cases s with
    | main a O k => exact ⟨l₁, l₂, a, O, k, ha, hs, hp, rfl⟩
    | thr o => have := keep hs (fun h => Bool.noConfusion h); exact absurd ⟨t, by rw [hs] at ht; simpa using this, htm⟩ hn
  | abort ha hs hp => exact absurd ⟨t, ht, htm⟩ hn

end

/-! ## What holds of every state -/

section
variable {d : Nat} {φ : Nat → Nat} {nw nj pm : Int}

/-- `main` left `collect` holding `args` and `O`, at a state of `OptWhole`. -/
def Left (d : Nat) (φ : Nat → Nat) (nw nj pm : Int) (args : List V) (O : List Logged) : Prop :=
  ∃ p₀ k, WReach d φ nw nj pm p₀ ∧ .main args O k ∈ p₀.threads ∧ wprog d φ (.main args O k) = some .exit

def Post.Held (d : Nat) (φ : Nat → Nat) (nw nj pm : Int) : Post → Prop
  | .collecting => True
  | .joining a O | .writing a O | .done a O _ | .exited a O _ => Left d φ nw nj pm a O

def FInv (d : Nat) (φ : Nat → Nat) (nw nj pm : Int) (s : FSys) : Prop :=
  (s.post = .collecting → HasMain s.p) ∧ (s.post ≠ .collecting → ¬HasMain s.p) ∧ s.post.Held d φ nw nj pm

variable (hφ : ∀ k, k < φ k) (h0 : ∃ sh, Core.shell_new nw nj = some sh) (hpm : pm ≤ 9223372036854775807)
include hφ h0 hpm

/-- At most one `main`. -/
theorem one_main {p : WSys} (h : WReach d φ nw nj pm p) : (p.threads.countP isMain) ≤ 1 := by
  obtain ⟨J, rfl⟩ := nat_jobs h0
  obtain ⟨q, -, hW⟩ := w_reach hφ h0 hpm h
  cases hW with
  | starting _ => simp [List.countP_cons, isMain]
  | @running O ms ts qs qs' hM _ _ =>
    have : (ts.map WSt.thr).countP isMain = 0 := by simp [List.countP_map, Function.comp_def, isMain]
    cases hM <;> simp [List.countP_append, List.countP_cons, this, isMain]

theorem main_alone {p : WSys} (h : WReach d φ nw nj pm p) {l₁ l₂ : List WSt} {s : WSt}
    (hs : p.threads = l₁ ++ s :: l₂) (hm : IsMain s) : ∀ t ∈ l₁ ++ l₂, ¬IsMain t := by
  intro t ht htm
  have h1 := one_main hφ h0 hpm h
  rw [hs, List.countP_append, List.countP_cons_of_pos hm] at h1
  have : 0 < (l₁ ++ l₂).countP isMain := List.countP_pos_iff.2 ⟨t, ht, htm⟩
  rw [List.countP_append] at this; omega

theorem finv {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) : FInv d φ nw nj pm s := by
  induction h with
  | init => exact ⟨fun _ => ⟨_, List.mem_singleton_self _, rfl⟩, fun h => absurd rfl h, trivial⟩
  | @step s s' hr hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    cases hs with
    | sys hw hm _ =>
      exact ⟨fun hc => hm (i1 hc), fun hc => no_main hw (i2 hc), i3⟩
    | @leave p l₁ l₂ a O k ha ht hx =>
      have hp := freach_w hr
      refine ⟨fun h => Post.noConfusion h, fun _ => ?_, ⟨p, k, hp, by simp [ht], hx⟩⟩
      rintro ⟨t, htt, htm⟩
      exact main_alone hφ h0 hpm hp ht rfl t htt htm
    | join => exact ⟨fun h => Post.noConfusion h, fun _ => i2 (fun h => Post.noConfusion h), i3⟩
    | write => exact ⟨fun h => Post.noConfusion h, fun _ => i2 (fun h => Post.noConfusion h), i3⟩
    | halt => exact ⟨fun h => Post.noConfusion h, fun _ => i2 (fun h => Post.noConfusion h), i3⟩

/-- **Safety.** No thread aborts, before or after the join and the write. -/
theorem final_safe {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) : s.p.aborted = false :=
  main_safe hφ h0 hpm (freach_w h)

theorem acc_reach {p : WSys} (h : WReach d φ nw nj pm p) : Acc (fun p' p => WStep d φ p p') p := by
  induction h with
  | init => exact main_terminates hφ h0 hpm
  | step _ hs ih => exact ih.inv hs

/-- **Termination.** -/
theorem final_terminates : Acc (fun s' s => FStep d φ s s') (fsys0 nw nj pm) := by
  suffices key : ∀ n s, s.post.rank = n → FReach d φ (fsys0 nw nj pm) s → Acc (fun s' s => FStep d φ s s') s from
    key _ _ rfl .init
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro s hn hs
    obtain ⟨p, post⟩ := s
    have hA : Acc (fun p' p => WStep d φ p p') p := acc_reach hφ h0 hpm (freach_w hs)
    induction hA generalizing post with
    | intro p _ ihp =>
      refine ⟨_, fun s' hst => ?_⟩
      have hs' := FReach.step hs hst
      cases hst with
      | sys hw _ _ => exact ihp _ hw _ hn hs'
      | leave => exact ihn _ (by simp [Post.rank] at hn ⊢; omega) _ rfl hs'
      | join => exact ihn _ (by simp [Post.rank] at hn ⊢; omega) _ rfl hs'
      | write => exact ihn _ (by simp [Post.rank] at hn ⊢; omega) _ rfl hs'
      | halt => exact ihn _ (by simp [Post.rank] at hn ⊢; omega) _ rfl hs'

/-- **No deadlock.** Until `main` returns, some step is enabled: in particular the join is
not waited on forever. -/
theorem final_progress {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) (hne : s.post.over = false) :
    ∃ s', FStep d φ s s' := by
  obtain ⟨i1, i2, -⟩ := finv hφ h0 hpm h
  have hp := freach_w h
  have ha := final_safe hφ h0 hpm h
  obtain ⟨p, post⟩ := s
  -- a step of the other threads, which does not take `main` away
  have other : p.threads ≠ [] → ¬HasMain p → ∃ s', FStep d φ ⟨p, post⟩ s' := fun ht hm => by
    obtain ⟨p', hw⟩ := main_progress hφ h0 hpm hp ht
    exact ⟨_, .sys hw (fun h => absurd h hm) hne⟩
  cases post with
  | collecting =>
    have hm := i1 rfl
    have ht : p.threads ≠ [] := by obtain ⟨t, htt, -⟩ := hm; intro h; simp [h] at htt
    obtain ⟨p', hw⟩ := main_progress hφ h0 hpm hp ht
    by_cases hm' : HasMain p'
    · exact ⟨_, .sys hw (fun _ => hm') rfl⟩
    · obtain ⟨l₁, l₂, a, O, k, ha', hts, hx, -⟩ := drop_main hw hm hm'
      exact ⟨_, .leave ha' hts hx⟩
  | joining a O =>
    by_cases hs : ∀ t ∈ p.threads, ¬IsSup t
    · exact ⟨_, .join ha hs⟩
    · have ht : p.threads ≠ [] := fun h => hs (by simp [h])
      exact other ht (i2 (fun h => Post.noConfusion h))
  | writing a O => exact ⟨_, .write true ha⟩
  | done a O w => exact ⟨_, .halt ha⟩
  | exited => simp [Post.over] at hne

/-- Where `main` left `collect`: on its arguments, after END, with the queue empty behind it. -/
theorem left_ended {J : Nat} (hJ0 : nj = J) {a : List V} {O : List Logged} (hl : Left d φ nw nj pm a O) :
    a = margs nw J pm ∧ Ended O := by
  subst hJ0
  have hJ : J ≤ 2147483648 := by have := (accepts_iff.mp h0).2; omega
  obtain ⟨p₀, k, hp, hm, hx⟩ := hl
  obtain ⟨q, hq, hW⟩ := w_reach hφ h0 hpm hp
  cases hW with
  | @starting k' qs hk =>
    simp only [List.mem_singleton, WSt.main.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
    by_cases hlt : k < J
    · rw [wmain_put hJ hlt] at hx; cases hx
    · obtain rfl : k = J := by omega
      rw [wmain_spawn hJ] at hx; cases hx
  | @running P ms ts qs qs' hM h1 h2 =>
    have hmem : ∀ {x}, .main a O k ∈ [x] ++ ts.map WSt.thr → WSt.main a O k = x := fun h => by simpa using h
    cases hM with
    | gone _ => simp at hm
    | wait hO => cases hmem hm; rw [wmain_get hJ hφ hO] at hx; cases hx
    | full hO => cases hmem hm; exact ⟨rfl, hO⟩

/-- The steps of a finished run, as the trace file lists them: each accepted. -/
def logInts (log : List Core.Rec) : List Int := log.flatMap fun r => [r.kind, r.w, r.job, 1]

/-- **The file.** Once `main` has passed END, holding the messages `O' ++ [e]`, there is a state `c`
the live shell reaches in which all jobs are done and all workers idle, and whose log the model
replays from `init` to `c`. Whatever the operating system answers to the join (`aj`) and to the
write (`w`), and for every budget and loop bound that suffices, `main`'s code (with its arguments
parsing to `nw`, `nj`, `pm`) makes exactly these requests: `start`'s, one `get` per message, the join,
the write of the checker's file of that run, then its report. It returns normally iff `w`.

The file is `traceFile nw nj (logInts c.log) states`: the header, every event of the log
accepted, and α of the model's state at the start and after each event. This is what
`Wire.replay` writes for that log, and what the trace checker reads. -/
theorem final_file {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) {a : List V} {O : List Logged}
    (hO : s.post = .joining a O ∨ s.post = .writing a O ∨ (∃ w, s.post = .done a O w) ∨ ∃ w, s.post = .exited a O w) :
    ∃ (J : Nat) (c : Cfg) (O' : List Logged) (e : Logged), nj = J ∧ a = margs nw J pm ∧ O = O' ++ [e] ∧
      Live.Reach nw nj c ∧ allDone (abs c.sh.s) ∧ (∀ w, w < c.sh.s.slot.length → (abs c.sh.s).slot w = .idle) ∧
      Replays (init nw.toNat J) c.log (abs c.sh.s) ∧
      ∀ (n y F : Nat) (a0 a1 a2 a3 path : List Int) (aj : V) (w : Bool), Arg F a1 → Arg F a2 → Arg F a3 →
        pint a1 = some nw → pint a2 = some nj → pint a3 = some pm → O'.length < F →
        ∃ σ', ev (calls CoreOpt.prog (n + 1)) CoreOpt.main_whole.2
            (σw [a0, a1, a2, a3, path] [aj, .bool w] O (J + 1 + (O'.length + 1) + (3 + y)) F) =
            (if w then .ok (.v .unit, σ') else .ok (.halt, σ')) ∧
          σ' LOG = .arr (reqs nw J pm ++ List.replicate (O'.length + 1) (rqGet 1) ++
            report path (bytesOf (traceFile nw J (logInts c.log)
              ((Supervisor.Wire.alpha (init nw.toNat J) :: snaps (init nw.toNat J) c.log).flatten))) c.log.length w) := by
  obtain ⟨J, rfl⟩ := nat_jobs h0
  have hb := accepts_iff.mp h0
  have hs := (finv hφ h0 hpm h).2.2
  have hl : Left d φ nw J pm a O := by
    rcases hO with h' | h' | ⟨w, h'⟩ | ⟨w, h'⟩ <;> rw [h'] at hs <;> exact hs
  obtain ⟨rfl, O', e, rfl, hO', he⟩ := left_ended hφ h0 hpm rfl hl
  -- the system's view, as in `main_trace`
  obtain ⟨p₀, k, hp, hm, hx⟩ := hl
  obtain ⟨q, hq, hW⟩ := w_reach hφ h0 hpm hp
  have hq1 : ∃ qs, q.queues 1 = (O' ++ [e]).map .Logged ++ qs := by
    cases hW with
    | starting _ => simp at hm
    | @running P ms ts qs qs' hM h1 _ =>
      have hmem : ∀ {x}, .main (margs nw J pm) (O' ++ [e]) k ∈ [x] ++ ts.map WSt.thr →
          WSt.main (margs nw J pm) (O' ++ [e]) k = x := fun h => by simpa using h
      cases hM with
      | gone _ => simp at hm
      | wait _ => cases hmem hm; exact ⟨_, h1⟩
      | full _ => cases hmem hm; exact ⟨_, h1⟩
  obtain ⟨qs, h1⟩ := hq1
  obtain ⟨-, c, hc, h3, hv, h4, h5⟩ := ended hφ h0 hpm hq he h1
  have hr := shell_refines hc
  obtain ⟨i, L, rfl, hi, hL⟩ := List.map_eq_cons_iff.mp h3
  have hno : ∀ m ∈ L, m.ev.kind ≠ INIT := fun m hm hk =>
    replays_no_init hr m.ev (by rw [← hL]; exact List.mem_map_of_mem hm) hk
  have hok : ∀ m ∈ L, m.ok = true := fun m hm => hO'.1 m (by simp [hm])
  have hsteps : stepInts (i :: L) = logInts c.log := by
    rw [stepInts, List.filter_cons_of_neg (by simp [hi, INITr]), List.filter_eq_self.mpr (by simpa using hno), ← hL,
      logInts, List.flatMap_map]
    simp only [List.flatMap_def]; congr 1
    exact List.map_congr_left fun m hm => by simp [hok m hm]
  have hstates : stateInts (i :: L) = (Supervisor.Wire.alpha (init nw.toNat J) :: snaps (init nw.toNat J) c.log).flatten := by
    rw [snaps, next_init] at hv
    rw [stateInts, List.flatMap_def, ← hv]
  have hlen : (stepsV (i :: L)).length = c.log.length := by
    rw [stepsV, List.length_map, List.filter_cons_of_neg (by simp [hi, INITr]), List.filter_eq_self.mpr (by simpa using hno),
      ← hL, List.length_map]
  refine ⟨J, c, i :: L, e, rfl, rfl, rfl, hc, h4, h5, hr, ?_⟩
  intro n y F a0 a1 a2 a3 path aj w g1 g2 g3 p1 p2 p3 hF
  obtain ⟨σ', hev, hlog⟩ := main_file n (a0 := a0) (path := path) (aj := aj) (w := w) y g1 g2 g3 p1 p2 p3
    (by omega) (by simp [fits]; omega) hO'.1 hO'.2 he hF
  exact ⟨σ', hev, by rw [hlog, hsteps, hstates, hlen]⟩

/-- **Every run ends.** From every reachable state, some run reaches `main`'s return; by
`final_terminates` and `final_progress`, every maximal run does. -/
theorem final_ends {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) :
    ∃ s', FReach d φ (fsys0 nw nj pm) s' ∧ ∃ a O w, s'.post = .exited a O w := by
  have hA : Acc (fun s' s => FStep d φ s s') s := by
    induction h with
    | init => exact final_terminates hφ h0 hpm
    | step _ hs ih => exact ih.inv hs
  induction hA with
  | intro s _ ih =>
    cases hd : s.post.over
    · obtain ⟨s', hs'⟩ := final_progress hφ h0 hpm h hd
      exact ih s' hs' (.step h hs')
    · obtain ⟨p, post⟩ := s
      cases post <;> simp [Post.over] at hd
      exact ⟨_, h, _, _, _, rfl⟩

end

/-! ## The statements without `Core`

The theorems above take `Core.shell_new nw nj` accepting as premise and speak of a state of the
live shell, whose code is `goose2lean.py`'s translation. Below, the same results with the
premise as bounds (`accepts_iff`) and the end as a state of the model. Only the model, the
runtime and `GooseSem` occur in them, and `Core.Rec`, a record of three integers. An error in
`goose2lean.py` could make the proofs fail, but not make these say something else. -/

theorem apply_dims {e : Ev} {s t : State} (h : apply e s = some t) : t.W = s.W ∧ t.J = s.J := by
  cases e with
  | crash w =>
    simp only [apply] at h; split at h
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · cases h
  | _ => simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem step_dims {s u : State} {k w j : Int} (h : Supervisor.Wire.step s k w j = (u, true)) : u.W = s.W ∧ u.J = s.J := by
  simp only [Supervisor.Wire.step] at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  · split at h
    · rename_i t ht; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      cases hx : Supervisor.Wire.toEv k w j with
      | none => simp [hx] at ht
      | some e => simp [hx] at ht; exact apply_dims ht
    · simp at h

theorem replays_dims {s t : State} {l : List Core.Rec} (h : Replays s l t) : t.W = s.W ∧ t.J = s.J := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ hs ih => obtain ⟨a, b⟩ := step_dims hs; exact ⟨a.trans ih.1, b.trans ih.2⟩

/-- The sizes `main` accepts. -/
def Sizes (nw nj : Int) : Prop := (1 ≤ nw ∧ nw ≤ 16) ∧ 1 ≤ nj ∧ nj ≤ 64

section
variable {d : Nat} {φ : Nat → Nat} {nw nj pm : Int}
variable (hφ : ∀ k, k < φ k) (hb : Sizes nw nj) (hpm : pm ≤ 9223372036854775807)
include hφ hb hpm

theorem safe {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) : s.p.aborted = false :=
  final_safe hφ (accepts_iff.mpr hb) hpm h

theorem terminates : Acc (fun s' s => FStep d φ s s') (fsys0 nw nj pm) :=
  final_terminates hφ (accepts_iff.mpr hb) hpm

theorem no_deadlock {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) (hne : s.post.over = false) :
    ∃ s', FStep d φ s s' :=
  final_progress hφ (accepts_iff.mpr hb) hpm h hne

theorem ends {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) :
    ∃ s', FReach d φ (fsys0 nw nj pm) s' ∧ ∃ a O w, s'.post = .exited a O w :=
  final_ends hφ (accepts_iff.mpr hb) hpm h

/-- **The file**, as `final_file`, with the end a state `t` of the model: the log replays from
`init` to `t`, every job done and every worker idle in `t`. -/
theorem writes {s : FSys} (h : FReach d φ (fsys0 nw nj pm) s) {a : List V} {O : List Logged}
    (hO : s.post = .joining a O ∨ s.post = .writing a O ∨ (∃ w, s.post = .done a O w) ∨ ∃ w, s.post = .exited a O w) :
    ∃ (J : Nat) (log : List Core.Rec) (t : State) (O' : List Logged) (e : Logged), nj = J ∧ a = margs nw J pm ∧
      O = O' ++ [e] ∧ Replays (init nw.toNat J) log t ∧ allDone t ∧ (∀ w, w < nw.toNat → t.slot w = .idle) ∧
      ∀ (n y F : Nat) (a0 a1 a2 a3 path : List Int) (aj : V) (w : Bool), Arg F a1 → Arg F a2 → Arg F a3 →
        pint a1 = some nw → pint a2 = some nj → pint a3 = some pm → O'.length < F →
        ∃ σ', ev (calls CoreOpt.prog (n + 1)) CoreOpt.main_whole.2
            (σw [a0, a1, a2, a3, path] [aj, .bool w] O (J + 1 + (O'.length + 1) + (3 + y)) F) =
            (if w then .ok (.v .unit, σ') else .ok (.halt, σ')) ∧
          σ' LOG = .arr (reqs nw J pm ++ List.replicate (O'.length + 1) (rqGet 1) ++
            report path (bytesOf (traceFile nw J (logInts log)
              ((Supervisor.Wire.alpha (init nw.toNat J) :: snaps (init nw.toNat J) log).flatten))) log.length w) := by
  obtain ⟨J, c, O', e, hJ, ha, hO', -, h4, h5, hr, hcode⟩ := final_file hφ (accepts_iff.mpr hb) hpm h hO
  refine ⟨J, c.log, abs c.sh.s, O', e, hJ, ha, hO', hr, h4, fun w hw => h5 w ?_, hcode⟩
  have := (replays_dims hr).1
  simp only [abs] at this; simp [init] at this; omega

end
end OptFinal
