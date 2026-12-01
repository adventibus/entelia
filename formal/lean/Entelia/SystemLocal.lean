module

/-
  The system refines the agent model, agent by agent: every agent of the system evolves by a run of its own program.

  `sstep_grows`: a system step keeps every existing agent (agents are never removed, programs never change) and moves
  its queue and context along a run of the agent model (`Reach`). Hence every theorem of Properties.lean holds for every
  agent of every system run — `local_reach` — and the system adds only engine rules around unchanged agents.
-/
public import Entelia.System

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia

variable {P St Dat Fr V : Type}

/-- Reachability composes. -/
theorem Reach.trans {R St Dat Hnd PD Fr Pay : Type} [Discharge Hnd R] [Observe Pay PD]
    {a : Agent R St Dat Hnd PD Fr Pay}
    {s₁ s₂ s₃ : AState R St Dat Hnd PD Fr Pay} (h₁ : Reach a s₁ s₂) (h₂ : Reach a s₂ s₃) : Reach a s₁ s₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hs ih => exact Reach.tail ih hs

theorem Reach.single {R St Dat Hnd PD Fr Pay : Type} [Discharge Hnd R] [Observe Pay PD]
    {a : Agent R St Dat Hnd PD Fr Pay}
    {s₁ s₂ : AState R St Dat Hnd PD Fr Pay} (h : Step a s₁ s₂) : Reach a s₁ s₂ :=
  Reach.tail (Reach.refl _) h

section
variable (progs : P → Agent ExecId St Dat (Eff P V) (Msg V) Fr (Msg V)) (init : P → St × Dat)

/-- One agent's record evolves by a run of its own, unchanged program. -/
def LocalEv (r r' : ARec P St Dat Fr V) : Prop :=
  r'.prog = r.prog ∧ Reach (progs r.prog) (r.q, r.x) (r'.q, r'.x)

theorem LocalEv.refl (r : ARec P St Dat Fr V) : LocalEv progs r r := ⟨rfl, Reach.refl _⟩

theorem LocalEv.trans {r₁ r₂ r₃ : ARec P St Dat Fr V} (h₁ : LocalEv progs r₁ r₂) (h₂ : LocalEv progs r₂ r₃) :
    LocalEv progs r₁ r₃ := by
  obtain ⟨p1, h1⟩ := h₁; obtain ⟨p2, h2⟩ := h₂
  refine ⟨p2.trans p1, ?_⟩
  rw [p1] at h2; exact Reach.trans h1 h2

/-- Every agent of `s` is still in `s'`, moved by a run of its program. -/
def Grows (s s' : Sys P St Dat Fr V) : Prop :=
  ∀ b r, s.ag b = some r → ∃ r', s'.ag b = some r' ∧ LocalEv progs r r'

theorem Grows.refl (s : Sys P St Dat Fr V) : Grows progs s s := fun _ r h => ⟨r, h, LocalEv.refl progs r⟩

theorem Grows.trans {s₁ s₂ s₃ : Sys P St Dat Fr V} (h₁ : Grows progs s₁ s₂) (h₂ : Grows progs s₂ s₃) :
    Grows progs s₁ s₃ := by
  intro b r hb
  obtain ⟨r', hb', e1⟩ := h₁ b r hb
  obtain ⟨r'', hb'', e2⟩ := h₂ b r' hb'
  exact ⟨r'', hb'', e1.trans progs e2⟩

theorem grows_of_ag {s s' : Sys P St Dat Fr V} (h : s'.ag = s.ag) : Grows progs s s' := by
  intro b r hb; exact ⟨r, by rw [h]; exact hb, LocalEv.refl progs r⟩

theorem Grows.ag' {s s₁ s₂ : Sys P St Dat Fr V} (h : Grows progs s s₁) (he : s₂.ag = s₁.ag) : Grows progs s s₂ :=
  h.trans progs (grows_of_ag progs he)

/-- Replacing an agent's record by one with the same program, queue and context (engine bookkeeping). -/
theorem grows_setAg_same {s : Sys P St Dat Fr V} {a : ExecId} {r r' : ARec P St Dat Fr V}
    (hr : s.ag a = some r) (hp : r'.prog = r.prog) (hq : r'.q = r.q) (hx : r'.x = r.x) :
    Grows progs s (s.setAg a r') := by
  intro b r₀ hb
  by_cases hba : b = a
  · subst hba; rw [hr] at hb; cases hb
    refine ⟨r', by simp [Sys.setAg], hp, ?_⟩
    rw [hq, hx]; exact Reach.refl _
  · exact ⟨r₀, by simp [Sys.setAg, hba, hb], LocalEv.refl progs r₀⟩

/-- Replacing an agent's record by one reached by a step of the agent model. -/
theorem grows_setAg_step {s : Sys P St Dat Fr V} {a : ExecId} {r r' : ARec P St Dat Fr V}
    (hr : s.ag a = some r) (hp : r'.prog = r.prog) (hs : Step (progs r.prog) (r.q, r.x) (r'.q, r'.x)) :
    Grows progs s (s.setAg a r') := by
  intro b r₀ hb
  by_cases hba : b = a
  · subst hba; rw [hr] at hb; cases hb
    exact ⟨r', by simp [Sys.setAg], hp, Reach.single hs⟩
  · exact ⟨r₀, by simp [Sys.setAg, hba, hb], LocalEv.refl progs r₀⟩

/-- An arrival is an enqueue (§3). -/
theorem grows_enq (s : Sys P St Dat Fr V) (c : ExecId) (e : Event ExecId (Msg V)) : Grows progs s (s.enq c e) := by
  unfold Sys.enq
  cases hc : s.ag c with
  | none => exact Grows.refl progs s
  | some r => exact grows_setAg_step progs hc rfl (Step.enqueue r.q r.x e)

theorem Grows.enq' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (c : ExecId) (e : Event ExecId (Msg V)) :
    Grows progs s (s₁.enq c e) := h.trans progs (grows_enq progs s₁ c e)

/-- Delivery is an enqueue at an agent, or a change to a native execution (and, for a reply execution, the
    completion it causes at its requester). -/
theorem grows_deliver (s : Sys P St Dat Fr V) (b : ExecId) (e : Event ExecId (Msg V)) :
    Grows progs s (deliver s b e) := by
  unfold deliver
  cases hb : s.ag b with
  | some r =>
    simp only
    split
    · exact Grows.refl progs s
    · exact grows_setAg_step progs hb rfl (Step.enqueue r.q r.x e)
  | none =>
    simp only
    cases hn : s.nat b with
    | none => exact Grows.refl progs s
    | some n =>
      simp only
      split
      · cases n.kind with
        | general => exact grows_of_ag progs rfl
        | reply =>
          simp only
          split
          · apply Grows.enq'; apply grows_of_ag; rfl
          · exact Grows.refl progs s
      · exact Grows.refl progs s

theorem Grows.deliver' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (b : ExecId) (e : Event ExecId (Msg V)) :
    Grows progs s (deliver s₁ b e) := h.trans progs (grows_deliver progs s₁ b e)

theorem Grows.send1' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (b : ExecId) (k : Kind) (ab : Option UUID)
    (rt : Option ExecId) (m : Msg V) : Grows progs s (send1 s₁ b k ab rt m) := by
  unfold send1; apply Grows.deliver'; apply h.ag'; rfl

theorem Grows.setAwaiting' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (b : ExecId) (w : Bool) :
    Grows progs s (setAwaiting s₁ b w) := by
  unfold setAwaiting; split
  · exact h.ag' progs rfl
  · exact h

theorem Grows.cancel' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (src c : ExecId) :
    Grows progs s (cancel s₁ src c) := by
  unfold cancel; apply Grows.setAwaiting'; exact h.send1' progs _ _ _ _ _

theorem Grows.complete' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (a : ExecId) (u : UUID) (o : Outcome) :
    Grows progs s (complete s₁ a u o) := by
  unfold complete; apply Grows.enq'; apply h.ag'; rfl

theorem Grows.sendAndComplete' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (a : ExecId) (u : UUID)
    (b : ExecId) (k : Kind) (rt : Option ExecId) (ans : Bool) (m : Msg V) : Grows progs s (sendAndComplete s₁ a u b k rt ans m) := by
  unfold sendAndComplete
  split
  · exact (h.send1' progs _ _ _ _ _).complete' progs _ _ _
  · simp only
    cases rt with
    | none => exact h.complete' progs _ _ _
    | some c => exact (h.cancel' progs _ _).complete' progs _ _ _

/-- Creating an agent at a fresh identity. -/
theorem grows_new {s : Sys P St Dat Fr V} {b : ExecId} {r : ARec P St Dat Fr V} (hb : s.ag b = none) :
    Grows progs s { s with ag := upd s.ag b (some r) } := by
  intro c r₀ hc
  have hcb : c ≠ b := by intro h; subst h; rw [hb] at hc; cases hc
  exact ⟨r₀, by simp [hcb, hc], LocalEv.refl progs r₀⟩

/-- KILL is a `kill` step of each agent it ends. -/
theorem grows_kill (s : Sys P St Dat Fr V) (b : ExecId) : Grows progs s (killS s b) := by
  intro c r hc
  simp only [killS, hc]
  split
  · next h => exact ⟨_, rfl, rfl, Reach.single (Step.kill r.q r.x h.2.2)⟩
  · exact ⟨r, rfl, LocalEv.refl progs r⟩

theorem grows_execEff (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (u : UUID) (v : Eff P V)
    (hr : s.ag a = some r) (hfresh : s.ag (a.child u) = none) : Grows progs s (execEff init s a r u v) := by
  have g1 : Grows progs s (s.setAg a { r with started := u :: r.started }) :=
    grows_setAg_same progs hr rfl rfl rfl
  have hb1 : (s.setAg a { r with started := u :: r.started }).ag (a.child u) = none := by
    by_cases h : a.child u = a
    · exfalso; have := congrArg (fun e => e.path.length) h; simp [ExecId.child] at this
    · simp [Sys.setAg, h, hfresh]
  unfold execEff
  cases v with
  | create p => exact g1.trans progs (grows_new progs hb1)
  | native op => exact g1.ag' progs rfl
  | reply => exact g1.ag' progs rfl
  | send b w => exact g1.sendAndComplete' progs _ _ _ _ _ _ _
  | ask b w q =>
    simp only
    split
    · exact (g1.sendAndComplete' progs _ _ _ _ _ _ _).setAwaiting' progs _ _
    · exact g1.sendAndComplete' progs _ _ _ _ _ _ _
  | answer q w => exact (g1.sendAndComplete' progs _ _ _ _ _ _ _).setAwaiting' progs _ _
  | forward q w =>
    simp only
    split
    · exact g1.sendAndComplete' progs _ _ _ _ _ _ _
    · apply Grows.complete'; apply g1.ag'; rfl
  | control b c =>
    simp only
    split
    · exact g1.sendAndComplete' progs _ _ _ _ _ _ _
    · exact g1.complete' progs _ _ _

/-- Every system step keeps every agent and moves it by a run of its own program. -/
theorem sstep_grows {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') : Grows progs s s' := by
  cases h with
  | trans a r hr hc hv => exact grows_setAg_step progs hr rfl (Step.trans r.q r.x hc hv)
  | handle a r qs rest hr hq hv =>
    refine grows_setAg_step progs hr rfl ?_
    simp only [hq]; exact Step.handle qs rest r.x hv
  | finish a r o hr hl hn hh hnq => exact grows_setAg_step progs hr rfl (Step.finish r.q r.x o hl hn hh hnq)
  | exec a r u v hr _ _ _ hf _ _ => exact grows_execEff progs init s a r u v hr hf
  | report a u r o hr _ _ =>
    apply Grows.complete'; exact grows_setAg_same progs hr rfl rfl rfl
  | reportRoot b r o hr _ _ _ => exact grows_setAg_same progs hr rfl rfl rfl
  | kill b _ => exact grows_kill progs s b
  | refuseQueued a r e c hr hl he hc _ =>
    apply Grows.cancel'; refine grows_setAg_step progs hr rfl ?_
    exact Step.refuse r.q r.x e hl he (by rw [hc]; rfl)
  | refuseHeld a r c hr _ _ _ => apply Grows.cancel'; exact grows_setAg_same progs hr rfl rfl rfl
  | nAccept b n e _ _ _ => exact grows_of_ag progs rfl
  | nReject b n e _ _ _ =>
    split
    · apply Grows.cancel'; exact grows_of_ag progs rfl
    · exact grows_of_ag progs rfl
  | nEmit a u n w _ _ _ => apply Grows.send1'; exact Grows.refl progs s
  | nAsk a u n w _ _ _ _ _ =>
    refine Grows.ag' progs (s₁ := send1 s a .message (some u) (some (a.child u)) _) ?_ rfl
    apply Grows.send1'; exact Grows.refl progs s
  | nAnswer b n c w _ _ _ => apply Grows.setAwaiting'; apply Grows.send1'; exact grows_of_ag progs rfl
  | settle a u n o _ _ _ => apply Grows.complete'; exact grows_of_ag progs rfl
  | nRefuse b n c _ _ _ _ => apply Grows.cancel'; exact grows_of_ag progs rfl
  | rootCreate n p hfree _ =>
    intro c r₀ hc
    have hcb : c ≠ ⟨n, [s.uc n]⟩ := by intro h; subst h; rw [hfree] at hc; cases hc
    exact ⟨r₀, by simp [hcb, hc], LocalEv.refl progs r₀⟩
  | userSend n b w _ _ => apply Grows.send1'; exact Grows.refl progs s
  | userControl n b c _ _ => apply Grows.send1'; exact Grows.refl progs s
  | userAnswer n c w _ => apply Grows.setAwaiting'; apply Grows.send1'; exact grows_of_ag progs rfl

/-- Every agent of the system evolves by a run of its own program (the system refines the agent model). -/
theorem local_reach {s s' : Sys P St Dat Fr V} (hr : SReach progs init s s') : Grows progs s s' := by
  induction hr with
  | refl => exact Grows.refl progs _
  | tail _ hs ih => exact ih.trans progs (sstep_grows progs init hs)

end

end Entelia
