module

/-
  system → agent: every agent of the system evolves by a agent run of its own program.

  `sstep_grows`: a system step keeps every existing agent (agents are never removed, programs never change) and
  moves its queue and context along a agent run (`Reach`). Hence every agent model theorem (Properties.lean) holds for every
  agent of every system run — `local_reach` — and the system adds only engine rules around unchanged agents.
-/
public import Entelia.System

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia

variable {P St Dat Fr V : Type}

/-- Reachability composes. -/
theorem Reach.trans {St Dat Hnd PD Fr Pay : Type} [Discharge Hnd] {a : Agent St Dat Hnd PD Fr Pay}
    {s₁ s₂ s₃ : AState St Dat Hnd PD Fr Pay} (h₁ : Reach a s₁ s₂) (h₂ : Reach a s₂ s₃) : Reach a s₁ s₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hs ih => exact Reach.tail ih hs

theorem Reach.single {St Dat Hnd PD Fr Pay : Type} [Discharge Hnd] {a : Agent St Dat Hnd PD Fr Pay}
    {s₁ s₂ : AState St Dat Hnd PD Fr Pay} (h : Step a s₁ s₂) : Reach a s₁ s₂ :=
  Reach.tail (Reach.refl _) h

section
variable (progs : P → Agent St Dat (Eff P V) Outcome Fr (Msg V)) (init : P → St × Dat)

/-- One agent's record evolves by a agent run of its own, unchanged program. -/
def LocalEv (r r' : ARec P St Dat Fr V) : Prop :=
  r'.prog = r.prog ∧ Reach (progs r.prog) (r.q, r.x) (r'.q, r'.x)

theorem LocalEv.refl (r : ARec P St Dat Fr V) : LocalEv progs r r := ⟨rfl, Reach.refl _⟩

theorem LocalEv.trans {r₁ r₂ r₃ : ARec P St Dat Fr V} (h₁ : LocalEv progs r₁ r₂) (h₂ : LocalEv progs r₂ r₃) :
    LocalEv progs r₁ r₃ := by
  obtain ⟨p1, h1⟩ := h₁; obtain ⟨p2, h2⟩ := h₂
  refine ⟨p2.trans p1, ?_⟩
  rw [p1] at h2; exact Reach.trans h1 h2

/-- Every agent of `s` is still in `s'`, moved by a agent run of its program. -/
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

/-- Replacing an agent's record by one reached by a agent step. -/
theorem grows_setAg_step {s : Sys P St Dat Fr V} {a : ExecId} {r r' : ARec P St Dat Fr V}
    (hr : s.ag a = some r) (hp : r'.prog = r.prog) (hs : Step (progs r.prog) (r.q, r.x) (r'.q, r'.x)) :
    Grows progs s (s.setAg a r') := by
  intro b r₀ hb
  by_cases hba : b = a
  · subst hba; rw [hr] at hb; cases hb
    exact ⟨r', by simp [Sys.setAg], hp, Reach.single hs⟩
  · exact ⟨r₀, by simp [Sys.setAg, hba, hb], LocalEv.refl progs r₀⟩

/-- Delivery is an enqueue (§3). -/
theorem grows_enq (s : Sys P St Dat Fr V) (c : ExecId) (e : Event (Msg V)) : Grows progs s (s.enq c e) := by
  unfold Sys.enq
  cases hc : s.ag c with
  | none => exact Grows.refl progs s
  | some r => exact grows_setAg_step progs hc rfl (Step.enqueue r.q r.x e)

theorem grows_deliver (s : Sys P St Dat Fr V) (d : Principal) (e : Event (Msg V)) :
    Grows progs s (s.deliver d e) := by
  cases d with
  | user n => exact Grows.refl progs s
  | exec b => exact grows_enq progs s b e

theorem Grows.enq' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (c : ExecId) (e : Event (Msg V)) :
    Grows progs s (s₁.enq c e) := h.trans progs (grows_enq progs s₁ c e)

theorem Grows.deliver' {s s₁ : Sys P St Dat Fr V} (h : Grows progs s s₁) (d : Principal) (e : Event (Msg V)) :
    Grows progs s (s₁.deliver d e) := h.trans progs (grows_deliver progs s₁ d e)

/-- Creating an agent at a fresh identity. -/
theorem grows_new {s : Sys P St Dat Fr V} {b : ExecId} {r : ARec P St Dat Fr V} (hb : s.ag b = none) :
    Grows progs s { s with ag := upd s.ag b (some r) } := by
  intro c r₀ hc
  have hcb : c ≠ b := by intro h; subst h; rw [hb] at hc; cases hc
  exact ⟨r₀, by simp [hcb, hc], LocalEv.refl progs r₀⟩

/-- KILL is a agent `kill` step of each agent it ends. -/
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
  | native op => exact g1
  | send tgt w ask =>
    simp only
    split
    · split
      · apply Grows.enq'; apply Grows.enq'; exact g1
      · apply Grows.enq'; apply Grows.enq'; exact g1
    · apply Grows.enq'; exact g1
  | answer cb w =>
    simp only
    split
    · apply Grows.enq'; apply Grows.deliver'; exact g1
    · apply Grows.enq'; exact g1
  | forward cb w =>
    simp only
    split
    · apply Grows.enq'; apply Grows.enq'; exact g1
    · apply Grows.enq'; exact g1
  | control tgt c =>
    simp only
    split
    · apply Grows.enq'; apply Grows.enq'; exact g1
    · apply Grows.enq'; exact g1

/-- Every system step keeps every agent and moves it by a agent run of its own program. -/
theorem sstep_grows {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') : Grows progs s s' := by
  cases h with
  | trans a r hr hc hv => exact grows_setAg_step progs hr rfl (Step.trans r.q r.x hc hv)
  | handle a r qs rest hr hq hv =>
    refine grows_setAg_step progs hr rfl ?_
    simp only [hq]; exact Step.handle qs rest r.x hv
  | finish a r o hr hl hn hh => exact grows_setAg_step progs hr rfl (Step.finish r.q r.x o hl hn hh)
  | exec a r u v hr _ _ _ hf _ => exact grows_execEff progs init s a r u v hr (Option.isNone_iff_eq_none.mp hf)
  | settle a u o _ => apply Grows.enq'; exact Grows.refl progs s
  | report a u r o hr _ _ =>
    apply Grows.enq'; exact grows_setAg_same progs hr rfl rfl rfl
  | reportRoot b r o hr _ _ _ => exact grows_setAg_same progs hr rfl rfl rfl
  | kill b _ => exact grows_kill progs s b
  | refuse a r cb d _ _ _ _ => apply Grows.deliver'; exact Grows.refl progs s
  | rootCreate n p hfree =>
    intro c r₀ hc
    have hcb : c ≠ ⟨n, [s.uc n]⟩ := by intro h; subst h; rw [hfree] at hc; cases hc
    exact ⟨r₀, by simp [hcb, hc], LocalEv.refl progs r₀⟩
  | userSend n tgt w ask _ =>
    split
    · apply Grows.enq'; exact Grows.refl progs s
    · exact grows_enq progs _ _ _
  | userControl n tgt c _ => exact grows_enq progs _ _ _
  | userAnswer n cb d w _ _ => apply Grows.deliver'; exact Grows.refl progs s

end

end Entelia
