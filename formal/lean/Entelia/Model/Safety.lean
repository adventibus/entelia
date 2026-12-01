module

/-
  System safety (core.md §7, T1 as a property of runs).

  `GlobalInv` is a *state* invariant: structure (conservation, well-formed boxes, identity and lifecycle shape) and
  causal integrity. Authority, finality and outcome immutability relate two consecutive states, so they are *step*
  properties. A run is safe when every state satisfies `GlobalInv` and every step is safe:

    SystemSafety(τ) = StateValidity(τ) ∧ AuthoritySafety(τ) ∧ CausalSafety(τ) ∧ LifecycleSafety(τ).

  `system_safety` proves that every step from a reachable state is safe. Every agent-system and runtime run projects to
  an execution run from the initial state (`agent_reach_refines`, `runtime_refines`), so each of its execution steps
  starts in a reachable state and is safe too (`agent_system_safety`).
-/
public import Entelia.Model.Authority

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type}

/-- One step is safe. -/
structure StepSafety (σ σ' : Sys V) : Prop where
  /-- state validity after the step -/
  valid : GlobalInv σ'
  /-- authority: every newly sent event was sent with a valid ref by a principal that may send -/
  sent : ∀ q b' e, σ'.box q = some b' → e ∈ b'.inbox → (∀ u, e.id ≠ .comp u) →
    (∀ b, σ.box q = some b → ∀ e0 ∈ b.inbox, e0.id ≠ e.id) → Authorized σ q e
  /-- authority: delegation attenuates -/
  grants : ∀ g ∈ σ'.grants, g ∈ σ.grants ∨ (∃ p, σ.receives p = true ∧ σ.can p g.2.1 g.2.2 = true) ∨
    (∃ p k a, σ.active p = true ∧ g = (.exec (p.child (σ.fresh p).n), p, .msg) ∧ σ' = σ.doSpawn p k a)
  /-- lifecycle authority: an execution ends only by its own finish, its native ancestor's end, or an authorized
      KILL -/
  ends : ∀ x i j, σ.xi x = some i → i.life.isEnded = false → σ'.xi x = some j → j.life.isEnded = true →
    (∃ i0 o v, σ' = σ.doFinish x i0 o v) ∨
    (∃ b i0 o vb, σ.xi b = some i0 ∧ i0.kind = .native ∧ σ.inSub b x = true ∧ σ' = σ.closeSubtree b o vb) ∨
    (∃ p b, σ.receives p = true ∧ σ.can p (.exec b) .ctl = true ∧ σ.inSub b x = true ∧
      σ' = σ.closeSubtree b .cancelled none)
  /-- finality: an ended execution stays ended with its outcome -/
  final : ∀ x i o, σ.xi x = some i → i.life = .ended o → ∃ j, σ'.xi x = some j ∧ j.life = .ended o
  /-- causality: a recorded outcome never changes -/
  outcomes : ∀ u, (σ.res u).isSome → σ'.res u = σ.res u
  /-- a finished interaction stays finished -/
  finished : ∀ u ∈ σ.fin, u ∈ σ'.fin

/-- **System safety.** Every step from a reachable state is safe. -/
theorem system_safety {σ σ' : Sys V} (hr : Reach Sys.init σ) (hs : Step σ σ') : StepSafety σ σ' := by
  have g := global_validity_full hr
  exact {
    valid := globalInv_step g hs
    sent := fun q b' e hb he hnc hnew => sent_authorized hs hb he hnc hnew
    grants := fun gr hg => grants_authorized hs hg
    ends := fun x i j hx hne hx' he => end_authorized g.inv hs hx hne hx' he
    final := fun x i o hx he => ended_final g.inv hs hx he
    outcomes := fun u hu => res_step g.inv g.causal hs hu
    finished := fun u hu => fin_mono hs hu }

/-- A run in which every state is valid and every step is safe. -/
inductive SafeRun : Sys V → Sys V → Prop where
  | refl (σ : Sys V) : GlobalInv σ → SafeRun σ σ
  | tail {σ σ1 σ' : Sys V} : SafeRun σ σ1 → Step σ1 σ' → StepSafety σ1 σ' → SafeRun σ σ'

/-- **Every run from the initial state is safe** (`SystemSafety(τ)`). -/
theorem runs_safe {σ : Sys V} (hr : Reach Sys.init σ) : SafeRun Sys.init σ := by
  induction hr with
  | refl => exact SafeRun.refl _ globalInv_init
  | tail hr' hs ih => exact SafeRun.tail ih hs (system_safety hr' hs)

end Entelia.Model
