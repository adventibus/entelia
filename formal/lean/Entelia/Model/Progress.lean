module

/-
  Waiting and progress, the Lean part of T7 (core.md §10).

  * There is no Wait: an agent rests (`t(x) = (x, [])`), and resting blocks no input.
  * No resource gets stuck: in every valid state, a queued completion can be reflected, a held or queued EventRef can be
    resolved, a Ready result can be consumed, and an ending execution with nothing open can finish.
  * A deferred event blocks nothing behind it: the rules take any queued event, not only the head.
  Fairness-conditional progress (`◇Reflected`, …) needs a scheduler and belongs to TLA+ (T5).
-/
public import Entelia.Model.Agent

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type} {σ : Sys V}

/-- **A completion never gets stuck.** In a valid state, every completion queued at a receiving principal can be
    reflected into its EffectRef. -/
theorem completion_reflectable (h : Inv σ) {p : Principal} {b : Box V} {e : Event V} {o : Outcome}
    (hp : σ.receives p = true) (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .completion o) :
    ∃ u, Step σ (σ.doReflect p e u o) := by
  have w := h.wf p b hb
  obtain ⟨u, hu⟩ := (w.cid e he).mpr ⟨o, hk⟩
  obtain ⟨hown, -, ha⟩ := w.comp e he u hu
  have hat : At σ u .comp := ⟨b, by rw [hown]; exact hb, e, he, hu⟩
  obtain ⟨b', d, hb', hx⟩ := (h.cons.live u).mpr ⟨.comp, hat, trivial⟩
  rw [hown, hb] at hb'; cases hb'
  have hl : σ.liveAt p u = true := by
    unfold Sys.liveAt; rw [hb]; exact List.any_eq_true.mpr ⟨_, hx, by simp [PStat.isLive]⟩
  exact ⟨u, Step.reflect σ p e u o b hp hb he hk ha hl⟩

/-- **An EventRef in `P_in` can always be resolved** by a receiving holder. -/
theorem held_resolvable {p : Principal} {b : Box V} {u : IxId} (hp : σ.receives p = true) (hb : σ.box p = some b)
    (hu : u ∈ b.pin) (o : Outcome) (body : Option V) : Step σ (σ.doResolve p u o body) :=
  Step.resolve σ p u o body b hp hb hu

/-- **A queued EventRef can always be resolved by the engine**, without taking the event in. -/
theorem queued_resolvable {p : Principal} {b : Box V} {e : Event V} {u : IxId} (hp : σ.receives p = true)
    (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .message) (hr : e.ref = some u) (o : Outcome) :
    Step σ (σ.doResolveQ p e u o) :=
  Step.resolveQ σ p e u o b hp hb he hk hr

/-- **A Ready result can always be consumed** while its owner computes. -/
theorem ready_consumable {p : Principal} {b : Box V} {u : IxId} {o : Outcome} {v : Option V}
    (hp : σ.computing p = true) (hb : σ.box p = some b) (hx : (u, PStat.ready o v) ∈ b.pout) :
    Step σ (σ.doConsume p u) :=
  Step.consume σ p u o v b hp hb hx

/-- **An ending execution with nothing open can finish.** -/
theorem ending_finishable {x : ExecId} {nd : Node V} {i : XInfo} {o : Outcome} (hn : σ.node (.exec x) = some nd)
    (hi : nd.x = some i) (hl : i.life = .ending o) (hpo : nd.box.pout = []) (hpi : nd.box.pin = [])
    (hq : ∀ e ∈ nd.box.inbox, e.ref = none) : Step σ (σ.doFinish x i o) :=
  Step.finish σ x nd i o hn hi hl hpo hpi hq

/-- **A deferred event blocks nothing.** Any queued business message, wherever it is in the queue, can be taken in:
    the rules never require the head. -/
theorem deferred_event_nonblocking {p : Principal} {b : Box V} {e : Event V} (hp : σ.active p = true)
    (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .message) : Step σ (σ.doAdmit p e) :=
  Step.admit σ p e b hp hb he hk

/-- **Rest does not block input.** While an agent rests, anyone with the right may still send it a question: resting
    is not a Wait. -/
theorem rest_does_not_block_input {S D : Type} {P : Program V S D} {a : AState V S D} {x : ExecId}
    {c : Ctx S D} (_hc : a.ctx x = some c) (_hr : P.Rest c) {q : Principal} (hq : a.sys.active q = true)
    (hcan : a.sys.can q (.exec x) .msg = true) (hrecv : a.sys.receives (.exec x) = true) (body : Option V) :
    AgentStep P a ⟨a.sys.doAsk q (.exec x) body, a.ctx⟩ :=
  AgentStep.world a _ (Step.ask a.sys q (.exec x) body hq hcan hrecv)

/-- **New input enables handling.** A business message queued at an active agent with a declared handler can be
    handled (if the handler's move follows `R_h`). -/
theorem new_input_enables_handling {S D : Type} {P : Program V S D} {a : AState V S D} {x : ExecId}
    {c : Ctx S D} {e : Event V} {b : Box V} (hag : isAgent a.sys x) (hc : a.ctx x = some c)
    (hd : P.declared e = true) (hp : a.sys.active (.exec x) = true) (hb : a.sys.box (.exec x) = some b)
    (he : e ∈ b.inbox) (hk : e.kind = .message) (hg : (P.h e c).s = c.s ∨ P.Rh c.s (P.h e c).s) :
    AgentStep P a ⟨a.sys.doAdmit (.exec x) e, upd a.ctx x (some (P.h e c))⟩ :=
  AgentStep.handle a x c e b hag hc hd hp hb he hk hg

/-- The engine's internal steps: reflection, observation, controls, the defaults for events, and the orderly end. -/
def EngineEnabled (σ : Sys V) : Prop :=
  (∃ p e u o, Step σ (σ.doReflect p e u o)) ∨ (∃ p e u, Step σ (σ.doObserve p e u)) ∨
  (∃ p e, Step σ (σ.doIgnore p e)) ∨ (∃ p e u o, Step σ (σ.doResolveQ p e u o)) ∨
  (∃ x nd i e l, Step σ (σ.doControl x nd i e l)) ∨ (∃ x i o, Step σ (σ.doFinish x i o))

/-- `Idle_E(Σ)`: no internal engine step is enabled. Outside input is not counted. -/
def Idle (σ : Sys V) : Prop := ¬ EngineEnabled σ

/-- **Idle means nothing is pending for the engine**: no completion and no EventRef-carrying message is queued at a
    receiving principal. -/
theorem idle_no_pending (h : Inv σ) (hi : Idle σ) {p : Principal} {b : Box V} (hp : σ.receives p = true)
    (hb : σ.box p = some b) : (∀ e ∈ b.inbox, ∀ o, e.kind ≠ .completion o) ∧
      (∀ e ∈ b.inbox, e.kind = .message → e.ref = none) := by
  refine ⟨fun e he o hk => ?_, fun e he hk => ?_⟩
  · obtain ⟨u, hs⟩ := completion_reflectable h hp hb he hk
    exact hi (Or.inl ⟨p, e, u, o, hs⟩)
  · cases hr : e.ref with
    | none => rfl
    | some u => exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, e, u, .ok, queued_resolvable hp hb he hk hr .ok⟩)))) hi

end Entelia.Model
