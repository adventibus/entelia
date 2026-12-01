module

/-
  Waiting and progress, the Lean part of T7 (core.md §10).

  * There is no Wait: an agent rests (`t(x) = (x, [])`), and resting blocks no input.
  * No resource gets stuck: in every valid state, a queued completion can be reflected, a held or queued EventRef can be
    resolved, a Ready result can be consumed, and an ending execution with nothing open can finish.
  * A deferred event blocks nothing behind it: the rules take any queued event, not only the head.
  * Two idles: `ProtocolIdle` (no protocol rule of the execution model is enabled) and `EngineIdle` (no internal step of
    the agent system is enabled: no protocol rule, no commit, no handler, no engine handling or default). In an
    engine-idle state, the business messages left at an agent are only those it declares and defers.
  Fairness-conditional progress (`◇Reflected`, …) needs a scheduler and belongs to TLA+ (T5).
-/
public import Entelia.Model.Agent

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type} {σ : Sys V}

/-- In a valid state, a queued completion is about an interaction whose EffectRef is live at the receiver. -/
theorem completion_live (h : Inv σ) {p : Principal} {b : Box V} {e : Event V} {o : Outcome}
    (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .completion o) :
    ∃ u, e.about = some u ∧ σ.liveAt p u = true := by
  have w := h.wf p b hb
  obtain ⟨u, hu⟩ := (w.cid e he).mpr ⟨o, hk⟩
  obtain ⟨hown, -, ha⟩ := w.comp e he u hu
  have hat : At σ u .comp := ⟨b, by rw [hown]; exact hb, e, he, hu⟩
  obtain ⟨b', d, hb', hx⟩ := (h.cons.live u).mpr ⟨.comp, hat, trivial⟩
  rw [hown, hb] at hb'; cases hb'
  refine ⟨u, ha, ?_⟩
  unfold Sys.liveAt; rw [hb]; exact List.any_eq_true.mpr ⟨_, hx, by simp [EStat.isLive]⟩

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
    unfold Sys.liveAt; rw [hb]; exact List.any_eq_true.mpr ⟨_, hx, by simp [EStat.isLive]⟩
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
    (hp : σ.computing p = true) (hb : σ.box p = some b) (hx : (u, EStat.ready o v) ∈ b.pout) :
    Step σ (σ.doConsume p u) :=
  Step.consume σ p u o v b hp hb hx

/-- **An ending execution with nothing open can finish.** -/
theorem ending_finishable {x : ExecId} {nd : Node V} {i : XInfo} {o : Outcome} (hn : σ.node (.exec x) = some nd)
    (hi : nd.x = some i) (hl : i.life = .ending o) (hpo : nd.box.pout = []) (hpi : nd.box.pin = [])
    (hq : ∀ e ∈ nd.box.inbox, e.ref = none) (v : Option V) : Step σ (σ.doFinish x i o v) :=
  Step.finish σ x nd i o v hn hi hl hpo hpi hq

/-- **A deferred event blocks nothing.** Any queued business message, wherever it is in the queue, can be taken in:
    the rules never require the head. -/
theorem deferred_event_nonblocking {p : Principal} {b : Box V} {e : Event V} (hp : σ.receives p = true)
    (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .message) : Step σ (σ.doAdmit p e) :=
  Step.admit σ p e b hp hb he hk

variable {S D : Type}

/-- **Rest does not block input.** While an agent rests, a user or worker with the right may still send it a question:
    resting is not a Wait. -/
theorem rest_does_not_block_input {P : Program V S D} {a : AState V S D} {x : ExecId} {v : View V S D}
    (_hv : a.view x = some v) (_hr : P.Rest v) {q : Principal} (hq0 : NotAgent a.sys q) (hq : a.sys.active q = true)
    (hcan : a.sys.can q (.exec x) .msg = true) (hrecv : a.sys.receives (.exec x) = true) (body : Option V) :
    AgentStep P a ⟨a.sys.doAsk q (.exec x) body, a.ctx, a.rev⟩ :=
  AgentStep.actor a q _ _ ⟨hq0, rfl, ActorStep.ask a.sys (.exec x) body hq hcan hrecv⟩

/-- **New input enables handling.** A business message queued at an Active agent that declares and accepts it can be
    handled (if the handler's move follows `R_h`). -/
theorem new_input_enables_handling {P : Program V S D} {a : AState V S D} {x : ExecId} {v : View V S D}
    {e : Event V} {b : Box V} (hag : isAgent a.sys x) (hv : a.view x = some v) (hd : P.declared e = true)
    (hacc : P.accepts v e = true) (hp : a.sys.active (.exec x) = true) (hb : a.sys.box (.exec x) = some b)
    (he : e ∈ b.inbox) (hk : e.kind = .message) (hg : (P.h e v).s = v.ctx.s ∨ P.Rh v.ctx.s (P.h e v).s) :
    AgentStep P a ⟨a.sys.doAdmit (.exec x) e, upd a.ctx x (some (P.h e v)), a.rev⟩ :=
  AgentStep.internal _ _ (Internal.handle x _ _ (Handle.mk a v e b hag hv hd hacc hp hb he hk hg))

/-- The execution model's protocol rules that are enabled. -/
def EngineEnabled (σ : Sys V) : Prop :=
  (∃ p e u o, Step σ (σ.doReflect p e u o)) ∨ (∃ p e u, Step σ (σ.doObserve p e u)) ∨
  (∃ p e, Step σ (σ.doIgnore p e)) ∨ (∃ p e u o, Step σ (σ.doResolveQ p e u o)) ∨
  (∃ x nd i e l, Step σ (σ.doControl x nd i e l)) ∨ (∃ x i o v, Step σ (σ.doFinish x i o v))

/-- `ProtocolIdle(Σ)`: no protocol rule of the execution model is enabled (outside input not counted). This is a
    property of the execution model alone; it ignores agent programs and their deferrals. -/
def ProtocolIdle (σ : Sys V) : Prop := ¬ EngineEnabled σ

/-- **Protocol idle means nothing is pending for the protocol**: no completion and no EventRef-carrying message is queued
    at a receiving principal. -/
theorem protocolIdle_no_pending (h : Inv σ) (hi : ProtocolIdle σ) {p : Principal} {b : Box V} (hp : σ.receives p = true)
    (hb : σ.box p = some b) : (∀ e ∈ b.inbox, ∀ o, e.kind ≠ .completion o) ∧
      (∀ e ∈ b.inbox, e.kind = .message → e.ref = none) := by
  refine ⟨fun e he o hk => ?_, fun e he hk => ?_⟩
  · obtain ⟨u, hs⟩ := completion_reflectable h hp hb he hk
    exact hi (Or.inl ⟨p, e, u, o, hs⟩)
  · cases hr : e.ref with
    | none => rfl
    | some u => exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, e, u, .ok, queued_resolvable hp hb he hk hr .ok⟩)))) hi

/-- `EngineIdle`: no internal step of the agent system is enabled — no protocol rule, no start, no commit, no handler,
    no engine handling, no default. Only outside input can move the system. -/
def EngineIdle (P : Program V S D) (a : AState V S D) : Prop := ¬ ∃ a', Internal P a a'

/-- **In an engine-idle state, nothing is pending but deferrals.** At every receiving agent: no completion is queued;
    every queued business message is one the agent declares or gives to engine handling (the default would otherwise
    act); and a declared one is deferred — the agent does not accept it now, is not Active, or its handler's move is
    not in `R_h`. Every agent with no context yet would start; every non-resting agent's proposal is invalid. -/
theorem engine_idle_only_deferred {P : Program V S D} {a : AState V S D} (h : Inv a.sys) (hi : EngineIdle P a)
    {x : ExecId} (hx : isAgent a.sys x) (hrx : a.sys.receives (.exec x) = true) {b : Box V}
    (hb : a.sys.box (.exec x) = some b) :
    (∀ e ∈ b.inbox, ∀ o, e.kind ≠ .completion o) ∧
    (∀ e ∈ b.inbox, e.kind = .message → P.declared e = true ∨ P.engineHandled e = true) ∧
    (∀ v, a.view x = some v → ∀ e ∈ b.inbox, e.kind = .message → P.declared e = true →
      ¬ (P.accepts v e = true ∧ a.sys.active (.exec x) = true ∧ ((P.h e v).s = v.ctx.s ∨ P.Rh v.ctx.s (P.h e v).s))) ∧
    a.ctx x ≠ none := by
  refine ⟨fun e he o hk => ?_, fun e he hk => ?_, fun v hv e he hk hd ⟨hacc, hp, hg⟩ => ?_, fun hc => ?_⟩
  · obtain ⟨u, ha, hl⟩ := completion_live h hb he hk
    exact hi ⟨_, Internal.proto a _ (ProtoStep.reflect _ _ e u o b hrx hb he hk ha hl)⟩
  · refine Classical.byContradiction fun hno => ?_
    have hd : P.declared e = false := by cases hh : P.declared e <;> simp_all
    have hE : P.engineHandled e = false := by cases hh : P.engineHandled e <;> simp_all
    cases hr : e.ref with
    | none => exact hi ⟨_, Internal.engineDefault x a _ (EngineDefault.drop a e b hx (Or.inl hd) hE hrx hb he hk hr)⟩
    | some u =>
      by_cases hpar : a.sys.can (.exec x) x.parent .msg = true ∧ a.sys.receives x.parent = true
      · exact hi ⟨_, Internal.engineDefault x a _
          (EngineDefault.toParent a e u b hx (Or.inl hd) hE hrx hb he hk hr hpar.1 hpar.2)⟩
      · exact hi ⟨_, Internal.engineDefault x a _ (EngineDefault.fail a e u b hx (Or.inl hd) hE hrx hb he hk hr hpar)⟩
  · exact hi ⟨_, Internal.handle x a _ (Handle.mk a v e b hx hv hd hacc hp hb he hk hg)⟩
  · exact hi ⟨_, Internal.start a x hx hc⟩

/-- **An Ending agent is never blocked by a queued message.** Every business message queued at a receiving, Ending agent
    that is not given to engine handling — declared or not — can be taken by the engine's default: dropped, forwarded
    to the parent, or its EventRef resolved Failed. So declared messages cannot keep an Ending agent from finishing. -/
theorem ending_not_blocked {P : Program V S D} {a : AState V S D} {x : ExecId} (hx : isAgent a.sys x)
    (hend : IsEnding a.sys x) (hrx : a.sys.receives (.exec x) = true) {b : Box V} (hb : a.sys.box (.exec x) = some b)
    {e : Event V} (he : e ∈ b.inbox) (hk : e.kind = .message) (hE : P.engineHandled e = false) :
    ∃ a', EngineDefault P x a a' := by
  cases hr : e.ref with
  | none => exact ⟨_, EngineDefault.drop a e b hx (Or.inr hend) hE hrx hb he hk hr⟩
  | some u =>
    by_cases hp : a.sys.can (.exec x) x.parent .msg = true ∧ a.sys.receives x.parent = true
    · exact ⟨_, EngineDefault.toParent a e u b hx (Or.inr hend) hE hrx hb he hk hr hp.1 hp.2⟩
    · exact ⟨_, EngineDefault.fail a e u b hx (Or.inr hend) hE hrx hb he hk hr hp⟩

end Entelia.Model
