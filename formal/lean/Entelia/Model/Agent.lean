module

/-
  The agent model (core.md §8–§10, T4) on top of the execution model.

  * An agent's context is `X = S × D` plus `P`, where `P` is the engine's box for the agent and is not stored again in
    the context. So no duplicate ref storage needs a consistency proof.
  * Its transition `t : X → X × Req*` returns the proposed context and an explicit list of requests. The engine
    validates every request with exactly the guard of the corresponding execution rule (`applyReq`), and commits the
    new context together with all the requests as one agent step, or nothing (`applyReqs`, `Commit`).
  * A declared handler `h` takes a business event in (the `admit` rule) and moves `S` along `R_h`.
  * Engine handling `Φ_e = Return ∘ t_H* ∘ h_e` runs the handling program to its return (the measure `μ` decreases at
    every step) and restores `S`. Its allowed requests (send, forward, resolve, notify) commit with the event's
    admission in one step.
  * Refinement: every agent step is a run of execution steps (`agent_refines_execution`), so the global invariant
    carries over (`agent_global_validity`).
-/
public import Entelia.Model.Integrity

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type}

/-! ## Requests and their validation -/

/-- What a transition may request (core.md §8). -/
inductive Req (V : Type) where
  | ask (t : Principal) (body : Option V)
  | spawn (k : XKind)
  | send (t : Principal) (k : Kind) (body : Option V) (r : Right)
  | grant (q t : Principal) (r : Right)
  | forward (u : IxId) (t : Principal)
  | resolve (u : IxId) (o : Outcome) (body : Option V)
  | emit (u : IxId) (body : Option V)
  | consume (u : IxId)
  | beginEnd (o : Outcome)

/-- The right a send needs: a message needs `msg`, a control needs `ctl`. -/
def validKR : Kind → Right → Bool
  | .message, .msg => true
  | .control _, .ctl => true
  | _, _ => false

theorem validKR_spec {k : Kind} {r : Right} (h : validKR k r = true) :
    k = .message ∧ r = .msg ∨ ∃ c, k = .control c ∧ r = .ctl := by
  cases k <;> cases r <;> simp_all [validKR]

namespace Sys

/-- Does execution `x` still hold its own creation EventRef `u`? -/
def ownRef (σ : Sys V) (x : ExecId) (u : IxId) : Prop := ∃ i, σ.xi x = some i ∧ i.holdsOwn = true ∧ x.creation = u

instance (σ : Sys V) (x : ExecId) (u : IxId) : Decidable (σ.ownRef x u) :=
  match h : σ.xi x with
  | some i =>
    if hh : i.holdsOwn = true ∧ x.creation = u then isTrue ⟨i, h, hh.1, hh.2⟩
    else isFalse (fun ⟨j, hj, h1, h2⟩ => by rw [h] at hj; cases hj; exact hh ⟨h1, h2⟩)
  | none => isFalse (fun ⟨j, hj, _⟩ => by rw [h] at hj; cases hj)

/-- The engine validates one request of execution `x` with exactly the guard of its execution rule, and applies it.
    A request to a target that cannot receive gets its Failed pair at once. `none`: the request is invalid. -/
def applyReq (σ : Sys V) (x : ExecId) : Req V → Option (Sys V)
  | .ask t body =>
    if σ.active (.exec x) = true ∧ σ.can (.exec x) t .msg = true then
      some (if σ.receives t = true then σ.doAsk (.exec x) t body else σ.doFail (.exec x))
    else none
  | .spawn k => if σ.active (.exec x) = true then some (σ.doSpawn (.exec x) k) else none
  | .send t k body r =>
    if validKR k r = true ∧ σ.active (.exec x) = true ∧ σ.can (.exec x) t r = true then
      some (if σ.receives t = true then σ.doSend (.exec x) t k body else σ.doFail (.exec x))
    else none
  | .grant q t r =>
    if σ.receives (.exec x) = true ∧ σ.can (.exec x) t r = true then some (σ.doGrant (.exec x) q t r) else none
  | .forward u t =>
    match σ.box (.exec x) with
    | some b =>
      if σ.receives (.exec x) = true ∧ u ∈ b.pin ∧ σ.can (.exec x) t .msg = true then
        some (if σ.receives t = true then σ.doForward (.exec x) u t else σ.doFail (.exec x))
      else none
    | none => none
  | .resolve u o body =>
    match σ.box (.exec x) with
    | some b => if σ.receives (.exec x) = true ∧ u ∈ b.pin then some (σ.doResolve (.exec x) u o body) else none
    | none => none
  | .emit u body =>
    match σ.box (.exec x) with
    | some b =>
      if σ.receives (.exec x) = true ∧ (u ∈ b.pin ∨ σ.ownRef x u) ∧ σ.receives u.owner = true then
        some (σ.doEmit (.exec x) u body)
      else none
    | none => none
  | .consume u =>
    match σ.box (.exec x) with
    | some b =>
      if σ.computing (.exec x) = true ∧ ∃ y ∈ b.pout, y.1 = u ∧ y.2.isLive = false then some (σ.doConsume (.exec x) u)
      else none
    | none => none
  | .beginEnd o =>
    match σ.node (.exec x) with
    | some nd =>
      match nd.x with
      | some i => if i.life = .active then some (σ.doBeginEnd x nd i o) else none
      | none => none
    | none => none

/-- A batch: every request is validated against the state the previous ones left; all apply, or none. -/
def applyReqs (σ : Sys V) (x : ExecId) : List (Req V) → Option (Sys V)
  | [] => some σ
  | r :: rs => (σ.applyReq x r).bind (fun σ1 => σ1.applyReqs x rs)

end Sys

/-! ## Soundness of validation: every accepted request is an execution step -/

theorem Reach.head {σ σ1 σ' : Sys V} (hs : Step σ σ1) (hr : Reach σ1 σ') : Reach σ σ' := by
  induction hr with
  | refl => exact Reach.tail (Reach.refl _) hs
  | tail _ hs' ih => exact Reach.tail ih hs'

theorem Reach.trans {σ σ1 σ' : Sys V} (h1 : Reach σ σ1) (h2 : Reach σ1 σ') : Reach σ σ' := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Reach.tail ih hs

theorem applyReq_step {σ σ' : Sys V} {x : ExecId} {r : Req V} (h : σ.applyReq x r = some σ') : Step σ σ' := by
  cases r with
  | ask t body =>
    simp only [Sys.applyReq] at h
    split at h
    · next hg =>
      cases h
      split
      · exact Step.ask σ _ t body hg.1 hg.2 (by assumption)
      · exact Step.askFail σ _ t hg.1 hg.2 (by simpa using (by assumption : ¬ σ.receives t = true))
    · cases h
  | spawn k =>
    simp only [Sys.applyReq] at h
    split at h
    · cases h; exact Step.spawn σ _ k (by assumption)
    · cases h
  | send t k body r =>
    simp only [Sys.applyReq] at h
    split at h
    · next hg =>
      cases h
      split
      · exact Step.send σ _ t k body r (validKR_spec hg.1) hg.2.1 hg.2.2 (by assumption)
      · exact Step.sendFail σ _ t r hg.2.1 hg.2.2 (by simpa using (by assumption : ¬ σ.receives t = true))
    · cases h
  | grant q t r =>
    simp only [Sys.applyReq] at h
    split at h
    · next hg => cases h; exact Step.grant σ _ q t r hg.1 hg.2
    · cases h
  | forward u t =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h
        split
        · exact Step.forward σ _ u t b hg.1 hb hg.2.1 hg.2.2 (by assumption)
        · exact Step.forwardFail σ _ u t b hg.1 hb hg.2.1 hg.2.2
            (by simpa using (by assumption : ¬ σ.receives t = true))
      · cases h
    · cases h
  | resolve u o body =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg => cases h; exact Step.resolve σ _ u o body b hg.1 hb hg.2
      · cases h
    · cases h
  | emit u body =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h
        refine Step.emit σ _ u body b hg.1 hb ?_ hg.2.2
        rcases hg.2.1 with hu | ⟨i, hi, ho, hc⟩
        · exact Or.inl hu
        · exact Or.inr ⟨x, i, rfl, hi, ho, hc⟩
      · cases h
    · cases h
  | consume u =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h
        obtain ⟨⟨w, st⟩, hy, hw, hl⟩ := hg.2
        simp only at hw hl; subst hw
        cases st with
        | live d => simp [PStat.isLive] at hl
        | ready o v => exact Step.consume σ _ w o v b hg.1 hb hy
      · cases h
    · cases h
  | beginEnd o =>
    simp only [Sys.applyReq] at h
    split at h
    · next nd hn =>
      split at h
      · next i hi =>
        split at h
        · next hl => cases h; exact Step.beginEnd σ x nd i o hn hi hl
        · cases h
      · cases h
    · cases h

/-- **Batch soundness.** An accepted batch is a run of execution steps. -/
theorem applyReqs_reach {σ σ' : Sys V} {x : ExecId} {rs : List (Req V)} (h : σ.applyReqs x rs = some σ') :
    Reach σ σ' := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqs] at h; subst h; exact Reach.refl _
  | cons r rs ih =>
    simp only [Sys.applyReqs, Option.bind_eq_some_iff] at h
    obtain ⟨σ1, h1, h2⟩ := h
    exact Reach.head (applyReq_step h1) (ih h2)

/-- **All or nothing.** A batch whose prefix is rejected is rejected as a whole. -/
theorem applyReqs_append_none {σ : Sys V} {x : ExecId} {rs1 : List (Req V)} (rs2 : List (Req V))
    (h : σ.applyReqs x rs1 = none) : σ.applyReqs x (rs1 ++ rs2) = none := by
  induction rs1 generalizing σ with
  | nil => simp [Sys.applyReqs] at h
  | cons r rs ih =>
    simp only [Sys.applyReqs, List.cons_append] at h ⊢
    cases h1 : σ.applyReq x r with
    | none => rfl
    | some σ1 => rw [h1] at h; exact ih h

/-- A batch splits at any point into two batches that apply in sequence. -/
theorem applyReqs_append {σ σ' : Sys V} {x : ExecId} {rs1 rs2 : List (Req V)}
    (h : σ.applyReqs x (rs1 ++ rs2) = some σ') : ∃ σm, σ.applyReqs x rs1 = some σm ∧ σm.applyReqs x rs2 = some σ' := by
  induction rs1 generalizing σ with
  | nil => exact ⟨σ, rfl, h⟩
  | cons r rs ih =>
    simp only [Sys.applyReqs, List.cons_append, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨σ1, h1, h2⟩ := h
    obtain ⟨σm, h3, h4⟩ := ih h2
    exact ⟨σm, ⟨σ1, h1, h3⟩, h4⟩

/-- **A transition cannot mint a ref.** A resolve or forward is accepted only for an EventRef the agent holds. -/
theorem applyReq_resolve_held {σ σ' : Sys V} {x : ExecId} {u : IxId} {o : Outcome} {body : Option V}
    (h : σ.applyReq x (.resolve u o body) = some σ') : ∃ b, σ.box (.exec x) = some b ∧ u ∈ b.pin := by
  simp only [Sys.applyReq] at h
  split at h
  · next b hb => split at h
                 · next hg => exact ⟨b, hb, hg.2⟩
                 · cases h
  · cases h

theorem applyReq_forward_held {σ σ' : Sys V} {x : ExecId} {u : IxId} {t : Principal}
    (h : σ.applyReq x (.forward u t) = some σ') : ∃ b, σ.box (.exec x) = some b ∧ u ∈ b.pin := by
  simp only [Sys.applyReq] at h
  split at h
  · next b hb => split at h
                 · next hg => exact ⟨b, hb, hg.2.1⟩
                 · cases h
  · cases h

/-- **Every effect needs authority.** A request that sends to a target is accepted only with a valid SendRef (or the
    creation EffectRef) for it. -/
theorem applyReq_authorized {σ σ' : Sys V} {x : ExecId} {t : Principal} {body : Option V}
    (h : σ.applyReq x (.ask t body) = some σ') : σ.can (.exec x) t .msg = true := by
  simp only [Sys.applyReq] at h
  split at h
  · next hg => exact hg.2
  · cases h

/-! ## Agent programs -/

/-- An agent's own context: the business state `S` (its position in the state graph) and business data `D`. `P` is
    the engine's box for the agent, read from `Sys`, never stored here. -/
structure Ctx (S D : Type) where
  s : S
  d : D

/-- Requests engine handling may make: it must not wait, so only send, forward, resolve and notify (core.md §9). -/
def allowedH : Req V → Bool
  | .send .. | .forward .. | .resolve .. | .emit .. => true
  | _ => false

/-- An agent program (core.md §8, §9). -/
structure Program (V S D : Type) where
  init : Ctx S D
  /-- The transition: the proposed context and the explicit list of requests. -/
  t : Ctx S D → Ctx S D × List (Req V)
  /-- The state graph: moves by `t`, and moves by a declared handler. -/
  Rt : S → S → Prop
  Rh : S → S → Prop
  /-- Business events the agent declares a handler for, and that handler. -/
  declared : Event V → Bool
  h : Event V → Ctx S D → Ctx S D
  /-- Business events the engine handles on the handling subgraph `G_H`: entry `h_e`, one handling step `t_H`
      (`none` is Return), and the measure. -/
  engineHandled : Event V → Bool
  hE : Event V → Ctx S D → Ctx S D
  tH : Ctx S D → Option (Ctx S D × List (Req V))
  μ : Ctx S D → Nat
  dec : ∀ c c' rs, tH c = some (c', rs) → μ c' < μ c

namespace Program
variable {S D : Type} (P : Program V S D)

/-- Run `t_H` to its return: the final context, every request made on the way, and the number of steps. -/
def runH (c : Ctx S D) : Ctx S D × List (Req V) × Nat :=
  match h : P.tH c with
  | none => (c, [], 0)
  | some (c', rs) =>
    have := P.dec c c' rs h
    let r := runH c'
    (r.1, rs ++ r.2.1, r.2.2 + 1)
termination_by P.μ c

/-- Engine handling `Φ_e = Return ∘ t_H* ∘ h_e`: S is restored, D keeps its new value, and the requests are returned
    for one commit. -/
def Phi (e : Event V) (c : Ctx S D) : Ctx S D × List (Req V) :=
  let r := P.runH (P.hE e c)
  ({ r.1 with s := c.s }, r.2.1)

/-- **Guaranteed return** (evaluation): the handling run takes at most `μ(h_e x)` steps. -/
theorem runH_steps_le (c : Ctx S D) : (P.runH c).2.2 ≤ P.μ c := by
  rw [runH]
  split
  · simp
  · next c' rs h =>
    have h1 := P.dec c c' rs h
    have h2 := runH_steps_le c'
    simp only
    omega
termination_by P.μ c
decreasing_by all_goals first | assumption | (simp_wf; assumption)

/-- A handling program whose steps request nothing requests nothing in total. -/
theorem runH_reqs_nil (hnil : ∀ c c' rs, P.tH c = some (c', rs) → rs = []) (c : Ctx S D) : (P.runH c).2.1 = [] := by
  rw [runH]
  split
  · rfl
  · next c' rs h =>
    have h1 := P.dec c c' rs h
    have h2 := runH_reqs_nil hnil c'
    simp only [hnil c c' rs h, h2, List.append_nil]
termination_by P.μ c
decreasing_by all_goals first | assumption | (simp_wf; assumption)

/-- **State restoration**: engine handling leaves the business state where it was. -/
theorem Phi_restores (e : Event V) (c : Ctx S D) : (P.Phi e c).1.s = c.s := rfl

/-- **Evaluation terminates** within the measure: handling `e` from `c` takes at most `μ(h_e c)` handler steps. -/
theorem handling_terminates (e : Event V) (c : Ctx S D) :
    ∃ c' rs n, P.runH (P.hE e c) = (c', rs, n) ∧ n ≤ P.μ (P.hE e c) :=
  ⟨_, _, _, rfl, P.runH_steps_le _⟩

/-- **Rest**: `Rest_T(x) ⟺ t(x) = (x, [])`. -/
def Rest (c : Ctx S D) : Prop := P.t c = (c, [])

end Program

/-! ## The agent system -/

/-- The agent system's state: the execution system and each agent's context. -/
structure AState (V S D : Type) where
  sys : Sys V
  ctx : ExecId → Option (Ctx S D)

namespace AState
variable {S D : Type}

def init : AState V S D := ⟨Sys.init, fun _ => none⟩

/-- The projection to the execution model. -/
def α (a : AState V S D) : Sys V := a.sys

end AState

variable {S D : Type}

/-- Is `x` an agent? -/
def isAgent (σ : Sys V) (x : ExecId) : Prop := ∃ i, σ.xi x = some i ∧ i.kind = .agent

/-- **Commit of a transition**: the agent may compute; `t` proposes `(c', rs)`; `S` moves along `R_t` (or stays);
    every request is valid in sequence; the context and the requests commit together. -/
inductive Commit (P : Program V S D) (x : ExecId) : AState V S D → AState V S D → Prop where
  | mk (a : AState V S D) (c : Ctx S D) (σ' : Sys V) :
      isAgent a.sys x → a.sys.computing (.exec x) = true → a.ctx x = some c →
      ((P.t c).1.s = c.s ∨ P.Rt c.s (P.t c).1.s) →
      a.sys.applyReqs x (P.t c).2 = some σ' →
      Commit P x a ⟨σ', upd a.ctx x (some (P.t c).1)⟩

/-- The agent system's steps. -/
inductive AgentStep (P : Program V S D) : AState V S D → AState V S D → Prop where
  /-- Any execution step that touches no agent context: the engine's own rules (reflection, observation, control,
      defaults, close), and the steps of users and native workers. -/
  | world (a : AState V S D) (σ' : Sys V) : Step a.sys σ' → AgentStep P a ⟨σ', a.ctx⟩
  /-- A new agent gets its initial context. -/
  | start (a : AState V S D) (x : ExecId) : isAgent a.sys x → a.ctx x = none →
      AgentStep P a ⟨a.sys, upd a.ctx x (some P.init)⟩
  /-- A transition commits. -/
  | commit (x : ExecId) (a a' : AState V S D) : Commit P x a a' → AgentStep P a a'
  /-- A declared handler takes a business event in (`admit`) and moves `S` along `R_h`. -/
  | handle (a : AState V S D) (x : ExecId) (c : Ctx S D) (e : Event V) (b : Box V) :
      isAgent a.sys x → a.ctx x = some c → P.declared e = true →
      a.sys.active (.exec x) = true → a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message →
      ((P.h e c).s = c.s ∨ P.Rh c.s (P.h e c).s) →
      AgentStep P a ⟨a.sys.doAdmit (.exec x) e, upd a.ctx x (some (P.h e c))⟩
  /-- Engine handling: admit the event, run `Φ_e`, and commit its allowed requests, as one step. -/
  | engineHandle (a : AState V S D) (x : ExecId) (c : Ctx S D) (e : Event V) (b : Box V) (σ' : Sys V) :
      isAgent a.sys x → a.ctx x = some c → P.engineHandled e = true →
      a.sys.active (.exec x) = true → a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message →
      (∀ r ∈ (P.Phi e c).2, allowedH r = true) →
      (a.sys.doAdmit (.exec x) e).applyReqs x (P.Phi e c).2 = some σ' →
      AgentStep P a ⟨σ', upd a.ctx x (some (P.Phi e c).1)⟩

inductive AReach (P : Program V S D) : AState V S D → AState V S D → Prop where
  | refl (a : AState V S D) : AReach P a a
  | tail {a b c : AState V S D} : AReach P a b → AgentStep P b c → AReach P a c

/-! ## Refinement and global validity -/

/-- **Refinement.** Every agent step is a run of execution steps on the projection. -/
theorem agent_refines_execution {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a') :
    Reach a.α a'.α := by
  cases hs with
  | world _ _ h => exact Reach.tail (Reach.refl _) h
  | start => exact Reach.refl _
  | commit x _ _ hc =>
    cases hc with
    | mk c σ' _ _ _ _ h => exact applyReqs_reach h
  | handle _ x c e b _ _ _ hp hb he hk _ =>
    exact Reach.tail (Reach.refl _) (Step.admit _ _ e b hp hb he hk)
  | engineHandle _ x c e b σ' _ _ _ hp hb he hk _ h =>
    exact Reach.head (Step.admit _ _ e b hp hb he hk) (applyReqs_reach h)

theorem agent_reach_refines {P : Program V S D} {a a' : AState V S D} (hr : AReach P a a') : Reach a.α a'.α := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.trans ih (agent_refines_execution hs)

/-- **T4 → T1.** Every reachable agent-system state projects to a state that satisfies the global invariant
    (structure and causal integrity). -/
theorem agent_global_validity {P : Program V S D} {a : AState V S D} (hr : AReach P AState.init a) :
    GlobalInv a.α :=
  global_validity_full (agent_reach_refines hr)

/-! ## Agent theorems -/

/-- **Transitions are deterministic.** The same agent's commit from the same state has one result. -/
theorem transition_deterministic {P : Program V S D} {x : ExecId} {a a1 a2 : AState V S D}
    (h1 : Commit P x a a1) (h2 : Commit P x a a2) : a1 = a2 := by
  cases h1 with
  | mk c σ1 _ _ hc1 _ hr1 =>
    cases h2 with
    | mk c' σ2 _ _ hc2 _ hr2 =>
      rw [hc1] at hc2; cases hc2
      rw [hr1] at hr2; cases hr2
      rfl

/-- **The proposal does not read the queue.** What `t` proposes depends only on the agent's context. -/
theorem proposal_queue_independent (P : Program V S D) {a b : AState V S D} {x : ExecId}
    (h : a.ctx x = b.ctx x) : (a.ctx x).map P.t = (b.ctx x).map P.t := by rw [h]

/-- **Commit atomicity.** A commit applies the whole proposed batch, and the proposed context with it. -/
theorem commit_atomic {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : Commit P x a a') :
    ∃ c, a.ctx x = some c ∧ a'.ctx x = some (P.t c).1 ∧ a.sys.applyReqs x (P.t c).2 = some a'.sys := by
  cases h with
  | mk c σ' _ _ hc _ hr => exact ⟨c, hc, by simp [upd], hr⟩

/-- **An invalid proposal is not committed.** If the batch is rejected, no commit of that agent exists. -/
theorem invalid_proposal_no_commit {P : Program V S D} {x : ExecId} {a : AState V S D} {c : Ctx S D}
    (hc : a.ctx x = some c) (hbad : a.sys.applyReqs x (P.t c).2 = none) : ∀ a', ¬ Commit P x a a' := by
  intro a' h
  obtain ⟨c', hc', -, hr⟩ := commit_atomic h
  rw [hc] at hc'; cases hc'
  rw [hbad] at hr; cases hr

/-- **A transition follows the state graph.** -/
theorem transition_follows_graph {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : Commit P x a a') :
    ∃ c c', a.ctx x = some c ∧ a'.ctx x = some c' ∧ (c'.s = c.s ∨ P.Rt c.s c'.s) := by
  cases h with
  | mk c σ' _ _ hc hg _ => exact ⟨c, _, hc, by simp [upd], hg⟩

/-- **Only the committing agent's context changes.** -/
theorem commit_other_ctx {P : Program V S D} {x y : ExecId} {a a' : AState V S D} (h : Commit P x a a')
    (hy : y ≠ x) : a'.ctx y = a.ctx y := by
  cases h with
  | mk c σ' _ _ _ _ _ => simp [upd, hy]

/-- **An ended agent computes nothing.** -/
theorem ended_no_commit {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : Commit P x a a')
    {i : XInfo} (hi : a.sys.xi x = some i) (he : i.life.isEnded = true) : False := by
  have hno : a.sys.computing (.exec x) = false := by
    unfold Sys.computing; unfold Sys.xi at hi
    cases hn : a.sys.node (.exec x) with
    | none => rfl
    | some nd =>
      simp [hn] at hi; simp only [hi]
      cases hl : i.life <;> simp_all [Life.isEnded]
  cases h with
  | mk c σ' _ hcomp _ _ _ => rw [hno] at hcomp; cases hcomp

/-- **Rest is a fixpoint.** A resting transition commits no change at all. -/
theorem rest_commit_noop {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : Commit P x a a')
    {c : Ctx S D} (hc : a.ctx x = some c) (hr : P.Rest c) : a' = a := by
  cases h with
  | mk c' σ' _ _ hc' _ happ =>
    rw [hc] at hc'; cases hc'
    unfold Program.Rest at hr
    rw [hr] at happ ⊢
    simp [Sys.applyReqs] at happ; subst happ
    have : upd a.ctx x (some c) = a.ctx := by funext y; by_cases e : y = x <;> simp [upd, e, hc]
    simp only [this]

/-- **A declared handler creates no effect.** Taking an event in makes no new interaction and finishes none. -/
theorem handler_creates_no_effect (σ : Sys V) (x : ExecId) (e : Event V) :
    (σ.doAdmit (.exec x) e).ctr = σ.ctr ∧ (σ.doAdmit (.exec x) e).fin = σ.fin ∧
    (σ.doAdmit (.exec x) e).res = σ.res ∧ (σ.doAdmit (.exec x) e).grants = σ.grants := by
  unfold Sys.doAdmit; exact ⟨by simp, by simp, modBox_res _ _ _, by simp⟩

/-- **Every step follows the state graph.** In any agent-system step, an agent's business state stays, moves along
    `R_t` (its transition), or moves along `R_h` (its declared handler); engine handling restores it. -/
theorem state_follows_graph {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a') {x : ExecId}
    {c c' : Ctx S D} (hc : a.ctx x = some c) (hc' : a'.ctx x = some c') :
    c'.s = c.s ∨ P.Rt c.s c'.s ∨ P.Rh c.s c'.s := by
  cases hs with
  | world _ _ _ => simp only at hc'; rw [hc] at hc'; cases hc'; exact Or.inl rfl
  | start _ y _ hy =>
    simp only [upd] at hc'
    split at hc'
    · next e => subst e; rw [hc] at hy; cases hy
    · rw [hc] at hc'; cases hc'; exact Or.inl rfl
  | commit y _ _ hcm =>
    cases hcm with
    | mk c0 σ' _ _ h0 hg _ =>
      simp only [upd] at hc'
      split at hc'
      · next e => subst e; rw [hc] at h0; cases h0; cases hc'
                  rcases hg with hg | hg
                  · exact Or.inl hg
                  · exact Or.inr (Or.inl hg)
      · rw [hc] at hc'; cases hc'; exact Or.inl rfl
  | handle _ y c0 e b _ h0 _ _ _ _ _ hg =>
    simp only [upd] at hc'
    split at hc'
    · next e' => subst e'; rw [hc] at h0; cases h0; cases hc'
                 rcases hg with hg | hg
                 · exact Or.inl hg
                 · exact Or.inr (Or.inr hg)
    · rw [hc] at hc'; cases hc'; exact Or.inl rfl
  | engineHandle _ y c0 e b σ' _ h0 _ _ _ _ _ _ _ =>
    simp only [upd] at hc'
    split at hc'
    · next e' => subst e'; rw [hc] at h0; cases h0; cases hc'; exact Or.inl rfl
    · rw [hc] at hc'; cases hc'; exact Or.inl rfl

/-- **Engine handling restores the business state and commits only allowed requests, atomically with the event's
    admission.** -/
theorem engine_handling_contract {P : Program V S D} {a : AState V S D} {x : ExecId} {c : Ctx S D}
    {e : Event V} (σ' : Sys V)
    (hall : ∀ r ∈ (P.Phi e c).2, allowedH r = true)
    (happ : (a.sys.doAdmit (.exec x) e).applyReqs x (P.Phi e c).2 = some σ') :
    (P.Phi e c).1.s = c.s ∧ (∀ r ∈ (P.Phi e c).2, allowedH r = true) ∧ Reach (a.sys.doAdmit (.exec x) e) σ' :=
  ⟨rfl, hall, applyReqs_reach happ⟩

end Entelia.Model
