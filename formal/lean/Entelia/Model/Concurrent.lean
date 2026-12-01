module

/-
  T5, durable refinement (core.md §7, §13), for every size.

  The store-backed, concurrent engine over the abstract store of Durability.lean:
  * the store holds the committed agent-system state;
  * engine workers (any number) take a lease with an epoch; a worker evaluates an agent's transition on a snapshot
    (the agent and its view) and commits by compare-and-swap: only while it still holds the lease with its epoch, and
    only if the agent's view is still the snapshot's; otherwise it aborts. Writes that leave the view alone (a message
    arriving, another agent's commit) do not invalidate an evaluation — the transition does not read the queue. (The
    TLA⁺ model implements this comparison with a view version and checks that it is exact: `SnapshotMatches`.);
  * workers crash (losing their evaluation) and leases expire;
  * every other agent-system step is one store transaction;
  * the provider dispatches a native execution's committed intent at most once per execution (idempotent by id), and
    may be asked again after a lost acknowledgement.

  Theorems: every run of this engine is a run of the agent system (`concurrent_refines`), so every state it reaches is
  valid and lies on a safe run; a commit applies exactly the proposal evaluated on the current view
  (`commit_is_evaluated`); a native intent is dispatched
  only after it is committed (`dispatch_committed`) and at most once (`dispatch_at_most_once`).
-/
public import Entelia.Model.Durability

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V S D : Type}

/-- An engine worker: its lease epoch, and the evaluation it is running (agent, view). -/
structure Worker (V S D : Type) where
  ep : Nat
  job : Option (ExecId × View V S D)

structure CState (V S D : Type) where
  store : AState V S D
  lease : Option (Nat × Nat)
  epoch : Nat
  workers : Nat → Worker V S D
  exec : ExecId → Nat

namespace CState

def init : CState V S D := ⟨AState.init, none, 0, fun _ => ⟨0, none⟩, fun _ => 0⟩

/-- Worker `i` holds the lease with its epoch. -/
def Holds (c : CState V S D) (i : Nat) : Prop := c.lease = some (i, (c.workers i).ep)

end CState

/-- A worker's commit: it holds the lease with its epoch, and the agent's view is still its snapshot's
    (compare-and-swap). -/
inductive CCommit (P : Program V S D) (c : CState V S D) (i : Nat) (x : ExecId) (v : View V S D) :
    CState V S D → Prop where
  | mk (a' : AState V S D) :
      c.Holds i → (c.workers i).job = some (x, v) → c.store.view x = some v → Commit P x c.store a' →
      CCommit P c i x v { c with store := a', workers := upd c.workers i ⟨(c.workers i).ep, none⟩ }

/-- The concurrent engine's steps. -/
inductive CStep (P : Program V S D) : CState V S D → CState V S D → Prop where
  | acquire (c : CState V S D) (i : Nat) : c.lease = none →
      CStep P c { c with lease := some (i, c.epoch + 1), epoch := c.epoch + 1,
                         workers := upd c.workers i ⟨c.epoch + 1, none⟩ }
  | expire (c : CState V S D) : CStep P c { c with lease := none }
  | crash (c : CState V S D) (i : Nat) :
      CStep P c { c with workers := upd c.workers i ⟨(c.workers i).ep, none⟩,
                         lease := if (c.lease.map (·.1)) = some i then none else c.lease }
  | begin (c : CState V S D) (i : Nat) (x : ExecId) (v : View V S D) :
      c.Holds i → (c.workers i).job = none → c.store.view x = some v →
      CStep P c { c with workers := upd c.workers i ⟨(c.workers i).ep, some (x, v)⟩ }
  | commit (c c' : CState V S D) (i : Nat) (x : ExecId) (v : View V S D) : CCommit P c i x v c' → CStep P c c'
  | abort (c : CState V S D) (i : Nat) (x : ExecId) (v : View V S D) :
      (c.workers i).job = some (x, v) → (¬ c.Holds i ∨ c.store.view x ≠ some v) →
      CStep P c { c with workers := upd c.workers i ⟨(c.workers i).ep, none⟩ }
  /-- Any other agent-system step, as one store transaction. -/
  | store (c : CState V S D) (a' : AState V S D) : AgentStep P c.store a' →
      CStep P c { c with store := a' }
  /-- The provider executes a committed native execution's intent, once. -/
  | dispatch (c : CState V S D) (x : ExecId) (i : XInfo) :
      c.store.sys.xi x = some i → i.kind = .native → i.life.isEnded = false → c.exec x = 0 →
      CStep P c { c with exec := upd c.exec x (c.exec x + 1) }
  /-- A retried dispatch after a lost acknowledgement executes nothing. -/
  | redispatch (c : CState V S D) (x : ExecId) : c.exec x > 0 → CStep P c c

inductive CReach (P : Program V S D) : CState V S D → CState V S D → Prop where
  | refl (c : CState V S D) : CReach P c c
  | tail {c1 c2 c3 : CState V S D} : CReach P c1 c2 → CStep P c2 c3 → CReach P c1 c3

/-! ## Refinement -/

/-- One concurrent step is zero or one agent-system step on the store. -/
theorem cstep_refines {P : Program V S D} {c c' : CState V S D} (hs : CStep P c c') :
    c'.store = c.store ∨ AgentStep P c.store c'.store := by
  cases hs with
  | commit c' i x v hc => cases hc with
    | mk a' _ _ _ hcm => exact Or.inr (AgentStep.internal _ _ (Internal.commit x _ _ hcm))
  | store a' h => exact Or.inr h
  | _ => exact Or.inl rfl

/-- **T5, refinement (every size).** Every run of the concurrent engine is a run of the agent system on its store. -/
theorem concurrent_refines {P : Program V S D} {c c' : CState V S D} (hr : CReach P c c') :
    AReach P c.store c'.store := by
  induction hr with
  | refl => exact AReach.refl _
  | tail _ hs ih =>
    rcases cstep_refines hs with e | h
    · rw [e]; exact ih
    · exact AReach.tail ih h

/-- Every state the concurrent engine reaches is valid, and lies on a safe run. -/
theorem concurrent_validity {P : Program V S D} {c : CState V S D} (hr : CReach P CState.init c) :
    GlobalInv c.store.α ∧ SafeRun Sys.init c.store.α :=
  ⟨agent_global_validity (concurrent_refines hr), agent_runs_safe (concurrent_refines hr)⟩

/-! ## Compare-and-swap -/

/-- **A commit applies exactly the evaluated proposal.** When a worker commits, the agent's current view is the one it
    evaluated (compare-and-swap on the view), so the commit applies `t` of that view: the context and the requests the
    worker computed. -/
theorem commit_is_evaluated {P : Program V S D} {c c' : CState V S D} {i : Nat} {x : ExecId} {v : View V S D}
    (hc : CCommit P c i x v c') :
    c'.store.ctx x = some (P.t v).1 ∧ c.store.sys.applyReqs x (P.t v).2 = some c'.store.sys := by
  cases hc with
  | mk a' _ _ hv hcm =>
    obtain ⟨v', hv', h1, h2, -⟩ := commit_atomic hcm
    rw [hv] at hv'; cases hv'
    exact ⟨h1, h2⟩

/-- **A changed view never commits.** An evaluation whose agent's view has changed since its snapshot — a reflected
    result, a KILL, the agent's own commit — fails the compare-and-swap. -/
theorem stale_view_never_commits {P : Program V S D} {c c' : CState V S D} {i : Nat} {x : ExecId} {v : View V S D}
    (hv : c.store.view x ≠ some v) : ¬ CCommit P c i x v c' := by
  rintro ⟨a', _, _, hv', _⟩; exact hv hv'

/-! ## Dispatch of native intents -/

theorem xi_isSome_step {σ σ' : Sys V} (h : Inv σ) (hs : Step σ σ') {x : ExecId} (hx : (σ.xi x).isSome) :
    (σ'.xi x).isSome := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hx
  cases hs with
  | spawn p k a hp => rw [spawn_xi]; split <;> simp [hi]
  | control y nd j e c l hn hj _ _ _ =>
    by_cases eq : x = y
    · subst eq; simp [Sys.doControl, Sys.xi, upd]
    · simp [Sys.doControl, Sys.xi, upd, eq] at hi ⊢; simp [hi]
  | beginEnd y nd j o hn hj _ =>
    by_cases eq : x = y
    · subst eq; simp [Sys.doBeginEnd, Sys.xi, upd]
    · simp [Sys.doBeginEnd, Sys.xi, upd, eq] at hi ⊢; simp [hi]
  | finish y nd j o _ _ _ _ _ _ =>
    unfold Sys.doFinish; dsimp only
    rw [Sys.xi_recRes, xi_complete]
    by_cases eq : x = y
    · subst eq; simp [Sys.xi, upd]
    · simp [Sys.xi, upd, eq] at hi ⊢; simp [hi]
  | join n _ => simp [Sys.xi, upd] at hi ⊢; simp [hi]
  | grant => exact hx
  | kill p b _ _ _ => rw [close_xi, hi]; rfl
  | nativeEnd y j o _ _ _ => rw [close_xi, hi]; rfl
  | _ =>
    simp [Sys.doAsk, Sys.doFail, Sys.doSend, Sys.doGrant, Sys.doForward, Sys.doForwardQ, Sys.doResolve,
      Sys.doResolveQ, Sys.doEmit, Sys.doAdmit, Sys.doIgnore, Sys.doReflect, Sys.doObserve, Sys.doConsume,
      Sys.enq_eq, Sys.addOut_eq, xi_complete, hi]

theorem xi_isSome_reach {σ σ' : Sys V} (hr : Reach σ σ') (h : Inv σ) {x : ExecId} (hx : (σ.xi x).isSome) :
    (σ'.xi x).isSome := by
  induction hr with
  | refl => exact hx
  | tail hr' hs ih => exact xi_isSome_step (inv_reach hr' h) hs ih

/-- Every dispatched native execution exists in the store, created by a committed request with its intent. -/
def DispatchCommitted (c : CState V S D) : Prop := ∀ x, c.exec x > 0 → (c.store.sys.xi x).isSome

/-- **Dispatch only after commit.** In every reachable state, every native intent the provider executed belongs to an
    execution the store holds: its creation (with its recorded intent, `spawn_records_intent`) was committed first. -/
theorem dispatch_committed {P : Program V S D} {c : CState V S D} (hr : CReach P CState.init c) :
    DispatchCommitted c := by
  induction hr with
  | refl => intro x h; simp [CState.init] at h
  | tail hr' hs ih =>
    intro x hx
    have hi := (agent_global_validity (concurrent_refines hr')).inv
    cases hs with
    | dispatch y j hy _ _ _ =>
      simp only [upd] at hx; split at hx
      · next e => subst e; simp [hy]
      · exact ih x hx
    | commit c' i y v hc =>
      cases hc with
      | mk a' _ _ _ hcm =>
        exact xi_isSome_reach (agent_refines_execution (AgentStep.internal _ _ (Internal.commit y _ _ hcm))) hi (ih x hx)
    | store a' h => exact xi_isSome_reach (agent_refines_execution h) hi (ih x hx)
    | _ => exact ih x hx

/-- **At most once.** The provider executes each native intent at most once, however often dispatch is retried. -/
theorem dispatch_at_most_once {P : Program V S D} {c : CState V S D} (hr : CReach P CState.init c) (x : ExecId) :
    c.exec x ≤ 1 := by
  induction hr with
  | refl => simp [CState.init]
  | tail _ hs ih =>
    cases hs with
    | dispatch y _ _ _ _ h0 =>
      simp only [upd]; split
      · next e => subst e; omega
      · exact ih
    | commit c' i y v hc => cases hc; exact ih
    | _ => exact ih

/-- **A crash loses only evaluations.** -/
theorem crash_keeps_store {P : Program V S D} {c c' : CState V S D} (hs : CStep P c c')
    (hc : ∃ i, c' = { c with workers := upd c.workers i ⟨(c.workers i).ep, none⟩,
                              lease := if (c.lease.map (·.1)) = some i then none else c.lease }) :
    c'.store = c.store := by
  obtain ⟨i, rfl⟩ := hc; rfl

end Entelia.Model
