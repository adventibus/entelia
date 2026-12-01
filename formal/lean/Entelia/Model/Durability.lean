module

/-
  Durability and recovery over an abstract store (core.md §7, T6 — abstract-store recovery safety).

  * `Runtime = Persistent × Volatile`. The persistent part is the committed agent-system state, read back from the store
    after a crash. The volatile part is an evaluated but uncommitted proposal: which agent, at which commit revision,
    on which view (its whole context), with which result.
  * `Crash(p, v) = (p, ⊥)`: a crash loses exactly the volatile part.
  * A proposal commits only on the same revision and view it was evaluated on; every commit moves the revision on.
    The store's commit is atomic, so the persistent state moves only by whole agent-system steps.

  Claims:
  * `π(Traces_runtime) ⊆ Traces_agent ⊆ Traces_exec` (`runtime_refines`), so validity survives every crash;
  * a crash keeps the committed state and is idempotent;
  * a pending proposal is exactly `t` of the view it records, and it is what commits (`pending_commits_its_proposal`);
  * after any commit of an agent, every proposal evaluated before it is stale for ever (`stale_after_commit`) — also
    when the commit kept the context (a Send) or the context later returns to an old value (ABA);
  * re-evaluation after a crash proposes exactly what was lost, so a crash between evaluation and commit cannot be
    observed (`crash_transparent`).
  What a real distributed store adds (concurrency, fencing epochs, worker delivery) is T5 (TLA⁺), not proved here.
-/
public import Entelia.Model.Agent

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V S D : Type}

/-- An evaluated, uncommitted proposal: the agent, the revision and the view it was evaluated on, and the result. -/
structure Pending (V S D : Type) where
  x : ExecId
  rev : Nat
  view : View V S D
  prop : Ctx S D × List (Req V)

structure Runtime (V S D : Type) where
  pers : AState V S D
  vol : Option (Pending V S D)

namespace Runtime

def init : Runtime V S D := ⟨AState.init, none⟩

/-- The projection to the agent system: what the store holds. -/
def π (r : Runtime V S D) : AState V S D := r.pers

/-- A crash loses the volatile state. -/
def crash (r : Runtime V S D) : Runtime V S D := ⟨r.pers, none⟩

end Runtime

/-- The guard of committing a pending proposal: the same revision, the same view, and a valid commit. -/
def CommitsPending (P : Program V S D) (a : AState V S D) (pd : Pending V S D) (a' : AState V S D) : Prop :=
  pd.rev = a.rev pd.x ∧ a.view pd.x = some pd.view ∧ Commit P pd.x a a'

/-- Runtime steps. -/
inductive RStep (P : Program V S D) : Runtime V S D → Runtime V S D → Prop where
  /-- Evaluate an agent's transition on its current view; nothing is written. -/
  | eval (r : Runtime V S D) (x : ExecId) (v : View V S D) :
      r.pers.view x = some v → RStep P r ⟨r.pers, some ⟨x, r.pers.rev x, v, P.t v⟩⟩
  /-- Commit the pending proposal: one atomic store write. -/
  | commit (r : Runtime V S D) (pd : Pending V S D) (a' : AState V S D) :
      r.vol = some pd → CommitsPending P r.pers pd a' → RStep P r ⟨a', none⟩
  /-- Any other atomic agent-system step, committed by the store. A pending proposal is kept; its guard is checked when
      it commits. -/
  | atomic (r : Runtime V S D) (a' : AState V S D) : AgentStep P r.pers a' → RStep P r ⟨a', r.vol⟩
  /-- A crash. -/
  | crash (r : Runtime V S D) : RStep P r r.crash

inductive RReach (P : Program V S D) : Runtime V S D → Runtime V S D → Prop where
  | refl (r : Runtime V S D) : RReach P r r
  | tail {r1 r2 r3 : Runtime V S D} : RReach P r1 r2 → RStep P r2 r3 → RReach P r1 r3

/-! ## Crash -/

/-- **A crash keeps the committed state.** -/
theorem crash_preserves_committed_state (r : Runtime V S D) : r.crash.π = r.π := rfl

/-- **Recovery is idempotent**: crashing again changes nothing. -/
theorem recovery_idempotent (r : Runtime V S D) : r.crash.crash = r.crash := rfl

/-- **No lost intent**: everything committed is in the persistent state, which a crash does not touch; only an
    uncommitted proposal is lost. -/
theorem crash_loses_only_volatile (r : Runtime V S D) : r.crash.pers = r.pers ∧ r.crash.vol = none := ⟨rfl, rfl⟩

/-! ## Refinement and validity -/

/-- One runtime step is zero or one agent-system step on the projection. -/
theorem rstep_refines {P : Program V S D} {r r' : Runtime V S D} (hs : RStep P r r') :
    r'.π = r.π ∨ AgentStep P r.π r'.π := by
  cases hs with
  | eval => exact Or.inl rfl
  | commit pd a' _ hc => exact Or.inr (AgentStep.internal _ _ (Internal.commit pd.x _ _ hc.2.2))
  | atomic a' h => exact Or.inr h
  | crash => exact Or.inl rfl

/-- **T6, trace inclusion.** The persistent projection of every runtime run is an agent-system run (and so, by
    `agent_reach_refines`, an execution run). -/
theorem runtime_refines {P : Program V S D} {r r' : Runtime V S D} (hr : RReach P r r') : AReach P r.π r'.π := by
  induction hr with
  | refl => exact AReach.refl _
  | tail _ hs ih =>
    rcases rstep_refines hs with e | h
    · rw [e]; exact ih
    · exact AReach.tail ih h

/-- **Recovery preserves validity.** Every state the store holds, across any crashes, satisfies the global
    invariant. -/
theorem recovery_preserves_validity {P : Program V S D} {r : Runtime V S D} (hr : RReach P Runtime.init r) :
    GlobalInv r.π.α :=
  agent_global_validity (runtime_refines hr)

/-- **Recovery is safe.** The execution run under every state the store holds is safe. -/
theorem runtime_runs_safe {P : Program V S D} {r : Runtime V S D} (hr : RReach P Runtime.init r) :
    SafeRun Sys.init r.π.α :=
  agent_runs_safe (runtime_refines hr)

/-! ## Revisions and stale proposals -/

theorem AReach.rev_le {P : Program V S D} {a a' : AState V S D} (hr : AReach P a a') (y : ExecId) :
    a.rev y ≤ a'.rev y := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans ih (hs.rev_le y)

/-- **No duplicate commit.** After a commit of agent `x`, every proposal evaluated at or before that commit's revision is
    stale in every later state: its revision guard can never hold again. No assumption on the context: this covers a
    commit that kept the context (a Send) and a context that returns to an old value. -/
theorem stale_after_commit {P : Program V S D} {x : ExecId} {a a' a'' : AState V S D} (hc : Commit P x a a')
    (hr : AReach P a' a'') {pd : Pending V S D} (hx : pd.x = x) (hrev : pd.rev ≤ a.rev x) :
    ∀ a3, ¬ CommitsPending P a'' pd a3 := by
  rintro a3 ⟨h1, -, -⟩
  obtain ⟨-, -, -, -, h2⟩ := commit_atomic hc
  have := hr.rev_le x
  subst hx
  omega

/-- A pending proposal is well formed: it is `t` of the view it records, at a revision not ahead of the store. -/
def PendingWF (P : Program V S D) (r : Runtime V S D) : Prop :=
  ∀ pd, r.vol = some pd → pd.prop = P.t pd.view ∧ pd.rev ≤ r.pers.rev pd.x

theorem pendingWF_step {P : Program V S D} {r r' : Runtime V S D} (hs : RStep P r r') (hw : PendingWF P r) :
    PendingWF P r' := by
  intro pd hpd
  cases hs with
  | eval x v _ => cases hpd; exact ⟨rfl, Nat.le_refl _⟩
  | commit => cases hpd
  | atomic a' h => obtain ⟨h1, h2⟩ := hw pd hpd; exact ⟨h1, Nat.le_trans h2 (h.rev_le _)⟩
  | crash => cases hpd

theorem pendingWF_reach {P : Program V S D} {r : Runtime V S D} (hr : RReach P Runtime.init r) : PendingWF P r := by
  induction hr with
  | refl => intro pd h; cases h
  | tail _ hs ih => exact pendingWF_step hs ih

/-- **What commits is the stored proposal.** In every reachable runtime state, committing the pending proposal commits
    exactly its proposed context and applies exactly its requests. -/
theorem pending_commits_its_proposal {P : Program V S D} {r : Runtime V S D} (hr : RReach P Runtime.init r)
    {pd : Pending V S D} (hv : r.vol = some pd) {a' : AState V S D} (hc : CommitsPending P r.pers pd a') :
    a'.ctx pd.x = some pd.prop.1 ∧ r.pers.sys.applyReqs pd.x pd.prop.2 = some a'.sys := by
  obtain ⟨hp, -⟩ := pendingWF_reach hr pd hv
  obtain ⟨-, hview, hcm⟩ := hc
  obtain ⟨v, hv', h1, h2, -⟩ := commit_atomic hcm
  rw [hview] at hv'; cases hv'
  rw [hp]; exact ⟨h1, h2⟩

/-! ## Re-execution -/

/-- **Re-execution preserves identity.** After a crash, evaluating the same agent again records exactly the lost
    proposal: the same revision, view and requests (whose interaction ids come from the unchanged counters). -/
theorem reexecution_preserves_identity {P : Program V S D} {r : Runtime V S D} {x : ExecId} {v : View V S D}
    (hv : r.pers.view x = some v) :
    RStep P r ⟨r.pers, some ⟨x, r.pers.rev x, v, P.t v⟩⟩ ∧
      RStep P (⟨r.pers, some ⟨x, r.pers.rev x, v, P.t v⟩⟩ : Runtime V S D).crash
        ⟨r.pers, some ⟨x, r.pers.rev x, v, P.t v⟩⟩ :=
  ⟨RStep.eval r x v hv, RStep.eval _ x v hv⟩

/-- **A crash between evaluation and commit is invisible.** Evaluate, crash, re-evaluate, commit: the store ends
    exactly where evaluate, commit would have left it. -/
theorem crash_transparent {P : Program V S D} {r : Runtime V S D} {x : ExecId} {v : View V S D}
    {a' : AState V S D} (hv : r.pers.view x = some v) (hcm : Commit P x r.pers a') :
    let r1 : Runtime V S D := ⟨r.pers, some ⟨x, r.pers.rev x, v, P.t v⟩⟩
    RStep P r r1 ∧ RStep P r1 r1.crash ∧ RStep P r1.crash r1 ∧ RStep P r1 ⟨a', none⟩ :=
  ⟨RStep.eval r x v hv, RStep.crash _, RStep.eval _ x v hv, RStep.commit _ _ a' rfl ⟨rfl, hv, hcm⟩⟩

end Entelia.Model
