module

/-
  Durability and recovery over an abstract store (core.md §7, T6).

  * `Runtime = Persistent × Volatile`. The persistent part is the committed agent-system state, read back from the store
    after a crash. The volatile part is an evaluated but uncommitted proposal (which agent, on which context, with which
    result).
  * `Crash(p, v) = (p, ⊥)`: a crash loses exactly the volatile part.
  * A proposal commits only if it was evaluated on the agent's current context. The store's commit is atomic, so the
    persistent state only ever moves by whole agent-system steps.

  Claims:
  * `π(Traces_runtime) ⊆ Traces_agent ⊆ Traces_exec` (`runtime_refines`), so validity survives every crash
    (`recovery_preserves_validity`);
  * a crash keeps the committed state and is idempotent;
  * re-evaluation after a crash proposes exactly what was lost, with the same request identities, so a crash between
    evaluation and commit cannot be observed (`crash_transparent`);
  * a stale proposal is never committed (`stale_proposal_rejected`).
-/
public import Entelia.Model.Agent

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V S D : Type}

/-- An evaluated, uncommitted proposal. -/
structure Pending (V S D : Type) where
  x : ExecId
  c : Ctx S D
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

/-- Runtime steps. -/
inductive RStep (P : Program V S D) : Runtime V S D → Runtime V S D → Prop where
  /-- Evaluate an agent's transition on its current context; nothing is written. -/
  | eval (r : Runtime V S D) (x : ExecId) (c : Ctx S D) :
      r.pers.ctx x = some c → RStep P r ⟨r.pers, some ⟨x, c, P.t c⟩⟩
  /-- Commit the pending proposal, if it was evaluated on the current context: one atomic store write. -/
  | commit (r : Runtime V S D) (pd : Pending V S D) (a' : AState V S D) :
      r.vol = some pd → r.pers.ctx pd.x = some pd.c → Commit P pd.x r.pers a' → RStep P r ⟨a', none⟩
  /-- Any other atomic agent-system step, committed by the store. A pending proposal is kept; it is checked against
      the current context when it commits. -/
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

/-- **No lost intent**: everything committed (contexts, requests, their pairs) is in the persistent state, which a
    crash does not touch; only an uncommitted proposal is lost. -/
theorem crash_loses_only_volatile (r : Runtime V S D) : r.crash.pers = r.pers ∧ r.crash.vol = none := ⟨rfl, rfl⟩

/-! ## Refinement and validity -/

/-- One runtime step is zero or one agent-system step on the projection. -/
theorem rstep_refines {P : Program V S D} {r r' : Runtime V S D} (hs : RStep P r r') :
    r'.π = r.π ∨ AgentStep P r.π r'.π := by
  cases hs with
  | eval => exact Or.inl rfl
  | commit pd a' _ _ hc => exact Or.inr (AgentStep.commit pd.x _ _ hc)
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

/-! ## Re-execution -/

/-- **Re-execution preserves identity.** After a crash, evaluating the same agent proposes exactly the lost proposal:
    the same context, the same requests (whose interaction ids come from the unchanged persistent counters). -/
theorem reexecution_preserves_identity {P : Program V S D} {r r1 r2 : Runtime V S D} {x : ExecId} {c : Ctx S D}
    (hc : r.pers.ctx x = some c) (h1 : RStep P r r1) (he1 : r1 = ⟨r.pers, some ⟨x, c, P.t c⟩⟩)
    (h2 : RStep P r1.crash r2) (he2 : ∃ c', r2 = ⟨r1.crash.pers, some ⟨x, c', P.t c'⟩⟩) :
    r2 = r1 := by
  obtain ⟨c', rfl⟩ := he2
  subst he1
  cases h2 with
  | eval _ c'' hc'' =>
    simp only [Runtime.crash] at hc''
    rw [hc] at hc''; cases hc''
    rfl

/-- **A crash between evaluation and commit is invisible.** Evaluate, crash, re-evaluate, commit: the store ends
    exactly where evaluate, commit would have left it. -/
theorem crash_transparent {P : Program V S D} {r : Runtime V S D} {x : ExecId} {c : Ctx S D} {a' : AState V S D}
    (hc : r.pers.ctx x = some c) (hcm : Commit P x r.pers a') :
    let r1 : Runtime V S D := ⟨r.pers, some ⟨x, c, P.t c⟩⟩
    RStep P r r1 ∧ RStep P r1 r1.crash ∧ RStep P r1.crash r1 ∧ RStep P r1 ⟨a', none⟩ :=
  ⟨RStep.eval r x c hc, RStep.crash _, RStep.eval _ x c hc, RStep.commit _ ⟨x, c, P.t c⟩ a' rfl hc hcm⟩

/-- **No duplicate commit.** A commit clears the pending proposal (`RStep.commit` leaves no volatile state), and after a
    commit that changes the agent's context the old proposal no longer matches the current context, so it can never
    be committed a second time. -/
theorem stale_proposal_rejected {P : Program V S D} {a a' : AState V S D} {x : ExecId} {c : Ctx S D}
    (hcm : Commit P x a a') (hc : a.ctx x = some c) (hchg : (P.t c).1 ≠ c) : a'.ctx x ≠ some c := by
  obtain ⟨c0, hc0, h1, -⟩ := commit_atomic hcm
  rw [hc] at hc0; cases hc0
  rw [h1]; intro e; exact hchg (Option.some.inj e)

end Entelia.Model
