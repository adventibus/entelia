module

/-
  T5, durable refinement (core.md §7, §13), for every size.

  The store-backed, concurrent engine over the abstract store of Durability.lean:
  * the store holds the committed agent-system state;
  * engine workers (any number) take per-execution leases with epochs (no global lock); a worker evaluates an agent's transition on a snapshot
    (the agent and its view) and commits by compare-and-swap: only while it still holds the lease with its epoch, and
    only if the agent's commit revision and view are still the snapshot's (no ABA); otherwise it aborts. Writes that leave the view alone (a message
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

/-- An engine worker: its lease epoch, and the evaluation it is running (agent, commit revision, view). -/
structure Worker (V S D : Type) where
  ep : Nat
  job : Option (ExecId × Nat × View V S D)

/-- Leases are per execution: workers evaluate different agents in parallel, with no global lock. -/
structure CState (V S D : Type) where
  store : AState V S D
  lease : ExecId → Option (Nat × Nat)
  epoch : Nat
  workers : Nat → Worker V S D
  exec : ExecId → Nat

namespace CState

def init : CState V S D := ⟨AState.init, fun _ => none, 0, fun _ => ⟨0, none⟩, fun _ => 0⟩

/-- Worker `i` holds the lease of agent `x` with its epoch. -/
def Holds (c : CState V S D) (i : Nat) (x : ExecId) : Prop := c.lease x = some (i, (c.workers i).ep)

end CState

/-- A worker's commit (compare-and-swap): it holds the agent's lease with its epoch, and the agent's commit revision and
    view are still its snapshot's. -/
inductive CCommit (P : Program V S D) (c : CState V S D) (i : Nat) (x : ExecId) (r : Nat) (v : View V S D) :
    CState V S D → Prop where
  | mk (a' : AState V S D) :
      c.Holds i x → (c.workers i).job = some (x, r, v) → r = c.store.rev x → c.store.view x = some v →
      Commit P x c.store a' →
      CCommit P c i x r v { c with store := a', workers := upd c.workers i ⟨(c.workers i).ep, none⟩ }

/-- **M5 — a handler commit from a snapshot.** Worker `i` evaluated the declared handler for event `e` on the snapshot
    `(x, r, v)`. The commit is accepted only if `i` still holds `x`'s lease with its epoch, the revision and the view
    are unchanged, and the event is still queued at `x` (inside `Handle`). It is then exactly the atomic `Handle` step. -/
inductive CHCommit (P : Program V S D) (c : CState V S D) (i : Nat) (x : ExecId) (r : Nat) (v : View V S D)
    (e : Event V) : CState V S D → Prop where
  | mk (b : Box V) :
      c.Holds i x → (c.workers i).job = some (x, r, v) → r = c.store.rev x → c.store.view x = some v →
      isAgent c.store.sys x → P.declared e = true → P.accepts v e = true →
      c.store.sys.active (.exec x) = true → c.store.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message →
      ((P.h e v).s = v.ctx.s ∨ P.Rh v.ctx.s (P.h e v).s) →
      CHCommit P c i x r v e { c with store := ⟨c.store.sys.doAdmit (.exec x) e, upd c.store.ctx x (some (P.h e v)),
                                                 c.store.rev⟩,
                                      workers := upd c.workers i ⟨(c.workers i).ep, none⟩ }

/-- The concurrent engine's steps. -/
inductive CStep (P : Program V S D) : CState V S D → CState V S D → Prop where
  | acquire (c : CState V S D) (i : Nat) (x : ExecId) : c.lease x = none →
      CStep P c { c with lease := upd c.lease x (some (i, c.epoch + 1)), epoch := c.epoch + 1,
                         workers := upd c.workers i ⟨c.epoch + 1, none⟩ }
  | expire (c : CState V S D) (x : ExecId) : CStep P c { c with lease := upd c.lease x none }
  | crash (c : CState V S D) (i : Nat) :
      CStep P c { c with workers := upd c.workers i ⟨(c.workers i).ep, none⟩,
                         lease := fun y => if ((c.lease y).map (·.1)) = some i then none else c.lease y }
  | begin (c : CState V S D) (i : Nat) (x : ExecId) (v : View V S D) :
      c.Holds i x → (c.workers i).job = none → c.store.view x = some v →
      CStep P c { c with workers := upd c.workers i ⟨(c.workers i).ep, some (x, c.store.rev x, v)⟩ }
  | commit (c c' : CState V S D) (i : Nat) (x : ExecId) (r : Nat) (v : View V S D) :
      CCommit P c i x r v c' → CStep P c c'
  | hcommit (c c' : CState V S D) (i : Nat) (x : ExecId) (r : Nat) (v : View V S D) (e : Event V) :
      CHCommit P c i x r v e c' → CStep P c c'
  | abort (c : CState V S D) (i : Nat) (x : ExecId) (r : Nat) (v : View V S D) :
      (c.workers i).job = some (x, r, v) → (¬ c.Holds i x ∨ r ≠ c.store.rev x ∨ c.store.view x ≠ some v) →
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
  | commit c' i x r v hc => cases hc with
    | mk a' _ _ _ _ hcm => exact Or.inr (AgentStep.internal _ _ (Internal.commit x _ _ hcm))
  | store a' h => exact Or.inr h
  | hcommit c' i x r v e hc => cases hc with
    | mk b h1 _ _ hv ha hd hac hact hb he hk hr =>
      exact Or.inr (AgentStep.internal _ _ (Internal.handle x _ _ (Handle.mk _ v e b ha hv hd hac hact hb he hk hr)))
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

/-- **A commit applies exactly the evaluated proposal**: the agent's current view is the evaluated one. -/
theorem commit_is_evaluated {P : Program V S D} {c c' : CState V S D} {i : Nat} {x : ExecId} {r : Nat}
    {v : View V S D} (hc : CCommit P c i x r v c') :
    c'.store.ctx x = some (P.t v).1 ∧ c.store.sys.applyReqs x (P.t v).2 = some c'.store.sys := by
  cases hc with
  | mk a' _ _ _ hv hcm =>
    obtain ⟨v', hv', h1, h2, -⟩ := commit_atomic hcm
    rw [hv] at hv'; cases hv'
    exact ⟨h1, h2⟩

/-- **M5.** A committed handler result is the handler's evaluation on the snapshot it was computed from. -/
theorem handler_commit_is_evaluated {P : Program V S D} {c c' : CState V S D} {i : Nat} {x : ExecId} {r : Nat}
    {v : View V S D} {e : Event V} (hc : CHCommit P c i x r v e c') :
    c'.store.ctx x = some (P.h e v) ∧ c'.store.sys = c.store.sys.doAdmit (.exec x) e := by
  cases hc with
  | mk b _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨by simp [upd], rfl⟩

theorem CStep.rev_le {P : Program V S D} {c c' : CState V S D} (hs : CStep P c c') (y : ExecId) :
    c.store.rev y ≤ c'.store.rev y := by
  cases hs with
  | commit c' i x r v hc =>
    cases hc with
    | mk a' _ _ _ _ hcm => exact (AgentStep.internal _ _ (Internal.commit x _ _ hcm)).rev_le y
  | store a' h => exact h.rev_le y
  | hcommit c' i x r v e hc =>
    cases hc with
    | mk b _ _ _ hv ha hd hac hact hb he hk hr =>
      exact (AgentStep.internal _ _ (Internal.handle x _ _ (Handle.mk _ v e b ha hv hd hac hact hb he hk hr))).rev_le y
  | _ => exact Nat.le_refl _

theorem CReach.rev_le {P : Program V S D} {c c' : CState V S D} (hr : CReach P c c') (y : ExecId) :
    c.store.rev y ≤ c'.store.rev y := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans ih (hs.rev_le y)

/-- **No ABA in the concurrent engine.** After a commit of agent `x`, an evaluation snapshotted at or before that commit's
    revision never commits again — even if `x`'s view later returns to the snapshot's. -/
theorem concurrent_no_aba {P : Program V S D} {c c' c'' : CState V S D} {i j : Nat} {x : ExecId} {r r' : Nat}
    {v v' : View V S D} (hc : CCommit P c i x r v c') (hr : CReach P c' c'') (hold : r' ≤ c.store.rev x) :
    ∀ c3, ¬ CCommit P c'' j x r' v' c3 := by
  have h1 : c.store.rev x + 1 ≤ c'.store.rev x := by
    cases hc with
    | mk a' _ _ _ _ hcm => obtain ⟨-, -, -, -, h⟩ := commit_atomic hcm; simp only; omega
  have h2 := hr.rev_le x
  rintro c3 ⟨a3, _, _, hrev, _, _⟩
  omega

/-- **A changed view never commits.** -/
theorem stale_view_never_commits {P : Program V S D} {c c' : CState V S D} {i : Nat} {x : ExecId} {r : Nat}
    {v : View V S D} (hv : c.store.view x ≠ some v) : ¬ CCommit P c i x r v c' := by
  rintro ⟨a', _, _, _, hv', _⟩; exact hv hv'

/-! ## Independent agents do not conflict -/

/-- The parts of Σ an agent's view reads: its execution info, its references, its counter. -/
def ViewKeep (σ σ' : Sys V) (x : ExecId) : Prop :=
  σ'.xi x = σ.xi x ∧ (σ'.box (.exec x)).map (fun b => (b.pin, b.pout)) = (σ.box (.exec x)).map (fun b => (b.pin, b.pout)) ∧
    σ'.ctr (.exec x) = σ.ctr (.exec x) ∧ σ'.rightsOf x = σ.rightsOf x

theorem ViewKeep.trans {σ1 σ2 σ3 : Sys V} {x : ExecId} (h1 : ViewKeep σ1 σ2 x) (h2 : ViewKeep σ2 σ3 x) :
    ViewKeep σ1 σ3 x := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem vk_modBox (σ : Sys V) (p : Principal) (f : Box V → Box V) (x : ExecId)
    (hf : p = .exec x → ∀ b, (f b).pin = b.pin ∧ (f b).pout = b.pout) : ViewKeep σ (σ.modBox p f) x := by
  refine ⟨Sys.xi_modBox σ p f x, ?_, by simp, by simp [Sys.rightsOf]⟩
  rw [Sys.box_modBox]; split
  · next e => subst e; cases σ.box (.exec x) <;> simp [(hf rfl _).1, (hf rfl _).2]
  · rfl

theorem vk_complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (b : Option V) (x : ExecId) :
    ViewKeep σ (σ.complete u o s b) x := by
  unfold Sys.complete; split
  · rw [Sys.enq_eq]; exact vk_modBox σ _ _ x (fun _ _ => ⟨rfl, rfl⟩)
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A request of agent `y ≠ x` other than KILL leaves everything `x`'s view reads alone. -/
theorem applyReq_viewKeep {σ σ' : Sys V} (h : Inv σ) {y x : ExecId} (hxy : x ≠ y) (hx : (σ.xi x).isSome)
    {r : Req V} (hnk : ∀ b, r ≠ .kill b) (hnw : ∀ u, r ≠ .withdraw u) (hng : ∀ t rt, r ≠ .grant (.exec x) t rt)
    (hr : σ.applyReq y r = some σ') :
    ViewKeep σ σ' x := by
  have ne : Principal.exec x ≠ Principal.exec y := fun e => hxy (Principal.exec.inj e)
  have tickK : ∀ τ : Sys V, ViewKeep τ (τ.tick (.exec y)) x := fun τ => ⟨rfl, rfl, by simp [upd, ne], rfl⟩
  have outY : ∀ τ : Sys V, ∀ f : Box V → Box V, ViewKeep τ (τ.modBox (.exec y) f) x :=
    fun τ f => vk_modBox τ _ f x (fun e => absurd e.symm ne)
  have enqK : ∀ τ : Sys V, ∀ t e, ViewKeep τ (τ.enq t e) x := fun τ t e => by
    rw [Sys.enq_eq]; exact vk_modBox τ _ _ x (fun _ _ => ⟨rfl, rfl⟩)
  have failK : ViewKeep σ (σ.doFail (.exec y)) x := by
    unfold Sys.doFail; rw [Sys.addOut_eq]; exact ((outY σ _).trans (tickK _)).trans ⟨rfl, rfl, rfl, rfl⟩
  cases r with
  | ask t b =>
    simp only [Sys.applyReq] at hr; split at hr
    · cases hr; split
      · unfold Sys.doAsk; dsimp only; rw [Sys.addOut_eq]
        exact ((((outY σ _).trans (enqK _ _ _)).trans ⟨rfl, rfl, rfl, rfl⟩).trans (tickK _))
      · exact failK
    · cases hr
  | spawn k a =>
    simp only [Sys.applyReq] at hr; split at hr
    · next hp =>
      cases hr
      have hcn := spawn_child_none h hp
      have hne : x ≠ (Principal.exec y).child (σ.fresh (.exec y)).n := by
        intro e; rw [← e] at hcn; obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hx; simp [Sys.xi, hcn] at hi
      have hcp : Principal.exec ((Principal.exec y).child (σ.fresh (.exec y)).n) ≠ .exec y := by
        intro e; rw [e] at hcn; have := node_isSome_of_active hp; rw [hcn] at this; cases this
      refine ⟨by rw [spawn_xi]; simp [hne], ?_, by unfold Sys.doSpawn; simp [Sys.addOut_eq, upd, ne], ?_⟩
      · rw [spawn_box σ _ k a hcp, if_neg (fun e => hne (Principal.exec.inj e)), if_neg ne]
      · unfold Sys.doSpawn; simp [Sys.addOut_eq, Sys.rightsOf, List.filterMap_append, Ne.symm hne]
    · cases hr
  | send t k b r =>
    simp only [Sys.applyReq] at hr; split at hr
    · cases hr; split
      · unfold Sys.doSend; dsimp only; exact (((enqK _ _ _).trans ⟨rfl, rfl, rfl, rfl⟩).trans (tickK _)).trans ⟨rfl, rfl, rfl, rfl⟩
      · exact failK
    · cases hr
  | grant q t r =>
    simp only [Sys.applyReq] at hr; split at hr
    · cases hr
      have hq : q ≠ .exec x := fun e => hng t r (by rw [e])
      exact ViewKeep.trans (ViewKeep.trans (σ2 := { σ with grants := σ.grants ++ [(q, t, r)] })
        ⟨rfl, rfl, rfl, by simp [Sys.rightsOf, List.filterMap_append, hq]⟩ (tickK _)) ⟨rfl, rfl, rfl, rfl⟩
    · cases hr
  | forward u t =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; split
        · unfold Sys.doForward; dsimp only
          exact ((((outY σ _).trans (enqK _ _ _)).trans ⟨rfl, rfl, rfl, rfl⟩).trans (tickK _)).trans ⟨rfl, rfl, rfl, rfl⟩
        · exact failK
      · cases hr
    · cases hr
  | resolve u o b =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; unfold Sys.doResolve; dsimp only
        exact ((((outY σ _).trans (vk_complete _ _ _ _ _ _)).trans (tickK _)).trans ⟨rfl, rfl, rfl, rfl⟩).trans
          ⟨rfl, rfl, rfl, rfl⟩
      · cases hr
    · cases hr
  | emit u b =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; unfold Sys.doEmit; dsimp only
        exact (((enqK _ _ _).trans ⟨rfl, rfl, rfl, rfl⟩).trans (tickK _)).trans ⟨rfl, rfl, rfl, rfl⟩
      · cases hr
    · cases hr
  | consume u =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; unfold Sys.doConsume; exact (outY σ _).trans ⟨rfl, rfl, rfl, rfl⟩
      · cases hr
    · cases hr
  | kill b => exact absurd rfl (hnk b)
  | withdraw u => exact absurd rfl (hnw u)
  | beginEnd o =>
    simp only [Sys.applyReq] at hr; split at hr
    · next nd hn =>
      split at hr
      · split at hr
        · cases hr
          refine ⟨by simp [Sys.doBeginEnd, Sys.xi, upd, hxy], ?_, rfl, rfl⟩
          simp [Sys.doBeginEnd, Sys.box, upd, ne]
        · cases hr
      · cases hr
    · cases hr

theorem applyReqs_viewKeep {σ σ' : Sys V} (h : Inv σ) {y x : ExecId} (hxy : x ≠ y) (hx : (σ.xi x).isSome)
    {rs : List (Req V)} (hnk : ∀ b, Req.kill b ∉ rs) (hnw : ∀ u, Req.withdraw u ∉ rs)
    (hng : ∀ t rt, Req.grant (.exec x) t rt ∉ rs) (hr : σ.applyReqs y rs = some σ') : ViewKeep σ σ' x := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqs] at hr; subst hr; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
    simp only [Sys.applyReqs, Option.bind_eq_some_iff] at hr
    obtain ⟨σ1, h1, h2⟩ := hr
    have k1 := applyReq_viewKeep h hxy hx (fun b e => hnk b (e ▸ List.mem_cons_self ..))
      (fun u e => hnw u (e ▸ List.mem_cons_self ..)) (fun t rt e => hng t rt (e ▸ List.mem_cons_self ..)) h1
    have hi1 : Inv σ1 := (applyReq_actor h1).elim (fun hs => inv_step h hs.step) (fun e => e ▸ h)
    have hx1 : (σ1.xi x).isSome := by rw [k1.1]; exact hx
    exact k1.trans (ih hi1 hx1 (fun b hb => hnk b (List.mem_cons_of_mem _ hb))
      (fun u hu => hnw u (List.mem_cons_of_mem _ hu)) (fun t rt hu => hng t rt (List.mem_cons_of_mem _ hu)) h2)

/-- **Independent agents do not conflict.** A commit of agent `y ≠ x` whose batch has no KILL and no withdrawal (M21;
    withdrawing a question `x` holds changes `x`'s view) and no grant to `x` (M4: SendRefs are in the view) leaves
    `x`'s view
    unchanged, so it never invalidates an evaluation of `x` in progress: agents evaluate and commit in parallel, under
    their own leases, without a global lock. -/
theorem independent_commit_keeps_view {P : Program V S D} {a a' : AState V S D} (h : Inv a.sys) {x y : ExecId}
    (hxy : x ≠ y) (hx : (a.sys.xi x).isSome) (hc : Commit P y a a') (hnk : ∀ w, a.view y = some w → ∀ b, Req.kill b ∉ (P.t w).2)
    (hnw : ∀ w, a.view y = some w → ∀ u, Req.withdraw u ∉ (P.t w).2)
    (hng : ∀ w, a.view y = some w → ∀ t rt, Req.grant (.exec x) t rt ∉ (P.t w).2) :
    a'.view x = a.view x := by
  obtain ⟨w, hw, -, hr, -⟩ := commit_atomic hc
  obtain ⟨hctx, -⟩ := commit_other hc hxy
  unfold AState.view; rw [hctx]
  cases hcx : a.ctx x with
  | none => rfl
  | some cx =>
    simp only [Option.bind_some]
    have k := applyReqs_viewKeep h hxy hx (hnk w hw) (hnw w hw) (hng w hw) hr
    exact view_queue_independent cx k.1 k.2.1 k.2.2.1 k.2.2.2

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
  | finish y nd j o vF _ _ _ _ _ _ =>
    unfold Sys.doFinish; dsimp only
    rw [Sys.xi_recRes, xi_complete]
    by_cases eq : x = y
    · subst eq; simp [Sys.xi, upd]
    · simp [Sys.xi, upd, eq] at hi ⊢; simp [hi]
  | join n _ => simp [Sys.xi, upd] at hi ⊢; simp [hi]
  | grant => exact hx
  | kill p b _ _ _ => rw [close_xi, hi]; rfl
  | nativeEnd y j o vF _ _ _ => rw [close_xi, hi]; rfl
  | _ =>
    simp [Sys.doAsk, Sys.doFail, Sys.doSend, Sys.doGrant, Sys.doForward, Sys.doForwardQ, Sys.doResolve,
      Sys.doResolveQ, Sys.doWithdraw, Sys.doWithdrawQ, Sys.doEmit, Sys.doAdmit, Sys.doIgnore, Sys.doReflect, Sys.doObserve, Sys.doConsume,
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
    | commit c' i y r v hc =>
      cases hc with
      | mk a' _ _ _ _ hcm =>
        exact xi_isSome_reach (agent_refines_execution (AgentStep.internal _ _ (Internal.commit y _ _ hcm))) hi (ih x hx)
    | store a' h => exact xi_isSome_reach (agent_refines_execution h) hi (ih x hx)
    | hcommit c' i y r v e hc =>
      cases hc with
      | mk b _ _ _ hv ha hd hac hact hb he hk hr =>
        exact xi_isSome_reach (agent_refines_execution (AgentStep.internal _ _
          (Internal.handle y _ _ (Handle.mk _ v e b ha hv hd hac hact hb he hk hr)))) hi (ih x hx)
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
    | commit c' i y r v hc => cases hc; exact ih
    | hcommit c' i y r v e hc => cases hc; exact ih
    | _ => exact ih

/-- **A crash loses only evaluations.** -/
theorem crash_keeps_store {P : Program V S D} {c c' : CState V S D} (hs : CStep P c c')
    (hc : ∃ i, c' = { c with workers := upd c.workers i ⟨(c.workers i).ep, none⟩,
                              lease := fun y => if ((c.lease y).map (·.1)) = some i then none else c.lease y }) :
    c'.store = c.store := by
  obtain ⟨i, rfl⟩ := hc; rfl

end Entelia.Model
