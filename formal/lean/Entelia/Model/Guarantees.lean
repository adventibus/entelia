module

/-
  Guarantees about steps and runs (core.md §5–§7), proved from the rules and the invariant:
  * finality: an ended execution stays ended, with its outcome;
  * an ended execution requests nothing;
  * a finished interaction never reopens;
  * KILL ends every execution of the subtree;
  * children never outlive their parent; an open execution holds its creation ref;
  * authority: every grant comes from a holder of the right (delegation attenuates).
-/
public import Entelia.Model.GlobalValidity

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Entelia.Model

variable {V : Type} {σ σ' : Sys V}

/-! ## Completion leaves execution info, counters and grants alone -/

theorem complete_fin_mono {τ : Sys V} {w : IxId} (hw : w ∈ τ.fin) (u : IxId) (o : Outcome) (s : Principal)
    (body : Option V) : w ∈ (τ.complete u o s body).fin := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq, hw]

@[simp] theorem xi_complete (τ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) (x : ExecId) :
    (τ.complete u o s body).xi x = τ.xi x := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq]

@[simp] theorem ctr_complete (τ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    (τ.complete u o s body).ctr = τ.ctr := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq]

@[simp] theorem grants_complete (τ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    (τ.complete u o s body).grants = τ.grants := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq]

/-! ## Finished interactions never reopen -/

/-- The record of finished interactions only grows. -/
theorem fin_mono (hs : Step σ σ') {u : IxId} (hu : u ∈ σ.fin) : u ∈ σ'.fin := by
  cases hs with
  | join => exact hu
  | spawn => unfold Sys.doSpawn; simp [Sys.addOut_eq]; exact hu
  | ask => unfold Sys.doAsk; simp [Sys.enq_eq, Sys.addOut_eq]; exact hu
  | askFail => unfold Sys.doFail; simp [Sys.addOut_eq]; exact hu
  | send => unfold Sys.doSend; simp [Sys.enq_eq]; exact Or.inl hu
  | sendFail => unfold Sys.doFail; simp [Sys.addOut_eq]; exact hu
  | grant => unfold Sys.doGrant; simp; exact Or.inl hu
  | forward => unfold Sys.doForward; simp [Sys.enq_eq]; exact Or.inl hu
  | forwardFail => unfold Sys.doFail; simp [Sys.addOut_eq]; exact hu
  | forwardQ => unfold Sys.doForwardQ; simp [Sys.enq_eq]; exact Or.inl hu
  | resolve =>
    unfold Sys.doResolve; simp only [Sys.fin_markFin, Sys.fin_tick]
    exact List.mem_append_left _ (complete_fin_mono (by simpa using hu) _ _ _ _)
  | resolveQ =>
    unfold Sys.doResolveQ; simp only [Sys.fin_markFin, Sys.fin_tick]
    exact List.mem_append_left _ (complete_fin_mono (by simpa using hu) _ _ _ _)
  | withdraw =>
    unfold Sys.doWithdraw; simp only [Sys.fin_markFin, Sys.fin_tick]
    exact List.mem_append_left _ (complete_fin_mono (by simpa using hu) _ _ _ _)
  | withdrawQ =>
    unfold Sys.doWithdrawQ; simp only [Sys.fin_markFin, Sys.fin_tick]
    exact List.mem_append_left _ (complete_fin_mono (by simpa using hu) _ _ _ _)
  | emit => unfold Sys.doEmit; simp [Sys.enq_eq]; exact Or.inl hu
  | admit => unfold Sys.doAdmit; simp; exact hu
  | ignore => unfold Sys.doIgnore; simp; exact hu
  | reflect => unfold Sys.doReflect; simp; exact hu
  | observe => unfold Sys.doObserve; simp; exact hu
  | consume => unfold Sys.doConsume; simp; exact Or.inl hu
  | control => exact hu
  | beginEnd => exact hu
  | finish => unfold Sys.doFinish; dsimp only; apply complete_fin_mono; exact hu
  | kill => simp; exact Or.inl hu
  | nativeEnd => simp; exact Or.inl hu

/-- **A finished interaction never reopens**: once finished, it is finished in every later state, and (by
    conservation) it is nowhere else. -/
theorem resolved_never_reopens {σ₀ σ σ' : Sys V} (h0 : Reach Sys.init σ₀) (h1 : Reach σ₀ σ) (h2 : Reach σ σ')
    {u : IxId} (hu : u ∈ σ.fin) : u ∈ σ'.fin ∧ ∀ L, At σ' u L → L = .fin := by
  have hf : u ∈ σ'.fin := by
    induction h2 with
    | refl => exact hu
    | tail _ hs ih => exact fin_mono hs ih
  have hinv : Inv σ' := inv_reach h2 (inv_reach h1 (structural_validity h0))
  exact ⟨hf, fun L hL => hinv.cons.uniq u L .fin hL hf⟩

/-! ## Children never outlive their parent -/

/-- An open execution holds its creation ref, so its requester's EffectRef for it is live. -/
theorem creation_ref_held (h : Inv σ) {x : ExecId} {i : XInfo} (hx : σ.xi x = some i)
    (he : i.life.isEnded = false) : At σ x.creation (.own x) ∧ Live σ x.creation :=
  have ho : At σ x.creation (.own x) := ⟨i, hx, h.shape.open_ x i hx he, rfl⟩
  ⟨ho, (h.cons.live _).mpr ⟨_, ho, trivial⟩⟩

/-- **Children never outlive their parent.** The parent of an open execution is not ended. -/
theorem parent_open (h : Inv σ) {x y : ExecId} {i : XInfo} (hx : σ.xi x = some i) (he : i.life.isEnded = false)
    (hp : x.parent = .exec y) : ∃ j, σ.xi y = some j ∧ j.life.isEnded = false := by
  obtain ⟨-, hl⟩ := creation_ref_held h hx he
  have hr := h.live_receives hl
  rw [ExecId.creation_owner, hp] at hr
  unfold Sys.receives at hr
  cases hn : σ.node (.exec y) with
  | none => rw [hn] at hr; cases hr
  | some nd =>
    rw [hn] at hr; simp only at hr
    cases hxn : nd.x with
    | none => exact absurd hxn (Option.isSome_iff_ne_none.mp (h.shape.exec y nd hn).1)
    | some j => rw [hxn] at hr; exact ⟨j, by simp [Sys.xi, hn, hxn], by simpa using hr⟩

/-! ## KILL ends the subtree -/

/-- **KILL closes the subtree.** After closing `b`'s subtree, every execution of it is ended. -/
theorem close_ends_subtree (b : ExecId) (o : Outcome) {x : ExecId} {i : XInfo} (hx : σ.xi x = some i)
    (hsub : x.user = b.user ∧ b.path <+: x.path) :
    ∃ j, (σ.closeSubtree b o vb).xi x = some j ∧ j.life.isEnded = true := by
  rw [close_xi, hx]
  simp only [Option.map_some, Option.some.injEq, exists_eq_left']
  by_cases hs : σ.inSub b x = true
  · rw [if_pos hs]; rfl
  · rw [if_neg hs]
    simp only [Sys.inSub, hx, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hs
    cases he : i.life.isEnded with
    | true => rfl
    | false => exact absurd ⟨⟨hsub.1, hsub.2⟩, by simp [he]⟩ hs

/-! ## Finality and ended executions -/

/-- **Finality.** An ended execution stays ended with the same outcome, for one step. -/
theorem ended_final (h : Inv σ) (hs : Step σ σ') {x : ExecId} {i : XInfo} (hx : σ.xi x = some i)
    {o : Outcome} (he : i.life = .ended o) : ∃ j, σ'.xi x = some j ∧ j.life = .ended o := by
  have hend : i.life.isEnded = true := by rw [he]; rfl
  have hnr : σ.receives (.exec x) = false := by
    unfold Sys.receives; unfold Sys.xi at hx
    cases hn : σ.node (.exec x) with
    | none => simp [hn] at hx
    | some nd => rw [hn] at hx; simp at hx; simp [hx, hend]
  have same : σ'.xi x = σ.xi x → ∃ j, σ'.xi x = some j ∧ j.life = .ended o := fun e => ⟨i, by rw [e, hx], he⟩
  cases hs with
  | join => exact same (by simp [Sys.xi, upd])
  | spawn p k a hp =>
    apply same; rw [spawn_xi]; split
    · next e =>
      exfalso
      have hcn : σ.xi x = none := by
        have hpn := node_isSome_of_active hp
        have hpath : ∀ y, p = .exec y → y.path ≠ [] := by
          intro y hy; subst hy
          obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hpn
          exact (h.shape.exec y nd hnd).2.1
        cases hc : σ.node (.exec x) with
        | none => simp [Sys.xi, hc]
        | some nd =>
          exfalso
          have := (h.shape.exec x nd hc).2.2.1
          rw [e, child_creation p _ hpath] at this
          exact fresh_unborn p this
      rw [hcn] at hx; cases hx
    · rfl
  | ask => exact same (by unfold Sys.doAsk; simp [Sys.enq_eq, Sys.addOut_eq])
  | askFail => exact same (by unfold Sys.doFail; simp [Sys.addOut_eq])
  | send => exact same (by unfold Sys.doSend; simp [Sys.enq_eq])
  | sendFail => exact same (by unfold Sys.doFail; simp [Sys.addOut_eq])
  | grant => exact same rfl
  | forward => exact same (by unfold Sys.doForward; simp [Sys.enq_eq])
  | forwardFail => exact same (by unfold Sys.doFail; simp [Sys.addOut_eq])
  | forwardQ => exact same (by unfold Sys.doForwardQ; simp [Sys.enq_eq])
  | resolve => exact same (by unfold Sys.doResolve; simp)
  | resolveQ => exact same (by unfold Sys.doResolveQ; simp)
  | withdraw => exact same (by unfold Sys.doWithdraw; simp)
  | withdrawQ => exact same (by unfold Sys.doWithdrawQ; simp)
  | emit => exact same (by unfold Sys.doEmit; simp [Sys.enq_eq])
  | admit => exact same (by unfold Sys.doAdmit; simp)
  | ignore => exact same (by unfold Sys.doIgnore; simp)
  | reflect => exact same (by unfold Sys.doReflect; simp)
  | observe => exact same (by unfold Sys.doObserve; simp)
  | consume => exact same (by unfold Sys.doConsume; simp)
  | control y nd j e c l hn hj _ _ hl =>
    by_cases hxy : x = y
    · subst hxy
      have : j = i := by simp [Sys.xi, hn, hj] at hx; exact hx
      subst this; rw [he] at hl; cases c <;> simp [Control.apply] at hl
    · exact same (by simp [Sys.doControl, Sys.xi, upd, hxy])
  | beginEnd y nd j o' hn hj hl =>
    by_cases hxy : x = y
    · subst hxy
      have : j = i := by simp [Sys.xi, hn, hj] at hx; exact hx
      subst this; rw [he] at hl; cases hl
    · exact same (by simp [Sys.doBeginEnd, Sys.xi, upd, hxy])
  | finish y nd j o' vF hn hj hl =>
    by_cases hxy : x = y
    · subst hxy
      have : j = i := by simp [Sys.xi, hn, hj] at hx; exact hx
      subst this; rw [he] at hl; cases hl
    · apply same
      unfold Sys.doFinish; dsimp only
      rw [Sys.xi_recRes, xi_complete]; simp [Sys.xi, upd, hxy]
  | kill p b _ _ _ =>
    refine ⟨_, by rw [close_xi, hx]; rfl, ?_⟩
    have : σ.inSub b x = false := by simp [Sys.inSub, hx, hend]
    simp [this, he]
  | nativeEnd y j o' vF _ _ _ =>
    refine ⟨_, by rw [close_xi, hx]; rfl, ?_⟩
    have : σ.inSub y x = false := by simp [Sys.inSub, hx, hend]
    simp [this, he]

/-- **An ended execution requests nothing**: its interaction counter never moves again. -/
theorem ended_requests_nothing (h : Inv σ) (hs : Step σ σ') {x : ExecId} {i : XInfo} (hx : σ.xi x = some i)
    (he : i.life.isEnded = true) : σ'.ctr (.exec x) = σ.ctr (.exec x) := by
  have hnr : σ.receives (.exec x) = false := by
    unfold Sys.receives; unfold Sys.xi at hx
    cases hn : σ.node (.exec x) with
    | none => simp [hn] at hx
    | some nd => rw [hn] at hx; simp at hx; simp [hx, he]
  have hna : σ.active (.exec x) = false := by
    cases ha : σ.active (.exec x)
    · rfl
    · rw [receives_of_active ha] at hnr; cases hnr
  have tick_ne : ∀ (τ : Sys V) (p : Principal), p ≠ .exec x → (τ.tick p).ctr (.exec x) = τ.ctr (.exec x) := by
    intro τ p hp; simp [upd, Ne.symm hp]
  have ne_of_recv : ∀ p, σ.receives p = true → p ≠ .exec x := fun p hp e => by rw [e, hnr] at hp; cases hp
  have ne_of_act : ∀ p, σ.active p = true → p ≠ .exec x := fun p hp e => by rw [e, hna] at hp; cases hp
  cases hs with
  | join => rfl
  | spawn p k a hp => unfold Sys.doSpawn; simp [Sys.addOut_eq, upd, Ne.symm (ne_of_act p hp)]
  | ask p t b hp => unfold Sys.doAsk; simp [Sys.enq_eq, Sys.addOut_eq, upd, Ne.symm (ne_of_act p hp)]
  | askFail p t hp => unfold Sys.doFail; simp [Sys.addOut_eq, upd, Ne.symm (ne_of_act p hp)]
  | send p t k b r _ hp => unfold Sys.doSend; simp [Sys.enq_eq, upd, Ne.symm (ne_of_act p hp)]
  | sendFail p t r hp => unfold Sys.doFail; simp [Sys.addOut_eq, upd, Ne.symm (ne_of_act p hp)]
  | grant p q t r hp => unfold Sys.doGrant; simp [upd, Ne.symm (ne_of_recv p hp)]
  | forward p u t b hp => unfold Sys.doForward; simp [Sys.enq_eq, upd, Ne.symm (ne_of_recv p hp)]
  | forwardFail p u t b hp => unfold Sys.doFail; simp [Sys.addOut_eq, upd, Ne.symm (ne_of_recv p hp)]
  | forwardQ p e u t b hp => unfold Sys.doForwardQ; simp [Sys.enq_eq, upd, Ne.symm (ne_of_recv p hp)]
  | resolve p u o body b hp =>
    unfold Sys.doResolve; simp [upd, Ne.symm (ne_of_recv p hp)]
  | resolveQ p e u o b hp =>
    unfold Sys.doResolveQ; simp [upd, Ne.symm (ne_of_recv p hp)]
  | withdraw p q u b hp =>
    unfold Sys.doWithdraw; simp [upd, Ne.symm (ne_of_recv p hp)]
  | withdrawQ p q e u b hp =>
    unfold Sys.doWithdrawQ; simp [upd, Ne.symm (ne_of_recv p hp)]
  | emit p u body b hp => unfold Sys.doEmit; simp [Sys.enq_eq, upd, Ne.symm (ne_of_recv p hp)]
  | admit => unfold Sys.doAdmit; simp
  | ignore => unfold Sys.doIgnore; simp
  | reflect => unfold Sys.doReflect; simp
  | observe => unfold Sys.doObserve; simp
  | consume => unfold Sys.doConsume; simp
  | control => rfl
  | beginEnd => rfl
  | finish => unfold Sys.doFinish; simp
  | kill => rfl
  | nativeEnd => rfl

/-! ## Authority: delegation attenuates -/

/-- **Delegation attenuates.** Every SendRef in the new state was already there, or was granted by a principal that
    held that very right, or is the message right a new execution gets to its requester. -/
theorem grants_authorized (hs : Step σ σ') {g : Principal × Principal × Right} (hg : g ∈ σ'.grants) :
    g ∈ σ.grants ∨ (∃ p, σ.receives p = true ∧ σ.can p g.2.1 g.2.2 = true) ∨
      (∃ p k a, σ.active p = true ∧ g = (.exec (p.child (σ.fresh p).n), p, .msg) ∧ σ' = σ.doSpawn p k a) := by
  cases hs with
  | spawn p k a hp =>
    unfold Sys.doSpawn at hg; simp [Sys.addOut_eq] at hg
    rcases hg with hg | hg
    · exact Or.inl hg
    · exact Or.inr (Or.inr ⟨p, k, a, hp, by rw [hg], rfl⟩)
  | grant p q t r hp hc =>
    simp [Sys.doGrant] at hg
    rcases hg with hg | hg
    · exact Or.inl hg
    · subst hg; exact Or.inr (Or.inl ⟨p, hp, hc⟩)
  | join => exact Or.inl hg
  | ask => unfold Sys.doAsk at hg; simp [Sys.enq_eq, Sys.addOut_eq] at hg; exact Or.inl hg
  | askFail => unfold Sys.doFail at hg; simp [Sys.addOut_eq] at hg; exact Or.inl hg
  | send => unfold Sys.doSend at hg; simp [Sys.enq_eq] at hg; exact Or.inl hg
  | sendFail => unfold Sys.doFail at hg; simp [Sys.addOut_eq] at hg; exact Or.inl hg
  | forward => unfold Sys.doForward at hg; simp [Sys.enq_eq] at hg; exact Or.inl hg
  | forwardFail => unfold Sys.doFail at hg; simp [Sys.addOut_eq] at hg; exact Or.inl hg
  | forwardQ => unfold Sys.doForwardQ at hg; simp [Sys.enq_eq] at hg; exact Or.inl hg
  | resolve => unfold Sys.doResolve at hg; simp at hg; exact Or.inl hg
  | resolveQ => unfold Sys.doResolveQ at hg; simp at hg; exact Or.inl hg
  | withdraw => unfold Sys.doWithdraw at hg; simp at hg; exact Or.inl hg
  | withdrawQ => unfold Sys.doWithdrawQ at hg; simp at hg; exact Or.inl hg
  | emit => unfold Sys.doEmit at hg; simp [Sys.enq_eq] at hg; exact Or.inl hg
  | admit => unfold Sys.doAdmit at hg; simp at hg; exact Or.inl hg
  | ignore => unfold Sys.doIgnore at hg; simp at hg; exact Or.inl hg
  | reflect => unfold Sys.doReflect at hg; simp at hg; exact Or.inl hg
  | observe => unfold Sys.doObserve at hg; simp at hg; exact Or.inl hg
  | consume => unfold Sys.doConsume at hg; simp at hg; exact Or.inl hg
  | control => exact Or.inl hg
  | beginEnd => exact Or.inl hg
  | finish => unfold Sys.doFinish at hg; simp at hg; exact Or.inl hg
  | kill => exact Or.inl hg
  | nativeEnd => exact Or.inl hg

end Entelia.Model
