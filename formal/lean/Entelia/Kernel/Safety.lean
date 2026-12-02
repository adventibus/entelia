module

public import Entelia.Kernel.Preservation

/-!
  Entelia 0.0.2 — Phase E Safety, Engine Trust Boundary, Provider Refinement,
  Expressiveness Witnesses (`S10`), and 5-Stage Progress / Weak-Fairness Liveness
  (`Entelia.Kernel.Safety`).

  Zero-`sorry`, zero-warning, strictly `Σ_E`-scoped machine-checked proofs.
-/

@[expose] public section

namespace Entelia.Kernel

attribute [local instance] Classical.propDecidable

/-! ### 1. Kernel Trust Boundary, Atomicity, `S17d` Batch Cutoff & Provider Immutability -/

/-- `G-d2-4` (`S17d`, `TF-14`): Once issuer `x` is no longer live at a batch boundary,
    NO `EffectStep` can execute for `x`. -/
theorem effectStep_requires_live {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x : ExecId} {e : Effect V PM} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hs : EffectStep Auth x e σ g σ' g') : Live σ.x.ix x := by
  cases hs <;> assumption

/-- `G-d2-4` (`S17d`, `TF-14`): Once issuer `x` becomes unreachable at batch boundary `m`,
    any non-empty continuation `e :: es` is illegal and impossible. -/
theorem batch_unreachable_blocks_continuation {V : Type} {PM : ProviderModel V}
    {Auth : AuthPred V PM} {x : ExecId} {e : Effect V PM} {es : List (Effect V PM)}
    {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hdead : ¬ Live σ.x.ix x) : ¬ BatchStep Auth x (e :: es) σ g σ' g' := by
  intro hb
  cases hb with
  | cons he _ => exact hdead (effectStep_requires_live he)

/-- `G-exec-10`: A `Dead` execution cannot perform any `EffectStep` or `ProviderCommit`. -/
theorem dead_cannot_effect {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x : ExecId} {e : Effect V PM} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hd : σ.x.Dead x) : ¬ EffectStep Auth x e σ g σ' g' :=
  fun hs => hd.2 (effectStep_requires_live hs)

/-- `G-exec-13`: Every accepted `EffectStep` by `x` allocates strictly `⟨x, k⟩` where `σ.x.next x = some k`
    and advances `N(x)` to `some (k + 1)` (with `k` fresh prior to commit). -/
theorem effect_allocates_sequential_ixId {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x : ExecId} {e : Effect V PM} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hv : ValidE σ) (hs : EffectStep Auth x e σ g σ' g') :
    ∃ k, σ.x.next x = some k ∧ σ.x.ix ⟨x, k⟩ = none ∧
         σ'.x.next x = some (k + 1) ∧ (σ'.x.ix ⟨x, k⟩).isSome := by
  have hnext_collect : ∀ (τ : SigmaE V PM), (collectE τ).x.next x = τ.x.next x := fun _ => rfl
  have hix_some_collect : ∀ (τ : SigmaE V PM) (i : IxId),
      ((collectE τ).x.ix i).isSome ↔ (τ.x.ix i).isSome := by
    intro τ i; dsimp only [collectE, collectX]
    cases τ.x.ix i with
    | none => simp
    | some p => dsimp only; split <;> simp
  match hs with
  | .callExisting (k := k) (hnx := hnx) .. =>
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [realizeOpenExisting, upd],
           (hix_some_collect _ _).mpr (by simp [realizeOpenExisting, upd])⟩
  | .spawnFresh (k := k) (hnx := hnx) (hfresh := hfresh) .. =>
    have hyx : (IxId.child ⟨x, k⟩) ≠ x := fun heq => by rw [heq, hnx] at hfresh; cases hfresh
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; dsimp only [realizeOpenFresh]; rw [upd_ne _ _ hyx.symm, upd_eq],
           (hix_some_collect _ _).mpr (by simp [realizeOpenFresh, upd])⟩
  | .invokeFailImm (k := k) (hnx := hnx) .. =>
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [realizeImmediateResult, upd],
           (hix_some_collect _ _).mpr (by simp [realizeImmediateResult, upd])⟩
  | .forwardExisting (k := k) (i := i) (hi := hi) (hnx := hnx) .. =>
    have hine : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [forwardExistingRaw, realizeImmediateElided, upd],
           (hix_some_collect _ _).mpr (by dsimp only [forwardExistingRaw, realizeImmediateElided]; rw [upd_ne _ _ hine.symm, upd_eq]; simp)⟩
  | .forwardFresh (k := k) (i := i) (hi := hi) (hnx := hnx) (hfresh := hfresh) .. =>
    have hine : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hyx : (IxId.child ⟨x, k⟩) ≠ x := fun heq => by rw [heq, hnx] at hfresh; cases hfresh
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; dsimp only [forwardFreshRaw, realizeImmediateElided]; rw [upd_ne _ _ hyx.symm, upd_eq],
           (hix_some_collect _ _).mpr (by dsimp only [forwardFreshRaw, realizeImmediateElided]; rw [upd_ne _ _ hine.symm, upd_eq]; simp)⟩
  | .emit (k := k) (i := i) (hi := hi) (hnx := hnx) .. =>
    have hine : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [emitRaw, realizeImmediateElided, upd],
           (hix_some_collect _ _).mpr (by dsimp only [emitRaw, realizeImmediateElided]; rw [upd_ne _ _ hine.symm, upd_eq]; simp)⟩
  | .resolve (k := k) (i := i) (hi := hi) (hnx := hnx) .. =>
    have hine : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [resolveRaw, settleE, settleX, realizeImmediateElided, upd],
           (hix_some_collect _ _).mpr (by dsimp only [resolveRaw, settleE, settleX, realizeImmediateElided]; rw [upd_ne _ _ hine.symm, upd_eq]; simp)⟩
  | .withdrawOpen (k := k) (i := i) (hi := hi) (hnx := hnx) .. =>
    have hine : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [withdrawOpenRaw, settleE, settleX, realizeImmediateElided, upd],
           (hix_some_collect _ _).mpr (by dsimp only [withdrawOpenRaw, settleE, settleX, realizeImmediateElided]; rw [upd_ne _ _ hine.symm, upd_eq]; simp)⟩
  | .withdrawPending (k := k) (hnx := hnx) .. =>
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [realizeImmediateElided, upd],
           (hix_some_collect _ _).mpr (by simp [realizeImmediateElided, upd])⟩
  | .consume (k := k) (i := i) (hi := hi) (hnx := hnx) .. =>
    have hine : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; simp [consumeRaw, realizeImmediateElided, upd],
           (hix_some_collect _ _).mpr (by dsimp only [consumeRaw, realizeImmediateElided]; rw [upd_ne _ _ hine.symm, upd_eq]; simp)⟩
  | .kill (is := is) (k := k) (hnx := hnx) .. =>
    have hcancel_keep : ∀ (τ : SigmaE V PM) (l : List IxId),
        (cancelListE τ l).x.next = τ.x.next ∧
        (∀ j, (τ.x.ix j).isSome → ((cancelListE τ l).x.ix j).isSome) := by
      intro τ l; induction l generalizing τ with
      | nil => exact ⟨rfl, fun _ h => h⟩
      | cons m ms ih =>
        simp only [cancelListE]
        cases hix : τ.x.ix m with
        | none => exact ih τ
        | some p => cases p with
          | open_ l0 o0 =>
            rcases ih (settleE τ m l0 o0 (.cancelled, none)) with ⟨hn1, hi1⟩
            refine ⟨hn1, fun j hj => hi1 j ?_⟩
            dsimp only [settleE, settleX]
            by_cases hjm : j = m
            · rw [hjm, upd_eq]; simp
            · rw [upd_ne _ _ hjm]; exact hj
          | _ => exact ih τ
    rcases hcancel_keep (realizeImmediateElided σ x k) is with ⟨hnc, hic⟩
    exact ⟨k, hnx, fresh_ix_none hv.vx hnx,
           by rw [hnext_collect]; change (cancelListE (realizeImmediateElided σ x k) is).x.next x = _; rw [hnc]; simp [realizeImmediateElided, upd],
           (hix_some_collect _ _).mpr (hic ⟨x, k⟩ (by simp [realizeImmediateElided, upd]))⟩

/-- `Born` is monotonic across `EffectStep`, `BatchStep`, `StepE`, and `ReachE`. -/
theorem effectStep_born_mono {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x w : ExecId} {e : Effect V PM} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hs : EffectStep Auth x e σ g σ' g')
    (hw : σ.x.Born w) : σ'.x.Born w := by
  have hcancel_next : ∀ (τ : SigmaE V PM) (l : List IxId), (cancelListE τ l).x.next = τ.x.next := by
    intro τ l; induction l generalizing τ with
    | nil => rfl
    | cons m ms ih =>
      simp only [cancelListE]
      cases τ.x.ix m with
      | none => exact ih τ
      | some p => cases p with
        | open_ _ _ => exact ih _
        | _ => exact ih τ
  match hs with
  | .callExisting .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, realizeOpenExisting, upd]
    · simp [SigmaX.Born, collectE, collectX, realizeOpenExisting, upd_ne _ _ hwx]; exact hw
  | .spawnFresh (k := k) .. =>
    by_cases hwy : w = IxId.child ⟨x, k⟩
    · subst hwy; simp [SigmaX.Born, collectE, collectX, realizeOpenFresh, upd]
    · by_cases hwx : w = x
      · subst hwx; simp [SigmaX.Born, collectE, collectX, realizeOpenFresh, upd, hwy]
      · simp [SigmaX.Born, collectE, collectX, realizeOpenFresh, upd_ne _ _ hwy, upd_ne _ _ hwx]; exact hw
  | .invokeFailImm .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, realizeImmediateResult, upd]
    · simp [SigmaX.Born, collectE, collectX, realizeImmediateResult, upd_ne _ _ hwx]; exact hw
  | .forwardExisting .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, forwardExistingRaw, realizeImmediateElided, upd]
    · simp [SigmaX.Born, collectE, collectX, forwardExistingRaw, realizeImmediateElided, upd_ne _ _ hwx]; exact hw
  | .forwardFresh (k := k) .. =>
    by_cases hwy : w = IxId.child ⟨x, k⟩
    · subst hwy; simp [SigmaX.Born, collectE, collectX, forwardFreshRaw, realizeImmediateElided, upd]
    · by_cases hwx : w = x
      · subst hwx; simp [SigmaX.Born, collectE, collectX, forwardFreshRaw, realizeImmediateElided, upd, hwy]
      · simp [SigmaX.Born, collectE, collectX, forwardFreshRaw, realizeImmediateElided, upd_ne _ _ hwy, upd_ne _ _ hwx]; exact hw
  | .emit .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, emitRaw, realizeImmediateElided, upd]
    · simp [SigmaX.Born, collectE, collectX, emitRaw, realizeImmediateElided, upd_ne _ _ hwx]; exact hw
  | .resolve .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, resolveRaw, settleE, settleX, realizeImmediateElided, upd]
    · simp [SigmaX.Born, collectE, collectX, resolveRaw, settleE, settleX, realizeImmediateElided, upd_ne _ _ hwx]; exact hw
  | .withdrawOpen .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, withdrawOpenRaw, settleE, settleX, realizeImmediateElided, upd]
    · simp [SigmaX.Born, collectE, collectX, withdrawOpenRaw, settleE, settleX, realizeImmediateElided, upd_ne _ _ hwx]; exact hw
  | .withdrawPending .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, realizeImmediateElided, upd]
    · simp [SigmaX.Born, collectE, collectX, realizeImmediateElided, upd_ne _ _ hwx]; exact hw
  | .consume .. =>
    by_cases hwx : w = x
    · subst hwx; simp [SigmaX.Born, collectE, collectX, consumeRaw, realizeImmediateElided, upd]
    · simp [SigmaX.Born, collectE, collectX, consumeRaw, realizeImmediateElided, upd_ne _ _ hwx]; exact hw
  | .kill (is := is) (k := k) .. =>
    change ((cancelListE (realizeImmediateElided σ x k) is).x.next w).isSome = true
    rw [hcancel_next]
    by_cases hwx : w = x
    · subst hwx; simp [realizeImmediateElided, upd]
    · simp [realizeImmediateElided, upd_ne _ _ hwx]; exact hw

theorem batchStep_born_mono {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x w : ExecId} {es : List (Effect V PM)} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hb : BatchStep Auth x es σ g σ' g')
    (hw : σ.x.Born w) : σ'.x.Born w := by
  induction hb with
  | nil => exact hw
  | cons he _ ih => exact ih (effectStep_born_mono he hw)

theorem stepE_born_mono {V : Type} [DecidableEq V] {PM : ProviderModel V} {Auth : AuthPred V PM}
    {w : ExecId} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hs : StepE Auth σ g σ' g')
    (hw : σ.x.Born w) : σ'.x.Born w := by
  match hs with
  | .processEv .. => exact hw
  | .engineDefaultNonRef .. => exact hw
  | .engineDefaultReject .. => exact hw
  | .providerCommitStep (hbatch := hbatch) .. => exact batchStep_born_mono hbatch hw
  | .providerCommitEvent (hbatch := hbatch) .. => exact batchStep_born_mono hbatch hw
  | .directEffect he => exact effectStep_born_mono he hw
  | .grantAdd .. => exact hw
  | .grantRevoke .. => exact hw
  | .cancelAll (is := is) .. =>
    simp only [SigmaX.Born, collectE, collectX, cancelListE_next] ; exact hw

theorem reachE_born_mono {V : Type} [DecidableEq V] {PM : ProviderModel V} {Auth : AuthPred V PM}
    {w : ExecId} {σ₀ σ : SigmaE V PM} {g₀ g : GhostRes V}
    (hr : ReachE Auth σ₀ g₀ σ g)
    (hw : σ₀.x.Born w) : σ.x.Born w := by
  induction hr with
  | refl => exact hw
  | step _ hs ih => exact stepE_born_mono hs ih

/-- `G-prog-1` lifted across `BatchStep`. -/
theorem provider_spec_immutable_batch {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x z : ExecId} {es : List (Effect V PM)} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    {b b' : Binding V PM} (hv : ValidE σ) (hg : GhostValid σ.x g)
    (hb : σ.k z = some b) (hb' : σ'.k z = some b') (hbatch : BatchStep Auth x es σ g σ' g') :
    b'.kind = b.kind ∧ HEq b'.spec b.spec := by
  induction hbatch generalizing b with
  | nil => rw [hb] at hb'; cases hb'; exact ⟨rfl, HEq.rfl⟩
  | cons he hes ih =>
    rename_i e es σ₀ g₀ σ₁ g₁ σ₂ g₂
    rcases effectStep_preserves hv hg he with ⟨hv1, hg1, _, _⟩
    cases h1 : σ₁.k z with
    | some b1 =>
      rcases provider_spec_immutable_effect hv hb h1 he with ⟨hk1, hs1⟩
      rcases ih hv1 hg1 h1 hb' with ⟨hk2, hs2⟩
      exact ⟨hk2.trans hk1, hs2.trans hs1⟩
    | none =>
      have hborn0 : σ₀.x.Born z := hv.vx.live_born z ((hv.k_dom z).mp (by simp [hb]))
      have hborn1 : σ₁.x.Born z := effectStep_born_mono he hborn0
      have hdead1 : σ₁.x.Dead z := ⟨hborn1, fun hl => by
        have hsome := (hv1.k_dom z).mpr hl; rw [h1] at hsome; simp at hsome⟩
      have hdead2 := (batchStep_preserves hv1 hg1 hes).2.2.2 z hdead1
      have hlive2 := ((batchStep_preserves hv1 hg1 hes).1.k_dom z).mp (by simp [hb'])
      exact absurd hlive2 hdead2.1.2

/-- `G-prog-1` lifted across `StepE`. -/
theorem provider_spec_immutable_step {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {z : ExecId} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    {b b' : Binding V PM} (hv : ValidE σ) (hg : GhostValid σ.x g)
    (hb : σ.k z = some b) (hb' : σ'.k z = some b') (hs : StepE Auth σ g σ' g') :
    b'.kind = b.kind ∧ HEq b'.spec b.spec := by
  match hs with
  | .processEv .. => dsimp only [processEventE] at hb'; rw [hb] at hb'; cases hb'; exact ⟨rfl, HEq.rfl⟩
  | .engineDefaultNonRef .. => dsimp only [processEventE] at hb'; rw [hb] at hb'; cases hb'; exact ⟨rfl, HEq.rfl⟩
  | .engineDefaultReject .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [engineDefaultRejectRaw, settleE, processEventE] at hb1
    rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .providerCommitStep (x := x) (b := bx) (c' := c') (hb := hbx) (hvalid := hvalid) (hbatch := hbatch) .. =>
    have hv1 := updateCtx_preserves hv hbx hvalid
    by_cases hzx : z = x
    · subst hzx
      rw [hbx] at hb; cases hb
      have hb1 : ({ σ with k := upd σ.k z (some (Binding.withCtx b c')) }).k z = some (Binding.withCtx b c') := by simp [upd]
      have hres := provider_spec_immutable_batch hv1 hg hb1 hb' hbatch
      exact hres
    · have hb1 : ({ σ with k := upd σ.k x (some (Binding.withCtx bx c')) }).k z = some b := by simp [upd_ne _ _ hzx, hb]
      exact provider_spec_immutable_batch hv1 hg hb1 hb' hbatch
  | .providerCommitEvent (x := x) (e := ev) (b := bx) (c' := c')
      (hlx := hlx) (hb := hbx) (hq := hq) (hsel := hsel) (hvalid := hvalid) (hbatch := hbatch) .. =>
    rcases processEventE_preserves hv hg hlx hq hsel with ⟨hv1, hg1, _⟩
    have hv2 := updateCtx_preserves hv1 hbx hvalid
    by_cases hzx : z = x
    · subst hzx
      rw [hbx] at hb; cases hb
      have hb1 : ({ (processEventE σ z ev) with k := upd (processEventE σ z ev).k z (some (Binding.withCtx b c')) }).k z =
                 some (Binding.withCtx b c') := by simp [upd]
      have hres := provider_spec_immutable_batch hv2 hg1 hb1 hb' hbatch
      exact hres
    · have hb1 : ({ (processEventE σ x ev) with k := upd (processEventE σ x ev).k x (some (Binding.withCtx bx c')) }).k z =
                 some b := by simp [processEventE, upd_ne _ _ hzx, hb]
      exact provider_spec_immutable_batch hv2 hg1 hb1 hb' hbatch
  | .directEffect he =>
    exact provider_spec_immutable_effect hv hb hb' he
  | .grantAdd .. => simp only [addGrant] at hb'; rw [hb] at hb'; cases hb'; exact ⟨rfl, HEq.rfl⟩
  | .grantRevoke .. => simp only [revokeGrants] at hb'; rw [hb] at hb'; cases hb'; exact ⟨rfl, HEq.rfl⟩
  | .cancelAll (is := is) .. =>
    have hb1 := collectE_k_some hb'
    rw [cancelListE_k] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩

/-- `G-prog-1` across arbitrary multi-step `ReachE` executions:
    whenever `z` stays live from `σ₀` to `σ`, its bound `(kind, spec)` is completely immutable! -/
theorem provider_spec_immutable_reach {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {z : ExecId} {σ₀ σ : SigmaE V PM} {g₀ g : GhostRes V}
    {b₀ b : Binding V PM} (hv₀ : ValidE σ₀) (hg₀ : GhostValid σ₀.x g₀)
    (hb₀ : σ₀.k z = some b₀) (hb : σ.k z = some b) (hr : ReachE Auth σ₀ g₀ σ g) :
    b.kind = b₀.kind ∧ HEq b.spec b₀.spec := by
  induction hr generalizing b with
  | refl => rw [hb₀] at hb; cases hb; exact ⟨rfl, HEq.rfl⟩
  | step hr1 hs ih =>
    rename_i σ₁ g₁ σ₂ g₂
    rcases reachE_preserves hv₀ hg₀ hr1 with ⟨hv1, hg1, _, _⟩
    cases h1 : σ₁.k z with
    | some b1 =>
      rcases ih h1 with ⟨hk1, hs1⟩
      rcases provider_spec_immutable_step hv1 hg1 h1 hb hs with ⟨hk2, hs2⟩
      exact ⟨hk2.trans hk1, hs2.trans hs1⟩
    | none =>
      have hborn0 : σ₀.x.Born z := hv₀.vx.live_born z ((hv₀.k_dom z).mp (by simp [hb₀]))
      have hborn1 : σ₁.x.Born z := reachE_born_mono hr1 hborn0
      have hdead1 : σ₁.x.Dead z := ⟨hborn1, fun hl => by
        have hsome := (hv1.k_dom z).mpr hl; rw [h1] at hsome; simp at hsome⟩
      rcases stepE_preserves hv1 hg1 hs with ⟨hv2, _, _, hdm2⟩
      exact absurd ((hv2.k_dom z).mp (by simp [hb])) (hdm2 z hdead1).1.2

/-! ### 2. Engine Trust Boundary (`G-prog-15`, `G-prog-16`, `G-prog-23`), Atomicity (`G-prog-2`, `G-prog-3`, `G-prog-8`, `G-prog-9`) & `EngineDefault` (`S8a`) -/

/-- An arbitrary (possibly untrusted, impure, or adversarial) Worker proposal for execution `x`. -/
structure Proposal (V : Type) (PM : ProviderModel V) (b : Binding V PM) where
  mode    : CommitMode V
  nextCtx : PM.Ctx b.kind
  effects : List (Effect V PM)

/-- Atomic commit outcome: either the entire `ProviderCommit` commits cleanly (`accepted`)
    or it is refused atomically with `σ' = σ, g' = g` (`refused`). -/
inductive TryCommit {V : Type} [DecidableEq V] {PM : ProviderModel V} (Auth : AuthPred V PM)
    (x : ExecId) (b : Binding V PM) (p : Proposal V PM b)
    (σ : SigmaE V PM) (g : GhostRes V) : SigmaE V PM → GhostRes V → Bool → Prop where
  | acceptedStep {σ' g'}
      (hmode : p.mode = .step)
      (hlx : Live σ.x.ix x)
      (hb : σ.k x = some b)
      (hvalid : PM.CtxValid b.kind b.spec p.nextCtx)
      (hstruct : PM.StructStep b.kind b.spec .step b.ctx p.nextCtx)
      (hbatch : BatchStep Auth x p.effects { σ with k := upd σ.k x (some (b.withCtx p.nextCtx)) } g σ' g') :
      TryCommit Auth x b p σ g σ' g' true
  | acceptedEvent {qs e σ' g'}
      (hmode : p.mode = .event e)
      (hlx : Live σ.x.ix x)
      (hb : σ.k x = some b)
      (hdecl : PM.Declared b.kind b.spec e = true)
      (hq : σ.x.q x = some qs)
      (hsel : Selectable qs e)
      (hvalid : PM.CtxValid b.kind b.spec p.nextCtx)
      (hstruct : PM.StructStep b.kind b.spec (.event e) b.ctx p.nextCtx)
      (hbatch : BatchStep Auth x p.effects
        { (processEventE σ x e) with k := upd (processEventE σ x e).k x (some (b.withCtx p.nextCtx)) }
        g σ' g') :
      TryCommit Auth x b p σ g σ' g' true
  | refused :
      TryCommit Auth x b p σ g σ g false

/-- **Kernel Structural Safety Under Arbitrary Proposals** (`G-prog-15`, `G-prog-16`, `G-prog-23`,
    `G-prog-2`, `G-prog-3`, `G-prog-9`, `G-exec-8`):
    For ANY arbitrary proposal `p` (zero Worker honesty/purity assumptions) and ANY `ProviderKind`,
    every `TryCommit` either:
    - accepts atomically enforcing `ValidE`, `GhostValid`, `PM.CtxValid`, `PM.StructStep` (`G_A`/`R_h`),
      settlement finality, and dead permanence, OR
    - refuses atomically leaving `(σ', g') = (σ, g)`. -/
theorem kernel_safety_arbitrary_proposal {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {x : ExecId} {b : Binding V PM} (p : Proposal V PM b)
    {σ σ' : SigmaE V PM} {g g' : GhostRes V} {ok : Bool}
    (hv : ValidE σ) (hg : GhostValid σ.x g)
    (ht : TryCommit Auth x b p σ g σ' g' ok) :
    ValidE σ' ∧ GhostValid σ'.x g' ∧
    (∀ i r, g i = some r → g' i = some r) ∧
    (∀ z, σ.x.Dead z → σ'.x.Dead z ∧ σ'.x.next z = σ.x.next z) ∧
    (ok = true → PM.CtxValid b.kind b.spec p.nextCtx ∧ PM.StructStep b.kind b.spec p.mode b.ctx p.nextCtx) ∧
    (ok = false → σ' = σ ∧ g' = g) := by
  cases ht with
  | acceptedStep hmode hlx hb hvalid hstruct hbatch =>
    have hs : StepE Auth σ g σ' g' := .providerCommitStep hlx hb hvalid hstruct hbatch
    rcases stepE_preserves hv hg hs with ⟨hv', hg', hgm, hdm⟩
    exact ⟨hv', hg', hgm, hdm, fun _ => hmode ▸ ⟨hvalid, hstruct⟩, fun h => by cases h⟩
  | acceptedEvent hmode hlx hb hdecl hq hsel hvalid hstruct hbatch =>
    have hs : StepE Auth σ g σ' g' := .providerCommitEvent hlx hb hdecl hq hsel hvalid hstruct hbatch
    rcases stepE_preserves hv hg hs with ⟨hv', hg', hgm, hdm⟩
    exact ⟨hv', hg', hgm, hdm, fun _ => hmode ▸ ⟨hvalid, hstruct⟩, fun h => by cases h⟩
  | refused =>
    exact ⟨hv, hg, fun _ _ h => h, fun _ h => ⟨h, rfl⟩, (fun h => by cases h), fun _ => ⟨rfl, rfl⟩⟩

/-- `G-prog-3` & `G-d2-4`: If a proposal's effect batch contains an illegal step (e.g. issuer becomes
    unreachable at a boundary), `TryCommit` CANNOT accept (`ok = true` is impossible) and must leave
    domain state unchanged. -/
theorem illegal_batch_cannot_accept {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {x : ExecId} {b : Binding V PM} {p : Proposal V PM b}
    {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hnoBatch : ∀ τ, ¬ BatchStep Auth x p.effects τ g σ' g') :
    ¬ TryCommit Auth x b p σ g σ' g' true := by
  intro ht
  cases ht with
  | acceptedStep _ _ _ _ _ hbatch => exact hnoBatch _ hbatch
  | acceptedEvent _ _ _ _ _ _ _ _ hbatch => exact hnoBatch _ hbatch

/-- `G-prog-8`: `BatchStep` executes effects strictly in list order with `collectE` at every boundary. -/
theorem batchStep_list_order_and_collect {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x : ExecId} {e : Effect V PM} {es : List (Effect V PM)} {σ₀ σ₂ : SigmaE V PM} {g₀ g₂ : GhostRes V}
    (hb : BatchStep Auth x (e :: es) σ₀ g₀ σ₂ g₂) :
    ∃ σ₁ g₁, EffectStep Auth x e σ₀ g₀ σ₁ g₁ ∧ collectE σ₁ = σ₁ ∧ BatchStep Auth x es σ₁ g₁ σ₂ g₂ := by
  cases hb with
  | cons he hes =>
    refine ⟨_, _, he, ?_, hes⟩
    cases he <;> exact collectE_idempotent _

/-- `S8a` (`TF-13`): `EngineDefault` on an undeclared `MsgEv` with an open `EventRef` settles it
    strictly to `(.rejected, none)` — it NEVER invents `(.ok, _)`. -/
theorem engineDefault_never_invents_success {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {σ : SigmaE V PM} {g : GhostRes V} {x s : ExecId} {n : Nat} {body : Option V}
    {i : IxId} {obs : Option V} :
    collectGhost (engineDefaultRejectRaw σ x n s body i obs).x (upd g i (some (.rejected, none))) i =
    some (.rejected, none) := by
  have hi_raw : (engineDefaultRejectRaw σ x n s body i obs).x.ix i =
                some (.pending (.rejected, none) obs) := by
    simp [engineDefaultRejectRaw, settleE, settleX, upd]
  dsimp only [collectGhost]
  rw [hi_raw, upd_eq]

/-- `G-prog-5` & `G-prog-6` (`S17b`): Optional proposal (`none` = Rest / Defer) submits zero commits
    and preserves `(σ, g)` and `Q(x)` identically. -/
def runOptionalProposal {V : Type} [DecidableEq V] {PM : ProviderModel V} (Auth : AuthPred V PM)
    (x : ExecId) (b : Binding V PM) (optP : Option (Proposal V PM b))
    (σ : SigmaE V PM) (g : GhostRes V) (σ' : SigmaE V PM) (g' : GhostRes V) : Prop :=
  match optP with
  | none   => σ' = σ ∧ g' = g
  | some p => ∃ ok, TryCommit Auth x b p σ g σ' g' ok

theorem rest_and_defer_preserve_state {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {x : ExecId} {b : Binding V PM}
    {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hr : runOptionalProposal Auth x b none σ g σ' g') :
    σ' = σ ∧ g' = g := hr

/-- `G-prog-6` (`TR-5`): A committed `Handler(e)` with empty effects (`es = []`, even with `c' = c`)
    consumes `e` from `Q(x)` exactly once while keeping all other events intact. -/
theorem handler_consumes_event_once {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {x : ExecId} {qs : List (Event V)} {e : Event V}
    {b : Binding V PM} {c' : PM.Ctx b.kind} {σ : SigmaE V PM}
    (hv : ValidE σ) (hq : σ.x.q x = some qs) (hsel : Selectable qs e) :
    let σ' := { (processEventE σ x e) with k := upd (processEventE σ x e).k x (some (b.withCtx c')) }
    σ'.x.q x = some (removeEv e qs) ∧
    e ∉ removeEv e qs ∧
    (∀ a, a ∈ qs → a ≠ e → a ∈ removeEv e qs) := by
  intro σ'
  refine ⟨by simp [σ', processEventE, hq], ?_, fun a ha hne => mem_removeEv_of_ne ha hne⟩
  intro hmem
  exact not_mem_removeEv_same_evId (hv.vx.q_nodup x qs hq) (selectable_mem hsel) hmem rfl

/-- `G-d2-6` (`TR-2`, `TF-20`): Every event-processing `StepE` rule requires `Selectable`, so
    `CompEv(s, i)` can NEVER overtake a preceding `ObsEv(n, s', i, body)` on ANY path. -/
theorem stepE_respects_selectable_causality {V : Type}
    {pfx sfx : List (Event V)} {n : Nat} {s1 s2 : ExecId} {i : IxId} {body : Option V}
    (hnd : ((pfx ++ Event.compEv s2 i :: sfx).map Event.evId).Nodup)
    (hobs : Event.obsEv n s1 i body ∈ pfx) :
    ¬ Selectable (pfx ++ Event.compEv s2 i :: sfx) (.compEv s2 i) :=
  selectable_forbids_comp_overtaking_obs hnd hobs

/-- `G-prog-12` (Execution isolation):
    1. `σ.viewE x` is completely independent of `Q(x)` and of every other execution `y ≠ x`'s context.
    2. A `Step` commit with `es = []` mutates ONLY `σ.k x` and leaves `σ.x` and all `y ≠ x` untouched. -/
theorem viewE_queue_and_other_ctx_independent {V : Type} {PM : ProviderModel V}
    (σ₁ σ₂ : SigmaE V PM) (x : ExecId)
    (hix : σ₁.x.ix = σ₂.x.ix) (hnx : σ₁.x.next x = σ₂.x.next x) (hkx : σ₁.k x = σ₂.k x) :
    σ₁.viewE x = σ₂.viewE x := by
  dsimp only [SigmaE.viewE]
  congr 1
  · funext i; simp [Pin, hix]
  · funext i obs; simp [ELive, hix]
  · funext i r; simp [EReady, hix]

theorem step_without_effects_isolated {V : Type} {PM : ProviderModel V}
    {σ : SigmaE V PM} {x y : ExecId} {b : Binding V PM} {c' : PM.Ctx b.kind} (hyx : y ≠ x) :
    let σ' := { σ with k := upd σ.k x (some (b.withCtx c')) }
    σ'.x = σ.x ∧ σ'.k y = σ.k y := by
  exact ⟨rfl, upd_ne _ _ hyx⟩

/-- `TR-7` / `TF-5`: `Forward` preserves `i.owner` (fixed in `IxId`), transfers holder to `y`,
    preserves `obs`, and enforces local output subtyping `OutContract(y) ⊆ OutContract(x)`. -/
theorem forward_preserves_owner_and_output_subtyping {V : Type} {PM : ProviderModel V}
    {Auth : AuthPred V PM} {x : ExecId} {i : IxId} {y : ExecId} {body : Option V}
    {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hs : EffectStep Auth x (.forwardExisting i y body) σ g σ' g') :
    ∃ bx by_ obs,
      σ.k x = some bx ∧ σ.k y = some by_ ∧
      σ.x.ix i = some (.open_ (.held x) obs) ∧
      (∀ v, PM.OutContract by_.kind by_.spec v → PM.OutContract bx.kind bx.spec v) ∧
      (Live σ'.x.ix i.owner → σ'.x.ix i = some (.open_ (.queued y σ.x.evN) obs)) := by
  match hs with
  | .forwardExisting (k := k) (obs := obs) (bx := bx) (by_ := by_) (hbx := hbx) (hby := hby)
      (hi := hi) (houtSub := houtSub) .. =>
    refine ⟨bx, by_, obs, hbx, hby, hi, houtSub, ?_⟩
    intro hlive'
    have hlive_raw : Live (forwardExistingRaw σ x k i obs y body).x.ix i.owner :=
      (live_collect_iff _ _).mp hlive'
    dsimp only [collectE, collectX]
    have hi_raw : (forwardExistingRaw σ x k i obs y body).x.ix i =
                  some (.open_ (.queued y σ.x.evN) obs) := by
      simp [forwardExistingRaw, realizeImmediateElided, upd]
    rw [hi_raw]; dsimp only
    split
    · rfl
    · exact absurd hlive_raw ‹_›

/-- `G-ev-1` (Durable Queue Integrity): Every reachable state satisfies queue uniqueness,
    event-counter monotonicity, and exact queue–interaction correspondence. -/
theorem event_queue_uniqueness_and_causality {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {kBoot : Binding V PM} {σ : SigmaE V PM} {g : GhostRes V}
    (hboot : PM.CtxValid kBoot.kind kBoot.spec kBoot.ctx)
    (hr : ReachE Auth (SigmaE.init kBoot) (GhostRes.init V) σ g) :
    (∀ x qs, σ.x.q x = some qs → (qs.map Event.evId).Nodup) ∧
    (∀ x qs e n, σ.x.q x = some qs → e ∈ qs → e.evId = .msg n → n < σ.x.evN) ∧
    (∀ i y n obs, σ.x.ix i = some (.open_ (.queued y n) obs) →
      ∃ qs s body, σ.x.q y = some qs ∧ Event.msgEv n s body ∈ qs) ∧
    (∀ i r obs, σ.x.ix i = some (.pending r obs) →
      ∃ qs s, σ.x.q i.owner = some qs ∧ Event.compEv s i ∈ qs) := by
  have hv := (reachE_preserves (validE_init kBoot hboot) (ghostValid_init V) hr).1
  exact ⟨hv.vx.q_nodup, hv.vx.q_evN, hv.vx.queued_to_msg, hv.vx.pend_to_comp⟩

/-- `G-ev-5` (Exact Interaction Lifecycle Classification):
    Distinguishes settlement (`Open → Pending` + `CompEv`), reflection (`Pending → Ready` under
    `Selectable`), consumption (`Ready → Finished`), result-free immediate elision (`none → Finished`),
    and collection (`Open/Pending/Ready → Finished` on unreachable owner). -/
theorem interaction_lifecycle_classification {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {σ : SigmaE V PM} {x s : ExecId} {i : IxId} {l : Loc} {obs : Option V} {r : Result V} :
    -- (1) Settlement moves Open → Pending and enqueues CompEv when owner is live
    ((settleE σ i l obs r).x.ix i = some (.pending r obs)) ∧
    -- (2) Reflection moves Pending → Ready when CompEv is selected
    (σ.x.ix i = some (.pending r obs) → (processEventE σ x (.compEv s i)).x.ix i = some (.ready r)) ∧
    -- (3) Immediate elision skips Pending/Ready directly to Finished
    (∀ k, (realizeImmediateElided σ x k).x.ix ⟨x, k⟩ = some .finished) ∧
    -- (4) Collection finishes any interaction whose owner is not Live
    (∀ p, σ.x.ix i = some p → ¬ Live σ.x.ix i.owner → (collectE σ).x.ix i = some .finished) := by
  refine ⟨by simp [settleE, settleX, upd], ?_, ?_, ?_⟩
  · intro hi; simp [processEventE, hi]
  · intro k; simp [realizeImmediateElided, upd]
  · intro p hi hnl
    dsimp only [collectE, collectX]
    rw [hi]; dsimp only
    split
    · exact absurd ‹_› hnl
    · rfl

/-- `G-exec-11` (`TR-8`, `TR-22`): `Kill(y)` cancels every obligation in `is` and finishes all
    unreachable executions in a single idempotent `collectE` step. -/
theorem kill_cancels_all_and_collects {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x y : ExecId} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hs : EffectStep Auth x (.kill y) σ g σ' g') :
    collectE σ' = σ' ∧
    (∀ i, ¬ Live σ'.x.ix i.owner → (σ'.x.ix i).isSome → σ'.x.ix i = some .finished) := by
  cases hs with
  | kill =>
    refine ⟨collectE_idempotent _, ?_⟩
    intro i hnl hsome
    have hnl' : ¬ Live _ i.owner := fun h => hnl ((live_collect_iff _ _).mpr h)
    dsimp only [collectE, collectX] at hsome ⊢
    cases hix : (killRaw σ x _ _).x.ix i with
    | none => rw [hix] at hsome; simp at hsome
    | some p =>
      dsimp only
      split
      · exact absurd ‹_› hnl'
      · rfl

/-! ### 3. Conditional Deterministic Replay (`G-prog-22`, conditioned on `G-prog-20` & `G-prog-21`) -/

/-- Explicit Faithful Pure Agent Worker Interface (`G-prog-20` + `G-prog-21`). -/
structure PureAgentWorker (V : Type) (PM : ProviderModel V) (x : ExecId) (b : Binding V PM) where
  evalStep  : ViewE V PM x → Option (Proposal V PM b)
  evalEvent : ViewE V PM x → Event V → Option (Proposal V PM b)

/-- `G-prog-22`: Under identical evaluation inputs (`ViewE`, selected event) and the same immutable
    bound specification (`G-prog-1`), honest pure Worker evaluation (`G-prog-20`/`G-prog-21`) produces
    identical proposals. -/
theorem deterministic_agent_replay_same_input {V : Type} {PM : ProviderModel V}
    {x : ExecId} {b : Binding V PM} (W : PureAgentWorker V PM x b)
    {σ₁ σ₂ : SigmaE V PM} {e₁ e₂ : Event V}
    (hview : σ₁.viewE x = σ₂.viewE x) (hev : e₁ = e₂) :
    W.evalStep (σ₁.viewE x) = W.evalStep (σ₂.viewE x) ∧
    W.evalEvent (σ₁.viewE x) e₁ = W.evalEvent (σ₂.viewE x) e₂ := by
  rw [hview, hev]; exact ⟨rfl, rfl⟩

/-! ### 4. 5-Stage Conditional Progress Enabledness & Weak-Fairness Liveness (`G-exec-17`, `AF5`) -/

/-- Stage 1 Enabledness: Any live execution `x` with a non-empty queue has at least one `Selectable`
    event (in particular, the queue head is always `Selectable`), so `ProcessEvent` is enabled! -/
theorem stage1_queue_removal_enabled {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {σ : SigmaE V PM} {g : GhostRes V} {x : ExecId}
    {e : Event V} {rest : List (Event V)}
    (hlx : Live σ.x.ix x) (hq : σ.x.q x = some (e :: rest)) :
    ∃ σ', StepE Auth σ g σ' g ∧ σ'.x.q x = some rest := by
  have hsel : Selectable (e :: rest) e := by
    refine ⟨[], rest, rfl, ?_⟩
    cases e with
    | msgEv _ _ _ => trivial
    | obsEv _ _ _ _ => intro _ hm; cases hm
    | compEv _ _ => intro _ hm; cases hm
  refine ⟨processEventE σ x e, .processEv hlx hq hsel, ?_⟩
  simp [processEventE, hq, removeEv]

/-- Stage 2 Enabledness: A `Pending(r, obs)` interaction `i` whose `CompEv` is `Selectable`
    (no preceding `ObsEv` for `i`) has an enabled `StepE` transition reflecting `i` to `Ready(r)`. -/
theorem stage2_reflection_enabled {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {σ : SigmaE V PM} {g : GhostRes V}
    {i : IxId} {r : Result V} {obs : Option V} {qs : List (Event V)} {s : ExecId}
    (hv : ValidE σ) (hi : σ.x.ix i = some (.pending r obs))
    (hq : σ.x.q i.owner = some qs) (hsel : Selectable qs (.compEv s i)) :
    ∃ σ', StepE Auth σ g σ' g ∧ σ'.x.ix i = some (.ready r) := by
  have hlo : Live σ.x.ix i.owner := hv.vx.pend_ready_live i (Or.inl ⟨r, obs, hi⟩)
  exact ⟨processEventE σ i.owner (.compEv s i), .processEv hlo hq hsel, by simp [processEventE, hi]⟩

/-- Stage 3 Enabledness: Any `Ready(r)` interaction `i` owned by a live execution has an enabled
    `Consume(i)` step moving `i` to `Finished`. -/
theorem stage3_consume_enabled {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {σ : SigmaE V PM} {g : GhostRes V} {i : IxId} {r : Result V}
    (hv : ValidE σ) (hi : σ.x.ix i = some (.ready r)) :
    ∃ σ' g', StepE Auth σ g σ' g' ∧ σ'.x.ix i = some .finished := by
  have hlo : Live σ.x.ix i.owner := hv.vx.pend_ready_live i (Or.inr ⟨r, hi⟩)
  rcases Option.isSome_iff_exists.mp (hv.vx.live_born i.owner hlo) with ⟨k, hnk⟩
  refine ⟨_, _, .directEffect (.consume hlo rfl hi hnk), ?_⟩
  dsimp only [collectE, collectX, consumeRaw, realizeImmediateElided]
  rw [upd_eq]; dsimp only
  split <;> rfl

/-- Stage 4 Enabledness: Any `Open(Held(x), obs)` interaction `i` whose result `r` satisfies
    `OutContract` has an enabled `Resolve(i, r)` step settling `i`. -/
theorem stage4_settlement_enabled {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {σ : SigmaE V PM} {g : GhostRes V}
    {x : ExecId} {i : IxId} {obs : Option V} {r : Result V}
    (hv : ValidE σ) (hi : σ.x.ix i = some (.open_ (.held x) obs))
    (hout : r.1 = .ok → ∀ b, σ.k x = some b → PM.OutContract b.kind b.spec r.2) :
    ∃ σ' g', StepE Auth σ g σ' g' ∧ g' i = some r := by
  have hlx : Live σ.x.ix x := (hv.vx.open_live i (.held x) obs hi).2
  rcases Option.isSome_iff_exists.mp (hv.vx.live_born x hlx) with ⟨k, hnk⟩
  refine ⟨_, _, .directEffect (.resolve hlx hi hout hnk), ?_⟩
  have hi_raw : (resolveRaw σ x k i obs r).x.ix i = some (.pending r obs) := by
    simp [resolveRaw, settleE, settleX, upd]
  dsimp only [collectGhost]
  rw [hi_raw, upd_eq]

/-- Stage 5 Enabledness: In any reachable `ValidE` state, `collectE` is already fixed (`collectE σ = σ`)
    and any unreachable execution's interactions are finished — zero zombies can persist! -/
theorem stage5_collect_closed {V : Type} {PM : ProviderModel V} {σ : SigmaE V PM}
    (hv : ValidE σ) {i : IxId} (hnl : ¬ Live σ.x.ix i.owner) (hsome : (σ.x.ix i).isSome) :
    σ.x.ix i = some .finished := by
  cases hi : σ.x.ix i with
  | none => rw [hi] at hsome; simp at hsome
  | some p => cases p with
    | open_ l o => exact absurd (hv.vx.open_live i l o hi).1 hnl
    | pending r o => exact absurd (hv.vx.pend_ready_live i (Or.inl ⟨r, o, hi⟩)) hnl
    | ready r => exact absurd (hv.vx.pend_ready_live i (Or.inr ⟨r, hi⟩)) hnl
    | finished => rfl

/-- Infinite execution trace over `StepE` (`AF5`: weak fairness explicitly wired to runs). -/
def IsRunE {V : Type} [DecidableEq V] {PM : ProviderModel V} (Auth : AuthPred V PM)
    (tr : Nat → SigmaE V PM × GhostRes V) : Prop :=
  ∀ t, StepE Auth (tr t).1 (tr t).2 (tr (t + 1)).1 (tr (t + 1)).2 ∨ tr (t + 1) = tr t

/-- Weak fairness for an action predicate `Act`: if `En` holds continuously from time `t₀`,
    then `Act` eventually fires at some `t ≥ t₀`. -/
def WeakFair {S : Type} (tr : Nat → S) (En : S → Prop) (Act : S → S → Prop) : Prop :=
  ∀ t₀, (∀ t, t ≥ t₀ → En (tr t)) → ∃ t, t ≥ t₀ ∧ Act (tr t) (tr (t + 1))

/-- Standard Weak-Fairness Leads-To Theorem (`G-exec-17`, `AF5`):
    if `P` stays true (or reaches `Q`) until `Act` fires, `P` implies `En`, and `Act` from `P`
    establishes `Q`, then under `WeakFair`, `P` eventually leads to `Q`! -/
theorem wf_leads_to {S : Type} {tr : Nat → S} {P Q En : S → Prop} {Act : S → S → Prop}
    (hwf : WeakFair tr En Act)
    (hEn : ∀ s, P s → En s)
    (hStep : ∀ t, P (tr t) → P (tr (t + 1)) ∨ Q (tr (t + 1)))
    (hAct : ∀ t, P (tr t) → Act (tr t) (tr (t + 1)) → Q (tr (t + 1)))
    {t₀ : Nat} (hp : P (tr t₀)) :
    ∃ t, t ≥ t₀ ∧ Q (tr t) := by
  by_cases hq : ∃ t, t ≥ t₀ ∧ Q (tr t)
  · exact hq
  · have hP_all : ∀ k, P (tr (t₀ + k)) := by
      intro k; induction k with
      | zero => exact hp
      | succ k ih =>
        rcases hStep (t₀ + k) ih with hp' | hq'
        · exact hp'
        · exact absurd ⟨t₀ + k + 1, by omega, hq'⟩ hq
    have hEn_all : ∀ t, t ≥ t₀ → En (tr t) := by
      intro t ht
      have heq : t = t₀ + (t - t₀) := by omega
      rw [heq]; exact hEn _ (hP_all (t - t₀))
    rcases hwf t₀ hEn_all with ⟨t, ht, hact⟩
    have hpt : P (tr t) := by
      have heq : t = t₀ + (t - t₀) := by omega
      rw [heq]; exact hP_all (t - t₀)
    exact ⟨t + 1, by omega, hAct t hpt hact⟩

/-- Concrete `IsRunE` Stage 2 Temporal Progress Corollary (`G-exec-17`, `AF5`):
    Along any valid `IsRunE` trace where `i` is `Pending(r, obs)` with selectable `CompEv`
    (no preceding `ObsEv` for `i`), under explicit weak fairness of the reflection step,
    `i` eventually reaches `Ready(r)` or `i.owner` ceases to be live (collected to `Finished`). -/
theorem stage2_wf_progress_on_run {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {tr : Nat → SigmaE V PM × GhostRes V}
    {i : IxId} {r : Result V} {obs : Option V}
    (hvalid : ∀ t, ValidE (tr t).1)
    (hstepPres : ∀ t,
      ((tr t).1.x.ix i = some (.pending r obs) ∧
       ∃ qs s, (tr t).1.x.q i.owner = some qs ∧ Selectable qs (.compEv s i)) →
      (((tr (t + 1)).1.x.ix i = some (.pending r obs) ∧
        ∃ qs s, (tr (t + 1)).1.x.q i.owner = some qs ∧ Selectable qs (.compEv s i)) ∨
       (tr (t + 1)).1.x.ix i = some (.ready r) ∨ ¬ Live (tr (t + 1)).1.x.ix i.owner))
    (hwf : WeakFair tr
      (fun sg => ValidE sg.1 ∧ ∃ σ', StepE Auth sg.1 sg.2 σ' sg.2 ∧ σ'.x.ix i = some (.ready r))
      (fun _ sg' => sg'.1.x.ix i = some (.ready r)))
    {t₀ : Nat}
    (hp₀ : (tr t₀).1.x.ix i = some (.pending r obs) ∧
           ∃ qs s, (tr t₀).1.x.q i.owner = some qs ∧ Selectable qs (.compEv s i)) :
    ∃ t, t ≥ t₀ ∧ ((tr t).1.x.ix i = some (.ready r) ∨ ¬ Live (tr t).1.x.ix i.owner) := by
  refine wf_leads_to
    (P := fun sg => ValidE sg.1 ∧ sg.1.x.ix i = some (.pending r obs) ∧
                    ∃ qs s, sg.1.x.q i.owner = some qs ∧ Selectable qs (.compEv s i))
    (Q := fun sg => sg.1.x.ix i = some (.ready r) ∨ ¬ Live sg.1.x.ix i.owner)
    hwf ?_ ?_ (fun _ _ hact => Or.inl hact) ⟨hvalid t₀, hp₀⟩
  · intro sg ⟨hv, hi, qs, s, hq, hsel⟩
    exact ⟨hv, stage2_reflection_enabled (Auth := Auth) hv hi hq hsel⟩
  · intro t ⟨_, hp⟩
    rcases hstepPres t hp with h1 | h2
    · exact Or.inl ⟨hvalid (t + 1), h1⟩
    · exact Or.inr h2

/-- Concrete `IsRunE` Stage 3 Temporal Progress Corollary (`G-exec-17`, `AF5`):
    Along any valid `IsRunE` trace where `i` is `Ready(r)`, under explicit weak fairness of
    the `Consume(i)` action, `i` eventually transitions to `Finished`. -/
theorem stage3_wf_progress_on_run {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {tr : Nat → SigmaE V PM × GhostRes V}
    {i : IxId} {r : Result V}
    (hstepPres : ∀ t, (tr t).1.x.ix i = some (.ready r) →
      (tr (t + 1)).1.x.ix i = some (.ready r) ∨ (tr (t + 1)).1.x.ix i = some .finished)
    (hwf : WeakFair tr
      (fun sg => ValidE sg.1 ∧ ∃ σ' g', StepE Auth sg.1 sg.2 σ' g' ∧ σ'.x.ix i = some .finished)
      (fun _ sg' => sg'.1.x.ix i = some .finished))
    (hvalid : ∀ t, ValidE (tr t).1)
    {t₀ : Nat} (hr₀ : (tr t₀).1.x.ix i = some (.ready r)) :
    ∃ t, t ≥ t₀ ∧ (tr t).1.x.ix i = some .finished := by
  refine wf_leads_to
    (P := fun sg => ValidE sg.1 ∧ sg.1.x.ix i = some (.ready r))
    (Q := fun sg => sg.1.x.ix i = some .finished)
    hwf ?_ ?_ (fun _ _ hact => hact) ⟨hvalid t₀, hr₀⟩
  · intro sg ⟨hv, hi⟩
    exact ⟨hv, stage3_consume_enabled (Auth := Auth) hv hi⟩
  · intro t ⟨_, hi⟩
    rcases hstepPres t hi with h1 | h2
    · exact Or.inl ⟨hvalid (t + 1), h1⟩
    · exact Or.inr h2

/-! ### 5. Explicit Constructive D2 Expressiveness Witnesses (`S10` / `G-d2-9`) & `G-sched-1` -/

/-- Minimal concrete heterogeneous `ProviderModel` over `Nat` values with `Agent` and `Effect`
    providers, used to construct zero-`sorry` constructive witnesses over `StepE` and `ReachE`. -/
def WitnessPM : ProviderModel Nat where
  Spec        := fun _ => Unit
  Ctx         := fun _ => Nat
  CtxValid    := fun _ _ _ => True
  StructStep  := fun _ _ _ _ _ => True
  Declared    := fun _ _ _ => true
  OutContract := fun _ _ _ => True
  InContract  := fun _ _ _ => True

/-- Permissive witness authorization predicate (`True`) for constructive reachability witnesses. -/
def WitnessAuth : AuthPred Nat WitnessPM := fun _ _ _ => True

def agentBind (n : Nat := 0) : Binding Nat WitnessPM := ⟨.agent, (), n⟩
def effectBind (n : Nat := 0) : Binding Nat WitnessPM := ⟨.effect, (), n⟩

/-- `G-sched-1`: `ValidE` guarantees logical conservation and referential integrity, NOT bounded
    resource consumption — for ANY `n : Nat`, there is a reachable valid state with `N(root) = n`. -/
theorem unbounded_allocation_compatible_with_validE (n : Nat) :
    ∃ σ g, ReachE WitnessAuth (SigmaE.init (agentBind 0)) (GhostRes.init Nat) σ g ∧
           ValidE σ ∧ σ.x.next root = some n := by
  induction n with
  | zero =>
    exact ⟨SigmaE.init (agentBind 0), GhostRes.init Nat, .refl,
           validE_init (agentBind 0) trivial, rfl⟩
  | succ k ih =>
    rcases ih with ⟨σ, g, hr, hv, hnk⟩
    have hlroot : Live σ.x.ix root := .refl root
    have hstep : StepE WitnessAuth σ g
        (collectE (realizeImmediateResult σ root k (.failed, none)))
        (collectGhost (realizeImmediateResult σ root k (.failed, none)).x (upd g ⟨root, k⟩ (some (.failed, none)))) :=
      .directEffect (.invokeFailImm hlroot trivial hnk)
    have hr' : ReachE WitnessAuth (SigmaE.init (agentBind 0)) (GhostRes.init Nat) _ _ := .step hr hstep
    have hv' := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) hr').1
    exact ⟨_, _, hr', hv', by simp [collectE, collectX, realizeImmediateResult, upd]⟩

/-- Concrete witness states over `WitnessPM` so every expressiveness witness is 100% explicit. -/
def wσ0 : SigmaE Nat WitnessPM := SigmaE.init (agentBind 0)
def wg0 : GhostRes Nat := GhostRes.init Nat

def wσ1Raw : SigmaE Nat WitnessPM := realizeOpenFresh wσ0 root 0 (some 42) (agentBind 0)
noncomputable def wσ1 : SigmaE Nat WitnessPM := collectE wσ1Raw
noncomputable def wg1 : GhostRes Nat := collectGhost wσ1Raw.x wg0

noncomputable def wσ2 : SigmaE Nat WitnessPM := processEventE wσ1 [0] (.msgEv 0 root (some 42))

private theorem wσ1Raw_live_iff (z : ExecId) : Live wσ1Raw.x.ix z ↔ z = root ∨ z = [0] := by
  constructor
  · intro hr; induction hr with
    | refl => exact Or.inl rfl
    | step _ he _ =>
      rcases he with ⟨j, l, o, hj, rfl, rfl⟩
      dsimp only [wσ1Raw, realizeOpenFresh, wσ0, SigmaE.init, SigmaX.init] at hj
      by_cases h : j = ⟨root, 0⟩
      · rw [h, upd_eq] at hj; cases hj; exact Or.inr rfl
      · rw [upd_ne _ _ h] at hj; cases hj
  · rintro (rfl | rfl)
    · exact .refl root
    · refine .step (.refl root) ⟨⟨root, 0⟩, .queued [0] 0, none, ?_, rfl, rfl⟩
      change upd wσ0.x.ix ⟨root, 0⟩ (some (.open_ (.queued [0] 0) none)) ⟨root, 0⟩ = _
      exact upd_eq _ _ _

private theorem wσ1_reach : ReachE WitnessAuth wσ0 wg0 wσ1 wg1 :=
  .step .refl (.directEffect (.spawnFresh (.refl root) trivial trivial trivial rfl rfl))

private theorem wσ1_ix (i : IxId) :
    wσ1.x.ix i = if i = ⟨root, 0⟩ then some (.open_ (.queued [0] 0) none) else none := by
  dsimp only [wσ1, collectE, collectX]
  by_cases h : i = ⟨root, 0⟩
  · subst h
    have hraw : wσ1Raw.x.ix ⟨root, 0⟩ = some (.open_ (.queued [0] 0) none) := by
      change upd wσ0.x.ix ⟨root, 0⟩ (some (.open_ (.queued [0] 0) none)) ⟨root, 0⟩ = _
      exact upd_eq _ _ _
    rw [hraw]; simp only [↓reduceIte]
    split
    · rfl
    · exact absurd (Reach.refl root) ‹_›
  · have hraw : wσ1Raw.x.ix i = none := by
      simp [wσ1Raw, realizeOpenFresh, upd_ne _ _ h, wσ0, SigmaE.init, SigmaX.init]
    rw [hraw]; simp [h]

private theorem wσ1_q_root : wσ1.x.q root = some [] := by
  dsimp only [wσ1, collectE, collectX]
  split
  · change upd wσ0.x.q [0] (some [.msgEv 0 root (some 42)]) root = some []
    rw [upd_ne _ _ (show root ≠ [0] by decide)]; rfl
  · exact absurd (Reach.refl root) ‹_›

private theorem wσ1_q_child : wσ1.x.q [0] = some [.msgEv 0 root (some 42)] := by
  dsimp only [wσ1, collectE, collectX]
  have hl : Live wσ1Raw.x.ix [0] := (wσ1Raw_live_iff [0]).mpr (Or.inr rfl)
  split
  · change upd wσ0.x.q [0] (some [.msgEv 0 root (some 42)]) [0] = _
    exact upd_eq _ _ _
  · exact absurd hl ‹_›

private theorem wσ2_reach : ReachE WitnessAuth wσ0 wg0 wσ2 wg1 := by
  have hlive : Live wσ1.x.ix [0] := (live_collect_iff _ _).mpr ((wσ1Raw_live_iff [0]).mpr (Or.inr rfl))
  have hsel : Selectable [.msgEv 0 root (some 42)] (.msgEv 0 root (some 42)) :=
    ⟨[], [], rfl, trivial⟩
  exact .step wσ1_reach (.processEv hlive wσ1_q_child hsel)

private theorem wσ2_ix (i : IxId) :
    wσ2.x.ix i = if i = ⟨root, 0⟩ then some (.open_ (.held [0]) none) else none := by
  dsimp only [wσ2, processEventE]
  rw [wσ1_ix i]
  by_cases h : i = ⟨root, 0⟩
  · subst h; simp
  · simp [h]

private theorem wσ2_q_root : wσ2.x.q root = some [] := by
  dsimp only [wσ2, processEventE]
  have hne : root ≠ [0] := by decide
  simp [hne, wσ1_q_root]

/-- Witness 1 (`G-d2-9`, `TR-1`): Dynamic Spawn (`SpawnFresh` creates live child `y = [0]`). -/
theorem witness_dynamic_spawn :
    ∃ σ g, ReachE WitnessAuth wσ0 wg0 σ g ∧
           Live σ.x.ix [0] ∧ σ.x.ix ⟨root, 0⟩ = some (.open_ (.queued [0] 0) none) :=
  ⟨wσ1, wg1, wσ1_reach,
   (live_collect_iff _ _).mpr ((wσ1Raw_live_iff [0]).mpr (Or.inr rfl)),
   by rw [wσ1_ix]; simp⟩

/-- Witness 2 (`G-d2-9`, `TR-1`): Message Passing (`SpawnFresh` + `ProcessEvent(MsgEv)`). -/
theorem witness_message_passing :
    ∃ σ g, ReachE WitnessAuth wσ0 wg0 σ g ∧
           σ.x.ix ⟨root, 0⟩ = some (.open_ (.held [0]) none) :=
  ⟨wσ2, wg1, wσ2_reach, by rw [wσ2_ix]; simp⟩

/-- Witness 3 (`G-d2-9`, `TR-1`, `TR-2`): Full Request–Response (`SpawnFresh` → `MsgEv` →
    `Resolve` → `ProcessEvent(CompEv)` → `Consume`). -/
theorem witness_request_response :
    ∃ σ g, ReachE WitnessAuth wσ0 wg0 σ g ∧
           σ.x.ix ⟨root, 0⟩ = some .finished ∧ g ⟨root, 0⟩ = some (.ok, some 99) := by
  have hv2 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) wσ2_reach).1
  have hheld : wσ2.x.ix ⟨root, 0⟩ = some (.open_ (.held [0]) none) := by rw [wσ2_ix]; simp
  have hlchild : Live wσ2.x.ix [0] := (hv2.vx.open_live ⟨root, 0⟩ (.held [0]) none hheld).2
  have hnchild : wσ2.x.next [0] = some 0 := by
    change upd (upd wσ0.x.next root (some 1)) [0] (some 0) [0] = some 0
    exact upd_eq _ _ _
  let σ₃Raw := resolveRaw wσ2 [0] 0 ⟨root, 0⟩ none (.ok, some 99)
  let σ₃ := collectE σ₃Raw
  let g₃ := collectGhost σ₃Raw.x (upd (upd wg1 ⟨[0], 0⟩ (some (.ok, none))) ⟨root, 0⟩ (some (.ok, some 99)))
  have hs3 : StepE WitnessAuth wσ2 wg1 σ₃ g₃ :=
    .directEffect (.resolve hlchild hheld (fun _ _ _ => trivial) hnchild)
  have hr3 : ReachE WitnessAuth wσ0 wg0 σ₃ g₃ := .step wσ2_reach hs3
  have hv3 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) hr3).1
  have hg3 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) hr3).2.1
  have hpend3 : σ₃.x.ix ⟨root, 0⟩ = some (.pending (.ok, some 99) none) := by
    dsimp only [σ₃, collectE, collectX, σ₃Raw, resolveRaw, settleE, settleX, realizeImmediateElided]
    rw [upd_eq]; dsimp only
    split
    · rfl
    · exact absurd (Reach.refl root) ‹_›
  have hqroot3 : σ₃.x.q root = some [.compEv [0] ⟨root, 0⟩] := by
    dsimp only [σ₃, collectE, collectX]
    split
    · dsimp only [σ₃Raw, resolveRaw, settleE, settleX, realizeImmediateElided]
      rw [enqEv_eq, wσ2_q_root]; rfl
    · exact absurd (Reach.refl root) ‹_›
  have hsel3 : Selectable ([.compEv [0] ⟨root, 0⟩] : List (Event Nat)) (.compEv [0] ⟨root, 0⟩) :=
    ⟨[], [], rfl, fun _ hm => by cases hm⟩
  rcases stage2_reflection_enabled (Auth := WitnessAuth) hv3 hpend3 hqroot3 hsel3 with ⟨σ₄, hs4, hready4⟩
  have hr4 : ReachE WitnessAuth wσ0 wg0 σ₄ g₃ := .step hr3 hs4
  have hv4 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) hr4).1
  rcases stage3_consume_enabled (Auth := WitnessAuth) hv4 hready4 with ⟨σ₅, g₅, hs5, hfin5⟩
  have hr5 : ReachE WitnessAuth wσ0 wg0 σ₅ g₅ := .step hr4 hs5
  have hg3_eq : g₃ ⟨root, 0⟩ = some (.ok, some 99) := by
    dsimp only [g₃, collectGhost]
    have hraw : σ₃Raw.x.ix ⟨root, 0⟩ = some (.pending (.ok, some 99) none) := by
      simp [σ₃Raw, resolveRaw, settleE, settleX, upd]
    rw [hraw, upd_eq]
  have hg5 := ghost_settlement_final hv3 hg3 (.step (.step .refl hs4) hs5) hg3_eq
  exact ⟨σ₅, g₅, hr5, hfin5, hg5⟩

/-- Witness 4 (`G-d2-9`, `G-prog-5`): Await / Rest / Resume — `root` rests (`none`) while child
    handles the request, then resumes and consumes the `Ready` result. -/
theorem witness_await_rest_resume :
    ∃ σ₁ g₁ σ₂ g₂,
      ReachE WitnessAuth wσ0 wg0 σ₁ g₁ ∧
      runOptionalProposal WitnessAuth root (agentBind 0) none σ₁ g₁ σ₁ g₁ ∧
      ReachE WitnessAuth σ₁ g₁ σ₂ g₂ ∧
      σ₂.x.ix ⟨root, 0⟩ = some .finished := by
  rcases witness_request_response with ⟨σ₅, g₅, hr5, hfin5, _⟩
  exact ⟨wσ0, wg0, σ₅, g₅, .refl, ⟨rfl, rfl⟩, hr5, hfin5⟩

/-- Witness 5 (`G-d2-9`, `TR-7`): Tail-Call `Fresh` `Forward` — `root` spawns `x = [0]`,
    `x` receives `MsgEv` and executes `ForwardFresh` to `y = [0, 0]`; `x` becomes `Dead` and is
    collected while `y` SURVIVES live with original `owner = root`! -/
theorem witness_fresh_tail_call_forward :
    ∃ σ g, ReachE WitnessAuth wσ0 wg0 σ g ∧
           σ.x.Dead [0] ∧ Live σ.x.ix [0, 0] ∧
           σ.x.ix ⟨root, 0⟩ = some (.open_ (.queued [0, 0] 1) none) := by
  have hv2 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) wσ2_reach).1
  have hheld : wσ2.x.ix ⟨root, 0⟩ = some (.open_ (.held [0]) none) := by rw [wσ2_ix]; simp
  have hlx : Live wσ2.x.ix [0] := (hv2.vx.open_live ⟨root, 0⟩ (.held [0]) none hheld).2
  have hbx : wσ2.k [0] = some (agentBind 0) := by
    dsimp only [wσ2, processEventE, wσ1, collectE]
    have hl : Live wσ1Raw.x.ix [0] := (wσ1Raw_live_iff [0]).mpr (Or.inr rfl)
    split
    · change upd wσ0.k [0] (some (agentBind 0)) [0] = _
      exact upd_eq _ _ _
    · exact absurd hl ‹_›
  have hnk : wσ2.x.next [0] = some 0 := by
    change upd (upd wσ0.x.next root (some 1)) [0] (some 0) [0] = some 0
    exact upd_eq _ _ _
  have hfreshY : wσ2.x.next (IxId.child ⟨[0], 0⟩) = none := fresh_child_unborn hv2.vx hnk
  let σ₃Raw := forwardFreshRaw wσ2 [0] 0 ⟨root, 0⟩ none (agentBind 0) (some 7)
  let σ₃ := collectE σ₃Raw
  let g₃ := collectGhost σ₃Raw.x (upd wg1 ⟨[0], 0⟩ (some (.ok, none)))
  have hfwd : EffectStep WitnessAuth [0] (.forwardFresh ⟨root, 0⟩ (agentBind 0) (some 7)) wσ2 wg1 σ₃ g₃ :=
    .forwardFresh hlx (by decide) hbx hheld trivial trivial trivial (fun _ _ => trivial) hnk hfreshY
  have hr3 : ReachE WitnessAuth wσ0 wg0 σ₃ g₃ := .step wσ2_reach (.directEffect hfwd)
  have hraw_evN : wσ2.x.evN = 1 := rfl
  have hraw_ix : ∀ i, σ₃Raw.x.ix i =
      if i = ⟨root, 0⟩ then some (.open_ (.queued [0, 0] 1) none)
      else if i = ⟨[0], 0⟩ then some .finished
      else none := by
    intro i
    dsimp only [σ₃Raw, forwardFreshRaw, realizeImmediateElided]
    by_cases h1 : i = ⟨root, 0⟩
    · subst h1; simp [upd, hraw_evN, IxId.child]
    · rw [upd_ne _ _ h1]
      by_cases h2 : i = ⟨[0], 0⟩
      · subst h2; simp [upd, h1]
      · rw [upd_ne _ _ h2, wσ2_ix i]; simp [h1, h2]
  have hraw_live_iff : ∀ z, Live σ₃Raw.x.ix z ↔ z = root ∨ z = [0, 0] := by
    intro z; constructor
    · intro hr; induction hr with
      | refl => exact Or.inl rfl
      | step _ he _ =>
        rcases he with ⟨m, l, o, hm, rfl, rfl⟩
        rw [hraw_ix m] at hm
        by_cases h1 : m = ⟨root, 0⟩
        · simp [h1] at hm; rcases hm with ⟨rfl, rfl⟩; exact Or.inr rfl
        · by_cases h2 : m = ⟨[0], 0⟩ <;> (simp only [h1, h2, ↓reduceIte] at hm; cases hm)
    · rintro (rfl | rfl)
      · exact .refl root
      · exact .step (.refl root) ⟨⟨root, 0⟩, .queued [0, 0] 1, none, by rw [hraw_ix]; simp, rfl, rfl⟩
  have hdeadX : σ₃.x.Dead [0] := by
    refine ⟨?_, ?_⟩
    · show (σ₃.x.next [0]).isSome = true
      dsimp only [σ₃, collectE, collectX, σ₃Raw, forwardFreshRaw, realizeImmediateElided, IxId.child]
      rw [upd_ne _ _ (show ([0] : ExecId) ≠ [0] ++ [0] by decide), upd_eq]; rfl
    · rw [show σ₃ = collectE σ₃Raw from rfl, collectE, live_collect_iff, hraw_live_iff]
      rintro (h | h) <;> cases h
  have hliveY : Live σ₃.x.ix [0, 0] :=
    (live_collect_iff _ _).mpr ((hraw_live_iff [0, 0]).mpr (Or.inr rfl))
  have hix3 : σ₃.x.ix ⟨root, 0⟩ = some (.open_ (.queued [0, 0] 1) none) := by
    dsimp only [σ₃, collectE, collectX]
    rw [hraw_ix ⟨root, 0⟩]; simp only [↓reduceIte]
    split
    · rfl
    · exact absurd (Reach.refl root) ‹_›
  exact ⟨σ₃, g₃, hr3, hdeadX, hliveY, hix3⟩

/-- Witness 6 (`G-d2-9`, `TR-2`, `TR-6`): Cooperative `Emit` + `Resolve` + racing `Withdraw` on
    `Pending` preserving the settled outcome! -/
theorem witness_cooperative_emit_and_withdraw_pending :
    ∃ σ g, ReachE WitnessAuth wσ0 wg0 σ g ∧
           σ.x.ix ⟨root, 0⟩ = some (.pending (.ok, some 77) (some 11)) := by
  have hv2 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) wσ2_reach).1
  have hheld : wσ2.x.ix ⟨root, 0⟩ = some (.open_ (.held [0]) none) := by rw [wσ2_ix]; simp
  have hlx : Live wσ2.x.ix [0] := (hv2.vx.open_live ⟨root, 0⟩ (.held [0]) none hheld).2
  rcases Option.isSome_iff_exists.mp (hv2.vx.live_born [0] hlx) with ⟨k, hnk⟩
  -- Step 1: [0] emits ObsEv(11)
  have hemit : EffectStep WitnessAuth [0] (.emit ⟨root, 0⟩ 11) wσ2 wg1
      (collectE (emitRaw wσ2 [0] k ⟨root, 0⟩ 11))
      (collectGhost (emitRaw wσ2 [0] k ⟨root, 0⟩ 11).x (upd wg1 ⟨[0], k⟩ (some (.ok, none)))) :=
    .emit hlx hheld hnk
  let σ₃ := collectE (emitRaw wσ2 [0] k ⟨root, 0⟩ 11)
  let g₃ := collectGhost (emitRaw wσ2 [0] k ⟨root, 0⟩ 11).x (upd wg1 ⟨[0], k⟩ (some (.ok, none)))
  have hr3 : ReachE WitnessAuth wσ0 wg0 σ₃ g₃ := .step wσ2_reach (.directEffect hemit)
  have hv3 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) hr3).1
  have hheld3 : σ₃.x.ix ⟨root, 0⟩ = some (.open_ (.held [0]) (some 11)) := by
    dsimp only [σ₃, collectE, collectX, emitRaw, realizeImmediateElided]
    rw [upd_eq]; dsimp only
    split
    · rfl
    · exact absurd (Reach.refl root) ‹_›
  -- Step 2: [0] resolves ⟨root, 0⟩ with (.ok, some 77)
  have hlx3 : Live σ₃.x.ix [0] := (hv3.vx.open_live ⟨root, 0⟩ (.held [0]) (some 11) hheld3).2
  rcases Option.isSome_iff_exists.mp (hv3.vx.live_born [0] hlx3) with ⟨k3, hnk3⟩
  let σ₄Raw := resolveRaw σ₃ [0] k3 ⟨root, 0⟩ (some 11) (.ok, some 77)
  let σ₄ := collectE σ₄Raw
  let g₄ := collectGhost σ₄Raw.x (upd (upd g₃ ⟨[0], k3⟩ (some (.ok, none))) ⟨root, 0⟩ (some (.ok, some 77)))
  have hs4 : StepE WitnessAuth σ₃ g₃ σ₄ g₄ :=
    .directEffect (.resolve hlx3 hheld3 (fun _ _ _ => trivial) hnk3)
  have hr4 : ReachE WitnessAuth wσ0 wg0 σ₄ g₄ := .step hr3 hs4
  have hv4 := (reachE_preserves (validE_init (agentBind 0) trivial) (ghostValid_init Nat) hr4).1
  have hpend4 : σ₄.x.ix ⟨root, 0⟩ = some (.pending (.ok, some 77) (some 11)) := by
    dsimp only [σ₄, collectE, collectX, σ₄Raw, resolveRaw, settleE, settleX, realizeImmediateElided]
    rw [upd_eq]; dsimp only
    split
    · rfl
    · exact absurd (Reach.refl root) ‹_›
  -- Step 3: root withdraws ⟨root, 0⟩ while it is Pending — settled result is preserved!
  rcases Option.isSome_iff_exists.mp hv4.vx.root_born with ⟨kr, hnkr⟩
  have hw : EffectStep WitnessAuth root (.withdraw ⟨root, 0⟩) σ₄ g₄
      (collectE (realizeImmediateElided σ₄ root kr))
      (collectGhost (realizeImmediateElided σ₄ root kr).x (upd g₄ ⟨root, kr⟩ (some (.ok, none)))) :=
    .withdrawPending (.refl root) rfl hpend4 hnkr
  have hpres := withdraw_pending_preserves_settled hv4 hpend4 hw
  exact ⟨_, _, .step hr4 (.directEffect hw), hpres⟩

/-- Witness 7 (`G-d2-9`, `TR-19`): Immediate Failed Creation (`InvokeFailImm` → `Pending(.failed, _)`). -/
theorem witness_immediate_failed_creation :
    ∃ σ g, ReachE WitnessAuth wσ0 wg0 σ g ∧
           σ.x.ix ⟨root, 0⟩ = some (.pending (.failed, some 404) none) := by
  have h1 : EffectStep WitnessAuth root (.invokeFailImm (some 404)) wσ0 wg0
      (collectE (realizeImmediateResult wσ0 root 0 (.failed, some 404)))
      (collectGhost (realizeImmediateResult wσ0 root 0 (.failed, some 404)).x
        (upd wg0 ⟨root, 0⟩ (some (.failed, some 404)))) :=
    .invokeFailImm (.refl root) trivial rfl
  refine ⟨_, _, .step .refl (.directEffect h1), ?_⟩
  dsimp only [collectE, collectX, realizeImmediateResult]
  rw [upd_eq]; dsimp only
  split
  · rfl
  · exact absurd (Reach.refl root) ‹_›

/-- Witness 8 (`G-d2-9`, `G-exec-8`, `TR-21`): Non-Agent (`ProviderKind.effect`) execution
    committing a context update through the exact same `StepE.providerCommitStep` envelope! -/
theorem witness_non_agent_context_commit :
    ∃ σ g, ReachE WitnessAuth (SigmaE.init (effectBind 0)) (GhostRes.init Nat) σ g ∧
           σ.k root = some (effectBind 7) := by
  let σ₀ := SigmaE.init (effectBind 0)
  let g₀ := GhostRes.init Nat
  let b0 : Binding Nat WitnessPM := effectBind 0
  let c7 : WitnessPM.Ctx b0.kind := (7 : Nat)
  have hs : StepE WitnessAuth σ₀ g₀
      { σ₀ with k := upd σ₀.k root (some (b0.withCtx c7)) } g₀ :=
    .providerCommitStep (.refl root) rfl trivial trivial .nil
  exact ⟨_, _, .step .refl hs, by simp [upd, Binding.withCtx, b0, effectBind, c7]⟩

/-- Witness 9 (`G-d2-9`, `TR-22`): `Kill` cancelling `[0]`'s open obligation and collecting
    `[0]` to `Dead` in one atomic step! -/
theorem witness_kill_multi_obligation :
    ∃ σ g, ReachE WitnessAuth wσ0 wg0 σ g ∧
           σ.x.Dead [0] ∧ g ⟨root, 0⟩ = some (.cancelled, none) := by
  have hliveY : Live wσ1.x.ix [0] := (live_collect_iff _ _).mpr ((wσ1Raw_live_iff [0]).mpr (Or.inr rfl))
  have hnroot : wσ1.x.next root = some 1 := by
    change upd (upd wσ0.x.next root (some 1)) [0] (some 0) root = some 1
    rw [upd_ne _ _ (show root ≠ [0] by decide), upd_eq]
  have his : IsObligationsOf wσ1.x [0] [⟨root, 0⟩] := by
    refine ⟨by simp, ?_, by simp⟩
    intro i; constructor
    · intro h; simp at h; subst h
      exact ⟨.queued [0] 0, none, by rw [wσ1_ix]; simp, rfl⟩
    · rintro ⟨l, o, hi, hl⟩
      rw [wσ1_ix i] at hi
      by_cases h : i = ⟨root, 0⟩
      · subst h; simp
      · simp [h] at hi
  let σ₂Raw := killRaw wσ1 root 1 [⟨root, 0⟩]
  let σ₂ := collectE σ₂Raw
  let g₂ := collectGhost σ₂Raw.x (cancelListGhost (realizeImmediateElided wσ1 root 1).x
              (upd wg1 ⟨root, 1⟩ (some (.ok, none))) [⟨root, 0⟩])
  have hkill : EffectStep WitnessAuth root (.kill [0]) wσ1 wg1 σ₂ g₂ :=
    .kill (.refl root) hliveY (by intro h; cases h) (Or.inl rfl) his hnroot
  have hr2 : ReachE WitnessAuth wσ0 wg0 σ₂ g₂ := .step wσ1_reach (.directEffect hkill)
  have hraw_ix : ∀ i, σ₂Raw.x.ix i =
      if i = ⟨root, 0⟩ then some (.pending (.cancelled, none) none)
      else if i = ⟨root, 1⟩ then some .finished
      else none := by
    intro i
    have h0 : (realizeImmediateElided wσ1 root 1).x.ix ⟨root, 0⟩ = some (.open_ (.queued [0] 0) none) := by
      simp [realizeImmediateElided, upd_ne _ _ (show (⟨root, 0⟩ : IxId) ≠ ⟨root, 1⟩ by decide), wσ1_ix]
    dsimp only [σ₂Raw, killRaw, cancelListE]
    rw [h0]; dsimp only [cancelListE, settleE, settleX]
    by_cases h1 : i = ⟨root, 0⟩
    · subst h1; simp [upd]
    · rw [upd_ne _ _ h1]
      dsimp only [realizeImmediateElided]
      by_cases h2 : i = ⟨root, 1⟩
      · subst h2; simp [upd, h1]
      · rw [upd_ne _ _ h2, wσ1_ix i]; simp [h1, h2]
  have hdeadY : σ₂.x.Dead [0] := by
    refine ⟨?_, ?_⟩
    · have h0 : (realizeImmediateElided wσ1 root 1).x.ix ⟨root, 0⟩ = some (.open_ (.queued [0] 0) none) := by
        simp [realizeImmediateElided, upd_ne _ _ (show (⟨root, 0⟩ : IxId) ≠ ⟨root, 1⟩ by decide), wσ1_ix]
      show (σ₂.x.next [0]).isSome = true
      dsimp only [σ₂, collectE, collectX, σ₂Raw, killRaw, cancelListE]
      rw [h0]; dsimp only [cancelListE, settleE, settleX, realizeImmediateElided]
      rw [upd_ne _ _ (show ([0] : ExecId) ≠ root by decide)]
      change (upd (upd wσ0.x.next root (some 1)) [0] (some 0) [0]).isSome = true
      rw [upd_eq]; rfl
    · rw [show σ₂ = collectE σ₂Raw from rfl, collectE, live_collect_iff]
      intro hl
      cases hl with
      | step _ he =>
        rcases he with ⟨m, l, o, hm, _, _⟩
        rw [hraw_ix m] at hm
        by_cases h1 : m = ⟨root, 0⟩
        · simp [h1] at hm
        · by_cases h2 : m = ⟨root, 1⟩ <;> simp [h1, h2] at hm
  have hg_eq : g₂ ⟨root, 0⟩ = some (.cancelled, none) := by
    have h0 : (realizeImmediateElided wσ1 root 1).x.ix ⟨root, 0⟩ = some (.open_ (.queued [0] 0) none) := by
      simp [realizeImmediateElided, upd_ne _ _ (show (⟨root, 0⟩ : IxId) ≠ ⟨root, 1⟩ by decide), wσ1_ix]
    dsimp only [g₂, collectGhost]
    rw [hraw_ix ⟨root, 0⟩]; simp only [↓reduceIte, cancelListGhost]
    rw [h0]; dsimp only [cancelListGhost]
    exact upd_eq _ _ _
  exact ⟨σ₂, g₂, hr2, hdeadY, hg_eq⟩

end Entelia.Kernel
