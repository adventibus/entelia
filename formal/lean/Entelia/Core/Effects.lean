module

public import Entelia.Core.Semantics

/-!
  Entelia 0.0.2 — Phase C.3: verified individual Class E Effect proofs (`Entelia.Core.Effects`).

  Each Effect gets
  - a specification theorem: full-state preservation (`ValidFull H P.rightWithin`), ghost validity and
    settlement integrity, projection to the corresponding Kernel `EffectStep` (for every Kernel authority),
    the frame (only `Σ_E` changes), reply reference validity, and the exact effect on interactions and queues;
  - a legality-correspondence theorem: `CoreEffectLegal` ↔ existence of a `CoreEffectStep` realization.

  C.3a: `Consume`, `Emit`, `Withdraw` of a `Pending` interaction (`S13`).
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Kernel

attribute [local instance] Classical.propDecidable

private theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

private theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

/-! ### 0. Auxiliary lemmas for Effects that neither create nor end executions -/

/-- Collection is the identity on an interaction whose raw phase equals its pre-state phase, when the raw state
    has the pre-state's live set (in a valid pre-state, dead owners only hold `Finished` interactions). -/
theorem collectE_ix_of_same {PM : ProviderModel Value} {σ eRaw : SigmaE Value PM} (hv : ValidE σ)
    (hlive : ∀ z, Live eRaw.x.ix z ↔ Live σ.x.ix z) {j : IxId} (hj : eRaw.x.ix j = σ.x.ix j) :
    (collectE eRaw).x.ix j = σ.x.ix j := by
  dsimp only [collectE, collectX]
  rw [hj]
  cases hp : σ.x.ix j with
  | none => rfl
  | some p =>
    dsimp only
    by_cases hl : Live σ.x.ix j.owner
    · rw [ite_pos' ((hlive _).mpr hl)]
    · rw [ite_neg' (fun h => hl ((hlive _).mp h))]
      cases p with
      | open_ l obs => exact absurd (hv.vx.open_live j l obs hp).1 hl
      | pending r obs => exact absurd (hv.vx.pend_ready_live j (Or.inl ⟨r, obs, hp⟩)) hl
      | ready r => exact absurd (hv.vx.pend_ready_live j (Or.inr ⟨r, hp⟩)) hl
      | finished => rfl

/-- Collection keeps the ghost outcome of every interaction that is not `Open` in the raw state. -/
theorem collectGhost_of_not_open {σ : SigmaX Value} {g : GhostRes Value} {i : IxId}
    (h : ∀ l obs, σ.ix i ≠ some (.open_ l obs)) : collectGhost σ g i = g i := by
  unfold collectGhost
  cases hi : σ.ix i with
  | none => rfl
  | some p =>
    cases p with
    | open_ l obs => exact absurd hi (h l obs)
    | _ => rfl

/-- Collection is the identity on a queue equal to the pre-state queue, under the same live set. -/
theorem collectE_q_of_same {PM : ProviderModel Value} {σ eRaw : SigmaE Value PM} (hv : ValidE σ)
    (hlive : ∀ z, Live eRaw.x.ix z ↔ Live σ.x.ix z) {z : ExecId} (hq : eRaw.x.q z = σ.x.q z) :
    (collectE eRaw).x.q z = σ.x.q z := by
  dsimp only [collectE, collectX]
  by_cases hl : Live σ.x.ix z
  · rw [ite_pos' ((hlive z).mpr hl), hq]
  · rw [ite_neg' (fun h => hl ((hlive z).mp h))]
    cases hqs : σ.x.q z with
    | none => rfl
    | some qs => exact absurd ((hv.vx.q_dom z).mp (by rw [hqs]; rfl)) hl

/-- Collection is the identity on Provider contexts when they are unchanged, under the same live set. -/
theorem collectE_k_of_same {PM : ProviderModel Value} {σ eRaw : SigmaE Value PM} (hv : ValidE σ)
    (hlive : ∀ z, Live eRaw.x.ix z ↔ Live σ.x.ix z) (hk : eRaw.k = σ.k) :
    (collectE eRaw).k = σ.k := by
  funext z
  dsimp only [collectE]
  by_cases hl : Live σ.x.ix z
  · rw [ite_pos' ((hlive z).mpr hl), hk]
  · rw [ite_neg' (fun h => hl ((hlive z).mp h))]
    cases hkz : σ.k z with
    | none => rfl
    | some b => exact absurd ((hv.k_dom z).mp (by rw [hkz]; rfl)) hl

/-- Whole-state frame: an Effect changing only `Σ_E` without changing the live set leaves every domain component
    other than `Σ_E` and the entire protocol state unchanged after `Collect_full`, provided every recorded
    delivery still tracks an `Open` interaction. -/
theorem collectFull_withDomE_frame {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {RW : Authority → ExecId → AccessRight → Prop} {σ : FullState PM} {eRaw : SigmaE Value PM}
    (hv : ValidFull H RW σ) (hlive : ∀ z, Live eRaw.x.ix z ↔ Live σ.dom.e.x.ix z)
    (hdelOpen : ∀ j ds, σ.proto.delivery j = some ds → ∃ l obs, (collectE eRaw).x.ix j = some (.open_ l obs)) :
    (collectFull (withDomE σ eRaw)).dom = { σ.dom with e := collectE eRaw } ∧
    (collectFull (withDomE σ eRaw)).proto = σ.proto := by
  have hL : ∀ z, Live (withDomE σ eRaw).dom.e.x.ix z ↔ Live σ.dom.e.x.ix z := hlive
  refine ⟨?_, ?_⟩
  · dsimp only [collectFull, withDomE]
    congr 1
    funext z
    by_cases hl : Live σ.dom.e.x.ix z
    · rw [ite_pos' ((hlive z).mpr hl)]
    · rw [ite_neg' (fun h => hl ((hlive z).mp h))]
      cases he : σ.dom.env z with
      | none => rfl
      | some e => exact absurd ((hv.vcomp.env_dom z).mp (by rw [he]; rfl)).1 hl
  · dsimp only [collectFull, withDomE]
    cases hp : σ.proto with
    | mk ses wk asg ne del rv rc =>
      have hses : ∀ a u, ses a u → Live σ.dom.e.x.ix u := fun a u h =>
        (hv.vproto.sessions_auth a u (by rw [hp]; exact h)).1
      have hne : ∀ z, (ne z).isSome ↔ Live σ.dom.e.x.ix z := fun z => by
        have := hv.vproto.nextEpoch_dom z; rw [hp] at this; exact this
      have hrv : ∀ z, (rv z).isSome ↔ Live σ.dom.e.x.ix z := fun z => by
        have := hv.vproto.rev_dom z; rw [hp] at this; exact this
      have has : ∀ z ae, asg z = some ae → Live σ.dom.e.x.ix z := fun z ae h =>
        (hv.vproto.assign_valid z ae (by rw [hp]; exact h)).1
      have hdl : ∀ j ds, del j = some ds → ∃ l obs, (collectE eRaw).x.ix j = some (.open_ l obs) :=
        fun j ds h => hdelOpen j ds (by rw [hp]; exact h)
      congr 1
      · funext a u; apply propext
        exact ⟨fun h => h.2, fun h => ⟨(hlive u).mpr (hses a u h), h⟩⟩
      · funext z
        by_cases hl : Live σ.dom.e.x.ix z
        · rw [ite_pos' ((hlive z).mpr hl)]
        · rw [ite_neg' (fun h => hl ((hlive z).mp h))]
          cases ha : asg z with
          | none => rfl
          | some ae => exact absurd (has z ae ha) hl
      · funext z
        by_cases hl : Live σ.dom.e.x.ix z
        · rw [ite_pos' ((hlive z).mpr hl)]
        · rw [ite_neg' (fun h => hl ((hlive z).mp h))]
          cases hn : ne z with
          | none => rfl
          | some _ => exact absurd ((hne z).mp (by rw [hn]; rfl)) hl
      · funext j
        cases hd : del j with
        | none => split <;> first | rfl | exact hd
        | some ds =>
          rcases hdl j ds hd with ⟨l, obs, hj⟩
          simp only [hj]
          exact hd
      · funext z
        by_cases hl : Live σ.dom.e.x.ix z
        · rw [ite_pos' ((hlive z).mpr hl)]
        · rw [ite_neg' (fun h => hl ((hlive z).mp h))]
          cases hr : rv z with
          | none => rfl
          | some _ => exact absurd ((hrv z).mp (by rw [hr]; rfl)) hl

/-- The `Delivery` premise of `validFull_collect_of_domE` for a `withDomE` raw state whose open interactions are
    open at the same location in the pre-state (no new dispatch target appears). -/
theorem delivery_premise_of_open {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {RW : Authority → ExecId → AccessRight → Prop} {σ : FullState PM} {eRaw : SigmaE Value PM}
    (hv : ValidFull H RW σ)
    (hopen : ∀ j l obs ds, eRaw.x.ix j = some (.open_ l obs) → σ.proto.delivery j = some ds →
      ∃ obs', σ.dom.e.x.ix j = some (.open_ l obs')) :
    ∀ i l obs ds, (withDomE σ eRaw).dom.e.x.ix i = some (.open_ l obs) →
      Live (withDomE σ eRaw).dom.e.x.ix i.owner → (withDomE σ eRaw).proto.delivery i = some ds →
      match ds with
      | .uncertain => True
      | .dispatched x w ep => Pin (withDomE σ eRaw).dom.e.x x i ∧ (withDomE σ eRaw).proto.assign x = some ⟨w, ep⟩ := by
  intro i l obs ds hi _ hd
  rcases hv.vproto.delivery_valid i ds hd with ⟨_, hds⟩
  cases ds with
  | uncertain => trivial
  | dispatched x w ep =>
    rcases hds with ⟨⟨obs0, hpin⟩, hass⟩
    rcases hopen i l obs _ hi hd with ⟨obs', hi'⟩
    rw [hpin] at hi'; cases hi'
    exact ⟨⟨obs, hi⟩, hass⟩

/-- Adding obligation edges never kills an execution. -/
theorem live_of_edge_sub {σ₁ σ₂ : IxId → Option (Phase Value)}
    (hE : ∀ a b, Edge σ₁ a b → Edge σ₂ a b) {z : ExecId} (h : Live σ₁ z) : Live σ₂ z := by
  induction h with
  | refl => exact .refl root
  | step _ he ih => exact .step ih (hE _ _ he)

/-- Removing (only) outgoing obligation edges of `s` keeps `s` live: a path to `s` never needs an edge out of `s`. -/
theorem live_source_of_edges {σ₁ σ₂ : IxId → Option (Phase Value)} {s : ExecId}
    (hE : ∀ a b, Edge σ₁ a b → a ≠ s → Edge σ₂ a b) (h : Live σ₁ s) : Live σ₂ s := by
  have key : ∀ z, Reach σ₁ root z → Reach σ₂ root z ∨ Reach σ₂ root s := by
    intro z hz
    induction hz with
    | refl => exact Or.inl (.refl root)
    | step _ he ih =>
      rename_i u w _
      by_cases hus : u = s
      · subst hus; rcases ih with ih | ih <;> exact Or.inr ih
      · rcases ih with ih | ih
        · exact Or.inl (.step ih (hE _ _ he hus))
        · exact Or.inr ih
  rcases key s h with h' | h' <;> exact h'

/-- Frame of `Collect_full` over a raw state that changes only `Σ_E` and `Delivery` of `σ` (possibly shrinking the
    live set): registry, scopes, object store, allocation, pins, workers and receipts are unchanged; environments,
    revisions, epochs, assignments and sessions are only pruned (a surviving entry is the pre-state entry). -/
theorem collectFull_domE_frame {PM : ProviderModel Value} {σ raw : FullState PM}
    (hdom : raw.dom = { σ.dom with e := raw.dom.e })
    (hproto : raw.proto = { σ.proto with delivery := raw.proto.delivery }) :
    (collectFull raw).dom.reg = σ.dom.reg ∧ (collectFull raw).dom.scopes = σ.dom.scopes ∧
    (collectFull raw).dom.objs = σ.dom.objs ∧ (collectFull raw).dom.allocO = σ.dom.allocO ∧
    (collectFull raw).dom.pins = σ.dom.pins ∧
    (collectFull raw).proto.workers = σ.proto.workers ∧ (collectFull raw).proto.receipts = σ.proto.receipts ∧
    (∀ z e, (collectFull raw).dom.env z = some e → σ.dom.env z = some e) ∧
    (∀ z r, (collectFull raw).proto.rev z = some r → σ.proto.rev z = some r) ∧
    (∀ z ep, (collectFull raw).proto.nextEpoch z = some ep → σ.proto.nextEpoch z = some ep) ∧
    (∀ z ae, (collectFull raw).proto.assign z = some ae → σ.proto.assign z = some ae) ∧
    (∀ a u, (collectFull raw).proto.sessions a u → σ.proto.sessions a u) := by
  have henv : raw.dom.env = σ.dom.env := (congrArg SigmaDom.env hdom).trans rfl
  have hrv : raw.proto.rev = σ.proto.rev := (congrArg SigmaProto.rev hproto).trans rfl
  have hne : raw.proto.nextEpoch = σ.proto.nextEpoch := (congrArg SigmaProto.nextEpoch hproto).trans rfl
  have has : raw.proto.assign = σ.proto.assign := (congrArg SigmaProto.assign hproto).trans rfl
  have hses : raw.proto.sessions = σ.proto.sessions := (congrArg SigmaProto.sessions hproto).trans rfl
  refine ⟨(congrArg SigmaDom.reg hdom).trans rfl, (congrArg SigmaDom.scopes hdom).trans rfl,
    (congrArg SigmaDom.objs hdom).trans rfl, (congrArg SigmaDom.allocO hdom).trans rfl,
    (congrArg SigmaDom.pins hdom).trans rfl, (congrArg SigmaProto.workers hproto).trans rfl,
    (congrArg SigmaProto.receipts hproto).trans rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro z e h; rw [← henv]; exact (collectFull_env_some h).1
  · intro z r h; rw [collectFull_rev] at h; rw [← hrv]; split at h
    · exact h
    · cases h
  · intro z ep h; rw [collectFull_nextEpoch] at h; rw [← hne]; split at h
    · exact h
    · cases h
  · intro z ae h; rw [collectFull_assign] at h; rw [← has]; split at h
    · exact h
    · cases h
  · intro a u h; rw [← hses]; exact h.2

/-- `CancelAll` leaves every interaction outside the list unchanged. -/
theorem cancelListE_ix_not_mem {PM : ProviderModel Value} :
    ∀ (σ : SigmaE Value PM) (is : List IxId) {j : IxId}, j ∉ is → (cancelListE σ is).x.ix j = σ.x.ix j
  | _, [], _, _ => rfl
  | σ, a :: rest, j, hj => by
    simp only [List.mem_cons, not_or] at hj
    simp only [cancelListE]
    rw [cancelListE_ix_not_mem _ rest hj.2]
    split
    · simp only [settleE, settleX]; rw [upd_ne _ _ hj.1]
    · rfl

/-- `CancelAll` never changes grants. -/
theorem cancelListE_grants {PM : ProviderModel Value} :
    ∀ (σ : SigmaE Value PM) (is : List IxId), (cancelListE σ is).x.grants = σ.x.grants
  | _, [] => rfl
  | σ, a :: rest => by
    simp only [cancelListE]; rw [cancelListE_grants _ rest]
    split <;> rfl

/-- `CancelAll` ghost leaves every interaction outside the list unchanged. -/
theorem cancelListGhost_not_mem :
    ∀ (σ : SigmaX Value) (g : GhostRes Value) (is : List IxId) {j : IxId}, j ∉ is → cancelListGhost σ g is j = g j
  | _, _, [], _, _ => rfl
  | σ, g, a :: rest, j, hj => by
    simp only [List.mem_cons, not_or] at hj
    simp only [cancelListGhost]
    rw [cancelListGhost_not_mem _ _ rest hj.2]
    cases hσ : σ.ix a with
    | none => rfl
    | some p => cases p with
      | open_ l obs => exact upd_ne _ _ hj.1
      | _ => rfl

/-- `CancelAll` over a duplicate-free list records `(Cancelled, none)` for every listed interaction that is `Open`
    (`D2` §1.5 `Cancel`, `TR-22`). -/
theorem cancelListGhost_mem :
    ∀ (σ : SigmaX Value) (g : GhostRes Value) (is : List IxId) {j : IxId}, is.Nodup → j ∈ is →
      (∃ l obs, σ.ix j = some (.open_ l obs)) → cancelListGhost σ g is j = some (.cancelled, none)
  | _, _, [], _, _, hj, _ => by cases hj
  | σ, g, a :: rest, j, hnd, hj, ⟨l, obs, hjo⟩ => by
    rcases List.nodup_cons.mp hnd with ⟨hna, hnd'⟩
    simp only [cancelListGhost]
    by_cases hja : j = a
    · subst hja
      rw [cancelListGhost_not_mem _ _ rest hna]
      simp only [hjo, upd_eq]
    · have hjr : j ∈ rest := (List.mem_cons.mp hj).resolve_left hja
      cases hσ : σ.ix a with
      | none => exact cancelListGhost_mem _ _ rest hnd' hjr ⟨l, obs, hjo⟩
      | some p => cases p with
        | open_ l0 obs0 =>
          refine cancelListGhost_mem _ _ rest hnd' hjr ⟨l, obs, ?_⟩
          simp only [settleX]; rw [upd_ne _ _ hja]; exact hjo
        | _ => exact cancelListGhost_mem _ _ rest hnd' hjr ⟨l, obs, hjo⟩

/-- Validity after `Collect_full` of a fresh-child initialization `withFreshChild σ eRaw y Env_y` (`D2` §1.5
    `RealizeOpen(Fresh)`, `G-link-13`): given a valid pre-state, the Kernel validity of the collected raw state, an
    unborn, non-root identity `y`, the coupling `K'(y) = (p_y, s_y, c_{y,0})` with a `BuildEnv` result `Env_y` in an
    active scope, and premises on the new queue/phase values only for the raw state, the collected state is valid.
    The coupling of Context, Environment, revision, epoch and retained references is discharged by the
    `BuildEnv` lemmas; the raw state itself is never required to be valid. -/
theorem validFull_collect_freshChild {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {RW : Authority → ExecId → AccessRight → Prop} {σ : FullState PM} {eRaw : SigmaE Value PM}
    {y : ExecId} {eChild : ExecEnv} {bChild : Binding Value PM}
    {k : DefKey} {scope : ScopeId} {Ap As Ab Aq : Authority} {cands : DefKey → Prop} {lam : LinkSpec}
    {cProf cOv : Option Value}
    (hv : ValidFull H RW σ) (hve : ValidE (collectE eRaw))
    (hyBorn : σ.dom.e.x.next y = none) (hyRoot : y ≠ root)
    (hLiveSub : ∀ z, Live eRaw.x.ix z → Live σ.dom.e.x.ix z ∨ z = y)
    (hky : eRaw.k y = some bChild) (hk : ∀ z, z ≠ y → eRaw.k z = σ.dom.e.k z)
    (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope Ap As Ab Aq cands lam cProf cOv bChild eChild)
    (hscope : σ.dom.scopes scope)
    (hgr : ∀ gr, gr ∈ eRaw.x.grants → gr ∈ σ.dom.e.x.grants)
    (hqroots : ∀ o z qs e, eRaw.x.q z = some qs → e ∈ qs → o ∈ eventRefs e → (σ.dom.objs o).isSome)
    (hixroots : ∀ o j p, eRaw.x.ix j = some p → o ∈ phaseRefs p → (σ.dom.objs o).isSome)
    (hdel : ∀ j l obs ds, eRaw.x.ix j = some (.open_ l obs) → σ.proto.delivery j = some ds →
      ∃ obs', σ.dom.e.x.ix j = some (.open_ l obs')) :
    ValidFull H RW (collectFull (withFreshChild σ eRaw y eChild)) := by
  have hyNotLive : ¬ Live σ.dom.e.x.ix y := fun hl => by
    have hb := hv.ve.vx.live_born y hl; dsimp only [SigmaX.Born] at hb; rw [hyBorn] at hb; cases hb
  have hdomU : ∀ o, (σ.dom.objs.domUnit o).isSome → (σ.dom.objs o).isSome :=
    fun o h => (Objects.domUnit_isSome σ.dom.objs o).mp h
  refine validFull_of_collectFull_ve hve hv.vreg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    change (upd σ.dom.env y (some eChild) z).isSome ↔ z ≠ root
    by_cases hzy : z = y
    · subst hzy; simp [upd_eq, hyRoot]
    · rw [upd_ne _ _ hzy, hv.vcomp.env_dom]
      rcases hLiveSub z hz with hl | hEq
      · exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
      · exact absurd hEq hzy
  · intro z e _ he
    change upd σ.dom.env y (some eChild) z = some e at he
    by_cases hzy : z = y
    · subst hzy; rw [upd_eq] at he; cases he
      rcases buildEnv_def_match hbuild with ⟨d, st, hd, hst, hnr, hkd, hsp⟩
      exact ⟨d, st, bChild, hd, hst, hnr, hky, hkd, hsp⟩
    · rw [upd_ne _ _ hzy] at he
      rcases hv.vcomp.env_def_match z e he with ⟨d, st, b, hd, hst, hnr, hb, hkd, hsp⟩
      exact ⟨d, st, b, hd, hst, hnr, by rw [show (withFreshChild σ eRaw y eChild).dom.e.k z = σ.dom.e.k z from hk z hzy]; exact hb, hkd, hsp⟩
  · intro z e _ he
    change upd σ.dom.env y (some eChild) z = some e at he
    by_cases hzy : z = y
    · subst hzy; rw [upd_eq] at he; cases he; change σ.dom.scopes _; rw [hbuild.scope_eq]; exact hscope
    · rw [upd_ne _ _ hzy] at he; exact hv.vcomp.env_scope_live z e he
  · intro z e d _ he hd
    change upd σ.dom.env y (some eChild) z = some e at he
    by_cases hzy : z = y
    · subst hzy; rw [upd_eq] at he; cases he; exact ((buildEnv_comp_entry hbuild).1 d hd).1
    · rw [upd_ne _ _ hzy] at he; exact hv.vcomp.env_bindings z e d he hd
  · intro z e k' _ he hc
    change upd σ.dom.env y (some eChild) z = some e at he
    by_cases hzy : z = y
    · subst hzy; rw [upd_eq] at he; cases he; exact (buildEnv_comp_entry hbuild).2 k' hc
    · rw [upd_ne _ _ hzy] at he; exact hv.vcomp.env_cands_live z e k' he hc
  · intro z e d _ he hd
    change upd σ.dom.env y (some eChild) z = some e at he
    by_cases hzy : z = y
    · subst hzy; rw [upd_eq] at he; cases he; exact ((buildEnv_comp_entry hbuild).1 d hd).2
    · rw [upd_ne _ _ hzy] at he; exact hv.vcomp.env_cfg_valid z e d he hd
  · intro a b rt hm _ e he
    change upd σ.dom.env y (some eChild) a = some e at he
    have hm0 := hgr _ hm
    by_cases hay : a = y
    · subst hay; exact absurd (hv.ve.vx.grants_live _ _ _ hm0).1 hyNotLive
    · rw [upd_ne _ _ hay] at he; exact hv.vcomp.grants_within a b rt hm0 e he
  · refine ⟨hv.vdata.objs_sub_alloc, fun o ho => ?_⟩
    rcases ho with (⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩) | hp | hr
    · exact hqroots o z qs e hq hm hro
    · exact hixroots o j p hj hro
    · change eRaw.k z = some b at hb
      by_cases hzy : z = y
      · subst hzy; rw [hky] at hb; cases hb
        exact hdomU o (buildEnv_ctxRefs_valid hv.vreg hbuild o hro)
      · rw [hk z hzy] at hb; exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
    · change upd σ.dom.env y (some eChild) z = some e at he
      by_cases hzy : z = y
      · subst hzy; rw [upd_eq] at he; cases he; exact hdomU o (buildEnv_frozenRefs_valid hbuild o hro)
      · rw [upd_ne _ _ hzy] at he; exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
    · exact hv.vdata.retained_live o (Or.inr (Or.inl hp))
    · exact hv.vdata.retained_live o (Or.inr (Or.inr hr))
  · intro a u _ hs
    rcases hv.vproto.sessions_auth a u hs with ⟨hlu, b, hb, hka⟩
    have huy : u ≠ y := fun h => by subst h; exact hyNotLive hlu
    exact ⟨b, by rw [show (withFreshChild σ eRaw y eChild).dom.e.k u = σ.dom.e.k u from hk u huy]; exact hb, hka⟩
  · intro z hz
    change (upd σ.proto.nextEpoch y (some 0) z).isSome
    by_cases hzy : z = y
    · subst hzy; simp [upd_eq]
    · rw [upd_ne _ _ hzy]
      rcases hLiveSub z hz with hl | hEq
      · exact (hv.vproto.nextEpoch_dom z).mpr hl
      · exact absurd hEq hzy
  · intro z hz
    change (upd σ.proto.rev y (some 0) z).isSome
    by_cases hzy : z = y
    · subst hzy; simp [upd_eq]
    · rw [upd_ne _ _ hzy]
      rcases hLiveSub z hz with hl | hEq
      · exact (hv.vproto.rev_dom z).mpr hl
      · exact absurd hEq hzy
  · intro z ae _ ha
    rcases hv.vproto.assign_valid z ae ha with ⟨hlz, ⟨wc, hwc, hoff⟩, ⟨ne, hne, hlt⟩⟩
    have hzy : z ≠ y := fun h => by subst h; exact hyNotLive hlz
    refine ⟨⟨wc, hwc, fun e d he hd => ?_⟩, ⟨ne, ?_, hlt⟩⟩
    · change upd σ.dom.env y (some eChild) z = some e at he
      rw [upd_ne _ _ hzy] at he; exact hoff e d he hd
    · change upd σ.proto.nextEpoch y (some 0) z = some ne; rw [upd_ne _ _ hzy]; exact hne
  · intro j l obs ds hj _ hd
    change σ.proto.delivery j = some ds at hd
    rcases hv.vproto.delivery_valid j ds hd with ⟨_, hds⟩
    cases ds with
    | uncertain => trivial
    | dispatched z w ep =>
      rcases hds with ⟨⟨obs0, hpin⟩, hass⟩
      rcases hdel j l obs _ hj hd with ⟨obs', hj'⟩
      rw [hpin] at hj'; cases hj'
      exact ⟨⟨obs, hj⟩, hass⟩

/-- Frame of `Collect_full` after a fresh-child initialization: registry, scopes, object store, allocation, pins,
    workers, receipts, sessions and delivery are unchanged; for every `z ≠ y`, environments, revisions and epochs
    are only pruned; if the child is live after the step, it carries exactly `Env_y`, revision `0` and epoch `0`. -/
theorem collectFull_freshChild_frame {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {RW : Authority → ExecId → AccessRight → Prop} {σ : FullState PM} {eRaw : SigmaE Value PM}
    {y : ExecId} {eChild : ExecEnv} (hv : ValidFull H RW σ)
    (hLiveSup : ∀ z, Live σ.dom.e.x.ix z → Live eRaw.x.ix z) :
    let σ' := collectFull (withFreshChild σ eRaw y eChild)
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    σ'.proto.sessions = σ.proto.sessions ∧ σ'.proto.assign = σ.proto.assign ∧
    (∀ z, z ≠ y → σ'.dom.env z = σ.dom.env z ∧ σ'.proto.rev z = σ.proto.rev z ∧
      σ'.proto.nextEpoch z = σ.proto.nextEpoch z) ∧
    (Live eRaw.x.ix y → σ'.dom.env y = some eChild ∧ σ'.proto.rev y = some 0 ∧ σ'.proto.nextEpoch y = some 0) := by
  intro σ'
  have deadNone : ∀ {α : Type} (f : ExecId → Option α) (z : ExecId), ((f z).isSome → Live σ.dom.e.x.ix z) →
      (if Live eRaw.x.ix z then f z else none) = f z := by
    intro α f z hf
    by_cases hl : Live σ.dom.e.x.ix z
    · rw [ite_pos' (hLiveSup z hl)]
    · split
      · rfl
      · cases h : f z with
        | none => rfl
        | some _ => exact absurd (hf (by rw [h]; rfl)) hl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · funext a u; apply propext
    exact ⟨fun h => h.2, fun h => ⟨hLiveSup u (hv.vproto.sessions_auth a u h).1, h⟩⟩
  · funext z
    exact deadNone σ.proto.assign z (fun h => by
      rcases Option.isSome_iff_exists.mp h with ⟨ae, hae⟩; exact (hv.vproto.assign_valid z ae hae).1)
  · intro z hzy
    refine ⟨?_, ?_, ?_⟩
    · show (if Live eRaw.x.ix z then upd σ.dom.env y (some eChild) z else none) = σ.dom.env z
      rw [upd_ne _ _ hzy]
      exact deadNone σ.dom.env z (fun h => ((hv.vcomp.env_dom z).mp h).1)
    · show (if Live eRaw.x.ix z then upd σ.proto.rev y (some 0) z else none) = σ.proto.rev z
      rw [upd_ne _ _ hzy]
      exact deadNone σ.proto.rev z (fun h => (hv.vproto.rev_dom z).mp h)
    · show (if Live eRaw.x.ix z then upd σ.proto.nextEpoch y (some 0) z else none) = σ.proto.nextEpoch z
      rw [upd_ne _ _ hzy]
      exact deadNone σ.proto.nextEpoch z (fun h => (hv.vproto.nextEpoch_dom z).mp h)
  · intro hy
    refine ⟨?_, ?_, ?_⟩
    · show (if Live eRaw.x.ix y then upd σ.dom.env y (some eChild) y else none) = _
      rw [ite_pos' hy, upd_eq]
    · show (if Live eRaw.x.ix y then upd σ.proto.rev y (some 0) y else none) = _
      rw [ite_pos' hy, upd_eq]
    · show (if Live eRaw.x.ix y then upd σ.proto.nextEpoch y (some 0) y else none) = _
      rw [ite_pos' hy, upd_eq]

/-! ### 0b. Authority-preserving Kernel authorization (`K-1`, `A-1`) -/

/-- Core authority behind a Kernel-gated operation, evaluated in a full Core state `σf`, on the typed Core operation
    that realizes it. Kernel effects not gated by `Auth` (Call, Forward Existing, Emit, Resolve, Withdraw, Consume)
    carry their authority structurally inside the Kernel rule (grants or intrinsic interaction rights). -/
def CoreKAuthorized {PM : ProviderModel Value} (P : FullAuthPolicy PM)
    (σf : FullState PM) (x : ExecId) : KOp Value PM → Prop
  | .eff (.kill y) => P.authorized σf x (.effect (.kill y))
  | .eff (.spawnFresh _ body) =>
      (∃ k scope aReq cProf cOv lam, P.authorized σf x (.effect (.createRoot k scope aReq cProf cOv lam body))) ∨
      (∃ bid aReq cfgOv lamOv, P.authorized σf x (.effect (.invokeBinding bid aReq cfgOv lamOv body)))
  | .eff (.invokeFailImm _) =>
      ∃ bid aReq cfgOv lamOv body, P.authorized σf x (.effect (.invokeBinding bid aReq cfgOv lamOv body))
  | .eff (.forwardFresh i _ body) =>
      ∃ bid aReq cfgOv lamOv, P.authorized σf x (.effect (.forwardFresh i bid aReq cfgOv lamOv body))
  | .eff _ => True
  | .mgmt (.grant rec y r) =>
      P.delegate_auth σf x rec y r ∧ (∀ er, σf.dom.env rec = some er → P.rightWithin er.ceiling y r) ∧
      P.targetPermits σf rec y r
  | .mgmt (.revoke gs) =>
      (∃ rec y r, gs = [(rec, y, r)] ∧
        (x = root ∨ x = rec ∨ x = y ∨ P.authorized σf x (.revokeAccess rec y r))) ∨
      (∃ y aNew ey, σf.dom.env y = some ey ∧
        (x = root ∨ GrantOK P σf x y .restrict ∨ P.authorized σf x (.restrict y aNew)) ∧
        gs = restrictPruned P σf y (ey.ceiling.meet aNew))
  | .mgmt (.cancelAll is) =>
      ∃ s, P.authorized σf x (.revokeScope s) ∧ σf.dom.scopes s ∧ IsScopeObligations σf s is

/-- **Authority-preserving Kernel authorization**: a Kernel operation is authorized at `σE` iff some full Core state
    projecting to `σE` authorizes it under the Core policy (replaces the former structural `fun _ _ _ => True`). -/
def CoreKernelAuth {PM : ProviderModel Value} (P : FullAuthPolicy PM) : AuthPred Value PM :=
  fun σE x op => ∃ σf : FullState PM, σf.projE = σE ∧ CoreKAuthorized P σf x op

/-! ### 1. `Consume(x, i)` (`D2` §2.6) -/

/-- **Consume specification.** From a valid state, `Consume(x, i)` of a `Ready(r)` interaction owned by `x`:
    preserves `ValidFull` and ghost validity, never forgets a settled outcome, projects to the Kernel `consume`
    step, changes only `Σ_E`, replies `Some(enc(r))` with valid references, finishes `i` and the elided
    interaction `j = (x, N(x))` (recorded `(Ok, none)`), and leaves every other interaction, every queue and every
    Provider context unchanged. -/
theorem consume_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.consume i) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    (∀ Auth : AuthPred Value PM, EffectStep Auth x (.consume i) σ.projE g σ'.projE g') ∧
    σ'.dom = { σ.dom with e := σ'.dom.e } ∧ σ'.proto = σ.proto ∧
    (∀ val, v = some val → ∀ o ∈ val.refs, (σ'.dom.objs o).isSome) ∧
    ∃ r n, σ.dom.e.x.ix i = some (.ready r) ∧ σ.dom.e.x.next x = some n ∧ v = some (encResult r) ∧
      σ'.dom.e.x.ix i = some .finished ∧ σ'.dom.e.x.ix ⟨x, n⟩ = some .finished ∧
      g' ⟨x, n⟩ = some (.ok, none) ∧ σ'.dom.e.x.next x = some (n + 1) ∧
      (∀ j, j ≠ i → j ≠ ⟨x, n⟩ → σ'.dom.e.x.ix j = σ.dom.e.x.ix j) ∧
      σ'.dom.e.x.q = σ.dom.e.x.q ∧ σ'.dom.e.k = σ.dom.e.k := by
  cases hs with
  | consume hlx hown hi hnx =>
    rename_i r n
    have hke : EffectStep (fun _ _ _ => True) x (.consume i) σ.dom.e g
        (collectE (consumeRaw σ.dom.e x n i))
        (collectGhost (consumeRaw σ.dom.e x n i).x (upd g ⟨x, n⟩ (some (.ok, none)))) :=
      .consume hlx hown hi hnx
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hni : i ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hi; cases hi
    -- the raw state has the pre-state's live set: `Ready` and `Finished` carry no edges
    have hLive : ∀ z, Live (consumeRaw σ.dom.e x n i).x.ix z ↔ Live σ.dom.e.x.ix z := by
      have hedge : ∀ a b, Edge (consumeRaw σ.dom.e x n i).x.ix a b ↔ Edge σ.dom.e.x.ix a b := by
        intro a b; constructor
        · rintro ⟨j, l, obs, hj, rfl, rfl⟩
          simp only [consumeRaw, realizeImmediateElided] at hj
          by_cases hji : j = i
          · subst hji; rw [upd_eq] at hj; cases hj
          · rw [upd_ne _ _ hji] at hj
            by_cases hjn : j = ⟨x, n⟩
            · subst hjn; rw [upd_eq] at hj; cases hj
            · rw [upd_ne _ _ hjn] at hj; exact ⟨j, l, obs, hj, rfl, rfl⟩
        · rintro ⟨j, l, obs, hj, rfl, rfl⟩
          have hji : j ≠ i := fun h => by rw [h, hi] at hj; cases hj
          have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
          refine ⟨j, l, obs, ?_, rfl, rfl⟩
          simp only [consumeRaw, realizeImmediateElided]
          rw [upd_ne _ _ hji, upd_ne _ _ hjn]; exact hj
      exact live_of_edge_iff hedge
    have hrawIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → (consumeRaw σ.dom.e x n i).x.ix j = σ.dom.e.x.ix j := by
      intro j hji hjn; simp only [consumeRaw, realizeImmediateElided]; rw [upd_ne _ _ hji, upd_ne _ _ hjn]
    have hcIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → (collectE (consumeRaw σ.dom.e x n i)).x.ix j = σ.dom.e.x.ix j :=
      fun j hji hjn => collectE_ix_of_same hv.ve hLive (hrawIx j hji hjn)
    have hlo : Live σ.dom.e.x.ix x := hlx
    have hcIxI : (collectE (consumeRaw σ.dom.e x n i)).x.ix i = some .finished := by
      have hr : (consumeRaw σ.dom.e x n i).x.ix i = some .finished := by
        simp only [consumeRaw, realizeImmediateElided, upd_eq]
      dsimp only [collectE, collectX]
      rw [hr]; dsimp only
      rw [ite_pos' ((hLive i.owner).mpr (hown ▸ hlo))]
    have hcIxN : (collectE (consumeRaw σ.dom.e x n i)).x.ix ⟨x, n⟩ = some .finished := by
      have hr : (consumeRaw σ.dom.e x n i).x.ix ⟨x, n⟩ = some .finished := by
        simp only [consumeRaw, realizeImmediateElided, upd_ne _ _ hni.symm, upd_eq]
      dsimp only [collectE, collectX]
      rw [hr]; dsimp only
      rw [ite_pos' ((hLive x).mpr hlo)]
    have hdelOpen : ∀ j ds, σ.proto.delivery j = some ds →
        ∃ l obs, (collectE (consumeRaw σ.dom.e x n i)).x.ix j = some (.open_ l obs) := by
      intro j ds hd
      rcases (hv.vproto.delivery_valid j ds hd).1 with ⟨l, obs, hj⟩
      have hji : j ≠ i := fun h => by rw [h, hi] at hj; cases hj
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
      exact ⟨l, obs, by rw [hcIx j hji hjn]; exact hj⟩
    rcases collectFull_withDomE_frame hv hLive hdelOpen with ⟨hdomF, hprotoF⟩
    have hk : (consumeRaw σ.dom.e x n i).k = σ.dom.e.k := rfl
    have hqRaw : (consumeRaw σ.dom.e x n i).x.q = σ.dom.e.x.q := rfl
    have hVF : ValidFull H P.rightWithin (collectFull (withDomE σ (consumeRaw σ.dom.e x n i))) := by
      refine validFull_collect_of_domE hv rfl rfl hve' (fun z h => (hLive z).mp h)
        (fun z b0 _ hb0 => ⟨b0, by rw [show (withDomE σ (consumeRaw σ.dom.e x n i)).dom.e.k = σ.dom.e.k from hk]; exact hb0,
          rfl, HEq.rfl⟩)
        (fun gr hm => hm) ?_ ?_
      · intro o ho
        apply hv.vdata.retained_live o
        refine Or.inl ?_
        rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
        · exact Or.inl ⟨z, qs, e, hq, hm, hro⟩
        · by_cases hji : j = i
          · subst hji
            simp only [withDomE, consumeRaw, realizeImmediateElided, upd_eq] at hj
            cases hj; simp [phaseRefs] at hro
          · by_cases hjn : j = ⟨x, n⟩
            · subst hjn
              simp only [withDomE, consumeRaw, realizeImmediateElided, upd_ne _ _ (Ne.symm hni), upd_eq] at hj
              cases hj; simp [phaseRefs] at hro
            · rw [show (withDomE σ (consumeRaw σ.dom.e x n i)).dom.e.x.ix j = σ.dom.e.x.ix j from
                hrawIx j hji hjn] at hj
              exact Or.inr (Or.inl ⟨j, p, hj, hro⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))
      · refine delivery_premise_of_open hv (fun j l obs _ hj _ => ?_)
        have hji : j ≠ i := fun h => by
          subst h; simp only [consumeRaw, realizeImmediateElided, upd_eq] at hj; cases hj
        have hjn : j ≠ ⟨x, n⟩ := fun h => by
          subst h; simp only [consumeRaw, realizeImmediateElided, upd_ne _ _ (Ne.symm hni), upd_eq] at hj; cases hj
        exact ⟨obs, by rw [← hrawIx j hji hjn]; exact hj⟩
    refine ⟨hVF, hg', hgm, fun Auth => .consume hlx hown hi hnx, hdomF, hprotoF, ?_, r, n, hi, hnx, rfl,
      hcIxI, hcIxN, ?_, upd_eq _ _ _, hcIx, ?_, ?_⟩
    · intro val hval o ho
      cases hval
      have hro : o ∈ phaseRefs (Phase.ready r) := by
        rcases encResult_refs_sub r o ho with ⟨w, hw, hwo⟩
        simp only [phaseRefs, optValRefs, hw]; exact hwo
      exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨i, .ready r, hi, hro⟩)))
    · rw [collectGhost_of_not_open (fun l obs h => by
        simp only [consumeRaw, realizeImmediateElided, upd_ne _ _ hni.symm, upd_eq] at h; cases h)]
      exact upd_eq _ _ _
    · funext z; exact collectE_q_of_same hv.ve hLive (congrFun hqRaw z)
    · exact collectE_k_of_same hv.ve hLive hk

/-- **Consume legality correspondence.** `CoreEffectLegal` for `Consume(x, i)` holds exactly when a
    `CoreEffectStep` realization exists (soundness of the guard and existence of the realization). -/
theorem consume_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.consume i) ↔ ∃ σ' g' v, CoreEffectStep H P x (.consume i) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hown, ⟨r, hi⟩, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .consume hlx hown hi hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | consume hlx hown hi hnx => exact ⟨hlx, hown, ⟨_, hi⟩, by rw [hnx]; rfl⟩

/-! ### 2. `Emit(x, i, v)` (`D2` §2.3) -/

/-- **Emit specification.** From a valid state, `Emit(x, i, obs)` on an interaction `i` held by `x`: preserves
    `ValidFull` and ghost validity, never forgets a settled outcome, projects to the Kernel `emit` step, changes
    only `Σ_E`, replies `none`; `i` stays `Open(Held(x), Some(obs))` (unsettled), the elided interaction
    `j = (x, N(x))` is finished with `(Ok, none)`, exactly one `ObsEv(evN, x, i, Some(obs))` is appended to
    `Q(owner(i))`, and every other interaction, every other queue and every Provider context is unchanged. -/
theorem emit_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {obs : Value} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.emit i obs) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    (∀ Auth : AuthPred Value PM, EffectStep Auth x (.emit i obs) σ.projE g σ'.projE g') ∧
    σ'.dom = { σ.dom with e := σ'.dom.e } ∧ σ'.proto = σ.proto ∧ v = none ∧
    ∃ prev n, σ.dom.e.x.ix i = some (.open_ (.held x) prev) ∧ σ.dom.e.x.next x = some n ∧
      σ'.dom.e.x.ix i = some (.open_ (.held x) (some obs)) ∧ g' i = g i ∧
      σ'.dom.e.x.ix ⟨x, n⟩ = some .finished ∧ g' ⟨x, n⟩ = some (.ok, none) ∧
      σ'.dom.e.x.next x = some (n + 1) ∧ σ'.dom.e.x.evN = σ.dom.e.x.evN + 1 ∧
      (∀ j, j ≠ i → j ≠ ⟨x, n⟩ → σ'.dom.e.x.ix j = σ.dom.e.x.ix j) ∧
      σ'.dom.e.x.q i.owner = (σ.dom.e.x.q i.owner).map (· ++ [.obsEv σ.dom.e.x.evN x i (some obs)]) ∧
      (∀ z, z ≠ i.owner → σ'.dom.e.x.q z = σ.dom.e.x.q z) ∧ σ'.dom.e.k = σ.dom.e.k := by
  cases hs with
  | emit hlx hi hrefs htrans hnx =>
    rename_i prev n
    have hke : EffectStep (fun _ _ _ => True) x (.emit i obs) σ.dom.e g
        (collectE (emitRaw σ.dom.e x n i obs))
        (collectGhost (emitRaw σ.dom.e x n i obs).x (upd g ⟨x, n⟩ (some (.ok, none)))) :=
      .emit hlx hi hnx
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hni : i ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hi; cases hi
    have hlOwn : Live σ.dom.e.x.ix i.owner := (hv.ve.vx.open_live i _ _ hi).1
    have hrawI : (emitRaw σ.dom.e x n i obs).x.ix i = some (.open_ (.held x) (some obs)) := by
      simp only [emitRaw, realizeImmediateElided, upd_eq]
    have hrawN : (emitRaw σ.dom.e x n i obs).x.ix ⟨x, n⟩ = some .finished := by
      simp only [emitRaw, realizeImmediateElided, upd_ne _ _ hni.symm, upd_eq]
    have hrawIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → (emitRaw σ.dom.e x n i obs).x.ix j = σ.dom.e.x.ix j := by
      intro j hji hjn; simp only [emitRaw, realizeImmediateElided]; rw [upd_ne _ _ hji, upd_ne _ _ hjn]
    -- same live set: `i` stays held by `x`, the elided interaction is `Finished`
    have hLive : ∀ z, Live (emitRaw σ.dom.e x n i obs).x.ix z ↔ Live σ.dom.e.x.ix z := by
      have hedge : ∀ a b, Edge (emitRaw σ.dom.e x n i obs).x.ix a b ↔ Edge σ.dom.e.x.ix a b := by
        intro a b; constructor
        · rintro ⟨j, l, o, hj, rfl, rfl⟩
          by_cases hji : j = i
          · subst hji; rw [hrawI] at hj; cases hj; exact ⟨j, .held x, prev, hi, rfl, rfl⟩
          · by_cases hjn : j = ⟨x, n⟩
            · subst hjn; rw [hrawN] at hj; cases hj
            · rw [hrawIx j hji hjn] at hj; exact ⟨j, l, o, hj, rfl, rfl⟩
        · rintro ⟨j, l, o, hj, rfl, rfl⟩
          by_cases hji : j = i
          · subst hji; rw [hi] at hj; cases hj; exact ⟨j, .held x, some obs, hrawI, rfl, rfl⟩
          · have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
            exact ⟨j, l, o, by rw [hrawIx j hji hjn]; exact hj, rfl, rfl⟩
      exact live_of_edge_iff hedge
    have hcIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → (collectE (emitRaw σ.dom.e x n i obs)).x.ix j = σ.dom.e.x.ix j :=
      fun j hji hjn => collectE_ix_of_same hv.ve hLive (hrawIx j hji hjn)
    have hcIxI : (collectE (emitRaw σ.dom.e x n i obs)).x.ix i = some (.open_ (.held x) (some obs)) := by
      dsimp only [collectE, collectX]; rw [hrawI]; dsimp only
      rw [ite_pos' ((hLive i.owner).mpr hlOwn)]
    have hcIxN : (collectE (emitRaw σ.dom.e x n i obs)).x.ix ⟨x, n⟩ = some .finished := by
      dsimp only [collectE, collectX]; rw [hrawN]; dsimp only
      rw [ite_pos' ((hLive x).mpr hlx)]
    have hdelOpen : ∀ j ds, σ.proto.delivery j = some ds →
        ∃ l o, (collectE (emitRaw σ.dom.e x n i obs)).x.ix j = some (.open_ l o) := by
      intro j ds hd
      rcases (hv.vproto.delivery_valid j ds hd).1 with ⟨l, o, hj⟩
      by_cases hji : j = i
      · subst hji; exact ⟨_, _, hcIxI⟩
      · have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
        exact ⟨l, o, by rw [hcIx j hji hjn]; exact hj⟩
    rcases collectFull_withDomE_frame hv hLive hdelOpen with ⟨hdomF, hprotoF⟩
    have hk : (emitRaw σ.dom.e x n i obs).k = σ.dom.e.k := rfl
    have hqRaw : (emitRaw σ.dom.e x n i obs).x.q =
        enqEv σ.dom.e.x.q i.owner (.obsEv σ.dom.e.x.evN x i (some obs)) := rfl
    have hVF : ValidFull H P.rightWithin (collectFull (withDomE σ (emitRaw σ.dom.e x n i obs))) := by
      refine validFull_collect_of_domE hv rfl rfl hve' (fun z h => (hLive z).mp h)
        (fun z b0 _ hb0 => ⟨b0, by rw [show (withDomE σ (emitRaw σ.dom.e x n i obs)).dom.e.k = σ.dom.e.k from hk]; exact hb0,
          rfl, HEq.rfl⟩)
        (fun gr hm => hm) ?_ ?_
      · intro o ho
        have hnew : o ∈ obs.refs → (σ.dom.objs o).isSome := hrefs o
        rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
        · change (emitRaw σ.dom.e x n i obs).x.q z = some qs at hq
          rw [hqRaw] at hq
          by_cases hzo : z = i.owner
          · subst hzo
            simp only [enqEv, beq_self_eq_true, ↓reduceIte] at hq
            cases hq0 : σ.dom.e.x.q i.owner with
            | none => rw [hq0] at hq; cases hq
            | some qs0 =>
              rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
              rcases List.mem_append.mp hm with hm0 | hm1
              · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨i.owner, qs0, e, hq0, hm0, hro⟩))
              · simp only [List.mem_singleton] at hm1; subst hm1
                exact hnew (by simpa [eventRefs, optValRefs] using hro)
          · rw [enqEv_ne _ _ hzo] at hq
            exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
        · change (emitRaw σ.dom.e x n i obs).x.ix j = some p at hj
          by_cases hji : j = i
          · subst hji; rw [hrawI] at hj; cases hj
            exact hnew (by simpa [phaseRefs, optValRefs] using hro)
          · by_cases hjn : j = ⟨x, n⟩
            · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs] at hro
            · rw [hrawIx j hji hjn] at hj
              exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
      · refine delivery_premise_of_open hv (fun j l o _ hj _ => ?_)
        by_cases hji : j = i
        · subst hji; rw [hrawI] at hj; cases hj; exact ⟨prev, hi⟩
        · have hjn : j ≠ ⟨x, n⟩ := fun h => by subst h; rw [hrawN] at hj; cases hj
          exact ⟨o, by rw [← hrawIx j hji hjn]; exact hj⟩
    refine ⟨hVF, hg', hgm, fun Auth => .emit hlx hi hnx, hdomF, hprotoF, rfl, prev, n, hi, hnx,
      hcIxI, ?_, hcIxN, ?_, upd_eq _ _ _, rfl, hcIx, ?_, ?_, ?_⟩
    · -- `i` stays open (unsettled): its ghost is unchanged
      show collectGhost (emitRaw σ.dom.e x n i obs).x (upd g ⟨x, n⟩ (some (.ok, none))) i = g i
      unfold collectGhost; rw [hrawI]; dsimp only
      rw [ite_pos' ((hLive i.owner).mpr hlOwn), upd_ne _ _ hni]
    · show collectGhost (emitRaw σ.dom.e x n i obs).x (upd g ⟨x, n⟩ (some (.ok, none))) ⟨x, n⟩ = _
      rw [collectGhost_of_not_open (fun l o h => by rw [hrawN] at h; cases h)]
      exact upd_eq _ _ _
    · show (collectE (emitRaw σ.dom.e x n i obs)).x.q i.owner = _
      dsimp only [collectE, collectX]
      rw [ite_pos' ((hLive i.owner).mpr hlOwn), hqRaw]
      simp [enqEv]
    · intro z hz
      exact collectE_q_of_same hv.ve hLive (by rw [hqRaw, enqEv_ne _ _ hz])
    · exact collectE_k_of_same hv.ve hLive hk

/-- **Emit legality correspondence.** -/
theorem emit_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {obs : Value} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.emit i obs) ↔ ∃ σ' g' v, CoreEffectStep H P x (.emit i obs) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, ⟨prev, hi⟩, hrefs, htrans, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .emit hlx hi hrefs htrans hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | emit hlx hi hrefs htrans hnx => exact ⟨hlx, ⟨_, hi⟩, hrefs, htrans, by rw [hnx]; rfl⟩

/-! ### 3. `Withdraw(x, i)` of a `Pending` interaction (`D2` §2.5, `S13`, `TR-6`, `TF-16`) -/

/-- **WithdrawPending specification (`S13`).** From a valid state, `Withdraw(x, i)` where `i` is owned by `x` and
    already `Pending(r, obs)`: preserves `ValidFull` and ghost validity, never forgets a settled outcome, projects
    to the Kernel `withdraw` step, replies `none`, and leaves the ORIGINAL interaction untouched — `i` stays
    `Pending(r, obs)` with its ghost outcome, its `CompEv` stays queued (every queue is unchanged) and `Delivery` is
    unchanged (the whole protocol state is) — while only the withdrawal's own interaction `j = (x, N(x))` is
    realized, `Finished` with `(Ok, none)`. Every other interaction and every Provider context is unchanged. -/
theorem withdrawPending_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {r : Result Value} {obs : Option Value}
    {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hpend : σ.dom.e.x.ix i = some (.pending r obs))
    (hs : CoreEffectStep H P x (.withdraw i) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r', g j = some r' → g' j = some r') ∧
    (∀ Auth : AuthPred Value PM, EffectStep Auth x (.withdraw i) σ.projE g σ'.projE g') ∧
    σ'.dom = { σ.dom with e := σ'.dom.e } ∧ σ'.proto = σ.proto ∧ v = none ∧
    σ'.dom.e.x.ix i = some (.pending r obs) ∧ g' i = g i ∧ σ'.dom.e.x.q = σ.dom.e.x.q ∧
    ∃ n, σ.dom.e.x.next x = some n ∧
      σ'.dom.e.x.ix ⟨x, n⟩ = some .finished ∧ g' ⟨x, n⟩ = some (.ok, none) ∧
      σ'.dom.e.x.next x = some (n + 1) ∧
      (∀ j, j ≠ ⟨x, n⟩ → σ'.dom.e.x.ix j = σ.dom.e.x.ix j) ∧ σ'.dom.e.k = σ.dom.e.k := by
  cases hs with
  | withdrawOpen hlx hown hi hnx => rw [hpend] at hi; cases hi
  | withdrawPending hlx hown hi hnx =>
    rename_i r' obs' n
    rw [hpend] at hi; cases hi
    have hke : EffectStep (fun _ _ _ => True) x (.withdraw i) σ.dom.e g
        (collectE (realizeImmediateElided σ.dom.e x n))
        (collectGhost (realizeImmediateElided σ.dom.e x n).x (upd g ⟨x, n⟩ (some (.ok, none)))) :=
      .withdrawPending hlx hown hpend hnx
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    rcases realizeImmediateElided_preserves hv.ve hg hnx with ⟨_, _, hLive, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hni : i ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hpend; cases hpend
    have hrawN : (realizeImmediateElided σ.dom.e x n).x.ix ⟨x, n⟩ = some .finished := by
      simp only [realizeImmediateElided, upd_eq]
    have hrawIx : ∀ j, j ≠ ⟨x, n⟩ → (realizeImmediateElided σ.dom.e x n).x.ix j = σ.dom.e.x.ix j := by
      intro j hjn; simp only [realizeImmediateElided]; rw [upd_ne _ _ hjn]
    have hcIx : ∀ j, j ≠ ⟨x, n⟩ → (collectE (realizeImmediateElided σ.dom.e x n)).x.ix j = σ.dom.e.x.ix j :=
      fun j hjn => collectE_ix_of_same hv.ve hLive (hrawIx j hjn)
    have hcIxN : (collectE (realizeImmediateElided σ.dom.e x n)).x.ix ⟨x, n⟩ = some .finished := by
      dsimp only [collectE, collectX]; rw [hrawN]; dsimp only
      rw [ite_pos' ((hLive x).mpr hlx)]
    have hdelOpen : ∀ j ds, σ.proto.delivery j = some ds →
        ∃ l o, (collectE (realizeImmediateElided σ.dom.e x n)).x.ix j = some (.open_ l o) := by
      intro j ds hd
      rcases (hv.vproto.delivery_valid j ds hd).1 with ⟨l, o, hj⟩
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
      exact ⟨l, o, by rw [hcIx j hjn]; exact hj⟩
    rcases collectFull_withDomE_frame hv hLive hdelOpen with ⟨hdomF, hprotoF⟩
    have hk : (realizeImmediateElided σ.dom.e x n).k = σ.dom.e.k := rfl
    have hVF : ValidFull H P.rightWithin (collectFull (withDomE σ (realizeImmediateElided σ.dom.e x n))) := by
      refine validFull_collect_of_domE hv rfl rfl hve' (fun z h => (hLive z).mp h)
        (fun z b0 _ hb0 => ⟨b0, by
          rw [show (withDomE σ (realizeImmediateElided σ.dom.e x n)).dom.e.k = σ.dom.e.k from hk]; exact hb0,
          rfl, HEq.rfl⟩)
        (fun gr hm => hm) ?_ ?_
      · intro o ho
        rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
        · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
        · change (realizeImmediateElided σ.dom.e x n).x.ix j = some p at hj
          by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs] at hro
          · rw [hrawIx j hjn] at hj
            exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
      · refine delivery_premise_of_open hv (fun j l o _ hj _ => ?_)
        have hjn : j ≠ ⟨x, n⟩ := fun h => by subst h; rw [hrawN] at hj; cases hj
        exact ⟨o, by rw [← hrawIx j hjn]; exact hj⟩
    refine ⟨hVF, hg', hgm, fun Auth => .withdrawPending hlx hown hpend hnx, hdomF, hprotoF, rfl,
      (hcIx i hni).trans hpend, ?_, ?_, n, hnx, hcIxN, ?_,
      upd_eq _ _ _, hcIx, collectE_k_of_same hv.ve hLive hk⟩
    · show collectGhost (realizeImmediateElided σ.dom.e x n).x (upd g ⟨x, n⟩ (some (.ok, none))) i = g i
      rw [collectGhost_of_not_open (fun l o h => by rw [hrawIx i hni, hpend] at h; cases h), upd_ne _ _ hni]
    · funext z; exact collectE_q_of_same hv.ve hLive rfl
    · show collectGhost (realizeImmediateElided σ.dom.e x n).x (upd g ⟨x, n⟩ (some (.ok, none))) ⟨x, n⟩ = _
      rw [collectGhost_of_not_open (fun l o h => by rw [hrawN] at h; cases h)]
      exact upd_eq _ _ _

/-- **WithdrawPending legality correspondence.** For an interaction that is `Pending`, `CoreEffectLegal` for
    `Withdraw(x, i)` holds exactly when a `CoreEffectStep` realization exists. -/
theorem withdrawPending_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {r : Result Value} {obs : Option Value} {σ : FullState PM} (g : GhostRes Value)
    (hpend : σ.dom.e.x.ix i = some (.pending r obs)) :
    CoreEffectLegal H P σ x (.withdraw i) ↔ ∃ σ' g' v, CoreEffectStep H P x (.withdraw i) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hown, _, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .withdrawPending hlx hown hpend hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | withdrawOpen hlx hown hi hnx => exact ⟨hlx, hown, Or.inl ⟨_, _, hi⟩, by rw [hnx]; rfl⟩
    | withdrawPending hlx hown hi hnx => exact ⟨hlx, hown, Or.inr ⟨_, _, hi⟩, by rw [hnx]; rfl⟩

/-! ### 4. `Call(x, Existing(y), v)` (`D2` §2.1) -/

/-- **CallExisting specification.** From a valid state, `Call(x, Existing(y), body)`: preserves `ValidFull` and ghost
    validity, settlement integrity, projects to the Kernel `callExisting` step, changes only `Σ_E` (the live set is
    unchanged: the new obligation edge `x → y` targets a live execution), was authorized by `ρ` or a grant within
    `x`'s current ceiling, replies `Some(enc(j))` (reference-free) for the fresh interaction `j = (x, N(x))`, which is
    `Open(Queued(y, evN), none)` and unsettled, with exactly one `MsgEv(evN, x, body)` appended to `Q(y)`; every
    other interaction, queue and Provider context is unchanged. -/
theorem callExisting_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x y : ExecId} {body : Option Value} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.callExisting y body) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    (∀ Auth : AuthPred Value PM, EffectStep Auth x (.callExisting y body) σ.projE g σ'.projE g') ∧
    σ'.dom = { σ.dom with e := σ'.dom.e } ∧ σ'.proto = σ.proto ∧
    (x = root ∨ GrantOK P σ x y .call) ∧
    (∀ val, v = some val → ∀ o ∈ val.refs, (σ'.dom.objs o).isSome) ∧
    ∃ n, σ.dom.e.x.next x = some n ∧ v = some (encIxId ⟨x, n⟩) ∧
      σ'.dom.e.x.ix ⟨x, n⟩ = some (.open_ (.queued y σ.dom.e.x.evN) none) ∧ g' ⟨x, n⟩ = none ∧
      σ'.dom.e.x.next x = some (n + 1) ∧ σ'.dom.e.x.evN = σ.dom.e.x.evN + 1 ∧
      σ'.dom.e.x.q y = (σ.dom.e.x.q y).map (· ++ [.msgEv σ.dom.e.x.evN x body]) ∧
      (∀ z, z ≠ y → σ'.dom.e.x.q z = σ.dom.e.x.q z) ∧
      (∀ j, j ≠ ⟨x, n⟩ → σ'.dom.e.x.ix j = σ.dom.e.x.ix j) ∧ σ'.dom.e.k = σ.dom.e.k := by
  cases hs with
  | callExisting hlx hly hyE hauth hscope hby hval hnx =>
    rename_i n
    have hke : EffectStep (fun _ _ _ => True) x (.callExisting y body) σ.dom.e g
        (collectE (realizeOpenExisting σ.dom.e x y n body))
        (collectGhost (realizeOpenExisting σ.dom.e x y n body).x g) :=
      .callExisting hlx hly (hauth.imp id (fun h => h.1)) hby hnx
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hrawN : (realizeOpenExisting σ.dom.e x y n body).x.ix ⟨x, n⟩ =
        some (.open_ (.queued y σ.dom.e.x.evN) none) := by
      simp only [realizeOpenExisting, upd_eq]
    have hrawIx : ∀ j, j ≠ ⟨x, n⟩ → (realizeOpenExisting σ.dom.e x y n body).x.ix j = σ.dom.e.x.ix j := by
      intro j hjn; simp only [realizeOpenExisting]; rw [upd_ne _ _ hjn]
    have hLive : ∀ z, Live (realizeOpenExisting σ.dom.e x y n body).x.ix z ↔ Live σ.dom.e.x.ix z := by
      intro z; constructor
      · intro hz; induction hz with
        | refl => exact .refl root
        | step _ he ih =>
          rcases he with ⟨j, l, obs, hj, rfl, rfl⟩
          by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj; exact hly
          · rw [hrawIx j hjn] at hj; exact .step ih ⟨j, l, obs, hj, rfl, rfl⟩
      · exact live_of_edge_sub (fun a b ⟨j, l, obs, hj, ha, hb⟩ => ⟨j, l, obs, by
          have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
          rw [hrawIx j hjn]; exact hj, ha, hb⟩)
    have hcIx : ∀ j, j ≠ ⟨x, n⟩ → (collectE (realizeOpenExisting σ.dom.e x y n body)).x.ix j = σ.dom.e.x.ix j :=
      fun j hjn => collectE_ix_of_same hv.ve hLive (hrawIx j hjn)
    have hcIxN : (collectE (realizeOpenExisting σ.dom.e x y n body)).x.ix ⟨x, n⟩ =
        some (.open_ (.queued y σ.dom.e.x.evN) none) := by
      dsimp only [collectE, collectX]; rw [hrawN]; dsimp only
      rw [ite_pos' ((hLive x).mpr hlx)]
    have hdelOpen : ∀ j ds, σ.proto.delivery j = some ds →
        ∃ l o, (collectE (realizeOpenExisting σ.dom.e x y n body)).x.ix j = some (.open_ l o) := by
      intro j ds hd
      rcases (hv.vproto.delivery_valid j ds hd).1 with ⟨l, o, hj⟩
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
      exact ⟨l, o, by rw [hcIx j hjn]; exact hj⟩
    rcases collectFull_withDomE_frame hv hLive hdelOpen with ⟨hdomF, hprotoF⟩
    have hk : (realizeOpenExisting σ.dom.e x y n body).k = σ.dom.e.k := rfl
    have hqRaw : (realizeOpenExisting σ.dom.e x y n body).x.q = enqEv σ.dom.e.x.q y (.msgEv σ.dom.e.x.evN x body) := rfl
    have hVF : ValidFull H P.rightWithin (collectFull (withDomE σ (realizeOpenExisting σ.dom.e x y n body))) := by
      refine validFull_collect_of_domE hv rfl rfl hve' (fun z h => (hLive z).mp h)
        (fun z b0 _ hb0 => ⟨b0, by
          rw [show (withDomE σ (realizeOpenExisting σ.dom.e x y n body)).dom.e.k = σ.dom.e.k from hk]; exact hb0,
          rfl, HEq.rfl⟩)
        (fun gr hm => hm) ?_ ?_
      · intro o ho
        rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
        · change (realizeOpenExisting σ.dom.e x y n body).x.q z = some qs at hq
          rw [hqRaw] at hq
          by_cases hzy : z = y
          · subst hzy
            simp only [enqEv, beq_self_eq_true, ↓reduceIte] at hq
            cases hq0 : σ.dom.e.x.q z with
            | none => rw [hq0] at hq; cases hq
            | some qs0 =>
              rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
              rcases List.mem_append.mp hm with hm0 | hm1
              · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs0, e, hq0, hm0, hro⟩))
              · simp only [List.mem_singleton] at hm1; subst hm1
                cases hb : body with
                | none => simp [eventRefs, optValRefs, hb] at hro
                | some bv => simp [eventRefs, optValRefs, hb] at hro; exact (hval bv hb).1 o hro
          · rw [enqEv_ne _ _ hzy] at hq
            exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
        · change (realizeOpenExisting σ.dom.e x y n body).x.ix j = some p at hj
          by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs, optValRefs] at hro
          · rw [hrawIx j hjn] at hj
            exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
      · refine delivery_premise_of_open hv (fun j l o _ hj hd => ?_)
        have hjn : j ≠ ⟨x, n⟩ := fun h => by
          subst h; rcases (hv.vproto.delivery_valid _ _ hd).1 with ⟨_, _, h0⟩; rw [hfresh] at h0; cases h0
        exact ⟨o, by rw [← hrawIx j hjn]; exact hj⟩
    have hlyLive : Live σ.dom.e.x.ix y := hly
    refine ⟨hVF, hg', hgm, fun Auth => .callExisting hlx hly (hauth.imp id (fun h => h.1)) hby hnx, hdomF, hprotoF,
      hauth, ?_, n, hnx, rfl, hcIxN, ?_, upd_eq _ _ _, rfl, ?_, ?_, hcIx, collectE_k_of_same hv.ve hLive hk⟩
    · intro val hval' o ho; cases hval'; simp [encIxId_refs] at ho
    · show collectGhost (realizeOpenExisting σ.dom.e x y n body).x g ⟨x, n⟩ = none
      unfold collectGhost; rw [hrawN]; dsimp only
      rw [ite_pos' ((hLive x).mpr hlx)]; exact hg.none_none _ hfresh
    · show (collectE (realizeOpenExisting σ.dom.e x y n body)).x.q y = _
      dsimp only [collectE, collectX]
      rw [ite_pos' ((hLive y).mpr hlyLive), hqRaw]
      simp [enqEv]
    · intro z hz
      exact collectE_q_of_same hv.ve hLive (by rw [hqRaw, enqEv_ne _ _ hz])

/-- **CallExisting legality correspondence.** -/
theorem callExisting_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x y : ExecId} {body : Option Value} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.callExisting y body) ↔
      ∃ σ' g' v, CoreEffectStep H P x (.callExisting y body) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hly, hyE, hauth, hscope, hby, hval, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .callExisting hlx hly hyE hauth hscope hby hval hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | callExisting hlx hly hyE hauth hscope hby hval hnx =>
      exact ⟨hlx, hly, hyE, hauth, hscope, hby, hval, by rw [hnx]; rfl⟩

/-! ### 5. `Resolve(x, i, r)` (`D2` §2.4) -/

/-- **Resolve specification.** From a valid state, `Resolve(x, i, r)` on an interaction `i` held by `x`: preserves
    `ValidFull` and ghost validity, settlement integrity, projects to the Kernel `resolve` step, and leaves the
    registry, scopes, object store, allocation, pins, workers and receipts unchanged while environments,
    revisions, epochs, assignments and sessions are only pruned (`x` may be collected once its obligation is
    gone). The settlement is immutable and exact: `g' i = some r`; the owner of `i` stays live, `i` becomes
    `Pending(r, obs)` (same identity and owner) and exactly one `CompEv(x, i)` is appended to `Q(owner(i))`;
    `Delivery(i)` is removed; the elided interaction `j = (x, N(x))` is recorded `(Ok, none)`; reply `none`. -/
theorem resolve_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {r : Result Value} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.resolve i r) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r', g j = some r' → g' j = some r') ∧
    (∀ Auth : AuthPred Value PM, EffectStep Auth x (.resolve i r) σ.projE g σ'.projE g') ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    (∀ z e, σ'.dom.env z = some e → σ.dom.env z = some e) ∧
    (∀ z rv, σ'.proto.rev z = some rv → σ.proto.rev z = some rv) ∧ v = none ∧
    ∃ obs n, σ.dom.e.x.ix i = some (.open_ (.held x) obs) ∧ σ.dom.e.x.next x = some n ∧
      g' i = some r ∧ Live σ'.dom.e.x.ix i.owner ∧ σ'.dom.e.x.ix i = some (.pending r obs) ∧
      σ'.dom.e.x.q i.owner = (σ.dom.e.x.q i.owner).map (· ++ [.compEv x i]) ∧
      σ'.proto.delivery i = none ∧ g' ⟨x, n⟩ = some (.ok, none) := by
  cases hs with
  | resolve hlx hi hout hval hnx =>
    rename_i obs n
    have hke : EffectStep (fun _ _ _ => True) x (.resolve i r) σ.dom.e g
        (collectE (resolveRaw σ.dom.e x n i obs r))
        (collectGhost (resolveRaw σ.dom.e x n i obs r).x (upd (upd g ⟨x, n⟩ (some (.ok, none))) i (some r))) :=
      .resolve hlx hi hout hnx
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hni : i ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hi; cases hi
    have hrawI : (resolveRaw σ.dom.e x n i obs r).x.ix i = some (.pending r obs) := by
      simp only [resolveRaw, settleE, settleX, upd_eq]
    have hrawN : (resolveRaw σ.dom.e x n i obs r).x.ix ⟨x, n⟩ = some .finished := by
      simp only [resolveRaw, settleE, settleX, realizeImmediateElided]; rw [upd_ne _ _ hni.symm, upd_eq]
    have hrawIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → (resolveRaw σ.dom.e x n i obs r).x.ix j = σ.dom.e.x.ix j := by
      intro j hji hjn; simp only [resolveRaw, settleE, settleX, realizeImmediateElided]
      rw [upd_ne _ _ hji, upd_ne _ _ hjn]
    have hqRaw : (resolveRaw σ.dom.e x n i obs r).x.q = enqEv σ.dom.e.x.q i.owner (.compEv x i) := rfl
    have hLiveSub : ∀ z, Live (resolveRaw σ.dom.e x n i obs r).x.ix z → Live σ.dom.e.x.ix z := by
      intro z hz; induction hz with
      | refl => exact .refl root
      | step _ he ih =>
        rcases he with ⟨j, l, o, hj, hown, rfl⟩
        by_cases hji : j = i
        · subst hji; rw [hrawI] at hj; cases hj
        · by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj
          · rw [hrawIx j hji hjn] at hj; exact .step ih ⟨j, l, o, hj, hown, rfl⟩
    -- the owner of `i` only loses its outgoing edge `owner(i) → x`, so it stays live
    have hOwnLive : Live (resolveRaw σ.dom.e x n i obs r).x.ix i.owner := by
      refine live_source_of_edges (fun a b ⟨j, l, o, hj, ha, hb⟩ hne => ⟨j, l, o, ?_, ha, hb⟩)
        (hv.ve.vx.open_live i _ _ hi).1
      have hji : j ≠ i := fun h => hne (by rw [← ha, h])
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
      rw [hrawIx j hji hjn]; exact hj
    let raw := withDomEClearDeliv σ (resolveRaw σ.dom.e x n i obs r) i
    have hVF : ValidFull H P.rightWithin (collectFull raw) := by
      refine validFull_collect_of_domE hv rfl rfl hve' hLiveSub
        (fun z b0 _ hb0 => ⟨b0, hb0, rfl, HEq.rfl⟩) (fun gr hm => hm) ?_ ?_
      · intro o ho
        rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
        · change (resolveRaw σ.dom.e x n i obs r).x.q z = some qs at hq
          rw [hqRaw] at hq
          by_cases hzo : z = i.owner
          · subst hzo
            simp only [enqEv, beq_self_eq_true, ↓reduceIte] at hq
            cases hq0 : σ.dom.e.x.q i.owner with
            | none => rw [hq0] at hq; cases hq
            | some qs0 =>
              rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
              rcases List.mem_append.mp hm with hm0 | hm1
              · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨i.owner, qs0, e, hq0, hm0, hro⟩))
              · simp only [List.mem_singleton] at hm1; subst hm1; simp [eventRefs] at hro
          · rw [enqEv_ne _ _ hzo] at hq
            exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
        · change (resolveRaw σ.dom.e x n i obs r).x.ix j = some p at hj
          by_cases hji : j = i
          · subst hji; rw [hrawI] at hj; cases hj
            simp only [phaseRefs, List.mem_append] at hro
            rcases hro with hrr | hrobs
            · cases hr2 : r.2 with
              | none => rw [hr2] at hrr; cases hrr
              | some rv => rw [hr2] at hrr; exact (hval rv hr2).1 o hrr
            · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, .open_ (.held x) obs, hi, hrobs⟩)))
          · by_cases hjn : j = ⟨x, n⟩
            · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs] at hro
            · rw [hrawIx j hji hjn] at hj
              exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
      · intro j l o ds hj _ hds
        change upd σ.proto.delivery i none j = some ds at hds
        by_cases hji : j = i
        · subst hji; rw [upd_eq] at hds; cases hds
        · rw [upd_ne _ _ hji] at hds
          have hjn : j ≠ ⟨x, n⟩ := fun h => by
            subst h; rcases (hv.vproto.delivery_valid _ ds hds).1 with ⟨_, _, h0⟩; rw [hfresh] at h0; cases h0
          cases ds with
          | uncertain => trivial
          | dispatched z w ep =>
            rcases (hv.vproto.delivery_valid j _ hds).2 with ⟨⟨o0, hpin⟩, hass⟩
            change (resolveRaw σ.dom.e x n i obs r).x.ix j = some (.open_ l o) at hj
            rw [hrawIx j hji hjn, hpin] at hj; cases hj
            exact ⟨⟨o, by change (resolveRaw σ.dom.e x n i obs r).x.ix j = _; rw [hrawIx j hji hjn]; exact hpin⟩, hass⟩
    rcases collectFull_domE_frame (σ := σ) (raw := raw) rfl rfl with ⟨hreg, hsc, hobj, hal, hpn, hwk, hrc, henv, hrv, _⟩
    refine ⟨hVF, hg', hgm, fun Auth => .resolve hlx hi hout hnx, hreg, hsc, hobj, hal, hpn, hwk, hrc, henv, hrv, rfl,
      obs, n, hi, hnx, ?_, (live_collectFull_iff raw _).mpr hOwnLive, ?_, ?_, ?_, ?_⟩
    · show collectGhost (resolveRaw σ.dom.e x n i obs r).x _ i = _
      rw [collectGhost_of_not_open (fun l o h => by rw [hrawI] at h; cases h), upd_eq]
    · show (collectE (resolveRaw σ.dom.e x n i obs r)).x.ix i = _
      dsimp only [collectE, collectX]; rw [hrawI]; dsimp only; rw [ite_pos' hOwnLive]
    · show (collectE (resolveRaw σ.dom.e x n i obs r)).x.q i.owner = _
      dsimp only [collectE, collectX]; rw [ite_pos' hOwnLive, hqRaw]; simp [enqEv]
    · show (match (collectE (resolveRaw σ.dom.e x n i obs r)).x.ix i with
        | some (.open_ _ _) => upd σ.proto.delivery i none i | _ => none) = none
      split <;> simp [upd_eq]
    · show collectGhost (resolveRaw σ.dom.e x n i obs r).x _ ⟨x, n⟩ = _
      rw [collectGhost_of_not_open (fun l o h => by rw [hrawN] at h; cases h), upd_ne _ _ hni.symm, upd_eq]

/-- **Resolve legality correspondence.** -/
theorem resolve_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {r : Result Value} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.resolve i r) ↔ ∃ σ' g' v, CoreEffectStep H P x (.resolve i r) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, ⟨obs, hi⟩, hout, hval, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .resolve hlx hi hout hval hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | resolve hlx hi hout hval hnx => exact ⟨hlx, ⟨_, hi⟩, hout, hval, by rw [hnx]; rfl⟩

/-! ### 6. `Withdraw(x, i)` of an `Open` interaction (`D2` §2.5, `S13`, `KeepMsg`) -/

/-- **WithdrawOpen specification.** From a valid state, `Withdraw(x, i)` of an `Open(l, obs)` interaction owned by
    `x`: preserves `ValidFull` and ghost validity, settlement integrity, projects to the Kernel `withdraw` step,
    with the same registry/store/worker/receipt frame and pruning-only environments and revisions as `Resolve`.
    `i` is cancelled: `g' i = (Cancelled, none)`, `x` stays live, `i` becomes `Pending((Cancelled, none), obs)` (same
    identity and owner) with exactly one `CompEv(holder(l), i)` appended to `Q(x)`, and `Delivery(i)` is removed;
    `KeepMsg`: every other surviving queue — in particular a still-queued `MsgEv` for `i` at `holder(l)` — is
    unchanged; the elided interaction is recorded `(Ok, none)`; reply `none`. -/
theorem withdrawOpen_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {l : Loc} {obs : Option Value}
    {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hopen : σ.dom.e.x.ix i = some (.open_ l obs))
    (hs : CoreEffectStep H P x (.withdraw i) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r', g j = some r' → g' j = some r') ∧
    (∀ Auth : AuthPred Value PM, EffectStep Auth x (.withdraw i) σ.projE g σ'.projE g') ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    (∀ z e, σ'.dom.env z = some e → σ.dom.env z = some e) ∧
    (∀ z rv, σ'.proto.rev z = some rv → σ.proto.rev z = some rv) ∧ v = none ∧
    i.owner = x ∧ g' i = some (.cancelled, none) ∧ Live σ'.dom.e.x.ix x ∧
    σ'.dom.e.x.ix i = some (.pending (.cancelled, none) obs) ∧
    σ'.dom.e.x.q x = (σ.dom.e.x.q x).map (· ++ [.compEv l.holder i]) ∧
    (∀ z, z ≠ x → Live σ'.dom.e.x.ix z → σ'.dom.e.x.q z = σ.dom.e.x.q z) ∧
    σ'.proto.delivery i = none ∧
    ∃ n, σ.dom.e.x.next x = some n ∧ g' ⟨x, n⟩ = some (.ok, none) := by
  cases hs with
  | withdrawPending hlx hown hi hnx => rw [hopen] at hi; cases hi
  | withdrawOpen hlx hown hi hnx =>
    rename_i l' obs' n
    rw [hopen] at hi; cases hi
    have hke : EffectStep (fun _ _ _ => True) x (.withdraw i) σ.dom.e g
        (collectE (withdrawOpenRaw σ.dom.e x n i l obs))
        (collectGhost (withdrawOpenRaw σ.dom.e x n i l obs).x
          (upd (upd g ⟨x, n⟩ (some (.ok, none))) i (some (.cancelled, none)))) :=
      .withdrawOpen hlx hown hopen hnx
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hni : i ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hopen; cases hopen
    have hrawI : (withdrawOpenRaw σ.dom.e x n i l obs).x.ix i = some (.pending (.cancelled, none) obs) := by
      simp only [withdrawOpenRaw, settleE, settleX, upd_eq]
    have hrawN : (withdrawOpenRaw σ.dom.e x n i l obs).x.ix ⟨x, n⟩ = some .finished := by
      simp only [withdrawOpenRaw, settleE, settleX, realizeImmediateElided]; rw [upd_ne _ _ hni.symm, upd_eq]
    have hrawIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → (withdrawOpenRaw σ.dom.e x n i l obs).x.ix j = σ.dom.e.x.ix j := by
      intro j hji hjn; simp only [withdrawOpenRaw, settleE, settleX, realizeImmediateElided]
      rw [upd_ne _ _ hji, upd_ne _ _ hjn]
    have hqRaw : (withdrawOpenRaw σ.dom.e x n i l obs).x.q = enqEv σ.dom.e.x.q i.owner (.compEv l.holder i) := rfl
    have hLiveSub : ∀ z, Live (withdrawOpenRaw σ.dom.e x n i l obs).x.ix z → Live σ.dom.e.x.ix z := by
      intro z hz; induction hz with
      | refl => exact .refl root
      | step _ he ih =>
        rcases he with ⟨j, l0, o, hj, hown', rfl⟩
        by_cases hji : j = i
        · subst hji; rw [hrawI] at hj; cases hj
        · by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj
          · rw [hrawIx j hji hjn] at hj; exact .step ih ⟨j, l0, o, hj, hown', rfl⟩
    have hXLive : Live (withdrawOpenRaw σ.dom.e x n i l obs).x.ix x := by
      refine live_source_of_edges (fun a b ⟨j, l0, o, hj, ha, hb⟩ hne => ⟨j, l0, o, ?_, ha, hb⟩) hlx
      have hji : j ≠ i := fun h => hne (by rw [← ha, h, hown])
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
      rw [hrawIx j hji hjn]; exact hj
    let raw := withDomEClearDeliv σ (withdrawOpenRaw σ.dom.e x n i l obs) i
    have hVF : ValidFull H P.rightWithin (collectFull raw) := by
      refine validFull_collect_of_domE hv rfl rfl hve' hLiveSub
        (fun z b0 _ hb0 => ⟨b0, hb0, rfl, HEq.rfl⟩) (fun gr hm => hm) ?_ ?_
      · intro o ho
        rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
        · change (withdrawOpenRaw σ.dom.e x n i l obs).x.q z = some qs at hq
          rw [hqRaw] at hq
          by_cases hzo : z = i.owner
          · subst hzo
            simp only [enqEv, beq_self_eq_true, ↓reduceIte] at hq
            cases hq0 : σ.dom.e.x.q i.owner with
            | none => rw [hq0] at hq; cases hq
            | some qs0 =>
              rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
              rcases List.mem_append.mp hm with hm0 | hm1
              · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨i.owner, qs0, e, hq0, hm0, hro⟩))
              · simp only [List.mem_singleton] at hm1; subst hm1; simp [eventRefs] at hro
          · rw [enqEv_ne _ _ hzo] at hq
            exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
        · change (withdrawOpenRaw σ.dom.e x n i l obs).x.ix j = some p at hj
          by_cases hji : j = i
          · subst hji; rw [hrawI] at hj; cases hj
            simp only [phaseRefs, List.mem_append] at hro
            rcases hro with hrr | hrobs
            · simp [optValRefs] at hrr
            · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, .open_ l obs, hopen, hrobs⟩)))
          · by_cases hjn : j = ⟨x, n⟩
            · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs] at hro
            · rw [hrawIx j hji hjn] at hj
              exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
      · intro j l0 o ds hj _ hds
        change upd σ.proto.delivery i none j = some ds at hds
        by_cases hji : j = i
        · subst hji; rw [upd_eq] at hds; cases hds
        · rw [upd_ne _ _ hji] at hds
          have hjn : j ≠ ⟨x, n⟩ := fun h => by
            subst h; rcases (hv.vproto.delivery_valid _ ds hds).1 with ⟨_, _, h0⟩; rw [hfresh] at h0; cases h0
          cases ds with
          | uncertain => trivial
          | dispatched z w ep =>
            rcases (hv.vproto.delivery_valid j _ hds).2 with ⟨⟨o0, hpin⟩, hass⟩
            change (withdrawOpenRaw σ.dom.e x n i l obs).x.ix j = some (.open_ l0 o) at hj
            rw [hrawIx j hji hjn, hpin] at hj; cases hj
            exact ⟨⟨o, by change (withdrawOpenRaw σ.dom.e x n i l obs).x.ix j = _; rw [hrawIx j hji hjn]; exact hpin⟩, hass⟩
    rcases collectFull_domE_frame (σ := σ) (raw := raw) rfl rfl with ⟨hreg, hsc, hobj, hal, hpn, hwk, hrc, henv, hrv, _⟩
    refine ⟨hVF, hg', hgm, fun Auth => .withdrawOpen hlx hown hopen hnx, hreg, hsc, hobj, hal, hpn, hwk, hrc, henv,
      hrv, rfl, hown, ?_, (live_collectFull_iff raw _).mpr hXLive, ?_, ?_, ?_, ?_, n, hnx, ?_⟩
    · show collectGhost (withdrawOpenRaw σ.dom.e x n i l obs).x _ i = _
      rw [collectGhost_of_not_open (fun l0 o h => by rw [hrawI] at h; cases h), upd_eq]
    · show (collectE (withdrawOpenRaw σ.dom.e x n i l obs)).x.ix i = _
      dsimp only [collectE, collectX]; rw [hrawI]; dsimp only; rw [hown, ite_pos' hXLive]
    · show (collectE (withdrawOpenRaw σ.dom.e x n i l obs)).x.q x = _
      dsimp only [collectE, collectX]; rw [ite_pos' hXLive, hqRaw, hown]; simp [enqEv]
    · intro z hz hzl
      show (collectE (withdrawOpenRaw σ.dom.e x n i l obs)).x.q z = _
      dsimp only [collectE, collectX]
      have hzr : Live (withdrawOpenRaw σ.dom.e x n i l obs).x.ix z := (live_collectFull_iff raw z).mp hzl
      rw [ite_pos' hzr, hqRaw, enqEv_ne _ _ (hown ▸ hz)]
    · show (match (collectE (withdrawOpenRaw σ.dom.e x n i l obs)).x.ix i with
        | some (.open_ _ _) => upd σ.proto.delivery i none i | _ => none) = none
      split <;> simp [upd_eq]
    · show collectGhost (withdrawOpenRaw σ.dom.e x n i l obs).x _ ⟨x, n⟩ = _
      rw [collectGhost_of_not_open (fun l0 o h => by rw [hrawN] at h; cases h), upd_ne _ _ hni.symm, upd_eq]

/-- **WithdrawOpen legality correspondence.** For an interaction that is `Open`, `CoreEffectLegal` for
    `Withdraw(x, i)` holds exactly when a `CoreEffectStep` realization exists. -/
theorem withdrawOpen_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {l : Loc} {obs : Option Value} {σ : FullState PM} (g : GhostRes Value)
    (hopen : σ.dom.e.x.ix i = some (.open_ l obs)) :
    CoreEffectLegal H P σ x (.withdraw i) ↔ ∃ σ' g' v, CoreEffectStep H P x (.withdraw i) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hown, _, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .withdrawOpen hlx hown hopen hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | withdrawOpen hlx hown hi hnx => exact ⟨hlx, hown, Or.inl ⟨_, _, hi⟩, by rw [hnx]; rfl⟩
    | withdrawPending hlx hown hi hnx => exact ⟨hlx, hown, Or.inr ⟨_, _, hi⟩, by rw [hnx]; rfl⟩

/-! ### 7. `Kill(x, Existing(y))` (`D2` §2.7, `S12`, `AF1`) -/

/-- **Kill specification.** From a valid state, `Kill(x, y)` with the exact `≤_I`-sorted obligation list `is = R(y)`:
    preserves `ValidFull` and ghost validity, settlement integrity, projects to the Kernel `kill` step under the
    authority-preserving Kernel interpretation, with the registry/store/worker/receipt frame and pruning-only
    environments and revisions; it was authorized (`ρ`, a grant within `x`'s current ceiling, or typed `Authorized`);
    every obligation `y` held is settled `(Cancelled, none)`, `y` (never `ρ`, live before) is no longer live, the
    elided interaction is recorded `(Ok, none)`, and the reply is `none`. -/
theorem kill_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x y : ExecId} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.kill y) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r', g j = some r' → g' j = some r') ∧
    EffectStep (CoreKernelAuth P) x (.kill y) σ.projE g σ'.projE g' ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    (∀ z e, σ'.dom.env z = some e → σ.dom.env z = some e) ∧
    (∀ z rv, σ'.proto.rev z = some rv → σ.proto.rev z = some rv) ∧ v = none ∧
    (x = root ∨ GrantOK P σ x y .kill ∨ P.authorized σ x (.effect (.kill y))) ∧
    y ≠ root ∧ Live σ.dom.e.x.ix y ∧ ¬ Live σ'.dom.e.x.ix y ∧
    (∀ j, HoldsOpen σ.dom.e.x y j → g' j = some (.cancelled, none)) ∧
    ∃ n, σ.dom.e.x.next x = some n ∧ g' ⟨x, n⟩ = some (.ok, none) := by
  cases hs with
  | kill hlx hly hyne hauth his hnx =>
    rename_i is n
    have hkauth : x = root ∨ (x, y, .kill) ∈ σ.dom.e.x.grants ∨ CoreKernelAuth P σ.dom.e x (.eff (.kill y)) := by
      rcases hauth with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr ⟨σ, rfl, h⟩)
    have hke : EffectStep (CoreKernelAuth P) x (.kill y) σ.dom.e g
        (collectE (killRaw σ.dom.e x n is))
        (collectGhost (killRaw σ.dom.e x n is).x
          (cancelListGhost (realizeImmediateElided σ.dom.e x n).x (upd g ⟨x, n⟩ (some (.ok, none))) is)) :=
      .kill hlx hly hyne hkauth his hnx
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    let σEl := realizeImmediateElided σ.dom.e x n
    have hElIx : ∀ j, j ≠ ⟨x, n⟩ → σEl.x.ix j = σ.dom.e.x.ix j := by
      intro j hjn; simp only [σEl, realizeImmediateElided]; rw [upd_ne _ _ hjn]
    have hElRoots : ∀ o, RootsLive H σEl (fun _ => none) o → (σ.dom.objs o).isSome := by
      intro o ho
      rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, _⟩
      · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
      · by_cases hjn : j = ⟨x, n⟩
        · subst hjn; simp only [σEl, realizeImmediateElided, upd_eq] at hj; cases hj; simp [phaseRefs] at hro
        · rw [hElIx j hjn] at hj; exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
      · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
      · cases he
    have haux := cancelListE_open_imp σEl is
    have hroots := cancelListE_roots σEl is σ.dom.objs hElRoots
    have hOpenSub : ∀ j l obs, (killRaw σ.dom.e x n is).x.ix j = some (.open_ l obs) →
        σ.dom.e.x.ix j = some (.open_ l obs) := by
      intro j l obs hj
      have h1 := haux.2 j l obs hj
      by_cases hjn : j = ⟨x, n⟩
      · subst hjn; simp only [σEl, realizeImmediateElided, upd_eq] at h1; cases h1
      · rw [hElIx j hjn] at h1; exact h1
    have hLiveSub : ∀ z, Live (killRaw σ.dom.e x n is).x.ix z → Live σ.dom.e.x.ix z := by
      intro z hz; induction hz with
      | refl => exact .refl root
      | step _ he ih =>
        rcases he with ⟨j, l, obs, hj, hown, rfl⟩
        exact .step ih ⟨j, l, obs, hOpenSub j l obs hj, hown, rfl⟩
    have hmemOpen : ∀ j, HoldsOpen σ.dom.e.x y j → j ∈ is := fun j h => (his.2.1 j).mpr h
    let raw := withDomE σ (killRaw σ.dom.e x n is)
    have hVF : ValidFull H P.rightWithin (collectFull raw) := by
      refine validFull_collect_of_domE hv rfl rfl hve' hLiveSub
        (fun z b0 _ hb0 => ⟨b0, by
          change (cancelListE σEl is).k z = some b0; rw [haux.1]; exact hb0, rfl, HEq.rfl⟩)
        (fun gr hm => by
          change gr ∈ (cancelListE σEl is).x.grants at hm; rw [cancelListE_grants] at hm; exact hm) ?_ ?_
      · intro o ho
        rcases ho with h1 | h2 | h3 | ⟨z, e, he, hro⟩
        · exact hroots o (Or.inl h1)
        · exact hroots o (Or.inr (Or.inl h2))
        · exact hroots o (Or.inr (Or.inr (Or.inl h3)))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
      · exact delivery_premise_of_open hv (fun j l obs _ hj _ => ⟨obs, hOpenSub j l obs hj⟩)
    rcases collectFull_domE_frame (σ := σ) (raw := raw) rfl rfl with ⟨hreg, hsc, hobj, hal, hpn, hwk, hrc, henv, hrv, _⟩
    have hyDead : ¬ Live (killRaw σ.dom.e x n is).x.ix y := by
      intro hl
      cases hl with
      | refl => exact hyne rfl
      | step _ he =>
        rcases he with ⟨j, l, obs, hj, _, hhold⟩
        have hj0 := hOpenSub j l obs hj
        exact cancelListE_not_open_of_mem σEl is (hmemOpen j ⟨l, obs, hj0, hhold⟩) l obs hj
    have hnN : (⟨x, n⟩ : IxId) ∉ is := fun h => by
      rcases (his.2.1 _).mp h with ⟨l, obs, h0, _⟩; rw [hfresh] at h0; cases h0
    refine ⟨hVF, hg', hgm, hke, hreg, hsc, hobj, hal, hpn, hwk, hrc, henv, hrv, rfl, hauth, hyne, hly,
      fun h => hyDead ((live_collectFull_iff raw y).mp h), ?_, n, hnx, ?_⟩
    · intro j hj
      have hmem := hmemOpen j hj
      rcases hj with ⟨l, obs, hj0, _⟩
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj0; cases hj0
      show collectGhost (killRaw σ.dom.e x n is).x _ j = _
      rw [collectGhost_of_not_open (σ := (killRaw σ.dom.e x n is).x) (cancelListE_not_open_of_mem σEl is hmem)]
      exact cancelListGhost_mem _ _ is his.1 hmem ⟨l, obs, by rw [hElIx j hjn]; exact hj0⟩
    · show collectGhost (killRaw σ.dom.e x n is).x _ ⟨x, n⟩ = _
      have hN : (killRaw σ.dom.e x n is).x.ix ⟨x, n⟩ = some .finished := by
        change (cancelListE σEl is).x.ix ⟨x, n⟩ = _
        rw [cancelListE_ix_not_mem σEl is hnN]; simp only [σEl, realizeImmediateElided, upd_eq]
      rw [collectGhost_of_not_open (fun l o h => by rw [hN] at h; cases h), cancelListGhost_not_mem _ _ is hnN,
        upd_eq]

/-- **Kill legality correspondence.** -/
theorem kill_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x y : ExecId} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.kill y) ↔ ∃ σ' g' v, CoreEffectStep H P x (.kill y) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hly, hyne, hauth, ⟨is, his⟩, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .kill hlx hly hyne hauth his hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | kill hlx hly hyne hauth his hnx => exact ⟨hlx, hly, hyne, hauth, ⟨_, his⟩, by rw [hnx]; rfl⟩

/-! ### 8. `Forward(x, i, Existing(y), b')` (`D2` §2.2 Case A) -/

/-- **ForwardExisting specification.** From a valid state, `Forward(x, i, Existing(y), body)` of an interaction `i`
    held by `x` with no recorded delivery: preserves `ValidFull` and ghost validity, settlement integrity, projects
    to the Kernel `forwardExisting` step (whose rule carries the input contract of `y` and the output-contract
    inclusion `out(y) ⊆ out(x)`), with the registry/store/worker/receipt frame and pruning-only environments and
    revisions (`x` may be collected: tail call); it was authorized by a grant within `x`'s current ceiling. The
    ORIGINAL obligation keeps its identity, owner and observation and stays unsettled: the owner stays live and
    `i` becomes `Open(Queued(y, evN), obs)`; `y` stays live and exactly one `MsgEv(evN, x, body)` (immediate sender
    `x`) is appended to `Q(y)`; the elided interaction is recorded `(Ok, none)`; reply `none`. -/
theorem forwardExisting_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x y : ExecId} {i : IxId} {body : Option Value}
    {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.forwardExisting i y body) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r', g j = some r' → g' j = some r') ∧
    (∀ Auth : AuthPred Value PM, EffectStep Auth x (.forwardExisting i y body) σ.projE g σ'.projE g') ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    (∀ z e, σ'.dom.env z = some e → σ.dom.env z = some e) ∧
    (∀ z rv, σ'.proto.rev z = some rv → σ.proto.rev z = some rv) ∧ v = none ∧
    GrantOK P σ x y .call ∧
    ∃ obs n, σ.dom.e.x.ix i = some (.open_ (.held x) obs) ∧ σ.dom.e.x.next x = some n ∧
      σ.proto.delivery i = none ∧
      Live σ'.dom.e.x.ix i.owner ∧ σ'.dom.e.x.ix i = some (.open_ (.queued y σ.dom.e.x.evN) obs) ∧ g' i = g i ∧
      Live σ'.dom.e.x.ix y ∧ σ'.dom.e.x.q y = (σ.dom.e.x.q y).map (· ++ [.msgEv σ.dom.e.x.evN x body]) ∧
      g' ⟨x, n⟩ = some (.ok, none) := by
  cases hs with
  | forwardExisting hlx hly hxne hyne hbx hby hi hndel hauth hscopeX hin hval hex hey hdx hdy hsub hnx =>
    rename_i n obs bx by_ ex ey dx dy
    -- the Kernel output-contract inclusion follows from the frozen definitions and the sound schema checker
    rcases hv.vcomp.env_def_match _ _ hex with ⟨dx', _, bx', hdx', _, _, hbx', hkx, hsx⟩
    rcases hv.vcomp.env_def_match _ _ hey with ⟨dy', _, by', hdy', _, _, hby', hky, hsy⟩
    rw [hdx] at hdx'; cases hdx'; rw [hbx] at hbx'; cases hbx'
    rw [hdy] at hdy'; cases hdy'; rw [hby] at hby'; cases hby'
    have hout : ∀ ov, PM.OutContract by_.kind by_.spec ov → PM.OutContract bx.kind bx.spec ov := by
      intro ov ho
      rw [outContract_heq hky hsy ov] at ho
      rw [outContract_heq hkx hsx ov]
      exact outContract_sub_of_subSchemaCheck (hv.vreg.def_valid _ _ hdx).1 (hv.vreg.def_valid _ _ hdy).1 hsub ov ho
    have hke : ∀ Auth : AuthPred Value PM, EffectStep Auth x (.forwardExisting i y body) σ.dom.e g
        (collectE (forwardExistingRaw σ.dom.e x n i obs y body))
        (collectGhost (forwardExistingRaw σ.dom.e x n i obs y body).x (upd g ⟨x, n⟩ (some (.ok, none)))) :=
      fun Auth => .forwardExisting hlx hly hxne hyne hbx hby hi hauth.1 hin hout hnx
    rcases effectStep_preserves hv.ve hg (hke (fun _ _ _ => True)) with ⟨hve', hg', hgm, _⟩
    have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hni : i ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hi; cases hi
    have hrawI : (forwardExistingRaw σ.dom.e x n i obs y body).x.ix i =
        some (.open_ (.queued y σ.dom.e.x.evN) obs) := by
      simp only [forwardExistingRaw, realizeImmediateElided, upd_eq]
    have hrawN : (forwardExistingRaw σ.dom.e x n i obs y body).x.ix ⟨x, n⟩ = some .finished := by
      simp only [forwardExistingRaw, realizeImmediateElided]; rw [upd_ne _ _ hni.symm, upd_eq]
    have hrawIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → (forwardExistingRaw σ.dom.e x n i obs y body).x.ix j = σ.dom.e.x.ix j := by
      intro j hji hjn; simp only [forwardExistingRaw, realizeImmediateElided]; rw [upd_ne _ _ hji, upd_ne _ _ hjn]
    have hqRaw : (forwardExistingRaw σ.dom.e x n i obs y body).x.q =
        enqEv σ.dom.e.x.q y (.msgEv σ.dom.e.x.evN x body) := rfl
    have hLiveSub : ∀ z, Live (forwardExistingRaw σ.dom.e x n i obs y body).x.ix z → Live σ.dom.e.x.ix z := by
      intro z hz; induction hz with
      | refl => exact .refl root
      | step _ he ih =>
        rcases he with ⟨j, l, o, hj, rfl, rfl⟩
        by_cases hji : j = i
        · subst hji; rw [hrawI] at hj; cases hj; exact hly
        · by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj
          · rw [hrawIx j hji hjn] at hj; exact .step ih ⟨j, l, o, hj, rfl, rfl⟩
    have hOwnLive : Live (forwardExistingRaw σ.dom.e x n i obs y body).x.ix i.owner := by
      refine live_source_of_edges (fun a b ⟨j, l, o, hj, ha, hb⟩ hne => ⟨j, l, o, ?_, ha, hb⟩)
        (hv.ve.vx.open_live i _ _ hi).1
      have hji : j ≠ i := fun h => hne (by rw [← ha, h])
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
      rw [hrawIx j hji hjn]; exact hj
    have hYLive : Live (forwardExistingRaw σ.dom.e x n i obs y body).x.ix y :=
      .step hOwnLive ⟨i, .queued y σ.dom.e.x.evN, obs, hrawI, rfl, rfl⟩
    let raw := withDomE σ (forwardExistingRaw σ.dom.e x n i obs y body)
    have hVF : ValidFull H P.rightWithin (collectFull raw) := by
      refine validFull_collect_of_domE hv rfl rfl hve' hLiveSub
        (fun z b0 _ hb0 => ⟨b0, hb0, rfl, HEq.rfl⟩) (fun gr hm => hm) ?_ ?_
      · intro o ho
        rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
        · change (forwardExistingRaw σ.dom.e x n i obs y body).x.q z = some qs at hq
          rw [hqRaw] at hq
          by_cases hzy : z = y
          · subst hzy
            simp only [enqEv, beq_self_eq_true, ↓reduceIte] at hq
            cases hq0 : σ.dom.e.x.q z with
            | none => rw [hq0] at hq; cases hq
            | some qs0 =>
              rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
              rcases List.mem_append.mp hm with hm0 | hm1
              · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs0, e, hq0, hm0, hro⟩))
              · simp only [List.mem_singleton] at hm1; subst hm1
                cases hb : body with
                | none => simp [eventRefs, optValRefs, hb] at hro
                | some bv => simp [eventRefs, optValRefs, hb] at hro; exact (hval bv hb).1 o hro
          · rw [enqEv_ne _ _ hzy] at hq
            exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
        · change (forwardExistingRaw σ.dom.e x n i obs y body).x.ix j = some p at hj
          by_cases hji : j = i
          · subst hji; rw [hrawI] at hj; cases hj
            exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, .open_ (.held x) obs, hi, hro⟩)))
          · by_cases hjn : j = ⟨x, n⟩
            · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs] at hro
            · rw [hrawIx j hji hjn] at hj
              exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
        · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
      · refine delivery_premise_of_open hv (fun j l o _ hj hd => ?_)
        have hji : j ≠ i := fun h => by subst h; rw [hndel] at hd; cases hd
        have hjn : j ≠ ⟨x, n⟩ := fun h => by
          subst h; rcases (hv.vproto.delivery_valid _ _ hd).1 with ⟨_, _, h0⟩; rw [hfresh] at h0; cases h0
        exact ⟨o, by change (forwardExistingRaw σ.dom.e x n i obs y body).x.ix j = _ at hj
                     rw [← hrawIx j hji hjn]; exact hj⟩
    rcases collectFull_domE_frame (σ := σ) (raw := raw) rfl rfl with ⟨hreg, hsc, hobj, hal, hpn, hwk, hrc, henv, hrv, _⟩
    refine ⟨hVF, hg', hgm, hke, hreg, hsc, hobj, hal, hpn, hwk, hrc, henv, hrv, rfl, hauth, obs, n, hi, hnx, hndel,
      (live_collectFull_iff raw _).mpr hOwnLive, ?_, ?_, (live_collectFull_iff raw _).mpr hYLive, ?_, ?_⟩
    · show (collectE (forwardExistingRaw σ.dom.e x n i obs y body)).x.ix i = _
      dsimp only [collectE, collectX]; rw [hrawI]; dsimp only; rw [ite_pos' hOwnLive]
    · show collectGhost (forwardExistingRaw σ.dom.e x n i obs y body).x _ i = g i
      unfold collectGhost; rw [hrawI]; dsimp only; rw [ite_pos' hOwnLive, upd_ne _ _ hni]
    · show (collectE (forwardExistingRaw σ.dom.e x n i obs y body)).x.q y = _
      dsimp only [collectE, collectX]; rw [ite_pos' hYLive, hqRaw]; simp [enqEv]
    · show collectGhost (forwardExistingRaw σ.dom.e x n i obs y body).x _ ⟨x, n⟩ = _
      rw [collectGhost_of_not_open (fun l o h => by rw [hrawN] at h; cases h), upd_eq]

/-- **ForwardExisting legality correspondence.** -/
theorem forwardExisting_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x y : ExecId} {i : IxId} {body : Option Value} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.forwardExisting i y body) ↔
      ∃ σ' g' v, CoreEffectStep H P x (.forwardExisting i y body) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hly, hxne, hyne, ⟨bx, hbx⟩, ⟨by_, hby, hin⟩, ⟨obs, hi⟩, hndel, hauth, hscope, hval,
      ⟨ex, ey, dx, dy, hex, hey, hdx, hdy, hsub⟩, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    exact ⟨_, _, _, .forwardExisting hlx hly hxne hyne hbx hby hi hndel hauth hscope hin hval hex hey hdx hdy hsub hn⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | forwardExisting hlx hly hxne hyne hbx hby hi hndel hauth hscope hin hval hex hey hdx hdy hsub hnx =>
      exact ⟨hlx, hly, hxne, hyne, ⟨_, hbx⟩, ⟨_, hby, hin⟩, ⟨_, hi⟩, hndel, hauth, hscope, hval,
        ⟨_, _, _, _, hex, hey, hdx, hdy, hsub⟩, by rw [hnx]; rfl⟩

/-! ### 9. Fresh creation: shared realization `RealizeOpen(x, Fresh, body, Env_y)` (`D2` §1.5, §4.4, §4.5) -/

/-- **Fresh spawn through `RealizeOpen(Fresh)`**, shared by `CreateRoot` and successful `InvokeBinding`. From a valid
    state, a live issuer `x` with `N(x) = n`, an unborn identity `y = child(x, n)`, a `BuildEnv` result `Env_y` in an
    active scope, a reference-valid body satisfying the child's input contract, and Kernel authority for the spawn:
    the collected state is valid, ghost validity and settlement integrity hold, the step projects to the Kernel
    `spawnFresh` step, no execution dies, the registry/store/protocol frame holds (only `y`'s entries are new),
    `y` is born live with exactly `Env_y`, `K(y) = (p_y, s_y, c_{y,0})`, revision `0` and epoch `0`, the creating
    interaction `(x, n)` is `Open(Queued(y, evN), none)` and unsettled, and `Q(y) = [MsgEv(evN, x, body)]`. -/
theorem spawnFresh_collect {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {n : Nat} {body : Option Value} {σ : FullState PM} {g : GhostRes Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    {k : DefKey} {scope : ScopeId} {Ap As Ab Aq : Authority} {cands : DefKey → Prop} {lam : LinkSpec}
    {cProf cOv : Option Value} {Auth : AuthPred Value PM}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hlx : Live σ.dom.e.x.ix x) (hnx : σ.dom.e.x.next x = some n)
    (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
    (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope Ap As Ab Aq cands lam cProf cOv bChild eChild)
    (hscope : σ.dom.scopes scope) (hval : OptValOK P σ x body) (hin : PM.InContract bChild.kind bChild.spec body)
    (hauth : Auth σ.dom.e x (.eff (.spawnFresh bChild body))) :
    let y := IxId.child ⟨x, n⟩
    let raw := realizeOpenFresh σ.dom.e x n body bChild
    let σ' := collectFull (withFreshChild σ raw y eChild)
    let g' := collectGhost raw.x g
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    EffectStep Auth x (.spawnFresh bChild body) σ.projE g σ'.projE g' ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    σ'.proto.sessions = σ.proto.sessions ∧ σ'.proto.assign = σ.proto.assign ∧
    (∀ z, Live σ.dom.e.x.ix z → Live σ'.dom.e.x.ix z) ∧
    (∀ z, z ≠ y → σ'.dom.env z = σ.dom.env z ∧ σ'.proto.rev z = σ.proto.rev z ∧
      σ'.proto.nextEpoch z = σ.proto.nextEpoch z) ∧
    Live σ'.dom.e.x.ix y ∧ σ'.dom.env y = some eChild ∧ σ'.dom.e.k y = some bChild ∧
    σ'.proto.rev y = some 0 ∧ σ'.proto.nextEpoch y = some 0 ∧
    σ'.dom.e.x.ix ⟨x, n⟩ = some (.open_ (.queued y σ.dom.e.x.evN) none) ∧ g' ⟨x, n⟩ = none ∧
    σ'.dom.e.x.q y = some [.msgEv σ.dom.e.x.evN x body] := by
  intro y raw σ' g'
  have htyped := buildEnv_ctx_valid hv.vreg hbuild
  have hke : EffectStep Auth x (.spawnFresh bChild body) σ.dom.e g (collectE raw) g' :=
    .spawnFresh hlx hauth htyped hin hnx hfresh
  rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
  have hfreshIx : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
  have hyNotLive : ¬ Live σ.dom.e.x.ix y := fun hl => by
    have hb := hv.ve.vx.live_born y hl; dsimp only [SigmaX.Born] at hb; rw [hfresh] at hb; cases hb
  have hyRoot : y ≠ root := child_ne_root ⟨x, n⟩
  have hrawN : raw.x.ix ⟨x, n⟩ = some (.open_ (.queued y σ.dom.e.x.evN) none) := by
    simp only [raw, realizeOpenFresh, y, upd_eq]
  have hrawIx : ∀ j, j ≠ ⟨x, n⟩ → raw.x.ix j = σ.dom.e.x.ix j := by
    intro j hjn; simp only [raw, realizeOpenFresh]; rw [upd_ne _ _ hjn]
  have hLiveSup : ∀ z, Live σ.dom.e.x.ix z → Live raw.x.ix z :=
    fun z => live_of_edge_sub (fun a b ⟨j, l, o, hj, ha, hb⟩ => ⟨j, l, o, by
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfreshIx] at hj; cases hj
      rw [hrawIx j hjn]; exact hj, ha, hb⟩)
  have hLiveSub : ∀ z, Live raw.x.ix z → Live σ.dom.e.x.ix z ∨ z = y := by
    intro z hz; induction hz with
    | refl => exact Or.inl (.refl root)
    | step _ he ih =>
      rcases he with ⟨j, l, o, hj, hown, rfl⟩
      by_cases hjn : j = ⟨x, n⟩
      · subst hjn; rw [hrawN] at hj; cases hj; exact Or.inr rfl
      · rw [hrawIx j hjn] at hj
        rcases ih with ihL | hEq
        · exact Or.inl (.step ihL ⟨j, l, o, hj, hown, rfl⟩)
        · exfalso; have hl := (hv.ve.vx.open_live j l o hj).1; rw [hown, hEq] at hl; exact hyNotLive hl
  have hYLive : Live raw.x.ix y := .step (hLiveSup x hlx) ⟨⟨x, n⟩, .queued y σ.dom.e.x.evN, none, hrawN, rfl, rfl⟩
  have hVF : ValidFull H P.rightWithin σ' := by
    refine validFull_collect_freshChild hv hve' hfresh hyRoot hLiveSub
      (by simp only [raw, realizeOpenFresh, y, upd_eq])
      (fun z hzy => by simp only [raw, realizeOpenFresh]; rw [upd_ne _ _ hzy]) hbuild hscope
      (fun gr hm => hm) ?_ ?_ ?_
    · intro o z qs e hq hm hro
      change upd σ.dom.e.x.q y (some [.msgEv σ.dom.e.x.evN x body]) z = some qs at hq
      by_cases hzy : z = y
      · subst hzy; rw [upd_eq] at hq; cases hq
        simp only [List.mem_singleton] at hm; subst hm
        cases hb : body with
        | none => simp [eventRefs, optValRefs, hb] at hro
        | some bv => simp [eventRefs, optValRefs, hb] at hro; exact (hval bv hb).1 o hro
      · rw [upd_ne _ _ hzy] at hq; exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
    · intro o j p hj hro
      by_cases hjn : j = ⟨x, n⟩
      · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs, optValRefs] at hro
      · rw [hrawIx j hjn] at hj; exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
    · intro j l o ds hj hd
      have hjn : j ≠ ⟨x, n⟩ := fun h => by
        subst h; rcases (hv.vproto.delivery_valid _ _ hd).1 with ⟨_, _, h0⟩; rw [hfreshIx] at h0; cases h0
      exact ⟨o, by rw [← hrawIx j hjn]; exact hj⟩
  rcases collectFull_freshChild_frame (eRaw := raw) (y := y) (eChild := eChild) hv hLiveSup with
    ⟨hreg, hsc, hobj, hal, hpn, hwk, hrc, hses, has, hzne, hy⟩
  rcases hy hYLive with ⟨hey, hry, hny⟩
  refine ⟨hVF, hg', hgm, hke, hreg, hsc, hobj, hal, hpn, hwk, hrc, hses, has,
    fun z hz => (live_collectFull_iff _ z).mpr (hLiveSup z hz), hzne, (live_collectFull_iff _ y).mpr hYLive,
    hey, ?_, hry, hny, ?_, ?_, ?_⟩
  · show (if Live raw.x.ix y then raw.k y else none) = _
    rw [ite_pos' hYLive]; simp only [raw, realizeOpenFresh, y, upd_eq]
  · show (collectE raw).x.ix ⟨x, n⟩ = _
    dsimp only [collectE, collectX]; rw [hrawN]; dsimp only; rw [ite_pos' (hLiveSup x hlx)]
  · show collectGhost raw.x g ⟨x, n⟩ = none
    unfold collectGhost; rw [hrawN]; dsimp only; rw [ite_pos' (hLiveSup x hlx)]; exact hg.none_none _ hfreshIx
  · show (collectE raw).x.q y = _
    dsimp only [collectE, collectX]; rw [ite_pos' hYLive]; simp only [raw, realizeOpenFresh, y, upd_eq]

/-! ### 10. `CreateRoot` (`D2` §4.4) -/

/-- **CreateRoot specification.** From a valid state, an accepted `CreateRoot(x, k, c_prof, c_ov, λ, scope, A_req, v)`:
    preserves `ValidFull` and ghost validity, settlement integrity; it was authorized (typed `Authorized` on the
    exact request) in an active scope for a `Published` key; a fresh unborn identity `y = child(x, N(x))` is born
    live with `Env_y` from `BuildEnv` (key `k`, scope `scope`, ceiling `A_parent ∧ A_scope ∧ A_req`, attenuated below
    the parent ceiling and `A_req`), `K(y) = (p_y, s_y, c_{y,0})`, revision `0`, epoch `0`, `Q(y) = [MsgEv(evN, x, v)]`;
    the step projects to the Kernel `spawnFresh` step under the authority-preserving Kernel interpretation; no
    execution dies; the registry/store/protocol frame holds; reply `Some(Record{exec: y, interaction: (x, N(x))})`
    with no references. -/
theorem createRoot_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {k : DefKey} {scope : ScopeId} {aReq : Authority} {cProf cOv : Option Value} {lam : LinkSpec}
    {body : Option Value} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.createRoot k scope aReq cProf cOv lam body) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    P.authorized σ x (.effect (.createRoot k scope aReq cProf cOv lam body)) ∧ σ.dom.scopes scope ∧
    σ.dom.reg.inCatalogue k ∧
    (∀ val, v = some val → ∀ o ∈ val.refs, (σ'.dom.objs o).isSome) ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    σ'.proto.sessions = σ.proto.sessions ∧ σ'.proto.assign = σ.proto.assign ∧
    (∀ z, Live σ.dom.e.x.ix z → Live σ'.dom.e.x.ix z) ∧
    ∃ n bChild eChild, σ.dom.e.x.next x = some n ∧ σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
      BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope (parentCeiling σ x aReq) (P.scopeCeiling scope)
        (Authority.top aReq.maxDepth aReq.maxChildren) aReq (fun k' => σ.dom.reg.inCatalogue k') lam cProf cOv
        bChild eChild ∧
      EffectStep (CoreKernelAuth P) x (.spawnFresh bChild body) σ.projE g σ'.projE g' ∧
      v = some (encCreateRoot (IxId.child ⟨x, n⟩) ⟨x, n⟩) ∧
      eChild.frozen.key = k ∧ eChild.frozen.scope = scope ∧
      eChild.ceiling.le (parentCeiling σ x aReq) ∧ eChild.ceiling.le aReq ∧
      (∀ z, z ≠ IxId.child ⟨x, n⟩ → σ'.dom.env z = σ.dom.env z ∧ σ'.proto.rev z = σ.proto.rev z ∧
        σ'.proto.nextEpoch z = σ.proto.nextEpoch z) ∧
      Live σ'.dom.e.x.ix (IxId.child ⟨x, n⟩) ∧ σ'.dom.env (IxId.child ⟨x, n⟩) = some eChild ∧
      σ'.dom.e.k (IxId.child ⟨x, n⟩) = some bChild ∧
      σ'.proto.rev (IxId.child ⟨x, n⟩) = some 0 ∧ σ'.proto.nextEpoch (IxId.child ⟨x, n⟩) = some 0 ∧
      σ'.dom.e.x.ix ⟨x, n⟩ = some (.open_ (.queued (IxId.child ⟨x, n⟩) σ.dom.e.x.evN) none) ∧ g' ⟨x, n⟩ = none ∧
      σ'.dom.e.x.q (IxId.child ⟨x, n⟩) = some [.msgEv σ.dom.e.x.evN x body] := by
  cases hs with
  | createRoot hlx hauth hscope hpub hval hnx hfresh hbuild hin =>
    rename_i n bChild eChild
    have hka : CoreKernelAuth P σ.dom.e x (.eff (.spawnFresh bChild body)) :=
      ⟨σ, rfl, Or.inl ⟨k, scope, aReq, cProf, cOv, lam, hauth⟩⟩
    rcases spawnFresh_collect hv hg hlx hnx hfresh hbuild hscope hval hin hka with
      ⟨hVF, hg', hgm, hke, hreg, hsc, hobj, hal, hpn, hwk, hrc, hses, has, hLive, hzne, hyL, hey, hky, hry, hny,
        hN, hgN, hqy⟩
    rcases buildEnv_attenuates hbuild with ⟨hle1, _, _, hle4⟩
    refine ⟨hVF, hg', hgm, hauth, hscope, hpub, ?_, hreg, hsc, hobj, hal, hpn, hwk, hrc, hses, has, hLive,
      n, bChild, eChild, hnx, hfresh, hbuild, hke, rfl, hbuild.key_eq, hbuild.scope_eq, hle1, hle4, hzne, hyL, hey,
      hky, hry, hny, hN, hgN, hqy⟩
    intro val hval' o ho; cases hval'; simp [encCreateRoot_refs] at ho

/-- **CreateRoot legality correspondence.** -/
theorem createRoot_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {k : DefKey} {scope : ScopeId} {aReq : Authority} {cProf cOv : Option Value} {lam : LinkSpec}
    {body : Option Value} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.createRoot k scope aReq cProf cOv lam body) ↔
      ∃ σ' g' v, CoreEffectStep H P x (.createRoot k scope aReq cProf cOv lam body) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hauth, hscope, hpub, hval, n, hn, hfresh, bChild, eChild, hbuild, hin⟩
    exact ⟨_, _, _, .createRoot hlx hauth hscope hpub hval hn hfresh hbuild hin⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | createRoot hlx hauth hscope hpub hval hnx hfresh hbuild hin =>
      exact ⟨hlx, hauth, hscope, hpub, hval, _, hnx, hfresh, _, _, hbuild, hin⟩

/-! ### 11. `InvokeBinding` (`D2` §4.5): authorized success and authorized dynamic failure -/

/-- **InvokeBinding success specification.** From a valid state, a successful `InvokeBinding(x, bid, v, c_ov, λ_ov,
    A_req)`: preserves `ValidFull` and ghost validity, settlement integrity; it was a structurally valid, authorized
    invocation (typed `Authorized` on the exact request, active scope, frozen binding `bid`, input contract of the
    bound definition, valid references); a fresh child `y = child(x, N(x))` is born live with `Env_y` whose key is
    the FROZEN binding target (even if now `Deprecated`), whose ceiling is exactly `A_x ∧ A_scope ∧ b.capLimit ∧
    A_req` (attenuated below `A_x`, the binding limit and `A_req`), and whose child links are constrained by `λ_ov`,
    the binding's `childLink` and `childLink_x`; the step projects to the Kernel `spawnFresh` step; no execution dies;
    the frame and the child's initialization are as for `CreateRoot`; reply `Some(enc((x, N(x))))`. -/
theorem invokeBindingOk_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {bid : BindingId} {aReq : Authority} {cfgOv : Option Value} {lamOv : LinkSpec}
    {body : Option Value} {σ : FullState PM} {g : GhostRes Value} {n : Nat} {ex : ExecEnv} {fb : FrozenBinding}
    {dy : Definition PM} {bChild : Binding Value PM} {eChild : ExecEnv}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hlx : Live σ.dom.e.x.ix x) (hval : OptValOK P σ x body) (hscopeX : ScopeActive σ x)
    (hinv : P.authorized σ x (.effect (.invokeBinding bid aReq cfgOv lamOv body)))
    (hex : σ.dom.env x = some ex) (hfb : ex.frozen.bindings bid = some fb)
    (hdy : σ.dom.reg.history fb.target = some dy) (hinT : PM.InContract dy.impl.kind dy.impl.spec body)
    (hnx : σ.dom.e.x.next x = some n) (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
    (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope
      ex.ceiling (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq
      (childPool σ ex) (bindingChildLink ex fb lamOv) fb.cfgOv cfgOv bChild eChild)
    (hin : PM.InContract bChild.kind bChild.spec body) :
    let y := IxId.child ⟨x, n⟩
    let σ' := collectFull (withFreshChild σ (realizeOpenFresh σ.dom.e x n body bChild) y eChild)
    let g' := collectGhost (realizeOpenFresh σ.dom.e x n body bChild).x g
    CoreEffectStep H P x (.invokeBinding bid aReq cfgOv lamOv body) σ g σ' g' (some (encIxId ⟨x, n⟩)) ∧
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    EffectStep (CoreKernelAuth P) x (.spawnFresh bChild body) σ.projE g σ'.projE g' ∧
    (∀ o ∈ (encIxId ⟨x, n⟩).refs, (σ'.dom.objs o).isSome) ∧
    eChild.frozen.key = fb.target ∧ eChild.ceiling = bindingChildCeiling P ex fb aReq ∧
    eChild.ceiling.le ex.ceiling ∧ eChild.ceiling.le fb.capLimit ∧ eChild.ceiling.le aReq ∧
    eChild.frozen.childLink = bindingChildLink ex fb lamOv ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.objs = σ.dom.objs ∧ σ'.proto.receipts = σ.proto.receipts ∧
    (∀ z, Live σ.dom.e.x.ix z → Live σ'.dom.e.x.ix z) ∧
    (∀ z, z ≠ y → σ'.dom.env z = σ.dom.env z ∧ σ'.proto.rev z = σ.proto.rev z ∧
      σ'.proto.nextEpoch z = σ.proto.nextEpoch z) ∧
    Live σ'.dom.e.x.ix y ∧ σ'.dom.env y = some eChild ∧ σ'.dom.e.k y = some bChild ∧
    σ'.proto.rev y = some 0 ∧ σ'.proto.nextEpoch y = some 0 ∧
    σ'.dom.e.x.ix ⟨x, n⟩ = some (.open_ (.queued y σ.dom.e.x.evN) none) ∧
    σ'.dom.e.x.q y = some [.msgEv σ.dom.e.x.evN x body] := by
  intro y σ' g'
  have hka : CoreKernelAuth P σ.dom.e x (.eff (.spawnFresh bChild body)) :=
    ⟨σ, rfl, Or.inr ⟨bid, aReq, cfgOv, lamOv, hinv⟩⟩
  have hscope : σ.dom.scopes ex.frozen.scope := hscopeX ex hex
  rcases spawnFresh_collect hv hg hlx hnx hfresh hbuild hscope hval hin hka with
    ⟨hVF, hg', hgm, hke, hreg, _, hobj, _, _, _, hrc, _, _, hLive, hzne, hyL, hey, hky, hry, hny, hN, _, hqy⟩
  have hceq := hbuild.ceil_eq
  rcases bindingChildCeiling_le P ex fb aReq with ⟨hl1, hl2, hl3⟩
  have hce : eChild.ceiling = bindingChildCeiling P ex fb aReq := hceq
  refine ⟨.invokeBindingOk hlx hval hscopeX hinv hex hfb hdy hinT hnx hfresh hbuild hin, hVF, hg', hgm, hke,
    fun o ho => by simp [encIxId_refs] at ho, hbuild.key_eq, hce, hce ▸ hl1, hce ▸ hl2, hce ▸ hl3, hbuild.link_eq,
    hreg, hobj, hrc, hLive, hzne, hyL, hey, hky, hry, hny, hN, hqy⟩

/-- **InvokeBinding step inversion.** Every `InvokeBinding` step is either the authorized success realization
    (`invokeBindingOk_spec`) or the authorized dynamic-creation failure (`invokeBindingFail_spec`); both require a
    structurally valid, authorized invocation (typed `Authorized`, active scope, frozen binding, input contract of
    the bound target, valid references) — unauthorized or structurally invalid requests have no step. -/
theorem invokeBinding_step_cases {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {bid : BindingId} {aReq : Authority} {cfgOv : Option Value} {lamOv : LinkSpec}
    {body : Option Value} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hs : CoreEffectStep H P x (.invokeBinding bid aReq cfgOv lamOv body) σ g σ' g' v) :
    Live σ.dom.e.x.ix x ∧ OptValOK P σ x body ∧ ScopeActive σ x ∧
    P.authorized σ x (.effect (.invokeBinding bid aReq cfgOv lamOv body)) ∧
    ∃ ex fb dy n, σ.dom.env x = some ex ∧ ex.frozen.bindings bid = some fb ∧
      σ.dom.reg.history fb.target = some dy ∧ PM.InContract dy.impl.kind dy.impl.spec body ∧
      σ.dom.e.x.next x = some n ∧
      ((σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧ ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope ex.ceiling
            (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq (childPool σ ex) (bindingChildLink ex fb lamOv)
            fb.cfgOv cfgOv bChild eChild ∧ PM.InContract bChild.kind bChild.spec body ∧
          σ' = collectFull (withFreshChild σ (realizeOpenFresh σ.dom.e x n body bChild) (IxId.child ⟨x, n⟩) eChild) ∧
          g' = collectGhost (realizeOpenFresh σ.dom.e x n body bChild).x g ∧ v = some (encIxId ⟨x, n⟩)) ∨
       (¬ (σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧ ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope ex.ceiling
            (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq (childPool σ ex) (bindingChildLink ex fb lamOv)
            fb.cfgOv cfgOv bChild eChild) ∧
        σ' = collectFull (withDomE σ (realizeImmediateResult σ.dom.e x n
          (.failed, some (encCreateFail (createFailReasonOf P σ ex fb aReq))))) ∧
        g' = collectGhost (realizeImmediateResult σ.dom.e x n
          (.failed, some (encCreateFail (createFailReasonOf P σ ex fb aReq)))).x
          (upd g ⟨x, n⟩ (some (.failed, some (encCreateFail (createFailReasonOf P σ ex fb aReq))))) ∧
        v = some (encIxId ⟨x, n⟩))) := by
  cases hs with
  | invokeBindingOk hlx hval hscope hinv hex hfb hdy hinT hnx hfresh hbuild hin =>
    exact ⟨hlx, hval, hscope, hinv, _, _, _, _, hex, hfb, hdy, hinT, hnx,
      Or.inl ⟨hfresh, _, _, hbuild, hin, rfl, rfl, rfl⟩⟩
  | invokeBindingFail hlx hval hscope hinv hex hfb hdy hinT hnx hfail =>
    exact ⟨hlx, hval, hscope, hinv, _, _, _, _, hex, hfb, hdy, hinT, hnx, Or.inr ⟨hfail, rfl, rfl, rfl⟩⟩

/-- **InvokeBinding dynamic-failure specification (`G-exec-15`, `TR-19`, `TF-19`).** From a valid state, an
    authorized, structurally valid invocation whose `BuildEnv` fails: preserves `ValidFull` and ghost validity,
    settlement integrity, projects to the Kernel `invokeFailImm` step under the authority-preserving Kernel
    interpretation, changes only `Σ_E` (no execution is born or dies; the whole protocol state is unchanged); the
    fresh interaction `j = (x, N(x))` is directly `Pending((Failed, Some(enc(reason))), none)` with recorded ghost
    outcome and exactly one `CompEv(x, j)` appended to `Q(x)`, where `reason` is the deterministic failure
    classification; no child identity is born; reply `Some(enc(j))`. -/
theorem invokeBindingFail_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {bid : BindingId} {aReq : Authority} {cfgOv : Option Value} {lamOv : LinkSpec}
    {body : Option Value} {σ : FullState PM} {g : GhostRes Value} {n : Nat} {ex : ExecEnv} {fb : FrozenBinding}
    {dy : Definition PM}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hlx : Live σ.dom.e.x.ix x) (hval : OptValOK P σ x body) (hscopeX : ScopeActive σ x)
    (hinv : P.authorized σ x (.effect (.invokeBinding bid aReq cfgOv lamOv body)))
    (hex : σ.dom.env x = some ex) (hfb : ex.frozen.bindings bid = some fb)
    (hdy : σ.dom.reg.history fb.target = some dy) (hinT : PM.InContract dy.impl.kind dy.impl.spec body)
    (hnx : σ.dom.e.x.next x = some n)
    (hfail : ¬ (σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧ ∃ bChild eChild,
      BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope ex.ceiling
        (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq (childPool σ ex) (bindingChildLink ex fb lamOv)
        fb.cfgOv cfgOv bChild eChild)) :
    let err := encCreateFail (createFailReasonOf P σ ex fb aReq)
    let raw := realizeImmediateResult σ.dom.e x n (.failed, some err)
    let σ' := collectFull (withDomE σ raw)
    let g' := collectGhost raw.x (upd g ⟨x, n⟩ (some (.failed, some err)))
    CoreEffectStep H P x (.invokeBinding bid aReq cfgOv lamOv body) σ g σ' g' (some (encIxId ⟨x, n⟩)) ∧
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    EffectStep (CoreKernelAuth P) x (.invokeFailImm (some err)) σ.projE g σ'.projE g' ∧
    σ'.dom = { σ.dom with e := σ'.dom.e } ∧ σ'.proto = σ.proto ∧
    (∀ o ∈ (encIxId ⟨x, n⟩).refs, (σ'.dom.objs o).isSome) ∧
    σ'.dom.e.x.ix ⟨x, n⟩ = some (.pending (.failed, some err) none) ∧ g' ⟨x, n⟩ = some (.failed, some err) ∧
    σ'.dom.e.x.q x = (σ.dom.e.x.q x).map (· ++ [.compEv x ⟨x, n⟩]) ∧
    σ'.dom.e.x.next (IxId.child ⟨x, n⟩) = σ.dom.e.x.next (IxId.child ⟨x, n⟩) ∧
    (∀ j, j ≠ ⟨x, n⟩ → σ'.dom.e.x.ix j = σ.dom.e.x.ix j) ∧ σ'.dom.e.k = σ.dom.e.k := by
  intro err raw σ' g'
  have hka : CoreKernelAuth P σ.dom.e x (.eff (.invokeFailImm (some err))) :=
    ⟨σ, rfl, ⟨bid, aReq, cfgOv, lamOv, body, hinv⟩⟩
  have hke : EffectStep (CoreKernelAuth P) x (.invokeFailImm (some err)) σ.dom.e g (collectE raw) g' :=
    .invokeFailImm hlx hka hnx
  rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
  have hfresh : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
  have hrawN : raw.x.ix ⟨x, n⟩ = some (.pending (.failed, some err) none) := by
    simp only [raw, realizeImmediateResult, upd_eq]
  have hrawIx : ∀ j, j ≠ ⟨x, n⟩ → raw.x.ix j = σ.dom.e.x.ix j := by
    intro j hjn; simp only [raw, realizeImmediateResult]; rw [upd_ne _ _ hjn]
  have hqRaw : raw.x.q = enqEv σ.dom.e.x.q x (.compEv x ⟨x, n⟩) := rfl
  have hLive : ∀ z, Live raw.x.ix z ↔ Live σ.dom.e.x.ix z := by
    have hedge : ∀ a b, Edge raw.x.ix a b ↔ Edge σ.dom.e.x.ix a b := by
      intro a b; constructor
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        by_cases hjn : j = ⟨x, n⟩
        · subst hjn; rw [hrawN] at hj; cases hj
        · rw [hrawIx j hjn] at hj; exact ⟨j, l, o, hj, rfl, rfl⟩
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
        exact ⟨j, l, o, by rw [hrawIx j hjn]; exact hj, rfl, rfl⟩
    exact live_of_edge_iff hedge
  have hcIx : ∀ j, j ≠ ⟨x, n⟩ → (collectE raw).x.ix j = σ.dom.e.x.ix j :=
    fun j hjn => collectE_ix_of_same hv.ve hLive (hrawIx j hjn)
  have hdelOpen : ∀ j ds, σ.proto.delivery j = some ds → ∃ l o, (collectE raw).x.ix j = some (.open_ l o) := by
    intro j ds hd
    rcases (hv.vproto.delivery_valid j ds hd).1 with ⟨l, o, hj⟩
    have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfresh] at hj; cases hj
    exact ⟨l, o, by rw [hcIx j hjn]; exact hj⟩
  rcases collectFull_withDomE_frame hv hLive hdelOpen with ⟨hdomF, hprotoF⟩
  have hk : raw.k = σ.dom.e.k := rfl
  have hVF : ValidFull H P.rightWithin σ' := by
    refine validFull_collect_of_domE hv rfl rfl hve' (fun z h => (hLive z).mp h)
      (fun z b0 _ hb0 => ⟨b0, hb0, rfl, HEq.rfl⟩) (fun gr hm => hm) ?_ ?_
    · intro o ho
      rcases ho with ⟨z, qs, e, hq, hm, hro⟩ | ⟨j, p, hj, hro⟩ | ⟨z, b, hb, hro⟩ | ⟨z, e, he, hro⟩
      · change raw.x.q z = some qs at hq
        rw [hqRaw] at hq
        by_cases hzx : z = x
        · subst hzx
          simp only [enqEv, beq_self_eq_true, ↓reduceIte] at hq
          cases hq0 : σ.dom.e.x.q z with
          | none => rw [hq0] at hq; cases hq
          | some qs0 =>
            rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
            rcases List.mem_append.mp hm with hm0 | hm1
            · exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs0, e, hq0, hm0, hro⟩))
            · simp only [List.mem_singleton] at hm1; subst hm1; simp [eventRefs] at hro
        · rw [enqEv_ne _ _ hzx] at hq
          exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
      · change raw.x.ix j = some p at hj
        by_cases hjn : j = ⟨x, n⟩
        · subst hjn; rw [hrawN] at hj; cases hj
          simp [phaseRefs, optValRefs, err, encCreateFail_refs] at hro
        · rw [hrawIx j hjn] at hj
          exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
      · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inl ⟨z, b, hb, hro⟩))))
      · exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inr (Or.inr ⟨z, e, he, hro⟩))))
    · refine delivery_premise_of_open hv (fun j l o _ hj _ => ?_)
      have hjn : j ≠ ⟨x, n⟩ := fun h => by subst h; rw [hrawN] at hj; cases hj
      exact ⟨o, by rw [← hrawIx j hjn]; exact hj⟩
  refine ⟨.invokeBindingFail hlx hval hscopeX hinv hex hfb hdy hinT hnx hfail, hVF, hg', hgm, hke, hdomF, hprotoF,
    fun o ho => by simp [encIxId_refs] at ho, ?_, ?_, ?_, ?_, hcIx, collectE_k_of_same hv.ve hLive hk⟩
  · show (collectE raw).x.ix ⟨x, n⟩ = _
    dsimp only [collectE, collectX]; rw [hrawN]; dsimp only; rw [ite_pos' ((hLive x).mpr hlx)]
  · show collectGhost raw.x _ ⟨x, n⟩ = _
    rw [collectGhost_of_not_open (fun l o h => by rw [hrawN] at h; cases h), upd_eq]
  · show (collectE raw).x.q x = _
    dsimp only [collectE, collectX]; rw [ite_pos' ((hLive x).mpr hlx), hqRaw]; simp [enqEv]
  · have hcx : IxId.child ⟨x, n⟩ ≠ x := fun h => by
      have := congrArg List.length h; simp [IxId.child] at this
    show (upd σ.dom.e.x.next x (some (n + 1))) (IxId.child ⟨x, n⟩) = _
    rw [upd_ne _ _ hcx]

/-- **InvokeBinding legality correspondence.** `CoreEffectLegal` (structural validity and authority only) holds
    exactly when a step exists — the dynamic `BuildEnv` outcome selects success or an accepted `Failed`
    interaction, never a refusal. -/
theorem invokeBinding_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {bid : BindingId} {aReq : Authority} {cfgOv : Option Value} {lamOv : LinkSpec}
    {body : Option Value} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.invokeBinding bid aReq cfgOv lamOv body) ↔
      ∃ σ' g' v, CoreEffectStep H P x (.invokeBinding bid aReq cfgOv lamOv body) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hval, hscope, hinv, ⟨ex, fb, dy, hex, hfb, hdy, hinT⟩, hnx⟩
    rcases Option.isSome_iff_exists.mp hnx with ⟨n, hn⟩
    by_cases hok : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧ ∃ bChild eChild,
        BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope ex.ceiling
          (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq (childPool σ ex) (bindingChildLink ex fb lamOv)
          fb.cfgOv cfgOv bChild eChild
    · rcases hok with ⟨hfresh, bChild, eChild, hbuild⟩
      -- the child's input contract follows from the target's (the child is bound to the frozen target definition)
      rcases buildEnv_def_match hbuild with ⟨d, _, hd, _, _, hkd, hsp⟩
      rw [hbuild.key_eq, hdy] at hd; cases hd
      have hin : PM.InContract bChild.kind bChild.spec body := by
        cases bChild; dsimp only at hkd hsp ⊢; subst hkd; cases hsp; exact hinT
      exact ⟨_, _, _, .invokeBindingOk hlx hval hscope hinv hex hfb hdy hinT hn hfresh hbuild hin⟩
    · exact ⟨_, _, _, .invokeBindingFail hlx hval hscope hinv hex hfb hdy hinT hn hok⟩
  · rintro ⟨_, _, _, hs⟩
    rcases invokeBinding_step_cases hs with ⟨hlx, hval, hscope, hinv, ex, fb, dy, n, hex, hfb, hdy, hinT, hnx, _⟩
    exact ⟨hlx, hval, hscope, hinv, ⟨ex, fb, dy, hex, hfb, hdy, hinT⟩, by rw [hnx]; rfl⟩

/-! ### 12. `Forward(x, i, Fresh(bid, c_ov, λ_ov, A_req), b')` (`D2` §2.2 Case B) -/

/-- **ForwardFresh specification.** From a valid state, `Forward(x, i, Fresh(bid, …), body)` of an interaction `i`
    held by `x` with no recorded delivery: preserves `ValidFull` and ghost validity, settlement integrity, projects to
    the Kernel `forwardFresh` step under the authority-preserving Kernel interpretation (the Kernel rule carries the
    child's input contract and the output inclusion `out(k_y) ⊆ out(x)`); authorized by the typed `Authorized` on
    the exact request through a frozen binding; registry/store/worker/receipt frame with pruning-only environments
    and revisions for every other execution (`x` may be collected: tail call). The fresh child's identity derives
    from the forwarding Effect's OWN interaction: `y = child(x, N(x))`, unborn before, and `(x, N(x))` is
    `Finished` with `(Ok, none)` (creation provenance). `y` is born live with `Env_y` (key = the FROZEN binding
    target, ceiling `A_x ∧ A_scope ∧ b.capLimit ∧ A_req`, child links `λ_ov ∧ b.childLink ∧ childLink_x`),
    `K(y) = (p_y, s_y, c_{y,0})`, revision `0`, epoch `0`, `Q(y) = [MsgEv(evN, x, body)]`. The ORIGINAL obligation is
    transferred without changing identity, owner or observation: its owner stays live, `i` is
    `Open(Queued(y, evN), obs)` and unsettled. Reply `Some(enc(y))`, reference-free. -/
theorem forwardFresh_spec {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {bid : BindingId} {aReq : Authority} {cfgOv : Option Value} {lamOv : LinkSpec}
    {body : Option Value} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x (.forwardFresh i bid aReq cfgOv lamOv body) σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    P.authorized σ x (.effect (.forwardFresh i bid aReq cfgOv lamOv body)) ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    (∀ val, v = some val → ∀ o ∈ val.refs, (σ'.dom.objs o).isSome) ∧
    ∃ n obs ex fb bChild eChild,
      σ.dom.e.x.next x = some n ∧ σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
      σ.dom.e.x.ix i = some (.open_ (.held x) obs) ∧ σ.proto.delivery i = none ∧
      σ.dom.env x = some ex ∧ ex.frozen.bindings bid = some fb ∧
      EffectStep (CoreKernelAuth P) x (.forwardFresh i bChild body) σ.projE g σ'.projE g' ∧
      v = some (encExecId (IxId.child ⟨x, n⟩)) ∧
      (∀ z e, z ≠ IxId.child ⟨x, n⟩ → σ'.dom.env z = some e → σ.dom.env z = some e) ∧
      (∀ z r, z ≠ IxId.child ⟨x, n⟩ → σ'.proto.rev z = some r → σ.proto.rev z = some r) ∧
      σ'.dom.e.x.ix ⟨x, n⟩ = some .finished ∧ g' ⟨x, n⟩ = some (.ok, none) ∧
      Live σ'.dom.e.x.ix i.owner ∧
      σ'.dom.e.x.ix i = some (.open_ (.queued (IxId.child ⟨x, n⟩) σ.dom.e.x.evN) obs) ∧ g' i = g i ∧
      Live σ'.dom.e.x.ix (IxId.child ⟨x, n⟩) ∧ σ'.dom.env (IxId.child ⟨x, n⟩) = some eChild ∧
      σ'.dom.e.k (IxId.child ⟨x, n⟩) = some bChild ∧
      σ'.proto.rev (IxId.child ⟨x, n⟩) = some 0 ∧ σ'.proto.nextEpoch (IxId.child ⟨x, n⟩) = some 0 ∧
      σ'.dom.e.x.q (IxId.child ⟨x, n⟩) = some [.msgEv σ.dom.e.x.evN x body] ∧
      eChild.frozen.key = fb.target ∧ eChild.ceiling = bindingChildCeiling P ex fb aReq ∧
      eChild.frozen.childLink = bindingChildLink ex fb lamOv := by
  cases hs with
  | forwardFresh hlx hxne hbx hi hndel hval hscopeX hinv hex hfb hdx hdy hsub hnx hfresh hbuild hin =>
    rename_i n obs bx ex fb dx dy bChild eChild
    let y := IxId.child ⟨x, n⟩
    let raw := forwardFreshRaw σ.dom.e x n i obs bChild body
    -- Kernel output-contract inclusion from the frozen definitions and the sound schema checker
    rcases hv.vcomp.env_def_match _ _ hex with ⟨dx', _, bx', hdx', _, _, hbx', hkx, hsx⟩
    rw [hdx] at hdx'; cases hdx'; rw [hbx] at hbx'; cases hbx'
    rcases buildEnv_def_match hbuild with ⟨dy', _, hdy', _, _, hkd, hsp⟩
    rw [hbuild.key_eq, hdy] at hdy'; cases hdy'
    have hout : ∀ ov, PM.OutContract bChild.kind bChild.spec ov → PM.OutContract bx.kind bx.spec ov := by
      intro ov ho
      rw [outContract_heq hkd hsp ov] at ho
      rw [outContract_heq hkx hsx ov]
      exact outContract_sub_of_subSchemaCheck (hv.vreg.def_valid _ _ hdx).1 (hv.vreg.def_valid _ _ hdy).1 hsub ov ho
    have hka : CoreKernelAuth P σ.dom.e x (.eff (.forwardFresh i bChild body)) :=
      ⟨σ, rfl, ⟨bid, aReq, cfgOv, lamOv, hinv⟩⟩
    have hke : EffectStep (CoreKernelAuth P) x (.forwardFresh i bChild body) σ.dom.e g (collectE raw)
        (collectGhost raw.x (upd g ⟨x, n⟩ (some (.ok, none)))) :=
      .forwardFresh hlx hxne hbx hi hka (buildEnv_ctx_valid hv.vreg hbuild) hin hout hnx hfresh
    rcases effectStep_preserves hv.ve hg hke with ⟨hve', hg', hgm, _⟩
    have hfreshIx : σ.dom.e.x.ix ⟨x, n⟩ = none := fresh_ix_none hv.ve.vx hnx
    have hni : i ≠ ⟨x, n⟩ := fun h => by rw [h, hfreshIx] at hi; cases hi
    have hyNotLive : ¬ Live σ.dom.e.x.ix y := fun hl => by
      have hb := hv.ve.vx.live_born y hl; dsimp only [SigmaX.Born] at hb; rw [hfresh] at hb; cases hb
    have hrawI : raw.x.ix i = some (.open_ (.queued y σ.dom.e.x.evN) obs) := by
      simp only [raw, forwardFreshRaw, y, realizeImmediateElided, upd_eq]
    have hrawN : raw.x.ix ⟨x, n⟩ = some .finished := by
      simp only [raw, forwardFreshRaw, realizeImmediateElided]; rw [upd_ne _ _ hni.symm, upd_eq]
    have hrawIx : ∀ j, j ≠ i → j ≠ ⟨x, n⟩ → raw.x.ix j = σ.dom.e.x.ix j := by
      intro j hji hjn; simp only [raw, forwardFreshRaw, realizeImmediateElided]; rw [upd_ne _ _ hji, upd_ne _ _ hjn]
    have hLiveSub : ∀ z, Live raw.x.ix z → Live σ.dom.e.x.ix z ∨ z = y := by
      intro z hz; induction hz with
      | refl => exact Or.inl (.refl root)
      | step _ he ih =>
        rcases he with ⟨j, l, o, hj, hown, rfl⟩
        by_cases hji : j = i
        · subst hji; rw [hrawI] at hj; cases hj; exact Or.inr rfl
        · by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj
          · rw [hrawIx j hji hjn] at hj
            rcases ih with ihL | hEq
            · exact Or.inl (.step ihL ⟨j, l, o, hj, hown, rfl⟩)
            · exfalso; have hl := (hv.ve.vx.open_live j l o hj).1; rw [hown, hEq] at hl; exact hyNotLive hl
    have hOwnLive : Live raw.x.ix i.owner := by
      refine live_source_of_edges (fun a b ⟨j, l, o, hj, ha, hb⟩ hne => ⟨j, l, o, ?_, ha, hb⟩)
        (hv.ve.vx.open_live i _ _ hi).1
      have hji : j ≠ i := fun h => hne (by rw [← ha, h])
      have hjn : j ≠ ⟨x, n⟩ := fun h => by rw [h, hfreshIx] at hj; cases hj
      rw [hrawIx j hji hjn]; exact hj
    have hYLive : Live raw.x.ix y := .step hOwnLive ⟨i, .queued y σ.dom.e.x.evN, obs, hrawI, rfl, rfl⟩
    have hVF : ValidFull H P.rightWithin (collectFull (withFreshChild σ raw y eChild)) := by
      refine validFull_collect_freshChild hv hve' hfresh (child_ne_root ⟨x, n⟩) hLiveSub
        (by simp only [raw, forwardFreshRaw, y, upd_eq])
        (fun z hzy => by simp only [raw, forwardFreshRaw, realizeImmediateElided]; rw [upd_ne _ _ hzy])
        hbuild (hscopeX ex hex) (fun gr hm => hm) ?_ ?_ ?_
      · intro o z qs e hq hm hro
        change upd σ.dom.e.x.q y (some [.msgEv σ.dom.e.x.evN x body]) z = some qs at hq
        by_cases hzy : z = y
        · subst hzy; rw [upd_eq] at hq; cases hq
          simp only [List.mem_singleton] at hm; subst hm
          cases hb : body with
          | none => simp [eventRefs, optValRefs, hb] at hro
          | some bv => simp [eventRefs, optValRefs, hb] at hro; exact (hval bv hb).1 o hro
        · rw [upd_ne _ _ hzy] at hq; exact hv.vdata.retained_live o (Or.inl (Or.inl ⟨z, qs, e, hq, hm, hro⟩))
      · intro o j p hj hro
        by_cases hji : j = i
        · subst hji; rw [hrawI] at hj; cases hj
          exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, .open_ (.held x) obs, hi, hro⟩)))
        · by_cases hjn : j = ⟨x, n⟩
          · subst hjn; rw [hrawN] at hj; cases hj; simp [phaseRefs] at hro
          · rw [hrawIx j hji hjn] at hj; exact hv.vdata.retained_live o (Or.inl (Or.inr (Or.inl ⟨j, p, hj, hro⟩)))
      · intro j l o ds hj hd
        have hji : j ≠ i := fun h => by subst h; rw [hndel] at hd; cases hd
        have hjn : j ≠ ⟨x, n⟩ := fun h => by subst h; rw [hrawN] at hj; cases hj
        exact ⟨o, by rw [← hrawIx j hji hjn]; exact hj⟩
    let σ'' := collectFull (withFreshChild σ raw y eChild)
    have hLy : Live (withFreshChild σ raw y eChild).dom.e.x.ix y := hYLive
    refine ⟨hVF, hg', hgm, hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, n, obs, ex, fb, bChild, eChild, hnx, hfresh,
      hi, hndel, hex, hfb, hke, rfl, ?_, ?_, ?_, ?_, (live_collectFull_iff _ _).mpr hOwnLive, ?_, ?_,
      (live_collectFull_iff _ _).mpr hYLive, ?_, ?_, ?_, ?_, ?_, hbuild.key_eq, hbuild.ceil_eq, hbuild.link_eq⟩
    · intro val hval' o ho; cases hval'; simp [encExecId_refs] at ho
    · intro z e hzy he
      rcases collectFull_env_some he with ⟨he', _⟩
      change upd σ.dom.env y (some eChild) z = some e at he'; rw [upd_ne _ _ hzy] at he'; exact he'
    · intro z r hzy hr
      rw [collectFull_rev] at hr; split at hr
      · change upd σ.proto.rev y (some 0) z = some r at hr; rw [upd_ne _ _ hzy] at hr; exact hr
      · cases hr
    · show (collectE raw).x.ix ⟨x, n⟩ = _
      dsimp only [collectE, collectX]; rw [hrawN]; dsimp only; split <;> rfl
    · show collectGhost raw.x _ ⟨x, n⟩ = _
      rw [collectGhost_of_not_open (fun l o h => by rw [hrawN] at h; cases h), upd_eq]
    · show (collectE raw).x.ix i = _
      dsimp only [collectE, collectX]; rw [hrawI]; dsimp only; rw [ite_pos' hOwnLive]
    · show collectGhost raw.x _ i = g i
      unfold collectGhost; rw [hrawI]; dsimp only; rw [ite_pos' hOwnLive, upd_ne _ _ hni]
    · show (if Live (withFreshChild σ raw y eChild).dom.e.x.ix y then upd σ.dom.env y (some eChild) y else none) = _
      rw [ite_pos' hLy, upd_eq]
    · show (if Live raw.x.ix y then raw.k y else none) = _
      rw [ite_pos' hYLive]; simp only [raw, forwardFreshRaw, y, upd_eq]
    · show (if Live (withFreshChild σ raw y eChild).dom.e.x.ix y then upd σ.proto.rev y (some 0) y else none) = _
      rw [ite_pos' hLy, upd_eq]
    · show (if Live (withFreshChild σ raw y eChild).dom.e.x.ix y then upd σ.proto.nextEpoch y (some 0) y else none) = _
      rw [ite_pos' hLy, upd_eq]
    · show (collectE raw).x.q y = _
      dsimp only [collectE, collectX]; rw [ite_pos' hYLive]
      simp only [raw, forwardFreshRaw, y, upd_eq, realizeImmediateElided]

/-- **ForwardFresh legality correspondence.** -/
theorem forwardFresh_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {i : IxId} {bid : BindingId} {aReq : Authority} {cfgOv : Option Value} {lamOv : LinkSpec}
    {body : Option Value} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x (.forwardFresh i bid aReq cfgOv lamOv body) ↔
      ∃ σ' g' v, CoreEffectStep H P x (.forwardFresh i bid aReq cfgOv lamOv body) σ g σ' g' v := by
  constructor
  · rintro ⟨hlx, hxne, ⟨bx, hbx⟩, ⟨obs, hi⟩, hndel, hval, hscope, hinv, ex, fb, dx, dy, n, hex, hfb, hdx, hdy,
      hsub, hn, hfresh, bChild, eChild, hbuild, hin⟩
    exact ⟨_, _, _, .forwardFresh hlx hxne hbx hi hndel hval hscope hinv hex hfb hdx hdy hsub hn hfresh hbuild hin⟩
  · rintro ⟨_, _, _, hs⟩
    cases hs with
    | forwardFresh hlx hxne hbx hi hndel hval hscope hinv hex hfb hdx hdy hsub hnx hfresh hbuild hin =>
      exact ⟨hlx, hxne, ⟨_, hbx⟩, ⟨_, hi⟩, hndel, hval, hscope, hinv, _, _, _, _, _, hex, hfb, hdx, hdy, hsub,
        hnx, hfresh, _, _, hbuild, hin⟩

/-! ### 13. Unified Effect-level theorems over `CoreEffectStep` -/

/-- **Effect preservation, settlement integrity, reply validity and Kernel projection.** For every `CoreEffectStep`
    from a valid state: `ValidFull` and ghost validity hold afterwards, every previously settled interaction keeps its
    ghost outcome, every reference in the reply exists in the resulting object store, and the step projects to a
    Kernel `EffectStep` under the authority-preserving Kernel interpretation `CoreKernelAuth P`. -/
theorem coreEffectStep_preserves {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {eff : CoreEffect PM} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x eff σ g σ' g' v) :
    ValidFull H P.rightWithin σ' ∧ GhostValid σ'.dom.e.x g' ∧ (∀ j r, g j = some r → g' j = some r) ∧
    (∀ val, v = some val → ∀ o ∈ val.refs, (σ'.dom.objs o).isSome) ∧
    ∃ keff, EffectStep (CoreKernelAuth P) x keff σ.projE g σ'.projE g' := by
  cases eff with
  | callExisting y body =>
    rcases callExisting_spec hv hg hs with ⟨h1, h2, h3, h4, _, _, _, h8, _⟩
    exact ⟨h1, h2, h3, h8, _, h4 _⟩
  | createRoot k scope aReq cProf cOv lam body =>
    rcases createRoot_spec hv hg hs with
      ⟨h1, h2, h3, _, _, _, h7, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hke, _⟩
    exact ⟨h1, h2, h3, h7, _, hke⟩
  | invokeBinding bid aReq cfgOv lamOv body =>
    rcases invokeBinding_step_cases hs with ⟨hlx, hval, hscope, hinv, ex, fb, dy, n, hex, hfb, hdy, hinT, hnx,
      ⟨hfresh, bChild, eChild, hbuild, hin, rfl, rfl, rfl⟩ | ⟨hfail, rfl, rfl, rfl⟩⟩
    · rcases invokeBindingOk_spec hv hg hlx hval hscope hinv hex hfb hdy hinT hnx hfresh hbuild hin with
        ⟨_, h1, h2, h3, hke, hrefs, _⟩
      exact ⟨h1, h2, h3, fun val hval' => by cases hval'; exact hrefs, _, hke⟩
    · rcases invokeBindingFail_spec hv hg hlx hval hscope hinv hex hfb hdy hinT hnx hfail with
        ⟨_, h1, h2, h3, hke, _, _, hrefs, _⟩
      exact ⟨h1, h2, h3, fun val hval' => by cases hval'; exact hrefs, _, hke⟩
  | forwardExisting i y body =>
    rcases forwardExisting_spec hv hg hs with ⟨h1, h2, h3, h4, _, _, _, _, _, _, _, _, _, hvn, _⟩
    exact ⟨h1, h2, h3, (fun val (h : v = some val) => by rw [hvn] at h; cases h), _, h4 _⟩
  | forwardFresh i bid aReq cfgOv lamOv body =>
    rcases forwardFresh_spec hv hg hs with
      ⟨h1, h2, h3, _, _, _, _, _, _, _, _, h12, _, _, _, _, _, _, _, _, _, _, _, _, hke, _⟩
    exact ⟨h1, h2, h3, h12, _, hke⟩
  | emit i obs =>
    rcases emit_spec hv hg hs with ⟨h1, h2, h3, h4, _, _, hvn, _⟩
    exact ⟨h1, h2, h3, (fun val (h : v = some val) => by rw [hvn] at h; cases h), _, h4 _⟩
  | resolve i r =>
    rcases resolve_spec hv hg hs with ⟨h1, h2, h3, h4, _, _, _, _, _, _, _, _, _, hvn, _⟩
    exact ⟨h1, h2, h3, (fun val (h : v = some val) => by rw [hvn] at h; cases h), _, h4 _⟩
  | withdraw i =>
    have hs' := hs
    cases hs with
    | withdrawOpen hlx hown hi hnx =>
      rcases withdrawOpen_spec hv hg hi hs' with ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, (fun val h => by cases h), _, h4 _⟩
    | withdrawPending hlx hown hi hnx =>
      rcases withdrawPending_spec hv hg hi hs' with ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, (fun val h => by cases h), _, h4 _⟩
  | consume i =>
    rcases consume_spec hv hg hs with ⟨h1, h2, h3, h4, _, _, h7, _⟩
    exact ⟨h1, h2, h3, h7, _, h4 _⟩
  | kill y =>
    rcases kill_spec hv hg hs with ⟨h1, h2, h3, h4, _, _, _, _, _, _, _, _, _, hvn, _⟩
    exact ⟨h1, h2, h3, (fun val (h : v = some val) => by rw [hvn] at h; cases h), _, h4⟩

/-- **Effect legality correspondence.** For every Class E Effect, `CoreEffectLegal` holds exactly when a
    `CoreEffectStep` realization exists (soundness of the guard and realization existence), with no validity premise. -/
theorem coreEffect_legal_iff {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {eff : CoreEffect PM} {σ : FullState PM} (g : GhostRes Value) :
    CoreEffectLegal H P σ x eff ↔ ∃ σ' g' v, CoreEffectStep H P x eff σ g σ' g' v := by
  cases eff with
  | callExisting y body => exact callExisting_legal_iff g
  | createRoot k scope aReq cProf cOv lam body => exact createRoot_legal_iff g
  | invokeBinding bid aReq cfgOv lamOv body => exact invokeBinding_legal_iff g
  | forwardExisting i y body => exact forwardExisting_legal_iff g
  | forwardFresh i bid aReq cfgOv lamOv body => exact forwardFresh_legal_iff g
  | emit i obs => exact emit_legal_iff g
  | resolve i r => exact resolve_legal_iff g
  | withdraw i =>
    constructor
    · intro hl
      rcases hl.2.2.1 with ⟨l, obs, hopen⟩ | ⟨r, obs, hpend⟩
      · exact (withdrawOpen_legal_iff g hopen).mp hl
      · exact (withdrawPending_legal_iff g hpend).mp hl
    · rintro ⟨σ', g', v, hs⟩
      have hs' := hs
      cases hs with
      | withdrawOpen hlx hown hi hnx => exact (withdrawOpen_legal_iff g hi).mpr ⟨_, _, _, hs'⟩
      | withdrawPending hlx hown hi hnx => exact (withdrawPending_legal_iff g hi).mpr ⟨_, _, _, hs'⟩
  | consume i => exact consume_legal_iff g
  | kill y => exact kill_legal_iff g

/-- **Effect structural properties** (reusable for `C.4`). For every `CoreEffectStep` from a valid state:
    - monotonic allocation: born identities stay born, and dead identities stay dead with unchanged counters;
    - immutable Provider specifications for every execution with a context before and after;
    - registry, scopes, object store, allocation, pins, workers and receipts are unchanged;
    - frozen environments — hence also authority ceilings — of surviving executions are unchanged (no Effect widens
      or narrows a ceiling; only `Restrict` does), and their revisions are unchanged (Effects never update `rev`);
    - every newly appearing environment belongs to a previously unborn identity initialized with revision `0`,
      epoch `0` and a Provider context;
    - reachability closure: the resulting state is `Collect_full`-closed. -/
theorem coreEffectStep_structural {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {x : ExecId} {eff : CoreEffect PM} {σ σ' : FullState PM} {g g' : GhostRes Value} {v : Option Value}
    (hv : ValidFull H P.rightWithin σ) (hg : GhostValid σ.dom.e.x g)
    (hs : CoreEffectStep H P x eff σ g σ' g' v) :
    (∀ z, σ.dom.e.x.Born z → σ'.dom.e.x.Born z) ∧
    (∀ z, σ.dom.e.x.Dead z → σ'.dom.e.x.Dead z ∧ σ'.dom.e.x.next z = σ.dom.e.x.next z) ∧
    (∀ z b b', σ.dom.e.k z = some b → σ'.dom.e.k z = some b' → b'.kind = b.kind ∧ HEq b'.spec b.spec) ∧
    σ'.dom.reg = σ.dom.reg ∧ σ'.dom.scopes = σ.dom.scopes ∧ σ'.dom.objs = σ.dom.objs ∧
    σ'.dom.allocO = σ.dom.allocO ∧ σ'.dom.pins = σ.dom.pins ∧
    σ'.proto.workers = σ.proto.workers ∧ σ'.proto.receipts = σ.proto.receipts ∧
    (∀ z e e', σ.dom.env z = some e → σ'.dom.env z = some e' → e' = e) ∧
    (∀ z r r', σ.proto.rev z = some r → σ'.proto.rev z = some r' → r' = r) ∧
    (∀ z e', σ.dom.env z = none → σ'.dom.env z = some e' →
      ¬ σ.dom.e.x.Born z ∧ σ'.proto.rev z = some 0 ∧ σ'.proto.nextEpoch z = some 0 ∧ (σ'.dom.e.k z).isSome) ∧
    collectFull σ' = σ' := by
  rcases coreEffectStep_preserves hv hg hs with ⟨_, _, _, _, keff, hke⟩
  have hdead := (effectStep_preserves hv.ve hg hke).2.2.2
  -- every constructor is `collectFull` of a raw state that keeps the static stores; environments and revisions of
  -- pre-existing executions are those of `σ`, and only a fresh child `y` (unborn in `σ`) gets new entries
  have hraw : ∃ raw : FullState PM, σ' = collectFull raw ∧ raw.dom.reg = σ.dom.reg ∧
      raw.dom.scopes = σ.dom.scopes ∧ raw.dom.objs = σ.dom.objs ∧ raw.dom.allocO = σ.dom.allocO ∧
      raw.dom.pins = σ.dom.pins ∧ raw.proto.workers = σ.proto.workers ∧ raw.proto.receipts = σ.proto.receipts ∧
      ∃ fresh : Option ExecId, (∀ y, fresh = some y → σ.dom.e.x.next y = none ∧ (raw.dom.e.k y).isSome ∧
          raw.proto.rev y = some 0 ∧ raw.proto.nextEpoch y = some 0) ∧
        (∀ z, fresh ≠ some z → raw.dom.env z = σ.dom.env z ∧ raw.proto.rev z = σ.proto.rev z) := by
    cases hs with
    | createRoot _ _ _ _ _ hnx hfresh _ _ =>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, some _, fun y hy => by
        cases hy; exact ⟨hfresh, by simp [withFreshChild, realizeOpenFresh, upd_eq], upd_eq _ _ _, upd_eq _ _ _⟩,
        fun z hz => ⟨upd_ne _ _ (fun h => hz (by rw [h])), upd_ne _ _ (fun h => hz (by rw [h]))⟩⟩
    | invokeBindingOk _ _ _ _ _ _ _ _ hnx hfresh _ _ =>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, some _, fun y hy => by
        cases hy; exact ⟨hfresh, by simp [withFreshChild, realizeOpenFresh, upd_eq], upd_eq _ _ _, upd_eq _ _ _⟩,
        fun z hz => ⟨upd_ne _ _ (fun h => hz (by rw [h])), upd_ne _ _ (fun h => hz (by rw [h]))⟩⟩
    | forwardFresh _ _ _ _ _ _ _ _ _ _ _ _ _ hnx hfresh _ _ =>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, some _, fun y hy => by
        cases hy; exact ⟨hfresh, by simp [withFreshChild, forwardFreshRaw, upd_eq], upd_eq _ _ _, upd_eq _ _ _⟩,
        fun z hz => ⟨upd_ne _ _ (fun h => hz (by rw [h])), upd_ne _ _ (fun h => hz (by rw [h]))⟩⟩
    | _ => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, none, (fun y hy => by cases hy),
        fun z _ => ⟨rfl, rfl⟩⟩
  rcases hraw with ⟨raw, rfl, hreg, hsc, hobj, hal, hpn, hwk, hrc, fresh, hfr, hold⟩
  have hfreshNotLive : ∀ y, fresh = some y → ¬ Live σ.dom.e.x.ix y := fun y hy hl => by
    have hb := hv.ve.vx.live_born y hl; dsimp only [SigmaX.Born] at hb; rw [(hfr y hy).1] at hb; cases hb
  refine ⟨fun z hz => effectStep_born_mono hke hz, hdead,
    fun z b b' hb hb' => provider_spec_immutable_effect hv.ve hb hb' hke,
    hreg, hsc, hobj, hal, hpn, hwk, hrc, ?_, ?_, ?_, collectFull_idempotent raw⟩
  · intro z e e' he he'
    rcases collectFull_env_some he' with ⟨he'', _⟩
    by_cases hz : fresh = some z
    · exact absurd ((hv.vcomp.env_dom z).mp (by rw [he]; rfl)).1 (hfreshNotLive z hz)
    · rw [(hold z hz).1, he] at he''; cases he''; rfl
  · intro z r r' hr hr'
    rw [collectFull_rev] at hr'
    split at hr'
    · by_cases hz : fresh = some z
      · exact absurd ((hv.vproto.rev_dom z).mp (by rw [hr]; rfl)) (hfreshNotLive z hz)
      · rw [(hold z hz).2, hr] at hr'; cases hr'; rfl
    · cases hr'
  · intro z e' hnone he'
    rcases collectFull_env_some he' with ⟨he'', hlz⟩
    by_cases hz : fresh = some z
    · rcases hfr z hz with ⟨hnb, hk, hr0, hn0⟩
      refine ⟨(fun hb => by dsimp only [SigmaX.Born] at hb; rw [hnb] at hb; cases hb), ?_, ?_, ?_⟩
      · rw [collectFull_rev, ite_pos' hlz, hr0]
      · rw [collectFull_nextEpoch, ite_pos' hlz, hn0]
      · show (if Live raw.dom.e.x.ix z then raw.dom.e.k z else none).isSome = true
        rw [ite_pos' hlz]; exact hk
    · rw [(hold z hz).1, hnone] at he''; cases he''

end Entelia.Core
