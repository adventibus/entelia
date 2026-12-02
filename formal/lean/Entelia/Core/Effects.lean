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
    (hopen : ∀ j l obs, eRaw.x.ix j = some (.open_ l obs) → ∃ obs', σ.dom.e.x.ix j = some (.open_ l obs')) :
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
    rcases hopen i l obs hi with ⟨obs', hi'⟩
    rw [hpin] at hi'; cases hi'
    exact ⟨⟨obs, hi⟩, hass⟩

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
      · refine delivery_premise_of_open hv (fun j l obs hj => ?_)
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
      · refine delivery_premise_of_open hv (fun j l o hj => ?_)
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
      · refine delivery_premise_of_open hv (fun j l o hj => ?_)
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

end Entelia.Core
