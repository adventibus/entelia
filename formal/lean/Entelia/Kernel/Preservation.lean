module

public import Entelia.Kernel.Ops

/-!
  Entelia 0.0.2 — Phase E Invariant Preservation, Conservation & Finality (`Entelia.Kernel.Preservation`).
  Zero-`sorry`, zero-warning machine-checked proofs over `Σ_E = (Σ_X, K)`.
-/

@[expose] public section

namespace Entelia.Kernel

attribute [local instance] Classical.propDecidable

/-! ### 1. Basic Update, Queue & Selectable Lemmas -/

@[simp] theorem upd_eq {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    upd f k v k = v := by simp [upd]

theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {k a : α} (v : β) (h : a ≠ k) :
    upd f k v a = f a := by simp [upd, h]

@[simp] theorem enqEv_eq {V : Type} (q : ExecId → Option (List (Event V))) (x : ExecId) (e : Event V) :
    enqEv q x e x = (q x).map (fun qs => qs ++ [e]) := by simp [enqEv]

theorem enqEv_ne {V : Type} (q : ExecId → Option (List (Event V))) {x y : ExecId} (e : Event V)
    (h : y ≠ x) : enqEv q x e y = q y := by simp [enqEv, h]

theorem mem_removeEv_imp {V : Type} [DecidableEq V] {e a : Event V} {qs : List (Event V)}
    (h : a ∈ removeEv e qs) : a ∈ qs := by
  induction qs with
  | nil => simp [removeEv] at h
  | cons x xs ih =>
    simp only [removeEv] at h
    split at h
    · exact List.mem_cons_of_mem x h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih h')

theorem mem_removeEv_of_ne {V : Type} [DecidableEq V] {e a : Event V} {qs : List (Event V)}
    (hm : a ∈ qs) (hne : a ≠ e) : a ∈ removeEv e qs := by
  induction qs with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [removeEv]
    rcases List.mem_cons.mp hm with rfl | h'
    · have hbe : (a == e) = false := beq_false_of_ne hne
      simp [hbe]
    · split
      · exact h'
      · exact List.mem_cons_of_mem x (ih h')

theorem removeEv_sublist {V : Type} [DecidableEq V] (e : Event V) (qs : List (Event V)) :
    (removeEv e qs).Sublist qs := by
  induction qs with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [removeEv]
    split
    · exact List.Sublist.cons x (List.Sublist.refl xs)
    · exact List.Sublist.cons_cons x ih

theorem nodup_map_removeEv {V : Type} [DecidableEq V] {e : Event V} {qs : List (Event V)}
    (h : (qs.map Event.evId).Nodup) : ((removeEv e qs).map Event.evId).Nodup :=
  h.sublist ((removeEv_sublist e qs).map Event.evId)

private theorem nodup_of_map' {α β : Type} (f : α → β) {xs : List α} (h : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm
    exact h.1 (List.mem_map.mpr ⟨x, hm, rfl⟩)

theorem not_mem_removeEv_same_evId {V : Type} [DecidableEq V] {e a : Event V} {qs : List (Event V)}
    (hnd : (qs.map Event.evId).Nodup) (he : e ∈ qs) (ha : a ∈ removeEv e qs) :
    a.evId ≠ e.evId := by
  induction qs with
  | nil => simp at he
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hxnot, hxs⟩
    simp only [removeEv] at ha
    by_cases hxe : x = e
    · subst hxe
      simp only [beq_self_eq_true, ↓reduceIte] at ha
      intro heq
      exact hxnot (List.mem_map.mpr ⟨a, ha, heq⟩)
    · have hbf : (x == e) = false := beq_false_of_ne hxe
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at ha
      have he' : e ∈ xs := (List.mem_cons.mp he).resolve_left (Ne.symm hxe)
      rcases List.mem_cons.mp ha with rfl | ha'
      · intro heq
        exact hxnot (List.mem_map.mpr ⟨e, he', heq.symm⟩)
      · exact ih hxs he' ha'

theorem nodup_append_singleton_of_not_mem {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (hnot : a ∉ xs) : (xs ++ [a]).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd.2 hnot.2⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hnd.1 h1
    · simp only [List.mem_singleton] at h2
      exact hnot.1 h2.symm

theorem selectable_mem {V : Type} {qs : List (Event V)} {e : Event V}
    (h : Selectable qs e) : e ∈ qs := by
  rcases h with ⟨pfx, sfx, rfl, _⟩
  simp

private theorem append_cons_eq_of_nodup {α : Type} {p1 p2 s1 s2 : List α} {a : α}
    (hnd : (p1 ++ a :: s1).Nodup) (heq : p1 ++ a :: s1 = p2 ++ a :: s2) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simp only [List.nil_append, List.nodup_cons] at hnd
      have ha : a ∈ s1 := by rw [htail]; simp
      exact absurd ha hnd.1
  | cons x xs ih =>
    cases p2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      simp only [List.cons_append, List.nodup_cons] at hnd
      exact absurd (by simp) hnd.1
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simp only [List.cons_append, List.nodup_cons] at hnd
      exact congrArg (x :: ·) (ih hnd.2 htail)

/-- `TF-20`: On any valid queue (`evId`s `Nodup`), `CompEv(s, i)` CANNOT be selected
    while an earlier `ObsEv(n, s', i, b)` for the same interaction `i` remains queued. -/
theorem selectable_forbids_comp_overtaking_obs {V : Type} {pfx sfx : List (Event V)}
    {s s' : ExecId} {n : Nat} {i : IxId} {b : Option V}
    (hnd : ((pfx ++ Event.compEv s i :: sfx).map Event.evId).Nodup)
    (hobs : Event.obsEv n s' i b ∈ pfx) :
    ¬ Selectable (pfx ++ Event.compEv s i :: sfx) (Event.compEv s i) := by
  intro ⟨pfx', sfx', heq, hno⟩
  have hnd' : (pfx ++ Event.compEv s i :: sfx).Nodup := nodup_of_map' Event.evId hnd
  have hp : pfx = pfx' := append_cons_eq_of_nodup hnd' heq
  subst hp
  exact hno (.obsEv n s' i b) hobs n s' b rfl

/-! ### 2. Genesis Validity (`validE_init`, `ghostValid_init`) -/

theorem live_init_iff {V : Type} (x : ExecId) : Live (SigmaX.init V).ix x ↔ x = root := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | step _ he => rcases he with ⟨i, l, obs, hi, _⟩; simp [SigmaX.init] at hi
  · rintro rfl; exact live_root _

theorem validX_init (V : Type) : ValidX (SigmaX.init V) where
  root_born := by simp [SigmaX.Born, SigmaX.init]
  live_born := by
    intro x hx; rw [live_init_iff] at hx; subst hx; simp [SigmaX.Born, SigmaX.init]
  q_dom := by
    intro x; rw [live_init_iff]; by_cases hx : x = root <;> simp [SigmaX.init, hx]
  ix_dom := by
    intro i; simp only [SigmaX.init]; by_cases ho : i.owner = root <;> simp [ho]
  child_born := by
    intro x hbx hne; simp [SigmaX.Born, SigmaX.init] at hbx; exact absurd hbx hne
  q_nodup := by
    intro x qs hq; by_cases hx : x = root <;> simp [SigmaX.init, hx] at hq; subst hq; simp
  q_evN := by
    intro x qs e n hq he; by_cases hx : x = root <;> simp [SigmaX.init, hx] at hq; subst hq; simp at he
  q_msg_unique := by
    intro x₁ x₂ qs₁ qs₂ e₁ e₂ n hq₁ _ he₁; by_cases hx : x₁ = root <;> simp [SigmaX.init, hx] at hq₁; subst hq₁; simp at he₁
  open_live := by intro i l obs hi; simp [SigmaX.init] at hi
  pend_ready_live := by intro i h; rcases h with ⟨r, obs, hi⟩ | ⟨r, hi⟩ <;> simp [SigmaX.init] at hi
  queued_to_msg := by intro i x n obs hi; simp [SigmaX.init] at hi
  queued_inj := by intro i j x n o1 o2 hi; simp [SigmaX.init] at hi
  comp_to_pend := by
    intro x qs s i hq hm; by_cases hx : x = root <;> simp [SigmaX.init, hx] at hq; subst hq; simp at hm
  pend_to_comp := by intro i r obs hi; simp [SigmaX.init] at hi
  grants_live := by intro x y r hg; simp [SigmaX.init] at hg

theorem validE_init {V : Type} {PM : ProviderModel V} (kBoot : Binding V PM)
    (hvalid : PM.CtxValid kBoot.kind kBoot.spec kBoot.ctx) : ValidE (SigmaE.init kBoot) where
  vx := validX_init V
  k_dom := by
    intro x
    change ((if x == root then some kBoot else none).isSome) ↔ Live (SigmaX.init V).ix x
    rw [live_init_iff]
    by_cases hx : x = root <;> simp [hx]
  k_typed := by
    intro x b hb
    change (if x == root then some kBoot else none) = some b at hb
    by_cases hx : x = root <;> simp [hx] at hb
    subst hb; exact hvalid

theorem ghostValid_init (V : Type) : GhostValid (SigmaX.init V) (GhostRes.init V) where
  open_none := by intro i l obs hi; simp [SigmaX.init] at hi
  pend_eq := by intro i r obs hi; simp [SigmaX.init] at hi
  ready_eq := by intro i r hi; simp [SigmaX.init] at hi
  fin_some := by intro i hi; simp [SigmaX.init] at hi
  none_none := by intro i _; rfl

/-! ### 3. 1-Step Idempotent `Collect` & Tentative-State Validity -/

theorem edge_collectX_imp {V : Type} {σ : SigmaX V} {x y : ExecId}
    (he : Edge (collectX σ).ix x y) : Edge σ.ix x y := by
  rcases he with ⟨i, l, obs, hi, rfl, rfl⟩
  simp only [collectX] at hi
  cases h : σ.ix i with
  | none => simp [h] at hi
  | some p =>
    simp only [h] at hi
    split at hi
    · cases hi; exact ⟨i, l, obs, h, rfl, rfl⟩
    · cases hi

/-- Key Reachability Invariance Theorem: `Collect` leaves the live reachable set `L` unchanged! -/
theorem live_collect_iff {V : Type} (σ : SigmaX V) (x : ExecId) :
    Live (collectX σ).ix x ↔ Live σ.ix x := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl root
    | step _ he ih => exact .step ih (edge_collectX_imp he)
  · intro h
    induction h with
    | refl => exact .refl root
    | step hr he ih =>
      rcases he with ⟨i, l, obs, hi, rfl, rfl⟩
      refine .step ih ⟨i, l, obs, ?_, rfl, rfl⟩
      have hl : Live σ.ix i.owner := hr
      simp only [collectX, hi, hl, ↓reduceIte]

theorem collectX_idempotent {V : Type} (σ : SigmaX V) : collectX (collectX σ) = collectX σ := by
  cases σ with
  | mk next evN ix q grants =>
    let σ0 : SigmaX V := ⟨next, evN, ix, q, grants⟩
    have hL : ∀ y, Live (collectX σ0).ix y ↔ Live ix y := live_collect_iff σ0
    simp only [collectX]
    congr 1
    · funext i
      cases hi : ix i with
      | none => rfl
      | some p =>
        by_cases hl : Live ix i.owner
        · have hl' : Live (collectX σ0).ix i.owner := (hL i.owner).mpr hl
          simp only [hl, ↓reduceIte]
          split
          · rfl
          · exact absurd hl' ‹_›
        · simp only [hl, ↓reduceIte]
          split <;> rfl
    · funext x
      by_cases hl : Live ix x
      · have hl' : Live (collectX σ0).ix x := (hL x).mpr hl
        simp only [hl, ↓reduceIte]
        split
        · rfl
        · exact absurd hl' ‹_›
      · have hl' : ¬ Live (collectX σ0).ix x := fun h => hl ((hL x).mp h)
        simp only [hl, ↓reduceIte]
        split
        · exact absurd ‹_› hl'
        · rfl
    · rw [List.filter_filter]
      apply List.filter_congr
      intro g _
      have h1 : Live (collectX σ0).ix g.1 ↔ Live ix g.1 := hL g.1
      have h2 : Live (collectX σ0).ix g.2.1 ↔ Live ix g.2.1 := hL g.2.1
      rw [Bool.and_eq_right_iff_imp]
      intro hd
      simp only [decide_eq_true_eq] at hd ⊢
      exact ⟨h1.mpr hd.1, h2.mpr hd.2⟩

theorem collectE_idempotent {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) :
    collectE (collectE σ) = collectE σ := by
  cases σ with
  | mk x k =>
    simp only [collectE]
    congr 1
    · exact collectX_idempotent x
    · funext y
      by_cases hl : Live x.ix y
      · have hl' : Live (collectX x).ix y := (live_collect_iff x y).mpr hl
        simp [hl, hl']
      · have hl' : ¬ Live (collectX x).ix y := by rw [live_collect_iff]; exact hl
        simp [hl, hl']

/-- Zero zombie cycles: unreachable executions have empty queue, no binding, and no live interactions. -/
theorem zero_zombie_cycles {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) {x : ExecId}
    (hdead : ¬ Live σ.x.ix x) :
    (collectE σ).x.q x = none ∧ (collectE σ).k x = none ∧
    ∀ i, i.owner = x → (collectE σ).x.ix i = none ∨ (collectE σ).x.ix i = some .finished := by
  refine ⟨by simp [collectE, collectX, hdead], by simp [collectE, hdead], ?_⟩
  intro i hi; subst hi
  simp only [collectE, collectX]
  cases σ.x.ix i with
  | none => exact Or.inl rfl
  | some p => exact Or.inr (by simp [hdead])

/-- Tentative pre-collection validity: holds on intermediate post-Effect states before `collectE`. -/
structure PreCollectValidX {V : Type} (σ : SigmaX V) : Prop where
  root_born          : σ.Born root
  live_born          : ∀ x, Live σ.ix x → σ.Born x
  q_live             : ∀ x, Live σ.ix x → (σ.q x).isSome
  ix_dom             : ∀ i, (σ.ix i).isSome ↔ ∃ k, σ.next i.owner = some k ∧ i.n < k
  child_born         : ∀ x, σ.Born x → x ≠ root →
                         ∃ i, x = i.child ∧ σ.Born i.owner ∧ (σ.ix i).isSome
  q_nodup            : ∀ x qs, Live σ.ix x → σ.q x = some qs → (qs.map Event.evId).Nodup
  q_evN              : ∀ x qs e n, Live σ.ix x → σ.q x = some qs → e ∈ qs → e.evId = .msg n → n < σ.evN
  q_msg_unique       : ∀ x₁ x₂ qs₁ qs₂ e₁ e₂ n,
                         Live σ.ix x₁ → Live σ.ix x₂ →
                         σ.q x₁ = some qs₁ → σ.q x₂ = some qs₂ →
                         e₁ ∈ qs₁ → e₂ ∈ qs₂ → e₁.evId = .msg n → e₂.evId = .msg n →
                         x₁ = x₂ ∧ e₁ = e₂
  queued_to_msg_live : ∀ i x n obs, Live σ.ix i.owner → σ.ix i = some (.open_ (.queued x n) obs) →
                         ∃ qs s b, σ.q x = some qs ∧ .msgEv n s b ∈ qs
  queued_inj_live    : ∀ i j x n obs₁ obs₂, Live σ.ix i.owner → Live σ.ix j.owner →
                         σ.ix i = some (.open_ (.queued x n) obs₁) →
                         σ.ix j = some (.open_ (.queued x n) obs₂) → i = j
  comp_to_pend_live  : ∀ x qs s i, Live σ.ix x → σ.q x = some qs → .compEv s i ∈ qs →
                         x = i.owner ∧ ∃ r obs, σ.ix i = some (.pending r obs)
  pend_to_comp_live  : ∀ i r obs, Live σ.ix i.owner → σ.ix i = some (.pending r obs) →
                         ∃ qs s, σ.q i.owner = some qs ∧ .compEv s i ∈ qs

structure PreCollectValidE {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) : Prop where
  pvx     : PreCollectValidX σ.x
  k_live  : ∀ x, Live σ.x.ix x → (σ.k x).isSome
  k_typed : ∀ x b, Live σ.x.ix x → σ.k x = some b → PM.CtxValid b.kind b.spec b.ctx

theorem validX_to_preCollect {V : Type} {σ : SigmaX V} (h : ValidX σ) : PreCollectValidX σ where
  root_born := h.root_born
  live_born := h.live_born
  q_live := fun x hl => (h.q_dom x).mpr hl
  ix_dom := h.ix_dom
  child_born := h.child_born
  q_nodup := fun x qs _ hq => h.q_nodup x qs hq
  q_evN := fun x qs e n _ hq he hn => h.q_evN x qs e n hq he hn
  q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n _ _ => h.q_msg_unique x₁ x₂ qs₁ qs₂ e₁ e₂ n
  queued_to_msg_live := fun i x n obs _ => h.queued_to_msg i x n obs
  queued_inj_live := fun i j x n o1 o2 _ _ => h.queued_inj i j x n o1 o2
  comp_to_pend_live := fun x qs s i _ => h.comp_to_pend x qs s i
  pend_to_comp_live := fun i r obs _ => h.pend_to_comp i r obs

theorem validE_to_preCollect {V : Type} {PM : ProviderModel V} {σ : SigmaE V PM} (h : ValidE σ) :
    PreCollectValidE σ where
  pvx := validX_to_preCollect h.vx
  k_live := fun x hl => (h.k_dom x).mpr hl
  k_typed := fun x b _ hb => h.k_typed x b hb

/-- Universal `Collect` Restoration Theorem: `PreCollectValidE σ → ValidE (collectE σ)`! -/
theorem collectE_of_preCollect {V : Type} {PM : ProviderModel V} {σ : SigmaE V PM}
    (h : PreCollectValidE σ) : ValidE (collectE σ) := by
  have hvx : ValidX (collectX σ.x) := {
    root_born := h.pvx.root_born
    live_born := fun x hl => h.pvx.live_born x ((live_collect_iff σ.x x).mp hl)
    q_dom := by
      intro x
      rw [live_collect_iff]
      simp only [collectX]
      by_cases hl : Live σ.x.ix x
      · simp [hl, h.pvx.q_live x hl]
      · simp [hl]
    ix_dom := by
      intro i
      simp only [collectX]
      rw [← h.pvx.ix_dom i]
      cases hi : σ.x.ix i with
      | none => simp
      | some p => by_cases hl : Live σ.x.ix i.owner <;> simp [hl]
    child_born := by
      intro x hbx hne
      rcases h.pvx.child_born x hbx hne with ⟨i, rfl, hbo, hi⟩
      refine ⟨i, rfl, hbo, ?_⟩
      simp only [collectX]
      cases hix : σ.x.ix i with
      | none => simp [hix] at hi
      | some p => by_cases hl : Live σ.x.ix i.owner <;> simp [hl]
    q_nodup := by
      intro x qs hq
      simp only [collectX] at hq
      split at hq
      · exact h.pvx.q_nodup x qs ‹_› hq
      · cases hq
    q_evN := by
      intro x qs e n hq he hn
      simp only [collectX] at hq
      split at hq
      · exact h.pvx.q_evN x qs e n ‹_› hq he hn
      · cases hq
    q_msg_unique := by
      intro x₁ x₂ qs₁ qs₂ e₁ e₂ n hq₁ hq₂ he₁ he₂ hn₁ hn₂
      simp only [collectX] at hq₁ hq₂
      split at hq₁
      · split at hq₂
        · exact h.pvx.q_msg_unique x₁ x₂ qs₁ qs₂ e₁ e₂ n ‹_› ‹_› hq₁ hq₂ he₁ he₂ hn₁ hn₂
        · cases hq₂
      · cases hq₁
    open_live := by
      intro i l obs hi
      simp only [collectX] at hi
      cases hix : σ.x.ix i with
      | none => simp [hix] at hi
      | some p =>
        simp only [hix] at hi
        split at hi
        · cases hi
          have hlo : Live σ.x.ix i.owner := ‹_›
          have hlh : Live σ.x.ix l.holder := .step hlo ⟨i, l, obs, hix, rfl, rfl⟩
          exact ⟨(live_collect_iff σ.x _).mpr hlo, (live_collect_iff σ.x _).mpr hlh⟩
        · cases hi
    pend_ready_live := by
      intro i hpr
      rcases hpr with ⟨r, obs, hi⟩ | ⟨r, hi⟩
      · simp only [collectX] at hi
        cases hix : σ.x.ix i with
        | none => simp [hix] at hi
        | some p =>
          simp only [hix] at hi
          split at hi
          · exact (live_collect_iff σ.x _).mpr ‹_›
          · cases hi
      · simp only [collectX] at hi
        cases hix : σ.x.ix i with
        | none => simp [hix] at hi
        | some p =>
          simp only [hix] at hi
          split at hi
          · exact (live_collect_iff σ.x _).mpr ‹_›
          · cases hi
    queued_to_msg := by
      intro i x n obs hi
      simp only [collectX] at hi
      cases hix : σ.x.ix i with
      | none => simp [hix] at hi
      | some p =>
        simp only [hix] at hi
        split at hi
        · cases hi
          have hlo : Live σ.x.ix i.owner := ‹_›
          have hlx : Live σ.x.ix x := .step hlo ⟨i, .queued x n, obs, hix, rfl, rfl⟩
          rcases h.pvx.queued_to_msg_live i x n obs hlo hix with ⟨qs, s, b, hq, hm⟩
          exact ⟨qs, s, b, by simp [collectX, hlx, hq], hm⟩
        · cases hi
    queued_inj := by
      intro i j x n o1 o2 hi hj
      simp only [collectX] at hi hj
      cases hix : σ.x.ix i with
      | none => simp [hix] at hi
      | some pi =>
        cases hjx : σ.x.ix j with
        | none => simp [hjx] at hj
        | some pj =>
          simp only [hix] at hi; simp only [hjx] at hj
          split at hi
          · split at hj
            · cases hi; cases hj
              exact h.pvx.queued_inj_live i j x n o1 o2 ‹_› ‹_› hix hjx
            · cases hj
          · cases hi
    comp_to_pend := by
      intro x qs s i hq hm
      simp only [collectX] at hq
      split at hq
      · have hlx : Live σ.x.ix x := ‹_›
        rcases h.pvx.comp_to_pend_live x qs s i hlx hq hm with ⟨rfl, r, obs, hi⟩
        exact ⟨rfl, r, obs, by simp [collectX, hi, hlx]⟩
      · cases hq
    pend_to_comp := by
      intro i r obs hi
      simp only [collectX] at hi
      cases hix : σ.x.ix i with
      | none => simp [hix] at hi
      | some p =>
        simp only [hix] at hi
        split at hi
        · cases hi
          have hlo : Live σ.x.ix i.owner := ‹_›
          rcases h.pvx.pend_to_comp_live i r obs hlo hix with ⟨qs, s, hq, hm⟩
          exact ⟨qs, s, by simp [collectX, hlo, hq], hm⟩
        · cases hi
    grants_live := by
      intro x y r hg
      simp only [collectX, List.mem_filter, decide_eq_true_eq] at hg
      exact ⟨(live_collect_iff σ.x x).mpr hg.2.1, (live_collect_iff σ.x y).mpr hg.2.2⟩
  }
  refine ⟨hvx, ?_, ?_⟩
  · intro x
    change ((if Live σ.x.ix x then σ.k x else none).isSome) ↔ Live (collectX σ.x).ix x
    rw [live_collect_iff]
    by_cases hl : Live σ.x.ix x
    · simp [hl, h.k_live x hl]
    · simp [hl]
  · intro x b hb
    change (if Live σ.x.ix x then σ.k x else none) = some b at hb
    split at hb
    · exact h.k_typed x b ‹_› hb
    · cases hb

/-- `collectGhost` preserves `GhostValid` AND preserves every already-settled outcome (`TR-22`)! -/
theorem collectGhost_preserves {V : Type} {σ : SigmaX V} {g : GhostRes V}
    (hg : GhostValid σ g) :
    GhostValid (collectX σ) (collectGhost σ g) ∧
    ∀ i r, g i = some r → collectGhost σ g i = some r := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i l obs hi
      simp only [collectX] at hi
      cases hix : σ.ix i with
      | none => simp [hix] at hi
      | some p =>
        simp only [hix] at hi
        split at hi
        · cases hi
          have hl : Live σ.ix i.owner := ‹_›
          simp [collectGhost, hix, hl, hg.open_none i l obs hix]
        · cases hi
    · intro i r obs hi
      simp only [collectX] at hi
      cases hix : σ.ix i with
      | none => simp [hix] at hi
      | some p =>
        simp only [hix] at hi
        split at hi
        · cases hi; simp [collectGhost, hix, hg.pend_eq i r obs hix]
        · cases hi
    · intro i r hi
      simp only [collectX] at hi
      cases hix : σ.ix i with
      | none => simp [hix] at hi
      | some p =>
        simp only [hix] at hi
        split at hi
        · cases hi; simp [collectGhost, hix, hg.ready_eq i r hix]
        · cases hi
    · intro i hi
      simp only [collectX] at hi
      cases hix : σ.ix i with
      | none => simp [hix] at hi
      | some p =>
        simp only [hix] at hi
        split at hi
        · cases hi; simp [collectGhost, hix, hg.fin_some i hix]
        · have hnl : ¬ Live σ.ix i.owner := ‹_›
          cases p with
          | open_ l obs => simp [collectGhost, hix, hnl]
          | pending r obs => simp [collectGhost, hix, hg.pend_eq i r obs hix]
          | ready r => simp [collectGhost, hix, hg.ready_eq i r hix]
          | finished => simp [collectGhost, hix, hg.fin_some i hix]
    · intro i hi
      simp only [collectX] at hi
      cases hix : σ.ix i with
      | none => simp [collectGhost, hix, hg.none_none i hix]
      | some p =>
        simp only [hix] at hi
        split at hi <;> cases hi
  · intro i r hir
    simp only [collectGhost]
    cases hix : σ.ix i with
    | some p =>
      cases p with
      | open_ l obs =>
        have hn := hg.open_none i l obs hix
        rw [hn] at hir; cases hir
      | _ => exact hir
    | none => exact hir

/-! ### 4. Core Helper Preservation Theorems -/

theorem fresh_child_unborn {V : Type} {σ : SigmaX V} (h : ValidX σ) {x : ExecId} {k : Nat}
    (hnx : σ.next x = some k) : σ.next (IxId.child ⟨x, k⟩) = none := by
  cases hne : σ.next (IxId.child ⟨x, k⟩) with
  | none => rfl
  | some k0 =>
    have hborn : σ.Born (IxId.child ⟨x, k⟩) := by simp [SigmaX.Born, hne]
    rcases h.child_born _ hborn (child_ne_root _) with ⟨i, hci, _, hi⟩
    have heq : i = ⟨x, k⟩ := (child_injective hci).symm
    subst heq
    rcases (h.ix_dom ⟨x, k⟩).mp hi with ⟨k', hk', hlt⟩
    rw [hnx] at hk'; cases hk'
    exact absurd hlt (Nat.lt_irrefl k)

theorem fresh_ix_none {V : Type} {σ : SigmaX V} (h : ValidX σ) {x : ExecId} {k : Nat}
    (hnx : σ.next x = some k) : σ.ix ⟨x, k⟩ = none := by
  cases hix : σ.ix ⟨x, k⟩ with
  | none => rfl
  | some p =>
    have hsome : (σ.ix ⟨x, k⟩).isSome := by simp [hix]
    rcases (h.ix_dom ⟨x, k⟩).mp hsome with ⟨k', hk', hlt⟩
    rw [hnx] at hk'; cases hk'
    exact absurd hlt (Nat.lt_irrefl k)

theorem live_of_edge_iff {V : Type} {ix₁ ix₂ : IxId → Option (Phase V)}
    (hEdge : ∀ a b, Edge ix₁ a b ↔ Edge ix₂ a b) (y : ExecId) : Live ix₁ y ↔ Live ix₂ y := by
  constructor
  · intro hr; induction hr with
    | refl => exact .refl root
    | step _ he ih => exact .step ih ((hEdge _ _).mp he)
  · intro hr; induction hr with
    | refl => exact .refl root
    | step _ he ih => exact .step ih ((hEdge _ _).mpr he)

/-- `RealizeImmediateElided` preserves `ValidE`, `GhostValid`, and `Live` directly. -/
theorem realizeImmediateElided_preserves {V : Type} {PM : ProviderModel V}
    {σ : SigmaE V PM} {g : GhostRes V} {x : ExecId} {k : Nat}
    (hv : ValidE σ) (hg : GhostValid σ.x g) (hnx : σ.x.next x = some k) :
    ValidE (realizeImmediateElided σ x k) ∧
    GhostValid (realizeImmediateElided σ x k).x (upd g ⟨x, k⟩ (some (.ok, none))) ∧
    (∀ y, Live (realizeImmediateElided σ x k).x.ix y ↔ Live σ.x.ix y) ∧
    (∀ i r, g i = some r → upd g ⟨x, k⟩ (some (.ok, none)) i = some r) := by
  have hfresh : σ.x.ix ⟨x, k⟩ = none := fresh_ix_none hv.vx hnx
  have hLive : ∀ y, Live (realizeImmediateElided σ x k).x.ix y ↔ Live σ.x.ix y := by
    apply live_of_edge_iff
    intro a b; constructor
    · rintro ⟨i, l, obs, hi, rfl, rfl⟩
      simp only [realizeImmediateElided] at hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq] at hi; cases hi
      · rw [upd_ne _ _ hix] at hi; exact ⟨i, l, obs, hi, rfl, rfl⟩
    · rintro ⟨i, l, obs, hi, rfl, rfl⟩
      have hne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, hfresh] at hi; cases hi
      exact ⟨i, l, obs, by simp [realizeImmediateElided, upd_ne _ _ hne, hi], rfl, rfl⟩
  have hBorn : ∀ y, (realizeImmediateElided σ x k).x.Born y ↔ σ.x.Born y := by
    intro y; simp only [SigmaX.Born, realizeImmediateElided]
    by_cases hy : y = x
    · subst hy; simp [upd, hnx]
    · simp [upd_ne _ _ hy]
  refine ⟨⟨{
    root_born := (hBorn root).mpr hv.vx.root_born
    live_born := fun y hy => (hBorn y).mpr (hv.vx.live_born y ((hLive y).mp hy))
    q_dom := fun y => by rw [hLive y]; exact hv.vx.q_dom y
    ix_dom := by
      intro i; simp only [realizeImmediateElided]
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq]; simp [upd]
      · rw [upd_ne _ _ hix, hv.vx.ix_dom i]
        by_cases ho : i.owner = x
        · simp only [upd, ho, beq_self_eq_true, ↓reduceIte, hnx, Option.some.injEq, exists_eq_left']
          have hne : i.n ≠ k := fun hn => hix (by cases i; simp_all)
          omega
        · simp [upd_ne _ _ ho]
    child_born := by
      intro y hby hne
      rcases hv.vx.child_born y ((hBorn y).mp hby) hne with ⟨i, rfl, hbo, hi⟩
      refine ⟨i, rfl, (hBorn _).mpr hbo, ?_⟩
      simp only [realizeImmediateElided]
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq]; simp
      · rw [upd_ne _ _ hix]; exact hi
    q_nodup := hv.vx.q_nodup
    q_evN := hv.vx.q_evN
    q_msg_unique := hv.vx.q_msg_unique
    open_live := by
      intro i l obs hi; simp only [realizeImmediateElided] at hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq] at hi; cases hi
      · rw [upd_ne _ _ hix] at hi
        rcases hv.vx.open_live i l obs hi with ⟨h1, h2⟩
        exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
    pend_ready_live := by
      intro i hpr; rw [hLive]; apply hv.vx.pend_ready_live i
      rcases hpr with ⟨r, obs, hi⟩ | ⟨r, hi⟩
      · simp only [realizeImmediateElided] at hi
        by_cases hix : i = ⟨x, k⟩
        · rw [hix, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hix] at hi; exact Or.inl ⟨r, obs, hi⟩
      · simp only [realizeImmediateElided] at hi
        by_cases hix : i = ⟨x, k⟩
        · rw [hix, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hix] at hi; exact Or.inr ⟨r, hi⟩
    queued_to_msg := by
      intro i y n obs hi; simp only [realizeImmediateElided] at hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq] at hi; cases hi
      · rw [upd_ne _ _ hix] at hi; exact hv.vx.queued_to_msg i y n obs hi
    queued_inj := by
      intro i j y n o1 o2 hi hj; simp only [realizeImmediateElided] at hi hj
      by_cases h1 : i = ⟨x, k⟩
      · rw [h1, upd_eq] at hi; cases hi
      · by_cases h2 : j = ⟨x, k⟩
        · rw [h2, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ h1] at hi; rw [upd_ne _ _ h2] at hj
          exact hv.vx.queued_inj i j y n o1 o2 hi hj
    comp_to_pend := by
      intro y qs s i hq hm
      rcases hv.vx.comp_to_pend y qs s i hq hm with ⟨hy, r, obs, hi⟩
      have hne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, hfresh] at hi; cases hi
      exact ⟨hy, r, obs, by simp [realizeImmediateElided, upd_ne _ _ hne, hi]⟩
    pend_to_comp := by
      intro i r obs hi; simp only [realizeImmediateElided] at hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq] at hi; cases hi
      · rw [upd_ne _ _ hix] at hi; exact hv.vx.pend_to_comp i r obs hi
    grants_live := fun a b r hgr => by
      rcases hv.vx.grants_live a b r hgr with ⟨h1, h2⟩
      exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
  }, fun y => by rw [hLive y]; exact hv.k_dom y, hv.k_typed⟩, ?_, hLive, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i l obs hi; simp only [realizeImmediateElided] at hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq] at hi; cases hi
      · rw [upd_ne _ _ hix] at hi; rw [upd_ne _ _ hix]; exact hg.open_none i l obs hi
    · intro i r obs hi; simp only [realizeImmediateElided] at hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq] at hi; cases hi
      · rw [upd_ne _ _ hix] at hi; rw [upd_ne _ _ hix]; exact hg.pend_eq i r obs hi
    · intro i r hi; simp only [realizeImmediateElided] at hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq] at hi; cases hi
      · rw [upd_ne _ _ hix] at hi; rw [upd_ne _ _ hix]; exact hg.ready_eq i r hi
    · intro i hi
      by_cases hix : i = ⟨x, k⟩
      · rw [hix, upd_eq]; simp
      · simp only [realizeImmediateElided, upd_ne _ _ hix] at hi
        rw [upd_ne _ _ hix]; exact hg.fin_some i hi
    · intro i hi
      by_cases hix : i = ⟨x, k⟩
      · simp [realizeImmediateElided, hix, upd_eq] at hi
      · simp only [realizeImmediateElided, upd_ne _ _ hix] at hi
        rw [upd_ne _ _ hix]; exact hg.none_none i hi
  · intro i r hir
    have hne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, hg.none_none _ hfresh] at hir; cases hir
    rw [upd_ne _ _ hne]; exact hir

/-! ### 4b. Clean Modular `ProcessEvent` Preservation (Split by `Event` Constructor) -/

private theorem processEventE_q_mem {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {σ : SigmaE V PM} {x y : ExecId} {qs qs' : List (Event V)} {e ev : Event V}
    (hq : σ.x.q x = some qs) (hq' : (processEventE σ x e).x.q y = some qs') (hev : ev ∈ qs') :
    ∃ qs0, σ.x.q y = some qs0 ∧ ev ∈ qs0 := by
  simp only [processEventE] at hq'
  by_cases hy : y = x
  · rw [hy] at hq' ⊢
    simp only [beq_self_eq_true, ↓reduceIte, hq, Option.map_some, Option.some.injEq] at hq'
    subst hq'; exact ⟨qs, hq, mem_removeEv_imp hev⟩
  · have hbf : (y == x) = false := beq_false_of_ne hy
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hq'
    exact ⟨qs', hq', hev⟩

theorem processEventE_preserves {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {σ : SigmaE V PM} {g : GhostRes V} {x : ExecId} {qs : List (Event V)} {e : Event V}
    (hv : ValidE σ) (hg : GhostValid σ.x g)
    (_hlx : Live σ.x.ix x) (hq : σ.x.q x = some qs) (hsel : Selectable qs e) :
    ValidE (processEventE σ x e) ∧
    GhostValid (processEventE σ x e).x g ∧
    (∀ y, Live (processEventE σ x e).x.ix y ↔ Live σ.x.ix y) := by
  have hemem : e ∈ qs := selectable_mem hsel
  have hq_dom_raw : ∀ y, ((processEventE σ x e).x.q y).isSome ↔ (σ.x.q y).isSome := by
    intro y; simp only [processEventE]
    by_cases hy : y = x
    · rw [hy]; simp [hq]
    · simp [hy]
  have hq_nodup_raw : ∀ y qs', (processEventE σ x e).x.q y = some qs' → (qs'.map Event.evId).Nodup := by
    intro y qs' hq'; simp only [processEventE] at hq'
    by_cases hy : y = x
    · rw [hy] at hq'
      simp only [beq_self_eq_true, ↓reduceIte, hq, Option.map_some, Option.some.injEq] at hq'
      subst hq'; exact nodup_map_removeEv (hv.vx.q_nodup x qs hq)
    · have hbf : (y == x) = false := beq_false_of_ne hy
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hq'
      exact hv.vx.q_nodup y qs' hq'
  have hq_evN_raw : ∀ y qs' ev n, (processEventE σ x e).x.q y = some qs' → ev ∈ qs' → ev.evId = .msg n → n < σ.x.evN := by
    intro y qs' ev n hq' hev hn
    rcases processEventE_q_mem hq hq' hev with ⟨qs0, hq0, hev0⟩
    exact hv.vx.q_evN y qs0 ev n hq0 hev0 hn
  have hq_uniq_raw : ∀ x₁ x₂ qs₁ qs₂ e₁ e₂ n,
      (processEventE σ x e).x.q x₁ = some qs₁ → (processEventE σ x e).x.q x₂ = some qs₂ →
      e₁ ∈ qs₁ → e₂ ∈ qs₂ → e₁.evId = .msg n → e₂.evId = .msg n → x₁ = x₂ ∧ e₁ = e₂ := by
    intro x₁ x₂ qs₁ qs₂ e₁ e₂ n hq₁ hq₂ he₁ he₂ hn₁ hn₂
    rcases processEventE_q_mem hq hq₁ he₁ with ⟨q1, h1, m1⟩
    rcases processEventE_q_mem hq hq₂ he₂ with ⟨q2, h2, m2⟩
    exact hv.vx.q_msg_unique x₁ x₂ q1 q2 e₁ e₂ n h1 h2 m1 m2 hn₁ hn₂
  cases e with
  | obsEv n s j body =>
    have hix_eq : (processEventE σ x (.obsEv n s j body)).x.ix = σ.x.ix := rfl
    have hLive : ∀ y, Live (processEventE σ x (.obsEv n s j body)).x.ix y ↔ Live σ.x.ix y :=
      fun _ => Iff.rfl
    refine ⟨⟨{
      root_born := hv.vx.root_born
      live_born := hv.vx.live_born
      q_dom := fun y => (hq_dom_raw y).trans (hv.vx.q_dom y)
      ix_dom := hv.vx.ix_dom
      child_born := hv.vx.child_born
      q_nodup := hq_nodup_raw
      q_evN := hq_evN_raw
      q_msg_unique := hq_uniq_raw
      open_live := hv.vx.open_live
      pend_ready_live := hv.vx.pend_ready_live
      queued_to_msg := fun i y m obs hi => by
        rcases hv.vx.queued_to_msg i y m obs hi with ⟨qs0, s0, b0, hq0, hm0⟩
        by_cases hyx : y = x
        · rw [hyx, hq] at hq0; cases hq0
          exact ⟨removeEv (.obsEv n s j body) qs, s0, b0,
                 by simp [processEventE, hyx, hq], mem_removeEv_of_ne hm0 (by intro h; cases h)⟩
        · exact ⟨qs0, s0, b0, by simp [processEventE, hyx, hq0], hm0⟩
      queued_inj := hv.vx.queued_inj
      comp_to_pend := fun y qs' s0 i hq' hm' => by
        rcases processEventE_q_mem hq hq' hm' with ⟨qs0, hq0, hm0⟩
        exact hv.vx.comp_to_pend y qs0 s0 i hq0 hm0
      pend_to_comp := fun i r obs hi => by
        rcases hv.vx.pend_to_comp i r obs hi with ⟨qs0, s0, hq0, hm0⟩
        by_cases hox : i.owner = x
        · rw [hox, hq] at hq0; cases hq0
          exact ⟨removeEv (.obsEv n s j body) qs, s0,
                 by simp [processEventE, hox, hq], mem_removeEv_of_ne hm0 (by intro h; cases h)⟩
        · exact ⟨qs0, s0, by simp [processEventE, hox, hq0], hm0⟩
      grants_live := hv.vx.grants_live
    }, hv.k_dom, hv.k_typed⟩,
      ⟨hg.open_none, hg.pend_eq, hg.ready_eq, hg.fin_some, hg.none_none⟩, hLive⟩

  | compEv s j =>
    rcases hv.vx.comp_to_pend x qs s j hq hemem with ⟨hxj, r0, obs0, hj⟩
    have hix_eq : (processEventE σ x (.compEv s j)).x.ix = upd σ.x.ix j (some (.ready r0)) := by
      simp [processEventE, hj]
    have hLive : ∀ y, Live (processEventE σ x (.compEv s j)).x.ix y ↔ Live σ.x.ix y := by
      rw [hix_eq]
      apply live_of_edge_iff
      intro a b; constructor
      · rintro ⟨i, l, obs, hi, rfl, rfl⟩
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi; exact ⟨i, l, obs, hi, rfl, rfl⟩
      · rintro ⟨i, l, obs, hi, rfl, rfl⟩
        have hij : i ≠ j := fun heq => by rw [heq, hj] at hi; cases hi
        exact ⟨i, l, obs, by rw [upd_ne _ _ hij]; exact hi, rfl, rfl⟩
    have hix_some : ∀ i, ((processEventE σ x (.compEv s j)).x.ix i).isSome ↔ (σ.x.ix i).isSome := by
      intro i; rw [hix_eq]
      by_cases hij : i = j
      · rw [hij, upd_eq, hj]; simp
      · rw [upd_ne _ _ hij]
    refine ⟨⟨{
      root_born := hv.vx.root_born
      live_born := fun y hy => hv.vx.live_born y ((hLive y).mp hy)
      q_dom := fun y => by rw [hLive y]; exact (hq_dom_raw y).trans (hv.vx.q_dom y)
      ix_dom := fun i => by rw [hix_some i]; exact hv.vx.ix_dom i
      child_born := fun y hby hne => by
        rcases hv.vx.child_born y hby hne with ⟨i, rfl, hbo, hi⟩
        exact ⟨i, rfl, hbo, (hix_some i).mpr hi⟩
      q_nodup := hq_nodup_raw
      q_evN := hq_evN_raw
      q_msg_unique := hq_uniq_raw
      open_live := fun i l obs hi => by
        rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi
          rcases hv.vx.open_live i l obs hi with ⟨h1, h2⟩
          exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
      pend_ready_live := fun i hpr => by
        rw [hLive]; apply hv.vx.pend_ready_live i
        rw [hix_eq] at hpr
        rcases hpr with ⟨r, obs, hi⟩ | ⟨r, hi⟩
        · by_cases hij : i = j
          · rw [hij, upd_eq] at hi; cases hi
          · rw [upd_ne _ _ hij] at hi; exact Or.inl ⟨r, obs, hi⟩
        · by_cases hij : i = j
          · rw [hij]; exact Or.inl ⟨r0, obs0, hj⟩
          · rw [upd_ne _ _ hij] at hi; exact Or.inr ⟨r, hi⟩
      queued_to_msg := fun i y m obs hi => by
        rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi
          rcases hv.vx.queued_to_msg i y m obs hi with ⟨qs0, s0, b0, hq0, hm0⟩
          by_cases hyx : y = x
          · rw [hyx, hq] at hq0; cases hq0
            exact ⟨removeEv (.compEv s j) qs, s0, b0,
                   by simp [processEventE, hyx, hq], mem_removeEv_of_ne hm0 (by intro h; cases h)⟩
          · exact ⟨qs0, s0, b0, by simp [processEventE, hyx, hq0], hm0⟩
      queued_inj := fun i1 i2 y m o1 o2 h1 h2 => by
        rw [hix_eq] at h1 h2
        by_cases hj1 : i1 = j
        · rw [hj1, upd_eq] at h1; cases h1
        · by_cases hj2 : i2 = j
          · rw [hj2, upd_eq] at h2; cases h2
          · rw [upd_ne _ _ hj1] at h1; rw [upd_ne _ _ hj2] at h2
            exact hv.vx.queued_inj i1 i2 y m o1 o2 h1 h2
      comp_to_pend := fun y qs' s0 i hq' hm' => by
        rcases processEventE_q_mem hq hq' hm' with ⟨qs0, hq0, hm0⟩
        rcases hv.vx.comp_to_pend y qs0 s0 i hq0 hm0 with ⟨hyi, r, obs, hi⟩
        have hij : i ≠ j := by
          intro heq
          have hyx : y = x := by rw [hyi, heq, ← hxj]
          rw [hyx] at hq'
          simp only [processEventE, beq_self_eq_true, ↓reduceIte, hq, Option.map_some, Option.some.injEq] at hq'
          subst hq'
          have hne := not_mem_removeEv_same_evId (hv.vx.q_nodup x qs hq) hemem hm'
          exact hne (by simp [Event.evId, heq])
        exact ⟨hyi, r, obs, by rw [hix_eq, upd_ne _ _ hij]; exact hi⟩
      pend_to_comp := fun i r obs hi => by
        rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi
          rcases hv.vx.pend_to_comp i r obs hi with ⟨qs0, s0, hq0, hm0⟩
          by_cases hox : i.owner = x
          · rw [hox, hq] at hq0; cases hq0
            have hne : @Event.compEv V s0 i ≠ Event.compEv s j := fun h => hij (by cases h; rfl)
            exact ⟨removeEv (.compEv s j) qs, s0,
                   by simp [processEventE, hox, hq], mem_removeEv_of_ne hm0 hne⟩
          · exact ⟨qs0, s0, by simp [processEventE, hox, hq0], hm0⟩
      grants_live := fun a b r hgr => by
        rcases hv.vx.grants_live a b r hgr with ⟨h1, h2⟩
        exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
    }, fun y => by rw [hLive y]; exact hv.k_dom y, hv.k_typed⟩, ?_, hLive⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i l obs hi; rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi; exact hg.open_none i l obs hi
      · intro i r obs hi; rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi; exact hg.pend_eq i r obs hi
      · intro i r hi; rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi; rw [hij]; exact hg.pend_eq j r0 obs0 hj
        · rw [upd_ne _ _ hij] at hi; exact hg.ready_eq i r hi
      · intro i hi; rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi; exact hg.fin_some i hi
      · intro i hi; rw [hix_eq] at hi
        by_cases hij : i = j
        · rw [hij, upd_eq] at hi; cases hi
        · rw [upd_ne _ _ hij] at hi; exact hg.none_none i hi

  | msgEv n s body =>
    have hLive : ∀ y, Live (processEventE σ x (.msgEv n s body)).x.ix y ↔ Live σ.x.ix y := by
      apply live_of_edge_iff
      intro a b; constructor
      · rintro ⟨i, l, obs, hi, rfl, rfl⟩
        simp only [processEventE] at hi
        cases hix : σ.x.ix i with
        | none => simp [hix] at hi
        | some p => cases p with
          | open_ l0 o0 => cases l0 with
            | held z => simp [hix] at hi; rcases hi with ⟨rfl, rfl⟩; exact ⟨i, .held z, o0, hix, rfl, rfl⟩
            | queued x' n' =>
              simp only [hix] at hi
              by_cases hc : x' = x ∧ n' = n
              · rcases hc with ⟨hx', hn'⟩; subst x'; subst n'
                simp at hi; rcases hi with ⟨rfl, rfl⟩
                exact ⟨i, .queued x n, o0, hix, rfl, rfl⟩
              · have hbf : (x' == x && n' == n) = false := by
                  cases hx' : (x' == x) <;> cases hn' : (n' == n) <;> simp_all
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hi
                cases hi; exact ⟨i, .queued x' n', obs, hix, rfl, rfl⟩
          | _ => simp [hix] at hi
      · rintro ⟨i, l, obs, hi, rfl, rfl⟩
        cases l with
        | held z => exact ⟨i, .held z, obs, by simp [processEventE, hi], rfl, rfl⟩
        | queued x' n' =>
          by_cases hc : x' = x ∧ n' = n
          · rcases hc with ⟨hx', hn'⟩; subst x'; subst n'
            exact ⟨i, .held x, obs, by simp [processEventE, hi], rfl, rfl⟩
          · have hbf : (x' == x && n' == n) = false := by
              cases hx' : (x' == x) <;> cases hn' : (n' == n) <;> simp_all
            exact ⟨i, .queued x' n', obs, by simp only [processEventE, hi, hbf, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
    have hix_some : ∀ i, ((processEventE σ x (.msgEv n s body)).x.ix i).isSome ↔ (σ.x.ix i).isSome := by
      intro i; simp only [processEventE]
      cases σ.x.ix i with
      | none => rfl
      | some p => cases p with
        | open_ l o => cases l with
          | held _ => simp
          | queued x' n' => by_cases h : (x' == x && n' == n) = true <;> simp [h]
        | _ => simp
    have hnot_open_eq : ∀ i p, (processEventE σ x (.msgEv n s body)).x.ix i = some p →
        (∀ l o, p ≠ .open_ l o) → σ.x.ix i = some p := by
      intro i p hi hno
      simp only [processEventE] at hi
      cases hix : σ.x.ix i with
      | none => simp [hix] at hi
      | some p0 => cases p0 with
        | open_ l0 o0 => cases l0 with
          | held _ => simp [hix] at hi; exact absurd hi.symm (hno _ _)
          | queued x' n' =>
            simp only [hix] at hi
            split at hi
            · cases hi; exact absurd rfl (hno _ _)
            · cases hi; exact absurd rfl (hno _ _)
        | _ => simp [hix] at hi; rw [hi]
    have hqueued_back : ∀ i y m o, (processEventE σ x (.msgEv n s body)).x.ix i = some (.open_ (.queued y m) o) →
        σ.x.ix i = some (.open_ (.queued y m) o) ∧ ¬ (y = x ∧ m = n) := by
      intro i y m o hi
      simp only [processEventE] at hi
      cases hix : σ.x.ix i with
      | none => simp [hix] at hi
      | some p => cases p with
        | open_ l0 o0 => cases l0 with
          | held _ => simp [hix] at hi
          | queued x' n' =>
            simp only [hix] at hi
            by_cases hc : x' = x ∧ n' = n
            · rcases hc with ⟨hx', hn'⟩; subst x'; subst n'; simp at hi
            · have hbf : (x' == x && n' == n) = false := by
                cases hx' : (x' == x) <;> cases hn' : (n' == n) <;> simp_all
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hi
              injection hi with h1; injection h1 with h2 h3; injection h2 with h4 h5
              subst h3; subst h4; subst h5; exact ⟨rfl, hc⟩
        | _ => simp [hix] at hi
    refine ⟨⟨{
      root_born := hv.vx.root_born
      live_born := fun y hy => hv.vx.live_born y ((hLive y).mp hy)
      q_dom := fun y => by rw [hLive y]; exact (hq_dom_raw y).trans (hv.vx.q_dom y)
      ix_dom := fun i => by rw [hix_some i]; exact hv.vx.ix_dom i
      child_born := fun y hby hne => by
        rcases hv.vx.child_born y hby hne with ⟨i, rfl, hbo, hi⟩
        exact ⟨i, rfl, hbo, (hix_some i).mpr hi⟩
      q_nodup := hq_nodup_raw
      q_evN := hq_evN_raw
      q_msg_unique := hq_uniq_raw
      open_live := fun i l obs hi => by
        simp only [processEventE] at hi
        cases hix : σ.x.ix i with
        | none => simp [hix] at hi
        | some p => cases p with
          | open_ l0 o0 =>
            rcases hv.vx.open_live i l0 o0 hix with ⟨h1, h2⟩
            cases l0 with
            | held z => simp [hix] at hi; rcases hi with ⟨rfl, rfl⟩; exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
            | queued x' n' =>
              simp only [hix] at hi
              by_cases hc : x' = x ∧ n' = n
              · rcases hc with ⟨rfl, rfl⟩; simp at hi; rcases hi with ⟨rfl, rfl⟩
                exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
              · have hbf : (x' == x && n' == n) = false := by
                  cases hx' : (x' == x) <;> cases hn' : (n' == n) <;> simp_all
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hi
                cases hi; exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
          | _ => simp [hix] at hi
      pend_ready_live := fun i hpr => by
        rw [hLive]; apply hv.vx.pend_ready_live i
        rcases hpr with ⟨r, o, hi⟩ | ⟨r, hi⟩
        · exact Or.inl ⟨r, o, hnot_open_eq i (.pending r o) hi (by intro _ _ h; cases h)⟩
        · exact Or.inr ⟨r, hnot_open_eq i (.ready r) hi (by intro _ _ h; cases h)⟩
      queued_to_msg := fun i y m obs hi => by
        rcases hqueued_back i y m obs hi with ⟨hix, hnc⟩
        rcases hv.vx.queued_to_msg i y m obs hix with ⟨qs0, s0, b0, hq0, hm0⟩
        by_cases hyx : y = x
        · rw [hyx, hq] at hq0; cases hq0
          have hne : Event.msgEv m s0 b0 ≠ Event.msgEv n s body := fun h => hnc ⟨hyx, by cases h; rfl⟩
          exact ⟨removeEv (.msgEv n s body) qs, s0, b0,
                 by simp [processEventE, hyx, hq], mem_removeEv_of_ne hm0 hne⟩
        · exact ⟨qs0, s0, b0, by simp [processEventE, hyx, hq0], hm0⟩
      queued_inj := fun i1 i2 y m o1 o2 h1 h2 =>
        hv.vx.queued_inj i1 i2 y m o1 o2 (hqueued_back i1 y m o1 h1).1 (hqueued_back i2 y m o2 h2).1
      comp_to_pend := fun y qs' s0 i hq' hm' => by
        rcases processEventE_q_mem hq hq' hm' with ⟨qs0, hq0, hm0⟩
        rcases hv.vx.comp_to_pend y qs0 s0 i hq0 hm0 with ⟨hyi, r, o, hi⟩
        exact ⟨hyi, r, o, by simp [processEventE, hi]⟩
      pend_to_comp := fun i r obs hi => by
        have hix := hnot_open_eq i (.pending r obs) hi (by intro _ _ h; cases h)
        rcases hv.vx.pend_to_comp i r obs hix with ⟨qs0, s0, hq0, hm0⟩
        by_cases hox : i.owner = x
        · rw [hox, hq] at hq0; cases hq0
          exact ⟨removeEv (.msgEv n s body) qs, s0,
                 by simp [processEventE, hox, hq], mem_removeEv_of_ne hm0 (by intro h; cases h)⟩
        · exact ⟨qs0, s0, by simp [processEventE, hox, hq0], hm0⟩
      grants_live := fun a b r hgr => by
        rcases hv.vx.grants_live a b r hgr with ⟨h1, h2⟩
        exact ⟨(hLive _).mpr h1, (hLive _).mpr h2⟩
    }, fun y => by rw [hLive y]; exact hv.k_dom y, hv.k_typed⟩, ?_, hLive⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i l obs hi
        simp only [processEventE] at hi
        cases hix : σ.x.ix i with
        | none => simp [hix] at hi
        | some p => cases p with
          | open_ l0 o0 => exact hg.open_none i l0 o0 hix
          | _ => simp [hix] at hi
      · intro i r o hi; exact hg.pend_eq i r o (hnot_open_eq i (.pending r o) hi (by intro _ _ h; cases h))
      · intro i r hi; exact hg.ready_eq i r (hnot_open_eq i (.ready r) hi (by intro _ _ h; cases h))
      · intro i hi; exact hg.fin_some i (hnot_open_eq i .finished hi (by intro _ _ h; cases h))
      · intro i hi
        have hnone : σ.x.ix i = none := by
          cases hix : σ.x.ix i with
          | none => rfl
          | some p =>
            have hs : ((processEventE σ x (.msgEv n s body)).x.ix i).isSome := (hix_some i).mpr (by simp [hix])
            rw [hi] at hs; simp at hs
        exact hg.none_none i hnone

/-- `Settle` over a `PreCollectValidE` state preserves `PreCollectValidE` and `GhostValid`
    while ONLY shrinking `Live`. -/
theorem settleE_preCollect {V : Type} {PM : ProviderModel V}
    {σ : SigmaE V PM} {g : GhostRes V} {i : IxId} {l : Loc} {obs : Option V} {r : Result V}
    (hp : PreCollectValidE σ) (hg : GhostValid σ.x g)
    (hi : σ.x.ix i = some (.open_ l obs))
    (hnoComp : ∀ qs s, Live σ.x.ix i.owner → σ.x.q i.owner = some qs → Event.compEv s i ∉ qs) :
    PreCollectValidE (settleE σ i l obs r) ∧
    GhostValid (settleE σ i l obs r).x (upd g i (some r)) ∧
    (∀ y, Live (settleE σ i l obs r).x.ix y → Live σ.x.ix y) ∧
    (∀ j r0, g j = some r0 → upd g i (some r) j = some r0) := by
  have hSubEdge : ∀ a b, Edge (settleE σ i l obs r).x.ix a b → Edge σ.x.ix a b := by
    rintro a b ⟨j, l', obs', hj, rfl, rfl⟩
    simp only [settleE, settleX] at hj
    by_cases hji : j = i
    · rw [hji, upd_eq] at hj; cases hj
    · rw [upd_ne _ _ hji] at hj; exact ⟨j, l', obs', hj, rfl, rfl⟩
  have hSubLive : ∀ y, Live (settleE σ i l obs r).x.ix y → Live σ.x.ix y := by
    intro y hr; induction hr with
    | refl => exact .refl root
    | step _ he ih => exact .step ih (hSubEdge _ _ he)
  have hq_orig : ∀ y qs', (settleE σ i l obs r).x.q y = some qs' →
      ∃ qs0, σ.x.q y = some qs0 ∧ (qs' = qs0 ∨ (y = i.owner ∧ qs' = qs0 ++ [.compEv l.holder i])) := by
    intro y qs' hq'; simp only [settleE, settleX] at hq'
    by_cases hy : y = i.owner
    · rw [hy, enqEv_eq] at hq'
      cases hq0 : σ.x.q i.owner with
      | none => simp [hq0] at hq'
      | some qs0 => simp [hq0] at hq'; subst hq'; exact ⟨qs0, by rw [hy]; exact hq0, Or.inr ⟨hy, rfl⟩⟩
    · rw [enqEv_ne _ _ hy] at hq'; exact ⟨qs', hq', Or.inl rfl⟩
  refine ⟨⟨{
    root_born := hp.pvx.root_born
    live_born := fun y hy => hp.pvx.live_born y (hSubLive y hy)
    q_live := fun y hly => by
      have hq0 := hp.pvx.q_live y (hSubLive y hly)
      simp only [settleE, settleX]
      by_cases hy : y = i.owner
      · rw [hy, enqEv_eq]; simp [hy ▸ hq0]
      · rw [enqEv_ne _ _ hy]; exact hq0
    ix_dom := fun j => by
      simp only [settleE, settleX]
      by_cases hji : j = i
      · rw [hji, upd_eq, ← hp.pvx.ix_dom i, hi]; simp
      · rw [upd_ne _ _ hji]; exact hp.pvx.ix_dom j
    child_born := fun y hby hne => by
      rcases hp.pvx.child_born y hby hne with ⟨j, rfl, hbo, hj⟩
      refine ⟨j, rfl, hbo, ?_⟩; simp only [settleE, settleX]
      by_cases hji : j = i
      · rw [hji, upd_eq]; simp
      · rw [upd_ne _ _ hji]; exact hj
    q_nodup := fun y qs' hly hq' => by
      have hly0 := hSubLive y hly
      rcases hq_orig y qs' hq' with ⟨qs0, hq0, rfl | ⟨hyo, rfl⟩⟩
      · exact hp.pvx.q_nodup y qs' hly0 hq0
      · rw [List.map_append]
        apply nodup_append_singleton_of_not_mem (hp.pvx.q_nodup y qs0 hly0 hq0)
        intro hm; rcases List.mem_map.mp hm with ⟨ev, hev, hevid⟩
        cases ev with
        | msgEv _ _ _ => cases hevid
        | obsEv _ _ _ _ => cases hevid
        | compEv s j =>
          cases hevid
          rw [hyo] at hly0 hq0
          exact hnoComp qs0 s hly0 hq0 hev
    q_evN := fun y qs' ev n hly hq' hev hn => by
      have hly0 := hSubLive y hly
      rcases hq_orig y qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
      · exact hp.pvx.q_evN y qs' ev n hly0 hq0 hev hn
      · rcases List.mem_append.mp hev with h1 | h2
        · exact hp.pvx.q_evN y qs0 ev n hly0 hq0 h1 hn
        · simp at h2; subst h2; cases hn
    q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n hl₁ hl₂ hq₁ hq₂ he₁ he₂ hn₁ hn₂ => by
      have ext : ∀ y qs' ev, (settleE σ i l obs r).x.q y = some qs' → ev ∈ qs' → ev.evId = .msg n →
          ∃ qs0, σ.x.q y = some qs0 ∧ ev ∈ qs0 := by
        intro y qs' ev hqy hevy hny
        rcases hq_orig y qs' hqy with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact ⟨qs', hq0, hevy⟩
        · rcases List.mem_append.mp hevy with h1 | h2
          · exact ⟨qs0, hq0, h1⟩
          · simp at h2; subst h2; cases hny
      rcases ext x₁ qs₁ e₁ hq₁ he₁ hn₁ with ⟨q1, h1, m1⟩
      rcases ext x₂ qs₂ e₂ hq₂ he₂ hn₂ with ⟨q2, h2, m2⟩
      exact hp.pvx.q_msg_unique x₁ x₂ q1 q2 e₁ e₂ n (hSubLive x₁ hl₁) (hSubLive x₂ hl₂) h1 h2 m1 m2 hn₁ hn₂
    queued_to_msg_live := fun j y n obs' hlj hj => by
      simp only [settleE, settleX] at hj
      by_cases hji : j = i
      · rw [hji, upd_eq] at hj; cases hj
      · rw [upd_ne _ _ hji] at hj
        rcases hp.pvx.queued_to_msg_live j y n obs' (hSubLive _ hlj) hj with ⟨qs0, s, b, hq0, hm0⟩
        by_cases hy : y = i.owner
        · exact ⟨qs0 ++ [.compEv l.holder i], s, b,
                 by simp [settleE, settleX, hy, hy ▸ hq0], List.mem_append_left _ hm0⟩
        · exact ⟨qs0, s, b, by simp [settleE, settleX, enqEv_ne _ _ hy, hq0], hm0⟩
    queued_inj_live := fun j₁ j₂ y n o1 o2 hl₁ hl₂ hj₁ hj₂ => by
      simp only [settleE, settleX] at hj₁ hj₂
      by_cases h1 : j₁ = i
      · rw [h1, upd_eq] at hj₁; cases hj₁
      · by_cases h2 : j₂ = i
        · rw [h2, upd_eq] at hj₂; cases hj₂
        · rw [upd_ne _ _ h1] at hj₁; rw [upd_ne _ _ h2] at hj₂
          exact hp.pvx.queued_inj_live j₁ j₂ y n o1 o2 (hSubLive _ hl₁) (hSubLive _ hl₂) hj₁ hj₂
    comp_to_pend_live := fun y qs' s j hly hq' hm' => by
      have hly0 := hSubLive y hly
      rcases hq_orig y qs' hq' with ⟨qs0, hq0, rfl | ⟨hyo, rfl⟩⟩
      · rcases hp.pvx.comp_to_pend_live y qs' s j hly0 hq0 hm' with ⟨hyj, r0, obs0, hj⟩
        have hne : j ≠ i := fun heq => by rw [heq, hi] at hj; cases hj
        exact ⟨hyj, r0, obs0, by simp [settleE, settleX, upd_ne _ _ hne, hj]⟩
      · rcases List.mem_append.mp hm' with h1 | h2
        · rcases hp.pvx.comp_to_pend_live y qs0 s j hly0 hq0 h1 with ⟨hyj, r0, obs0, hj⟩
          have hne : j ≠ i := fun heq => by rw [heq, hi] at hj; cases hj
          exact ⟨hyj, r0, obs0, by simp [settleE, settleX, upd_ne _ _ hne, hj]⟩
        · simp at h2; rcases h2 with ⟨rfl, rfl⟩
          exact ⟨hyo, r, obs, by simp [settleE, settleX, upd_eq]⟩
    pend_to_comp_live := fun j r0 obs0 hlj hj => by
      have hlj0 := hSubLive j.owner hlj
      simp only [settleE, settleX] at hj
      by_cases hji : j = i
      · rw [hji, upd_eq] at hj; cases hj
        have hqs := hp.pvx.q_live j.owner hlj0
        rcases Option.isSome_iff_exists.mp hqs with ⟨qs0, hq0⟩
        exact ⟨qs0 ++ [.compEv l.holder i], l.holder,
               by simp [settleE, settleX, hji, hji ▸ hq0], by simp [hji]⟩
      · rw [upd_ne _ _ hji] at hj
        rcases hp.pvx.pend_to_comp_live j r0 obs0 hlj0 hj with ⟨qs0, s, hq0, hm0⟩
        by_cases hy : j.owner = i.owner
        · exact ⟨qs0 ++ [.compEv l.holder i], s,
                 by simp [settleE, settleX, hy, hy ▸ hq0], List.mem_append_left _ hm0⟩
        · exact ⟨qs0, s, by simp [settleE, settleX, enqEv_ne _ _ hy, hq0], hm0⟩
  }, fun y hly => hp.k_live y (hSubLive y hly), fun y b hly hb => hp.k_typed y b (hSubLive y hly) hb⟩,
    ?_, hSubLive, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j l' obs' hj; simp only [settleE, settleX] at hj
      by_cases hji : j = i
      · rw [hji, upd_eq] at hj; cases hj
      · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.open_none j l' obs' hj
    · intro j r' obs' hj; simp only [settleE, settleX] at hj
      by_cases hji : j = i
      · rw [hji, upd_eq] at hj; cases hj; rw [hji, upd_eq]
      · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.pend_eq j r' obs' hj
    · intro j r' hj; simp only [settleE, settleX] at hj
      by_cases hji : j = i
      · rw [hji, upd_eq] at hj; cases hj
      · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.ready_eq j r' hj
    · intro j hj; simp only [settleE, settleX] at hj
      by_cases hji : j = i
      · rw [hji, upd_eq] at hj; cases hj
      · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.fin_some j hj
    · intro j hj; simp only [settleE, settleX] at hj
      by_cases hji : j = i
      · rw [hji, upd_eq] at hj; cases hj
      · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.none_none j hj
  · intro j r0 hjr
    have hne : j ≠ i := fun heq => by rw [heq, hg.open_none i l obs hi] at hjr; cases hjr
    rw [upd_ne _ _ hne]; exact hjr

theorem cancelListE_preCollect {V : Type} {PM : ProviderModel V}
    {σ : SigmaE V PM} {g : GhostRes V} (is : List IxId)
    (hp : PreCollectValidE σ) (hg : GhostValid σ.x g) :
    PreCollectValidE (cancelListE σ is) ∧
    GhostValid (cancelListE σ is).x (cancelListGhost σ.x g is) ∧
    (∀ y, Live (cancelListE σ is).x.ix y → Live σ.x.ix y) ∧
    (∀ j r0, g j = some r0 → cancelListGhost σ.x g is j = some r0) ∧
    (cancelListE σ is).x.next = σ.x.next := by
  induction is generalizing σ g with
  | nil => exact ⟨hp, hg, fun _ h => h, fun _ _ h => h, rfl⟩
  | cons i rest ih =>
    simp only [cancelListE, cancelListGhost]
    cases hi : σ.x.ix i with
    | none => exact ih hp hg
    | some p => cases p with
      | open_ l obs =>
        have hnoComp : ∀ qs s, Live σ.x.ix i.owner → σ.x.q i.owner = some qs → Event.compEv s i ∉ qs := by
          intro qs s hlo hq hm
          rcases hp.pvx.comp_to_pend_live i.owner qs s i hlo hq hm with ⟨_, r0, o0, hi'⟩
          rw [hi] at hi'; cases hi'
        rcases settleE_preCollect (r := (.cancelled, none)) hp hg hi hnoComp with ⟨hp1, hg1, hsub1, hmono1⟩
        rcases ih hp1 hg1 with ⟨hp2, hg2, hsub2, hmono2, hnext2⟩
        exact ⟨hp2, hg2, fun y hy => hsub1 y (hsub2 y hy), fun j r0 hj => hmono2 j r0 (hmono1 j r0 hj), hnext2⟩
      | _ => exact ih hp hg

/-- `CancelAll` never changes interaction counters (`N`). -/
theorem cancelListE_next {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) (is : List IxId) :
    (cancelListE σ is).x.next = σ.x.next := by
  induction is generalizing σ with
  | nil => rfl
  | cons i rest ih =>
    simp only [cancelListE]; rw [ih]
    split <;> rfl

/-- `CancelAll` never changes Provider contexts (`K`). -/
theorem cancelListE_k {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) (is : List IxId) :
    (cancelListE σ is).k = σ.k := by
  induction is generalizing σ with
  | nil => rfl
  | cons i rest ih =>
    simp only [cancelListE]; rw [ih]
    split <;> rfl

/-! ### 5. Preservation Across All 11 `EffectStep` Constructors -/

theorem effectStep_preserves {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x : ExecId} {eff : Effect V PM} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hv : ValidE σ) (hg : GhostValid σ.x g) (hs : EffectStep Auth x eff σ g σ' g') :
    ValidE σ' ∧ GhostValid σ'.x g' ∧
    (∀ i r, g i = some r → g' i = some r) ∧
    (∀ z, σ.x.Dead z → σ'.x.Dead z ∧ σ'.x.next z = σ.x.next z) := by
  cases hs with
  | callExisting hlx hly hauth hby hnx =>
    rename_i y body k
    let σ₁ := realizeOpenExisting σ x y k body
    have hfresh : σ.x.ix ⟨x, k⟩ = none := fresh_ix_none hv.vx hnx
    have hLive : ∀ z, Live σ₁.x.ix z ↔ Live σ.x.ix z := by
      intro z; constructor
      · intro hr; induction hr with
        | refl => exact .refl root
        | step _ he ih =>
          rcases he with ⟨j, l, obs, hj, rfl, rfl⟩
          simp only [σ₁, realizeOpenExisting] at hj
          by_cases hji : j = ⟨x, k⟩
          · rw [hji, upd_eq] at hj; cases hj; exact hly
          · rw [upd_ne _ _ hji] at hj; exact .step ih ⟨j, l, obs, hj, rfl, rfl⟩
      · intro hr; induction hr with
        | refl => exact .refl root
        | step _ he ih =>
          rcases he with ⟨j, l, obs, hj, rfl, rfl⟩
          have hne : j ≠ ⟨x, k⟩ := fun heq => by rw [heq, hfresh] at hj; cases hj
          exact .step ih ⟨j, l, obs, by simp [σ₁, realizeOpenExisting, upd_ne _ _ hne, hj], rfl, rfl⟩
    have hBorn : ∀ z, σ₁.x.Born z ↔ σ.x.Born z := by
      intro z; simp only [SigmaX.Born, σ₁, realizeOpenExisting]
      by_cases hz : z = x
      · subst hz; simp [upd, hnx]
      · simp [upd_ne _ _ hz]
    have hq_orig : ∀ z qs', σ₁.x.q z = some qs' →
        ∃ qs0, σ.x.q z = some qs0 ∧ (qs' = qs0 ∨ (z = y ∧ qs' = qs0 ++ [.msgEv σ.x.evN x body])) := by
      intro z qs' hq'; simp only [σ₁, realizeOpenExisting] at hq'
      by_cases hzy : z = y
      · rw [hzy, enqEv_eq] at hq'
        cases hq0 : σ.x.q y with
        | none => simp [hq0] at hq'
        | some qs0 => simp [hq0] at hq'; subst hq'; exact ⟨qs0, by rw [hzy]; exact hq0, Or.inr ⟨hzy, rfl⟩⟩
      · rw [enqEv_ne _ _ hzy] at hq'; exact ⟨qs', hq', Or.inl rfl⟩
    have hp₁ : PreCollectValidE σ₁ := ⟨{
      root_born := (hBorn root).mpr hv.vx.root_born
      live_born := fun z hz => (hBorn z).mpr (hv.vx.live_born z ((hLive z).mp hz))
      q_live := fun z hz => by
        have hq0 := (hv.vx.q_dom z).mpr ((hLive z).mp hz)
        simp only [σ₁, realizeOpenExisting]
        by_cases hzy : z = y
        · rw [hzy, enqEv_eq]; simp [hzy ▸ hq0]
        · rw [enqEv_ne _ _ hzy]; exact hq0
      ix_dom := fun j => by
        simp only [σ₁, realizeOpenExisting]
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq]; simp [upd]
        · rw [upd_ne _ _ hji, hv.vx.ix_dom j]
          by_cases ho : j.owner = x
          · simp only [upd, ho, beq_self_eq_true, ↓reduceIte, hnx, Option.some.injEq, exists_eq_left']
            have hne : j.n ≠ k := fun hn => hji (by cases j; simp_all)
            omega
          · simp [upd_ne _ _ ho]
      child_born := fun z hbz hne => by
        rcases hv.vx.child_born z ((hBorn z).mp hbz) hne with ⟨j, rfl, hbo, hj⟩
        refine ⟨j, rfl, (hBorn _).mpr hbo, ?_⟩; simp only [σ₁, realizeOpenExisting]
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq]; simp
        · rw [upd_ne _ _ hji]; exact hj
      q_nodup := fun z qs' _ hq' => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact hv.vx.q_nodup z qs' hq0
        · rw [List.map_append]
          apply nodup_append_singleton_of_not_mem (hv.vx.q_nodup z qs0 hq0)
          intro hm; rcases List.mem_map.mp hm with ⟨ev, hev, hevid⟩
          exact Nat.lt_irrefl σ.x.evN (hv.vx.q_evN z qs0 ev σ.x.evN hq0 hev hevid)
      q_evN := fun z qs' ev n _ hq' hev hn => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact Nat.lt_succ_of_lt (hv.vx.q_evN z qs' ev n hq0 hev hn)
        · rcases List.mem_append.mp hev with h1 | h2
          · exact Nat.lt_succ_of_lt (hv.vx.q_evN z qs0 ev n hq0 h1 hn)
          · simp at h2; subst h2; cases hn; exact Nat.lt_succ_self _
      q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n _ _ hq₁ hq₂ he₁ he₂ hn₁ hn₂ => by
        rcases hq_orig x₁ qs₁ hq₁ with ⟨q1, h1, rfl | ⟨hx1, rfl⟩⟩ <;>
        rcases hq_orig x₂ qs₂ hq₂ with ⟨q2, h2, rfl | ⟨hx2, rfl⟩⟩
        · exact hv.vx.q_msg_unique x₁ x₂ qs₁ qs₂ e₁ e₂ n h1 h2 he₁ he₂ hn₁ hn₂
        · rcases List.mem_append.mp he₂ with h2a | h2b
          · exact hv.vx.q_msg_unique x₁ x₂ qs₁ q2 e₁ e₂ n h1 h2 he₁ h2a hn₁ hn₂
          · simp at h2b; subst h2b; cases hn₂
            exact absurd (hv.vx.q_evN x₁ qs₁ e₁ σ.x.evN h1 he₁ hn₁) (Nat.lt_irrefl _)
        · rcases List.mem_append.mp he₁ with h1a | h1b
          · exact hv.vx.q_msg_unique x₁ x₂ q1 qs₂ e₁ e₂ n h1 h2 h1a he₂ hn₁ hn₂
          · simp at h1b; subst h1b; cases hn₁
            exact absurd (hv.vx.q_evN x₂ qs₂ e₂ σ.x.evN h2 he₂ hn₂) (Nat.lt_irrefl _)
        · rcases List.mem_append.mp he₁ with h1a | h1b <;> rcases List.mem_append.mp he₂ with h2a | h2b
          · exact hv.vx.q_msg_unique x₁ x₂ q1 q2 e₁ e₂ n h1 h2 h1a h2a hn₁ hn₂
          · simp at h2b; subst h2b; cases hn₂
            exact absurd (hv.vx.q_evN x₁ q1 e₁ σ.x.evN h1 h1a hn₁) (Nat.lt_irrefl _)
          · simp at h1b; subst h1b; cases hn₁
            exact absurd (hv.vx.q_evN x₂ q2 e₂ σ.x.evN h2 h2a hn₂) (Nat.lt_irrefl _)
          · simp at h1b h2b; subst h1b; subst h2b; exact ⟨hx1.trans hx2.symm, rfl⟩
      queued_to_msg_live := fun j z n obs _ hj => by
        simp only [σ₁, realizeOpenExisting] at hj
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq] at hj; cases hj
          rcases Option.isSome_iff_exists.mp ((hv.vx.q_dom y).mpr hly) with ⟨qs0, hq0⟩
          exact ⟨qs0 ++ [.msgEv σ.x.evN x body], x, body, by simp [σ₁, realizeOpenExisting, hq0], by simp⟩
        · rw [upd_ne _ _ hji] at hj
          rcases hv.vx.queued_to_msg j z n obs hj with ⟨qs0, s, b, hq0, hm0⟩
          by_cases hzy : z = y
          · exact ⟨qs0 ++ [.msgEv σ.x.evN x body], s, b,
                   by simp [σ₁, realizeOpenExisting, hzy, hzy ▸ hq0], List.mem_append_left _ hm0⟩
          · exact ⟨qs0, s, b, by simp [σ₁, realizeOpenExisting, enqEv_ne _ _ hzy, hq0], hm0⟩
      queued_inj_live := fun j₁ j₂ z n o1 o2 _ _ hj₁ hj₂ => by
        simp only [σ₁, realizeOpenExisting] at hj₁ hj₂
        by_cases h1 : j₁ = ⟨x, k⟩ <;> by_cases h2 : j₂ = ⟨x, k⟩
        · rw [h1, h2]
        · rw [h1, upd_eq] at hj₁; cases hj₁; rw [upd_ne _ _ h2] at hj₂
          rcases hv.vx.queued_to_msg j₂ y σ.x.evN o2 hj₂ with ⟨qs0, s, b, hq0, hm0⟩
          exact absurd (hv.vx.q_evN y qs0 (.msgEv σ.x.evN s b) σ.x.evN hq0 hm0 rfl) (Nat.lt_irrefl _)
        · rw [h2, upd_eq] at hj₂; cases hj₂; rw [upd_ne _ _ h1] at hj₁
          rcases hv.vx.queued_to_msg j₁ y σ.x.evN o1 hj₁ with ⟨qs0, s, b, hq0, hm0⟩
          exact absurd (hv.vx.q_evN y qs0 (.msgEv σ.x.evN s b) σ.x.evN hq0 hm0 rfl) (Nat.lt_irrefl _)
        · rw [upd_ne _ _ h1] at hj₁; rw [upd_ne _ _ h2] at hj₂
          exact hv.vx.queued_inj j₁ j₂ z n o1 o2 hj₁ hj₂
      comp_to_pend_live := fun z qs' s j _ hq' hm' => by
        have hm0 : ∃ qs0, σ.x.q z = some qs0 ∧ Event.compEv s j ∈ qs0 := by
          rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
          · exact ⟨qs', hq0, hm'⟩
          · rcases List.mem_append.mp hm' with h1 | h2
            · exact ⟨qs0, hq0, h1⟩
            · simp at h2
        rcases hm0 with ⟨qs0, hq0, hcm⟩
        rcases hv.vx.comp_to_pend z qs0 s j hq0 hcm with ⟨hzj, r, obs, hj⟩
        have hne : j ≠ ⟨x, k⟩ := fun heq => by rw [heq, hfresh] at hj; cases hj
        exact ⟨hzj, r, obs, by simp [σ₁, realizeOpenExisting, upd_ne _ _ hne, hj]⟩
      pend_to_comp_live := fun j r obs _ hj => by
        simp only [σ₁, realizeOpenExisting] at hj
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj
          rcases hv.vx.pend_to_comp j r obs hj with ⟨qs0, s, hq0, hm0⟩
          by_cases hoy : j.owner = y
          · exact ⟨qs0 ++ [.msgEv σ.x.evN x body], s,
                   by simp [σ₁, realizeOpenExisting, hoy, hoy ▸ hq0], List.mem_append_left _ hm0⟩
          · exact ⟨qs0, s, by simp [σ₁, realizeOpenExisting, enqEv_ne _ _ hoy, hq0], hm0⟩
    }, fun z hz => (hv.k_dom z).mpr ((hLive z).mp hz), fun z b _ hb => hv.k_typed z b hb⟩
    have hg₁ : GhostValid σ₁.x g := {
      open_none := fun j l obs hj => by
        simp only [σ₁, realizeOpenExisting] at hj
        by_cases hji : j = ⟨x, k⟩
        · rw [hji]; exact hg.none_none _ hfresh
        · rw [upd_ne _ _ hji] at hj; exact hg.open_none j l obs hj
      pend_eq := fun j r obs hj => by
        simp only [σ₁, realizeOpenExisting] at hj
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.pend_eq j r obs hj
      ready_eq := fun j r hj => by
        simp only [σ₁, realizeOpenExisting] at hj
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.ready_eq j r hj
      fin_some := fun j hj => by
        simp only [σ₁, realizeOpenExisting] at hj
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.fin_some j hj
      none_none := fun j hj => by
        simp only [σ₁, realizeOpenExisting] at hj
        by_cases hji : j = ⟨x, k⟩
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.none_none j hj
    }
    rcases collectGhost_preserves hg₁ with ⟨hg2, hgm⟩
    refine ⟨collectE_of_preCollect hp₁, hg2, hgm, ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    exact ⟨⟨(hBorn z).mpr hbz, by rw [collectE, live_collect_iff, hLive]; exact hdz⟩,
           by simp [collectE, collectX, realizeOpenExisting, upd_ne _ _ hzx]⟩

  | spawnFresh hlx hauth htyped hin hnx hfreshY =>
    rename_i bChild body k
    let i : IxId := ⟨x, k⟩
    let y := i.child
    let σ₁ := realizeOpenFresh σ x k body bChild
    have hfreshI : σ.x.ix i = none := fresh_ix_none hv.vx hnx
    have hfreshY' : σ.x.next y = none := hfreshY
    have hyx : y ≠ x := fun heq => by rw [heq, hnx] at hfreshY'; cases hfreshY'
    have hLiveSub : ∀ w, Live σ.x.ix w → Live σ₁.x.ix w := by
      intro w hr; induction hr with
      | refl => exact .refl root
      | step _ he ih =>
        rcases he with ⟨j, l, obs, hj, rfl, rfl⟩
        have hne : j ≠ i := fun heq => by rw [heq, hfreshI] at hj; cases hj
        exact .step ih ⟨j, l, obs, by simp only [σ₁, realizeOpenFresh]; rw [upd_ne _ _ hne]; exact hj, rfl, rfl⟩
    have hLive : ∀ z, Live σ₁.x.ix z ↔ Live σ.x.ix z ∨ z = y := by
      intro z; constructor
      · intro hr; induction hr with
        | refl => exact Or.inl (.refl root)
        | step _ he ih =>
          rcases he with ⟨j, l, obs, hj, rfl, rfl⟩
          simp only [σ₁, realizeOpenFresh] at hj
          by_cases hji : j = i
          · rw [hji, upd_eq] at hj; cases hj; exact Or.inr rfl
          · rw [upd_ne _ _ hji] at hj
            rcases ih with hlo | hyeq
            · exact Or.inl (.step hlo ⟨j, l, obs, hj, rfl, rfl⟩)
            · have hbo := hv.vx.live_born j.owner (hv.vx.open_live j l obs hj).1
              rw [hyeq] at hbo; simp [SigmaX.Born, hfreshY'] at hbo
      · rintro (hr | rfl)
        · exact hLiveSub z hr
        · exact .step (hLiveSub x hlx) ⟨i, .queued y σ.x.evN, none, by simp [σ₁, realizeOpenFresh, upd_eq, i, y], rfl, rfl⟩
    have hBorn : ∀ z, σ₁.x.Born z ↔ σ.x.Born z ∨ z = y := by
      intro z; simp only [SigmaX.Born, σ₁, realizeOpenFresh]
      by_cases hzy : z = y
      · rw [hzy, upd_eq]; simp
      · rw [upd_ne _ _ hzy]
        by_cases hzx : z = x
        · subst hzx; simp [upd, hnx]
        · simp [upd_ne _ _ hzx, hzy]
    have hp₁ : PreCollectValidE σ₁ := ⟨{
      root_born := (hBorn root).mpr (Or.inl hv.vx.root_born)
      live_born := fun z hz => by
        rcases (hLive z).mp hz with h1 | rfl
        · exact (hBorn z).mpr (Or.inl (hv.vx.live_born z h1))
        · exact (hBorn y).mpr (Or.inr rfl)
      q_live := fun z hz => by
        simp only [σ₁, realizeOpenFresh]
        by_cases hzy : z = y
        · rw [hzy, upd_eq]; simp
        · rw [upd_ne _ _ hzy]
          rcases (hLive z).mp hz with h1 | h2
          · exact (hv.vx.q_dom z).mpr h1
          · exact absurd h2 hzy
      ix_dom := fun j => by
        simp only [σ₁, realizeOpenFresh]
        by_cases hji : j = i
        · rw [hji, upd_eq, upd_ne _ _ hyx.symm, upd_eq]; simp [i]
        · rw [upd_ne _ _ hji, hv.vx.ix_dom j]
          by_cases hoy : j.owner = y
          · rw [hoy, upd_eq, hfreshY]; simp
          · rw [upd_ne _ _ hoy]
            by_cases hox : j.owner = x
            · simp only [upd, hox, beq_self_eq_true, ↓reduceIte, hnx, Option.some.injEq, exists_eq_left']
              have hne : j.n ≠ k := fun hn => hji (by cases j; simp_all [i])
              omega
            · simp [upd_ne _ _ hox]
      child_born := fun z hbz hne => by
        rcases (hBorn z).mp hbz with h1 | rfl
        · rcases hv.vx.child_born z h1 hne with ⟨j, rfl, hbo, hj⟩
          refine ⟨j, rfl, (hBorn _).mpr (Or.inl hbo), ?_⟩
          simp only [σ₁, realizeOpenFresh]
          by_cases hji : j = i
          · rw [hji, upd_eq]; simp
          · rw [upd_ne _ _ hji]; exact hj
        · exact ⟨i, rfl, (hBorn x).mpr (Or.inl (by simp [SigmaX.Born, hnx])), by simp [σ₁, realizeOpenFresh, upd_eq, i]⟩
      q_nodup := fun z qs' _ hq' => by
        simp only [σ₁, realizeOpenFresh] at hq'
        by_cases hzy : z = y
        · rw [hzy, upd_eq] at hq'; cases hq'; simp
        · rw [upd_ne _ _ hzy] at hq'; exact hv.vx.q_nodup z qs' hq'
      q_evN := fun z qs' ev n _ hq' hev hn => by
        simp only [σ₁, realizeOpenFresh] at hq'
        by_cases hzy : z = y
        · rw [hzy, upd_eq] at hq'; cases hq'; simp at hev; subst hev; cases hn; exact Nat.lt_succ_self _
        · rw [upd_ne _ _ hzy] at hq'; exact Nat.lt_succ_of_lt (hv.vx.q_evN z qs' ev n hq' hev hn)
      q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n _ _ hq₁ hq₂ he₁ he₂ hn₁ hn₂ => by
        simp only [σ₁, realizeOpenFresh] at hq₁ hq₂
        by_cases h1 : x₁ = y <;> by_cases h2 : x₂ = y
        · rw [h1, upd_eq] at hq₁; rw [h2, upd_eq] at hq₂; cases hq₁; cases hq₂
          simp at he₁ he₂; subst he₁; subst he₂; exact ⟨h1.trans h2.symm, rfl⟩
        · rw [h1, upd_eq] at hq₁; cases hq₁; simp at he₁; subst he₁; cases hn₁
          rw [upd_ne _ _ h2] at hq₂
          exact absurd (hv.vx.q_evN x₂ qs₂ e₂ σ.x.evN hq₂ he₂ hn₂) (Nat.lt_irrefl _)
        · rw [h2, upd_eq] at hq₂; cases hq₂; simp at he₂; subst he₂; cases hn₂
          rw [upd_ne _ _ h1] at hq₁
          exact absurd (hv.vx.q_evN x₁ qs₁ e₁ σ.x.evN hq₁ he₁ hn₁) (Nat.lt_irrefl _)
        · rw [upd_ne _ _ h1] at hq₁; rw [upd_ne _ _ h2] at hq₂
          exact hv.vx.q_msg_unique x₁ x₂ qs₁ qs₂ e₁ e₂ n hq₁ hq₂ he₁ he₂ hn₁ hn₂
      queued_to_msg_live := fun j z n obs _ hj => by
        simp only [σ₁, realizeOpenFresh] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
          exact ⟨[.msgEv σ.x.evN x body], x, body, by simp [σ₁, realizeOpenFresh, upd_eq], by simp⟩
        · rw [upd_ne _ _ hji] at hj
          have hzy : z ≠ y := fun heq => by
            have hb := hv.vx.live_born z (hv.vx.open_live j (.queued z n) obs hj).2
            rw [heq] at hb; simp [SigmaX.Born, hfreshY'] at hb
          rcases hv.vx.queued_to_msg j z n obs hj with ⟨qs0, s, b, hq0, hm0⟩
          exact ⟨qs0, s, b, by simp only [σ₁, realizeOpenFresh]; rw [upd_ne _ _ hzy]; exact hq0, hm0⟩
      queued_inj_live := fun j₁ j₂ z n o1 o2 _ _ hj₁ hj₂ => by
        simp only [σ₁, realizeOpenFresh] at hj₁ hj₂
        by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
        · rw [h1, h2]
        · rw [h1, upd_eq] at hj₁; cases hj₁; rw [upd_ne _ _ h2] at hj₂
          have hb := hv.vx.live_born y (hv.vx.open_live j₂ (.queued y σ.x.evN) o2 hj₂).2
          simp [SigmaX.Born, hfreshY'] at hb
        · rw [h2, upd_eq] at hj₂; cases hj₂; rw [upd_ne _ _ h1] at hj₁
          have hb := hv.vx.live_born y (hv.vx.open_live j₁ (.queued y σ.x.evN) o1 hj₁).2
          simp [SigmaX.Born, hfreshY'] at hb
        · rw [upd_ne _ _ h1] at hj₁; rw [upd_ne _ _ h2] at hj₂
          exact hv.vx.queued_inj j₁ j₂ z n o1 o2 hj₁ hj₂
      comp_to_pend_live := fun z qs' s j _ hq' hm' => by
        simp only [σ₁, realizeOpenFresh] at hq'
        by_cases hzy : z = y
        · rw [hzy, upd_eq] at hq'; cases hq'; simp at hm'
        · rw [upd_ne _ _ hzy] at hq'
          rcases hv.vx.comp_to_pend z qs' s j hq' hm' with ⟨hzj, r, obs, hj⟩
          have hne : j ≠ i := fun heq => by rw [heq, hfreshI] at hj; cases hj
          exact ⟨hzj, r, obs, by simp only [σ₁, realizeOpenFresh]; rw [upd_ne _ _ hne]; exact hj⟩
      pend_to_comp_live := fun j r obs _ hj => by
        simp only [σ₁, realizeOpenFresh] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj
          have hoy : j.owner ≠ y := fun heq => by
            have hb := hv.vx.live_born j.owner (hv.vx.pend_ready_live j (Or.inl ⟨r, obs, hj⟩))
            rw [heq] at hb; simp [SigmaX.Born, hfreshY'] at hb
          rcases hv.vx.pend_to_comp j r obs hj with ⟨qs0, s, hq0, hm0⟩
          exact ⟨qs0, s, by simp only [σ₁, realizeOpenFresh]; rw [upd_ne _ _ hoy]; exact hq0, hm0⟩
    }, fun z hz => by
      simp only [σ₁, realizeOpenFresh]
      by_cases hzy : z = y
      · rw [hzy, upd_eq]; simp
      · rw [upd_ne _ _ hzy]
        rcases (hLive z).mp hz with h1 | h2
        · exact (hv.k_dom z).mpr h1
        · exact absurd h2 hzy,
    fun z b _ hb => by
      simp only [σ₁, realizeOpenFresh] at hb
      by_cases hzy : z = y
      · rw [hzy, upd_eq] at hb; cases hb; exact htyped
      · rw [upd_ne _ _ hzy] at hb; exact hv.k_typed z b hb⟩
    have hg₁ : GhostValid σ₁.x g := {
      open_none := fun j l obs hj => by
        simp only [σ₁, realizeOpenFresh] at hj
        by_cases hji : j = i
        · rw [hji]; exact hg.none_none _ hfreshI
        · rw [upd_ne _ _ hji] at hj; exact hg.open_none j l obs hj
      pend_eq := fun j r obs hj => by
        simp only [σ₁, realizeOpenFresh] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.pend_eq j r obs hj
      ready_eq := fun j r hj => by
        simp only [σ₁, realizeOpenFresh] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.ready_eq j r hj
      fin_some := fun j hj => by
        simp only [σ₁, realizeOpenFresh] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.fin_some j hj
      none_none := fun j hj => by
        simp only [σ₁, realizeOpenFresh] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg.none_none j hj
    }
    rcases collectGhost_preserves hg₁ with ⟨hg2, hgm⟩
    refine ⟨collectE_of_preCollect hp₁, hg2, hgm, ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    have hzy : z ≠ y := fun heq => by rw [heq] at hbz; simp [SigmaX.Born, hfreshY'] at hbz
    exact ⟨⟨(hBorn z).mpr (Or.inl hbz), by rw [collectE, live_collect_iff, hLive]; rintro (h | h); exact hdz h; exact hzy h⟩,
           by simp only [collectE, collectX, realizeOpenFresh]; rw [upd_ne _ _ hzy, upd_ne _ _ hzx]⟩

  | invokeFailImm hlx hauth hnx =>
    rename_i err k
    let i : IxId := ⟨x, k⟩
    let σ₁ := realizeImmediateResult σ x k (.failed, err)
    have hfresh : σ.x.ix i = none := fresh_ix_none hv.vx hnx
    have hLive : ∀ z, Live σ₁.x.ix z ↔ Live σ.x.ix z := by
      apply live_of_edge_iff
      intro a b; constructor
      · rintro ⟨j, l, obs, hj, rfl, rfl⟩
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact ⟨j, l, obs, hj, rfl, rfl⟩
      · rintro ⟨j, l, obs, hj, rfl, rfl⟩
        have hne : j ≠ i := fun heq => by rw [heq, hfresh] at hj; cases hj
        exact ⟨j, l, obs, by simp only [σ₁, realizeImmediateResult]; rw [upd_ne _ _ hne]; exact hj, rfl, rfl⟩
    have hBorn : ∀ z, σ₁.x.Born z ↔ σ.x.Born z := by
      intro z; simp only [SigmaX.Born, σ₁, realizeImmediateResult]
      by_cases hz : z = x
      · subst hz; simp [upd, hnx]
      · simp [upd_ne _ _ hz]
    have hq_orig : ∀ z qs', σ₁.x.q z = some qs' →
        ∃ qs0, σ.x.q z = some qs0 ∧ (qs' = qs0 ∨ (z = x ∧ qs' = qs0 ++ [.compEv x i])) := by
      intro z qs' hq'; simp only [σ₁, realizeImmediateResult] at hq'
      by_cases hzx : z = x
      · rw [hzx, enqEv_eq] at hq'
        cases hq0 : σ.x.q x with
        | none => simp [hq0] at hq'
        | some qs0 => simp [hq0] at hq'; subst hq'; exact ⟨qs0, by rw [hzx]; exact hq0, Or.inr ⟨hzx, rfl⟩⟩
      · rw [enqEv_ne _ _ hzx] at hq'; exact ⟨qs', hq', Or.inl rfl⟩
    have hp₁ : PreCollectValidE σ₁ := ⟨{
      root_born := (hBorn root).mpr hv.vx.root_born
      live_born := fun z hz => (hBorn z).mpr (hv.vx.live_born z ((hLive z).mp hz))
      q_live := fun z hz => by
        have hq0 := (hv.vx.q_dom z).mpr ((hLive z).mp hz)
        simp only [σ₁, realizeImmediateResult]
        by_cases hzx : z = x
        · rw [hzx, enqEv_eq]; simp [hzx ▸ hq0]
        · rw [enqEv_ne _ _ hzx]; exact hq0
      ix_dom := fun j => by
        simp only [σ₁, realizeImmediateResult]
        by_cases hji : j = i
        · rw [hji, upd_eq]; simp [upd, i]
        · rw [upd_ne _ _ hji, hv.vx.ix_dom j]
          by_cases ho : j.owner = x
          · simp only [upd, ho, beq_self_eq_true, ↓reduceIte, hnx, Option.some.injEq, exists_eq_left']
            have hne : j.n ≠ k := fun hn => hji (by cases j; simp_all [i])
            omega
          · simp [upd_ne _ _ ho]
      child_born := fun z hbz hne => by
        rcases hv.vx.child_born z ((hBorn z).mp hbz) hne with ⟨j, rfl, hbo, hj⟩
        refine ⟨j, rfl, (hBorn _).mpr hbo, ?_⟩; simp only [σ₁, realizeImmediateResult]
        by_cases hji : j = i
        · rw [hji, upd_eq]; simp
        · rw [upd_ne _ _ hji]; exact hj
      q_nodup := fun z qs' _ hq' => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨hzx, rfl⟩⟩
        · exact hv.vx.q_nodup z qs' hq0
        · rw [List.map_append]
          apply nodup_append_singleton_of_not_mem (hv.vx.q_nodup z qs0 hq0)
          intro hm; rcases List.mem_map.mp hm with ⟨ev, hev, hevid⟩
          cases ev with
          | msgEv _ _ _ => cases hevid
          | obsEv _ _ _ _ => cases hevid
          | compEv s j =>
            cases hevid
            rcases hv.vx.comp_to_pend z qs0 s i hq0 hev with ⟨_, r0, o0, hi0⟩
            rw [hfresh] at hi0; cases hi0
      q_evN := fun z qs' ev n _ hq' hev hn => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact hv.vx.q_evN z qs' ev n hq0 hev hn
        · rcases List.mem_append.mp hev with h1 | h2
          · exact hv.vx.q_evN z qs0 ev n hq0 h1 hn
          · simp at h2; subst h2; cases hn
      q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n _ _ hq₁ hq₂ he₁ he₂ hn₁ hn₂ => by
        have ext : ∀ z qs' ev, σ₁.x.q z = some qs' → ev ∈ qs' → ev.evId = .msg n →
            ∃ qs0, σ.x.q z = some qs0 ∧ ev ∈ qs0 := by
          intro z qs' ev hqz hevz hnz
          rcases hq_orig z qs' hqz with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
          · exact ⟨qs', hq0, hevz⟩
          · rcases List.mem_append.mp hevz with h1 | h2
            · exact ⟨qs0, hq0, h1⟩
            · simp at h2; subst h2; cases hnz
        rcases ext x₁ qs₁ e₁ hq₁ he₁ hn₁ with ⟨q1, h1, m1⟩
        rcases ext x₂ qs₂ e₂ hq₂ he₂ hn₂ with ⟨q2, h2, m2⟩
        exact hv.vx.q_msg_unique x₁ x₂ q1 q2 e₁ e₂ n h1 h2 m1 m2 hn₁ hn₂
      queued_to_msg_live := fun j z n obs _ hj => by
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj
          rcases hv.vx.queued_to_msg j z n obs hj with ⟨qs0, s, b, hq0, hm0⟩
          by_cases hzx : z = x
          · exact ⟨qs0 ++ [.compEv x i], s, b,
                   by simp [σ₁, realizeImmediateResult, hzx, hzx ▸ hq0, i], List.mem_append_left _ hm0⟩
          · exact ⟨qs0, s, b, by simp [σ₁, realizeImmediateResult, enqEv_ne _ _ hzx, hq0], hm0⟩
      queued_inj_live := fun j₁ j₂ z n o1 o2 _ _ hj₁ hj₂ => by
        simp only [σ₁, realizeImmediateResult] at hj₁ hj₂
        by_cases h1 : j₁ = i
        · rw [h1, upd_eq] at hj₁; cases hj₁
        · by_cases h2 : j₂ = i
          · rw [h2, upd_eq] at hj₂; cases hj₂
          · rw [upd_ne _ _ h1] at hj₁; rw [upd_ne _ _ h2] at hj₂
            exact hv.vx.queued_inj j₁ j₂ z n o1 o2 hj₁ hj₂
      comp_to_pend_live := fun z qs' s j _ hq' hm' => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨hzx, rfl⟩⟩
        · rcases hv.vx.comp_to_pend z qs' s j hq0 hm' with ⟨hzj, r, obs, hj⟩
          have hne : j ≠ i := fun heq => by rw [heq, hfresh] at hj; cases hj
          exact ⟨hzj, r, obs, by simp only [σ₁, realizeImmediateResult]; rw [upd_ne _ _ hne]; exact hj⟩
        · rcases List.mem_append.mp hm' with h1 | h2
          · rcases hv.vx.comp_to_pend z qs0 s j hq0 h1 with ⟨hzj, r, obs, hj⟩
            have hne : j ≠ i := fun heq => by rw [heq, hfresh] at hj; cases hj
            exact ⟨hzj, r, obs, by simp only [σ₁, realizeImmediateResult]; rw [upd_ne _ _ hne]; exact hj⟩
          · simp at h2; rcases h2 with ⟨rfl, rfl⟩
            exact ⟨hzx, (.failed, err), none, by simp [σ₁, realizeImmediateResult, upd_eq, i]⟩
      pend_to_comp_live := fun j r obs _ hj => by
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
          rcases Option.isSome_iff_exists.mp ((hv.vx.q_dom x).mpr hlx) with ⟨qs0, hq0⟩
          exact ⟨qs0 ++ [.compEv x i], x, by simp [σ₁, realizeImmediateResult, hji, hq0, i], by simp [hji]⟩
        · rw [upd_ne _ _ hji] at hj
          rcases hv.vx.pend_to_comp j r obs hj with ⟨qs0, s, hq0, hm0⟩
          by_cases hox : j.owner = x
          · exact ⟨qs0 ++ [.compEv x i], s,
                   by simp [σ₁, realizeImmediateResult, hox, hox ▸ hq0, i], List.mem_append_left _ hm0⟩
          · exact ⟨qs0, s, by simp [σ₁, realizeImmediateResult, enqEv_ne _ _ hox, hq0], hm0⟩
    }, fun z hz => (hv.k_dom z).mpr ((hLive z).mp hz), fun z b _ hb => hv.k_typed z b hb⟩
    have hg₁ : GhostValid σ₁.x (upd g i (some (.failed, err))) := {
      open_none := fun j l obs hj => by
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.open_none j l obs hj
      pend_eq := fun j r obs hj => by
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj; rw [hji, upd_eq]
        · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.pend_eq j r obs hj
      ready_eq := fun j r hj => by
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.ready_eq j r hj
      fin_some := fun j hj => by
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.fin_some j hj
      none_none := fun j hj => by
        simp only [σ₁, realizeImmediateResult] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; rw [upd_ne _ _ hji]; exact hg.none_none j hj
    }
    rcases collectGhost_preserves hg₁ with ⟨hg2, hgm⟩
    refine ⟨collectE_of_preCollect hp₁, hg2, ?_, ?_⟩
    · intro j r0 hjr
      have hne : j ≠ i := fun heq => by rw [heq, hg.none_none _ hfresh] at hjr; cases hjr
      exact hgm j r0 (by rw [upd_ne _ _ hne]; exact hjr)
    · intro z ⟨hbz, hdz⟩
      have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
      exact ⟨⟨(hBorn z).mpr hbz, by rw [collectE, live_collect_iff, hLive]; exact hdz⟩,
             by simp [collectE, collectX, realizeImmediateResult, upd_ne _ _ hzx]⟩

  | forwardExisting hlx hly hxne hyne hbx hby hi hauth hin houtSub hnx =>
    rename_i i y body k obs bx by_
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    let σ₁ := realizeImmediateElided σ x k
    let σ₂ := forwardExistingRaw σ x k i obs y body
    have hixne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hi₁ : σ₁.x.ix i = some (.open_ (.held x) obs) := by simp [σ₁, realizeImmediateElided, upd_ne _ _ hixne, hi]
    have hly₁ : Live σ₁.x.ix y := (hLive₁ y).mpr hly
    have hSubLive : ∀ z, Live σ₂.x.ix z → Live σ₁.x.ix z := by
      intro z hr; induction hr with
      | refl => exact .refl root
      | step _ he ih =>
        rcases he with ⟨j, l, o, hj, rfl, rfl⟩
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj; exact hly₁
        · rw [upd_ne _ _ hji] at hj; exact .step ih ⟨j, l, o, hj, rfl, rfl⟩
    have hq_orig : ∀ z qs', σ₂.x.q z = some qs' →
        ∃ qs0, σ₁.x.q z = some qs0 ∧ (qs' = qs0 ∨ (z = y ∧ qs' = qs0 ++ [.msgEv σ₁.x.evN x body])) := by
      intro z qs' hq'; simp only [σ₂, forwardExistingRaw] at hq'
      by_cases hzy : z = y
      · rw [hzy, enqEv_eq] at hq'
        change ((σ₁.x.q y).map (fun qs => qs ++ [.msgEv σ₁.x.evN x body])) = some qs' at hq'
        cases hq0 : σ₁.x.q y with
        | none => simp [hq0] at hq'
        | some qs0 => simp [hq0] at hq'; subst hq'; exact ⟨qs0, by rw [hzy]; exact hq0, Or.inr ⟨hzy, rfl⟩⟩
      · rw [enqEv_ne _ _ hzy] at hq'; exact ⟨qs', hq', Or.inl rfl⟩
    have hp₂ : PreCollectValidE σ₂ := ⟨{
      root_born := hv₁.vx.root_born
      live_born := fun z hz => hv₁.vx.live_born z (hSubLive z hz)
      q_live := fun z hz => by
        have hq0 := (hv₁.vx.q_dom z).mpr (hSubLive z hz)
        simp only [σ₂, forwardExistingRaw]
        by_cases hzy : z = y
        · rw [hzy, enqEv_eq]; simp [hzy ▸ hq0]
        · rw [enqEv_ne _ _ hzy]; exact hq0
      ix_dom := fun j => by
        simp only [σ₂, forwardExistingRaw]
        by_cases hji : j = i
        · rw [hji, upd_eq, ← hv₁.vx.ix_dom i, hi₁]; simp
        · rw [upd_ne _ _ hji]; exact hv₁.vx.ix_dom j
      child_born := fun z hbz hne => by
        rcases hv₁.vx.child_born z hbz hne with ⟨j, rfl, hbo, hj⟩
        refine ⟨j, rfl, hbo, ?_⟩; simp only [σ₂, forwardExistingRaw]
        by_cases hji : j = i
        · rw [hji, upd_eq]; simp
        · rw [upd_ne _ _ hji]; exact hj
      q_nodup := fun z qs' _ hq' => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact hv₁.vx.q_nodup z qs' hq0
        · rw [List.map_append]
          apply nodup_append_singleton_of_not_mem (hv₁.vx.q_nodup z qs0 hq0)
          intro hm; rcases List.mem_map.mp hm with ⟨ev, hev, hevid⟩
          exact Nat.lt_irrefl _ (hv₁.vx.q_evN z qs0 ev σ₁.x.evN hq0 hev hevid)
      q_evN := fun z qs' ev n _ hq' hev hn => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact Nat.lt_succ_of_lt (hv₁.vx.q_evN z qs' ev n hq0 hev hn)
        · rcases List.mem_append.mp hev with h1 | h2
          · exact Nat.lt_succ_of_lt (hv₁.vx.q_evN z qs0 ev n hq0 h1 hn)
          · simp at h2; subst h2; cases hn; exact Nat.lt_succ_self _
      q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n _ _ hq₁ hq₂ he₁ he₂ hn₁ hn₂ => by
        rcases hq_orig x₁ qs₁ hq₁ with ⟨q1, h1, rfl | ⟨hx1, rfl⟩⟩ <;>
        rcases hq_orig x₂ qs₂ hq₂ with ⟨q2, h2, rfl | ⟨hx2, rfl⟩⟩
        · exact hv₁.vx.q_msg_unique x₁ x₂ qs₁ qs₂ e₁ e₂ n h1 h2 he₁ he₂ hn₁ hn₂
        · rcases List.mem_append.mp he₂ with h2a | h2b
          · exact hv₁.vx.q_msg_unique x₁ x₂ qs₁ q2 e₁ e₂ n h1 h2 he₁ h2a hn₁ hn₂
          · simp at h2b; subst h2b; cases hn₂
            exact absurd (hv₁.vx.q_evN x₁ qs₁ e₁ σ₁.x.evN h1 he₁ hn₁) (Nat.lt_irrefl _)
        · rcases List.mem_append.mp he₁ with h1a | h1b
          · exact hv₁.vx.q_msg_unique x₁ x₂ q1 qs₂ e₁ e₂ n h1 h2 h1a he₂ hn₁ hn₂
          · simp at h1b; subst h1b; cases hn₁
            exact absurd (hv₁.vx.q_evN x₂ qs₂ e₂ σ₁.x.evN h2 he₂ hn₂) (Nat.lt_irrefl _)
        · rcases List.mem_append.mp he₁ with h1a | h1b <;> rcases List.mem_append.mp he₂ with h2a | h2b
          · exact hv₁.vx.q_msg_unique x₁ x₂ q1 q2 e₁ e₂ n h1 h2 h1a h2a hn₁ hn₂
          · simp at h2b; subst h2b; cases hn₂
            exact absurd (hv₁.vx.q_evN x₁ q1 e₁ σ₁.x.evN h1 h1a hn₁) (Nat.lt_irrefl _)
          · simp at h1b; subst h1b; cases hn₁
            exact absurd (hv₁.vx.q_evN x₂ q2 e₂ σ₁.x.evN h2 h2a hn₂) (Nat.lt_irrefl _)
          · simp at h1b h2b; subst h1b; subst h2b; exact ⟨hx1.trans hx2.symm, rfl⟩
      queued_to_msg_live := fun j z n o _ hj => by
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
          rcases Option.isSome_iff_exists.mp ((hv₁.vx.q_dom y).mpr hly₁) with ⟨qs0, hq0⟩
          refine ⟨qs0 ++ [.msgEv σ₁.x.evN x body], x, body, ?_, List.mem_append_right _ (List.mem_singleton_self _)⟩
          simp only [σ₂, forwardExistingRaw, enqEv_eq]
          change ((σ₁.x.q y).map (fun qs => qs ++ [.msgEv σ₁.x.evN x body])) = some _
          rw [hq0]; rfl
        · rw [upd_ne _ _ hji] at hj
          rcases hv₁.vx.queued_to_msg j z n o hj with ⟨qs0, s, b, hq0, hm0⟩
          by_cases hzy : z = y
          · subst hzy
            refine ⟨qs0 ++ [.msgEv σ₁.x.evN x body], s, b, ?_, List.mem_append_left _ hm0⟩
            simp only [σ₂, forwardExistingRaw, enqEv_eq]
            change ((σ₁.x.q z).map (fun qs => qs ++ [.msgEv σ₁.x.evN x body])) = some _
            rw [hq0]; rfl
          · exact ⟨qs0, s, b, by simp [σ₂, forwardExistingRaw, enqEv_ne _ _ hzy, hq0], hm0⟩
      queued_inj_live := fun j₁ j₂ z n o1 o2 _ _ hj₁ hj₂ => by
        simp only [σ₂, forwardExistingRaw] at hj₁ hj₂
        by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
        · rw [h1, h2]
        · rw [h1, upd_eq] at hj₁; cases hj₁; rw [upd_ne _ _ h2] at hj₂
          rcases hv₁.vx.queued_to_msg j₂ y σ₁.x.evN o2 hj₂ with ⟨qs0, s, b, hq0, hm0⟩
          exact absurd (hv₁.vx.q_evN y qs0 (.msgEv σ₁.x.evN s b) σ₁.x.evN hq0 hm0 rfl) (Nat.lt_irrefl _)
        · rw [h2, upd_eq] at hj₂; cases hj₂; rw [upd_ne _ _ h1] at hj₁
          rcases hv₁.vx.queued_to_msg j₁ y σ₁.x.evN o1 hj₁ with ⟨qs0, s, b, hq0, hm0⟩
          exact absurd (hv₁.vx.q_evN y qs0 (.msgEv σ₁.x.evN s b) σ₁.x.evN hq0 hm0 rfl) (Nat.lt_irrefl _)
        · rw [upd_ne _ _ h1] at hj₁; rw [upd_ne _ _ h2] at hj₂
          exact hv₁.vx.queued_inj j₁ j₂ z n o1 o2 hj₁ hj₂
      comp_to_pend_live := fun z qs' s j _ hq' hm' => by
        have hm0 : ∃ qs0, σ₁.x.q z = some qs0 ∧ Event.compEv s j ∈ qs0 := by
          rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
          · exact ⟨qs', hq0, hm'⟩
          · rcases List.mem_append.mp hm' with h1 | h2
            · exact ⟨qs0, hq0, h1⟩
            · simp at h2
        rcases hm0 with ⟨qs0, hq0, hcm⟩
        rcases hv₁.vx.comp_to_pend z qs0 s j hq0 hcm with ⟨hzj, r, o, hj⟩
        have hne : j ≠ i := fun heq => by rw [heq, hi₁] at hj; cases hj
        exact ⟨hzj, r, o, by simp [σ₂, forwardExistingRaw, upd_ne _ _ hne, hj]⟩
      pend_to_comp_live := fun j r o _ hj => by
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj
          rcases hv₁.vx.pend_to_comp j r o hj with ⟨qs0, s, hq0, hm0⟩
          by_cases hoy : j.owner = y
          · refine ⟨qs0 ++ [.msgEv σ₁.x.evN x body], s, ?_, List.mem_append_left _ hm0⟩
            simp only [σ₂, forwardExistingRaw, hoy, enqEv_eq]
            change ((σ₁.x.q y).map (fun qs => qs ++ [.msgEv σ₁.x.evN x body])) = some _
            rw [← hoy, hq0]; rfl
          · exact ⟨qs0, s, by simp [σ₂, forwardExistingRaw, enqEv_ne _ _ hoy, hq0], hm0⟩
    }, fun z hz => (hv₁.k_dom z).mpr (hSubLive z hz), fun z b _ hb => hv₁.k_typed z b hb⟩
    have hg₂ : GhostValid σ₂.x (upd g ⟨x, k⟩ (some (.ok, none))) := {
      open_none := fun j l o hj => by
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji]; exact hg₁.open_none i (.held x) obs hi₁
        · rw [upd_ne _ _ hji] at hj; exact hg₁.open_none j l o hj
      pend_eq := fun j r o hj => by
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.pend_eq j r o hj
      ready_eq := fun j r hj => by
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.ready_eq j r hj
      fin_some := fun j hj => by
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.fin_some j hj
      none_none := fun j hj => by
        simp only [σ₂, forwardExistingRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.none_none j hj
    }
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₁ j r0 hjr), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    exact ⟨⟨by simp [SigmaX.Born, collectE, collectX, forwardExistingRaw, realizeImmediateElided, upd_ne _ _ hzx]; exact hbz,
            fun h => hdz ((hLive₁ z).mp (hSubLive z ((live_collect_iff σ₂.x z).mp h)))⟩,
           by simp [collectE, collectX, forwardExistingRaw, realizeImmediateElided, upd_ne _ _ hzx]⟩

  | forwardFresh hlx hxne hbx hi hauth htyped hin houtSub hnx hfreshY =>
    rename_i i bChild body k obs bx
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    let j : IxId := ⟨x, k⟩
    let y := j.child
    let σ₁ := realizeImmediateElided σ x k
    let σ₂ := forwardFreshRaw σ x k i obs bChild body
    have hij : i ≠ j := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hi₁ : σ₁.x.ix i = some (.open_ (.held x) obs) := by simp only [σ₁, realizeImmediateElided]; rw [upd_ne _ _ hij]; exact hi
    have hfreshY' : σ.x.next y = none := hfreshY
    have hyx : y ≠ x := fun heq => by rw [heq, hnx] at hfreshY'; cases hfreshY'
    have hfreshY₁ : σ₁.x.next y = none := by simp only [σ₁, realizeImmediateElided]; rw [upd_ne _ _ hyx]; exact hfreshY'
    have hSubLive : ∀ z, Live σ₂.x.ix z → Live σ₁.x.ix z ∨ z = y := by
      intro z hr; induction hr with
      | refl => exact Or.inl (.refl root)
      | step _ he ih =>
        rcases he with ⟨m, l, o, hm, rfl, rfl⟩
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi, upd_eq] at hm; cases hm; exact Or.inr rfl
        · rw [upd_ne _ _ hmi] at hm
          rcases ih with hlo | hyeq
          · exact Or.inl (.step hlo ⟨m, l, o, hm, rfl, rfl⟩)
          · have hbo : σ₁.x.Born m.owner := hv₁.vx.live_born m.owner (hv₁.vx.open_live m l o hm).1
            rw [hyeq] at hbo; simp [SigmaX.Born, hfreshY₁] at hbo
    have hBorn : ∀ z, σ₂.x.Born z ↔ σ₁.x.Born z ∨ z = y := by
      intro z; simp only [SigmaX.Born, σ₂, forwardFreshRaw]
      by_cases hzy : z = y
      · rw [hzy, upd_eq]; simp
      · change (upd σ₁.x.next y (some 0) z).isSome = true ↔ (σ₁.x.next z).isSome = true ∨ z = y
        rw [upd_ne _ _ hzy]; simp [hzy]
    have hp₂ : PreCollectValidE σ₂ := ⟨{
      root_born := (hBorn root).mpr (Or.inl hv₁.vx.root_born)
      live_born := fun z hz => by
        rcases hSubLive z hz with h1 | rfl
        · exact (hBorn z).mpr (Or.inl (hv₁.vx.live_born z h1))
        · exact (hBorn y).mpr (Or.inr rfl)
      q_live := fun z hz => by
        simp only [σ₂, forwardFreshRaw]
        by_cases hzy : z = y
        · rw [hzy, upd_eq]; simp
        · rw [upd_ne _ _ hzy]
          rcases hSubLive z hz with h1 | h2
          · exact (hv₁.vx.q_dom z).mpr h1
          · exact absurd h2 hzy
      ix_dom := fun m => by
        simp only [σ₂, forwardFreshRaw]
        by_cases hmi : m = i
        · have hoy : i.owner ≠ y := fun heq => by
            have hb : σ₁.x.Born i.owner := hv₁.vx.live_born i.owner (hv₁.vx.open_live i (.held x) obs hi₁).1
            rw [heq] at hb; simp [SigmaX.Born, hfreshY₁] at hb
          rw [hmi, upd_eq, upd_ne _ _ hoy, ← hv₁.vx.ix_dom i, hi₁]; simp
        · rw [upd_ne _ _ hmi, hv₁.vx.ix_dom m]
          by_cases hoy : m.owner = y
          · rw [hoy, upd_eq, hfreshY₁]; simp
          · rw [upd_ne _ _ hoy]
      child_born := fun z hbz hne => by
        rcases (hBorn z).mp hbz with h1 | rfl
        · rcases hv₁.vx.child_born z h1 hne with ⟨m, rfl, hbo, hm⟩
          refine ⟨m, rfl, (hBorn _).mpr (Or.inl hbo), ?_⟩
          simp only [σ₂, forwardFreshRaw]
          by_cases hmi : m = i
          · rw [hmi, upd_eq]; simp
          · rw [upd_ne _ _ hmi]; exact hm
        · refine ⟨j, rfl, (hBorn x).mpr (Or.inl (by simp [SigmaX.Born, σ₁, realizeImmediateElided, upd])), ?_⟩
          simp only [σ₂, forwardFreshRaw]; rw [upd_ne _ _ hij.symm]; simp [realizeImmediateElided, upd, j]
      q_nodup := fun z qs' _ hq' => by
        simp only [σ₂, forwardFreshRaw] at hq'
        by_cases hzy : z = y
        · rw [hzy, upd_eq] at hq'; cases hq'; simp
        · rw [upd_ne _ _ hzy] at hq'; exact hv₁.vx.q_nodup z qs' hq'
      q_evN := fun z qs' ev n _ hq' hev hn => by
        simp only [σ₂, forwardFreshRaw] at hq'
        by_cases hzy : z = y
        · rw [hzy, upd_eq] at hq'; cases hq'; simp at hev; subst hev; cases hn; exact Nat.lt_succ_self _
        · rw [upd_ne _ _ hzy] at hq'; exact Nat.lt_succ_of_lt (hv₁.vx.q_evN z qs' ev n hq' hev hn)
      q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n _ _ hq₁ hq₂ he₁ he₂ hn₁ hn₂ => by
        simp only [σ₂, forwardFreshRaw] at hq₁ hq₂
        by_cases h1 : x₁ = y <;> by_cases h2 : x₂ = y
        · rw [h1, upd_eq] at hq₁; rw [h2, upd_eq] at hq₂; cases hq₁; cases hq₂
          simp at he₁ he₂; subst he₁; subst he₂; exact ⟨h1.trans h2.symm, rfl⟩
        · rw [h1, upd_eq] at hq₁; cases hq₁; simp at he₁; subst he₁; cases hn₁
          rw [upd_ne _ _ h2] at hq₂
          exact absurd (hv₁.vx.q_evN x₂ qs₂ e₂ σ₁.x.evN hq₂ he₂ hn₂) (Nat.lt_irrefl _)
        · rw [h2, upd_eq] at hq₂; cases hq₂; simp at he₂; subst he₂; cases hn₂
          rw [upd_ne _ _ h1] at hq₁
          exact absurd (hv₁.vx.q_evN x₁ qs₁ e₁ σ₁.x.evN hq₁ he₁ hn₁) (Nat.lt_irrefl _)
        · rw [upd_ne _ _ h1] at hq₁; rw [upd_ne _ _ h2] at hq₂
          exact hv₁.vx.q_msg_unique x₁ x₂ qs₁ qs₂ e₁ e₂ n hq₁ hq₂ he₁ he₂ hn₁ hn₂
      queued_to_msg_live := fun m z n o _ hm => by
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi, upd_eq] at hm; cases hm
          refine ⟨[.msgEv σ₁.x.evN x body], x, body, ?_, List.mem_singleton_self _⟩
          change upd σ₁.x.q y (some [.msgEv σ₁.x.evN x body]) y = some [.msgEv σ₁.x.evN x body]
          exact upd_eq _ _ _
        · rw [upd_ne _ _ hmi] at hm
          have hzy : z ≠ y := fun heq => by
            have hb : σ₁.x.Born z := hv₁.vx.live_born z (hv₁.vx.open_live m (.queued z n) o hm).2
            rw [heq] at hb; simp [SigmaX.Born, hfreshY₁] at hb
          rcases hv₁.vx.queued_to_msg m z n o hm with ⟨qs0, s, b, hq0, hm0⟩
          exact ⟨qs0, s, b, by simp only [σ₂, forwardFreshRaw]; rw [upd_ne _ _ hzy]; exact hq0, hm0⟩
      queued_inj_live := fun j₁ j₂ z n o1 o2 _ _ hj₁ hj₂ => by
        simp only [σ₂, forwardFreshRaw] at hj₁ hj₂
        by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
        · rw [h1, h2]
        · rw [h1, upd_eq] at hj₁; cases hj₁; rw [upd_ne _ _ h2] at hj₂
          have hb : σ₁.x.Born y := hv₁.vx.live_born y (hv₁.vx.open_live j₂ (.queued y σ₁.x.evN) o2 hj₂).2
          simp [SigmaX.Born, hfreshY₁] at hb
        · rw [h2, upd_eq] at hj₂; cases hj₂; rw [upd_ne _ _ h1] at hj₁
          have hb : σ₁.x.Born y := hv₁.vx.live_born y (hv₁.vx.open_live j₁ (.queued y σ₁.x.evN) o1 hj₁).2
          simp [SigmaX.Born, hfreshY₁] at hb
        · rw [upd_ne _ _ h1] at hj₁; rw [upd_ne _ _ h2] at hj₂
          exact hv₁.vx.queued_inj j₁ j₂ z n o1 o2 hj₁ hj₂
      comp_to_pend_live := fun z qs' s m _ hq' hm' => by
        simp only [σ₂, forwardFreshRaw] at hq'
        by_cases hzy : z = y
        · rw [hzy, upd_eq] at hq'; cases hq'; simp at hm'
        · rw [upd_ne _ _ hzy] at hq'
          rcases hv₁.vx.comp_to_pend z qs' s m hq' hm' with ⟨hzm, r, o, hm⟩
          have hne : m ≠ i := fun heq => by rw [heq, hi₁] at hm; cases hm
          exact ⟨hzm, r, o, by simp only [σ₂, forwardFreshRaw]; rw [upd_ne _ _ hne]; exact hm⟩
      pend_to_comp_live := fun m r o _ hm => by
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi, upd_eq] at hm; cases hm
        · rw [upd_ne _ _ hmi] at hm
          have hoy : m.owner ≠ y := fun heq => by
            have hb : σ₁.x.Born m.owner := hv₁.vx.live_born m.owner (hv₁.vx.pend_ready_live m (Or.inl ⟨r, o, hm⟩))
            rw [heq] at hb; simp [SigmaX.Born, hfreshY₁] at hb
          rcases hv₁.vx.pend_to_comp m r o hm with ⟨qs0, s, hq0, hm0⟩
          exact ⟨qs0, s, by simp only [σ₂, forwardFreshRaw]; rw [upd_ne _ _ hoy]; exact hq0, hm0⟩
    }, fun z hz => by
      simp only [σ₂, forwardFreshRaw]
      by_cases hzy : z = y
      · rw [hzy, upd_eq]; simp
      · rw [upd_ne _ _ hzy]
        rcases hSubLive z hz with h1 | h2
        · exact (hv₁.k_dom z).mpr h1
        · exact absurd h2 hzy,
    fun z b _ hb => by
      simp only [σ₂, forwardFreshRaw] at hb
      by_cases hzy : z = y
      · rw [hzy, upd_eq] at hb; cases hb; exact htyped
      · rw [upd_ne _ _ hzy] at hb; exact hv₁.k_typed z b hb⟩
    have hg₂ : GhostValid σ₂.x (upd g j (some (.ok, none))) := {
      open_none := fun m l o hm => by
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi]; exact hg₁.open_none i (.held x) obs hi₁
        · rw [upd_ne _ _ hmi] at hm; exact hg₁.open_none m l o hm
      pend_eq := fun m r o hm => by
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi, upd_eq] at hm; cases hm
        · rw [upd_ne _ _ hmi] at hm; exact hg₁.pend_eq m r o hm
      ready_eq := fun m r hm => by
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi, upd_eq] at hm; cases hm
        · rw [upd_ne _ _ hmi] at hm; exact hg₁.ready_eq m r hm
      fin_some := fun m hm => by
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi, upd_eq] at hm; cases hm
        · rw [upd_ne _ _ hmi] at hm; exact hg₁.fin_some m hm
      none_none := fun m hm => by
        simp only [σ₂, forwardFreshRaw] at hm
        by_cases hmi : m = i
        · rw [hmi, upd_eq] at hm; cases hm
        · rw [upd_ne _ _ hmi] at hm; exact hg₁.none_none m hm
    }
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun m r0 hmr => hgm₃ m r0 (hgm₁ m r0 hmr), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    have hzy : z ≠ y := fun heq => by rw [heq] at hbz; simp [SigmaX.Born, hfreshY'] at hbz
    have hnz : (collectE σ₂).x.next z = σ.x.next z := by
      simp only [collectE, collectX, σ₂, forwardFreshRaw, realizeImmediateElided]
      rw [upd_ne _ _ hzy, upd_ne _ _ hzx]
    refine ⟨⟨?_, fun h => by
              rcases hSubLive z ((live_collect_iff σ₂.x z).mp h) with h1 | h2
              · exact hdz ((hLive₁ z).mp h1)
              · exact hzy h2⟩, hnz⟩
    show ((collectE σ₂).x.next z).isSome = true
    rw [hnz]; exact hbz

  | emit hlx hi hnx =>
    rename_i i v k obs
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    let σ₁ := realizeImmediateElided σ x k
    let σ₂ := emitRaw σ x k i v
    have hixne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hi₁ : σ₁.x.ix i = some (.open_ (.held x) obs) := by simp [σ₁, realizeImmediateElided, upd_ne _ _ hixne, hi]
    have hLive : ∀ z, Live σ₂.x.ix z ↔ Live σ₁.x.ix z := by
      apply live_of_edge_iff
      intro a b; constructor
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · subst hji; rw [upd_eq] at hj; cases hj; exact ⟨j, .held x, obs, hi₁, rfl, rfl⟩
        · rw [upd_ne _ _ hji] at hj; exact ⟨j, l, o, hj, rfl, rfl⟩
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        by_cases hji : j = i
        · subst hji; rw [hi₁] at hj; cases hj
          exact ⟨j, .held x, some v, by simp only [σ₂, emitRaw, upd_eq], rfl, rfl⟩
        · exact ⟨j, l, o, by simp only [σ₂, emitRaw]; rw [upd_ne _ _ hji]; exact hj, rfl, rfl⟩
    have hq_orig : ∀ z qs', σ₂.x.q z = some qs' →
        ∃ qs0, σ₁.x.q z = some qs0 ∧ (qs' = qs0 ∨ (z = i.owner ∧ qs' = qs0 ++ [.obsEv σ₁.x.evN x i (some v)])) := by
      intro z qs' hq'; simp only [σ₂, emitRaw] at hq'
      by_cases hzo : z = i.owner
      · rw [hzo, enqEv_eq] at hq'
        change ((σ₁.x.q i.owner).map (fun qs => qs ++ [.obsEv σ₁.x.evN x i (some v)])) = some qs' at hq'
        cases hq0 : σ₁.x.q i.owner with
        | none => simp [hq0] at hq'
        | some qs0 => simp [hq0] at hq'; subst hq'; exact ⟨qs0, by rw [hzo]; exact hq0, Or.inr ⟨hzo, rfl⟩⟩
      · rw [enqEv_ne _ _ hzo] at hq'; exact ⟨qs', hq', Or.inl rfl⟩
    have hp₂ : PreCollectValidE σ₂ := ⟨{
      root_born := hv₁.vx.root_born
      live_born := fun z hz => hv₁.vx.live_born z ((hLive z).mp hz)
      q_live := fun z hz => by
        have hq0 := (hv₁.vx.q_dom z).mpr ((hLive z).mp hz)
        simp only [σ₂, emitRaw]
        by_cases hzo : z = i.owner
        · rw [hzo, enqEv_eq]; simp [hzo ▸ hq0]
        · rw [enqEv_ne _ _ hzo]; exact hq0
      ix_dom := fun j => by
        simp only [σ₂, emitRaw]
        by_cases hji : j = i
        · rw [hji, upd_eq, ← hv₁.vx.ix_dom i, hi₁]; simp
        · rw [upd_ne _ _ hji]; exact hv₁.vx.ix_dom j
      child_born := fun z hbz hne => by
        rcases hv₁.vx.child_born z hbz hne with ⟨j, rfl, hbo, hj⟩
        refine ⟨j, rfl, hbo, ?_⟩; simp only [σ₂, emitRaw]
        by_cases hji : j = i
        · rw [hji, upd_eq]; simp
        · rw [upd_ne _ _ hji]; exact hj
      q_nodup := fun z qs' _ hq' => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact hv₁.vx.q_nodup z qs' hq0
        · rw [List.map_append]
          apply nodup_append_singleton_of_not_mem (hv₁.vx.q_nodup z qs0 hq0)
          intro hm; rcases List.mem_map.mp hm with ⟨ev, hev, hevid⟩
          exact Nat.lt_irrefl _ (hv₁.vx.q_evN z qs0 ev σ₁.x.evN hq0 hev hevid)
      q_evN := fun z qs' ev n _ hq' hev hn => by
        rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
        · exact Nat.lt_succ_of_lt (hv₁.vx.q_evN z qs' ev n hq0 hev hn)
        · rcases List.mem_append.mp hev with h1 | h2
          · exact Nat.lt_succ_of_lt (hv₁.vx.q_evN z qs0 ev n hq0 h1 hn)
          · simp at h2; subst h2; cases hn; exact Nat.lt_succ_self _
      q_msg_unique := fun x₁ x₂ qs₁ qs₂ e₁ e₂ n _ _ hq₁ hq₂ he₁ he₂ hn₁ hn₂ => by
        rcases hq_orig x₁ qs₁ hq₁ with ⟨q1, h1, rfl | ⟨hx1, rfl⟩⟩ <;>
        rcases hq_orig x₂ qs₂ hq₂ with ⟨q2, h2, rfl | ⟨hx2, rfl⟩⟩
        · exact hv₁.vx.q_msg_unique x₁ x₂ qs₁ qs₂ e₁ e₂ n h1 h2 he₁ he₂ hn₁ hn₂
        · rcases List.mem_append.mp he₂ with h2a | h2b
          · exact hv₁.vx.q_msg_unique x₁ x₂ qs₁ q2 e₁ e₂ n h1 h2 he₁ h2a hn₁ hn₂
          · simp at h2b; subst h2b; cases hn₂
            exact absurd (hv₁.vx.q_evN x₁ qs₁ e₁ σ₁.x.evN h1 he₁ hn₁) (Nat.lt_irrefl _)
        · rcases List.mem_append.mp he₁ with h1a | h1b
          · exact hv₁.vx.q_msg_unique x₁ x₂ q1 qs₂ e₁ e₂ n h1 h2 h1a he₂ hn₁ hn₂
          · simp at h1b; subst h1b; cases hn₁
            exact absurd (hv₁.vx.q_evN x₂ qs₂ e₂ σ₁.x.evN h2 he₂ hn₂) (Nat.lt_irrefl _)
        · rcases List.mem_append.mp he₁ with h1a | h1b <;> rcases List.mem_append.mp he₂ with h2a | h2b
          · exact hv₁.vx.q_msg_unique x₁ x₂ q1 q2 e₁ e₂ n h1 h2 h1a h2a hn₁ hn₂
          · simp at h2b; subst h2b; cases hn₂
            exact absurd (hv₁.vx.q_evN x₁ q1 e₁ σ₁.x.evN h1 h1a hn₁) (Nat.lt_irrefl _)
          · simp at h1b; subst h1b; cases hn₁
            exact absurd (hv₁.vx.q_evN x₂ q2 e₂ σ₁.x.evN h2 h2a hn₂) (Nat.lt_irrefl _)
          · simp at h1b h2b; subst h1b; subst h2b; exact ⟨hx1.trans hx2.symm, rfl⟩
      queued_to_msg_live := fun j z n o _ hj => by
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj
          rcases hv₁.vx.queued_to_msg j z n o hj with ⟨qs0, s, b, hq0, hm0⟩
          by_cases hzo : z = i.owner
          · refine ⟨qs0 ++ [.obsEv σ₁.x.evN x i (some v)], s, b, ?_, List.mem_append_left _ hm0⟩
            simp only [σ₂, emitRaw, hzo, enqEv_eq]
            change ((σ₁.x.q i.owner).map (fun qs => qs ++ [.obsEv σ₁.x.evN x i (some v)])) = some _
            rw [← hzo, hq0]; rfl
          · exact ⟨qs0, s, b, by simp [σ₂, emitRaw, enqEv_ne _ _ hzo, hq0], hm0⟩
      queued_inj_live := fun j₁ j₂ z n o1 o2 _ _ hj₁ hj₂ => by
        simp only [σ₂, emitRaw] at hj₁ hj₂
        by_cases h1 : j₁ = i
        · rw [h1, upd_eq] at hj₁; cases hj₁
        · by_cases h2 : j₂ = i
          · rw [h2, upd_eq] at hj₂; cases hj₂
          · rw [upd_ne _ _ h1] at hj₁; rw [upd_ne _ _ h2] at hj₂
            exact hv₁.vx.queued_inj j₁ j₂ z n o1 o2 hj₁ hj₂
      comp_to_pend_live := fun z qs' s j _ hq' hm' => by
        have hm0 : ∃ qs0, σ₁.x.q z = some qs0 ∧ Event.compEv s j ∈ qs0 := by
          rcases hq_orig z qs' hq' with ⟨qs0, hq0, rfl | ⟨_, rfl⟩⟩
          · exact ⟨qs', hq0, hm'⟩
          · rcases List.mem_append.mp hm' with h1 | h2
            · exact ⟨qs0, hq0, h1⟩
            · simp at h2
        rcases hm0 with ⟨qs0, hq0, hcm⟩
        rcases hv₁.vx.comp_to_pend z qs0 s j hq0 hcm with ⟨hzj, r, o, hj⟩
        have hne : j ≠ i := fun heq => by rw [heq, hi₁] at hj; cases hj
        exact ⟨hzj, r, o, by simp [σ₂, emitRaw, upd_ne _ _ hne, hj]⟩
      pend_to_comp_live := fun j r o _ hj => by
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj
          rcases hv₁.vx.pend_to_comp j r o hj with ⟨qs0, s, hq0, hm0⟩
          by_cases hoo : j.owner = i.owner
          · refine ⟨qs0 ++ [.obsEv σ₁.x.evN x i (some v)], s, ?_, List.mem_append_left _ hm0⟩
            simp only [σ₂, emitRaw, hoo, enqEv_eq]
            change ((σ₁.x.q i.owner).map (fun qs => qs ++ [.obsEv σ₁.x.evN x i (some v)])) = some _
            rw [← hoo, hq0]; rfl
          · exact ⟨qs0, s, by simp [σ₂, emitRaw, enqEv_ne _ _ hoo, hq0], hm0⟩
    }, fun z hz => (hv₁.k_dom z).mpr ((hLive z).mp hz), fun z b _ hb => hv₁.k_typed z b hb⟩
    have hg₂ : GhostValid σ₂.x (upd g ⟨x, k⟩ (some (.ok, none))) := {
      open_none := fun j l o hj => by
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · rw [hji]; exact hg₁.open_none i (.held x) obs hi₁
        · rw [upd_ne _ _ hji] at hj; exact hg₁.open_none j l o hj
      pend_eq := fun j r o hj => by
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.pend_eq j r o hj
      ready_eq := fun j r hj => by
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.ready_eq j r hj
      fin_some := fun j hj => by
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.fin_some j hj
      none_none := fun j hj => by
        simp only [σ₂, emitRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.none_none j hj
    }
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₁ j r0 hjr), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    exact ⟨⟨by simp [SigmaX.Born, collectE, collectX, emitRaw, realizeImmediateElided, upd_ne _ _ hzx]; exact hbz,
            by rw [collectE, live_collect_iff, hLive, hLive₁]; exact hdz⟩,
           by simp [collectE, collectX, emitRaw, realizeImmediateElided, upd_ne _ _ hzx]⟩

  | resolve hlx hi hout hnx =>
    rename_i i r k obs
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    have hixne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hi₁ : (realizeImmediateElided σ x k).x.ix i = some (.open_ (.held x) obs) := by
      simp [realizeImmediateElided, upd_ne _ _ hixne, hi]
    have hnoComp : ∀ qs s, Live (realizeImmediateElided σ x k).x.ix i.owner →
        (realizeImmediateElided σ x k).x.q i.owner = some qs → Event.compEv s i ∉ qs := by
      intro qs s _ hq hm
      rcases hv₁.vx.comp_to_pend i.owner qs s i hq hm with ⟨_, r0, o0, hi'⟩
      rw [hi₁] at hi'; cases hi'
    rcases settleE_preCollect (validE_to_preCollect hv₁) hg₁ hi₁ hnoComp with ⟨hp₂, hg₂, hsub₂, hgm₂⟩
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₂ j r0 (hgm₁ j r0 hjr)), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    exact ⟨⟨by simp [SigmaX.Born, collectE, collectX, resolveRaw, settleE, settleX, realizeImmediateElided, upd_ne _ _ hzx]; exact hbz,
            fun h => hdz ((hLive₁ z).mp (hsub₂ z ((live_collect_iff _ z).mp h)))⟩,
           by simp [collectE, collectX, resolveRaw, settleE, settleX, realizeImmediateElided, upd_ne _ _ hzx]⟩

  | withdrawOpen hlx hown hi hnx =>
    rename_i i l obs k
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    have hixne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hi₁ : (realizeImmediateElided σ x k).x.ix i = some (.open_ l obs) := by
      simp [realizeImmediateElided, upd_ne _ _ hixne, hi]
    have hnoComp : ∀ qs s, Live (realizeImmediateElided σ x k).x.ix i.owner →
        (realizeImmediateElided σ x k).x.q i.owner = some qs → Event.compEv s i ∉ qs := by
      intro qs s _ hq hm
      rcases hv₁.vx.comp_to_pend i.owner qs s i hq hm with ⟨_, r0, o0, hi'⟩
      rw [hi₁] at hi'; cases hi'
    rcases settleE_preCollect (validE_to_preCollect hv₁) hg₁ hi₁ hnoComp with ⟨hp₂, hg₂, hsub₂, hgm₂⟩
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₂ j r0 (hgm₁ j r0 hjr)), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    exact ⟨⟨by simp [SigmaX.Born, collectE, collectX, withdrawOpenRaw, settleE, settleX, realizeImmediateElided, upd_ne _ _ hzx]; exact hbz,
            fun h => hdz ((hLive₁ z).mp (hsub₂ z ((live_collect_iff _ z).mp h)))⟩,
           by simp [collectE, collectX, withdrawOpenRaw, settleE, settleX, realizeImmediateElided, upd_ne _ _ hzx]⟩

  | withdrawPending hlx hown hi hnx =>
    rename_i i r obs k
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    rcases collectGhost_preserves hg₁ with ⟨hg₂, hgm₂⟩
    refine ⟨collectE_of_preCollect (validE_to_preCollect hv₁), hg₂, fun j r0 hjr => hgm₂ j r0 (hgm₁ j r0 hjr), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    exact ⟨⟨by simp [SigmaX.Born, collectE, collectX, realizeImmediateElided, upd_ne _ _ hzx]; exact hbz,
            by rw [collectE, live_collect_iff, hLive₁]; exact hdz⟩,
           by simp [collectE, collectX, realizeImmediateElided, upd_ne _ _ hzx]⟩

  | consume hlx hown hi hnx =>
    rename_i i r k
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    let σ₁ := realizeImmediateElided σ x k
    let σ₂ := consumeRaw σ x k i
    have hixne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hi₁ : σ₁.x.ix i = some (.ready r) := by simp [σ₁, realizeImmediateElided, upd_ne _ _ hixne, hi]
    have hLive : ∀ z, Live σ₂.x.ix z ↔ Live σ₁.x.ix z := by
      apply live_of_edge_iff
      intro a b; constructor
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact ⟨j, l, o, hj, rfl, rfl⟩
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        have hji : j ≠ i := fun heq => by rw [heq, hi₁] at hj; cases hj
        exact ⟨j, l, o, by simp only [σ₂, consumeRaw]; rw [upd_ne _ _ hji]; exact hj, rfl, rfl⟩
    have hp₂ : PreCollectValidE σ₂ := ⟨{
      root_born := hv₁.vx.root_born
      live_born := fun z hz => hv₁.vx.live_born z ((hLive z).mp hz)
      q_live := fun z hz => (hv₁.vx.q_dom z).mpr ((hLive z).mp hz)
      ix_dom := fun j => by
        simp only [σ₂, consumeRaw]
        by_cases hji : j = i
        · rw [hji, upd_eq, ← hv₁.vx.ix_dom i, hi₁]; simp
        · rw [upd_ne _ _ hji]; exact hv₁.vx.ix_dom j
      child_born := fun z hbz hne => by
        rcases hv₁.vx.child_born z hbz hne with ⟨j, rfl, hbo, hj⟩
        refine ⟨j, rfl, hbo, ?_⟩; simp only [σ₂, consumeRaw]
        by_cases hji : j = i
        · rw [hji, upd_eq]; simp
        · rw [upd_ne _ _ hji]; exact hj
      q_nodup := fun z qs _ hq => hv₁.vx.q_nodup z qs hq
      q_evN := fun z qs e n _ hq he hn => hv₁.vx.q_evN z qs e n hq he hn
      q_msg_unique := fun x₁ x₂ q1 q2 e1 e2 n _ _ => hv₁.vx.q_msg_unique x₁ x₂ q1 q2 e1 e2 n
      queued_to_msg_live := fun j z n o _ hj => by
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hv₁.vx.queued_to_msg j z n o hj
      queued_inj_live := fun j1 j2 z n o1 o2 _ _ h1 h2 => by
        simp only [σ₂, consumeRaw] at h1 h2
        by_cases hj1 : j1 = i
        · rw [hj1, upd_eq] at h1; cases h1
        · by_cases hj2 : j2 = i
          · rw [hj2, upd_eq] at h2; cases h2
          · rw [upd_ne _ _ hj1] at h1; rw [upd_ne _ _ hj2] at h2
            exact hv₁.vx.queued_inj j1 j2 z n o1 o2 h1 h2
      comp_to_pend_live := fun z qs s j _ hq hm => by
        rcases hv₁.vx.comp_to_pend z qs s j hq hm with ⟨hzj, r0, o0, hj⟩
        have hji : j ≠ i := fun heq => by rw [heq, hi₁] at hj; cases hj
        exact ⟨hzj, r0, o0, by simp [σ₂, consumeRaw, upd_ne _ _ hji, hj]⟩
      pend_to_comp_live := fun j r0 o0 _ hj => by
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hv₁.vx.pend_to_comp j r0 o0 hj
    }, fun z hz => (hv₁.k_dom z).mpr ((hLive z).mp hz), fun z b _ hb => hv₁.k_typed z b hb⟩
    have hg₂ : GhostValid σ₂.x (upd g ⟨x, k⟩ (some (.ok, none))) := {
      open_none := fun j l o hj => by
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.open_none j l o hj
      pend_eq := fun j r0 o hj => by
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.pend_eq j r0 o hj
      ready_eq := fun j r0 hj => by
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.ready_eq j r0 hj
      fin_some := fun j hj => by
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji]; simp [hg₁.ready_eq i r hi₁]
        · rw [upd_ne _ _ hji] at hj; exact hg₁.fin_some j hj
      none_none := fun j hj => by
        simp only [σ₂, consumeRaw] at hj
        by_cases hji : j = i
        · rw [hji, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hji] at hj; exact hg₁.none_none j hj
    }
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₁ j r0 hjr), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    exact ⟨⟨by simp [SigmaX.Born, collectE, collectX, consumeRaw, realizeImmediateElided, upd_ne _ _ hzx]; exact hbz,
            by rw [collectE, live_collect_iff, hLive, hLive₁]; exact hdz⟩,
           by simp [collectE, collectX, consumeRaw, realizeImmediateElided, upd_ne _ _ hzx]⟩

  | kill hlx hly hyne hauth his hnx =>
    rename_i y is k
    rcases realizeImmediateElided_preserves hv hg hnx with ⟨hv₁, hg₁, hLive₁, hgm₁⟩
    rcases cancelListE_preCollect is (validE_to_preCollect hv₁) hg₁ with ⟨hp₂, hg₂, hsub₂, hgm₂, hnext₂⟩
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₂ j r0 (hgm₁ j r0 hjr)), ?_⟩
    intro z ⟨hbz, hdz⟩
    have hzx : z ≠ x := fun heq => by subst heq; exact hdz hlx
    have hnz : (killRaw σ x k is).x.next z = σ.x.next z := by
      change (cancelListE (realizeImmediateElided σ x k) is).x.next z = σ.x.next z
      rw [hnext₂]; simp [realizeImmediateElided, upd_ne _ _ hzx]
    exact ⟨⟨by simp only [SigmaX.Born, collectE, collectX, hnz]; exact hbz,
            fun h => hdz ((hLive₁ z).mp (hsub₂ z ((live_collect_iff _ z).mp h)))⟩,
           by simp only [collectE, collectX, hnz]⟩

/-! ### 6. Preservation Across `BatchStep`, `StepE`, and `ReachE` -/

theorem batchStep_preserves {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x : ExecId} {es : List (Effect V PM)} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hv : ValidE σ) (hg : GhostValid σ.x g) (hb : BatchStep Auth x es σ g σ' g') :
    ValidE σ' ∧ GhostValid σ'.x g' ∧
    (∀ i r, g i = some r → g' i = some r) ∧
    (∀ z, σ.x.Dead z → σ'.x.Dead z ∧ σ'.x.next z = σ.x.next z) := by
  induction hb with
  | nil => exact ⟨hv, hg, fun _ _ h => h, fun _ h => ⟨h, rfl⟩⟩
  | cons he hes ih =>
    rcases effectStep_preserves hv hg he with ⟨hv1, hg1, hgm1, hdm1⟩
    rcases ih hv1 hg1 with ⟨hv2, hg2, hgm2, hdm2⟩
    exact ⟨hv2, hg2, fun i r h => hgm2 i r (hgm1 i r h),
           fun z hz => ⟨(hdm2 z (hdm1 z hz).1).1, (hdm2 z (hdm1 z hz).1).2.trans (hdm1 z hz).2⟩⟩

theorem updateCtx_preserves {V : Type} {PM : ProviderModel V}
    {σ : SigmaE V PM} {x : ExecId} {b : Binding V PM} {c' : PM.Ctx b.kind}
    (hv : ValidE σ) (hb : σ.k x = some b) (hvalid : PM.CtxValid b.kind b.spec c') :
    ValidE { σ with k := upd σ.k x (some (b.withCtx c')) } := by
  refine ⟨hv.vx, ?_, ?_⟩
  · intro y; dsimp only
    by_cases hyx : y = x
    · rw [hyx, upd_eq, ← hv.k_dom x, hb]; simp
    · simp [upd_ne _ _ hyx, hv.k_dom y]
  · intro y b' hb'; dsimp only at hb'
    by_cases hyx : y = x
    · rw [hyx, upd_eq] at hb'; cases hb'; exact hvalid
    · rw [upd_ne _ _ hyx] at hb'; exact hv.k_typed y b' hb'

/-- Headline Phase E Preservation Theorem (`G-exec-2`). -/
theorem stepE_preserves {V : Type} [DecidableEq V] {PM : ProviderModel V} {Auth : AuthPred V PM}
    {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hv : ValidE σ) (hg : GhostValid σ.x g) (hs : StepE Auth σ g σ' g') :
    ValidE σ' ∧ GhostValid σ'.x g' ∧
    (∀ i r, g i = some r → g' i = some r) ∧
    (∀ z, σ.x.Dead z → σ'.x.Dead z ∧ σ'.x.next z = σ.x.next z) := by
  cases hs with
  | processEv hlx hq hsel =>
    rcases processEventE_preserves hv hg hlx hq hsel with ⟨hv', hg', hLive⟩
    exact ⟨hv', hg', fun _ _ h => h, fun z ⟨hb, hd⟩ => ⟨⟨hb, by rw [hLive]; exact hd⟩, rfl⟩⟩
  | engineDefaultNonRef hlx hb hundecl hq hsel hnoRef =>
    rcases processEventE_preserves hv hg hlx hq hsel with ⟨hv', hg', hLive⟩
    exact ⟨hv', hg', fun _ _ h => h, fun z ⟨hb, hd⟩ => ⟨⟨hb, by rw [hLive]; exact hd⟩, rfl⟩⟩
  | engineDefaultReject hlx hb hundecl hq hsel href =>
    rename_i x qs n s body i obs b
    rcases processEventE_preserves hv hg hlx hq hsel with ⟨hv₁, hg₁, hLive₁⟩
    have hi₁ : (processEventE σ x (.msgEv n s body)).x.ix i = some (.open_ (.held x) obs) := by
      simp [processEventE, href]
    have hnoComp : ∀ qs' s', Live (processEventE σ x (.msgEv n s body)).x.ix i.owner →
        (processEventE σ x (.msgEv n s body)).x.q i.owner = some qs' → Event.compEv s' i ∉ qs' := by
      intro qs' s' _ hq' hm'
      rcases hv₁.vx.comp_to_pend i.owner qs' s' i hq' hm' with ⟨_, r0, o0, hi'⟩
      rw [hi₁] at hi'; cases hi'
    rcases settleE_preCollect (validE_to_preCollect hv₁) hg₁ hi₁ hnoComp with ⟨hp₂, hg₂, hsub₂, hgm₂⟩
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₂ j r0 hjr), ?_⟩
    intro z ⟨hbz, hdz⟩
    exact ⟨⟨hbz, fun h => hdz ((hLive₁ z).mp (hsub₂ z ((live_collect_iff _ z).mp h)))⟩, rfl⟩
  | providerCommitStep hlx hb hvalid hstruct hbatch =>
    have hres := batchStep_preserves (updateCtx_preserves hv hb hvalid) hg hbatch
    exact hres
  | providerCommitEvent hlx hb hdecl hq hsel hvalid hstruct hbatch =>
    rcases processEventE_preserves hv hg hlx hq hsel with ⟨hv₁, hg₁, hLive₁⟩
    rcases batchStep_preserves (updateCtx_preserves hv₁ hb hvalid) hg₁ hbatch with ⟨hv₃, hg₃, hgm, hdm⟩
    exact ⟨hv₃, hg₃, hgm, fun z ⟨hbz, hdz⟩ => hdm z ⟨hbz, by rw [hLive₁]; exact hdz⟩⟩
  | directEffect he =>
    exact effectStep_preserves hv hg he
  | grantAdd hlx hlr hly hauth =>
    rename_i x rec y r
    refine ⟨⟨{ hv.vx with grants_live := ?_ }, hv.k_dom, hv.k_typed⟩, ⟨hg.open_none, hg.pend_eq, hg.ready_eq, hg.fin_some, hg.none_none⟩, fun _ _ h => h, fun z hz => ⟨hz, rfl⟩⟩
    intro a b c hm
    simp only [addGrant, List.mem_cons] at hm
    rcases hm with h | h
    · cases h; exact ⟨hlr, hly⟩
    · exact hv.vx.grants_live a b c h
  | grantRevoke hlx hmem hauth =>
    rename_i x gs
    refine ⟨⟨{ hv.vx with grants_live := ?_ }, hv.k_dom, hv.k_typed⟩, ⟨hg.open_none, hg.pend_eq, hg.ready_eq, hg.fin_some, hg.none_none⟩, fun _ _ h => h, fun z hz => ⟨hz, rfl⟩⟩
    intro a b c hm
    simp only [revokeGrants, List.mem_filter] at hm
    exact hv.vx.grants_live a b c hm.1
  | cancelAll hlx hnd hsort hauth =>
    rename_i x is
    rcases cancelListE_preCollect is (validE_to_preCollect hv) hg with ⟨hp₂, hg₂, hsub₂, hgm₂, hnext₂⟩
    rcases collectGhost_preserves hg₂ with ⟨hg₃, hgm₃⟩
    refine ⟨collectE_of_preCollect hp₂, hg₃, fun j r0 hjr => hgm₃ j r0 (hgm₂ j r0 hjr), ?_⟩
    intro z ⟨hbz, hdz⟩
    exact ⟨⟨by simp only [SigmaX.Born, collectE, collectX, hnext₂]; exact hbz,
            fun h => hdz (hsub₂ z ((live_collect_iff _ z).mp h))⟩,
           by simp only [collectE, collectX, hnext₂]⟩

/-- Multi-step Reachability Preservation (`G-exec-2`, `G-exec-3`, `G-exec-10`). -/
theorem reachE_preserves {V : Type} [DecidableEq V] {PM : ProviderModel V} {Auth : AuthPred V PM}
    {σ₀ σ : SigmaE V PM} {g₀ g : GhostRes V}
    (hv₀ : ValidE σ₀) (hg₀ : GhostValid σ₀.x g₀) (hr : ReachE Auth σ₀ g₀ σ g) :
    ValidE σ ∧ GhostValid σ.x g ∧
    (∀ i r, g₀ i = some r → g i = some r) ∧
    (∀ z, σ₀.x.Dead z → σ.x.Dead z ∧ σ.x.next z = σ₀.x.next z) := by
  induction hr with
  | refl => exact ⟨hv₀, hg₀, fun _ _ h => h, fun _ h => ⟨h, rfl⟩⟩
  | step _ hs ih =>
    rcases ih with ⟨hv1, hg1, hgm1, hdm1⟩
    rcases stepE_preserves hv1 hg1 hs with ⟨hv2, hg2, hgm2, hdm2⟩
    exact ⟨hv2, hg2, fun i r h => hgm2 i r (hgm1 i r h),
           fun z hz => ⟨(hdm2 z (hdm1 z hz).1).1, (hdm2 z (hdm1 z hz).1).2.trans (hdm1 z hz).2⟩⟩

/-! ### 7. Substantive Conservation, Finality, Dead-Target & `S13` Corollaries -/

/-- Substantive Resource Conservation (`G-exec-3`). -/
theorem substantive_conservation {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {kBoot : Binding V PM} {σ : SigmaE V PM} {g : GhostRes V}
    (hboot : PM.CtxValid kBoot.kind kBoot.spec kBoot.ctx)
    (hr : ReachE Auth (SigmaE.init kBoot) (GhostRes.init V) σ g) :
    (∀ i, (σ.x.ix i).isSome ↔ ∃ k, σ.x.next i.owner = some k ∧ i.n < k) ∧
    (∀ i x₁ x₂, HoldsOpen σ.x x₁ i → HoldsOpen σ.x x₂ i → x₁ = x₂) ∧
    (∀ i r obs, σ.x.ix i = some (.pending r obs) → ∃ qs s, σ.x.q i.owner = some qs ∧ .compEv s i ∈ qs) := by
  have hv := (reachE_preserves (validE_init kBoot hboot) (ghostValid_init V) hr).1
  refine ⟨hv.vx.ix_dom, ?_, hv.vx.pend_to_comp⟩
  rintro i x₁ x₂ ⟨l₁, o₁, h₁, hx₁⟩ ⟨l₂, o₂, h₂, hx₂⟩
  rw [h₁] at h₂; cases h₂; rw [← hx₁, ← hx₂]

/-- Settlement Finality (`G-exec-3`, `TF-16`). -/
theorem ghost_settlement_final {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {σ₀ σ : SigmaE V PM} {g₀ g : GhostRes V}
    (hv₀ : ValidE σ₀) (hg₀ : GhostValid σ₀.x g₀) (hr : ReachE Auth σ₀ g₀ σ g)
    {i : IxId} {r : Result V} (hs : g₀ i = some r) : g i = some r :=
  (reachE_preserves hv₀ hg₀ hr).2.2.1 i r hs

/-- Permanent `Dead` Inactivity (`G-exec-10`, `TF-9`). -/
theorem dead_permanent_and_inactive {V : Type} [DecidableEq V] {PM : ProviderModel V}
    {Auth : AuthPred V PM} {σ₀ σ : SigmaE V PM} {g₀ g : GhostRes V}
    (hv₀ : ValidE σ₀) (hg₀ : GhostValid σ₀.x g₀) (hr : ReachE Auth σ₀ g₀ σ g)
    {z : ExecId} (hd : σ₀.x.Dead z) : σ.x.Dead z ∧ σ.x.next z = σ₀.x.next z :=
  (reachE_preserves hv₀ hg₀ hr).2.2.2 z hd

/-- `S12` / `AF1` (`G-exec-20`, `TF-9`): `Kill` can NEVER accept a `Dead` target! -/
theorem kill_dead_impossible {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x y : ExecId} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hd : σ.x.Dead y) : ¬ EffectStep Auth x (.kill y) σ g σ' g' := by
  intro hs; cases hs with | kill _ hly => exact hd.2 hly

/-- `S13` / `AF2` (`G-conc-2`, `TR-6`, `TF-16`): `Withdraw` on `Pending(r, obs)` preserves `Pending(r, obs)`! -/
theorem withdraw_pending_preserves_settled {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x : ExecId} {i : IxId} {r : Result V} {obs : Option V} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    (hv : ValidE σ) (hi : σ.x.ix i = some (.pending r obs))
    (hs : EffectStep Auth x (.withdraw i) σ g σ' g') :
    σ'.x.ix i = some (.pending r obs) := by
  cases hs with
  | withdrawOpen _ _ hi' => rw [hi] at hi'; cases hi'
  | withdrawPending hlx hown hi' hnx =>
    rename_i r' obs' k
    rw [hi] at hi'; cases hi'
    have hixne : i ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hi; cases hi
    have hLive : ∀ y, Live (realizeImmediateElided σ x k).x.ix y ↔ Live σ.x.ix y := by
      apply live_of_edge_iff
      intro a b; constructor
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        simp only [realizeImmediateElided] at hj
        by_cases hjk : j = ⟨x, k⟩
        · rw [hjk, upd_eq] at hj; cases hj
        · rw [upd_ne _ _ hjk] at hj; exact ⟨j, l, o, hj, rfl, rfl⟩
      · rintro ⟨j, l, o, hj, rfl, rfl⟩
        have hjk : j ≠ ⟨x, k⟩ := fun heq => by rw [heq, fresh_ix_none hv.vx hnx] at hj; cases hj
        exact ⟨j, l, o, by simp [realizeImmediateElided, upd_ne _ _ hjk, hj], rfl, rfl⟩
    have hlive_o : Live (realizeImmediateElided σ x k).x.ix i.owner := (hLive _).mpr (hown ▸ hlx)
    have hix_elid : (realizeImmediateElided σ x k).x.ix i = some (.pending r obs) := by
      simp [realizeImmediateElided, upd_ne _ _ hixne, hi]
    dsimp only [collectE, collectX]
    rw [hix_elid]; dsimp only
    split
    · rfl
    · exact absurd hlive_o ‹_›

theorem collectE_k_some {V : Type} {PM : ProviderModel V} {σ : SigmaE V PM} {z : ExecId} {b : Binding V PM}
    (h : (collectE σ).k z = some b) : σ.k z = some b := by
  dsimp only [collectE] at h
  split at h
  · exact h
  · cases h

/-- Provider binding immutability (`G-prog-1`): `(p_x, s_x)` never changes while `x` stays live! -/
theorem provider_spec_immutable_effect {V : Type} {PM : ProviderModel V} {Auth : AuthPred V PM}
    {x z : ExecId} {eff : Effect V PM} {σ σ' : SigmaE V PM} {g g' : GhostRes V}
    {b b' : Binding V PM} (hv : ValidE σ)
    (hb : σ.k z = some b) (hb' : σ'.k z = some b') (hs : EffectStep Auth x eff σ g σ' g') :
    b'.kind = b.kind ∧ HEq b'.spec b.spec := by
  have hborn : σ.x.Born z := hv.vx.live_born z ((hv.k_dom z).mp (by simp [hb]))
  match hs with
  | .callExisting .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [realizeOpenExisting] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .spawnFresh (k := k) (hfresh := hfresh) .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [realizeOpenFresh] at hb1
    have hne : z ≠ IxId.child ⟨x, k⟩ := fun heq => by rw [heq] at hborn; simp [SigmaX.Born, hfresh] at hborn
    rw [upd_ne _ _ hne, hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .invokeFailImm .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [realizeImmediateResult] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .forwardExisting .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [forwardExistingRaw, realizeImmediateElided] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .forwardFresh (k := k) (hfresh := hfresh) .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [forwardFreshRaw, realizeImmediateElided] at hb1
    have hne : z ≠ IxId.child ⟨x, k⟩ := fun heq => by rw [heq] at hborn; simp [SigmaX.Born, hfresh] at hborn
    rw [upd_ne _ _ hne, hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .emit .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [emitRaw, realizeImmediateElided] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .resolve .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [resolveRaw, settleE, realizeImmediateElided] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .withdrawOpen .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [withdrawOpenRaw, settleE, realizeImmediateElided] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .withdrawPending .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [realizeImmediateElided] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .consume .. =>
    have hb1 := collectE_k_some hb'
    dsimp only [consumeRaw, realizeImmediateElided] at hb1; rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩
  | .kill (is := is) (k := k) .. =>
    have hk_cancel : ∀ (τ : SigmaE V PM) (l : List IxId), (cancelListE τ l).k = τ.k := by
      intro τ l; induction l generalizing τ with
      | nil => rfl
      | cons m ms ih =>
        simp only [cancelListE]
        cases τ.x.ix m with
        | none => exact ih τ
        | some p => cases p with
          | open_ _ _ => exact ih _
          | _ => exact ih τ
    have hb1 := collectE_k_some hb'
    change (cancelListE (realizeImmediateElided σ x k) is).k z = some b' at hb1
    rw [hk_cancel] at hb1; dsimp only [realizeImmediateElided] at hb1
    rw [hb] at hb1; cases hb1; exact ⟨rfl, HEq.rfl⟩

end Entelia.Kernel
