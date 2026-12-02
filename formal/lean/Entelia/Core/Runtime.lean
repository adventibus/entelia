module

public import Entelia.Core.Objects

/-!
  Entelia 0.0.2 — Phase C Group 4: Complete Unified State `Σ_full = Σ_dom × Σ_proto`
  (13 domain + 7 protocol components), Exact Projection `π_E : Σ_full → Σ_E`,
  `ValidFull`, `collectFull` (reusing `Entelia.Kernel.collectE`), `bumpRev`,
  and D1.2/D1.5 `CoreAuth` (`Entelia.Core.Runtime`, `D1.6`, `D2` §1.3–§1.5).
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Kernel

attribute [local instance] Classical.propDecidable

/-! ### 1. Runtime Protocol Structures (`D1.6` Parts II–III) -/

/-- Worker declared capabilities (`Offers` = exact `ImplId`s, `Provides` = `CapId`s, `G-disp-3`, `G-sec-10`). -/
structure WorkerCap where
  offers   : ImplId → Prop
  provides : CapId → Prop

abbrev Workers := WorkerId → Option WorkerCap

/-- Active execution assignment `(w, ep)` (`G-conc-5`, `G-disp-1`). -/
structure AssignEntry where
  worker : WorkerId
  epoch  : Nat
  deriving DecidableEq, Repr

abbrev Assign := ExecId → Option AssignEntry

/-- Exact 2-state external dispatch tracking `Delivery` (`D1.6` §2, `G-disp-15`). -/
inductive DispatchState where
  | dispatched (exec : ExecId) (worker : WorkerId) (epoch : Nat)
  | uncertain
  deriving DecidableEq, Repr

abbrev Delivery := IxId → Option DispatchState

/-- External caller sessions `Sessions ⊆ ActorId × X` (`D1.6` §1, `G-sec-6`). -/
abbrev Sessions := ActorId → ExecId → Prop

/-! ### 2. Complete Unified Engine State `Σ_full = Σ_dom × Σ_proto` (13 + 7 Components) -/

/-- Exact 13 D1.6 domain components:
    `e` embeds `SigmaE Value PM` (6 components: `N, evN, I, Q, G, K`) directly for zero-duplication
    projection `π_E`, plus `reg` (2: `history, status`), `env` (`ℰ`), `scopes` (`Scopes_active`),
    `objs`, `allocO`, `pins` (3). -/
structure SigmaDom (PM : ProviderModel Value) where
  e      : SigmaE Value PM
  reg    : Registry PM
  env    : EnvMap
  scopes : ScopeSet
  objs   : Objects
  allocO : AllocatedO
  pins   : Pins

/-- Exact 7 D1.6 protocol components: `sessions`, `workers`, `assign`, `nextEpoch`, `delivery`, `rev`, `receipts`. -/
structure SigmaProto (C : Type) where
  sessions  : Sessions
  workers   : Workers
  assign    : Assign
  nextEpoch : ExecId → Option Nat
  delivery  : Delivery
  rev       : ExecId → Option Nat
  receipts  : Receipts C

/-- Complete 0.0.2 Engine State `Σ_full = Σ_dom × Σ_proto`. -/
structure SigmaFull (PM : ProviderModel Value) (C : Type) where
  dom   : SigmaDom PM
  proto : SigmaProto C

/-- Exact single-model projection `π_E : Σ_full → Σ_E` (`G-exec-1`). -/
def SigmaFull.projE {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) : SigmaE Value PM :=
  σ.dom.e

/-- Helper: `objs` domain projected to `ObjectId → Option Unit` for `BuildEnvRes`. -/
def Objects.domUnit (objs : Objects) : ObjectId → Option Unit :=
  fun o => (objs o).map (fun _ => ())

theorem Objects.domUnit_isSome (objs : Objects) (o : ObjectId) :
    (objs.domUnit o).isSome ↔ (objs o).isSome := by
  cases h : objs o <;> simp [Objects.domUnit, h]

/-! ### 3. Protocol Validity `ValidProto` & Complete `ValidFull` (`D1.6` §2–§4) -/

/-- Structural protocol validity `ValidProto` (`G-disp-1`, `G-disp-4`, `G-disp-15`, `G-sec-6`). -/
structure ValidProto {PM : ProviderModel Value} {C : Type}
    (σ : SigmaFull PM C) : Prop where
  /-- Every active session binds an actor strictly to a live `Auth` User-proxy execution (`D2` §6.1). -/
  sessions_auth  : ∀ a u, σ.proto.sessions a u →
    Live σ.dom.e.x.ix u ∧ ∃ b, σ.dom.e.k u = some b ∧ b.kind = .auth
  /-- `dom(NextEpoch) = L(Σ_X)` (`D1.6` §2). -/
  nextEpoch_dom  : ∀ x, (σ.proto.nextEpoch x).isSome ↔ Live σ.dom.e.x.ix x
  /-- `dom(rev) = L(Σ_X)` (`D1.6` §3). -/
  rev_dom        : ∀ x, (σ.proto.rev x).isSome ↔ Live σ.dom.e.x.ix x
  /-- Every active `Assign(x) = (w, ep)` binds a live `x` to a connected `w` with `ep < NextEpoch(x)`
      and exact matching implementation `impl(x) ∈ Workers(w).Offers` (`G-disp-1`, `G-disp-3`, `G-disp-4`). -/
  assign_valid   : ∀ x ae, σ.proto.assign x = some ae →
    Live σ.dom.e.x.ix x ∧
    (∃ wc, σ.proto.workers ae.worker = some wc ∧
      (∀ e d, σ.dom.env x = some e → σ.dom.reg.history e.frozen.key = some d → wc.offers d.impl.implId)) ∧
    (∃ ne, σ.proto.nextEpoch x = some ne ∧ ae.epoch < ne)
  /-- Every `Delivery(i)` tracks an `Open` interaction; `Dispatched(x, w, ep)` additionally matches
      `Pin(x, i)` and live `Assign(x) = (w, ep)` (`G-disp-15`). -/
  delivery_valid : ∀ i ds, σ.proto.delivery i = some ds →
    (∃ l obs, σ.dom.e.x.ix i = some (.open_ l obs)) ∧
    match ds with
    | .uncertain => True
    | .dispatched x w ep =>
      Pin σ.dom.e.x x i ∧ σ.proto.assign x = some ⟨w, ep⟩

/-- Complete non-circular state validity `ValidFull(Σ_full)` (`D1.2` §9, `D1.4` §4, `D1.5` §5, `D1.6` §1–§4). -/
structure ValidFull {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    (RW : Authority → ExecId → AccessRight → Prop) (σ : SigmaFull PM C) : Prop where
  ve     : ValidE σ.dom.e
  vreg   : ValidRegistry H σ.dom.reg
  /-- Composition validity incl. authority confinement of existing grants under ceiling interpretation `RW`. -/
  vcomp  : ValidComp RW σ.dom.reg σ.dom.e σ.dom.env σ.dom.scopes
  vdata  : ValidData H σ.dom.e σ.dom.env σ.dom.objs σ.dom.allocO σ.dom.pins σ.proto.receipts
  vproto : ValidProto σ

/-! ### 4. Genesis State `SigmaFull.init` & Genesis Validity Theorem -/

/-- Complete genesis state `Σ_{full,0}` (`D1.2` §7, `D1.6` §4):
    only root `ρ` is born & live with bootstrap binding `κ_boot` (holding zero `ObjectId` refs). -/
def SigmaFull.init {PM : ProviderModel Value} (C : Type) (kBoot : Binding Value PM) :
    SigmaFull PM C where
  dom := {
    e      := SigmaE.init kBoot
    reg    := Registry.init PM
    env    := fun _ => none
    scopes := fun _ => False
    objs   := fun _ => none
    allocO := fun _ => False
    pins   := fun _ => False
  }
  proto := {
    sessions  := fun _ _ => False
    workers   := fun _ => none
    assign    := fun _ => none
    nextEpoch := fun x => if x == root then some 0 else none
    delivery  := fun _ => none
    rev       := fun x => if x == root then some 0 else none
    receipts  := fun _ => none
  }

/-- **Full Genesis Validity Theorem**: `ValidFull H RW (SigmaFull.init C kBoot)` holds whenever
    `kBoot` has a valid ref-free bootstrap context (genesis has no grants, so confinement holds for every `RW`). -/
theorem validFull_init {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    (RW : Authority → ExecId → AccessRight → Prop) (kBoot : Binding Value PM)
    (hboot : PM.CtxValid kBoot.kind kBoot.spec kBoot.ctx)
    (hbootRefs : H.ctxRefs kBoot.kind kBoot.ctx = []) :
    ValidFull H RW (SigmaFull.init C kBoot) where
  ve    := validE_init kBoot hboot
  vreg  := validRegistry_init H
  vcomp := {
    env_dom := fun x => by
      simp [SigmaFull.init, SigmaE.init, live_init_iff]
    env_def_match  := fun _ _ h => by cases h
    env_scope_live := fun _ _ h => by cases h
    env_bindings   := fun _ _ _ h => by cases h
    env_cands_live := fun _ _ _ h => by cases h
    env_cfg_valid  := fun _ _ _ h => by cases h
    grants_within  := fun _ _ _ h => by simp [SigmaFull.init, SigmaE.init, SigmaX.init] at h
  }
  vdata := {
    objs_sub_alloc := fun _ h => by simp [SigmaFull.init] at h
    retained_live  := fun o ho => by
      rcases ho with (⟨x, qs, e, hq, he, _⟩ | ⟨i, p, hi, _⟩ | ⟨x, b, hb, hro⟩ | ⟨x, e, he, _⟩) | hp | ⟨k, entry, v, hk, _⟩
      · simp [SigmaFull.init, SigmaE.init, SigmaX.init] at hq
        rcases hq with ⟨_, rfl⟩
        cases he
      · simp [SigmaFull.init, SigmaE.init, SigmaX.init] at hi
      · simp [SigmaFull.init, SigmaE.init] at hb
        rcases hb with ⟨_, rfl⟩
        rw [hbootRefs] at hro
        cases hro
      · simp [SigmaFull.init] at he
      · exact False.elim hp
      · simp [SigmaFull.init] at hk
  }
  vproto := {
    sessions_auth  := fun _ _ h => False.elim h
    nextEpoch_dom  := fun x => by
      simp only [SigmaFull.init, SigmaE.init, live_init_iff]
      by_cases hx : x = root <;> simp [hx]
    rev_dom        := fun x => by
      simp only [SigmaFull.init, SigmaE.init, live_init_iff]
      by_cases hx : x = root <;> simp [hx]
    assign_valid   := fun _ _ h => by cases h
    delivery_valid := fun _ _ h => by cases h
  }

/-! ### 5. `collectFull` (Reusing `Entelia.Kernel.collectE`) & `bumpRev` (`D2` §1.4–§1.5) -/

/-- 1-step idempotent full-state reachability closure `Collect_full` (`D2` §1.5):
    directly reuses `Entelia.Kernel.collectE` on `σ.dom.e`, restricts `env`, `sessions`,
    `assign`, `nextEpoch`, `rev` to `L* = Live σ.dom.e.x.ix`, and prunes `delivery` to open
    interactions (NEVER touching `reg`, `objs`, `allocO`, `pins`, `workers`, or `receipts`!). -/
noncomputable def collectFull {PM : ProviderModel Value} {C : Type}
    (σ : SigmaFull PM C) : SigmaFull PM C :=
  letI := Classical.propDecidable
  let e' := collectE σ.dom.e
  { dom := { σ.dom with
      e   := e'
      env := fun x => if Live σ.dom.e.x.ix x then σ.dom.env x else none }
    proto := { σ.proto with
      sessions  := fun a u => Live σ.dom.e.x.ix u ∧ σ.proto.sessions a u
      assign    := fun x => if Live σ.dom.e.x.ix x then σ.proto.assign x else none
      nextEpoch := fun x => if Live σ.dom.e.x.ix x then σ.proto.nextEpoch x else none
      rev       := fun x => if Live σ.dom.e.x.ix x then σ.proto.rev x else none
      delivery  := fun i =>
        match e'.x.ix i with
        | some (.open_ _ _) => σ.proto.delivery i
        | _ => none } }

/-- Exact Kernel reuse: `(collectFull σ).projE = collectE σ.projE` definitionally! -/
theorem collectFull_projE {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) :
    (collectFull σ).projE = collectE σ.projE := rfl

/-- `collectFull` leaves `reg`, `objs`, `allocO`, `pins`, `workers`, and `receipts` identically unchanged (`G-ret-4`). -/
theorem collectFull_preserves_static_stores {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) :
    (collectFull σ).dom.reg = σ.dom.reg ∧
    (collectFull σ).dom.objs = σ.dom.objs ∧
    (collectFull σ).dom.allocO = σ.dom.allocO ∧
    (collectFull σ).dom.pins = σ.dom.pins ∧
    (collectFull σ).proto.workers = σ.proto.workers ∧
    (collectFull σ).proto.receipts = σ.proto.receipts :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `collectFull` is strictly idempotent (`G-exec-11` full extension). -/
theorem collectFull_idempotent {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) :
    collectFull (collectFull σ) = collectFull σ := by
  have hL : ∀ x, Live (collectE σ.dom.e).x.ix x ↔ Live σ.dom.e.x.ix x :=
    live_collect_iff σ.dom.e.x
  have he : collectE (collectE σ.dom.e) = collectE σ.dom.e := collectE_idempotent σ.dom.e
  cases σ with
  | mk dom proto =>
    dsimp only [collectFull]
    congr 1
    · congr 1
      funext x
      by_cases hl : Live dom.e.x.ix x
      · have hl' : Live (collectE dom.e).x.ix x := (hL x).mpr hl
        simp only [hl, ↓reduceIte]
        split
        · rfl
        · exact absurd hl' ‹_›
      · have hl' : ¬ Live (collectE dom.e).x.ix x := fun h => hl ((hL x).mp h)
        simp only [hl, ↓reduceIte]
        split
        · exact absurd ‹_› hl'
        · rfl
    · congr 1
      · funext a u; apply propext
        simp only [hL u]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩
      · funext x
        by_cases hl : Live dom.e.x.ix x
        · have hl' : Live (collectE dom.e).x.ix x := (hL x).mpr hl
          simp only [hl, ↓reduceIte]
          split
          · rfl
          · exact absurd hl' ‹_›
        · have hl' : ¬ Live (collectE dom.e).x.ix x := fun h => hl ((hL x).mp h)
          simp only [hl, ↓reduceIte]
          split
          · exact absurd ‹_› hl'
          · rfl
      · funext x
        by_cases hl : Live dom.e.x.ix x
        · have hl' : Live (collectE dom.e).x.ix x := (hL x).mpr hl
          simp only [hl, ↓reduceIte]
          split
          · rfl
          · exact absurd hl' ‹_›
        · have hl' : ¬ Live (collectE dom.e).x.ix x := fun h => hl ((hL x).mp h)
          simp only [hl, ↓reduceIte]
          split
          · exact absurd ‹_› hl'
          · rfl
      · funext i
        rw [he]
        cases (collectE dom.e).x.ix i with
        | none => rfl
        | some p => cases p <;> rfl
      · funext x
        by_cases hl : Live dom.e.x.ix x
        · have hl' : Live (collectE dom.e).x.ix x := (hL x).mpr hl
          simp only [hl, ↓reduceIte]
          split
          · rfl
          · exact absurd hl' ‹_›
        · have hl' : ¬ Live (collectE dom.e).x.ix x := fun h => hl ((hL x).mp h)
          simp only [hl, ↓reduceIte]
          split
          · exact absurd ‹_› hl'
          · rfl

/-- `collectFull` only shrinks `RootsLive` (never invents new object references!). -/
theorem rootsLive_collectFull_sub {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    (σ : SigmaFull PM C) {o : ObjectId}
    (h : RootsLive H (collectFull σ).dom.e (collectFull σ).dom.env o) :
    RootsLive H σ.dom.e σ.dom.env o := by
  rcases h with ⟨x, qs, e, hq, hm, ho⟩ | ⟨i, p, hi, ho⟩ | ⟨x, b, hb, ho⟩ | ⟨x, e, he, ho⟩
  · dsimp only [collectFull, collectE, collectX] at hq
    split at hq
    · exact Or.inl ⟨x, qs, e, hq, hm, ho⟩
    · cases hq
  · dsimp only [collectFull, collectE, collectX] at hi
    cases hix : σ.dom.e.x.ix i with
    | none => rw [hix] at hi; cases hi
    | some p0 =>
      rw [hix] at hi; dsimp only at hi
      split at hi
      · cases hi; exact Or.inr (Or.inl ⟨i, p, hix, ho⟩)
      · cases hi; simp [phaseRefs] at ho
  · exact Or.inr (Or.inr (Or.inl ⟨x, b, collectE_k_some hb, ho⟩))
  · dsimp only [collectFull] at he
    split at he
    · exact Or.inr (Or.inr (Or.inr ⟨x, e, he, ho⟩))
    · cases he

/-- Pre-collection full validity: exact minimal premise for `collectFull_of_preCollect` so every
    Class E / Class I / `RevokeScope` operation proves `ValidFull (collectFull σ)` cleanly in one step. -/
structure PreCollectValidFull {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    (RW : Authority → ExecId → AccessRight → Prop) (σ : SigmaFull PM C) : Prop where
  vePre          : PreCollectValidE σ.dom.e
  vreg           : ValidRegistry H σ.dom.reg
  env_dom_live   : ∀ x, Live σ.dom.e.x.ix x → ((σ.dom.env x).isSome ↔ x ≠ root)
  env_def_match  : ∀ x e, Live σ.dom.e.x.ix x → σ.dom.env x = some e →
    ∃ d st b, σ.dom.reg.history e.frozen.key = some d ∧ σ.dom.reg.status e.frozen.key = some st ∧
              st ≠ .retired ∧ σ.dom.e.k x = some b ∧ b.kind = d.impl.kind ∧ HEq b.spec d.impl.spec
  env_scope_live : ∀ x e, Live σ.dom.e.x.ix x → σ.dom.env x = some e → σ.dom.scopes e.frozen.scope
  env_bindings   : ∀ x e d, Live σ.dom.e.x.ix x → σ.dom.env x = some e →
    σ.dom.reg.history e.frozen.key = some d → ValidFrozenBindings σ.dom.reg d e.frozen.bindings
  env_cands_live : ∀ x e k, Live σ.dom.e.x.ix x → σ.dom.env x = some e →
    e.frozen.childCandidates k →
    ∃ d st, σ.dom.reg.history k = some d ∧ σ.dom.reg.status k = some st ∧ st ≠ .retired
  env_cfg_valid  : ∀ x e d, Live σ.dom.e.x.ix x → σ.dom.env x = some e →
    σ.dom.reg.history e.frozen.key = some d →
    ValModels (cfgValue e.frozen.cfg) d.iface.config.schema
  grants_within  : ∀ x y rt, (x, y, rt) ∈ σ.dom.e.x.grants → Live σ.dom.e.x.ix x →
    ∀ e, σ.dom.env x = some e → RW e.ceiling y rt
  vdata          : ValidData H σ.dom.e σ.dom.env σ.dom.objs σ.dom.allocO σ.dom.pins σ.proto.receipts
  sessions_auth  : ∀ a u, Live σ.dom.e.x.ix u → σ.proto.sessions a u →
    ∃ b, σ.dom.e.k u = some b ∧ b.kind = .auth
  nextEpoch_dom  : ∀ x, Live σ.dom.e.x.ix x → (σ.proto.nextEpoch x).isSome
  rev_dom        : ∀ x, Live σ.dom.e.x.ix x → (σ.proto.rev x).isSome
  assign_valid   : ∀ x ae, Live σ.dom.e.x.ix x → σ.proto.assign x = some ae →
    (∃ wc, σ.proto.workers ae.worker = some wc ∧
      (∀ e d, σ.dom.env x = some e → σ.dom.reg.history e.frozen.key = some d → wc.offers d.impl.implId)) ∧
    (∃ ne, σ.proto.nextEpoch x = some ne ∧ ae.epoch < ne)
  delivery_valid : ∀ i ds, Live σ.dom.e.x.ix i.owner → σ.proto.delivery i = some ds →
    (∃ l obs, σ.dom.e.x.ix i = some (.open_ l obs)) ∧
    match ds with
    | .uncertain => True
    | .dispatched x w ep =>
      Pin σ.dom.e.x x i ∧ σ.proto.assign x = some ⟨w, ep⟩

/-- Helper: if `(collectX σ).ix i = some (.open_ l obs)`, then `σ.ix i = some (.open_ l obs)` and `Live σ.ix i.owner`. -/
theorem collectX_ix_open_iff {V : Type} (σ : SigmaX V) (i : IxId) (l : Loc) (obs : Option V) :
    (collectX σ).ix i = some (.open_ l obs) ↔ σ.ix i = some (.open_ l obs) ∧ Live σ.ix i.owner := by
  constructor
  · intro h
    dsimp only [collectX] at h
    cases hi : σ.ix i with
    | none => rw [hi] at h; cases h
    | some p =>
      rw [hi] at h; dsimp only at h
      split at h
      · cases h; exact ⟨rfl, ‹_›⟩
      · cases h
  · rintro ⟨hi, hl⟩
    dsimp only [collectX]
    rw [hi]; dsimp only
    split
    · rfl
    · exact absurd hl ‹_›

/-- `Collect_full` restores `ValidFull` from a raw (pre-collection) state: the Kernel part is supplied directly as
    `ValidE (collectE raw.dom.e)` (e.g. from `Entelia.Kernel.effectStep_preserves`), every other obligation only
    for executions LIVE in the raw state — no full validity of the raw state is assumed. -/
theorem validFull_of_collectFull_ve {PM : ProviderModel Value} {C : Type}
    {H : CoreProviderHooks PM} {RW : Authority → ExecId → AccessRight → Prop} {raw : SigmaFull PM C}
    (hve : ValidE (collectE raw.dom.e))
    (hvreg : ValidRegistry H raw.dom.reg)
    (henv_dom : ∀ x, Live raw.dom.e.x.ix x → ((raw.dom.env x).isSome ↔ x ≠ root))
    (henv_def : ∀ x e, Live raw.dom.e.x.ix x → raw.dom.env x = some e →
      ∃ d st b, raw.dom.reg.history e.frozen.key = some d ∧ raw.dom.reg.status e.frozen.key = some st ∧
                st ≠ .retired ∧ raw.dom.e.k x = some b ∧ b.kind = d.impl.kind ∧ HEq b.spec d.impl.spec)
    (henv_scope : ∀ x e, Live raw.dom.e.x.ix x → raw.dom.env x = some e → raw.dom.scopes e.frozen.scope)
    (henv_bind : ∀ x e d, Live raw.dom.e.x.ix x → raw.dom.env x = some e →
      raw.dom.reg.history e.frozen.key = some d → ValidFrozenBindings raw.dom.reg d e.frozen.bindings)
    (henv_cands : ∀ x e k, Live raw.dom.e.x.ix x → raw.dom.env x = some e →
      e.frozen.childCandidates k →
      ∃ d st, raw.dom.reg.history k = some d ∧ raw.dom.reg.status k = some st ∧ st ≠ .retired)
    (henv_cfg : ∀ x e d, Live raw.dom.e.x.ix x → raw.dom.env x = some e →
      raw.dom.reg.history e.frozen.key = some d → ValModels (cfgValue e.frozen.cfg) d.iface.config.schema)
    (hgrants : ∀ x y rt, (x, y, rt) ∈ raw.dom.e.x.grants → Live raw.dom.e.x.ix x →
      ∀ e, raw.dom.env x = some e → RW e.ceiling y rt)
    (hvdata : ValidData H raw.dom.e raw.dom.env raw.dom.objs raw.dom.allocO raw.dom.pins raw.proto.receipts)
    (hsess : ∀ a u, Live raw.dom.e.x.ix u → raw.proto.sessions a u →
      ∃ b, raw.dom.e.k u = some b ∧ b.kind = .auth)
    (hne : ∀ x, Live raw.dom.e.x.ix x → (raw.proto.nextEpoch x).isSome)
    (hrev : ∀ x, Live raw.dom.e.x.ix x → (raw.proto.rev x).isSome)
    (hass : ∀ x ae, Live raw.dom.e.x.ix x → raw.proto.assign x = some ae →
      (∃ wc, raw.proto.workers ae.worker = some wc ∧
        (∀ e d, raw.dom.env x = some e → raw.dom.reg.history e.frozen.key = some d → wc.offers d.impl.implId)) ∧
      (∃ ne, raw.proto.nextEpoch x = some ne ∧ ae.epoch < ne))
    (hdel : ∀ i l obs ds, raw.dom.e.x.ix i = some (.open_ l obs) → Live raw.dom.e.x.ix i.owner →
      raw.proto.delivery i = some ds →
      match ds with
      | .uncertain => True
      | .dispatched x w ep => Pin raw.dom.e.x x i ∧ raw.proto.assign x = some ⟨w, ep⟩) :
    ValidFull H RW (collectFull raw) := by
  have hL : ∀ x, Live (collectE raw.dom.e).x.ix x ↔ Live raw.dom.e.x.ix x :=
    live_collect_iff raw.dom.e.x
  refine {
    ve   := hve
    vreg := hvreg
    vcomp := {
      env_dom := fun x => by
        dsimp only [collectFull]
        rw [hL x]
        by_cases hl : Live raw.dom.e.x.ix x
        · simp only [hl, ↓reduceIte, true_and]; exact henv_dom x hl
        · simp [hl]
      env_def_match := fun x e he => by
        dsimp only [collectFull] at he
        split at he
        · next hl =>
          rcases henv_def x e hl he with ⟨d, st, b, hd, hst, hne', hk, hkd, hsp⟩
          exact ⟨d, st, b, hd, hst, hne', by dsimp only [collectFull, collectE]; simp [hl, hk], hkd, hsp⟩
        · cases he
      env_scope_live := fun x e he => by
        dsimp only [collectFull] at he
        split at he
        · next hl => exact henv_scope x e hl he
        · cases he
      env_bindings := fun x e d he hd => by
        dsimp only [collectFull] at he
        split at he
        · next hl => exact henv_bind x e d hl he hd
        · cases he
      env_cands_live := fun x e k he hc => by
        dsimp only [collectFull] at he
        split at he
        · next hl => exact henv_cands x e k hl he hc
        · cases he
      env_cfg_valid := fun x e d he hd => by
        dsimp only [collectFull] at he
        split at he
        · next hl => exact henv_cfg x e d hl he hd
        · cases he
      grants_within := fun x y rt hm e he => by
        dsimp only [collectFull, collectE, collectX] at hm he
        rcases List.mem_filter.mp hm with ⟨hm0, hlive⟩
        have hlx : Live raw.dom.e.x.ix x := by
          simp only [decide_eq_true_eq] at hlive; exact hlive.1
        simp only [hlx, ↓reduceIte] at he
        exact hgrants x y rt hm0 hlx e he
    }
    vdata := {
      objs_sub_alloc := hvdata.objs_sub_alloc
      retained_live := fun o ho => by
        rcases ho with hlive | hpin | hrec
        · exact hvdata.retained_live o (Or.inl (rootsLive_collectFull_sub H raw hlive))
        · exact hvdata.retained_live o (Or.inr (Or.inl hpin))
        · exact hvdata.retained_live o (Or.inr (Or.inr hrec))
    }
    vproto := {
      sessions_auth := fun a u ⟨hl, hs⟩ => by
        refine ⟨(hL u).mpr hl, ?_⟩
        rcases hsess a u hl hs with ⟨b, hk, hka⟩
        exact ⟨b, by dsimp only [collectFull, collectE]; simp [hl, hk], hka⟩
      nextEpoch_dom := fun x => by
        dsimp only [collectFull]; rw [hL x]
        by_cases hl : Live raw.dom.e.x.ix x
        · simp only [hl, ↓reduceIte, iff_true]; exact hne x hl
        · simp [hl]
      rev_dom := fun x => by
        dsimp only [collectFull]; rw [hL x]
        by_cases hl : Live raw.dom.e.x.ix x
        · simp only [hl, ↓reduceIte, iff_true]; exact hrev x hl
        · simp [hl]
      assign_valid := fun x ae ha => by
        dsimp only [collectFull] at ha
        split at ha
        · next hl =>
          rcases hass x ae hl ha with ⟨⟨wc, hwc, hoff⟩, ⟨ne, hne', hlt⟩⟩
          refine ⟨(hL x).mpr hl, ⟨wc, hwc, ?_⟩, ⟨ne, ?_, hlt⟩⟩
          · intro e d he hd
            dsimp only [collectFull] at he
            simp only [hl, ↓reduceIte] at he
            exact hoff e d he hd
          · dsimp only [collectFull]; simp [hl, hne']
        · cases ha
      delivery_valid := fun i ds hd => by
        dsimp only [collectFull] at hd
        cases hix : (collectE raw.dom.e).x.ix i with
        | none => rw [hix] at hd; cases hd
        | some p =>
          rw [hix] at hd
          cases p with
          | open_ l obs =>
            dsimp only at hd
            have ⟨hix0, hlOwn⟩ := (collectX_ix_open_iff raw.dom.e.x i l obs).mp hix
            refine ⟨⟨l, obs, hix⟩, ?_⟩
            have hds := hdel i l obs ds hix0 hlOwn hd
            cases ds with
            | uncertain => trivial
            | dispatched x w ep =>
              rcases hds with ⟨⟨obs', hpin⟩, hass'⟩
              have hlx : Live raw.dom.e.x.ix x :=
                Reach.step hlOwn ⟨i, .held x, obs', hpin, rfl, rfl⟩
              exact ⟨⟨obs', (collectX_ix_open_iff raw.dom.e.x i (.held x) obs').mpr ⟨hpin, hlOwn⟩⟩,
                     by dsimp only [collectFull]; simp [hlx, hass']⟩
          | pending _ _ => cases hd
          | ready _ => cases hd
          | finished => cases hd
    }
  }

/-- `collectFull` establishes full `ValidFull` from `PreCollectValidFull` (corollary of
    `validFull_of_collectFull_ve` via the Kernel `collectE_of_preCollect`). -/
theorem collectFull_of_preCollect {PM : ProviderModel Value} {C : Type}
    {H : CoreProviderHooks PM} {RW : Authority → ExecId → AccessRight → Prop} {σ : SigmaFull PM C}
    (hp : PreCollectValidFull H RW σ) :
    ValidFull H RW (collectFull σ) :=
  validFull_of_collectFull_ve (collectE_of_preCollect hp.vePre) hp.vreg hp.env_dom_live hp.env_def_match
    hp.env_scope_live hp.env_bindings hp.env_cands_live hp.env_cfg_valid hp.grants_within hp.vdata
    hp.sessions_auth hp.nextEpoch_dom hp.rev_dom hp.assign_valid
    (fun i _ _ ds _ hlOwn hd => (hp.delivery_valid i ds hlOwn hd).2)

/-- Collection lookup equations (`D2` §1.5): live entries are kept, dead ones are pruned. -/
theorem collectFull_env {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) (x : ExecId) :
    (collectFull σ).dom.env x = if Live σ.dom.e.x.ix x then σ.dom.env x else none := rfl

theorem collectFull_rev {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) (x : ExecId) :
    (collectFull σ).proto.rev x = if Live σ.dom.e.x.ix x then σ.proto.rev x else none := rfl

theorem collectFull_nextEpoch {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) (x : ExecId) :
    (collectFull σ).proto.nextEpoch x = if Live σ.dom.e.x.ix x then σ.proto.nextEpoch x else none := rfl

theorem collectFull_assign {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) (x : ExecId) :
    (collectFull σ).proto.assign x = if Live σ.dom.e.x.ix x then σ.proto.assign x else none := rfl

/-- Collection never changes which executions are live. -/
theorem live_collectFull_iff {PM : ProviderModel Value} {C : Type} (σ : SigmaFull PM C) (x : ExecId) :
    Live (collectFull σ).dom.e.x.ix x ↔ Live σ.dom.e.x.ix x := live_collect_iff σ.dom.e.x x

/-- An environment present after collection was present, unchanged, before (frozen `F_x` is never rewritten). -/
theorem collectFull_env_some {PM : ProviderModel Value} {C : Type} {σ : SigmaFull PM C} {x : ExecId}
    {e : ExecEnv} (h : (collectFull σ).dom.env x = some e) : σ.dom.env x = some e ∧ Live σ.dom.e.x.ix x := by
  rw [collectFull_env] at h
  split at h
  · exact ⟨h, ‹_›⟩
  · cases h

/-- A delivery entry present after collection was present, unchanged, before. -/
theorem collectFull_delivery_some {PM : ProviderModel Value} {C : Type} {σ : SigmaFull PM C} {i : IxId}
    {ds : DispatchState} (h : (collectFull σ).proto.delivery i = some ds) : σ.proto.delivery i = some ds := by
  dsimp only [collectFull] at h
  split at h
  · exact h
  · cases h

/-- Net `rev` change predicate of one committed transaction (`D2` §1.4): (a) `View_eval` changed, (b) an event was
    removed from `Q(x)`, or (c) `refOf(x, n)` changed for a `MsgEv(n, ·, ·)` present in BOTH `Q(x)` and `Q'(x)`
    (a newly enqueued message is not a `RefOf` change). Preserves `S1` & `S13`, fixes `AF3`. -/
def RevChanged {PM : ProviderModel Value} (σ₁ σ₂ : SigmaE Value PM) (x : ExecId) : Prop :=
  σ₁.viewE x ≠ σ₂.viewE x ∨
  (∃ qs₁ qs₂ e, σ₁.x.q x = some qs₁ ∧ σ₂.x.q x = some qs₂ ∧ e ∈ qs₁ ∧ e ∉ qs₂) ∨
  (∃ qs₁ qs₂ n s b i, σ₁.x.q x = some qs₁ ∧ σ₂.x.q x = some qs₂ ∧
    Event.msgEv n s b ∈ qs₁ ∧ Event.msgEv n s b ∈ qs₂ ∧ (RefOf σ₁.x x n i ↔ ¬ RefOf σ₂.x x n i))

/-- The single `D2` §1.4 `rev` update, applied ONCE at the committed-transaction boundary (`σOld` = pre-transaction
    state, `σNew` = final post-transaction state). Internal Effect boundaries never touch `rev` (they only run
    `Collect_full`, `S17d`). A surviving `x ∈ L(Σ) ∩ L(Σ')` gets `rev(x) + [RevChanged]` from its PRE-transaction
    revision; an execution born in the transaction keeps its initial revision from `σNew`; dead ones have none. -/
noncomputable def applyRevUpdate {PM : ProviderModel Value} {C : Type}
    (σOld σNew : SigmaFull PM C) : SigmaFull PM C :=
  letI := Classical.propDecidable
  { σNew with proto := { σNew.proto with
      rev := fun x =>
        match σNew.proto.rev x with
        | none => none
        | some r0 =>
          if Live σOld.dom.e.x.ix x ∧ Live σNew.dom.e.x.ix x then
            match σOld.proto.rev x with
            | some r => if RevChanged σOld.dom.e σNew.dom.e x then some (r + 1) else some r
            | none => some r0
          else some r0 } }

theorem applyRevUpdate_dom_eq {PM : ProviderModel Value} {C : Type} (σOld σNew : SigmaFull PM C) :
    (applyRevUpdate σOld σNew).dom = σNew.dom := rfl

theorem applyRevUpdate_rev_isSome {PM : ProviderModel Value} {C : Type}
    (σOld σNew : SigmaFull PM C) (x : ExecId) :
    ((applyRevUpdate σOld σNew).proto.rev x).isSome ↔ (σNew.proto.rev x).isSome := by
  dsimp only [applyRevUpdate]
  cases σNew.proto.rev x with
  | none => simp
  | some r =>
    dsimp only
    split
    · cases σOld.proto.rev x with
      | none => simp
      | some r' => dsimp only; split <;> simp
    · simp

theorem applyRevUpdate_preserves_validFull {PM : ProviderModel Value} {C : Type}
    {H : CoreProviderHooks PM} {RW : Authority → ExecId → AccessRight → Prop}
    {σOld σNew : SigmaFull PM C} (hv : ValidFull H RW σNew) :
    ValidFull H RW (applyRevUpdate σOld σNew) where
  ve    := hv.ve
  vreg  := hv.vreg
  vcomp := hv.vcomp
  vdata := hv.vdata
  vproto := {
    sessions_auth  := hv.vproto.sessions_auth
    nextEpoch_dom  := hv.vproto.nextEpoch_dom
    rev_dom        := fun x => (applyRevUpdate_rev_isSome σOld σNew x).trans (hv.vproto.rev_dom x)
    assign_valid   := hv.vproto.assign_valid
    delivery_valid := hv.vproto.delivery_valid
  }

/-- `S1`: if nothing in `x`'s evaluation view, queue or queued-message references changed, and `x` kept its
    revision through the transaction, `applyRevUpdate` leaves `rev(x)` UNCHANGED. -/
theorem applyRevUpdate_unchanged {PM : ProviderModel Value} {C : Type}
    {σOld σNew : SigmaFull PM C} (x : ExecId)
    (hno : ¬ RevChanged σOld.dom.e σNew.dom.e x) (hrev : σNew.proto.rev x = σOld.proto.rev x) :
    (applyRevUpdate σOld σNew).proto.rev x = σNew.proto.rev x := by
  dsimp only [applyRevUpdate]
  cases hr : σNew.proto.rev x with
  | none => rfl
  | some r =>
    dsimp only
    split
    · simp only [← hrev, hr]
    · rfl

/-- `S1`: authority-only transitions (`Restrict`, `GrantAccess`, `RevokeAccess` change only `G`/`ℰ`) leave
    `View_eval`, queues and `RefOf` untouched, hence `¬ RevChanged`. -/
theorem not_revChanged_of_same_x_k {PM : ProviderModel Value} {σ₁ σ₂ : SigmaE Value PM} (x : ExecId)
    (hix : σ₂.x.ix = σ₁.x.ix) (hq : σ₂.x.q = σ₁.x.q) (hnx : σ₂.x.next = σ₁.x.next) (hk : σ₂.k = σ₁.k) :
    ¬ RevChanged σ₁ σ₂ x := by
  have h1 : Pin σ₂.x x = Pin σ₁.x x := by funext i; unfold Pin; rw [hix]
  have h2 : ELive σ₂.x x = ELive σ₁.x x := by funext i obs; unfold ELive; rw [hix]
  have h3 : EReady σ₂.x x = EReady σ₁.x x := by funext i r; unfold EReady; rw [hix]
  have hv : σ₁.viewE x = σ₂.viewE x := by
    simp only [SigmaE.viewE, h1, h2, h3, hnx, hk]
  have hr : ∀ n i, RefOf σ₁.x x n i ↔ RefOf σ₂.x x n i := by
    intro n i; simp only [RefOf, hix]
  rintro (h1 | ⟨qs₁, qs₂, e, hq1, hq2, hm1, hm2⟩ | ⟨qs₁, qs₂, n, s, b, i, _, _, _, _, hiff⟩)
  · exact h1 hv
  · rw [hq] at hq2; rw [hq1] at hq2; cases hq2; exact hm2 hm1
  · rw [hr n i] at hiff
    by_cases h : RefOf σ₂.x x n i
    · exact (hiff.mp h) h
    · exact h (hiff.mpr h)

/-- Exact `D2` §1.4 revision law for an execution surviving the transaction: the committed revision is the
    pre-transaction revision `r`, plus one iff `RevChanged` (covers both the changed and the unchanged case). -/
theorem applyRevUpdate_survivor_eq {PM : ProviderModel Value} {C : Type}
    {σOld σNew : SigmaFull PM C} {x : ExecId} {r : Nat}
    (hlo : Live σOld.dom.e.x.ix x) (hln : Live σNew.dom.e.x.ix x)
    (hro : σOld.proto.rev x = some r) (hrn : (σNew.proto.rev x).isSome) :
    (applyRevUpdate σOld σNew).proto.rev x =
      (if RevChanged σOld.dom.e σNew.dom.e x then some (r + 1) else some r) := by
  dsimp only [applyRevUpdate]
  cases hr : σNew.proto.rev x with
  | none => rw [hr] at hrn; cases hrn
  | some r0 =>
    have hc : Live σOld.dom.e.x.ix x ∧ Live σNew.dom.e.x.ix x := ⟨hlo, hln⟩
    simp only [hc, and_self, ↓reduceIte, hro]

/-- Dead-execution pruning: an execution without a revision in the final state has none after the update. -/
theorem applyRevUpdate_rev_none {PM : ProviderModel Value} {C : Type}
    {σOld σNew : SigmaFull PM C} {x : ExecId} (h : σNew.proto.rev x = none) :
    (applyRevUpdate σOld σNew).proto.rev x = none := by
  dsimp only [applyRevUpdate]; rw [h]

/-- Regression witness (single committed-transaction revision law, `D2` §1.4): for an execution surviving the
    transaction with pre-transaction revision `r`, the committed revision is `r` or `r + 1` — never more, however
    many Effects the transaction contained (intermediate Effect boundaries never update `rev`). -/
theorem applyRevUpdate_survivor {PM : ProviderModel Value} {C : Type}
    {σOld σNew : SigmaFull PM C} {x : ExecId} {r : Nat}
    (hlo : Live σOld.dom.e.x.ix x) (hln : Live σNew.dom.e.x.ix x)
    (hro : σOld.proto.rev x = some r) (hrn : (σNew.proto.rev x).isSome) :
    (applyRevUpdate σOld σNew).proto.rev x = some r ∨ (applyRevUpdate σOld σNew).proto.rev x = some (r + 1) := by
  rw [applyRevUpdate_survivor_eq hlo hln hro hrn]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Newly born executions keep the initial revision assigned at birth (`rev'(y) := 0`, `D2` §1.5). -/
theorem applyRevUpdate_newborn {PM : ProviderModel Value} {C : Type}
    {σOld σNew : SigmaFull PM C} {x : ExecId} (hnot : ¬ Live σOld.dom.e.x.ix x) :
    (applyRevUpdate σOld σNew).proto.rev x = σNew.proto.rev x := by
  dsimp only [applyRevUpdate]
  cases σNew.proto.rev x with
  | none => rfl
  | some r0 => dsimp only; simp only [show ¬ (Live σOld.dom.e.x.ix x ∧ Live σNew.dom.e.x.ix x) from fun h => hnot h.1, ↓reduceIte]

/-! ### 5b. Kernel transformation frame lemmas (moved from `Core.Theorems`, Phase C.1) -/

/-- Helper: `cancelListE` preserves `k` and never creates new open interactions. -/
theorem cancelListE_open_imp {PM : ProviderModel Value}
    (σ : SigmaE Value PM) (is : List IxId) :
    (cancelListE σ is).k = σ.k ∧
    (∀ i l obs, (cancelListE σ is).x.ix i = some (.open_ l obs) → σ.x.ix i = some (.open_ l obs)) := by
  induction is generalizing σ with
  | nil => exact ⟨rfl, fun _ _ _ h => h⟩
  | cons j rest ih =>
    simp only [cancelListE]
    cases hj : σ.x.ix j with
    | none => exact ih σ
    | some p => cases p with
      | open_ l0 obs0 =>
        rcases ih (settleE σ j l0 obs0 (.cancelled, none)) with ⟨hk, hopen⟩
        refine ⟨hk, fun i l obs hi => ?_⟩
        have h1 := hopen i l obs hi
        dsimp only [settleE, settleX] at h1
        by_cases hij : i = j
        · subst hij; rw [upd_eq] at h1; cases h1
        · rw [upd_ne _ _ hij] at h1; exact h1
      | pending _ _ => exact ih σ
      | ready _ => exact ih σ
      | finished => exact ih σ

/-- Helper: `cancelListE` never introduces new `ObjectId` refs! -/
theorem cancelListE_roots {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    (σ : SigmaE Value PM) (is : List IxId) (objs : Objects)
    (hobjs : ∀ o, RootsLive H σ (fun _ => none) o → (objs o).isSome) :
    ∀ o, RootsLive H (cancelListE σ is) (fun _ => none) o → (objs o).isSome := by
  induction is generalizing σ with
  | nil => exact hobjs
  | cons j rest ih =>
    simp only [cancelListE]
    cases hj : σ.x.ix j with
    | none => exact ih σ hobjs
    | some p => cases p with
      | open_ l0 obs0 =>
        refine ih (settleE σ j l0 obs0 (.cancelled, none)) (fun o ho => ?_)
        rcases ho with ⟨x, qs, e, hq, hm, hro⟩ | ⟨i, ph, hi, hro⟩ | ⟨x, b, hb, hro⟩ | ⟨x, e, he, _⟩
        · dsimp only [settleE, settleX, enqEv] at hq
          by_cases hxo : x = j.owner
          · subst hxo; simp only [beq_self_eq_true, ↓reduceIte] at hq
            cases hq0 : σ.x.q j.owner with
            | none => rw [hq0] at hq; cases hq
            | some qs0 =>
              rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
              simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with hm0 | rfl
              · exact hobjs o (Or.inl ⟨j.owner, qs0, e, hq0, hm0, hro⟩)
              · simp [eventRefs] at hro
          · simp only [beq_iff_eq, hxo, ↓reduceIte] at hq
            exact hobjs o (Or.inl ⟨x, qs, e, hq, hm, hro⟩)
        · dsimp only [settleE, settleX] at hi
          by_cases hij : i = j
          · subst hij; rw [upd_eq] at hi; cases hi
            simp only [phaseRefs] at hro
            exact hobjs o (Or.inr (Or.inl ⟨i, .open_ l0 obs0, hj, hro⟩))
          · rw [upd_ne _ _ hij] at hi
            exact hobjs o (Or.inr (Or.inl ⟨i, ph, hi, hro⟩))
        · exact hobjs o (Or.inr (Or.inr (Or.inl ⟨x, b, hb, hro⟩)))
        · cases he
      | pending _ _ => exact ih σ hobjs
      | ready _ => exact ih σ hobjs
      | finished => exact ih σ hobjs

/-- Helper: every `j ∈ is` is no longer `Open` after `cancelListE σ is`. -/
theorem cancelListE_not_open_of_mem {PM : ProviderModel Value}
    (σ : SigmaE Value PM) (is : List IxId) {j : IxId} (hmem : j ∈ is) :
    ∀ l obs, (cancelListE σ is).x.ix j ≠ some (.open_ l obs) := by
  induction is generalizing σ with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.mem_cons] at hmem
    simp only [cancelListE]
    cases ha : σ.x.ix a with
    | none =>
      rcases hmem with rfl | hr
      · intro l obs hi
        have hopen := (cancelListE_open_imp σ rest).2 j l obs hi
        rw [ha] at hopen; cases hopen
      · exact ih σ hr
    | some p => cases p with
      | open_ l0 obs0 =>
        rcases hmem with rfl | hr
        · intro l obs hi
          have hopen := (cancelListE_open_imp (settleE σ j l0 obs0 (.cancelled, none)) rest).2 j l obs hi
          simp [settleE, settleX, upd] at hopen
        · exact ih (settleE σ a l0 obs0 (.cancelled, none)) hr
      | pending _ _ =>
        rcases hmem with rfl | hr
        · intro l obs hi
          have hopen := (cancelListE_open_imp σ rest).2 j l obs hi
          rw [ha] at hopen; cases hopen
        · exact ih σ hr
      | ready _ =>
        rcases hmem with rfl | hr
        · intro l obs hi
          have hopen := (cancelListE_open_imp σ rest).2 j l obs hi
          rw [ha] at hopen; cases hopen
        · exact ih σ hr
      | finished =>
        rcases hmem with rfl | hr
        · intro l obs hi
          have hopen := (cancelListE_open_imp σ rest).2 j l obs hi
          rw [ha] at hopen; cases hopen
        · exact ih σ hr

/-- Helper: `processEventE` preserves `Edge` and `Live` identically (`(.queued x n).holder = x = (.held x).holder`). -/
theorem processEventE_live_iff {PM : ProviderModel Value}
    (σ : SigmaE Value PM) (x : ExecId) (ev : Event Value) (z : ExecId) :
    Live (processEventE σ x ev).x.ix z ↔ Live σ.x.ix z := by
  have hedge : ∀ u v, Edge (processEventE σ x ev).x.ix u v ↔ Edge σ.x.ix u v := by
    intro u v
    cases ev with
    | obsEv _ _ _ _ => rfl
    | compEv _ i =>
      constructor
      · rintro ⟨j, l, obs, hj, rfl, rfl⟩
        dsimp only [processEventE] at hj
        cases hi : σ.x.ix i with
        | none => rw [hi] at hj; exact ⟨j, l, obs, hj, rfl, rfl⟩
        | some p => cases p with
          | pending r obs' =>
            rw [hi] at hj; dsimp only at hj
            by_cases hji : j = i
            · subst hji; rw [upd_eq] at hj; cases hj
            · rw [upd_ne _ _ hji] at hj; exact ⟨j, l, obs, hj, rfl, rfl⟩
          | _ => rw [hi] at hj; exact ⟨j, l, obs, hj, rfl, rfl⟩
      · rintro ⟨j, l, obs, hj, rfl, rfl⟩
        refine ⟨j, l, obs, ?_, rfl, rfl⟩
        dsimp only [processEventE]
        cases hi : σ.x.ix i with
        | none => exact hj
        | some p => cases p with
          | pending r obs' =>
            dsimp only
            have hne : j ≠ i := fun heq => by subst heq; rw [hi] at hj; cases hj
            rw [upd_ne _ _ hne]; exact hj
          | _ => exact hj
    | msgEv n _ _ =>
      constructor
      · rintro ⟨j, l, obs, hj, rfl, rfl⟩
        dsimp only [processEventE] at hj
        cases hj0 : σ.x.ix j with
        | none => rw [hj0] at hj; cases hj
        | some p => cases p with
          | open_ l0 obs0 =>
            rw [hj0] at hj
            cases l0 with
            | held z0 => dsimp only at hj; cases hj; exact ⟨j, .held z0, obs, hj0, rfl, rfl⟩
            | queued x' n' =>
              dsimp only at hj
              split at hj
              · next hc =>
                cases hj
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                rcases hc with ⟨rfl, rfl⟩
                exact ⟨j, .queued x' n', obs, hj0, rfl, rfl⟩
              · cases hj; exact ⟨j, .queued x' n', obs, hj0, rfl, rfl⟩
          | pending _ _ => rw [hj0] at hj; cases hj
          | ready _ => rw [hj0] at hj; cases hj
          | finished => rw [hj0] at hj; cases hj
      · rintro ⟨j, l, obs, hj, rfl, rfl⟩
        cases l with
        | held z0 =>
          refine ⟨j, .held z0, obs, ?_, rfl, rfl⟩
          dsimp only [processEventE]; rw [hj]
        | queued x' n' =>
          by_cases hc : x' = x ∧ n' = n
          · rcases hc with ⟨rfl, rfl⟩
            refine ⟨j, .held x', obs, ?_, rfl, rfl⟩
            dsimp only [processEventE]; rw [hj]; simp
          · refine ⟨j, .queued x' n', obs, ?_, rfl, rfl⟩
            dsimp only [processEventE]; rw [hj]; dsimp only
            have hne : ¬ (x' == x && n' == n) = true := by
              simp only [Bool.and_eq_true, beq_iff_eq]; exact hc
            simp [hne]
  exact live_of_edge_iff hedge z

/-- Helper: `processEventE` preserves `RootsLive` (only removes queued event and updates phase). -/
theorem processEventE_rootsLive {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    (σ : SigmaE Value PM) (env : EnvMap) (x : ExecId) (ev : Event Value) {o : ObjectId}
    (ho : RootsLive H (processEventE σ x ev) env o) :
    RootsLive H σ env o := by
  rcases ho with ⟨y, qs, e, hq, hm, hro⟩ | ⟨i, p, hi, hro⟩ | ⟨y, b, hb, hro⟩ | ⟨y, ey, hey, hro⟩
  · dsimp only [processEventE] at hq
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte] at hq
      cases hq0 : σ.x.q y with
      | none => rw [hq0] at hq; cases hq
      | some qs0 =>
        rw [hq0] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
        exact Or.inl ⟨y, qs0, e, hq0, mem_removeEv_imp hm, hro⟩
    · simp only [beq_iff_eq, hyx, ↓reduceIte] at hq
      exact Or.inl ⟨y, qs, e, hq, hm, hro⟩
  · cases ev with
    | obsEv _ _ _ _ => exact Or.inr (Or.inl ⟨i, p, hi, hro⟩)
    | compEv _ j =>
      dsimp only [processEventE] at hi
      cases hj : σ.x.ix j with
      | none => rw [hj] at hi; exact Or.inr (Or.inl ⟨i, p, hi, hro⟩)
      | some pj => cases pj with
        | pending r obs =>
          rw [hj] at hi; dsimp only at hi
          by_cases hij : i = j
          · subst hij; rw [upd_eq] at hi; cases hi
            exact Or.inr (Or.inl ⟨i, .pending r obs, hj, List.mem_append_left _ hro⟩)
          · rw [upd_ne _ _ hij] at hi; exact Or.inr (Or.inl ⟨i, p, hi, hro⟩)
        | _ => rw [hj] at hi; exact Or.inr (Or.inl ⟨i, p, hi, hro⟩)
    | msgEv n _ _ =>
      dsimp only [processEventE] at hi
      cases hi0 : σ.x.ix i with
      | none => rw [hi0] at hi; cases hi
      | some p0 => cases p0 with
        | open_ l0 obs0 =>
          rw [hi0] at hi
          cases l0 with
          | held z0 => dsimp only at hi; cases hi; exact Or.inr (Or.inl ⟨i, .open_ (.held z0) obs0, hi0, hro⟩)
          | queued x' n' =>
            dsimp only at hi
            split at hi
            · cases hi; exact Or.inr (Or.inl ⟨i, .open_ (.queued x' n') obs0, hi0, hro⟩)
            · cases hi; exact Or.inr (Or.inl ⟨i, .open_ (.queued x' n') obs0, hi0, hro⟩)
        | pending r obs => rw [hi0] at hi; cases hi; exact Or.inr (Or.inl ⟨i, .pending r obs, hi0, hro⟩)
        | ready r => rw [hi0] at hi; cases hi; exact Or.inr (Or.inl ⟨i, .ready r, hi0, hro⟩)
        | finished => rw [hi0] at hi; cases hi; exact Or.inr (Or.inl ⟨i, .finished, hi0, hro⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨y, b, hb, hro⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨y, ey, hey, hro⟩))

/-! ### 5c. Kernel grant-operation frame lemmas (K-1, Phase C.1) -/

theorem mem_addGrant {PM : ProviderModel Value} (σ : SigmaE Value PM) (rec y : ExecId) (r : AccessRight)
    (gr : ExecId × ExecId × AccessRight) :
    gr ∈ (addGrant σ rec y r).x.grants ↔ gr = (rec, y, r) ∨ gr ∈ σ.x.grants := by
  simp [addGrant]

theorem mem_revokeGrants {PM : ProviderModel Value} (σ : SigmaE Value PM)
    (gs : List (ExecId × ExecId × AccessRight)) (gr : ExecId × ExecId × AccessRight) :
    gr ∈ (revokeGrants σ gs).x.grants ↔ gr ∈ σ.x.grants ∧ gr ∉ gs := by
  simp [revokeGrants]

/-- Grant updates change ONLY `G`: interactions, queues, counters and contexts are untouched (`S1`). -/
theorem addGrant_frame {PM : ProviderModel Value} (σ : SigmaE Value PM) (rec y : ExecId) (r : AccessRight) :
    (addGrant σ rec y r).x.ix = σ.x.ix ∧ (addGrant σ rec y r).x.q = σ.x.q ∧
    (addGrant σ rec y r).x.next = σ.x.next ∧ (addGrant σ rec y r).x.evN = σ.x.evN ∧
    (addGrant σ rec y r).k = σ.k := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem revokeGrants_frame {PM : ProviderModel Value} (σ : SigmaE Value PM)
    (gs : List (ExecId × ExecId × AccessRight)) :
    (revokeGrants σ gs).x.ix = σ.x.ix ∧ (revokeGrants σ gs).x.q = σ.x.q ∧
    (revokeGrants σ gs).x.next = σ.x.next ∧ (revokeGrants σ gs).x.evN = σ.x.evN ∧
    (revokeGrants σ gs).k = σ.k := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Live executions are unchanged by grant updates. -/
theorem live_addGrant_iff {PM : ProviderModel Value} (σ : SigmaE Value PM) (rec y : ExecId) (r : AccessRight)
    (z : ExecId) : Live (addGrant σ rec y r).x.ix z ↔ Live σ.x.ix z := Iff.rfl

theorem live_revokeGrants_iff {PM : ProviderModel Value} (σ : SigmaE Value PM)
    (gs : List (ExecId × ExecId × AccessRight)) (z : ExecId) :
    Live (revokeGrants σ gs).x.ix z ↔ Live σ.x.ix z := Iff.rfl

/-- `applyRevUpdate` changes only `rev`: the domain state and its projection are the final state's. -/
theorem applyRevUpdate_projE {PM : ProviderModel Value} {C : Type} (σOld σNew : SigmaFull PM C) :
    (applyRevUpdate σOld σNew).projE = σNew.projE := rfl

theorem applyRevUpdate_proto_frame {PM : ProviderModel Value} {C : Type} (σOld σNew : SigmaFull PM C) :
    (applyRevUpdate σOld σNew).proto.sessions = σNew.proto.sessions ∧
    (applyRevUpdate σOld σNew).proto.workers = σNew.proto.workers ∧
    (applyRevUpdate σOld σNew).proto.assign = σNew.proto.assign ∧
    (applyRevUpdate σOld σNew).proto.nextEpoch = σNew.proto.nextEpoch ∧
    (applyRevUpdate σOld σNew).proto.delivery = σNew.proto.delivery ∧
    (applyRevUpdate σOld σNew).proto.receipts = σNew.proto.receipts := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 6. Core Authority Interface (`D1.2` §5 + `D1.5` §1 + `D2` §1.3) -/

/-- Parameterized Core authorization contract instantiating D1.2 `Authorized(Σ, x, op)` using
    existing D1.5 ceilings `A_x`, active scopes, dynamic grants `G`, and bootstrap `ρ`.
    NEVER treats ceiling possession as an automatic target-specific grant (`D2` §1.3)! -/
structure CoreAuthPolicy (PM : ProviderModel Value) (C : Type) (Op : Type) where
  /-- Request-specific `Authorized(Σ, x, op)` (`D1.2` §5): decided on the ACTUAL typed operation with all of its
      parameters (target execution, scope, key, object, …) — `Op` is instantiated with the existing `CoreOp`. -/
  authorized : SigmaFull PM C → ExecId → Op → Prop
  /-- Bootstrap `ρ` is always authorized for system operations. -/
  root_auth  : ∀ σ op, authorized σ root op
  /-- Every non-root execution `x ∈ dom(ℰ)` requires its scope to be active to hold authorization. -/
  active_scope_req : ∀ σ x op e, σ.dom.env x = some e → authorized σ x op → σ.dom.scopes e.frozen.scope
  /-- `AccessObject(x, o, mode)` requires `A_x.data o mode` when `x ∈ dom(ℰ)`. -/
  accessObj_auth : SigmaFull PM C → ExecId → ObjectId → DataMode → Prop
  accessObj_within_ceiling : ∀ σ x o m e, σ.dom.env x = some e →
    accessObj_auth σ x o m → e.ceiling.data o m
  /-- `ExternalDispatch(x, i)` policy (in addition to `requires(x) ⊆ A_x.caps ∩ Provides(w)`). -/
  extDispatch_auth : SigmaFull PM C → ExecId → IxId → Prop
  /-- Scope ceiling lookup `A_scope(s)` (`D1.5` §1.2, used by `BuildEnv`). -/
  scopeCeiling : ScopeId → Authority
  /-- Reference transfer authorization (`D2` §1.3). -/
  transfer_auth : SigmaFull PM C → ExecId → Value → Prop
  /-- Ceiling interpretation of a dynamic access right (Gate C decision A-1): `rightWithin A y r` holds iff
      exercising right `r` on target `y` lies within authority ceiling `A` (`D1.5` §1.2, `D2` §5.2–§5.3).
      An interpretation of the EXISTING ceiling `A_x`, not a new authority model or state component. -/
  rightWithin : Authority → ExecId → AccessRight → Prop
  /-- Ceiling interpretation is monotone: narrowing never widens (`A' ⪯ A ∧ rightWithin A' ⇒ rightWithin A`). -/
  rightWithin_mono : ∀ (a a' : Authority) y r, a'.le a → rightWithin a' y r → rightWithin a y r
  /-- Target-side access contract: target `y` admits right `r` for recipient `x_rec` (`D2` §5.3, `D1.5` §1.2). -/
  targetPermits : SigmaFull PM C → ExecId → ExecId → AccessRight → Prop
  /-- Delegation authorization for `GrantAccess(x_gr, x_rec, y, r)` (`D2` §5.3, non-amplifying). -/
  delegate_auth : SigmaFull PM C → ExecId → ExecId → ExecId → AccessRight → Prop
  /-- Every non-root recipient `x_rec` of `GrantAccess` must stay within its active scope. -/
  delegate_rec_scope : ∀ σ xg xr y r er, σ.dom.env xr = some er →
    delegate_auth σ xg xr y r → σ.dom.scopes er.frozen.scope
  /-- Non-amplification (`D2` §5.3, `D1.2` §5.3): a grantor delegates only authority it owns or holds —
      `ρ`; the target `y` itself granting access to its own Provider-owned service; or a right the grantor holds as
      a grant on `y` within its own current ceiling. Mere ceiling possession is insufficient. -/
  delegate_nonamp : ∀ σ xg xr y r, delegate_auth σ xg xr y r →
    xg = root ∨ xg = y ∨
    ((xg, y, r) ∈ σ.dom.e.x.grants ∧ ∀ eg, σ.dom.env xg = some eg → rightWithin eg.ceiling y r)

end Entelia.Core
