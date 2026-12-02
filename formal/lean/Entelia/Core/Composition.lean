module

public import Entelia.Core.Registry

/-!
  Entelia 0.0.2 — Phase C Group 2: Composition, Authority Ceilings Meet-Semilattice,
  Scopes, Linking, Frozen Environment (`Env = (F_x, A_x)`), `BuildEnv`, and `ViewAgent`
  (`Entelia.Core.Composition`, `D1.5`, `S1`, `S7`, `S18`, `S19`).
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Kernel

/-! ### 1. Authority Ceilings Meet-Semilattice (`D1.5` §1, `G-exec-4`, `G-sec-1`–`G-sec-3`, `G-data-1`/`2`) -/

/-- Object access mode (`D1.6` §1, `D2` §5.4). -/
inductive DataMode where
  | read
  | write
  deriving DecidableEq, Repr

/-- Execution authority ceiling `A_x` (`D1.5` §1, `D1.3` Amendment 1):
    - `caps`: capability ceiling (including Workspace Provider logical permissions, `G-data-1`);
    - `data`: logical object-access ceiling (`ObjectId → DataMode → Prop`);
    - `maxDepth`, `maxChildren`: static attenuable `ResourceBounds` (`S6`, `G-sched-2`).
    IMPORTANT (`D2` §1.3): `A_x` is a CEILING, never an automatic target-specific access grant! -/
structure Authority where
  caps        : CapId → Prop
  data        : ObjectId → DataMode → Prop
  maxDepth    : Nat
  maxChildren : Nat

/-- Partial order `a ⪯ b` (attenuation: `a` is at least as narrow as `b`). -/
def Authority.le (a b : Authority) : Prop :=
  (∀ c, a.caps c → b.caps c) ∧
  (∀ o m, a.data o m → b.data o m) ∧
  a.maxDepth ≤ b.maxDepth ∧
  a.maxChildren ≤ b.maxChildren

/-- Meet operator `a ∧ b` (componentwise intersection / min, `D1.5` §1.1). -/
def Authority.meet (a b : Authority) : Authority where
  caps        := fun c => a.caps c ∧ b.caps c
  data        := fun o m => a.data o m ∧ b.data o m
  maxDepth    := Nat.min a.maxDepth b.maxDepth
  maxChildren := Nat.min a.maxChildren b.maxChildren

/-- Top bootstrap ceiling (for root `ρ` attenuation root). -/
def Authority.top (maxD maxC : Nat) : Authority where
  caps        := fun _ => True
  data        := fun _ _ => True
  maxDepth    := maxD
  maxChildren := maxC

theorem Authority.le_refl (a : Authority) : a.le a :=
  ⟨fun _ h => h, fun _ _ h => h, Nat.le_refl _, Nat.le_refl _⟩

theorem Authority.le_trans {a b c : Authority} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨fun x hx => h2.1 x (h1.1 x hx),
   fun o m hx => h2.2.1 o m (h1.2.1 o m hx),
   Nat.le_trans h1.2.2.1 h2.2.2.1,
   Nat.le_trans h1.2.2.2 h2.2.2.2⟩

theorem Authority.meet_le_left (a b : Authority) : (a.meet b).le a :=
  ⟨fun _ h => h.1, fun _ _ h => h.1, Nat.min_le_left _ _, Nat.min_le_left _ _⟩

theorem Authority.meet_le_right (a b : Authority) : (a.meet b).le b :=
  ⟨fun _ h => h.2, fun _ _ h => h.2, Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem Authority.le_meet {x a b : Authority} (ha : x.le a) (hb : x.le b) : x.le (a.meet b) :=
  ⟨fun c hc => ⟨ha.1 c hc, hb.1 c hc⟩,
   fun o m hm => ⟨ha.2.1 o m hm, hb.2.1 o m hm⟩,
   Nat.le_min.mpr ⟨ha.2.2.1, hb.2.2.1⟩,
   Nat.le_min.mpr ⟨ha.2.2.2, hb.2.2.2⟩⟩

/-- Capability list satisfaction helper: `req ⊆ a.caps`. -/
def Authority.hasCaps (a : Authority) (req : List CapId) : Prop :=
  ∀ c ∈ req, a.caps c

theorem Authority.hasCaps_mono {a b : Authority} {req : List CapId}
    (hle : a.le b) (ha : a.hasCaps req) : b.hasCaps req :=
  fun c hc => hle.1 c (ha c hc)

/-! ### 2. Frozen Bindings, Frozen Environment `F_x`, `ExecEnv`, Scopes & `InUse` (`D1.5` §2–§4) -/

/-- First-class frozen creation binding (`D1.5` §2.3, `G-link-18`: distinct from dynamic `G`). -/
structure FrozenBinding where
  depName   : DepName
  target    : DefKey
  capLimit  : Authority
  cfgOv     : Option Value

/-- Immutable execution creation metadata `F_x` (`D1.5` §3.1, `G-link-1`, `G-link-2`). -/
structure FrozenEnv where
  key             : DefKey
  scope           : ScopeId
  bindings        : BindingId → Option FrozenBinding
  childCandidates : DefKey → Prop
  cfg             : Option Value

/-- Full execution environment `ℰ(x) = (F_x, A_x)` (`D1.5` §3.1). -/
structure ExecEnv where
  frozen  : FrozenEnv
  ceiling : Authority

abbrev EnvMap   := ExecId → Option ExecEnv
abbrev ScopeSet := ScopeId → Prop

/-- Configured creation template `(k, c_prof, λ)` (`G-reg-19`: creation template, not an execution kind). -/
structure ConfiguredSpec where
  key       : DefKey
  cfgProf   : Option Value
  linkHints : DepName → List (BindingId × DefKey × Authority × Option Value)

/-- `InUse(ℰ, k)` (`D1.4` §4.2, `D1.5` §3.2, `G-reg-9`, `G-reg-16`):
    covers live `F_x.key`, every bound target `ran(F_x.bindings).target`, and `F_x.childCandidates`. -/
def InUse (env : EnvMap) (k : DefKey) : Prop :=
  ∃ x e, env x = some e ∧
    (e.frozen.key = k ∨
     (∃ bid b, e.frozen.bindings bid = some b ∧ b.target = k) ∨
     e.frozen.childCandidates k)

/-- `ValidBindingSet`: every frozen binding satisfies `D1.5` compatibility, non-retired target,
    and unified `Deps` `(min, max)` cardinality (`G-link-3`, `G-link-4`). -/
def ValidFrozenBindings {PM : ProviderModel Value} (r : Registry PM)
    (d : Definition PM) (bs : BindingId → Option FrozenBinding) : Prop :=
  (∀ bid b, bs bid = some b →
    ∃ dt st, r.history b.target = some dt ∧ r.status b.target = some st ∧ st ≠ .retired ∧
      ∃ cc card, (b.depName, cc, card) ∈ d.iface.deps ∧ CallContractCompat dt.iface.call cc) ∧
  (∀ name cc card, (name, cc, card) ∈ d.iface.deps →
    ∃ bids : List BindingId,
      bids.Nodup ∧
      (∀ bid, bid ∈ bids ↔ ∃ b, bs bid = some b ∧ b.depName = name) ∧
      card.satisfied bids.length)

/-- Structural composition validity `ValidComp` (`D1.5` §5, `G-reg-9`, `G-reg-10`, `G-link-2`–`G-link-4`). -/
structure ValidComp {PM : ProviderModel Value} (r : Registry PM)
    (σE : SigmaE Value PM) (env : EnvMap) (scopes : ScopeSet) : Prop where
  /-- `dom(ℰ) = L(Σ_X) \ {ρ}` (`G-link-2`). -/
  env_dom        : ∀ x, (env x).isSome ↔ (Live σE.x.ix x ∧ x ≠ root)
  /-- Every live `x ∈ dom(ℰ)` binds to a registered non-retired definition whose `(kind, spec)` matches `K(x)` (`G-reg-10`). -/
  env_def_match  : ∀ x e, env x = some e →
    ∃ d st b, r.history e.frozen.key = some d ∧ r.status e.frozen.key = some st ∧ st ≠ .retired ∧
              σE.k x = some b ∧ b.kind = d.impl.kind ∧ HEq b.spec d.impl.spec
  /-- Every live `x ∈ dom(ℰ)` has active scope (`D1.5` §1.2, `RevokeScope` prunes via `CancelAll; Collect_full`). -/
  env_scope_live : ∀ x e, env x = some e → scopes e.frozen.scope
  /-- Every live `x ∈ dom(ℰ)` has valid frozen bindings (`G-link-3`, `G-link-4`). -/
  env_bindings   : ∀ x e d, env x = some e → r.history e.frozen.key = some d →
    ValidFrozenBindings r d e.frozen.bindings
  /-- Every `childCandidate` in a live `F_x` is registered and non-retired (`G-reg-9`, `G-reg-16`). -/
  env_cands_live : ∀ x e k, env x = some e → e.frozen.childCandidates k →
    ∃ d st, r.history k = some d ∧ r.status k = some st ∧ st ≠ .retired
  /-- Every frozen config value validates against `H(F_x.key).iface.config.schema` (`G-cfg-1`). -/
  env_cfg_valid  : ∀ x e d, env x = some e → r.history e.frozen.key = some d →
    ∀ v, e.frozen.cfg = some v → ValModels v d.iface.config.schema

/-- `G-reg-9` / `G-reg-16`: Under `ValidComp`, `InUse env k` implies `k ∈ dom(H)` and `Status(k) ≠ Retired`! -/
theorem inUse_registered_not_retired {PM : ProviderModel Value} {r : Registry PM}
    {σE : SigmaE Value PM} {env : EnvMap} {scopes : ScopeSet}
    (hc : ValidComp r σE env scopes) {k : DefKey} (hin : InUse env k) :
    ∃ d st, r.history k = some d ∧ r.status k = some st ∧ st ≠ .retired := by
  rcases hin with ⟨x, e, hx, h1 | ⟨bid, b, hb, htk⟩ | hcand⟩
  · subst h1
    rcases hc.env_def_match x e hx with ⟨d, st, _, hd, hst, hne, _⟩
    exact ⟨d, st, hd, hst, hne⟩
  · subst htk
    rcases hc.env_def_match x e hx with ⟨d, _, _, hd, _⟩
    rcases (hc.env_bindings x e d hx hd).1 bid b hb with ⟨dt, st, hdt, hst, hne, _⟩
    exact ⟨dt, st, hdt, hst, hne⟩
  · exact hc.env_cands_live x e k hx hcand

/-! ### 3. Relational `Link` & `BuildEnv` (`D1.5` §2 & §4, `S18a/b`, `G-link-5`, `G-link-9`, `G-link-10`) -/

/-- Relational `Link` predicate over candidate pool `Cands ⊆ Catalogue(R)` and ceiling `ceil` (`G-link-4`, `G-link-5`, `G-link-9`).
    Every newly constructed binding targets a `Published` candidate satisfying `callContractCompatCheck`
    (which implies `CallContractCompat` by `callContractCompatCheck_sound`), `b.capLimit ⪯ ceil`,
    `dt.iface.requires ⊆ b.capLimit.caps`, and `Deps` cardinality. -/
def LinkRel {PM : ProviderModel Value} (r : Registry PM) (cands : DefKey → Prop) (ceil : Authority)
    (d : Definition PM) (bs : BindingId → Option FrozenBinding) : Prop :=
  (∀ bid b, bs bid = some b →
    cands b.target ∧ r.inCatalogue b.target ∧
    b.capLimit.le ceil ∧
    ∃ dt, r.history b.target = some dt ∧
      b.capLimit.hasCaps dt.iface.requires ∧
      ∃ cc card, (b.depName, cc, card) ∈ d.iface.deps ∧ callContractCompatCheck dt.iface.call cc = true) ∧
  (∀ name cc card, (name, cc, card) ∈ d.iface.deps →
    ∃ bids : List BindingId,
      bids.Nodup ∧
      (∀ bid, bid ∈ bids ↔ ∃ b, bs bid = some b ∧ b.depName = name) ∧
      card.satisfied bids.length)

/-- Linking soundness (`G-link-5`, `G-link-3`): any `LinkRel` output is a valid `ValidFrozenBindings`! -/
theorem linkRel_implies_validFrozenBindings {PM : ProviderModel Value} {r : Registry PM}
    {cands : DefKey → Prop} {ceil : Authority} {d : Definition PM} {bs : BindingId → Option FrozenBinding}
    (hl : LinkRel r cands ceil d bs) : ValidFrozenBindings r d bs := by
  refine ⟨?_, hl.2⟩
  intro bid b hb
  rcases hl.1 bid b hb with ⟨_, hpub, _, dt, hdt, _, cc, card, hdep, hchk⟩
  exact ⟨dt, .published, hdt, hpub, by decide, cc, card, hdep, callContractCompatCheck_sound hchk⟩

/-- Relational `BuildEnv` (`D1.5` §4, `D2` §4.3–§4.5, `G-sec-1`, `G-sec-2`, `G-link-9`, `G-link-10`):
    Produces `((p_y, s_y, c_{y,0}), (F_y, A_y))` atomically for a target key `k_y` under:
    - parent ceiling `A_parent`, scope ceiling `A_scope`, binding limit `A_binding`, requested `A_req`,
    - candidate set `cands ⊆ Catalogue(R)` for new child bindings,
    - `A_y := A_parent ∧ A_scope ∧ A_binding ∧ A_req` (guaranteed `A_y ⪯ A_parent`!),
    - `A_y.hasCaps d.iface.requires`,
    - valid config `cfg_y` & pure `H.initCtx d cfg_y = some c0`. -/
structure BuildEnvRes {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (r : Registry PM) (objs : ObjectId → Option Unit)
    (k_y : DefKey) (scope : ScopeId)
    (A_parent A_scope A_binding A_req : Authority)
    (cands : DefKey → Prop) (cfg_y : Option Value)
    (bChild : Binding Value PM) (eChild : ExecEnv) : Prop where
  def_exists  : ∃ d st, r.history k_y = some d ∧ r.status k_y = some st ∧ st ≠ .retired ∧
                  bChild.kind = d.impl.kind ∧ HEq bChild.spec d.impl.spec ∧
                  (∀ v, cfg_y = some v → ValModels v d.iface.config.schema ∧
                    ∀ o ∈ v.refs, (objs o).isSome) ∧
                  (∃ c0, H.initCtx d cfg_y = some c0 ∧ HEq bChild.ctx c0) ∧
                  LinkRel r cands eChild.ceiling d eChild.frozen.bindings ∧
                  eChild.ceiling.hasCaps d.iface.requires
  key_eq      : eChild.frozen.key = k_y
  scope_eq    : eChild.frozen.scope = scope
  cfg_eq      : eChild.frozen.cfg = cfg_y
  cands_sub   : ∀ k, eChild.frozen.childCandidates k → cands k ∧ r.inCatalogue k ∧ (r.history k).isSome
  ceil_eq     : eChild.ceiling = ((A_parent.meet A_scope).meet A_binding).meet A_req

/-- `G-sec-1` / `G-sec-2` / `G-link-10`: `BuildEnv` ALWAYS attenuates `A_child ⪯ A_parent`,
    `A_child ⪯ A_scope`, `A_child ⪯ A_binding`, and `A_child ⪯ A_req`! -/
theorem buildEnv_attenuates {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {r : Registry PM} {objs : ObjectId → Option Unit}
    {k_y : DefKey} {scope : ScopeId}
    {A_parent A_scope A_binding A_req : Authority}
    {cands : DefKey → Prop} {cfg_y : Option Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H r objs k_y scope A_parent A_scope A_binding A_req cands cfg_y bChild eChild) :
    eChild.ceiling.le A_parent ∧ eChild.ceiling.le A_scope ∧
    eChild.ceiling.le A_binding ∧ eChild.ceiling.le A_req := by
  rw [hb.ceil_eq]
  have h1 := Authority.meet_le_left ((A_parent.meet A_scope).meet A_binding) A_req
  have h2 := Authority.meet_le_right ((A_parent.meet A_scope).meet A_binding) A_req
  have h3 := Authority.meet_le_left (A_parent.meet A_scope) A_binding
  have h4 := Authority.meet_le_right (A_parent.meet A_scope) A_binding
  have h5 := Authority.meet_le_left A_parent A_scope
  have h6 := Authority.meet_le_right A_parent A_scope
  exact ⟨Authority.le_trans h1 (Authority.le_trans h3 h5),
         Authority.le_trans h1 (Authority.le_trans h3 h6),
         Authority.le_trans h1 h4,
         h2⟩

/-! ### 4. Agent Evaluation View `ViewAgent` (`D1.5` §3.2, `S1`, `G-prog-11`, `G-prog-13`, `G-link-19`) -/

/-- Agent evaluation view `View_agent(x)`: exposes ONLY `ViewE(x)` and immutable `F_x` metadata;
    NEVER exposes queue `Q(x)`, live Registry `R`, dynamic ceiling `A_x`, grants `G`, or `Scopes_active`! -/
structure ViewAgent (PM : ProviderModel Value) (x : ExecId) where
  viewE  : ViewE Value PM x
  frozen : Option FrozenEnv

def mkViewAgent {PM : ProviderModel Value} (σE : SigmaE Value PM) (env : EnvMap) (x : ExecId) :
    ViewAgent PM x where
  viewE  := σE.viewE x
  frozen := (env x).map ExecEnv.frozen

/-- `G-prog-11` / `G-prog-13` / `G-link-19` (`S1`):
    `mkViewAgent` is completely independent of dynamic authority `A_x`, queue `Q(x)`,
    grants `G`, Registry `R`, and other executions `y ≠ x`! -/
theorem viewAgent_independent_of_authority_queue_registry {PM : ProviderModel Value}
    (σ₁ σ₂ : SigmaE Value PM) (env₁ env₂ : EnvMap) (x : ExecId)
    (hix : σ₁.x.ix = σ₂.x.ix) (hnx : σ₁.x.next x = σ₂.x.next x)
    (hkx : σ₁.k x = σ₂.k x)
    (hfx : (env₁ x).map ExecEnv.frozen = (env₂ x).map ExecEnv.frozen) :
    mkViewAgent σ₁ env₁ x = mkViewAgent σ₂ env₂ x := by
  dsimp only [mkViewAgent]
  congr 1
  exact viewE_queue_and_other_ctx_independent σ₁ σ₂ x hix hnx hkx

end Entelia.Core
