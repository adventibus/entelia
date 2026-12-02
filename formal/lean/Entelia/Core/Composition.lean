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

/-! ### 2b. Configuration Resolution `merge` (`D1.5` §3.1, `G-cfg-1`–`G-cfg-3`, Gate C decision M-1)

`cfg = defaults ⊕ profile ⊕ overrides`: top-level, key-wise, right-biased merge of `record` values.
Nested field values are replaced, never merged recursively. A non-record right operand replaces the
left operand; `none` is the identity. -/

/-- Field lookup in a record field list (first occurrence). -/
def fieldGet : List (String × Value) → String → Option Value
  | [], _ => none
  | (k, v) :: fs, key => if k = key then some v else fieldGet fs key

/-- Top-level key-wise right-biased record merge: keys of `a` keep their position and take `b`'s value
    when `b` defines them; keys only in `b` are appended in `b`'s order. -/
def mergeFields (a b : List (String × Value)) : List (String × Value) :=
  a.map (fun kv => (kv.1, (fieldGet b kv.1).getD kv.2)) ++
  b.filter (fun kv => (fieldGet a kv.1).isNone)

def mergeVal : Value → Value → Value
  | .record a, .record b => .record (mergeFields a b)
  | _, b => b

def mergeOpt : Option Value → Option Value → Option Value
  | none, b => b
  | some a, none => some a
  | some a, some b => some (mergeVal a b)

/-- Absent configuration is the empty record (Gate C, config validation): schema validation is never skipped. -/
def cfgValue (cfg : Option Value) : Value := cfg.getD (.record [])

/-- `c_resolved := merge(defaults, c_prof, c_ov)` (`D1.5` §3.1). -/
def resolveCfg (defaults cProf cOv : Option Value) : Option Value :=
  mergeOpt (mergeOpt defaults cProf) cOv

/-- Declarative LinkSpec `λ` (`D1.5` §2.1, Gate C decision L-1): parameterized constraints over the COMPLETE
    binding `(dep, target, cfgOverride, capLimit, childLink)`.
    - `spec eligible pinned cfgFor capFor childFor`: for dependency `dep`, the target must be `eligible` and
      `pinned` (explicit selection; `fun _ _ => True` = no pin), the binding's config override is the entry of
      `dep` in the FINITE list `cfgFor`, its ceiling limit is bounded by `capFor dep` when given, and its child
      propagation rule is the entry of `dep` in the FINITE list `childFor` (absent = unconstrained).
      Every `Value` a LinkSpec holds is therefore finitely inspectable (`LinkSpec.refs`, structural retention);
    - `both a b`: conjunction (meet) — used to combine a request's `λ_ov`, a binding's `childLink` and a parent's
      frozen `childLink_x`;
    - `top`: unconstrained.
    `λ` only narrows what `LinkRel` admits by compatibility, publication, candidate pool and ceilings
    independently: it can never bypass compatibility or authorization. -/
inductive LinkSpec where
  | spec (eligible : DepName → DefKey → Prop) (pinned : DepName → DefKey → Prop)
         (cfgFor : List (DepName × Value)) (capFor : DepName → Option Authority)
         (childFor : List (DepName × LinkSpec))
  | both (a b : LinkSpec)
  | top

namespace LinkSpec

/-- Conjunctive composition (meet) of LinkSpecs. -/
def meet (a b : LinkSpec) : LinkSpec := .both a b

/-- Target filtering / exclusion. -/
def Eligible : LinkSpec → DepName → DefKey → Prop
  | .spec el _ _ _ _, d, k => el d k
  | .both a b, d, k => a.Eligible d k ∧ b.Eligible d k
  | .top, _, _ => True

/-- Explicit selection (pins). -/
def Pinned : LinkSpec → DepName → DefKey → Prop
  | .spec _ pin _ _ _, d, k => pin d k
  | .both a b, d, k => a.Pinned d k ∧ b.Pinned d k
  | .top, _, _ => True

/-- Ceiling-limit constraints: the binding's `capLimit` lies below every limit `λ` gives for `dep`. -/
def CapOK : LinkSpec → DepName → Authority → Prop
  | .spec _ _ _ cap _, d, a => ∀ lim, cap d = some lim → a.le lim
  | .both l r, d, a => l.CapOK d a ∧ r.CapOK d a
  | .top, _, _ => True

/-- Some limit admitted by `λ` for `dep` can carry `requires` (used for candidate feasibility). -/
def CapsFit : LinkSpec → DepName → List CapId → Prop
  | .spec _ _ _ cap _, d, req => ∀ lim, cap d = some lim → lim.hasCaps req
  | .both l r, d, req => l.CapsFit d req ∧ r.CapsFit d req
  | .top, _, _ => True

/-- First child rule listed for `dep`. -/
def childLookup : List (DepName × LinkSpec) → DepName → Option LinkSpec
  | [], _ => none
  | (d', l) :: rest, d => if d' = d then some l else childLookup rest d

mutual
/-- Structural `ObjectId` references held by a LinkSpec: every config value it prescribes, including those of
    nested child propagation rules (`D1.1` §4; feeds `RootsLive`). -/
def refs : LinkSpec → List ObjectId
  | .spec _ _ cf _ ch => Value.refsFields cf ++ refsChild ch
  | .both a b => a.refs ++ b.refs
  | .top => []
def refsChild : List (DepName × LinkSpec) → List ObjectId
  | [] => []
  | (_, l) :: rest => l.refs ++ refsChild rest
end

/-- Config override prescribed for `dep` (conjunction composes right-biased, `D1.5` §3.1 merge). -/
def cfgOf : LinkSpec → DepName → Option Value
  | .spec _ _ cf _ _, d => fieldGet cf d
  | .both a b, d => mergeOpt (a.cfgOf d) (b.cfgOf d)
  | .top, _ => none

/-- Child propagation rule prescribed for `dep`. -/
def childOf : LinkSpec → DepName → LinkSpec
  | .spec _ _ _ _ ch, d => (childLookup ch d).getD .top
  | .both a b, d => .both (a.childOf d) (b.childOf d)
  | .top, _ => .top

end LinkSpec

/-- First-class frozen creation binding (`D1.5` §2.1, `G-link-18`: distinct from dynamic `G`):
    `(dep, target, cfgOverride, capLimit, childLink)`. -/
structure FrozenBinding where
  depName   : DepName
  target    : DefKey
  capLimit  : Authority
  cfgOv     : Option Value
  childLink : LinkSpec

/-- `b ⊨ λ` (`D1.5` §2.2 clause 3): the complete binding satisfies `λ` — target eligible and pinned,
    `capLimit` within every prescribed limit, `cfgOverride` and `childLink` exactly as prescribed. -/
def LinkSpec.Admits (lam : LinkSpec) (b : FrozenBinding) : Prop :=
  lam.Eligible b.depName b.target ∧ lam.Pinned b.depName b.target ∧ lam.CapOK b.depName b.capLimit ∧
  b.cfgOv = lam.cfgOf b.depName ∧ b.childLink = lam.childOf b.depName

/-- Immutable execution creation metadata `F_x` (`D1.5` §3.1, `G-link-1`, `G-link-2`). -/
structure FrozenEnv where
  key             : DefKey
  scope           : ScopeId
  bindings        : BindingId → Option FrozenBinding
  childCandidates : DefKey → Prop
  childLink       : LinkSpec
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
  link      : LinkSpec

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

/-- Composition validity `ValidComp` (`D1.5` §5, `G-reg-9`, `G-reg-10`, `G-link-2`–`G-link-4`), parameterized by the
    ceiling interpretation `RW` of dynamic access rights (`CoreAuthPolicy.rightWithin`, Gate C decision A-1). -/
structure ValidComp {PM : ProviderModel Value} (RW : Authority → ExecId → AccessRight → Prop) (r : Registry PM)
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
  /-- Every frozen config (absent = empty record) validates against `H(F_x.key).iface.config.schema` (`G-cfg-1`). -/
  env_cfg_valid  : ∀ x e d, env x = some e → r.history e.frozen.key = some d →
    ValModels (cfgValue e.frozen.cfg) d.iface.config.schema
  /-- Authority confinement (`D1.5` §1.2, §5): every existing grant held by `x ∈ dom(ℰ)` lies within `x`'s
      CURRENT ceiling (`ρ` has no finite ceiling). -/
  grants_within  : ∀ x y rt, (x, y, rt) ∈ σE.x.grants → ∀ e, env x = some e → RW e.ceiling y rt

/-- `G-reg-9` / `G-reg-16`: Under `ValidComp`, `InUse env k` implies `k ∈ dom(H)` and `Status(k) ≠ Retired`! -/
theorem inUse_registered_not_retired {PM : ProviderModel Value} {r : Registry PM}
    {RW : Authority → ExecId → AccessRight → Prop}
    {σE : SigmaE Value PM} {env : EnvMap} {scopes : ScopeSet}
    (hc : ValidComp RW r σE env scopes) {k : DefKey} (hin : InUse env k) :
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

theorem refsFields_mem {o : ObjectId} : ∀ {fs : List (String × Value)},
    o ∈ Value.refsFields fs ↔ ∃ kv ∈ fs, o ∈ kv.2.refs
  | [] => by simp [Value.refsFields]
  | kv :: fs => by
    simp only [Value.refsFields, List.mem_append, List.mem_cons]
    rw [refsFields_mem]
    constructor
    · rintro (h | ⟨kv', hm, h⟩)
      · exact ⟨kv, Or.inl rfl, h⟩
      · exact ⟨kv', Or.inr hm, h⟩
    · rintro ⟨kv', hm | hm, h⟩
      · subst hm; exact Or.inl h
      · exact Or.inr ⟨kv', hm, h⟩

theorem fieldGet_mem : ∀ {fs : List (String × Value)} {key : String} {v : Value},
    fieldGet fs key = some v → (key, v) ∈ fs
  | [], _, _, h => by simp [fieldGet] at h
  | (k, w) :: fs, key, v, h => by
    simp only [fieldGet] at h
    split at h
    · cases h; rename_i hk; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fieldGet_mem h)

/-- Merge introduces no reference outside its inputs (`G-ret-1`, `TF-23`). -/
theorem mergeVal_refs {a b : Value} {o : ObjectId} (h : o ∈ (mergeVal a b).refs) :
    o ∈ a.refs ∨ o ∈ b.refs := by
  cases a <;> cases b <;> simp only [mergeVal] at h <;> try exact Or.inr h
  rename_i fa fb
  simp only [Value.refs, mergeFields] at h ⊢
  rw [refsFields_mem] at h ⊢; rw [refsFields_mem]
  rcases h with ⟨kv, hm, ho⟩
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_map.mp hm with ⟨kv0, hm0, rfl⟩
    cases hg : fieldGet fb kv0.1 with
    | none => simp only [hg, Option.getD_none] at ho; exact Or.inl ⟨kv0, hm0, ho⟩
    | some w => simp only [hg, Option.getD_some] at ho; exact Or.inr ⟨(kv0.1, w), fieldGet_mem hg, ho⟩
  · exact Or.inr ⟨kv, (List.mem_filter.mp hm).1, ho⟩

theorem mergeOpt_refs {a b : Option Value} {v : Value} {o : ObjectId}
    (h : mergeOpt a b = some v) (ho : o ∈ v.refs) :
    (∃ va, a = some va ∧ o ∈ va.refs) ∨ (∃ vb, b = some vb ∧ o ∈ vb.refs) := by
  cases a <;> cases b <;> simp only [mergeOpt, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Or.inr ⟨_, rfl, ho⟩
  · subst h; exact Or.inl ⟨_, rfl, ho⟩
  · subst h; rcases mergeVal_refs ho with h | h
    · exact Or.inl ⟨_, rfl, h⟩
    · exact Or.inr ⟨_, rfl, h⟩

/-- Every reference of the resolved configuration comes from the profile or the override
    (defaults are ref-free by `ConfigContract.WellFormed`, `TF-15`). -/
theorem resolveCfg_refs {dflt cProf cOv : Option Value} {v : Value} {o : ObjectId}
    (h : resolveCfg dflt cProf cOv = some v) (ho : o ∈ v.refs) :
    (∃ w, dflt = some w ∧ o ∈ w.refs) ∨ (∃ w, cProf = some w ∧ o ∈ w.refs) ∨
    (∃ w, cOv = some w ∧ o ∈ w.refs) := by
  unfold resolveCfg at h
  rcases mergeOpt_refs h ho with ⟨va, hva, hoa⟩ | h2
  · rcases mergeOpt_refs hva hoa with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)


/-! ### 2c. Foundational lemmas: authority meet, configuration and LinkSpec references (Phase C.1) -/

theorem Authority.hasCaps_meet {a b : Authority} {req : List CapId} :
    (a.meet b).hasCaps req ↔ a.hasCaps req ∧ b.hasCaps req :=
  ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
   fun ⟨ha, hb⟩ c hc => ⟨ha c hc, hb c hc⟩⟩

theorem Authority.le_meet_iff {x a b : Authority} : x.le (a.meet b) ↔ x.le a ∧ x.le b :=
  ⟨fun h => ⟨Authority.le_trans h (Authority.meet_le_left a b), Authority.le_trans h (Authority.meet_le_right a b)⟩,
   fun ⟨ha, hb⟩ => Authority.le_meet ha hb⟩

/-- With reference-free defaults, every reference of the resolved configuration comes from the profile or the
    override (`G-ret-1`, `TF-15`). -/
theorem resolveCfg_refs_of_defaults_nil {dflt cProf cOv : Option Value} {v : Value} {o : ObjectId}
    (hd : ∀ w, dflt = some w → w.refs = []) (h : resolveCfg dflt cProf cOv = some v) (ho : o ∈ v.refs) :
    (∃ w, cProf = some w ∧ o ∈ w.refs) ∨ (∃ w, cOv = some w ∧ o ∈ w.refs) := by
  rcases resolveCfg_refs h ho with ⟨w, hw, hwo⟩ | h2
  · rw [hd w hw] at hwo; cases hwo
  · exact h2

namespace LinkSpec

theorem childLookup_mem : ∀ {ch : List (DepName × LinkSpec)} {d : DepName} {l : LinkSpec},
    childLookup ch d = some l → (d, l) ∈ ch
  | [], _, _, h => by simp [childLookup] at h
  | (d', l') :: rest, d, l, h => by
    simp only [childLookup] at h
    split at h
    · cases h; rename_i hd; subst hd; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (childLookup_mem h)

theorem refsChild_mem : ∀ {ch : List (DepName × LinkSpec)} {d : DepName} {l : LinkSpec} {o : ObjectId},
    (d, l) ∈ ch → o ∈ l.refs → o ∈ refsChild ch
  | [], _, _, _, h, _ => by cases h
  | (d', l') :: rest, d, l, o, h, ho => by
    simp only [refsChild, List.mem_append]
    rcases List.mem_cons.mp h with he | hm
    · cases he; exact Or.inl ho
    · exact Or.inr (refsChild_mem hm ho)

/-- Config values prescribed by `λ` are among `λ`'s structural references. -/
theorem cfgOf_refs : ∀ {lam : LinkSpec} {d : DepName} {v : Value} {o : ObjectId},
    lam.cfgOf d = some v → o ∈ v.refs → o ∈ lam.refs
  | .spec _ _ cf _ ch, d, v, o, h, ho => by
    simp only [cfgOf] at h
    simp only [refs, List.mem_append]
    exact Or.inl (refsFields_mem.mpr ⟨(d, v), fieldGet_mem h, ho⟩)
  | .both a b, d, v, o, h, ho => by
    simp only [cfgOf] at h
    simp only [refs, List.mem_append]
    rcases mergeOpt_refs h ho with ⟨va, hva, hoa⟩ | ⟨vb, hvb, hob⟩
    · exact Or.inl (cfgOf_refs hva hoa)
    · exact Or.inr (cfgOf_refs hvb hob)
  | .top, _, _, _, h, _ => by simp [cfgOf] at h

/-- Child propagation rules prescribed by `λ` only reference objects `λ` references. -/
theorem childOf_refs : ∀ {lam : LinkSpec} {d : DepName} {o : ObjectId},
    o ∈ (lam.childOf d).refs → o ∈ lam.refs
  | .spec _ _ cf _ ch, d, o, ho => by
    simp only [childOf] at ho
    simp only [refs, List.mem_append]
    cases hl : childLookup ch d with
    | none => rw [hl] at ho; simp [refs] at ho
    | some l => rw [hl] at ho; exact Or.inr (refsChild_mem (childLookup_mem hl) ho)
  | .both a b, d, o, ho => by
    simp only [childOf, refs, List.mem_append] at ho ⊢
    rcases ho with h | h
    · exact Or.inl (childOf_refs h)
    · exact Or.inr (childOf_refs h)
  | .top, _, _, ho => by simp [childOf, refs] at ho

end LinkSpec

/-- A binding satisfying `λ` holds only references `λ` holds (`cfgOverride` and `childLink`, `D1.1` §4). -/
theorem LinkSpec.Admits_refs {lam : LinkSpec} {b : FrozenBinding} (h : lam.Admits b) {o : ObjectId} :
    ((∃ v, b.cfgOv = some v ∧ o ∈ v.refs) ∨ o ∈ b.childLink.refs) → o ∈ lam.refs := by
  rintro (⟨v, hv, ho⟩ | ho)
  · rw [h.2.2.2.1] at hv; exact LinkSpec.cfgOf_refs hv ho
  · rw [h.2.2.2.2] at ho; exact LinkSpec.childOf_refs ho

/-! ### 3. Relational `Link` & `BuildEnv` (`D1.5` §2 & §4, `S18a/b`, `G-link-5`, `G-link-9`, `G-link-10`) -/

/-- A candidate `k` is *feasible* for dependency `(name, cc)` (`D1.5` §2.2 clauses 1–3 under `λ`): in the pool,
    `Published`, eligible and pinned by `λ`, contract-compatible, and its `requires` fit within the ceiling and
    every limit `λ` prescribes. -/
def LinkFeasible {PM : ProviderModel Value} (r : Registry PM) (cands : DefKey → Prop)
    (lam : LinkSpec) (ceil : Authority) (name : DepName) (cc : CallContract) (k : DefKey) : Prop :=
  cands k ∧ r.inCatalogue k ∧ lam.Eligible name k ∧ lam.Pinned name k ∧
  ∃ dt, r.history k = some dt ∧ callContractCompatCheck dt.iface.call cc = true ∧
    ceil.hasCaps dt.iface.requires ∧ lam.CapsFit name dt.iface.requires

/-- Relational `Link(R, d, C, λ, A_ceil, B)` (`D1.5` §2.2, `G-link-4`, `G-link-5`, `G-link-9`, `S18a`):
    1. every binding names a declared dependency and a `Published`, compatible candidate in `C`;
    2. every binding satisfies `b ⊨ λ`, `b.capLimit ⪯ A_ceil`, `requires ⊆ b.capLimit.caps`, and its config
       override has valid references (`D2` §1.3);
    3. cardinality;
    4. `S18a`: a single-target dependency (`max = some 1`) with two distinct feasible candidates under `λ` is
       REJECTED, independently of which bindings are produced (an optional dependency cannot escape by binding
       nothing): only pins in `λ` that leave a unique feasible candidate resolve the ambiguity. -/
def LinkRel {PM : ProviderModel Value} (r : Registry PM) (objs : ObjectId → Option Unit)
    (cands : DefKey → Prop) (lam : LinkSpec)
    (ceil : Authority) (d : Definition PM) (bs : BindingId → Option FrozenBinding) : Prop :=
  (∀ bid b, bs bid = some b →
    cands b.target ∧ r.inCatalogue b.target ∧ lam.Admits b ∧
    b.capLimit.le ceil ∧
    (∀ v, b.cfgOv = some v → ∀ o ∈ v.refs, (objs o).isSome) ∧
    (∀ o ∈ b.childLink.refs, (objs o).isSome) ∧
    ∃ dt, r.history b.target = some dt ∧
      b.capLimit.hasCaps dt.iface.requires ∧
      ∃ cc card, (b.depName, cc, card) ∈ d.iface.deps ∧ callContractCompatCheck dt.iface.call cc = true) ∧
  (∀ name cc card, (name, cc, card) ∈ d.iface.deps →
    ∃ bids : List BindingId,
      bids.Nodup ∧
      (∀ bid, bid ∈ bids ↔ ∃ b, bs bid = some b ∧ b.depName = name) ∧
      card.satisfied bids.length) ∧
  (∀ name cc card, (name, cc, card) ∈ d.iface.deps → card.max = some 1 →
    ¬ ∃ k₁ k₂, k₁ ≠ k₂ ∧ LinkFeasible r cands lam ceil name cc k₁ ∧ LinkFeasible r cands lam ceil name cc k₂)

/-- Linking soundness (`G-link-5`, `G-link-3`): any `LinkRel` output is a valid `ValidFrozenBindings`! -/
theorem linkRel_implies_validFrozenBindings {PM : ProviderModel Value} {r : Registry PM}
    {objs : ObjectId → Option Unit} {cands : DefKey → Prop} {lam : LinkSpec} {ceil : Authority}
    {d : Definition PM} {bs : BindingId → Option FrozenBinding}
    (hl : LinkRel r objs cands lam ceil d bs) : ValidFrozenBindings r d bs := by
  refine ⟨?_, hl.2.1⟩
  intro bid b hb
  rcases hl.1 bid b hb with ⟨_, hpub, _, _, _, _, dt, hdt, _, cc, card, hdep, hchk⟩
  exact ⟨dt, .published, hdt, hpub, by decide, cc, card, hdep, callContractCompatCheck_sound hchk⟩

/-- Relational `BuildEnv` (`D1.5` §4, `D2` §4.3–§4.5, `G-sec-1`, `G-sec-2`, `G-link-9`, `G-link-10`):
    Produces `((p_y, s_y, c_{y,0}), (F_y, A_y))` atomically for a target key `k_y` under:
    - parent ceiling `A_parent`, scope ceiling `A_scope`, binding limit `A_binding`, requested `A_req`,
    - candidate set `cands ⊆ Catalogue(R)` for new child bindings and LinkSpec `λ_y`,
    - profile `c_prof` and override `c_ov`, resolved as `cfg_y := merge(defaults, c_prof, c_ov)`,
    - `A_y := A_parent ∧ A_scope ∧ A_binding ∧ A_req` (guaranteed `A_y ⪯ A_parent`!),
    - `A_y.hasCaps d.iface.requires`,
    - `Map(cfg_y) ⊨ schema` (absent = empty record), `ValidRetainedRefs(cfg_y)`, pure `H.initCtx d cfg_y = some c0`,
    - `B_y` linked by `Link(R, d, C_y, λ_y, A_y, B_y)`; `childLink_y := λ_y` frozen. -/
structure BuildEnvRes {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (r : Registry PM) (objs : ObjectId → Option Unit)
    (k_y : DefKey) (scope : ScopeId)
    (A_parent A_scope A_binding A_req : Authority)
    (cands : DefKey → Prop) (lam : LinkSpec) (cProf cOv : Option Value)
    (bChild : Binding Value PM) (eChild : ExecEnv) : Prop where
  def_exists  : ∃ d st, r.history k_y = some d ∧ r.status k_y = some st ∧ st ≠ .retired ∧
                  bChild.kind = d.impl.kind ∧ HEq bChild.spec d.impl.spec ∧
                  eChild.frozen.cfg = resolveCfg d.iface.config.defaults cProf cOv ∧
                  ValModels (cfgValue eChild.frozen.cfg) d.iface.config.schema ∧
                  (∀ v, eChild.frozen.cfg = some v → ∀ o ∈ v.refs, (objs o).isSome) ∧
                  (∃ c0, H.initCtx d eChild.frozen.cfg = some c0 ∧ HEq bChild.ctx c0) ∧
                  LinkRel r objs cands lam eChild.ceiling d eChild.frozen.bindings ∧
                  (∀ o ∈ lam.refs, (objs o).isSome) ∧
                  eChild.ceiling.hasCaps d.iface.requires
  key_eq      : eChild.frozen.key = k_y
  scope_eq    : eChild.frozen.scope = scope
  link_eq     : eChild.frozen.childLink = lam
  cands_sub   : ∀ k, eChild.frozen.childCandidates k → cands k ∧ r.inCatalogue k ∧ (r.history k).isSome
  ceil_eq     : eChild.ceiling = ((A_parent.meet A_scope).meet A_binding).meet A_req

/-- `G-sec-1` / `G-sec-2` / `G-link-10`: `BuildEnv` ALWAYS attenuates `A_child ⪯ A_parent`,
    `A_child ⪯ A_scope`, `A_child ⪯ A_binding`, and `A_child ⪯ A_req`! -/
theorem buildEnv_attenuates {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {r : Registry PM} {objs : ObjectId → Option Unit}
    {k_y : DefKey} {scope : ScopeId}
    {A_parent A_scope A_binding A_req : Authority}
    {cands : DefKey → Prop} {lam : LinkSpec} {cProf cOv : Option Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H r objs k_y scope A_parent A_scope A_binding A_req cands lam cProf cOv bChild eChild) :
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
