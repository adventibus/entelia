module

public import Entelia.Kernel.Safety

/-!
  Entelia 0.0.2 — Phase C Group 1: Registry, Immutable Definition Identity & Sound Executable
  Schema Compatibility (`Entelia.Core.Registry`, `D1.4`, `D1.1` §3).

  Reuses `Entelia.Kernel.{Value, Schema, ValModels, SubSchema, ProviderModel, ProviderKind}`
  without modifying any Kernel module.
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Kernel

/-! ### 1. Decidable Structural Equality on Canonical `Value` -/

mutual
  def valueEq : Value → Value → Bool
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .num a, .num b => a == b
    | .str a, .str b => a == b
    | .ref a, .ref b => a == b
    | .list xs, .list ys => valueListEq xs ys
    | .record fs, .record gs => valueFieldsEq fs gs
    | _, _ => false

  def valueListEq : List Value → List Value → Bool
    | [], [] => true
    | x :: xs, y :: ys => valueEq x y && valueListEq xs ys
    | _, _ => false

  def valueFieldsEq : List (String × Value) → List (String × Value) → Bool
    | [], [] => true
    | (k1, v1) :: fs, (k2, v2) :: gs => k1 == k2 && valueEq v1 v2 && valueFieldsEq fs gs
    | _, _ => false
end

mutual
  theorem valueEq_iff (a b : Value) : valueEq a b = true ↔ a = b := by
    cases a <;> cases b <;> simp [valueEq]
    · exact valueListEq_iff _ _
    · exact valueFieldsEq_iff _ _

  theorem valueListEq_iff (xs ys : List Value) : valueListEq xs ys = true ↔ xs = ys := by
    cases xs with
    | nil => cases ys <;> simp [valueListEq]
    | cons x xs =>
      cases ys with
      | nil => simp [valueListEq]
      | cons y ys =>
        simp [valueListEq, valueEq_iff, valueListEq_iff]

  theorem valueFieldsEq_iff (fs gs : List (String × Value)) :
      valueFieldsEq fs gs = true ↔ fs = gs := by
    cases fs with
    | nil => cases gs <;> simp [valueFieldsEq]
    | cons kv1 fs =>
      cases gs with
      | nil => simp [valueFieldsEq]
      | cons kv2 gs =>
        cases kv1; cases kv2
        simp [valueFieldsEq, valueEq_iff, valueFieldsEq_iff]
end

instance : DecidableEq Value := fun a b =>
  if h : valueEq a b = true then isTrue ((valueEq_iff a b).mp h)
  else isFalse (fun heq => h ((valueEq_iff a b).mpr heq))

/-! ### 2. Sound Executable Schema Compatibility Checker (`D1.1` §3, `D1.5` §2, `G-link-3`) -/

mutual
  /-- Decidable check `valModelsCheck v t` for `ValModels v t`. -/
  def valModelsCheck : Value → Schema → Bool
    | _, .tAny => true
    | .null, .tNull => true
    | .bool _, .tBool => true
    | .num _, .tNum => true
    | .str _, .tStr => true
    | .ref _, .tRef => true
    | .list xs, .tList s => valModelsListCheck xs s
    | v, .tUnion alts => valModelsAnyCheck v alts
    | v, .tLit w _ => valueEq v w
    | _, _ => false

  def valModelsListCheck : List Value → Schema → Bool
    | [], _ => true
    | x :: xs, s => valModelsCheck x s && valModelsListCheck xs s

  def valModelsAnyCheck : Value → List Schema → Bool
    | _, [] => false
    | v, s :: ss => valModelsCheck v s || valModelsAnyCheck v ss
end

mutual
  theorem valModelsCheck_iff (v : Value) (s : Schema) :
      valModelsCheck v s = true ↔ ValModels v s := by
    cases s with
    | tAny => cases v <;> simp [valModelsCheck, ValModels]
    | tNull => cases v <;> simp [valModelsCheck, ValModels]
    | tBool => cases v <;> simp [valModelsCheck, ValModels]
    | tNum => cases v <;> simp [valModelsCheck, ValModels]
    | tStr => cases v <;> simp [valModelsCheck, ValModels]
    | tRef => cases v <;> simp [valModelsCheck, ValModels]
    | tList e =>
      cases v <;> simp [valModelsCheck, ValModels]
      exact valModelsListCheck_iff _ e
    | tUnion alts =>
      have ih := valModelsAnyCheck_iff v alts
      cases v <;> simp [valModelsCheck, ValModels, ih]
    | tLit w _ =>
      cases v <;> simp [valModelsCheck, ValModels, valueEq_iff]
  termination_by sizeOf s + sizeOf v

  theorem valModelsListCheck_iff (xs : List Value) (s : Schema) :
      valModelsListCheck xs s = true ↔ ValModelsList xs s := by
    cases xs with
    | nil => simp [valModelsListCheck, ValModelsList]
    | cons x xs =>
      have ih1 := valModelsCheck_iff x s
      have ih2 := valModelsListCheck_iff xs s
      simp [valModelsListCheck, ValModelsList, ih1, ih2]
  termination_by sizeOf s + sizeOf xs

  theorem valModelsAnyCheck_iff (v : Value) (ss : List Schema) :
      valModelsAnyCheck v ss = true ↔ ValModelsAny v ss := by
    cases ss with
    | nil => simp [valModelsAnyCheck, ValModelsAny]
    | cons s ss =>
      have ih1 := valModelsCheck_iff v s
      have ih2 := valModelsAnyCheck_iff v ss
      simp [valModelsAnyCheck, ValModelsAny, ih1, ih2]
  termination_by sizeOf ss + sizeOf v
end

mutual
  /-- Executable syntactic subtyping checker `s ≤_check t` (`D1.1` §3.2, `D1.5` §2). -/
  def subSchemaCheck : Schema → Schema → Bool
    | _, .tAny => true
    | .tUnion alts, t => subSchemaAllLeft alts t
    | .tLit v _, t => valModelsCheck v t
    | s, .tUnion alts => subSchemaAnyRight s alts
    | .tNull, .tNull => true
    | .tBool, .tBool => true
    | .tNum, .tNum => true
    | .tStr, .tStr => true
    | .tRef, .tRef => true
    | .tList a, .tList b => subSchemaCheck a b
    | _, _ => false

  def subSchemaAllLeft : List Schema → Schema → Bool
    | [], _ => true
    | s :: ss, t => subSchemaCheck s t && subSchemaAllLeft ss t

  def subSchemaAnyRight : Schema → List Schema → Bool
    | _, [] => false
    | s, t :: ts => subSchemaCheck s t || subSchemaAnyRight s ts
end

private theorem valModels_tAny (v : Value) : ValModels v .tAny := by
  cases v <;> simp [ValModels]

private theorem valModels_tUnion_of_mem {v : Value} {alts : List Schema}
    (h : ValModelsAny v alts) : ValModels v (.tUnion alts) := by
  cases v <;> simp [ValModels, h]

private theorem valModelsAny_of_tUnion {v : Value} {alts : List Schema}
    (h : ValModels v (.tUnion alts)) : ValModelsAny v alts := by
  cases v <;> simpa [ValModels] using h

private theorem valModels_tLit_eq {v w : Value} {hn : w.refs = []}
    (h : ValModels v (.tLit w hn)) : v = w := by
  cases v <;> simpa [ValModels] using h

mutual
  /-- **Soundness of Executable Schema Compatibility Checker (`D1.1` §3.2, `D1.5` §2, `G-link-3`)**:
      `subSchemaCheck s t = true → SubSchema s t` (i.e. `∀ v, ValModels v s → ValModels v t`). -/
  theorem subSchemaCheck_sound (s t : Schema) :
      subSchemaCheck s t = true → SubSchema s t := by
    cases s with
    | tUnion alts =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | _ =>
        intro h v hv
        simp only [subSchemaCheck] at h
        exact subSchemaAllLeft_sound alts _ h v (valModelsAny_of_tUnion hv)
    | tLit w hn =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | _ =>
        intro h v hv
        simp only [subSchemaCheck] at h
        have heq : v = w := valModels_tLit_eq hv
        subst heq
        exact (valModelsCheck_iff v _).mp h
    | tAny =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | tUnion alts =>
        intro h v hv; unfold subSchemaCheck at h
        exact valModels_tUnion_of_mem (subSchemaAnyRight_sound .tAny alts h v hv)
      | _ => intro h; simp [subSchemaCheck] at h
    | tNull =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | tNull => intro _ v hv; exact hv
      | tUnion alts =>
        intro h v hv; unfold subSchemaCheck at h
        exact valModels_tUnion_of_mem (subSchemaAnyRight_sound .tNull alts h v hv)
      | _ => intro h; simp [subSchemaCheck] at h
    | tBool =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | tBool => intro _ v hv; exact hv
      | tUnion alts =>
        intro h v hv; unfold subSchemaCheck at h
        exact valModels_tUnion_of_mem (subSchemaAnyRight_sound .tBool alts h v hv)
      | _ => intro h; simp [subSchemaCheck] at h
    | tNum =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | tNum => intro _ v hv; exact hv
      | tUnion alts =>
        intro h v hv; unfold subSchemaCheck at h
        exact valModels_tUnion_of_mem (subSchemaAnyRight_sound .tNum alts h v hv)
      | _ => intro h; simp [subSchemaCheck] at h
    | tStr =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | tStr => intro _ v hv; exact hv
      | tUnion alts =>
        intro h v hv; unfold subSchemaCheck at h
        exact valModels_tUnion_of_mem (subSchemaAnyRight_sound .tStr alts h v hv)
      | _ => intro h; simp [subSchemaCheck] at h
    | tRef =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | tRef => intro _ v hv; exact hv
      | tUnion alts =>
        intro h v hv; unfold subSchemaCheck at h
        exact valModels_tUnion_of_mem (subSchemaAnyRight_sound .tRef alts h v hv)
      | _ => intro h; simp [subSchemaCheck] at h
    | tList a =>
      cases t with
      | tAny => intro _ v _; exact valModels_tAny v
      | tList b =>
        intro h v hv
        simp only [subSchemaCheck] at h
        cases v with
        | list xs =>
          have ih := subSchemaCheck_sound a b h
          simp only [ValModels] at hv ⊢
          induction xs with
          | nil => simp [ValModelsList]
          | cons y ys ihxs =>
            simp only [ValModelsList] at hv ⊢
            exact ⟨ih y hv.1, ihxs hv.2⟩
        | _ => simp [ValModels] at hv
      | tUnion alts =>
        intro h v hv; unfold subSchemaCheck at h
        exact valModels_tUnion_of_mem (subSchemaAnyRight_sound (.tList a) alts h v hv)
      | _ => intro h; simp [subSchemaCheck] at h
  termination_by sizeOf s + sizeOf t

  theorem subSchemaAllLeft_sound (ss : List Schema) (t : Schema) :
      subSchemaAllLeft ss t = true → ∀ v, ValModelsAny v ss → ValModels v t := by
    cases ss with
    | nil => intro _ v hv; simp [ValModelsAny] at hv
    | cons s ss =>
      simp only [subSchemaAllLeft, Bool.and_eq_true, ValModelsAny]
      rintro ⟨h1, h2⟩ v (hv1 | hv2)
      · exact subSchemaCheck_sound s t h1 v hv1
      · exact subSchemaAllLeft_sound ss t h2 v hv2
  termination_by sizeOf ss + sizeOf t

  theorem subSchemaAnyRight_sound (s : Schema) (ts : List Schema) :
      subSchemaAnyRight s ts = true → ∀ v, ValModels v s → ValModelsAny v ts := by
    cases ts with
    | nil => intro h; simp [subSchemaAnyRight] at h
    | cons t ts =>
      simp only [subSchemaAnyRight, Bool.or_eq_true, ValModelsAny]
      intro h v hv
      rcases h with h1 | h2
      · exact Or.inl (subSchemaCheck_sound s t h1 v hv)
      · exact Or.inr (subSchemaAnyRight_sound s ts h2 v hv)
  termination_by sizeOf s + sizeOf ts
end

/-! ### 3. Core Identifiers, Contracts, Uniform `Interface`, `Definition` & `Registry` (`D1.4`) -/

abbrev DefKey    := String
abbrev DepName   := String
abbrev CapId     := String
abbrev ImplId    := String
abbrev ScopeId   := String
abbrev BindingId := String
abbrev ActorId   := String
abbrev WorkerId  := String
abbrev ReqId     := String

/-- Effect repeatability class (`D1.3` §2, `D1.6` §2, `D2` §6.4). -/
inductive Repeatability where
  | repeatable
  | nonRepeatable
  deriving DecidableEq, Repr

/-- Call contract `(in, out)` (`D1.4` §1.1). -/
structure CallContract where
  inSchema  : Schema
  outSchema : Schema

/-- Contravariant input / covariant output call-contract compatibility (`D1.5` §2, `G-link-3`). -/
def CallContractCompat (provided required : CallContract) : Prop :=
  SubSchema required.inSchema provided.inSchema ∧
  SubSchema provided.outSchema required.outSchema

def callContractCompatCheck (provided required : CallContract) : Bool :=
  subSchemaCheck required.inSchema provided.inSchema &&
  subSchemaCheck provided.outSchema required.outSchema

theorem callContractCompatCheck_sound {p r : CallContract}
    (h : callContractCompatCheck p r = true) : CallContractCompat p r := by
  simp only [callContractCompatCheck, Bool.and_eq_true] at h
  exact ⟨subSchemaCheck_sound _ _ h.1, subSchemaCheck_sound _ _ h.2⟩

/-- Dependency cardinality `(min, max?)` (`D1.4` §1.2, `S11c`, `G-link-4`). -/
structure Cardinality where
  min : Nat
  max : Option Nat
  deriving DecidableEq, Repr

def Cardinality.satisfied (c : Cardinality) (count : Nat) : Prop :=
  c.min ≤ count ∧ match c.max with | none => True | some m => count ≤ m

/-- Config contract with ref-free defaults (`D1.4` §1.1, `G-reg-4`). -/
structure ConfigContract where
  schema   : Schema
  defaults : Option Value

def ConfigContract.WellFormed (cc : ConfigContract) : Prop :=
  ∀ v, cc.defaults = some v → ValModels v cc.schema ∧ v.refs = []

/-- Uniform caller-facing `Interface` across all Provider kinds (`D1.4` §1, `G-reg-17`). -/
structure Interface where
  call          : CallContract
  config        : ConfigContract
  deps          : List (DepName × CallContract × Cardinality)
  requires      : List CapId
  requiresRec   : List CapId
  repeatability : Repeatability

/-- Provider-specific Implementation carrier (`D1.4` §2). -/
structure Implementation (PM : ProviderModel Value) where
  kind   : ProviderKind
  spec   : PM.Spec kind
  implId : ImplId

/-- Canonical Definition: `Interface × Implementation` (`D1.4` §2.3, `S11a`, `G-reg-5`).
    Canonical equality `d₁ = d₂` covers BOTH `iface` and `(kind, spec, implId)`. -/
structure Definition (PM : ProviderModel Value) where
  iface : Interface
  impl  : Implementation PM

/-- External effect repeatability policy (`D1.6` §2, `G-disp-14`, `TF-6`). -/
inductive EffectPolicy where
  | repeatable
  | nonRepeatable
  deriving DecidableEq, Repr

/-- Core Provider validation hooks extending `ProviderModel Value` with Registry & Ref extraction. -/
structure CoreProviderHooks (PM : ProviderModel Value) where
  /-- Well-formedness & Provider-side consistency (`Register_p` + `Consistent_p`, `D1.4` §3, `G-reg-4`).
      Enforces `Interface.call` agreement with `PM.InContract`/`PM.OutContract` and zero `Ref(O)` in spec. -/
  DefValid    : Definition PM → Prop
  /-- Every well-formed Definition's `PM.InContract` matches `iface.call.inSchema`. -/
  in_agree    : ∀ d, DefValid d → ∀ v, PM.InContract d.impl.kind d.impl.spec (some v) ↔ ValModels v d.iface.call.inSchema
  /-- Every well-formed Definition's `PM.OutContract` matches `iface.call.outSchema` (incl. `None` ↔ `Null`). -/
  out_agree   : ∀ d, DefValid d → ∀ ov, PM.OutContract d.impl.kind d.impl.spec ov ↔
                  match ov with | none => ValModels .null d.iface.call.outSchema | some v => ValModels v d.iface.call.outSchema
  /-- Structural `ObjectId` references held inside a live Provider context `c`. -/
  ctxRefs     : ∀ p, PM.Ctx p → List ObjectId
  /-- Pure deterministic `Init_s(cfg)` producing a valid initial context (with no unretained refs). -/
  initCtx     : ∀ (d : Definition PM), Option Value → Option (PM.Ctx d.impl.kind)
  init_valid  : ∀ d cfg c0, DefValid d → initCtx d cfg = some c0 → PM.CtxValid d.impl.kind d.impl.spec c0
  /-- `Init_s(cfg)` introduces no fresh `ObjectId` refs outside `cfg` (`G-exec-21`, `G-ret-1`). -/
  init_refs   : ∀ d cfg c0 o, DefValid d → initCtx d cfg = some c0 → o ∈ ctxRefs d.impl.kind c0 →
                  ∃ v, cfg = some v ∧ o ∈ v.refs
  /-- Declared repeatability policy for external dispatch uncertainty (`G-disp-14`). -/
  effectPolicy : Definition PM → EffectPolicy
  /-- Recovery/cleanup required capabilities `requires_rec(x)` for `AssignWorker` (`G-disp-2`, `G-d2-7`). -/
  requiresRec  : Definition PM → CapId → Prop

/-- Registry publication status (`D1.4` §4.1, `S2b`, strictly monotonic). -/
inductive RegStatus where
  | registered
  | published
  | deprecated
  | retired
  deriving DecidableEq, Repr

/-- Monotonic publication lifecycle order (`Registered → Published → Deprecated → Retired`,
    or `Registered → Retired`). -/
def RegStatus.le : RegStatus → RegStatus → Prop
  | .registered, _ => True
  | .published, .published => True
  | .published, .deprecated => True
  | .published, .retired => True
  | .deprecated, .deprecated => True
  | .deprecated, .retired => True
  | .retired, .retired => True
  | _, _ => False

theorem RegStatus.le_refl (s : RegStatus) : s.le s := by cases s <;> trivial

theorem RegStatus.le_trans {a b c : RegStatus} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp_all [RegStatus.le]

/-- Global Definition Registry `ℛ = (History, Status)` (`D1.4` §4, `G-reg-1`–`G-reg-16`). -/
structure Registry (PM : ProviderModel Value) where
  history : DefKey → Option (Definition PM)
  status  : DefKey → Option RegStatus

def Registry.init (PM : ProviderModel Value) : Registry PM where
  history := fun _ => none
  status  := fun _ => none

/-- Derived Publication Catalogue: `{ k | Status(k) = Published }` (`D1.4` §4.1). -/
def Registry.inCatalogue {PM : ProviderModel Value} (r : Registry PM) (k : DefKey) : Prop :=
  r.status k = some .published

/-- Registry structural validity (`D1.4` §4.2, `G-reg-1`, `G-reg-4`, `G-reg-15`). -/
structure ValidRegistry {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (r : Registry PM) : Prop where
  dom_eq     : ∀ k, (r.history k).isSome ↔ (r.status k).isSome
  def_valid  : ∀ k d, r.history k = some d → H.DefValid d ∧ d.iface.config.WellFormed

theorem validRegistry_init {PM : ProviderModel Value} (H : CoreProviderHooks PM) :
    ValidRegistry H (Registry.init PM) where
  dom_eq    := fun _ => by simp [Registry.init]
  def_valid := fun _ _ h => by cases h

/-- `G-reg-17`: Uniform caller interface — `Definition.iface` has one uniform type `Interface`
    independent of `d.impl.kind : ProviderKind`. -/
theorem uniform_caller_interface {PM : ProviderModel Value} (d : Definition PM) :
    ∃ (iface : Interface), d.iface = iface := ⟨d.iface, rfl⟩

/-! ### Registry lookup lemmas (Phase C.1) -/

/-- A catalogued (`Published`) key has a registered definition under `ValidRegistry`. -/
theorem ValidRegistry.history_of_catalogue {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {r : Registry PM} (hv : ValidRegistry H r) {k : DefKey} (hk : r.inCatalogue k) :
    ∃ d, r.history k = some d := by
  have hs : (r.status k).isSome := by rw [hk]; rfl
  exact Option.isSome_iff_exists.mp ((hv.dom_eq k).mpr hs)

/-- A key with a status has a registered definition under `ValidRegistry`. -/
theorem ValidRegistry.history_of_status {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {r : Registry PM} (hv : ValidRegistry H r) {k : DefKey} {st : RegStatus} (hk : r.status k = some st) :
    ∃ d, r.history k = some d := by
  have hs : (r.status k).isSome := by rw [hk]; rfl
  exact Option.isSome_iff_exists.mp ((hv.dom_eq k).mpr hs)

/-- Registered definitions have reference-free config defaults (`TF-15`). -/
theorem ValidRegistry.defaults_refs_nil {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {r : Registry PM} (hv : ValidRegistry H r) {k : DefKey} {d : Definition PM} (hd : r.history k = some d) :
    ∀ v, d.iface.config.defaults = some v → v.refs = [] :=
  fun v hv' => ((hv.def_valid k d hd).2 v hv').2

/-! ### Contract transfer lemmas (moved from `Core.Theorems`, Phase C.1) -/

/-- Bridge helper: `HEq` of specs under equal kinds transfers `PM.OutContract`. -/
theorem outContract_heq {PM : ProviderModel Value} {k₁ k₂ : ProviderKind}
    {s₁ : PM.Spec k₁} {s₂ : PM.Spec k₂} (hk : k₁ = k₂) (hs : HEq s₁ s₂) (ov : Option Value) :
    PM.OutContract k₁ s₁ ov ↔ PM.OutContract k₂ s₂ ov := by
  subst hk; cases hs; rfl

/-- Bridge helper: `HEq` of specs under equal kinds transfers `PM.InContract`. -/
theorem inContract_heq {PM : ProviderModel Value} {k₁ k₂ : ProviderKind}
    {s₁ : PM.Spec k₁} {s₂ : PM.Spec k₂} (hk : k₁ = k₂) (hs : HEq s₁ s₂) (ov : Option Value) :
    PM.InContract k₁ s₁ ov ↔ PM.InContract k₂ s₂ ov := by
  subst hk; cases hs; rfl

/-- Bridge helper: `subSchemaCheck` + `H.out_agree` implies `PM.OutContract` inclusion (`G-d2-5`). -/
theorem outContract_sub_of_subSchemaCheck {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {dx dy : Definition PM} (hdx : H.DefValid dx) (hdy : H.DefValid dy)
    (hsub : subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true)
    (ov : Option Value) :
    PM.OutContract dy.impl.kind dy.impl.spec ov → PM.OutContract dx.impl.kind dx.impl.spec ov := by
  intro ho
  rw [H.out_agree dy hdy ov] at ho
  rw [H.out_agree dx hdx ov]
  have hs := subSchemaCheck_sound _ _ hsub
  cases ov with
  | none => exact hs .null ho
  | some v => exact hs v ho

end Entelia.Core
