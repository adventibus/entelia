module

public import Entelia.Core.Composition

/-!
  Entelia 0.0.2 — Phase C Group 3: Opaque Objects, Lossless Canonical Encodings,
  Receipts (`S3-b` Option A), Structural Retention Roots (`Roots_L`/`Roots_P`/`Roots_J`),
  and `ValidRetainedRefs` (`Entelia.Core.Objects`, `D1.6` Part I, `D2` §1.0 & §1.3).
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Kernel

/-! ### 1. Opaque Object Metadata, Store Maps & Pins (`D1.6` §1, `G-data-6`, `G-data-10`) -/

/-- Opaque Engine-visible object metadata (`G-data-6`: raw bytes live exclusively in `Ω`). -/
structure ObjMeta where
  mediaType : String
  byteLen   : Nat
  deriving DecidableEq, Repr

abbrev Objects    := ObjectId → Option ObjMeta
abbrev AllocatedO := ObjectId → Prop
abbrev Pins       := ObjectId → Prop

/-! ### 2. Canonical Lossless Reply Domain & Encodings (`D2` §1.0, `S9a`) -/

/-- Exact 8-constructor normative refusal reasons (`D2` §1.0). -/
inductive RefusalReason where
  | unauthenticated
  | forbidden
  | stale
  | invalid
  | unknown
  | conflict
  | in_use
  | not_assignable
  deriving DecidableEq, Repr

/-- Normative Engine reply (`D2` §1.0): `Refused` carries ZERO `Value` / `Ref(O)`. -/
inductive Reply where
  | accepted (val : Option Value)
  | refused  (reason : RefusalReason)
  deriving DecidableEq, Repr

/-- Lossless canonical Value encodings (never lossy binary64 `Num` for unbounded IDs/Nats). -/
def encNat (n : Nat) : Value := .str (toString n)

def encExecId (x : ExecId) : Value := .list (x.map encNat)

def encIxId (i : IxId) : Value :=
  .record [("owner", encExecId i.owner), ("n", encNat i.n)]

def encDefKey (k : DefKey) : Value := .str k

def encScopeId (s : ScopeId) : Value := .str s

def encOutcome : Outcome → Value
  | .ok        => .str "ok"
  | .failed    => .str "failed"
  | .cancelled => .str "cancelled"
  | .rejected  => .str "rejected"

def encResult (r : Result Value) : Value :=
  .record [("outcome", encOutcome r.1), ("val", r.2.getD .null)]

def encCreateRoot (y : ExecId) (i : IxId) : Value :=
  .record [("exec", encExecId y), ("interaction", encIxId i)]

theorem encNat_refs (n : Nat) : (encNat n).refs = [] := by
  simp [encNat, Value.refs]

theorem encExecId_refs (x : ExecId) : (encExecId x).refs = [] := by
  simp only [encExecId, Value.refs]
  induction x with
  | nil => simp [Value.refsList]
  | cons a as ih => simp [Value.refsList, encNat_refs, ih]

theorem encIxId_refs (i : IxId) : (encIxId i).refs = [] := by
  simp [encIxId, Value.refs, Value.refsFields, encExecId_refs, encNat_refs]

theorem encDefKey_refs (k : DefKey) : (encDefKey k).refs = [] := by
  simp [encDefKey, Value.refs]

theorem encScopeId_refs (s : ScopeId) : (encScopeId s).refs = [] := by
  simp [encScopeId, Value.refs]

theorem encCreateRoot_refs (y : ExecId) (i : IxId) : (encCreateRoot y i).refs = [] := by
  simp [encCreateRoot, Value.refs, Value.refsFields, encExecId_refs, encIxId_refs]

theorem encOutcome_refs (o : Outcome) : (encOutcome o).refs = [] := by
  cases o <;> simp [encOutcome, Value.refs]

theorem encResult_refs_sub (r : Result Value) :
    ∀ o ∈ (encResult r).refs, ∃ v, r.2 = some v ∧ o ∈ v.refs := by
  intro o ho
  simp only [encResult, Value.refs, Value.refsFields, encOutcome_refs, List.nil_append,
             List.append_nil] at ho
  cases hr : r.2 with
  | none => simp [hr, Value.refs] at ho
  | some v => simp [hr] at ho; exact ⟨v, rfl, ho⟩

/-! ### 3. Permanent Receipts & Derived `CommittedKeys` (`D1.6` §3, `S3`, `S3-b` Option A) -/

/-- Request idempotency key (`(actor, reqId)` or `(worker, reqId)`). -/
structure RequestKey where
  caller : String
  reqId  : ReqId
  deriving DecidableEq, Repr

/-- Receipt entry parameterized by canonical request content type `C`. -/
structure ReceiptEntry (C : Type) where
  content : C
  reply   : Reply

abbrev Receipts (C : Type) := RequestKey → Option (ReceiptEntry C)

/-- Derived `CommittedKeys := dom(Receipts)` (`S3`, zero independent key history!). -/
def CommittedKeys {C : Type} (rc : Receipts C) (k : RequestKey) : Prop :=
  (rc k).isSome

/-! ### 4. Structural Reference Extraction & Retention (`D1.1` §4, `D1.6` §1, `D2` §1.3) -/

def optValRefs : Option Value → List ObjectId
  | none   => []
  | some v => v.refs

def eventRefs : Event Value → List ObjectId
  | .msgEv _ _ body   => optValRefs body
  | .obsEv _ _ _ body => optValRefs body
  | .compEv _ _       => []

def phaseRefs : Phase Value → List ObjectId
  | .open_ _ obs      => optValRefs obs
  | .pending r obs    => optValRefs r.2 ++ optValRefs obs
  | .ready r          => optValRefs r.2
  | .finished         => []

/-- `ValidRetainedRefs(Objects, v)` (`D2` §1.3, `TF-23`): every `Ref(o)` in `v` exists in `dom(Objects)`. -/
def ValidRetainedRefs (objs : Objects) (v : Value) : Prop :=
  ∀ o ∈ v.refs, (objs o).isSome

def ValidOptRetainedRefs (objs : Objects) (ov : Option Value) : Prop :=
  ∀ v, ov = some v → ValidRetainedRefs objs v

theorem validRetainedRefs_nil (objs : Objects) {v : Value} (h : v.refs = []) :
    ValidRetainedRefs objs v := by
  intro o ho; rw [h] at ho; cases ho

/-- Every `ObjectId` held by the durable values of a frozen environment `F_x` (`D1.5` §3.2, `D1.1` §4): the resolved
    config `cfg_x`, each frozen binding's `cfgOverride` and `childLink`, and the frozen `childLink_x`. -/
def FrozenRefs (f : FrozenEnv) (o : ObjectId) : Prop :=
  o ∈ optValRefs f.cfg ∨ o ∈ f.childLink.refs ∨
  ∃ bid b, f.bindings bid = some b ∧ (o ∈ optValRefs b.cfgOv ∨ o ∈ b.childLink.refs)

/-- `Roots_L`: all `ObjectId`s referenced by live execution queues, live interaction phases,
    live Provider contexts `K(x)`, and every durable value of live frozen environments `F_x`
    (`D1.1` §4, `D1.5` §3.2, `D1.6` §1). -/
def RootsLive {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (σE : SigmaE Value PM) (env : EnvMap) (o : ObjectId) : Prop :=
  (∃ x qs e, σE.x.q x = some qs ∧ e ∈ qs ∧ o ∈ eventRefs e) ∨
  (∃ i p, σE.x.ix i = some p ∧ o ∈ phaseRefs p) ∨
  (∃ x b, σE.k x = some b ∧ o ∈ H.ctxRefs b.kind b.ctx) ∨
  (∃ x e, env x = some e ∧ FrozenRefs e.frozen o)

/-- `Roots_J`: ONLY `Ref(o)` inside `Accepted(Some(v))` replies in `Receipts`!
    `ReqContent` and `Refused(reason)` NEVER enter `Roots_J` (`D2` §1.0, `S3-b` Option A, `G-d2-3`). -/
def RootsReceipts {C : Type} (rc : Receipts C) (o : ObjectId) : Prop :=
  ∃ k entry v, rc k = some entry ∧ entry.reply = .accepted (some v) ∧ o ∈ v.refs

/-- Total structural retention predicate `Retained(Σ) = Roots_L ∪ Pins ∪ Roots_J` (`S4`, `D1.6` §1). -/
def Retained {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    (σE : SigmaE Value PM) (env : EnvMap) (pins : Pins) (rc : Receipts C)
    (o : ObjectId) : Prop :=
  RootsLive H σE env o ∨ pins o ∨ RootsReceipts rc o

/-- The empty-record reading of an absent configuration holds no references. -/
theorem cfgValue_refs (c : Option Value) : (cfgValue c).refs = optValRefs c := by
  cases c <;> rfl

/-- Every reference of a frozen environment's resolved configuration is a `FrozenRefs` root. -/
theorem frozenRefs_of_cfg {f : FrozenEnv} {o : ObjectId} (h : o ∈ optValRefs f.cfg) : FrozenRefs f o :=
  Or.inl h

/-- Retention witness (Gate C): an object referenced by a frozen binding's `cfgOverride` of a live environment
    is structurally `Retained`, so `GCObject` (which requires `¬ Retained`) cannot remove it. -/
theorem frozenBinding_cfg_retained {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    {σE : SigmaE Value PM} {env : EnvMap} {pins : Pins} {rc : Receipts C}
    {x : ExecId} {e : ExecEnv} {bid : BindingId} {b : FrozenBinding} {v : Value} {o : ObjectId}
    (he : env x = some e) (hb : e.frozen.bindings bid = some b) (hv : b.cfgOv = some v) (ho : o ∈ v.refs) :
    Retained H σE env pins rc o :=
  Or.inl (Or.inr (Or.inr (Or.inr ⟨x, e, he, Or.inr (Or.inr ⟨bid, b, hb, Or.inl (by simp [optValRefs, hv, ho])⟩)⟩)))

/-- Retention witness (Gate C): an object referenced by a config value of a live frozen `childLink` is `Retained`. -/
theorem frozenLink_retained {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    {σE : SigmaE Value PM} {env : EnvMap} {pins : Pins} {rc : Receipts C}
    {x : ExecId} {e : ExecEnv} {o : ObjectId}
    (he : env x = some e) (ho : o ∈ e.frozen.childLink.refs) :
    Retained H σE env pins rc o :=
  Or.inl (Or.inr (Or.inr (Or.inr ⟨x, e, he, Or.inr (Or.inl ho)⟩)))

/-- `Valid_data(Σ)` (`D1.6` §1, `G-data-10`, `G-ret-1`):
    1. Every live object in `Objects` is recorded in monotonic `Allocated_O`;
    2. Every structurally `Retained` object exists in `dom(Objects)` (no dangling live/pinned/receipt refs!). -/
structure ValidData {PM : ProviderModel Value} {C : Type} (H : CoreProviderHooks PM)
    (σE : SigmaE Value PM) (env : EnvMap)
    (objs : Objects) (allocO : AllocatedO) (pins : Pins) (rc : Receipts C) : Prop where
  objs_sub_alloc : ∀ o, (objs o).isSome → allocO o
  retained_live  : ∀ o, Retained H σE env pins rc o → (objs o).isSome

/-- `G-d2-3`: Recording a `Refused(reason)` receipt adds ZERO roots to `RootsReceipts`! -/
theorem rootsReceipts_record_refused {C : Type} (rc : Receipts C) (k : RequestKey)
    (c : C) (r : RefusalReason) (o : ObjectId) :
    RootsReceipts (upd rc k (some ⟨c, .refused r⟩)) o → RootsReceipts rc o := by
  rintro ⟨k', entry, v, hk', hrep, ho⟩
  by_cases h : k' = k
  · rw [h, upd_eq] at hk'; cases hk'; cases hrep
  · rw [upd_ne _ _ h] at hk'; exact ⟨k', entry, v, hk', hrep, ho⟩

/-- Recording an `Accepted(none)` receipt adds ZERO roots to `RootsReceipts`! -/
theorem rootsReceipts_record_accepted_none {C : Type} (rc : Receipts C) (k : RequestKey)
    (c : C) (o : ObjectId) :
    RootsReceipts (upd rc k (some ⟨c, .accepted none⟩)) o → RootsReceipts rc o := by
  rintro ⟨k', entry, v, hk', hrep, ho⟩
  by_cases h : k' = k
  · rw [h, upd_eq] at hk'; cases hk'; cases hrep
  · rw [upd_ne _ _ h] at hk'; exact ⟨k', entry, v, hk', hrep, ho⟩

end Entelia.Core
