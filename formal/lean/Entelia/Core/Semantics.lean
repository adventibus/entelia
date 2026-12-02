module

public import Entelia.Core.Runtime

/-!
  Entelia 0.0.2 — Phase C Group 5: Complete Unified Operational Semantics (`Entelia.Core.Semantics`)

  Directly reuses `Entelia.Kernel` (`realizeOpenExisting`, `realizeOpenFresh`, `realizeImmediateResult`,
  `realizeImmediateElided`, `forwardExistingRaw`, `forwardFreshRaw`, `emitRaw`, `resolveRaw`,
  `withdrawOpenRaw`, `consumeRaw`, `killRaw`, `processEventE`, `engineDefaultRejectRaw`,
  `cancelListE`, `cancelListGhost`, `collectE`, `collectGhost`) inside the unified 13+7 `SigmaFull`
  state, with strictly non-circular `AuthOK`, `FencingOK`, `Legal`, `Admissible`, and `StepFull`
  across all 3 D2 operation classes + `ProviderCommit` + `S3-b` Option A receipt boundary.
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Kernel

/-! ### 1. Operations, Requests, and Canonical Request Content (`D2` §1.1–§1.2) -/

/-- Class E: Execution Effects usable both directly and inside `ProviderCommit` (`D2` Part 2, §4.4–§4.5). -/
inductive CoreEffect (PM : ProviderModel Value) where
  | callExisting    (y : ExecId) (body : Option Value)
  | createRoot      (k : DefKey) (scope : ScopeId) (aReq : Authority) (cfgProf cfgOv : Option Value)
                    (lam : LinkSpec) (body : Option Value)
  | invokeBinding   (bid : BindingId) (aReq : Authority) (cfgOv : Option Value) (lamOv : LinkSpec) (body : Option Value)
  | forwardExisting (i : IxId) (y : ExecId) (body : Option Value)
  | forwardFresh    (i : IxId) (bid : BindingId) (aReq : Authority) (cfgOv : Option Value) (lamOv : LinkSpec)
                    (body : Option Value)
  | emit            (i : IxId) (obs : Value)
  | resolve         (i : IxId) (r : Result Value)
  | withdraw        (i : IxId)
  | consume         (i : IxId)
  | kill            (y : ExecId)

/-- Complete D2 operation catalogue across all 3 classes + `ProviderCommit` (`D2` Parts 2–6). -/
inductive CoreOp (PM : ProviderModel Value) where
  -- Class E: direct Execution Effect
  | effect                (eff : CoreEffect PM)
  -- Class I: Internal Engine Transformations. `ProcessEvent` is NOT a submittable operation
  -- (Gate C decision P-1): it is applied only inside `ProviderCommit` and `EngineDefault`.
  | engineDefault         (ev : Event Value)
  -- Unified Transaction Envelope (`D2` §3.1)
  --   `snap` is the Engine-issued evaluation input `View_eval(Σ, x)` the Worker evaluated on and `evRef?`
  --   the event reference it was issued with (`D2` §1.4); neither is new durable state.
  | providerCommit        (snapRev : Nat) (snap : (x : ExecId) × ViewE Value PM x)
                          (ev? : Option (Event Value)) (evRef? : Option IxId)
                          (newBinding? : Option (Binding Value PM))
                          (effects : List (CoreEffect PM))
  -- Class M/P: Registry (`D2` §4.1–§4.3)
  | register              (k : DefKey) (d : Definition PM)
  | publish               (k : DefKey)
  | deprecate             (k : DefKey)
  | retire                (k : DefKey)
  | preview               (k : DefKey) (scope : ScopeId) (aReq : Authority) (cfgProf cfgOv : Option Value)
                          (lam : LinkSpec)
  -- Class M/P: Scopes & Authority (`D2` §5.1–§5.3)
  | createScope           (s : ScopeId)
  | revokeScope           (s : ScopeId)
  | restrict              (y : ExecId) (aNew : Authority)
  | grantAccess           (rec : ExecId) (target : ExecId) (r : AccessRight)
  | revokeAccess          (rec : ExecId) (target : ExecId) (r : AccessRight)
  -- Class M/P: Data & Objects (`D2` §5.4)
  | putObject             (o : ObjectId) (ometa : ObjMeta)
  | pinObject             (o : ObjectId)
  | unpinObject           (o : ObjectId)
  | gcObject              (o : ObjectId)
  | accessObject          (o : ObjectId) (mode : DataMode)
  -- Class M/P: Runtime, Sessions & Recovery (`D2` §6.1–§6.5)
  | authenticate          (actor : ActorId) (u : ExecId)
  | revokeSession         (actor : ActorId) (u : ExecId)
  | registerWorker        (w : WorkerId) (cap : WorkerCap)
  | disconnectWorker      (w : WorkerId)
  | assignWorker          (y : ExecId) (w : WorkerId) (recovery : Bool)
  | releaseAssignment     (y : ExecId)
  | beginExternalDispatch (i : IxId)
  | recoverCrash

/-- Request ingress envelope (`D2` §1.2, `G-sec-6`, `G-sec-13`, `G-disp-6`). -/
inductive Ingress where
  | external (actor : ActorId) (reqId : ReqId) (exec : ExecId)
  | worker   (w : WorkerId) (reqId? : Option ReqId) (exec : ExecId) (epoch : Nat)
  | internal (exec : ExecId)
  deriving DecidableEq, Repr

attribute [local instance] Classical.propDecidable

/-- Complete Engine request `q = (ingress, op)`. -/
structure CoreReq (PM : ProviderModel Value) where
  ingress : Ingress
  op      : CoreOp PM

/-- Canonical request content bound in durable `Receipts` (`S3-b` Option A):
    binds acting `ExecId` and all semantically relevant request content `op`. -/
structure CoreContent (PM : ProviderModel Value) where
  exec : ExecId
  op   : CoreOp PM

/-- Complete 0.0.2 Engine state specialized to `CoreContent PM`. -/
abbrev FullState (PM : ProviderModel Value) := SigmaFull PM (CoreContent PM)

/-- Extract acting execution from ingress. -/
def Ingress.exec : Ingress → ExecId
  | .external _ _ x => x
  | .worker _ _ x _ => x
  | .internal x     => x

/-- Extract optional durable `RequestKey = (caller, reqId)` from ingress (`S3-b`). -/
def Ingress.reqKey? : Ingress → Option RequestKey
  | .external actor rid _    => some ⟨"ext:" ++ actor, rid⟩
  | .worker w (some rid) _ _ => some ⟨"wrk:" ++ w, rid⟩
  | .worker _ none _ _       => none
  | .internal _              => none

/-- Extract canonical `CoreContent` from a request. -/
def CoreReq.content {PM : ProviderModel Value} (q : CoreReq PM) : CoreContent PM :=
  ⟨q.ingress.exec, q.op⟩

/-- Independent Worker authentication predicate (`G-sec-13`, `G-disp-6`). -/
abbrev WorkerAuth := WorkerId → Prop

/-- Policy bundle instantiated once for the full Core semantics. -/
abbrev FullAuthPolicy (PM : ProviderModel Value) := CoreAuthPolicy PM (CoreContent PM) (CoreOp PM)

/-! ### 2. Independent Authentication & Fencing (`D2` §1.0, §1.2, `G-disp-6`, `G-sec-13`) -/

/-- Independent authentication check `AuthOK(Σ, q)` (`D2` §1.0):
    - External ingress requires an active session `(actor, x) ∈ Sessions` (strictly an Auth User-proxy).
    - Worker ingress requires independent worker identity authentication `WAuth w`.
    - Internal ingress is the trusted Engine boundary (only allowed for non-worker-fenced operations;
      `Legal` enforces ingress class restrictions for worker-only ops). -/
def AuthOK {PM : ProviderModel Value} (WAuth : WorkerAuth) (σ : FullState PM) (q : CoreReq PM) : Prop :=
  match q.ingress with
  | .external actor _ x => σ.proto.sessions actor x
  | .worker w _ _ _     => WAuth w
  | .internal _         => True

/-- Independent fencing check `FencingOK(Σ, q)` (`D2` §1.2, `G-disp-6`, `G-disp-7`, `G-conc-6`):
    - Worker `registerWorker w' _` requires `w' = w` (authenticates self-registration).
    - Every other worker submission requires `Assign(x) = some (w, ep)`.
    - Non-worker ingress does not use worker epochs. -/
def FencingOK {PM : ProviderModel Value} (σ : FullState PM) (q : CoreReq PM) : Prop :=
  match q.ingress with
  | .worker w _ x ep =>
    match q.op with
    | .registerWorker w' _ => w' = w
    | _ => σ.proto.assign x = some ⟨w, ep⟩
  | .external _ _ _ => True
  | .internal _     => True

/-- Ingress-class guard: Worker-fenced runtime submissions (`ProviderCommit`, `BeginExternalDispatch`,
    `ReleaseAssignment`) MUST arrive on `.worker` ingress (`G-disp-6`, `G-disp-7`, `G-sec-13`),
    so worker authentication + fencing are NECESSARY for every fresh accepted worker submission!
    Conversely, direct `CoreOp.effect` comes from authenticated User (`external`) or Engine (`internal`),
    never bypassing `ProviderCommit` from a `.worker` ingress. -/
def IngressClassOK {PM : ProviderModel Value} (q : CoreReq PM) : Prop :=
  match q.op with
  -- Worker-fenced, or Engine-internal for Bootstrap `ρ` (`D2` §3.1)
  | .providerCommit _ _ _ _ _ _ => (∃ w rid x ep, q.ingress = .worker w rid x ep) ∨ q.ingress = .internal root
  | .beginExternalDispatch _ => ∃ w rid x ep, q.ingress = .worker w rid x ep
  | .releaseAssignment y     => (∃ w rid ep, q.ingress = .worker w rid y ep) ∨ (∃ x, q.ingress = .internal x)
  | .effect _                => match q.ingress with | .worker _ _ _ _ => False | _ => True
  | .engineDefault _         => ∃ x, q.ingress = .internal x
  -- Engine-internal runtime events (`D2` §1.2 item 3)
  | .registerWorker w _      => (∃ rid x ep, q.ingress = .worker w rid x ep) ∨ (∃ x, q.ingress = .internal x)
  | .disconnectWorker _      => ∃ x, q.ingress = .internal x
  | .assignWorker _ _ _      => ∃ x, q.ingress = .internal x
  | .recoverCrash            => ∃ x, q.ingress = .internal x
  | _                        => True

/-! ### 3. Helpers: Value Ref Validation, Birth Updates, Scope Obligations, Receipts -/

/-- Value payload reference & transfer guard (`D2` §1.3, `G-ret-1`, `G-d2-8`). -/
def OptValOK {PM : ProviderModel Value} (P : FullAuthPolicy PM) (σ : FullState PM)
    (x : ExecId) (ov : Option Value) : Prop :=
  ∀ v, ov = some v → (∀ o ∈ v.refs, (σ.dom.objs o).isSome) ∧ P.transfer_auth σ x v

/-- Active-scope requirement (`D2` §1.3 item 4): `x ∈ dom(ℰ) ⟹ F_x.scope_x ∈ Scopes_active`. -/
def ScopeActive {PM : ProviderModel Value} (σ : FullState PM) (x : ExecId) : Prop :=
  ∀ ex, σ.dom.env x = some ex → σ.dom.scopes ex.frozen.scope

/-- Exercising a dynamic grant (Gate C decision A-1): grant membership AND the right lies within the
    holder's CURRENT ceiling (`D1.5` §1.2: grants must remain within `A_x`; `S7` narrowing is effective). -/
def GrantOK {PM : ProviderModel Value} (P : FullAuthPolicy PM) (σ : FullState PM)
    (x y : ExecId) (r : AccessRight) : Prop :=
  (x, y, r) ∈ σ.dom.e.x.grants ∧ ∀ ex, σ.dom.env x = some ex → P.rightWithin ex.ceiling y r

/-- Grants of the restricted recipient `y` no longer permitted within its narrowed ceiling `A'_y` (`D2` §5.2). -/
noncomputable def restrictPruned {PM : ProviderModel Value} (P : FullAuthPolicy PM) (σ : FullState PM)
    (y : ExecId) (aNew : Authority) : List (ExecId × ExecId × AccessRight) :=
  letI := Classical.propDecidable
  σ.dom.e.x.grants.filter (fun gr => decide (gr.1 = y ∧ ¬ P.rightWithin aNew gr.2.1 gr.2.2))

/-- Interaction child creation attenuated ceiling `A_y := A_x ∧ A_scope ∧ b.capLimit ∧ A_req` (`D2` §4.5). -/
def bindingChildCeiling {PM : ProviderModel Value} (P : FullAuthPolicy PM) (ex : ExecEnv)
    (fb : FrozenBinding) (aReq : Authority) : Authority :=
  ((ex.ceiling.meet (P.scopeCeiling ex.frozen.scope)).meet fb.capLimit).meet aReq

/-- Child LinkSpec for creation through a frozen binding: request `λ_ov`, the binding's `childLink`,
    and the parent's frozen `childLink_x` all constrain (`D1.5` §2.1, §4 step 4). -/
def bindingChildLink (ex : ExecEnv) (fb : FrozenBinding) (lamOv : LinkSpec) : LinkSpec :=
  (lamOv.meet fb.childLink).meet ex.frozen.childLink

/-- Candidate pool for new child bindings: `F_x.childCandidates ∩ Catalogue(R)` (`D1.5` §2.2 clause 6). -/
def childPool {PM : ProviderModel Value} (σ : FullState PM) (ex : ExecEnv) : DefKey → Prop :=
  fun k' => ex.frozen.childCandidates k' ∧ σ.dom.reg.inCatalogue k'

/-- Reason of an authorized dynamic creation failure (`D2` §4.5, `G-exec-15`, Gate C decision E-1). -/
inductive CreateFailReason where
  | insufficientAuthority
  | buildEnvFailed
  deriving DecidableEq, Repr

/-- Pure deterministic encoding of a creation failure reason in `V` (ref-free). -/
def encCreateFail : CreateFailReason → Value
  | .insufficientAuthority => .record [("error", .str "insufficient_authority")]
  | .buildEnvFailed        => .record [("error", .str "build_env_failed")]

theorem encCreateFail_refs (r : CreateFailReason) : (encCreateFail r).refs = [] := by
  cases r <;> rfl

/-- Deterministic classification: the attenuated ceiling `A_y` lacks `requires(k_y)` → `insufficientAuthority`;
    any other `BuildEnv` failure (linking, configuration, initial context) → `buildEnvFailed`. -/
noncomputable def createFailReasonOf {PM : ProviderModel Value} (P : FullAuthPolicy PM) (σ : FullState PM)
    (ex : ExecEnv) (fb : FrozenBinding) (aReq : Authority) : CreateFailReason :=
  letI := Classical.propDecidable
  if ∃ dy, σ.dom.reg.history fb.target = some dy ∧ ¬ (bindingChildCeiling P ex fb aReq).hasCaps dy.iface.requires
  then .insufficientAuthority else .buildEnvFailed

/-- Canonical encoding of a frozen binding in a preview (Gate C decision V-1). -/
def encFrozenBinding (bid : BindingId) (b : FrozenBinding) : Value :=
  .record [("id", .str bid), ("dep", .str b.depName), ("target", encDefKey b.target),
           ("cfgOverride", b.cfgOv.getD .null),
           ("maxDepth", encNat b.capLimit.maxDepth), ("maxChildren", encNat b.capLimit.maxChildren)]

/-- `Preview` reply `enc(previewEnv)` (`D2` §4.3, Gate C decision V-1) — an explicit **public projection** of the
    `BuildEnv` result `((p_y, s_y, c_{y,0}), (F_y, A_y))`, with this exact boundary:

    INCLUDED (exactly, by existing `Value` encodings):
    - target key `k_y`, implementation id, scope `scope_y`;
    - the resolved configuration `cfg_y = merge(defaults, c_prof, c_ov)` (absent = empty record);
    - every new binding `bid ↦ (dep, target, cfgOverride, capLimit bounds)`, `dom(B_y)` enumerated exactly once;
    - the attenuated resource bounds `(maxDepth, maxChildren)` of `A_y`;
    - `requires(k_y)`, all of which `BuildEnv` verified to lie in `A_y.caps`.

    EXCLUDED (not part of the public reply): the capability/data components of `A_y` and of each `capLimit`, the
    frozen `childCandidates_y`, the `childLink` rules, and the Provider spec/initial context `(s_y, c_{y,0})`.
    These are policy predicates or Provider-internal values in this formalization; no generic serialization of
    them is introduced. Binding order on the wire is left to the encoding specification (relational here). -/
def PreviewEnc {PM : ProviderModel Value} (d : Definition PM) (e : ExecEnv) (v : Value) : Prop :=
  ∃ bl : List (BindingId × FrozenBinding),
    (bl.map Prod.fst).Nodup ∧ (∀ bid b, e.frozen.bindings bid = some b ↔ (bid, b) ∈ bl) ∧
    v = .record [("key", encDefKey e.frozen.key), ("implId", .str d.impl.implId),
                 ("scope", encScopeId e.frozen.scope), ("cfg", cfgValue e.frozen.cfg),
                 ("bindings", .list (bl.map (fun p => encFrozenBinding p.1 p.2))),
                 ("maxDepth", encNat e.ceiling.maxDepth), ("maxChildren", encNat e.ceiling.maxChildren),
                 ("requires", .list (d.iface.requires.map Value.str))]

/-- Execution `y`'s external effect is declared repeatable (`D1.6` §2, `G-disp-14`). -/
def DispRepeatable {PM : ProviderModel Value} (H : CoreProviderHooks PM) (σ : FullState PM) (y : ExecId) : Prop :=
  ∃ ey d, σ.dom.env y = some ey ∧ σ.dom.reg.history ey.frozen.key = some d ∧ H.effectPolicy d = .repeatable

/-- Dispatch release (`D2` §6.2, §6.3, §6.5): every selected `Dispatched(y, w, ep)` entry becomes `Uncertain`
    when `NonRepeatable` and is REMOVED when repeatable; all other entries are unchanged. -/
noncomputable def releaseDelivery {PM : ProviderModel Value} (H : CoreProviderHooks PM) (σ : FullState PM)
    (sel : ExecId → WorkerId → Nat → Prop) : Delivery :=
  letI := Classical.propDecidable
  fun i => match σ.proto.delivery i with
    | some (.dispatched y w ep) =>
      if sel y w ep then (if DispRepeatable H σ y then none else some .uncertain)
      else some (.dispatched y w ep)
    | ds => ds

/-- Parent ceiling lookup: `ex.ceiling` for `x ∈ dom(ℰ)`, unbounded-caps `Authority.top` for bootstrap `ρ`. -/
def parentCeiling {PM : ProviderModel Value} (σ : FullState PM) (x : ExecId) (aReq : Authority) : Authority :=
  match σ.dom.env x with
  | some ex => ex.ceiling
  | none    => Authority.top aReq.maxDepth aReq.maxChildren

/-- Attach fresh child `y`'s full-state entries (`env`, `nextEpoch`, `rev`) atomically alongside `eRaw` (`G-link-13`). -/
def withFreshChild {PM : ProviderModel Value} (σ : FullState PM)
    (eRaw : SigmaE Value PM) (y : ExecId) (eChild : ExecEnv) : FullState PM :=
  { dom := { σ.dom with
      e   := eRaw
      env := upd σ.dom.env y (some eChild) }
    proto := { σ.proto with
      nextEpoch := upd σ.proto.nextEpoch y (some 0)
      rev       := upd σ.proto.rev y (some 0) } }

/-- Replace `dom.e` and optionally clear `delivery i` prior to `collectFull`. -/
def withDomE {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM) : FullState PM :=
  { σ with dom := { σ.dom with e := eRaw } }

def withDomEClearDeliv {PM : ProviderModel Value} (σ : FullState PM)
    (eRaw : SigmaE Value PM) (i : IxId) : FullState PM :=
  { dom   := { σ.dom with e := eRaw }
    proto := { σ.proto with delivery := upd σ.proto.delivery i none } }

/-- Record a permanent `ReceiptEntry` when the request carries a `RequestKey` (`S3-b` Option A). -/
def recordReceipt {PM : ProviderModel Value} (σ : FullState PM) (q : CoreReq PM) (rep : Reply) :
    FullState PM :=
  match q.ingress.reqKey? with
  | none     => σ
  | some key =>
    { σ with proto := { σ.proto with
        receipts := upd σ.proto.receipts key (some ⟨q.content, rep⟩) } }

/-- Exact `≤_I`-sorted duplicate-free obligation list for `RevokeScope(s)` (`D2` §5.1): `is` is exactly
    the set of open interactions held by live executions whose frozen scope is `s`. -/
def IsScopeObligations {PM : ProviderModel Value} (σ : FullState PM) (s : ScopeId) (is : List IxId) : Prop :=
  is.Nodup ∧ is.Pairwise (fun a b => IxId.lt a b = true) ∧
  ∀ i, i ∈ is ↔ ∃ y ey, Live σ.dom.e.x.ix y ∧ σ.dom.env y = some ey ∧ ey.frozen.scope = s ∧ HoldsOpen σ.dom.e.x y i

/-- Helper: commit mode determined cleanly by optional consumed event (`D2` §3.1). -/
def commitModeOf (ev? : Option (Event Value)) : CommitMode Value :=
  match ev? with
  | none   => .step
  | some e => .event e

/-- Structural Provider context update predicate (`D2` §3.1): zero `HEq` casts, matches `StepE` literally! -/
def CtxUpdateOK {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (σ : FullState PM) (b : Binding Value PM) (ev? : Option (Event Value))
    (b' : Binding Value PM) : Prop :=
  ∃ c' : PM.Ctx b.kind,
    b' = b.withCtx c' ∧
    PM.CtxValid b.kind b.spec c' ∧
    PM.StructStep b.kind b.spec (commitModeOf ev?) b.ctx c' ∧
    ∀ o ∈ H.ctxRefs b.kind c', (σ.dom.objs o).isSome

/-- Clean non-dependent wrapper for optional context update choice in `ProviderCommit`. -/
def CtxChoiceOK {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (σ : FullState PM) (b : Binding Value PM) (ev? : Option (Event Value))
    (newB? : Option (Binding Value PM)) (bNew : Binding Value PM) : Prop :=
  match newB? with
  | none    => bNew = b ∧ PM.StructStep b.kind b.spec (commitModeOf ev?) b.ctx b.ctx
  | some b' => bNew = b' ∧ CtxUpdateOK H σ b ev? b'

/-! ### 4. Class E Effects: Non-Circular Legality & Operational Transition Reusing `Entelia.Kernel` -/

/-- Explicit, non-circular legality predicate `CoreEffectLegal` for a single Class E effect (`D2` Part 2, §4.4–§4.5). -/
def CoreEffectLegal {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (σ : FullState PM) (x : ExecId) : CoreEffect PM → Prop
  | .callExisting y body =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix y ∧ (σ.dom.env y).isSome ∧
      (x = root ∨ GrantOK P σ x y .call) ∧ ScopeActive σ x ∧
      (∀ by_, σ.dom.e.k y = some by_ → PM.InContract by_.kind by_.spec body) ∧
      OptValOK P σ x body ∧
      (σ.dom.e.x.next x).isSome
  | .createRoot k scope aReq cProf cOv lam body =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x (.effect (.createRoot k scope aReq cProf cOv lam body)) ∧
      σ.dom.scopes scope ∧ σ.dom.reg.inCatalogue k ∧
      OptValOK P σ x body ∧
      ∃ n, σ.dom.e.x.next x = some n ∧ σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
        ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
            (parentCeiling σ x aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
            (fun k' => σ.dom.reg.inCatalogue k') lam cProf cOv bChild eChild ∧
          PM.InContract bChild.kind bChild.spec body
  | .invokeBinding bid aReq cfgOv lamOv body =>
      -- Structural / authority / schema / reference legality (`D2` §4.5 "Refused" distinction):
      -- only these failures are refused; dynamic `BuildEnv` failure is an accepted `Failed` interaction.
      Live σ.dom.e.x.ix x ∧ OptValOK P σ x body ∧ ScopeActive σ x ∧
      P.authorized σ x (.effect (.invokeBinding bid aReq cfgOv lamOv body)) ∧
      (∃ ex fb dy, σ.dom.env x = some ex ∧ ex.frozen.bindings bid = some fb ∧
        σ.dom.reg.history fb.target = some dy ∧ PM.InContract dy.impl.kind dy.impl.spec body) ∧
      (σ.dom.e.x.next x).isSome
  | .forwardExisting i y body =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix y ∧ x ≠ root ∧ y ≠ root ∧
      (∃ bx, σ.dom.e.k x = some bx) ∧
      (∃ by_, σ.dom.e.k y = some by_ ∧ PM.InContract by_.kind by_.spec body) ∧
      (∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs)) ∧
      σ.proto.delivery i = none ∧
      GrantOK P σ x y .call ∧ ScopeActive σ x ∧
      OptValOK P σ x body ∧
      (∃ ex ey dx dy, σ.dom.env x = some ex ∧ σ.dom.env y = some ey ∧
        σ.dom.reg.history ex.frozen.key = some dx ∧ σ.dom.reg.history ey.frozen.key = some dy ∧
        subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true) ∧
      (σ.dom.e.x.next x).isSome
  | .forwardFresh i bid aReq cfgOv lamOv body =>
      Live σ.dom.e.x.ix x ∧ x ≠ root ∧
      (∃ bx, σ.dom.e.k x = some bx) ∧
      (∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs)) ∧
      σ.proto.delivery i = none ∧
      OptValOK P σ x body ∧ ScopeActive σ x ∧
      P.authorized σ x (.effect (.forwardFresh i bid aReq cfgOv lamOv body)) ∧
      ∃ ex fb dx dy n,
        σ.dom.env x = some ex ∧ ex.frozen.bindings bid = some fb ∧
        σ.dom.reg.history ex.frozen.key = some dx ∧
        σ.dom.reg.history fb.target = some dy ∧
        subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true ∧
        σ.dom.e.x.next x = some n ∧ σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
        ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope
            ex.ceiling (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq
            (childPool σ ex) (bindingChildLink ex fb lamOv) fb.cfgOv cfgOv bChild eChild ∧
          PM.InContract bChild.kind bChild.spec body
  | .emit i obs =>
      Live σ.dom.e.x.ix x ∧
      (∃ prev, σ.dom.e.x.ix i = some (.open_ (.held x) prev)) ∧
      (∀ o ∈ obs.refs, (σ.dom.objs o).isSome) ∧ P.transfer_auth σ x obs ∧
      (σ.dom.e.x.next x).isSome
  | .resolve i r =>
      Live σ.dom.e.x.ix x ∧
      (∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs)) ∧
      (r.1 = .ok → ∀ bx, σ.dom.e.k x = some bx → PM.OutContract bx.kind bx.spec r.2) ∧
      OptValOK P σ x r.2 ∧
      (σ.dom.e.x.next x).isSome
  | .withdraw i =>
      Live σ.dom.e.x.ix x ∧ i.owner = x ∧
      ((∃ l obs, σ.dom.e.x.ix i = some (.open_ l obs)) ∨
       (∃ r obs, σ.dom.e.x.ix i = some (.pending r obs))) ∧
      (σ.dom.e.x.next x).isSome
  | .consume i =>
      Live σ.dom.e.x.ix x ∧ i.owner = x ∧
      (∃ r, σ.dom.e.x.ix i = some (.ready r)) ∧
      (σ.dom.e.x.next x).isSome
  | .kill y =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix y ∧ y ≠ root ∧
      (x = root ∨ GrantOK P σ x y .kill ∨ P.authorized σ x (.effect (.kill y))) ∧
      (∃ is, IsObligationsOf σ.dom.e.x y is) ∧
      (σ.dom.e.x.next x).isSome

/-- Single Class E effect step over `FullState PM` + `GhostRes Value`, directly reusing
    `Entelia.Kernel` raw constructors + `collectFull` + `collectGhost`. Effect boundaries run `Collect_full` only
    (`S17d`); `rev` is updated ONCE at the committed-transaction boundary (`FreshCommit`), never per Effect. -/
inductive CoreEffectStep {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM) :
    ExecId → CoreEffect PM → FullState PM → GhostRes Value → FullState PM → GhostRes Value → Option Value → Prop where

  | callExisting {x y body σ g n}
      (hlx : Live σ.dom.e.x.ix x) (hly : Live σ.dom.e.x.ix y) (hyE : (σ.dom.env y).isSome)
      (hauth : x = root ∨ GrantOK P σ x y .call)
      (hscope : ScopeActive σ x)
      (hby : ∀ by_, σ.dom.e.k y = some by_ → PM.InContract by_.kind by_.spec body)
      (hval : OptValOK P σ x body)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.callExisting y body) σ g
        (collectFull (withDomE σ (realizeOpenExisting σ.dom.e x y n body)))
        (collectGhost (realizeOpenExisting σ.dom.e x y n body).x g)
        (some (encIxId ⟨x, n⟩))

  | createRoot {x k scope aReq cProf cOv lam body σ g n bChild eChild}
      (hlx : Live σ.dom.e.x.ix x)
      (hauth : P.authorized σ x (.effect (.createRoot k scope aReq cProf cOv lam body)))
      (hscope : σ.dom.scopes scope)
      (hpub : σ.dom.reg.inCatalogue k)
      (hval : OptValOK P σ x body)
      (hnx : σ.dom.e.x.next x = some n)
      (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
        (parentCeiling σ x aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
        (fun k' => σ.dom.reg.inCatalogue k') lam cProf cOv bChild eChild)
      (hin : PM.InContract bChild.kind bChild.spec body) :
      CoreEffectStep H P x (.createRoot k scope aReq cProf cOv lam body) σ g
        (collectFull (withFreshChild σ (realizeOpenFresh σ.dom.e x n body bChild) (IxId.child ⟨x, n⟩) eChild))
        (collectGhost (realizeOpenFresh σ.dom.e x n body bChild).x g)
        (some (encCreateRoot (IxId.child ⟨x, n⟩) ⟨x, n⟩))

  | invokeBindingOk {x bid aReq cfgOv lamOv body σ g n ex fb dy bChild eChild}
      (hlx : Live σ.dom.e.x.ix x)
      (hval : OptValOK P σ x body)
      (hscope : ScopeActive σ x)
      (hinv : P.authorized σ x (.effect (.invokeBinding bid aReq cfgOv lamOv body)))
      (hex : σ.dom.env x = some ex)
      (hfb : ex.frozen.bindings bid = some fb)
      (hdy : σ.dom.reg.history fb.target = some dy)
      (hinT : PM.InContract dy.impl.kind dy.impl.spec body)
      (hnx : σ.dom.e.x.next x = some n)
      (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope
        ex.ceiling (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq
        (childPool σ ex) (bindingChildLink ex fb lamOv) fb.cfgOv cfgOv bChild eChild)
      (hin : PM.InContract bChild.kind bChild.spec body) :
      CoreEffectStep H P x (.invokeBinding bid aReq cfgOv lamOv body) σ g
        (collectFull (withFreshChild σ (realizeOpenFresh σ.dom.e x n body bChild) (IxId.child ⟨x, n⟩) eChild))
        (collectGhost (realizeOpenFresh σ.dom.e x n body bChild).x g)
        (some (encIxId ⟨x, n⟩))

  /-- Authorized dynamic creation failure (`D2` §4.5, `G-exec-15`, `TR-19`): ONLY when the structurally valid,
      authorized invocation's `BuildEnv` fails; settles `(Failed, Some(enc(reason)))` with no child born. -/
  | invokeBindingFail {x bid aReq cfgOv lamOv body σ g n ex fb dy}
      (hlx : Live σ.dom.e.x.ix x)
      (hval : OptValOK P σ x body)
      (hscope : ScopeActive σ x)
      (hinv : P.authorized σ x (.effect (.invokeBinding bid aReq cfgOv lamOv body)))
      (hex : σ.dom.env x = some ex)
      (hfb : ex.frozen.bindings bid = some fb)
      (hdy : σ.dom.reg.history fb.target = some dy)
      (hinT : PM.InContract dy.impl.kind dy.impl.spec body)
      (hnx : σ.dom.e.x.next x = some n)
      (hfail : ¬ (σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
        ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope
            ex.ceiling (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq
            (childPool σ ex) (bindingChildLink ex fb lamOv) fb.cfgOv cfgOv bChild eChild)) :
      CoreEffectStep H P x (.invokeBinding bid aReq cfgOv lamOv body) σ g
        (collectFull (withDomE σ (realizeImmediateResult σ.dom.e x n
          (.failed, some (encCreateFail (createFailReasonOf P σ ex fb aReq))))))
        (collectGhost (realizeImmediateResult σ.dom.e x n (.failed, some (encCreateFail (createFailReasonOf P σ ex fb aReq)))).x
          (upd g ⟨x, n⟩ (some (.failed, some (encCreateFail (createFailReasonOf P σ ex fb aReq))))))
        (some (encIxId ⟨x, n⟩))

  | forwardExisting {x i y body σ g n obs bx by_ ex ey dx dy}
      (hlx : Live σ.dom.e.x.ix x) (hly : Live σ.dom.e.x.ix y)
      (hxne : x ≠ root) (hyne : y ≠ root)
      (hbx : σ.dom.e.k x = some bx) (hby : σ.dom.e.k y = some by_)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) obs))
      (hndel : σ.proto.delivery i = none)
      (hauth : GrantOK P σ x y .call)
      (hscope : ScopeActive σ x)
      (hin : PM.InContract by_.kind by_.spec body)
      (hval : OptValOK P σ x body)
      (hex : σ.dom.env x = some ex) (hey : σ.dom.env y = some ey)
      (hdx : σ.dom.reg.history ex.frozen.key = some dx)
      (hdy : σ.dom.reg.history ey.frozen.key = some dy)
      (hsub : subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.forwardExisting i y body) σ g
        (collectFull (withDomE σ (forwardExistingRaw σ.dom.e x n i obs y body)))
        (collectGhost (forwardExistingRaw σ.dom.e x n i obs y body).x (upd g ⟨x, n⟩ (some (.ok, none))))
        none

  /-- `Forward(x, i, Fresh(bid, c_ov, λ_ov, A_req), b')` (`D2` §2.2 Case B): target identity `k_y := b.target` from
      the FROZEN binding (survives `Deprecated`), ceiling attenuated by `b.capLimit`, child linking under the
      binding's `childLink`; creation provenance `j = (x, N(x))` distinct from the transferred original `i`. -/
  | forwardFresh {x i bid aReq cfgOv lamOv body σ g n obs bx ex fb dx dy bChild eChild}
      (hlx : Live σ.dom.e.x.ix x) (hxne : x ≠ root)
      (hbx : σ.dom.e.k x = some bx)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) obs))
      (hndel : σ.proto.delivery i = none)
      (hval : OptValOK P σ x body)
      (hscope : ScopeActive σ x)
      (hinv : P.authorized σ x (.effect (.forwardFresh i bid aReq cfgOv lamOv body)))
      (hex : σ.dom.env x = some ex)
      (hfb : ex.frozen.bindings bid = some fb)
      (hdx : σ.dom.reg.history ex.frozen.key = some dx)
      (hdy : σ.dom.reg.history fb.target = some dy)
      (hsub : subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true)
      (hnx : σ.dom.e.x.next x = some n)
      (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope
        ex.ceiling (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq
        (childPool σ ex) (bindingChildLink ex fb lamOv) fb.cfgOv cfgOv bChild eChild)
      (hin : PM.InContract bChild.kind bChild.spec body) :
      CoreEffectStep H P x (.forwardFresh i bid aReq cfgOv lamOv body) σ g
        (collectFull (withFreshChild σ (forwardFreshRaw σ.dom.e x n i obs bChild body) (IxId.child ⟨x, n⟩) eChild))
        (collectGhost (forwardFreshRaw σ.dom.e x n i obs bChild body).x (upd g ⟨x, n⟩ (some (.ok, none))))
        (some (encExecId (IxId.child ⟨x, n⟩)))

  | emit {x i obs prev σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) prev))
      (hrefs : ∀ o ∈ obs.refs, (σ.dom.objs o).isSome)
      (htrans : P.transfer_auth σ x obs)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.emit i obs) σ g
        (collectFull (withDomE σ (emitRaw σ.dom.e x n i obs)))
        (collectGhost (emitRaw σ.dom.e x n i obs).x (upd g ⟨x, n⟩ (some (.ok, none))))
        none

  | resolve {x i r obs σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) obs))
      (hout : r.1 = .ok → ∀ bx, σ.dom.e.k x = some bx → PM.OutContract bx.kind bx.spec r.2)
      (hval : OptValOK P σ x r.2)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.resolve i r) σ g
        (collectFull (withDomEClearDeliv σ (resolveRaw σ.dom.e x n i obs r) i))
        (collectGhost (resolveRaw σ.dom.e x n i obs r).x (upd (upd g ⟨x, n⟩ (some (.ok, none))) i (some r)))
        none

  | withdrawOpen {x i l obs σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hown : i.owner = x)
      (hi : σ.dom.e.x.ix i = some (.open_ l obs))
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.withdraw i) σ g
        (collectFull (withDomEClearDeliv σ (withdrawOpenRaw σ.dom.e x n i l obs) i))
        (collectGhost (withdrawOpenRaw σ.dom.e x n i l obs).x (upd (upd g ⟨x, n⟩ (some (.ok, none))) i (some (.cancelled, none))))
        none

  | withdrawPending {x i r obs σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hown : i.owner = x)
      (hi : σ.dom.e.x.ix i = some (.pending r obs))
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.withdraw i) σ g
        (collectFull (withDomE σ (realizeImmediateElided σ.dom.e x n)))
        (collectGhost (realizeImmediateElided σ.dom.e x n).x (upd g ⟨x, n⟩ (some (.ok, none))))
        none

  | consume {x i r σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hown : i.owner = x)
      (hi : σ.dom.e.x.ix i = some (.ready r))
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.consume i) σ g
        (collectFull (withDomE σ (consumeRaw σ.dom.e x n i)))
        (collectGhost (consumeRaw σ.dom.e x n i).x (upd g ⟨x, n⟩ (some (.ok, none))))
        (some (encResult r))

  | kill {x y is σ g n}
      (hlx : Live σ.dom.e.x.ix x) (hly : Live σ.dom.e.x.ix y) (hyne : y ≠ root)
      (hauth : x = root ∨ GrantOK P σ x y .kill ∨ P.authorized σ x (.effect (.kill y)))
      (his : IsObligationsOf σ.dom.e.x y is)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.kill y) σ g
        (collectFull (withDomE σ (killRaw σ.dom.e x n is)))
        (collectGhost (killRaw σ.dom.e x n is).x
          (cancelListGhost (realizeImmediateElided σ.dom.e x n).x (upd g ⟨x, n⟩ (some (.ok, none))) is))
        none

/-- Sequential multi-effect batch with mandatory per-boundary `collectFull` (`S17d`, `D2` §3.1). -/
inductive CoreBatchStep {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM) :
    ExecId → List (CoreEffect PM) → FullState PM → GhostRes Value → FullState PM → GhostRes Value → Prop where
  | nil {x σ g} : CoreBatchStep H P x [] σ g σ g
  | cons {x e es σ₀ g₀ σ₁ g₁ σ₂ g₂ v}
      (he : CoreEffectStep H P x e σ₀ g₀ σ₁ g₁ v)
      (hes : CoreBatchStep H P x es σ₁ g₁ σ₂ g₂) :
      CoreBatchStep H P x (e :: es) σ₀ g₀ σ₂ g₂

/-! ### 5. Complete Non-Circular Fresh Legality & Fresh Commit Relation (`D2` §1.0) -/

/-- Exact fresh-commit pre-batch state for `ProviderCommit` (`D2` §3.1). -/
def providerPreBatch {PM : ProviderModel Value} (σ : FullState PM) (x : ExecId)
    (ev? : Option (Event Value)) (bNew : Binding Value PM) : FullState PM :=
  let e1 := match ev? with | none => σ.dom.e | some ev => processEventE σ.dom.e x ev
  { σ with dom := { σ.dom with e := { e1 with k := upd e1.k x (some bNew) } } }

/-- Event-reference binding `evRef(Σ, x, e)` (`D2` §1.4): a `MsgEv(n, …)` is bound to the interaction `refOf(x, n)`
    it carries (or none), an `ObsEv`/`CompEv` to its own interaction; `Step` mode carries no event reference. -/
def EvRefOK {PM : ProviderModel Value} (σ : FullState PM) (x : ExecId) :
    Option (Event Value) → Option IxId → Prop
  | none, r => r = none
  | some (.msgEv n _ _), r => ∀ i, r = some i ↔ RefOf σ.dom.e.x x n i
  | some (.obsEv _ _ i _), r => r = some i
  | some (.compEv _ i), r => r = some i

/-- Strict snapshot validation at `ProviderCommit` (`D2` §1.4, §3.1 item 2): revision equality, the submission is
    bound to the Engine-issued evaluation input `View_eval(Σ, x)` (exact match with the current view), and in
    `Event(e)` mode the event reference matches. This is ENGINE validation only: whether the Worker computed
    `Transition_s`/`Handler_s` faithfully on that input is the Provider refinement contract (`D1.3` §1). -/
def SnapshotOK {PM : ProviderModel Value} (σ : FullState PM) (x : ExecId) (snapRev : Nat)
    (snap : (x : ExecId) × ViewE Value PM x) (ev? : Option (Event Value)) (evRef? : Option IxId) : Prop :=
  σ.proto.rev x = some snapRev ∧ snap = ⟨x, σ.dom.e.viewE x⟩ ∧ EvRefOK σ x ev? evRef?

/-- Explicit, non-circular fresh legality predicate `Legal(Σ, q)` across ALL 3 D2 classes + `ProviderCommit`.
    NEVER defined as `∃ σ', StepFull ...` (`D2` §1.0, `G-d2-1`, `G-d2-2`). -/
def Legal {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (σ : FullState PM) (q : CoreReq PM) : Prop :=
  IngressClassOK q ∧
  let x := q.ingress.exec
  match q.op with
  | .effect eff => CoreEffectLegal H P σ x eff
  | .engineDefault ev =>
      Live σ.dom.e.x.ix x ∧
      (∃ b, σ.dom.e.k x = some b ∧ PM.Declared b.kind b.spec ev = false) ∧
      (∃ qs, σ.dom.e.x.q x = some qs ∧ Selectable qs ev)
  | .providerCommit snapRev snap ev? evRef? newB? es =>
      Live σ.dom.e.x.ix x ∧
      SnapshotOK σ x snapRev snap ev? evRef? ∧
      ∃ b, σ.dom.e.k x = some b ∧
        (∀ ev, ev? = some ev → PM.Declared b.kind b.spec ev = true ∧
          ∃ qs, σ.dom.e.x.q x = some qs ∧ Selectable qs ev) ∧
        ∃ bNew,
          CtxChoiceOK H σ b ev? newB? bNew ∧
          ∃ σB gB, CoreBatchStep H P x es (providerPreBatch σ x ev? bNew) (GhostRes.init Value) σB gB
  | .register k d =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧
      H.DefValid d ∧ d.iface.config.WellFormed ∧
      (σ.dom.reg.history k = none ∨ (σ.dom.reg.history k = some d ∧ σ.dom.reg.status k ≠ some .retired))
  | .publish k =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧ σ.dom.reg.status k = some .registered
  | .deprecate k =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧ σ.dom.reg.status k = some .published
  | .retire k =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧
      (σ.dom.reg.status k = some .registered ∨ σ.dom.reg.status k = some .deprecated) ∧
      ¬ InUse σ.dom.env k
  | .preview k scope aReq cProf cOv lam =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧
      σ.dom.scopes scope ∧ σ.dom.reg.inCatalogue k ∧
      ∃ bChild eChild,
        BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
          (parentCeiling σ x aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
          (fun k' => σ.dom.reg.inCatalogue k') lam cProf cOv bChild eChild
  | .createScope s =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧ ¬ σ.dom.scopes s
  | .revokeScope s =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧ σ.dom.scopes s ∧
      ∃ is, IsScopeObligations σ s is
  | .restrict y _ =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix y ∧ y ≠ root ∧ (σ.dom.env y).isSome ∧
      (x = root ∨ GrantOK P σ x y .restrict ∨ P.authorized σ x q.op)
  | .grantAccess rec target r =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix rec ∧ Live σ.dom.e.x.ix target ∧
      P.delegate_auth σ x rec target r ∧
      (∀ er, σ.dom.env rec = some er → P.rightWithin er.ceiling target r) ∧
      P.targetPermits σ rec target r
  | .revokeAccess rec target r =>
      Live σ.dom.e.x.ix x ∧ (rec, target, r) ∈ σ.dom.e.x.grants ∧
      (x = root ∨ x = rec ∨ x = target ∨ P.authorized σ x q.op)
  | .putObject o _ =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧ ¬ σ.dom.allocO o
  | .pinObject o =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧ (σ.dom.objs o).isSome
  | .unpinObject o =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧ σ.dom.pins o
  | .gcObject o =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧
      (σ.dom.objs o).isSome ∧ ¬ Retained H σ.dom.e σ.dom.env σ.dom.pins σ.proto.receipts o
  | .accessObject o mode =>
      Live σ.dom.e.x.ix x ∧ (σ.dom.objs o).isSome ∧ P.accessObj_auth σ x o mode
  | .authenticate _ u =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op ∧
      Live σ.dom.e.x.ix u ∧ ∃ b, σ.dom.e.k u = some b ∧ b.kind = .auth
  | .revokeSession actor u =>
      ((∃ rid, q.ingress = .external actor rid u) ∧ σ.proto.sessions actor u) ∨
      (Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op)
  | .registerWorker w _ =>
      σ.proto.workers w = none
  | .disconnectWorker w =>
      (σ.proto.workers w).isSome
  | .assignWorker y w recovery =>
      Live σ.dom.e.x.ix y ∧ σ.proto.assign y = none ∧
      (recovery = true → ∃ i, HoldsOpen σ.dom.e.x y i) ∧
      (σ.proto.nextEpoch y).isSome ∧
      ∃ wc, σ.proto.workers w = some wc ∧
        ∀ ey d, σ.dom.env y = some ey → σ.dom.reg.history ey.frozen.key = some d →
          wc.offers d.impl.implId ∧
          if recovery
          then (∀ c, H.requiresRec d c → ey.ceiling.caps c ∧ wc.provides c)
          else (∀ c, c ∈ d.iface.requires → ey.ceiling.caps c ∧ wc.provides c)
  | .releaseAssignment y =>
      Live σ.dom.e.x.ix y ∧ (σ.proto.assign y).isSome
  | .beginExternalDispatch i =>
      Live σ.dom.e.x.ix x ∧ Pin σ.dom.e.x x i ∧
      ∃ w ep wc ex d,
        σ.proto.assign x = some ⟨w, ep⟩ ∧
        σ.proto.workers w = some wc ∧
        σ.dom.env x = some ex ∧
        σ.dom.reg.history ex.frozen.key = some d ∧
        (∀ c, c ∈ d.iface.requires → ex.ceiling.caps c ∧ wc.provides c) ∧
        σ.dom.scopes ex.frozen.scope ∧
        P.extDispatch_auth σ x i ∧
        σ.proto.delivery i = none
  | .recoverCrash => True

/-- First violated staged guard (`D2` §1.2 staged validation order). The list is evaluated left to right;
    if every guard holds the request is legal (the last guard of every operation is `Legal` itself). -/
noncomputable def firstFail : List (Prop × RefusalReason) → RefusalReason
  | [] => .invalid
  | (p, r) :: gs =>
    letI := Classical.propDecidable
    if p then firstFail gs else r

/-- Normative staged refusal table (`D2` §1.2 stages (4) authority & liveness → (5) operation-specific guards,
    with the per-operation `Refusals` of `D2` Parts 2–6). Stages (1)–(3) (`unauthenticated`, replay `conflict`,
    fencing `stale`) are handled before `Legal` by `Admissible`/`StepFull`. Every list ends with
    `(Legal σ q, r_default)`, so a request is refused iff `¬ Legal σ q`, and the reason is the first violated guard. -/
noncomputable def stagedGuards {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (σ : FullState PM) (q : CoreReq PM) : List (Prop × RefusalReason) :=
  let x := q.ingress.exec
  let L := Legal H P σ q
  (IngressClassOK q, .forbidden) ::
  match q.op with
  | .effect (.callExisting y _) =>
      [(Live σ.dom.e.x.ix x, .forbidden), (x = root ∨ GrantOK P σ x y .call, .forbidden),
       (Live σ.dom.e.x.ix y ∧ (σ.dom.env y).isSome, .unknown), (ScopeActive σ x, .forbidden), (L, .invalid)]
  | .effect (.createRoot _ scope _ _ _ _ _) =>
      [(Live σ.dom.e.x.ix x, .forbidden), (P.authorized σ x q.op, .forbidden),
       (σ.dom.scopes scope, .unknown), (L, .invalid)]
  | .effect (.invokeBinding bid _ _ _ _) =>
      [(Live σ.dom.e.x.ix x ∧ (σ.dom.env x).isSome ∧ ScopeActive σ x, .forbidden),
       (∃ ex fb, σ.dom.env x = some ex ∧ ex.frozen.bindings bid = some fb, .unknown),
       (P.authorized σ x q.op, .forbidden), (L, .invalid)]
  | .effect (.forwardExisting i y _) =>
      [(Live σ.dom.e.x.ix x ∧ x ≠ root ∧ ∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs), .forbidden),
       (GrantOK P σ x y .call ∧ ScopeActive σ x, .forbidden),
       (σ.proto.delivery i = none, .conflict), (L, .invalid)]
  | .effect (.forwardFresh i bid _ _ _ _) =>
      [(Live σ.dom.e.x.ix x ∧ x ≠ root ∧ ∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs), .forbidden),
       (ScopeActive σ x, .forbidden),
       (∃ ex fb, σ.dom.env x = some ex ∧ ex.frozen.bindings bid = some fb, .unknown),
       (P.authorized σ x q.op, .forbidden),
       (σ.proto.delivery i = none, .conflict), (L, .invalid)]
  | .effect (.emit i _) | .effect (.resolve i _) =>
      [(Live σ.dom.e.x.ix x ∧ ∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs), .forbidden), (L, .invalid)]
  | .effect (.withdraw i) | .effect (.consume i) =>
      [(Live σ.dom.e.x.ix x ∧ i.owner = x, .forbidden), (L, .invalid)]
  | .effect (.kill y) =>
      [(Live σ.dom.e.x.ix x, .forbidden),
       (y ≠ root ∧ (x = root ∨ GrantOK P σ x y .kill ∨ P.authorized σ x q.op), .forbidden),
       (Live σ.dom.e.x.ix y, .unknown), (L, .invalid)]
  | .engineDefault _ => [(L, .invalid)]
  | .providerCommit snapRev snap ev? evRef? _ _ =>
      [(Live σ.dom.e.x.ix x, .forbidden), (σ.proto.rev x = some snapRev, .stale),
       (SnapshotOK σ x snapRev snap ev? evRef?, .stale), (L, .invalid)]
  | .register _ d =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden),
       (H.DefValid d ∧ d.iface.config.WellFormed, .invalid), (L, .conflict)]
  | .publish k =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden),
       ((σ.dom.reg.history k).isSome, .unknown), (L, .conflict)]
  | .deprecate k =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden),
       ((σ.dom.reg.history k).isSome, .unknown), (L, .conflict)]
  | .retire k =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden),
       ((σ.dom.reg.history k).isSome, .unknown), (¬ InUse σ.dom.env k, .in_use), (L, .conflict)]
  | .preview _ _ _ _ _ _ =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), (L, .invalid)]
  | .createScope _ =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), (L, .conflict)]
  | .revokeScope s =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), (σ.dom.scopes s, .unknown), (L, .invalid)]
  | .restrict y _ =>
      [(Live σ.dom.e.x.ix x ∧ (x = root ∨ GrantOK P σ x y .restrict ∨ P.authorized σ x q.op), .forbidden),
       (L, .invalid)]
  | .grantAccess rec target r =>
      [(Live σ.dom.e.x.ix x ∧ P.delegate_auth σ x rec target r, .forbidden), (L, .invalid)]
  | .revokeAccess rec target r =>
      [(Live σ.dom.e.x.ix x ∧ (x = root ∨ x = rec ∨ x = target ∨ P.authorized σ x q.op), .forbidden),
       ((rec, target, r) ∈ σ.dom.e.x.grants, .unknown), (L, .invalid)]
  | .putObject o _ =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), (¬ σ.dom.allocO o, .conflict), (L, .invalid)]
  | .pinObject o =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), ((σ.dom.objs o).isSome, .unknown), (L, .invalid)]
  | .unpinObject _ =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), (L, .unknown)]
  | .gcObject o =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), ((σ.dom.objs o).isSome, .unknown),
       (¬ Retained H σ.dom.e σ.dom.env σ.dom.pins σ.proto.receipts o, .in_use), (L, .invalid)]
  | .accessObject o mode =>
      [(Live σ.dom.e.x.ix x ∧ P.accessObj_auth σ x o mode, .forbidden), ((σ.dom.objs o).isSome, .unknown), (L, .invalid)]
  | .authenticate _ _ =>
      [(Live σ.dom.e.x.ix x ∧ P.authorized σ x q.op, .forbidden), (L, .invalid)]
  | .revokeSession _ _ => [(L, .forbidden)]
  | .registerWorker _ _ => [(L, .conflict)]
  | .disconnectWorker _ => [(L, .unknown)]
  | .assignWorker _ _ _ => [(L, .not_assignable)]
  | .releaseAssignment _ => [(L, .invalid)]
  | .beginExternalDispatch i =>
      [(Live σ.dom.e.x.ix x ∧ Pin σ.dom.e.x x i, .forbidden),
       (∃ w ep wc ex d, σ.proto.assign x = some ⟨w, ep⟩ ∧ σ.proto.workers w = some wc ∧
          σ.dom.env x = some ex ∧ σ.dom.reg.history ex.frozen.key = some d ∧
          (∀ c, c ∈ d.iface.requires → ex.ceiling.caps c ∧ wc.provides c) ∧
          σ.dom.scopes ex.frozen.scope ∧ P.extDispatch_auth σ x i, .forbidden),
       (σ.proto.delivery i = none, .conflict), (L, .invalid)]
  | .recoverCrash => [(L, .forbidden)]

/-- Operational refusal reason chosen by `StepFull`: the first violated staged guard. -/
noncomputable def refusalReasonOf {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (P : FullAuthPolicy PM) (σ : FullState PM) (q : CoreReq PM) : RefusalReason :=
  firstFail (stagedGuards H P σ q)

theorem firstFail_mem_or_invalid : ∀ (gs : List (Prop × RefusalReason)),
    firstFail gs = .invalid ∨ ∃ p, (p, firstFail gs) ∈ gs
  | [] => Or.inl rfl
  | (p, r) :: gs => by
    unfold firstFail
    split
    · rcases firstFail_mem_or_invalid gs with h | ⟨p', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨p', List.mem_cons_of_mem _ h⟩
    · exact Or.inr ⟨p, List.mem_cons_self⟩

/-- If every guard holds, staged validation reports nothing; the table is coherent with `Legal`:
    a request is refused with a guard reason only when `¬ Legal` (the last guard). -/
theorem firstFail_last_legal {gs : List (Prop × RefusalReason)} {p : Prop} {r : RefusalReason}
    (hlast : (p, r) ∈ gs) (hp : ¬ p) : ∃ p' r', (p', r') ∈ gs ∧ ¬ p' ∧ firstFail gs = r' := by
  induction gs with
  | nil => cases hlast
  | cons hd gs ih =>
    rcases hd with ⟨p0, r0⟩
    unfold firstFail
    by_cases h0 : p0
    · rw [show (if p0 then firstFail gs else r0) = firstFail gs from ite_eq_left h0]
      rcases List.mem_cons.mp hlast with he | hm
      · cases he; exact absurd h0 hp
      · rcases ih hm with ⟨p', r', hm', hn', heq⟩
        exact ⟨p', r', List.mem_cons_of_mem _ hm', hn', heq⟩
    · rw [show (if p0 then firstFail gs else r0) = r0 from ite_eq_right h0]
      exact ⟨p0, r0, List.mem_cons_self, h0, rfl⟩

theorem refusalReasonOf_ne_unauthenticated {PM : ProviderModel Value}
    (H : CoreProviderHooks PM) (P : FullAuthPolicy PM) (σ : FullState PM) (q : CoreReq PM) :
    refusalReasonOf H P σ q ≠ .unauthenticated := by
  unfold refusalReasonOf
  rcases firstFail_mem_or_invalid (stagedGuards H P σ q) with h | ⟨p, h⟩
  · rw [h]; decide
  · intro heq; rw [heq] at h
    unfold stagedGuards at h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · cases h
    · cases hop : q.op with
      | effect eff => rw [hop] at h; cases eff <;> simp at h
      | _ => rw [hop] at h; simp at h

/-! ### 6. Fresh Domain/Protocol Execution Relation `FreshCommit` (All 3 D2 Classes + `ProviderCommit`) -/

/-- Fresh legal execution transition `FreshCommit` (before durable receipt recording). -/
inductive FreshCommit {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM) :
    FullState PM → GhostRes Value → CoreReq PM → FullState PM → GhostRes Value → Option Value → Prop where

  -- Class E direct effect
  | effect {σ g q eff σ' g' v}
      (hop : q.op = .effect eff)
      (hcls : IngressClassOK q)
      (he : CoreEffectStep H P q.ingress.exec eff σ g σ' g' v) :
      FreshCommit H P σ g q (applyRevUpdate σ σ') g' v

  -- Class I: `EngineDefault` (non-reference event)
  | engineDefaultNonRef {σ g q ev qs b}
      (hop : q.op = .engineDefault ev)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hb : σ.dom.e.k q.ingress.exec = some b)
      (hundecl : PM.Declared b.kind b.spec ev = false)
      (hq : σ.dom.e.x.q q.ingress.exec = some qs)
      (hsel : Selectable qs ev)
      (hnoRef : ∀ n s body i, ev = .msgEv n s body → ¬ RefOf σ.dom.e.x q.ingress.exec n i) :
      FreshCommit H P σ g q (applyRevUpdate σ (withDomE σ (processEventE σ.dom.e q.ingress.exec ev))) g none

  -- Class I: `EngineDefault` (undeclared `MsgEv` with `RefOf` → rejects interaction)
  | engineDefaultReject {σ g q n s body i obs qs b}
      (hop : q.op = .engineDefault (.msgEv n s body))
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hb : σ.dom.e.k q.ingress.exec = some b)
      (hundecl : PM.Declared b.kind b.spec (.msgEv n s body) = false)
      (hq : σ.dom.e.x.q q.ingress.exec = some qs)
      (hsel : Selectable qs (.msgEv n s body))
      (href : σ.dom.e.x.ix i = some (.open_ (.queued q.ingress.exec n) obs)) :
      FreshCommit H P σ g q
        (applyRevUpdate σ (collectFull (withDomEClearDeliv σ (engineDefaultRejectRaw σ.dom.e q.ingress.exec n s body i obs) i)))
        (collectGhost (engineDefaultRejectRaw σ.dom.e q.ingress.exec n s body i obs).x (upd g i (some (.rejected, none))))
        none

  -- Unified `ProviderCommit` Transaction Envelope (`D2` §3.1)
  | providerCommit {σ g q snapRev snap ev? evRef? newB? es b bNew σB gB}
      (hop : q.op = .providerCommit snapRev snap ev? evRef? newB? es)
      (hcls : IngressClassOK q)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hsnap : SnapshotOK σ q.ingress.exec snapRev snap ev? evRef?)
      (hb : σ.dom.e.k q.ingress.exec = some b)
      (hev : ∀ ev, ev? = some ev → PM.Declared b.kind b.spec ev = true ∧
        ∃ qs, σ.dom.e.x.q q.ingress.exec = some qs ∧ Selectable qs ev)
      (hctx : CtxChoiceOK H σ b ev? newB? bNew)
      (hbatch : CoreBatchStep H P q.ingress.exec es (providerPreBatch σ q.ingress.exec ev? bNew) g σB gB) :
      FreshCommit H P σ g q (applyRevUpdate σ σB) gB none

  -- Class M/P: Registry (`D2` §4.1–§4.3)
  | registerNew {σ g q k d}
      (hop : q.op = .register k d)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hdef : H.DefValid d ∧ d.iface.config.WellFormed)
      (hnew : σ.dom.reg.history k = none) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with reg := {
            history := upd σ.dom.reg.history k (some d)
            status  := upd σ.dom.reg.status k (some .registered) } } }
        g (some (encDefKey k))

  | registerIdemp {σ g q k d}
      (hop : q.op = .register k d)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hdef : H.DefValid d ∧ d.iface.config.WellFormed)
      (hsame : σ.dom.reg.history k = some d)
      (hnotret : σ.dom.reg.status k ≠ some .retired) :
      FreshCommit H P σ g q σ g (some (encDefKey k))

  | publish {σ g q k}
      (hop : q.op = .publish k)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hreg : σ.dom.reg.status k = some .registered) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with reg := { σ.dom.reg with
            status := upd σ.dom.reg.status k (some .published) } } }
        g none

  | deprecate {σ g q k}
      (hop : q.op = .deprecate k)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hpub : σ.dom.reg.status k = some .published) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with reg := { σ.dom.reg with
            status := upd σ.dom.reg.status k (some .deprecated) } } }
        g none

  | retire {σ g q k}
      (hop : q.op = .retire k)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hst : σ.dom.reg.status k = some .registered ∨ σ.dom.reg.status k = some .deprecated)
      (hnuse : ¬ InUse σ.dom.env k) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with reg := { σ.dom.reg with
            status := upd σ.dom.reg.status k (some .retired) } } }
        g none

  /-- `Preview` (`D2` §4.3): pure `BuildEnv`; replies `Accepted(Some(enc(previewEnv)))`. -/
  | preview {σ g q k scope aReq cProf cOv lam bChild eChild d v}
      (hop : q.op = .preview k scope aReq cProf cOv lam)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hscope : σ.dom.scopes scope)
      (hpub : σ.dom.reg.inCatalogue k)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
        (parentCeiling σ q.ingress.exec aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
        (fun k' => σ.dom.reg.inCatalogue k') lam cProf cOv bChild eChild)
      (hd : σ.dom.reg.history k = some d)
      (henc : PreviewEnc d eChild v) :
      FreshCommit H P σ g q σ g (some v)

  -- Class M/P: Scopes & Authority (`D2` §5.1–§5.3)
  | createScope {σ g q s}
      (hop : q.op = .createScope s)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hfresh : ¬ σ.dom.scopes s) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with scopes := fun s' => s' = s ∨ σ.dom.scopes s' } }
        g (some (encScopeId s))

  | revokeScope {σ g q s is}
      (hop : q.op = .revokeScope s)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hact : σ.dom.scopes s)
      (his : IsScopeObligations σ s is) :
      FreshCommit H P σ g q
        (applyRevUpdate σ (collectFull
          { σ with dom := { σ.dom with
              e      := cancelListE σ.dom.e is
              scopes := fun s' => s' ≠ s ∧ σ.dom.scopes s' } }))
        (collectGhost (cancelListE σ.dom.e is).x (cancelListGhost σ.dom.e.x g is))
        none

  | restrict {σ g q y aNew ey}
      (hop : q.op = .restrict y aNew)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hly : Live σ.dom.e.x.ix y) (hyne : y ≠ root)
      (hey : σ.dom.env y = some ey)
      (hauth : q.ingress.exec = root ∨ GrantOK P σ q.ingress.exec y .restrict ∨
        P.authorized σ q.ingress.exec q.op) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with
            e   := revokeGrants σ.dom.e (restrictPruned P σ y (ey.ceiling.meet aNew))
            env := upd σ.dom.env y (some { ey with ceiling := ey.ceiling.meet aNew }) } }
        g none

  | grantAccess {σ g q rec target r}
      (hop : q.op = .grantAccess rec target r)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hlr : Live σ.dom.e.x.ix rec) (hlt : Live σ.dom.e.x.ix target)
      (hauth : P.delegate_auth σ q.ingress.exec rec target r)
      (hceil : ∀ er, σ.dom.env rec = some er → P.rightWithin er.ceiling target r)
      (htgt : P.targetPermits σ rec target r) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with e := addGrant σ.dom.e rec target r } }
        g none

  | revokeAccess {σ g q rec target r}
      (hop : q.op = .revokeAccess rec target r)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hmem : (rec, target, r) ∈ σ.dom.e.x.grants)
      (hauth : q.ingress.exec = root ∨ q.ingress.exec = rec ∨ q.ingress.exec = target ∨
        P.authorized σ q.ingress.exec q.op) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with e := revokeGrants σ.dom.e [(rec, target, r)] } }
        g none

  -- Class M/P: Data & Objects (`D2` §5.4)
  | putObject {σ g q o ometa}
      (hop : q.op = .putObject o ometa)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hfresh : ¬ σ.dom.allocO o) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with
            objs   := upd σ.dom.objs o (some ometa)
            allocO := fun o' => o' = o ∨ σ.dom.allocO o' } }
        g (some (Value.ref o))

  | pinObject {σ g q o}
      (hop : q.op = .pinObject o)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hobj : (σ.dom.objs o).isSome) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with pins := fun o' => o' = o ∨ σ.dom.pins o' } }
        g none

  | unpinObject {σ g q o}
      (hop : q.op = .unpinObject o)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hpin : σ.dom.pins o) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with pins := fun o' => o' ≠ o ∧ σ.dom.pins o' } }
        g none

  | gcObject {σ g q o}
      (hop : q.op = .gcObject o)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hobj : (σ.dom.objs o).isSome)
      (hnret : ¬ Retained H σ.dom.e σ.dom.env σ.dom.pins σ.proto.receipts o) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with objs := upd σ.dom.objs o none } }
        g none

  | accessObject {σ g q o mode}
      (hop : q.op = .accessObject o mode)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hobj : (σ.dom.objs o).isSome)
      (hauth : P.accessObj_auth σ q.ingress.exec o mode) :
      FreshCommit H P σ g q σ g none

  -- Class M/P: Runtime, Sessions & Recovery (`D2` §6.1–§6.5)
  | authenticate {σ g q actor u b}
      (hop : q.op = .authenticate actor u)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec q.op)
      (hlu : Live σ.dom.e.x.ix u)
      (hb : σ.dom.e.k u = some b) (hka : b.kind = .auth) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            sessions := fun a' u' => (a' = actor ∧ u' = u) ∨ σ.proto.sessions a' u' } }
        g none

  | revokeSession {σ g q actor u}
      (hop : q.op = .revokeSession actor u)
      (hauth : ((∃ rid, q.ingress = .external actor rid u) ∧ σ.proto.sessions actor u) ∨
        (Live σ.dom.e.x.ix q.ingress.exec ∧ P.authorized σ q.ingress.exec q.op)) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            sessions := fun a' u' => ¬ (a' = actor ∧ u' = u) ∧ σ.proto.sessions a' u' } }
        g none

  | registerWorker {σ g q w cap}
      (hop : q.op = .registerWorker w cap)
      (hcls : IngressClassOK q)
      (hfresh : σ.proto.workers w = none) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with workers := upd σ.proto.workers w (some cap) } }
        g none

  | disconnectWorker {σ g q w}
      (hop : q.op = .disconnectWorker w)
      (hcls : IngressClassOK q)
      (hconn : (σ.proto.workers w).isSome) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            workers  := upd σ.proto.workers w none
            assign   := fun y => match σ.proto.assign y with
              | some ae => if ae.worker == w then none else some ae
              | none    => none
            delivery := releaseDelivery H σ (fun _ w' _ => w' = w) } }
        g none

  | assignWorker {σ g q y w recovery ep wc}
      (hop : q.op = .assignWorker y w recovery)
      (hcls : IngressClassOK q)
      (hly : Live σ.dom.e.x.ix y)
      (hunass : σ.proto.assign y = none)
      (hrec : recovery = true → ∃ i, HoldsOpen σ.dom.e.x y i)
      (hep : σ.proto.nextEpoch y = some ep)
      (hwc : σ.proto.workers w = some wc)
      (hmatch : ∀ ey d, σ.dom.env y = some ey → σ.dom.reg.history ey.frozen.key = some d →
        wc.offers d.impl.implId ∧
        if recovery
        then (∀ c, H.requiresRec d c → ey.ceiling.caps c ∧ wc.provides c)
        else (∀ c, c ∈ d.iface.requires → ey.ceiling.caps c ∧ wc.provides c)) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            assign    := upd σ.proto.assign y (some ⟨w, ep⟩)
            nextEpoch := upd σ.proto.nextEpoch y (some (ep + 1)) } }
        g (some (encNat ep))

  | releaseAssignment {σ g q y w ep}
      (hop : q.op = .releaseAssignment y)
      (hcls : IngressClassOK q)
      (hly : Live σ.dom.e.x.ix y)
      (hass : σ.proto.assign y = some ⟨w, ep⟩) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            assign   := upd σ.proto.assign y none
            delivery := releaseDelivery H σ (fun y' w' ep' => y' = y ∧ w' = w ∧ ep' = ep) } }
        g none

  | beginExternalDispatch {σ g q i w ep wc ex d}
      (hop : q.op = .beginExternalDispatch i)
      (hcls : IngressClassOK q)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hpin : Pin σ.dom.e.x q.ingress.exec i)
      (hass : σ.proto.assign q.ingress.exec = some ⟨w, ep⟩)
      (hwc : σ.proto.workers w = some wc)
      (hex : σ.dom.env q.ingress.exec = some ex)
      (hd : σ.dom.reg.history ex.frozen.key = some d)
      (hreq : ∀ c, c ∈ d.iface.requires → ex.ceiling.caps c ∧ wc.provides c)
      (hscope : σ.dom.scopes ex.frozen.scope)
      (hext : P.extDispatch_auth σ q.ingress.exec i)
      (hdel : σ.proto.delivery i = none) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            delivery := upd σ.proto.delivery i (some (.dispatched q.ingress.exec w ep)) } }
        g none

  | recoverCrash {σ g q}
      (hop : q.op = .recoverCrash)
      (hcls : IngressClassOK q) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            workers  := fun _ => none
            assign   := fun _ => none
            delivery := releaseDelivery H σ (fun _ _ _ => True) } }
        g none

/-! ### 6b. Foundational lemmas over the Core definitions (Phase C.1) -/

theorem GrantOK.mem {PM : ProviderModel Value} {P : FullAuthPolicy PM} {σ : FullState PM}
    {x y : ExecId} {r : AccessRight} (h : GrantOK P σ x y r) : (x, y, r) ∈ σ.dom.e.x.grants := h.1

/-- Under composition validity, every grant held by its holder is a valid `GrantOK` (`D1.5` §1.2, §5). -/
theorem grantOK_of_validComp {PM : ProviderModel Value} {P : FullAuthPolicy PM} {σ : FullState PM}
    (hc : ValidComp P.rightWithin σ.dom.reg σ.dom.e σ.dom.env σ.dom.scopes)
    {x y : ExecId} {r : AccessRight} (hm : (x, y, r) ∈ σ.dom.e.x.grants) : GrantOK P σ x y r :=
  ⟨hm, fun ex hex => hc.grants_within x y r hm ex hex⟩

/-- Under composition validity, every execution's scope is active. -/
theorem scopeActive_of_validComp {PM : ProviderModel Value} {RW : Authority → ExecId → AccessRight → Prop}
    {σ : FullState PM} (hc : ValidComp RW σ.dom.reg σ.dom.e σ.dom.env σ.dom.scopes) (x : ExecId) :
    ScopeActive σ x :=
  fun ex hex => hc.env_scope_live x ex hex

theorem mem_restrictPruned {PM : ProviderModel Value} {P : FullAuthPolicy PM} {σ : FullState PM}
    {y : ExecId} {aNew : Authority} {gr : ExecId × ExecId × AccessRight} :
    gr ∈ restrictPruned P σ y aNew ↔ gr ∈ σ.dom.e.x.grants ∧ gr.1 = y ∧ ¬ P.rightWithin aNew gr.2.1 gr.2.2 := by
  unfold restrictPruned; simp

/-- After `Restrict` pruning, every remaining grant of the restricted recipient lies within the new ceiling,
    and grants of other holders are unchanged (`D2` §5.2). -/
theorem grants_after_restrict {PM : ProviderModel Value} {P : FullAuthPolicy PM} {σ : FullState PM}
    {y : ExecId} {aNew : Authority} {x z : ExecId} {r : AccessRight}
    (hm : (x, z, r) ∈ (revokeGrants σ.dom.e (restrictPruned P σ y aNew)).x.grants) :
    (x, z, r) ∈ σ.dom.e.x.grants ∧ (x = y → P.rightWithin aNew z r) := by
  rw [mem_revokeGrants, mem_restrictPruned] at hm
  refine ⟨hm.1, fun hxy => ?_⟩
  exact Classical.byContradiction fun hn => hm.2 ⟨hm.1, hxy, hn⟩

/-- A released delivery entry existed before; it is either unchanged or became `Uncertain` (`D2` §6.2–§6.5). -/
theorem releaseDelivery_some {PM : ProviderModel Value} {H : CoreProviderHooks PM} {σ : FullState PM}
    {sel : ExecId → WorkerId → Nat → Prop} {i : IxId} {ds : DispatchState}
    (h : releaseDelivery H σ sel i = some ds) :
    σ.proto.delivery i = some ds ∨ (ds = .uncertain ∧ (σ.proto.delivery i).isSome) := by
  unfold releaseDelivery at h
  cases hd : σ.proto.delivery i with
  | none => rw [hd] at h; cases h
  | some d0 =>
    rw [hd] at h
    cases d0 with
    | uncertain => exact Or.inl h
    | dispatched y w ep =>
      dsimp only at h
      split at h
      · split at h
        · cases h
        · cases h; exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl h

/-- Recording a receipt changes only `Receipts` (`S3-b`). -/
theorem recordReceipt_frame {PM : ProviderModel Value} (σ : FullState PM) (q : CoreReq PM) (rep : Reply) :
    (recordReceipt σ q rep).dom = σ.dom ∧
    (recordReceipt σ q rep).proto.sessions = σ.proto.sessions ∧
    (recordReceipt σ q rep).proto.workers = σ.proto.workers ∧
    (recordReceipt σ q rep).proto.assign = σ.proto.assign ∧
    (recordReceipt σ q rep).proto.nextEpoch = σ.proto.nextEpoch ∧
    (recordReceipt σ q rep).proto.delivery = σ.proto.delivery ∧
    (recordReceipt σ q rep).proto.rev = σ.proto.rev := by
  unfold recordReceipt; cases q.ingress.reqKey? <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recordReceipt_projE {PM : ProviderModel Value} (σ : FullState PM) (q : CoreReq PM) (rep : Reply) :
    (recordReceipt σ q rep).projE = σ.projE := by
  unfold SigmaFull.projE; rw [(recordReceipt_frame σ q rep).1]

theorem withDomE_projE {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM) :
    (withDomE σ eRaw).projE = eRaw := rfl

theorem withDomEClearDeliv_projE {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM)
    (i : IxId) : (withDomEClearDeliv σ eRaw i).projE = eRaw := rfl

theorem withFreshChild_projE {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM)
    (y : ExecId) (eChild : ExecEnv) : (withFreshChild σ eRaw y eChild).projE = eRaw := rfl

/-- An unkeyed request records nothing. -/
theorem recordReceipt_unkeyed {PM : ProviderModel Value} {σ : FullState PM} {q : CoreReq PM} {rep : Reply}
    (h : q.ingress.reqKey? = none) : recordReceipt σ q rep = σ := by
  unfold recordReceipt; rw [h]

/-- A keyed request records exactly `(content(q), reply)` under its key. -/
theorem recordReceipt_key {PM : ProviderModel Value} {σ : FullState PM} {q : CoreReq PM} {rep : Reply}
    {k : RequestKey} (h : q.ingress.reqKey? = some k) :
    (recordReceipt σ q rep).proto.receipts k = some ⟨q.content, rep⟩ := by
  unfold recordReceipt; rw [h]; exact upd_eq _ _ _

/-- Receipts under every other key are unchanged. -/
theorem recordReceipt_other {PM : ProviderModel Value} {σ : FullState PM} {q : CoreReq PM} {rep : Reply}
    {k : RequestKey} (hk : q.ingress.reqKey? ≠ some k) :
    (recordReceipt σ q rep).proto.receipts k = σ.proto.receipts k := by
  unfold recordReceipt
  cases h : q.ingress.reqKey? with
  | none => rfl
  | some k' =>
    have hne : k ≠ k' := fun e => hk (by rw [h, e])
    exact upd_ne _ _ hne

/-- Fresh-key insertion never overwrites: if the request's key was unused, every previous receipt is preserved
    (`S3-b` permanent receipts, `TF-2`). -/
theorem recordReceipt_preserves_previous {PM : ProviderModel Value} {σ : FullState PM} {q : CoreReq PM}
    {rep : Reply} (hfresh : q.ingress.reqKey?.bind σ.proto.receipts = none)
    {k : RequestKey} {entry : ReceiptEntry (CoreContent PM)} (hk : σ.proto.receipts k = some entry) :
    (recordReceipt σ q rep).proto.receipts k = some entry := by
  have hne : q.ingress.reqKey? ≠ some k := by
    intro h; rw [h] at hfresh; simp [hk] at hfresh
  rw [recordReceipt_other hne, hk]

/-- Receipt retention (`S3-b`, `D2` §1.0, `G-ret-1`): recording `rep` preserves `ValidFull` provided every reference of
    an `Accepted(Some(v))` reply exists in the object store of the state being recorded — i.e. the POST-operation
    state (for `PutObject`, the state already containing the fresh object). Refused replies and `Accepted(none)`
    contribute no roots. No claim is made for replies with invalid references. -/
theorem recordReceipt_preserves_validFull {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {RW : Authority → ExecId → AccessRight → Prop} {σ : FullState PM} {q : CoreReq PM} {rep : Reply}
    (hv : ValidFull H RW σ)
    (hrefs : ∀ v, rep = .accepted (some v) → ∀ o ∈ v.refs, (σ.dom.objs o).isSome) :
    ValidFull H RW (recordReceipt σ q rep) := by
  unfold recordReceipt
  cases hkey : q.ingress.reqKey? with
  | none => exact hv
  | some key =>
    dsimp only
    refine {
      ve     := hv.ve
      vreg   := hv.vreg
      vcomp  := hv.vcomp
      vproto := {
        sessions_auth  := hv.vproto.sessions_auth
        nextEpoch_dom  := hv.vproto.nextEpoch_dom
        rev_dom        := hv.vproto.rev_dom
        assign_valid   := hv.vproto.assign_valid
        delivery_valid := hv.vproto.delivery_valid
      }
      vdata  := {
        objs_sub_alloc := hv.vdata.objs_sub_alloc
        retained_live := fun o ho => by
          rcases ho with hlive | hpin | ⟨k', entry, v, hk', hrep, hmem⟩
          · exact hv.vdata.retained_live o (Or.inl hlive)
          · exact hv.vdata.retained_live o (Or.inr (Or.inl hpin))
          · dsimp only at hk'
            by_cases hkeq : k' = key
            · subst hkeq
              rw [upd_eq] at hk'; cases hk'
              exact hrefs v hrep o hmem
            · rw [upd_ne _ _ hkeq] at hk'
              exact hv.vdata.retained_live o (Or.inr (Or.inr ⟨k', entry, v, hk', hrep, hmem⟩))
      }
    }


/-! ### 6c. State transformation lemmas: `withDomE`, `withDomEClearDeliv`, `withFreshChild` (Phase C.2) -/

/-- `withDomE` replaces only `Σ_E`; every other domain and protocol component is unchanged. -/
theorem withDomE_frame {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM) :
    (withDomE σ eRaw).dom = { σ.dom with e := eRaw } ∧ (withDomE σ eRaw).proto = σ.proto := ⟨rfl, rfl⟩

/-- `withDomEClearDeliv` replaces `Σ_E` and clears exactly `Delivery(i)`. -/
theorem withDomEClearDeliv_frame {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM)
    (i : IxId) :
    (withDomEClearDeliv σ eRaw i).dom = { σ.dom with e := eRaw } ∧
    (withDomEClearDeliv σ eRaw i).proto = { σ.proto with delivery := upd σ.proto.delivery i none } :=
  ⟨rfl, rfl⟩

/-- Fresh-child initialization (`D2` §1.5 `RealizeOpen(Fresh)`): `ℰ'(y) := Env_y`, `NextEpoch'(y) := 0`,
    `rev'(y) := 0`, all other entries and components unchanged. -/
theorem withFreshChild_lookup {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM)
    (y : ExecId) (eChild : ExecEnv) :
    (withFreshChild σ eRaw y eChild).dom.env y = some eChild ∧
    (withFreshChild σ eRaw y eChild).proto.nextEpoch y = some 0 ∧
    (withFreshChild σ eRaw y eChild).proto.rev y = some 0 ∧
    (∀ z, z ≠ y → (withFreshChild σ eRaw y eChild).dom.env z = σ.dom.env z ∧
                  (withFreshChild σ eRaw y eChild).proto.nextEpoch z = σ.proto.nextEpoch z ∧
                  (withFreshChild σ eRaw y eChild).proto.rev z = σ.proto.rev z) := by
  refine ⟨upd_eq _ _ _, upd_eq _ _ _, upd_eq _ _ _, fun z hz => ⟨upd_ne _ _ hz, upd_ne _ _ hz, upd_ne _ _ hz⟩⟩

theorem withFreshChild_frame {PM : ProviderModel Value} (σ : FullState PM) (eRaw : SigmaE Value PM)
    (y : ExecId) (eChild : ExecEnv) :
    (withFreshChild σ eRaw y eChild).dom.reg = σ.dom.reg ∧
    (withFreshChild σ eRaw y eChild).dom.scopes = σ.dom.scopes ∧
    (withFreshChild σ eRaw y eChild).dom.objs = σ.dom.objs ∧
    (withFreshChild σ eRaw y eChild).dom.allocO = σ.dom.allocO ∧
    (withFreshChild σ eRaw y eChild).dom.pins = σ.dom.pins ∧
    (withFreshChild σ eRaw y eChild).proto.sessions = σ.proto.sessions ∧
    (withFreshChild σ eRaw y eChild).proto.workers = σ.proto.workers ∧
    (withFreshChild σ eRaw y eChild).proto.assign = σ.proto.assign ∧
    (withFreshChild σ eRaw y eChild).proto.delivery = σ.proto.delivery ∧
    (withFreshChild σ eRaw y eChild).proto.receipts = σ.proto.receipts :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Validity after `Collect_full` of a raw state that changes only `Σ_E` (and possibly `Delivery`) of a valid `σ`
    — the shape of `withDomE` / `withDomEClearDeliv`. Obligations are stated only for the raw state's live
    executions; the raw state itself is never required to be valid. -/
theorem validFull_collect_of_domE {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {RW : Authority → ExecId → AccessRight → Prop} {σ raw : FullState PM}
    (hv : ValidFull H RW σ)
    (hdom : raw.dom = { σ.dom with e := raw.dom.e })
    (hproto : raw.proto = { σ.proto with delivery := raw.proto.delivery })
    (hve : ValidE (collectE raw.dom.e))
    (hlive : ∀ z, Live raw.dom.e.x.ix z → Live σ.dom.e.x.ix z)
    (hk : ∀ z b0, Live raw.dom.e.x.ix z → σ.dom.e.k z = some b0 →
      ∃ b, raw.dom.e.k z = some b ∧ b.kind = b0.kind ∧ HEq b.spec b0.spec)
    (hgr : ∀ g, g ∈ raw.dom.e.x.grants → g ∈ σ.dom.e.x.grants)
    (hroots : ∀ o, RootsLive H raw.dom.e σ.dom.env o → (σ.dom.objs o).isSome)
    (hdel : ∀ i l obs ds, raw.dom.e.x.ix i = some (.open_ l obs) → Live raw.dom.e.x.ix i.owner →
      raw.proto.delivery i = some ds →
      match ds with
      | .uncertain => True
      | .dispatched x w ep => Pin raw.dom.e.x x i ∧ raw.proto.assign x = some ⟨w, ep⟩) :
    ValidFull H RW (collectFull raw) := by
  have hreg : raw.dom.reg = σ.dom.reg := (congrArg SigmaDom.reg hdom).trans rfl
  have henv : raw.dom.env = σ.dom.env := (congrArg SigmaDom.env hdom).trans rfl
  have hsc : raw.dom.scopes = σ.dom.scopes := (congrArg SigmaDom.scopes hdom).trans rfl
  have hobj : raw.dom.objs = σ.dom.objs := (congrArg SigmaDom.objs hdom).trans rfl
  have hal : raw.dom.allocO = σ.dom.allocO := (congrArg SigmaDom.allocO hdom).trans rfl
  have hpin : raw.dom.pins = σ.dom.pins := (congrArg SigmaDom.pins hdom).trans rfl
  have hses : raw.proto.sessions = σ.proto.sessions := (congrArg SigmaProto.sessions hproto).trans rfl
  have hwk : raw.proto.workers = σ.proto.workers := (congrArg SigmaProto.workers hproto).trans rfl
  have has : raw.proto.assign = σ.proto.assign := (congrArg SigmaProto.assign hproto).trans rfl
  have hne : raw.proto.nextEpoch = σ.proto.nextEpoch := (congrArg SigmaProto.nextEpoch hproto).trans rfl
  have hrv : raw.proto.rev = σ.proto.rev := (congrArg SigmaProto.rev hproto).trans rfl
  have hrc : raw.proto.receipts = σ.proto.receipts := (congrArg SigmaProto.receipts hproto).trans rfl
  refine validFull_of_collectFull_ve hve (hreg ▸ hv.vreg) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdel
  · intro x hl
    rw [henv, hv.vcomp.env_dom x]
    exact ⟨fun h => h.2, fun h => ⟨hlive x hl, h⟩⟩
  · intro x e hl he
    rw [henv] at he; rw [hreg]
    rcases hv.vcomp.env_def_match x e he with ⟨d, st, b0, hd, hst, hnr, hk0, hkd, hsp⟩
    rcases hk x b0 hl hk0 with ⟨b, hb, hkb, hsb⟩
    exact ⟨d, st, b, hd, hst, hnr, hb, hkb.trans hkd, hsb.trans hsp⟩
  · intro x e _ he; rw [henv] at he; rw [hsc]; exact hv.vcomp.env_scope_live x e he
  · intro x e d _ he hd; rw [henv] at he; rw [hreg] at hd ⊢; exact hv.vcomp.env_bindings x e d he hd
  · intro x e k _ he hc; rw [henv] at he; rw [hreg]; exact hv.vcomp.env_cands_live x e k he hc
  · intro x e d _ he hd; rw [henv] at he; rw [hreg] at hd; exact hv.vcomp.env_cfg_valid x e d he hd
  · intro x y rt hm _ e he; rw [henv] at he; exact hv.vcomp.grants_within x y rt (hgr _ hm) e he
  · refine ⟨fun o h => by rw [hal]; rw [hobj] at h; exact hv.vdata.objs_sub_alloc o h, fun o ho => ?_⟩
    rw [hobj]
    rcases ho with hl | hp | hr
    · rw [henv] at hl; exact hroots o hl
    · rw [hpin] at hp; exact hv.vdata.retained_live o (Or.inr (Or.inl hp))
    · rw [hrc] at hr; exact hv.vdata.retained_live o (Or.inr (Or.inr hr))
  · intro a u hl hs
    rw [hses] at hs
    rcases hv.vproto.sessions_auth a u hs with ⟨_, b0, hb0, hka⟩
    rcases hk u b0 hl hb0 with ⟨b, hb, hkb, _⟩
    exact ⟨b, hb, hkb.trans hka⟩
  · intro x hl; rw [hne]; exact (hv.vproto.nextEpoch_dom x).mpr (hlive x hl)
  · intro x hl; rw [hrv]; exact (hv.vproto.rev_dom x).mpr (hlive x hl)
  · intro x ae _ ha
    rw [has] at ha
    rcases hv.vproto.assign_valid x ae ha with ⟨_, ⟨wc, hwc, hoff⟩, hep⟩
    refine ⟨⟨wc, by rw [hwk]; exact hwc, fun e d he hd => ?_⟩, by rw [hne]; exact hep⟩
    rw [henv] at he; rw [hreg] at hd; exact hoff e d he hd

/-! ### 6d. Fresh-child coupling of Context, Environment and retained references (`BuildEnv`, Phase C.2) -/

/-- The child's context and environment are bound to the same registered, non-retired definition (`G-reg-10`). -/
theorem buildEnv_def_match {PM : ProviderModel Value} {H : CoreProviderHooks PM} {r : Registry PM}
    {objs : ObjectId → Option Unit} {k : DefKey} {scope : ScopeId} {Ap As Ab Aq : Authority}
    {cands : DefKey → Prop} {lam : LinkSpec} {cProf cOv : Option Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H r objs k scope Ap As Ab Aq cands lam cProf cOv bChild eChild) :
    ∃ d st, r.history eChild.frozen.key = some d ∧ r.status eChild.frozen.key = some st ∧ st ≠ .retired ∧
      bChild.kind = d.impl.kind ∧ HEq bChild.spec d.impl.spec := by
  rcases hb.def_exists with ⟨d, st, hd, hst, hnr, hkd, hsp, _⟩
  rw [hb.key_eq]; exact ⟨d, st, hd, hst, hnr, hkd, hsp⟩

/-- The child's frozen environment satisfies the composition-validity entry obligations (`D1.5` §5):
    valid frozen bindings, unconditional config schema validation, and live child candidates. -/
theorem buildEnv_comp_entry {PM : ProviderModel Value} {H : CoreProviderHooks PM} {r : Registry PM}
    {objs : ObjectId → Option Unit} {k : DefKey} {scope : ScopeId} {Ap As Ab Aq : Authority}
    {cands : DefKey → Prop} {lam : LinkSpec} {cProf cOv : Option Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H r objs k scope Ap As Ab Aq cands lam cProf cOv bChild eChild) :
    (∀ d, r.history eChild.frozen.key = some d →
      ValidFrozenBindings r d eChild.frozen.bindings ∧ ValModels (cfgValue eChild.frozen.cfg) d.iface.config.schema) ∧
    (∀ k', eChild.frozen.childCandidates k' →
      ∃ d st, r.history k' = some d ∧ r.status k' = some st ∧ st ≠ .retired) := by
  rcases hb.def_exists with ⟨d, _, hd, _, _, _, _, _, hsch, _, _, hlink, _, _⟩
  refine ⟨fun d' hd' => ?_, fun k' hc => ?_⟩
  · rw [hb.key_eq, hd] at hd'; cases hd'
    exact ⟨linkRel_implies_validFrozenBindings hlink, hsch⟩
  · rcases hb.cands_sub k' hc with ⟨_, hpub, hdom⟩
    rcases Option.isSome_iff_exists.mp hdom with ⟨dk, hdk⟩
    exact ⟨dk, .published, hdk, hpub, by decide⟩

/-- Every reference held by the child's frozen environment exists (`D2` §1.3 `ValidRetainedRefs` at construction):
    resolved `cfg_y`, frozen `childLink_y = λ_y`, and each new binding's `cfgOverride` and `childLink`. -/
theorem buildEnv_frozenRefs_valid {PM : ProviderModel Value} {H : CoreProviderHooks PM} {r : Registry PM}
    {objs : ObjectId → Option Unit} {k : DefKey} {scope : ScopeId} {Ap As Ab Aq : Authority}
    {cands : DefKey → Prop} {lam : LinkSpec} {cProf cOv : Option Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H r objs k scope Ap As Ab Aq cands lam cProf cOv bChild eChild) :
    ∀ o, FrozenRefs eChild.frozen o → (objs o).isSome := by
  rcases hb.def_exists with ⟨_, _, _, _, _, _, _, _, _, hrefs, _, hlink, hlam, _⟩
  rintro o (ho | ho | ⟨bid, b, hbb, ho | ho⟩)
  · cases hc : eChild.frozen.cfg with
    | none => rw [hc] at ho; cases ho
    | some v => rw [hc] at ho; exact hrefs v hc o ho
  · rw [hb.link_eq] at ho; exact hlam o ho
  · rcases hlink.1 bid b hbb with ⟨_, _, _, _, hcfg, _, _⟩
    cases hc : b.cfgOv with
    | none => rw [hc] at ho; cases ho
    | some v => rw [hc] at ho; exact hcfg v hc o ho
  · rcases hlink.1 bid b hbb with ⟨_, _, _, _, _, hcl, _⟩
    exact hcl o ho

/-- The child's initial context `c_{y,0} = Init_s(cfg_y)` references only objects of `cfg_y`, hence only existing
    objects (`G-exec-21`, `G-ret-1`). -/
theorem buildEnv_ctxRefs_valid {PM : ProviderModel Value} {H : CoreProviderHooks PM} {r : Registry PM}
    (hvreg : ValidRegistry H r)
    {objs : ObjectId → Option Unit} {k : DefKey} {scope : ScopeId} {Ap As Ab Aq : Authority}
    {cands : DefKey → Prop} {lam : LinkSpec} {cProf cOv : Option Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H r objs k scope Ap As Ab Aq cands lam cProf cOv bChild eChild) :
    ∀ o ∈ H.ctxRefs bChild.kind bChild.ctx, (objs o).isSome := by
  rcases hb.def_exists with ⟨d, _, hd, _, _, hkd, hsp, _, _, hrefs, ⟨c0, hc0, hctx⟩, _⟩
  intro o ho
  have ho' : o ∈ H.ctxRefs d.impl.kind c0 := by
    cases bChild; dsimp only at hkd hsp hctx ho
    subst hkd; cases hsp; cases hctx; exact ho
  rcases H.init_refs d _ c0 o (hvreg.def_valid k d hd).1 hc0 ho' with ⟨v, hv, hov⟩
  exact hrefs v hv o hov

/-- The child's initial context is a valid Provider context (`G-exec-2` typing of `K(y)`). -/
theorem buildEnv_ctx_valid {PM : ProviderModel Value} {H : CoreProviderHooks PM} {r : Registry PM}
    (hvreg : ValidRegistry H r)
    {objs : ObjectId → Option Unit} {k : DefKey} {scope : ScopeId} {Ap As Ab Aq : Authority}
    {cands : DefKey → Prop} {lam : LinkSpec} {cProf cOv : Option Value}
    {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H r objs k scope Ap As Ab Aq cands lam cProf cOv bChild eChild) :
    PM.CtxValid bChild.kind bChild.spec bChild.ctx := by
  rcases hb.def_exists with ⟨d, _, hd, _, _, hkd, hsp, _, _, _, ⟨c0, hc0, hctx⟩, _⟩
  have h0 := H.init_valid d _ c0 (hvreg.def_valid k d hd).1 hc0
  cases bChild; dsimp only at hkd hsp hctx
  subst hkd; cases hsp; cases hctx; exact h0

/-- Binding-attenuated child ceiling lies below the parent ceiling and the binding limit (`G-sec-1`, `G-link-10`). -/
theorem bindingChildCeiling_le {PM : ProviderModel Value} (P : FullAuthPolicy PM) (ex : ExecEnv)
    (fb : FrozenBinding) (aReq : Authority) :
    (bindingChildCeiling P ex fb aReq).le ex.ceiling ∧ (bindingChildCeiling P ex fb aReq).le fb.capLimit ∧
    (bindingChildCeiling P ex fb aReq).le aReq := by
  unfold bindingChildCeiling
  have h1 := Authority.meet_le_left ((ex.ceiling.meet (P.scopeCeiling ex.frozen.scope)).meet fb.capLimit) aReq
  have h2 := Authority.meet_le_right ((ex.ceiling.meet (P.scopeCeiling ex.frozen.scope)).meet fb.capLimit) aReq
  have h3 := Authority.meet_le_left (ex.ceiling.meet (P.scopeCeiling ex.frozen.scope)) fb.capLimit
  have h4 := Authority.meet_le_right (ex.ceiling.meet (P.scopeCeiling ex.frozen.scope)) fb.capLimit
  have h5 := Authority.meet_le_left ex.ceiling (P.scopeCeiling ex.frozen.scope)
  exact ⟨Authority.le_trans h1 (Authority.le_trans h3 h5), Authority.le_trans h1 h4, h2⟩

/-- The binding-path `BuildEnv` ceiling is exactly `bindingChildCeiling` (`D2` §4.5). -/
theorem buildEnv_binding_ceiling {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {σ : FullState PM} {ex : ExecEnv} {fb : FrozenBinding} {aReq : Authority} {lam : LinkSpec}
    {cProf cOv : Option Value} {bChild : Binding Value PM} {eChild : ExecEnv}
    (hb : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope ex.ceiling
      (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq (childPool σ ex) lam cProf cOv bChild eChild) :
    eChild.ceiling = bindingChildCeiling P ex fb aReq := hb.ceil_eq

theorem encFrozenBinding_refs (bid : BindingId) (b : FrozenBinding) :
    (encFrozenBinding bid b).refs = optValRefs b.cfgOv := by
  cases h : b.cfgOv <;>
    simp [encFrozenBinding, h, Value.refs, Value.refsFields, encDefKey, encNat, optValRefs]

/-- Every reference of a Preview reply is a frozen-environment root of the previewed environment. -/
theorem previewEnc_refs {PM : ProviderModel Value} {d : Definition PM} {e : ExecEnv} {v : Value}
    (h : PreviewEnc d e v) {o : ObjectId} (ho : o ∈ v.refs) : FrozenRefs e.frozen o := by
  rcases h with ⟨bl, _, hbl, rfl⟩
  have hstr : ∀ (xs : List CapId), Value.refsList (xs.map Value.str) = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons a t ih => simp [Value.refsList, Value.refs, ih]
  have hbls : ∀ (l : List (BindingId × FrozenBinding)), o ∈ Value.refsList (l.map (fun p => encFrozenBinding p.1 p.2)) →
      ∃ p ∈ l, o ∈ optValRefs p.2.cfgOv := by
    intro l; induction l with
    | nil => simp [Value.refsList]
    | cons p t ih =>
      intro hm
      simp only [List.map_cons, Value.refsList, List.mem_append] at hm
      rcases hm with hm | hm
      · rw [encFrozenBinding_refs] at hm; exact ⟨p, List.mem_cons_self, hm⟩
      · rcases ih hm with ⟨p', hp', ho'⟩; exact ⟨p', List.mem_cons_of_mem _ hp', ho'⟩
  simp only [Value.refs, Value.refsFields, List.mem_append, encDefKey, encScopeId, encNat, hstr,
    List.not_mem_nil, false_or, or_false, cfgValue_refs] at ho
  rcases ho with ho | ho
  · exact Or.inl ho
  · rcases hbls bl ho with ⟨⟨bid, b⟩, hp, hob⟩
    exact Or.inr (Or.inr ⟨bid, b, (hbl bid b).mpr hp, Or.inl hob⟩)

/-- The exact `RevokeScope` obligation list is duplicate-free and `≤_I`-sorted (as required by Kernel `cancelAll`). -/
theorem IsScopeObligations.nodup_sorted {PM : ProviderModel Value} {σ : FullState PM} {s : ScopeId}
    {is : List IxId} (h : IsScopeObligations σ s is) :
    is.Nodup ∧ is.Pairwise (fun a b => IxId.lt a b = true) := ⟨h.1, h.2.1⟩

/-- Refusal-table coherence: every operation's staged table contains `Legal` itself as a guard, so the first
    violated guard exists exactly when the request is illegal. -/
theorem legal_mem_stagedGuards {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (σ : FullState PM) (q : CoreReq PM) : ∃ r, (Legal H P σ q, r) ∈ stagedGuards H P σ q := by
  unfold stagedGuards
  cases hop : q.op with
  | effect eff =>
    cases eff <;> exact ⟨_, by repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)⟩
  | _ => exact ⟨_, by repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)⟩

/-- If every guard holds — in particular `Legal` — staged validation would report nothing; conversely an illegal
    request always has a violated guard, and the reported reason is the first violated one. -/
theorem refusal_reason_is_violated_guard {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {P : FullAuthPolicy PM} {σ : FullState PM} {q : CoreReq PM} (hill : ¬ Legal H P σ q) :
    ∃ p, (p, refusalReasonOf H P σ q) ∈ stagedGuards H P σ q ∧ ¬ p := by
  rcases legal_mem_stagedGuards H P σ q with ⟨r, hm⟩
  rcases firstFail_last_legal hm hill with ⟨p', r', hm', hn', heq⟩
  refine ⟨p', ?_, hn'⟩
  unfold refusalReasonOf; rw [heq]; exact hm'

/-- Regression witness (`D2` §1.4 single committed-transaction revision law): a `ProviderCommit` with ANY number of
    Effects `es` raises the revision of an execution that survives the transaction by at most one, because Effect
    boundaries only run `Collect_full` and `applyRevUpdate` is applied once, from the pre-transaction revision. -/
theorem providerCommit_rev_at_most_one {PM : ProviderModel Value} {H : CoreProviderHooks PM} {P : FullAuthPolicy PM}
    {σ σ' : FullState PM} {g g' : GhostRes Value} {q : CoreReq PM} {v : Option Value}
    {snapRev : Nat} {snap : (x : ExecId) × ViewE Value PM x} {ev? : Option (Event Value)} {evRef? : Option IxId}
    {newB? : Option (Binding Value PM)} {es : List (CoreEffect PM)}
    (hq : q.op = .providerCommit snapRev snap ev? evRef? newB? es)
    (hfc : FreshCommit H P σ g q σ' g' v)
    {x : ExecId} {r : Nat} (hlo : Live σ.dom.e.x.ix x) (hln : Live σ'.dom.e.x.ix x)
    (hro : σ.proto.rev x = some r) (hrn : (σ'.proto.rev x).isSome) :
    σ'.proto.rev x = some r ∨ σ'.proto.rev x = some (r + 1) := by
  cases hfc with
  | providerCommit _ _ _ _ _ _ _ =>
    have hrn' := (applyRevUpdate_rev_isSome _ _ x).mp hrn
    exact applyRevUpdate_survivor hlo hln hro hrn'
  | _ => simp only [hq, reduceCtorEq] at *

/-- Retention regression witness: `GCObject(o)` is never legal while `o` is referenced by the `cfgOverride` of a
    frozen binding of a live environment (`D1.1` §4, `D1.5` §3.2), so it cannot be collected. -/
theorem gcObject_illegal_of_frozenBinding_ref {PM : ProviderModel Value} {H : CoreProviderHooks PM}
    {P : FullAuthPolicy PM} {σ : FullState PM} {q : CoreReq PM} {o : ObjectId}
    (hq : q.op = .gcObject o)
    {x : ExecId} {e : ExecEnv} {bid : BindingId} {b : FrozenBinding} {v : Value}
    (he : σ.dom.env x = some e) (hb : e.frozen.bindings bid = some b) (hv : b.cfgOv = some v) (ho : o ∈ v.refs) :
    ¬ Legal H P σ q := by
  intro hl
  unfold Legal at hl
  rw [hq] at hl
  exact hl.2.2.2.2 (frozenBinding_cfg_retained H he hb hv ho)

/-! ### 7. Normative `Admissible` & Complete Unified `StepFull` (`D2` §1.0, `S3-b` Option A) -/

/-- Exact 4-case normative admissibility specification `Admissible(Σ, g, q, Σ', g', reply)` (`D2` §1.0):
    1. Unauthenticated (`¬ AuthOK`) → refused `.unauthenticated`, `σ' = σ`, zero receipt recording.
    2. Authenticated Replay (`key ∈ dom(Receipts)`):
       - matching content → returns cached `entry.reply`, `σ' = σ`, `g' = g`;
       - mismatched content → refused `.conflict`, `σ' = σ`, `g' = g` without overwriting receipt.
    3. Authenticated Fresh & Stale-Fenced (`¬ FencingOK`) → refused `.stale`, `σ' = σ`, `g' = g`, zero receipt recording.
    4. Authenticated Fresh & Fenced (`FencingOK`):
       - `Legal` → commits `FreshCommit` atomically + records receipt (if keyed), returns `.accepted v`;
       - `¬ Legal` → preserves `σ'.dom = σ.dom`, `g' = g`, returns `.refused r` where `r` is the FIRST violated
         guard of the normative staged table `stagedGuards` (`D2` §1.2), recording the receipt when keyed
         (fencing already passed, so `S3-b` Option A records every domain refusal, including snapshot `stale`). -/
def Admissible {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (WAuth : WorkerAuth) (σ : FullState PM) (g : GhostRes Value) (q : CoreReq PM)
    (σ' : FullState PM) (g' : GhostRes Value) (rep : Reply) : Prop :=
  if ¬ AuthOK WAuth σ q then
    σ' = σ ∧ g' = g ∧ rep = .refused .unauthenticated
  else
    match q.ingress.reqKey?.bind σ.proto.receipts with
    | some entry =>
        σ' = σ ∧ g' = g ∧
        (if entry.content = q.content then rep = entry.reply else rep = .refused .conflict)
    | none =>
        if ¬ FencingOK σ q then
          σ' = σ ∧ g' = g ∧ rep = .refused .stale
        else if Legal H P σ q then
          ∃ σMid v, FreshCommit H P σ g q σMid g' v ∧
            rep = .accepted v ∧ σ' = recordReceipt σMid q (.accepted v)
        else
          rep = .refused (firstFail (stagedGuards H P σ q)) ∧ g' = g ∧
            σ' = recordReceipt σ q (.refused (firstFail (stagedGuards H P σ q)))

/-- Complete Unified Engine Transition Relation `StepFull` (`D2` §1.0, `S3-b` Option A). -/
inductive StepFull {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (WAuth : WorkerAuth) :
    FullState PM → GhostRes Value → CoreReq PM → FullState PM → GhostRes Value → Reply → Prop where

  /-- Case 1: Authentication failure — refused `.unauthenticated`, zero state/receipt change. -/
  | unauthenticated {σ g q}
      (hunauth : ¬ AuthOK WAuth σ q) :
      StepFull H P WAuth σ g q σ g (.refused .unauthenticated)

  /-- Case 2a: Authorized identical receipt replay — returns cached reply with `σ' = σ`. -/
  | replayMatch {σ g q key entry}
      (hauth : AuthOK WAuth σ q)
      (hkey : q.ingress.reqKey? = some key)
      (hrec : σ.proto.receipts key = some entry)
      (hsame : entry.content = q.content) :
      StepFull H P WAuth σ g q σ g entry.reply

  /-- Case 2b: Existing `RequestKey` with mismatched content — refused `.conflict`, never overwrites receipt. -/
  | replayConflict {σ g q key entry}
      (hauth : AuthOK WAuth σ q)
      (hkey : q.ingress.reqKey? = some key)
      (hrec : σ.proto.receipts key = some entry)
      (hdiff : entry.content ≠ q.content) :
      StepFull H P WAuth σ g q σ g (.refused .conflict)

  /-- Case 3: Fresh authenticated stale-worker submission — refused `.stale`, zero receipt recording (`G-disp-6`). -/
  | staleFenced {σ g q}
      (hauth : AuthOK WAuth σ q)
      (hfresh : q.ingress.reqKey?.bind σ.proto.receipts = none)
      (hnfence : ¬ FencingOK σ q) :
      StepFull H P WAuth σ g q σ g (.refused .stale)

  /-- Case 4a: Fresh authenticated fenced & legal — atomic commit + durable receipt (`S3-b` Option A). -/
  | commit {σ g q σMid g' v}
      (hauth : AuthOK WAuth σ q)
      (hfresh : q.ingress.reqKey?.bind σ.proto.receipts = none)
      (hfence : FencingOK σ q)
      (hlegal : Legal H P σ q)
      (hfc : FreshCommit H P σ g q σMid g' v) :
      StepFull H P WAuth σ g q (recordReceipt σMid q (.accepted v)) g' (.accepted v)

  /-- Case 4b: Fresh authenticated fenced & illegal — domain refusal preserving `σ'.dom = σ.dom`;
      records the receipt when keyed (`S3-b` Option A, `G-d2-3`). -/
  | refused {σ g q}
      (hauth : AuthOK WAuth σ q)
      (hfresh : q.ingress.reqKey?.bind σ.proto.receipts = none)
      (hfence : FencingOK σ q)
      (hill : ¬ Legal H P σ q) :
      StepFull H P WAuth σ g q
        (recordReceipt σ q (.refused (refusalReasonOf H P σ q)))
        g (.refused (refusalReasonOf H P σ q))

/-- Multi-step reachability over `StepFull`. -/
inductive ReachFull {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (WAuth : WorkerAuth) :
    FullState PM → GhostRes Value → FullState PM → GhostRes Value → Prop where
  | refl {σ g} : ReachFull H P WAuth σ g σ g
  | step {σ₀ g₀ σ₁ g₁ σ₂ g₂ q rep} :
      ReachFull H P WAuth σ₀ g₀ σ₁ g₁ →
      StepFull H P WAuth σ₁ g₁ q σ₂ g₂ rep →
      ReachFull H P WAuth σ₀ g₀ σ₂ g₂

end Entelia.Core
