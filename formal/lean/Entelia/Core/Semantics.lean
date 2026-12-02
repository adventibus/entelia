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
  | createRoot      (k : DefKey) (scope : ScopeId) (aReq : Authority) (cfg : Option Value) (body : Option Value)
  | invokeBinding   (bid : BindingId) (aReq : Authority) (cfgOv : Option Value) (body : Option Value)
  | forwardExisting (i : IxId) (y : ExecId) (body : Option Value)
  | forwardFresh    (i : IxId) (k : DefKey) (aReq : Authority) (cfg : Option Value) (body : Option Value)
  | emit            (i : IxId) (obs : Value)
  | resolve         (i : IxId) (r : Result Value)
  | withdraw        (i : IxId)
  | consume         (i : IxId)
  | kill            (y : ExecId)

/-- Complete D2 operation catalogue across all 3 classes + `ProviderCommit` (`D2` Parts 2–6). -/
inductive CoreOp (PM : ProviderModel Value) where
  -- Class E: direct Execution Effect
  | effect                (eff : CoreEffect PM)
  -- Class I: Internal Engine Transformations
  | processEvent          (ev : Event Value)
  | engineDefault         (ev : Event Value)
  -- Unified Transaction Envelope (`D2` §3.1)
  | providerCommit        (snapRev : Nat) (ev? : Option (Event Value))
                          (newBinding? : Option (Binding Value PM))
                          (effects : List (CoreEffect PM))
  -- Class M/P: Registry (`D2` §4.1–§4.3)
  | register              (k : DefKey) (d : Definition PM)
  | publish               (k : DefKey)
  | deprecate             (k : DefKey)
  | retire                (k : DefKey)
  | preview               (k : DefKey) (scope : ScopeId) (aReq : Authority) (cfg : Option Value)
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
abbrev FullAuthPolicy (PM : ProviderModel Value) := CoreAuthPolicy PM (CoreContent PM)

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
  | .providerCommit _ _ _ _  => ∃ w rid x ep, q.ingress = .worker w rid x ep
  | .beginExternalDispatch _ => ∃ w rid x ep, q.ingress = .worker w rid x ep
  | .releaseAssignment y     => ∃ w rid ep, q.ingress = .worker w rid y ep
  | .effect _                => match q.ingress with | .worker _ _ _ _ => False | _ => True
  | _                        => True

/-! ### 3. Helpers: Value Ref Validation, Birth Updates, Scope Obligations, Receipts -/

/-- Value payload reference & transfer guard (`D2` §1.3, `G-ret-1`, `G-d2-8`). -/
def OptValOK {PM : ProviderModel Value} (P : FullAuthPolicy PM) (σ : FullState PM)
    (x : ExecId) (ov : Option Value) : Prop :=
  ∀ v, ov = some v → (∀ o ∈ v.refs, (σ.dom.objs o).isSome) ∧ P.transfer_auth σ x v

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

/-- Finite obligation witness for `RevokeScope(s)` (`D2` §5.2): `is` contains every open interaction
    held by any live execution `y` whose frozen scope is `s`. -/
def IsScopeObligations {PM : ProviderModel Value} (σ : FullState PM) (s : ScopeId) (is : List IxId) : Prop :=
  ∀ y ey i, Live σ.dom.e.x.ix y → σ.dom.env y = some ey → ey.frozen.scope = s →
    HoldsOpen σ.dom.e.x y i → i ∈ is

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
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix y ∧
      (x = root ∨ (x, y, .call) ∈ σ.dom.e.x.grants) ∧
      (∀ by_, σ.dom.e.k y = some by_ → PM.InContract by_.kind by_.spec body) ∧
      OptValOK P σ x body ∧
      (σ.dom.e.x.next x).isSome
  | .createRoot k scope aReq cfg body =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "createRoot" ∧
      σ.dom.scopes scope ∧ σ.dom.reg.inCatalogue k ∧
      OptValOK P σ x body ∧
      ∃ n, σ.dom.e.x.next x = some n ∧ σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
        ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
            (parentCeiling σ x aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
            (fun k' => σ.dom.reg.inCatalogue k') cfg bChild eChild ∧
          PM.InContract bChild.kind bChild.spec body
  | .invokeBinding bid _ _ body =>
      Live σ.dom.e.x.ix x ∧ OptValOK P σ x body ∧
      (∃ ex fb, σ.dom.env x = some ex ∧ ex.frozen.bindings bid = some fb) ∧
      (σ.dom.e.x.next x).isSome
  | .forwardExisting i y body =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix y ∧ x ≠ root ∧ y ≠ root ∧
      (∃ bx, σ.dom.e.k x = some bx) ∧
      (∃ by_, σ.dom.e.k y = some by_ ∧ PM.InContract by_.kind by_.spec body) ∧
      (∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs)) ∧
      σ.proto.delivery i = none ∧
      (x, y, .call) ∈ σ.dom.e.x.grants ∧
      OptValOK P σ x body ∧
      (∃ ex ey dx dy, σ.dom.env x = some ex ∧ σ.dom.env y = some ey ∧
        σ.dom.reg.history ex.frozen.key = some dx ∧ σ.dom.reg.history ey.frozen.key = some dy ∧
        subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true) ∧
      (σ.dom.e.x.next x).isSome
  | .forwardFresh i k aReq cfg body =>
      Live σ.dom.e.x.ix x ∧ x ≠ root ∧
      (∃ bx, σ.dom.e.k x = some bx) ∧
      (∃ obs, σ.dom.e.x.ix i = some (.open_ (.held x) obs)) ∧
      σ.proto.delivery i = none ∧
      OptValOK P σ x body ∧
      ∃ ex dx dy n,
        σ.dom.env x = some ex ∧
        σ.dom.reg.history ex.frozen.key = some dx ∧
        ex.frozen.childCandidates k ∧ σ.dom.reg.inCatalogue k ∧
        σ.dom.reg.history k = some dy ∧
        subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true ∧
        σ.dom.e.x.next x = some n ∧ σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
        ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k ex.frozen.scope
            ex.ceiling (P.scopeCeiling ex.frozen.scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
            (fun k' => ex.frozen.childCandidates k' ∧ σ.dom.reg.inCatalogue k') cfg bChild eChild ∧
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
      (x = root ∨ (x, y, .kill) ∈ σ.dom.e.x.grants ∨ P.authorized σ x "kill") ∧
      (∃ is, IsObligationsOf σ.dom.e.x y is) ∧
      (σ.dom.e.x.next x).isSome

/-- Single Class E effect step over `FullState PM` + `GhostRes Value`, directly reusing
    `Entelia.Kernel` raw constructors + `collectFull` + `collectGhost` + `applyRevUpdate`. -/
inductive CoreEffectStep {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM) :
    ExecId → CoreEffect PM → FullState PM → GhostRes Value → FullState PM → GhostRes Value → Option Value → Prop where

  | callExisting {x y body σ g n}
      (hlx : Live σ.dom.e.x.ix x) (hly : Live σ.dom.e.x.ix y)
      (hauth : x = root ∨ (x, y, .call) ∈ σ.dom.e.x.grants)
      (hby : ∀ by_, σ.dom.e.k y = some by_ → PM.InContract by_.kind by_.spec body)
      (hval : OptValOK P σ x body)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.callExisting y body) σ g
        (applyRevUpdate σ (collectFull (withDomE σ (realizeOpenExisting σ.dom.e x y n body))))
        (collectGhost (realizeOpenExisting σ.dom.e x y n body).x g)
        (some (encIxId ⟨x, n⟩))

  | createRoot {x k scope aReq cfg body σ g n bChild eChild}
      (hlx : Live σ.dom.e.x.ix x)
      (hauth : P.authorized σ x "createRoot")
      (hscope : σ.dom.scopes scope)
      (hpub : σ.dom.reg.inCatalogue k)
      (hval : OptValOK P σ x body)
      (hnx : σ.dom.e.x.next x = some n)
      (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
        (parentCeiling σ x aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
        (fun k' => σ.dom.reg.inCatalogue k') cfg bChild eChild)
      (hin : PM.InContract bChild.kind bChild.spec body) :
      CoreEffectStep H P x (.createRoot k scope aReq cfg body) σ g
        (applyRevUpdate σ (collectFull (withFreshChild σ (realizeOpenFresh σ.dom.e x n body bChild) (IxId.child ⟨x, n⟩) eChild)))
        (collectGhost (realizeOpenFresh σ.dom.e x n body bChild).x g)
        (some (encCreateRoot (IxId.child ⟨x, n⟩) ⟨x, n⟩))

  | invokeBindingOk {x bid aReq cfgOv body σ g n ex fb bChild eChild}
      (hlx : Live σ.dom.e.x.ix x)
      (hval : OptValOK P σ x body)
      (hex : σ.dom.env x = some ex)
      (hfb : ex.frozen.bindings bid = some fb)
      (hnx : σ.dom.e.x.next x = some n)
      (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope
        ex.ceiling (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq
        (fun k' => ex.frozen.childCandidates k' ∧ σ.dom.reg.inCatalogue k') cfgOv bChild eChild)
      (hin : PM.InContract bChild.kind bChild.spec body) :
      CoreEffectStep H P x (.invokeBinding bid aReq cfgOv body) σ g
        (applyRevUpdate σ (collectFull (withFreshChild σ (realizeOpenFresh σ.dom.e x n body bChild) (IxId.child ⟨x, n⟩) eChild)))
        (collectGhost (realizeOpenFresh σ.dom.e x n body bChild).x g)
        (some (encIxId ⟨x, n⟩))

  | invokeBindingFail {x bid aReq cfgOv body σ g n ex fb}
      (hlx : Live σ.dom.e.x.ix x)
      (hval : OptValOK P σ x body)
      (hex : σ.dom.env x = some ex)
      (hfb : ex.frozen.bindings bid = some fb)
      (hnx : σ.dom.e.x.next x = some n)
      (hfail : ¬ (σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none ∧
        ∃ bChild eChild,
          BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit fb.target ex.frozen.scope
            ex.ceiling (P.scopeCeiling ex.frozen.scope) fb.capLimit aReq
            (fun k' => ex.frozen.childCandidates k' ∧ σ.dom.reg.inCatalogue k') cfgOv bChild eChild ∧
          PM.InContract bChild.kind bChild.spec body)) :
      CoreEffectStep H P x (.invokeBinding bid aReq cfgOv body) σ g
        (applyRevUpdate σ (collectFull (withDomE σ (realizeImmediateResult σ.dom.e x n (.failed, none)))))
        (collectGhost (realizeImmediateResult σ.dom.e x n (.failed, none)).x (upd g ⟨x, n⟩ (some (.failed, none))))
        (some (encIxId ⟨x, n⟩))

  | forwardExisting {x i y body σ g n obs bx by_ ex ey dx dy}
      (hlx : Live σ.dom.e.x.ix x) (hly : Live σ.dom.e.x.ix y)
      (hxne : x ≠ root) (hyne : y ≠ root)
      (hbx : σ.dom.e.k x = some bx) (hby : σ.dom.e.k y = some by_)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) obs))
      (hndel : σ.proto.delivery i = none)
      (hauth : (x, y, .call) ∈ σ.dom.e.x.grants)
      (hin : PM.InContract by_.kind by_.spec body)
      (hval : OptValOK P σ x body)
      (hex : σ.dom.env x = some ex) (hey : σ.dom.env y = some ey)
      (hdx : σ.dom.reg.history ex.frozen.key = some dx)
      (hdy : σ.dom.reg.history ey.frozen.key = some dy)
      (hsub : subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.forwardExisting i y body) σ g
        (applyRevUpdate σ (collectFull (withDomE σ (forwardExistingRaw σ.dom.e x n i obs y body))))
        (collectGhost (forwardExistingRaw σ.dom.e x n i obs y body).x (upd g ⟨x, n⟩ (some (.ok, none))))
        none

  | forwardFresh {x i k aReq cfg body σ g n obs bx ex dx dy bChild eChild}
      (hlx : Live σ.dom.e.x.ix x) (hxne : x ≠ root)
      (hbx : σ.dom.e.k x = some bx)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) obs))
      (hndel : σ.proto.delivery i = none)
      (hval : OptValOK P σ x body)
      (hex : σ.dom.env x = some ex)
      (hdx : σ.dom.reg.history ex.frozen.key = some dx)
      (hcand : ex.frozen.childCandidates k)
      (hpub : σ.dom.reg.inCatalogue k)
      (hdy : σ.dom.reg.history k = some dy)
      (hsub : subSchemaCheck dy.iface.call.outSchema dx.iface.call.outSchema = true)
      (hnx : σ.dom.e.x.next x = some n)
      (hfresh : σ.dom.e.x.next (IxId.child ⟨x, n⟩) = none)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k ex.frozen.scope
        ex.ceiling (P.scopeCeiling ex.frozen.scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
        (fun k' => ex.frozen.childCandidates k' ∧ σ.dom.reg.inCatalogue k') cfg bChild eChild)
      (hin : PM.InContract bChild.kind bChild.spec body) :
      CoreEffectStep H P x (.forwardFresh i k aReq cfg body) σ g
        (applyRevUpdate σ (collectFull (withFreshChild σ (forwardFreshRaw σ.dom.e x n i obs bChild body) (IxId.child ⟨x, n⟩) eChild)))
        (collectGhost (forwardFreshRaw σ.dom.e x n i obs bChild body).x (upd g ⟨x, n⟩ (some (.ok, none))))
        none

  | emit {x i obs prev σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) prev))
      (hrefs : ∀ o ∈ obs.refs, (σ.dom.objs o).isSome)
      (htrans : P.transfer_auth σ x obs)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.emit i obs) σ g
        (applyRevUpdate σ (collectFull (withDomE σ (emitRaw σ.dom.e x n i obs))))
        (collectGhost (emitRaw σ.dom.e x n i obs).x (upd g ⟨x, n⟩ (some (.ok, none))))
        none

  | resolve {x i r obs σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hi : σ.dom.e.x.ix i = some (.open_ (.held x) obs))
      (hout : r.1 = .ok → ∀ bx, σ.dom.e.k x = some bx → PM.OutContract bx.kind bx.spec r.2)
      (hval : OptValOK P σ x r.2)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.resolve i r) σ g
        (applyRevUpdate σ (collectFull (withDomEClearDeliv σ (resolveRaw σ.dom.e x n i obs r) i)))
        (collectGhost (resolveRaw σ.dom.e x n i obs r).x (upd (upd g ⟨x, n⟩ (some (.ok, none))) i (some r)))
        none

  | withdrawOpen {x i l obs σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hown : i.owner = x)
      (hi : σ.dom.e.x.ix i = some (.open_ l obs))
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.withdraw i) σ g
        (applyRevUpdate σ (collectFull (withDomEClearDeliv σ (withdrawOpenRaw σ.dom.e x n i l obs) i)))
        (collectGhost (withdrawOpenRaw σ.dom.e x n i l obs).x (upd (upd g ⟨x, n⟩ (some (.ok, none))) i (some (.cancelled, none))))
        none

  | withdrawPending {x i r obs σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hown : i.owner = x)
      (hi : σ.dom.e.x.ix i = some (.pending r obs))
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.withdraw i) σ g
        (applyRevUpdate σ (collectFull (withDomE σ (realizeImmediateElided σ.dom.e x n))))
        (collectGhost (realizeImmediateElided σ.dom.e x n).x (upd g ⟨x, n⟩ (some (.ok, none))))
        none

  | consume {x i r σ g n}
      (hlx : Live σ.dom.e.x.ix x)
      (hown : i.owner = x)
      (hi : σ.dom.e.x.ix i = some (.ready r))
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.consume i) σ g
        (applyRevUpdate σ (collectFull (withDomE σ (consumeRaw σ.dom.e x n i))))
        (collectGhost (consumeRaw σ.dom.e x n i).x (upd g ⟨x, n⟩ (some (.ok, none))))
        (some (encResult r))

  | kill {x y is σ g n}
      (hlx : Live σ.dom.e.x.ix x) (hly : Live σ.dom.e.x.ix y) (hyne : y ≠ root)
      (hauth : x = root ∨ (x, y, .kill) ∈ σ.dom.e.x.grants ∨ P.authorized σ x "kill")
      (his : IsObligationsOf σ.dom.e.x y is)
      (hnx : σ.dom.e.x.next x = some n) :
      CoreEffectStep H P x (.kill y) σ g
        (applyRevUpdate σ (collectFull (withDomE σ (killRaw σ.dom.e x n is))))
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

/-- Explicit, non-circular fresh legality predicate `Legal(Σ, q)` across ALL 3 D2 classes + `ProviderCommit`.
    NEVER defined as `∃ σ', StepFull ...` (`D2` §1.0, `G-d2-1`, `G-d2-2`). -/
def Legal {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM)
    (σ : FullState PM) (q : CoreReq PM) : Prop :=
  IngressClassOK q ∧
  let x := q.ingress.exec
  match q.op with
  | .effect eff => CoreEffectLegal H P σ x eff
  | .processEvent ev =>
      Live σ.dom.e.x.ix x ∧ ∃ qs, σ.dom.e.x.q x = some qs ∧ Selectable qs ev
  | .engineDefault ev =>
      Live σ.dom.e.x.ix x ∧
      (∃ b, σ.dom.e.k x = some b ∧ PM.Declared b.kind b.spec ev = false) ∧
      (∃ qs, σ.dom.e.x.q x = some qs ∧ Selectable qs ev)
  | .providerCommit snapRev ev? newB? es =>
      Live σ.dom.e.x.ix x ∧
      σ.proto.rev x = some snapRev ∧
      ∃ b, σ.dom.e.k x = some b ∧
        (∀ ev, ev? = some ev → PM.Declared b.kind b.spec ev = true ∧
          ∃ qs, σ.dom.e.x.q x = some qs ∧ Selectable qs ev) ∧
        ∃ bNew,
          CtxChoiceOK H σ b ev? newB? bNew ∧
          ∃ σB gB, CoreBatchStep H P x es (providerPreBatch σ x ev? bNew) (GhostRes.init Value) σB gB
  | .register k d =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "register" ∧
      H.DefValid d ∧ d.iface.config.WellFormed ∧
      (σ.dom.reg.history k = none ∨ (σ.dom.reg.history k = some d ∧ σ.dom.reg.status k ≠ some .retired))
  | .publish k =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "publish" ∧ σ.dom.reg.status k = some .registered
  | .deprecate k =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "deprecate" ∧ σ.dom.reg.status k = some .published
  | .retire k =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "retire" ∧
      (σ.dom.reg.status k = some .registered ∨ σ.dom.reg.status k = some .deprecated) ∧
      ¬ InUse σ.dom.env k
  | .preview k scope aReq cfg =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "preview" ∧
      σ.dom.scopes scope ∧ σ.dom.reg.inCatalogue k ∧
      ∃ bChild eChild,
        BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
          (parentCeiling σ x aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
          (fun k' => σ.dom.reg.inCatalogue k') cfg bChild eChild
  | .createScope s =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "createScope" ∧ ¬ σ.dom.scopes s
  | .revokeScope s =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "revokeScope" ∧ σ.dom.scopes s ∧
      ∃ is, IsScopeObligations σ s is
  | .restrict y _ =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix y ∧ y ≠ root ∧ (σ.dom.env y).isSome ∧
      (x = root ∨ (x, y, .restrict) ∈ σ.dom.e.x.grants ∨ P.authorized σ x "restrict")
  | .grantAccess rec target r =>
      Live σ.dom.e.x.ix x ∧ Live σ.dom.e.x.ix rec ∧ Live σ.dom.e.x.ix target ∧
      P.delegate_auth σ x rec target r
  | .revokeAccess rec _ _ =>
      Live σ.dom.e.x.ix x ∧ (x = root ∨ x = rec ∨ P.authorized σ x "revokeAccess")
  | .putObject o _ =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "putObject" ∧ ¬ σ.dom.allocO o
  | .pinObject o =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "pinObject" ∧ (σ.dom.objs o).isSome
  | .unpinObject o =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "unpinObject" ∧ σ.dom.pins o
  | .gcObject o =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "gcObject" ∧
      (σ.dom.objs o).isSome ∧ ¬ Retained H σ.dom.e σ.dom.env σ.dom.pins σ.proto.receipts o
  | .accessObject o mode =>
      Live σ.dom.e.x.ix x ∧ (σ.dom.objs o).isSome ∧ P.accessObj_auth σ x o mode
  | .authenticate _ u =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "authenticate" ∧
      Live σ.dom.e.x.ix u ∧ ∃ b, σ.dom.e.k u = some b ∧ b.kind = .auth
  | .revokeSession actor u =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "revokeSession" ∧ σ.proto.sessions actor u
  | .registerWorker w _ =>
      (match q.ingress with | .worker w' _ _ _ => w' = w | _ => Live σ.dom.e.x.ix x ∧ P.authorized σ x "registerWorker") ∧
      σ.proto.workers w = none
  | .disconnectWorker w =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "disconnectWorker" ∧ (σ.proto.workers w).isSome
  | .assignWorker y w recovery =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "assignWorker" ∧
      Live σ.dom.e.x.ix y ∧ σ.proto.assign y = none ∧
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
        P.extDispatch_auth σ x i ∧
        (σ.proto.delivery i = none ∨
          (σ.proto.delivery i = some .uncertain ∧ H.effectPolicy d = .repeatable))
  | .recoverCrash =>
      Live σ.dom.e.x.ix x ∧ P.authorized σ x "recoverCrash"

/-- Exact deterministic refusal reason classification for fresh illegal authenticated requests (`D2` §1.0, §1.2). -/
noncomputable def refusalReasonOf {PM : ProviderModel Value} (H : CoreProviderHooks PM)
    (P : FullAuthPolicy PM) (σ : FullState PM) (q : CoreReq PM) : RefusalReason :=
  letI := Classical.propDecidable
  let x := q.ingress.exec
  match q.op with
  | .providerCommit snapRev _ _ _ =>
      if σ.proto.rev x ≠ some snapRev then .stale
      else .invalid
  | .register _ d =>
      if ¬ P.authorized σ x "register" then .forbidden
      else if ¬ (H.DefValid d ∧ d.iface.config.WellFormed) then .invalid
      else .conflict
  | .retire k =>
      if ¬ P.authorized σ x "retire" then .forbidden
      else if InUse σ.dom.env k then .in_use
      else .invalid
  | .gcObject o =>
      if ¬ P.authorized σ x "gcObject" then .forbidden
      else if (σ.dom.objs o).isSome ∧ Retained H σ.dom.e σ.dom.env σ.dom.pins σ.proto.receipts o then .in_use
      else .unknown
  | .putObject o _ =>
      if ¬ P.authorized σ x "putObject" then .forbidden
      else if σ.dom.allocO o then .conflict
      else .invalid
  | .effect (.invokeBinding bid _ _ _) =>
      if ∃ ex, σ.dom.env x = some ex ∧ ex.frozen.bindings bid = none then .unknown
      else .invalid
  | .beginExternalDispatch i =>
      if ¬ (∃ w ep wc ex d, σ.proto.assign x = some ⟨w, ep⟩ ∧ σ.proto.workers w = some wc ∧
            σ.dom.env x = some ex ∧ σ.dom.reg.history ex.frozen.key = some d ∧
            (∀ c, c ∈ d.iface.requires → ex.ceiling.caps c ∧ wc.provides c) ∧
            P.extDispatch_auth σ x i) then .forbidden
      else .invalid
  | .publish _ => if ¬ P.authorized σ x "publish" then .forbidden else .invalid
  | .deprecate _ => if ¬ P.authorized σ x "deprecate" then .forbidden else .invalid
  | .restrict _ _ =>
      if ¬ (x = root ∨ P.authorized σ x "restrict") then .forbidden else .invalid
  | .revokeScope _ => if ¬ P.authorized σ x "revokeScope" then .forbidden else .invalid
  | _ => .invalid

theorem refusalReasonOf_ne_unauthenticated {PM : ProviderModel Value}
    (H : CoreProviderHooks PM) (P : FullAuthPolicy PM) (σ : FullState PM) (q : CoreReq PM) :
    refusalReasonOf H P σ q ≠ .unauthenticated := by
  unfold refusalReasonOf
  dsimp only
  cases q.op with
  | effect eff =>
    cases eff <;> dsimp only <;> try (split <;> decide)
    all_goals decide
  | _ =>
    dsimp only
    repeat (first | split | decide)

/-! ### 6. Fresh Domain/Protocol Execution Relation `FreshCommit` (All 3 D2 Classes + `ProviderCommit`) -/

/-- Fresh legal execution transition `FreshCommit` (before durable receipt recording). -/
inductive FreshCommit {PM : ProviderModel Value} (H : CoreProviderHooks PM) (P : FullAuthPolicy PM) :
    FullState PM → GhostRes Value → CoreReq PM → FullState PM → GhostRes Value → Option Value → Prop where

  -- Class E direct effect
  | effect {σ g q eff σ' g' v}
      (hop : q.op = .effect eff)
      (hcls : IngressClassOK q)
      (he : CoreEffectStep H P q.ingress.exec eff σ g σ' g' v) :
      FreshCommit H P σ g q σ' g' v

  -- Class I: `ProcessEvent`
  | processEvent {σ g q ev qs}
      (hop : q.op = .processEvent ev)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hq : σ.dom.e.x.q q.ingress.exec = some qs)
      (hsel : Selectable qs ev) :
      FreshCommit H P σ g q (applyRevUpdate σ (withDomE σ (processEventE σ.dom.e q.ingress.exec ev))) g none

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
  | providerCommit {σ g q snapRev ev? newB? es b bNew σB gB}
      (hop : q.op = .providerCommit snapRev ev? newB? es)
      (hcls : IngressClassOK q)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hrev : σ.proto.rev q.ingress.exec = some snapRev)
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
      (hauth : P.authorized σ q.ingress.exec "register")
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
      (hauth : P.authorized σ q.ingress.exec "register")
      (hdef : H.DefValid d ∧ d.iface.config.WellFormed)
      (hsame : σ.dom.reg.history k = some d)
      (hnotret : σ.dom.reg.status k ≠ some .retired) :
      FreshCommit H P σ g q σ g (some (encDefKey k))

  | publish {σ g q k}
      (hop : q.op = .publish k)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "publish")
      (hreg : σ.dom.reg.status k = some .registered) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with reg := { σ.dom.reg with
            status := upd σ.dom.reg.status k (some .published) } } }
        g none

  | deprecate {σ g q k}
      (hop : q.op = .deprecate k)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "deprecate")
      (hpub : σ.dom.reg.status k = some .published) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with reg := { σ.dom.reg with
            status := upd σ.dom.reg.status k (some .deprecated) } } }
        g none

  | retire {σ g q k}
      (hop : q.op = .retire k)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "retire")
      (hst : σ.dom.reg.status k = some .registered ∨ σ.dom.reg.status k = some .deprecated)
      (hnuse : ¬ InUse σ.dom.env k) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with reg := { σ.dom.reg with
            status := upd σ.dom.reg.status k (some .retired) } } }
        g none

  | preview {σ g q k scope aReq cfg bChild eChild}
      (hop : q.op = .preview k scope aReq cfg)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "preview")
      (hscope : σ.dom.scopes scope)
      (hpub : σ.dom.reg.inCatalogue k)
      (hbuild : BuildEnvRes H σ.dom.reg σ.dom.objs.domUnit k scope
        (parentCeiling σ q.ingress.exec aReq) (P.scopeCeiling scope) (Authority.top aReq.maxDepth aReq.maxChildren) aReq
        (fun k' => σ.dom.reg.inCatalogue k') cfg bChild eChild) :
      FreshCommit H P σ g q σ g none

  -- Class M/P: Scopes & Authority (`D2` §5.1–§5.3)
  | createScope {σ g q s}
      (hop : q.op = .createScope s)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "createScope")
      (hfresh : ¬ σ.dom.scopes s) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with scopes := fun s' => s' = s ∨ σ.dom.scopes s' } }
        g (some (encScopeId s))

  | revokeScope {σ g q s is}
      (hop : q.op = .revokeScope s)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "revokeScope")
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
      (hauth : q.ingress.exec = root ∨ (q.ingress.exec, y, .restrict) ∈ σ.dom.e.x.grants ∨
        P.authorized σ q.ingress.exec "restrict") :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with
            env := upd σ.dom.env y (some { ey with ceiling := ey.ceiling.meet aNew }) } }
        g none

  | grantAccess {σ g q rec target r}
      (hop : q.op = .grantAccess rec target r)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hlr : Live σ.dom.e.x.ix rec) (hlt : Live σ.dom.e.x.ix target)
      (hauth : P.delegate_auth σ q.ingress.exec rec target r) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with e := { σ.dom.e with x := { σ.dom.e.x with
            grants := (rec, target, r) :: σ.dom.e.x.grants } } } }
        g none

  | revokeAccess {σ g q rec target r}
      (hop : q.op = .revokeAccess rec target r)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : q.ingress.exec = root ∨ q.ingress.exec = rec ∨ P.authorized σ q.ingress.exec "revokeAccess") :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with e := { σ.dom.e with x := { σ.dom.e.x with
            grants := σ.dom.e.x.grants.filter (fun gr => decide (gr ≠ (rec, target, r))) } } } }
        g none

  -- Class M/P: Data & Objects (`D2` §5.4)
  | putObject {σ g q o ometa}
      (hop : q.op = .putObject o ometa)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "putObject")
      (hfresh : ¬ σ.dom.allocO o) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with
            objs   := upd σ.dom.objs o (some ometa)
            allocO := fun o' => o' = o ∨ σ.dom.allocO o' } }
        g none

  | pinObject {σ g q o}
      (hop : q.op = .pinObject o)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "pinObject")
      (hobj : (σ.dom.objs o).isSome) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with pins := fun o' => o' = o ∨ σ.dom.pins o' } }
        g none

  | unpinObject {σ g q o}
      (hop : q.op = .unpinObject o)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "unpinObject")
      (hpin : σ.dom.pins o) :
      FreshCommit H P σ g q
        { σ with dom := { σ.dom with pins := fun o' => o' ≠ o ∧ σ.dom.pins o' } }
        g none

  | gcObject {σ g q o}
      (hop : q.op = .gcObject o)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "gcObject")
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
      (hauth : P.authorized σ q.ingress.exec "authenticate")
      (hlu : Live σ.dom.e.x.ix u)
      (hb : σ.dom.e.k u = some b) (hka : b.kind = .auth) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            sessions := fun a' u' => (a' = actor ∧ u' = u) ∨ σ.proto.sessions a' u' } }
        g none

  | revokeSession {σ g q actor u}
      (hop : q.op = .revokeSession actor u)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "revokeSession")
      (hsess : σ.proto.sessions actor u) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            sessions := fun a' u' => ¬ (a' = actor ∧ u' = u) ∧ σ.proto.sessions a' u' } }
        g none

  | registerWorker {σ g q w cap}
      (hop : q.op = .registerWorker w cap)
      (hauth : match q.ingress with
        | .worker w' _ _ _ => w' = w
        | _ => Live σ.dom.e.x.ix q.ingress.exec ∧ P.authorized σ q.ingress.exec "registerWorker")
      (hfresh : σ.proto.workers w = none) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with workers := upd σ.proto.workers w (some cap) } }
        g none

  | disconnectWorker {σ g q w}
      (hop : q.op = .disconnectWorker w)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "disconnectWorker")
      (hconn : (σ.proto.workers w).isSome) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            workers  := upd σ.proto.workers w none
            assign   := fun y => match σ.proto.assign y with
              | some ae => if ae.worker == w then none else some ae
              | none    => none
            delivery := fun i => match σ.proto.delivery i with
              | some (.dispatched _ w' _) => if w' == w then some .uncertain else σ.proto.delivery i
              | ds => ds } }
        g none

  | assignWorker {σ g q y w recovery ep wc}
      (hop : q.op = .assignWorker y w recovery)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "assignWorker")
      (hly : Live σ.dom.e.x.ix y)
      (hunass : σ.proto.assign y = none)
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
            delivery := fun i => match σ.proto.delivery i with
              | some (.dispatched y' w' ep') =>
                if y' == y && w' == w && ep' == ep then some .uncertain else σ.proto.delivery i
              | ds => ds } }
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
      (hext : P.extDispatch_auth σ q.ingress.exec i)
      (hdel : σ.proto.delivery i = none ∨
        (σ.proto.delivery i = some .uncertain ∧ H.effectPolicy d = .repeatable)) :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            delivery := upd σ.proto.delivery i (some (.dispatched q.ingress.exec w ep)) } }
        g none

  | recoverCrash {σ g q}
      (hop : q.op = .recoverCrash)
      (hlx : Live σ.dom.e.x.ix q.ingress.exec)
      (hauth : P.authorized σ q.ingress.exec "recoverCrash") :
      FreshCommit H P σ g q
        { σ with proto := { σ.proto with
            workers  := fun _ => none
            assign   := fun _ => none
            delivery := fun i => match σ.proto.delivery i with
              | some (.dispatched _ _ _) => some .uncertain
              | ds => ds } }
        g none

/-! ### 7. Normative `Admissible` & Complete Unified `StepFull` (`D2` §1.0, `S3-b` Option A) -/

/-- Exact 4-case normative admissibility specification `Admissible(Σ, g, q, Σ', g', reply)` (`D2` §1.0):
    1. Unauthenticated (`¬ AuthOK`) → refused `.unauthenticated`, `σ' = σ`, zero receipt recording.
    2. Authenticated Replay (`key ∈ dom(Receipts)`):
       - matching content → returns cached `entry.reply`, `σ' = σ`, `g' = g`;
       - mismatched content → refused `.conflict`, `σ' = σ`, `g' = g` without overwriting receipt.
    3. Authenticated Fresh & Stale-Fenced (`¬ FencingOK`) → refused `.stale`, `σ' = σ`, `g' = g`, zero receipt recording.
    4. Authenticated Fresh & Fenced (`FencingOK`):
       - `Legal` → commits `FreshCommit` atomically + records receipt (if keyed), returns `.accepted v`;
       - `¬ Legal` → preserves `σ'.dom = σ.dom`, `g' = g`, returns `.refused r` (`r ≠ .unauthenticated`),
         recording receipt iff `r ≠ .stale` (`S3-b` Option A!). -/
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
          ∃ r, r ≠ .unauthenticated ∧ rep = .refused r ∧ g' = g ∧
            σ' = (if r = .stale then σ else recordReceipt σ q (.refused r))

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
      records receipt iff `reason ≠ .stale` (`S3-b` Option A, `G-d2-3`). -/
  | refused {σ g q}
      (hauth : AuthOK WAuth σ q)
      (hfresh : q.ingress.reqKey?.bind σ.proto.receipts = none)
      (hfence : FencingOK σ q)
      (hill : ¬ Legal H P σ q) :
      StepFull H P WAuth σ g q
        (if refusalReasonOf H P σ q = .stale then σ
         else recordReceipt σ q (.refused (refusalReasonOf H P σ q)))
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
