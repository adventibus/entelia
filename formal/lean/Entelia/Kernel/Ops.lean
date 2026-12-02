module

public import Entelia.Kernel.State

/-!
  Entelia 0.0.2 — D1.2 & D2 Unified Execution & Provider Operations (`Entelia.Kernel.Ops`).
  Total interaction realization constructors (`RealizeOpen`, `RealizeImmediateResult`,
  `RealizeImmediateElided`), unified `ProcessEvent` with `Selectable` (`ObsEv < CompEv`),
  `Settle`/`Cancel`/`CancelAll`, 1-step idempotent `Collect`, Class E Effects (`Call`,
  `Forward` Existing & Fresh, `Emit`, `Resolve`, `Withdraw` S13, `Consume`, `Kill` S12),
  mandatory per-boundary `BatchStep` (`S17d`), unified `ProviderCommit` (`S16`), and
  `EngineDefault` (`S8a`). Zero `sorry`, zero new phases, zero `Control`/`Mode`.
-/

@[expose] public section

namespace Entelia.Kernel

/-- Remove first matching occurrence of `e` from a queue. -/
def removeEv {V : Type} [DecidableEq V] (e : Event V) : List (Event V) → List (Event V)
  | [] => []
  | x :: xs => if x == e then xs else x :: removeEv e xs

/-- Append an event to execution `x`'s queue if `x` has a queue. -/
def enqEv {V : Type} (q : ExecId → Option (List (Event V))) (x : ExecId) (e : Event V) :
    ExecId → Option (List (Event V)) :=
  fun y => if y == x then (q x).map (fun qs => qs ++ [e]) else q y

/-- Set function value at a single key. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun a => if a == k then v else f a

/-- Per-interaction causal selectability (`D2` §1.5 — zero extra causality state):
    - `ObsEv` for `i` must not overtake an earlier `ObsEv` for `i`;
    - `CompEv` for `i` must not overtake any earlier `ObsEv` for `i` (`TF-20`). -/
def Selectable {V : Type} (qs : List (Event V)) (e : Event V) : Prop :=
  ∃ pfx sfx, qs = pfx ++ e :: sfx ∧
    match e with
    | .msgEv _ _ _ => True
    | .obsEv _ _ i _ => ∀ e' ∈ pfx, ∀ n' s' b', e' ≠ .obsEv n' s' i b'
    | .compEv _ i => ∀ e' ∈ pfx, ∀ n' s' b', e' ≠ .obsEv n' s' i b'

/-- 1-step idempotent reachability `Collect` over `Σ_X` (D1.2 §5, D2 §1.5). -/
noncomputable def collectX {V : Type} (σ : SigmaX V) : SigmaX V :=
  letI := Classical.propDecidable
  { next   := σ.next
    evN    := σ.evN
    ix     := fun i =>
      match σ.ix i with
      | none => none
      | some p => if Live σ.ix i.owner then some p else some .finished
    q      := fun x => if Live σ.ix x then σ.q x else none
    grants := σ.grants.filter (fun g => decide (Live σ.ix g.1 ∧ Live σ.ix g.2.1)) }

/-- 1-step idempotent `Collect` over `Σ_E = (Σ_X, K)`. -/
noncomputable def collectE {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) : SigmaE V PM :=
  letI := Classical.propDecidable
  { x := collectX σ.x
    k := fun x => if Live σ.x.ix x then σ.k x else none }

/-- Proof-only ghost update for `Collect` (D2 §1.5, `TR-22`):
    preserves already-settled outcomes and records `(cancelled, none)` ONLY for collected `Open`. -/
noncomputable def collectGhost {V : Type} (σ : SigmaX V) (g : GhostRes V) : GhostRes V :=
  letI := Classical.propDecidable
  fun i =>
    match σ.ix i with
    | some (.open_ _ _) => if Live σ.ix i.owner then g i else some (.cancelled, none)
    | _ => g i

/-- Total Realization 1a: `RealizeOpen` targeting `Existing(y)` (D2 §1.5). -/
def realizeOpenExisting {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x y : ExecId) (k : Nat) (body : Option V) : SigmaE V PM :=
  let i : IxId := ⟨x, k⟩
  let n := σ.x.evN
  { x := { σ.x with
      next := upd σ.x.next x (some (k + 1))
      evN  := n + 1
      ix   := upd σ.x.ix i (some (.open_ (.queued y n) none))
      q    := enqEv σ.x.q y (.msgEv n x body) }
    k := σ.k }

/-- Total Realization 1b: `RealizeOpen` targeting `Fresh` child `y = child(x, k)` (D2 §1.5). -/
def realizeOpenFresh {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (body : Option V) (bChild : Binding V PM) :
    SigmaE V PM :=
  let i : IxId := ⟨x, k⟩
  let y := i.child
  let n := σ.x.evN
  { x := { σ.x with
      next := upd (upd σ.x.next x (some (k + 1))) y (some 0)
      evN  := n + 1
      ix   := upd σ.x.ix i (some (.open_ (.queued y n) none))
      q    := upd σ.x.q y (some [.msgEv n x body]) }
    k := upd σ.k y (some bChild) }

/-- Total Realization 2: `RealizeImmediateResult` for non-elidable immediate results (`TR-19`). -/
def realizeImmediateResult {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (r : Result V) : SigmaE V PM :=
  let i : IxId := ⟨x, k⟩
  { x := { σ.x with
      next := upd σ.x.next x (some (k + 1))
      ix   := upd σ.x.ix i (some (.pending r none))
      q    := enqEv σ.x.q x (.compEv x i) }
    k := σ.k }

/-- Total Realization 3: `RealizeImmediateElided` for approved result-free immediate successes. -/
def realizeImmediateElided {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) : SigmaE V PM :=
  let i : IxId := ⟨x, k⟩
  { x := { σ.x with
      next := upd σ.x.next x (some (k + 1))
      ix   := upd σ.x.ix i (some .finished) }
    k := σ.k }

/-- Settle an `Open` interaction `i` with result `r` (D1.2 §5, D2 §1.5). -/
def settleX {V : Type} (σ : SigmaX V) (i : IxId) (l : Loc) (obs : Option V) (r : Result V) :
    SigmaX V :=
  { σ with
    ix := upd σ.ix i (some (.pending r obs))
    q  := enqEv σ.q i.owner (.compEv l.holder i) }

def settleE {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (i : IxId) (l : Loc) (obs : Option V) (r : Result V) : SigmaE V PM :=
  { σ with x := settleX σ.x i l obs r }

/-- Unified single-consumption `ProcessEvent` (Class I — zero interaction allocation, D2 §1.5). -/
def processEventE {V : Type} [DecidableEq V] {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (e : Event V) : SigmaE V PM :=
  let q' := fun y => if y == x then (σ.x.q x).map (removeEv e) else σ.x.q y
  let ix' :=
    match e with
    | .msgEv n _ _ =>
      fun i =>
        match σ.x.ix i with
        | some (.open_ (.queued x' n') obs) =>
          if x' == x && n' == n then some (.open_ (.held x) obs) else some (.open_ (.queued x' n') obs)
        | other => other
    | .obsEv _ _ _ _ => σ.x.ix
    | .compEv _ i =>
      match σ.x.ix i with
      | some (.pending r _) => upd σ.x.ix i (some (.ready r))
      | _ => σ.x.ix
  { σ with x := { σ.x with ix := ix', q := q' } }

/-- Deterministic `CancelAll` over a sorted obligation list `is` (D2 §1.5, `TR-22`). -/
def cancelListE {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) : List IxId → SigmaE V PM
  | [] => σ
  | i :: rest =>
    let σ₁ :=
      match σ.x.ix i with
      | some (.open_ l obs) => settleE σ i l obs (.cancelled, none)
      | _ => σ
    cancelListE σ₁ rest

def cancelListGhost {V : Type} (σ : SigmaX V) (g : GhostRes V) : List IxId → GhostRes V
  | [] => g
  | i :: rest =>
    let g₁ :=
      match σ.ix i with
      | some (.open_ _ _) => upd g i (some (.cancelled, none))
      | _ => g
    let σ₁ :=
      match σ.ix i with
      | some (.open_ l obs) => settleX σ i l obs (.cancelled, none)
      | _ => σ
    cancelListGhost σ₁ g₁ rest

/-- Exact sorted duplicate-free list of all `i ∈ R(y)`. -/
def IsObligationsOf {V : Type} (σ : SigmaX V) (y : ExecId) (is : List IxId) : Prop :=
  is.Nodup ∧ (∀ i, i ∈ is ↔ HoldsOpen σ y i) ∧ is.Pairwise (fun a b => IxId.lt a b = true)

-- Clean raw pre-collection helper definitions for Class E Effects and EngineDefault:

def forwardExistingRaw {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (i : IxId) (obs : Option V)
    (y : ExecId) (body : Option V) : SigmaE V PM :=
  let σ₁ := realizeImmediateElided σ x k
  let n' := σ₁.x.evN
  { σ₁ with x := { σ₁.x with
      evN := n' + 1
      ix  := upd σ₁.x.ix i (some (.open_ (.queued y n') obs))
      q   := enqEv σ₁.x.q y (.msgEv n' x body) } }

def forwardFreshRaw {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (i : IxId) (obs : Option V)
    (bChild : Binding V PM) (body : Option V) : SigmaE V PM :=
  let j : IxId := ⟨x, k⟩
  let y := j.child
  let σ₁ := realizeImmediateElided σ x k
  let n' := σ₁.x.evN
  { x := { σ₁.x with
      next := upd σ₁.x.next y (some 0)
      evN  := n' + 1
      ix   := upd σ₁.x.ix i (some (.open_ (.queued y n') obs))
      q    := upd σ₁.x.q y (some [.msgEv n' x body]) }
    k := upd σ₁.k y (some bChild) }

def emitRaw {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (i : IxId) (v : V) : SigmaE V PM :=
  let σ₁ := realizeImmediateElided σ x k
  let n := σ₁.x.evN
  { σ₁ with x := { σ₁.x with
      evN := n + 1
      ix  := upd σ₁.x.ix i (some (.open_ (.held x) (some v)))
      q   := enqEv σ₁.x.q i.owner (.obsEv n x i (some v)) } }

def resolveRaw {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (i : IxId) (obs : Option V) (r : Result V) :
    SigmaE V PM :=
  settleE (realizeImmediateElided σ x k) i (.held x) obs r

def withdrawOpenRaw {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (i : IxId) (l : Loc) (obs : Option V) :
    SigmaE V PM :=
  settleE (realizeImmediateElided σ x k) i l obs (.cancelled, none)

def consumeRaw {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (i : IxId) : SigmaE V PM :=
  let σ₁ := realizeImmediateElided σ x k
  { σ₁ with x := { σ₁.x with ix := upd σ₁.x.ix i (some .finished) } }

def killRaw {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (k : Nat) (is : List IxId) : SigmaE V PM :=
  cancelListE (realizeImmediateElided σ x k) is

def engineDefaultRejectRaw {V : Type} [DecidableEq V] {PM : ProviderModel V}
    (σ : SigmaE V PM) (x : ExecId) (n : Nat) (s : ExecId) (body : Option V)
    (i : IxId) (obs : Option V) : SigmaE V PM :=
  settleE (processEventE σ x (.msgEv n s body)) i (.held x) obs (.rejected, none)

/-- Class E Execution-issued Effects over `Σ_E` (D2 Part 2). -/
inductive Effect (V : Type) (PM : ProviderModel V) where
  | callExisting    (target : ExecId) (body : Option V)
  | spawnFresh      (bChild : Binding V PM) (body : Option V)
  | invokeFailImm   (err : Option V)
  | forwardExisting (i : IxId) (target : ExecId) (body : Option V)
  | forwardFresh    (i : IxId) (bChild : Binding V PM) (body : Option V)
  | emit            (i : IxId) (v : V)
  | resolve         (i : IxId) (r : Result V)
  | withdraw        (i : IxId)
  | consume         (i : IxId)
  | kill            (target : ExecId)

/-- Kernel management transformations realized by D2 Class M/P operations that change `Σ_E`
    (Gate C Kernel amendment K-1, `D2` §1.1, §5.1–§5.3):
    - `grant rec y r`: add `(rec, y, r)` to `G` (`GrantAccess`);
    - `revoke gs`: remove every grant in `gs` from `G` (`RevokeAccess`, `Restrict` pruning);
    - `cancelAll is`: deterministic `CancelAll(is) ; Collect` (`RevokeScope`).
    Scopes are NOT Kernel state: Core computes `is` and validates authority before realization. -/
inductive MgmtOp where
  | grant     (rec target : ExecId) (r : AccessRight)
  | revoke    (gs : List (ExecId × ExecId × AccessRight))
  | cancelAll (is : List IxId)

/-- Kernel operations subject to the authorization predicate: Class E Effects and management transformations. -/
inductive KOp (V : Type) (PM : ProviderModel V) where
  | eff  (e : Effect V PM)
  | mgmt (m : MgmtOp)

/-- Parameterized Engine authorization predicate `Authorized(Σ_E, x, op)` (D1.2 §5). -/
abbrev AuthPred (V : Type) (PM : ProviderModel V) :=
  SigmaE V PM → ExecId → KOp V PM → Prop

/-- Grant removal used by `MgmtOp.revoke` (`G' := G \ gs`). -/
def revokeGrants {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (gs : List (ExecId × ExecId × AccessRight)) : SigmaE V PM :=
  { σ with x := { σ.x with grants := σ.x.grants.filter (fun gr => decide (gr ∉ gs)) } }

/-- Grant addition used by `MgmtOp.grant` (`G' := G ∪ {(rec, y, r)}`). -/
def addGrant {V : Type} {PM : ProviderModel V}
    (σ : SigmaE V PM) (rec y : ExecId) (r : AccessRight) : SigmaE V PM :=
  { σ with x := { σ.x with grants := (rec, y, r) :: σ.x.grants } }

/-- Inductive single Class E Effect realization with mandatory `collectE` + ghost tracking (D2 Part 2). -/
inductive EffectStep {V : Type} {PM : ProviderModel V} (Auth : AuthPred V PM) :
    ExecId → Effect V PM → SigmaE V PM → GhostRes V → SigmaE V PM → GhostRes V → Prop where

  | callExisting {x y body σ g k}
      (hlx : Live σ.x.ix x) (hly : Live σ.x.ix y)
      (hauth : x = root ∨ (x, y, .call) ∈ σ.x.grants)
      (hby : ∀ by_, σ.k y = some by_ → PM.InContract by_.kind by_.spec body)
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.callExisting y body) σ g
        (collectE (realizeOpenExisting σ x y k body))
        (collectGhost (realizeOpenExisting σ x y k body).x g)

  | spawnFresh {x bChild body σ g k}
      (hlx : Live σ.x.ix x)
      (hauth : Auth σ x (.eff (.spawnFresh bChild body)))
      (htyped : PM.CtxValid bChild.kind bChild.spec bChild.ctx)
      (hin : PM.InContract bChild.kind bChild.spec body)
      (hnx : σ.x.next x = some k)
      (hfresh : σ.x.next (IxId.child ⟨x, k⟩) = none) :
      EffectStep Auth x (.spawnFresh bChild body) σ g
        (collectE (realizeOpenFresh σ x k body bChild))
        (collectGhost (realizeOpenFresh σ x k body bChild).x g)

  | invokeFailImm {x err σ g k}
      (hlx : Live σ.x.ix x)
      (hauth : Auth σ x (.eff (.invokeFailImm err)))
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.invokeFailImm err) σ g
        (collectE (realizeImmediateResult σ x k (.failed, err)))
        (collectGhost (realizeImmediateResult σ x k (.failed, err)).x
          (upd g ⟨x, k⟩ (some (.failed, err))))

  | forwardExisting {x i y body σ g k obs bx by_}
      (hlx : Live σ.x.ix x) (hly : Live σ.x.ix y) (hxne : x ≠ root) (hyne : y ≠ root)
      (hbx : σ.k x = some bx) (hby : σ.k y = some by_)
      (hi : σ.x.ix i = some (.open_ (.held x) obs))
      (hauth : (x, y, .call) ∈ σ.x.grants)
      (hin : PM.InContract by_.kind by_.spec body)
      (houtSub : ∀ v, PM.OutContract by_.kind by_.spec v → PM.OutContract bx.kind bx.spec v)
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.forwardExisting i y body) σ g
        (collectE (forwardExistingRaw σ x k i obs y body))
        (collectGhost (forwardExistingRaw σ x k i obs y body).x
          (upd g ⟨x, k⟩ (some (.ok, none))))

  | forwardFresh {x i bChild body σ g k obs bx}
      (hlx : Live σ.x.ix x) (hxne : x ≠ root)
      (hbx : σ.k x = some bx)
      (hi : σ.x.ix i = some (.open_ (.held x) obs))
      (hauth : Auth σ x (.eff (.forwardFresh i bChild body)))
      (htyped : PM.CtxValid bChild.kind bChild.spec bChild.ctx)
      (hin : PM.InContract bChild.kind bChild.spec body)
      (houtSub : ∀ v, PM.OutContract bChild.kind bChild.spec v → PM.OutContract bx.kind bx.spec v)
      (hnx : σ.x.next x = some k)
      (hfresh : σ.x.next (IxId.child ⟨x, k⟩) = none) :
      EffectStep Auth x (.forwardFresh i bChild body) σ g
        (collectE (forwardFreshRaw σ x k i obs bChild body))
        (collectGhost (forwardFreshRaw σ x k i obs bChild body).x
          (upd g ⟨x, k⟩ (some (.ok, none))))

  | emit {x i v σ g k obs}
      (hlx : Live σ.x.ix x)
      (hi : σ.x.ix i = some (.open_ (.held x) obs))
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.emit i v) σ g
        (collectE (emitRaw σ x k i v))
        (collectGhost (emitRaw σ x k i v).x (upd g ⟨x, k⟩ (some (.ok, none))))

  | resolve {x i r σ g k obs}
      (hlx : Live σ.x.ix x)
      (hi : σ.x.ix i = some (.open_ (.held x) obs))
      (hout : r.1 = .ok → ∀ bx, σ.k x = some bx → PM.OutContract bx.kind bx.spec r.2)
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.resolve i r) σ g
        (collectE (resolveRaw σ x k i obs r))
        (collectGhost (resolveRaw σ x k i obs r).x
          (upd (upd g ⟨x, k⟩ (some (.ok, none))) i (some r)))

  | withdrawOpen {x i l obs σ g k}
      (hlx : Live σ.x.ix x)
      (hown : i.owner = x)
      (hi : σ.x.ix i = some (.open_ l obs))
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.withdraw i) σ g
        (collectE (withdrawOpenRaw σ x k i l obs))
        (collectGhost (withdrawOpenRaw σ x k i l obs).x
          (upd (upd g ⟨x, k⟩ (some (.ok, none))) i (some (.cancelled, none))))

  | withdrawPending {x i r obs σ g k}
      (hlx : Live σ.x.ix x)
      (hown : i.owner = x)
      (hi : σ.x.ix i = some (.pending r obs))
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.withdraw i) σ g
        (collectE (realizeImmediateElided σ x k))
        (collectGhost (realizeImmediateElided σ x k).x (upd g ⟨x, k⟩ (some (.ok, none))))

  | consume {x i r σ g k}
      (hlx : Live σ.x.ix x)
      (hown : i.owner = x)
      (hi : σ.x.ix i = some (.ready r))
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.consume i) σ g
        (collectE (consumeRaw σ x k i))
        (collectGhost (consumeRaw σ x k i).x (upd g ⟨x, k⟩ (some (.ok, none))))

  | kill {x y is σ g k}
      (hlx : Live σ.x.ix x)
      (hly : Live σ.x.ix y)
      (hyne : y ≠ root)
      (hauth : x = root ∨ (x, y, .kill) ∈ σ.x.grants ∨ Auth σ x (.eff (.kill y)))
      (his : IsObligationsOf σ.x y is)
      (hnx : σ.x.next x = some k) :
      EffectStep Auth x (.kill y) σ g
        (collectE (killRaw σ x k is))
        (collectGhost (killRaw σ x k is).x
          (cancelListGhost (realizeImmediateElided σ x k).x (upd g ⟨x, k⟩ (some (.ok, none))) is))

/-- Mandatory `S17d` sequential multi-effect batch with per-boundary `Collect` (D2 §1.5). -/
inductive BatchStep {V : Type} {PM : ProviderModel V} (Auth : AuthPred V PM) :
    ExecId → List (Effect V PM) → SigmaE V PM → GhostRes V → SigmaE V PM → GhostRes V → Prop where
  | nil {x σ g} : BatchStep Auth x [] σ g σ g
  | cons {x e es σ₀ g₀ σ₁ g₁ σ₂ g₂}
      (he : EffectStep Auth x e σ₀ g₀ σ₁ g₁)
      (hes : BatchStep Auth x es σ₁ g₁ σ₂ g₂) :
      BatchStep Auth x (e :: es) σ₀ g₀ σ₂ g₂

/-- Unified Execution & Provider Kernel transition relation `StepE` (Phase E foundation). -/
inductive StepE {V : Type} [DecidableEq V] {PM : ProviderModel V} (Auth : AuthPred V PM) :
    SigmaE V PM → GhostRes V → SigmaE V PM → GhostRes V → Prop where

  | processEv {x qs e σ g}
      (hlx : Live σ.x.ix x)
      (hq : σ.x.q x = some qs)
      (hsel : Selectable qs e) :
      StepE Auth σ g (processEventE σ x e) g

  | engineDefaultNonRef {x qs e b σ g}
      (hlx : Live σ.x.ix x)
      (hb : σ.k x = some b)
      (hundecl : PM.Declared b.kind b.spec e = false)
      (hq : σ.x.q x = some qs)
      (hsel : Selectable qs e)
      (hnoRef : ∀ n s body i, e = .msgEv n s body → ¬ RefOf σ.x x n i) :
      StepE Auth σ g (processEventE σ x e) g

  | engineDefaultReject {x qs n s body i obs b σ g}
      (hlx : Live σ.x.ix x)
      (hb : σ.k x = some b)
      (hundecl : PM.Declared b.kind b.spec (.msgEv n s body) = false)
      (hq : σ.x.q x = some qs)
      (hsel : Selectable qs (.msgEv n s body))
      (href : σ.x.ix i = some (.open_ (.queued x n) obs)) :
      StepE Auth σ g
        (collectE (engineDefaultRejectRaw σ x n s body i obs))
        (collectGhost (engineDefaultRejectRaw σ x n s body i obs).x (upd g i (some (.rejected, none))))

  | providerCommitStep {x b c' es σ g σ' g'}
      (hlx : Live σ.x.ix x)
      (hb : σ.k x = some b)
      (hvalid : PM.CtxValid b.kind b.spec c')
      (hstruct : PM.StructStep b.kind b.spec .step b.ctx c')
      (hbatch : BatchStep Auth x es
        { σ with k := upd σ.k x (some (b.withCtx c')) } g σ' g') :
      StepE Auth σ g σ' g'

  | providerCommitEvent {x qs e b c' es σ g σ' g'}
      (hlx : Live σ.x.ix x)
      (hb : σ.k x = some b)
      (hdecl : PM.Declared b.kind b.spec e = true)
      (hq : σ.x.q x = some qs)
      (hsel : Selectable qs e)
      (hvalid : PM.CtxValid b.kind b.spec c')
      (hstruct : PM.StructStep b.kind b.spec (.event e) b.ctx c')
      (hbatch : BatchStep Auth x es
        { (processEventE σ x e) with k := upd (processEventE σ x e).k x (some (b.withCtx c')) }
        g σ' g') :
      StepE Auth σ g σ' g'

  | directEffect {x e σ g σ' g'}
      (he : EffectStep Auth x e σ g σ' g') :
      StepE Auth σ g σ' g'

  /-- K-1: authorized grant addition between live endpoints (`GrantAccess`). -/
  | grantAdd {x rec y r σ g}
      (hlx : Live σ.x.ix x) (hlr : Live σ.x.ix rec) (hly : Live σ.x.ix y)
      (hauth : Auth σ x (.mgmt (.grant rec y r))) :
      StepE Auth σ g (addGrant σ rec y r) g

  /-- K-1: authorized removal of existing grants (`RevokeAccess`, `Restrict` pruning). -/
  | grantRevoke {x gs σ g}
      (hlx : Live σ.x.ix x)
      (hmem : ∀ gr, gr ∈ gs → gr ∈ σ.x.grants)
      (hauth : Auth σ x (.mgmt (.revoke gs))) :
      StepE Auth σ g (revokeGrants σ gs) g

  /-- K-1: authorized deterministic `CancelAll(is) ; Collect` over a duplicate-free `≤_I`-sorted list (`RevokeScope`). -/
  | cancelAll {x is σ g}
      (hlx : Live σ.x.ix x)
      (hnd : is.Nodup) (hsort : is.Pairwise (fun a b => IxId.lt a b = true))
      (hauth : Auth σ x (.mgmt (.cancelAll is))) :
      StepE Auth σ g (collectE (cancelListE σ is)) (collectGhost (cancelListE σ is).x (cancelListGhost σ.x g is))

/-- Multi-step reachability over `StepE`. -/
inductive ReachE {V : Type} [DecidableEq V] {PM : ProviderModel V} (Auth : AuthPred V PM) :
    SigmaE V PM → GhostRes V → SigmaE V PM → GhostRes V → Prop where
  | refl {σ g} : ReachE Auth σ g σ g
  | step {σ₀ g₀ σ₁ g₁ σ₂ g₂} :
      ReachE Auth σ₀ g₀ σ₁ g₁ → StepE Auth σ₁ g₁ σ₂ g₂ → ReachE Auth σ₀ g₀ σ₂ g₂

end Entelia.Kernel
