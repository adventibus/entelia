module

public import Entelia.Kernel.Domains

/-!
  Entelia 0.0.2 — D1.2 & D1.3 Execution and Provider Kernel State (`Entelia.Kernel.State`).
  Canonical `Σ_E = (Σ_X, K)` with 4-constructor `Phase`, 3-constructor `Event`,
  root-reachability liveness `L = Reach(ρ)`, heterogeneous Provider binding `K`,
  exact D1.2 §9 `ValidE`, and external proof-only ghost settlement history (`S17a`).
-/

@[expose] public section

namespace Entelia.Kernel

/-- Interaction settlement outcome (D1.2 §3). -/
inductive Outcome where
  | ok
  | failed
  | cancelled
  | rejected
  deriving DecidableEq, Repr

/-- Interaction result: `Outcome × Option(V)` (D1.2 §3). -/
abbrev Result (V : Type) := Outcome × Option V

/-- Open `EventRef` location (D1.2 §3 — no `Creation` location). -/
inductive Loc where
  | held   (x : ExecId)
  | queued (x : ExecId) (n : Nat)
  deriving DecidableEq, Repr

def Loc.holder : Loc → ExecId
  | .held x => x
  | .queued x _ => x

/-- Canonical 4-constructor interaction `Phase` (D1.2 §3, `S17a` zero-payload `finished`). -/
inductive Phase (V : Type) where
  | open_    (l : Loc) (obs : Option V)
  | pending  (r : Result V) (obs : Option V)
  | ready    (r : Result V)
  | finished
  deriving DecidableEq, Repr

def Phase.isOpen {V : Type} : Phase V → Nat
  | .open_ _ _ => 1
  | _ => 0

def Phase.isPending {V : Type} : Phase V → Nat
  | .pending _ _ => 1
  | _ => 0

def Phase.isReady {V : Type} : Phase V → Nat
  | .ready _ => 1
  | _ => 0

def Phase.isFinished {V : Type} : Phase V → Nat
  | .finished => 1
  | _ => 0

/-- Definitional 4-way partition on `Phase` (distinct from substantive transition conservation!). -/
theorem phase_partition {V : Type} (p : Phase V) :
    p.isOpen + p.isPending + p.isReady + p.isFinished = 1 := by
  cases p <;> rfl

/-- Canonical event identifier (D1.2 §4). -/
inductive EvId where
  | msg  (n : Nat)
  | comp (i : IxId)
  deriving DecidableEq, Repr

/-- Canonical 3-constructor Engine `Event` (D1.2 §4). -/
inductive Event (V : Type) where
  | msgEv  (n : Nat) (sender : ExecId) (body : Option V)
  | obsEv  (n : Nat) (sender : ExecId) (ix : IxId) (body : Option V)
  | compEv (sender : ExecId) (ix : IxId)
  deriving DecidableEq, Repr

def Event.evId {V : Type} : Event V → EvId
  | .msgEv n _ _ => .msg n
  | .obsEv n _ _ _ => .msg n
  | .compEv _ i => .comp i

/-- Minimal dynamic cross-execution access rights in `G` (D1.2 §1/§5, `S19`). -/
inductive AccessRight where
  | call
  | kill
  | restrict
  deriving DecidableEq, Repr

/-- Provider kinds (D1.3). -/
inductive ProviderKind where
  | agent
  | effect
  | auth
  | bootstrap
  deriving DecidableEq, Repr

/-- Commit mode for unified `ProviderCommit` (D2 §3.1). -/
inductive CommitMode (V : Type) where
  | step
  | event (e : Event V)
  deriving DecidableEq, Repr

/-- Parameterized heterogeneous Provider interface (D1.2 §6–§7, D1.3, `AF7`).
    Supports `Agent` (with `gA`, `rH`, `declared`, pure `transition`/`handler`), `Effect`,
    `Auth`, and `Bootstrap` within one uniform Kernel binding `K(x) = (p_x, s_x, c_x)`. -/
structure ProviderModel (V : Type) where
  Spec        : ProviderKind → Type
  Ctx         : ProviderKind → Type
  CtxValid    : ∀ p, Spec p → Ctx p → Prop
  /-- Structural context-transition admissibility checked unconditionally by Engine `ProviderCommit`
      (`G_A`/`R_h` for `Agent`, spec-declared constraints for other Providers, `S16`). -/
  StructStep  : ∀ p, Spec p → CommitMode V → Ctx p → Ctx p → Prop
  /-- Declared business-event predicate (`Declared_s`, D1.3 §1). -/
  Declared    : ∀ p, Spec p → Event V → Bool
  /-- Output schema contract of a bound specification (for `Resolve` & `Forward` transitivity). -/
  OutContract : ∀ p, Spec p → Option V → Prop
  /-- Input schema contract of a bound specification (for `Call` & `Forward`). -/
  InContract  : ∀ p, Spec p → Option V → Prop

/-- Dependent Provider execution binding `(p_x, s_x, c_x)` stored in `K(x)` (D1.2 §7). -/
structure Binding (V : Type) (PM : ProviderModel V) where
  kind : ProviderKind
  spec : PM.Spec kind
  ctx  : PM.Ctx kind

/-- Update context of a binding while keeping `(p_x, s_x)` immutable (D1.2 §7). -/
def Binding.withCtx {V : Type} {PM : ProviderModel V} (b : Binding V PM) (c' : PM.Ctx b.kind) :
    Binding V PM :=
  ⟨b.kind, b.spec, c'⟩

/-- Global Execution Kernel State `Σ_X = (N, evN, I, Q, G)` (D1.2 §1). -/
structure SigmaX (V : Type) where
  next   : ExecId → Option Nat
  evN    : Nat
  ix     : IxId → Option (Phase V)
  q      : ExecId → Option (List (Event V))
  grants : List (ExecId × ExecId × AccessRight)

/-- Unified Engine State `Σ_E = (Σ_X, K)` (D1.2 §7). -/
structure SigmaE (V : Type) (PM : ProviderModel V) where
  x : SigmaX V
  k : ExecId → Option (Binding V PM)

/-- External proof-only ghost settlement history (`S17a` — never read by runtime transitions!). -/
abbrev GhostRes (V : Type) := IxId → Option (Result V)

/-- Born executions: `Born(Σ_X) := dom(N)` (D1.2 §1/§5). -/
def SigmaX.Born {V : Type} (σ : SigmaX V) (x : ExecId) : Prop := (σ.next x).isSome

/-- Directed liveness edge `x → y` iff `∃ i ∈ R(y), owner(i) = x` (D1.2 §5). -/
def Edge {V : Type} (ix : IxId → Option (Phase V)) (x y : ExecId) : Prop :=
  ∃ i l obs, ix i = some (.open_ l obs) ∧ i.owner = x ∧ l.holder = y

/-- Reflexive-transitive reachability over `Edge ix`. -/
inductive Reach {V : Type} (ix : IxId → Option (Phase V)) : ExecId → ExecId → Prop where
  | refl (x : ExecId) : Reach ix x x
  | step {x y z : ExecId} : Reach ix x y → Edge ix y z → Reach ix x z

/-- Live executions: `L(Σ_X) := Reach_→(ρ)` (D1.2 §5). -/
def Live {V : Type} (ix : IxId → Option (Phase V)) (x : ExecId) : Prop := Reach ix root x

/-- Dead executions: `Dead(Σ_X) := Born(Σ_X) \ L(Σ_X)` (D1.2 §5). -/
def SigmaX.Dead {V : Type} (σ : SigmaX V) (x : ExecId) : Prop := σ.Born x ∧ ¬ Live σ.ix x

theorem live_root {V : Type} (ix : IxId → Option (Phase V)) : Live ix root := .refl root

/-- Derived resource projections (D1.2 §3 — never stored independently). -/
def HoldsOpen {V : Type} (σ : SigmaX V) (x : ExecId) (i : IxId) : Prop :=
  ∃ l obs, σ.ix i = some (.open_ l obs) ∧ l.holder = x

def Pin {V : Type} (σ : SigmaX V) (x : ExecId) (i : IxId) : Prop :=
  ∃ obs, σ.ix i = some (.open_ (.held x) obs)

def RefOf {V : Type} (σ : SigmaX V) (x : ExecId) (n : Nat) (i : IxId) : Prop :=
  ∃ obs, σ.ix i = some (.open_ (.queued x n) obs)

def ELive {V : Type} (σ : SigmaX V) (x : ExecId) (i : IxId) (obs : Option V) : Prop :=
  i.owner = x ∧ ((∃ l, σ.ix i = some (.open_ l obs)) ∨ (∃ r, σ.ix i = some (.pending r obs)))

def EReady {V : Type} (σ : SigmaX V) (x : ExecId) (i : IxId) (r : Result V) : Prop :=
  i.owner = x ∧ σ.ix i = some (.ready r)

/-- Observable execution evaluation view `View_eval(Σ_E, x)` (D1.2 §7, D1.3 §1, D2 §1.4).
    Deliberately excludes full queue `Q(x)` and dynamic authority ceilings. -/
structure ViewE (V : Type) (PM : ProviderModel V) (x : ExecId) where
  binding : Option (Binding V PM)
  nextIx  : Option Nat
  pin     : IxId → Prop
  eLive   : IxId → Option V → Prop
  eReady  : IxId → Result V → Prop

def SigmaE.viewE {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) (x : ExecId) :
    ViewE V PM x where
  binding := σ.k x
  nextIx  := σ.x.next x
  pin     := Pin σ.x x
  eLive   := ELive σ.x x
  eReady  := EReady σ.x x

/-- Bootstrap initial kernel state `Σ_{X,0}` (D1.2 §1). -/
def SigmaX.init (V : Type) : SigmaX V where
  next   := fun x => if x == root then some 0 else none
  evN    := 0
  ix     := fun _ => none
  q      := fun x => if x == root then some [] else none
  grants := []

/-- Bootstrap initial Engine state `Σ_{E,0}` given bootstrap binding `κ_boot` (D1.2 §7, D1.3 §4). -/
def SigmaE.init {V : Type} {PM : ProviderModel V} (kBoot : Binding V PM) : SigmaE V PM where
  x := SigmaX.init V
  k := fun x => if x == root then some kBoot else none

def GhostRes.init (V : Type) : GhostRes V := fun _ => none

/-- Exact D1.2 §9 kernel structural validity `ValidX(Σ_X)`. -/
structure ValidX {V : Type} (σ : SigmaX V) : Prop where
  root_born      : σ.Born root
  live_born      : ∀ x, Live σ.ix x → σ.Born x
  q_dom          : ∀ x, (σ.q x).isSome ↔ Live σ.ix x
  ix_dom         : ∀ i, (σ.ix i).isSome ↔ ∃ k, σ.next i.owner = some k ∧ i.n < k
  child_born     : ∀ x, σ.Born x → x ≠ root →
                     ∃ i, x = i.child ∧ σ.Born i.owner ∧ (σ.ix i).isSome
  q_nodup        : ∀ x qs, σ.q x = some qs → (qs.map Event.evId).Nodup
  q_evN          : ∀ x qs e n, σ.q x = some qs → e ∈ qs → e.evId = .msg n → n < σ.evN
  q_msg_unique   : ∀ x₁ x₂ qs₁ qs₂ e₁ e₂ n,
                     σ.q x₁ = some qs₁ → σ.q x₂ = some qs₂ →
                     e₁ ∈ qs₁ → e₂ ∈ qs₂ → e₁.evId = .msg n → e₂.evId = .msg n →
                     x₁ = x₂ ∧ e₁ = e₂
  open_live      : ∀ i l obs, σ.ix i = some (.open_ l obs) →
                     Live σ.ix i.owner ∧ Live σ.ix l.holder
  pend_ready_live : ∀ i, (∃ r obs, σ.ix i = some (.pending r obs)) ∨
                         (∃ r, σ.ix i = some (.ready r)) → Live σ.ix i.owner
  queued_to_msg  : ∀ i x n obs, σ.ix i = some (.open_ (.queued x n) obs) →
                     ∃ qs s b, σ.q x = some qs ∧ .msgEv n s b ∈ qs
  queued_inj     : ∀ i j x n obs₁ obs₂,
                     σ.ix i = some (.open_ (.queued x n) obs₁) →
                     σ.ix j = some (.open_ (.queued x n) obs₂) → i = j
  comp_to_pend   : ∀ x qs s i, σ.q x = some qs → .compEv s i ∈ qs →
                     x = i.owner ∧ ∃ r obs, σ.ix i = some (.pending r obs)
  pend_to_comp   : ∀ i r obs, σ.ix i = some (.pending r obs) →
                     ∃ qs s, σ.q i.owner = some qs ∧ .compEv s i ∈ qs
  grants_live    : ∀ x y r, (x, y, r) ∈ σ.grants → Live σ.ix x ∧ Live σ.ix y

/-- Exact D1.2 §9 Engine validity `ValidE(Σ_E)`. -/
structure ValidE {V : Type} {PM : ProviderModel V} (σ : SigmaE V PM) : Prop where
  vx      : ValidX σ.x
  k_dom   : ∀ x, (σ.k x).isSome ↔ Live σ.x.ix x
  k_typed : ∀ x b, σ.k x = some b → PM.CtxValid b.kind b.spec b.ctx

/-- Proof-only ghost settlement coherence (`S17a` — external to runtime state). -/
structure GhostValid {V : Type} (σ : SigmaX V) (g : GhostRes V) : Prop where
  open_none  : ∀ i l obs, σ.ix i = some (.open_ l obs) → g i = none
  pend_eq    : ∀ i r obs, σ.ix i = some (.pending r obs) → g i = some r
  ready_eq   : ∀ i r, σ.ix i = some (.ready r) → g i = some r
  fin_some   : ∀ i, σ.ix i = some .finished → (g i).isSome
  none_none  : ∀ i, σ.ix i = none → g i = none

end Entelia.Kernel
