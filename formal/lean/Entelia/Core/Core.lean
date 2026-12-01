module

public import Entelia.Model.Concurrent

/-!
# The Core (semantics step 02, audited): Σ_Core over the agent system

The Core state is the **agent system** (`AState`: execution state, agent contexts, revisions) with the registry 𝓡, the
frozen environments 𝓑 (definition, implementation, capabilities, bindings, configuration, scope, data access), user
capabilities 𝓒, workers and assignments 𝓦, and data metadata 𝓜 (workspace grants, objects, retention).

* **No bypass.** Execution happens only through `Act`: a user's own request or intake; an agent's `Commit`, `Handle`,
  `EngineHandle` or start; an engine protocol step that ends no native execution; a native worker's request or end
  **only under its current assignment and epoch** (M2). So every Core step refines `AgentStep` (C9), and the agent
  model's isolation and refinement theorems hold for Core runs.
* **Atomic creation.** Every execution created by an `Act` (an agent's or a native's invoke) receives its environment in
  the same step, linked from its parent's bindings (C6); a root is created only by `create`, with linking, configuration
  and capability checks (C3, C4).
* `Valid` is the full invariant: registry (C1), environments (C3, C5, C6), the capability tree (C4), assignments (C7),
  grants and object retention (𝓜).
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Model

variable {V S D : Type}

/-- A definition: identity hashes, kind, required capabilities, imports (name ↦ required interface hash), configuration
    schema (allowed keys) and defaults, default bindings for the executions it creates, allowed data access
    `(prefix, mode)`. -/
structure Def where
  defHash  : Nat
  implHash : Nat
  kind     : XKind
  requires : List Nat
  imports  : List (Nat × Nat)
  /-- slots: name ↦ the most targets it may be bound to -/
  slots    : List (Nat × Nat)
  schema   : List Nat
  defaults : List (Nat × Nat)
  links    : List (Nat × Nat)
  data     : List (Nat × Nat)

/-- An execution's environment, frozen at creation (capabilities may only narrow). -/
structure Env where
  key      : Nat
  implHash : Nat
  caps     : List Nat
  bindings : List (Nat × Nat)
  config   : List (Nat × Nat)
  scope    : List Nat
  data     : List (Nat × Nat)

structure Worker where
  offers : List Nat

/-- A workspace grant: to execution `exec`'s worker instance `(worker, epoch)`, for `(prefix, mode)`. -/
structure Grant where
  exec   : ExecId
  worker : Nat
  epoch  : Nat
  pre    : Nat
  mode   : Nat

structure Core (V S D : Type) where
  st        : AState V S D
  defs      : Nat → Option Def
  hist      : Nat → Option (Nat × Nat)
  published : Nat → Bool
  env       : ExecId → Option Env
  ucaps     : Nat → List Nat
  workers   : Nat → Option Worker
  assign    : ExecId → Option (Nat × Nat)
  epoch     : Nat
  grants    : List Grant
  objects   : Nat → Option Nat
  /-- the logical holders of each object: `(object, holder)` -/
  holders   : List (Nat × Nat)

def Core.init : Core V S D :=
  ⟨AState.init, fun _ => none, fun _ => none, fun _ => false, fun _ => none, fun _ => [], fun _ => none, fun _ => none,
   0, [], fun _ => none, []⟩

def Sub (a b : List Nat) : Prop := ∀ z ∈ a, z ∈ b

/-- **Linking** (C3): every import is bound exactly once, to a registered, published definition with the required
    interface, inside the scope; every binding is for a declared import or slot, to a definition whose required
    capabilities are within `caps`; a slot is bound to at most its cardinality. -/
def LinkOK (c : Core V S D) (d : Def) (binds : List (Nat × Nat)) (scope caps : List Nat) : Prop :=
  (∀ i req, (i, req) ∈ d.imports → ∃ k t, (i, k) ∈ binds ∧ c.defs k = some t ∧ c.published k = true ∧
    t.defHash = req ∧ k ∈ scope) ∧
  (∀ i k, (i, k) ∈ binds → ((∃ req, (i, req) ∈ d.imports) ∨ (∃ m, (i, m) ∈ d.slots)) ∧
    (∃ t, c.defs k = some t ∧ Sub t.requires caps) ∧ k ∈ scope) ∧
  (∀ i k k', (i, k) ∈ binds → (i, k') ∈ binds → (∃ req, (i, req) ∈ d.imports) → k = k') ∧
  (∀ i m, (i, m) ∈ d.slots → (binds.filter (·.1 == i)).length ≤ m)

/-- **Configuration**: only keys of the definition's schema. -/
def ConfigOK (d : Def) (cfg : List (Nat × Nat)) : Prop := ∀ kv ∈ cfg, kv.1 ∈ d.schema

/-- An intent names the definition, the capabilities requested for the new execution, and configuration overrides. -/
abbrev KeyOf (V : Type) := V → Option (Nat × List Nat × List (Nat × Nat))

/-- The environment of an execution `y` an `Act` created. Its definition is named by its intent, bound by its parent,
    in the parent's scope, **of the same kind as the execution** (an agent definition never runs as a native). Its capabilities are the parent's **narrowed to the request**, and must cover the definition's
    requirements (C4). Its data access is the definition's within the parent's. Its configuration is the request's
    overrides, then the definition's defaults. Its bindings are the definition's. -/
def childEnv (keyOf : KeyOf V) (c : Core V S D) (σ' : Sys V) (y : ExecId) : Option Env :=
  match (σ'.intent y).bind keyOf, y.parent with
  | some (k, rc, cfg), .exec px =>
    match c.env px, c.defs k with
    | some pe, some d =>
      let caps := pe.caps.filter (· ∈ rc)
      if pe.bindings.any (·.2 == k) && d.requires.all (· ∈ caps) && pe.scope.contains k &&
          ((σ'.xi y).map (·.kind) == some d.kind) then
        some ⟨k, d.implHash, caps, d.links, cfg ++ d.defaults, pe.scope, d.data.filter (· ∈ pe.data)⟩
      else none
    | _, _ => none
  | _, _ => none

/-- An engine protocol step ends no live native execution (a native's end is its fenced report). -/
def NoNativeEnd (a : AState V S D) (σ' : Sys V) : Prop :=
  ∀ x i, a.sys.xi x = some i → i.kind = .native → i.life.isEnded = false →
    ∃ j, σ'.xi x = some j ∧ j.life.isEnded = false

/-- **The engine's own protocol steps in the Core**: those of `ProtoStep` without a native's end, and with `finish`
    only for agents. A native ends only by its fenced report (`Act.nativeEnd`) or by a KILL. -/
inductive EngineStep (agent : ExecId → Prop) (endOk : ExecId → Option V → Prop) : Sys V → Sys V → Prop where
  | join (σ : Sys V) (n : Nat) :
      σ.node (.user n) = none → EngineStep agent endOk σ { σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) }
  | reflect (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .completion o → e.about = some u →
      σ.liveAt p u = true → EngineStep agent endOk σ (σ.doReflect p e u o)
  | observe (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .observation → e.about = some u →
      σ.liveAt p u = true → EngineStep agent endOk σ (σ.doObserve p e u)
  | ignore (σ : Sys V) (p : Principal) (e : Event V) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → Droppable σ p e →
      (e.kind ≠ .message ∨ ∀ x, p = .exec x → ¬ agent x) → EngineStep agent endOk σ (σ.doIgnore p e)
  | control (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (e : Event V) (c : Control) (l : Life) :
      σ.node (.exec x) = some nd → nd.x = some i → e ∈ nd.box.inbox → e.kind = .control c →
      c.apply i.life = some l → EngineStep agent endOk σ (σ.doControl x nd i e l)
  | finish (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (o : Outcome) (v : Option V) :
      σ.node (.exec x) = some nd → nd.x = some i → i.kind = .agent → i.life = .ending o → nd.box.pout = [] →
      nd.box.pin = [] → (∀ e ∈ nd.box.inbox, e.ref = none) → endOk x v → EngineStep agent endOk σ (σ.doFinish x i o v)

theorem EngineStep.toProto {ag : ExecId → Prop} {eo : ExecId → Option V → Prop} {σ σ' : Sys V}
    (h : EngineStep ag eo σ σ') : ProtoStep ag eo σ σ' := by
  cases h with
  | join n h1 => exact ProtoStep.join _ n h1
  | reflect p e u o b h1 h2 h3 h4 h5 h6 => exact ProtoStep.reflect _ p e u o b h1 h2 h3 h4 h5 h6
  | observe p e u b h1 h2 h3 h4 h5 h6 => exact ProtoStep.observe _ p e u b h1 h2 h3 h4 h5 h6
  | ignore p e b h1 h2 h3 h4 h5 => exact ProtoStep.ignore _ p e b h1 h2 h3 h4 h5
  | control x nd i e c l h1 h2 h3 h4 h5 => exact ProtoStep.control _ x nd i e c l h1 h2 h3 h4 h5
  | finish x nd i o v h1 h2 _ h3 h4 h5 h6 h7 => exact ProtoStep.finish _ x nd i o v h1 h2 h3 h4 h5 h6 h7

theorem control_not_ended {c : Control} {l l' : Life} (h : c.apply l = some l') : l'.isEnded = false := by
  cases c <;> cases l <;> simp [Control.apply] at h <;> subst h <;> rfl

/-- **M2 — no engine step ends a native.** A live native execution stays live through every engine step; it ends only
    by its fenced report or by a KILL. -/
theorem engine_keeps_natives {eo : ExecId → Option V → Prop} {σ σ' : Sys V} (h : EngineStep (isAgent σ) eo σ σ')
    {x : ExecId} {i : XInfo} (hi : σ.xi x = some i) (hk : i.kind = .native) (hl : i.life.isEnded = false) :
    ∃ j, σ'.xi x = some j ∧ j.life.isEnded = false := by
  cases h with
  | join n _ => exact ⟨i, by simp [Sys.xi, upd] at hi ⊢; exact hi, hl⟩
  | reflect p e u o b => exact ⟨i, by simp [Sys.doReflect, Sys.xi_modBox] at hi ⊢; first | exact hi | simp_all, hl⟩
  | observe p e u b => exact ⟨i, by simp [Sys.doObserve, Sys.xi_modBox] at hi ⊢; first | exact hi | simp_all, hl⟩
  | ignore p e b => exact ⟨i, by simp [Sys.doIgnore, Sys.xi_modBox] at hi ⊢; first | exact hi | simp_all, hl⟩
  | control y nd j e c l hn hj _ _ hc =>
    by_cases hxy : x = y
    · subst hxy
      refine ⟨{ j with life := l }, ?_, control_not_ended hc⟩
      simp [Sys.doControl, Sys.xi, upd]
    · refine ⟨i, ?_, hl⟩
      simp [Sys.doControl, Sys.xi, upd, hxy] at hi ⊢; exact hi
  | finish y nd j o v hn hj hka _ _ _ _ _ =>
    have hxy : x ≠ y := fun e => by
      subst e; simp [Sys.xi, hn, hj] at hi; rw [← hi] at hk; rw [hk] at hka; cases hka
    refine ⟨i, ?_, hl⟩
    unfold Sys.doFinish; dsimp only
    rw [Sys.xi_recRes, xi_complete]; simp [Sys.xi, upd, hxy] at hi ⊢; exact hi

/-- The end value an agent finishes with: its own program's, read from its context. -/
def MultiEnd (Prog : Env → Program V S D) (c : Core V S D) (x : ExecId) (v : Option V) : Prop :=
  ∀ e cx, c.env x = some e → c.st.ctx x = some cx → v = (Prog e).result cx

/-- **The only ways execution happens in the Core.** Every agent step uses **the program of the agent's own frozen
    environment** (`Prog e`: definition, configuration, bindings); natives act only under their assignment. -/
inductive Act (Prog : Env → Program V S D) (c : Core V S D) : AState V S D → Prop where
  | user (n m : Nat) (σ' : Sys V) : OutsideRequest c.st.sys (.user n) m σ' → Act Prog c ⟨σ', c.st.ctx, c.st.rev⟩
  | intake (n : Nat) (e : Event V) (b : Box V) :
      c.st.sys.active (.user n) = true → c.st.sys.box (.user n) = some b → e ∈ b.inbox → e.kind = .message →
      Act Prog c ⟨c.st.sys.doAdmit (.user n) e, c.st.ctx, c.st.rev⟩
  | native (x : ExecId) (w ep m : Nat) (σ' : Sys V) :
      c.assign x = some (w, ep) → OutsideRequest c.st.sys (.exec x) m σ' → Act Prog c ⟨σ', c.st.ctx, c.st.rev⟩
  | nativeIntake (x : ExecId) (w ep : Nat) (i : XInfo) (e : Event V) (b : Box V) :
      c.assign x = some (w, ep) → c.st.sys.xi x = some i → i.kind = .native →
      c.st.sys.active (.exec x) = true → c.st.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message →
      Act Prog c ⟨c.st.sys.doAdmit (.exec x) e, c.st.ctx, c.st.rev⟩
  | nativeEnd (x : ExecId) (w ep : Nat) (i : XInfo) (o : Outcome) (v : Option V) :
      c.assign x = some (w, ep) → c.st.sys.xi x = some i → i.kind = .native → i.life.isEnded = false →
      c.st.ctx x = none → Act Prog c ⟨c.st.sys.closeSubtree x o v, c.st.ctx, c.st.rev⟩
  | start (x : ExecId) (en : Env) : c.env x = some en → isAgent c.st.sys x → c.st.ctx x = none →
      Act Prog c ⟨c.st.sys, upd c.st.ctx x (some (Prog en).init), c.st.rev⟩
  | commit (x : ExecId) (en : Env) (a' : AState V S D) : c.env x = some en → Commit (Prog en) x c.st a' → Act Prog c a'
  | handle (x : ExecId) (en : Env) (a' : AState V S D) : c.env x = some en → Handle (Prog en) x c.st a' → Act Prog c a'
  | engineHandle (x : ExecId) (en : Env) (a' : AState V S D) :
      c.env x = some en → EngineHandle (Prog en) x c.st a' → Act Prog c a'
  | engineDefault (x : ExecId) (en : Env) (a' : AState V S D) :
      c.env x = some en → EngineDefault (Prog en) x c.st a' → Act Prog c a'
  | engine (σ' : Sys V) : EngineStep (isAgent c.st.sys) (MultiEnd Prog c) c.st.sys σ' →
      Act Prog c ⟨σ', c.st.ctx, c.st.rev⟩

/-- Environments after an `Act`: existing executions keep theirs; new ones get their linked environment. -/
def envAfter (keyOf : KeyOf V) (c : Core V S D) (σ' : Sys V) (y : ExecId) : Option Env :=
  if (c.st.sys.xi y).isSome then c.env y else if (σ'.xi y).isSome then childEnv keyOf c σ' y else none

/-- Every execution an `Act` creates is linked and configured (C3, C6). -/
def ChildrenOK (keyOf : KeyOf V) (c : Core V S D) (σ' : Sys V) : Prop :=
  ∀ y, c.st.sys.xi y = none → (σ'.xi y).isSome →
    ∃ e d, childEnv keyOf c σ' y = some e ∧ c.defs e.key = some d ∧ LinkOK c d e.bindings e.scope e.caps ∧
      ConfigOK d e.config

/-- `x` lies under `b` in the identity tree. -/
def Under (b x : ExecId) : Prop := x.user = b.user ∧ b.path <+: x.path

/-- A live execution. -/
def liveIn (σ : Sys V) (x : ExecId) : Bool := (σ.xi x).any (fun i => !i.life.isEnded)

/-- Narrowing the capabilities of `b` and everything under it. -/
def restrictEnv (c : Core V S D) (b : ExecId) (cs : List Nat) [DecidablePred (Under b)] : ExecId → Option Env :=
  fun y => if Under b y then (c.env y).map (fun e => { e with caps := e.caps.filter (· ∈ cs) }) else c.env y

/-- The state after a root creation: the spawn and the root's environment. -/
def afterCreate (c : Core V S D) (n k : Nat) (d : Def) (a : Option V) (caps : List Nat) (cfg binds : List (Nat × Nat)) (scope : List Nat) : Core V S D :=
  { c with st := ⟨c.st.sys.doSpawn (.user n) d.kind a, c.st.ctx, c.st.rev⟩, env := upd c.env ((Principal.user n).child (c.st.sys.fresh (.user n)).n) (some ⟨k, d.implHash, caps, binds, cfg ++ d.defaults, scope, d.data⟩) }

def afterRegister (c : Core V S D) (k : Nat) (d : Def) : Core V S D :=
  { c with defs := upd c.defs k (some d), hist := upd c.hist k (some (d.defHash, d.implHash)), published := upd c.published k true }

/-- The state after an `Act`: grants of executions that ended are dropped. -/
def afterAct (keyOf : KeyOf V) (c : Core V S D) (a' : AState V S D) : Core V S D :=
  { c with st := a', env := envAfter keyOf c a'.sys, grants := c.grants.filter (fun g => liveIn a'.sys g.exec) }

/-- The state after an assignment: a new epoch, and the previous instance's grants revoked. -/
def afterAssign (c : Core V S D) (x : ExecId) (w : Nat) : Core V S D :=
  { c with assign := upd c.assign x (some (w, c.epoch + 1)), epoch := c.epoch + 1, grants := c.grants.filter (fun g => decide (g.exec ≠ x)) }

/-- The Core's steps. -/
inductive CoreStep (Prog : Env → Program V S D) (keyOf : KeyOf V) : Core V S D → Core V S D → Prop where
  /-- execution: one `Act`, with the environments of everything it creates, atomically -/
  | step (c : Core V S D) (a' : AState V S D) :
      Act Prog c a' → ChildrenOK keyOf c a'.sys → CoreStep Prog keyOf c (afterAct keyOf c a')
  /-- a root creation by user `n`: spawn and environment in one step, linked, configured, within the user's rights -/
  | create (c : Core V S D) (n k : Nat) (d : Def) (a : Option V) (caps : List Nat) (cfg binds : List (Nat × Nat))
      (scope : List Nat) :
      c.defs k = some d → c.published k = true → ((a.bind keyOf).map (·.1)) = some k → Sub caps (c.ucaps n) →
      Sub d.requires caps → ConfigOK d (cfg ++ d.defaults) → LinkOK c d binds scope caps →
      c.st.sys.active (.user n) = true →
      OutsideRequest c.st.sys (.user n) (c.st.sys.ctr (.user n)) (c.st.sys.doSpawn (.user n) d.kind a) →
      CoreStep Prog keyOf c (afterCreate c n k d a caps cfg binds scope)
  | register (c : Core V S D) (k : Nat) (d : Def) :
      (c.hist k = none ∨ c.hist k = some (d.defHash, d.implHash)) → CoreStep Prog keyOf c (afterRegister c k d)
  | deprecate (c : Core V S D) (k : Nat) : CoreStep Prog keyOf c { c with published := upd c.published k false }
  | retire (c : Core V S D) (k : Nat) :
      (∀ x e, c.env x = some e → e.key ≠ k ∧ ∀ b ∈ e.bindings, b.2 ≠ k) →
      CoreStep Prog keyOf c { c with defs := upd c.defs k none, published := upd c.published k false }
  | grantUser (c : Core V S D) (n : Nat) (cs : List Nat) : CoreStep Prog keyOf c { c with ucaps := upd c.ucaps n cs }
  /-- narrowing: an execution and everything under it (never widening) -/
  | restrict (c : Core V S D) (b : ExecId) (cs : List Nat) [DecidablePred (Under b)] :
      CoreStep Prog keyOf c { c with env := restrictEnv c b cs }
  | registerWorker (c : Core V S D) (w : Nat) (wk : Worker) :
      c.workers w = none → CoreStep Prog keyOf c { c with workers := upd c.workers w (some wk) }
  /-- dispatchability (C7); the previous instance's grants are revoked -/
  | assign (c : Core V S D) (x : ExecId) (w : Nat) (e : Env) (wk : Worker) (i : XInfo) :
      c.env x = some e → c.workers w = some wk → e.implHash ∈ wk.offers →
      c.st.sys.xi x = some i → i.kind = .native → i.life.isEnded = false →
      CoreStep Prog keyOf c (afterAssign c x w)
  | recover (c : Core V S D) (x : ExecId) :
      CoreStep Prog keyOf c { c with assign := upd c.assign x none, grants := c.grants.filter (fun g => decide (g.exec ≠ x)) }
  /-- a workspace grant to the current instance of a live execution, within its data access -/
  | grantData (c : Core V S D) (x : ExecId) (w ep pre mode : Nat) (e : Env) :
      c.assign x = some (w, ep) → c.env x = some e → (pre, mode) ∈ e.data → liveIn c.st.sys x = true →
      CoreStep Prog keyOf c { c with grants := ⟨x, w, ep, pre, mode⟩ :: c.grants }
  | publishObject (c : Core V S D) (o h : Nat) :
      c.objects o = none → CoreStep Prog keyOf c { c with objects := upd c.objects o (some h) }
  /-- a holder takes a reference to an existing object -/
  | reference (c : Core V S D) (o h : Nat) :
      (c.objects o).isSome → CoreStep Prog keyOf c { c with holders := (o, h) :: c.holders }
  | release (c : Core V S D) (o h : Nat) :
      (o, h) ∈ c.holders → CoreStep Prog keyOf c { c with holders := c.holders.erase (o, h) }
  /-- collection only of an object nobody holds -/
  | gc (c : Core V S D) (o : Nat) : (∀ h, (o, h) ∉ c.holders) →
      CoreStep Prog keyOf c { c with objects := upd c.objects o none }

inductive CoreReach (Prog : Env → Program V S D) (keyOf : KeyOf V) : Core V S D → Core V S D → Prop where
  | refl (c : Core V S D) : CoreReach Prog keyOf c c
  | tail {c1 c2 c3 : Core V S D} : CoreReach Prog keyOf c1 c2 → CoreStep Prog keyOf c2 c3 → CoreReach Prog keyOf c1 c3

variable {Prog : Env → Program V S D} {keyOf : KeyOf V}

/-! ## C9 — every Core step is a step of the execution model, each agent running its own program -/

theorem notAgent_user' (σ : Sys V) (n : Nat) : NotAgent σ (.user n) := fun _ h => by cases h

/-- **C9, per step.** An `Act` is an `AgentStep` **of the acting agent's own program** `Prog en` (or of any program,
    for users and natives, whose steps do not depend on one); an engine step is a protocol step. Either way it is a
    step of the execution model. -/
theorem act_reach {c : Core V S D} {a' : AState V S D} (h : Act Prog c a') : Reach c.st.sys a'.sys := by
  have dummy : Env := ⟨0, 0, [], [], [], [], []⟩
  cases h with
  | user n m σ' hr => exact agent_refines_execution (P := Prog dummy) (AgentStep.actor _ _ _ _ hr)
  | intake n e b ha hb he hk =>
    exact agent_refines_execution (P := Prog dummy) (AgentStep.intake _ _ e b (notAgent_user' _ n) ha hb he hk)
  | native x w ep m σ' _ hr => exact agent_refines_execution (P := Prog dummy) (AgentStep.actor _ _ _ _ hr)
  | nativeIntake x w ep i e b _ hi hk ha hb he hek =>
    have hna : NotAgent c.st.sys (.exec x) := fun y hy hag => by
      cases hy; obtain ⟨j, hj, hk'⟩ := hag; rw [hi] at hj; cases hj; rw [hk] at hk'; cases hk'
    exact agent_refines_execution (P := Prog dummy) (AgentStep.intake _ _ e b hna ha hb he hek)
  | nativeEnd x w ep i o v _ hi hk hl _ => exact Reach.tail (Reach.refl _) (Step.nativeEnd _ x i o v hi hk hl)
  | start x en _ hx hc => exact agent_refines_execution (AgentStep.internal _ _ (Internal.start (P := Prog en) _ x hx hc))
  | commit x en a' _ hc => exact agent_refines_execution (AgentStep.internal _ _ (Internal.commit x _ _ hc))
  | handle x en a' _ hh => exact agent_refines_execution (AgentStep.internal _ _ (Internal.handle x _ _ hh))
  | engineHandle x en a' _ hh => exact agent_refines_execution (AgentStep.internal _ _ (Internal.engineHandle x _ _ hh))
  | engineDefault x en a' _ hd =>
    exact agent_refines_execution (AgentStep.internal _ _ (Internal.engineDefault x _ _ hd))
  | engine σ' hp => exact Reach.tail (Reach.refl _) hp.toProto.step

theorem core_step_reach {c c' : Core V S D} (hs : CoreStep Prog keyOf c c') : Reach c.st.sys c'.st.sys := by
  cases hs with
  | step a' ha _ => exact act_reach ha
  | create n k d a caps cfg binds scope _ _ _ _ _ _ _ _ hr => exact Reach.tail (Reach.refl _) hr.2.2.step
  | _ => exact Reach.refl _

/-- **C9, runs.** Every Core run is a run of the execution model. -/
theorem core_reach_refines {c c' : Core V S D} (hr : CoreReach Prog keyOf c c') : Reach c.st.sys c'.st.sys := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.trans ih (core_step_reach hs)

/-- **C9, consequences.** Every reachable Core state is globally valid (T1, T2). -/
theorem core_global_validity {c : Core V S D} (hr : CoreReach Prog keyOf Core.init c) : GlobalInv c.st.sys :=
  global_validity_full (core_reach_refines hr)

/-! ## The invariant -/

/-- **Valid_Core** beyond execution validity. -/
structure Valid (c : Core V S D) : Prop where
  /-- C1: a registered definition has its key's recorded hashes -/
  hist : ∀ k d, c.defs k = some d → c.hist k = some (d.defHash, d.implHash)
  /-- C6: every execution has its environment, and every environment belongs to an execution -/
  envAll : ∀ y, (c.st.sys.xi y).isSome ↔ (c.env y).isSome
  /-- C1/C3: an environment names a registered definition with its implementation -/
  envKey : ∀ y e, c.env y = some e → ∃ d, c.defs e.key = some d ∧ d.implHash = e.implHash
  /-- C3: every binding names a registered definition inside the scope -/
  envBind : ∀ y e, c.env y = some e → ∀ b ∈ e.bindings, (c.defs b.2).isSome ∧ b.2 ∈ e.scope
  /-- C4: capabilities form a tree: a child's are within its parent's -/
  capsTree : ∀ y e p ep, c.env y = some e → y.parent = .exec p → c.env p = some ep → Sub e.caps ep.caps
  /-- data access forms a tree too -/
  dataTree : ∀ y e p ep, c.env y = some e → y.parent = .exec p → c.env p = some ep → ∀ z ∈ e.data, z ∈ ep.data
  /-- C7: assignments are to workers offering the exact implementation -/
  assignOK : ∀ x w ep, c.assign x = some (w, ep) →
    ∃ e wk, c.env x = some e ∧ c.workers w = some wk ∧ e.implHash ∈ wk.offers
  /-- 𝓜: a grant is within its execution's data access, held by its **current** instance, of a live execution -/
  grantsOK : ∀ g ∈ c.grants, ∃ e, c.env g.exec = some e ∧ (g.pre, g.mode) ∈ e.data ∧
    c.assign g.exec = some (g.worker, g.epoch) ∧ liveIn c.st.sys g.exec = true
  /-- 𝓜: an object with a holder exists -/
  retained : ∀ o h, (o, h) ∈ c.holders → (c.objects o).isSome
  /-- an execution's parent execution has an environment (the tree is closed) -/
  parentEnv : ∀ y e p, c.env y = some e → y.parent = .exec p → (c.env p).isSome

theorem valid_init : Valid (Core.init : Core V S D) where
  hist := fun _ _ h => by simp [Core.init] at h
  envAll := fun y => by simp [Core.init, AState.init, Sys.xi, Sys.init]
  envKey := fun _ _ h => by simp [Core.init] at h
  envBind := fun _ _ h => by simp [Core.init] at h
  capsTree := fun _ _ _ _ h => by simp [Core.init] at h
  dataTree := fun _ _ _ _ h => by simp [Core.init] at h
  assignOK := fun _ _ _ h => by simp [Core.init] at h
  grantsOK := fun _ h => by simp [Core.init] at h
  retained := fun _ _ h => by simp [Core.init] at h
  parentEnv := fun _ _ _ h => by simp [Core.init] at h

/-! ## Preservation -/

theorem childEnv_spec {c : Core V S D} {σ' : Sys V} {y : ExecId} {e : Env} (h : childEnv keyOf c σ' y = some e) :
    ∃ px pe d, y.parent = .exec px ∧ c.env px = some pe ∧ c.defs e.key = some d ∧ e.implHash = d.implHash ∧
      Sub e.caps pe.caps ∧ e.scope = pe.scope ∧ e.bindings = d.links ∧ (∀ z ∈ e.data, z ∈ pe.data) := by
  unfold childEnv at h
  split at h
  · next k rc cfg px _ hp =>
    split at h
    · next pe d hpe hd =>
      dsimp only at h
      split at h
      · cases h
        exact ⟨px, pe, d, hp, hpe, hd, rfl, fun z hz => (List.mem_filter.mp hz).1, rfl, rfl,
          fun z hz => by simpa using (List.mem_filter.mp hz).2⟩
      · cases h
    · cases h
  · cases h

theorem act_xi {c : Core V S D} {a' : AState V S D} (hinv : Inv c.st.sys) (ha : Act Prog c a') {y : ExecId}
    (hx : (c.st.sys.xi y).isSome) : (a'.sys.xi y).isSome :=
  xi_isSome_reach (act_reach ha) hinv hx

theorem under_parent {b x p : ExecId} (hu : Under b p) (hp : x.parent = .exec p) : Under b x := by
  unfold ExecId.parent at hp
  split at hp
  · cases hp
  · cases hp
    exact ⟨hu.1, hu.2.trans (List.dropLast_prefix _)⟩

/-- **4.1 — kind consistency.** A created execution's kind is its definition's kind. -/
theorem childEnv_kind {c : Core V S D} {σ' : Sys V} {y : ExecId} {e : Env} (h : childEnv keyOf c σ' y = some e) :
    ∃ d i, c.defs e.key = some d ∧ σ'.xi y = some i ∧ i.kind = d.kind := by
  unfold childEnv at h
  split at h
  · next k rc cfg px _ hp =>
    split at h
    · next pe d hpe hd =>
      dsimp only at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨-, hk⟩ := hc
        cases hx : σ'.xi y with
        | none => rw [hx] at hk; simp at hk
        | some i => rw [hx] at hk; exact ⟨d, i, hd, rfl, by simpa using hk⟩
      · cases h
    · cases h
  · cases h

/-- **Valid_Core is preserved** by every Core step on a reachable state. -/
theorem valid_step {c c' : Core V S D} (hr : CoreReach Prog keyOf Core.init c) (h : Valid c)
    (hs : CoreStep Prog keyOf c c') : Valid c' := by
  have hinv : Inv c.st.sys := (core_global_validity hr).inv
  have envOld : ∀ y e, c.env y = some e → (c.st.sys.xi y).isSome := fun y e he => (h.envAll y).mpr (by simp [he])
  cases hs with
  | step a' ha hch =>
    have keep : ∀ y e, c.env y = some e → envAfter keyOf c a'.sys y = some e := by
      intro y e he; unfold envAfter; rw [if_pos (envOld y e he)]; exact he
    have cases_env : ∀ y e, envAfter keyOf c a'.sys y = some e →
        c.env y = some e ∨ (childEnv keyOf c a'.sys y = some e ∧ c.st.sys.xi y = none ∧ (a'.sys.xi y).isSome) := by
      intro y e he
      cases hy : c.env y with
      | some e0 => rw [keep y e0 hy] at he; cases he; exact Or.inl rfl
      | none =>
        right
        unfold envAfter at he
        have hx : (c.st.sys.xi y).isSome = false := by
          cases hxy : (c.st.sys.xi y).isSome
          · rfl
          · have := (h.envAll y).mp hxy; rw [hy] at this; cases this
        rw [if_neg (by simp [hx])] at he
        split at he
        · next h2 => exact ⟨he, by simpa using hx, h2⟩
        · cases he
    have parentOf : ∀ y e p, envAfter keyOf c a'.sys y = some e → y.parent = .exec p →
        ∃ ep, c.env p = some ep ∧ envAfter keyOf c a'.sys p = some ep := by
      intro y e p he hp
      rcases cases_env y e he with h1 | ⟨h1, -, -⟩
      · obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp (h.parentEnv y e p h1 hp)
        exact ⟨ep, hep, keep p ep hep⟩
      · obtain ⟨px, pe, -, hpx, hpe, -⟩ := childEnv_spec h1
        have hpp : px = p := Principal.exec.inj (hpx.symm.trans hp)
        subst hpp; exact ⟨pe, hpe, keep px pe hpe⟩
    refine ⟨h.hist, fun y => ?_, fun y e he => ?_, fun y e he b hb => ?_, fun y e p ep he hp hep => ?_,
      fun y e p ep he hp hep => ?_, fun x w ep hx => ?_, fun g hg => ?_, h.retained, fun y e p he hp => ?_⟩
    · show (a'.sys.xi y).isSome = true ↔ (envAfter keyOf c a'.sys y).isSome = true
      by_cases hx : (c.st.sys.xi y).isSome
      · simp only [envAfter, hx, if_true]
        exact ⟨fun _ => (h.envAll y).mp hx, fun _ => act_xi hinv ha hx⟩
      · simp only [envAfter, hx, if_false, Bool.false_eq_true]
        constructor
        · intro hx'
          obtain ⟨e, d, he, -⟩ := hch y (by simpa using hx) hx'
          rw [if_pos hx', he]; rfl
        · intro he; split at he
          · assumption
          · cases he
    · rcases cases_env y e he with h1 | ⟨h1, -, -⟩
      · exact h.envKey y e h1
      · obtain ⟨_, _, d, _, _, hd, hi, -⟩ := childEnv_spec h1; exact ⟨d, hd, hi.symm⟩
    · rcases cases_env y e he with h1 | ⟨h1, hn, hx'⟩
      · exact h.envBind y e h1 b hb
      · obtain ⟨e', d, he', hd, hl, -⟩ := hch y hn hx'
        rw [h1] at he'; cases he'
        obtain ⟨_, ⟨t, ht, -⟩, h3⟩ := hl.2.1 b.1 b.2 hb
        exact ⟨by show (c.defs b.2).isSome = true; rw [ht]; rfl, h3⟩
    · change envAfter keyOf c a'.sys p = some ep at hep
      obtain ⟨ep0, hep0, hk⟩ := parentOf y e p he hp
      rw [hk] at hep; cases hep
      rcases cases_env y e he with h1 | ⟨h1, -, -⟩
      · exact h.capsTree y e p _ h1 hp hep0
      · obtain ⟨px, pe, d, hpx, hpe, -, -, hc, -⟩ := childEnv_spec h1
        have hpp : px = p := Principal.exec.inj (hpx.symm.trans hp)
        subst hpp; rw [hpe] at hep0; cases hep0; exact hc
    · change envAfter keyOf c a'.sys p = some ep at hep
      obtain ⟨ep0, hep0, hk⟩ := parentOf y e p he hp
      rw [hk] at hep; cases hep
      rcases cases_env y e he with h1 | ⟨h1, -, -⟩
      · exact h.dataTree y e p _ h1 hp hep0
      · obtain ⟨px, pe, d, hpx, hpe, -, -, -, -, -, hdt⟩ := childEnv_spec h1
        have hpp : px = p := Principal.exec.inj (hpx.symm.trans hp)
        subst hpp; rw [hpe] at hep0; cases hep0; exact hdt
    · obtain ⟨e, wk, he, hw, ho⟩ := h.assignOK x w ep hx
      exact ⟨e, wk, keep x e he, hw, ho⟩
    · obtain ⟨hg', hl⟩ := List.mem_filter.mp hg
      obtain ⟨e, he, hd, has, -⟩ := h.grantsOK g hg'
      exact ⟨e, keep g.exec e he, hd, has, hl⟩
    · obtain ⟨ep, -, hk⟩ := parentOf y e p he hp
      show (envAfter keyOf c a'.sys p).isSome = true
      rw [hk]; rfl
  | create n k d a caps cfg binds scope hd _ _ _ _ _ hl hact _ =>
    have hcn := spawn_child_none hinv hact
    have hsx := spawn_xi c.st.sys (.user n) d.kind a
    simp only [afterCreate]
    generalize hy0d : (Principal.user n).child (c.st.sys.fresh (.user n)).n = y0 at hcn hsx ⊢
    have hy0 : c.env y0 = none := by
      cases he : c.env y0 with
      | none => rfl
      | some e => have := envOld y0 e he; simp [Sys.xi, hcn] at this
    have hne : ∀ y e, c.env y = some e → y ≠ y0 := fun y e he hy => by rw [hy, hy0] at he; cases he
    have hpar : y0.parent = .user n := by rw [← hy0d]; simp [Principal.child, ExecId.parent]
    have envU : ∀ y e, c.env y = some e → upd c.env y0 (some ⟨k, d.implHash, caps, binds, cfg ++ d.defaults, scope, d.data⟩) y = some e :=
      fun y e he => by simp [upd, hne y e he, he]
    have parentNe : ∀ y e p, c.env y = some e → y.parent = .exec p → p ≠ y0 := fun y e p he hp hp0 => by
      have := h.parentEnv y e p he hp; rw [hp0, hy0] at this; cases this
    refine ⟨h.hist, fun y => ?_, fun y e he => ?_, fun y e he b hb => ?_, fun y e p ep he hp hep => ?_,
      fun y e p ep he hp hep => ?_, fun x w ep hx => ?_, fun g hg => ?_, h.retained, fun y e p he hp => ?_⟩
    · show ((c.st.sys.doSpawn (.user n) d.kind a).xi y).isSome = true ↔ (upd c.env y0 _ y).isSome = true
      rw [hsx]
      by_cases hy : y = y0
      · subst hy; simp
      · simp only [upd, hy, if_false]; exact h.envAll y
    · simp only [upd] at he; split at he
      · cases he; exact ⟨d, hd, rfl⟩
      · exact h.envKey y e he
    · simp only [upd] at he; split at he
      · cases he; obtain ⟨_, ⟨t, ht, -⟩, h3⟩ := hl.2.1 b.1 b.2 hb; exact ⟨by simp [ht], h3⟩
      · exact h.envBind y e he b hb
    · simp only [upd] at he hep; split at he
      · next hy => rw [hy, hpar] at hp; cases hp
      · rw [if_neg (parentNe y e p he hp)] at hep; exact h.capsTree y e p ep he hp hep
    · simp only [upd] at he hep; split at he
      · next hy => rw [hy, hpar] at hp; cases hp
      · rw [if_neg (parentNe y e p he hp)] at hep; exact h.dataTree y e p ep he hp hep
    · obtain ⟨e, wk, he, hw, ho⟩ := h.assignOK x w ep hx
      exact ⟨e, wk, envU x e he, hw, ho⟩
    · obtain ⟨e, he, hd', has, hl'⟩ := h.grantsOK g hg
      refine ⟨e, envU g.exec e he, hd', has, ?_⟩
      unfold liveIn at hl' ⊢; rw [hsx, if_neg (hne g.exec e he)]; exact hl'
    · simp only [upd] at he ⊢; split at he
      · next hy => rw [hy, hpar] at hp; cases hp
      · rw [if_neg (parentNe y e p he hp)]; exact h.parentEnv y e p he hp
  | register k d hh =>
    refine ⟨fun k' d' hk => ?_, h.envAll, fun x e he => ?_, fun x e he b hb => ?_, h.capsTree, h.dataTree,
      h.assignOK, h.grantsOK, h.retained, h.parentEnv⟩
    all_goals simp only [afterRegister] at *
    · simp only [upd] at hk ⊢; split at hk
      · next e => cases hk; simp [e]
      · next e => simp [e]; exact h.hist k' d' hk
    · obtain ⟨d0, hd0, hi⟩ := h.envKey x e he
      simp only [upd]; split
      · next ek =>
        subst ek
        have h1 := h.hist _ _ hd0
        rcases hh with hn | hs'
        · rw [hn] at h1; cases h1
        · rw [hs'] at h1
          have h2 := (Prod.mk.inj (Option.some.inj h1)).2
          exact ⟨d, rfl, h2.trans hi⟩
      · exact ⟨d0, hd0, hi⟩
    · have := h.envBind x e he b hb
      simp only [upd]; split <;> simp_all
  | deprecate k => exact ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, h.assignOK, h.grantsOK,
      h.retained, h.parentEnv⟩
  | retire k hk =>
    refine ⟨fun k' d' hd => ?_, h.envAll, fun x e he => ?_, fun x e he b hb => ?_, h.capsTree, h.dataTree,
      h.assignOK, h.grantsOK, h.retained, h.parentEnv⟩
    · simp only [upd] at hd; split at hd
      · cases hd
      · exact h.hist k' d' hd
    · obtain ⟨d0, hd0, hi⟩ := h.envKey x e he
      exact ⟨d0, by simp only [upd]; rw [if_neg (hk x e he).1]; exact hd0, hi⟩
    · obtain ⟨h1, h2⟩ := h.envBind x e he b hb
      exact ⟨by simp only [upd]; rw [if_neg ((hk x e he).2 b hb)]; exact h1, h2⟩
  | grantUser n cs => exact ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, h.assignOK, h.grantsOK,
      h.retained, h.parentEnv⟩
  | restrict b cs =>
    have rs : ∀ y e, restrictEnv c b cs y = some e →
        ∃ e0, c.env y = some e0 ∧ e.key = e0.key ∧ e.implHash = e0.implHash ∧ e.bindings = e0.bindings ∧
          e.scope = e0.scope ∧ e.data = e0.data ∧ Sub e.caps e0.caps ∧ (¬ Under b y → e = e0) ∧
          (Under b y → e.caps = e0.caps.filter (· ∈ cs)) := by
      intro y e he
      unfold restrictEnv at he; split at he
      · next hu =>
        obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨e0, he0, rfl, rfl, rfl, rfl, rfl, fun z hz => (List.mem_filter.mp hz).1, fun hn => absurd hu hn,
          fun _ => rfl⟩
      · exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, fun z hz => hz, fun _ => rfl, fun hu => absurd hu (by assumption)⟩
    have rsome : ∀ y, (restrictEnv c b cs y).isSome = (c.env y).isSome := by
      intro y; unfold restrictEnv; split <;> simp
    have back : ∀ y e, c.env y = some e → ∃ e', restrictEnv c b cs y = some e' ∧ e'.implHash = e.implHash ∧
        e'.data = e.data := by
      intro y e he
      cases hr' : restrictEnv c b cs y with
      | none => have := rsome y; rw [hr', he] at this; cases this
      | some e' => obtain ⟨e0, he0, -, hi, -, -, hdd, -⟩ := rs y e' hr'; rw [he] at he0; cases he0
                   exact ⟨e', rfl, hi, hdd⟩
    refine ⟨h.hist, fun y => by show (c.st.sys.xi y).isSome = true ↔ (restrictEnv c b cs y).isSome = true; rw [rsome]; exact h.envAll y,
      fun y e he => ?_, fun y e he bb hb => ?_, fun y e p ep he hp hep => ?_, fun y e p ep he hp hep => ?_,
      fun x w ep hx => ?_, fun g hg => ?_, h.retained,
      fun y e p he hp => by show (restrictEnv c b cs p).isSome = true; rw [rsome]; obtain ⟨e0, he0, -⟩ := rs y e he; exact h.parentEnv y e0 p he0 hp⟩
    · obtain ⟨e0, he0, hk, hi, -⟩ := rs y e he
      obtain ⟨d, hd, hdi⟩ := h.envKey y e0 he0
      exact ⟨d, by rw [hk]; exact hd, by rw [hi]; exact hdi⟩
    · obtain ⟨e0, he0, -, -, hbd, hsc, -⟩ := rs y e he
      rw [hbd] at hb; rw [hsc]; exact h.envBind y e0 he0 bb hb
    · obtain ⟨e0, he0, -, -, -, -, -, hsub, hnu, hu⟩ := rs y e he
      obtain ⟨ep0, hep0, -, -, -, -, -, -, hpnu, hpu⟩ := rs p ep hep
      have base := h.capsTree y e0 p ep0 he0 hp hep0
      by_cases hup : Under b p
      · have huy := under_parent hup hp
        rw [hu huy, hpu hup]
        intro z hz
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hz
        exact List.mem_filter.mpr ⟨base z h1, h2⟩
      · rw [hpnu hup]; exact fun z hz => base z (hsub z hz)
    · obtain ⟨e0, he0, -, -, -, -, hd0, -⟩ := rs y e he
      obtain ⟨ep0, hep0, -, -, -, -, hdp, -⟩ := rs p ep hep
      rw [hd0, hdp]; exact h.dataTree y e0 p ep0 he0 hp hep0
    · obtain ⟨e, wk, he, hw, ho⟩ := h.assignOK x w ep hx
      obtain ⟨e', he', hi, -⟩ := back x e he
      exact ⟨e', wk, he', hw, by rw [hi]; exact ho⟩
    · obtain ⟨e, he, hd, has, hl⟩ := h.grantsOK g hg
      obtain ⟨e', he', -, hdd⟩ := back g.exec e he
      exact ⟨e', he', by rw [hdd]; exact hd, has, hl⟩
  | registerWorker w wk hw =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, fun x w' ep hx => ?_, h.grantsOK,
      h.retained, h.parentEnv⟩
    obtain ⟨e, wk', he, hw', ho⟩ := h.assignOK x w' ep hx
    have hne : w' ≠ w := fun e' => by rw [e', hw] at hw'; cases hw'
    exact ⟨e, wk', he, by simp [upd, hne, hw'], ho⟩
  | assign x w e wk i he hw ho _ _ _ =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, fun x' w' ep hx => ?_, fun g hg => ?_,
      h.retained, h.parentEnv⟩
    all_goals simp only [afterAssign] at *
    · simp only [upd] at hx; split at hx
      · next hx' => cases hx; subst hx'; exact ⟨e, wk, he, hw, ho⟩
      · exact h.assignOK x' w' ep hx
    · obtain ⟨hg', hne⟩ := List.mem_filter.mp hg
      obtain ⟨e', he', hd, has, hl⟩ := h.grantsOK g hg'
      exact ⟨e', he', hd, by simp only [upd]; rw [if_neg (by simpa using hne)]; exact has, hl⟩
  | recover x =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, fun x' w' ep hx => ?_, fun g hg => ?_,
      h.retained, h.parentEnv⟩
    · simp only [upd] at hx; split at hx
      · cases hx
      · exact h.assignOK x' w' ep hx
    · obtain ⟨hg', hne⟩ := List.mem_filter.mp hg
      obtain ⟨e', he', hd, has, hl⟩ := h.grantsOK g hg'
      exact ⟨e', he', hd, by simp only [upd]; rw [if_neg (by simpa using hne)]; exact has, hl⟩
  | grantData x w ep pre mode e has he hd hl =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, h.assignOK, fun g hg => ?_, h.retained,
      h.parentEnv⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨e, he, hd, has, hl⟩
    · exact h.grantsOK g hg'
  | publishObject o hh ho =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, h.assignOK, h.grantsOK,
      fun o' h' hm => ?_, h.parentEnv⟩
    simp only [upd]; split
    · rfl
    · exact h.retained o' h' hm
  | reference o hh ho =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, h.assignOK, h.grantsOK,
      fun o' h' hm => ?_, h.parentEnv⟩
    rcases List.mem_cons.mp hm with he | hm'
    · cases he; exact ho
    · exact h.retained o' h' hm'
  | release o hh hm0 =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, h.assignOK, h.grantsOK,
      fun o' h' hm => h.retained o' h' (List.mem_of_mem_erase hm), h.parentEnv⟩
  | gc o h0 =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.dataTree, h.assignOK, h.grantsOK,
      fun o' h' hm => ?_, h.parentEnv⟩
    simp only [upd]; split
    · next e => subst e; exact absurd hm (h0 h')
    · exact h.retained o' h' hm

/-- **Valid_Core on every reachable state**, together with execution validity (C9). -/
theorem core_valid {c : Core V S D} (hr : CoreReach Prog keyOf Core.init c) : Valid c ∧ GlobalInv c.st.sys := by
  refine ⟨?_, core_global_validity hr⟩
  induction hr with
  | refl => exact valid_init
  | tail hr1 hs ih => exact valid_step hr1 ih hs

/-! ## Step properties: C3, C4 at creation; C5 stability; C8 independence -/

/-- **C3, C4 at creation.** A newly created environment is linked (`LinkOK`, with its own capabilities) and configured
    against a registered definition, and its capabilities are within its creator's. -/
theorem created_linked {c c' : Core V S D} (h : Valid c) (hs : CoreStep Prog keyOf c c') {y : ExecId} {e : Env}
    (hn : c.env y = none) (he : c'.env y = some e) :
    ∃ d, c.defs e.key = some d ∧ LinkOK c d e.bindings e.scope e.caps ∧ ConfigOK d e.config ∧
      ((∃ px pe, y.parent = .exec px ∧ c.env px = some pe ∧ Sub e.caps pe.caps) ∨
       (∃ n, y.parent = .user n ∧ Sub e.caps (c.ucaps n))) := by
  cases hs with
  | step a' ha hch =>
    change envAfter keyOf c a'.sys y = some e at he
    unfold envAfter at he
    have hx : ¬ (c.st.sys.xi y).isSome := fun hx => by have := (h.envAll y).mp hx; rw [hn] at this; cases this
    rw [if_neg hx] at he
    split at he
    · next hx' =>
      obtain ⟨e', d, he', hd, hl, hcfg⟩ := hch y (by simpa using hx) hx'
      rw [he] at he'; cases he'
      obtain ⟨px, pe, d', hpx, hpe, -, -, hc, -⟩ := childEnv_spec he
      exact ⟨d, hd, hl, hcfg, Or.inl ⟨px, pe, hpx, hpe, hc⟩⟩
    · cases he
  | create n k d a caps cfg binds scope hd _ _ hsub _ hcfg hl _ _ =>
    simp only [afterCreate, upd] at he
    split at he
    · next hy =>
      cases he
      exact ⟨d, hd, hl, hcfg, Or.inr ⟨n, by rw [hy]; simp [Principal.child, ExecId.parent], hsub⟩⟩
    · rw [hn] at he; cases he
  | restrict b cs =>
    change restrictEnv c b cs y = some e at he
    unfold restrictEnv at he; split at he <;> simp [hn] at he
  | register k d _ => simp [afterRegister, hn] at he
  | assign => simp [afterAssign, hn] at he
  | _ => simp_all

/-- **C5.** No step changes an existing environment's definition, implementation, bindings, configuration, scope or
    data access; capabilities only narrow. -/
theorem env_stable {c c' : Core V S D} (h : Valid c) (hinv : Inv c.st.sys) (hs : CoreStep Prog keyOf c c') {y : ExecId}
    {e : Env} (he : c.env y = some e) :
    ∃ e', c'.env y = some e' ∧ e'.key = e.key ∧ e'.implHash = e.implHash ∧ e'.bindings = e.bindings ∧
      e'.config = e.config ∧ e'.scope = e.scope ∧ e'.data = e.data ∧ Sub e'.caps e.caps := by
  have same : c'.env y = some e → ∃ e', c'.env y = some e' ∧ e'.key = e.key ∧ e'.implHash = e.implHash ∧
      e'.bindings = e.bindings ∧ e'.config = e.config ∧ e'.scope = e.scope ∧ e'.data = e.data ∧ Sub e'.caps e.caps :=
    fun h1 => ⟨e, h1, rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => hz⟩
  have hx : (c.st.sys.xi y).isSome := (h.envAll y).mpr (by simp [he])
  cases hs with
  | step a' _ _ => exact same (by show envAfter keyOf c a'.sys y = some e; unfold envAfter; rw [if_pos hx]; exact he)
  | create n k d a caps cfg binds scope _ _ _ _ _ _ _ hact _ =>
    have hcn := spawn_child_none hinv hact
    exact same (by
      show upd c.env _ _ y = some e
      have hne : y ≠ (Principal.user n).child (c.st.sys.fresh (.user n)).n := by
        intro hy; rw [hy] at hx; simp [Sys.xi, hcn] at hx
      simp [upd, hne, he])
  | restrict b cs =>
    change ∃ e', restrictEnv c b cs y = some e' ∧ _
    unfold restrictEnv; split
    · exact ⟨{ e with caps := e.caps.filter (· ∈ cs) }, by rw [he]; rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun z hz => (List.mem_filter.mp hz).1⟩
    · exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => hz⟩
  | _ => exact same he

/-- **C8.** Only an `Act` or a root creation changes the execution state: registry, capability, worker and data
    management never do. -/
theorem management_keeps_execution {c c' : Core V S D} (hs : CoreStep Prog keyOf c c') :
    c'.st = c.st ∨ Act Prog c c'.st ∨
      ∃ n d a, c'.st = ⟨c.st.sys.doSpawn (.user n) d a, c.st.ctx, c.st.rev⟩ := by
  cases hs with
  | step a' ha _ => exact Or.inr (Or.inl ha)
  | create n k d a caps cfg binds scope _ _ _ _ _ _ _ _ _ => exact Or.inr (Or.inr ⟨n, d.kind, a, rfl⟩)
  | _ => exact Or.inl rfl

/-! ## M2 — worker fencing as a theorem -/

theorem isAgent_not_native {σ : Sys V} {x : ExecId} {i : XInfo} (ha : isAgent σ x) (hi : σ.xi x = some i)
    (hk : i.kind = .native) : False := by
  obtain ⟨j, hj, hk'⟩ := ha; rw [hi] at hj; cases hj; rw [hk] at hk'; cases hk'

/-- **M2.** A native execution makes progress of its own (a request: its interaction counter moves) only under a
    current assignment. -/
theorem native_progress_fenced {c : Core V S D} {a' : AState V S D} (ha : Act Prog c a') {x : ExecId} {i : XInfo}
    (hi : c.st.sys.xi x = some i) (hk : i.kind = .native)
    (hc : a'.sys.ctr (.exec x) ≠ c.st.sys.ctr (.exec x)) : (c.assign x).isSome := by
  cases ha with
  | user n m σ' hr => exact absurd (hr.2.2.ctr_other (q := .exec x) (by simp)) hc
  | intake n e b _ _ _ _ => exact absurd (by simp [doAdmit_ctr]) hc
  | native y w ep m σ' hy hr =>
    by_cases hxy : x = y
    · subst hxy; simp [hy]
    · exact absurd (hr.2.2.ctr_other (q := .exec x) (by simp [hxy])) hc
  | nativeIntake y w ep j e b _ _ _ _ _ _ _ => exact absurd (by simp [doAdmit_ctr]) hc
  | nativeEnd y w ep j o v _ _ _ _ _ => exact absurd (by simp) hc
  | start y en _ _ _ => exact absurd rfl hc
  | commit y en a' _ hcm =>
    cases hcm with
    | mk v σ' hag _ _ _ _ hr =>
      have hxy : x ≠ y := fun e => by subst e; exact isAgent_not_native hag hi hk
      exact absurd ((applyReqs_chain hr).ctr_other (q := .exec x) (by simp [hxy])) hc
  | handle y en a' _ hh => cases hh with | mk => exact absurd (by simp [doAdmit_ctr]) hc
  | engineHandle y en a' _ hh =>
    cases hh with
    | mk v ev b σ' hag _ _ _ _ _ _ _ _ hr =>
      have hxy : x ≠ y := fun e => by subst e; exact isAgent_not_native hag hi hk
      have := (applyReqsE_chain hr).ctr_other (q := .exec x) (by simp [hxy])
      simp only [doAdmit_ctr] at this; exact absurd this hc
  | engineDefault y en a' _ hd =>
    cases hd with
    | drop => exact absurd (by simp [doIgnore_ctr]) hc
    | toParent ev w b hag _ _ hr hb he hk' hu hcan hp =>
      have hxy : x ≠ y := fun e => by subst e; exact isAgent_not_native hag hi hk
      exact absurd ((ActorStep.forwardQ _ ev w _ b hr hb he hk' hu hcan hp).ctr_other (q := .exec x) (by simp [hxy])) hc
    | fail ev w b hag _ _ hr hb he hk' hu _ =>
      have hxy : x ≠ y := fun e => by subst e; exact isAgent_not_native hag hi hk
      exact absurd ((ActorStep.resolveQ _ ev w .failed b hr hb he hk' hu).ctr_other (q := .exec x) (by simp [hxy])) hc
  | engine σ' hp => exact absurd (by rw [hp.toProto.ctr_eq]) hc

end Entelia.Core
