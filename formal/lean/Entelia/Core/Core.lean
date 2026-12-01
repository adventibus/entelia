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
  retain    : Nat → Nat

def Core.init : Core V S D :=
  ⟨AState.init, fun _ => none, fun _ => none, fun _ => false, fun _ => none, fun _ => [], fun _ => none, fun _ => none,
   0, [], fun _ => none, fun _ => 0⟩

def Sub (a b : List Nat) : Prop := ∀ z ∈ a, z ∈ b

/-- **Linking** (C3): every import is bound to a registered, published definition with the required interface, inside
    the scope; every binding is for a declared import. -/
def LinkOK (c : Core V S D) (d : Def) (binds : List (Nat × Nat)) (scope : List Nat) : Prop :=
  (∀ i req, (i, req) ∈ d.imports → ∃ k t, (i, k) ∈ binds ∧ c.defs k = some t ∧ c.published k = true ∧
    t.defHash = req ∧ k ∈ scope) ∧
  (∀ i k, (i, k) ∈ binds → (∃ req, (i, req) ∈ d.imports) ∧ (c.defs k).isSome ∧ k ∈ scope)

/-- **Configuration**: only keys of the definition's schema. -/
def ConfigOK (d : Def) (cfg : List (Nat × Nat)) : Prop := ∀ kv ∈ cfg, kv.1 ∈ d.schema

/-- The environment of an execution `y` an `Act` created: its definition is named by its intent (`keyOf`), bound by
    its parent, in the parent's scope, within the parent's capabilities (authorisation at invocation, C4); it inherits
    the parent's capabilities and scope and takes the definition's default bindings, configuration and data access. -/
def childEnv (keyOf : V → Option Nat) (c : Core V S D) (σ' : Sys V) (y : ExecId) : Option Env :=
  match (σ'.intent y).bind keyOf, y.parent with
  | some k, .exec px =>
    match c.env px, c.defs k with
    | some pe, some d =>
      if pe.bindings.any (·.2 == k) && d.requires.all (· ∈ pe.caps) && pe.scope.contains k then
        some ⟨k, d.implHash, pe.caps, d.links, d.defaults, pe.scope, d.data⟩
      else none
    | _, _ => none
  | _, _ => none

/-- An engine protocol step ends no live native execution (a native's end is its fenced report). -/
def NoNativeEnd (a : AState V S D) (σ' : Sys V) : Prop :=
  ∀ x i, a.sys.xi x = some i → i.kind = .native → i.life.isEnded = false →
    ∃ j, σ'.xi x = some j ∧ j.life.isEnded = false

/-- **The only ways execution happens in the Core** (no bypass of transitions, handlers or fencing). -/
inductive Act (P : Program V S D) (c : Core V S D) : AState V S D → Prop where
  | user (n m : Nat) (σ' : Sys V) : OutsideRequest c.st.sys (.user n) m σ' → Act P c ⟨σ', c.st.ctx, c.st.rev⟩
  | intake (n : Nat) (e : Event V) (b : Box V) :
      c.st.sys.active (.user n) = true → c.st.sys.box (.user n) = some b → e ∈ b.inbox → e.kind = .message →
      Act P c ⟨c.st.sys.doAdmit (.user n) e, c.st.ctx, c.st.rev⟩
  | native (x : ExecId) (w ep m : Nat) (σ' : Sys V) :
      c.assign x = some (w, ep) → OutsideRequest c.st.sys (.exec x) m σ' → Act P c ⟨σ', c.st.ctx, c.st.rev⟩
  | nativeEnd (x : ExecId) (w ep : Nat) (i : XInfo) (o : Outcome) (v : Option V) :
      c.assign x = some (w, ep) → c.st.sys.xi x = some i → i.kind = .native → i.life.isEnded = false →
      c.st.ctx x = none → Act P c ⟨c.st.sys.closeSubtree x o v, c.st.ctx, c.st.rev⟩
  | start (x : ExecId) : isAgent c.st.sys x → c.st.ctx x = none →
      Act P c ⟨c.st.sys, upd c.st.ctx x (some P.init), c.st.rev⟩
  | commit (x : ExecId) (a' : AState V S D) : Commit P x c.st a' → Act P c a'
  | handle (x : ExecId) (a' : AState V S D) : Handle P x c.st a' → Act P c a'
  | engineHandle (x : ExecId) (a' : AState V S D) : EngineHandle P x c.st a' → Act P c a'
  | engine (σ' : Sys V) : ProtoStep (isAgent c.st.sys) (AgentEnd P c.st) c.st.sys σ' → NoNativeEnd c.st σ' →
      Act P c ⟨σ', c.st.ctx, c.st.rev⟩

/-- Environments after an `Act`: existing executions keep theirs; new ones get their linked environment. -/
def envAfter (keyOf : V → Option Nat) (c : Core V S D) (σ' : Sys V) (y : ExecId) : Option Env :=
  if (c.st.sys.xi y).isSome then c.env y else if (σ'.xi y).isSome then childEnv keyOf c σ' y else none

/-- Every execution an `Act` creates is linked (C3, C6). -/
def ChildrenOK (keyOf : V → Option Nat) (c : Core V S D) (σ' : Sys V) : Prop :=
  ∀ y, c.st.sys.xi y = none → (σ'.xi y).isSome →
    ∃ e d, childEnv keyOf c σ' y = some e ∧ c.defs e.key = some d ∧ LinkOK c d e.bindings e.scope

/-- `x` lies under `b` in the identity tree. -/
def Under (b x : ExecId) : Prop := x.user = b.user ∧ b.path <+: x.path

/-- Narrowing the capabilities of `b` and everything under it. -/
def restrictEnv (c : Core V S D) (b : ExecId) (cs : List Nat) [DecidablePred (Under b)] : ExecId → Option Env :=
  fun y => if Under b y then (c.env y).map (fun e => { e with caps := e.caps.filter (· ∈ cs) }) else c.env y

/-- The state after a root creation: the spawn and the root's environment. -/
def afterCreate (c : Core V S D) (n k : Nat) (d : Def) (a : Option V) (caps : List Nat) (cfg binds : List (Nat × Nat)) (scope : List Nat) : Core V S D :=
  { c with st := ⟨c.st.sys.doSpawn (.user n) d.kind a, c.st.ctx, c.st.rev⟩, env := upd c.env ((Principal.user n).child (c.st.sys.fresh (.user n)).n) (some ⟨k, d.implHash, caps, binds, cfg ++ d.defaults, scope, d.data⟩) }

def afterRegister (c : Core V S D) (k : Nat) (d : Def) : Core V S D :=
  { c with defs := upd c.defs k (some d), hist := upd c.hist k (some (d.defHash, d.implHash)), published := upd c.published k true }

/-- The Core's steps. -/
inductive CoreStep (P : Program V S D) (keyOf : V → Option Nat) : Core V S D → Core V S D → Prop where
  /-- execution: one `Act`, with the environments of everything it creates, atomically -/
  | step (c : Core V S D) (a' : AState V S D) :
      Act P c a' → ChildrenOK keyOf c a'.sys →
      CoreStep P keyOf c { c with st := a', env := envAfter keyOf c a'.sys }
  /-- a root creation by user `n`: spawn and environment in one step, linked, configured, within the user's rights -/
  | create (c : Core V S D) (n k : Nat) (d : Def) (a : Option V) (caps : List Nat) (cfg binds : List (Nat × Nat))
      (scope : List Nat) :
      c.defs k = some d → c.published k = true → (a.bind keyOf) = some k → Sub caps (c.ucaps n) →
      Sub d.requires caps → ConfigOK d cfg → LinkOK c d binds scope → c.st.sys.active (.user n) = true →
      OutsideRequest c.st.sys (.user n) (c.st.sys.ctr (.user n)) (c.st.sys.doSpawn (.user n) d.kind a) →
      CoreStep P keyOf c (afterCreate c n k d a caps cfg binds scope)
  | register (c : Core V S D) (k : Nat) (d : Def) :
      (c.hist k = none ∨ c.hist k = some (d.defHash, d.implHash)) →
      CoreStep P keyOf c (afterRegister c k d)
  | deprecate (c : Core V S D) (k : Nat) : CoreStep P keyOf c { c with published := upd c.published k false }
  | retire (c : Core V S D) (k : Nat) :
      (∀ x e, c.env x = some e → e.key ≠ k ∧ ∀ b ∈ e.bindings, b.2 ≠ k) →
      CoreStep P keyOf c { c with defs := upd c.defs k none, published := upd c.published k false }
  | grantUser (c : Core V S D) (n : Nat) (cs : List Nat) : CoreStep P keyOf c { c with ucaps := upd c.ucaps n cs }
  /-- narrowing: an execution and everything under it (never widening) -/
  | restrict (c : Core V S D) (b : ExecId) (cs : List Nat) [DecidablePred (Under b)] :
      CoreStep P keyOf c { c with env := restrictEnv c b cs }
  | registerWorker (c : Core V S D) (w : Nat) (wk : Worker) :
      c.workers w = none → CoreStep P keyOf c { c with workers := upd c.workers w (some wk) }
  /-- dispatchability (C7) -/
  | assign (c : Core V S D) (x : ExecId) (w : Nat) (e : Env) (wk : Worker) (i : XInfo) :
      c.env x = some e → c.workers w = some wk → e.implHash ∈ wk.offers →
      c.st.sys.xi x = some i → i.kind = .native → i.life.isEnded = false →
      CoreStep P keyOf c { c with assign := upd c.assign x (some (w, c.epoch + 1)), epoch := c.epoch + 1 }
  | recover (c : Core V S D) (x : ExecId) : CoreStep P keyOf c { c with assign := upd c.assign x none }
  /-- a workspace grant to the current instance, within the execution's data access -/
  | grantData (c : Core V S D) (x : ExecId) (w ep pre mode : Nat) (e : Env) :
      c.assign x = some (w, ep) → c.env x = some e → (pre, mode) ∈ e.data →
      CoreStep P keyOf c { c with grants := ⟨x, w, ep, pre, mode⟩ :: c.grants }
  | publishObject (c : Core V S D) (o h : Nat) :
      c.objects o = none → CoreStep P keyOf c { c with objects := upd c.objects o (some h) }
  | reference (c : Core V S D) (o : Nat) :
      (c.objects o).isSome → CoreStep P keyOf c { c with retain := upd c.retain o (c.retain o + 1) }
  | release (c : Core V S D) (o : Nat) :
      c.retain o > 0 → CoreStep P keyOf c { c with retain := upd c.retain o (c.retain o - 1) }
  | gc (c : Core V S D) (o : Nat) : c.retain o = 0 → CoreStep P keyOf c { c with objects := upd c.objects o none }

inductive CoreReach (P : Program V S D) (keyOf : V → Option Nat) : Core V S D → Core V S D → Prop where
  | refl (c : Core V S D) : CoreReach P keyOf c c
  | tail {c1 c2 c3 : Core V S D} : CoreReach P keyOf c1 c2 → CoreStep P keyOf c2 c3 → CoreReach P keyOf c1 c3

variable {P : Program V S D} {keyOf : V → Option Nat}

/-! ## C9 — every Core step refines the agent system -/

theorem notAgent_user' (σ : Sys V) (n : Nat) : NotAgent σ (.user n) := fun _ h => by cases h

theorem act_refines {c : Core V S D} {a' : AState V S D} (h : Act P c a') : AgentStep P c.st a' := by
  cases h with
  | user n m σ' hr => exact AgentStep.actor _ _ _ _ hr
  | intake n e b ha hb he hk => exact AgentStep.intake _ _ e b (notAgent_user' _ n) ha hb he hk
  | native x w ep m σ' _ hr => exact AgentStep.actor _ _ _ _ hr
  | nativeEnd x w ep i o v _ hi hk hl hc =>
    refine AgentStep.internal _ _ (Internal.proto _ _ (ProtoStep.nativeEnd _ x i o v hi hk hl))
  | start x hx hc => exact AgentStep.internal _ _ (Internal.start _ x hx hc)
  | commit x a' hc => exact AgentStep.internal _ _ (Internal.commit x _ _ hc)
  | handle x a' hh => exact AgentStep.internal _ _ (Internal.handle x _ _ hh)
  | engineHandle x a' hh => exact AgentStep.internal _ _ (Internal.engineHandle x _ _ hh)
  | engine σ' hp _ => exact AgentStep.internal _ _ (Internal.proto _ _ hp)

/-- **C9.** Every Core step leaves the agent system unchanged or is one `AgentStep` of it. -/
theorem core_step_refines {c c' : Core V S D} (hs : CoreStep P keyOf c c') : c'.st = c.st ∨ AgentStep P c.st c'.st := by
  cases hs with
  | step a' ha _ => exact Or.inr (act_refines ha)
  | create n k d a caps cfg binds scope _ _ _ _ _ _ _ _ hr => exact Or.inr (AgentStep.actor _ _ _ _ hr)
  | _ => exact Or.inl rfl

theorem core_reach_refines {c c' : Core V S D} (hr : CoreReach P keyOf c c') : AReach P c.st c'.st := by
  induction hr with
  | refl => exact AReach.refl _
  | tail _ hs ih =>
    rcases core_step_refines hs with e | h
    · rw [e]; exact ih
    · exact AReach.tail ih h

/-- **C9, consequences.** Every reachable Core state's agent system is reachable in the agent model: global validity
    (T1) and all agent-model theorems hold of it. -/
theorem core_global_validity {c : Core V S D} (hr : CoreReach P keyOf Core.init c) : GlobalInv c.st.sys :=
  agent_global_validity (core_reach_refines hr)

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
  /-- C7: assignments are to workers offering the exact implementation -/
  assignOK : ∀ x w ep, c.assign x = some (w, ep) →
    ∃ e wk, c.env x = some e ∧ c.workers w = some wk ∧ e.implHash ∈ wk.offers
  /-- 𝓜: grants are within the execution's data access -/
  grantsOK : ∀ g ∈ c.grants, ∃ e, c.env g.exec = some e ∧ (g.pre, g.mode) ∈ e.data
  /-- 𝓜: a retained object exists -/
  retained : ∀ o, c.retain o > 0 → (c.objects o).isSome
  /-- an execution's parent execution has an environment (the tree is closed) -/
  parentEnv : ∀ y e p, c.env y = some e → y.parent = .exec p → (c.env p).isSome

theorem valid_init : Valid (Core.init : Core V S D) where
  hist := fun _ _ h => by simp [Core.init] at h
  envAll := fun y => by simp [Core.init, AState.init, Sys.xi, Sys.init]
  envKey := fun _ _ h => by simp [Core.init] at h
  envBind := fun _ _ h => by simp [Core.init] at h
  capsTree := fun _ _ _ _ h => by simp [Core.init] at h
  assignOK := fun _ _ _ h => by simp [Core.init] at h
  grantsOK := fun _ h => by simp [Core.init] at h
  retained := fun _ h => by simp [Core.init] at h
  parentEnv := fun _ _ _ h => by simp [Core.init] at h

/-! ## Preservation -/

theorem childEnv_spec {c : Core V S D} {σ' : Sys V} {y : ExecId} {e : Env} (h : childEnv keyOf c σ' y = some e) :
    ∃ px pe d, y.parent = .exec px ∧ c.env px = some pe ∧ c.defs e.key = some d ∧ e.implHash = d.implHash ∧
      e.caps = pe.caps ∧ e.scope = pe.scope ∧ e.bindings = d.links ∧ e.data = d.data := by
  unfold childEnv at h
  split at h
  · next k px _ hp =>
    split at h
    · next pe d hpe hd =>
      split at h
      · cases h; exact ⟨px, pe, d, hp, hpe, hd, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem act_xi {c : Core V S D} {a' : AState V S D} (hinv : Inv c.st.sys) (ha : Act P c a') {y : ExecId}
    (hx : (c.st.sys.xi y).isSome) : (a'.sys.xi y).isSome :=
  xi_isSome_reach (agent_refines_execution (act_refines ha)) hinv hx

theorem under_parent {b x p : ExecId} (hu : Under b p) (hp : x.parent = .exec p) : Under b x := by
  unfold ExecId.parent at hp
  split at hp
  · cases hp
  · cases hp
    exact ⟨hu.1, hu.2.trans (List.dropLast_prefix _)⟩

/-- **Valid_Core is preserved** by every Core step on a reachable state. -/
theorem valid_step {c c' : Core V S D} (hr : CoreReach P keyOf Core.init c) (h : Valid c) (hs : CoreStep P keyOf c c') :
    Valid c' := by
  have hinv : Inv c.st.sys := (core_global_validity hr).inv
  have envOld : ∀ y e, c.env y = some e → (c.st.sys.xi y).isSome := fun y e he => (h.envAll y).mpr (by simp [he])
  cases hs with
  | step a' ha hch =>
    -- existing executions keep their environment
    have keep : ∀ y e, c.env y = some e → envAfter keyOf c a'.sys y = some e := by
      intro y e he; unfold envAfter; rw [if_pos (envOld y e he)]; exact he
    -- a new environment is a linked child of an existing parent
    have new : ∀ y e, c.env y = none → envAfter keyOf c a'.sys y = some e →
        childEnv keyOf c a'.sys y = some e ∧ c.st.sys.xi y = none ∧ (a'.sys.xi y).isSome := by
      intro y e hn he
      unfold envAfter at he
      have hx : (c.st.sys.xi y).isSome = false := by
        cases hxy : (c.st.sys.xi y).isSome
        · rfl
        · have := (h.envAll y).mp hxy; rw [hn] at this; cases this
      rw [if_neg (by simp [hx])] at he
      split at he
      · next h2 => exact ⟨he, by simpa using hx, h2⟩
      · cases he
    have cases_env : ∀ y e, envAfter keyOf c a'.sys y = some e →
        c.env y = some e ∨ (childEnv keyOf c a'.sys y = some e ∧ c.st.sys.xi y = none ∧ (a'.sys.xi y).isSome) := by
      intro y e he
      cases hy : c.env y with
      | none => exact Or.inr (new y e hy he)
      | some e0 => rw [keep y e0 hy] at he; cases he; exact Or.inl rfl
    refine ⟨h.hist, fun y => ?_, fun y e he => ?_, fun y e he b hb => ?_, fun y e p ep he hp hep => ?_,
      fun x w ep hx => ?_, fun g hg => ?_, h.retained, fun y e p he hp => ?_⟩
    · -- envAll
      by_cases hx : (c.st.sys.xi y).isSome
      · simp only [envAfter, hx, if_true]
        exact ⟨fun _ => (h.envAll y).mp hx, fun _ => act_xi hinv ha hx⟩
      · simp only [envAfter, hx, if_false, Bool.false_eq_true]
        constructor
        · intro hx'
          have hn : c.st.sys.xi y = none := by simpa using hx
          obtain ⟨e, d, he, -, -⟩ := hch y hn hx'
          rw [if_pos hx', he]; rfl
        · intro he; split at he
          · assumption
          · cases he
    · rcases cases_env y e he with h1 | ⟨h1, -, -⟩
      · exact h.envKey y e h1
      · obtain ⟨_, _, d, _, _, hd, hi, -⟩ := childEnv_spec h1; exact ⟨d, hd, hi.symm⟩
    · rcases cases_env y e he with h1 | ⟨h1, hn, hx'⟩
      · exact h.envBind y e h1 b hb
      · obtain ⟨e', d, he', hd, hl⟩ := hch y hn hx'
        rw [h1] at he'; cases he'
        obtain ⟨_, h2, h3⟩ := hl.2 b.1 b.2 hb
        exact ⟨h2, h3⟩
    · change envAfter keyOf c a'.sys p = some ep at hep
      change envAfter keyOf c a'.sys y = some e at he
      rcases cases_env y e he with h1 | ⟨h1, -, -⟩
      · obtain ⟨ep0, hep0⟩ := Option.isSome_iff_exists.mp (h.parentEnv y e p h1 hp)
        rw [keep p ep0 hep0] at hep
        have := Option.some.inj hep; subst this
        exact h.capsTree y e p _ h1 hp hep0
      · obtain ⟨px, pe, d, hpx, hpe, -, -, hc, -⟩ := childEnv_spec h1
        have hpp : px = p := Principal.exec.inj (hpx.symm.trans hp)
        rw [keep p pe (hpp ▸ hpe)] at hep; cases hep
        rw [hc]; exact fun z hz => hz
    · obtain ⟨e, wk, he, hw, ho⟩ := h.assignOK x w ep hx
      exact ⟨e, wk, keep x e he, hw, ho⟩
    · obtain ⟨e, he, hd⟩ := h.grantsOK g hg
      exact ⟨e, keep g.exec e he, hd⟩
    · change envAfter keyOf c a'.sys y = some e at he
      show (envAfter keyOf c a'.sys p).isSome = true
      rcases cases_env y e he with h1 | ⟨h1, -, -⟩
      · obtain ⟨ep0, hep0⟩ := Option.isSome_iff_exists.mp (h.parentEnv y e p h1 hp)
        rw [keep p ep0 hep0]; rfl
      · obtain ⟨px, pe, d, hpx, hpe, -⟩ := childEnv_spec h1
        have hpp : px = p := Principal.exec.inj (hpx.symm.trans hp)
        rw [keep p pe (hpp ▸ hpe)]; rfl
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
    refine ⟨h.hist, fun y => ?_, fun y e he => ?_, fun y e he b hb => ?_, fun y e p ep he hp hep => ?_,
      fun x w ep hx => ?_, fun g hg => ?_, h.retained, fun y e p he hp => ?_⟩
    · show ((c.st.sys.doSpawn (.user n) d.kind a).xi y).isSome = true ↔ (upd c.env y0 _ y).isSome = true
      rw [hsx]
      by_cases hy : y = y0
      · subst hy; simp
      · simp only [upd, hy, if_false]; exact h.envAll y
    · simp only [upd] at he; split at he
      · cases he; exact ⟨d, hd, rfl⟩
      · exact h.envKey y e he
    · simp only [upd] at he; split at he
      · cases he; obtain ⟨_, h2, h3⟩ := hl.2 b.1 b.2 hb; exact ⟨h2, h3⟩
      · exact h.envBind y e he b hb
    · simp only [upd] at he hep; split at he
      · next hy => rw [hy, hpar] at hp; cases hp
      · split at hep
        · next hp0 =>
          have := h.parentEnv y e p he hp
          rw [hp0, hy0] at this; cases this
        · exact h.capsTree y e p ep he hp hep
    · obtain ⟨e, wk, he, hw, ho⟩ := h.assignOK x w ep hx
      exact ⟨e, wk, by show upd c.env y0 _ x = some e; simp [upd, hne x e he, he], hw, ho⟩
    · obtain ⟨e, he, hd'⟩ := h.grantsOK g hg
      exact ⟨e, by show upd c.env y0 _ g.exec = some e; simp [upd, hne g.exec e he, he], hd'⟩
    · simp only [upd] at he ⊢; split at he
      · next hy => rw [hy, hpar] at hp; cases hp
      · have := h.parentEnv y e p he hp
        split
        · rfl
        · exact this
  | register k d hh =>
    refine ⟨fun k' d' hk => ?_, h.envAll, fun x e he => ?_, fun x e he b hb => ?_, h.capsTree, h.assignOK,
      h.grantsOK, h.retained, h.parentEnv⟩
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
  | deprecate k => exact ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.assignOK, h.grantsOK, h.retained,
      h.parentEnv⟩
  | retire k hk =>
    refine ⟨fun k' d' hd => ?_, h.envAll, fun x e he => ?_, fun x e he b hb => ?_, h.capsTree, h.assignOK,
      h.grantsOK, h.retained, h.parentEnv⟩
    · simp only [upd] at hd; split at hd
      · cases hd
      · exact h.hist k' d' hd
    · obtain ⟨d0, hd0, hi⟩ := h.envKey x e he
      exact ⟨d0, by simp only [upd]; rw [if_neg (hk x e he).1]; exact hd0, hi⟩
    · obtain ⟨h1, h2⟩ := h.envBind x e he b hb
      exact ⟨by simp only [upd]; rw [if_neg ((hk x e he).2 b hb)]; exact h1, h2⟩
  | grantUser n cs => exact ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.assignOK, h.grantsOK, h.retained,
      h.parentEnv⟩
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
    refine ⟨h.hist, fun y => by show (c.st.sys.xi y).isSome = true ↔ (restrictEnv c b cs y).isSome = true; rw [rsome]; exact h.envAll y, fun y e he => ?_, fun y e he bb hb => ?_,
      fun y e p ep he hp hep => ?_, fun x w ep hx => ?_, fun g hg => ?_, h.retained,
      fun y e p he hp => by rw [rsome]; obtain ⟨e0, he0, -⟩ := rs y e he; exact h.parentEnv y e0 p he0 hp⟩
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
    · obtain ⟨e, wk, he, hw, ho⟩ := h.assignOK x w ep hx
      cases hr' : restrictEnv c b cs x with
      | none => have := rsome x; rw [hr', he] at this; cases this
      | some e' => obtain ⟨e0, he0, -, hi, -⟩ := rs x e' hr'; rw [he] at he0; cases he0
                   exact ⟨e', wk, hr', hw, by rw [hi]; exact ho⟩
    · obtain ⟨e, he, hd⟩ := h.grantsOK g hg
      cases hr' : restrictEnv c b cs g.exec with
      | none => have := rsome g.exec; rw [hr', he] at this; cases this
      | some e' => obtain ⟨e0, he0, -, -, -, -, hdd, -⟩ := rs g.exec e' hr'; rw [he] at he0; cases he0
                   exact ⟨e', hr', by rw [hdd]; exact hd⟩
  | registerWorker w wk hw =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, fun x w' ep hx => ?_, h.grantsOK, h.retained,
      h.parentEnv⟩
    obtain ⟨e, wk', he, hw', ho⟩ := h.assignOK x w' ep hx
    have hne : w' ≠ w := fun e' => by rw [e', hw] at hw'; cases hw'
    exact ⟨e, wk', he, by simp [upd, hne, hw'], ho⟩
  | assign x w e wk i he hw ho _ _ _ =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, fun x' w' ep hx => ?_, h.grantsOK, h.retained,
      h.parentEnv⟩
    simp only [upd] at hx; split at hx
    · next hx' => cases hx; subst hx'; exact ⟨e, wk, he, hw, ho⟩
    · exact h.assignOK x' w' ep hx
  | recover x =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, fun x' w' ep hx => ?_, h.grantsOK, h.retained,
      h.parentEnv⟩
    simp only [upd] at hx; split at hx
    · cases hx
    · exact h.assignOK x' w' ep hx
  | grantData x w ep pre mode e _ he hd =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.assignOK, fun g hg => ?_, h.retained, h.parentEnv⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨e, he, hd⟩
    · exact h.grantsOK g hg'
  | publishObject o hh ho =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.assignOK, h.grantsOK, fun o' hr' => ?_, h.parentEnv⟩
    simp only [upd]; split
    · rfl
    · exact h.retained o' hr'
  | reference o ho =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.assignOK, h.grantsOK, fun o' hr' => ?_, h.parentEnv⟩
    simp only [upd] at hr'; split at hr'
    · next e => subst e; exact ho
    · exact h.retained o' hr'
  | release o ho =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.assignOK, h.grantsOK, fun o' hr' => ?_, h.parentEnv⟩
    simp only [upd] at hr'; split at hr'
    · next e => subst e; exact h.retained _ ho
    · exact h.retained o' hr'
  | gc o h0 =>
    refine ⟨h.hist, h.envAll, h.envKey, h.envBind, h.capsTree, h.assignOK, h.grantsOK, fun o' hr' => ?_, h.parentEnv⟩
    simp only [upd]; split
    · next e => subst e; rw [h0] at hr'; cases hr'
    · exact h.retained o' hr'

/-- **Valid_Core on every reachable state** (C1, C3, C4, C6, C7, 𝓜), together with execution validity (C9). -/
theorem core_valid {c : Core V S D} (hr : CoreReach P keyOf Core.init c) : Valid c ∧ GlobalInv c.st.sys := by
  refine ⟨?_, core_global_validity hr⟩
  induction hr with
  | refl => exact valid_init
  | tail hr1 hs ih => exact valid_step hr1 ih hs

/-! ## Step properties: C3, C4 at creation; C5 stability; C8 independence -/

/-- **C3, C4 at creation.** A newly created environment is linked against a registered definition (`LinkOK`), and its
    capabilities are within its creator's: the parent execution's, or the creating user's. -/
theorem created_linked {c c' : Core V S D} (h : Valid c) (hs : CoreStep P keyOf c c') {y : ExecId} {e : Env}
    (hn : c.env y = none) (he : c'.env y = some e) :
    ∃ d, c.defs e.key = some d ∧ LinkOK c d e.bindings e.scope ∧
      ((∃ px pe, y.parent = .exec px ∧ c.env px = some pe ∧ e.caps = pe.caps) ∨
       (∃ n, y.parent = .user n ∧ Sub e.caps (c.ucaps n))) := by
  cases hs with
  | step a' ha hch =>
    change envAfter keyOf c a'.sys y = some e at he
    unfold envAfter at he
    have hx : ¬ (c.st.sys.xi y).isSome := fun hx => by have := (h.envAll y).mp hx; rw [hn] at this; cases this
    rw [if_neg hx] at he
    split at he
    · next hx' =>
      obtain ⟨e', d, he', hd, hl⟩ := hch y (by simpa using hx) hx'
      rw [he] at he'; cases he'
      obtain ⟨px, pe, d', hpx, hpe, -, -, hc, -⟩ := childEnv_spec he
      exact ⟨d, hd, hl, Or.inl ⟨px, pe, hpx, hpe, hc⟩⟩
    · cases he
  | create n k d a caps cfg binds scope hd _ _ hsub _ _ hl _ _ =>
    simp only [afterCreate, upd] at he
    split at he
    · next hy =>
      cases he
      refine ⟨d, hd, hl, Or.inr ⟨n, by rw [hy]; simp [Principal.child, ExecId.parent], hsub⟩⟩
    · rw [hn] at he; cases he
  | restrict b cs =>
    change restrictEnv c b cs y = some e at he
    unfold restrictEnv at he; split at he <;> simp [hn] at he
  | register k d _ => simp [afterRegister, hn] at he
  | _ => simp_all

/-- **C5.** No step changes an existing environment's definition, implementation, bindings, configuration, scope or
    data access; capabilities only narrow. -/
theorem env_stable {c c' : Core V S D} (h : Valid c) (hinv : Inv c.st.sys) (hs : CoreStep P keyOf c c') {y : ExecId} {e : Env}
    (he : c.env y = some e) :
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

/-- **C8.** Only an `Act` or a root creation changes the agent system: registry, capability, worker and data
    management never do. -/
theorem management_keeps_execution {c c' : Core V S D} (hs : CoreStep P keyOf c c') :
    c'.st = c.st ∨ Act P c c'.st ∨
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
    current assignment — a report by a worker that holds no assignment for it is impossible. -/
theorem native_progress_fenced {c : Core V S D} {a' : AState V S D} (ha : Act P c a') {x : ExecId} {i : XInfo}
    (hi : c.st.sys.xi x = some i) (hk : i.kind = .native)
    (hc : a'.sys.ctr (.exec x) ≠ c.st.sys.ctr (.exec x)) : (c.assign x).isSome := by
  cases ha with
  | user n m σ' hr => exact absurd (hr.2.2.ctr_other (q := .exec x) (by simp)) hc
  | intake n e b _ _ _ _ => exact absurd (by simp [doAdmit_ctr]) hc
  | native y w ep m σ' hy hr =>
    by_cases hxy : x = y
    · subst hxy; simp [hy]
    · exact absurd (hr.2.2.ctr_other (q := .exec x) (by simp [hxy])) hc
  | nativeEnd y w ep j o v _ _ _ _ _ => exact absurd (by simp) hc
  | start y _ _ => exact absurd rfl hc
  | commit y a' hcm =>
    cases hcm with
    | mk v σ' hag _ _ _ _ hr =>
      have hxy : x ≠ y := fun e => by subst e; exact isAgent_not_native hag hi hk
      exact absurd ((applyReqs_chain hr).ctr_other (q := .exec x) (by simp [hxy])) hc
  | handle y a' hh => cases hh with | mk => exact absurd (by simp [doAdmit_ctr]) hc
  | engineHandle y a' hh =>
    cases hh with
    | mk v ev b σ' hag _ _ _ _ _ _ _ _ hr =>
      have hxy : x ≠ y := fun e => by subst e; exact isAgent_not_native hag hi hk
      have := (applyReqsE_chain hr).ctr_other (q := .exec x) (by simp [hxy])
      simp only [doAdmit_ctr] at this; exact absurd this hc
  | engine σ' hp _ => exact absurd (by rw [hp.ctr_eq]) hc

end Entelia.Core
