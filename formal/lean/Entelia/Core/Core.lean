module

public import Entelia.Model.Concurrent

/-!
# The Core (step 02): Σ_Core = Σ_Exec × 𝓡 × 𝓑 × 𝓒 × 𝓦

The Core state extends the verified execution state with the definition registry, the frozen execution environments
(definition, implementation, capabilities, bindings), user capabilities, and native worker registrations and
assignments (`formal/core/semantics.md`). Identities, hashes and capabilities are abstract (`Nat`); schemas and
compatibility are abstract predicates of the registry and are not modelled.

Every Core step is a management step (the execution state is unchanged) or projects to exactly one step of the
execution model (C9), so every Core run is a run of the verified model and keeps its validity.
-/

@[expose] public section

namespace Entelia.Core

open Entelia.Model

variable {V : Type}

/-- A registered definition: its identity hashes, its kind (agent or native: one exposure, C2), the capabilities it
    requires. -/
structure Def where
  defHash  : Nat
  implHash : Nat
  kind     : XKind
  requires : List Nat
  deriving DecidableEq, Repr

/-- An execution's environment, fixed at creation: the definition key and implementation, its capabilities, its
    bindings (import ↦ definition key). -/
structure Env where
  key      : Nat
  implHash : Nat
  caps     : List Nat
  bindings : List (Nat × Nat)
  deriving DecidableEq, Repr

structure Worker where
  offers : List Nat
  deriving DecidableEq, Repr

structure Core (V : Type) where
  exec      : Sys V
  defs      : Nat → Option Def
  /-- every key's hashes, once registered, kept for ever (a key never changes meaning, C1) -/
  hist      : Nat → Option (Nat × Nat)
  published : Nat → Bool
  env       : ExecId → Option Env
  ucaps     : Nat → List Nat
  workers   : Nat → Option Worker
  assign    : ExecId → Option (Nat × Nat)
  epoch     : Nat

def Core.init : Core V :=
  ⟨Sys.init, fun _ => none, fun _ => none, fun _ => false, fun _ => none, fun _ => [], fun _ => none, fun _ => none, 0⟩

/-- The capabilities of a principal: a user's, or an execution's frozen ones. -/
def Core.capsOf (c : Core V) : Principal → List Nat
  | .user n => c.ucaps n
  | .exec y => ((c.env y).map (·.caps)).getD []

def Sub (a b : List Nat) : Prop := ∀ z ∈ a, z ∈ b

/-- `x` lies under `b` in the identity tree. -/
def Under (b x : ExecId) : Prop := x.user = b.user ∧ b.path <+: x.path

/-- The Core's steps. Management steps change only 𝓡, 𝓒, 𝓦; `create` is `spawn` with its environment, atomically;
    `act`, `outside`, `report` and `engine` are the execution model's other steps (no `spawn` outside `create`). -/
inductive CoreStep : Core V → Core V → Prop where
  | register (c : Core V) (k : Nat) (d : Def) :
      (c.hist k = none ∨ c.hist k = some (d.defHash, d.implHash)) →
      CoreStep c { c with defs := upd c.defs k (some d), hist := upd c.hist k (some (d.defHash, d.implHash)),
                          published := upd c.published k true }
  | deprecate (c : Core V) (k : Nat) :
      CoreStep c { c with published := upd c.published k false }
  | retire (c : Core V) (k : Nat) :
      (∀ x e, c.env x = some e → e.key ≠ k ∧ ∀ b ∈ e.bindings, b.2 ≠ k) →
      CoreStep c { c with defs := upd c.defs k none, published := upd c.published k false }
  | grantUser (c : Core V) (n : Nat) (cs : List Nat) :
      CoreStep c { c with ucaps := upd c.ucaps n cs }
  | create (c : Core V) (p : Principal) (k : Nat) (d : Def) (caps : List Nat) (binds : List (Nat × Nat))
      (a : Option V) :
      c.defs k = some d → c.published k = true → c.exec.active p = true → Sub caps (c.capsOf p) →
      Sub d.requires caps → (∀ b ∈ binds, (c.defs b.2).isSome ∧ c.published b.2 = true) →
      CoreStep c { c with exec := c.exec.doSpawn p d.kind a,
                          env := upd c.env (p.child (c.exec.fresh p).n) (some ⟨k, d.implHash, caps, binds⟩) }
  | act (c : Core V) (x : ExecId) (r : Req V) (σ' : Sys V) :
      (∀ k a, r ≠ .spawn k a) → c.exec.applyReq x r = some σ' → CoreStep c { c with exec := σ' }
  | outside (c : Core V) (p : Principal) (n : Nat) (σ' : Sys V) :
      OutsideRequest c.exec p n σ' → (∀ k a, σ' ≠ c.exec.doSpawn p k a) → CoreStep c { c with exec := σ' }
  | engine (c : Core V) (σ' : Sys V) :
      ProtoStep (fun _ => True) (fun _ _ => True) c.exec σ' → CoreStep c { c with exec := σ' }
  /-- narrowing capabilities: of an execution and everything under it (never widening) -/
  | restrict (c : Core V) (b : ExecId) (cs : List Nat) [DecidablePred (Under b)] :
      CoreStep c { c with env := fun y => if Under b y then (c.env y).map (fun e => { e with caps := e.caps.filter (· ∈ cs) })
                                           else c.env y }
  | registerWorker (c : Core V) (w : Nat) (wk : Worker) :
      c.workers w = none → CoreStep c { c with workers := upd c.workers w (some wk) }
  /-- dispatchability (C7): a committed, live native execution, to a worker offering its exact implementation -/
  | assign (c : Core V) (x : ExecId) (w : Nat) (e : Env) (wk : Worker) (i : XInfo) :
      c.env x = some e → c.workers w = some wk → e.implHash ∈ wk.offers →
      c.exec.xi x = some i → i.kind = .native → i.life.isEnded = false →
      CoreStep c { c with assign := upd c.assign x (some (w, c.epoch + 1)), epoch := c.epoch + 1 }
  /-- a native worker's report, fenced by its assignment and epoch (M2) -/
  | report (c : Core V) (w ep : Nat) (x : ExecId) (r : Req V) (σ' : Sys V) :
      c.assign x = some (w, ep) → (∀ k a, r ≠ .spawn k a) → c.exec.applyReq x r = some σ' →
      CoreStep c { c with exec := σ' }
  | recover (c : Core V) (x : ExecId) :
      CoreStep c { c with assign := upd c.assign x none }

inductive CoreReach : Core V → Core V → Prop where
  | refl (c : Core V) : CoreReach c c
  | tail {c1 c2 c3 : Core V} : CoreReach c1 c2 → CoreStep c2 c3 → CoreReach c1 c3

/-! ## C9 — Core refinement -/

/-- **C9.** Every Core step leaves the execution state unchanged or is one step of the execution model. -/
theorem core_step_refines {c c' : Core V} (hs : CoreStep c c') : c'.exec = c.exec ∨ Step c.exec c'.exec := by
  cases hs with
  | create p k d caps binds a _ _ hp => exact Or.inr (Step.spawn _ p d.kind a hp)
  | act x r σ' _ h =>
    rcases applyReq_actor h with hs | e
    · exact Or.inr hs.step
    · exact Or.inl e
  | outside p n σ' h _ => exact Or.inr h.2.2.step
  | engine σ' h => exact Or.inr h.step
  | report w ep x r σ' _ _ h =>
    rcases applyReq_actor h with hs | e
    · exact Or.inr hs.step
    · exact Or.inl e
  | _ => exact Or.inl rfl

/-- **C9, runs.** Every Core run projects to a run of the execution model. -/
theorem core_reach_projects {c c' : Core V} (hr : CoreReach c c') : Reach c.exec c'.exec := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih =>
    rcases core_step_refines hs with e | h
    · rw [e]; exact ih
    · exact Reach.tail ih h

/-- **Core validity contains execution validity**: every reachable Core state's execution state is globally valid
    (T1 carries over). -/
theorem core_global_validity {c : Core V} (hr : CoreReach Core.init c) : GlobalInv c.exec :=
  global_validity_full (core_reach_projects hr)

/-! ## C8 — registry independence; C6 — creation atomicity; C4 — capabilities never widen -/

/-- **C8.** Registry, capability and worker management never change the execution state or any environment. -/
theorem management_keeps_execution (c : Core V) (k : Nat) (d : Def) (n : Nat) (cs : List Nat) (w : Nat)
    (wk : Worker) :
    ({ c with defs := upd c.defs k (some d), hist := upd c.hist k (some (d.defHash, d.implHash)),
              published := upd c.published k true } : Core V).exec = c.exec ∧
    ({ c with defs := upd c.defs k none, published := upd c.published k false } : Core V).env = c.env ∧
    ({ c with ucaps := upd c.ucaps n cs } : Core V).env = c.env ∧
    ({ c with workers := upd c.workers w (some wk) } : Core V).exec = c.exec :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **C6.** A creation makes the execution, its refs and its environment in one step: afterwards the child exists and
    has exactly the environment linked for it. -/
theorem create_atomic (c : Core V) (p : Principal) (k : Nat) (d : Def) (caps : List Nat) (binds : List (Nat × Nat))
    (a : Option V) :
    let x := p.child (c.exec.fresh p).n
    (c.exec.doSpawn p d.kind a).xi x = some ⟨d.kind, .active, true⟩ ∧
    (upd c.env x (some ⟨k, d.implHash, caps, binds⟩)) x = some ⟨k, d.implHash, caps, binds⟩ := by
  refine ⟨?_, by simp⟩
  rw [spawn_xi]; simp

/-- **C4, creation.** A created execution's capabilities are within its creator's. -/
theorem create_caps_sub {c c' : Core V} (hs : CoreStep c c') {x : ExecId} {e : Env}
    (hnew : c.env x = none) (he : c'.env x = some e) :
    ∃ p, x = p.child (c.exec.fresh p).n ∧ Sub e.caps (c.capsOf p) := by
  cases hs with
  | create p k d caps binds a _ _ hp hsub _ _ =>
    simp only [upd] at he
    split at he
    · next hx => cases he; exact ⟨p, hx, hsub⟩
    · rw [hnew] at he; cases he
  | restrict b cs =>
    simp only at he; split at he <;> simp [hnew] at he
  | _ => simp_all

/-- **C4, narrowing.** Restriction never widens anyone's capabilities. -/
theorem restrict_narrows (c : Core V) (b : ExecId) (cs : List Nat) [DecidablePred (Under b)] (y : ExecId) :
    let c' : Core V := { c with env := fun y => if Under b y then (c.env y).map (fun e => { e with caps := e.caps.filter (· ∈ cs) })
                                                else c.env y }
    Sub (c'.capsOf (.exec y)) (c.capsOf (.exec y)) := by
  intro c' z hz
  simp only [c', Core.capsOf] at hz ⊢
  split at hz
  · cases h : c.env y with
    | none => simp [h] at hz
    | some e => simp [h] at hz ⊢; exact hz.1
  · exact hz

/-! ## C7 — dispatch integrity; M2 — fenced reports -/

/-- **C7.** An assignment goes only to a registered worker that offers the execution's exact implementation. -/
theorem assign_exact {c c' : Core V} (hs : CoreStep c c') {x : ExecId} {w ep : Nat}
    (hnew : c.assign x ≠ some (w, ep)) (ha : c'.assign x = some (w, ep)) :
    ∃ e wk, c.env x = some e ∧ c.workers w = some wk ∧ e.implHash ∈ wk.offers := by
  cases hs with
  | assign y w' e wk i he hw ho _ _ _ =>
    simp only [upd] at ha
    split at ha
    · next hy => subst hy; cases ha; exact ⟨e, wk, he, hw, ho⟩
    · exact absurd ha hnew
  | recover y =>
    simp only [upd] at ha; split at ha
    · cases ha
    · exact absurd ha hnew
  | _ => exact absurd ha hnew

/-- **M2.** A report from a worker applies only under that worker's current assignment and epoch. -/
theorem report_fenced {c c' : Core V} {w ep : Nat} {x : ExecId} {r : Req V} {σ' : Sys V}
    (h : c.assign x ≠ some (w, ep)) : ¬ (c.assign x = some (w, ep) ∧ c.exec.applyReq x r = some σ') :=
  fun ⟨h1, _⟩ => h h1

/-! ## C1, C3 — definition integrity and linking soundness, as invariants -/

/-- The registry and environment invariants. -/
structure Valid (c : Core V) : Prop where
  /-- C1: a registered definition has the hashes recorded for its key -/
  hist : ∀ k d, c.defs k = some d → c.hist k = some (d.defHash, d.implHash)
  /-- C1/C3: every environment names a registered definition with its implementation -/
  envKey : ∀ x e, c.env x = some e → ∃ d, c.defs e.key = some d ∧ d.implHash = e.implHash
  /-- C3: every binding names a registered definition -/
  envBind : ∀ x e, c.env x = some e → ∀ b ∈ e.bindings, (c.defs b.2).isSome

theorem valid_init : Valid (Core.init : Core V) :=
  ⟨fun _ _ h => by simp [Core.init] at h, fun _ _ h => by simp [Core.init] at h, fun _ _ h => by simp [Core.init] at h⟩

/-- **C1, C3.** Every Core step keeps the registry and environment invariants. -/
theorem valid_step {c c' : Core V} (h : Valid c) (hs : CoreStep c c') : Valid c' := by
  cases hs with
  | register k d hh =>
    refine ⟨fun k' d' hk => ?_, fun x e he => ?_, fun x e he b hb => ?_⟩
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
  | deprecate k => exact ⟨h.hist, h.envKey, h.envBind⟩
  | retire k hk =>
    refine ⟨fun k' d' hd => ?_, fun x e he => ?_, fun x e he b hb => ?_⟩
    · simp only [upd] at hd; split at hd
      · cases hd
      · exact h.hist k' d' hd
    · obtain ⟨d0, hd0, hi⟩ := h.envKey x e he
      have := (hk x e he).1
      exact ⟨d0, by simp only [upd]; rw [if_neg this]; exact hd0, hi⟩
    · have hne := (hk x e he).2 b hb
      have := h.envBind x e he b hb
      simp only [upd]; rw [if_neg hne]; exact this
  | grantUser n cs => exact ⟨h.hist, h.envKey, h.envBind⟩
  | create p k d caps binds a hd _ _ _ _ hb =>
    refine ⟨h.hist, fun x e he => ?_, fun x e he b hbm => ?_⟩
    · simp only [upd] at he; split at he
      · cases he; exact ⟨d, hd, rfl⟩
      · exact h.envKey x e he
    · simp only [upd] at he; split at he
      · cases he; exact (hb b hbm).1
      · exact h.envBind x e he b hbm
  | restrict b cs =>
    refine ⟨h.hist, fun x e he => ?_, fun x e he bb hbm => ?_⟩
    · simp only at he; split at he
      · obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.mp he; exact h.envKey x e0 he0
      · exact h.envKey x e he
    · simp only at he; split at he
      · obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.mp he; exact h.envBind x e0 he0 bb hbm
      · exact h.envBind x e he bb hbm
  | _ => exact ⟨h.hist, h.envKey, h.envBind⟩

theorem valid_reach {c c' : Core V} (h : Valid c) (hr : CoreReach c c') : Valid c' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact valid_step ih hs

/-! ## C5 — binding stability -/

/-- Every environment belongs to an existing execution (on reachable states). -/
theorem env_exists {c : Core V} (hr : CoreReach Core.init c) : ∀ x e, c.env x = some e → (c.exec.xi x).isSome := by
  induction hr with
  | refl => intro x e h; simp [Core.init] at h
  | @tail c1 c2 hr1 hs ih =>
    have hinv : Inv c1.exec := (core_global_validity hr1).1
    have keep : ∀ σ', Step c1.exec σ' → ∀ x, (c1.exec.xi x).isSome → (σ'.xi x).isSome :=
      fun σ' st x hx => xi_isSome_step hinv st hx
    intro x e he
    cases hs with
    | create p k d caps binds a _ _ hp _ _ _ =>
      simp only [upd] at he; split at he
      · next hx => subst hx; rw [spawn_xi]; simp
      · exact keep _ (Step.spawn _ p d.kind a hp) x (ih x e he)
    | act y r σ' _ h =>
      rcases applyReq_actor h with st | eq
      · exact keep _ st.step x (ih x e he)
      · simp only; rw [eq]; exact ih x e he
    | outside p n σ' h _ => exact keep _ h.2.2.step x (ih x e he)
    | engine σ' h => exact keep _ h.step x (ih x e he)
    | report w ep y r σ' _ _ h =>
      rcases applyReq_actor h with st | eq
      · exact keep _ st.step x (ih x e he)
      · simp only; rw [eq]; exact ih x e he
    | restrict b cs =>
      simp only at he; split at he
      · obtain ⟨e0, he0, -⟩ := Option.map_eq_some_iff.mp he; exact ih x e0 he0
      · exact ih x e he
    | _ => exact ih x e he

/-- **C5.** On a reachable state, no step changes an existing environment's definition, implementation or bindings
    (capabilities may only narrow, C4). -/
theorem binding_stable {c c' : Core V} (hr : CoreReach Core.init c) (hs : CoreStep c c') {x : ExecId} {e : Env}
    (he : c.env x = some e) :
    ∃ e', c'.env x = some e' ∧ e'.key = e.key ∧ e'.implHash = e.implHash ∧ e'.bindings = e.bindings := by
  cases hs with
  | create p k d caps binds a _ _ hp _ _ _ =>
    have hinv : Inv c.exec := (core_global_validity hr).1
    have hcn := spawn_child_none hinv hp
    have hne : x ≠ p.child (c.exec.fresh p).n := by
      intro hx; subst hx
      have := env_exists hr _ e he
      simp [Sys.xi, hcn] at this
    exact ⟨e, by simp [upd, hne, he], rfl, rfl, rfl⟩
  | restrict b cs =>
    simp only; split
    · exact ⟨{ e with caps := e.caps.filter (· ∈ cs) }, by rw [he]; rfl, rfl, rfl, rfl⟩
    · exact ⟨e, he, rfl, rfl, rfl⟩
  | _ => exact ⟨e, he, rfl, rfl, rfl⟩

end Entelia.Core
