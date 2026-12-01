module

/-
  The system of formal/core.md §1–§3, §7–§10: many agents, native executions and users, with the
  engine's effect execution, delivery, callbacks, the hierarchy, lifecycle reports and KILL.

  Each agent is an agent of the agent model (Entelia.Core); the system only adds the engine's rules around them. The first theorem
  (`local_reach`) is the link between the layers: every agent's own history in any system run is a agent run, so all
  agent theorems hold for every agent of the system.
-/
public import Entelia.Core
public import Entelia.Properties

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia

/-! ## Identities and principals (§1, §8) -/

/-- An execution's identity: the user at the root of its chain and the path of invocation identities from that
    root. The execution requested by `a` as its invocation `u` is `a.child u` — so creation fixes parenthood, and
    identities are determined by the requester (§2). -/
structure ExecId where
  user : Nat
  path : List UUID
  deriving DecidableEq, Repr

def ExecId.child (a : ExecId) (u : UUID) : ExecId := ⟨a.user, a.path ++ [u]⟩

/-- `Principal = User + ExecutionId` (§1). -/
inductive Principal where
  | user (n : Nat)
  | exec (a : ExecId)
  deriving DecidableEq, Repr

/-- The parent of an execution (§8): the requester, or the user for a root. -/
def ExecId.parent (b : ExecId) : Principal :=
  if b.path.length ≤ 1 then .user b.user else .exec ⟨b.user, b.path.dropLast⟩

/-- `p` is a strict ancestor of `b` (or its user). -/
def Ancestor (p : Principal) (b : ExecId) : Prop :=
  match p with
  | .user n => n = b.user
  | .exec a => a.user = b.user ∧ a.path <+: b.path ∧ a.path.length < b.path.length

theorem child_injective {a a' : ExecId} {u u' : UUID} (h : a.child u = a'.child u') : a = a' ∧ u = u' := by
  unfold ExecId.child at h
  simp only [ExecId.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have := List.append_inj' h2 rfl
  simp at this
  obtain ⟨hp, hu⟩ := this
  cases a; cases a'; simp_all

theorem parent_child (a : ExecId) (u : UUID) (ha : a.path ≠ []) : (a.child u).parent = .exec a := by
  have hl : ¬ (a.path ++ [u]).length ≤ 1 := by
    cases h : a.path with
    | nil => exact absurd h ha
    | cons x xs => simp
  unfold ExecId.parent ExecId.child
  simp only [hl, ite_false, List.dropLast_concat]

/-- Every chain of parents reaches a user in finitely many steps (§8): the path shortens at each step. -/
theorem parent_shorter (b p : ExecId) (h : b.parent = .exec p) : p.path.length < b.path.length := by
  unfold ExecId.parent at h
  split at h
  · cases h
  · cases h; simp; omega

instance (p : Principal) (b : ExecId) : Decidable (Ancestor p b) := by
  cases p with
  | user n => unfold Ancestor; infer_instance
  | exec a =>
    unfold Ancestor
    exact decidable_of_iff (a.user = b.user ∧ a.path.isPrefixOf b.path ∧ a.path.length < b.path.length)
      (by simp [List.isPrefixOf_iff_prefix])

/-- `a` is a strict ancestor of its children. -/
theorem ancestor_child (a : ExecId) (u : UUID) : Ancestor (.exec a) (a.child u) := by
  unfold Ancestor ExecId.child; exact ⟨rfl, List.prefix_append _ _, by simp⟩

/-! ## Payloads and effects -/

/-- The system envelope of an event (§3): the source, and an outcome for completions. -/
structure Msg (V : Type) where
  src  : Principal
  out  : Option Outcome
  body : Option V
  deriving DecidableEq, Repr

/-- Effects (§2): creating an agent is an ordinary effect; others are native operations, sending an event (asking
    for an answer or not), answering a callback, handing a callback on to the parent (§7), and control. -/
inductive Eff (P V : Type) where
  | create (p : P)
  | native (op : Nat)
  | send (tgt : ExecId) (v : V) (ask : Bool)
  | answer (cb : CbId) (v : V)
  | forward (cb : CbId) (v : V)
  | control (tgt : ExecId) (c : Control)
  deriving DecidableEq, Repr

instance {P V : Type} : Discharge (Eff P V) where
  discharges
    | .answer cb _ => some cb
    | .forward cb _ => some cb
    | _ => none

/-! ## The system state `Σ = 𝒜 × K` (§10) -/

/-- An agent of the system: its program, its agent state, and the engine's records of it — which of its requests
    were executed, and whether its end was reported to its parent. -/
structure ARec (P St Dat Fr V : Type) where
  prog     : P
  q        : Queue (Msg V)
  x        : Ctx St Dat (Eff P V) Outcome Fr
  started  : List UUID
  reported : Bool

/-- The system: agents, native executions (running or settled), open callbacks with where their answer goes, the
    callback and per-user root counters, and duties handed on to users. -/
structure Sys (P St Dat Fr V : Type) where
  ag       : ExecId → Option (ARec P St Dat Fr V)
  nat      : ExecId → Option (Option Outcome)
  cbs      : CbId → Option Principal
  cbNext   : CbId
  uc       : Nat → Nat
  userHeld : Nat → List CbId

variable {P St Dat Fr V : Type}

/-- Function update. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) (h : x ≠ a) :
    upd f a b x = f x := by simp [upd, h]

namespace Sys

def setAg (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) : Sys P St Dat Fr V :=
  { s with ag := upd s.ag a (some r) }

/-- Delivery (§3): enqueue at an existing agent; an arrival changes only the queue. -/
def enq (s : Sys P St Dat Fr V) (b : ExecId) (e : Event (Msg V)) : Sys P St Dat Fr V :=
  match s.ag b with
  | some r => s.setAg b { r with q := r.q ++ [e] }
  | none => s

/-- Delivery to a principal: users are outside the system and receive outside of it. -/
def deliver (s : Sys P St Dat Fr V) (d : Principal) (e : Event (Msg V)) : Sys P St Dat Fr V :=
  match d with
  | .exec b => s.enq b e
  | .user _ => s

end Sys

/-- A message event. -/
def msgEv (src : Principal) (cb : Option CbId) (v : Option V) (o : Option Outcome := none) : Event (Msg V) :=
  { id := 0, kind := .message, cb := cb, payload := { src := src, out := o, body := v } }

/-- The completion of invocation `u`, from execution `src` (`id(Completion_u) = u`, §3). -/
def compEv (u : UUID) (src : ExecId) (o : Outcome) : Event (Msg V) :=
  { id := u, kind := .completion, cb := none, payload := { src := .exec src, out := some o, body := none } }

/-- A control event. -/
def ctlEv (src : Principal) (c : Control) : Event (Msg V) :=
  { id := 0, kind := .control c, cb := none, payload := { src := src, out := none, body := none } }

section Rules
variable (progs : P → Agent St Dat (Eff P V) Outcome Fr (Msg V)) (init : P → St × Dat)

/-- A new agent's context. -/
def newCtx (p : P) : Ctx St Dat (Eff P V) Outcome Fr :=
  { ident := 0, counter := 0, life := .active, state := (init p).1, data := (init p).2,
    live := fun _ => none, pdata := fun _ => none, frames := fun _ => none, held := [] }

def newRec (p : P) : ARec P St Dat Fr V :=
  { prog := p, q := [], x := newCtx init p, started := [], reported := false }

/-- What executing request `u` (handle `v`) of agent `a` does (§2: `Commit(x', O_t) ≺ Execute(O_t)`). The request is
    recorded as started; then:
    * `create p` — a new agent `a.child u` with parent `a`; its completion comes when it ends (`report`);
    * `native op` — a running native execution `a.child u`; its completion comes when it settles;
    * `send tgt v ask` — the event is delivered to `tgt` (with a fresh callback whose answer goes to `a`, if `ask`);
      the send's own promise tracks only delivery (§7);
    * `answer cb v` — closes the callback and delivers the answer, if it is open; refused otherwise;
    * `forward cb v` — the duty is handed on to the parent, with the same callback (§7 propagation);
    * `control tgt c` — delivered only to a descendant of `a` (authority, §8); refused otherwise. -/
def execEff (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (u : UUID) (v : Eff P V) :
    Sys P St Dat Fr V :=
  let s1 := s.setAg a { r with started := u :: r.started }
  let b := a.child u
  match v with
  | .create p => { s1 with ag := upd s1.ag b (some (newRec init p)) }
  | .native _ => { s1 with nat := upd s1.nat b (some none) }
  | .send tgt w ask =>
    if (s.ag tgt).isSome then
      if ask then
        let cb := s.cbNext
        let s2 := { s1 with cbs := upd s1.cbs cb (some (.exec a)), cbNext := cb + 1 }
        (s2.enq tgt (msgEv (.exec a) (some cb) (some w))).enq a (compEv u b .ok)
      else (s1.enq tgt (msgEv (.exec a) none (some w))).enq a (compEv u b .ok)
    else s1.enq a (compEv u b .failed)
  | .answer cb w =>
    match s.cbs cb with
    | some d => (({ s1 with cbs := upd s1.cbs cb none } : Sys P St Dat Fr V).deliver d
                   (msgEv (.exec a) none (some w))).enq a (compEv u b .ok)
    | none => s1.enq a (compEv u b .failed)
  | .forward cb w =>
    match a.parent with
    | .exec p => (s1.enq p (msgEv (.exec a) (some cb) (some w))).enq a (compEv u b .ok)
    | .user n => ({ s1 with userHeld := upd s1.userHeld n (cb :: s1.userHeld n) } : Sys P St Dat Fr V).enq a
                   (compEv u b .ok)
  | .control tgt c =>
    if (s.ag tgt).isSome ∧ Ancestor (.exec a) tgt then
      (s1.enq tgt (ctlEv (.exec a) c)).enq a (compEv u b .ok)
    else s1.enq a (compEv u b .failed)

/-- KILL of `b` (§9): the engine's privileged operation, applied atomically to `b` and every descendant not ended. -/
def killS (s : Sys P St Dat Fr V) (b : ExecId) : Sys P St Dat Fr V :=
  { s with ag := fun c =>
      match s.ag c with
      | some r =>
        if b.user = c.user ∧ b.path <+: c.path ∧ ¬ r.x.life.IsEnded then
          some { r with x := { r.x with life := .ended .cancelled } }
        else some r
      | none => none }

/-- The callbacks an agent is responsible for: held, queued, or being answered or handed on by a request not yet
    executed. -/
def Resp (r : ARec P St Dat Fr V) (cb : CbId) : Prop :=
  cb ∈ Duties (r.q, r.x) ∨ ∃ u v, r.x.live u = some v ∧ Discharge.discharges v = some cb ∧ u ∉ r.started

/-- The system's steps. Agents step only through their own transition and handler (validity-checked); everything
    else is the engine (effect execution, settlement, reports, KILL, refusals) or the environment (users,
    native outcomes). -/
inductive SStep : Sys P St Dat Fr V → Sys P St Dat Fr V → Prop where
  /-- an agent's transition, committed only if valid -/
  | trans (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) :
      s.ag a = some r → r.x.life.Computes → ValidT r.x ((progs r.prog).t r.x) →
      SStep s (s.setAg a { r with x := (progs r.prog).t r.x })
  /-- an agent's handler on a snapshot of its queue, committed only if valid -/
  | handle (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (qs rest : Queue (Msg V)) :
      s.ag a = some r → r.q = qs ++ rest →
      ValidH qs r.x ((progs r.prog).h qs r.x).1 ((progs r.prog).h qs r.x).2 →
      SStep s (s.setAg a { r with q := ((progs r.prog).h qs r.x).1 ++ rest, x := ((progs r.prog).h qs r.x).2 })
  /-- the ordinary end of an ending agent whose obligations are resolved -/
  | finish (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (o : Outcome) :
      s.ag a = some r → r.x.life = .ending o → NoLive r.x → r.x.held = [] →
      SStep s (s.setAg a { r with x := { r.x with life := .ended o } })
  /-- the engine executes a committed request -/
  | exec (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (u : UUID) (v : Eff P V) :
      s.ag a = some r → r.x.live u = some v → u ∉ r.started → ¬ r.x.life.IsEnded →
      (s.ag (a.child u)).isNone → (s.nat (a.child u)).isNone →
      SStep s (execEff init s a r u v)
  /-- a native execution settles, once, and its completion is delivered to its requester -/
  | settle (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (o : Outcome) :
      s.nat (a.child u) = some none →
      SStep s ({ s with nat := upd s.nat (a.child u) (some (some o)) }.enq a (compEv u (a.child u) o))
  /-- an ended agent's end completes the effect that created it (`Ended(b, o) ⇒ Completion(u_b, o)`, §9) -/
  | report (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (r : ARec P St Dat Fr V) (o : Outcome) :
      s.ag (a.child u) = some r → r.x.life = .ended o → r.reported = false →
      SStep s ((s.setAg (a.child u) { r with reported := true }).enq a (compEv u (a.child u) o))
  /-- the end of a root is reported to its user, outside the system -/
  | reportRoot (s : Sys P St Dat Fr V) (b : ExecId) (r : ARec P St Dat Fr V) (o : Outcome) :
      s.ag b = some r → b.path.length = 1 → r.x.life = .ended o → r.reported = false →
      SStep s (s.setAg b { r with reported := true })
  /-- KILL, by the owning user -/
  | kill (s : Sys P St Dat Fr V) (b : ExecId) :
      (s.ag b).isSome → SStep s (killS s b)
  /-- the engine refuses a duty an ended agent is responsible for: the callback is closed and answered -/
  | refuse (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (cb : CbId) (d : Principal) :
      s.ag a = some r → r.x.life.IsEnded → Resp r cb → s.cbs cb = some d →
      SStep s ({ s with cbs := upd s.cbs cb none }.deliver d (msgEv (.exec a) none none (some .cancelled)))
  /-- a user creates a root agent -/
  | rootCreate (s : Sys P St Dat Fr V) (n : Nat) (p : P) :
      s.ag ⟨n, [s.uc n]⟩ = none →
      SStep s { s with ag := upd s.ag ⟨n, [s.uc n]⟩ (some (newRec init p)), uc := upd s.uc n (s.uc n + 1) }
  /-- a user sends an event, asking for an answer or not -/
  | userSend (s : Sys P St Dat Fr V) (n : Nat) (tgt : ExecId) (w : V) (ask : Bool) :
      (s.ag tgt).isSome →
      SStep s (if ask then
                 ({ s with cbs := upd s.cbs s.cbNext (some (.user n)), cbNext := s.cbNext + 1 } : Sys P St Dat Fr V).enq
                   tgt (msgEv (.user n) (some s.cbNext) (some w))
               else s.enq tgt (msgEv (.user n) none (some w)))
  /-- a user controls an agent of its own tree -/
  | userControl (s : Sys P St Dat Fr V) (n : Nat) (tgt : ExecId) (c : Control) :
      tgt.user = n → SStep s (s.enq tgt (ctlEv (.user n) c))
  /-- a user answers a duty handed on to it -/
  | userAnswer (s : Sys P St Dat Fr V) (n : Nat) (cb : CbId) (d : Principal) (w : V) :
      cb ∈ s.userHeld n → s.cbs cb = some d →
      SStep s ({ s with cbs := upd s.cbs cb none }.deliver d (msgEv (.user n) none (some w)))
  /-- native outcomes and users are the environment; a native execution may also never settle -/

inductive SReach : Sys P St Dat Fr V → Sys P St Dat Fr V → Prop where
  | refl (s) : SReach s s
  | tail {s₁ s₂ s₃} : SReach s₁ s₂ → SStep progs init s₂ s₃ → SReach s₁ s₃

/-- The initial system: nothing exists. -/
def Sys.empty : Sys P St Dat Fr V :=
  { ag := fun _ => none, nat := fun _ => none, cbs := fun _ => none, cbNext := 0, uc := fun _ => 0,
    userHeld := fun _ => [] }

end Rules

end Entelia
