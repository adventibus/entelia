module

/-
  The system of formal/core.md v2.2 (§1–§3, §7–§10): agents, native executions and users, with the engine's effect
  execution, delivery, reply references, the hierarchy, end reports, refusals and KILL.

  Each agent is an agent of the model (Entelia.Core); the system adds only the engine's rules around agents and the
  observable behaviour of native executions. `local_reach` (SystemLocal.lean) links the layers: every agent's own
  history in any system run is a run of the agent model.
-/
public import Entelia.Core
public import Entelia.Properties

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia

/-! ## Identities and principals (§1, §8) -/

/-- An execution's identity: the user at the root of its chain and the path of invocation identities from that
    root. The execution requested by `a` as its invocation `u` is `a.child u`. -/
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

instance (p : Principal) (b : ExecId) : Decidable (Ancestor p b) := by
  cases p with
  | user n => unfold Ancestor; infer_instance
  | exec a =>
    unfold Ancestor
    exact decidable_of_iff (a.user = b.user ∧ a.path.isPrefixOf b.path ∧ a.path.length < b.path.length)
      (by simp [List.isPrefixOf_iff_prefix])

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

theorem ancestor_child (a : ExecId) (u : UUID) : Ancestor (.exec a) (a.child u) := by
  unfold Ancestor ExecId.child; exact ⟨rfl, List.prefix_append _ _, by simp⟩

/-! ## Payloads, observations and effects -/

/-- The system's envelope of an event (§3): the origin and the sender, kept apart, an outcome for completions and
    answers, and a body. -/
structure Msg (V : Type) where
  origin : Principal
  sender : Principal
  out    : Option Outcome
  body   : Option V
  deriving DecidableEq, Repr

/-- The engine records a promise's data as the event's envelope; success is an `ok` outcome. -/
instance {V : Type} : Observe (Msg V) (Msg V) where
  obs m := m
  ok m := m.out == some .ok

/-- Effects (§2, §7). Creating an agent, a native execution, or a reply execution (one that completes with the first
    answer it receives) are executions whose result is kept. The others are sends, which complete when their event is
    enqueued and keep no successful result: a plain send, an ask (a send carrying a reference to the requester's own
    reply execution `r`), an answer (a send to a reference, `Callback(r, v) = Send(r, v)`), a forward (a send to the
    parent carrying a reference), and a control. -/
inductive Eff (P V : Type) where
  | create (p : P)
  | native (op : Nat)
  | reply
  | send (tgt : ExecId) (v : V)
  | ask (tgt : ExecId) (v : V) (r : UUID)
  | answer (r : ExecId) (v : V)
  | forward (r : ExecId) (v : V)
  | control (tgt : ExecId) (c : Control)
  deriving DecidableEq, Repr

instance {P V : Type} : Discharge (Eff P V) ExecId where
  discharges
    | .answer r _ => some r
    | .forward r _ => some r
    | _ => none
  keepsOk
    | .create _ => true
    | .native _ => true
    | .reply => true
    | _ => false

/-! ## The system state `Σ = 𝒜 × K` (§10) -/

/-- An agent of the system: its program, its state, and the engine's records of it — the requests it executed,
    whether its end was reported, and the duties of its end it has already cancelled. -/
structure ARec (P St Dat Fr V : Type) where
  prog     : P
  q        : Queue ExecId (Msg V)
  x        : Ctx ExecId St Dat (Eff P V) (Msg V) Fr
  started  : List UUID
  reported : Bool
  refused  : List ExecId

/-- The contract of a native execution: general work, or a reply execution. -/
inductive NKind where
  | general
  | reply
  deriving DecidableEq, Repr

/-- A native execution, as far as it is observable (§2): its contract, its status (running, or settled with an
    outcome), its input — events delivered and not yet taken — the reply duties it accepted, whether a question about it
    is open (`awaiting`), and the duties of its settlement already cancelled. -/
structure NRec (V : Type) where
  kind     : NKind
  origin   : Principal
  status   : Option Outcome
  inbox    : Queue ExecId (Msg V)
  held     : List ExecId
  awaiting : Bool
  refused  : List ExecId

/-- The system: agents, native executions, each user's root counter, the event-identity counter, and duties handed on
    to users. -/
structure Sys (P St Dat Fr V : Type) where
  ag       : ExecId → Option (ARec P St Dat Fr V)
  nat      : ExecId → Option (NRec V)
  uc       : Nat → Nat
  evNext   : Nat
  userHeld : Nat → List ExecId

variable {P St Dat Fr V : Type}

/-- Function update. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) (h : x ≠ a) :
    upd f a b x = f x := by simp [upd, h]

/-- A running native execution. -/
def NRec.Running {V : Type} (n : NRec V) : Prop := n.status = none

instance {V : Type} (n : NRec V) : Decidable n.Running := by unfold NRec.Running; infer_instance

namespace Sys

def setAg (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) : Sys P St Dat Fr V :=
  { s with ag := upd s.ag a (some r) }

def setNat (s : Sys P St Dat Fr V) (b : ExecId) (n : NRec V) : Sys P St Dat Fr V :=
  { s with nat := upd s.nat b (some n) }

/-- A fresh event identity (§3). -/
def tick (s : Sys P St Dat Fr V) : Sys P St Dat Fr V := { s with evNext := s.evNext + 1 }

/-- Enqueue at an existing agent; an arrival changes only the queue. -/
def enq (s : Sys P St Dat Fr V) (b : ExecId) (e : Event ExecId (Msg V)) : Sys P St Dat Fr V :=
  match s.ag b with
  | some r => s.setAg b { r with q := r.q ++ [e] }
  | none => s

/-- Can `b` receive an event: an agent not ended, or a running native execution. -/
def receives (s : Sys P St Dat Fr V) (b : ExecId) : Bool :=
  match s.ag b with
  | some r => !decide r.x.life.IsEnded
  | none =>
    match s.nat b with
    | some n => decide n.Running
    | none => false

/-- Is `b` authorised to receive this event: an agent not ended, a running general native execution, or a running
    reply execution — which completes with the first event it receives — only for an answer (`ans`) carrying no duty.
    A plain send can therefore never complete someone else's reply execution: only the holder of its duty answers it. -/
def accepts (s : Sys P St Dat Fr V) (b : ExecId) (rt : Option ExecId) (ans : Bool) : Bool :=
  match s.ag b with
  | some r => !decide r.x.life.IsEnded
  | none =>
    match s.nat b with
    | some n => decide n.Running && (n.kind == .general || (ans && rt.isNone))
    | none => false

end Sys

/-- An event with identity `i`. -/
def mkEv (i : Nat) (k : Kind) (about : Option UUID) (rt : Option ExecId) (m : Msg V) : Event ExecId (Msg V) :=
  { id := i, kind := k, about := about, replyTo := rt, payload := m }

/-- A completion of invocation `u`, from execution `src` (§3: it concerns `u`). -/
def compMsg (src : ExecId) (o : Outcome) (v : Option V) : Msg V :=
  { origin := .exec src, sender := .exec src, out := some o, body := v }

section Rules
variable (progs : P → Agent ExecId St Dat (Eff P V) (Msg V) Fr (Msg V)) (init : P → St × Dat)

/-- A new agent's context. -/
def newCtx (p : P) : Ctx ExecId St Dat (Eff P V) (Msg V) Fr :=
  { ident := 0, counter := 0, life := .active, state := (init p).1, data := (init p).2,
    live := fun _ => none, pdata := fun _ => none, frames := fun _ => none, held := [] }

def newRec (p : P) : ARec P St Dat Fr V :=
  { prog := p, q := [], x := newCtx init p, started := [], reported := false, refused := [] }

def newNat (k : NKind) (origin : Principal) : NRec V :=
  { kind := k, origin := origin, status := none, inbox := [], held := [], awaiting := false, refused := [] }

/-- Deliver event `e` (with a fresh identity) to execution `b` (§2, §3). An agent not ended enqueues it; a running
    general native execution receives it in its inbox; a running reply execution completes with it, which completes its
    requester's invocation with the answer. Anything else does not receive it. -/
def deliver (s : Sys P St Dat Fr V) (b : ExecId) (e : Event ExecId (Msg V)) : Sys P St Dat Fr V :=
  match s.ag b with
  | some r => if r.x.life.IsEnded then s else s.setAg b { r with q := r.q ++ [e] }
  | none =>
    match s.nat b with
    | some n =>
      if n.Running then
        match n.kind with
        | .general => s.setNat b { n with inbox := n.inbox ++ [e] }
        | .reply =>
          -- the reply execution completes with the answer; its requester `a` gets the completion of `u`
          match b.path.getLast? with
          | some u =>
            (s.setNat b { n with status := some (e.payload.out.getD .ok), awaiting := false }).tick.enq
              ⟨b.user, b.path.dropLast⟩
              (mkEv s.evNext .completion (some u) none (compMsg b (e.payload.out.getD .ok) e.payload.body))
          | none => s
      else s
    | none => s

/-- Send a fresh event with the given kind, concern, reply reference and envelope to `b` (§3: every event gets a fresh
    identity). -/
def send1 (s : Sys P St Dat Fr V) (b : ExecId) (k : Kind) (about : Option UUID) (rt : Option ExecId) (m : Msg V) :
    Sys P St Dat Fr V :=
  deliver s.tick b (mkEv s.evNext k about rt m)

/-- Mark a native execution as awaiting an answer, or not. -/
def setAwaiting (s : Sys P St Dat Fr V) (b : ExecId) (w : Bool) : Sys P St Dat Fr V :=
  match s.nat b with
  | some n => s.setNat b { n with awaiting := w }
  | none => s

/-- Cancel the duty to answer `r`: send it a cancellation, which answers its question (§7, §9). -/
def cancel (s : Sys P St Dat Fr V) (src : ExecId) (r : ExecId) : Sys P St Dat Fr V :=
  setAwaiting (send1 s r .message none none { origin := .exec src, sender := .exec src, out := some .cancelled, body := none })
    r false

/-- Complete invocation `u` of agent `a` with outcome `o` (a fresh completion event, enqueued at `a`). -/
def complete (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (o : Outcome) : Sys P St Dat Fr V :=
  s.tick.enq a (mkEv s.evNext .completion (some u) none (compMsg (a.child u) o none))

/-- The parent agent of an execution, if any. -/
def parentAg (b : ExecId) : Option ExecId :=
  match b.parent with
  | .exec p => some p
  | .user _ => none

/-- Send from `a` (its invocation `u`) a message to `b`, then complete `u`: `ok` if `b` received it, `failed`
    otherwise (§7: a send completes when its event is enqueued). A failed send carrying a reply reference cancels that
    duty. -/
def sendAndComplete (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (b : ExecId) (k : Kind) (rt : Option ExecId)
    (ans : Bool) (m : Msg V) : Sys P St Dat Fr V :=
  if s.accepts b rt ans then complete (send1 s b k none rt m) a u .ok
  else
    let s1 := match rt with
      | some r => cancel s a r
      | none => s
    complete s1 a u .failed

/-- What executing request `u` (handle `v`) of agent `a` does (§2, §7). The request is recorded as started; then:
    * `create p` — a new agent `a.child u`; `native op` — a running general native execution `a.child u`;
      `reply` — a running reply execution `a.child u`; each completes later;
    * `send b w` — a message to `b`; `ask b w r` — a message to `b` with reply reference `a.child r`, which now awaits
      an answer; `answer r w` — a message to `r` (`Callback(r, w) = Send(r, w)`); `forward r w` — a message to the
      parent carrying reference `r` (to a user, the duty is handed out of the system); `control b c` — delivered only
      to a descendant of `a`. Each completes `u` at once, `ok` if received and `failed` otherwise. -/
def execEff (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (u : UUID) (v : Eff P V) :
    Sys P St Dat Fr V :=
  let s1 := s.setAg a { r with started := u :: r.started }
  let me : Principal := .exec a
  match v with
  | .create p => { s1 with ag := upd s1.ag (a.child u) (some (newRec init p)) }
  | .native _ => s1.setNat (a.child u) (newNat .general (.exec (a.child u)))
  | .reply => s1.setNat (a.child u) (newNat .reply me)
  | .send b w => sendAndComplete s1 a u b .message none false { origin := me, sender := me, out := none, body := some w }
  | .ask b w q =>
    let s2 := sendAndComplete s1 a u b .message (some (a.child q)) false { origin := me, sender := me, out := none, body := some w }
    if s1.accepts b (some (a.child q)) false then setAwaiting s2 (a.child q) true else s2
  | .answer q w =>
    setAwaiting (sendAndComplete s1 a u q .message none true { origin := me, sender := me, out := none, body := some w }) q false
  | .forward q w =>
    let org := match s.nat q with
      | some n => n.origin
      | none => me
    match parentAg a with
    | some p => sendAndComplete s1 a u p .message (some q) false { origin := org, sender := me, out := none, body := some w }
    | none => complete { s1 with userHeld := upd s1.userHeld a.user (q :: s1.userHeld a.user) } a u .ok
  | .control b c =>
    if decide (Ancestor me b) then sendAndComplete s1 a u b (.control c) none false { origin := me, sender := me, out := none, body := none }
    else complete s1 a u .failed

/-- KILL of `b` (§9): `b` and every descendant agent not ended end `cancelled`, and every native execution of the
    subtree still running is settled `cancelled` — at once. -/
def killS (s : Sys P St Dat Fr V) (b : ExecId) : Sys P St Dat Fr V :=
  { s with
    ag := fun c =>
      match s.ag c with
      | some r =>
        if b.user = c.user ∧ b.path <+: c.path ∧ ¬ r.x.life.IsEnded then
          some { r with x := { r.x with life := .ended .cancelled } }
        else some r
      | none => none
    nat := fun c =>
      match s.nat c with
      | some n =>
        if b.user = c.user ∧ b.path <+: c.path ∧ n.Running then
          some { n with status := some .cancelled, awaiting := false }
        else some n
      | none => none }

/-- The duties an agent is responsible for: held, queued, or being answered or forwarded by a request not yet
    executed (§7). -/
def Resp (r : ARec P St Dat Fr V) (c : ExecId) : Prop :=
  c ∈ r.x.held ∨ (∃ e ∈ r.q, e.replyTo = some c) ∨
  ∃ u v, r.x.live u = some v ∧ Discharge.discharges v = some c ∧ u ∉ r.started

/-- The duties a native execution is responsible for: accepted, or still in its input. -/
def NResp (n : NRec V) (c : ExecId) : Prop := c ∈ n.held ∨ ∃ e ∈ n.inbox, e.replyTo = some c

/-- The system's steps. Agents step only through their own transition and handler (validity-checked); everything
    else is the engine or the environment (users and the behaviour of native executions). -/
inductive SStep : Sys P St Dat Fr V → Sys P St Dat Fr V → Prop where
  /-- an agent's transition, committed only if valid -/
  | trans (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) :
      s.ag a = some r → r.x.life.Computes → ValidT r.x ((progs r.prog).t r.x) →
      SStep s (s.setAg a { r with x := (progs r.prog).t r.x })
  /-- an agent's handler on a snapshot of its queue, committed only if valid -/
  | handle (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (qs rest : Queue ExecId (Msg V)) :
      s.ag a = some r → r.q = qs ++ rest →
      ValidH qs r.x ((progs r.prog).h qs r.x).1 ((progs r.prog).h qs r.x).2 →
      SStep s (s.setAg a { r with q := ((progs r.prog).h qs r.x).1 ++ rest, x := ((progs r.prog).h qs r.x).2 })
  /-- the orderly end: no live execution, no duty held or queued -/
  | finish (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (o : Outcome) :
      s.ag a = some r → r.x.life = .ending o → NoLive r.x → r.x.held = [] → NoQueuedDuty r.q →
      SStep s (s.setAg a { r with x := { r.x with life := .ended o } })
  /-- the engine executes a committed request; an ask needs its reply execution running -/
  | exec (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (u : UUID) (v : Eff P V) :
      s.ag a = some r → r.x.live u = some v → u ∉ r.started → ¬ r.x.life.IsEnded →
      s.ag (a.child u) = none → s.nat (a.child u) = none →
      (∀ b w q, v = .ask b w q →
        ∃ n, s.nat (a.child q) = some n ∧ n.Running ∧ n.kind = .reply ∧ n.awaiting = false) →
      SStep s (execEff init s a r u v)
  /-- an ended agent's end completes the effect that created it (`Ended(b, o) ⇒ Completion(u_b, o)`) -/
  | report (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (r : ARec P St Dat Fr V) (o : Outcome) :
      s.ag (a.child u) = some r → r.x.life = .ended o → r.reported = false →
      SStep s (complete (s.setAg (a.child u) { r with reported := true }) a u o)
  /-- the end of a root is reported to its user, outside the system -/
  | reportRoot (s : Sys P St Dat Fr V) (b : ExecId) (r : ARec P St Dat Fr V) (o : Outcome) :
      s.ag b = some r → b.path.length = 1 → r.x.life = .ended o → r.reported = false →
      SStep s (s.setAg b { r with reported := true })
  /-- KILL, by the owning user -/
  | kill (s : Sys P St Dat Fr V) (b : ExecId) :
      (s.ag b).isSome → SStep s (killS s b)
  /-- the engine cancels a duty queued at an ending or ended agent, which may no longer take it -/
  | refuseQueued (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (e : Event ExecId (Msg V)) (c : ExecId) :
      s.ag a = some r → (r.x.life.IsEnding ∨ r.x.life.IsEnded) → e ∈ r.q → e.replyTo = some c → c ∉ r.refused →
      SStep s (cancel (s.setAg a { r with q := r.q.drop e.id }) a c)
  /-- the engine cancels, once, each duty an ended agent is responsible for -/
  | refuseHeld (s : Sys P St Dat Fr V) (a : ExecId) (r : ARec P St Dat Fr V) (c : ExecId) :
      s.ag a = some r → r.x.life.IsEnded → Resp r c → c ∉ r.refused →
      SStep s (cancel (s.setAg a { r with refused := c :: r.refused }) a c)
  /-- a running native execution accepts an event of its input; accepting a reply reference is holding the duty -/
  | nAccept (s : Sys P St Dat Fr V) (b : ExecId) (n : NRec V) (e : Event ExecId (Msg V)) :
      s.nat b = some n → n.Running → e ∈ n.inbox →
      SStep s (s.setNat b { n with inbox := n.inbox.drop e.id,
                                   held := match e.replyTo with | some c => c :: n.held | none => n.held })
  /-- a native execution rejects an event of its input; a rejected reply reference is cancelled -/
  | nReject (s : Sys P St Dat Fr V) (b : ExecId) (n : NRec V) (e : Event ExecId (Msg V)) :
      s.nat b = some n → n.Running → e ∈ n.inbox →
      SStep s (match e.replyTo with
               | some c => cancel (s.setNat b { n with inbox := n.inbox.drop e.id }) b c
               | none => s.setNat b { n with inbox := n.inbox.drop e.id })
  /-- a running native execution emits an intermediate result about itself to its requester -/
  | nEmit (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (n : NRec V) (w : V) :
      s.nat (a.child u) = some n → n.Running → n.kind = .general →
      SStep s (send1 s a .message (some u) none
        { origin := .exec (a.child u), sender := .exec (a.child u), out := none, body := some w })
  /-- a running native execution asks its requester a question, answerable by a send to itself -/
  | nAsk (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (n : NRec V) (w : V) :
      s.nat (a.child u) = some n → n.Running → n.kind = .general → n.awaiting = false → s.receives a →
      SStep s ((send1 s a .message (some u) (some (a.child u))
        { origin := .exec (a.child u), sender := .exec (a.child u), out := none, body := some w }).setNat (a.child u)
        { n with awaiting := true })
  /-- a native execution answers a duty it holds -/
  | nAnswer (s : Sys P St Dat Fr V) (b : ExecId) (n : NRec V) (c : ExecId) (w : V) :
      s.nat b = some n → n.Running → c ∈ n.held →
      SStep s (setAwaiting (send1 (s.setNat b { n with held := n.held.filter (· != c) }) c .message none none
        { origin := .exec b, sender := .exec b, out := none, body := some w }) c false)
  /-- a general native execution settles, once; its completion is delivered to its requester -/
  | settle (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (n : NRec V) (o : Outcome) :
      s.nat (a.child u) = some n → n.Running → n.kind = .general →
      SStep s (complete (s.setNat (a.child u) { n with status := some o, awaiting := false }) a u o)
  /-- the engine cancels, once, each duty a settled native execution is responsible for -/
  | nRefuse (s : Sys P St Dat Fr V) (b : ExecId) (n : NRec V) (c : ExecId) :
      s.nat b = some n → ¬ n.Running → NResp n c → c ∉ n.refused →
      SStep s (cancel (s.setNat b { n with refused := c :: n.refused }) b c)
  /-- a user creates a root agent -/
  | rootCreate (s : Sys P St Dat Fr V) (n : Nat) (p : P) :
      s.ag ⟨n, [s.uc n]⟩ = none → s.nat ⟨n, [s.uc n]⟩ = none →
      SStep s { s with ag := upd s.ag ⟨n, [s.uc n]⟩ (some (newRec init p)), uc := upd s.uc n (s.uc n + 1) }
  /-- a user sends a message to an execution of its own tree -/
  | userSend (s : Sys P St Dat Fr V) (n : Nat) (b : ExecId) (w : V) :
      b.user = n → s.accepts b none false →
      SStep s (send1 s b .message none none { origin := .user n, sender := .user n, out := none, body := some w })
  /-- a user controls an agent of its own tree -/
  | userControl (s : Sys P St Dat Fr V) (n : Nat) (b : ExecId) (c : Control) :
      b.user = n → s.accepts b none false →
      SStep s (send1 s b (.control c) none none { origin := .user n, sender := .user n, out := none, body := none })
  /-- a user answers a duty handed on to it -/
  | userAnswer (s : Sys P St Dat Fr V) (n : Nat) (c : ExecId) (w : V) :
      c ∈ s.userHeld n →
      SStep s (setAwaiting (send1 { s with userHeld := upd s.userHeld n ((s.userHeld n).filter (· != c)) } c .message none none
        { origin := .user n, sender := .user n, out := none, body := some w }) c false)

inductive SReach : Sys P St Dat Fr V → Sys P St Dat Fr V → Prop where
  | refl (s) : SReach s s
  | tail {s₁ s₂ s₃} : SReach s₁ s₂ → SStep progs init s₂ s₃ → SReach s₁ s₃

/-- The initial system: nothing exists. -/
def Sys.empty : Sys P St Dat Fr V :=
  { ag := fun _ => none, nat := fun _ => none, uc := fun _ => 0, evNext := 0, userHeld := fun _ => [] }

end Rules

end Entelia
