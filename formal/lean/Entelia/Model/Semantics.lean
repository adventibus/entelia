module

/-
  The atomic operations of the execution model (formal/core.md §3, §6; STATUS.md §3.3). Each `Step` constructor is one
  logical operation the engine commits atomically; its guard is the engine's validation. Any principal — agent,
  native worker or user — may request any operation, so the rules are the same for every kind of execution
  (Execution Uniformity, T3). An invalid or unauthorised request has no step: it is refused.
-/
public import Entelia.Model.Ops

@[expose] public section

namespace Entelia.Model

variable {V : Type}

namespace Sys

/-! ### The effect of each operation -/

/-- Create an execution of kind `k` (agent or native): the ref pair, the new identity and its creation EventRef, and a
    message grant from the child to its requester. -/
def doSpawn (σ : Sys V) (p : Principal) (k : XKind) (a : Option V) : Sys V :=
  let u := σ.fresh p
  let c := p.child u.n
  let σ1 := (σ.addOut p u (.live none)).tick p
  { σ1 with node := upd σ1.node (.exec c) (some ⟨Box.empty, some ⟨k, .active, true⟩⟩), execs := σ1.execs ++ [c],
            grants := σ1.grants ++ [(.exec c, p, .msg)], intent := upd σ1.intent c a }

/-- Ask `t`: the EffectRef at the asker, the EventRef in the event at the target. -/
def doAsk (σ : Sys V) (p t : Principal) (body : Option V) : Sys V :=
  let u := σ.fresh p
  (((σ.addOut p u (.live none)).enq t (σ.msgEv .message p none (some u) body)).tickE).tick p

/-- A request whose target can't receive: its pair resolves at once as Failed. -/
def doFail (σ : Sys V) (p : Principal) : Sys V :=
  ((σ.addOut p (σ.fresh p) (.ready .failed none)).tick p).recRes (σ.fresh p) .failed none

/-- Send a message or a control without an EventRef: the send's own pair is created and resolved. -/
def doSend (σ : Sys V) (p t : Principal) (k : Kind) (body : Option V) : Sys V :=
  let u := σ.fresh p
  (((σ.enq t (σ.msgEv k p none none body)).tickE).tick p).markFin u

/-- Grant a SendRef. -/
def doGrant (σ : Sys V) (p q t : Principal) (r : Right) : Sys V :=
  ({ σ with grants := σ.grants ++ [(q, t, r)] }.tick p).markFin (σ.fresh p)

/-- Forward a held EventRef to `t`. -/
def doForward (σ : Sys V) (p : Principal) (u : IxId) (t : Principal) : Sys V :=
  let v := σ.fresh p
  ((((σ.modBox p (fun b => { b with pin := b.pin.erase u })).enq t (σ.msgEv .message p none (some u) none)).tickE).tick
    p).markFin v

/-- The engine's default handling: forward a queued event carrying an EventRef, in one commit. -/
def doForwardQ (σ : Sys V) (p : Principal) (e : Event V) (t : Principal) : Sys V :=
  let v := σ.fresh p
  ((((σ.modBox p (fun b => { b with inbox := b.take e })).enq t (σ.msgEv .message p none e.ref e.body)).tickE).tick
    p).markFin v

/-- Resolve a held EventRef with outcome `o`. -/
def doResolve (σ : Sys V) (p : Principal) (u : IxId) (o : Outcome) (body : Option V) : Sys V :=
  let w := σ.fresh p
  ((((σ.modBox p (fun b => { b with pin := b.pin.erase u })).complete u o p body).tick p).markFin w).recRes u o body

/-- The engine resolves the EventRef carried by a queued event without taking the event in (its default when the
    event can't be forwarded, or when the receiver may not take new business events). -/
def doResolveQ (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome) : Sys V :=
  let w := σ.fresh p
  ((((σ.modBox p (fun b => { b with inbox := b.take e })).complete u o p none).tick p).markFin w).recRes u o none

/-- Withdraw (M21): requester `p` withdraws its live request `u`, whose EventRef `q` holds in `P_in`. The EventRef is
    revoked and `u` resolves as Cancelled to `p`; `p`'s own pair for the withdrawal finishes. -/
def doWithdraw (σ : Sys V) (p q : Principal) (u : IxId) : Sys V :=
  let w := σ.fresh p
  ((((σ.modBox q (fun b => { b with pin := b.pin.erase u })).complete u .cancelled p none).tick p).markFin w).recRes u
    .cancelled none

/-- Withdraw (M21) while the EventRef is still queued at `q`: the EventRef is stripped from the queued event, which
    stays (as KILL does), so no actor takes events from another principal's queue. -/
def doWithdrawQ (σ : Sys V) (p q : Principal) (u : IxId) : Sys V :=
  let w := σ.fresh p
  ((((σ.modBox q (fun b => { b with inbox := b.inbox.map (stripE u) })).complete u .cancelled p none).tick p).markFin
    w).recRes u .cancelled none

/-- Emit an observation about `u` to its owner. -/
def doEmit (σ : Sys V) (p : Principal) (u : IxId) (body : Option V) : Sys V :=
  let w := σ.fresh p
  (((σ.enq u.owner (σ.msgEv .observation p (some u) none body)).tickE).tick p).markFin w

/-- Take a business event in: its EventRef (if any) moves to `P_in`. -/
def doAdmit (σ : Sys V) (p : Principal) (e : Event V) : Sys V :=
  σ.modBox p (fun b => { b with inbox := b.take e, pin := b.pin ++ e.ref.toList })

/-- Drop an event that carries no obligation. -/
def doIgnore (σ : Sys V) (p : Principal) (e : Event V) : Sys V :=
  σ.modBox p (fun b => { b with inbox := b.take e })

/-- Reflect the completion of `u`: Live → Ready. -/
def doReflect (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome) : Sys V :=
  σ.modBox p (fun b => { b with inbox := b.take e,
                                pout := b.pout.map (fun x => if x.1 = u then (u, .ready o e.body) else x) })

/-- Reflect an observation about `u` into its live EffectRef. -/
def doObserve (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) : Sys V :=
  σ.modBox p (fun b => { b with inbox := b.take e,
                                pout := b.pout.map (fun x => if x.1 = u then (u, .live e.body) else x) })

/-- Consume a Ready result. -/
def doConsume (σ : Sys V) (p : Principal) (u : IxId) : Sys V :=
  (σ.modBox p (fun b => { b with pout := b.pout.filter (fun x => x.1 != u) })).markFin u

/-- Apply a control event to an execution's lifecycle. -/
def doControl (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (e : Event V) (l : Life) : Sys V :=
  let nd' : Node V := { box := { nd.box with inbox := nd.box.take e }, x := some { i with life := l } }
  { σ with node := upd σ.node (.exec x) (some nd') }

/-- Begin ending with outcome `o`. -/
def doBeginEnd (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (o : Outcome) : Sys V :=
  { σ with node := upd σ.node (.exec x) (some { nd with x := some { i with life := .ending o } }) }

/-- The orderly end: Ended, the box emptied, and the creation EventRef resolved with the outcome, in one commit. -/
def doFinish (σ : Sys V) (x : ExecId) (i : XInfo) (o : Outcome) (v : Option V) : Sys V :=
  let nd' : Node V := { box := Box.empty, x := some { i with life := .ended o, holdsOwn := false } }
  (({ σ with node := upd σ.node (.exec x) (some nd') }).complete x.creation o (.exec x) v).recRes x.creation o v

end Sys

/-- An event that carries no obligation and may be dropped: a message without an EventRef, an observation about an
    interaction no longer live at its receiver, or a control that does not apply. -/
def Droppable (σ : Sys V) (p : Principal) (e : Event V) : Prop :=
  (e.kind = .message ∧ e.ref = none) ∨
  (e.kind = .observation ∧ ∀ u, e.about = some u → σ.liveAt p u = false) ∨
  (∃ c x i, e.kind = .control c ∧ p = .exec x ∧ σ.xi x = some i ∧ c.apply i.life = none)

/-- The atomic operations (STATUS.md §3.3). -/
inductive Step : Sys V → Sys V → Prop where
  | join (σ : Sys V) (n : Nat) :
      σ.node (.user n) = none →
      Step σ { σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) }
  | spawn (σ : Sys V) (p : Principal) (k : XKind) (a : Option V) :
      σ.active p = true →
      Step σ (σ.doSpawn p k a)
  | ask (σ : Sys V) (p t : Principal) (body : Option V) :
      σ.active p = true → σ.can p t .msg = true → σ.receives t = true →
      Step σ (σ.doAsk p t body)
  | askFail (σ : Sys V) (p t : Principal) :
      σ.active p = true → σ.can p t .msg = true → σ.receives t = false →
      Step σ (σ.doFail p)
  | send (σ : Sys V) (p t : Principal) (k : Kind) (body : Option V) (r : Right) :
      (k = .message ∧ r = .msg ∨ ∃ c, k = .control c ∧ r = .ctl) →
      σ.active p = true → σ.can p t r = true → σ.receives t = true →
      Step σ (σ.doSend p t k body)
  | sendFail (σ : Sys V) (p t : Principal) (r : Right) :
      σ.active p = true → σ.can p t r = true → σ.receives t = false →
      Step σ (σ.doFail p)
  | grant (σ : Sys V) (p q t : Principal) (r : Right) :
      σ.receives p = true → σ.can p t r = true →
      Step σ (σ.doGrant p q t r)
  | forward (σ : Sys V) (p : Principal) (u : IxId) (t : Principal) (b : Box V) :
      σ.receives p = true → σ.box p = some b → u ∈ b.pin → σ.can p t .msg = true → σ.receives t = true →
      Step σ (σ.doForward p u t)
  | forwardFail (σ : Sys V) (p : Principal) (u : IxId) (t : Principal) (b : Box V) :
      σ.receives p = true → σ.box p = some b → u ∈ b.pin → σ.can p t .msg = true → σ.receives t = false →
      Step σ (σ.doFail p)
  | forwardQ (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (t : Principal) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .message → e.ref = some u →
      σ.can p t .msg = true → σ.receives t = true →
      Step σ (σ.doForwardQ p e t)
  | resolve (σ : Sys V) (p : Principal) (u : IxId) (o : Outcome) (body : Option V) (b : Box V) :
      σ.receives p = true → σ.box p = some b → u ∈ b.pin →
      Step σ (σ.doResolve p u o body)
  | resolveQ (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .message → e.ref = some u →
      Step σ (σ.doResolveQ p e u o)
  | withdraw (σ : Sys V) (p q : Principal) (u : IxId) (b : Box V) :
      σ.receives p = true → u.owner = p → σ.receives q = true → σ.box q = some b → u ∈ b.pin →
      Step σ (σ.doWithdraw p q u)
  | withdrawQ (σ : Sys V) (p q : Principal) (e : Event V) (u : IxId) (b : Box V) :
      σ.receives p = true → u.owner = p → σ.receives q = true → σ.box q = some b → e ∈ b.inbox →
      e.kind = .message → e.ref = some u → Step σ (σ.doWithdrawQ p q u)
  | emit (σ : Sys V) (p : Principal) (u : IxId) (body : Option V) (b : Box V) :
      σ.receives p = true → σ.box p = some b →
      (u ∈ b.pin ∨ ∃ x i, p = .exec x ∧ σ.xi x = some i ∧ i.holdsOwn = true ∧ x.creation = u) →
      σ.receives u.owner = true →
      Step σ (σ.doEmit p u body)
  | admit (σ : Sys V) (p : Principal) (e : Event V) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .message →
      Step σ (σ.doAdmit p e)
  | ignore (σ : Sys V) (p : Principal) (e : Event V) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → Droppable σ p e →
      Step σ (σ.doIgnore p e)
  | reflect (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .completion o → e.about = some u →
      σ.liveAt p u = true →
      Step σ (σ.doReflect p e u o)
  | observe (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .observation → e.about = some u →
      σ.liveAt p u = true →
      Step σ (σ.doObserve p e u)
  | consume (σ : Sys V) (p : Principal) (u : IxId) (o : Outcome) (v : Option V) (b : Box V) :
      σ.computing p = true → σ.box p = some b → (u, .ready o v) ∈ b.pout →
      Step σ (σ.doConsume p u)
  | control (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (e : Event V) (c : Control) (l : Life) :
      σ.node (.exec x) = some nd → nd.x = some i → e ∈ nd.box.inbox → e.kind = .control c →
      c.apply i.life = some l →
      Step σ (σ.doControl x nd i e l)
  | beginEnd (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (o : Outcome) :
      σ.node (.exec x) = some nd → nd.x = some i → i.life = .active →
      Step σ (σ.doBeginEnd x nd i o)
  | finish (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (o : Outcome) (v : Option V) :
      σ.node (.exec x) = some nd → nd.x = some i → i.life = .ending o → nd.box.pout = [] → nd.box.pin = [] →
      (∀ e ∈ nd.box.inbox, e.ref = none) →
      Step σ (σ.doFinish x i o v)
  | kill (σ : Sys V) (p : Principal) (b : ExecId) :
      σ.receives p = true → σ.can p (.exec b) .ctl = true → σ.receives (.exec b) = true →
      Step σ (σ.closeSubtree b .cancelled none)
  | nativeEnd (σ : Sys V) (x : ExecId) (i : XInfo) (o : Outcome) (v : Option V) :
      σ.xi x = some i → i.kind = .native → i.life.isEnded = false →
      Step σ (σ.closeSubtree x o v)

/-- Reachability. -/
inductive Reach : Sys V → Sys V → Prop where
  | refl (σ : Sys V) : Reach σ σ
  | tail {σ₁ σ₂ σ₃ : Sys V} : Reach σ₁ σ₂ → Step σ₂ σ₃ → Reach σ₁ σ₃

end Entelia.Model
