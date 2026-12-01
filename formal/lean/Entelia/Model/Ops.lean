module

/-
  The engine's primitives over Σ (core.md §3, §6): box access, fresh identities, enqueueing, completion delivery and
  the closing of an execution subtree. Each rule of Semantics.lean is a composition of these.
-/
public import Entelia.Model.Types

@[expose] public section

namespace Entelia.Model

variable {V : Type}

namespace Sys

/-- A principal's box, if it exists. -/
def box (σ : Sys V) (p : Principal) : Option (Box V) := (σ.node p).map (·.box)

/-- An execution's info, if it exists. -/
def xi (σ : Sys V) (x : ExecId) : Option XInfo := (σ.node (.exec x)).bind (·.x)

/-- Replace an existing principal's box. -/
def setBox (σ : Sys V) (p : Principal) (b : Box V) : Sys V :=
  match σ.node p with
  | some nd => { σ with node := upd σ.node p (some { nd with box := b }) }
  | none => σ

/-- Change an existing principal's box. -/
def modBox (σ : Sys V) (p : Principal) (f : Box V → Box V) : Sys V :=
  match σ.node p with
  | some nd => { σ with node := upd σ.node p (some { nd with box := f nd.box }) }
  | none => σ

/-- The next interaction of `p`. -/
def fresh (σ : Sys V) (p : Principal) : IxId := ⟨p, σ.ctr p⟩

/-- Advance `p`'s interaction counter. -/
def tick (σ : Sys V) (p : Principal) : Sys V := { σ with ctr := upd σ.ctr p (σ.ctr p + 1) }

/-- Advance the message counter. -/
def tickE (σ : Sys V) : Sys V := { σ with evN := σ.evN + 1 }

/-- Record an interaction as finished (ghost). -/
def markFin (σ : Sys V) (u : IxId) : Sys V := { σ with fin := σ.fin ++ [u] }

/-- Record a resolution (ghost). -/
def recRes (σ : Sys V) (u : IxId) (o : Outcome) (v : Option V) : Sys V := { σ with res := upd σ.res u (some (o, v)) }

/-- Can `p` receive an event: a user that joined, or an execution not ended. -/
def receives (σ : Sys V) (p : Principal) : Bool :=
  match σ.node p with
  | some nd =>
    match nd.x with
    | some i => !i.life.isEnded
    | none => true
  | none => false

/-- May `p` start new work: a user, or an active execution. -/
def active (σ : Sys V) (p : Principal) : Bool :=
  match σ.node p with
  | some nd =>
    match nd.x with
    | some i => i.life == .active
    | none => true
  | none => false

/-- May `p` compute (consume results): a user, or an execution active or ending. -/
def computing (σ : Sys V) (p : Principal) : Bool :=
  match σ.node p with
  | some nd =>
    match nd.x with
    | some i =>
      match i.life with
      | .active => true
      | .ending _ => true
      | _ => false
    | none => true
  | none => false

/-- Enqueue an event at `t`. -/
def enq (σ : Sys V) (t : Principal) (e : Event V) : Sys V :=
  σ.modBox t (fun b => { b with inbox := b.inbox ++ [e] })

/-- Add an EffectRef to `p`'s `P_out`. -/
def addOut (σ : Sys V) (p : Principal) (u : IxId) (s : EStat V) : Sys V :=
  σ.modBox p (fun b => { b with pout := b.pout ++ [(u, s)] })

/-- `p` holds a live EffectRef for `u`. -/
def liveAt (σ : Sys V) (p : Principal) (u : IxId) : Bool :=
  match σ.box p with
  | some b => b.pout.any (fun x => x.1 == u && x.2.isLive)
  | none => false

/-- Authority (core.md §5): `p` may send to `t` with right `r` if it holds `t`'s live creation EffectRef, or a grant. -/
def can (σ : Sys V) (p t : Principal) (r : Right) : Bool :=
  (match t with
   | .exec e => e.parent == p && σ.liveAt p e.creation
   | .user _ => false) || σ.grants.contains (p, t, r)

/-- A new message-numbered event. -/
def msgEv (σ : Sys V) (k : Kind) (s : Principal) (about ref : Option IxId) (body : Option V) : Event V :=
  ⟨.msg σ.evN, k, s, about, ref, body⟩

end Sys

/-- The completion of `u`. -/
def compEv (u : IxId) (o : Outcome) (s : Principal) (body : Option V) : Event V :=
  ⟨.comp u, .completion o, s, some u, none, body⟩

/-- Remove an event from a queue, by identity. -/
def Box.take (b : Box V) (e : Event V) : List (Event V) := b.inbox.filter (fun e' => e'.id != e.id)

/-- Withdraw (M21): the event without the EventRef `u` (other events unchanged). -/
def stripE (u : IxId) (e : Event V) : Event V := if e.ref = some u then { e with ref := none } else e
def stripF (u : IxId) (b : Box V) : Box V := { b with inbox := b.inbox.map (stripE u) }

namespace Sys

/-- Resolve `u` with `o`: deliver its completion to the owner, or finish it if the owner can't receive. -/
def complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) : Sys V :=
  if σ.receives u.owner then σ.enq u.owner (compEv u o s body) else σ.markFin u

/-! ### Closing a subtree (KILL, a worker's final end) — core.md §6 -/

/-- `e` is a not-ended execution of `b`'s subtree. -/
def inSub (σ : Sys V) (b e : ExecId) : Bool :=
  e.user == b.user && b.path.isPrefixOf e.path &&
    (match σ.xi e with
     | some i => !i.life.isEnded
     | none => false)

/-- A principal is closed by the close of `b`'s subtree. -/
def pSub (σ : Sys V) (b : ExecId) : Principal → Bool
  | .exec e => σ.inSub b e
  | .user _ => false

/-- The executions the close ends. -/
def sub (σ : Sys V) (b : ExecId) : List ExecId := σ.execs.filter (σ.inSub b)

/-- The EventRefs an execution holds: its creation ref, its `P_in`, and those carried by its queued events. -/
def heldBy (nd : Node V) (e : ExecId) : List IxId :=
  (if (nd.x.map (·.holdsOwn)).getD false then [e.creation] else []) ++ nd.box.pin ++ nd.box.inbox.filterMap (·.ref)

def heldSub (σ : Sys V) (b : ExecId) : List IxId :=
  (σ.sub b).flatMap (fun e => match σ.node (.exec e) with
    | some nd => heldBy nd e
    | none => [])

/-- The interactions the subtree requested. -/
def outSub (σ : Sys V) (b : ExecId) : List IxId :=
  (σ.sub b).flatMap (fun e => match σ.node (.exec e) with
    | some nd => nd.box.pout.map (·.1)
    | none => [])

/-- The outcome a held EventRef resolves with: the root's creation ref gets `o`, every other one is cancelled. -/
def closeOut (b : ExecId) (o : Outcome) (u : IxId) : Outcome := if u = b.creation then o else .cancelled

/-- The value a held EventRef resolves with at the close (M1): the root's creation ref gets the end value `vb`, every
    other one none. -/
def closeVal (b : ExecId) (vb : Option V) (u : IxId) : Option V := if u = b.creation then vb else none

/-- A surviving principal's box after the close: EventRefs requested by the subtree are revoked (removed from `pin`,
    stripped from queued events), and each of its live requests whose EventRef the subtree held is completed. -/
def fixBox (σ : Sys V) (b : ExecId) (o : Outcome) (vb : Option V) (bx : Box V) : Box V :=
  { inbox := bx.inbox.map (fun e => if (e.ref.map (fun u => (σ.outSub b).contains u)).getD false
                                    then { e with ref := none } else e) ++
             (bx.pout.filter (fun x => x.2.isLive && (σ.heldSub b).contains x.1)).map
               (fun x => compEv x.1 (closeOut b o x.1) (.exec b) (closeVal b vb x.1)),
    pin := bx.pin.filter (fun u => !(σ.outSub b).contains u),
    pout := bx.pout }

/-- The node of a principal after the close of `b`'s subtree. -/
def closeNode (σ : Sys V) (b : ExecId) (o : Outcome) (vb : Option V) (p : Principal) (nd : Node V) : Node V :=
  match p, nd.x with
  | .exec x, some i =>
    if σ.inSub b x then
      { box := Box.empty, x := some { i with life := .ended (if x = b then o else .cancelled), holdsOwn := false } }
    else { nd with box := σ.fixBox b o vb nd.box }
  | _, _ => { nd with box := σ.fixBox b o vb nd.box }

/-- Close `b`'s subtree with outcome `o` for `b` (core.md §6: `ExecutionEnd ⇒ CloseResources`). -/
def closeSubtree (σ : Sys V) (b : ExecId) (o : Outcome) (vb : Option V) : Sys V :=
  { σ with
    node := fun p => (σ.node p).map (σ.closeNode b o vb p),
    fin := σ.fin ++ σ.outSub b,
    res := fun u => if (σ.heldSub b).contains u && !σ.pSub b u.owner then some (closeOut b o u, closeVal b vb u) else σ.res u }

end Sys

end Entelia.Model
