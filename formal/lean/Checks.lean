/- Executable checks of the finite decisions on concrete single-agent scenarios; `#guard` fails the build.
   Not a module, so `#guard` can evaluate the kernel. -/
import Entelia.Exec

namespace Entelia.ExecChecks
open Entelia

/-- Handles of the checks: a call whose result is kept, a plain send (no result kept), an answer to a reply
    reference (`Send(r, v)`), and a forward of a reply reference to the parent. -/
inductive H where
  | call
  | send
  | answer (r : Nat)
  | forward (r : Nat)
  deriving DecidableEq, Hashable, Repr

instance : Discharge H Nat where
  discharges
    | .answer r => some r
    | .forward r => some r
    | _ => none
  keepsOk
    | .call => true
    | _ => false

/-- Payloads: whether the event reports success, and a value. -/
structure Pl where
  ok : Bool
  v  : Nat
  deriving DecidableEq, Repr

instance : Observe Pl Pl where
  obs p := p
  ok p := p.ok

abbrev F := FCtx Nat Nat Unit H Pl Unit
abbrev E := Event Nat Pl
abbrev Q := List E

def x0 : F := { ident := 0, counter := 0, life := .active, state := 0, data := (), live := [], pdata := [],
                frames := [], held := [] }

def okP : Pl := ⟨true, 5⟩
def failP : Pl := ⟨false, 0⟩
def comp (id u : Nat) (p : Pl) : E := { id := id, kind := .completion, about := some u, replyTo := none, payload := p }
def note (id u : Nat) (p : Pl) : E := { id := id, kind := .message, about := some u, replyTo := none, payload := p }
def msg (id : Nat) (r : Option Nat) : E := { id := id, kind := .message, about := none, replyTo := r, payload := okP }
def ctl (id : Nat) (c : Control) : E := { id := id, kind := .control c, about := none, replyTo := none, payload := okP }

/-! Requests: named from the counter range, and the counter advances by exactly the requests. -/
def x1 : F := { x0 with counter := 1, live := [(0, .call)] }
#guard decide (ValidT x0.toCtx x1.toCtx)
#guard !decide (ValidT x0.toCtx ({ x0 with counter := 1, live := [(1, .call)] } : F).toCtx)   -- outside the range
#guard !decide (ValidT x0.toCtx ({ x0 with counter := 2, live := [(0, .call)] } : F).toCtx)   -- counter skips an id

/-! Observation integrity: consuming the completion of a live promise retires it with exactly its outcome. -/
def x2 : F := { x1 with live := [], pdata := [(0, okP)] }
#guard decide (ValidH [comp 1 0 okP] x1.toCtx ([] : Q) x2.toCtx)
#guard !decide (ValidH ([] : Q) x1.toCtx ([] : Q) x2.toCtx)                          -- retired without its completion
#guard !decide (ValidH [comp 1 7 okP] x1.toCtx ([] : Q) x2.toCtx)                    -- another invocation's completion
#guard !decide (ValidH [comp 1 0 failP] x1.toCtx ([] : Q) x2.toCtx)                  -- a failure recorded as success
#guard !decide (ValidH [comp 1 0 okP] x1.toCtx ([] : Q) x1.toCtx)                    -- completion consumed, promise kept live
#guard decide (ValidH [comp 1 0 failP] x1.toCtx ([] : Q) ({ x1 with live := [], pdata := [(0, failP)] } : F).toCtx)
#guard !decide (ValidT x1.toCtx x2.toCtx)                                            -- a transition never completes

/-! Intermediate results: data of a live promise changes only from an event about it. -/
def x1n : F := { x1 with pdata := [(0, ⟨true, 9⟩)] }
#guard decide (ValidH [note 2 0 ⟨true, 9⟩] x1.toCtx ([] : Q) x1n.toCtx)
#guard !decide (ValidH [msg 2 none] x1.toCtx ([] : Q) x1n.toCtx)                      -- data from an unrelated event
#guard !decide (ValidH [note 2 0 ⟨true, 8⟩] x1.toCtx ([] : Q) x1n.toCtx)              -- not the event's value

/-! A send keeps no successful result: its promise goes live → absent on success, is kept on failure. -/
def xs : F := { x0 with counter := 1, live := [(0, .send)] }
#guard decide (ValidH [comp 1 0 okP] xs.toCtx ([] : Q) ({ xs with live := [] } : F).toCtx)
#guard !decide (ValidH [comp 1 0 okP] xs.toCtx ([] : Q) ({ xs with live := [], pdata := [(0, okP)] } : F).toCtx)
#guard decide (ValidH [comp 1 0 failP] xs.toCtx ([] : Q) ({ xs with live := [], pdata := [(0, failP)] } : F).toCtx)
#guard !decide (ValidH [comp 1 0 failP] xs.toCtx ([] : Q) ({ xs with live := [] } : F).toCtx)   -- a failure dropped

/-! Consumption: only by a transition. -/
def x3 : F := { x2 with pdata := [] }
#guard decide (ValidT x2.toCtx x3.toCtx)
#guard !decide (ValidH ([] : Q) x2.toCtx ([] : Q) x3.toCtx)
#guard !decide (ValidH ([] : Q) x1.toCtx [msg 9 none] x1.toCtx)                       -- nothing inserted into the queue

/-! No input, no change. -/
#guard !decide (ValidH ([] : Q) x0.toCtx ([] : Q) ({ x0 with state := 1 } : F).toCtx)
#guard !decide (ValidH [msg 2 none] x0.toCtx [msg 2 none] ({ x0 with state := 1 } : F).toCtx)
#guard decide (ValidH [msg 2 none] x0.toCtx ([] : Q) ({ x0 with state := 1 } : F).toCtx)

/-! Lifecycle. -/
def stopped : F := { x0 with life := .stopped }
#guard decide (ValidH [ctl 3 .stop] x0.toCtx ([] : Q) stopped.toCtx)
#guard !decide (ValidH ([] : Q) x0.toCtx ([] : Q) stopped.toCtx)                         -- no control event
#guard !decide (ValidH [ctl 3 .cont] x0.toCtx ([] : Q) stopped.toCtx)                    -- the wrong control
#guard decide (ValidH [ctl 3 .cont] stopped.toCtx ([] : Q) x0.toCtx)
#guard !decide (ValidH [msg 2 none] stopped.toCtx ([] : Q) stopped.toCtx)                -- a stopped agent takes only controls
#guard decide (ValidH [msg 2 none, ctl 3 .cont] stopped.toCtx [msg 2 none] x0.toCtx)     -- the message stays queued
#guard decide (ValidH [ctl 3 .term] stopped.toCtx ([] : Q) ({ x0 with life := .ending .cancelled } : F).toCtx)
#guard !decide (ValidH [ctl 3 .term] x0.toCtx ([] : Q) ({ x0 with life := .ended .cancelled } : F).toCtx)
#guard decide (ValidT x0.toCtx ({ x0 with life := .ending .ok } : F).toCtx)
#guard !decide (ValidT x0.toCtx ({ x0 with life := .ended .ok } : F).toCtx)               -- a transition never ends
#guard !decide (ValidT x0.toCtx stopped.toCtx)                                             -- nor stops itself

/-! Duties to answer: reply references. -/
def holding : F := { x0 with held := [7] }
#guard decide (ValidH [msg 2 (some 7)] x0.toCtx ([] : Q) holding.toCtx)                  -- accepting is holding
#guard !decide (ValidH [msg 2 (some 7)] x0.toCtx ([] : Q) x0.toCtx)                      -- the duty dropped
#guard !decide (ValidH ([] : Q) x0.toCtx ([] : Q) holding.toCtx)                         -- a duty from nowhere
#guard decide (ValidT holding.toCtx ({ x0 with counter := 1, live := [(0, .answer 7)] } : F).toCtx)
#guard decide (ValidT holding.toCtx ({ x0 with counter := 1, live := [(0, .forward 7)] } : F).toCtx)
#guard !decide (ValidT holding.toCtx x0.toCtx)                                              -- dropped without answering
#guard !decide (ValidT holding.toCtx ({ x0 with counter := 1, live := [(0, .answer 8)] } : F).toCtx)   -- not held
#guard !decide (ValidT holding.toCtx ({ holding with counter := 1, live := [(0, .forward 7)] } : F).toCtx) -- kept after forwarding
#guard !decide (ValidT holding.toCtx
  ({ x0 with counter := 2, live := [(0, .forward 7), (1, .forward 7)] } : F).toCtx)        -- forwarded twice
#guard !decide (ValidT x0.toCtx holding.toCtx)                                              -- a transition forges a duty

/-! Engine guard: an ordinary end needs no outstanding execution. -/
#guard decide (NoLive x0.toCtx)
#guard !decide (NoLive x1.toCtx)

/-! Equality of meanings ignores the order of the tables. -/
#guard decide (({ x0 with live := [(0, .call), (1, .call)] } : F).toCtx = ({ x0 with live := [(1, .call), (0, .call)] } : F).toCtx)

end Entelia.ExecChecks
