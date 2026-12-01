/- Executable checks of the finite decisions on concrete agent scenarios; `#guard` fails the build.
   Not a module, so `#guard` can evaluate the kernel. -/
import Entelia.Exec

namespace Entelia.ExecChecks
open Entelia

/-- Handles of the checks: an ordinary call, an answer to a callback, a hand-on of a callback to the parent. -/
inductive H where
  | call
  | answer (c : CbId)
  | forward (c : CbId)
  deriving DecidableEq, Hashable, Repr

instance : Discharge H where
  discharges
    | .call => none
    | .answer c => some c
    | .forward c => some c

abbrev F := FCtx Nat Unit H Nat Unit
abbrev E := Event Nat

def x0 : F := { ident := 0, counter := 0, life := .active, state := 0, data := (), live := [], pdata := [],
                frames := [], held := [] }

def done0 : E := { id := 0, kind := .completion, cb := none, payload := 5 }
def done1 : E := { id := 1, kind := .completion, cb := none, payload := 5 }
def msg (c : Option CbId) : E := { id := 10, kind := .message, cb := c, payload := 0 }
def ctl (c : Control) : E := { id := 20, kind := .control c, cb := none, payload := 0 }

/-! Requests: named from the counter range, and the counter advances by exactly the requests. -/
def x1 : F := { x0 with counter := 1, live := [(0, .call)] }
#guard decide (ValidT x0.toCtx x1.toCtx)
#guard !decide (ValidT x0.toCtx ({ x0 with counter := 1, live := [(1, .call)] } : F).toCtx)   -- outside the range
#guard !decide (ValidT x0.toCtx ({ x0 with counter := 2, live := [(0, .call)] } : F).toCtx)   -- counter skips an id

/-! Completion: only by the execution's own completion event, recording the outcome. -/
def x2 : F := { x1 with live := [], pdata := [(0, 5)] }
#guard decide (ValidH [done0] x1.toCtx ([] : List E) x2.toCtx)
#guard !decide (ValidH ([] : List E) x1.toCtx ([] : List E) x2.toCtx)               -- no completion event
#guard !decide (ValidH [done1] x1.toCtx ([] : List E) x2.toCtx)          -- another execution's completion
#guard !decide (ValidH [done0] x1.toCtx ([] : List E) ({ x1 with pdata := [(2, 5)] } : F).toCtx) -- outcome for a non-live id
#guard !decide (ValidT x1.toCtx x2.toCtx)                     -- a transition never completes an execution

/-! Consumption: only by a transition. -/
def x3 : F := { x2 with pdata := [] }
#guard decide (ValidT x2.toCtx x3.toCtx)
#guard !decide (ValidH ([] : List E) x2.toCtx ([] : List E) x3.toCtx)
#guard !decide (ValidH ([] : List E) x1.toCtx [⟨0, .message, none, 1⟩] x1.toCtx)   -- nothing inserted into the queue

/-! Lifecycle. -/
def stopped : F := { x0 with life := .stopped }
#guard decide (ValidH [ctl .stop] x0.toCtx ([] : List E) stopped.toCtx)
#guard !decide (ValidH ([] : List E) x0.toCtx ([] : List E) stopped.toCtx)                        -- no control event
#guard !decide (ValidH [ctl .cont] x0.toCtx ([] : List E) stopped.toCtx)               -- the wrong control
#guard decide (ValidH [ctl .cont] stopped.toCtx ([] : List E) x0.toCtx)
#guard !decide (ValidH [msg none] stopped.toCtx ([] : List E) stopped.toCtx)           -- a stopped agent takes only controls
#guard decide (ValidH [msg none, ctl .cont] stopped.toCtx [msg none] x0.toCtx) -- the message stays queued
#guard decide (ValidH [ctl .term] stopped.toCtx ([] : List E) ({ x0 with life := .ending .cancelled } : F).toCtx)
#guard !decide (ValidH [ctl .term] x0.toCtx ([] : List E) ({ x0 with life := .ended .cancelled } : F).toCtx) -- a handler never ends
#guard decide (ValidT x0.toCtx ({ x0 with life := .ending .ok } : F).toCtx)
#guard !decide (ValidT x0.toCtx ({ x0 with life := .ended .ok } : F).toCtx)       -- a transition never ends
#guard !decide (ValidT x0.toCtx stopped.toCtx)                              -- nor stops itself
-- an ending agent still takes the completions of its executions, but not ordinary messages
#guard decide (ValidH [done0] ({ x1 with life := .ending .ok } : F).toCtx []
                  ({ x1 with life := .ending .ok, live := [], pdata := [(0, 5)] } : F).toCtx)
#guard !decide (ValidH [msg none] ({ x1 with life := .ending .ok } : F).toCtx ([] : List E) ({ x1 with life := .ending .ok } : F).toCtx)

/-! Duties to answer. -/
def holding : F := { x0 with held := [7] }
#guard decide (ValidH [msg (some 7)] x0.toCtx ([] : List E) holding.toCtx)            -- accepting is holding
#guard !decide (ValidH [msg (some 7)] x0.toCtx ([] : List E) x0.toCtx)                -- the duty dropped
#guard !decide (ValidH ([] : List E) x0.toCtx ([] : List E) holding.toCtx)                       -- a duty from nowhere
#guard decide (ValidT holding.toCtx ({ x0 with counter := 1, live := [(0, .answer 7)] } : F).toCtx)
#guard decide (ValidT holding.toCtx ({ x0 with counter := 1, live := [(0, .forward 7)] } : F).toCtx)
#guard !decide (ValidT holding.toCtx x0.toCtx)                             -- dropped without an answer
#guard !decide (ValidT holding.toCtx ({ holding with counter := 1, live := [(0, .answer 8)] } : F).toCtx) -- not held
#guard !decide (ValidT x0.toCtx holding.toCtx)                             -- a transition forges a duty

/-! Engine guard: an ordinary end needs no outstanding execution. -/
#guard decide (NoLive x0.toCtx)
#guard !decide (NoLive x1.toCtx)

/-! Equality of meanings ignores the order of the tables. -/
#guard decide (({ x0 with live := [(0, .call), (1, .call)] } : F).toCtx = ({ x0 with live := [(1, .call), (0, .call)] } : F).toCtx)

end Entelia.ExecChecks
