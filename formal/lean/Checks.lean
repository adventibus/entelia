/- Executable checks of the finite decisions; `#guard` fails the build. Not a module, so `#guard` can evaluate the kernel. -/
import Entelia.Exec

namespace Entelia.ExecChecks
open Entelia

abbrev F := FCtx Nat Unit Nat Nat Unit

def x0 : F := { ident := 0, counter := 0, life := .active, state := 0, data := (), live := [], pdata := [], frames := [] }
/-- a request at the counter: valid -/
def x1 : F := { x0 with counter := 1, live := [(0, 7)] }
/-- a request outside the counter range: invalid (`liveNew`) -/
def x1bad : F := { x0 with counter := 1, live := [(1, 7)] }
/-- completion of 0 with outcome 5: valid for a handler -/
def x2 : F := { x1 with live := [], pdata := [(0, 5)] }
/-- an outcome for an execution that is not live: invalid for a handler (`pdata`) -/
def x2bad : F := { x1 with pdata := [(2, 5)] }
/-- consumption of the ready result: valid for a transition -/
def x3 : F := { x2 with pdata := [] }

#guard decide (ValidT x0.toCtx x1.toCtx)
#guard !decide (ValidT x0.toCtx x1bad.toCtx)
#guard decide (ValidH ([] : Queue Nat) x1.toCtx [] x2.toCtx)
#guard !decide (ValidH ([] : Queue Nat) x1.toCtx [] x2bad.toCtx)
#guard !decide (ValidT x1.toCtx x2.toCtx)      -- a transition never completes an execution
#guard decide (ValidT x2.toCtx x3.toCtx)
#guard !decide (ValidH ([] : Queue Nat) x2.toCtx [] x3.toCtx) -- a handler never consumes a ready result
#guard !decide (ValidH ([] : Queue Nat) x1.toCtx [⟨0, 1⟩] x2.toCtx) -- nothing inserted into the queue
-- the same context in a different list order means the same `Ctx`
#guard decide ((({ x0 with live := [(0, 1), (1, 2)] } : F)).toCtx = ({ x0 with live := [(1, 2), (0, 1)] } : F).toCtx)

end Entelia.ExecChecks
