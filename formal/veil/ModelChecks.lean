module

public import Veil
public import Entelia
public meta import Entelia

/-!
# Veil model checks over the Entelia kernel

The Veil state is the kernel's finite context `Entelia.FCtx` (lists instead of functions, so it is hashable).
Every step runs a concrete `Entelia.Agent`'s `t` or `h` on its meaning `FCtx.toCtx` (the kernel functions
themselves, not a re-encoding) and reads the result back over the bounded UUID domain.

With `drop = 0` (the engine as specified) a result is committed only if the kernel's own decision
`decide (ValidT ..)` / `decide (ValidH ..)` accepts it — proved equal to the kernel's `ValidT` / `ValidH`
(`Entelia.validT_iff`, `Entelia.validH_iff`). With `drop = k > 0` the engine is mutated: it uses a copy of the
validity clauses with clause `k` removed, and must produce a counterexample when that clause is load-bearing.
-/

@[expose] public section

namespace EnteliaVeil
open Entelia

/-- Bounded UUID domain of the instance. -/
def N : Nat := 3

abbrev SCtx := FCtx Nat Unit Nat Nat Unit
abbrev C := Ctx Nat Unit Nat Nat Unit

def look := @lookup Nat

/-- Handles answer no callback in this instance. -/
instance : Discharge Nat := ⟨fun _ => none⟩

def init : SCtx :=
  { ident := 0, counter := 0, life := .active, state := 0, data := (), live := [], pdata := [], frames := [],
    held := [] }

def readBack (f : Nat → Option Nat) : List (Nat × Nat) :=
  (List.range N).filterMap fun u => (f u).map (u, ·)

def fromCtx (x : C) : SCtx :=
  { ident := x.ident, counter := x.counter, life := x.life, state := x.state, data := x.data,
    live := readBack x.live, pdata := readBack x.pdata, frames := [], held := x.held }

/-- A concrete agent written against the kernel types.
    `t`: consume every ready result; while fewer than 2 effects were requested, request one more at `counter`.
    `h`: take the first event; if it names a live execution, complete it with outcome 1.
    `bug` plants one agent bug (0 = none):
    1. `h` records an outcome even for an execution that is not live (stray event);
    2. `t` names its request outside the counter range (`counter + 1`);
    3. `t` rewrites the handle of a live execution once it stops requesting. -/
def agent (bug : Nat) : Agent Nat Unit Nat Nat Unit Nat where
  t x :=
    let pd := fun u => if x.live u = none then none else x.pdata u
    if x.state < 2 then
      let at_ := if bug = 2 then x.counter + 1 else x.counter
      { x with state := x.state + 1, counter := x.counter + 1, pdata := pd,
               live := fun u => if u = at_ then some 0 else x.live u }
    else if bug = 3 then
      { x with pdata := pd, live := fun u => (x.live u).map fun _ => 9 }
    else { x with pdata := pd }
  h q x :=
    match q with
    | [] => ([], x)
    | e :: rest =>
      let u := e.payload
      if (x.live u).isSome || bug = 1 then
        (rest, { x with live := fun v => if v = u then none else x.live v,
                        pdata := fun v => if v = u then some 1 else x.pdata v })
      else (rest, x)

/-- Mutated engine guard: a copy of `ValidT`'s clauses over the UUID domain, with clause `k` skipped when
    `drop = k`: 1 counter, 2 liveKeep, 3 liveNew, 4 pdata. Used only for `drop > 0`. -/
def validTDrop (drop : Nat) (x x' : C) : Bool :=
  (drop == 1 || decide (x.counter ≤ x'.counter)) &&
  (List.range N).all fun u =>
    (drop == 2 || if (x.live u).isSome then x'.live u == x.live u else true) &&
    (drop == 3 || if x.live u == none && (x'.live u).isSome then decide (x.counter ≤ u) && decide (u < x'.counter) else true) &&
    (drop == 4 || if x'.pdata u != x.pdata u then
        (x'.pdata u == none && x.live u == none) || ((x'.live u).isSome && x.live u == none)
     else true)

/-- Mutated engine guard for `ValidH`: 5 counter, 6 noEffect, 7 liveKeep, 8 retire, 9 pdata. -/
def validHDrop (drop : Nat) (x x' : C) : Bool :=
  (drop == 5 || x'.counter == x.counter) &&
  (List.range N).all fun u =>
    (drop == 6 || if x.live u == none then x'.live u == none else true) &&
    (drop == 7 || if (x'.live u).isSome then x'.live u == x.live u else true) &&
    (drop == 8 || if (x.live u).isSome && x'.live u == none then (x'.pdata u).isSome else true) &&
    (drop == 9 || if x'.pdata u != x.pdata u then (x.live u).isSome else true)

/-- What one transition consumed: ready results present before and gone after. -/
def consumedBy (s s' : SCtx) : List Nat :=
  (List.range N).filter fun u =>
    (look s.pdata u).isSome && (look s'.pdata u).isNone && (look s.live u).isNone

/-- One engine step of the transition: the kernel's `t`, committed only if valid; `none` when refused. -/
def stepT (drop bug : Nat) (s : SCtx) : Option SCtx :=
  let s' := fromCtx ((agent bug).t s.toCtx)
  let ok := if drop = 0 then decide (ValidT s.toCtx s'.toCtx) else validTDrop drop s.toCtx s'.toCtx
  if ok then some s' else none

/-- One engine step of the handler on the queue snapshot; `none` when refused. -/
def stepH (drop bug : Nat) (s : SCtx) (q : List Nat) : Option (SCtx × List Nat) :=
  -- each delivered event is the completion of the execution it names (`id(Completion_u) = u`)
  let q₀ := q.map fun p => ({ id := p, kind := .completion, cb := none, payload := p } : Event Nat)
  let r := (agent bug).h q₀ s.toCtx
  let s' := fromCtx r.2
  let ok := if drop = 0 then decide (ValidH q₀ s.toCtx r.1 s'.toCtx) else validHDrop drop s.toCtx s'.toCtx
  if ok then some (s', r.1.map (·.payload)) else none

end EnteliaVeil

end

open EnteliaVeil

veil module AgentCheck

immutable individual drop : Nat
immutable individual bug : Nat

individual ctx : SCtx
individual queue : List Nat
-- ghost: executions whose result was consumed
individual consumed : List Nat

#gen_state

after_init {
  ctx := init
  queue := []
  consumed := []
}

-- the environment delivers an event naming execution `u` (completions, or stray events)
action deliver (u : Fin 3) {
  require queue.length < 2
  queue := queue ++ [u.val]
}

action trans {
  let r := stepT drop bug ctx
  require r.isSome
  let s' := r.getD default
  consumed := consumed ++ consumedBy ctx s'
  ctx := s'
}

action handle {
  require queue ≠ []
  let r := stepH drop bug ctx queue
  require r.isSome
  let p := r.getD (default, [])
  ctx := p.1
  queue := p.2
}

-- requested executions are named from the counter range
safety [requested_in_range] ∀ p ∈ ctx.live, p.1 < ctx.counter
-- NoResurrection: a consumed execution never becomes live or ready again
-- handles are never changed while live (the correct agent only issues handle 0)
safety [handle_stable] ∀ p ∈ ctx.live, p.2 = 0
safety [no_resurrection] ∀ u ∈ consumed, look ctx.live u = none ∧ look ctx.pdata u = none

#gen_spec

/--
info: ✅ No violation (explored 169 states)
-/
#guard_msgs in
#model_check interpreted {} { drop := 0, bug := 0 }
/--
info: ✅ No violation (explored 169 states)
-/
#guard_msgs in
#model_check interpreted {} { drop := 0, bug := 1 }
/--
info: ✅ No violation (explored 13 states)
-/
#guard_msgs in
#model_check interpreted {} { drop := 0, bug := 2 }
/--
info: ✅ No violation (explored 130 states)
-/
#guard_msgs in
#model_check interpreted {} { drop := 0, bug := 3 }
/--
error: ❌ Violation: safety_failure (violates: no_resurrection)
  Theory:
    drop = 9
    bug = 1
  State 0 (via init):
    ctx = { ident := 0, counter := 0, life := Entelia.Life.active, state := 0, data := (), live := [], pdata := [], frames := [], held := [] }
    queue = []
    consumed = []
  State 1 (via deliver(u=0)):
    ctx = { ident := 0, counter := 0, life := Entelia.Life.active, state := 0, data := (), live := [], pdata := [], frames := [], held := [] }
    queue = [0]
    consumed = []
  State 2 (via handle):
    ctx = { ident := 0, counter := 0, life := Entelia.Life.active, state := 0, data := (), live := [], pdata := [(0, 1)], frames := [], held := [] }
    queue = []
    consumed = []
  State 3 (via trans):
    ctx = { ident := 0, counter := 1, life := Entelia.Life.active, state := 1, data := (), live := [(0, 0)], pdata := [], frames := [], held := [] }
    queue = []
    consumed = [0]
-/
#guard_msgs in
#model_check interpreted {} { drop := 9, bug := 1 }
/--
info: ✅ No violation (explored 169 states)
-/
#guard_msgs in
#model_check interpreted {} { drop := 8, bug := 1 }
/--
error: ❌ Violation: safety_failure (violates: requested_in_range)
  Theory:
    drop = 3
    bug = 2
  State 0 (via init):
    ctx = { ident := 0, counter := 0, life := Entelia.Life.active, state := 0, data := (), live := [], pdata := [], frames := [], held := [] }
    queue = []
    consumed = []
  State 1 (via trans):
    ctx = { ident := 0, counter := 1, life := Entelia.Life.active, state := 1, data := (), live := [(1, 0)], pdata := [], frames := [], held := [] }
    queue = []
    consumed = []
-/
#guard_msgs in
#model_check interpreted {} { drop := 3, bug := 2 }
/--
info: ✅ No violation (explored 13 states)
-/
#guard_msgs in
#model_check interpreted {} { drop := 4, bug := 2 }
/--
error: ❌ Violation: safety_failure (violates: handle_stable)
  Theory:
    drop = 2
    bug = 3
  State 0 (via init):
    ctx = { ident := 0, counter := 0, life := Entelia.Life.active, state := 0, data := (), live := [], pdata := [], frames := [], held := [] }
    queue = []
    consumed = []
  State 1 (via trans):
    ctx = { ident := 0, counter := 1, life := Entelia.Life.active, state := 1, data := (), live := [(0, 0)], pdata := [], frames := [], held := [] }
    queue = []
    consumed = []
  State 2 (via trans):
    ctx = { ident := 0, counter := 2, life := Entelia.Life.active, state := 2, data := (), live := [(0, 0), (1, 0)], pdata := [], frames := [], held := [] }
    queue = []
    consumed = []
  State 3 (via trans):
    ctx = { ident := 0, counter := 2, life := Entelia.Life.active, state := 2, data := (), live := [(0, 9), (1, 9)], pdata := [], frames := [], held := [] }
    queue = []
    consumed = []
-/
#guard_msgs in
#model_check interpreted {} { drop := 2, bug := 3 }
/--
info: ✅ No violation (explored 130 states)
-/
#guard_msgs in
#model_check interpreted {} { drop := 3, bug := 3 }

end AgentCheck
