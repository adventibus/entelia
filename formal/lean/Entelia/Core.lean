module

/-
  entelia core model v2.1 — objects and single-agent semantics.
  Normative text: formal/core.md. This file follows its §2–§10; section numbers below refer to it.
  No axioms are declared: every guarantee is a theorem (Entelia/Properties.lean).
-/

@[expose] public section

namespace Entelia

/-- Execution and event identities (§2, §3). -/
abbrev UUID := Nat

/-- Frame identities (§7). -/
abbrev FrameId := Nat

/-- Callback identities: the restricted effect reference an event carries for answering (§3, §7). -/
abbrev CbId := Nat

/-- Final outcomes (§6). -/
inductive Outcome where
  | ok
  | failed
  | cancelled
  | unknown
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Lifecycle `L = Active + Stopped + Ending + Ended(Outcome)` (§9). `ending o` records the outcome the end will have. -/
inductive Life where
  | active
  | stopped
  | ending (o : Outcome)
  | ended (o : Outcome)
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace Life
/-- Ended, whatever the outcome. -/
def IsEnded : Life → Prop
  | ended _ => True
  | _ => False

instance (l : Life) : Decidable l.IsEnded := by cases l <;> unfold IsEnded <;> infer_instance

/-- The lifecycles in which the engine evaluates the transition (§9: a stopped agent does not compute). -/
def Computes : Life → Prop
  | active => True
  | ending _ => True
  | _ => False

instance (l : Life) : Decidable l.Computes := by cases l <;> unfold Computes <;> infer_instance
end Life

/-- The control events a handler applies (§9). KILL is not an event: it is the engine's privileged operation. -/
inductive Control where
  | stop
  | cont
  | term
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The lifecycle a control moves to, where it applies (§9). -/
def Control.apply : Control → Life → Option Life
  | .stop, .active  => some .stopped
  | .cont, .stopped => some .active
  | .term, .active  => some (.ending .cancelled)
  | .term, .stopped => some (.ending .cancelled)
  | _, _ => none

/-- Event kinds (§3): controls, the completion of an invocation (whose identity is the invocation's), and
    every other event (intermediate results, messages, requests). -/
inductive Kind where
  | control (c : Control)
  | completion
  | message
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Which kinds a handler may dispose of in each lifecycle (§9's table). -/
def Admissible : Life → Kind → Prop
  | .active, _ => True
  | .stopped, .control _ => True
  | .ending _, .control _ => True
  | .ending _, .completion => True
  | _, _ => False

instance (l : Life) (k : Kind) : Decidable (Admissible l k) := by
  cases l <;> cases k <;> unfold Admissible <;> infer_instance

/-- An event (§3). Source and target are the system envelope; at agent model the target is this agent. A completion's `id` is
    the identity of the invocation it completes (`id(Completion_u) = u`). -/
structure Event (Pay : Type) where
  id      : UUID
  kind    : Kind
  cb      : Option CbId
  payload : Pay
  deriving DecidableEq, Repr

/-- The queue (§3): `Q = Event*`. -/
abbrev Queue (Pay : Type) := List (Event Pay)

/-- Handles say which callback, if any, the effect they request answers or hands on (§7): answering
    `Respond(cb, v)` and propagation `Send(parent, e')` with `callback(e') = cb` both discharge `cb`. -/
class Discharge (Hnd : Type) where
  discharges : Hnd → Option CbId

/-- The context `X = I × L × S × D × P × F` (§4), with `P = P_live × P_data` (§6) and `F` a map (§7).
    `ident` is the agent's identity (and parent); `counter` is the identifier counter used to name new executions.
    `held` is the engine-visible part of `D` and `F`: the callbacks with a duty to answer the agent holds (§7). -/
structure Ctx (St Dat Hnd PD Fr : Type) where
  ident   : Nat
  counter : UUID
  life    : Life
  state   : St
  data    : Dat
  live    : UUID → Option Hnd
  pdata   : UUID → Option PD
  frames  : FrameId → Option Fr
  held    : List CbId

section Promises
variable {St Dat Hnd PD Fr : Type}

/-- Derived promise states (§6). -/
def Live  (x : Ctx St Dat Hnd PD Fr) (u : UUID) : Prop := (x.live u).isSome
def Ready (x : Ctx St Dat Hnd PD Fr) (u : UUID) : Prop := x.live u = none ∧ (x.pdata u).isSome
def Absent (x : Ctx St Dat Hnd PD Fr) (u : UUID) : Prop := x.live u = none ∧ x.pdata u = none

/-- The effects a transition requests (§2): the live handles present in `x'` and not in `x`. -/
def requested (x x' : Ctx St Dat Hnd PD Fr) (u : UUID) : Option Hnd :=
  match x.live u with
  | some _ => none
  | none   => x'.live u

/-- No outstanding execution. -/
def NoLive (x : Ctx St Dat Hnd PD Fr) : Prop := ∀ u, x.live u = none

end Promises

/-- `e` was in the handler's snapshot and is not in what it left: the handler disposed of it. -/
def Removed {Pay : Type} (qs q' : Queue Pay) (e : Event Pay) : Prop := e ∈ qs ∧ e ∉ q'

section Validity
variable {St Dat Hnd PD Fr Pay : Type} [Discharge Hnd]

/-- `Valid_T x x'` (§4): what a transition may change. -/
structure ValidT (x x' : Ctx St Dat Hnd PD Fr) : Prop where
  /-- identity never changes -/
  ident    : x'.ident = x.ident
  /-- the identifier counter only advances -/
  counter  : x.counter ≤ x'.counter
  /-- an ended agent never changes -/
  ended    : x.life.IsEnded → x' = x
  /-- a transition may only start ending, by finishing or failing; it never ends -/
  life     : x'.life = x.life ∨ (x.life = Life.active ∧ (x'.life = Life.ending .ok ∨ x'.life = Life.ending .failed))
  /-- live handles are never changed or removed by a transition -/
  liveKeep : ∀ u, (x.live u).isSome → x'.live u = x.live u
  /-- new live handles (requests) are named from the counter range `[counter, counter')` -/
  liveNew  : ∀ u, x.live u = none → (x'.live u).isSome → x.counter ≤ u ∧ u < x'.counter
  /-- the counter advances by exactly the new requests: every identifier of the range is requested -/
  liveExact : ∀ u, x.counter ≤ u → u < x'.counter → (x'.live u).isSome
  /-- a transition never writes an outcome: data may only be removed (consumption of a ready result),
      or initialised for a promise it is creating -/
  pdata    : ∀ u, x'.pdata u ≠ x.pdata u →
               (x'.pdata u = none ∧ x.live u = none) ∨ ((x'.live u).isSome ∧ x.live u = none)
  /-- a transition never takes on a duty it was not given -/
  heldNew  : ∀ c ∈ x'.held, c ∈ x.held
  /-- a duty disappears only when a new request answers or hands it on -/
  heldGone : ∀ c ∈ x.held, c ∉ x'.held →
               ∃ u v, x.live u = none ∧ x'.live u = some v ∧ Discharge.discharges v = some c
  /-- a request answers or hands on only a callback the agent holds (authority) -/
  dischargeHeld : ∀ u v c, x.live u = none → x'.live u = some v → Discharge.discharges v = some c → c ∈ x.held

/-- `Valid_H (q, x) (q', x')` (§4): what a handler may change. -/
structure ValidH (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) (q' : Queue Pay) (x' : Ctx St Dat Hnd PD Fr) : Prop where
  ident    : x'.ident = x.ident
  counter  : x'.counter = x.counter
  ended    : x.life.IsEnded → x' = x ∧ q' = q
  /-- a handler changes the lifecycle only by applying a control event of its snapshot (STOP, CONT, TERM) -/
  life     : x'.life = x.life ∨ ∃ e c, Removed q q' e ∧ e.kind = Kind.control c ∧ c.apply x.life = some x'.life
  /-- a handler disposes only of events its lifecycle admits -/
  admissible : ∀ e, Removed q q' e → Admissible x.life e.kind
  /-- a handler creates no effect: no new live handle -/
  noEffect : ∀ u, x.live u = none → x'.live u = none
  /-- a handler never changes a live handle; it may only retire it -/
  liveKeep : ∀ u, (x'.live u).isSome → x'.live u = x.live u
  /-- a live handle is only retired by completion, which records the final outcome -/
  retire   : ∀ u, (x.live u).isSome → x'.live u = none → (x'.pdata u).isSome
  /-- and only on `u`'s own completion event, from the snapshot -/
  retireOn : ∀ u, (x.live u).isSome → x'.live u = none →
               ∃ e, Removed q q' e ∧ e.kind = Kind.completion ∧ e.id = u
  /-- a handler records data only for live executions; a ready result is never touched -/
  pdata    : ∀ u, x'.pdata u ≠ x.pdata u → (x.live u).isSome
  /-- frames are only created by a handler, never changed or removed -/
  frames   : ∀ f, (x.frames f).isSome → x'.frames f = x.frames f
  /-- a handler never drops a duty -/
  heldKeep : ∀ c ∈ x.held, c ∈ x'.held
  /-- every callback of an event it disposes of becomes a duty the agent holds (accepting is holding) -/
  heldTake : ∀ e c, Removed q q' e → e.cb = some c → c ∈ x'.held
  /-- and a new duty comes only from such an event -/
  heldFrom : ∀ c ∈ x'.held, c ∈ x.held ∨ ∃ e, Removed q q' e ∧ e.cb = some c
  /-- the handler disposes of events of its own snapshot only: nothing inserted or reordered -/
  queue    : q'.Sublist q

end Validity

/-- An agent `T × H × X × Q` (§4), given by its transition and handler. -/
structure Agent (St Dat Hnd PD Fr Pay : Type) where
  t : Ctx St Dat Hnd PD Fr → Ctx St Dat Hnd PD Fr
  h : Queue Pay → Ctx St Dat Hnd PD Fr → Queue Pay × Ctx St Dat Hnd PD Fr

section Steps
variable {St Dat Hnd PD Fr Pay : Type} [Discharge Hnd]

/-- One agent's state: the queue and the context. -/
abbrev AState (St Dat Hnd PD Fr Pay : Type) := Queue Pay × Ctx St Dat Hnd PD Fr

/-- The operations by which an agent changes (§9, §10), each applied only when valid:
    the three of §10 (enqueue, transition, handler on a snapshot `qs`, keeping events `r` that arrived meanwhile),
    and the engine's two lifecycle operations of §9: the ordinary end of an ending agent whose obligations are
    resolved, and KILL. -/
inductive Step (a : Agent St Dat Hnd PD Fr Pay) : AState St Dat Hnd PD Fr Pay → AState St Dat Hnd PD Fr Pay → Prop where
  | enqueue (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) (e : Event Pay) :
      Step a (q, x) (q ++ [e], x)
  | trans (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) :
      x.life.Computes → ValidT x (a.t x) → Step a (q, x) (q, a.t x)
  | handle (qs r : Queue Pay) (x : Ctx St Dat Hnd PD Fr) :
      ValidH qs x (a.h qs x).1 (a.h qs x).2 →
      Step a (qs ++ r, x) ((a.h qs x).1 ++ r, (a.h qs x).2)
  | finish (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) (o : Outcome) :
      x.life = Life.ending o → NoLive x → x.held = [] →
      Step a (q, x) (q, { x with life := Life.ended o })
  | kill (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) :
      ¬ x.life.IsEnded → Step a (q, x) (q, { x with life := Life.ended .cancelled })

/-- Reflexive–transitive closure: reachability. -/
inductive Reach (a : Agent St Dat Hnd PD Fr Pay) : AState St Dat Hnd PD Fr Pay → AState St Dat Hnd PD Fr Pay → Prop where
  | refl (s) : Reach a s s
  | tail {s₁ s₂ s₃} : Reach a s₁ s₂ → Step a s₂ s₃ → Reach a s₁ s₃

/-- Rest (§10): the common fixpoint of `t` and `h`. -/
def Rest (a : Agent St Dat Hnd PD Fr Pay) (s : AState St Dat Hnd PD Fr Pay) : Prop :=
  a.t s.2 = s.2 ∧ a.h s.1 s.2 = s

end Steps

section Engine
variable {St Dat Hnd PD Fr Pay : Type} [Discharge Hnd]

/-- The engine's view of one agent (§10): its state and the evaluation memo, kept in engine space (never in `X`). -/
structure EState (St Dat Hnd PD Fr Pay : Type) where
  q     : Queue Pay
  x     : Ctx St Dat Hnd PD Fr
  memoT : Option (Ctx St Dat Hnd PD Fr)
  memoH : Option (AState St Dat Hnd PD Fr Pay)

/-- When the engine runs the transition: in a lifecycle that computes, on an input it has not evaluated yet. -/
def RunT (s : EState St Dat Hnd PD Fr Pay) : Prop := s.x.life.Computes ∧ s.memoT ≠ some s.x

/-- When the engine runs the handler: for an agent not ended, on a (queue, context) it has not evaluated yet,
    and a non-empty queue. -/
def RunH (s : EState St Dat Hnd PD Fr Pay) : Prop := ¬ s.x.life.IsEnded ∧ s.q ≠ [] ∧ s.memoH ≠ some (s.q, s.x)

/-- Idle: the engine evaluates nothing. -/
def Idle (s : EState St Dat Hnd PD Fr Pay) : Prop := ¬ RunT s ∧ ¬ RunH s

/-- The engine's operations on one agent. Evaluating records the input in the memo; a valid result is committed.
    (Invalid results are refused: the state is unchanged, and the memo prevents re-running on the same input.) -/
inductive EStep (a : Agent St Dat Hnd PD Fr Pay) : EState St Dat Hnd PD Fr Pay → EState St Dat Hnd PD Fr Pay → Prop where
  | enqueue (s : EState St Dat Hnd PD Fr Pay) (e : Event Pay) :
      EStep a s { s with q := s.q ++ [e] }
  | evalT (s : EState St Dat Hnd PD Fr Pay) :
      RunT s → ValidT s.x (a.t s.x) →
      EStep a s { s with x := a.t s.x, memoT := some s.x }
  | refuseT (s : EState St Dat Hnd PD Fr Pay) :
      RunT s → ¬ ValidT s.x (a.t s.x) →
      EStep a s { s with memoT := some s.x }
  | evalH (s : EState St Dat Hnd PD Fr Pay) :
      RunH s → ValidH s.q s.x (a.h s.q s.x).1 (a.h s.q s.x).2 →
      EStep a s { s with q := (a.h s.q s.x).1, x := (a.h s.q s.x).2, memoH := some (s.q, s.x) }
  | refuseH (s : EState St Dat Hnd PD Fr Pay) :
      RunH s → ¬ ValidH s.q s.x (a.h s.q s.x).1 (a.h s.q s.x).2 →
      EStep a s { s with memoH := some (s.q, s.x) }
  | finish (s : EState St Dat Hnd PD Fr Pay) (o : Outcome) :
      s.x.life = Life.ending o → NoLive s.x → s.x.held = [] →
      EStep a s { s with x := { s.x with life := Life.ended o } }
  | kill (s : EState St Dat Hnd PD Fr Pay) :
      ¬ s.x.life.IsEnded → EStep a s { s with x := { s.x with life := Life.ended .cancelled } }

end Engine

end Entelia
