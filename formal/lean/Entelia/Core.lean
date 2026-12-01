module

/-
  entelia core model v2.2 — objects and single-agent semantics.
  Normative text: formal/core.md. This file follows its §2–§10; section numbers below refer to it.
  No axioms are declared: every guarantee is a theorem (Entelia/Properties.lean).
-/

@[expose] public section

namespace Entelia

/-- Execution identities local to an agent: the invocations it names from its counter (§2). -/
abbrev UUID := Nat

/-- Frame identities (§7). -/
abbrev FrameId := Nat

/-- Final outcomes (§6). -/
inductive Outcome where
  | ok
  | failed
  | cancelled
  | unknown
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Lifecycle `L = Active + Stopped + Ending(Outcome) + Ended(Outcome)` (§9). -/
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

/-- Ending, whatever the outcome. -/
def IsEnding : Life → Prop
  | ending _ => True
  | _ => False

instance (l : Life) : Decidable l.IsEnding := by cases l <;> unfold IsEnding <;> infer_instance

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

/-- Event kinds (§3): controls, the completion of an invocation, and every other event. -/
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

/-- An event (§3), as the receiving agent sees it. `id` is the event's unique identity; `about` is the invocation of the
    receiver it concerns (a completion is about the invocation it completes; an intermediate result is about the
    invocation it reports on); `replyTo` is the execution an answer must be sent to, if any (§7). Source and target are
    the system's envelope, in the payload. -/
structure Event (R Pay : Type) where
  id      : Nat
  kind    : Kind
  about   : Option UUID
  replyTo : Option R
  payload : Pay
  deriving DecidableEq, Repr

/-- The queue (§3): `Q = Event*`. -/
abbrev Queue (R Pay : Type) := List (Event R Pay)

/-- The identities of a queue's events. -/
def Queue.ids {R Pay : Type} (q : Queue R Pay) : List Nat := q.map Event.id

/-- The contract of a requested effect, read from its handle (§2, §7): which reply reference, if any, it discharges — a
    send to the reference (the answer, `Callback(r, v) = Send(r, v)`) or a send to the parent carrying it (propagation) —
    and whether a successful result is kept for the transition to observe. A send completes when its event is enqueued
    at the target, and keeps no successful result: its promise goes `Live → ∅`; a failure is kept. -/
class Discharge (Hnd : Type) (R : outParam Type) where
  discharges : Hnd → Option R
  keepsOk : Hnd → Bool

/-- What the engine records for a promise from an event's payload — the observation of the event — and whether the
    payload reports success (§6). -/
class Observe (Pay : Type) (PD : outParam Type) where
  obs : Pay → PD
  ok : Pay → Bool

/-- The data a completion leaves for a promise with handle `v` (§6): its observed outcome, except a successful outcome
    of an effect that keeps none, which leaves the promise absent. -/
def completionData {Hnd R Pay PD : Type} [Discharge Hnd R] [Observe Pay PD] (v : Hnd) (p : Pay) : Option PD :=
  if Discharge.keepsOk (R := R) v = false ∧ Observe.ok (PD := PD) p = true then none else some (Observe.obs p)

/-- The context `X = I × L × S × D × P × F` (§4), with `P = P_live × P_data` (§6) and `F` a map (§7).
    `held` is the engine-visible part of `D` and `F`: the reply references the agent has a duty to answer (§7). -/
structure Ctx (R St Dat Hnd PD Fr : Type) where
  ident   : Nat
  counter : UUID
  life    : Life
  state   : St
  data    : Dat
  live    : UUID → Option Hnd
  pdata   : UUID → Option PD
  frames  : FrameId → Option Fr
  held    : List R

section Promises
variable {R St Dat Hnd PD Fr : Type}

/-- Derived promise states (§6). -/
def Live  (x : Ctx R St Dat Hnd PD Fr) (u : UUID) : Prop := (x.live u).isSome
def Ready (x : Ctx R St Dat Hnd PD Fr) (u : UUID) : Prop := x.live u = none ∧ (x.pdata u).isSome
def Absent (x : Ctx R St Dat Hnd PD Fr) (u : UUID) : Prop := x.live u = none ∧ x.pdata u = none

/-- The effects a transition requests (§2): the live handles present in `x'` and not in `x`. -/
def requested (x x' : Ctx R St Dat Hnd PD Fr) (u : UUID) : Option Hnd :=
  match x.live u with
  | some _ => none
  | none   => x'.live u

/-- No outstanding execution. -/
def NoLive (x : Ctx R St Dat Hnd PD Fr) : Prop := ∀ u, x.live u = none

end Promises

/-- The queue without the event of identity `i`. -/
def Queue.drop {R Pay : Type} (q : Queue R Pay) (i : Nat) : Queue R Pay := q.filter (fun e => e.id != i)

/-- `e` was in the handler's snapshot and its identity is not in what it left: the handler disposed of it (§3:
    consuming an event is consuming its identity). -/
def Removed {R Pay : Type} (qs q' : Queue R Pay) (e : Event R Pay) : Prop := e ∈ qs ∧ e.id ∉ q'.ids

section Validity
variable {R St Dat Hnd PD Fr Pay : Type} [Discharge Hnd R] [Observe Pay PD]

/-- `Valid_T x x'` (§4): what a transition may change. -/
structure ValidT (x x' : Ctx R St Dat Hnd PD Fr) : Prop where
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
  /-- a duty disappears only when a new request answers or forwards it -/
  heldGone : ∀ c ∈ x.held, c ∉ x'.held →
               ∃ u v, x.live u = none ∧ x'.live u = some v ∧ Discharge.discharges v = some c
  /-- a request discharges only a duty the agent holds (authority) ... -/
  dischargeHeld : ∀ u v c, x.live u = none → x'.live u = some v → Discharge.discharges v = some c → c ∈ x.held
  /-- ... and gives it up: after discharging, the agent no longer holds it -/
  dischargeDrop : ∀ u v c, x.live u = none → x'.live u = some v → Discharge.discharges v = some c → c ∉ x'.held
  /-- one duty is discharged by one request only -/
  dischargeOnce : ∀ u u' v v' c, x.live u = none → x'.live u = some v → Discharge.discharges v = some c →
                    x.live u' = none → x'.live u' = some v' → Discharge.discharges v' = some c → u = u'

/-- `Valid_H (q, x) (q', x')` (§4): what a handler may change, given its snapshot `q`. -/
structure ValidH (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) (q' : Queue R Pay) (x' : Ctx R St Dat Hnd PD Fr) :
    Prop where
  ident    : x'.ident = x.ident
  counter  : x'.counter = x.counter
  ended    : x.life.IsEnded → x' = x ∧ q' = q
  /-- a handler changes the lifecycle only by applying a control event of its snapshot (STOP, CONT, TERM) -/
  life     : x'.life = x.life ∨ ∃ e c, Removed q q' e ∧ e.kind = Kind.control c ∧ c.apply x.life = some x'.life
  /-- a handler disposes only of events its lifecycle admits -/
  admissible : ∀ e, Removed q q' e → Admissible x.life e.kind
  /-- a handler that disposes of no event changes nothing (no input, no change) -/
  quiet    : (∀ e, ¬ Removed q q' e) → x' = x
  /-- a handler creates no effect: no new live handle -/
  noEffect : ∀ u, x.live u = none → x'.live u = none
  /-- a handler never changes a live handle; it may only retire it -/
  liveKeep : ∀ u, (x'.live u).isSome → x'.live u = x.live u
  /-- observation integrity, completion: a live promise is retired exactly when its completion is consumed -/
  retire   : ∀ u, (x.live u).isSome →
               (x'.live u = none ↔ ∃ e, Removed q q' e ∧ e.kind = Kind.completion ∧ e.about = some u)
  /-- observation integrity, result: retiring records exactly what the completion leaves — its observed outcome, or
      nothing for a successful effect that keeps no result -/
  retireData : ∀ u v e, x.live u = some v → Removed q q' e → e.kind = Kind.completion → e.about = some u →
                 x'.pdata u = completionData (R := R) v e.payload
  /-- an intermediate event about a live execution may update its data, to the event's observation; nothing else
      changes a promise's data, and a ready result is never touched -/
  pdata    : ∀ u, x'.pdata u ≠ x.pdata u → (x.live u).isSome ∧
               ∃ e, Removed q q' e ∧ e.about = some u ∧
                 (x'.pdata u = some (Observe.obs e.payload) ∨ e.kind = Kind.completion)
  /-- frames are only created by a handler, never changed or removed -/
  frames   : ∀ f, (x.frames f).isSome → x'.frames f = x.frames f
  /-- a handler never drops a duty -/
  heldKeep : ∀ c ∈ x.held, c ∈ x'.held
  /-- the reply reference of every event it disposes of becomes a duty the agent holds (accepting is holding) -/
  heldTake : ∀ e c, Removed q q' e → e.replyTo = some c → c ∈ x'.held
  /-- and a new duty comes only from such an event -/
  heldFrom : ∀ c ∈ x'.held, c ∈ x.held ∨ ∃ e, Removed q q' e ∧ e.replyTo = some c
  /-- the handler disposes of events of its own snapshot only: nothing inserted or reordered -/
  queue    : q'.Sublist q

end Validity

/-- An agent `T × H × X × Q` (§4), given by its transition and handler. -/
structure Agent (R St Dat Hnd PD Fr Pay : Type) where
  t : Ctx R St Dat Hnd PD Fr → Ctx R St Dat Hnd PD Fr
  h : Queue R Pay → Ctx R St Dat Hnd PD Fr → Queue R Pay × Ctx R St Dat Hnd PD Fr

/-- No duty is queued: no event of the queue carries a reply reference. -/
def NoQueuedDuty {R Pay : Type} (q : Queue R Pay) : Prop := ∀ e ∈ q, e.replyTo = none

section Steps
variable {R St Dat Hnd PD Fr Pay : Type} [Discharge Hnd R] [Observe Pay PD]

/-- One agent's state: the queue and the context. -/
abbrev AState (R St Dat Hnd PD Fr Pay : Type) := Queue R Pay × Ctx R St Dat Hnd PD Fr

/-- The operations by which an agent changes (§9, §10), each applied only when valid: arrival, the transition, the
    handler on a snapshot `qs` (keeping events `r` that arrived meanwhile), the orderly end — no live execution, no
    duty held or queued — KILL, and the engine's refusal of a duty queued at an ending or ended agent, which it may
    no longer take (§9). -/
inductive Step (a : Agent R St Dat Hnd PD Fr Pay) :
    AState R St Dat Hnd PD Fr Pay → AState R St Dat Hnd PD Fr Pay → Prop where
  | enqueue (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) (e : Event R Pay) :
      Step a (q, x) (q ++ [e], x)
  | trans (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) :
      x.life.Computes → ValidT x (a.t x) → Step a (q, x) (q, a.t x)
  | handle (qs r : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) :
      ValidH qs x (a.h qs x).1 (a.h qs x).2 →
      Step a (qs ++ r, x) ((a.h qs x).1 ++ r, (a.h qs x).2)
  | finish (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) (o : Outcome) :
      x.life = Life.ending o → NoLive x → x.held = [] → NoQueuedDuty q →
      Step a (q, x) (q, { x with life := Life.ended o })
  | kill (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) :
      ¬ x.life.IsEnded → Step a (q, x) (q, { x with life := Life.ended .cancelled })
  | refuse (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) (e : Event R Pay) :
      (x.life.IsEnding ∨ x.life.IsEnded) → e ∈ q → e.replyTo.isSome → Step a (q, x) (q.drop e.id, x)

/-- Reflexive–transitive closure: reachability. -/
inductive Reach (a : Agent R St Dat Hnd PD Fr Pay) :
    AState R St Dat Hnd PD Fr Pay → AState R St Dat Hnd PD Fr Pay → Prop where
  | refl (s) : Reach a s s
  | tail {s₁ s₂ s₃} : Reach a s₁ s₂ → Step a s₂ s₃ → Reach a s₁ s₃

/-- Rest (§10): the common fixpoint of `t` and `h`. -/
def Rest (a : Agent R St Dat Hnd PD Fr Pay) (s : AState R St Dat Hnd PD Fr Pay) : Prop :=
  a.t s.2 = s.2 ∧ a.h s.1 s.2 = s

end Steps

section Engine
variable {R St Dat Hnd PD Fr Pay : Type} [Discharge Hnd R] [Observe Pay PD]

open Classical in
/-- The valid-applied transition (§10): `t` where its result is valid, the identity otherwise. -/
noncomputable def tbar (a : Agent R St Dat Hnd PD Fr Pay) (x : Ctx R St Dat Hnd PD Fr) : Ctx R St Dat Hnd PD Fr :=
  if ValidT x (a.t x) then a.t x else x

open Classical in
/-- The valid-applied handler (§10). -/
noncomputable def hbar (a : Agent R St Dat Hnd PD Fr Pay) (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) :
    AState R St Dat Hnd PD Fr Pay :=
  if ValidH q x (a.h q x).1 (a.h q x).2 then a.h q x else (q, x)

/-- The engine's view of one agent (§10): its state, the evaluation memo — the inputs on which an evaluation produced
    no valid change — and whose turn it is when both functions are ready (`turnH`: the handler's). Kept in engine space,
    never in `X`. -/
structure EState (R St Dat Hnd PD Fr Pay : Type) where
  q     : Queue R Pay
  x     : Ctx R St Dat Hnd PD Fr
  memoT : Option (Ctx R St Dat Hnd PD Fr)
  memoH : Option (AState R St Dat Hnd PD Fr Pay)
  turnH : Bool

/-- The transition is ready: the agent computes and its context is not known to be a fixpoint of `tbar`. -/
def RunT (s : EState R St Dat Hnd PD Fr Pay) : Prop := s.x.life.Computes ∧ s.memoT ≠ some s.x

/-- The handler is ready: the agent has not ended, there is an event, and the queue and context are not known to be
    a fixpoint of `hbar`. -/
def RunH (s : EState R St Dat Hnd PD Fr Pay) : Prop := ¬ s.x.life.IsEnded ∧ s.q ≠ [] ∧ s.memoH ≠ some (s.q, s.x)

/-- Idle: the engine evaluates nothing. -/
def Idle (s : EState R St Dat Hnd PD Fr Pay) : Prop := ¬ RunT s ∧ ¬ RunH s

/-- One evaluation of the transition (§10): when it is ready and it is its turn or the handler is not ready. A valid
    change is committed and clears the memo; no valid change (refused, or the input itself) is recorded in the memo.
    Either way the turn passes to the handler. -/
inductive TEval (a : Agent R St Dat Hnd PD Fr Pay) :
    EState R St Dat Hnd PD Fr Pay → EState R St Dat Hnd PD Fr Pay → Prop where
  | commit (s : EState R St Dat Hnd PD Fr Pay) :
      RunT s → (s.turnH = false ∨ ¬ RunH s) → ValidT s.x (a.t s.x) → a.t s.x ≠ s.x →
      TEval a s { s with x := a.t s.x, memoT := none, memoH := none, turnH := true }
  | still (s : EState R St Dat Hnd PD Fr Pay) :
      RunT s → (s.turnH = false ∨ ¬ RunH s) → (¬ ValidT s.x (a.t s.x) ∨ a.t s.x = s.x) →
      TEval a s { s with memoT := some s.x, turnH := true }

/-- One evaluation of the handler (§10), symmetrically; the turn passes to the transition. -/
inductive HEval (a : Agent R St Dat Hnd PD Fr Pay) :
    EState R St Dat Hnd PD Fr Pay → EState R St Dat Hnd PD Fr Pay → Prop where
  | commit (s : EState R St Dat Hnd PD Fr Pay) :
      RunH s → (s.turnH = true ∨ ¬ RunT s) → ValidH s.q s.x (a.h s.q s.x).1 (a.h s.q s.x).2 →
      a.h s.q s.x ≠ (s.q, s.x) →
      HEval a s { s with q := (a.h s.q s.x).1, x := (a.h s.q s.x).2, memoT := none, memoH := none, turnH := false }
  | still (s : EState R St Dat Hnd PD Fr Pay) :
      RunH s → (s.turnH = true ∨ ¬ RunT s) →
      (¬ ValidH s.q s.x (a.h s.q s.x).1 (a.h s.q s.x).2 ∨ a.h s.q s.x = (s.q, s.x)) →
      HEval a s { s with memoH := some (s.q, s.x), turnH := false }

/-- The engine's operations on one agent (§10): arrival, an evaluation of the transition or of the handler, the orderly
    end, and KILL. -/
inductive EStep (a : Agent R St Dat Hnd PD Fr Pay) :
    EState R St Dat Hnd PD Fr Pay → EState R St Dat Hnd PD Fr Pay → Prop where
  | enqueue (s : EState R St Dat Hnd PD Fr Pay) (e : Event R Pay) :
      EStep a s { s with q := s.q ++ [e] }
  | evalT {s s' : EState R St Dat Hnd PD Fr Pay} : TEval a s s' → EStep a s s'
  | evalH {s s' : EState R St Dat Hnd PD Fr Pay} : HEval a s s' → EStep a s s'
  | finish (s : EState R St Dat Hnd PD Fr Pay) (o : Outcome) :
      s.x.life = Life.ending o → NoLive s.x → s.x.held = [] → NoQueuedDuty s.q →
      EStep a s { s with x := { s.x with life := Life.ended o }, memoT := none, memoH := none }
  | kill (s : EState R St Dat Hnd PD Fr Pay) :
      ¬ s.x.life.IsEnded →
      EStep a s { s with x := { s.x with life := Life.ended .cancelled }, memoT := none, memoH := none }

end Engine

end Entelia
