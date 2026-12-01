module

/-
  entelia core model v2.1 — K0 objects and K1 single-agent semantics.
  Normative text: formal/core.md. This file follows its §4–§10; section numbers below refer to it.
  No axioms are declared: every guarantee is a theorem (Entelia/Properties.lean).
-/

@[expose] public section

namespace Entelia

/-- Execution and event identities (§2, §3). -/
abbrev UUID := Nat

/-- Frame identities (§7). -/
abbrev FrameId := Nat

/-- Lifecycle (§9). -/
inductive Life where
  | active
  | stopped
  | ending
  | ended
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- An event (§3). Source, target and callback are carried in the payload at this layer (K1). -/
structure Event (Pay : Type) where
  id      : UUID
  payload : Pay
  deriving DecidableEq, Repr

/-- The queue (§3): `Q = Event*`. -/
abbrev Queue (Pay : Type) := List (Event Pay)

/-- The context `X = I × L × S × D × P × F` (§4), with `P = P_live × P_data` (§6) and `F` a map (§7).
    `ident` is the agent's identity (and parent); `counter` is the identifier counter used to name new executions. -/
structure Ctx (St Dat Hnd PD Fr : Type) where
  ident   : Nat
  counter : UUID
  life    : Life
  state   : St
  data    : Dat
  live    : UUID → Option Hnd
  pdata   : UUID → Option PD
  frames  : FrameId → Option Fr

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

end Promises

section Validity
variable {St Dat Hnd PD Fr Pay : Type}

/-- `Valid_T x x'` (§4): what a transition may change. -/
structure ValidT (x x' : Ctx St Dat Hnd PD Fr) : Prop where
  /-- identity never changes -/
  ident    : x'.ident = x.ident
  /-- the identifier counter only advances -/
  counter  : x.counter ≤ x'.counter
  /-- an ended agent never changes -/
  ended    : x.life = Life.ended → x' = x
  /-- a transition may only start ending, and never ends -/
  life     : x'.life = x.life ∨ (x.life = Life.active ∧ x'.life = Life.ending)
  /-- live handles are never changed or removed by a transition -/
  liveKeep : ∀ u, (x.live u).isSome → x'.live u = x.live u
  /-- new live handles (requests) are named from the counter range `[counter, counter')` -/
  liveNew  : ∀ u, x.live u = none → (x'.live u).isSome → x.counter ≤ u ∧ u < x'.counter
  /-- a transition never writes an outcome: data may only be removed (consumption of a ready result),
      or initialised for a promise it is creating -/
  pdata    : ∀ u, x'.pdata u ≠ x.pdata u →
               (x'.pdata u = none ∧ x.live u = none) ∨ ((x'.live u).isSome ∧ x.live u = none)

/-- `Valid_H (q, x) (q', x')` (§4): what a handler may change. -/
structure ValidH (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) (q' : Queue Pay) (x' : Ctx St Dat Hnd PD Fr) : Prop where
  ident    : x'.ident = x.ident
  counter  : x'.counter = x.counter
  ended    : x.life = Life.ended → x' = x ∧ q' = q
  /-- a handler never ends an agent (ending is the engine's) -/
  noEnd    : x'.life = Life.ended → x.life = Life.ended
  /-- a handler creates no effect: no new live handle -/
  noEffect : ∀ u, x.live u = none → x'.live u = none
  /-- a handler never changes a live handle; it may only retire it -/
  liveKeep : ∀ u, (x'.live u).isSome → x'.live u = x.live u
  /-- a live handle is only retired by completion, which records the final outcome -/
  retire   : ∀ u, (x.live u).isSome → x'.live u = none → (x'.pdata u).isSome
  /-- a handler records data only for live executions; a ready result is never touched -/
  pdata    : ∀ u, x'.pdata u ≠ x.pdata u → (x.live u).isSome
  /-- frames are only created by a handler, never changed or removed -/
  frames   : ∀ f, (x.frames f).isSome → x'.frames f = x.frames f
  /-- the handler disposes of events of its own snapshot only: nothing inserted or reordered -/
  queue    : q'.Sublist q

end Validity

/-- An agent `T × H × X × Q` (§4), given by its transition and handler. -/
structure Agent (St Dat Hnd PD Fr Pay : Type) where
  t : Ctx St Dat Hnd PD Fr → Ctx St Dat Hnd PD Fr
  h : Queue Pay → Ctx St Dat Hnd PD Fr → Queue Pay × Ctx St Dat Hnd PD Fr

section Steps
variable {St Dat Hnd PD Fr Pay : Type}

/-- One agent's state: the queue and the context. -/
abbrev AState (St Dat Hnd PD Fr Pay : Type) := Queue Pay × Ctx St Dat Hnd PD Fr

/-- The three operations by which an agent changes (§10), each applied only when valid.
    `handle` runs the handler on a snapshot `qs`; events `r` that arrived meanwhile are kept by the commit. -/
inductive Step (a : Agent St Dat Hnd PD Fr Pay) : AState St Dat Hnd PD Fr Pay → AState St Dat Hnd PD Fr Pay → Prop where
  | enqueue (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) (e : Event Pay) :
      Step a (q, x) (q ++ [e], x)
  | trans (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) :
      ValidT x (a.t x) → Step a (q, x) (q, a.t x)
  | handle (qs r : Queue Pay) (x : Ctx St Dat Hnd PD Fr) :
      ValidH qs x (a.h qs x).1 (a.h qs x).2 →
      Step a (qs ++ r, x) ((a.h qs x).1 ++ r, (a.h qs x).2)

/-- Reflexive–transitive closure: reachability. -/
inductive Reach (a : Agent St Dat Hnd PD Fr Pay) : AState St Dat Hnd PD Fr Pay → AState St Dat Hnd PD Fr Pay → Prop where
  | refl (s) : Reach a s s
  | tail {s₁ s₂ s₃} : Reach a s₁ s₂ → Step a s₂ s₃ → Reach a s₁ s₃

/-- Rest (§10): the common fixpoint of `t` and `h`. -/
def Rest (a : Agent St Dat Hnd PD Fr Pay) (s : AState St Dat Hnd PD Fr Pay) : Prop :=
  a.t s.2 = s.2 ∧ a.h s.1 s.2 = s

end Steps

section Engine
variable {St Dat Hnd PD Fr Pay : Type}

/-- The engine's view of one agent (§10): its state and the evaluation memo, kept in engine space (never in `X`). -/
structure EState (St Dat Hnd PD Fr Pay : Type) where
  q     : Queue Pay
  x     : Ctx St Dat Hnd PD Fr
  memoT : Option (Ctx St Dat Hnd PD Fr)
  memoH : Option (AState St Dat Hnd PD Fr Pay)

/-- When the engine runs the transition: only on an input it has not evaluated yet. -/
def RunT (s : EState St Dat Hnd PD Fr Pay) : Prop := s.memoT ≠ some s.x

/-- When the engine runs the handler: only on a (queue, context) it has not evaluated yet, and a non-empty queue. -/
def RunH (s : EState St Dat Hnd PD Fr Pay) : Prop := s.q ≠ [] ∧ s.memoH ≠ some (s.q, s.x)

/-- Idle: the engine runs nothing. -/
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

end Engine

end Entelia
