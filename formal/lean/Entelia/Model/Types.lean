module

/-
  The execution model of formal/core.md v2.4 (§2–§7): identities, principals, events, refs, boxes, execution records
  and the system state Σ. Every principal — agent, native worker or user — has the same box: an input queue, the
  EventRefs it must settle (`pin`) and the EffectRefs of what it requested (`pout`).

  Identity (STATUS.md §3.2): an interaction is `(owner, n)` with `n` the owner's counter; the execution an interaction
  creates is named by it, so identities are unique, the parent is computed, and a subtree is a path prefix. The
  creation EventRef of an execution is the interaction that created it; its location is the flag `holdsOwn`.
-/

@[expose] public section

namespace Entelia.Model

/-- An execution's identity: its root user and the path of interaction numbers from that user. -/
structure ExecId where
  user : Nat
  path : List Nat
  deriving DecidableEq, Repr

/-- `Principal = User ⊔ Execution` (core.md §2). -/
inductive Principal where
  | user (n : Nat)
  | exec (e : ExecId)
  deriving DecidableEq, Repr

/-- An interaction: the requester and its counter value. The EffectRef of an interaction is always at its owner. -/
structure IxId where
  owner : Principal
  n     : Nat
  deriving DecidableEq, Repr

/-- The execution created by interaction `(p, n)`. -/
def Principal.child : Principal → Nat → ExecId
  | .user m, n => ⟨m, [n]⟩
  | .exec e, n => ⟨e.user, e.path ++ [n]⟩

/-- The parent of an execution, computed from its identity. -/
def ExecId.parent (e : ExecId) : Principal :=
  if e.path.length ≤ 1 then .user e.user else .exec ⟨e.user, e.path.dropLast⟩

/-- The interaction that created an execution: its creation EventRef. -/
def ExecId.creation (e : ExecId) : IxId := ⟨e.parent, e.path.getLastD 0⟩

inductive Outcome where
  | ok
  | failed
  | cancelled
  | rejected
  deriving DecidableEq, Repr

inductive Control where
  | stop
  | cont
  | term
  deriving DecidableEq, Repr

/-- `L = Active + Stopped + Ending(Outcome) + Ended(Outcome)` (core.md §6). -/
inductive Life where
  | active
  | stopped
  | ending (o : Outcome)
  | ended (o : Outcome)
  deriving DecidableEq, Repr

def Life.isEnded : Life → Bool
  | .ended _ => true
  | _ => false

/-- The lifecycle a control moves to, where it applies (core.md §6). -/
def Control.apply : Control → Life → Option Life
  | .stop, .active  => some .stopped
  | .cont, .stopped => some .active
  | .term, .active  => some (.ending .cancelled)
  | .term, .stopped => some (.ending .cancelled)
  | _, _ => none

/-- Event identity: messages are numbered by the engine; a completion is identified by its interaction (an
    interaction has at most one completion). -/
inductive EvId where
  | msg (n : Nat)
  | comp (u : IxId)
  deriving DecidableEq, Repr

inductive Kind where
  | message
  | control (c : Control)
  | observation
  | completion (o : Outcome)
  deriving DecidableEq, Repr

/-- `Event = Envelope × Payload × Option(EventRef)` (core.md §3). -/
structure Event (V : Type) where
  id     : EvId
  kind   : Kind
  sender : Principal
  about  : Option IxId
  ref    : Option IxId
  body   : Option V
  deriving DecidableEq, Repr

/-- The state of an EffectRef: live (with the data observed so far), or ready with its outcome. -/
inductive EStat (V : Type) where
  | live (data : Option V)
  | ready (o : Outcome) (v : Option V)
  deriving DecidableEq, Repr

def EStat.isLive {V : Type} : EStat V → Bool
  | .live _ => true
  | _ => false

def EStat.isReady {V : Type} : EStat V → Bool
  | .ready _ _ => true
  | _ => false

/-- A principal's box: its input queue, the EventRefs it holds (`P_in`) and its EffectRefs (`P_out`). -/
structure Box (V : Type) where
  inbox : List (Event V)
  pin   : List IxId
  pout  : List (IxId × EStat V)
  deriving DecidableEq, Repr

def Box.empty {V : Type} : Box V := ⟨[], [], []⟩

inductive XKind where
  | agent
  | native
  deriving DecidableEq, Repr

/-- What an execution adds to a principal: its kind, lifecycle, and whether it still holds its creation EventRef. -/
structure XInfo where
  kind     : XKind
  life     : Life
  holdsOwn : Bool
  deriving DecidableEq, Repr

/-- A principal in the system: its box, and for an execution its `XInfo` (a user has none). -/
structure Node (V : Type) where
  box : Box V
  x   : Option XInfo
  deriving DecidableEq, Repr

inductive Right where
  | msg
  | ctl
  deriving DecidableEq, Repr

/-- The system state Σ (core.md §7): every principal's node, the executions created so far, the interaction
    counters, the message counter, SendRef grants, and the ghost record of finished interactions (`z(u)`, a proof
    device that changes no behaviour). -/
structure Sys (V : Type) where
  node   : Principal → Option (Node V)
  execs  : List ExecId
  ctr    : Principal → Nat
  evN    : Nat
  grants : List (Principal × Principal × Right)
  fin    : List IxId
  /-- ghost: the resolution of each resolved interaction — its outcome and value (a proof device) -/
  res    : IxId → Option (Outcome × Option V)
  /-- the committed intent of each execution: what it was created to do (for a native execution, the operation and
      arguments dispatched to the outside world) -/
  intent : ExecId → Option V

/-- Function update. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) (h : x ≠ a) :
    upd f a b x = f x := by simp [upd, h]

/-- The initial system: nothing exists. -/
def Sys.init {V : Type} : Sys V :=
  { node := fun _ => none, execs := [], ctr := fun _ => 0, evN := 0, grants := [], fin := [], res := fun _ => none,
    intent := fun _ => none }

end Entelia.Model
