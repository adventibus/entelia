module

/-
  How each engine primitive changes the parts of Σ the invariants read: boxes, execution info, counters, the ghost
  `fin`. These rewrite lemmas let every rule's proof compute the new state's boxes from the old one.
-/
public import Entelia.Model.Semantics

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type}

namespace Sys
variable (σ : Sys V)

@[simp] theorem box_modBox (p q : Principal) (f : Box V → Box V) :
    (σ.modBox p f).box q = if q = p then (σ.box p).map f else σ.box q := by
  unfold modBox box
  cases h : σ.node p with
  | none => by_cases e : q = p <;> simp [e, h]
  | some nd => by_cases e : q = p <;> simp [e, h, upd]

@[simp] theorem xi_modBox (p : Principal) (f : Box V → Box V) (x : ExecId) : (σ.modBox p f).xi x = σ.xi x := by
  unfold modBox xi
  cases h : σ.node p with
  | none => rfl
  | some nd => by_cases e : Principal.exec x = p <;> simp [upd, e, h] <;> subst e <;> simp [h]

theorem node_modBox_isSome (p q : Principal) (f : Box V → Box V) :
    ((σ.modBox p f).node q).isSome = (σ.node q).isSome := by
  unfold modBox
  cases h : σ.node p with
  | none => rfl
  | some nd => by_cases e : q = p <;> simp [upd, e, h] <;> subst e <;> simp [h]

@[simp] theorem node_tick (p : Principal) : (σ.tick p).node = σ.node := rfl
@[simp] theorem node_tickE : σ.tickE.node = σ.node := rfl
@[simp] theorem node_markFin (u : IxId) : (σ.markFin u).node = σ.node := rfl
@[simp] theorem box_tick (p : Principal) : (σ.tick p).box = σ.box := rfl
@[simp] theorem box_tickE : σ.tickE.box = σ.box := rfl
@[simp] theorem box_markFin (u : IxId) : (σ.markFin u).box = σ.box := rfl
@[simp] theorem xi_tick (p : Principal) : (σ.tick p).xi = σ.xi := rfl
@[simp] theorem xi_tickE : σ.tickE.xi = σ.xi := rfl
@[simp] theorem xi_markFin (u : IxId) : (σ.markFin u).xi = σ.xi := rfl
@[simp] theorem ctr_tick (p : Principal) : (σ.tick p).ctr = upd σ.ctr p (σ.ctr p + 1) := rfl
@[simp] theorem ctr_tickE : σ.tickE.ctr = σ.ctr := rfl
@[simp] theorem ctr_markFin (u : IxId) : (σ.markFin u).ctr = σ.ctr := rfl
@[simp] theorem ctr_modBox (p : Principal) (f : Box V → Box V) : (σ.modBox p f).ctr = σ.ctr := by
  unfold modBox; split <;> rfl
@[simp] theorem fin_tick (p : Principal) : (σ.tick p).fin = σ.fin := rfl
@[simp] theorem fin_tickE : σ.tickE.fin = σ.fin := rfl
@[simp] theorem fin_markFin (u : IxId) : (σ.markFin u).fin = σ.fin ++ [u] := rfl
@[simp] theorem fin_modBox (p : Principal) (f : Box V → Box V) : (σ.modBox p f).fin = σ.fin := by
  unfold modBox; split <;> rfl
@[simp] theorem evN_tick (p : Principal) : (σ.tick p).evN = σ.evN := rfl
@[simp] theorem evN_tickE : σ.tickE.evN = σ.evN + 1 := rfl
@[simp] theorem evN_markFin (u : IxId) : (σ.markFin u).evN = σ.evN := rfl
@[simp] theorem evN_modBox (p : Principal) (f : Box V → Box V) : (σ.modBox p f).evN = σ.evN := by
  unfold modBox; split <;> rfl
@[simp] theorem execs_tick (p : Principal) : (σ.tick p).execs = σ.execs := rfl
@[simp] theorem execs_tickE : σ.tickE.execs = σ.execs := rfl
@[simp] theorem execs_markFin (u : IxId) : (σ.markFin u).execs = σ.execs := rfl
@[simp] theorem execs_modBox (p : Principal) (f : Box V → Box V) : (σ.modBox p f).execs = σ.execs := by
  unfold modBox; split <;> rfl
@[simp] theorem grants_tick (p : Principal) : (σ.tick p).grants = σ.grants := rfl
@[simp] theorem grants_tickE : σ.tickE.grants = σ.grants := rfl
@[simp] theorem grants_markFin (u : IxId) : (σ.markFin u).grants = σ.grants := rfl
@[simp] theorem grants_modBox (p : Principal) (f : Box V → Box V) : (σ.modBox p f).grants = σ.grants := by
  unfold modBox; split <;> rfl

theorem enq_eq (t : Principal) (e : Event V) : σ.enq t e = σ.modBox t (fun b => { b with inbox := b.inbox ++ [e] }) :=
  rfl
theorem addOut_eq (p : Principal) (u : IxId) (s : PStat V) :
    σ.addOut p u s = σ.modBox p (fun b => { b with pout := b.pout ++ [(u, s)] }) := rfl

/-- Receiving depends only on nodes' existence and execution info. -/
theorem receives_eq (p : Principal) :
    σ.receives p = (match σ.node p with
      | some nd => (match nd.x with
        | some i => !i.life.isEnded
        | none => true)
      | none => false) := rfl

theorem node_x_modBox (p q : Principal) (f : Box V → Box V) :
    ((σ.modBox p f).node q).map (·.x) = (σ.node q).map (·.x) := by
  unfold modBox
  cases h : σ.node p with
  | none => rfl
  | some nd => by_cases e : q = p <;> simp [upd, e, h] <;> subst e <;> simp [h]

@[simp] theorem receives_modBox (p q : Principal) (f : Box V → Box V) :
    (σ.modBox p f).receives q = σ.receives q := by
  have := σ.node_x_modBox p q f
  unfold receives
  cases h1 : (σ.modBox p f).node q <;> cases h2 : σ.node q <;> simp_all

@[simp] theorem active_modBox (p q : Principal) (f : Box V → Box V) :
    (σ.modBox p f).active q = σ.active q := by
  have := σ.node_x_modBox p q f
  unfold active
  cases h1 : (σ.modBox p f).node q <;> cases h2 : σ.node q <;> simp_all

@[simp] theorem computing_modBox (p q : Principal) (f : Box V → Box V) :
    (σ.modBox p f).computing q = σ.computing q := by
  have := σ.node_x_modBox p q f
  unfold computing
  cases h1 : (σ.modBox p f).node q <;> cases h2 : σ.node q <;> simp_all

@[simp] theorem receives_tick (p q : Principal) : (σ.tick p).receives q = σ.receives q := rfl
@[simp] theorem receives_tickE (q : Principal) : σ.tickE.receives q = σ.receives q := rfl
@[simp] theorem receives_markFin (u : IxId) (q : Principal) : (σ.markFin u).receives q = σ.receives q := rfl

@[simp] theorem node_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).node = σ.node := rfl
@[simp] theorem box_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).box = σ.box := rfl
@[simp] theorem xi_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).xi = σ.xi := rfl
@[simp] theorem ctr_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).ctr = σ.ctr := rfl
@[simp] theorem fin_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).fin = σ.fin := rfl
@[simp] theorem evN_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).evN = σ.evN := rfl
@[simp] theorem execs_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).execs = σ.execs := rfl
@[simp] theorem grants_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).grants = σ.grants := rfl
@[simp] theorem receives_recRes (u : IxId) (o : Outcome) (v : Option V) (q : Principal) :
    (σ.recRes u o v).receives q = σ.receives q := rfl
@[simp] theorem res_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).res = upd σ.res u (some (o, v)) :=
  rfl

end Sys

end Entelia.Model
