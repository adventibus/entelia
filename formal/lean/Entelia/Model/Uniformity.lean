module

/-
  T3, execution uniformity (core.md §2, §13): agents and native workers keep the same interaction contract.

  An execution's kind is never read by an interaction rule. Relabel every execution's kind by any function `f`
  (`Sys.mapK`): every step maps to a step of the relabelled system (`step_uniform`). The single exception is a native
  worker's own physical end, the one rule about a native's provider; it maps too whenever `f` keeps natives native.
  So every theorem about interactions (T1, T2, authority, causality) holds of agents and natives alike, by the same
  proof.
-/
public import Entelia.Model.Integrity

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type}

def XInfo.mapK (f : XKind → XKind) (i : XInfo) : XInfo := { i with kind := f i.kind }
def Node.mapK (f : XKind → XKind) (nd : Node V) : Node V := { nd with x := nd.x.map (XInfo.mapK f) }

/-- Relabel every execution's kind. -/
def Sys.mapK (f : XKind → XKind) (σ : Sys V) : Sys V := { σ with node := fun p => (σ.node p).map (Node.mapK f) }

namespace Sys
variable (f : XKind → XKind) (σ : Sys V)

theorem mapK_node (p : Principal) : (σ.mapK f).node p = (σ.node p).map (Node.mapK f) := rfl

@[simp] theorem mapK_box (p : Principal) : (σ.mapK f).box p = σ.box p := by
  simp only [Sys.box, Sys.mapK]; cases σ.node p <;> rfl

@[simp] theorem mapK_xi (x : ExecId) : (σ.mapK f).xi x = (σ.xi x).map (XInfo.mapK f) := by
  simp only [Sys.xi, Sys.mapK]; cases h : σ.node (.exec x) with
  | none => rfl
  | some nd => cases nd.x <;> rfl

@[simp] theorem mapK_receives (p : Principal) : (σ.mapK f).receives p = σ.receives p := by
  unfold Sys.receives; rw [mapK_node]
  cases σ.node p with
  | none => rfl
  | some nd => cases hx : nd.x <;> simp [Node.mapK, hx, XInfo.mapK]

@[simp] theorem mapK_active (p : Principal) : (σ.mapK f).active p = σ.active p := by
  unfold Sys.active; rw [mapK_node]
  cases σ.node p with
  | none => rfl
  | some nd => cases hx : nd.x <;> simp [Node.mapK, hx, XInfo.mapK]

@[simp] theorem mapK_computing (p : Principal) : (σ.mapK f).computing p = σ.computing p := by
  unfold Sys.computing; rw [mapK_node]
  cases σ.node p with
  | none => rfl
  | some nd => cases hx : nd.x <;> simp [Node.mapK, hx, XInfo.mapK]

@[simp] theorem mapK_liveAt (p : Principal) (u : IxId) : (σ.mapK f).liveAt p u = σ.liveAt p u := by
  simp only [Sys.liveAt, mapK_box]

@[simp] theorem mapK_can (p t : Principal) (r : Right) : (σ.mapK f).can p t r = σ.can p t r := by
  simp only [Sys.can, mapK_liveAt]; rfl

@[simp] theorem mapK_ctr : (σ.mapK f).ctr = σ.ctr := rfl
@[simp] theorem mapK_evN : (σ.mapK f).evN = σ.evN := rfl
@[simp] theorem mapK_fresh (p : Principal) : (σ.mapK f).fresh p = σ.fresh p := rfl
@[simp] theorem mapK_msgEv (k : Kind) (s : Principal) (a r : Option IxId) (b : Option V) :
    (σ.mapK f).msgEv k s a r b = σ.msgEv k s a r b := rfl

theorem mapK_modBox (p : Principal) (g : Box V → Box V) : (σ.modBox p g).mapK f = (σ.mapK f).modBox p g := by
  unfold Sys.modBox
  cases h : σ.node p with
  | none => simp [mapK_node, h]
  | some nd =>
    rw [mapK_node, h]
    simp only [Option.map_some, Sys.mapK]
    congr 1; funext q
    by_cases e : q = p <;> simp [upd, e, Node.mapK]

theorem mapK_tick (p : Principal) : (σ.tick p).mapK f = (σ.mapK f).tick p := rfl
theorem mapK_tickE : σ.tickE.mapK f = (σ.mapK f).tickE := rfl
theorem mapK_markFin (u : IxId) : (σ.markFin u).mapK f = (σ.mapK f).markFin u := rfl
theorem mapK_recRes (u : IxId) (o : Outcome) (v : Option V) : (σ.recRes u o v).mapK f = (σ.mapK f).recRes u o v := rfl
theorem mapK_enq (t : Principal) (e : Event V) : (σ.enq t e).mapK f = (σ.mapK f).enq t e := mapK_modBox f σ t _
theorem mapK_addOut (p : Principal) (u : IxId) (s : EStat V) : (σ.addOut p u s).mapK f = (σ.mapK f).addOut p u s :=
  mapK_modBox f σ p _

theorem mapK_complete (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    (σ.complete u o s body).mapK f = (σ.mapK f).complete u o s body := by
  unfold Sys.complete; rw [mapK_receives]; split
  · exact mapK_enq f σ _ _
  · rfl

theorem mapK_setNode (q : Principal) (nd : Node V) :
    ({ σ with node := upd σ.node q (some nd) } : Sys V).mapK f =
      { σ.mapK f with node := upd (σ.mapK f).node q (some (nd.mapK f)) } := by
  simp only [Sys.mapK]; congr 1; funext r; by_cases e : r = q <;> simp [upd, e]

end Sys

theorem mapK_inSub (f : XKind → XKind) (σ : Sys V) (b e : ExecId) : (σ.mapK f).inSub b e = σ.inSub b e := by
  simp only [Sys.inSub, Sys.mapK_xi]; cases σ.xi e <;> rfl

theorem mapK_pSub (f : XKind → XKind) (σ : Sys V) (b : ExecId) (p : Principal) :
    (σ.mapK f).pSub b p = σ.pSub b p := by
  cases p <;> simp [Sys.pSub, mapK_inSub]

theorem mapK_sub (f : XKind → XKind) (σ : Sys V) (b : ExecId) : (σ.mapK f).sub b = σ.sub b := by
  simp only [Sys.sub]; congr 1; funext e; exact mapK_inSub f σ b e

theorem mapK_heldSub (f : XKind → XKind) (σ : Sys V) (b : ExecId) : (σ.mapK f).heldSub b = σ.heldSub b := by
  simp only [Sys.heldSub, mapK_sub]; congr 1; funext e
  rw [Sys.mapK_node]; cases σ.node (.exec e) with
  | none => rfl
  | some nd => simp only [Option.map_some, Sys.heldBy, Node.mapK]; cases nd.x <;> rfl

theorem mapK_outSub (f : XKind → XKind) (σ : Sys V) (b : ExecId) : (σ.mapK f).outSub b = σ.outSub b := by
  simp only [Sys.outSub, mapK_sub]; congr 1; funext e
  rw [Sys.mapK_node]; cases σ.node (.exec e) <;> rfl

theorem mapK_fixBox (f : XKind → XKind) (σ : Sys V) (b : ExecId) (o : Outcome) (vb : Option V) :
    (σ.mapK f).fixBox b o vb = σ.fixBox b o vb := by
  funext bx; simp only [Sys.fixBox, mapK_outSub, mapK_heldSub]

theorem mapK_close (f : XKind → XKind) (σ : Sys V) (b : ExecId) (o : Outcome) (vb : Option V) :
    (σ.closeSubtree b o vb).mapK f = (σ.mapK f).closeSubtree b o vb := by
  have hf := mapK_fixBox f σ b o vb
  have ho := mapK_outSub f σ b
  have hh := mapK_heldSub f σ b
  have hp := mapK_pSub f σ b
  have hi := mapK_inSub f σ b
  simp only [Sys.mapK] at hf ho hh hp hi
  simp only [Sys.closeSubtree, Sys.mapK, hf, ho, hh, hp]
  congr 1; funext p
  cases h : σ.node p with
  | none => simp [h]
  | some nd =>
    simp only [h, Option.map_some]
    congr 1
    cases p with
    | user n => simp [Sys.closeNode, Node.mapK, hf]
    | exec x =>
      cases hx : nd.x with
      | none => simp [Sys.closeNode, Node.mapK, hx, hf]
      | some i =>
        simp only [Sys.closeNode, Node.mapK, hx, Option.map_some, hi, hf]
        split <;> simp [XInfo.mapK]

theorem mapK_droppable (f : XKind → XKind) (σ : Sys V) (p : Principal) (e : Event V) :
    Droppable (σ.mapK f) p e ↔ Droppable σ p e := by
  unfold Droppable
  simp only [Sys.mapK_liveAt, Sys.mapK_xi]
  constructor
  · rintro (h | h | ⟨c, x, i, hk, hp, hi, ha⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact Or.inr (Or.inr ⟨c, x, j, hk, hp, hj, ha⟩)
  · rintro (h | h | ⟨c, x, i, hk, hp, hi, ha⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, x, i.mapK f, hk, hp, by rw [hi]; rfl, ha⟩)

/-! ## Every do-function commutes with relabelling -/

namespace Sys
variable (f : XKind → XKind) (σ : Sys V)

theorem mapK_doAsk (p t : Principal) (b : Option V) : (σ.doAsk p t b).mapK f = (σ.mapK f).doAsk p t b := by
  unfold Sys.doAsk; rw [mapK_tick, mapK_tickE, mapK_enq, mapK_addOut]; rfl
theorem mapK_doFail (p : Principal) : (σ.doFail p).mapK f = (σ.mapK f).doFail p := by
  unfold Sys.doFail; rw [mapK_recRes, mapK_tick, mapK_addOut]; rfl
theorem mapK_doSend (p t : Principal) (k : Kind) (b : Option V) :
    (σ.doSend p t k b).mapK f = (σ.mapK f).doSend p t k b := by
  unfold Sys.doSend; rw [mapK_markFin, mapK_tick, mapK_tickE, mapK_enq]; rfl
theorem mapK_doGrant (p q t : Principal) (r : Right) : (σ.doGrant p q t r).mapK f = (σ.mapK f).doGrant p q t r := rfl
theorem mapK_doForward (p : Principal) (u : IxId) (t : Principal) :
    (σ.doForward p u t).mapK f = (σ.mapK f).doForward p u t := by
  unfold Sys.doForward; rw [mapK_markFin, mapK_tick, mapK_tickE, mapK_enq, mapK_modBox]; rfl
theorem mapK_doForwardQ (p : Principal) (e : Event V) (t : Principal) :
    (σ.doForwardQ p e t).mapK f = (σ.mapK f).doForwardQ p e t := by
  unfold Sys.doForwardQ; rw [mapK_markFin, mapK_tick, mapK_tickE, mapK_enq, mapK_modBox]; rfl
theorem mapK_doResolve (p : Principal) (u : IxId) (o : Outcome) (b : Option V) :
    (σ.doResolve p u o b).mapK f = (σ.mapK f).doResolve p u o b := by
  unfold Sys.doResolve; rw [mapK_recRes, mapK_markFin, mapK_tick, mapK_complete, mapK_modBox]; rfl
theorem mapK_doResolveQ (p : Principal) (e : Event V) (u : IxId) (o : Outcome) :
    (σ.doResolveQ p e u o).mapK f = (σ.mapK f).doResolveQ p e u o := by
  unfold Sys.doResolveQ; rw [mapK_recRes, mapK_markFin, mapK_tick, mapK_complete, mapK_modBox]; rfl
theorem mapK_doWithdraw (p q : Principal) (u : IxId) :
    (σ.doWithdraw p q u).mapK f = (σ.mapK f).doWithdraw p q u := by
  unfold Sys.doWithdraw; rw [mapK_recRes, mapK_markFin, mapK_tick, mapK_complete, mapK_modBox]; rfl
theorem mapK_doWithdrawQ (p q : Principal) (u : IxId) :
    (σ.doWithdrawQ p q u).mapK f = (σ.mapK f).doWithdrawQ p q u := by
  unfold Sys.doWithdrawQ; rw [mapK_recRes, mapK_markFin, mapK_tick, mapK_complete, mapK_modBox]; rfl
theorem mapK_doEmit (p : Principal) (u : IxId) (b : Option V) : (σ.doEmit p u b).mapK f = (σ.mapK f).doEmit p u b := by
  unfold Sys.doEmit; rw [mapK_markFin, mapK_tick, mapK_tickE, mapK_enq]; rfl
theorem mapK_doAdmit (p : Principal) (e : Event V) : (σ.doAdmit p e).mapK f = (σ.mapK f).doAdmit p e :=
  mapK_modBox f σ p _
theorem mapK_doIgnore (p : Principal) (e : Event V) : (σ.doIgnore p e).mapK f = (σ.mapK f).doIgnore p e :=
  mapK_modBox f σ p _
theorem mapK_doReflect (p : Principal) (e : Event V) (u : IxId) (o : Outcome) :
    (σ.doReflect p e u o).mapK f = (σ.mapK f).doReflect p e u o := mapK_modBox f σ p _
theorem mapK_doObserve (p : Principal) (e : Event V) (u : IxId) :
    (σ.doObserve p e u).mapK f = (σ.mapK f).doObserve p e u := mapK_modBox f σ p _
theorem mapK_doConsume (p : Principal) (u : IxId) : (σ.doConsume p u).mapK f = (σ.mapK f).doConsume p u := by
  unfold Sys.doConsume; rw [mapK_markFin, mapK_modBox]

theorem mapK_doControl (x : ExecId) (nd : Node V) (i : XInfo) (e : Event V) (l : Life) :
    (σ.doControl x nd i e l).mapK f = (σ.mapK f).doControl x (nd.mapK f) (i.mapK f) e l := by
  unfold Sys.doControl; rw [mapK_setNode]; rfl

theorem mapK_doBeginEnd (x : ExecId) (nd : Node V) (i : XInfo) (o : Outcome) :
    (σ.doBeginEnd x nd i o).mapK f = (σ.mapK f).doBeginEnd x (nd.mapK f) (i.mapK f) o := by
  unfold Sys.doBeginEnd; rw [mapK_setNode]; rfl

theorem mapK_doFinish (x : ExecId) (i : XInfo) (o : Outcome) (v : Option V) :
    (σ.doFinish x i o v).mapK f = (σ.mapK f).doFinish x (i.mapK f) o v := by
  unfold Sys.doFinish; dsimp only; rw [mapK_recRes, mapK_complete, mapK_setNode]; rfl

theorem mapK_doSpawn (p : Principal) (k : XKind) (a : Option V) :
    (σ.doSpawn p k a).mapK f = (σ.mapK f).doSpawn p (f k) a := by
  unfold Sys.doSpawn; dsimp only
  simp only [mapK_fresh]
  rw [← mapK_addOut, ← mapK_tick]
  generalize (σ.addOut p (σ.fresh p) (.live none)).tick p = σ1
  simp only [Sys.mapK]
  congr 1; funext q
  by_cases e : q = .exec (p.child (σ.fresh p).n) <;> simp [upd, e, Node.mapK, XInfo.mapK]

end Sys

/-- **T3, execution uniformity.** Relabelling every execution's kind maps every step to a step, except a native
    worker's own end, which maps whenever natives stay native. No interaction rule reads an execution's kind. -/
theorem step_uniform (f : XKind → XKind) {σ σ' : Sys V} (hs : Step σ σ') :
    Step (σ.mapK f) (σ'.mapK f) ∨
      ((∃ x i o vb, σ.xi x = some i ∧ i.kind = .native ∧ i.life.isEnded = false ∧ σ' = σ.closeSubtree x o vb) ∧
        (f .native = .native → Step (σ.mapK f) (σ'.mapK f))) := by
  have nd_map : ∀ {x : ExecId} {nd : Node V}, σ.node (.exec x) = some nd → (σ.mapK f).node (.exec x) = some (nd.mapK f) :=
    fun h => by rw [Sys.mapK_node, h]; rfl
  have nx_map : ∀ {nd : Node V} {i : XInfo}, nd.x = some i → (nd.mapK f).x = some (i.mapK f) :=
    fun h => by simp [Node.mapK, h]
  cases hs with
  | join n hn =>
    left
    have := Sys.mapK_setNode f σ (.user n) ⟨Box.empty, none⟩
    simp only [Node.mapK, Option.map_none] at this
    rw [this]; exact Step.join _ n (by rw [Sys.mapK_node, hn]; rfl)
  | spawn p k a hp => left; rw [Sys.mapK_doSpawn]; exact Step.spawn _ p (f k) a (by simpa using hp)
  | ask p t b hp hc ht => left; rw [Sys.mapK_doAsk]; exact Step.ask _ p t b (by simpa) (by simpa) (by simpa)
  | askFail p t hp hc ht => left; rw [Sys.mapK_doFail]; exact Step.askFail _ p t (by simpa) (by simpa) (by simpa)
  | send p t k b r hk hp hc ht =>
    left; rw [Sys.mapK_doSend]; exact Step.send _ p t k b r hk (by simpa) (by simpa) (by simpa)
  | sendFail p t r hp hc ht => left; rw [Sys.mapK_doFail]; exact Step.sendFail _ p t r (by simpa) (by simpa) (by simpa)
  | grant p q t r hp hc => left; rw [Sys.mapK_doGrant]; exact Step.grant _ p q t r (by simpa) (by simpa)
  | forward p u t b hp hb hu hc ht =>
    left; rw [Sys.mapK_doForward]; exact Step.forward _ p u t b (by simpa) (by simpa) hu (by simpa) (by simpa)
  | forwardFail p u t b hp hb hu hc ht =>
    left; rw [Sys.mapK_doFail]; exact Step.forwardFail _ p u t b (by simpa) (by simpa) hu (by simpa) (by simpa)
  | forwardQ p e u t b hp hb he hk hr hc ht =>
    left; rw [Sys.mapK_doForwardQ]; exact Step.forwardQ _ p e u t b (by simpa) (by simpa) he hk hr (by simpa) (by simpa)
  | resolve p u o b' b hp hb hu => left; rw [Sys.mapK_doResolve]; exact Step.resolve _ p u o b' b (by simpa) (by simpa) hu
  | resolveQ p e u o b hp hb he hk hr =>
    left; rw [Sys.mapK_doResolveQ]; exact Step.resolveQ _ p e u o b (by simpa) (by simpa) he hk hr
  | withdraw p q u b hp ho hq hb hu =>
    left; rw [Sys.mapK_doWithdraw]; exact Step.withdraw _ p q u b (by simpa) ho (by simpa) (by simpa) hu
  | withdrawQ p q e u b hp ho hq hb he hk hr =>
    left; rw [Sys.mapK_doWithdrawQ]; exact Step.withdrawQ _ p q e u b (by simpa) ho (by simpa) (by simpa) he hk hr
  | emit p u b' b hp hb hu ht =>
    left; rw [Sys.mapK_doEmit]
    refine Step.emit _ p u b' b (by simpa) (by simpa) ?_ (by simpa)
    rcases hu with hu | ⟨x, i, hx, hi, ho, hc⟩
    · exact Or.inl hu
    · exact Or.inr ⟨x, i.mapK f, hx, by simp [hi], ho, hc⟩
  | admit p e b hp hb he hk => left; rw [Sys.mapK_doAdmit]; exact Step.admit _ p e b (by simpa) (by simpa) he hk
  | ignore p e b hp hb he hd =>
    left; rw [Sys.mapK_doIgnore]; exact Step.ignore _ p e b (by simpa) (by simpa) he ((mapK_droppable f σ p e).mpr hd)
  | reflect p e u o b hp hb he hk ha hl =>
    left; rw [Sys.mapK_doReflect]; exact Step.reflect _ p e u o b (by simpa) (by simpa) he hk ha (by simpa)
  | observe p e u b hp hb he hk ha hl =>
    left; rw [Sys.mapK_doObserve]; exact Step.observe _ p e u b (by simpa) (by simpa) he hk ha (by simpa)
  | consume p u o v b hp hb hx => left; rw [Sys.mapK_doConsume]; exact Step.consume _ p u o v b (by simpa) (by simpa) hx
  | control x nd i e c l hn hi he hk hl =>
    left; rw [Sys.mapK_doControl]; exact Step.control _ x _ _ e c l (nd_map hn) (nx_map hi) he hk hl
  | beginEnd x nd i o hn hi hl =>
    left; rw [Sys.mapK_doBeginEnd]; exact Step.beginEnd _ x _ _ o (nd_map hn) (nx_map hi) hl
  | finish x nd i o vF hn hi hl hpo hpi hq =>
    left; rw [Sys.mapK_doFinish]; exact Step.finish _ x _ _ o vF (nd_map hn) (nx_map hi) hl hpo hpi hq
  | kill p b hp hc hb => left; rw [mapK_close]; exact Step.kill _ p b (by simpa) (by simpa) (by simpa)
  | nativeEnd x i o vF hx hk he =>
    right
    refine ⟨⟨x, i, o, vF, hx, hk, he, rfl⟩, fun hf => ?_⟩
    rw [mapK_close]
    exact Step.nativeEnd _ x (i.mapK f) o vF (by simp [hx]) (by simp [XInfo.mapK, hk, hf]) he

/-- Every rule except a native's own end is kind-blind: relabelling kinds keeps the step. -/
theorem reach_uniform (f : XKind → XKind) (hf : f .native = .native) {σ σ' : Sys V} (hr : Reach σ σ') :
    Reach (σ.mapK f) (σ'.mapK f) := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih =>
    rcases step_uniform f hs with h | ⟨-, h⟩
    · exact Reach.tail ih h
    · exact Reach.tail ih (h hf)

end Entelia.Model
