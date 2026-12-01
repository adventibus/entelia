module

/-
  Who takes a step (core.md §8 "no bypass", §9).

  Every execution step is one of:
  * an **actor step** (`ActorStep p`): principal `p` acts on its own behalf — it requests an effect, settles or moves an
    EventRef it holds, consumes a result, begins its end, or kills a subtree it controls. For an agent, these come only
    from its transition `t` (Agent.lean); for a user or a native worker, from its own calls;
  * an **intake** (`admit`): a principal takes a business event in. For an agent, only through its handler;
  * a **protocol step** (`ProtoStep`): one of the engine's fixed rules — a principal joins, a completion or an
    observation is reflected, a control is applied, an event that carries nothing is dropped, an execution with
    nothing open finishes, a native execution ends.

  Frame lemmas: an actor step changes only its actor's counter, never adds to any `P_in`, and keeps every Ready result
  except the one its actor consumes and those of executions it ends; a protocol step changes no counter and adds to no
  `P_in`.
-/
public import Entelia.Model.Safety

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type} {σ σ' : Sys V}

/-- A step principal `p` takes on its own behalf (its guards are those of the execution rules). -/
inductive ActorStep (p : Principal) : Sys V → Sys V → Prop where
  | spawn (σ : Sys V) (k : XKind) (a : Option V) : σ.active p = true → ActorStep p σ (σ.doSpawn p k a)
  | ask (σ : Sys V) (t : Principal) (body : Option V) :
      σ.active p = true → σ.can p t .msg = true → σ.receives t = true → ActorStep p σ (σ.doAsk p t body)
  | askFail (σ : Sys V) (t : Principal) :
      σ.active p = true → σ.can p t .msg = true → σ.receives t = false → ActorStep p σ (σ.doFail p)
  | send (σ : Sys V) (t : Principal) (k : Kind) (body : Option V) (r : Right) :
      (k = .message ∧ r = .msg ∨ ∃ c, k = .control c ∧ r = .ctl) →
      σ.active p = true → σ.can p t r = true → σ.receives t = true → ActorStep p σ (σ.doSend p t k body)
  | sendFail (σ : Sys V) (t : Principal) (r : Right) :
      σ.active p = true → σ.can p t r = true → σ.receives t = false → ActorStep p σ (σ.doFail p)
  | grant (σ : Sys V) (q t : Principal) (r : Right) :
      σ.receives p = true → σ.can p t r = true → ActorStep p σ (σ.doGrant p q t r)
  | forward (σ : Sys V) (u : IxId) (t : Principal) (b : Box V) :
      σ.receives p = true → σ.box p = some b → u ∈ b.pin → σ.can p t .msg = true → σ.receives t = true →
      ActorStep p σ (σ.doForward p u t)
  | forwardFail (σ : Sys V) (u : IxId) (t : Principal) (b : Box V) :
      σ.receives p = true → σ.box p = some b → u ∈ b.pin → σ.can p t .msg = true → σ.receives t = false →
      ActorStep p σ (σ.doFail p)
  | forwardQ (σ : Sys V) (e : Event V) (u : IxId) (t : Principal) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .message → e.ref = some u →
      σ.can p t .msg = true → σ.receives t = true → ActorStep p σ (σ.doForwardQ p e t)
  | resolve (σ : Sys V) (u : IxId) (o : Outcome) (body : Option V) (b : Box V) :
      σ.receives p = true → σ.box p = some b → u ∈ b.pin → ActorStep p σ (σ.doResolve p u o body)
  | resolveQ (σ : Sys V) (e : Event V) (u : IxId) (o : Outcome) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .message → e.ref = some u →
      ActorStep p σ (σ.doResolveQ p e u o)
  | withdraw (σ : Sys V) (q : Principal) (u : IxId) (b : Box V) :
      σ.receives p = true → u.owner = p → σ.receives q = true → σ.box q = some b → u ∈ b.pin →
      ActorStep p σ (σ.doWithdraw p q u)
  | withdrawQ (σ : Sys V) (q : Principal) (e : Event V) (u : IxId) (b : Box V) :
      σ.receives p = true → u.owner = p → σ.receives q = true → σ.box q = some b → e ∈ b.inbox →
      e.kind = .message → e.ref = some u → ActorStep p σ (σ.doWithdrawQ p q u)
  | emit (σ : Sys V) (u : IxId) (body : Option V) (b : Box V) :
      σ.receives p = true → σ.box p = some b →
      (u ∈ b.pin ∨ ∃ x i, p = .exec x ∧ σ.xi x = some i ∧ i.holdsOwn = true ∧ x.creation = u) →
      σ.receives u.owner = true → ActorStep p σ (σ.doEmit p u body)
  | consume (σ : Sys V) (u : IxId) (o : Outcome) (v : Option V) (b : Box V) :
      σ.computing p = true → σ.box p = some b → (u, .ready o v) ∈ b.pout → ActorStep p σ (σ.doConsume p u)
  | beginEnd (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (o : Outcome) :
      p = .exec x → σ.node (.exec x) = some nd → nd.x = some i → i.life = .active →
      ActorStep p σ (σ.doBeginEnd x nd i o)
  | kill (σ : Sys V) (b : ExecId) :
      σ.receives p = true → σ.can p (.exec b) .ctl = true → σ.receives (.exec b) = true →
      ActorStep p σ (σ.closeSubtree b .cancelled none)

/-- The engine's fixed protocol rules. A business message is dropped here only at a principal that is not an agent; an
    agent's messages go through its handler or the engine's default (Agent.lean). -/
inductive ProtoStep (agent : ExecId → Prop) (endOk : ExecId → Option V → Prop) : Sys V → Sys V → Prop where
  | join (σ : Sys V) (n : Nat) :
      σ.node (.user n) = none → ProtoStep agent endOk σ { σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) }
  | reflect (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .completion o → e.about = some u →
      σ.liveAt p u = true → ProtoStep agent endOk σ (σ.doReflect p e u o)
  | observe (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → e.kind = .observation → e.about = some u →
      σ.liveAt p u = true → ProtoStep agent endOk σ (σ.doObserve p e u)
  | ignore (σ : Sys V) (p : Principal) (e : Event V) (b : Box V) :
      σ.receives p = true → σ.box p = some b → e ∈ b.inbox → Droppable σ p e →
      (e.kind ≠ .message ∨ ∀ x, p = .exec x → ¬ agent x) → ProtoStep agent endOk σ (σ.doIgnore p e)
  | control (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (e : Event V) (c : Control) (l : Life) :
      σ.node (.exec x) = some nd → nd.x = some i → e ∈ nd.box.inbox → e.kind = .control c →
      c.apply i.life = some l → ProtoStep agent endOk σ (σ.doControl x nd i e l)
  | finish (σ : Sys V) (x : ExecId) (nd : Node V) (i : XInfo) (o : Outcome) (v : Option V) :
      σ.node (.exec x) = some nd → nd.x = some i → i.life = .ending o → nd.box.pout = [] → nd.box.pin = [] →
      (∀ e ∈ nd.box.inbox, e.ref = none) → endOk x v → ProtoStep agent endOk σ (σ.doFinish x i o v)
  | nativeEnd (σ : Sys V) (x : ExecId) (i : XInfo) (o : Outcome) (v : Option V) :
      σ.xi x = some i → i.kind = .native → i.life.isEnded = false → ProtoStep agent endOk σ (σ.closeSubtree x o v)

theorem ActorStep.step {p : Principal} (h : ActorStep p σ σ') : Step σ σ' := by
  cases h with
  | spawn k a hp => exact Step.spawn σ p k a hp
  | ask t body h1 h2 h3 => exact Step.ask σ p t body h1 h2 h3
  | askFail t h1 h2 h3 => exact Step.askFail σ p t h1 h2 h3
  | send t k body r h0 h1 h2 h3 => exact Step.send σ p t k body r h0 h1 h2 h3
  | sendFail t r h1 h2 h3 => exact Step.sendFail σ p t r h1 h2 h3
  | grant q t r h1 h2 => exact Step.grant σ p q t r h1 h2
  | forward u t b h1 h2 h3 h4 h5 => exact Step.forward σ p u t b h1 h2 h3 h4 h5
  | forwardFail u t b h1 h2 h3 h4 h5 => exact Step.forwardFail σ p u t b h1 h2 h3 h4 h5
  | forwardQ e u t b h1 h2 h3 h4 h5 h6 h7 => exact Step.forwardQ σ p e u t b h1 h2 h3 h4 h5 h6 h7
  | resolve u o body b h1 h2 h3 => exact Step.resolve σ p u o body b h1 h2 h3
  | resolveQ e u o b h1 h2 h3 h4 h5 => exact Step.resolveQ σ p e u o b h1 h2 h3 h4 h5
  | withdraw q u b h1 h2 h3 h4 h5 => exact Step.withdraw σ p q u b h1 h2 h3 h4 h5
  | withdrawQ q e u b h1 h2 h3 h4 h5 h6 h7 => exact Step.withdrawQ σ p q e u b h1 h2 h3 h4 h5 h6 h7
  | emit u body b h1 h2 h3 h4 => exact Step.emit σ p u body b h1 h2 h3 h4
  | consume u o v b h1 h2 h3 => exact Step.consume σ p u o v b h1 h2 h3
  | beginEnd x nd i o _ h2 h3 h4 => exact Step.beginEnd σ x nd i o h2 h3 h4
  | kill b h1 h2 h3 => exact Step.kill σ p b h1 h2 h3

theorem ProtoStep.step {ag : ExecId → Prop} (h : ProtoStep ag endOk σ σ') : Step σ σ' := by
  cases h with
  | join n h1 => exact Step.join σ n h1
  | reflect p e u o b h1 h2 h3 h4 h5 h6 => exact Step.reflect σ p e u o b h1 h2 h3 h4 h5 h6
  | observe p e u b h1 h2 h3 h4 h5 h6 => exact Step.observe σ p e u b h1 h2 h3 h4 h5 h6
  | ignore p e b h1 h2 h3 h4 _ => exact Step.ignore σ p e b h1 h2 h3 h4
  | control x nd i e c l h1 h2 h3 h4 h5 => exact Step.control σ x nd i e c l h1 h2 h3 h4 h5
  | finish x nd i o vF h1 h2 h3 h4 h5 h6 => exact Step.finish σ x nd i o vF h1 h2 h3 h4 h5 h6
  | nativeEnd x i o vF h1 h2 h3 => exact Step.nativeEnd σ x i o vF h1 h2 h3

/-! ## Counters: only the actor's moves -/

@[simp] theorem Sys.ctr_complete' (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    (σ.complete u o s body).ctr = σ.ctr := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq]

theorem ActorStep.ctr_other {p : Principal} (h : ActorStep p σ σ') {q : Principal} (hq : q ≠ p) :
    σ'.ctr q = σ.ctr q := by
  cases h <;>
    simp [Sys.doSpawn, Sys.doAsk, Sys.doFail, Sys.doSend, Sys.doGrant, Sys.doForward, Sys.doForwardQ,
      Sys.doResolve, Sys.doResolveQ, Sys.doWithdraw, Sys.doWithdrawQ, Sys.doEmit, Sys.doConsume, Sys.doBeginEnd, Sys.enq_eq, Sys.addOut_eq, upd, hq]

theorem ActorStep.ctr_le {p : Principal} (h : ActorStep p σ σ') (q : Principal) : σ.ctr q ≤ σ'.ctr q := by
  by_cases hq : q = p
  · subst hq
    cases h <;>
      simp [Sys.doSpawn, Sys.doAsk, Sys.doFail, Sys.doSend, Sys.doGrant, Sys.doForward, Sys.doForwardQ,
        Sys.doResolve, Sys.doResolveQ, Sys.doWithdraw, Sys.doWithdrawQ, Sys.doEmit, Sys.doConsume, Sys.doBeginEnd, Sys.enq_eq, Sys.addOut_eq, upd]
  · rw [h.ctr_other hq]; exact Nat.le_refl _

theorem ProtoStep.ctr_eq {ag : ExecId → Prop} (h : ProtoStep ag endOk σ σ') : σ'.ctr = σ.ctr := by
  cases h <;> simp [Sys.doReflect, Sys.doObserve, Sys.doIgnore, Sys.doControl, Sys.doFinish]

theorem doAdmit_ctr (σ : Sys V) (p : Principal) (e : Event V) : (σ.doAdmit p e).ctr = σ.ctr := by
  simp [Sys.doAdmit]

/-! ## `P_in`: nothing is added except by an intake -/

/-- Every EventRef held in a `P_in` of `σ'` was held in the same `P_in` in `σ`. -/
def PinSub (σ σ' : Sys V) : Prop :=
  ∀ q b', σ'.box q = some b' → ∀ u ∈ b'.pin, ∃ b, σ.box q = some b ∧ u ∈ b.pin

namespace PinSub

theorem refl (σ : Sys V) : PinSub σ σ := fun _ b' hb u hu => ⟨b', hb, hu⟩

theorem trans {σ1 σ2 σ3 : Sys V} (h1 : PinSub σ1 σ2) (h2 : PinSub σ2 σ3) : PinSub σ1 σ3 := by
  intro q b3 hb3 u hu
  obtain ⟨b2, hb2, hu2⟩ := h2 q b3 hb3 u hu
  exact h1 q b2 hb2 u hu2

theorem of_box {σ1 σ2 : Sys V} (hb : σ2.box = σ1.box) : PinSub σ1 σ2 := by
  intro q b h u hu; rw [hb] at h; exact ⟨b, h, hu⟩

theorem congr {σ1 σ2 σ3 : Sys V} (hb : σ3.box = σ2.box) (h : PinSub σ1 σ2) : PinSub σ1 σ3 := by
  intro q b h3 u hu; rw [hb] at h3; exact h q b h3 u hu

theorem modBox (σ : Sys V) (p : Principal) (f : Box V → Box V) (hf : ∀ b, (f b).pin ⊆ b.pin) :
    PinSub σ (σ.modBox p f) := by
  intro q b' hb u hu
  rw [Sys.box_modBox] at hb
  split at hb
  · next e => subst e; obtain ⟨b, h0, rfl⟩ := Option.map_eq_some_iff.mp hb; exact ⟨b, h0, hf b hu⟩
  · exact ⟨b', hb, hu⟩

theorem same (σ : Sys V) (p : Principal) (f : Box V → Box V) (hf : ∀ b, (f b).pin = b.pin) :
    PinSub σ (σ.modBox p f) := modBox σ p f (fun b u h => by rw [← hf b]; exact h)

theorem setEmpty (σ : Sys V) (q : Principal) (xo : Option XInfo) :
    PinSub σ { σ with node := upd σ.node q (some ⟨Box.empty, xo⟩) } := by
  intro r b' hb u hu
  by_cases e : r = q
  · subst e; simp [Sys.box, upd] at hb; subst hb; simp [Box.empty] at hu
  · have : ({ σ with node := upd σ.node q (some ⟨Box.empty, xo⟩) } : Sys V).box r = σ.box r := by
      simp [Sys.box, upd, e]
    rw [this] at hb; exact ⟨b', hb, hu⟩

theorem complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    PinSub σ (σ.complete u o s body) := by
  unfold Sys.complete; split
  · rw [Sys.enq_eq]; exact same σ _ _ (fun _ => rfl)
  · exact of_box rfl

theorem close (σ : Sys V) (b : ExecId) (o : Outcome) : PinSub σ (σ.closeSubtree b o vb) := by
  intro q b' hb u hu
  rw [close_box] at hb
  split at hb
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb; simp [Box.empty] at hu
  · obtain ⟨bx, hbx, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨bx, hbx, (List.mem_filter.mp hu).1⟩

end PinSub

theorem ActorStep.pinSub {p : Principal} (h : ActorStep p σ σ') : PinSub σ σ' := by
  cases h with
  | spawn k a _ =>
    exact PinSub.congr rfl (((PinSub.same σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] })
      (fun _ => rfl)).trans (PinSub.of_box rfl)).trans (PinSub.setEmpty _ _ _))
  | ask t body _ _ _ =>
    exact (((PinSub.same σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] }) (fun _ => rfl)).trans
      (PinSub.same _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none (some (σ.fresh p)) body] })
        (fun _ => rfl))).trans (PinSub.of_box rfl))
  | askFail | sendFail | forwardFail =>
    exact (PinSub.same σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .ready .failed none)] })
      (fun _ => rfl)).trans (PinSub.of_box rfl)
  | send t k body r _ _ _ _ =>
    exact (PinSub.same σ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv k p none none body] }) (fun _ => rfl)).trans
      (PinSub.of_box rfl)
  | grant => exact PinSub.of_box rfl
  | forward u t b _ _ _ _ _ =>
    exact ((PinSub.modBox σ p (fun b => { b with pin := b.pin.erase u }) (fun b => (List.erase_sublist).subset)).trans
      (PinSub.same _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none (some u) none] })
        (fun _ => rfl))).trans (PinSub.of_box rfl)
  | forwardQ e u t b _ _ _ _ _ _ _ =>
    exact ((PinSub.same σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)).trans
      (PinSub.same _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none e.ref e.body] })
        (fun _ => rfl))).trans (PinSub.of_box rfl)
  | resolve u o body b _ _ _ =>
    exact ((PinSub.modBox σ p (fun b => { b with pin := b.pin.erase u }) (fun b => (List.erase_sublist).subset)).trans
      (PinSub.complete _ u o p body)).trans (PinSub.of_box rfl)
  | resolveQ e u o b _ _ _ _ _ =>
    exact ((PinSub.same σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)).trans
      (PinSub.complete _ u o p none)).trans (PinSub.of_box rfl)
  | withdraw q u b _ _ _ _ _ =>
    exact ((PinSub.modBox σ q (fun b => { b with pin := b.pin.erase u }) (fun b => (List.erase_sublist).subset)).trans
      (PinSub.complete _ u .cancelled p none)).trans (PinSub.of_box rfl)
  | withdrawQ q e u b _ _ _ _ _ _ _ =>
    exact ((PinSub.same σ q (fun b => { b with inbox := b.inbox.map (stripE u) }) (fun _ => rfl)).trans
      (PinSub.complete _ u .cancelled p none)).trans (PinSub.of_box rfl)
  | emit u body b _ _ _ _ =>
    exact (PinSub.same σ u.owner (fun b => { b with inbox := b.inbox ++ [σ.msgEv .observation p (some u) none body] })
      (fun _ => rfl)).trans (PinSub.of_box rfl)
  | consume u o v b _ _ _ =>
    exact (PinSub.same σ p (fun b => { b with pout := b.pout.filter (fun x => x.1 != u) }) (fun _ => rfl)).trans
      (PinSub.of_box rfl)
  | beginEnd x nd i o _ hn _ _ =>
    intro q b' hb u hu
    by_cases e : q = .exec x
    · subst e; simp [Sys.doBeginEnd, Sys.box, upd] at hb; subst hb
      exact ⟨nd.box, by simp [Sys.box, hn], hu⟩
    · have : (σ.doBeginEnd x nd i o).box q = σ.box q := by simp [Sys.doBeginEnd, Sys.box, upd, e]
      rw [this] at hb; exact ⟨b', hb, hu⟩
  | kill b _ _ _ => exact PinSub.close σ b _

theorem ProtoStep.pinSub {ag : ExecId → Prop} (h : ProtoStep ag endOk σ σ') : PinSub σ σ' := by
  cases h with
  | join n _ => exact PinSub.setEmpty σ _ _
  | reflect p e u o b _ _ _ _ _ _ => exact PinSub.same σ p _ (fun _ => rfl)
  | observe p e u b _ _ _ _ _ _ => exact PinSub.same σ p _ (fun _ => rfl)
  | ignore p e b _ _ _ _ _ => exact PinSub.same σ p _ (fun _ => rfl)
  | control x nd i e c l hn _ _ _ _ =>
    intro q b' hb u hu
    by_cases eq : q = .exec x
    · subst eq; simp [Sys.doControl, Sys.box, upd] at hb; subst hb
      exact ⟨nd.box, by simp [Sys.box, hn], hu⟩
    · have : (σ.doControl x nd i e l).box q = σ.box q := by simp [Sys.doControl, Sys.box, upd, eq]
      rw [this] at hb; exact ⟨b', hb, hu⟩
  | finish x nd i o vF _ _ _ _ _ _ =>
    unfold Sys.doFinish; dsimp only
    exact ((PinSub.setEmpty σ _ _).trans (PinSub.complete _ _ _ _ _)).trans (PinSub.of_box rfl)
  | nativeEnd x i o vF _ _ _ => exact PinSub.close σ x o

theorem doAdmit_pin (σ : Sys V) (p q : Principal) (e : Event V) (hq : q ≠ p) {b' : Box V}
    (hb : (σ.doAdmit p e).box q = some b') : σ.box q = some b' := by
  unfold Sys.doAdmit at hb; rw [Sys.box_modBox, if_neg hq] at hb; exact hb

/-! ## Ready results: kept, except the one consumed and those of ended executions -/

def HasReady (σ : Sys V) (q : Principal) (u : IxId) (o : Outcome) (v : Option V) : Prop :=
  ∃ b, σ.box q = some b ∧ (u, EStat.ready o v) ∈ b.pout

def EndedAt (σ : Sys V) (q : Principal) : Prop := ∃ x i o, q = .exec x ∧ σ.xi x = some i ∧ i.life = .ended o

/-- Every Ready result of `σ` is still there in `σ'`. -/
def KeepReady (σ σ' : Sys V) : Prop := ∀ q u o v, HasReady σ q u o v → HasReady σ' q u o v

namespace KeepReady

theorem trans {σ1 σ2 σ3 : Sys V} (h1 : KeepReady σ1 σ2) (h2 : KeepReady σ2 σ3) : KeepReady σ1 σ3 :=
  fun q u o v h => h2 q u o v (h1 q u o v h)

theorem of_box {σ1 σ2 : Sys V} (hb : σ2.box = σ1.box) : KeepReady σ1 σ2 := by
  intro q u o v ⟨b, h, hx⟩; exact ⟨b, by rw [hb]; exact h, hx⟩

theorem modBox (σ : Sys V) (p : Principal) (f : Box V → Box V)
    (hf : ∀ b, σ.box p = some b → ∀ y ∈ b.pout, y.2.isLive = false → y ∈ (f b).pout) : KeepReady σ (σ.modBox p f) := by
  intro q u o v ⟨b, hb, hx⟩
  refine ⟨if q = p then f b else b, ?_, ?_⟩
  · rw [Sys.box_modBox]; split
    · next e => subst e; rw [hb]; rfl
    · exact hb
  · split
    · next e => subst e; exact hf b hb _ hx rfl
    · exact hx

theorem sameOut (σ : Sys V) (p : Principal) (f : Box V → Box V) (hf : ∀ b, (f b).pout = b.pout) :
    KeepReady σ (σ.modBox p f) := modBox σ p f (fun b _ y hy _ => by rw [hf b]; exact hy)

theorem addOut (σ : Sys V) (p : Principal) (w : IxId) (st : EStat V) : KeepReady σ (σ.addOut p w st) := by
  rw [Sys.addOut_eq]; exact modBox σ p _ (fun b _ y hy _ => List.mem_append_left _ hy)

theorem complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    KeepReady σ (σ.complete u o s body) := by
  unfold Sys.complete; split
  · rw [Sys.enq_eq]; exact sameOut σ _ _ (fun _ => rfl)
  · exact of_box rfl

end KeepReady

theorem ready_close (σ : Sys V) (b : ExecId) (o : Outcome) {q : Principal} {u : IxId} {o' : Outcome} {v : Option V}
    (hr : HasReady σ q u o' v) : HasReady (σ.closeSubtree b o vb) q u o' v ∨ EndedAt (σ.closeSubtree b o vb) q := by
  obtain ⟨bx, hb, hx⟩ := hr
  by_cases hs : σ.pSub b q = true
  · right
    cases q with
    | user n => simp [Sys.pSub] at hs
    | exec x =>
      simp only [Sys.pSub] at hs
      have hxi : (σ.xi x).isSome := by
        unfold Sys.inSub at hs; cases hxx : σ.xi x <;> simp_all
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hxi
      refine ⟨x, _, (if x = b then o else .cancelled), rfl, by rw [close_xi, hi]; rfl, ?_⟩
      simp [hs]
  · left
    refine ⟨σ.fixBox b o vb bx, ?_, hx⟩
    rw [close_box, if_neg hs, hb]; rfl

theorem EndedAt.step {σ σ' : Sys V} (h : Inv σ) (hs : Step σ σ') {q : Principal} (he : EndedAt σ q) : EndedAt σ' q := by
  obtain ⟨x, i, o, rfl, hi, hl⟩ := he
  obtain ⟨j, hj, hl'⟩ := ended_final h hs hi hl
  exact ⟨x, j, o, rfl, hj, hl'⟩

theorem spawn_child_none (h : Inv σ) {p : Principal} (hp : σ.active p = true) :
    σ.node (.exec (p.child (σ.fresh p).n)) = none := by
  have hpn := node_isSome_of_active hp
  have hpath : ∀ y, p = .exec y → y.path ≠ [] := by
    intro y hy; subst hy
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hpn
    exact (h.shape.exec y nd hnd).2.1
  have hcre : (p.child (σ.fresh p).n).creation = σ.fresh p := child_creation p _ hpath
  cases hc : σ.node (.exec (p.child (σ.fresh p).n)) with
  | none => rfl
  | some nd => exact absurd (hcre ▸ (h.shape.exec _ nd hc).2.2.1) (fresh_unborn p)

/-- An actor step keeps every Ready result, except the one its actor consumes and those of the executions it ends. -/
theorem ActorStep.ready (h : Inv σ) {p : Principal} (hs : ActorStep p σ σ') {q : Principal} {u : IxId}
    {o : Outcome} {v : Option V} (hr : HasReady σ q u o v) :
    HasReady σ' q u o v ∨ EndedAt σ' q ∨ (q = p ∧ ∃ w, σ' = σ.doConsume p w) := by
  have keep : KeepReady σ σ' → HasReady σ' q u o v ∨ EndedAt σ' q ∨ (q = p ∧ ∃ w, σ' = σ.doConsume p w) :=
    fun hk => Or.inl (hk q u o v hr)
  cases hs with
  | spawn k a hp =>
    left
    have hcn := spawn_child_none h hp
    have hcp : Principal.exec (p.child (σ.fresh p).n) ≠ p := by
      intro e; rw [e] at hcn; have := node_isSome_of_active hp; rw [hcn] at this; cases this
    obtain ⟨b, hb, hx⟩ := hr
    have hqc : q ≠ .exec (p.child (σ.fresh p).n) := by
      intro e; subst e; simp [Sys.box, hcn] at hb
    rw [HasReady, spawn_box σ p k a hcp q, if_neg hqc]
    split
    · next e => subst e; rw [hb]; exact ⟨_, rfl, List.mem_append_left _ hx⟩
    · exact ⟨b, hb, hx⟩
  | ask t body _ _ _ =>
    exact keep (((KeepReady.addOut σ p _ _).trans (KeepReady.sameOut _ t
      (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none (some (σ.fresh p)) body] }) (fun _ => rfl))).trans
      (KeepReady.of_box rfl))
  | askFail | sendFail | forwardFail => exact keep ((KeepReady.addOut σ p _ _).trans (KeepReady.of_box rfl))
  | send t k body r _ _ _ _ =>
    exact keep ((KeepReady.sameOut σ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv k p none none body] })
      (fun _ => rfl)).trans (KeepReady.of_box rfl))
  | grant => exact keep (KeepReady.of_box rfl)
  | forward u' t b _ _ _ _ _ =>
    exact keep (((KeepReady.sameOut σ p (fun b => { b with pin := b.pin.erase u' }) (fun _ => rfl)).trans
      (KeepReady.sameOut _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none (some u') none] })
        (fun _ => rfl))).trans (KeepReady.of_box rfl))
  | forwardQ e u' t b _ _ _ _ _ _ _ =>
    exact keep (((KeepReady.sameOut σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)).trans
      (KeepReady.sameOut _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none e.ref e.body] })
        (fun _ => rfl))).trans (KeepReady.of_box rfl))
  | resolve u' o' body b _ _ _ =>
    exact keep (((KeepReady.sameOut σ p (fun b => { b with pin := b.pin.erase u' }) (fun _ => rfl)).trans
      (KeepReady.complete _ u' o' p body)).trans (KeepReady.of_box rfl))
  | resolveQ e u' o' b _ _ _ _ _ =>
    exact keep (((KeepReady.sameOut σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)).trans
      (KeepReady.complete _ u' o' p none)).trans (KeepReady.of_box rfl))
  | withdraw q u' b _ _ _ _ _ =>
    exact keep (((KeepReady.sameOut σ q (fun b => { b with pin := b.pin.erase u' }) (fun _ => rfl)).trans
      (KeepReady.complete _ u' .cancelled p none)).trans (KeepReady.of_box rfl))
  | withdrawQ q e u' b _ _ _ _ _ _ _ =>
    exact keep (((KeepReady.sameOut σ q (fun b => { b with inbox := b.inbox.map (stripE u') }) (fun _ => rfl)).trans
      (KeepReady.complete _ u' .cancelled p none)).trans (KeepReady.of_box rfl))
  | emit u' body b _ _ _ _ =>
    exact keep ((KeepReady.sameOut σ u'.owner
      (fun b => { b with inbox := b.inbox ++ [σ.msgEv .observation p (some u') none body] }) (fun _ => rfl)).trans
      (KeepReady.of_box rfl))
  | consume w o' v' b _ _ _ =>
    by_cases hq : q = p
    · exact Or.inr (Or.inr ⟨hq, w, rfl⟩)
    · left
      obtain ⟨bx, hb, hx⟩ := hr
      refine ⟨bx, ?_, hx⟩
      unfold Sys.doConsume; simp only [Sys.box_markFin, Sys.box_modBox, if_neg hq]; exact hb
  | beginEnd x nd i o' _ hn _ _ =>
    left
    obtain ⟨bx, hb, hx⟩ := hr
    refine ⟨bx, ?_, hx⟩
    by_cases e : q = .exec x
    · subst e; simp [Sys.box, hn] at hb; subst hb; simp [Sys.doBeginEnd, Sys.box, upd]
    · simp [Sys.doBeginEnd, Sys.box, upd, e] at hb ⊢; exact hb
  | kill b _ _ _ =>
    rcases ready_close σ b .cancelled hr with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

/-- A protocol step keeps every Ready result, except those of the executions it ends. -/
theorem ProtoStep.ready (h : Inv σ) {ag : ExecId → Prop} (hs : ProtoStep ag endOk σ σ') {q : Principal} {u : IxId}
    {o : Outcome} {v : Option V} (hr : HasReady σ q u o v) : HasReady σ' q u o v ∨ EndedAt σ' q := by
  -- reflecting or observing `w` rewrites only `w`'s entry, which is live, never a Ready one
  have relive : ∀ (p : Principal) (w : IxId) (st : EStat V) (b : Box V), σ.box p = some b → σ.liveAt p w = true →
      ∀ y ∈ b.pout, y.2.isLive = false → y ∈ b.pout.map (fun x => if x.1 = w then (w, st) else x) := by
    intro p w st b hb hl y hy hyl
    refine List.mem_map.mpr ⟨y, hy, ?_⟩
    split
    · next e =>
      exfalso
      unfold Sys.liveAt at hl; rw [hb] at hl
      obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hl
      simp only [Bool.and_eq_true, beq_iff_eq] at hzc
      obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
      simp only at e hzc hyl; subst e; obtain ⟨rfl, hzl⟩ := hzc
      have := pair_unique (h.wf p b hb).pout hy hz
      subst this; rw [hyl] at hzl; cases hzl
    · rfl
  cases hs with
  | join n hn =>
    left
    obtain ⟨b, hb, hx⟩ := hr
    have hq : q ≠ .user n := by intro e; subst e; simp [Sys.box, hn] at hb
    exact ⟨b, by simp [Sys.box, upd, hq] at hb ⊢; exact hb, hx⟩
  | reflect p e w o' b _ hb _ _ _ hl =>
    exact Or.inl (KeepReady.modBox σ p _ (fun b' hb' y hy hyl => by
      rw [hb] at hb'; cases hb'; exact relive p w _ b hb hl y hy hyl) q u o v hr)
  | observe p e w b _ hb _ _ _ hl =>
    exact Or.inl (KeepReady.modBox σ p _ (fun b' hb' y hy hyl => by
      rw [hb] at hb'; cases hb'; exact relive p w _ b hb hl y hy hyl) q u o v hr)
  | ignore p e b _ _ _ _ _ =>
    exact Or.inl (KeepReady.sameOut σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl) q u o v hr)
  | control x nd i e c l hn _ _ _ _ =>
    left
    obtain ⟨bx, hb, hx⟩ := hr
    by_cases eq : q = .exec x
    · subst eq; simp [Sys.box, hn] at hb; subst hb
      exact ⟨{ nd.box with inbox := nd.box.take e }, by simp [Sys.doControl, Sys.box, upd], hx⟩
    · refine ⟨bx, ?_, hx⟩
      simp [Sys.doControl, Sys.box, upd, eq] at hb ⊢; exact hb
  | finish x nd i o' vF hn hi _ _ _ _ =>
    unfold Sys.doFinish; dsimp only
    by_cases eq : q = .exec x
    · subst eq
      right
      refine ⟨x, { i with life := .ended o', holdsOwn := false }, o', rfl, ?_, rfl⟩
      rw [Sys.xi_recRes, xi_complete]; simp [Sys.xi, upd]
    · left
      obtain ⟨bx, hb, hx⟩ := hr
      have h1 : HasReady ({ σ with node := upd σ.node (.exec x) (some ⟨Box.empty, some { i with life := .ended o', holdsOwn := false }⟩) } : Sys V) q u o v :=
        ⟨bx, by simp [Sys.box, upd, eq] at hb ⊢; exact hb, hx⟩
      exact ((KeepReady.complete _ _ _ _ _).trans (KeepReady.of_box rfl)) q u o v h1
  | nativeEnd x i o' vF _ _ _ => exact ready_close σ x o' hr

/-! ## Queued events: kept (by identity), except those their own principal takes -/

/-- An event with identity `i` is queued at `q`. -/
def HasMsg (σ : Sys V) (q : Principal) (i : EvId) : Prop := ∃ b, σ.box q = some b ∧ ∃ e ∈ b.inbox, e.id = i

/-- Every event queued at `q` in `σ` is still queued there (same identity) in `σ'`, or `q` has ended. -/
def KeepMsg (σ σ' : Sys V) (q : Principal) : Prop := ∀ i, HasMsg σ q i → HasMsg σ' q i ∨ EndedAt σ' q

namespace KeepMsg
variable {q : Principal}

theorem of_box {σ1 σ2 : Sys V} (hb : σ2.box q = σ1.box q) : KeepMsg σ1 σ2 q := by
  intro i ⟨b, h, e, he, hi⟩; exact Or.inl ⟨b, by rw [hb]; exact h, e, he, hi⟩

theorem modBox (σ : Sys V) (p : Principal) (f : Box V → Box V)
    (hf : q = p → ∀ b, ∀ e ∈ b.inbox, ∃ e' ∈ (f b).inbox, e'.id = e.id) : KeepMsg σ (σ.modBox p f) q := by
  intro i ⟨b, hb, e, he, hi⟩
  left
  by_cases eq : q = p
  · subst eq
    obtain ⟨e', he', hid⟩ := hf rfl b e he
    exact ⟨f b, by rw [Sys.box_modBox, if_pos rfl, hb]; rfl, e', he', by rw [hid, hi]⟩
  · exact ⟨b, by rw [Sys.box_modBox, if_neg eq]; exact hb, e, he, hi⟩

theorem sup (σ : Sys V) (p : Principal) (f : Box V → Box V) (hf : ∀ b, b.inbox ⊆ (f b).inbox) :
    KeepMsg σ (σ.modBox p f) q := modBox σ p f (fun _ b e he => ⟨e, hf b he, rfl⟩)

theorem other (σ : Sys V) (p : Principal) (f : Box V → Box V) (hq : q ≠ p) : KeepMsg σ (σ.modBox p f) q :=
  modBox σ p f (fun e => absurd e hq)

theorem trans {σ1 σ2 σ3 : Sys V} (h1 : KeepMsg σ1 σ2 q) (h2 : KeepMsg σ2 σ3 q) (hend : EndedAt σ2 q → EndedAt σ3 q) :
    KeepMsg σ1 σ3 q := by
  intro i hm
  rcases h1 i hm with h | h
  · exact h2 i h
  · exact Or.inr (hend h)

theorem complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    KeepMsg σ (σ.complete u o s body) q := by
  unfold Sys.complete; split
  · rw [Sys.enq_eq]; exact sup σ _ _ (fun _ _ h => List.mem_append_left _ h)
  · exact of_box rfl

theorem close (σ : Sys V) (b : ExecId) (o : Outcome) : KeepMsg σ (σ.closeSubtree b o vb) q := by
  intro i ⟨bx, hb, e, he, hi⟩
  by_cases hs : σ.pSub b q = true
  · right
    cases q with
    | user n => simp [Sys.pSub] at hs
    | exec x =>
      simp only [Sys.pSub] at hs
      have hxi : (σ.xi x).isSome := by
        unfold Sys.inSub at hs; cases hxx : σ.xi x <;> simp_all
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hxi
      refine ⟨x, _, (if x = b then o else .cancelled), rfl, by rw [close_xi, hj]; rfl, ?_⟩
      simp [hs]
  · left
    refine ⟨σ.fixBox b o vb bx, by rw [close_box, if_neg hs, hb]; rfl, _, ?_, (strip_id (σ.outSub b) e).trans hi⟩
    unfold Sys.fixBox; exact List.mem_append_left _ (List.mem_map_of_mem he)

end KeepMsg

/-- Ended stays ended through the primitives that never touch execution info. -/
theorem EndedAt.of_xi {σ1 σ2 : Sys V} {q : Principal} (hx : σ2.xi = σ1.xi) (h : EndedAt σ1 q) : EndedAt σ2 q := by
  obtain ⟨x, i, o, rfl, hi, hl⟩ := h; exact ⟨x, i, o, rfl, by rw [hx]; exact hi, hl⟩

theorem xi_modBox' (σ : Sys V) (p : Principal) (f : Box V → Box V) : (σ.modBox p f).xi = σ.xi := by
  funext x; exact Sys.xi_modBox σ p f x

theorem xi_complete' (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    (σ.complete u o s body).xi = σ.xi := by
  funext x; exact xi_complete σ u o s body x

/-- Keeping messages through steps that change no execution info. -/
theorem KeepMsg.trans' {σ1 σ2 σ3 : Sys V} {q : Principal} (h1 : KeepMsg σ1 σ2 q) (h2 : KeepMsg σ2 σ3 q)
    (hx : σ3.xi = σ2.xi) : KeepMsg σ1 σ3 q := h1.trans h2 (EndedAt.of_xi hx)

theorem keepMsg_fail (σ : Sys V) (p q : Principal) : KeepMsg σ (σ.doFail p) q :=
  (KeepMsg.sup σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .ready .failed none)] }) (fun _ _ h => h)).trans'
    (KeepMsg.of_box rfl) rfl

theorem keepMsg_ask (σ : Sys V) (p t q : Principal) (body : Option V) : KeepMsg σ (σ.doAsk p t body) q :=
  ((KeepMsg.sup σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] }) (fun _ _ h => h)).trans'
    (KeepMsg.sup _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none (some (σ.fresh p)) body] })
      (fun _ _ h => List.mem_append_left _ h)) (xi_modBox' _ _ _)).trans' (KeepMsg.of_box rfl) rfl

theorem keepMsg_send (σ : Sys V) (p t q : Principal) (k : Kind) (body : Option V) : KeepMsg σ (σ.doSend p t k body) q :=
  (KeepMsg.sup σ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv k p none none body] })
    (fun _ _ h => List.mem_append_left _ h)).trans' (KeepMsg.of_box rfl) rfl

theorem keepMsg_grant (σ : Sys V) (p q' t q : Principal) (r : Right) : KeepMsg σ (σ.doGrant p q' t r) q :=
  KeepMsg.of_box rfl

theorem keepMsg_forward (σ : Sys V) (p : Principal) (u : IxId) (t q : Principal) : KeepMsg σ (σ.doForward p u t) q :=
  ((KeepMsg.sup σ p (fun b => { b with pin := b.pin.erase u }) (fun _ _ h => h)).trans'
    (KeepMsg.sup _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none (some u) none] })
      (fun _ _ h => List.mem_append_left _ h)) (xi_modBox' _ _ _)).trans' (KeepMsg.of_box rfl) rfl

theorem keepMsg_resolve (σ : Sys V) (p : Principal) (u : IxId) (o : Outcome) (body : Option V) (q : Principal) :
    KeepMsg σ (σ.doResolve p u o body) q :=
  ((KeepMsg.sup σ p (fun b => { b with pin := b.pin.erase u }) (fun _ _ h => h)).trans'
    (KeepMsg.complete _ u o p body) (xi_complete' _ _ _ _ _)).trans' (KeepMsg.of_box rfl) rfl

theorem keepMsg_emit (σ : Sys V) (p : Principal) (u : IxId) (body : Option V) (q : Principal) :
    KeepMsg σ (σ.doEmit p u body) q :=
  (KeepMsg.sup σ u.owner (fun b => { b with inbox := b.inbox ++ [σ.msgEv .observation p (some u) none body] })
    (fun _ _ h => List.mem_append_left _ h)).trans' (KeepMsg.of_box rfl) rfl

theorem keepMsg_consume (σ : Sys V) (p : Principal) (u : IxId) (q : Principal) : KeepMsg σ (σ.doConsume p u) q :=
  (KeepMsg.sup σ p (fun b => { b with pout := b.pout.filter (fun x => x.1 != u) }) (fun _ _ h => h)).trans'
    (KeepMsg.of_box rfl) rfl

theorem keepMsg_beginEnd (σ : Sys V) {x : ExecId} {nd : Node V} (hn : σ.node (.exec x) = some nd) (i : XInfo)
    (o : Outcome) (q : Principal) : KeepMsg σ (σ.doBeginEnd x nd i o) q := by
  apply KeepMsg.of_box
  by_cases e : q = .exec x
  · subst e; simp [Sys.doBeginEnd, Sys.box, upd, hn]
  · simp [Sys.doBeginEnd, Sys.box, upd, e]

theorem keepMsg_spawn (h : Inv σ) {p : Principal} (hp : σ.active p = true) (k : XKind) (a : Option V) (q : Principal) :
    KeepMsg σ (σ.doSpawn p k a) q := by
  have hcn := spawn_child_none h hp
  have hcp : Principal.exec (p.child (σ.fresh p).n) ≠ p := by
    intro e; rw [e] at hcn; have := node_isSome_of_active hp; rw [hcn] at this; cases this
  intro i ⟨b, hb, e, he, hi⟩
  left
  have hqc : q ≠ .exec (p.child (σ.fresh p).n) := by
    intro eq; subst eq; simp [Sys.box, hcn] at hb
  rw [HasMsg, spawn_box σ p k a hcp q, if_neg hqc]
  split
  · next eq => subst eq; rw [hb]; exact ⟨_, rfl, e, he, hi⟩
  · exact ⟨b, hb, e, he, hi⟩

/-- An actor step keeps every event queued at another principal (or ends it). -/
theorem ActorStep.keepMsg (h : Inv σ) {p : Principal} (hs : ActorStep p σ σ') {q : Principal} (hq : q ≠ p) :
    KeepMsg σ σ' q := by
  cases hs with
  | spawn k a hp => exact keepMsg_spawn h hp k a q
  | ask t body => exact keepMsg_ask σ p t q body
  | askFail | sendFail | forwardFail => exact keepMsg_fail σ p q
  | send t k body => exact keepMsg_send σ p t q k body
  | grant q' t r => exact keepMsg_grant σ p q' t q r
  | forward u t => exact keepMsg_forward σ p u t q
  | forwardQ e u t =>
    exact ((KeepMsg.other σ p (fun b => { b with inbox := b.take e }) hq).trans'
      (KeepMsg.sup _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none e.ref e.body] })
        (fun _ _ h => List.mem_append_left _ h)) (xi_modBox' _ _ _)).trans' (KeepMsg.of_box rfl) rfl
  | resolve u o body => exact keepMsg_resolve σ p u o body q
  | resolveQ e u o =>
    exact ((KeepMsg.other σ p (fun b => { b with inbox := b.take e }) hq).trans'
      (KeepMsg.complete _ u o p none) (xi_complete' _ _ _ _ _)).trans' (KeepMsg.of_box rfl) rfl
  | withdraw q' u =>
    exact ((KeepMsg.sup σ q' (fun b => { b with pin := b.pin.erase u }) (fun _ _ h => h)).trans'
      (KeepMsg.complete _ u .cancelled p none) (xi_complete' _ _ _ _ _)).trans' (KeepMsg.of_box rfl) rfl
  | withdrawQ q' e u =>
    exact ((KeepMsg.modBox σ q' (fun b => { b with inbox := b.inbox.map (stripE u) })
      (fun _ b e1 he1 => ⟨stripE u e1, List.mem_map_of_mem he1, stripE_id u e1⟩)).trans'
      (KeepMsg.complete _ u .cancelled p none) (xi_complete' _ _ _ _ _)).trans' (KeepMsg.of_box rfl) rfl
  | emit u body => exact keepMsg_emit σ p u body q
  | consume u => exact keepMsg_consume σ p u q
  | beginEnd x nd i o _ hn => exact keepMsg_beginEnd σ hn i o q
  | kill b => exact KeepMsg.close σ b _

/-- Taking event `e0` at `q` keeps every queued *message* there, if `e0` is not a message (identities are unique). -/
theorem keepMsg_take (h : Inv σ) {q : Principal} {b : Box V} (hb : σ.box q = some b) {e0 : Event V}
    (he0 : e0 ∈ b.inbox) (hk0 : e0.kind ≠ .message) {e : Event V} (he : e ∈ b.inbox) (hk : e.kind = .message) :
    e ∈ b.take e0 := by
  refine List.mem_filter.mpr ⟨he, ?_⟩
  simp only [bne_iff_ne, ne_eq]
  intro hid
  have := nodup_map_inj (h.wf q b hb).inbox he he0 hid
  subst this; exact hk0 hk

/-- A protocol step keeps every message queued at an agent (or ends it): the engine takes an agent's messages only
    through its handler, its engine handling or its default (Agent.lean). -/
theorem ProtoStep.keepMsg (h : Inv σ) {ag : ExecId → Prop} (hs : ProtoStep ag endOk σ σ') {x : ExecId} (hx : ag x)
    {b : Box V} (hb : σ.box (.exec x) = some b) {e : Event V} (he : e ∈ b.inbox) (hk : e.kind = .message) :
    HasMsg σ' (.exec x) e.id ∨ EndedAt σ' (.exec x) := by
  have hm : HasMsg σ (.exec x) e.id := ⟨b, hb, e, he, rfl⟩
  -- taking a non-message `e0` at `p`
  have takeAt : ∀ (p : Principal) (e0 : Event V) (b0 : Box V) (f : Box V → Box V), σ.box p = some b0 → e0 ∈ b0.inbox →
      e0.kind ≠ .message → (∀ bb, (f bb).inbox = bb.take e0) → HasMsg (σ.modBox p f) (.exec x) e.id := by
    intro p e0 b0 f hb0 he0 hk0 hf
    by_cases eq : Principal.exec x = p
    · subst eq; rw [hb] at hb0; cases hb0
      exact ⟨f b, by rw [Sys.box_modBox, if_pos rfl, hb]; rfl, e, by rw [hf]; exact keepMsg_take h hb he0 hk0 he hk, rfl⟩
    · exact ⟨b, by rw [Sys.box_modBox, if_neg eq]; exact hb, e, he, rfl⟩
  cases hs with
  | join n hn =>
    left
    have hbx : ({ σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) } : Sys V).box (.exec x) =
        σ.box (.exec x) := by simp [Sys.box, upd]
    exact ⟨b, by rw [hbx]; exact hb, e, he, rfl⟩
  | reflect p e0 u o b0 _ hb0 he0 hk0 _ _ =>
    exact Or.inl (takeAt p e0 b0 _ hb0 he0 (by rw [hk0]; intro c; cases c) (fun _ => rfl))
  | observe p e0 u b0 _ hb0 he0 hk0 _ _ =>
    exact Or.inl (takeAt p e0 b0 _ hb0 he0 (by rw [hk0]; intro c; cases c) (fun _ => rfl))
  | ignore p e0 b0 _ hb0 he0 _ hg =>
    by_cases eq : Principal.exec x = p
    · subst eq
      rcases hg with hk0 | hna
      · exact Or.inl (takeAt _ e0 b0 _ hb0 he0 hk0 (fun _ => rfl))
      · exact absurd hx (hna x rfl)
    · exact Or.inl ⟨b, by simp only [Sys.doIgnore]; rw [Sys.box_modBox, if_neg eq]; exact hb, e, he, rfl⟩
  | control y nd i e0 c l hn hi he0 hk0 _ =>
    left
    by_cases eq : x = y
    · subst eq
      simp [Sys.box, hn] at hb; subst hb
      refine ⟨{ nd.box with inbox := nd.box.take e0 }, by simp [Sys.doControl, Sys.box, upd], e, ?_, rfl⟩
      exact keepMsg_take h (show σ.box (.exec x) = some nd.box by simp [Sys.box, hn]) he0
        (by rw [hk0]; intro c; cases c) he hk
    · exact ⟨b, by simp [Sys.doControl, Sys.box, upd, eq] at hb ⊢; exact hb, e, he, rfl⟩
  | finish y nd i o vF hn hi _ _ _ _ =>
    unfold Sys.doFinish; dsimp only
    by_cases eq : x = y
    · subst eq
      right
      refine ⟨x, { i with life := .ended o, holdsOwn := false }, o, rfl, ?_, rfl⟩
      rw [Sys.xi_recRes, xi_complete]; simp [Sys.xi, upd]
    · have h1 : HasMsg ({ σ with node := upd σ.node (.exec y) (some ⟨Box.empty, some { i with life := .ended o, holdsOwn := false }⟩) } : Sys V) (.exec x) e.id :=
        ⟨b, by simp [Sys.box, upd, eq] at hb ⊢; exact hb, e, he, rfl⟩
      rcases (KeepMsg.complete _ _ _ _ _) _ h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
  | nativeEnd y i o vF _ _ _ => exact KeepMsg.close σ y o _ hm

end Entelia.Model
