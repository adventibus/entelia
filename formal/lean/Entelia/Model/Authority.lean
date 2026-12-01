module

/-
  Authority (core.md §5): every event a step newly sends was sent by a principal that may still send, with a valid
  ref for the target.
  * a message needs a `msg` SendRef (or the target's live creation EffectRef);
  * a control needs a `ctl` SendRef (or the creation EffectRef);
  * an observation about `u` goes to `u`'s owner, from the holder of `u`'s EventRef;
  * a completion is the engine's own delivery.
  Combined with `grants_authorized` (delegation attenuates) and `ended_requests_nothing` (an ended execution makes no
  request), no step acts without authority.

  Proof device: `InboxFrom σ σ'` says every non-completion event queued in `σ'` was already queued, under the same
  identity, in `σ`. Only the sending rules break it, and each by exactly one event.
-/
public import Entelia.Model.Integrity

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type} {σ σ' : Sys V}

/-- Every queued event of `σ'` is a completion, or has the identity of an event queued at the same place in `σ`. -/
def InboxFrom (σ σ' : Sys V) : Prop :=
  ∀ q b' e, σ'.box q = some b' → e ∈ b'.inbox →
    (∃ u, e.id = .comp u) ∨ ∃ b, σ.box q = some b ∧ ∃ e0 ∈ b.inbox, e0.id = e.id

/-- The same, except for one event `ev` sent to `t`. -/
def InboxFromBut (σ σ' : Sys V) (t : Principal) (ev : Event V) : Prop :=
  ∀ q b' e, σ'.box q = some b' → e ∈ b'.inbox →
    (∃ u, e.id = .comp u) ∨ (∃ b, σ.box q = some b ∧ ∃ e0 ∈ b.inbox, e0.id = e.id) ∨ (q = t ∧ e = ev)

namespace InboxFrom

theorem refl (σ : Sys V) : InboxFrom σ σ := fun _ b' e hb he => Or.inr ⟨b', hb, e, he, rfl⟩

theorem trans {σ1 σ2 σ3 : Sys V} (h1 : InboxFrom σ1 σ2) (h2 : InboxFrom σ2 σ3) : InboxFrom σ1 σ3 := by
  intro q b3 e hb3 he
  rcases h2 q b3 e hb3 he with hc | ⟨b2, hb2, e2, he2, hid⟩
  · exact Or.inl hc
  · rcases h1 q b2 e2 hb2 he2 with ⟨u, hu⟩ | ⟨b1, hb1, e1, he1, hid'⟩
    · exact Or.inl ⟨u, by rw [← hid, hu]⟩
    · exact Or.inr ⟨b1, hb1, e1, he1, by rw [hid', hid]⟩

theorem of_box {σ σ' : Sys V} (hb : σ'.box = σ.box) : InboxFrom σ σ' := by
  intro q b' e h he; rw [hb] at h; exact Or.inr ⟨b', h, e, he, rfl⟩

theorem modBox (σ : Sys V) (p : Principal) (f : Box V → Box V)
    (hf : ∀ b, ∀ e ∈ (f b).inbox, ∃ e0 ∈ b.inbox, e0.id = e.id) : InboxFrom σ (σ.modBox p f) := by
  intro q b' e hb he
  rw [Sys.box_modBox] at hb
  split at hb
  · next eq => subst eq; obtain ⟨b, h0, rfl⟩ := Option.map_eq_some_iff.mp hb; exact Or.inr ⟨b, h0, hf b e he⟩
  · exact Or.inr ⟨b', hb, e, he, rfl⟩

theorem congr {σ1 σ2 σ3 : Sys V} (hb : σ3.box = σ2.box) (h : InboxFrom σ1 σ2) : InboxFrom σ1 σ3 := by
  intro q b e h3 he; rw [hb] at h3; exact h q b e h3 he

theorem sameInbox (σ : Sys V) (p : Principal) (f : Box V → Box V) (hf : ∀ b, (f b).inbox = b.inbox) :
    InboxFrom σ (σ.modBox p f) :=
  modBox σ p f (fun b e he => ⟨e, by rw [← hf b]; exact he, rfl⟩)

theorem take (σ : Sys V) (p : Principal) (f : Box V → Box V) (hf : ∀ b, (f b).inbox ⊆ b.inbox) :
    InboxFrom σ (σ.modBox p f) :=
  modBox σ p f (fun b e he => ⟨e, hf b he, rfl⟩)

theorem complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    InboxFrom σ (σ.complete u o s body) := by
  unfold Sys.complete
  split
  · rw [Sys.enq_eq]
    intro q b' e hb he
    rw [Sys.box_modBox] at hb
    split at hb
    · next eq =>
      subst eq; obtain ⟨b, h0, rfl⟩ := Option.map_eq_some_iff.mp hb
      rcases List.mem_append.mp he with he | he
      · exact Or.inr ⟨b, h0, e, he, rfl⟩
      · simp at he; subst he; exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨b', hb, e, he, rfl⟩
  · exact of_box rfl

theorem setNode (σ : Sys V) (q : Principal) (nd' : Node V)
    (hnd : ∀ e ∈ nd'.box.inbox, ∃ b, σ.box q = some b ∧ ∃ e0 ∈ b.inbox, e0.id = e.id) :
    InboxFrom σ { σ with node := upd σ.node q (some nd') } := by
  intro r b' e hb he
  by_cases eq : r = q
  · subst eq; simp [Sys.box, upd] at hb; subst hb; exact Or.inr (hnd e he)
  · have : ({ σ with node := upd σ.node q (some nd') } : Sys V).box r = σ.box r := by simp [Sys.box, upd, eq]
    rw [this] at hb; exact Or.inr ⟨b', hb, e, he, rfl⟩

theorem close (σ : Sys V) (b : ExecId) (o : Outcome) : InboxFrom σ (σ.closeSubtree b o vb) := by
  intro q b' e hb he
  rw [close_box] at hb
  split at hb
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb; simp [Box.empty] at he
  · obtain ⟨bx, hbx, rfl⟩ := Option.map_eq_some_iff.mp hb
    unfold Sys.fixBox at he
    simp only [List.mem_append, List.mem_map, List.mem_filter] at he
    rcases he with ⟨e0, he0, rfl⟩ | ⟨x, -, rfl⟩
    · exact Or.inr ⟨bx, hbx, e0, he0, by rw [strip_id]⟩
    · exact Or.inl ⟨x.1, rfl⟩

end InboxFrom

theorem InboxFromBut.enq (σ : Sys V) (t : Principal) (ev : Event V) : InboxFromBut σ (σ.enq t ev) t ev := by
  intro q b' e hb he
  rw [Sys.enq_eq, Sys.box_modBox] at hb
  split at hb
  · next eq =>
    subst eq; obtain ⟨b, h0, rfl⟩ := Option.map_eq_some_iff.mp hb
    rcases List.mem_append.mp he with he | he
    · exact Or.inr (Or.inl ⟨b, h0, e, he, rfl⟩)
    · simp at he; exact Or.inr (Or.inr ⟨rfl, he⟩)
  · exact Or.inr (Or.inl ⟨b', hb, e, he, rfl⟩)

/-- A send, preceded by steps that only re-identify queued events and followed by steps that leave every box alone. -/
theorem InboxFromBut.wrap {σ0 σ1 σ2 σ3 : Sys V} {t : Principal} {ev : Event V} (h1 : InboxFrom σ0 σ1)
    (h2 : InboxFromBut σ1 σ2 t ev) (h3 : σ3.box = σ2.box) : InboxFromBut σ0 σ3 t ev := by
  intro q b3 e hb3 he
  rw [h3] at hb3
  rcases h2 q b3 e hb3 he with hc | ⟨b1, hb1, e1, he1, hid1⟩ | hev
  · exact Or.inl hc
  · rcases h1 q b1 e1 hb1 he1 with ⟨u, hu⟩ | ⟨b0, hb0, e0, he0, hid0⟩
    · exact Or.inl ⟨u, by rw [← hid1, hu]⟩
    · exact Or.inr (Or.inl ⟨b0, hb0, e0, he0, by rw [hid0, hid1]⟩)
  · exact Or.inr (Or.inr hev)

/-! ## Authority of every sent event -/

/-- `e`, queued at `t`, was sent with authority: its sender may still send, and holds a valid ref for `t`. -/
def Authorized (σ : Sys V) (t : Principal) (e : Event V) : Prop :=
  σ.receives e.sender = true ∧
  match e.kind with
  | .message => σ.can e.sender t .msg = true
  | .control _ => σ.can e.sender t .ctl = true
  | .observation => ∃ u, e.about = some u ∧ t = u.owner ∧
      ((∃ b, σ.box e.sender = some b ∧ u ∈ b.pin) ∨
        ∃ x i, e.sender = .exec x ∧ σ.xi x = some i ∧ i.holdsOwn = true ∧ x.creation = u)
  | .completion _ => True

theorem InboxFrom.no_new (h : InboxFrom σ σ') {q : Principal} {b' : Box V} {e : Event V} (hb' : σ'.box q = some b')
    (he : e ∈ b'.inbox) (hnc : ∀ u, e.id ≠ .comp u)
    (hnew : ∀ b, σ.box q = some b → ∀ e0 ∈ b.inbox, e0.id ≠ e.id) : False := by
  rcases h q b' e hb' he with ⟨u, hu⟩ | ⟨b, hb, e0, he0, hid⟩
  · exact hnc u hu
  · exact hnew b hb e0 he0 hid

theorem InboxFromBut.only {t : Principal} {ev : Event V} (h : InboxFromBut σ σ' t ev) {q : Principal} {b' : Box V}
    {e : Event V} (hb' : σ'.box q = some b') (he : e ∈ b'.inbox) (hnc : ∀ u, e.id ≠ .comp u)
    (hnew : ∀ b, σ.box q = some b → ∀ e0 ∈ b.inbox, e0.id ≠ e.id) : q = t ∧ e = ev := by
  rcases h q b' e hb' he with ⟨u, hu⟩ | ⟨b, hb, e0, he0, hid⟩ | hev
  · exact absurd hu (hnc u)
  · exact absurd hid (hnew b hb e0 he0)
  · exact hev

theorem take_ids (e : Event V) (b : Box V) : ∀ e' ∈ b.take e, ∃ e0 ∈ b.inbox, e0.id = e'.id :=
  fun e' h => ⟨e', take_subset b e h, rfl⟩

/-- **Authority.** Every event a step newly queues (other than an engine completion) was sent with authority. -/
theorem sent_authorized (hs : Step σ σ') {q : Principal} {b' : Box V} {e : Event V} (hb' : σ'.box q = some b')
    (he : e ∈ b'.inbox) (hnc : ∀ u, e.id ≠ .comp u)
    (hnew : ∀ b, σ.box q = some b → ∀ e0 ∈ b.inbox, e0.id ≠ e.id) : Authorized σ q e := by
  have noNew : InboxFrom σ σ' → Authorized σ q e := fun h => (h.no_new hb' he hnc hnew).elim
  cases hs with
  | join n _ =>
    exact noNew (InboxFrom.setNode σ _ _ (by simp [Box.empty]))
  | spawn p k a _ =>
    have h1 : InboxFrom σ ((σ.addOut p (σ.fresh p) (.live none)).tick p) :=
      (InboxFrom.sameInbox σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] }) (fun _ => rfl)).trans
        (InboxFrom.of_box rfl)
    have h2 := InboxFrom.setNode ((σ.addOut p (σ.fresh p) (.live none)).tick p) (.exec (p.child (σ.fresh p).n))
      ⟨Box.empty, some ⟨k, .active, true⟩⟩ (by simp [Box.empty])
    exact noNew (InboxFrom.congr rfl (h1.trans h2))
  | ask p t body hp hcan _ =>
    have hb : InboxFromBut σ (σ.doAsk p t body) t (σ.msgEv .message p none (some (σ.fresh p)) body) :=
      InboxFromBut.wrap (InboxFrom.sameInbox σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] })
        (fun _ => rfl)) (InboxFromBut.enq (σ.addOut p (σ.fresh p) (.live none)) t _) rfl
    obtain ⟨rfl, rfl⟩ := hb.only hb' he hnc hnew
    exact ⟨receives_of_active hp, hcan⟩
  | askFail p t _ _ _ | sendFail p t r _ _ _ | forwardFail p u t b _ _ _ _ _ =>
    exact noNew ((InboxFrom.sameInbox σ p (fun b => { b with pout := b.pout ++ [(σ.fresh p, .ready .failed none)] })
      (fun _ => rfl)).trans (InboxFrom.of_box rfl))
  | send p t k body r hk hp hcan _ =>
    have hb : InboxFromBut σ (σ.doSend p t k body) t (σ.msgEv k p none none body) :=
      InboxFromBut.wrap (InboxFrom.refl σ) (InboxFromBut.enq σ t _) rfl
    obtain ⟨rfl, rfl⟩ := hb.only hb' he hnc hnew
    refine ⟨receives_of_active hp, ?_⟩
    rcases hk with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · exact hcan
    · exact hcan
  | grant p q' t r _ _ => exact noNew (InboxFrom.of_box rfl)
  | forward p u t b hp _ _ hcan _ =>
    have hb : InboxFromBut σ (σ.doForward p u t) t (σ.msgEv .message p none (some u) none) :=
      InboxFromBut.wrap (InboxFrom.sameInbox σ p (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl))
        (InboxFromBut.enq _ t _) rfl
    obtain ⟨rfl, rfl⟩ := hb.only hb' he hnc hnew
    exact ⟨hp, hcan⟩
  | forwardQ p e0 u t b hp _ _ _ _ hcan _ =>
    have hb : InboxFromBut σ (σ.doForwardQ p e0 t) t (σ.msgEv .message p none e0.ref e0.body) :=
      InboxFromBut.wrap (InboxFrom.take σ p (fun b => { b with inbox := b.take e0 })
        (fun b => take_subset b e0)) (InboxFromBut.enq _ t _) rfl
    obtain ⟨rfl, rfl⟩ := hb.only hb' he hnc hnew
    exact ⟨hp, hcan⟩
  | resolve p u o body b _ _ _ =>
    exact noNew (((InboxFrom.sameInbox σ p (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
      (InboxFrom.complete _ u o p body)).trans (InboxFrom.of_box rfl))
  | resolveQ p e0 u o b _ _ _ _ _ =>
    exact noNew (((InboxFrom.take σ p (fun b => { b with inbox := b.take e0 }) (fun b => take_subset b e0)).trans
      (InboxFrom.complete _ u o p none)).trans (InboxFrom.of_box rfl))
  | withdraw p q u b _ _ _ _ _ =>
    exact noNew (((InboxFrom.sameInbox σ q (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
      (InboxFrom.complete _ u .cancelled p none)).trans (InboxFrom.of_box rfl))
  | withdrawQ p q e0 u b _ _ _ _ _ _ _ =>
    exact noNew (((InboxFrom.modBox σ q (fun b => { b with inbox := b.inbox.map (stripE u) })
      (fun b e he => by obtain ⟨e1, h1, rfl⟩ := List.mem_map.mp he; exact ⟨e1, h1, by simp⟩)).trans
      (InboxFrom.complete _ u .cancelled p none)).trans (InboxFrom.of_box rfl))
  | emit p u body b hp hb0 hu _ =>
    have hb : InboxFromBut σ (σ.doEmit p u body) u.owner (σ.msgEv .observation p (some u) none body) :=
      InboxFromBut.wrap (InboxFrom.refl σ) (InboxFromBut.enq σ u.owner _) rfl
    obtain ⟨rfl, rfl⟩ := hb.only hb' he hnc hnew
    refine ⟨hp, u, rfl, rfl, ?_⟩
    rcases hu with hu | hown
    · exact Or.inl ⟨b, hb0, hu⟩
    · exact Or.inr hown
  | admit p e0 b _ _ _ _ => exact noNew (InboxFrom.take σ p _ (fun b => take_subset b e0))
  | ignore p e0 b _ _ _ _ => exact noNew (InboxFrom.take σ p _ (fun b => take_subset b e0))
  | reflect p e0 u o b _ _ _ _ _ _ => exact noNew (InboxFrom.take σ p _ (fun b => take_subset b e0))
  | observe p e0 u b _ _ _ _ _ _ => exact noNew (InboxFrom.take σ p _ (fun b => take_subset b e0))
  | consume p u o v b _ _ _ =>
    exact noNew ((InboxFrom.sameInbox σ p (fun b => { b with pout := b.pout.filter (fun x => x.1 != u) })
      (fun _ => rfl)).trans (InboxFrom.of_box rfl))
  | control x nd i e0 c l hn _ _ _ _ =>
    have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
    exact noNew (InboxFrom.setNode σ _ _ (fun e' he' => ⟨nd.box, hb, e', take_subset _ _ he', rfl⟩))
  | beginEnd x nd i o hn _ _ =>
    have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
    exact noNew (InboxFrom.setNode σ _ _ (fun e' he' => ⟨nd.box, hb, e', he', rfl⟩))
  | finish x nd i o vF _ _ _ _ _ _ =>
    exact noNew (((InboxFrom.setNode σ _ _ (by simp [Box.empty])).trans (InboxFrom.complete _ _ _ _ _)).trans
      (InboxFrom.of_box rfl))
  | kill p b _ _ _ => exact noNew (InboxFrom.close σ b _)
  | nativeEnd x i o vF _ _ _ => exact noNew (InboxFrom.close σ x o)

/-- **No step acts without authority** (reachable form): in any reachable state, an event newly sent by a step was
    sent by a principal that may still send, with a valid ref for its target. -/
theorem reachable_sent_authorized (_hr : Reach Sys.init σ) (hs : Step σ σ') {q : Principal} {b' : Box V}
    {e : Event V} (hb' : σ'.box q = some b') (he : e ∈ b'.inbox) (hnc : ∀ u, e.id ≠ .comp u)
    (hnew : ∀ b, σ.box q = some b → ∀ e0 ∈ b.inbox, e0.id ≠ e.id) : Authorized σ q e :=
  sent_authorized hs hb' he hnc hnew

/-! ## Authority over lifecycles -/

theorem Control.apply_not_ended {c : Control} {l l' : Life} (h : c.apply l = some l') : l'.isEnded = false := by
  cases c <;> cases l <;> simp [Control.apply] at h <;> subst h <;> rfl

/-- **Nobody ends an execution without authority.** If a step ends execution `x`, then `x` finished itself in an
    orderly way, or a native worker whose subtree contains `x` ended, or a receiving principal with control authority
    over the root of a subtree containing `x` killed it. -/
theorem end_authorized (h : Inv σ) (hs : Step σ σ') {x : ExecId} {i j : XInfo} (hx : σ.xi x = some i)
    (hne : i.life.isEnded = false) (hx' : σ'.xi x = some j) (he : j.life.isEnded = true) :
    (∃ i0 o v, σ' = σ.doFinish x i0 o v) ∨
    (∃ b i0 o vb, σ.xi b = some i0 ∧ i0.kind = .native ∧ σ.inSub b x = true ∧ σ' = σ.closeSubtree b o vb) ∨
    (∃ p b, σ.receives p = true ∧ σ.can p (.exec b) .ctl = true ∧ σ.inSub b x = true ∧
      σ' = σ.closeSubtree b .cancelled none) := by
  have same : σ'.xi x = σ.xi x → False := by
    intro e; rw [e, hx] at hx'; cases hx'; rw [hne] at he; cases he
  cases hs with
  | join => exact (same (by simp [Sys.xi, upd])).elim
  | spawn p k a hp =>
    rw [spawn_xi] at hx'
    split at hx'
    · cases hx'; simp [Life.isEnded] at he
    · exact (same (by rw [spawn_xi, if_neg (by assumption)])).elim
  | ask => exact (same (by unfold Sys.doAsk; simp [Sys.enq_eq, Sys.addOut_eq])).elim
  | askFail => exact (same (by unfold Sys.doFail; simp [Sys.addOut_eq])).elim
  | send => exact (same (by unfold Sys.doSend; simp [Sys.enq_eq])).elim
  | sendFail => exact (same (by unfold Sys.doFail; simp [Sys.addOut_eq])).elim
  | grant => exact (same rfl).elim
  | forward => exact (same (by unfold Sys.doForward; simp [Sys.enq_eq])).elim
  | forwardFail => exact (same (by unfold Sys.doFail; simp [Sys.addOut_eq])).elim
  | forwardQ => exact (same (by unfold Sys.doForwardQ; simp [Sys.enq_eq])).elim
  | resolve => exact (same (by unfold Sys.doResolve; simp)).elim
  | resolveQ => exact (same (by unfold Sys.doResolveQ; simp)).elim
  | withdraw => exact (same (by unfold Sys.doWithdraw; simp)).elim
  | withdrawQ => exact (same (by unfold Sys.doWithdrawQ; simp)).elim
  | emit => exact (same (by unfold Sys.doEmit; simp [Sys.enq_eq])).elim
  | admit => exact (same (by unfold Sys.doAdmit; simp)).elim
  | ignore => exact (same (by unfold Sys.doIgnore; simp)).elim
  | reflect => exact (same (by unfold Sys.doReflect; simp)).elim
  | observe => exact (same (by unfold Sys.doObserve; simp)).elim
  | consume => exact (same (by unfold Sys.doConsume; simp)).elim
  | control y nd j0 e c l hn hj _ _ hl =>
    by_cases hxy : x = y
    · subst hxy
      simp [Sys.doControl, Sys.xi, upd] at hx'
      subst hx'
      rw [Control.apply_not_ended hl] at he; cases he
    · exact (same (by simp [Sys.doControl, Sys.xi, upd, hxy])).elim
  | beginEnd y nd j0 o' hn hj hl =>
    by_cases hxy : x = y
    · subst hxy
      simp [Sys.doBeginEnd, Sys.xi, upd] at hx'
      subst hx'; simp [Life.isEnded] at he
    · exact (same (by simp [Sys.doBeginEnd, Sys.xi, upd, hxy])).elim
  | finish y nd j0 o' vF hn hj hl =>
    by_cases hxy : x = y
    · subst hxy; exact Or.inl ⟨j0, o', vF, rfl⟩
    · refine (same ?_).elim
      unfold Sys.doFinish; dsimp only
      rw [Sys.xi_recRes, xi_complete]; simp [Sys.xi, upd, hxy]
  | kill p b hp hcan _ =>
    by_cases hin : σ.inSub b x = true
    · exact Or.inr (Or.inr ⟨p, b, hp, hcan, hin, rfl⟩)
    · refine (same ?_).elim
      rw [close_xi, hx]; simp [hin]
  | nativeEnd y j0 o' vF hy hk _ =>
    by_cases hin : σ.inSub y x = true
    · exact Or.inr (Or.inl ⟨y, j0, o', vF, hy, hk, hin, rfl⟩)
    · refine (same ?_).elim
      rw [close_xi, hx]; simp [hin]

end Entelia.Model
