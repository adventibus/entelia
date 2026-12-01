module

/-
  T8, expressiveness (core.md §13): message passing, dynamic creation, request/response and asynchronous waiting are
  expressible with the existing rules and references — no extra primitive.

  * `message_passing`: from any state, a principal with the right sends a message to a receiving target in one step.
  * `dynamic_spawn`: an active principal creates an execution (with its intent) in one step, holds its live creation
    EffectRef, and may message and control it.
  * `request_response`: from any state, a question from `p` to `t` and `t`'s answer `v` give `p` a Ready result
    `(ok, v)` in four rule steps (ask, admit, resolve, reflect).
  * `await` / `awaitAll`: waiting for one result, or joining several, is an ordinary transition: it rests while a
    result is missing and resumes, consuming the results, once they are Ready.
-/
public import Entelia.Model.Agent

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type} {σ : Sys V}

/-! ## Message passing and dynamic creation -/

/-- **Message passing.** A principal with the right sends a message to a receiving target in one step; it is queued
    at the target with its sender and body. -/
theorem message_passing {p t : Principal} (hp : σ.active p = true) (hc : σ.can p t .msg = true)
    (ht : σ.receives t = true) (body : Option V) :
    Step σ (σ.doSend p t .message body) ∧
      ∃ b, (σ.doSend p t .message body).box t = some b ∧
        ∃ e ∈ b.inbox, e.kind = .message ∧ e.sender = p ∧ e.body = body ∧ e.ref = none := by
  refine ⟨Step.send σ p t .message body .msg (Or.inl ⟨rfl, rfl⟩) hp hc ht, ?_⟩
  obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp (box_isSome_of_receives ht)
  refine ⟨{ bt with inbox := bt.inbox ++ [σ.msgEv .message p none none body] }, ?_,
    σ.msgEv .message p none none body, by simp, rfl, rfl, rfl, rfl⟩
  simp [Sys.doSend, Sys.enq_eq, hbt]

/-- **Dynamic creation.** An active principal creates an execution of either kind, with its intent, in one step. The
    new execution is Active and holds its creation EventRef; its requester holds the live creation EffectRef, and the
    new execution may message its requester. -/
theorem dynamic_spawn (h : Inv σ) {p : Principal} (hp : σ.active p = true) (k : XKind) (a : Option V) :
    Step σ (σ.doSpawn p k a) ∧
      (σ.doSpawn p k a).xi (p.child (σ.fresh p).n) = some ⟨k, .active, true⟩ ∧
      (σ.doSpawn p k a).intent (p.child (σ.fresh p).n) = a ∧
      Live (σ.doSpawn p k a) (p.child (σ.fresh p).n).creation ∧
      (σ.doSpawn p k a).can (.exec (p.child (σ.fresh p).n)) p .msg = true := by
  have hpath : ∀ y, p = .exec y → y.path ≠ [] := by
    intro y hy; subst hy
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp (node_isSome_of_active hp)
    exact (h.shape.exec y nd hnd).2.1
  have hcre : (p.child (σ.fresh p).n).creation = σ.fresh p := child_creation p _ hpath
  have hcn := spawn_child_none h hp
  have hcp : Principal.exec (p.child (σ.fresh p).n) ≠ p := by
    intro e; rw [e] at hcn; have := node_isSome_of_active hp; rw [hcn] at this; cases this
  obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp (box_isSome_of_active hp)
  have hbox : (σ.doSpawn p k a).box p = some { bp with pout := bp.pout ++ [(σ.fresh p, .live none)] } := by
    rw [spawn_box σ p k a hcp]; simp [Ne.symm hcp, hbp]
  refine ⟨Step.spawn σ p k a hp, by rw [spawn_xi]; simp, spawn_records_intent σ p k a, ?_, ?_⟩
  · rw [hcre]; exact ⟨_, none, hbox, by simp⟩
  · unfold Sys.can
    simp [Sys.doSpawn, Sys.addOut_eq]

/-! ## Request and response -/

/-- **Request/response.** From any state where an active principal `p` may message an active target `t ≠ p`, a
    question with body `q` and the answer `v` give `p` a Ready result `(ok, v)` for its interaction, by four rule steps:
    `p` asks, `t` takes the question in, `t` resolves it, the engine reflects the completion. -/
theorem request_response {p t : Principal} (hpt : p ≠ t) (hp : σ.active p = true) (hc : σ.can p t .msg = true)
    (ht : σ.active t = true) (q v : Option V) :
    ∃ σ', Reach σ σ' ∧ ∃ b, σ'.box p = some b ∧ (σ.fresh p, EStat.ready .ok v) ∈ b.pout := by
  obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp (box_isSome_of_active hp)
  obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp (box_isSome_of_active ht)
  have hrp := receives_of_active hp
  have hrt := receives_of_active ht
  have htp : t ≠ p := Ne.symm hpt
  -- 1. p asks t
  obtain ⟨u, hu⟩ : ∃ u, u = σ.fresh p := ⟨_, rfl⟩
  obtain ⟨ev, hev⟩ : ∃ ev : Event V, ev = σ.msgEv .message p none (some u) q := ⟨_, rfl⟩
  obtain ⟨σ1, h1⟩ : ∃ σ1, σ1 = σ.doAsk p t q := ⟨_, rfl⟩
  have s1 : Step σ σ1 := by subst h1; exact Step.ask σ p t q hp hc hrt
  have hb1t : σ1.box t = some { bt with inbox := bt.inbox ++ [ev] } := by
    subst h1 hev hu; simp [Sys.doAsk, Sys.enq_eq, Sys.addOut_eq, htp, hbt]
  have hb1p : σ1.box p = some { bp with pout := bp.pout ++ [(u, .live none)] } := by
    subst h1 hu; simp [Sys.doAsk, Sys.enq_eq, Sys.addOut_eq, hpt, hbp]
  have hr1 : ∀ r, σ1.receives r = σ.receives r := by intro r; subst h1; simp [Sys.doAsk, Sys.enq_eq, Sys.addOut_eq]
  -- 2. t takes the question in
  obtain ⟨σ2, h2⟩ : ∃ σ2, σ2 = σ1.doAdmit t ev := ⟨_, rfl⟩
  have s2 : Step σ1 σ2 := by subst h2; exact Step.admit σ1 t ev _ (by rw [hr1]; exact hrt) hb1t (by simp) (by rw [hev]; rfl)
  have hb2t : ∃ b2, σ2.box t = some b2 ∧ u ∈ b2.pin := by
    refine ⟨_, by subst h2; simp [Sys.doAdmit, hb1t]; rfl, ?_⟩
    simp [hev, Sys.msgEv]
  have hb2p : σ2.box p = σ1.box p := by subst h2; simp [Sys.doAdmit, hpt]
  have hr2 : ∀ r, σ2.receives r = σ.receives r := by intro r; subst h2; simp [Sys.doAdmit, hr1]
  -- 3. t resolves it with v
  obtain ⟨b2, hb2, hu2⟩ := hb2t
  obtain ⟨σ3, h3⟩ : ∃ σ3, σ3 = σ2.doResolve t u .ok v := ⟨_, rfl⟩
  have s3 : Step σ2 σ3 := by subst h3; exact Step.resolve σ2 t u .ok v b2 (by rw [hr2]; exact hrt) hb2 hu2
  have hown : u.owner = p := by rw [hu]; rfl
  obtain ⟨b3, hb3def⟩ : ∃ b3 : Box V, b3 = { bp with pout := bp.pout ++ [(u, .live none)], inbox := bp.inbox ++ [compEv u .ok t v] } := ⟨_, rfl⟩
  have hb3p : σ3.box p = some b3 := by
    subst h3 hb3def
    simp only [Sys.doResolve, Sys.box_recRes, Sys.box_markFin, Sys.box_tick]
    unfold Sys.complete
    rw [hown]
    have : (σ2.modBox t (fun b => { b with pin := b.pin.erase u })).receives p = true := by
      rw [Sys.receives_modBox, hr2]; exact hrp
    rw [if_pos this]
    simp [Sys.enq_eq, hpt, hb2p, hb1p]
  have hr3 : σ3.receives p = true := by
    subst h3; simp only [Sys.doResolve, Sys.receives_recRes, Sys.receives_markFin, Sys.receives_tick]
    unfold Sys.complete; split <;> simp [Sys.enq_eq, hr2, hrp]
  -- 4. the engine reflects the completion at p
  have hl3 : σ3.liveAt p u = true := by
    unfold Sys.liveAt; rw [hb3p, hb3def]
    exact List.any_eq_true.mpr ⟨(u, .live none), by simp, by simp [EStat.isLive]⟩
  have s4 : Step σ3 (σ3.doReflect p (compEv u .ok t v) u .ok) :=
    Step.reflect σ3 p _ u .ok b3 hr3 hb3p (by rw [hb3def]; simp) rfl rfl hl3
  refine ⟨_, Reach.tail (Reach.tail (Reach.tail (Reach.tail (Reach.refl _) s1) s2) s3) s4,
    { b3 with inbox := b3.take (compEv u .ok t v),
              pout := b3.pout.map (fun x => if x.1 = u then (u, .ready .ok (compEv u .ok t v).body) else x) },
    by simp [Sys.doReflect, hb3p], ?_⟩
  rw [← hu]
  refine List.mem_map.mpr ⟨(u, .live none), by rw [hb3def]; simp, ?_⟩
  simp [compEv]

/-! ## Waiting and joining are transitions -/

variable {S D : Type}

/-- The Ready result of `u` in a reference space, if any. -/
def readyOf (l : List (IxId × EStat V)) (u : IxId) : Option (Outcome × Option V) :=
  l.findSome? (fun y => if y.1 = u then match y.2 with | .ready o w => some (o, w) | .live _ => none else none)

/-- Wait for `u`; then continue with `k` on its result and consume it, in the same commit. -/
def await (u : IxId) (k : View V S D → Outcome → Option V → Ctx S D × List (Req V)) (v : View V S D) :
    Ctx S D × List (Req V) :=
  match readyOf v.pout u with
  | some (o, w) => ((k v o w).1, (k v o w).2 ++ [.consume u])
  | none => (v.ctx, [])

/-- **Waiting needs no primitive.** While `u` has no Ready result, `await` rests (so no commit happens:
    `rest_no_commit`); once it has one, `await` resumes on it and consumes it in the same commit. -/
theorem await_rests (u : IxId) (k : View V S D → Outcome → Option V → Ctx S D × List (Req V)) (v : View V S D)
    (h : readyOf v.pout u = none) : await u k v = (v.ctx, []) := by
  simp [await, h]

theorem await_resumes (u : IxId) (k : View V S D → Outcome → Option V → Ctx S D × List (Req V)) (v : View V S D)
    {o : Outcome} {w : Option V} (h : readyOf v.pout u = some (o, w)) :
    await u k v = ((k v o w).1, (k v o w).2 ++ [.consume u]) := by
  simp [await, h]

/-- The results of all of `us`, if every one is Ready. -/
def readyAll (l : List (IxId × EStat V)) : List IxId → Option (List (Outcome × Option V))
  | [] => some []
  | u :: us => match readyOf l u, readyAll l us with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- Join: wait for all of `us`; then continue with `k` on their results and consume them all, in one commit. -/
def awaitAll (us : List IxId) (k : View V S D → List (Outcome × Option V) → Ctx S D × List (Req V))
    (v : View V S D) : Ctx S D × List (Req V) :=
  match readyAll v.pout us with
  | some rs => ((k v rs).1, (k v rs).2 ++ us.map .consume)
  | none => (v.ctx, [])

theorem readyAll_none {l : List (IxId × EStat V)} {us : List IxId} {u : IxId} (hu : u ∈ us)
    (h : readyOf l u = none) : readyAll l us = none := by
  induction us with
  | nil => cases hu
  | cons x xs ih =>
    simp only [readyAll]
    rcases List.mem_cons.mp hu with rfl | hu'
    · rw [h]
    · cases hx : readyOf l x <;> simp [ih hu']

/-- **Joining needs no primitive.** While any of `us` has no Ready result, `awaitAll` rests; once all are Ready, it
    resumes on all their results and consumes them all in one commit. -/
theorem awaitAll_rests (us : List IxId) (k : View V S D → List (Outcome × Option V) → Ctx S D × List (Req V))
    (v : View V S D) {u : IxId} (hu : u ∈ us) (h : readyOf v.pout u = none) : awaitAll us k v = (v.ctx, []) := by
  simp [awaitAll, readyAll_none hu h]

theorem awaitAll_resumes (us : List IxId) (k : View V S D → List (Outcome × Option V) → Ctx S D × List (Req V))
    (v : View V S D) {rs : List (Outcome × Option V)} (h : readyAll v.pout us = some rs) :
    awaitAll us k v = ((k v rs).1, (k v rs).2 ++ us.map .consume) := by
  simp [awaitAll, h]

end Entelia.Model
