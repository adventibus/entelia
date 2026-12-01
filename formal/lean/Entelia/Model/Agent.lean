module

/-
  The agent model (core.md §8–§10, T4) on top of the execution model.

  * The context `X = I × L × S × D × P`. The engine stores the business part `(S, D)` (`Ctx`); `I`, `L` and the
    reference space `P = P_out × P_in` are read from Σ. The transition and the handlers see all of it, as a `View`
    built from Σ — never the queue.
  * `t : View → Ctx × Req*` returns the proposed business context and an explicit list of requests. The engine
    validates every request with exactly the guard of the corresponding execution rule (`applyReq`), and commits the
    new context together with all requests as one step, or nothing (`applyReqs`, `Commit`). A resting transition
    (`t(x) = (x, [])`) commits nothing.
  * A declared handler `h` takes a business event in (`admit`) and moves `S` along `R_h`; the program may defer an
    event (`accepts`).
  * Engine handling `Φ_e = Return ∘ t_H* ∘ h_e` runs to its return under the measure `μ`, restores `S`, and commits its
    allowed requests with the event's intake in one step. Undeclared business events get the engine's default:
    forwarded unread to the parent, or resolved Failed if that is impossible, or (without an EventRef) dropped.
  * No bypass: every other step is a non-agent principal's own step or one of the engine's protocol rules
    (Actors.lean). The isolation theorems below show that an agent's counter, `P_in` and Ready results change only
    through its own transition, handler, engine handling or default.
  * Every commit increments the agent's revision, which Durability.lean uses against stale proposals.
-/
public import Entelia.Model.Actors

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type}

/-! ## Requests and their validation -/

/-- What a transition may request (core.md §8). -/
inductive Req (V : Type) where
  | ask (t : Principal) (body : Option V)
  | spawn (k : XKind) (a : Option V)
  | send (t : Principal) (k : Kind) (body : Option V) (r : Right)
  | grant (q t : Principal) (r : Right)
  | forward (u : IxId) (t : Principal)
  | resolve (u : IxId) (o : Outcome) (body : Option V)
  | emit (u : IxId) (body : Option V)
  | consume (u : IxId)
  | kill (b : ExecId)
  /-- withdraw a live request (M21); the engine locates the EventRef's holder -/
  | withdraw (u : IxId)
  | beginEnd (o : Outcome)

/-- The right a send needs: a message needs `msg`, a control needs `ctl`. -/
def validKR : Kind → Right → Bool
  | .message, .msg => true
  | .control _, .ctl => true
  | _, _ => false

theorem validKR_spec {k : Kind} {r : Right} (h : validKR k r = true) :
    k = .message ∧ r = .msg ∨ ∃ c, k = .control c ∧ r = .ctl := by
  cases k <;> cases r <;> simp_all [validKR]

namespace Sys

/-- Does execution `x` still hold its own creation EventRef `u`? -/
def ownRef (σ : Sys V) (x : ExecId) (u : IxId) : Prop := ∃ i, σ.xi x = some i ∧ i.holdsOwn = true ∧ x.creation = u

instance (σ : Sys V) (x : ExecId) (u : IxId) : Decidable (σ.ownRef x u) :=
  match h : σ.xi x with
  | some i =>
    if hh : i.holdsOwn = true ∧ x.creation = u then isTrue ⟨i, h, hh.1, hh.2⟩
    else isFalse (fun ⟨j, hj, h1, h2⟩ => by rw [h] at hj; cases hj; exact hh ⟨h1, h2⟩)
  | none => isFalse (fun ⟨j, hj, _⟩ => by rw [h] at hj; cases hj)

/-- Where `u`'s EventRef is (M21): the principal holding it in `P_in` (`none`), or with the queued event carrying it.
    Every principal that can hold one is an execution or the target of a grant. -/
def holderOf (σ : Sys V) (u : IxId) : Option (Principal × Option (Event V)) :=
  ((σ.execs.map Principal.exec) ++ σ.grants.map (·.2.1)).findSome? (fun q =>
    match σ.box q with
    | some b => if u ∈ b.pin then some (q, none) else (b.inbox.find? (·.ref == some u)).map (fun e => (q, some e))
    | none => none)

/-- The engine validates one request of execution `x` with exactly the guard of its execution rule, and applies it.
    A request to a target that cannot receive gets its Failed pair at once. `none`: the request is invalid. -/
def applyReq (σ : Sys V) (x : ExecId) : Req V → Option (Sys V)
  | .ask t body =>
    if σ.active (.exec x) = true ∧ σ.can (.exec x) t .msg = true then
      some (if σ.receives t = true then σ.doAsk (.exec x) t body else σ.doFail (.exec x))
    else none
  | .spawn k a => if σ.active (.exec x) = true then some (σ.doSpawn (.exec x) k a) else none
  | .send t k body r =>
    if validKR k r = true ∧ σ.active (.exec x) = true ∧ σ.can (.exec x) t r = true then
      some (if σ.receives t = true then σ.doSend (.exec x) t k body else σ.doFail (.exec x))
    else none
  | .grant q t r =>
    if σ.receives (.exec x) = true ∧ σ.can (.exec x) t r = true then some (σ.doGrant (.exec x) q t r) else none
  | .forward u t =>
    match σ.box (.exec x) with
    | some b =>
      if σ.receives (.exec x) = true ∧ u ∈ b.pin ∧ σ.can (.exec x) t .msg = true then
        some (if σ.receives t = true then σ.doForward (.exec x) u t else σ.doFail (.exec x))
      else none
    | none => none
  | .resolve u o body =>
    match σ.box (.exec x) with
    | some b => if σ.receives (.exec x) = true ∧ u ∈ b.pin then some (σ.doResolve (.exec x) u o body) else none
    | none => none
  | .emit u body =>
    match σ.box (.exec x) with
    | some b =>
      if σ.receives (.exec x) = true ∧ (u ∈ b.pin ∨ σ.ownRef x u) ∧ σ.receives u.owner = true then
        some (σ.doEmit (.exec x) u body)
      else none
    | none => none
  | .consume u =>
    match σ.box (.exec x) with
    | some b =>
      if σ.computing (.exec x) = true ∧ ∃ y ∈ b.pout, y.1 = u ∧ y.2.isLive = false then some (σ.doConsume (.exec x) u)
      else none
    | none => none
  | .kill b =>
    if σ.receives (.exec x) = true ∧ σ.can (.exec x) (.exec b) .ctl = true ∧ σ.receives (.exec b) = true then
      some (σ.closeSubtree b .cancelled none)
    -- M21: killing a target that has already ended is a no-op, so a race with an unreflected end refuses nothing
    else if σ.receives (.exec x) = true ∧ (σ.xi b).isSome = true ∧ σ.receives (.exec b) = false then some σ
    else none
  | .withdraw u =>
    match σ.holderOf u with
    | some (q, none) =>
      match σ.box q with
      | some b =>
        if σ.receives (.exec x) = true ∧ u.owner = .exec x ∧ σ.receives q = true ∧ u ∈ b.pin then
          some (σ.doWithdraw (.exec x) q u)
        else none
      | none => none
    | some (q, some _) =>
      match σ.box q with
      | some b =>
        match b.inbox.find? (fun e => e.ref == some u) with
        | some e =>
          if σ.receives (.exec x) = true ∧ u.owner = .exec x ∧ σ.receives q = true ∧ e.kind = .message then
            some (σ.doWithdrawQ (.exec x) q u)
          else none
        | none => none
      | none => none
    | none => none
  | .beginEnd o =>
    match σ.node (.exec x) with
    | some nd =>
      match nd.x with
      | some i => if i.life = .active then some (σ.doBeginEnd x nd i o) else none
      | none => none
    | none => none

/-- A batch: every request is validated against the state the previous ones left; all apply, or none. -/
def applyReqs (σ : Sys V) (x : ExecId) : List (Req V) → Option (Sys V)
  | [] => some σ
  | r :: rs => (σ.applyReq x r).bind (fun σ1 => σ1.applyReqs x rs)

end Sys

/-! ## Batches are chains of actor steps -/

theorem Reach.head {σ σ1 σ' : Sys V} (hs : Step σ σ1) (hr : Reach σ1 σ') : Reach σ σ' := by
  induction hr with
  | refl => exact Reach.tail (Reach.refl _) hs
  | tail _ hs' ih => exact Reach.tail ih hs'

theorem Reach.trans {σ σ1 σ' : Sys V} (h1 : Reach σ σ1) (h2 : Reach σ1 σ') : Reach σ σ' := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Reach.tail ih hs

/-- **Validation is sound.** An accepted request of `x` is an actor step of `x`. -/
theorem applyReq_actor {σ σ' : Sys V} {x : ExecId} {r : Req V} (h : σ.applyReq x r = some σ') :
    ActorStep (.exec x) σ σ' ∨ σ' = σ := by
  cases r with
  | ask t body =>
    simp only [Sys.applyReq] at h
    split at h
    · next hg =>
      cases h
      split
      · exact Or.inl <| ActorStep.ask σ t body hg.1 hg.2 (by assumption)
      · exact Or.inl <| ActorStep.askFail σ t hg.1 hg.2 (by simpa using (by assumption : ¬ σ.receives t = true))
    · cases h
  | spawn k a =>
    simp only [Sys.applyReq] at h
    split at h
    · cases h; exact Or.inl <| ActorStep.spawn σ k a (by assumption)
    · cases h
  | send t k body r =>
    simp only [Sys.applyReq] at h
    split at h
    · next hg =>
      cases h
      split
      · exact Or.inl <| ActorStep.send σ t k body r (validKR_spec hg.1) hg.2.1 hg.2.2 (by assumption)
      · exact Or.inl <| ActorStep.sendFail σ t r hg.2.1 hg.2.2 (by simpa using (by assumption : ¬ σ.receives t = true))
    · cases h
  | grant q t r =>
    simp only [Sys.applyReq] at h
    split at h
    · next hg => cases h; exact Or.inl <| ActorStep.grant σ q t r hg.1 hg.2
    · cases h
  | forward u t =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h
        split
        · exact Or.inl <| ActorStep.forward σ u t b hg.1 hb hg.2.1 hg.2.2 (by assumption)
        · exact Or.inl <| ActorStep.forwardFail σ u t b hg.1 hb hg.2.1 hg.2.2
            (by simpa using (by assumption : ¬ σ.receives t = true))
      · cases h
    · cases h
  | resolve u o body =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg => cases h; exact Or.inl <| ActorStep.resolve σ u o body b hg.1 hb hg.2
      · cases h
    · cases h
  | emit u body =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h
        refine Or.inl (ActorStep.emit σ u body b hg.1 hb ?_ hg.2.2)
        rcases hg.2.1 with hu | ⟨i, hi, ho, hc⟩
        · exact Or.inl hu
        · exact Or.inr ⟨x, i, rfl, hi, ho, hc⟩
      · cases h
    · cases h
  | consume u =>
    simp only [Sys.applyReq] at h
    split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h
        obtain ⟨⟨w, st⟩, hy, hw, hl⟩ := hg.2
        simp only at hw hl; subst hw
        cases st with
        | live d => simp [EStat.isLive] at hl
        | ready o v => exact Or.inl <| ActorStep.consume σ w o v b hg.1 hb hy
      · cases h
    · cases h
  | kill b =>
    simp only [Sys.applyReq] at h
    split at h
    · next hg => cases h; exact Or.inl (ActorStep.kill σ b hg.1 hg.2.1 hg.2.2)
    · split at h
      · cases h; exact Or.inr rfl
      · cases h
  | withdraw u =>
    simp only [Sys.applyReq] at h
    split at h
    · split at h
      · split at h
        · next hg => cases h; exact Or.inl (ActorStep.withdraw σ _ u _ hg.1 hg.2.1 hg.2.2.1 (by assumption) hg.2.2.2)
        · cases h
      · cases h
    · split at h
      · split at h
        · next e hf =>
          split at h
          · next hg =>
            cases h
            have hm := List.mem_of_find?_eq_some hf
            have hr : e.ref = some u := by simpa using List.find?_some hf
            exact Or.inl (ActorStep.withdrawQ σ _ e u _ hg.1 hg.2.1 hg.2.2.1 (by assumption) hm hg.2.2.2 hr)
          · cases h
        · cases h
      · cases h
    · cases h
  | beginEnd o =>
    simp only [Sys.applyReq] at h
    split at h
    · next nd hn =>
      split at h
      · next i hi =>
        split at h
        · next hl => cases h; exact Or.inl <| ActorStep.beginEnd σ x nd i o rfl hn hi hl
        · cases h
      · cases h
    · cases h



/-- A run of actor steps of one execution. -/
inductive Chain (x : ExecId) : Sys V → Sys V → Prop where
  | nil (σ : Sys V) : Chain x σ σ
  | cons {σ σ1 σ' : Sys V} : ActorStep (.exec x) σ σ1 → Chain x σ1 σ' → Chain x σ σ'

theorem applyReqs_chain {σ σ' : Sys V} {x : ExecId} {rs : List (Req V)} (h : σ.applyReqs x rs = some σ') :
    Chain x σ σ' := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqs] at h; subst h; exact Chain.nil _
  | cons r rs ih =>
    simp only [Sys.applyReqs, Option.bind_eq_some_iff] at h
    obtain ⟨σ1, h1, h2⟩ := h
    rcases applyReq_actor h1 with hs | e
    · exact Chain.cons hs (ih h2)
    · subst e; exact ih h2

namespace Chain
variable {x : ExecId} {σ σ' : Sys V}

theorem reach (h : Chain x σ σ') : Reach σ σ' := by
  induction h with
  | nil => exact Reach.refl _
  | cons hs _ ih => exact Reach.head hs.step ih

theorem ctr_other (h : Chain x σ σ') {q : Principal} (hq : q ≠ .exec x) : σ'.ctr q = σ.ctr q := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [ih, hs.ctr_other hq]

theorem ctr_le (h : Chain x σ σ') (q : Principal) : σ.ctr q ≤ σ'.ctr q := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hs _ ih => exact Nat.le_trans (hs.ctr_le q) ih

theorem pinSub (h : Chain x σ σ') : PinSub σ σ' := by
  induction h with
  | nil => exact PinSub.refl _
  | cons hs _ ih => exact hs.pinSub.trans ih

theorem inv (h : Chain x σ σ') (hi : Inv σ) : Inv σ' := inv_reach h.reach hi

theorem ended (h : Chain x σ σ') (hi : Inv σ) {q : Principal} (he : EndedAt σ q) : EndedAt σ' q := by
  induction h with
  | nil => exact he
  | cons hs _ ih => exact ih (inv_step hi hs.step) (he.step hi hs.step)

/-- Another principal's Ready results survive a batch of `x`, unless the batch ends that principal. -/
theorem ready (h : Chain x σ σ') (hi : Inv σ) {q : Principal} (hq : q ≠ .exec x) {u : IxId} {o : Outcome}
    {v : Option V} (hr : HasReady σ q u o v) : HasReady σ' q u o v ∨ EndedAt σ' q := by
  induction h with
  | nil => exact Or.inl hr
  | cons hs hc ih =>
    rcases hs.ready hi hr with h1 | h1 | ⟨h1, -⟩
    · exact ih (inv_step hi hs.step) h1
    · exact Or.inr (hc.ended (inv_step hi hs.step) h1)
    · exact absurd h1 hq

theorem keepMsg (h : Chain x σ σ') (hi : Inv σ) {q : Principal} (hq : q ≠ .exec x) : KeepMsg σ σ' q := by
  induction h with
  | nil => exact KeepMsg.of_box rfl
  | cons hs hc ih =>
    exact (hs.keepMsg hi hq).trans (ih (inv_step hi hs.step)) (fun he => hc.ended (inv_step hi hs.step) he)

end Chain

/-- **Batch soundness.** An accepted batch is a run of execution steps. -/
theorem applyReqs_reach {σ σ' : Sys V} {x : ExecId} {rs : List (Req V)} (h : σ.applyReqs x rs = some σ') :
    Reach σ σ' := (applyReqs_chain h).reach

/-- **All or nothing.** A batch whose prefix is rejected is rejected as a whole. -/
theorem applyReqs_append_none {σ : Sys V} {x : ExecId} {rs1 : List (Req V)} (rs2 : List (Req V))
    (h : σ.applyReqs x rs1 = none) : σ.applyReqs x (rs1 ++ rs2) = none := by
  induction rs1 generalizing σ with
  | nil => simp [Sys.applyReqs] at h
  | cons r rs ih =>
    simp only [Sys.applyReqs, List.cons_append] at h ⊢
    cases h1 : σ.applyReq x r with
    | none => rfl
    | some σ1 => rw [h1] at h; exact ih h

/-- A batch splits at any point into two batches that apply in sequence. -/
theorem applyReqs_append {σ σ' : Sys V} {x : ExecId} {rs1 rs2 : List (Req V)}
    (h : σ.applyReqs x (rs1 ++ rs2) = some σ') : ∃ σm, σ.applyReqs x rs1 = some σm ∧ σm.applyReqs x rs2 = some σ' := by
  induction rs1 generalizing σ with
  | nil => exact ⟨σ, rfl, h⟩
  | cons r rs ih =>
    simp only [Sys.applyReqs, List.cons_append, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨σ1, h1, h2⟩ := h
    obtain ⟨σm, h3, h4⟩ := ih h2
    exact ⟨σm, ⟨σ1, h1, h3⟩, h4⟩

/-- **A transition cannot mint a ref.** A resolve or forward is accepted only for an EventRef the agent holds. -/
theorem applyReq_resolve_held {σ σ' : Sys V} {x : ExecId} {u : IxId} {o : Outcome} {body : Option V}
    (h : σ.applyReq x (.resolve u o body) = some σ') : ∃ b, σ.box (.exec x) = some b ∧ u ∈ b.pin := by
  simp only [Sys.applyReq] at h
  split at h
  · next b hb => split at h
                 · next hg => exact ⟨b, hb, hg.2⟩
                 · cases h
  · cases h

theorem applyReq_forward_held {σ σ' : Sys V} {x : ExecId} {u : IxId} {t : Principal}
    (h : σ.applyReq x (.forward u t) = some σ') : ∃ b, σ.box (.exec x) = some b ∧ u ∈ b.pin := by
  simp only [Sys.applyReq] at h
  split at h
  · next b hb => split at h
                 · next hg => exact ⟨b, hb, hg.2.1⟩
                 · cases h
  · cases h

/-! ## Ready results under the requests engine handling may make -/

/-- Requests engine handling may make: it must not wait, so only send, forward, resolve and notify (core.md §9). -/
def allowedH : Req V → Bool
  | .send .. | .forward .. | .resolve .. | .emit .. => true
  | _ => false

theorem keep_fail (σ : Sys V) (p : Principal) : KeepReady σ (σ.doFail p) :=
  (KeepReady.addOut σ p _ _).trans (KeepReady.of_box rfl)

theorem applyReq_allowed_keep {σ σ' : Sys V} {x : ExecId} {r : Req V} (hr : allowedH r = true)
    (h : σ.applyReq x r = some σ') : KeepReady σ σ' := by
  cases r with
  | send t k body r =>
    simp only [Sys.applyReq] at h; split at h
    · cases h; split
      · exact (KeepReady.sameOut σ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv k (.exec x) none none body] })
          (fun _ => rfl)).trans (KeepReady.of_box rfl)
      · exact keep_fail σ _
    · cases h
  | forward u t =>
    simp only [Sys.applyReq] at h; split at h
    · split at h
      · cases h; split
        · exact ((KeepReady.sameOut σ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
            (KeepReady.sameOut _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message (.exec x) none (some u) none] })
              (fun _ => rfl))).trans (KeepReady.of_box rfl)
        · exact keep_fail σ _
      · cases h
    · cases h
  | resolve u o body =>
    simp only [Sys.applyReq] at h; split at h
    · split at h
      · cases h
        exact ((KeepReady.sameOut σ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
          (KeepReady.complete _ u o _ body)).trans (KeepReady.of_box rfl)
      · cases h
    · cases h
  | emit u body =>
    simp only [Sys.applyReq] at h; split at h
    · split at h
      · cases h
        exact (KeepReady.sameOut σ u.owner
          (fun b => { b with inbox := b.inbox ++ [σ.msgEv .observation (.exec x) (some u) none body] })
          (fun _ => rfl)).trans (KeepReady.of_box rfl)
      · cases h
    · cases h
  | _ => simp [allowedH] at hr

theorem applyReqs_allowed_keep {σ σ' : Sys V} {x : ExecId} {rs : List (Req V)} (hr : ∀ r ∈ rs, allowedH r = true)
    (h : σ.applyReqs x rs = some σ') : KeepReady σ σ' := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqs] at h; subst h; exact fun _ _ _ _ h => h
  | cons r rs ih =>
    simp only [Sys.applyReqs, Option.bind_eq_some_iff] at h
    obtain ⟨σ1, h1, h2⟩ := h
    exact (applyReq_allowed_keep (hr r (List.mem_cons_self ..)) h1).trans
      (ih (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')) h2)

/-! ## Engine handling's own requests: the engine settles their failures -/

namespace Sys

/-- The engine validates a request made by engine handling for agent `x`. Engine handling may only send (while the agent
    is Active), forward, resolve and notify, and it settles the failure of its own effects itself: a forward to a target
    that no longer receives resolves the EventRef as Failed; a send that cannot be registered finishes its own Failed
    pair at once; a notification to an owner that no longer receives is dropped. So engine handling never leaves a
    Ready result for the transition to clean up. -/
def applyReqE (σ : Sys V) (x : ExecId) : Req V → Option (Sys V)
  | .send t k body r =>
    if validKR k r = true ∧ σ.active (.exec x) = true ∧ σ.can (.exec x) t r = true then
      some (if σ.receives t = true then σ.doSend (.exec x) t k body
            else (σ.doFail (.exec x)).doConsume (.exec x) (σ.fresh (.exec x)))
    else none
  | .forward u t =>
    match σ.box (.exec x) with
    | some b =>
      if σ.receives (.exec x) = true ∧ u ∈ b.pin ∧ σ.can (.exec x) t .msg = true then
        some (if σ.receives t = true then σ.doForward (.exec x) u t else σ.doResolve (.exec x) u .failed none)
      else none
    | none => none
  | .resolve u o body =>
    match σ.box (.exec x) with
    | some b => if σ.receives (.exec x) = true ∧ u ∈ b.pin then some (σ.doResolve (.exec x) u o body) else none
    | none => none
  | .emit u body =>
    match σ.box (.exec x) with
    | some b =>
      if σ.receives (.exec x) = true ∧ (u ∈ b.pin ∨ σ.ownRef x u) then
        some (if σ.receives u.owner = true then σ.doEmit (.exec x) u body else σ)
      else none
    | none => none
  | _ => none

def applyReqsE (σ : Sys V) (x : ExecId) : List (Req V) → Option (Sys V)
  | [] => some σ
  | r :: rs => (σ.applyReqE x r).bind (fun σ1 => σ1.applyReqsE x rs)

end Sys

theorem active_computing {σ : Sys V} {p : Principal} (h : σ.active p = true) : σ.computing p = true := by
  unfold Sys.active at h; unfold Sys.computing
  cases hn : σ.node p with
  | none => rw [hn] at h; cases h
  | some nd =>
    rw [hn] at h; simp only at h ⊢
    cases hx : nd.x with
    | none => rfl
    | some i => rw [hx] at h; simp only at h; cases hl : i.life <;> simp_all

theorem doFail_ready (σ : Sys V) (p : Principal) {b : Box V} (hb : σ.box p = some b) :
    ∃ b', (σ.doFail p).box p = some b' ∧ (σ.fresh p, EStat.ready .failed none) ∈ b'.pout :=
  ⟨{ b with pout := b.pout ++ [(σ.fresh p, .ready .failed none)] }, by simp [Sys.doFail, Sys.addOut_eq, hb], by simp⟩

theorem doFail_computing (σ : Sys V) (p q : Principal) : (σ.doFail p).computing q = σ.computing q := by
  show (σ.addOut p (σ.fresh p) (.ready .failed none)).computing q = σ.computing q
  rw [Sys.addOut_eq, Sys.computing_modBox]

/-- Every request engine handling makes is a run of actor steps of the agent. -/
theorem applyReqE_chain {σ σ' : Sys V} {x : ExecId} {r : Req V} (h : σ.applyReqE x r = some σ') : Chain x σ σ' := by
  cases r with
  | send t k body r =>
    simp only [Sys.applyReqE] at h; split at h
    · next hg =>
      cases h; split
      · exact Chain.cons (ActorStep.send σ t k body r (validKR_spec hg.1) hg.2.1 hg.2.2 (by assumption)) (Chain.nil _)
      · obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp (box_isSome_of_active hg.2.1)
        obtain ⟨b', hb', hx⟩ := doFail_ready σ (.exec x) hbp
        exact Chain.cons (ActorStep.sendFail σ t r hg.2.1 hg.2.2 (by simpa using (by assumption : ¬ σ.receives t = true)))
          (Chain.cons (ActorStep.consume _ _ .failed none b' (by rw [doFail_computing]; exact active_computing hg.2.1)
            hb' hx) (Chain.nil _))
    · cases h
  | forward u t =>
    simp only [Sys.applyReqE] at h; split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h; split
        · exact Chain.cons (ActorStep.forward σ u t b hg.1 hb hg.2.1 hg.2.2 (by assumption)) (Chain.nil _)
        · exact Chain.cons (ActorStep.resolve σ u .failed none b hg.1 hb hg.2.1) (Chain.nil _)
      · cases h
    · cases h
  | resolve u o body =>
    simp only [Sys.applyReqE] at h; split at h
    · next b hb =>
      split at h
      · next hg => cases h; exact Chain.cons (ActorStep.resolve σ u o body b hg.1 hb hg.2) (Chain.nil _)
      · cases h
    · cases h
  | emit u body =>
    simp only [Sys.applyReqE] at h; split at h
    · next b hb =>
      split at h
      · next hg =>
        cases h; split
        · refine Chain.cons (ActorStep.emit σ u body b hg.1 hb ?_ (by assumption)) (Chain.nil _)
          rcases hg.2 with hu | ⟨i, hi, ho, hc⟩
          · exact Or.inl hu
          · exact Or.inr ⟨x, i, rfl, hi, ho, hc⟩
        · exact Chain.nil _
      · cases h
    · cases h
  | _ => simp [Sys.applyReqE] at h

theorem applyReqsE_chain {σ σ' : Sys V} {x : ExecId} {rs : List (Req V)} (h : σ.applyReqsE x rs = some σ') :
    Chain x σ σ' := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqsE] at h; subst h; exact Chain.nil _
  | cons r rs ih =>
    simp only [Sys.applyReqsE, Option.bind_eq_some_iff] at h
    obtain ⟨σ1, h1, h2⟩ := h
    have c1 := applyReqE_chain h1
    clear h1
    induction c1 with
    | nil => exact ih h2
    | cons hs _ ihc => exact Chain.cons hs (ihc h2)

/-- No Ready result appears at `q` that was not there before. -/
def NoNewReady (σ σ' : Sys V) (q : Principal) : Prop := ∀ w o v, HasReady σ' q w o v → HasReady σ q w o v

theorem NoNewReady.trans {σ1 σ2 σ3 : Sys V} {q : Principal} (h1 : NoNewReady σ1 σ2 q) (h2 : NoNewReady σ2 σ3 q) :
    NoNewReady σ1 σ3 q := fun w o v h => h1 w o v (h2 w o v h)

theorem nnr_of_box {σ σ' : Sys V} {q : Principal} (hb : σ'.box = σ.box) : NoNewReady σ σ' q := by
  intro w o v ⟨b, h, hx⟩; exact ⟨b, by rw [← hb]; exact h, hx⟩

theorem nnr_modBox (σ : Sys V) (p q : Principal) (f : Box V → Box V)
    (hf : ∀ b, ∀ y ∈ (f b).pout, y.2.isLive = false → y ∈ b.pout) : NoNewReady σ (σ.modBox p f) q := by
  intro w o v ⟨b', hb', hx⟩
  rw [Sys.box_modBox] at hb'; split at hb'
  · next e => subst e; obtain ⟨b, h0, rfl⟩ := Option.map_eq_some_iff.mp hb'; exact ⟨b, h0, hf b _ hx rfl⟩
  · exact ⟨b', hb', hx⟩

theorem nnr_same (σ : Sys V) (p q : Principal) (f : Box V → Box V) (hf : ∀ b, (f b).pout = b.pout) :
    NoNewReady σ (σ.modBox p f) q := nnr_modBox σ p q f (fun b y hy _ => by rw [hf b] at hy; exact hy)

theorem nnr_complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (b : Option V) (q : Principal) :
    NoNewReady σ (σ.complete u o s b) q := by
  unfold Sys.complete; split
  · rw [Sys.enq_eq]; exact nnr_same σ _ q _ (fun _ => rfl)
  · exact nnr_of_box rfl

theorem nnr_addOutLive (σ : Sys V) (p q : Principal) (w : IxId) (d : Option V) :
    NoNewReady σ (σ.addOut p w (.live d)) q := by
  rw [Sys.addOut_eq]
  refine nnr_modBox σ p q _ (fun b y hy hl => ?_)
  rcases List.mem_append.mp hy with hy | hy
  · exact hy
  · simp at hy; subst hy; simp [EStat.isLive] at hl

/-- **Engine handling leaves no Ready result for the transition.** Every request engine handling makes adds no Ready
    result to the agent's references (a failed send's own pair is finished in the same commit). -/
theorem applyReqE_noNewReady {σ σ' : Sys V} {x : ExecId} {r : Req V} (h : σ.applyReqE x r = some σ') :
    NoNewReady σ σ' (.exec x) := by
  cases r with
  | send t k body r =>
    simp only [Sys.applyReqE] at h; split at h
    · cases h; split
      · unfold Sys.doSend
        exact ((nnr_same σ t _ (fun b => { b with inbox := b.inbox ++ [σ.msgEv k (.exec x) none none body] })
          (fun _ => rfl)).trans (nnr_of_box rfl))
      · intro w o v ⟨b', hb', hx⟩
        unfold Sys.doConsume at hb'
        simp only [Sys.box_markFin, Sys.box_modBox, if_pos rfl] at hb'
        obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb'
        obtain ⟨hx1, hne⟩ := List.mem_filter.mp hx
        simp [Sys.doFail, Sys.addOut_eq] at hb1
        obtain ⟨b0, hb0, rfl⟩ := hb1
        rcases List.mem_append.mp hx1 with h0 | h0
        · exact ⟨b0, hb0, h0⟩
        · simp at h0; obtain ⟨rfl, -⟩ := h0; simp at hne
    · cases h
  | forward u t =>
    simp only [Sys.applyReqE] at h; split at h
    · split at h
      · cases h; split
        · unfold Sys.doForward
          exact ((nnr_same σ _ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
            (nnr_same _ t _ (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message (.exec x) none (some u) none] })
              (fun _ => rfl))).trans (nnr_of_box rfl)
        · unfold Sys.doResolve
          exact ((nnr_same σ _ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
            (nnr_complete _ u .failed _ none _)).trans (nnr_of_box rfl)
      · cases h
    · cases h
  | resolve u o body =>
    simp only [Sys.applyReqE] at h; split at h
    · split at h
      · cases h; unfold Sys.doResolve
        exact ((nnr_same σ _ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
          (nnr_complete _ u o _ body _)).trans (nnr_of_box rfl)
      · cases h
    · cases h
  | emit u body =>
    simp only [Sys.applyReqE] at h; split at h
    · split at h
      · cases h; split
        · unfold Sys.doEmit
          exact (nnr_same σ u.owner _ (fun b => { b with inbox := b.inbox ++ [σ.msgEv .observation (.exec x) (some u) none body] })
            (fun _ => rfl)).trans (nnr_of_box rfl)
        · exact nnr_of_box rfl
      · cases h
    · cases h
  | _ => simp [Sys.applyReqE] at h

theorem applyReqsE_noNewReady {σ σ' : Sys V} {x : ExecId} {rs : List (Req V)} (h : σ.applyReqsE x rs = some σ') :
    NoNewReady σ σ' (.exec x) := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqsE] at h; subst h; exact fun _ _ _ h => h
  | cons r rs ih =>
    simp only [Sys.applyReqsE, Option.bind_eq_some_iff] at h
    obtain ⟨σ1, h1, h2⟩ := h
    exact (applyReqE_noNewReady h1).trans (ih h2)

/-- Engine handling keeps the agent's existing Ready results (the only one it removes is its own new Failed pair). -/
theorem applyReqE_keep {σ σ' : Sys V} (hi : Inv σ) {x : ExecId} {r : Req V} (h : σ.applyReqE x r = some σ') :
    KeepReady σ σ' := by
  have viaChain : ∀ q w o v, HasReady σ q w o v → q ≠ .exec x → HasReady σ' q w o v ∨ EndedAt σ' q := fun q w o v hr hq =>
    (applyReqE_chain h).ready hi hq hr
  intro q w o v hr
  cases r with
  | send t k body r =>
    simp only [Sys.applyReqE] at h; split at h
    · cases h; split
      · exact (KeepReady.sameOut σ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv k (.exec x) none none body] })
          (fun _ => rfl) |>.trans (KeepReady.of_box rfl)) q w o v hr
      · obtain ⟨b, hb, hx⟩ := hr
        have hborn := hi.pout_born hb hx
        have hne : w ≠ σ.fresh (.exec x) := fun e => fresh_unborn (σ := σ) (.exec x) (by rw [← e]; exact hborn)
        have h1 := keep_fail σ (.exec x) q w o v ⟨b, hb, hx⟩
        obtain ⟨b1, hb1, hx1⟩ := h1
        by_cases e : q = .exec x
        · subst e
          refine ⟨{ b1 with pout := b1.pout.filter (fun y => y.1 != σ.fresh (.exec x)) }, ?_,
            List.mem_filter.mpr ⟨hx1, by simp only [bne_iff_ne, ne_eq]; exact hne⟩⟩
          unfold Sys.doConsume; rw [Sys.box_markFin, Sys.box_modBox, if_pos rfl, hb1]; rfl
        · exact ⟨b1, by unfold Sys.doConsume; rw [Sys.box_markFin, Sys.box_modBox, if_neg e]; exact hb1, hx1⟩
    · cases h
  | forward u t =>
    simp only [Sys.applyReqE] at h; split at h
    · split at h
      · cases h; split
        · unfold Sys.doForward
          exact (((KeepReady.sameOut σ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
            (KeepReady.sameOut _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message (.exec x) none (some u) none] })
              (fun _ => rfl))).trans (KeepReady.of_box rfl)) q w o v hr
        · unfold Sys.doResolve
          exact (((KeepReady.sameOut σ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
            (KeepReady.complete _ u .failed _ none)).trans (KeepReady.of_box rfl)) q w o v hr
      · cases h
    · cases h
  | resolve u o' body =>
    simp only [Sys.applyReqE] at h; split at h
    · split at h
      · cases h; unfold Sys.doResolve
        exact (((KeepReady.sameOut σ _ (fun b => { b with pin := b.pin.erase u }) (fun _ => rfl)).trans
          (KeepReady.complete _ u o' _ body)).trans (KeepReady.of_box rfl)) q w o v hr
      · cases h
    · cases h
  | emit u body =>
    simp only [Sys.applyReqE] at h; split at h
    · split at h
      · cases h; split
        · unfold Sys.doEmit
          exact ((KeepReady.sameOut σ u.owner (fun b => { b with inbox := b.inbox ++ [σ.msgEv .observation (.exec x) (some u) none body] })
            (fun _ => rfl)).trans (KeepReady.of_box rfl)) q w o v hr
        · exact hr
      · cases h
    · cases h
  | _ => simp [Sys.applyReqE] at h

theorem applyReqsE_keep {σ σ' : Sys V} (hi : Inv σ) {x : ExecId} {rs : List (Req V)} (h : σ.applyReqsE x rs = some σ') :
    KeepReady σ σ' := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqsE] at h; subst h; exact fun _ _ _ _ h => h
  | cons r rs ih =>
    simp only [Sys.applyReqsE, Option.bind_eq_some_iff] at h
    obtain ⟨σ1, h1, h2⟩ := h
    exact (applyReqE_keep hi h1).trans (ih (inv_reach (applyReqE_chain h1).reach hi) h2)

/-! ## Agent programs -/

/-- The business part of an agent's context, `(S, D)`: what the engine stores for it. -/
structure Ctx (S D : Type) where
  s : S
  d : D

/-- The whole context `X = I × L × S × D × P` as a transition sees it: identity, lifecycle, business context, and the
    reference space — its EventRefs (`P_in`) and its EffectRefs with their Live/Ready state (`P_out`) — plus its next
    interaction number. Built from Σ, never stored; it contains no queue. -/
structure View (V S D : Type) where
  id : ExecId
  life : Life
  ctx : Ctx S D
  pin : List IxId
  pout : List (IxId × EStat V)
  next : Nat
  /-- the SendRefs the execution holds (M4): the principals it may message or control by delegation, read-only -/
  rights : List (Principal × Right)

variable {S D : Type}

/-- The SendRefs execution `x` holds (M4): the delegated rights granted to it. -/
def Sys.rightsOf (σ : Sys V) (x : ExecId) : List (Principal × Right) :=
  σ.grants.filterMap (fun g => if g.1 = .exec x then some (g.2.1, g.2.2) else none)

/-- The view of execution `x` with business context `c`. -/
def Sys.view (σ : Sys V) (x : ExecId) (c : Ctx S D) : Option (View V S D) :=
  match σ.xi x, σ.box (.exec x) with
  | some i, some b => some ⟨x, i.life, c, b.pin, b.pout, σ.ctr (.exec x), σ.rightsOf x⟩
  | _, _ => none

/-- **The view does not read the queue.** Two states that agree on `x`'s execution info, references, counter and
    SendRefs give
    the same view, whatever their queues. -/
theorem view_queue_independent {σ τ : Sys V} {x : ExecId} (c : Ctx S D) (hx : σ.xi x = τ.xi x)
    (hb : (σ.box (.exec x)).map (fun b => (b.pin, b.pout)) = (τ.box (.exec x)).map (fun b => (b.pin, b.pout)))
    (hc : σ.ctr (.exec x) = τ.ctr (.exec x)) (hg : σ.rightsOf x = τ.rightsOf x) : σ.view x c = τ.view x c := by
  unfold Sys.view; rw [hx, hc, hg]
  cases h1 : σ.box (.exec x) with
  | none =>
    cases h2 : τ.box (.exec x) with
    | none => rfl
    | some b2 => rw [h1, h2] at hb; simp at hb
  | some b1 =>
    cases h2 : τ.box (.exec x) with
    | none => rw [h1, h2] at hb; simp at hb
    | some b2 =>
      rw [h1, h2] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      cases τ.xi x with
      | none => rfl
      | some i => simp [hb.1, hb.2]

/-- An agent program (core.md §8, §9). -/
structure Program (V S D : Type) where
  init : Ctx S D
  /-- The transition: on the whole context, the proposed business context and the explicit list of requests. -/
  t : View V S D → Ctx S D × List (Req V)
  /-- The value the agent ends with (M1), read from its context when the engine finishes it. -/
  result : Ctx S D → Option V := fun _ => none
  /-- The state graph: moves by `t`, and moves by a declared handler. -/
  Rt : S → S → Prop
  Rh : S → S → Prop
  /-- Business events the agent declares a handler for; whether it takes one in now (or defers it); the handler. -/
  declared : Event V → Bool
  accepts : View V S D → Event V → Bool
  h : Event V → View V S D → Ctx S D
  /-- Business events the engine handles on the handling subgraph `G_H`: entry `h_e`, one handling step `t_H`
      (`none` is Return), and the measure. -/
  engineHandled : Event V → Bool
  hE : Event V → View V S D → Ctx S D
  tH : Ctx S D → Option (Ctx S D × List (Req V))
  μ : Ctx S D → Nat
  dec : ∀ c c' rs, tH c = some (c', rs) → μ c' < μ c

namespace Program
variable (P : Program V S D)

/-- Run `t_H` to its return: the final context, every request made on the way, and the number of steps. -/
def runH (c : Ctx S D) : Ctx S D × List (Req V) × Nat :=
  match h : P.tH c with
  | none => (c, [], 0)
  | some (c', rs) =>
    have := P.dec c c' rs h
    let r := runH c'
    (r.1, rs ++ r.2.1, r.2.2 + 1)
termination_by P.μ c

/-- Engine handling `Φ_e = Return ∘ t_H* ∘ h_e`: S is restored, D keeps its new value, and the requests are returned
    for one commit. -/
def Phi (e : Event V) (v : View V S D) : Ctx S D × List (Req V) :=
  let r := P.runH (P.hE e v)
  ({ r.1 with s := v.ctx.s }, r.2.1)

/-- **Guaranteed return** (evaluation): the handling run takes at most `μ` steps. -/
theorem runH_steps_le (c : Ctx S D) : (P.runH c).2.2 ≤ P.μ c := by
  rw [runH]
  split
  · simp
  · next c' rs h =>
    have h1 := P.dec c c' rs h
    have h2 := runH_steps_le c'
    simp only
    omega
termination_by P.μ c
decreasing_by all_goals first | assumption | (simp_wf; assumption)

/-- A handling program whose steps request nothing requests nothing in total. -/
theorem runH_reqs_nil (hnil : ∀ c c' rs, P.tH c = some (c', rs) → rs = []) (c : Ctx S D) : (P.runH c).2.1 = [] := by
  rw [runH]
  split
  · rfl
  · next c' rs h =>
    have h1 := P.dec c c' rs h
    have h2 := runH_reqs_nil hnil c'
    simp only [hnil c c' rs h, h2, List.append_nil]
termination_by P.μ c
decreasing_by all_goals first | assumption | (simp_wf; assumption)

/-- **State restoration**: engine handling leaves the business state where it was. -/
theorem Phi_restores (e : Event V) (v : View V S D) : (P.Phi e v).1.s = v.ctx.s := rfl

/-- **Evaluation terminates** within the measure. -/
theorem handling_terminates (e : Event V) (v : View V S D) :
    ∃ c' rs n, P.runH (P.hE e v) = (c', rs, n) ∧ n ≤ P.μ (P.hE e v) :=
  ⟨_, _, _, rfl, P.runH_steps_le _⟩

/-- **Rest**: `Rest_T(x) ⟺ t(x) = (x, [])`. -/
def Rest (v : View V S D) : Prop := P.t v = (v.ctx, [])

end Program

/-! ## The agent system -/

/-- The agent system's state: the execution system, each agent's business context, and each agent's commit
    revision. -/
structure AState (V S D : Type) where
  sys : Sys V
  ctx : ExecId → Option (Ctx S D)
  rev : ExecId → Nat

namespace AState

def init : AState V S D := ⟨Sys.init, fun _ => none, fun _ => 0⟩

/-- The projection to the execution model. -/
def α (a : AState V S D) : Sys V := a.sys

/-- Agent `x`'s whole context. -/
def view (a : AState V S D) (x : ExecId) : Option (View V S D) := (a.ctx x).bind (a.sys.view x)

end AState

/-- Is `x` an agent? -/
def isAgent (σ : Sys V) (x : ExecId) : Prop := ∃ i, σ.xi x = some i ∧ i.kind = .agent

/-- `p` is not an agent (a user, a native worker, or nobody yet). -/
def NotAgent (σ : Sys V) (p : Principal) : Prop := ∀ x, p = .exec x → ¬ isAgent σ x

/-- **Commit of a transition**: the agent may compute; `t` proposes `(c', rs)` on its whole context and does not rest;
    `S` moves along `R_t` (or stays); every request is valid in sequence; the context and the requests commit together,
    and the revision moves on. -/
inductive Commit (P : Program V S D) (x : ExecId) : AState V S D → AState V S D → Prop where
  | mk (a : AState V S D) (v : View V S D) (σ' : Sys V) :
      isAgent a.sys x → a.sys.computing (.exec x) = true → a.view x = some v → ¬ P.Rest v →
      ((P.t v).1.s = v.ctx.s ∨ P.Rt v.ctx.s (P.t v).1.s) →
      a.sys.applyReqs x (P.t v).2 = some σ' →
      Commit P x a ⟨σ', upd a.ctx x (some (P.t v).1), upd a.rev x (a.rev x + 1)⟩

/-- **A declared handler** takes a business event in (the agent is Active and accepts it now) and moves `S` along
    `R_h`. -/
inductive Handle (P : Program V S D) (x : ExecId) : AState V S D → AState V S D → Prop where
  | mk (a : AState V S D) (v : View V S D) (e : Event V) (b : Box V) :
      isAgent a.sys x → a.view x = some v → P.declared e = true → P.accepts v e = true →
      a.sys.active (.exec x) = true → a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message →
      ((P.h e v).s = v.ctx.s ∨ P.Rh v.ctx.s (P.h e v).s) →
      Handle P x a ⟨a.sys.doAdmit (.exec x) e, upd a.ctx x (some (P.h e v)), a.rev⟩

/-- **Engine handling**, in any state that receives (Active, Stopped, Ending): the event is taken in, `Φ_e` runs, and
    its allowed requests commit, all in one step. -/
inductive EngineHandle (P : Program V S D) (x : ExecId) : AState V S D → AState V S D → Prop where
  | mk (a : AState V S D) (v : View V S D) (e : Event V) (b : Box V) (σ' : Sys V) :
      isAgent a.sys x → a.view x = some v → P.declared e = false → P.engineHandled e = true →
      a.sys.receives (.exec x) = true → a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message →
      (∀ r ∈ (P.Phi e v).2, allowedH r = true) →
      (a.sys.doAdmit (.exec x) e).applyReqsE x (P.Phi e v).2 = some σ' →
      EngineHandle P x a ⟨σ', upd a.ctx x (some (P.Phi e v).1), a.rev⟩

/-- An execution is Ending: it will never take a business event in again. -/
def IsEnding (σ : Sys V) (x : ExecId) : Prop := ∃ i o, σ.xi x = some i ∧ i.life = .ending o

/-- **The engine's default** for a business message the agent does not give to engine handling and either does not
    declare or can no longer take in because it is Ending (a Stopped agent may resume, so it defers instead): one
    without an EventRef is dropped; one with an EventRef is forwarded unread to the parent, or, if that cannot be
    registered, its EventRef is resolved **Failed**. -/
inductive EngineDefault (P : Program V S D) (x : ExecId) : AState V S D → AState V S D → Prop where
  | drop (a : AState V S D) (e : Event V) (b : Box V) :
      isAgent a.sys x → (P.declared e = false ∨ IsEnding a.sys x) → P.engineHandled e = false → a.sys.receives (.exec x) = true →
      a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message → e.ref = none →
      EngineDefault P x a ⟨a.sys.doIgnore (.exec x) e, a.ctx, a.rev⟩
  | toParent (a : AState V S D) (e : Event V) (u : IxId) (b : Box V) :
      isAgent a.sys x → (P.declared e = false ∨ IsEnding a.sys x) → P.engineHandled e = false → a.sys.receives (.exec x) = true →
      a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message → e.ref = some u →
      a.sys.can (.exec x) x.parent .msg = true → a.sys.receives x.parent = true →
      EngineDefault P x a ⟨a.sys.doForwardQ (.exec x) e x.parent, a.ctx, a.rev⟩
  | fail (a : AState V S D) (e : Event V) (u : IxId) (b : Box V) :
      isAgent a.sys x → (P.declared e = false ∨ IsEnding a.sys x) → P.engineHandled e = false → a.sys.receives (.exec x) = true →
      a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message → e.ref = some u →
      ¬ (a.sys.can (.exec x) x.parent .msg = true ∧ a.sys.receives x.parent = true) →
      EngineDefault P x a ⟨a.sys.doResolveQ (.exec x) e u .failed, a.ctx, a.rev⟩

/-- M1: when the engine finishes an agent, the end value is the one its program reads from the agent's context. -/
def AgentEnd (P : Program V S D) (a : AState V S D) (x : ExecId) (v : Option V) : Prop :=
  ∀ c, a.ctx x = some c → v = P.result c

/-- The engine's internal steps: what happens without outside input. -/
inductive Internal (P : Program V S D) : AState V S D → AState V S D → Prop where
  | proto (a : AState V S D) (σ' : Sys V) : ProtoStep (isAgent a.sys) (AgentEnd P a) a.sys σ' → Internal P a ⟨σ', a.ctx, a.rev⟩
  | start (a : AState V S D) (x : ExecId) : isAgent a.sys x → a.ctx x = none →
      Internal P a ⟨a.sys, upd a.ctx x (some P.init), a.rev⟩
  | commit (x : ExecId) (a a' : AState V S D) : Commit P x a a' → Internal P a a'
  | handle (x : ExecId) (a a' : AState V S D) : Handle P x a a' → Internal P a a'
  | engineHandle (x : ExecId) (a a' : AState V S D) : EngineHandle P x a a' → Internal P a a'
  | engineDefault (x : ExecId) (a a' : AState V S D) : EngineDefault P x a a' → Internal P a a'

/-- An outside principal's request: from a principal that is not an agent, carrying the interaction id it proposes,
    accepted only if that is the principal's next id. -/
def OutsideRequest (σ : Sys V) (p : Principal) (n : Nat) (σ' : Sys V) : Prop :=
  NotAgent σ p ∧ n = σ.ctr p ∧ ActorStep p σ σ'

/-- The agent system's steps: outside input from a principal that is not an agent (its own requests, identified by the
    id it proposes, and its intake), and the engine's internal steps. Nobody acts *as* an agent. -/
inductive AgentStep (P : Program V S D) : AState V S D → AState V S D → Prop where
  | actor (a : AState V S D) (p : Principal) (n : Nat) (σ' : Sys V) :
      OutsideRequest a.sys p n σ' → AgentStep P a ⟨σ', a.ctx, a.rev⟩
  | intake (a : AState V S D) (p : Principal) (e : Event V) (b : Box V) :
      NotAgent a.sys p → a.sys.active p = true → a.sys.box p = some b → e ∈ b.inbox → e.kind = .message →
      AgentStep P a ⟨a.sys.doAdmit p e, a.ctx, a.rev⟩
  | internal (a a' : AState V S D) : Internal P a a' → AgentStep P a a'

inductive AReach (P : Program V S D) : AState V S D → AState V S D → Prop where
  | refl (a : AState V S D) : AReach P a a
  | tail {a b c : AState V S D} : AReach P a b → AgentStep P b c → AReach P a c

/-! ## Refinement and global validity -/

theorem EngineDefault.reach {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : EngineDefault P x a a') :
    Reach a.sys a'.sys := by
  cases h with
  | drop e b _ _ _ hr hb he hk hn => exact Reach.tail (Reach.refl _) (Step.ignore _ _ e b hr hb he (Or.inl ⟨hk, hn⟩))
  | toParent e u b _ _ _ hr hb he hk hu hc hp =>
    exact Reach.tail (Reach.refl _) (Step.forwardQ _ _ e u _ b hr hb he hk hu hc hp)
  | fail e u b _ _ _ hr hb he hk hu _ =>
    exact Reach.tail (Reach.refl _) (Step.resolveQ _ _ e u .failed b hr hb he hk hu)

theorem Internal.reach {P : Program V S D} {a a' : AState V S D} (h : Internal P a a') : Reach a.sys a'.sys := by
  cases h with
  | proto _ σ' hp => exact Reach.tail (Reach.refl _) hp.step
  | start => exact Reach.refl _
  | commit x _ _ hc =>
    cases hc with
    | mk v σ' _ _ _ _ _ h => exact applyReqs_reach h
  | handle x _ _ hh =>
    cases hh with
    | mk v e b _ _ _ _ hp hb he hk _ =>
      exact Reach.tail (Reach.refl _) (Step.admit _ _ e b (receives_of_active hp) hb he hk)
  | engineHandle x _ _ hh =>
    cases hh with
    | mk v e b σ' _ _ _ _ hr hb he hk _ h => exact Reach.head (Step.admit _ _ e b hr hb he hk) (applyReqsE_chain h).reach
  | engineDefault x _ _ hd => exact hd.reach

/-- **Refinement.** Every agent step is a run of execution steps on the projection. -/
theorem agent_refines_execution {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a') :
    Reach a.α a'.α := by
  cases hs with
  | actor p n σ' hreq => obtain ⟨_, _, h⟩ := hreq; exact Reach.tail (Reach.refl _) h.step
  | intake p e b _ hp hb he hk => exact Reach.tail (Reach.refl _) (Step.admit _ p e b (receives_of_active hp) hb he hk)
  | internal _ h => exact h.reach

theorem agent_reach_refines {P : Program V S D} {a a' : AState V S D} (hr : AReach P a a') : Reach a.α a'.α := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.trans ih (agent_refines_execution hs)

/-- **T4 → T1.** Every reachable agent-system state projects to a state that satisfies the global invariant. -/
theorem agent_global_validity {P : Program V S D} {a : AState V S D} (hr : AReach P AState.init a) :
    GlobalInv a.α :=
  global_validity_full (agent_reach_refines hr)

/-- **Agent safety.** The execution run under every reachable agent-system state is safe: every state valid, every
    step authorized, final, outcome-preserving. -/
theorem agent_runs_safe {P : Program V S D} {a : AState V S D} (hr : AReach P AState.init a) :
    SafeRun Sys.init a.α :=
  runs_safe (agent_reach_refines hr)

/-! ## The commit contract -/

/-- **Transitions are deterministic.** The same agent's commit from the same state has one result. -/
theorem transition_deterministic {P : Program V S D} {x : ExecId} {a a1 a2 : AState V S D}
    (h1 : Commit P x a a1) (h2 : Commit P x a a2) : a1 = a2 := by
  cases h1 with
  | mk v σ1 _ _ hv1 _ _ hr1 =>
    cases h2 with
    | mk v' σ2 _ _ hv2 _ _ hr2 =>
      rw [hv1] at hv2; cases hv2
      rw [hr1] at hr2; cases hr2
      rfl

/-- **Commit atomicity.** A commit applies the whole proposed batch, the proposed context, and a new revision. -/
theorem commit_atomic {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : Commit P x a a') :
    ∃ v, a.view x = some v ∧ a'.ctx x = some (P.t v).1 ∧ a.sys.applyReqs x (P.t v).2 = some a'.sys ∧
      a'.rev x = a.rev x + 1 := by
  cases h with
  | mk v σ' _ _ hv _ _ hr => exact ⟨v, hv, by simp [upd], hr, by simp [upd]⟩

/-- **An invalid proposal is not committed.** -/
theorem invalid_proposal_no_commit {P : Program V S D} {x : ExecId} {a : AState V S D} {v : View V S D}
    (hv : a.view x = some v) (hbad : a.sys.applyReqs x (P.t v).2 = none) : ∀ a', ¬ Commit P x a a' := by
  intro a' h
  obtain ⟨v', hv', -, hr, -⟩ := commit_atomic h
  rw [hv] at hv'; cases hv'
  rw [hbad] at hr; cases hr

/-- **Rest commits nothing.** A resting transition is a fixpoint: no commit is enabled. -/
theorem rest_no_commit {P : Program V S D} {x : ExecId} {a : AState V S D} {v : View V S D}
    (hv : a.view x = some v) (hr : P.Rest v) : ∀ a', ¬ Commit P x a a' := by
  intro a' h
  cases h with
  | mk v' σ' _ _ hv' hnr _ _ => rw [hv] at hv'; cases hv'; exact hnr hr

/-- **A transition follows the state graph.** -/
theorem transition_follows_graph {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : Commit P x a a') :
    ∃ v c', a.view x = some v ∧ a'.ctx x = some c' ∧ (c'.s = v.ctx.s ∨ P.Rt v.ctx.s c'.s) := by
  cases h with
  | mk v σ' _ _ hv _ hg _ => exact ⟨v, _, hv, by simp [upd], hg⟩

/-- **Only the committing agent's context and revision change.** -/
theorem commit_other {P : Program V S D} {x y : ExecId} {a a' : AState V S D} (h : Commit P x a a') (hy : y ≠ x) :
    a'.ctx y = a.ctx y ∧ a'.rev y = a.rev y := by
  cases h with
  | mk v σ' _ _ _ _ _ _ => simp [upd, hy]

/-- **An ended agent computes nothing.** -/
theorem ended_no_commit {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : Commit P x a a')
    {i : XInfo} (hi : a.sys.xi x = some i) (he : i.life.isEnded = true) : False := by
  have hno : a.sys.computing (.exec x) = false := by
    unfold Sys.computing; unfold Sys.xi at hi
    cases hn : a.sys.node (.exec x) with
    | none => rfl
    | some nd =>
      simp [hn] at hi; simp only [hi]
      cases hl : i.life <;> simp_all [Life.isEnded]
  cases h with
  | mk v σ' _ hcomp _ _ _ _ => rw [hno] at hcomp; cases hcomp

/-- **Revisions only grow**, and only a commit moves one. -/
theorem AgentStep.rev_le {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a') (y : ExecId) :
    a.rev y ≤ a'.rev y := by
  cases hs with
  | actor => exact Nat.le_refl _
  | intake => exact Nat.le_refl _
  | internal _ h =>
    cases h with
    | proto => exact Nat.le_refl _
    | start => exact Nat.le_refl _
    | commit x _ _ hc =>
      cases hc with
      | mk => by_cases e : y = x <;> simp [upd, e]
    | handle x _ _ hh => cases hh; exact Nat.le_refl _
    | engineHandle x _ _ hh => cases hh; exact Nat.le_refl _
    | engineDefault x _ _ hd => cases hd <;> exact Nat.le_refl _

/-! ## Isolation: nobody acts as an agent -/

theorem doIgnore_ctr (σ : Sys V) (p : Principal) (e : Event V) : (σ.doIgnore p e).ctr = σ.ctr := by
  simp [Sys.doIgnore]

theorem keep_forwardQ (σ : Sys V) (p : Principal) (e : Event V) (t : Principal) : KeepReady σ (σ.doForwardQ p e t) :=
  ((KeepReady.sameOut σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)).trans
    (KeepReady.sameOut _ t (fun b => { b with inbox := b.inbox ++ [σ.msgEv .message p none e.ref e.body] })
      (fun _ => rfl))).trans (KeepReady.of_box rfl)

theorem keep_resolveQ (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome) :
    KeepReady σ (σ.doResolveQ p e u o) :=
  ((KeepReady.sameOut σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)).trans
    (KeepReady.complete _ u o p none)).trans (KeepReady.of_box rfl)

theorem keep_admit (σ : Sys V) (p : Principal) (e : Event V) : KeepReady σ (σ.doAdmit p e) :=
  KeepReady.sameOut σ p (fun b => { b with inbox := b.take e, pin := b.pin ++ e.ref.toList }) (fun _ => rfl)

theorem keep_ignore (σ : Sys V) (p : Principal) (e : Event V) : KeepReady σ (σ.doIgnore p e) :=
  KeepReady.sameOut σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)

theorem pinSub_ignore (σ : Sys V) (p : Principal) (e : Event V) : PinSub σ (σ.doIgnore p e) :=
  PinSub.same σ p (fun b => { b with inbox := b.take e }) (fun _ => rfl)

theorem exec_ne {x y : ExecId} (h : ¬ y = x) : Principal.exec x ≠ Principal.exec y :=
  fun e => h (Principal.exec.inj e).symm

/-- **Output isolation.** If a step changes agent `x`'s interaction counter — creates an interaction in `x`'s name —
    it is `x`'s own transition commit, its engine handling, or the engine's default for it. -/
theorem agent_effect_requires_transition {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a')
    {x : ExecId} (hx : isAgent a.sys x) (hc : a'.sys.ctr (.exec x) ≠ a.sys.ctr (.exec x)) :
    Commit P x a a' ∨ EngineHandle P x a a' ∨ EngineDefault P x a a' := by
  cases hs with
  | actor p n σ' hreq => obtain ⟨hp, _, h⟩ := hreq; exact (hc (h.ctr_other (fun e => hp x e.symm hx))).elim
  | intake p e b _ _ _ _ _ => exact (hc (by simp only [doAdmit_ctr])).elim
  | internal _ h =>
    cases h with
    | proto _ σ' hp => exact (hc (by rw [hp.ctr_eq])).elim
    | start => exact (hc rfl).elim
    | commit y _ _ hcm =>
      by_cases e : y = x
      · subst e; exact Or.inl hcm
      · exfalso; apply hc
        cases hcm with
        | mk v σ' _ _ _ _ _ hr => exact (applyReqs_chain hr).ctr_other (exec_ne e)
    | handle y _ _ hh =>
      exfalso; apply hc
      cases hh with
      | mk => simp only [doAdmit_ctr]
    | engineHandle y _ _ hh =>
      by_cases e : y = x
      · subst e; exact Or.inr (Or.inl hh)
      · exfalso; apply hc
        cases hh with
        | mk v ev b σ' _ _ _ _ _ _ _ _ _ hr => rw [(applyReqsE_chain hr).ctr_other (exec_ne e), doAdmit_ctr]
    | engineDefault y _ _ hd =>
      by_cases e : y = x
      · subst e; exact Or.inr (Or.inr hd)
      · exfalso; apply hc
        cases hd with
        | drop => simp only [doIgnore_ctr]
        | toParent ev u b _ _ _ hr hb he hk hu hcan hp =>
          exact (ActorStep.forwardQ _ ev u _ b hr hb he hk hu hcan hp).ctr_other (exec_ne e)
        | fail ev u b _ _ _ hr hb he hk hu _ =>
          exact (ActorStep.resolveQ _ ev u .failed b hr hb he hk hu).ctr_other (exec_ne e)

/-- **Input isolation.** If a step adds an EventRef to agent `x`'s `P_in` — takes a business event in for `x` — it is
    `x`'s declared handler or its engine handling. -/
theorem agent_input_requires_handler {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a')
    {x : ExecId} (hx : isAgent a.sys x) {u : IxId} (hu' : ∃ b', a'.sys.box (.exec x) = some b' ∧ u ∈ b'.pin)
    (hu : ¬ ∃ b, a.sys.box (.exec x) = some b ∧ u ∈ b.pin) : Handle P x a a' ∨ EngineHandle P x a a' := by
  have no : PinSub a.sys a'.sys → False := fun hp => by
    obtain ⟨b', hb', h'⟩ := hu'; exact hu (hp _ b' hb' u h')
  cases hs with
  | actor p n σ' hreq => obtain ⟨_, _, h⟩ := hreq; exact (no h.pinSub).elim
  | intake p e b hp _ _ _ _ =>
    obtain ⟨b', hb', h'⟩ := hu'
    exact (hu ⟨b', doAdmit_pin _ p _ e (fun eq => hp x eq.symm hx) hb', h'⟩).elim
  | internal _ h =>
    cases h with
    | proto _ σ' hp => exact (no hp.pinSub).elim
    | start => exact (no (PinSub.refl _)).elim
    | commit y _ _ hcm =>
      cases hcm with
      | mk v σ' _ _ _ _ _ hr => exact (no (applyReqs_chain hr).pinSub).elim
    | handle y _ _ hh =>
      by_cases e : y = x
      · subst e; exact Or.inl hh
      · cases hh with
        | mk v ev b _ _ _ _ _ _ _ _ _ =>
          obtain ⟨b', hb', h'⟩ := hu'
          exact (hu ⟨b', doAdmit_pin _ _ _ ev (exec_ne e) hb', h'⟩).elim
    | engineHandle y _ _ hh =>
      by_cases e : y = x
      · subst e; exact Or.inr hh
      · cases hh with
        | mk v ev b σ' _ _ _ _ _ _ _ _ _ hr =>
          obtain ⟨b', hb', h'⟩ := hu'
          obtain ⟨b1, hb1, h1⟩ := (applyReqsE_chain hr).pinSub _ b' hb' u h'
          exact (hu ⟨b1, doAdmit_pin _ _ _ ev (exec_ne e) hb1, h1⟩).elim
    | engineDefault y _ _ hd =>
      exfalso; apply no
      cases hd with
      | drop ev b => exact pinSub_ignore _ _ ev
      | toParent ev w b _ _ _ hr hb he hk hu hcan hp =>
        exact (ActorStep.forwardQ _ ev w _ b hr hb he hk hu hcan hp).pinSub
      | fail ev w b _ _ _ hr hb he hk hu _ => exact (ActorStep.resolveQ _ ev w .failed b hr hb he hk hu).pinSub

/-- **Results are consumed only by the transition.** If a step removes a Ready result from agent `x`, and `x` has not
    ended, it is `x`'s own transition commit. -/
theorem agent_consume_requires_transition {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a')
    (hi : Inv a.sys) {x : ExecId} (hx : isAgent a.sys x) {u : IxId} {o : Outcome} {v : Option V}
    (hr : HasReady a.sys (.exec x) u o v) (hn : ¬ HasReady a'.sys (.exec x) u o v) (he : ¬ EndedAt a'.sys (.exec x)) :
    Commit P x a a' := by
  have keep : KeepReady a.sys a'.sys → False := fun hk => hn (hk _ _ _ _ hr)
  cases hs with
  | actor p n σ' hreq =>
    obtain ⟨hp, _, h⟩ := hreq
    rcases h.ready hi hr with h1 | h1 | ⟨h1, -⟩
    · exact (hn h1).elim
    · exact (he h1).elim
    · exact (hp x h1.symm hx).elim
  | intake p e b _ _ _ _ _ => exact (keep (keep_admit _ _ _)).elim
  | internal _ h =>
    cases h with
    | proto _ σ' hp =>
      rcases hp.ready hi hr with h1 | h1
      · exact (hn h1).elim
      · exact (he h1).elim
    | start => exact (hn hr).elim
    | commit y _ _ hcm =>
      by_cases e : y = x
      · subst e; exact hcm
      · exfalso
        cases hcm with
        | mk v' σ' _ _ _ _ _ hrq =>
          rcases (applyReqs_chain hrq).ready hi (exec_ne e) hr with h1 | h1
          · exact hn h1
          · exact he h1
    | handle y _ _ hh => cases hh with | mk => exact (keep (keep_admit _ _ _)).elim
    | engineHandle y _ _ hh =>
      exfalso
      cases hh with
      | mk v' ev b σ' _ _ _ _ hrc hb hev hk hall hrq =>
        have hr1 := keep_admit a.sys (.exec y) ev _ _ _ _ hr
        have hi1 : Inv (a.sys.doAdmit (.exec y) ev) := inv_step hi (Step.admit _ _ ev b hrc hb hev hk)
        by_cases e : y = x
        · subst e; exact hn (applyReqsE_keep hi1 hrq _ _ _ _ hr1)
        · rcases (applyReqsE_chain hrq).ready hi1 (exec_ne e) hr1 with h1 | h1
          · exact hn h1
          · exact he h1
    | engineDefault y _ _ hd =>
      exfalso; apply keep
      cases hd with
      | drop ev b => exact keep_ignore _ _ ev
      | toParent ev w b => exact keep_forwardQ _ _ ev _
      | fail ev w b => exact keep_resolveQ _ _ ev w _

/-- No request takes anything from a queue: an accepted request keeps every queued event everywhere (or ends its
    principal, for a KILL). -/
theorem applyReq_keepMsg {σ σ' : Sys V} (h : Inv σ) {x : ExecId} {r : Req V} (hr : σ.applyReq x r = some σ')
    (q : Principal) : KeepMsg σ σ' q := by
  cases r with
  | ask t body =>
    simp only [Sys.applyReq] at hr; split at hr
    · cases hr; split
      · exact keepMsg_ask σ _ t q body
      · exact keepMsg_fail σ _ q
    · cases hr
  | spawn k a =>
    simp only [Sys.applyReq] at hr; split at hr
    · next hp => cases hr; exact keepMsg_spawn h hp k a q
    · cases hr
  | send t k body r =>
    simp only [Sys.applyReq] at hr; split at hr
    · cases hr; split
      · exact keepMsg_send σ _ t q k body
      · exact keepMsg_fail σ _ q
    · cases hr
  | grant q' t r =>
    simp only [Sys.applyReq] at hr; split at hr
    · cases hr; exact keepMsg_grant σ _ q' t q r
    · cases hr
  | forward u t =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; split
        · exact keepMsg_forward σ _ u t q
        · exact keepMsg_fail σ _ q
      · cases hr
    · cases hr
  | resolve u o body =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; exact keepMsg_resolve σ _ u o body q
      · cases hr
    · cases hr
  | emit u body =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; exact keepMsg_emit σ _ u body q
      · cases hr
    · cases hr
  | consume u =>
    simp only [Sys.applyReq] at hr; split at hr
    · split at hr
      · cases hr; exact keepMsg_consume σ _ u q
      · cases hr
    · cases hr
  | kill b =>
    simp only [Sys.applyReq] at hr; split at hr
    · cases hr; exact KeepMsg.close σ b _
    · split at hr
      · cases hr; exact fun i hm => Or.inl hm
      · cases hr
  | withdraw u =>
    simp only [Sys.applyReq] at hr
    split at hr
    · split at hr
      · split at hr
        · cases hr
          exact ((KeepMsg.sup σ _ (fun b => { b with pin := b.pin.erase u }) (fun _ _ h => h)).trans'
            (KeepMsg.complete _ u .cancelled _ none) (xi_complete' _ _ _ _ _)).trans' (KeepMsg.of_box rfl) rfl
        · cases hr
      · cases hr
    · split at hr
      · split at hr
        · split at hr
          · cases hr
            exact ((KeepMsg.modBox σ _ (fun b => { b with inbox := b.inbox.map (stripE u) })
              (fun _ b e1 he1 => ⟨stripE u e1, List.mem_map_of_mem he1, stripE_id u e1⟩)).trans'
              (KeepMsg.complete _ u .cancelled _ none) (xi_complete' _ _ _ _ _)).trans' (KeepMsg.of_box rfl) rfl
          · cases hr
        · cases hr
      · cases hr
    · cases hr
  | beginEnd o =>
    simp only [Sys.applyReq] at hr; split at hr
    · next nd hn =>
      split at hr
      · split at hr
        · cases hr; exact keepMsg_beginEnd σ hn _ o q
        · cases hr
      · cases hr
    · cases hr

theorem applyReqs_keepMsg {σ σ' : Sys V} (h : Inv σ) {x : ExecId} {rs : List (Req V)}
    (hr : σ.applyReqs x rs = some σ') (q : Principal) : KeepMsg σ σ' q := by
  induction rs generalizing σ with
  | nil => simp [Sys.applyReqs] at hr; subst hr; exact KeepMsg.of_box rfl
  | cons r rs ih =>
    simp only [Sys.applyReqs, Option.bind_eq_some_iff] at hr
    obtain ⟨σ1, h1, h2⟩ := hr
    have hi1 : Inv σ1 := (applyReq_actor h1).elim (fun hs => inv_step h hs.step) (fun e => e ▸ h)
    exact (applyReq_keepMsg h h1 q).trans (ih hi1 h2) (fun he => (applyReqs_chain h2).ended hi1 he)

/-- **Input isolation for every event.** If a business message queued at agent `x` disappears from its queue (and `x`
    has not ended), it was taken by `x`'s declared handler, its engine handling, or the engine's default — never by its
    transition, another principal, or a protocol rule. -/
theorem agent_message_requires_handler {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a')
    (hi : Inv a.sys) {x : ExecId} (hx : isAgent a.sys x) {b : Box V} (hb : a.sys.box (.exec x) = some b)
    {e : Event V} (he : e ∈ b.inbox) (hk : e.kind = .message) (hgone : ¬ HasMsg a'.sys (.exec x) e.id)
    (hend : ¬ EndedAt a'.sys (.exec x)) : Handle P x a a' ∨ EngineHandle P x a a' ∨ EngineDefault P x a a' := by
  have hm : HasMsg a.sys (.exec x) e.id := ⟨b, hb, e, he, rfl⟩
  have no : KeepMsg a.sys a'.sys (.exec x) → False := fun hk' => (hk' _ hm).elim hgone hend
  cases hs with
  | actor p n σ' hreq => obtain ⟨hp, _, h⟩ := hreq; exact (no (h.keepMsg hi (fun eq => hp x eq.symm hx))).elim
  | intake p e0 b0 hp _ _ _ _ =>
    exact (no (KeepMsg.other _ p (fun b => { b with inbox := b.take e0, pin := b.pin ++ e0.ref.toList })
      (fun eq => hp x eq.symm hx))).elim
  | internal _ h =>
    cases h with
    | proto _ σ' hp => exact ((hp.keepMsg hi hx hb he hk).elim hgone hend).elim
    | start => exact (no (KeepMsg.of_box rfl)).elim
    | commit y _ _ hcm =>
      cases hcm with
      | mk v σ' _ _ _ _ _ hr => exact (no (applyReqs_keepMsg hi hr _)).elim
    | handle y _ _ hh =>
      by_cases eq : y = x
      · subst eq; exact Or.inl hh
      · cases hh with
        | mk v e0 b0 =>
          exact (no (KeepMsg.other _ _ (fun b => { b with inbox := b.take e0, pin := b.pin ++ e0.ref.toList })
            (exec_ne eq))).elim
    | engineHandle y _ _ hh =>
      by_cases eq : y = x
      · subst eq; exact Or.inr (Or.inl hh)
      · cases hh with
        | mk v e0 b0 σ' _ _ _ _ hrc hb0 he0 hk0 _ hr =>
          have hi1 : Inv (a.sys.doAdmit (.exec y) e0) := inv_step hi (Step.admit _ _ e0 b0 hrc hb0 he0 hk0)
          exact (no ((KeepMsg.other _ _ (fun b => { b with inbox := b.take e0, pin := b.pin ++ e0.ref.toList })
            (exec_ne eq)).trans ((applyReqsE_chain hr).keepMsg hi1 (exec_ne eq)) (fun he' => (applyReqsE_chain hr).ended hi1 he'))).elim
    | engineDefault y _ _ hd =>
      by_cases eq : y = x
      · subst eq; exact Or.inr (Or.inr hd)
      · exfalso; apply no
        cases hd with
        | drop e0 b0 => exact KeepMsg.other _ _ (fun b => { b with inbox := b.take e0 }) (exec_ne eq)
        | toParent e0 w b0 _ _ _ hr hb0 he0 hk0 hu hcan hp =>
          exact (ActorStep.forwardQ _ e0 w _ b0 hr hb0 he0 hk0 hu hcan hp).keepMsg hi (exec_ne eq)
        | fail e0 w b0 _ _ _ hr hb0 he0 hk0 hu _ =>
          exact (ActorStep.resolveQ _ e0 w .failed b0 hr hb0 he0 hk0 hu).keepMsg hi (exec_ne eq)

/-! ## The engine's default never invents a success -/

/-- Every resolution the engine's default records is **Failed**. -/
theorem default_never_invents_success {P : Program V S D} {x : ExecId} {a a' : AState V S D}
    (h : EngineDefault P x a a') (u : IxId) (hne : a'.sys.res u ≠ a.sys.res u) :
    a'.sys.res u = some (.failed, none) := by
  cases h with
  | drop => exact (hne (by simp [Sys.doIgnore, modBox_res])).elim
  | toParent => exact (hne (by simp [Sys.doForwardQ, Sys.enq_eq, modBox_res])).elim
  | fail ev w =>
    simp only [Sys.doResolveQ, Sys.res_recRes, res_markFin', res_tick', res_complete, modBox_res, upd] at hne ⊢
    split
    · rfl
    · next e => exact (hne (by rw [if_neg e])).elim

/-! ## Request identity -/

theorem AgentStep.ctr_le {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a') (q : Principal) :
    a.sys.ctr q ≤ a'.sys.ctr q := by
  cases hs with
  | actor p n σ' hreq => obtain ⟨_, _, h⟩ := hreq; exact h.ctr_le q
  | intake => simp [doAdmit_ctr]
  | internal _ h =>
    cases h with
    | proto _ σ' hp => rw [hp.ctr_eq]; exact Nat.le_refl _
    | start => exact Nat.le_refl _
    | commit y _ _ hcm => cases hcm with | mk v σ' _ _ _ _ _ hr => exact (applyReqs_chain hr).ctr_le q
    | handle y _ _ hh => cases hh with | mk => simp [doAdmit_ctr]
    | engineHandle y _ _ hh =>
      cases hh with
      | mk v ev b σ' _ _ _ _ _ _ _ _ _ hr =>
        have := (applyReqsE_chain hr).ctr_le q; simp only [doAdmit_ctr] at this; exact this
    | engineDefault y _ _ hd =>
      cases hd with
      | drop => simp [doIgnore_ctr]
      | toParent ev w b _ _ _ hr hb he hk hu hcan hp =>
        exact (ActorStep.forwardQ _ ev w _ b hr hb he hk hu hcan hp).ctr_le q
      | fail ev w b _ _ _ hr hb he hk hu _ => exact (ActorStep.resolveQ _ ev w .failed b hr hb he hk hu).ctr_le q

theorem AReach.ctr_le {P : Program V S D} {a a' : AState V S D} (hr : AReach P a a') (q : Principal) :
    a.sys.ctr q ≤ a'.sys.ctr q := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans ih (hs.ctr_le q)

/-- **A retried request creates nothing.** Once a request with id `n` has committed (the principal's counter has
    passed `n`), no later state accepts an outside request with id `n` again: a retry after a lost reply is not a
    second request. -/
theorem retry_creates_nothing {P : Program V S D} {a a' : AState V S D} (hr : AReach P a a') {p : Principal}
    {n : Nat} (hn : n < a.sys.ctr p) : ∀ σ'', ¬ OutsideRequest a'.sys p n σ'' := by
  rintro σ'' ⟨-, e, -⟩
  exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le hn (e ▸ hr.ctr_le p))

/-- **Retried non-creating requests are rejected.** A consume, a KILL or a begin-end that already took effect cannot take
    effect again: after a consume of `u`, no Ready result of `u` is left to consume; after a KILL of `b`, `b` no longer
    receives (the KILL guard); after a begin-end, the execution is no longer Active. -/
theorem consume_not_twice (σ : Sys V) (p : Principal) (u : IxId) (o : Outcome) (v : Option V) :
    ¬ HasReady (σ.doConsume p u) p u o v := by
  rintro ⟨b', hb', hx⟩
  unfold Sys.doConsume at hb'; rw [Sys.box_markFin, Sys.box_modBox, if_pos rfl] at hb'
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp hb'
  simp at hx

theorem kill_not_twice (σ : Sys V) (b : ExecId) {i : XInfo} (hi : σ.xi b = some i) :
    (σ.closeSubtree b .cancelled none).receives (.exec b) = false := by
  obtain ⟨j, hj, he⟩ := close_ends_subtree b .cancelled hi ⟨rfl, List.prefix_refl _⟩
  cases hr : (σ.closeSubtree b .cancelled none).receives (.exec b) with
  | false => rfl
  | true =>
    unfold Sys.xi at hj
    cases hn : (σ.closeSubtree b .cancelled none).node (.exec b) with
    | none => rw [hn] at hj; cases hj
    | some nd =>
      rw [hn] at hj; simp only [Option.bind_some] at hj
      rw [not_ended_of_receives hr hn hj] at he; cases he

theorem beginEnd_not_twice (σ : Sys V) {x : ExecId} {nd : Node V} {i : XInfo} (o : Outcome) :
    ∀ j, (σ.doBeginEnd x nd i o).xi x = some j → j.life ≠ .active := by
  intro j hj; simp [Sys.doBeginEnd, Sys.xi, upd] at hj; subst hj; simp

/-- **`awaitAll` commits.** When an agent computes and every one of `us` (distinct) has a Ready result in its references,
    the consumes `awaitAll` proposes are all valid together. -/
theorem consumes_valid {σ : Sys V} {x : ExecId} (hc : σ.computing (.exec x) = true) {b : Box V}
    (hb : σ.box (.exec x) = some b) {us : List IxId} (hnd : us.Nodup)
    (hr : ∀ u ∈ us, ∃ o w, (u, EStat.ready o w) ∈ b.pout) : ∃ σ', σ.applyReqs x (us.map .consume) = some σ' := by
  induction us generalizing σ b with
  | nil => exact ⟨σ, rfl⟩
  | cons u us ih =>
    obtain ⟨o, w, hu⟩ := hr u (List.mem_cons_self ..)
    have h1 : σ.applyReq x (.consume u) = some (σ.doConsume (.exec x) u) := by
      simp only [Sys.applyReq, hb]
      rw [if_pos ⟨hc, (u, .ready o w), hu, rfl, rfl⟩]
    have hb' : (σ.doConsume (.exec x) u).box (.exec x) = some { b with pout := b.pout.filter (fun y => y.1 != u) } := by
      unfold Sys.doConsume; rw [Sys.box_markFin, Sys.box_modBox, if_pos rfl, hb]; rfl
    have hc' : (σ.doConsume (.exec x) u).computing (.exec x) = true := by
      show (σ.modBox (.exec x) _).computing (.exec x) = true; rw [Sys.computing_modBox]; exact hc
    obtain ⟨σ', h2⟩ := ih hc' hb' (List.nodup_cons.mp hnd).2 (fun u' hu' => by
      obtain ⟨o', w', h⟩ := hr u' (List.mem_cons_of_mem _ hu')
      have hne : u' ≠ u := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hu')
      exact ⟨o', w', List.mem_filter.mpr ⟨h, by simp [hne]⟩⟩)
    exact ⟨σ', by simp only [List.map_cons, Sys.applyReqs, h1, Option.bind_some]; exact h2⟩

/-! ## Forwarding keeps the request; native intents are recorded -/

/-- The origin of an event: the requester of the interaction it carries, or else its sender. -/
def Event.origin (e : Event V) : Principal :=
  match e.ref with
  | some u => u.owner
  | none => e.sender

/-- **The engine's default forward keeps the request**: the event it queues at the target carries the same EventRef,
    the same body and the same origin. -/
theorem forwardQ_keeps_request (σ : Sys V) (p : Principal) (e : Event V) (t : Principal) {bt : Box V}
    (hbt : σ.box t = some bt) (hr : e.ref.isSome = true) :
    ∃ b, (σ.doForwardQ p e t).box t = some b ∧ ∃ e' ∈ b.inbox, e'.ref = e.ref ∧ e'.body = e.body ∧
      e'.origin = e.origin ∧ e'.kind = .message := by
  have h0 : ∃ b0, (σ.modBox p (fun b => { b with inbox := b.take e })).box t = some b0 := by
    rw [Sys.box_modBox]; split
    · next h => subst h; rw [hbt]; exact ⟨_, rfl⟩
    · exact ⟨bt, hbt⟩
  obtain ⟨b0, hb0⟩ := h0
  refine ⟨{ b0 with inbox := b0.inbox ++ [σ.msgEv .message p none e.ref e.body] }, ?_,
    σ.msgEv .message p none e.ref e.body, by simp, rfl, rfl, ?_, rfl⟩
  · unfold Sys.doForwardQ
    rw [Sys.box_markFin, Sys.box_tick, Sys.box_tickE, Sys.enq_eq, Sys.box_modBox, if_pos rfl, hb0]; rfl
  · cases h : e.ref with
    | none => rw [h] at hr; cases hr
    | some u => simp [Event.origin, Sys.msgEv, h]

@[simp] theorem Sys.intent_tick (σ : Sys V) (p : Principal) : (σ.tick p).intent = σ.intent := rfl
@[simp] theorem Sys.intent_tickE (σ : Sys V) : σ.tickE.intent = σ.intent := rfl
@[simp] theorem Sys.intent_markFin (σ : Sys V) (u : IxId) : (σ.markFin u).intent = σ.intent := rfl
@[simp] theorem Sys.intent_recRes (σ : Sys V) (u : IxId) (o : Outcome) (v : Option V) :
    (σ.recRes u o v).intent = σ.intent := rfl

@[simp] theorem Sys.intent_modBox (σ : Sys V) (p : Principal) (f : Box V → Box V) : (σ.modBox p f).intent = σ.intent := by
  unfold Sys.modBox; split <;> rfl

@[simp] theorem Sys.intent_complete (σ : Sys V) (u : IxId) (o : Outcome) (s : Principal) (body : Option V) :
    (σ.complete u o s body).intent = σ.intent := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq]

/-- **A native execution's intent is recorded when it is created.** -/
theorem spawn_records_intent (σ : Sys V) (p : Principal) (k : XKind) (a : Option V) :
    (σ.doSpawn p k a).intent (p.child (σ.fresh p).n) = a := by
  simp [Sys.doSpawn, upd]

/-- **An existing execution's intent never changes.** -/
theorem intent_stable (h : Inv σ) (hs : Step σ σ') {x : ExecId} (hx : (σ.xi x).isSome) :
    σ'.intent x = σ.intent x := by
  cases hs with
  | spawn p k a hp =>
    have hcn := spawn_child_none h hp
    have hne : x ≠ p.child (σ.fresh p).n := by
      intro e; subst e; simp [Sys.xi, hcn] at hx
    simp [Sys.doSpawn, Sys.addOut_eq, upd, hne]
  | finish => simp [Sys.doFinish]
  | kill => rfl
  | nativeEnd => rfl
  | _ =>
    simp [Sys.doAsk, Sys.doFail, Sys.doSend, Sys.doGrant, Sys.doForward, Sys.doForwardQ, Sys.doResolve,
      Sys.doResolveQ, Sys.doWithdraw, Sys.doWithdrawQ, Sys.doEmit, Sys.doAdmit, Sys.doIgnore, Sys.doReflect, Sys.doObserve, Sys.doConsume,
      Sys.doControl, Sys.doBeginEnd, Sys.enq_eq, Sys.addOut_eq]

/-! ## Every step follows the state graph -/

/-- **Every step follows the state graph.** In any agent-system step, an agent's business state stays, moves along
    `R_t` (its transition), or moves along `R_h` (its declared handler); engine handling restores it. -/
theorem state_follows_graph {P : Program V S D} {a a' : AState V S D} (hs : AgentStep P a a') {x : ExecId}
    {c c' : Ctx S D} (hc : a.ctx x = some c) (hc' : a'.ctx x = some c') :
    c'.s = c.s ∨ P.Rt c.s c'.s ∨ P.Rh c.s c'.s := by
  have same : a'.ctx x = a.ctx x → c'.s = c.s ∨ P.Rt c.s c'.s ∨ P.Rh c.s c'.s := by
    intro e; rw [e, hc] at hc'; cases hc'; exact Or.inl rfl
  have viewCtx : ∀ v, a.view x = some v → v.ctx = c := by
    intro v hv
    unfold AState.view at hv; rw [hc] at hv
    simp only [Option.bind_some, Sys.view] at hv
    split at hv
    · cases hv; rfl
    · cases hv
  cases hs with
  | actor => exact same rfl
  | intake => exact same rfl
  | internal _ h =>
    cases h with
    | proto => exact same rfl
    | start _ y _ hy =>
      simp only [upd] at hc'
      split at hc'
      · next e => subst e; rw [hc] at hy; cases hy
      · rw [hc] at hc'; cases hc'; exact Or.inl rfl
    | commit y _ _ hcm =>
      cases hcm with
      | mk v σ' _ _ hv _ hg _ =>
        simp only [upd] at hc'
        split at hc'
        · next e =>
          subst e; cases hc'; rw [viewCtx v hv] at hg
          rcases hg with hg | hg
          · exact Or.inl hg
          · exact Or.inr (Or.inl hg)
        · rw [hc] at hc'; cases hc'; exact Or.inl rfl
    | handle y _ _ hh =>
      cases hh with
      | mk v e b _ hv _ _ _ _ _ _ hg =>
        simp only [upd] at hc'
        split at hc'
        · next e' =>
          subst e'; cases hc'; rw [viewCtx v hv] at hg
          rcases hg with hg | hg
          · exact Or.inl hg
          · exact Or.inr (Or.inr hg)
        · rw [hc] at hc'; cases hc'; exact Or.inl rfl
    | engineHandle y _ _ hh =>
      cases hh with
      | mk v e b σ' _ hv _ _ _ _ _ _ _ _ =>
        simp only [upd] at hc'
        split at hc'
        · next e' => subst e'; cases hc'; left; rw [Program.Phi_restores, viewCtx v hv]
        · rw [hc] at hc'; cases hc'; exact Or.inl rfl
    | engineDefault y _ _ hd => cases hd <;> exact same rfl

/-- **Engine handling restores the business state and commits only allowed requests, atomically with the event's
    intake.** -/
theorem engine_handling_contract {P : Program V S D} {x : ExecId} {a a' : AState V S D} (h : EngineHandle P x a a') :
    ∃ v e, a.view x = some v ∧ a'.ctx x = some (P.Phi e v).1 ∧ (P.Phi e v).1.s = v.ctx.s ∧
      (∀ r ∈ (P.Phi e v).2, allowedH r = true) ∧ Reach a.sys a'.sys := by
  have hr := (Internal.engineHandle x a a' h).reach
  cases h with
  | mk v e b σ' _ hv _ _ _ _ _ _ hall _ => exact ⟨v, e, hv, by simp [upd], rfl, hall, hr⟩

end Entelia.Model
