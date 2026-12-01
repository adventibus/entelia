module

/-
  Every atomic operation preserves the invariant (STATUS.md §3.4): one theorem per rule, each computing the new
  state's locations from the old ones (Locations.lean) and re-establishing conservation, well-formed boxes and the
  shape of identities and lifecycles. `Inv` is never assumed of the result.
-/
public import Entelia.Model.Locations

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Entelia.Model

variable {V : Type} {σ : Sys V}

/-! ## Generic facts -/


theorem Sys.node_modBox (σ : Sys V) (p q : Principal) (f : Box V → Box V) :
    (σ.modBox p f).node q = if q = p then (σ.node p).map (fun nd => { nd with box := f nd.box }) else σ.node q := by
  unfold Sys.modBox
  cases h : σ.node p with
  | none => by_cases e : q = p <;> simp [e, h]
  | some nd => by_cases e : q = p <;> simp [e, h, upd]

theorem BoxWF.evN_le {σ' : Sys V} {p : Principal} {b : Box V} (h : BoxWF σ p b) (he : σ.evN ≤ σ'.evN) :
    BoxWF σ' p b :=
  { h with msg := fun e he' n hn => Nat.lt_of_lt_of_le (h.msg e he' n hn) he }

/-- Recording a resolution (ghost) changes nothing the invariant reads. -/
theorem inv_recRes (h : Inv σ) (u : IxId) (o : Outcome) (v : Option V) : Inv (σ.recRes u o v) :=
  ⟨⟨h.cons.ex, h.cons.uniq, h.cons.born, h.cons.live⟩, fun q b hb => (h.wf q b hb).evN_le (Nat.le_refl _),
   ⟨h.shape.exec, h.shape.user, h.shape.execs, h.shape.ended, h.shape.open_⟩⟩

theorem Born.mono_tick {u : IxId} (h : Born σ u) (p : Principal) : Born (σ.tick p) u :=
  (Born_tick p u).mpr (Or.inl h)

/-- An existing principal's box. -/
theorem box_isSome_of_receives {p : Principal} (h : σ.receives p = true) : (σ.box p).isSome := by
  unfold Sys.receives at h; unfold Sys.box
  cases hn : σ.node p with
  | none => rw [hn] at h; cases h
  | some nd => simp

theorem box_isSome_of_active {p : Principal} (h : σ.active p = true) : (σ.box p).isSome := by
  unfold Sys.active at h; unfold Sys.box
  cases hn : σ.node p with
  | none => rw [hn] at h; cases h
  | some nd => simp

theorem receives_of_active {p : Principal} (h : σ.active p = true) : σ.receives p = true := by
  unfold Sys.active at h; unfold Sys.receives
  cases hn : σ.node p with
  | none => rw [hn] at h; cases h
  | some nd =>
    rw [hn] at h; simp only at h ⊢
    cases hx : nd.x with
    | none => rfl
    | some i => rw [hx] at h; simp at h; simp [h, Life.isEnded]

/-- A principal that receives is not an ended execution. -/
theorem not_ended_of_receives {x : ExecId} {nd : Node V} {i : XInfo} (h : σ.receives (.exec x) = true)
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) : i.life.isEnded = false := by
  unfold Sys.receives at h; rw [hn] at h; simp only at h; rw [hi] at h; simpa using h

/-! ### Shape under box changes and counters -/

theorem Shape.modBox (hs : Shape σ) {p : Principal} (hp : σ.receives p = true) (f : Box V → Box V) :
    Shape (σ.modBox p f) where
  exec := by
    intro x nd hn
    rw [Sys.node_modBox] at hn
    split at hn
    · next e =>
      rw [← e] at hn ⊢
      obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hn
      obtain ⟨a, b, c, d⟩ := hs.exec x nd0 h0
      exact ⟨a, b, by unfold Born; simp; exact c, by simp; exact d⟩
    · obtain ⟨a, b, c, d⟩ := hs.exec x nd hn
      exact ⟨a, b, by unfold Born; simp; exact c, by simp; exact d⟩
  user := by
    intro n nd hn
    rw [Sys.node_modBox] at hn
    split at hn
    · next e =>
      rw [← e] at hn
      obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hn
      exact hs.user n nd0 h0
    · exact hs.user n nd hn
  execs := by
    refine ⟨by simp; exact hs.execs.1, fun x hx => ?_⟩
    simp at hx
    rw [Sys.node_modBox_isSome]; exact hs.execs.2 x hx
  ended := by
    intro x nd i hn hi he
    rw [Sys.node_modBox] at hn
    split at hn
    · next e =>
      rw [← e] at hn hp
      obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hn
      have := not_ended_of_receives hp h0 hi
      rw [this] at he; cases he
    · exact hs.ended x nd i hn hi he
  open_ := by
    intro x i hx he
    rw [Sys.xi_modBox] at hx
    exact hs.open_ x i hx he

theorem Shape.tick (hs : Shape σ) (p : Principal) : Shape (σ.tick p) where
  exec := by
    intro x nd hn
    obtain ⟨a, b, c, d⟩ := hs.exec x nd hn
    exact ⟨a, b, c.mono_tick p, d⟩
  user := hs.user
  execs := hs.execs
  ended := hs.ended
  open_ := hs.open_

theorem Shape.tickE (hs : Shape σ) : Shape σ.tickE := ⟨hs.exec, hs.user, hs.execs, hs.ended, hs.open_⟩

theorem Shape.markFin (hs : Shape σ) (u : IxId) : Shape (σ.markFin u) :=
  ⟨hs.exec, hs.user, hs.execs, hs.ended, hs.open_⟩

/-! ### Well-formed boxes -/

/-- Changing one box: the others stay well formed; the changed one must be shown so. -/
theorem wf_modBox {p : Principal} {f : Box V → Box V} (hw : ∀ q b, σ.box q = some b → BoxWF σ q b)
    (hf : ∀ b, σ.box p = some b → BoxWF (σ.modBox p f) p (f b)) :
    ∀ q b, (σ.modBox p f).box q = some b → BoxWF (σ.modBox p f) q b := by
  intro q b hb
  rw [Sys.box_modBox] at hb
  split at hb
  · next e =>
    subst e
    obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact hf b0 h0
  · exact (hw q b hb).evN_le (by simp)

theorem wf_tick {p : Principal} (hw : ∀ q b, σ.box q = some b → BoxWF σ q b) :
    ∀ q b, (σ.tick p).box q = some b → BoxWF (σ.tick p) q b :=
  fun q b hb => (hw q b hb).evN_le (by simp)

theorem wf_tickE (hw : ∀ q b, σ.box q = some b → BoxWF σ q b) :
    ∀ q b, σ.tickE.box q = some b → BoxWF σ.tickE q b :=
  fun q b hb => (hw q b hb).evN_le (by simp)

theorem wf_markFin {u : IxId} (hw : ∀ q b, σ.box q = some b → BoxWF σ q b) :
    ∀ q b, (σ.markFin u).box q = some b → BoxWF (σ.markFin u) q b :=
  fun q b hb => (hw q b hb).evN_le (by simp)

/-- Enqueueing an event with the next message identity, then advancing the counter. -/
theorem wf_enqE {t : Principal} {e : Event V} (hw : ∀ q b, σ.box q = some b → BoxWF σ q b)
    (he : e.id = .msg σ.evN) (hk : ∀ o, e.kind ≠ .completion o) (hr : e.ref.isSome = true → e.kind = .message) :
    ∀ q b, (σ.enq t e).tickE.box q = some b → BoxWF (σ.enq t e).tickE q b := by
  intro q b hb
  simp only [Sys.box_tickE, Sys.enq_eq, Sys.box_modBox] at hb
  split at hb
  · next eq =>
    subst eq
    obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.mp hb
    have w := hw q b0 h0
    refine ⟨w.pin, w.pout, ?_, w.owner, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨w.inbox, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro a ha c hc; simp at hc; subst hc
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp ha
      intro hid; rw [he] at hid
      have := w.msg e' he' σ.evN hid
      exact Nat.lt_irrefl _ this
    · intro e' he' u hu
      rcases List.mem_append.mp he' with he' | he'
      · exact w.comp e' he' u hu
      · simp at he'; subst he'; rw [he] at hu; cases hu
    · intro e' he' n hn
      simp only [Sys.evN_tickE, Sys.evN_modBox, Sys.enq_eq]
      rcases List.mem_append.mp he' with he' | he'
      · exact Nat.lt_succ_of_lt (w.msg e' he' n hn)
      · simp at he'; subst he'; rw [he] at hn; cases hn; exact Nat.lt_succ_self _
    · intro e' he'
      rcases List.mem_append.mp he' with he' | he'
      · exact w.cid e' he'
      · simp at he'; subst he'; rw [he]
        constructor
        · rintro ⟨_, h⟩; cases h
        · rintro ⟨o, ho⟩; exact absurd ho (hk o)
    · intro e' he'
      rcases List.mem_append.mp he' with he' | he'
      · exact w.refm e' he'
      · simp at he'; subst he'; exact hr
  · exact (hw q b hb).evN_le (by simp [Sys.enq_eq])

/-- Adding an EffectRef for a new interaction of the owner. -/
theorem wf_addOut {p : Principal} {u : IxId} {s : EStat V} (hw : ∀ q b, σ.box q = some b → BoxWF σ q b)
    (hu : ∀ b, σ.box p = some b → u ∉ b.pout.map (·.1)) (ho : u.owner = p) :
    ∀ q b, (σ.addOut p u s).box q = some b → BoxWF (σ.addOut p u s) q b := by
  rw [Sys.addOut_eq]
  refine wf_modBox hw (fun b hb => ?_)
  have w := hw p b hb
  refine ⟨w.pin, ?_, w.inbox, ?_, w.comp, fun e he n hn => by simp; exact w.msg e he n hn, w.cid, w.refm⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨w.pout, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha c hc; simp at hc; subst hc
    intro e; subst e; exact hu b hb ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact w.owner x hx
    · simp at hx; subst hx; exact ho

/-- A fresh interaction has no EffectRef yet. -/
theorem Inv.fresh_not_out (h : Inv σ) (p : Principal) :
    ∀ b, σ.box p = some b → σ.fresh p ∉ b.pout.map (·.1) := by
  intro b hb hm
  obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
  have := h.pout_born hb hx
  rw [hx1] at this
  exact fresh_unborn p this

/-! ## The rules -/

theorem fresh_modBox (p q : Principal) (f : Box V → Box V) : (σ.modBox q f).fresh p = σ.fresh p := by
  simp [Sys.fresh]

theorem inv_ask (h : Inv σ) {p t : Principal} (body : Option V) (hp : σ.active p = true)
    (ht : σ.receives t = true) : Inv (σ.doAsk p t body) := by
  unfold Sys.doAsk
  dsimp only
  have hbp := box_isSome_of_active hp
  have hbt := box_isSome_of_receives ht
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have hid : (σ.msgEv .message p none (some (σ.fresh p)) body).id = .msg σ.evN := rfl
  have href : (σ.msgEv .message p none (some (σ.fresh p)) body).ref = some (σ.fresh p) := rfl
  have hkm : (σ.msgEv .message p none (some (σ.fresh p)) body).kind = .message := rfl
  generalize σ.msgEv .message p none (some (σ.fresh p)) body = ev at hid href hkm ⊢
  have hfr : ((σ.addOut p (σ.fresh p) (.live none)).enq t ev).tickE.fresh p = σ.fresh p := by
    simp [Sys.fresh, Sys.enq_eq, Sys.addOut_eq]
  generalize hu : σ.fresh p = u at hun hid href hfr ⊢
  -- locations
  have hAt : ∀ w L, At ((((σ.addOut p u (.live none)).enq t ev).tickE).tick p) w L ↔
      At σ w L ∨ (L = .queued t (.msg σ.evN) ∧ w = u) := by
    intro w L
    simp only [At_tick, At_tickE, At_enq, At_addOut, hid, href]
    have hbt' : ((σ.addOut p u (.live none)).box t).isSome := by
      simp only [Sys.addOut_eq, Sys.box_modBox]; split <;> simp_all
    simp only [hbt', true_and]
    constructor
    · rintro ((h1 | ⟨-, -, -, -, h2⟩) | (⟨h3, h4⟩ | ⟨-, -, h5⟩))
      · exact Or.inl h1
      · simp [EStat.isReady] at h2
      · exact Or.inr ⟨h3, (Option.some.inj h4).symm⟩
      · cases h5
    · rintro (h1 | ⟨h3, rfl⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl ⟨h3, rfl⟩)
  have hLive : ∀ w, Live ((((σ.addOut p u (.live none)).enq t ev).tickE).tick p) w ↔ Live σ w ∨ w = u := by
    intro w
    simp only [Live_tick, Live_tickE, Live_enq, Live_addOut]
    constructor
    · rintro (h1 | ⟨-, rfl, -, -⟩)
      · exact Or.inl h1
      · exact Or.inr rfl
    · rintro (h1 | rfl)
      · exact Or.inl h1
      · exact Or.inr ⟨hbp, rfl, by rw [← hu]; rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun w => w = u) (fun _ => .queued t (.msg σ.evN)) (fun w => ?_) (fun w hw L => ?_)
      (fun w hw => ?_) (fun w hw L => ?_) (fun w hw => ?_)
    · rw [Born_tick, hfr]; simp [Sys.enq_eq, Sys.addOut_eq]
    · subst hw; rw [hAt]
      exact ⟨fun hh => hh.elim (fun h1 => absurd h1 (h.unborn hun L)) (fun h2 => h2.1), fun e => Or.inr ⟨e, rfl⟩⟩
    · subst hw; rw [hLive]; simp [Loc.Open]
    · rw [hAt]; exact ⟨fun hh => hh.elim id (fun h2 => absurd h2.2 hw), Or.inl⟩
    · rw [hLive]; exact ⟨fun hh => hh.elim id (fun h2 => absurd h2 hw), Or.inl⟩
  · refine wf_tick (wf_enqE (wf_addOut h.wf ?_ ?_) (by simpa [Sys.addOut_eq] using hid)
      (fun o ho => by rw [hkm] at ho; cases ho) (fun _ => hkm))
    · rw [← hu]; exact h.fresh_not_out p
    · rw [← hu]; rfl
  · exact ((((h.shape.modBox (receives_of_active hp) _).modBox (by simp [Sys.addOut_eq]; exact ht) _).tickE).tick p)

theorem inv_fail (h : Inv σ) {p : Principal} (hp : σ.receives p = true) : Inv (σ.doFail p) := by
  unfold Sys.doFail
  apply inv_recRes
  have hbp := box_isSome_of_receives hp
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have hfr : (σ.addOut p (σ.fresh p) (.ready .failed none)).fresh p = σ.fresh p := by simp [Sys.fresh, Sys.addOut_eq]
  generalize hu : σ.fresh p = u at hun hfr ⊢
  have hAt : ∀ w L, At ((σ.addOut p u (.ready .failed none)).tick p) w L ↔ At σ w L ∨ (L = .ready ∧ w = u) := by
    intro w L
    simp only [At_tick, At_addOut, hbp, true_and, EStat.isReady, and_true]
    constructor
    · rintro (h1 | ⟨h2, h3, -⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, h3⟩
    · rintro (h1 | ⟨h2, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, rfl, by rw [← hu]; rfl⟩
  have hLive : ∀ w, Live ((σ.addOut p u (.ready .failed none)).tick p) w ↔ Live σ w := by
    intro w; simp [Live_addOut, EStat.isLive]
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun w => w = u) (fun _ => .ready) (fun w => ?_) (fun w hw L => ?_)
      (fun w hw => ?_) (fun w hw L => ?_) (fun w hw => ?_)
    · rw [Born_tick, hfr]; simp [Sys.addOut_eq]
    · subst hw; rw [hAt]
      exact ⟨fun hh => hh.elim (fun h1 => absurd h1 (h.unborn hun L)) (fun h2 => h2.1), fun e => Or.inr ⟨e, rfl⟩⟩
    · subst hw; rw [hLive]; simp only [Loc.Open, iff_false]; exact h.unborn_live hun
    · rw [hAt]; exact ⟨fun hh => hh.elim id (fun h2 => absurd h2.2 hw), Or.inl⟩
    · exact hLive w
  · refine wf_tick (wf_addOut h.wf ?_ ?_)
    · rw [← hu]; exact h.fresh_not_out p
    · rw [← hu]; rfl
  · exact (h.shape.modBox hp _).tick p

/-- Enqueueing an event that carries no EventRef and is not a completion, then finishing a fresh interaction:
    the shape of a send and of an observation. -/
theorem inv_sendLike (h : Inv σ) {p t : Principal} (ev : Event V) (hp : σ.receives p = true)
    (ht : σ.receives t = true) (hid : ev.id = .msg σ.evN) (href : ev.ref = none)
    (hk : ∀ o, ev.kind ≠ .completion o) :
    Inv (((σ.enq t ev).tickE.tick p).markFin (σ.fresh p)) := by
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have hfr : (σ.enq t ev).tickE.fresh p = σ.fresh p := by simp [Sys.fresh, Sys.enq_eq]
  generalize hu : σ.fresh p = u at hun hfr ⊢
  have hAt : ∀ w L, At (((σ.enq t ev).tickE.tick p).markFin u) w L ↔ At σ w L ∨ (L = .fin ∧ w = u) := by
    intro w L
    simp only [At_markFin, At_tick, At_tickE, At_enq, hid, href]
    constructor
    · rintro ((h1 | ⟨-, (⟨-, h2⟩ | ⟨-, -, h3⟩)⟩) | h4)
      · exact Or.inl h1
      · cases h2
      · cases h3
      · exact Or.inr h4
    · rintro (h1 | h4)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h4
  have hLive : ∀ w, Live (((σ.enq t ev).tickE.tick p).markFin u) w ↔ Live σ w := by
    intro w; simp [Live_enq]
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun w => w = u) (fun _ => .fin) (fun w => ?_) (fun w hw L => ?_)
      (fun w hw => ?_) (fun w hw L => ?_) (fun w hw => ?_)
    · rw [Born_markFin, Born_tick, hfr]; simp [Sys.enq_eq]
    · subst hw; rw [hAt]
      exact ⟨fun hh => hh.elim (fun h1 => absurd h1 (h.unborn hun L)) (fun h2 => h2.1), fun e => Or.inr ⟨e, rfl⟩⟩
    · subst hw; rw [hLive]; simp only [Loc.Open, iff_false]; exact h.unborn_live hun
    · rw [hAt]; exact ⟨fun hh => hh.elim id (fun h2 => absurd h2.2 hw), Or.inl⟩
    · exact hLive w
  · exact wf_markFin (wf_tick (wf_enqE h.wf hid hk (by rw [href]; simp)))
  · exact (((h.shape.modBox ht _).tickE).tick p).markFin u

theorem inv_send (h : Inv σ) {p t : Principal} (k : Kind) (body : Option V) (hp : σ.receives p = true)
    (ht : σ.receives t = true) (hk : ∀ o, k ≠ .completion o) : Inv (σ.doSend p t k body) :=
  inv_sendLike h _ hp ht rfl rfl hk

theorem inv_emit (h : Inv σ) {p : Principal} {u : IxId} (body : Option V) (hp : σ.receives p = true)
    (ht : σ.receives u.owner = true) : Inv (σ.doEmit p u body) :=
  inv_sendLike h _ hp ht rfl rfl (fun o ho => by cases ho)

theorem inv_grant (h : Inv σ) (p q t : Principal) (r : Right) (hp : σ.receives p = true) :
    Inv (σ.doGrant p q t r) := by
  unfold Sys.doGrant
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have h0 : Inv { σ with grants := σ.grants ++ [(q, t, r)] } :=
    ⟨⟨h.cons.ex, h.cons.uniq, h.cons.born, h.cons.live⟩, fun q b hb => (h.wf q b hb).evN_le (Nat.le_refl _),
     ⟨h.shape.exec, h.shape.user, h.shape.execs, h.shape.ended, h.shape.open_⟩⟩
  generalize hσ0 : ({ σ with grants := σ.grants ++ [(q, t, r)] } : Sys V) = σ0 at h0
  have hfr : σ0.fresh p = σ.fresh p := by rw [← hσ0]; rfl
  have hb0 : ∀ w, Born σ0 w ↔ Born σ w := by intro w; rw [← hσ0]; rfl
  have hrecv : σ0.receives p = true := by rw [← hσ0]; exact hp
  rw [← hfr]
  have hun0 : ¬ Born σ0 (σ0.fresh p) := fresh_unborn p
  generalize hu : σ0.fresh p = u at hun0 hfr ⊢
  have hAt : ∀ w L, At ((σ0.tick p).markFin u) w L ↔ At σ0 w L ∨ (L = .fin ∧ w = u) := by
    intro w L; rw [At_markFin, At_tick]
  refine ⟨?_, wf_markFin (wf_tick h0.wf), (h0.shape.tick p).markFin u⟩
  refine h0.cons.change (fun w => w = u) (fun _ => .fin) (fun w => ?_) (fun w hw L => ?_)
    (fun w hw => ?_) (fun w hw L => ?_) (fun w hw => ?_)
  · rw [Born_markFin, Born_tick, hu]
  · subst hw; rw [hAt]
    exact ⟨fun hh => hh.elim (fun h1 => absurd h1 (h0.unborn hun0 L)) (fun h2 => h2.1), fun e => Or.inr ⟨e, rfl⟩⟩
  · subst hw; simp only [Live_markFin, Live_tick, Loc.Open, iff_false]; exact h0.unborn_live hun0
  · rw [hAt]; exact ⟨fun hh => hh.elim id (fun h2 => absurd h2.2 hw), Or.inl⟩
  · simp only [Live_markFin, Live_tick]

theorem inv_join (h : Inv σ) {n : Nat} (hn : σ.node (.user n) = none) :
    Inv { σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) } := by
  have hbox : ∀ q, ({ σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) } : Sys V).box q =
      if q = .user n then some Box.empty else σ.box q := by
    intro q; by_cases e : q = .user n <;> simp [Sys.box, upd, e]
  have hxi : ∀ x, ({ σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) } : Sys V).xi x = σ.xi x := by
    intro x; simp [Sys.xi, upd]
  have hold : σ.box (.user n) = none := by simp [Sys.box, hn]
  have hAt : ∀ w L, At ({ σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) } : Sys V) w L ↔
      At σ w L := by
    intro w L
    cases L with
    | pin q => simp only [At, hbox]; by_cases e : q = .user n <;> simp [e, Box.empty, hold]
    | own x => simp only [At, hxi]
    | queued q i => simp only [At, hbox]; by_cases e : q = .user n <;> simp [e, Box.empty, hold]
    | comp => simp only [At, hbox]; by_cases e : w.owner = .user n <;> simp [e, Box.empty, hold]
    | ready => simp only [At, hbox]; by_cases e : w.owner = .user n <;> simp [e, Box.empty, hold]
    | fin => rfl
  refine ⟨h.cons.same (fun w => Iff.rfl) hAt (fun w => ?_), ?_, ?_⟩
  · simp only [Live, hbox]; by_cases e : w.owner = .user n <;> simp [e, Box.empty, hold]
  · intro q b hb
    rw [hbox] at hb
    split at hb
    · next e => subst e; cases hb; exact ⟨by simp [Box.empty], by simp [Box.empty], by simp [Box.empty],
        by simp [Box.empty], by simp [Box.empty], by simp [Box.empty], by simp [Box.empty], by simp [Box.empty]⟩
    · exact (h.wf q b hb).evN_le (Nat.le_refl _)
  · refine ⟨fun x nd hx => ?_, fun m nd hm => ?_, ⟨h.shape.execs.1, fun x hx => ?_⟩, fun x nd i hx => ?_,
      fun x i hx => ?_⟩
    · simp [upd] at hx; exact h.shape.exec x nd hx
    · simp only [upd] at hm; split at hm
      · cases hm; rfl
      · exact h.shape.user m nd hm
    · simp [upd]; exact h.shape.execs.2 x hx
    · simp [upd] at hx; exact h.shape.ended x nd i hx
    · rw [hxi] at hx; exact h.shape.open_ x i hx

/-! ## Consuming events -/

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (he : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · exfalso; apply h.1; rw [← ha, he]; exact List.mem_map_of_mem hb
    · exfalso; apply h.1; rw [← hb, ← he]; exact List.mem_map_of_mem ha
    · exact ih h.2 ha hb

/-- A queued location with an event's identity is that event. -/
theorem Inv.queued_ref (h : Inv σ) {p : Principal} {b : Box V} (hb : σ.box p = some b) {e : Event V}
    (he : e ∈ b.inbox) {w : IxId} (hw : At σ w (.queued p e.id)) : e.ref = some w := by
  obtain ⟨b', hb', e', he', hid, hr⟩ := hw
  rw [hb] at hb'; cases hb'
  have := nodup_map_inj (h.wf p b hb).inbox he' he hid
  rw [← this]; exact hr

/-- A message has no completion identity. -/
theorem Inv.msg_not_comp (h : Inv σ) {p : Principal} {b : Box V} (hb : σ.box p = some b) {e : Event V}
    (he : e ∈ b.inbox) (hk : ∀ o, e.kind ≠ .completion o) (w : IxId) : e.id ≠ .comp w := by
  intro hid
  obtain ⟨o, ho⟩ := ((h.wf p b hb).cid e he).mp ⟨w, hid⟩
  exact hk o ho

/-- Well-formedness survives shrinking a box. -/
theorem BoxWF.sub {σ' : Sys V} {p : Principal} {b b' : Box V} (h : BoxWF σ p b) (he : σ.evN ≤ σ'.evN)
    (hi : b'.inbox.Sublist b.inbox) (hp : b'.pin.Sublist b.pin) (ho : b'.pout.Sublist b.pout) : BoxWF σ' p b' where
  pin := h.pin.sublist hp
  pout := h.pout.sublist (ho.map _)
  inbox := h.inbox.sublist (hi.map _)
  owner := fun x hx => h.owner x (ho.subset hx)
  comp := fun e he' u hu => h.comp e (hi.subset he') u hu
  msg := fun e he' n hn => Nat.lt_of_lt_of_le (h.msg e (hi.subset he') n hn) he
  cid := fun e he' => h.cid e (hi.subset he')
  refm := fun e he' => h.refm e (hi.subset he')

theorem take_sublist (b : Box V) (e : Event V) : (b.take e).Sublist b.inbox := List.filter_sublist

/-- Stripping an EventRef from queued events keeps every box well-formed. -/
theorem wf_strip {q : Principal} {u : IxId} (hw : ∀ p b, σ.box p = some b → BoxWF σ p b) :
    ∀ p b, (σ.modBox q (stripF u)).box p = some b → BoxWF (σ.modBox q (stripF u)) p b := by
  refine wf_modBox hw (fun b hb => ?_)
  have h := hw q b hb
  have hid : (b.inbox.map (stripE u)).map (·.id) = b.inbox.map (·.id) := by
    rw [List.map_map]; congr 1; funext e; simp
  exact {
    pin := h.pin, pout := h.pout
    inbox := by show ((b.inbox.map (stripE u)).map (·.id)).Nodup; rw [hid]; exact h.inbox
    owner := h.owner
    comp := fun e' he' w hw' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      have c := h.comp e he w (by simpa using hw')
      rw [stripE_ref_none u e c.2.1]; exact c
    msg := fun e' he' n hn => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      rw [Sys.evN_modBox]; exact h.msg e he n (by simpa using hn)
    cid := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      simpa using h.cid e he
    refm := fun e' he' hs => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      rw [stripE_kind]; apply h.refm e he
      unfold stripE at hs; split at hs
      · simp at hs
      · exact hs }

theorem inv_admit (h : Inv σ) {p : Principal} {e : Event V} {b : Box V} (hrp : σ.receives p = true)
    (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .message) : Inv (σ.doAdmit p e) := by
  have heq : σ.doAdmit p e = (σ.modBox p (takeF e)).modBox p (pinAddF e.ref.toList) := by
    rw [← Sys.modBox_comp]; rfl
  rw [heq]
  have hnc : ∀ w, e.id ≠ .comp w := h.msg_not_comp hb he (fun o ho => by rw [hk] at ho; cases ho)
  have hbs : ((σ.modBox p (takeF e)).box p).isSome := by simp [hb]
  have hAt : ∀ w L, At ((σ.modBox p (takeF e)).modBox p (pinAddF e.ref.toList)) w L ↔
      (At σ w L ∧ ¬ L = .queued p e.id) ∨ (L = .pin p ∧ e.ref = some w) := by
    intro w L
    rw [At_pinAdd, At_take]
    simp only [hbs, true_and, Option.mem_toList]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h3, h4⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h3, h4⟩
    · rintro (⟨h1, h2⟩ | ⟨h3, h4⟩)
      · exact Or.inl ⟨h1, h2, fun ⟨_, _, h5⟩ => hnc w h5⟩
      · exact Or.inr ⟨h3, h4⟩
  have hLive : ∀ w, Live ((σ.modBox p (takeF e)).modBox p (pinAddF e.ref.toList)) w ↔ Live σ w := by
    intro w; rw [Live_pinAdd, Live_take]
  refine ⟨?_, ?_, ?_⟩
  · rcases Option.eq_none_or_eq_some e.ref with hr | ⟨u, hr⟩
    · refine h.cons.same (fun w => by simp) (fun w L => ?_) hLive
      rw [hAt, hr]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact h1
        · cases h2
      · intro h1
        refine Or.inl ⟨h1, fun hq => ?_⟩
        subst hq; have := h.queued_ref hb he h1; rw [hr] at this; cases this
    · have hq : At σ u (.queued p e.id) := ⟨b, hb, e, he, rfl, hr⟩
      refine h.cons.change (fun w => w = u) (fun _ => .pin p)
        (fun w => by simp; rintro rfl; exact h.cons.born _ _ hq) (fun w hw L => ?_)
        (fun w hw => ?_) (fun w hw L => ?_) (fun w hw => ?_)
      · subst hw; rw [hAt, hr]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h3, -⟩)
          · exact absurd (h.cons.uniq _ _ _ h1 hq) h2
          · exact h3
        · intro h3; exact Or.inr ⟨h3, rfl⟩
      · subst hw; rw [hLive, h.cons.live]
        exact ⟨fun _ => trivial, fun _ => ⟨_, hq, trivial⟩⟩
      · rw [hAt, hr]
        constructor
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · exact h1
          · cases h2; exact absurd rfl hw
        · intro h1
          refine Or.inl ⟨h1, fun hL => ?_⟩
          subst hL; have := h.queued_ref hb he h1; rw [hr] at this; cases this; exact hw rfl
      · exact hLive w
  · rw [← Sys.modBox_comp]
    refine wf_modBox h.wf (fun b0 hb0 => ?_)
    rw [hb] at hb0; cases hb0
    have w := h.wf p b hb
    have hpin : (b.pin ++ e.ref.toList).Nodup := by
      cases hr : e.ref with
      | none => simpa using w.pin
      | some u =>
        simp only [Option.toList_some]
        rw [List.nodup_append]
        refine ⟨w.pin, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
        intro a ha c hc; simp at hc; subst hc
        intro hac; subst hac
        have h1 : At σ a (.pin p) := ⟨b, hb, ha⟩
        have h2 : At σ a (.queued p e.id) := ⟨b, hb, e, he, rfl, hr⟩
        cases h.cons.uniq _ _ _ h1 h2
    exact { pin := hpin, pout := w.pout, inbox := w.inbox.sublist ((take_sublist b e).map _), owner := w.owner,
            comp := fun e' he' => w.comp e' ((take_sublist b e).subset he'),
            msg := fun e' he' n hn => by simp; exact w.msg e' ((take_sublist b e).subset he') n hn,
            cid := fun e' he' => w.cid e' ((take_sublist b e).subset he'),
            refm := fun e' he' => w.refm e' ((take_sublist b e).subset he') }
  · rw [← Sys.modBox_comp]; exact h.shape.modBox hrp _

theorem Inv.liveAt (h : Inv σ) {p : Principal} {u : IxId} (hl : σ.liveAt p u = true) : Live σ u ∧ u.owner = p := by
  unfold Sys.liveAt at hl
  cases hb : σ.box p with
  | none => rw [hb] at hl; cases hl
  | some b =>
    rw [hb] at hl
    obtain ⟨⟨w, st⟩, hx, hx2⟩ := List.any_eq_true.mp hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hx2
    obtain ⟨rfl, hs⟩ := hx2
    have ho := (h.wf p b hb).owner _ hx
    cases st with
    | live d => exact ⟨⟨b, d, by simp at ho; rw [ho]; exact hb, hx⟩, ho⟩
    | ready o v => simp [EStat.isLive] at hs

/-- A step that removes an event carrying no obligation leaves every resource in place. -/
theorem inv_take (h : Inv σ) {p : Principal} {e : Event V} {b : Box V} (hp : σ.receives p = true)
    (hb : σ.box p = some b) (he : e ∈ b.inbox) (hr : e.ref = none) (hk : ∀ o, e.kind ≠ .completion o) :
    Inv (σ.modBox p (takeF e)) := by
  have hnc := h.msg_not_comp hb he hk
  refine ⟨h.cons.same (fun w => by simp) (fun w L => ?_) (fun w => Live_take p e w), ?_, h.shape.modBox hp _⟩
  · rw [At_take]
    refine ⟨fun hh => hh.1, fun h1 => ⟨h1, fun hq => ?_, fun ⟨_, _, h5⟩ => hnc w h5⟩⟩
    subst hq; have := h.queued_ref hb he h1; rw [hr] at this; cases this
  · refine wf_modBox h.wf (fun b0 hb0 => ?_)
    rw [hb] at hb0; cases hb0
    exact (h.wf p b hb).sub (by simp) (take_sublist b e) (List.Sublist.refl _) (List.Sublist.refl _)

theorem inv_ignore (h : Inv σ) {p : Principal} {e : Event V} {b : Box V} (hp : σ.receives p = true)
    (hb : σ.box p = some b) (he : e ∈ b.inbox) (hd : Droppable σ p e) : Inv (σ.doIgnore p e) := by
  have w := h.wf p b hb
  have hnr : e.ref = none := by
    rcases hd with ⟨_, hr⟩ | ⟨hk, _⟩ | ⟨c, x, i, hk, _⟩
    · exact hr
    · cases hr : e.ref with
      | none => rfl
      | some u => have := w.refm e he (by simp [hr]); rw [hk] at this; cases this
    · cases hr : e.ref with
      | none => rfl
      | some u => have := w.refm e he (by simp [hr]); rw [hk] at this; cases this
  have hnk : ∀ o, e.kind ≠ .completion o := by
    rcases hd with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨c, x, i, hk, _⟩ <;> intro o ho <;> rw [hk] at ho <;> cases ho
  exact inv_take h hp hb he hnr hnk

theorem inv_reflect (h : Inv σ) {p : Principal} {e : Event V} {u : IxId} {o : Outcome} {b : Box V}
    (hp : σ.receives p = true) (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .completion o)
    (ha : e.about = some u) (hl : σ.liveAt p u = true) : Inv (σ.doReflect p e u o) := by
  have w := h.wf p b hb
  obtain ⟨hlive, hown⟩ := h.liveAt hl
  obtain ⟨u', hu'⟩ := (w.cid e he).mpr ⟨o, hk⟩
  obtain ⟨-, hnr, hab⟩ := w.comp e he u' hu'
  rw [ha] at hab; cases hab
  have hcomp : At σ u .comp := ⟨b, by rw [hown]; exact hb, e, he, hu'⟩
  have heq : σ.doReflect p e u o = (σ.modBox p (takeF e)).modBox p (poutSetF u (.ready o e.body)) := by
    rw [← Sys.modBox_comp]; rfl
  rw [heq]
  have hlive1 : Live (σ.modBox p (takeF e)) u := (Live_take p e u).mpr hlive
  have hnd1 : ∀ b1, (σ.modBox p (takeF e)).box p = some b1 → (b1.pout.map (·.1)).Nodup := by
    intro b1 hb1; simp [hb] at hb1; rw [← hb1]; exact w.pout
  have hAt : ∀ x L, At ((σ.modBox p (takeF e)).modBox p (poutSetF u (.ready o e.body))) x L ↔
      (At σ x L ∧ ¬ (x = u ∧ L = .comp)) ∨ (x = u ∧ L = .ready) := by
    intro x L
    rw [At_poutSet p u _ hown hnd1 hlive1, At_take]
    simp only [EStat.isReady, and_true]
    constructor
    · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | h5)
      · refine Or.inl ⟨h1, fun ⟨hx, hL⟩ => h3 ⟨hL, by rw [hx, hown], by rw [hx, hu']⟩⟩
      · exact Or.inr h5
    · rintro (⟨h1, h2⟩ | h5)
      · by_cases hx : x = u ∧ L = .ready
        · obtain ⟨rfl, rfl⟩ := hx; exact Or.inr ⟨rfl, rfl⟩
        · refine Or.inl ⟨⟨h1, fun hq => ?_, fun ⟨hL, _, h6⟩ => h2 ⟨?_, hL⟩⟩, hx⟩
          · subst hq; have := h.queued_ref hb he h1; rw [hnr] at this; cases this
          · rw [hu'] at h6; cases h6; rfl
      · exact Or.inr h5
  have hLive : ∀ x, Live ((σ.modBox p (takeF e)).modBox p (poutSetF u (.ready o e.body))) x ↔ Live σ x ∧ x ≠ u := by
    intro x
    rw [Live_poutSet p u _ hown hlive1, Live_take]
    simp [EStat.isLive]
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun x => x = u) (fun _ => .ready) (fun x => by simp; rintro rfl; exact h.cons.born _ _ hcomp)
      (fun x hx L => ?_) (fun x hx => ?_) (fun x hx L => ?_) (fun x hx => ?_)
    · subst hx; rw [hAt]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨-, h3⟩)
        · have := h.cons.uniq _ _ _ h1 hcomp; subst this; exact absurd ⟨rfl, rfl⟩ h2
        · exact h3
      · intro h3; exact Or.inr ⟨rfl, h3⟩
    · subst hx; rw [hLive]; simp [Loc.Open]
    · rw [hAt]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h3, -⟩)
        · exact h1
        · exact absurd h3 hx
      · intro h1; exact Or.inl ⟨h1, fun ⟨h3, _⟩ => hx h3⟩
    · rw [hLive]; exact ⟨fun hh => hh.1, fun hh => ⟨hh, hx⟩⟩
  · rw [← Sys.modBox_comp]
    refine wf_modBox h.wf (fun b0 hb0 => ?_)
    rw [hb] at hb0; cases hb0
    refine { pin := w.pin, pout := ?_, inbox := w.inbox.sublist ((take_sublist b e).map _), owner := ?_,
             comp := fun e' he' => w.comp e' ((take_sublist b e).subset he'),
             msg := fun e' he' n hn => by simp; exact w.msg e' ((take_sublist b e).subset he') n hn,
             cid := fun e' he' => w.cid e' ((take_sublist b e).subset he'),
             refm := fun e' he' => w.refm e' ((take_sublist b e).subset he') }
    · simp only [Function.comp, poutSetF, takeF, List.map_map]
      have : ((fun x : IxId × EStat V => x.1) ∘ fun x => if x.1 = u then (u, EStat.ready o e.body) else x) =
          (fun x => x.1) := by
        funext x; simp only [Function.comp]; split <;> simp_all
      rw [this]; exact w.pout
    · intro x hx
      simp only [Function.comp, poutSetF, takeF, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      split
      · exact hown
      · exact w.owner y hy
  · rw [← Sys.modBox_comp]; exact h.shape.modBox hp _

theorem inv_observe (h : Inv σ) {p : Principal} {e : Event V} {u : IxId} {b : Box V}
    (hp : σ.receives p = true) (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .observation)
    (hl : σ.liveAt p u = true) : Inv (σ.doObserve p e u) := by
  have w := h.wf p b hb
  obtain ⟨hlive, hown⟩ := h.liveAt hl
  have hnk : ∀ o, e.kind ≠ .completion o := fun o ho => by rw [hk] at ho; cases ho
  have hnr : e.ref = none := by
    cases hr : e.ref with
    | none => rfl
    | some x => have := w.refm e he (by simp [hr]); rw [hk] at this; cases this
  have h1 := inv_take h hp hb he hnr hnk
  have heq : σ.doObserve p e u = (σ.modBox p (takeF e)).modBox p (poutSetF u (.live e.body)) := by
    rw [← Sys.modBox_comp]; rfl
  rw [heq]
  have hlive1 : Live (σ.modBox p (takeF e)) u := (Live_take p e u).mpr hlive
  have hnd1 : ∀ b1, (σ.modBox p (takeF e)).box p = some b1 → (b1.pout.map (·.1)).Nodup := by
    intro b1 hb1; simp [hb] at hb1; rw [← hb1]; exact w.pout
  refine ⟨h1.cons.same (fun x => by simp) (fun x L => ?_) (fun x => ?_), ?_, ?_⟩
  · rw [At_poutSet p u _ hown hnd1 hlive1]
    simp only [EStat.isReady, Bool.false_eq_true, and_false, or_false]
    refine ⟨fun hh => hh.1, fun hh => ⟨hh, fun ⟨hx, hL⟩ => ?_⟩⟩
    subst hx; subst hL
    obtain ⟨L, hL, ho⟩ := (h1.cons.live x).mp hlive1
    have := h1.cons.uniq _ _ _ hh hL; subst this; exact ho
  · rw [Live_poutSet p u _ hown hlive1]
    simp only [EStat.isLive, and_true]
    exact ⟨fun hh => hh.elim (fun a => a.1) (fun a => a ▸ hlive1), fun hh => by
      by_cases hx : x = u
      · exact Or.inr hx
      · exact Or.inl ⟨hh, hx⟩⟩
  · refine wf_modBox h1.wf (fun b0 hb0 => ?_)
    have w1 := h1.wf p b0 hb0
    refine { pin := w1.pin, inbox := w1.inbox, comp := w1.comp, cid := w1.cid, refm := w1.refm,
             msg := fun e' he' n hn => by have := w1.msg e' he' n hn; simp at this ⊢; exact this,
             pout := ?_, owner := ?_ }
    · simp only [poutSetF, List.map_map]
      have : ((fun x : IxId × EStat V => x.1) ∘ fun x => if x.1 = u then (u, EStat.live e.body) else x) =
          (fun x => x.1) := by
        funext x; simp only [Function.comp]; split <;> simp_all
      rw [this]; exact w1.pout
    · intro x hx
      simp only [poutSetF, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      split
      · exact hown
      · exact w1.owner y hy
  · exact h1.shape.modBox (by simp; exact hp) _

theorem inv_consume (h : Inv σ) {p : Principal} {u : IxId} {o : Outcome} {v : Option V} {b : Box V}
    (hp : σ.computing p = true) (hb : σ.box p = some b) (hx : (u, .ready o v) ∈ b.pout) :
    Inv (σ.doConsume p u) := by
  have w := h.wf p b hb
  have hown : u.owner = p := w.owner _ hx
  have hready : At σ u .ready := ⟨b, o, v, by rw [hown]; exact hb, hx⟩
  have hrp : σ.receives p = true := by
    unfold Sys.computing at hp; unfold Sys.receives
    cases hn : σ.node p with
    | none => rw [hn] at hp; cases hp
    | some nd =>
      rw [hn] at hp; simp only at hp ⊢
      cases hxx : nd.x with
      | none => rfl
      | some i => rw [hxx] at hp; simp only at hp; cases hl : i.life <;> simp_all [Life.isEnded]
  have heq : σ.doConsume p u = (σ.modBox p (poutDropF u)).markFin u := rfl
  rw [heq]
  have hAt : ∀ x L, At ((σ.modBox p (poutDropF u)).markFin u) x L ↔
      (At σ x L ∧ ¬ (x = u ∧ L = .ready)) ∨ (L = .fin ∧ x = u) := by
    intro x L
    rw [At_markFin, At_poutDrop]
    constructor
    · rintro (⟨h1, h2⟩ | h3)
      · exact Or.inl ⟨h1, fun ⟨a, b⟩ => h2 ⟨a, b, by rw [a]; exact hown⟩⟩
      · exact Or.inr h3
    · rintro (⟨h1, h2⟩ | h3)
      · exact Or.inl ⟨h1, fun ⟨a, b, _⟩ => h2 ⟨a, b⟩⟩
      · exact Or.inr h3
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun x => x = u) (fun _ => .fin) (fun x => by simp; rintro rfl; exact h.cons.born _ _ hready)
      (fun x hx L => ?_) (fun x hx => ?_) (fun x hx L => ?_) (fun x hx => ?_)
    · subst hx; rw [hAt]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h3, -⟩)
        · have := h.cons.uniq _ _ _ h1 hready; subst this; exact absurd ⟨rfl, rfl⟩ h2
        · exact h3
      · rintro rfl
        by_cases hf : At σ x .fin
        · cases h.cons.uniq _ _ _ hf hready
        · exact Or.inr ⟨rfl, rfl⟩
    · subst hx; simp only [Live_markFin, Live_poutDrop, Loc.Open, iff_false]
      intro ⟨hl, _⟩
      obtain ⟨L, hL, ho⟩ := (h.cons.live x).mp hl
      have := h.cons.uniq _ _ _ hL hready; subst this; exact ho
    · rw [hAt]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h3⟩)
        · exact h1
        · exact absurd h3 hx
      · intro h1; exact Or.inl ⟨h1, fun ⟨h3, _⟩ => hx h3⟩
    · simp only [Live_markFin, Live_poutDrop]
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, fun ⟨h3, _⟩ => hx h3⟩⟩
  · refine wf_markFin (wf_modBox h.wf (fun b0 hb0 => ?_))
    rw [hb] at hb0; cases hb0
    exact w.sub (by simp) (List.Sublist.refl _) (List.Sublist.refl _) List.filter_sublist
  · exact (h.shape.modBox hrp _).markFin u

/-! ## Moving and resolving EventRefs -/

/-- Enqueueing the completion of `u` at its owner, when no completion of `u` is queued there. -/
theorem wf_enqComp {u : IxId} {o : Outcome} {sd : Principal} {body : Option V}
    (hw : ∀ q b, σ.box q = some b → BoxWF σ q b) (hno : ¬ At σ u .comp) :
    ∀ q b, (σ.enq u.owner (compEv u o sd body)).box q = some b → BoxWF (σ.enq u.owner (compEv u o sd body)) q b := by
  rw [Sys.enq_eq]
  refine wf_modBox hw (fun b hb => ?_)
  have w := hw u.owner b hb
  refine { pin := w.pin, pout := w.pout, owner := w.owner, inbox := ?_, comp := ?_,
           msg := ?_, cid := ?_, refm := ?_ }
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨w.inbox, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha c hc; simp at hc; subst hc
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp ha
    intro hid; exact hno ⟨b, hb, e', he', by rw [hid]; rfl⟩
  · intro e' he' w' hw'
    rcases List.mem_append.mp he' with he' | he'
    · exact w.comp e' he' w' hw'
    · simp at he'; subst he'; simp [compEv] at hw'; subst hw'; exact ⟨rfl, rfl, rfl⟩
  · intro e' he' n hn
    rcases List.mem_append.mp he' with he' | he'
    · simp; exact w.msg e' he' n hn
    · simp at he'; subst he'; simp [compEv] at hn
  · intro e' he'
    rcases List.mem_append.mp he' with he' | he'
    · exact w.cid e' he'
    · simp at he'; subst he'; simp [compEv]
  · intro e' he'
    rcases List.mem_append.mp he' with he' | he'
    · exact w.refm e' he'
    · simp at he'; subst he'; simp [compEv]

theorem At_complete (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) (w : IxId) (L : Loc) :
    At (σ.complete u o sd body) w L ↔ At σ w L ∨
      (w = u ∧ ((σ.receives u.owner = true ∧ L = .comp) ∨ (σ.receives u.owner = false ∧ L = .fin))) := by
  unfold Sys.complete
  split
  · next hr =>
    rw [At_enq]
    have hbs := box_isSome_of_receives hr
    simp only [hbs, compEv, true_and]
    simp only [hr] at *
    grind
  · next hr =>
    rw [At_markFin]
    simp only [Bool.not_eq_true] at hr
    simp only [hr]
    grind

theorem Live_complete (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) (w : IxId) :
    Live (σ.complete u o sd body) w ↔ Live σ w := by
  unfold Sys.complete; split
  · exact Live_enq _ _ _
  · exact Live_markFin _ _

@[simp] theorem Born_complete (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) (w : IxId) :
    Born (σ.complete u o sd body) w ↔ Born σ w := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq]

@[simp] theorem fresh_complete (u : IxId) (o : Outcome) (sd p : Principal) (body : Option V) :
    (σ.complete u o sd body).fresh p = σ.fresh p := by
  unfold Sys.complete; split <;> simp [Sys.fresh, Sys.enq_eq, Sys.markFin]

theorem wf_complete {u : IxId} {o : Outcome} {sd : Principal} {body : Option V}
    (hw : ∀ q b, σ.box q = some b → BoxWF σ q b) (hno : ¬ At σ u .comp) :
    ∀ q b, (σ.complete u o sd body).box q = some b → BoxWF (σ.complete u o sd body) q b := by
  unfold Sys.complete; split
  · exact wf_enqComp hw hno
  · exact wf_markFin hw

theorem Shape.complete (hs : Shape σ) (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) :
    Shape (σ.complete u o sd body) := by
  unfold Sys.complete; split
  · next hr => exact hs.modBox hr _
  · exact hs.markFin u

/-- The owner of a live EffectRef can receive: an ended execution holds nothing. -/
theorem Inv.live_receives (h : Inv σ) {u : IxId} (hl : Live σ u) : σ.receives u.owner = true := by
  obtain ⟨b, d, hb, hx⟩ := hl
  unfold Sys.box at hb
  unfold Sys.receives
  cases hn : σ.node u.owner with
  | none => rw [hn] at hb; cases hb
  | some nd =>
    rw [hn] at hb; simp at hb; subst hb
    simp only
    cases hxi : nd.x with
    | none => rfl
    | some i =>
      simp only
      cases he : i.life.isEnded with
      | false => rfl
      | true =>
        exfalso
        cases ho : u.owner with
        | user n => rw [ho] at hn; have := h.shape.user n nd hn; rw [this] at hxi; cases hxi
        | exec x =>
          rw [ho] at hn
          have := (h.shape.ended x nd i hn hxi he).1
          rw [this] at hx; simp [Box.empty] at hx

/-- Resolving: the EventRef `u` leaves its location `L0` (described by `hrem`) for its completion; the resolver's own
    pair finishes. Covers `resolve` (from `P_in`) and `resolveQ` (from a queued event). -/
theorem inv_resolveGen (h : Inv σ) {p : Principal} {u : IxId} {o : Outcome} {body : Option V} {σ0 : Sys V}
    (L0 : Loc) (hL0 : At σ u L0) (hL0o : L0.Open) (hp : σ.receives p = true)
    (hAt0 : ∀ x L, At σ0 x L ↔ At σ x L ∧ ¬ (x = u ∧ L = L0))
    (hLive0 : ∀ x, Live σ0 x ↔ Live σ x) (hborn0 : ∀ x, Born σ0 x ↔ Born σ x)
    (hfresh0 : σ0.fresh p = σ.fresh p) (hrecv0 : ∀ q, σ0.receives q = σ.receives q)
    (hwf0 : ∀ q b, σ0.box q = some b → BoxWF σ0 q b) (hshape0 : Shape σ0) :
    Inv (((σ0.complete u o p body).tick p).markFin (σ.fresh p)) := by
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have hub : Born σ u := h.cons.born _ _ hL0
  have hne : u ≠ σ.fresh p := fun e => hun (e ▸ hub)
  have hrecvU : σ.receives u.owner = true := h.live_receives ((h.cons.live u).mpr ⟨L0, hL0, hL0o⟩)
  have hnc : ¬ At σ0 u .comp := by
    rw [hAt0]; rintro ⟨h1, h2⟩
    have := h.cons.uniq _ _ _ h1 hL0; subst this; exact h2 ⟨rfl, rfl⟩
  generalize hv : σ.fresh p = v at hun hne ⊢
  have hfr : (σ0.complete u o p body).fresh p = v := by rw [fresh_complete, hfresh0, hv]
  have hAt : ∀ x L, At (((σ0.complete u o p body).tick p).markFin v) x L ↔
      (At σ x L ∧ ¬ (x = u ∧ L = L0)) ∨ (x = u ∧ L = (if σ.receives u.owner then .comp else .fin)) ∨
      (L = .fin ∧ x = v) := by
    intro x L
    rw [At_markFin, At_tick, At_complete, hAt0, hrecv0]
    constructor
    · rintro ((h1 | ⟨h2, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩) | h5)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h2, by rw [h3]; exact h4⟩)
      · exact Or.inr (Or.inl ⟨h2, by rw [h3]; exact h4⟩)
      · exact Or.inr (Or.inr h5)
    · rintro (h1 | ⟨h2, h3⟩ | h5)
      · exact Or.inl (Or.inl h1)
      · cases hr : σ.receives u.owner
        · rw [hr] at h3; exact Or.inl (Or.inr ⟨h2, Or.inr ⟨rfl, by simpa using h3⟩⟩)
        · rw [hr] at h3; exact Or.inl (Or.inr ⟨h2, Or.inl ⟨rfl, by simpa using h3⟩⟩)
      · exact Or.inr h5
  have hLive : ∀ x, Live (((σ0.complete u o p body).tick p).markFin v) x ↔ Live σ x := by
    intro x; rw [Live_markFin, Live_tick, Live_complete, hLive0]
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun x => x = u ∨ x = v)
      (fun x => if x = u then (if σ.receives u.owner then .comp else .fin) else .fin)
      (fun x => ?_) (fun x hx L => ?_) (fun x hx => ?_) (fun x hx L => ?_) (fun x hx => ?_)
    · rw [Born_markFin, Born_tick, hfr, Born_complete, hborn0]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | (rfl | rfl))
        · exact Or.inl h1
        · exact Or.inl hub
        · exact Or.inr rfl
    · rw [hAt]
      rcases hx with rfl | rfl
      · rw [if_pos rfl]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨-, h3⟩ | ⟨-, h4⟩)
          · have := h.cons.uniq _ _ _ h1 hL0; subst this; exact absurd ⟨rfl, rfl⟩ h2
          · exact h3
          · exact absurd h4 hne
        · intro h3; exact Or.inr (Or.inl ⟨rfl, h3⟩)
      · rw [if_neg (Ne.symm hne)]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩)
          · exact absurd (h.cons.born _ _ h1) hun
          · exact absurd h3.symm hne
          · exact h4
        · intro h4; exact Or.inr (Or.inr ⟨h4, rfl⟩)
    · rw [hLive]
      rcases hx with rfl | rfl
      · rw [if_pos rfl, hrecvU]
        simp only [if_true, Loc.Open, iff_true]
        exact (h.cons.live _).mpr ⟨L0, hL0, hL0o⟩
      · rw [if_neg (Ne.symm hne)]; simp only [Loc.Open, iff_false]; exact h.unborn_live hun
    · rw [hAt]
      have h1 : x ≠ u := fun e => hx (Or.inl e)
      have h2 : x ≠ v := fun e => hx (Or.inr e)
      constructor
      · rintro (⟨h3, -⟩ | ⟨h4, -⟩ | ⟨-, h5⟩)
        · exact h3
        · exact absurd h4 h1
        · exact absurd h5 h2
      · intro h3; exact Or.inl ⟨h3, fun ⟨h4, _⟩ => h1 h4⟩
    · exact hLive x
  · exact wf_markFin (wf_tick (wf_complete hwf0 hnc))
  · exact ((hshape0.complete u o p body).tick p).markFin v

theorem wf_pinErase {p : Principal} {u : IxId} (hw : ∀ q b, σ.box q = some b → BoxWF σ q b) :
    ∀ q b, (σ.modBox p (pinEraseF u)).box q = some b → BoxWF (σ.modBox p (pinEraseF u)) q b :=
  wf_modBox hw (fun b hb => (hw p b hb).sub (by simp) (List.Sublist.refl _) (List.erase_sublist) (List.Sublist.refl _))

theorem wf_take {p : Principal} {e : Event V} (hw : ∀ q b, σ.box q = some b → BoxWF σ q b) :
    ∀ q b, (σ.modBox p (takeF e)).box q = some b → BoxWF (σ.modBox p (takeF e)) q b :=
  wf_modBox hw (fun b hb => (hw p b hb).sub (by simp) (take_sublist b e) (List.Sublist.refl _) (List.Sublist.refl _))

theorem inv_resolve (h : Inv σ) {p : Principal} {u : IxId} (o : Outcome) (body : Option V) {b : Box V}
    (hp : σ.receives p = true) (hb : σ.box p = some b) (hu : u ∈ b.pin) : Inv (σ.doResolve p u o body) := by
  unfold Sys.doResolve
  apply inv_recRes
  have hnd : ∀ b', σ.box p = some b' → b'.pin.Nodup := fun b' hb' => (h.wf p b' hb').pin
  exact inv_resolveGen h (σ0 := σ.modBox p (pinEraseF u)) (.pin p) ⟨b, hb, hu⟩ trivial hp
    (fun x L => by rw [At_pinErase p u hnd]; exact ⟨fun ⟨a, c⟩ => ⟨a, fun ⟨d, e⟩ => c ⟨e, d⟩⟩,
      fun ⟨a, c⟩ => ⟨a, fun ⟨d, e⟩ => c ⟨e, d⟩⟩⟩)
    (fun x => Live_pinErase p u x) (fun x => by simp) (by simp [Sys.fresh]) (fun q => by simp)
    (wf_pinErase h.wf) (h.shape.modBox hp _)

theorem inv_resolveQ (h : Inv σ) {p : Principal} {e : Event V} {u : IxId} (o : Outcome) {b : Box V}
    (hp : σ.receives p = true) (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .message)
    (hr : e.ref = some u) : Inv (σ.doResolveQ p e u o) := by
  unfold Sys.doResolveQ
  apply inv_recRes
  have hnc := h.msg_not_comp hb he (fun o ho => by rw [hk] at ho; cases ho)
  exact inv_resolveGen h (σ0 := σ.modBox p (takeF e)) (.queued p e.id) ⟨b, hb, e, he, rfl, hr⟩ trivial hp
    (fun x L => by
      rw [At_take]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, fun ⟨_, h4⟩ => h2 h4⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun hq => ?_, fun ⟨_, _, h5⟩ => hnc x h5⟩
        subst hq; have := h.queued_ref hb he h1; rw [hr] at this; cases this; exact h2 ⟨rfl, rfl⟩)
    (fun x => Live_take p e x) (fun x => by simp) (by simp [Sys.fresh]) (fun q => by simp)
    (wf_take h.wf) (h.shape.modBox hp _)

/-- Withdraw from `P_in` (M21): as a resolution of `u` by the requester, with the EventRef removed at its holder. -/
theorem inv_withdraw (h : Inv σ) {p q : Principal} {u : IxId} {b : Box V}
    (hp : σ.receives p = true) (hq : σ.receives q = true) (hb : σ.box q = some b) (hu : u ∈ b.pin) :
    Inv (σ.doWithdraw p q u) := by
  unfold Sys.doWithdraw
  apply inv_recRes
  have hnd : ∀ b', σ.box q = some b' → b'.pin.Nodup := fun b' hb' => (h.wf q b' hb').pin
  exact inv_resolveGen h (σ0 := σ.modBox q (pinEraseF u)) (.pin q) ⟨b, hb, hu⟩ trivial hp
    (fun x L => by rw [At_pinErase q u hnd]; exact ⟨fun ⟨a, c⟩ => ⟨a, fun ⟨d, e⟩ => c ⟨e, d⟩⟩,
      fun ⟨a, c⟩ => ⟨a, fun ⟨d, e⟩ => c ⟨e, d⟩⟩⟩)
    (fun x => Live_pinErase q u x) (fun x => by simp) (by simp [Sys.fresh]) (fun q => by simp)
    (wf_pinErase h.wf) (h.shape.modBox hq _)

/-- Withdraw while queued (M21). -/
theorem inv_withdrawQ (h : Inv σ) {p q : Principal} {e : Event V} {u : IxId} {b : Box V}
    (hp : σ.receives p = true) (hq : σ.receives q = true) (hb : σ.box q = some b) (he : e ∈ b.inbox)
    (hk : e.kind = .message) (hr : e.ref = some u) : Inv (σ.doWithdrawQ p q u) := by
  unfold Sys.doWithdrawQ
  apply inv_recRes
  have hL0 : At σ u (.queued q e.id) := ⟨b, hb, e, he, rfl, hr⟩
  exact inv_resolveGen h (σ0 := σ.modBox q (stripF u)) (.queued q e.id) hL0 trivial hp
    (fun x L => by
      rw [At_stripF]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨e1, e2⟩ => h2 ⟨e1, e.id, e2⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun ⟨e1, i, e2⟩ => h2 ⟨e1, ?_⟩⟩
        subst e1 e2; exact h.cons.uniq _ _ _ h1 hL0)
    (fun x => Live_stripF q u x) (fun x => by simp) (by simp [Sys.fresh]) (fun q => by simp)
    (wf_strip h.wf) (h.shape.modBox hq _)

/-- Moving: the EventRef `u` leaves its location `L0` (described for `σ0`) for a fresh message at `t`; the mover's own
    pair finishes. Covers `forward` (from `P_in`) and `forwardQ` (from a queued event). -/
theorem inv_moveGen (h : Inv σ) {p t : Principal} {u : IxId} {body : Option V} {σ0 : Sys V}
    (L0 : Loc) (hL0 : At σ u L0) (hL0o : L0.Open) (hp : σ.receives p = true) (ht : σ.receives t = true)
    (hAt0 : ∀ x L, At σ0 x L ↔ At σ x L ∧ ¬ (x = u ∧ L = L0))
    (hLive0 : ∀ x, Live σ0 x ↔ Live σ x) (hborn0 : ∀ x, Born σ0 x ↔ Born σ x)
    (hfresh0 : σ0.fresh p = σ.fresh p) (hrecv0 : ∀ q, σ0.receives q = σ.receives q) (hevN : σ0.evN = σ.evN)
    (hwf0 : ∀ q b, σ0.box q = some b → BoxWF σ0 q b) (hshape0 : Shape σ0) :
    Inv ((((σ0.enq t (σ.msgEv .message p none (some u) body)).tickE).tick p).markFin (σ.fresh p)) := by
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have hub : Born σ u := h.cons.born _ _ hL0
  have hne : u ≠ σ.fresh p := fun e => hun (e ▸ hub)
  have hid : (σ.msgEv .message p none (some u) body).id = .msg σ0.evN := by rw [hevN]; rfl
  have hbt : (σ0.box t).isSome := box_isSome_of_receives (by rw [hrecv0]; exact ht)
  generalize hev : σ.msgEv .message p none (some u) body = ev at hid ⊢
  have href : ev.ref = some u := by rw [← hev]; rfl
  have hkm : ev.kind = .message := by rw [← hev]; rfl
  generalize hv : σ.fresh p = v at hun hne ⊢
  have hfr : ((σ0.enq t ev).tickE).fresh p = v := by rw [← hv, ← hfresh0]; simp [Sys.fresh, Sys.enq_eq]
  have hAt : ∀ x L, At ((((σ0.enq t ev).tickE).tick p).markFin v) x L ↔
      (At σ x L ∧ ¬ (x = u ∧ L = L0)) ∨ (x = u ∧ L = .queued t (.msg σ.evN)) ∨ (L = .fin ∧ x = v) := by
    intro x L
    rw [At_markFin, At_tick, At_tickE, At_enq, hAt0, hid, href, hevN]
    simp only [hbt, true_and]
    constructor
    · rintro ((h1 | (⟨h2, h3⟩ | ⟨-, -, h4⟩)) | h5)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨(Option.some.inj h3).symm, h2⟩)
      · cases h4
      · exact Or.inr (Or.inr h5)
    · rintro (h1 | ⟨rfl, h2⟩ | h5)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl ⟨h2, rfl⟩))
      · exact Or.inr h5
  have hLive : ∀ x, Live ((((σ0.enq t ev).tickE).tick p).markFin v) x ↔ Live σ x := by
    intro x; rw [Live_markFin, Live_tick, Live_tickE, Live_enq, hLive0]
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun x => x = u ∨ x = v)
      (fun x => if x = u then .queued t (.msg σ.evN) else .fin)
      (fun x => ?_) (fun x hx L => ?_) (fun x hx => ?_) (fun x hx L => ?_) (fun x hx => ?_)
    · rw [Born_markFin, Born_tick, hfr]; simp only [Born_tickE, Sys.enq_eq, Born_modBox, hborn0]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | (rfl | rfl))
        · exact Or.inl h1
        · exact Or.inl hub
        · exact Or.inr rfl
    · rw [hAt]
      rcases hx with rfl | rfl
      · rw [if_pos rfl]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨-, h3⟩ | ⟨-, h4⟩)
          · have := h.cons.uniq _ _ _ h1 hL0; subst this; exact absurd ⟨rfl, rfl⟩ h2
          · exact h3
          · exact absurd h4 hne
        · intro h3; exact Or.inr (Or.inl ⟨rfl, h3⟩)
      · rw [if_neg (Ne.symm hne)]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩)
          · exact absurd (h.cons.born _ _ h1) hun
          · exact absurd h3.symm hne
          · exact h4
        · intro h4; exact Or.inr (Or.inr ⟨h4, rfl⟩)
    · rw [hLive]
      rcases hx with rfl | rfl
      · rw [if_pos rfl]; simp only [Loc.Open, iff_true]
        exact (h.cons.live _).mpr ⟨L0, hL0, hL0o⟩
      · rw [if_neg (Ne.symm hne)]; simp only [Loc.Open, iff_false]; exact h.unborn_live hun
    · rw [hAt]
      have h1 : x ≠ u := fun e => hx (Or.inl e)
      have h2 : x ≠ v := fun e => hx (Or.inr e)
      constructor
      · rintro (⟨h3, -⟩ | ⟨h4, -⟩ | ⟨-, h5⟩)
        · exact h3
        · exact absurd h4 h1
        · exact absurd h5 h2
      · intro h3; exact Or.inl ⟨h3, fun ⟨h4, _⟩ => h1 h4⟩
    · exact hLive x
  · refine wf_markFin (wf_tick (wf_enqE hwf0 hid (fun o ho => by rw [hkm] at ho; cases ho) (fun _ => hkm)))
  · exact (((hshape0.modBox (by rw [hrecv0]; exact ht) _).tickE).tick p).markFin v

theorem inv_forward (h : Inv σ) {p t : Principal} {u : IxId} {b : Box V} (hp : σ.receives p = true)
    (hb : σ.box p = some b) (hu : u ∈ b.pin) (ht : σ.receives t = true) : Inv (σ.doForward p u t) := by
  unfold Sys.doForward
  have hnd : ∀ b', σ.box p = some b' → b'.pin.Nodup := fun b' hb' => (h.wf p b' hb').pin
  exact inv_moveGen h (σ0 := σ.modBox p (pinEraseF u)) (.pin p) ⟨b, hb, hu⟩ trivial hp ht
    (fun x L => by rw [At_pinErase p u hnd]; exact ⟨fun ⟨a, c⟩ => ⟨a, fun ⟨d, e⟩ => c ⟨e, d⟩⟩,
      fun ⟨a, c⟩ => ⟨a, fun ⟨d, e⟩ => c ⟨e, d⟩⟩⟩)
    (fun x => Live_pinErase p u x) (fun x => by simp) (by simp [Sys.fresh]) (fun q => by simp) (by simp)
    (wf_pinErase h.wf) (h.shape.modBox hp _)

theorem inv_forwardQ (h : Inv σ) {p t : Principal} {e : Event V} {u : IxId} {b : Box V}
    (hp : σ.receives p = true) (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .message)
    (hr : e.ref = some u) (ht : σ.receives t = true) : Inv (σ.doForwardQ p e t) := by
  unfold Sys.doForwardQ
  rw [hr]
  have hnc := h.msg_not_comp hb he (fun o ho => by rw [hk] at ho; cases ho)
  exact inv_moveGen h (σ0 := σ.modBox p (takeF e)) (.queued p e.id) ⟨b, hb, e, he, rfl, hr⟩ trivial hp ht
    (fun x L => by
      rw [At_take]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, fun ⟨_, h4⟩ => h2 h4⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun hq => ?_, fun ⟨_, _, h5⟩ => hnc x h5⟩
        subst hq; have := h.queued_ref hb he h1; rw [hr] at this; cases this; exact h2 ⟨rfl, rfl⟩)
    (fun x => Live_take p e x) (fun x => by simp) (by simp [Sys.fresh]) (fun q => by simp) (by simp)
    (wf_take h.wf) (h.shape.modBox hp _)

/-! ## Lifecycle changes -/

/-- Changing an open execution's lifecycle to another open one moves nothing. -/
theorem inv_setLife (h : Inv σ) {x : ExecId} {nd : Node V} {i : XInfo} {l : Life}
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) (he : i.life.isEnded = false) (hl : l.isEnded = false) :
    Inv { σ with node := upd σ.node (.exec x) (some ⟨nd.box, some { i with life := l }⟩) } := by
  have hown : i.holdsOwn = true := h.shape.open_ x i (by simp [Sys.xi, hn, hi]) he
  have hbox : ∀ q, ({ σ with node := upd σ.node (.exec x) (some ⟨nd.box, some { i with life := l }⟩) } : Sys V).box q =
      σ.box q := by
    intro q; by_cases e : q = .exec x <;> simp [Sys.box, upd, e, hn]
  have hxi : ∀ y, ({ σ with node := upd σ.node (.exec x) (some ⟨nd.box, some { i with life := l }⟩) } : Sys V).xi y =
      if y = x then some { i with life := l } else σ.xi y := by
    intro y; by_cases e : y = x <;> simp [Sys.xi, upd, e]
  have hAt : ∀ w L, At ({ σ with node := upd σ.node (.exec x) (some ⟨nd.box, some { i with life := l }⟩) } : Sys V) w L ↔
      At σ w L := by
    intro w L
    cases L with
    | own y =>
      simp only [At, hxi]
      by_cases e : y = x
      · subst e; simp [Sys.xi, hn, hi, hown]
      · simp [e]
    | _ => simp [At, hbox]
  refine ⟨h.cons.same (fun w => Iff.rfl) hAt (fun w => by simp only [Live, hbox]), fun q b hb => ?_, ?_⟩
  · rw [hbox] at hb; exact (h.wf q b hb).evN_le (Nat.le_refl _)
  · refine ⟨fun y nd' hy => ?_, fun m nd' hm => ?_, ⟨h.shape.execs.1, fun y hy => ?_⟩,
      fun y nd' i' hy hi' he' => ?_, fun y i' hy he' => ?_⟩
    · simp only [upd] at hy; split at hy
      · next e =>
        cases e; cases hy
        obtain ⟨-, b2, c2, d2⟩ := h.shape.exec _ nd hn
        exact ⟨rfl, b2, c2, d2⟩
      · exact h.shape.exec y nd' hy
    · simp only [upd] at hm; split at hm
      · next e => cases e
      · exact h.shape.user m nd' hm
    · have := h.shape.execs.2 y hy; simp only [upd]; split <;> simp_all
    · simp only [upd] at hy; split at hy
      · next e => cases e; cases hy; cases hi'; simp at he'; rw [hl] at he'; cases he'
      · exact h.shape.ended y nd' i' hy hi' he'
    · rw [hxi] at hy; split at hy
      · cases hy; exact hown
      · exact h.shape.open_ y i' hy he'

theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b c : β) : upd (upd f a b) a c = upd f a c := by
  funext x; by_cases e : x = a <;> simp [upd, e]

theorem inv_control (h : Inv σ) {x : ExecId} {nd : Node V} {i : XInfo} {e : Event V} {c : Control} {l : Life}
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) (he : e ∈ nd.box.inbox) (hk : e.kind = .control c)
    (hl : c.apply i.life = some l) : Inv (σ.doControl x nd i e l) := by
  have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
  have hend : i.life.isEnded = false := by
    cases c <;> cases hil : i.life <;> rw [hil] at hl <;> simp [Control.apply] at hl <;> rfl
  have hlend : l.isEnded = false := by
    cases c <;> cases hil : i.life <;> rw [hil] at hl <;> simp [Control.apply] at hl <;> subst hl <;> rfl
  have hrp : σ.receives (.exec x) = true := by simp [Sys.receives, hn, hi, hend]
  have w := h.wf _ _ hb
  have hnr : e.ref = none := by
    cases hr : e.ref with
    | none => rfl
    | some u => have := w.refm e he (by simp [hr]); rw [hk] at this; cases this
  have h1 := inv_take h hrp hb he hnr (fun o ho => by rw [hk] at ho; cases ho)
  have hn1 : (σ.modBox (.exec x) (takeF e)).node (.exec x) = some ⟨takeF e nd.box, nd.x⟩ := by
    simp [Sys.node_modBox, hn]
  have h2 := inv_setLife h1 hn1 hi hend hlend
  have heq : σ.doControl x nd i e l =
      { σ.modBox (.exec x) (takeF e) with
        node := upd (σ.modBox (.exec x) (takeF e)).node (.exec x) (some ⟨takeF e nd.box, some { i with life := l }⟩) } := by
    unfold Sys.doControl Sys.modBox
    rw [hn]; simp only [upd_upd]; rfl
  rw [heq]; exact h2

theorem inv_beginEnd (h : Inv σ) {x : ExecId} {nd : Node V} {i : XInfo} (o : Outcome)
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) (hl : i.life = .active) :
    Inv (σ.doBeginEnd x nd i o) := by
  have := inv_setLife h hn hi (by rw [hl]; rfl) (l := .ending o) rfl
  unfold Sys.doBeginEnd
  have heq : ({ nd with x := some { i with life := .ending o } } : Node V) = ⟨nd.box, some { i with life := .ending o }⟩ := rfl
  rw [heq]; exact this

/-! ## Creating an execution -/

theorem node_isSome_of_active {p : Principal} (h : σ.active p = true) : (σ.node p).isSome := by
  unfold Sys.active at h; cases hn : σ.node p <;> simp_all

/-- The spawned state, with its box and execution info computed. -/
theorem spawn_box (σ : Sys V) (p : Principal) (k : XKind) (a : Option V) (hcp : Principal.exec (p.child (σ.fresh p).n) ≠ p) (q : Principal) :
    (σ.doSpawn p k a).box q =
      if q = .exec (p.child (σ.fresh p).n) then some Box.empty
      else if q = p then (σ.box p).map (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] })
      else σ.box q := by
  unfold Sys.doSpawn
  by_cases e : q = .exec (p.child (σ.fresh p).n)
  · simp [Sys.box, upd, e]
  · simp only [Sys.box, upd, e, if_false]
    have := Sys.box_modBox σ p q (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] })
    simp only [Sys.box] at this
    simp only [Sys.addOut_eq, Sys.node_tick, Sys.fresh] at this ⊢
    rw [this]

theorem spawn_xi (σ : Sys V) (p : Principal) (k : XKind) (a : Option V) (y : ExecId) :
    (σ.doSpawn p k a).xi y = if y = p.child (σ.fresh p).n then some ⟨k, .active, true⟩ else σ.xi y := by
  unfold Sys.doSpawn
  simp only [Sys.fresh]
  by_cases e : y = p.child (σ.ctr p)
  · simp [Sys.xi, upd, e]
  · have := Sys.xi_modBox σ p (fun b => { b with pout := b.pout ++ [(⟨p, σ.ctr p⟩, .live none)] }) y
    have e' : Principal.exec y ≠ Principal.exec (p.child (σ.ctr p)) := fun h => e (by cases h; rfl)
    simp only [Sys.xi, upd, e', if_false, Sys.addOut_eq, Sys.node_tick, e] at this ⊢
    exact this

theorem inv_spawn (h : Inv σ) {p : Principal} (k : XKind) (a : Option V) (hp : σ.active p = true) : Inv (σ.doSpawn p k a) := by
  have hpn := node_isSome_of_active hp
  have hpath : ∀ y, p = .exec y → y.path ≠ [] := by
    intro y hy; subst hy
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hpn
    exact (h.shape.exec y nd hnd).2.1
  have hcre : (p.child (σ.fresh p).n).creation = σ.fresh p := child_creation p _ hpath
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have hcn : σ.node (.exec (p.child (σ.fresh p).n)) = none := by
    cases hc : σ.node (.exec (p.child (σ.fresh p).n)) with
    | none => rfl
    | some nd => exact absurd (hcre ▸ (h.shape.exec _ nd hc).2.2.1) hun
  have hcp : Principal.exec (p.child (σ.fresh p).n) ≠ p := by
    intro e; rw [e] at hcn; rw [hcn] at hpn; cases hpn
  have hcpath : (p.child (σ.fresh p).n).path ≠ [] := by cases p <;> simp [Principal.child]
  have hbox := spawn_box σ p k a hcp
  have hxi := spawn_xi σ p k a
  have hbc : σ.box (.exec (p.child (σ.fresh p).n)) = none := by simp [Sys.box, hcn]
  have hxc : σ.xi (p.child (σ.fresh p).n) = none := by simp [Sys.xi, hcn]
  have hbp : (σ.box p).isSome := box_isSome_of_active hp
  have hctr : (σ.doSpawn p k a).ctr = upd σ.ctr p (σ.ctr p + 1) := by unfold Sys.doSpawn; simp [Sys.addOut_eq]
  generalize hu : σ.fresh p = u at hcre hun hcn hcp hcpath hbox hxi hbc hxc
  generalize hc : p.child u.n = c at hcre hcn hcp hcpath hbox hxi hbc hxc
  have hown : u.owner = p := by rw [← hu]; rfl
  have hAt : ∀ w L, At (σ.doSpawn p k a) w L ↔ At σ w L ∨ (L = .own c ∧ w = u) := by
    intro w L
    cases L with
    | own y =>
      simp only [At, hxi]
      by_cases e : y = c
      · subst e; simp only [if_pos rfl, hxc]; grind
      · simp [e]
    | pin q =>
      simp only [At, hbox]
      by_cases e1 : q = .exec c
      · subst e1; simp [Box.empty, hbc]
      · rw [if_neg e1]; by_cases e2 : q = p
        · subst e2; rw [if_pos rfl]; cases hb : σ.box q <;> simp
        · rw [if_neg e2]; simp
    | queued q i =>
      simp only [At, hbox]
      by_cases e1 : q = .exec c
      · subst e1; simp [Box.empty, hbc]
      · rw [if_neg e1]; by_cases e2 : q = p
        · subst e2; rw [if_pos rfl]; cases hb : σ.box q <;> simp
        · rw [if_neg e2]; simp
    | comp =>
      simp only [At, hbox]
      by_cases e1 : w.owner = .exec c
      · rw [if_pos e1, e1]; simp [Box.empty, hbc]
      · rw [if_neg e1]; by_cases e2 : w.owner = p
        · rw [if_pos e2, e2]; cases hb : σ.box p <;> simp
        · rw [if_neg e2]; simp
    | ready =>
      simp only [At, hbox]
      by_cases e1 : w.owner = .exec c
      · rw [if_pos e1, e1]; simp [Box.empty, hbc]
      · rw [if_neg e1]; by_cases e2 : w.owner = p
        · rw [if_pos e2, e2]; cases hb : σ.box p <;> simp
        · rw [if_neg e2]; simp
    | fin => simp only [At]; unfold Sys.doSpawn; simp [Sys.addOut_eq]
  have hLive : ∀ w, Live (σ.doSpawn p k a) w ↔ Live σ w ∨ w = u := by
    intro w
    simp only [Live, hbox]
    by_cases e1 : w.owner = .exec c
    · rw [if_pos e1, e1]; simp [Box.empty, hbc]
      intro e; subst e; rw [hown] at e1; exact hcp e1.symm
    · rw [if_neg e1]; by_cases e2 : w.owner = p
      · rw [if_pos e2, e2]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbp
        rw [hb]; simp; grind
      · rw [if_neg e2]
        constructor
        · intro hh; exact Or.inl hh
        · rintro (hh | rfl)
          · exact hh
          · exact absurd hown e2
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun w => w = u) (fun _ => .own c) (fun w => ?_) (fun w hw L => ?_) (fun w hw => ?_)
      (fun w hw L => ?_) (fun w hw => ?_)
    · unfold Born; rw [hctr]; obtain ⟨o, n⟩ := w; simp only [upd]
      rw [← hu]; simp only [Sys.fresh, IxId.mk.injEq]
      by_cases e : o = p
      · subst e; simp; omega
      · simp [e]
    · subst hw; rw [hAt]
      exact ⟨fun hh => hh.elim (fun h1 => absurd h1 (h.unborn hun L)) (fun h2 => h2.1), fun e => Or.inr ⟨e, rfl⟩⟩
    · subst hw; rw [hLive]; simp [Loc.Open]
    · rw [hAt]; exact ⟨fun hh => hh.elim id (fun h2 => absurd h2.2 hw), Or.inl⟩
    · rw [hLive]; exact ⟨fun hh => hh.elim id (fun h2 => absurd h2 hw), Or.inl⟩
  · intro q b hb
    rw [hbox] at hb
    have hevN : (σ.doSpawn p k a).evN = σ.evN := by unfold Sys.doSpawn; simp [Sys.addOut_eq]
    split at hb
    · cases hb
      exact { pin := by simp [Box.empty], pout := by simp [Box.empty], inbox := by simp [Box.empty],
              owner := by simp [Box.empty], comp := by simp [Box.empty], msg := by simp [Box.empty],
              cid := by simp [Box.empty], refm := by simp [Box.empty] }
    · split at hb
      · next e2 =>
        subst e2
        obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
        have w := h.wf _ b0 hb0
        refine { pin := w.pin, inbox := w.inbox, comp := w.comp, cid := w.cid, refm := w.refm,
                 msg := fun e' he' n hn => by rw [hevN]; exact w.msg e' he' n hn, pout := ?_, owner := ?_ }
        · simp only [List.map_append, List.map_cons, List.map_nil]
          rw [List.nodup_append]
          refine ⟨w.pout, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
          intro a ha c' hc'; simp at hc'; subst hc'
          intro e; subst e
          obtain ⟨x, hx, hx1⟩ := List.mem_map.mp ha
          have := h.pout_born hb0 hx; rw [hx1] at this; exact hun this
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact w.owner x hx
          · simp at hx; subst hx; exact hown
      · exact (h.wf q b hb).evN_le (Nat.le_of_eq hevN.symm)
  · have hnode : ∀ q, (σ.doSpawn p k a).node q = if q = .exec c then some ⟨Box.empty, some ⟨k, .active, true⟩⟩
        else if q = p then (σ.node p).map (fun nd => { nd with box := { nd.box with pout := nd.box.pout ++ [(u, .live none)] } })
        else σ.node q := by
      intro q; unfold Sys.doSpawn
      rw [← hc, ← hu]
      by_cases e1 : q = .exec (p.child (σ.fresh p).n)
      · simp [upd, e1, Sys.fresh]
      · have := Sys.node_modBox σ p q (fun b => { b with pout := b.pout ++ [(σ.fresh p, .live none)] })
        simp only [upd, e1, if_false, Sys.addOut_eq, Sys.node_tick, Sys.fresh] at this ⊢
        rw [this]
    have hexecs : (σ.doSpawn p k a).execs = σ.execs ++ [c] := by
      unfold Sys.doSpawn; rw [← hc, ← hu]; simp [Sys.addOut_eq]
    have hcne : c ∉ σ.execs := fun hm => by
      have := h.shape.execs.2 c hm; rw [hcn] at this; cases this
    refine ⟨fun y nd hy => ?_, fun m nd hm => ?_, ⟨?_, fun y hy => ?_⟩, fun y nd i hy hi he => ?_,
      fun y i hy he => ?_⟩
    · rw [hnode] at hy
      split at hy
      · next e =>
        cases e; cases hy
        refine ⟨rfl, hcpath, ?_, by rw [hexecs]; simp⟩
        unfold Born; rw [hctr, hcre, hown]; simp only [upd_same]; rw [← hu]; simp [Sys.fresh]
      · split at hy
        · next e2 =>
          rw [← e2] at hy
          obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hy
          obtain ⟨a1, a2, a3, a4⟩ := h.shape.exec y nd0 h0
          refine ⟨a1, a2, ?_, by rw [hexecs]; simp [a4]⟩
          have a3' := a3.mono_tick p; unfold Born at a3' ⊢; rw [hctr]; exact a3'
        · obtain ⟨a1, a2, a3, a4⟩ := h.shape.exec y nd hy
          refine ⟨a1, a2, ?_, by rw [hexecs]; simp [a4]⟩
          have a3' := a3.mono_tick p; unfold Born at a3' ⊢; rw [hctr]; exact a3'
    · rw [hnode] at hm
      split at hm
      · next e => cases e
      · split at hm
        · next e2 =>
          rw [← e2] at hm
          obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hm
          exact h.shape.user m nd0 h0
        · exact h.shape.user m nd hm
    · rw [hexecs]; rw [List.nodup_append]
      exact ⟨h.shape.execs.1, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
        fun a ha b hb => by simp at hb; subst hb; intro e; subst e; exact hcne ha⟩
    · rw [hexecs] at hy; rw [hnode]
      rcases List.mem_append.mp hy with hy | hy
      · split
        · rfl
        · split
          · simp [hpn]
          · exact h.shape.execs.2 y hy
      · simp at hy; subst hy; simp
    · rw [hnode] at hy
      split at hy
      · next e => cases e; cases hy; cases hi; simp [Life.isEnded] at he
      · split at hy
        · next e2 =>
          rw [← e2] at hy
          obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hy
          have := h.shape.ended y nd0 i h0 hi he
          exfalso
          have hrp := receives_of_active hp
          rw [← e2] at hrp
          rw [not_ended_of_receives hrp h0 hi] at he; cases he
        · exact h.shape.ended y nd i hy hi he
    · rw [hxi] at hy
      split at hy
      · cases hy; rfl
      · exact h.shape.open_ y i hy he

/-! ## The orderly end -/

/-- Finishing: the ended, emptied execution keeps every location except its creation ref. -/
theorem At_finishNode (h : Inv σ) {x : ExecId} {nd : Node V} {i : XInfo} {o : Outcome}
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) (hl : i.life = .ending o)
    (hpo : nd.box.pout = []) (hpi : nd.box.pin = []) (hq : ∀ e ∈ nd.box.inbox, e.ref = none) (w : IxId) (L : Loc) :
    At ({ σ with node := upd σ.node (.exec x) (some ⟨Box.empty, some { i with life := .ended o, holdsOwn := false }⟩) } : Sys V) w L ↔
      At σ w L ∧ ¬ (w = x.creation ∧ L = .own x) := by
  have hxi : σ.xi x = some i := by simp [Sys.xi, hn, hi]
  have hend : i.life.isEnded = false := by rw [hl]; rfl
  have hown : i.holdsOwn = true := h.shape.open_ x i hxi hend
  have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
  have hpath := (h.shape.exec x nd hn).2.1
  -- the execution's creation interaction
  have hcre : At σ x.creation (.own x) := ⟨i, hxi, hown, rfl⟩
  have hpx : x.creation.owner ≠ .exec x := by
    rw [ExecId.creation_owner]; unfold ExecId.parent
    split
    · exact fun e => Principal.noConfusion e
    · intro e
      have h2 : (⟨x.user, x.path.dropLast⟩ : ExecId) = x := Principal.exec.inj e
      have h3 := congrArg (fun y => y.path.length) h2
      simp only [List.length_dropLast] at h3
      cases hp : x.path with
      | nil => exact hpath hp
      | cons a l => rw [hp] at h3; simp at h3
  -- the state with the execution ended and emptied
  generalize hσ1 : ({ σ with node := upd σ.node (.exec x) (some ⟨Box.empty, some { i with life := .ended o, holdsOwn := false }⟩) } : Sys V) = σ1
  have hbox1 : ∀ q, σ1.box q = if q = .exec x then some Box.empty else σ.box q := by
    intro q; rw [← hσ1]; by_cases e : q = .exec x <;> simp [Sys.box, upd, e]
  have hxi1 : ∀ y, σ1.xi y = if y = x then some { i with life := .ended o, holdsOwn := false } else σ.xi y := by
    intro y; rw [← hσ1]; by_cases e : y = x <;> simp [Sys.xi, upd, e]
  have hnc : ∀ w, ¬ (At σ w .comp ∧ w.owner = .exec x) := by
    rintro w ⟨⟨b, hb', e, he, hid⟩, ho⟩
    rw [ho, hb] at hb'; cases hb'
    have hl := (h.cons.live w).mpr ⟨.comp, ⟨nd.box, by rw [ho]; exact hb, e, he, hid⟩, trivial⟩
    obtain ⟨b2, d, hb2, hx2⟩ := hl
    rw [ho, hb] at hb2; cases hb2; rw [hpo] at hx2; cases hx2
  have hAt1 : ∀ w L, At σ1 w L ↔ At σ w L ∧ ¬ (w = x.creation ∧ L = .own x) := by
    intro w L
    cases L with
    | own y =>
      simp only [At, hxi1]
      by_cases e : y = x
      · subst e; simp only [if_pos rfl]
        constructor
        · rintro ⟨j, hj, hj2, -⟩; cases hj; simp at hj2
        · rintro ⟨⟨j, -, -, h3⟩, h2⟩; exact absurd ⟨h3.symm, trivial⟩ h2
      · simp only [if_neg e]; exact ⟨fun hh => ⟨hh, fun ⟨_, h2⟩ => e (by cases h2; rfl)⟩, fun hh => hh.1⟩
    | pin q =>
      simp only [At, hbox1]
      by_cases e : q = .exec x
      · subst e; simp [Box.empty, hb, hpi]
      · simp [e]
    | queued q j =>
      simp only [At, hbox1]
      by_cases e : q = .exec x
      · subst e; simp only [if_pos rfl, hb, Option.some.injEq, exists_eq_left']
        simp [Box.empty]
        intro ev hev _ hr; rw [hq ev hev] at hr; cases hr
      · simp [e]
    | comp =>
      simp only [At, hbox1]
      by_cases e : w.owner = .exec x
      · rw [if_pos e]; simp [Box.empty]
        intro b hb' ev hev hid
        exact hnc w ⟨⟨b, hb', ev, hev, hid⟩, e⟩
      · rw [if_neg e]; simp
    | ready =>
      simp only [At, hbox1]
      by_cases e : w.owner = .exec x
      · rw [if_pos e, e, hb]; simp [Box.empty, hpo]
      · rw [if_neg e]; simp
    | fin => rw [← hσ1]; simp [At]
  exact hAt1 w L

theorem inv_finish (h : Inv σ) {x : ExecId} {nd : Node V} {i : XInfo} {o : Outcome} (v : Option V)
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) (hl : i.life = .ending o)
    (hpo : nd.box.pout = []) (hpi : nd.box.pin = []) (hq : ∀ e ∈ nd.box.inbox, e.ref = none) :
    Inv (σ.doFinish x i o v) := by
  unfold Sys.doFinish
  dsimp only
  apply inv_recRes
  have hxi : σ.xi x = some i := by simp [Sys.xi, hn, hi]
  have hend : i.life.isEnded = false := by rw [hl]; rfl
  have hown : i.holdsOwn = true := h.shape.open_ x i hxi hend
  have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
  have hpath := (h.shape.exec x nd hn).2.1
  -- the execution's creation interaction
  have hcre : At σ x.creation (.own x) := ⟨i, hxi, hown, rfl⟩
  have hpx : x.creation.owner ≠ .exec x := by
    rw [ExecId.creation_owner]; unfold ExecId.parent
    split
    · exact fun e => Principal.noConfusion e
    · intro e
      have h2 : (⟨x.user, x.path.dropLast⟩ : ExecId) = x := Principal.exec.inj e
      have h3 := congrArg (fun y => y.path.length) h2
      simp only [List.length_dropLast] at h3
      cases hp : x.path with
      | nil => exact hpath hp
      | cons a l => rw [hp] at h3; simp at h3
  -- the state with the execution ended and emptied
  generalize hσ1 : ({ σ with node := upd σ.node (.exec x) (some ⟨Box.empty, some { i with life := .ended o, holdsOwn := false }⟩) } : Sys V) = σ1
  have hbox1 : ∀ q, σ1.box q = if q = .exec x then some Box.empty else σ.box q := by
    intro q; rw [← hσ1]; by_cases e : q = .exec x <;> simp [Sys.box, upd, e]
  have hxi1 : ∀ y, σ1.xi y = if y = x then some { i with life := .ended o, holdsOwn := false } else σ.xi y := by
    intro y; rw [← hσ1]; by_cases e : y = x <;> simp [Sys.xi, upd, e]
  have hnc : ∀ w, ¬ (At σ w .comp ∧ w.owner = .exec x) := by
    rintro w ⟨⟨b, hb', e, he, hid⟩, ho⟩
    rw [ho, hb] at hb'; cases hb'
    have hl := (h.cons.live w).mpr ⟨.comp, ⟨nd.box, by rw [ho]; exact hb, e, he, hid⟩, trivial⟩
    obtain ⟨b2, d, hb2, hx2⟩ := hl
    rw [ho, hb] at hb2; cases hb2; rw [hpo] at hx2; cases hx2
  have hAt1 : ∀ w L, At σ1 w L ↔ At σ w L ∧ ¬ (w = x.creation ∧ L = .own x) := by
    intro w L; rw [← hσ1]; exact At_finishNode h hn hi hl hpo hpi hq w L
  have hLive1 : ∀ w, Live σ1 w ↔ Live σ w := by
    intro w; simp only [Live, hbox1]
    by_cases e : w.owner = .exec x
    · rw [if_pos e, e, hb]; simp [Box.empty, hpo]
    · rw [if_neg e]
  have hrecv1 : σ1.receives x.creation.owner = σ.receives x.creation.owner := by
    rw [← hσ1]; unfold Sys.receives; simp [upd, hpx]
  have hrecvU : σ.receives x.creation.owner = true := h.live_receives ((h.cons.live _).mpr ⟨_, hcre, trivial⟩)
  have hAt : ∀ w L, At (σ1.complete x.creation o (.exec x) v) w L ↔
      (At σ w L ∧ ¬ (w = x.creation ∧ L = .own x)) ∨ (w = x.creation ∧ L = .comp) := by
    intro w L
    rw [At_complete, hAt1, hrecv1, hrecvU]
    simp only [true_and, Bool.true_eq_false, false_and, or_false]
  refine ⟨?_, ?_, ?_⟩
  · refine h.cons.change (fun w => w = x.creation) (fun _ => .comp) (fun w => ?_) (fun w hw L => ?_)
      (fun w hw => ?_) (fun w hw L => ?_) (fun w hw => ?_)
    · rw [Born_complete, ← hσ1]; simp only [Born]
      exact ⟨Or.inl, fun hh => hh.elim id (fun e => e ▸ h.cons.born _ _ hcre)⟩
    · subst hw; rw [hAt]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨-, h3⟩)
        · have := h.cons.uniq _ _ _ h1 hcre; subst this; exact absurd ⟨rfl, rfl⟩ h2
        · exact h3
      · intro h3; exact Or.inr ⟨rfl, h3⟩
    · subst hw; rw [Live_complete, hLive1]; simp only [Loc.Open, iff_true]
      exact (h.cons.live _).mpr ⟨_, hcre, trivial⟩
    · rw [hAt]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h3, -⟩)
        · exact h1
        · exact absurd h3 hw
      · intro h1; exact Or.inl ⟨h1, fun ⟨h3, _⟩ => hw h3⟩
    · rw [Live_complete, hLive1]
  · refine wf_complete (fun q b hb' => ?_) (by rw [hAt1]; rintro ⟨h1, -⟩; cases h.cons.uniq _ _ _ h1 hcre)
    rw [hbox1] at hb'
    split at hb'
    · cases hb'
      exact { pin := by simp [Box.empty], pout := by simp [Box.empty], inbox := by simp [Box.empty],
              owner := by simp [Box.empty], comp := by simp [Box.empty], msg := by simp [Box.empty],
              cid := by simp [Box.empty], refm := by simp [Box.empty] }
    · rw [← hσ1]; exact (h.wf q b hb').evN_le (Nat.le_refl _)
  · apply Shape.complete
    rw [← hσ1]
    refine ⟨fun y nd' hy => ?_, fun m nd' hm => ?_, ⟨h.shape.execs.1, fun y hy => ?_⟩,
      fun y nd' j hy hj he => ?_, fun y j hy he => ?_⟩
    · simp only [upd] at hy; split at hy
      · next e =>
        cases e; cases hy
        obtain ⟨-, a2, a3, a4⟩ := h.shape.exec _ nd hn
        exact ⟨rfl, a2, a3, a4⟩
      · exact h.shape.exec y nd' hy
    · simp only [upd] at hm; split at hm
      · next e => cases e
      · exact h.shape.user m nd' hm
    · have := h.shape.execs.2 y hy; simp only [upd]; split <;> simp_all
    · simp only [upd] at hy; split at hy
      · next e => cases e; cases hy; cases hj; exact ⟨rfl, rfl⟩
      · exact h.shape.ended y nd' j hy hj he
    · have : ({ σ with node := upd σ.node (.exec x) (some ⟨Box.empty, some { i with life := .ended o, holdsOwn := false }⟩) } : Sys V).xi y = σ1.xi y := by
        rw [hσ1]
      rw [this, hxi1] at hy
      split at hy
      · cases hy; simp [Life.isEnded] at he
      · exact h.shape.open_ y j hy he

end Entelia.Model
