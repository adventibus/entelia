module

/-
  Causal integrity (core.md §7): outcomes are fixed by resolutions. With the ghost record `res` of resolutions:
  * a queued completion of `u` carries exactly the outcome and value `u` was resolved with;
  * a Ready result of `u` is exactly that resolution;
  * an interaction still held (its EventRef in some `P_in`, queue or creation ref) is unresolved;
  so each interaction is resolved at most once, and its outcome never changes.
-/
public import Entelia.Model.Guarantees

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Entelia.Model

variable {V : Type} {σ σ' : Sys V}

/-- The completion of `u`, with outcome `o` and value `v`, is queued at its owner. -/
def CompAt (σ : Sys V) (u : IxId) (o : Outcome) (v : Option V) : Prop :=
  ∃ b, σ.box u.owner = some b ∧ ∃ e ∈ b.inbox, e.id = .comp u ∧ e.kind = .completion o ∧ e.body = v

/-- `u`'s owner holds its Ready result `(o, v)`. -/
def ReadyAt (σ : Sys V) (u : IxId) (o : Outcome) (v : Option V) : Prop :=
  ∃ b, σ.box u.owner = some b ∧ (u, EStat.ready o v) ∈ b.pout

/-- `u`'s EventRef is held: in a `P_in`, carried by a queued event, or as an execution's creation ref. -/
def Held (σ : Sys V) (u : IxId) : Prop :=
  (∃ q, At σ u (.pin q)) ∨ (∃ x, At σ u (.own x)) ∨ (∃ q i, At σ u (.queued q i))

/-- Causal integrity. -/
structure Causal (σ : Sys V) : Prop where
  comp  : ∀ u o v, CompAt σ u o v → σ.res u = some (o, v)
  ready : ∀ u o v, ReadyAt σ u o v → σ.res u = some (o, v)
  held  : ∀ u, Held σ u → σ.res u = none
  born  : ∀ u, (σ.res u).isSome → Born σ u

theorem causal_init : Causal (Sys.init : Sys V) where
  comp := by intro u o v ⟨b, hb, _⟩; simp [Sys.box, Sys.init] at hb
  ready := by intro u o v ⟨b, hb, _⟩; simp [Sys.box, Sys.init] at hb
  held := by intro u _; rfl
  born := by intro u h; simp [Sys.init] at h

/-! ## How the primitives change completions, results and held refs -/

/-- Held refs are exactly the held locations, so `Held` transfers along any `At` characterization. -/
theorem Held_of_At {τ : Sys V} {u : IxId} (hA : ∀ L, At τ u L ↔ At σ u L) : Held τ u ↔ Held σ u := by
  unfold Held; simp only [hA]

theorem Held.open {u : IxId} (h : Inv σ) (hh : Held σ u) : Live σ u := by
  rcases hh with ⟨q, hq⟩ | ⟨x, hx⟩ | ⟨q, i, hq⟩
  · exact (h.cons.live u).mpr ⟨_, hq, trivial⟩
  · exact (h.cons.live u).mpr ⟨_, hx, trivial⟩
  · exact (h.cons.live u).mpr ⟨_, hq, trivial⟩

theorem Held.born {u : IxId} (h : Inv σ) (hh : Held σ u) : Born σ u := by
  rcases hh with ⟨q, hq⟩ | ⟨x, hx⟩ | ⟨q, i, hq⟩ <;> exact h.cons.born _ _ ‹_›

/-- A queued completion is at the completion location; a Ready result at the ready location. -/
theorem CompAt.at {u : IxId} {o : Outcome} {v : Option V} (hc : CompAt σ u o v) : At σ u .comp := by
  obtain ⟨b, hb, e, he, hid, -, -⟩ := hc; exact ⟨b, hb, e, he, hid⟩

theorem ReadyAt.at {u : IxId} {o : Outcome} {v : Option V} (hr : ReadyAt σ u o v) : At σ u .ready := by
  obtain ⟨b, hb, hx⟩ := hr; exact ⟨b, o, v, hb, hx⟩

/-! ## Causal integrity carries over a step that resolves only what it closes -/

/-- If a step (between valid states) adds completions and results only for resolutions it records, makes nothing
    held that was not held (or not yet created), records a resolution only for an interaction it closes, and keeps
    created interactions created, causal integrity carries over. -/
theorem Causal.step (hc : Causal σ) (h : Inv σ)
    (hcomp : ∀ u o v, CompAt σ' u o v → CompAt σ u o v ∨ σ'.res u = some (o, v))
    (hready : ∀ u o v, ReadyAt σ' u o v → ReadyAt σ u o v ∨ CompAt σ u o v ∨ σ'.res u = some (o, v))
    (hheld : ∀ u, Held σ' u → Held σ u ∨ ¬ Born σ u)
    (hres : ∀ u, σ'.res u ≠ σ.res u → Held σ u ∧ ¬ Held σ' u)
    (hborn : ∀ u, Born σ u → Born σ' u) : Causal σ' := by
  -- a resolved interaction (comp, ready) is not held, so its record does not change
  have keep : ∀ u, (σ.res u).isSome → σ'.res u = σ.res u := by
    intro u hs
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨hh, -⟩ := hres u hne
    rw [hc.held u hh] at hs; cases hs
  refine ⟨fun u o v h1 => ?_, fun u o v h1 => ?_, fun u h1 => ?_, fun u h1 => ?_⟩
  · rcases hcomp u o v h1 with h2 | h2
    · have := hc.comp u o v h2; rw [keep u (by rw [this]; rfl), this]
    · exact h2
  · rcases hready u o v h1 with h2 | h2 | h2
    · have := hc.ready u o v h2; rw [keep u (by rw [this]; rfl), this]
    · -- the completion was consumed into this result: same record
      have := hc.comp u o v h2; rw [keep u (by rw [this]; rfl), this]
    · exact h2
  · rcases hheld u h1 with h2 | h2
    · have hn := hc.held u h2
      refine Classical.byContradiction fun hne => ?_
      have := hres u (by rw [hn]; exact hne)
      exact this.2 h1
    · have hn : σ.res u = none := by
        cases hr : σ.res u with
        | none => rfl
        | some _ => exact absurd (hc.born u (by rw [hr]; rfl)) h2
      refine Classical.byContradiction fun hne => ?_
      have := (hres u (by rw [hn]; exact hne)).1
      exact h2 (this.born h)
  · by_cases hs : σ'.res u = σ.res u
    · rw [hs] at h1; exact hborn u (hc.born u h1)
    · exact hborn u ((hres u hs).1.born h)

/-! ## Completions and results under the primitives -/

@[simp] theorem CompAt_tick (p : Principal) (u : IxId) (o : Outcome) (v : Option V) :
    CompAt (σ.tick p) u o v ↔ CompAt σ u o v := Iff.rfl
@[simp] theorem CompAt_tickE (u : IxId) (o : Outcome) (v : Option V) : CompAt σ.tickE u o v ↔ CompAt σ u o v := Iff.rfl
@[simp] theorem CompAt_markFin (w u : IxId) (o : Outcome) (v : Option V) :
    CompAt (σ.markFin w) u o v ↔ CompAt σ u o v := Iff.rfl
@[simp] theorem CompAt_recRes (w u : IxId) (o' : Outcome) (v' : Option V) (o : Outcome) (v : Option V) :
    CompAt (σ.recRes w o' v') u o v ↔ CompAt σ u o v := Iff.rfl
@[simp] theorem ReadyAt_tick (p : Principal) (u : IxId) (o : Outcome) (v : Option V) :
    ReadyAt (σ.tick p) u o v ↔ ReadyAt σ u o v := Iff.rfl
@[simp] theorem ReadyAt_tickE (u : IxId) (o : Outcome) (v : Option V) : ReadyAt σ.tickE u o v ↔ ReadyAt σ u o v :=
  Iff.rfl
@[simp] theorem ReadyAt_markFin (w u : IxId) (o : Outcome) (v : Option V) :
    ReadyAt (σ.markFin w) u o v ↔ ReadyAt σ u o v := Iff.rfl
@[simp] theorem ReadyAt_recRes (w u : IxId) (o' : Outcome) (v' : Option V) (o : Outcome) (v : Option V) :
    ReadyAt (σ.recRes w o' v') u o v ↔ ReadyAt σ u o v := Iff.rfl
@[simp] theorem Held_tick (p : Principal) (u : IxId) : Held (σ.tick p) u ↔ Held σ u := Iff.rfl
@[simp] theorem Held_tickE (u : IxId) : Held σ.tickE u ↔ Held σ u := Iff.rfl
@[simp] theorem Held_recRes (w u : IxId) (o : Outcome) (v : Option V) : Held (σ.recRes w o v) u ↔ Held σ u := Iff.rfl
theorem Held_markFin (w u : IxId) : Held (σ.markFin w) u ↔ Held σ u := by
  unfold Held; simp [At_markFin]

/-- A box edit at `p` that keeps the queue and `P_out` up to additions described by `fi`, `fo`. -/
theorem CompAt_modBox (p : Principal) (f : Box V → Box V) (u : IxId) (o : Outcome) (v : Option V) :
    CompAt (σ.modBox p f) u o v ↔
      if u.owner = p then ∃ b, σ.box p = some b ∧ ∃ e ∈ (f b).inbox, e.id = .comp u ∧ e.kind = .completion o ∧ e.body = v
      else CompAt σ u o v := by
  unfold CompAt
  rw [Sys.box_modBox]
  split
  · cases hb : σ.box p <;> simp
  · rfl

theorem ReadyAt_modBox (p : Principal) (f : Box V → Box V) (u : IxId) (o : Outcome) (v : Option V) :
    ReadyAt (σ.modBox p f) u o v ↔
      if u.owner = p then ∃ b, σ.box p = some b ∧ (u, EStat.ready o v) ∈ (f b).pout else ReadyAt σ u o v := by
  unfold ReadyAt
  rw [Sys.box_modBox]
  split
  · cases hb : σ.box p <;> simp
  · rfl

theorem Held_modBox (p : Principal) (f : Box V → Box V) (u : IxId) :
    Held (σ.modBox p f) u ↔
      (∃ b, σ.box p = some b ∧ (u ∈ (f b).pin ∨ ∃ e ∈ (f b).inbox, e.ref = some u)) ∨
      (∃ q, q ≠ p ∧ At σ u (.pin q)) ∨ (∃ x, At σ u (.own x)) ∨ (∃ q i, q ≠ p ∧ At σ u (.queued q i)) := by
  unfold Held At
  simp only [Sys.box_modBox, Sys.xi_modBox]
  constructor
  · rintro (⟨q, b, hb, hu⟩ | ⟨x, hx⟩ | ⟨q, i, b, hb, e, he, hid, hr⟩)
    · split at hb
      · next e => subst e; obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.mp hb; exact Or.inl ⟨b0, h0, Or.inl hu⟩
      · next e => exact Or.inr (Or.inl ⟨q, e, b, hb, hu⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx⟩))
    · split at hb
      · next e' => subst e'; obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.mp hb; exact Or.inl ⟨b0, h0, Or.inr ⟨e, he, hr⟩⟩
      · next e' => exact Or.inr (Or.inr (Or.inr ⟨q, i, e', b, hb, e, he, hid, hr⟩))
  · rintro (⟨b0, h0, hu | ⟨e, he, hr⟩⟩ | ⟨q, hq, b, hb, hu⟩ | ⟨x, hx⟩ | ⟨q, i, hq, b, hb, e, he, hi, hr⟩)
    · exact Or.inl ⟨p, f b0, by simp [h0], hu⟩
    · exact Or.inr (Or.inr ⟨p, e.id, f b0, by simp [h0], e, he, rfl, hr⟩)
    · exact Or.inl ⟨q, b, by simp [hq, hb], hu⟩
    · exact Or.inr (Or.inl ⟨x, hx⟩)
    · exact Or.inr (Or.inr ⟨q, i, b, by simp [hq, hb], e, he, hi, hr⟩)

/-- Held, read from a box: in its `P_in` or carried by its queued events. -/
theorem held_in_box {p : Principal} {b : Box V} (hb : σ.box p = some b) {u : IxId}
    (hu : u ∈ b.pin ∨ ∃ e ∈ b.inbox, e.ref = some u) : Held σ u := by
  rcases hu with hu | ⟨e, he, hr⟩
  · exact Or.inl ⟨p, b, hb, hu⟩
  · exact Or.inr (Or.inr ⟨p, e.id, b, hb, e, he, rfl, hr⟩)

/-! ## Primitives that keep causal integrity -/

theorem Causal.tick (hc : Causal σ) (p : Principal) : Causal (σ.tick p) :=
  ⟨hc.comp, hc.ready, hc.held, fun u h => (Born_tick p u).mpr (Or.inl (hc.born u h))⟩

theorem Causal.tickE (hc : Causal σ) : Causal σ.tickE := ⟨hc.comp, hc.ready, hc.held, hc.born⟩

theorem Causal.markFin (hc : Causal σ) (w : IxId) : Causal (σ.markFin w) :=
  ⟨hc.comp, hc.ready, fun u h => hc.held u ((Held_markFin w u).mp h), hc.born⟩

/-- Changing one box so that it gains no completion, no Ready result, and no held ref that was not held before (or is
    unresolved). -/
theorem Causal.modBox (hc : Causal σ) (p : Principal) (f : Box V → Box V)
    (fc : ∀ b, σ.box p = some b → ∀ e ∈ (f b).inbox, ∀ u, e.id = .comp u → e ∈ b.inbox)
    (fr : ∀ b, σ.box p = some b → ∀ u o v, (u, EStat.ready o v) ∈ (f b).pout →
      (u, EStat.ready o v) ∈ b.pout ∨ CompAt σ u o v)
    (fh : ∀ b, σ.box p = some b → ∀ u, (u ∈ (f b).pin ∨ ∃ e ∈ (f b).inbox, e.ref = some u) →
      (u ∈ b.pin ∨ ∃ e ∈ b.inbox, e.ref = some u) ∨ σ.res u = none) :
    Causal (σ.modBox p f) := by
  have hres : (σ.modBox p f).res = σ.res := by unfold Sys.modBox; split <;> rfl
  refine ⟨fun u o v h1 => ?_, fun u o v h1 => ?_, fun u h1 => ?_, fun u h1 => ?_⟩ <;> (try rw [hres]) <;>
    (try rw [hres] at h1)
  · rw [CompAt_modBox] at h1
    split at h1
    · next he =>
      obtain ⟨b, hb, e, he', h2, h3, h4⟩ := h1
      exact hc.comp u o v ⟨b, by rw [he]; exact hb, e, fc b hb e he' u h2, h2, h3, h4⟩
    · exact hc.comp u o v h1
  · rw [ReadyAt_modBox] at h1
    split at h1
    · next he =>
      obtain ⟨b, hb, hx⟩ := h1
      rcases fr b hb u o v hx with hx' | hc'
      · exact hc.ready u o v ⟨b, by rw [he]; exact hb, hx'⟩
      · exact hc.comp u o v hc'
    · exact hc.ready u o v h1
  · rw [Held_modBox] at h1
    rcases h1 with ⟨b, hb, hu⟩ | ⟨q, -, hq⟩ | ⟨x, hx⟩ | ⟨q, i, -, hq⟩
    · rcases fh b hb u hu with hu' | hn
      · exact hc.held u (held_in_box hb hu')
      · exact hn
    · exact hc.held u (Or.inl ⟨q, hq⟩)
    · exact hc.held u (Or.inr (Or.inl ⟨x, by simpa using hx⟩))
    · exact hc.held u (Or.inr (Or.inr ⟨q, i, hq⟩))
  · have := hc.born u h1; unfold Born at this ⊢; simpa using this

/-- Enqueueing a message (not a completion) whose EventRef, if any, is unresolved. -/
theorem Causal.enq (hc : Causal σ) (t : Principal) (e : Event V) (hid : ∀ u, e.id ≠ .comp u)
    (hr : ∀ u, e.ref = some u → σ.res u = none) : Causal (σ.enq t e) := by
  rw [Sys.enq_eq]
  refine hc.modBox t _ (fun b hb e' he' u hu => ?_) (fun b hb u o v hx => Or.inl hx) (fun b hb u hu => ?_)
  · rcases List.mem_append.mp he' with he' | he'
    · exact he'
    · simp at he'; subst he'; exact absurd hu (hid u)
  · rcases hu with hu | ⟨e', he', hr'⟩
    · exact Or.inl (Or.inl hu)
    · rcases List.mem_append.mp he' with he' | he'
      · exact Or.inl (Or.inr ⟨e', he', hr'⟩)
      · simp at he'; subst he'; exact Or.inr (hr u hr')

/-- Adding a live EffectRef. -/
theorem Causal.addOutLive (hc : Causal σ) (p : Principal) (w : IxId) (d : Option V) :
    Causal (σ.addOut p w (.live d)) := by
  rw [Sys.addOut_eq]
  refine hc.modBox p _ (fun b hb e he u hu => he) (fun b hb u o v hx => ?_) (fun b hb u hu => Or.inl hu)
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl hx
  · simp at hx

/-- Shrinking a box: dropping queued events, held refs or Ready results. -/
theorem Causal.shrink (hc : Causal σ) (p : Principal) (f : Box V → Box V)
    (hi : ∀ b, (f b).inbox ⊆ b.inbox) (hp : ∀ b, (f b).pin ⊆ b.pin) (ho : ∀ b, (f b).pout ⊆ b.pout) :
    Causal (σ.modBox p f) :=
  hc.modBox p f (fun b _ e he _ _ => hi b he) (fun b _ u o v hx => Or.inl (ho b hx))
    (fun b _ u hu => Or.inl (hu.elim (fun h => Or.inl (hp b h)) (fun ⟨e, he, hr⟩ => Or.inr ⟨e, hi b he, hr⟩)))

theorem take_subset (b : Box V) (e : Event V) : b.take e ⊆ b.inbox := fun _ h => (List.mem_filter.mp h).1

/-! ## The simple rules -/

theorem Causal.res_unborn (hc : Causal σ) {u : IxId} (hu : ¬ Born σ u) : σ.res u = none := by
  cases hr : σ.res u with
  | none => rfl
  | some _ => exact absurd (hc.born u (by rw [hr]; rfl)) hu

theorem Causal.held_none (hc : Causal σ) {p : Principal} {b : Box V} (hb : σ.box p = some b) {u : IxId}
    (hu : u ∈ b.pin ∨ ∃ e ∈ b.inbox, e.ref = some u) : σ.res u = none :=
  hc.held u (held_in_box hb hu)

theorem causal_ask (hc : Causal σ) {p t : Principal} (body : Option V) : Causal (σ.doAsk p t body) := by
  unfold Sys.doAsk
  have hu : σ.res (σ.fresh p) = none := hc.res_unborn (fresh_unborn p)
  refine ((((hc.addOutLive p _ none).enq t _ (fun u h => ?_) (fun u h => ?_)).tickE).tick p)
  · cases h
  · simp [Sys.msgEv] at h; subst h
    have : (σ.addOut p (σ.fresh p) (.live none)).res = σ.res := by simp [Sys.addOut_eq]; unfold Sys.modBox; split <;> rfl
    rw [this]; exact hu

theorem causal_sendLike (hc : Causal σ) {p t : Principal} (ev : Event V) (hid : ∀ u, ev.id ≠ .comp u)
    (href : ev.ref = none) : Causal (((σ.enq t ev).tickE.tick p).markFin (σ.fresh p)) :=
  (((hc.enq t ev hid (fun u h => by rw [href] at h; cases h)).tickE).tick p).markFin _

theorem causal_grant (hc : Causal σ) (p q t : Principal) (r : Right) : Causal (σ.doGrant p q t r) := by
  unfold Sys.doGrant
  exact ((show Causal { σ with grants := σ.grants ++ [(q, t, r)] } from
    ⟨hc.comp, hc.ready, hc.held, hc.born⟩).tick p).markFin _

theorem causal_ignore (hc : Causal σ) (p : Principal) (e : Event V) : Causal (σ.doIgnore p e) := by
  unfold Sys.doIgnore
  refine hc.shrink p _ ?_ ?_ ?_
  · intro b; exact take_subset b e
  · intro b; exact List.Subset.refl _
  · intro b; exact List.Subset.refl _

theorem causal_consume (hc : Causal σ) (p : Principal) (u : IxId) : Causal (σ.doConsume p u) := by
  unfold Sys.doConsume
  refine (hc.shrink p _ ?_ ?_ ?_).markFin u
  · intro b; exact List.Subset.refl _
  · intro b; exact List.Subset.refl _
  · intro b; exact List.filter_sublist.subset

theorem causal_admit (hc : Causal σ) {p : Principal} {e : Event V} {b : Box V} (hb : σ.box p = some b)
    (he : e ∈ b.inbox) : Causal (σ.doAdmit p e) := by
  unfold Sys.doAdmit
  refine hc.modBox p _ (fun b' _ e' he' _ _ => take_subset b' e he') (fun b' _ u o v hx => Or.inl hx)
    (fun b' hb' u hu => ?_)
  rw [hb] at hb'; cases hb'
  rcases hu with hu | ⟨e', he', hr⟩
  · rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (Or.inl hu)
    · simp at hu; exact Or.inl (Or.inr ⟨e, he, hu⟩)
  · exact Or.inl (Or.inr ⟨e', take_subset b e he', hr⟩)

theorem causal_observe (hc : Causal σ) (p : Principal) (e : Event V) (u : IxId) : Causal (σ.doObserve p e u) := by
  unfold Sys.doObserve
  refine hc.modBox p _ (fun b _ e' he' _ _ => take_subset b e he') (fun b _ w o v hx => ?_)
    (fun b _ w hw => Or.inl (hw.elim Or.inl (fun ⟨e', he', hr⟩ => Or.inr ⟨e', take_subset b e he', hr⟩)))
  simp only [List.mem_map] at hx
  obtain ⟨x, hx, he⟩ := hx
  split at he
  · cases he
  · rw [← he]; exact Or.inl hx

theorem causal_reflect (h : Inv σ) (hc : Causal σ) {p : Principal} {e : Event V} {u : IxId} {o : Outcome}
    {b : Box V} (hb : σ.box p = some b) (he : e ∈ b.inbox) (hk : e.kind = .completion o) (ha : e.about = some u)
    (hl : σ.liveAt p u = true) : Causal (σ.doReflect p e u o) := by
  have w := h.wf p b hb
  obtain ⟨-, hown⟩ := h.liveAt hl
  obtain ⟨u', hu'⟩ := (w.cid e he).mpr ⟨o, hk⟩
  obtain ⟨-, -, hab⟩ := w.comp e he u' hu'
  rw [ha] at hab; cases hab
  unfold Sys.doReflect
  refine hc.modBox p _ (fun b' _ e' he' _ _ => take_subset b' e he') (fun b' hb' w' o' v hx => ?_)
    (fun b' _ w' hw => Or.inl (hw.elim Or.inl (fun ⟨e', he', hr⟩ => Or.inr ⟨e', take_subset b' e he', hr⟩)))
  rw [hb] at hb'; cases hb'
  simp only [List.mem_map] at hx
  obtain ⟨x, hx, hxe⟩ := hx
  split at hxe
  · cases hxe
    exact Or.inr ⟨b, by rw [hown]; exact hb, e, he, hu', hk, rfl⟩
  · rw [← hxe]; exact Or.inl hx

theorem modBox_res (σ : Sys V) (p : Principal) (f : Box V → Box V) : (σ.modBox p f).res = σ.res := by
  unfold Sys.modBox; split <;> rfl

theorem causal_forward (hc : Causal σ) {p t : Principal} {u : IxId} {b : Box V} (hb : σ.box p = some b)
    (hu : u ∈ b.pin) : Causal (σ.doForward p u t) := by
  unfold Sys.doForward
  have h0 : Causal (σ.modBox p (fun b => { b with pin := b.pin.erase u })) := by
    refine hc.shrink p _ ?_ ?_ ?_
    · intro b; exact List.Subset.refl _
    · intro b; exact (List.erase_sublist).subset
    · intro b; exact List.Subset.refl _
  refine (((h0.enq t _ (fun w h => by cases h) (fun w h => ?_)).tickE).tick p).markFin _
  simp [Sys.msgEv] at h; subst h
  rw [modBox_res]; exact hc.held_none hb (Or.inl hu)

theorem causal_forwardQ (hc : Causal σ) {p t : Principal} {e : Event V} {b : Box V} (hb : σ.box p = some b)
    (he : e ∈ b.inbox) : Causal (σ.doForwardQ p e t) := by
  unfold Sys.doForwardQ
  have h0 : Causal (σ.modBox p (fun b => { b with inbox := b.take e })) := by
    refine hc.shrink p _ ?_ ?_ ?_
    · intro b; exact take_subset b e
    · intro b; exact List.Subset.refl _
    · intro b; exact List.Subset.refl _
  refine (((h0.enq t _ (fun w h => by cases h) (fun w h => ?_)).tickE).tick p).markFin _
  simp [Sys.msgEv] at h
  rw [modBox_res]; exact hc.held_none hb (Or.inr ⟨e, he, h⟩)

@[simp] theorem res_tick' (σ : Sys V) (p : Principal) : (σ.tick p).res = σ.res := rfl
@[simp] theorem res_tickE' (σ : Sys V) : σ.tickE.res = σ.res := rfl
@[simp] theorem res_markFin' (σ : Sys V) (u : IxId) : (σ.markFin u).res = σ.res := rfl

theorem causal_fail (h : Inv σ) (hc : Causal σ) {p : Principal} (hp : σ.receives p = true) :
    Causal (σ.doFail p) := by
  unfold Sys.doFail
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  generalize hu : σ.fresh p = u at hun
  have hown : u.owner = p := by rw [← hu]; rfl
  have hres : ∀ w, (((σ.addOut p u (.ready .failed none)).tick p).recRes u .failed none).res w =
      if w = u then some (.failed, none) else σ.res w := by
    intro w; simp [upd, Sys.addOut_eq, modBox_res]
  have hcomp : ∀ w o v, CompAt (((σ.addOut p u (.ready .failed none)).tick p).recRes u .failed none) w o v →
      CompAt σ w o v := by
    intro w o v h1
    simp only [CompAt_recRes, CompAt_tick, Sys.addOut_eq, CompAt_modBox] at h1
    split at h1
    · next he => obtain ⟨b, hb, e, he', rest⟩ := h1; exact ⟨b, by rw [he]; exact hb, e, he', rest⟩
    · exact h1
  have hready : ∀ w o v, ReadyAt (((σ.addOut p u (.ready .failed none)).tick p).recRes u .failed none) w o v →
      ReadyAt σ w o v ∨ (w = u ∧ o = .failed ∧ v = none) := by
    intro w o v h1
    simp only [ReadyAt_recRes, ReadyAt_tick, Sys.addOut_eq, ReadyAt_modBox] at h1
    split at h1
    · next he =>
      obtain ⟨b, hb, hx⟩ := h1
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl ⟨b, by rw [he]; exact hb, hx⟩
      · simp at hx; obtain ⟨rfl, rfl, rfl⟩ := hx; exact Or.inr ⟨rfl, rfl, rfl⟩
    · exact Or.inl h1
  have hheld : ∀ w, Held (((σ.addOut p u (.ready .failed none)).tick p).recRes u .failed none) w → Held σ w := by
    intro w h1
    simp only [Held_recRes, Held_tick] at h1
    rw [Sys.addOut_eq, Held_modBox] at h1
    rcases h1 with ⟨b, hb, hw⟩ | ⟨q, -, hq⟩ | ⟨x, hx⟩ | ⟨q, i, -, hq⟩
    · exact held_in_box hb hw
    · exact Or.inl ⟨q, hq⟩
    · exact Or.inr (Or.inl ⟨x, by simpa using hx⟩)
    · exact Or.inr (Or.inr ⟨q, i, hq⟩)
  refine ⟨fun w o v h1 => ?_, fun w o v h1 => ?_, fun w h1 => ?_, fun w h1 => ?_⟩
  · have := hc.comp w o v (hcomp w o v h1)
    rw [hres]; split
    · next e => subst e; exact absurd (hc.born _ (by rw [this]; rfl)) hun
    · exact this
  · rw [hres]
    rcases hready w o v h1 with h2 | ⟨rfl, rfl, rfl⟩
    · have := hc.ready w o v h2
      split
      · next e => subst e; exact absurd (hc.born _ (by rw [this]; rfl)) hun
      · exact this
    · simp
  · have h2 := hheld w h1
    rw [hres]; split
    · next e => subst e; exact absurd (h2.born h) hun
    · exact hc.held w h2
  · rw [hres] at h1
    show Born ((σ.addOut p u (.ready .failed none)).tick p) w
    rw [Born_tick]
    split at h1
    · next e => right; rw [e, ← hu]; simp [Sys.fresh, Sys.addOut_eq]
    · left; have := hc.born w h1; unfold Born at this ⊢; simpa [Sys.addOut_eq] using this

/-! ## Delivering a completion -/

theorem CompAt_complete (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) (w : IxId) (o' : Outcome)
    (v' : Option V) : CompAt (σ.complete u o sd body) w o' v' → CompAt σ w o' v' ∨ (w = u ∧ o' = o ∧ v' = body) := by
  unfold Sys.complete
  split
  · intro h1
    rw [Sys.enq_eq, CompAt_modBox] at h1
    split at h1
    · next he =>
      obtain ⟨b, hb, e, he', h2, h3, h4⟩ := h1
      rcases List.mem_append.mp he' with he' | he'
      · exact Or.inl ⟨b, by rw [he]; exact hb, e, he', h2, h3, h4⟩
      · simp at he'; subst he'
        simp [compEv] at h2 h3 h4; exact Or.inr ⟨h2.symm, h3.symm, h4.symm⟩
    · exact Or.inl h1
  · intro h1; exact Or.inl h1

theorem ReadyAt_complete (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) (w : IxId) (o' : Outcome)
    (v' : Option V) : ReadyAt (σ.complete u o sd body) w o' v' ↔ ReadyAt σ w o' v' := by
  unfold Sys.complete
  split
  · rw [Sys.enq_eq, ReadyAt_modBox]; split
    · next he => unfold ReadyAt; rw [he]
    · exact Iff.rfl
  · exact Iff.rfl

theorem Held_complete (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) (w : IxId) :
    Held (σ.complete u o sd body) w ↔ Held σ w := by
  unfold Sys.complete
  split
  · unfold Held; simp only [At_enq]; simp [compEv]
  · exact Held_markFin u w

theorem res_complete (σ : Sys V) (u : IxId) (o : Outcome) (sd : Principal) (body : Option V) :
    (σ.complete u o sd body).res = σ.res := by
  unfold Sys.complete; split <;> simp [Sys.enq_eq, modBox_res]

/-- Resolving `u` from a location `L0` that the step removes (`σ0`), then delivering its completion and recording the
    resolution. -/
theorem causal_resolveGen (h : Inv σ) (hc : Causal σ) {p : Principal} {u : IxId} {o : Outcome} {body : Option V}
    {σ0 : Sys V} (L0 : Loc) (hL0 : At σ u L0) (hheld0 : Held σ u)
    (hcomp0 : ∀ w o' v', CompAt σ0 w o' v' → CompAt σ w o' v') (hready0 : ∀ w o' v', ReadyAt σ0 w o' v' → ReadyAt σ w o' v')
    (hHeld0 : ∀ w, Held σ0 w → Held σ w ∧ (w = u → ∃ L, At σ u L ∧ L ≠ L0))
    (hres0 : σ0.res = σ.res) (hborn0 : ∀ w, Born σ w → Born σ0 w) (tk : Sys V → Sys V)
    (htk_comp : ∀ τ w o' v', CompAt (tk τ) w o' v' ↔ CompAt τ w o' v')
    (htk_ready : ∀ τ w o' v', ReadyAt (tk τ) w o' v' ↔ ReadyAt τ w o' v')
    (htk_held : ∀ τ w, Held (tk τ) w ↔ Held τ w) (htk_res : ∀ τ, (tk τ).res = τ.res)
    (htk_born : ∀ τ w, Born τ w → Born (tk τ) w) :
    Causal ((tk (σ0.complete u o p body)).recRes u o body) := by
  refine hc.step h (fun w o' v' h1 => ?_) (fun w o' v' h1 => ?_) (fun w h1 => ?_) (fun w hne => ?_) (fun w hb => ?_)
  · rw [CompAt_recRes, htk_comp] at h1
    rcases CompAt_complete u o p body w o' v' h1 with h2 | ⟨rfl, rfl, rfl⟩
    · exact Or.inl (hcomp0 w o' v' h2)
    · right; simp [upd]
  · rw [ReadyAt_recRes, htk_ready, ReadyAt_complete] at h1
    exact Or.inl (hready0 w o' v' h1)
  · rw [Held_recRes, htk_held, Held_complete] at h1
    exact Or.inl (hHeld0 w h1).1
  · simp only [Sys.res_recRes, htk_res, res_complete, hres0, upd] at hne
    split at hne
    · next e =>
      subst e
      refine ⟨hheld0, fun h1 => ?_⟩
      rw [Held_recRes, htk_held, Held_complete] at h1
      obtain ⟨-, hother⟩ := hHeld0 w h1
      obtain ⟨L, hL, hne'⟩ := hother rfl
      exact hne' (h.cons.uniq _ _ _ hL hL0)
    · exact absurd rfl hne
  · show Born (tk (σ0.complete u o p body)) w
    exact htk_born _ w ((Born_complete (σ := σ0) u o p body w).mpr (hborn0 w hb))

/-- Held refs after a step that removes `u` from `L0` and moves nothing else. -/
theorem held0_of_At {σ0 : Sys V} {u : IxId} {L0 : Loc} (hA : ∀ w L, At σ0 w L → At σ w L ∧ ¬ (w = u ∧ L = L0)) :
    ∀ w, Held σ0 w → Held σ w ∧ (w = u → ∃ L, At σ u L ∧ L ≠ L0) := by
  intro w hw
  rcases hw with ⟨q, hq⟩ | ⟨y, hy⟩ | ⟨q, j, hq⟩
  · obtain ⟨h1, h2⟩ := hA _ _ hq
    exact ⟨Or.inl ⟨q, h1⟩, fun e => by subst e; exact ⟨_, h1, fun e' => h2 ⟨rfl, e'⟩⟩⟩
  · obtain ⟨h1, h2⟩ := hA _ _ hy
    exact ⟨Or.inr (Or.inl ⟨y, h1⟩), fun e => by subst e; exact ⟨_, h1, fun e' => h2 ⟨rfl, e'⟩⟩⟩
  · obtain ⟨h1, h2⟩ := hA _ _ hq
    exact ⟨Or.inr (Or.inr ⟨q, j, h1⟩), fun e => by subst e; exact ⟨_, h1, fun e' => h2 ⟨rfl, e'⟩⟩⟩

theorem CompAt_shrink (p : Principal) (f : Box V → Box V) (hi : ∀ b, (f b).inbox ⊆ b.inbox) (w : IxId) (o : Outcome)
    (v : Option V) : CompAt (σ.modBox p f) w o v → CompAt σ w o v := by
  intro h1; rw [CompAt_modBox] at h1
  split at h1
  · next he => obtain ⟨b, hb, e, he', rest⟩ := h1; exact ⟨b, by rw [he]; exact hb, e, hi b he', rest⟩
  · exact h1

theorem ReadyAt_shrink (p : Principal) (f : Box V → Box V) (ho : ∀ b, (f b).pout ⊆ b.pout) (w : IxId) (o : Outcome)
    (v : Option V) : ReadyAt (σ.modBox p f) w o v → ReadyAt σ w o v := by
  intro h1; rw [ReadyAt_modBox] at h1
  split at h1
  · next he => obtain ⟨b, hb, hx⟩ := h1; exact ⟨b, by rw [he]; exact hb, ho b hx⟩
  · exact h1

/-- The engine's tick-and-finish after a resolution changes nothing causal. -/
theorem causal_resolveTk (h : Inv σ) (hc : Causal σ) {p : Principal} {u : IxId} {o : Outcome} {body : Option V}
    {σ0 : Sys V} (L0 : Loc) (hL0 : At σ u L0) (hheld0 : Held σ u)
    (hcomp0 : ∀ w o' v', CompAt σ0 w o' v' → CompAt σ w o' v') (hready0 : ∀ w o' v', ReadyAt σ0 w o' v' → ReadyAt σ w o' v')
    (hHeld0 : ∀ w, Held σ0 w → Held σ w ∧ (w = u → ∃ L, At σ u L ∧ L ≠ L0))
    (hres0 : σ0.res = σ.res) (hborn0 : ∀ w, Born σ w → Born σ0 w) (q : Principal) (fw : IxId) :
    Causal ((((σ0.complete u o p body).tick q).markFin fw).recRes u o body) :=
  causal_resolveGen h hc (σ0 := σ0) L0 hL0 hheld0 hcomp0 hready0 hHeld0 hres0 hborn0
    (fun τ => (τ.tick q).markFin fw) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (fun τ w => by simp only [Held_markFin, Held_tick]) (fun _ => rfl)
    (fun τ w hb => (Born.mono_tick hb q))

theorem causal_resolve (h : Inv σ) (hc : Causal σ) {p : Principal} {u : IxId} (o : Outcome) (body : Option V)
    {b : Box V} (hb : σ.box p = some b) (hu : u ∈ b.pin) : Causal (σ.doResolve p u o body) := by
  unfold Sys.doResolve
  have hnd : ∀ b', σ.box p = some b' → b'.pin.Nodup := fun b' hb' => (h.wf p b' hb').pin
  have hL0 : At σ u (.pin p) := ⟨b, hb, hu⟩
  refine causal_resolveTk h hc (σ0 := σ.modBox p (pinEraseF u)) (.pin p) hL0 (Or.inl ⟨p, hL0⟩)
    (CompAt_shrink p _ (fun _ => List.Subset.refl _)) (ReadyAt_shrink p _ (fun _ => List.Subset.refl _))
    (held0_of_At (fun w L hw => ?_)) (modBox_res _ _ _) (fun w hb => by simpa using hb) p _
  rw [At_pinErase p u hnd] at hw
  exact ⟨hw.1, fun ⟨e1, e2⟩ => hw.2 ⟨e2, e1⟩⟩

theorem causal_resolveQ (h : Inv σ) (hc : Causal σ) {p : Principal} {e : Event V} {u : IxId} (o : Outcome)
    {b : Box V} (hb : σ.box p = some b) (he : e ∈ b.inbox) (hr : e.ref = some u) :
    Causal (σ.doResolveQ p e u o) := by
  unfold Sys.doResolveQ
  have hL0 : At σ u (.queued p e.id) := ⟨b, hb, e, he, rfl, hr⟩
  refine causal_resolveTk h hc (σ0 := σ.modBox p (takeF e)) (.queued p e.id) hL0 (Or.inr (Or.inr ⟨p, e.id, hL0⟩))
    (CompAt_shrink p _ (fun b => take_subset b e)) (ReadyAt_shrink p _ (fun _ => List.Subset.refl _))
    (held0_of_At (fun w L hw => ?_)) (modBox_res _ _ _) (fun w hb => by simpa using hb) p _
  rw [At_take] at hw
  exact ⟨hw.1, fun ⟨_, e2⟩ => hw.2.1 e2⟩

theorem causal_withdraw (h : Inv σ) (hc : Causal σ) {p q : Principal} {u : IxId}
    {b : Box V} (hb : σ.box q = some b) (hu : u ∈ b.pin) : Causal (σ.doWithdraw p q u) := by
  unfold Sys.doWithdraw
  have hnd : ∀ b', σ.box q = some b' → b'.pin.Nodup := fun b' hb' => (h.wf q b' hb').pin
  have hL0 : At σ u (.pin q) := ⟨b, hb, hu⟩
  refine causal_resolveTk h hc (σ0 := σ.modBox q (pinEraseF u)) (.pin q) hL0 (Or.inl ⟨q, hL0⟩)
    (CompAt_shrink q _ (fun _ => List.Subset.refl _)) (ReadyAt_shrink q _ (fun _ => List.Subset.refl _))
    (held0_of_At (fun w L hw => ?_)) (modBox_res _ _ _) (fun w hb => by simpa using hb) p _
  rw [At_pinErase q u hnd] at hw
  exact ⟨hw.1, fun ⟨e1, e2⟩ => hw.2 ⟨e2, e1⟩⟩

theorem CompAt_strip (q : Principal) (u w : IxId) (o : Outcome) (v : Option V) :
    CompAt (σ.modBox q (stripF u)) w o v → CompAt σ w o v := by
  intro h1; rw [CompAt_modBox] at h1
  split at h1
  · next he =>
    obtain ⟨b, hb, e', he', rest⟩ := h1
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp he'
    exact ⟨b, by rw [he]; exact hb, e, hm, by simpa using rest⟩
  · exact h1

theorem causal_withdrawQ (h : Inv σ) (hc : Causal σ) {p q : Principal} {e : Event V} {u : IxId}
    {b : Box V} (hb : σ.box q = some b) (he : e ∈ b.inbox) (hr : e.ref = some u) :
    Causal (σ.doWithdrawQ p q u) := by
  unfold Sys.doWithdrawQ
  have hL0 : At σ u (.queued q e.id) := ⟨b, hb, e, he, rfl, hr⟩
  refine causal_resolveTk h hc (σ0 := σ.modBox q (stripF u)) (.queued q e.id) hL0 (Or.inr (Or.inr ⟨q, e.id, hL0⟩))
    (CompAt_strip q u) (ReadyAt_shrink q _ (fun _ => List.Subset.refl _))
    (held0_of_At (fun w L hw => ?_)) (modBox_res _ _ _) (fun w hb => by simpa using hb) p _
  rw [At_stripF] at hw
  refine ⟨hw.1, fun ⟨e1, e2⟩ => hw.2 ⟨e1, e.id, e2⟩⟩

theorem causal_finish (h : Inv σ) (hc : Causal σ) {x : ExecId} {nd : Node V} {i : XInfo} {o : Outcome} (v : Option V)
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) (hl : i.life = .ending o)
    (hpo : nd.box.pout = []) (hpi : nd.box.pin = []) (hq : ∀ e ∈ nd.box.inbox, e.ref = none) :
    Causal (σ.doFinish x i o v) := by
  unfold Sys.doFinish
  dsimp only
  have hxi : σ.xi x = some i := by simp [Sys.xi, hn, hi]
  have hown : i.holdsOwn = true := h.shape.open_ x i hxi (by rw [hl]; rfl)
  have hL0 : At σ x.creation (.own x) := ⟨i, hxi, hown, rfl⟩
  generalize hσ1 : ({ σ with node := upd σ.node (.exec x) (some ⟨Box.empty, some { i with life := .ended o, holdsOwn := false }⟩) } : Sys V) = σ1
  have hbox1 : ∀ q, σ1.box q = if q = .exec x then some Box.empty else σ.box q := by
    intro q; rw [← hσ1]; by_cases e : q = .exec x <;> simp [Sys.box, upd, e]
  have hAt1 : ∀ w L, At σ1 w L ↔ At σ w L ∧ ¬ (w = x.creation ∧ L = .own x) := by
    intro w L; rw [← hσ1]; exact At_finishNode h hn hi hl hpo hpi hq w L
  refine causal_resolveGen h hc (σ0 := σ1) (p := .exec x) (.own x) hL0 (Or.inr (Or.inl ⟨x, hL0⟩))
    (fun w o' v' h1 => ?_) (fun w o' v' h1 => ?_) (held0_of_At (fun w L hw => (hAt1 w L).mp hw))
    (by rw [← hσ1]) (fun w hb => by rw [← hσ1]; exact hb) id (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ hb => hb)
  · obtain ⟨b, hb, rest⟩ := h1
    rw [hbox1] at hb; split at hb
    · cases hb; obtain ⟨e, he, -⟩ := rest; simp [Box.empty] at he
    · exact ⟨b, hb, rest⟩
  · obtain ⟨b, hb, rest⟩ := h1
    rw [hbox1] at hb; split at hb
    · cases hb; simp [Box.empty] at rest
    · exact ⟨b, hb, rest⟩

/-! ## Replacing one node -/

/-- Replacing a node by one whose box gains nothing and which holds its creation ref only if it did before or that ref
    is unresolved. Covers `join`, `control`, `beginEnd` and the new child of `spawn`. -/
theorem Causal.setNode (hc : Causal σ) (q : Principal) (nd' : Node V)
    (hi : ∀ e ∈ nd'.box.inbox, ∃ b, σ.box q = some b ∧ e ∈ b.inbox)
    (hpo : ∀ y ∈ nd'.box.pout, ∃ b, σ.box q = some b ∧ y ∈ b.pout)
    (hpi : ∀ y ∈ nd'.box.pin, ∃ b, σ.box q = some b ∧ y ∈ b.pin)
    (hown : ∀ x j, q = .exec x → nd'.x = some j → j.holdsOwn = true →
      (∃ i, σ.xi x = some i ∧ i.holdsOwn = true) ∨ σ.res x.creation = none) :
    Causal { σ with node := upd σ.node q (some nd') } := by
  have hbox : ∀ r, ({ σ with node := upd σ.node q (some nd') } : Sys V).box r =
      if r = q then some nd'.box else σ.box r := by
    intro r; by_cases e : r = q <;> simp [Sys.box, upd, e]
  have hxi : ∀ y, ({ σ with node := upd σ.node q (some nd') } : Sys V).xi y =
      if Principal.exec y = q then nd'.x else σ.xi y := by
    intro y; by_cases e : Principal.exec y = q <;> simp [Sys.xi, upd, e]
  -- a box of the new state is a sub-box of the old one
  have sub : ∀ r b', ({ σ with node := upd σ.node q (some nd') } : Sys V).box r = some b' →
      (∀ e ∈ b'.inbox, ∃ b, σ.box r = some b ∧ e ∈ b.inbox) ∧ (∀ y ∈ b'.pout, ∃ b, σ.box r = some b ∧ y ∈ b.pout) ∧
      (∀ y ∈ b'.pin, ∃ b, σ.box r = some b ∧ y ∈ b.pin) := by
    intro r b' hb; rw [hbox] at hb; split at hb
    · next e => cases hb; subst e; exact ⟨hi, hpo, hpi⟩
    · exact ⟨fun e he => ⟨b', hb, he⟩, fun y hy => ⟨b', hb, hy⟩, fun y hy => ⟨b', hb, hy⟩⟩
  refine ⟨fun u o v h1 => ?_, fun u o v h1 => ?_, fun u h1 => ?_, fun u h1 => hc.born u h1⟩
  · obtain ⟨b', hb', e, he, rest⟩ := h1
    obtain ⟨b, hb, he'⟩ := (sub _ _ hb').1 e he
    exact hc.comp u o v ⟨b, hb, e, he', rest⟩
  · obtain ⟨b', hb', hx⟩ := h1
    obtain ⟨b, hb, hx'⟩ := (sub _ _ hb').2.1 _ hx
    exact hc.ready u o v ⟨b, hb, hx'⟩
  · show σ.res u = none
    rcases h1 with ⟨r, b', hb', hu⟩ | ⟨x, j, hj, hjo, hxc⟩ | ⟨r, k, b', hb', e, he, hid, hr⟩
    · obtain ⟨b, hb, hu'⟩ := (sub _ _ hb').2.2 _ hu
      exact hc.held u (Or.inl ⟨r, b, hb, hu'⟩)
    · rw [hxi] at hj; split at hj
      · next e =>
        rcases hown x j e.symm hj hjo with ⟨i, hi', hio⟩ | hn
        · exact hc.held u (Or.inr (Or.inl ⟨x, i, hi', hio, hxc⟩))
        · rw [← hxc]; exact hn
      · exact hc.held u (Or.inr (Or.inl ⟨x, j, hj, hjo, hxc⟩))
    · obtain ⟨b, hb, he'⟩ := (sub _ _ hb').1 e he
      exact hc.held u (Or.inr (Or.inr ⟨r, k, b, hb, e, he', hid, hr⟩))

theorem causal_join (hc : Causal σ) (n : Nat) :
    Causal { σ with node := upd σ.node (.user n) (some ⟨Box.empty, none⟩) } :=
  hc.setNode _ _ (by simp [Box.empty]) (by simp [Box.empty]) (by simp [Box.empty]) (fun _ _ e => by cases e)

theorem causal_control (hc : Causal σ) {x : ExecId} {nd : Node V} {i : XInfo} {e : Event V} {l : Life}
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) : Causal (σ.doControl x nd i e l) := by
  have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
  have hxi : σ.xi x = some i := by simp [Sys.xi, hn, hi]
  unfold Sys.doControl
  refine hc.setNode _ _ (fun e' he' => ⟨nd.box, hb, take_subset _ _ he'⟩) (fun y hy => ⟨nd.box, hb, hy⟩)
    (fun y hy => ⟨nd.box, hb, hy⟩) (fun x' j e' hj hjo => ?_)
  cases e'; cases hj; exact Or.inl ⟨i, hxi, hjo⟩

theorem causal_beginEnd (hc : Causal σ) {x : ExecId} {nd : Node V} {i : XInfo} (o : Outcome)
    (hn : σ.node (.exec x) = some nd) (hi : nd.x = some i) : Causal (σ.doBeginEnd x nd i o) := by
  have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
  have hxi : σ.xi x = some i := by simp [Sys.xi, hn, hi]
  unfold Sys.doBeginEnd
  refine hc.setNode _ _ (fun e' he' => ⟨nd.box, hb, he'⟩) (fun y hy => ⟨nd.box, hb, hy⟩)
    (fun y hy => ⟨nd.box, hb, hy⟩) (fun x' j e' hj hjo => ?_)
  cases e'; cases hj; exact Or.inl ⟨i, hxi, hjo⟩

theorem causal_spawn (h : Inv σ) (hc : Causal σ) {p : Principal} (k : XKind) (a : Option V) (hp : σ.active p = true) :
    Causal (σ.doSpawn p k a) := by
  have hpn := node_isSome_of_active hp
  have hpath : ∀ y, p = .exec y → y.path ≠ [] := by
    intro y hy; subst hy
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hpn
    exact (h.shape.exec y nd hnd).2.1
  have hcre : (p.child (σ.fresh p).n).creation = σ.fresh p := child_creation p _ hpath
  have hun : ¬ Born σ (σ.fresh p) := fresh_unborn p
  have h1 : Causal ((σ.addOut p (σ.fresh p) (.live none)).tick p) := (hc.addOutLive p _ none).tick p
  have h2 := h1.setNode (.exec (p.child (σ.fresh p).n)) ⟨Box.empty, some ⟨k, .active, true⟩⟩
    (by simp [Box.empty]) (by simp [Box.empty]) (by simp [Box.empty]) (fun x j e _ _ => Or.inr ?_)
  · unfold Sys.doSpawn
    exact ⟨h2.comp, h2.ready, h2.held, h2.born⟩
  · cases e; rw [hcre]; simpa [Sys.addOut_eq, modBox_res] using hc.res_unborn hun

/-! ## Closing a subtree (KILL, a native end) -/

theorem Inv.held_of_heldSub (h : Inv σ) {b : ExecId} {u : IxId} (hu : u ∈ σ.heldSub b) : Held σ u := by
  obtain ⟨x, -, hl⟩ := h.heldSub_iff.mp hu
  rcases hl with hl | hl | ⟨i, hl⟩
  · exact Or.inr (Or.inl ⟨x, hl⟩)
  · exact Or.inl ⟨_, hl⟩
  · exact Or.inr (Or.inr ⟨_, i, hl⟩)

/-- A ref held outside the closed subtree is not held by it: an interaction has one location. -/
theorem Inv.not_heldSub (h : Inv σ) {b : ExecId} {u : IxId} {L : Loc} (hL : At σ u L)
    (h1 : ∀ q, L = .pin q → σ.pSub b q = false) (h2 : ∀ q i, L = .queued q i → σ.pSub b q = false)
    (h3 : ∀ y, L = .own y → σ.inSub b y = false) : u ∉ σ.heldSub b := by
  intro hu
  obtain ⟨x, hs, hl⟩ := h.heldSub_iff.mp hu
  rcases hl with hl | hl | ⟨i, hl⟩
  · have e := h.cons.uniq u _ _ hl hL; subst e; rw [h3 x rfl] at hs; cases hs
  · have e := h.cons.uniq u _ _ hl hL; subst e; have := h1 _ rfl; simp [Sys.pSub, hs] at this
  · have e := h.cons.uniq u _ _ hl hL; subst e; have := h2 _ i rfl; simp [Sys.pSub, hs] at this

theorem strip_kind_body (c : Bool) (e : Event V) :
    ((if c = true then { e with ref := none } else e) : Event V).kind = e.kind ∧
    ((if c = true then { e with ref := none } else e) : Event V).body = e.body := by
  cases c <;> simp

theorem causal_close (h : Inv σ) (hc : Causal σ) (b : ExecId) (o : Outcome) : Causal (σ.closeSubtree b o vb) := by
  have hres : ∀ u, (σ.closeSubtree b o vb).res u =
      if (σ.heldSub b).contains u && !σ.pSub b u.owner then some (Sys.closeOut b o u, Sys.closeVal b vb u) else σ.res u :=
    fun u => rfl
  -- a resolved interaction is not held, so the close leaves its record alone
  have keep : ∀ u, (σ.res u).isSome → (σ.closeSubtree b o vb).res u = σ.res u := by
    intro u hs
    rw [hres]
    split
    · next hcnd =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcnd
      rw [hc.held u (h.held_of_heldSub hcnd.1)] at hs; cases hs
    · rfl
  refine ⟨fun u o' v h1 => ?_, fun u o' v h1 => ?_, fun u h1 => ?_, fun u h1 => ?_⟩
  · obtain ⟨bx', hb', e, he, hid, hk, hbody⟩ := h1
    rw [close_box] at hb'
    split at hb'
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb'; simp [Box.empty] at he
    · next hps =>
      obtain ⟨bx, hbx, rfl⟩ := Option.map_eq_some_iff.mp hb'
      unfold Sys.fixBox at he
      simp only [List.mem_append, List.mem_map, List.mem_filter] at he
      rcases he with ⟨e0, he0, rfl⟩ | ⟨x, ⟨hx, hcnd⟩, rfl⟩
      · rw [strip_id] at hid
        rw [(strip_kind_body _ e0).1] at hk; rw [(strip_kind_body _ e0).2] at hbody
        have := hc.comp u o' v ⟨bx, hbx, e0, he0, hid, hk, hbody⟩
        rw [keep u (by rw [this]; rfl), this]
      · simp only [compEv, EvId.comp.injEq, Kind.completion.injEq] at hid hk hbody
        subst hid hk hbody
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hcnd
        rw [hres, if_pos (by simp [hcnd.2, hps])]
  · obtain ⟨bx', hb', hx⟩ := h1
    rw [close_box] at hb'
    split at hb'
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb'; simp [Box.empty] at hx
    · obtain ⟨bx, hbx, rfl⟩ := Option.map_eq_some_iff.mp hb'
      have := hc.ready u o' v ⟨bx, hbx, hx⟩
      rw [keep u (by rw [this]; rfl), this]
  · have out : ∀ L, At σ u L → (∀ q, L = .pin q → σ.pSub b q = false) →
        (∀ q i, L = .queued q i → σ.pSub b q = false) → (∀ y, L = .own y → σ.inSub b y = false) →
        Held σ u → (σ.closeSubtree b o vb).res u = none := by
      intro L hL c1 c2 c3 hh
      rw [hres, if_neg (by simp [h.not_heldSub hL c1 c2 c3])]
      exact hc.held u hh
    rcases h1 with ⟨q, hq⟩ | ⟨y, hy⟩ | ⟨q, i, hq⟩
    · rw [At_close] at hq
      exact out _ hq.2.1 (fun q' e => by cases e; exact hq.1) (fun _ _ e => by cases e) (fun _ e => by cases e)
        (Or.inl ⟨q, hq.2.1⟩)
    · rw [At_close] at hy
      exact out _ hy.2 (fun _ e => by cases e) (fun _ _ e => by cases e) (fun y' e => by cases e; exact hy.1)
        (Or.inr (Or.inl ⟨y, hy.2⟩))
    · rw [At_close] at hq
      exact out _ hq.2.1 (fun _ e => by cases e) (fun q' i' e => by cases e; exact hq.1) (fun _ e => by cases e)
        (Or.inr (Or.inr ⟨q, i, hq.2.1⟩))
  · show Born σ u
    rw [hres] at h1
    split at h1
    · next hcnd =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcnd
      exact (h.held_of_heldSub hcnd.1).born h
    · exact hc.born u h1

end Entelia.Model
