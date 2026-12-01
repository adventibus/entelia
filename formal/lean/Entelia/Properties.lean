module

/-
  agent model properties of the core model v2.1 (formal/core.md §13): proved for every agent — any `t`, any `h` —
  because the engine commits only valid results. No axioms are used beyond Lean's core.
-/
public import Entelia.Core

@[expose] public section

namespace Entelia

set_option linter.unusedSectionVars false

variable {R St Dat Hnd PD Fr Pay : Type} [Discharge Hnd R] [Observe Pay PD]

/-! ## Context and queue isolation -/

/-- Enqueue never changes the context (§3, A2). -/
theorem enqueue_isolation (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) (e : Event R Pay) :
    ((q ++ [e], x) : AState R St Dat Hnd PD Fr Pay).2 = x := rfl

/-- Events that arrive while a handler runs are kept by its commit (§10). -/
theorem arrivals_preserved (a : Agent R St Dat Hnd PD Fr Pay) (qs r : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr)
    (e : Event R Pay) (he : e ∈ r) : e ∈ (a.h qs x).1 ++ r :=
  List.mem_append_right _ he

/-- A valid handler never inserts an event: what remains of its snapshot came from its snapshot (§4). -/
theorem handler_no_insert {qs q' : Queue R Pay} {x x' : Ctx R St Dat Hnd PD Fr}
    (hv : ValidH qs x q' x') (e : Event R Pay) (he : e ∈ q') : e ∈ qs :=
  hv.queue.subset he

/-! ## Freshness: identifiers at or above the counter are unused -/

/-- Every identifier at or above the counter names no promise. -/
def Fresh (x : Ctx R St Dat Hnd PD Fr) : Prop :=
  ∀ u, x.counter ≤ u → x.live u = none ∧ x.pdata u = none

theorem fresh_trans {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidT x x') (hf : Fresh x) : Fresh x' := by
  intro u hu
  have hcu : x.counter ≤ u := Nat.le_trans hv.counter hu
  obtain ⟨hl, hp⟩ := hf u hcu
  have hl' : x'.live u = none := by
    cases h : x'.live u with
    | none => rfl
    | some v =>
      exact absurd hu (Nat.not_le.mpr (hv.liveNew u hl (by simp [h])).2)
  refine ⟨hl', ?_⟩
  by_cases hc : x'.pdata u = x.pdata u
  · rw [hc, hp]
  · rcases hv.pdata u hc with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1
    · simp [hl'] at h2

theorem fresh_handle {qs q' : Queue R Pay} {x x' : Ctx R St Dat Hnd PD Fr}
    (hv : ValidH qs x q' x') (hf : Fresh x) : Fresh x' := by
  intro u hu
  have hcu : x.counter ≤ u := by rw [← hv.counter]; exact hu
  obtain ⟨hl, hp⟩ := hf u hcu
  refine ⟨hv.noEffect u hl, ?_⟩
  by_cases hc : x'.pdata u = x.pdata u
  · rw [hc, hp]
  · have := hv.pdata u hc
    simp [hl] at this

/-- Freshness is an invariant of every step. -/
theorem fresh_step {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (hf : Fresh s.2) : Fresh s'.2 := by
  cases hs with
  | enqueue q x e => exact hf
  | trans q x _ hv => exact fresh_trans hv hf
  | handle qs r x hv => exact fresh_handle hv hf
  | finish q x o _ _ _ _ => exact hf
  | kill q x _ => exact hf
  | refuse q x e _ _ _ => exact hf

theorem fresh_reach {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hr : Reach a s s') (hf : Fresh s.2) : Fresh s'.2 := by
  induction hr with
  | refl => exact hf
  | tail _ hs ih => exact fresh_step hs ih

/-! ## Observation conservation -/

/-- A ready result is never changed: it stays ready with the same data, or a transition consumed it (§6).
    Together these give ObservationSoundness, UnobservedDataRetention and SingleSettlement. -/
theorem ready_retained {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (hf : Fresh s.2) (u : UUID) (hr : Ready s.2 u) :
    (Ready s'.2 u ∧ s'.2.pdata u = s.2.pdata u) ∨ Absent s'.2 u := by
  obtain ⟨hl, hp⟩ := hr
  cases hs with
  | enqueue q x e => exact Or.inl ⟨⟨hl, hp⟩, rfl⟩
  | trans q x _ hv =>
    dsimp only at hf hl hp ⊢
    have hlt : u < x.counter := by
      by_cases h : x.counter ≤ u
      · have := (hf u h).2; simp [this] at hp
      · exact Nat.lt_of_not_le h
    have hl' : (a.t x).live u = none := by
      cases h : (a.t x).live u with
      | none => rfl
      | some v =>
        exact absurd (hv.liveNew u hl (by simp [h])).1 (Nat.not_le.mpr hlt)
    by_cases hc : (a.t x).pdata u = x.pdata u
    · exact Or.inl ⟨⟨hl', by simp [hc, hp]⟩, hc⟩
    · rcases hv.pdata u hc with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inr ⟨hl', h1⟩
      · simp [hl'] at h2
  | handle qs r x hv =>
    dsimp only at hf hl hp ⊢
    have hl' := hv.noEffect u hl
    have hc : (a.h qs x).2.pdata u = x.pdata u := by
      by_cases hc : (a.h qs x).2.pdata u = x.pdata u
      · exact hc
      · have := hv.pdata u hc; simp [hl] at this
    exact Or.inl ⟨⟨hl', by simp [hc, hp]⟩, hc⟩
  | finish q x o _ _ _ _ => exact Or.inl ⟨⟨hl, hp⟩, rfl⟩
  | kill q x _ => exact Or.inl ⟨⟨hl, hp⟩, rfl⟩
  | refuse q x e _ _ _ => exact Or.inl ⟨⟨hl, hp⟩, rfl⟩

/-- Only a transition consumes a result, and only one that is not live (ObservationSoundness). -/
theorem t_consumes_only_nonlive {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidT x x') (u : UUID)
    (hsome : (x.pdata u).isSome) (hnone : x'.pdata u = none) : x.live u = none := by
  have hc : x'.pdata u ≠ x.pdata u := by
    intro h; rw [h] at hnone; simp [hnone] at hsome
  rcases hv.pdata u hc with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h

/-- A handler never removes a ready result. -/
theorem h_keeps_ready {qs q' : Queue R Pay} {x x' : Ctx R St Dat Hnd PD Fr}
    (hv : ValidH qs x q' x') (u : UUID) (hr : Ready x u) : x'.pdata u = x.pdata u := by
  by_cases hc : x'.pdata u = x.pdata u
  · exact hc
  · have := hv.pdata u hc; simp [hr.1] at this

/-- A live execution keeps its handle until a step retires it (§6). -/
theorem live_until_completed {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (hl : (s.2.live u).isSome) :
    s'.2.live u = s.2.live u ∨ s'.2.live u = none := by
  cases hs with
  | enqueue q x e => exact Or.inl rfl
  | trans q x _ hv => exact Or.inl (hv.liveKeep u hl)
  | handle qs r x hv =>
    dsimp only at hl ⊢
    cases h : (a.h qs x).2.live u with
    | none => exact Or.inr rfl
    | some v => exact Or.inl (h ▸ hv.liveKeep u (by simp [h]))
  | finish q x o _ _ _ _ => exact Or.inl rfl
  | kill q x _ => exact Or.inl rfl
  | refuse q x e _ _ _ => exact Or.inl rfl

/-- A live handle is retired only on the execution's own completion event, taken from the queue (§3, §6):
    `id(Completion_u) = u`, and no other event can settle `u`. -/
theorem retired_by_own_completion {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (hl : (s.2.live u).isSome) (hn : s'.2.live u = none) :
    ∃ e ∈ s.1, e.kind = Kind.completion ∧ e.about = some u := by
  cases hs with
  | enqueue q x e => dsimp only at hl hn; simp [hn] at hl
  | trans q x _ hv =>
    dsimp only at hl hn; have := hv.liveKeep u hl; rw [hn] at this; simp [← this] at hl
  | handle qs r x hv =>
    dsimp only at hl hn
    obtain ⟨e, ⟨hmem, _⟩, hk, hid⟩ := (hv.retire u hl).mp hn
    exact ⟨e, List.mem_append_left _ hmem, hk, hid⟩
  | finish q x o _ _ _ _ => dsimp only at hl hn; simp [hn] at hl
  | kill q x _ => dsimp only at hl hn; simp [hn] at hl
  | refuse q x e _ _ _ => dsimp only at hl hn; simp [hn] at hl

/-- Observation integrity, both directions (§6): when a handler consumes the completion of a live execution, the
    execution is retired, and what remains of the promise is exactly what the completion leaves — its observed outcome,
    or nothing for a successful effect that keeps no result. -/
theorem completion_retires {qs q' : Queue R Pay} {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidH qs x q' x')
    (u : UUID) (v : Hnd) (hl : x.live u = some v) (e : Event R Pay) (hr : Removed qs q' e)
    (hk : e.kind = Kind.completion) (ha : e.about = some u) :
    x'.live u = none ∧ x'.pdata u = completionData (R := R) v e.payload :=
  ⟨(hv.retire u (by rw [hl]; rfl)).mpr ⟨e, hr, hk, ha⟩, hv.retireData u v e hl hr hk ha⟩

/-- A handler that disposes of no event changes nothing (§4). -/
theorem quiet_handler {qs q' : Queue R Pay} {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidH qs x q' x')
    (h : ∀ e, ¬ Removed qs q' e) : x' = x := hv.quiet h

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hab ▸ List.mem_map_of_mem hb') h.1
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') h.1
      · exact ih h.2 ha' hb'

theorem ids_nodup_left {qs r : Queue R Pay} (h : (qs ++ r).ids.Nodup) : qs.ids.Nodup := by
  unfold Queue.ids at *; rw [List.map_append] at h; exact (List.nodup_append.mp h).1

/-- With unique event identities, an event of the snapshot missing from what the handler left was disposed of. -/
theorem removed_of_not_mem {qs q' : Queue R Pay} (hnd : qs.ids.Nodup) (hsub : q'.Sublist qs) {e : Event R Pay}
    (he : e ∈ qs) (hn : e ∉ q') : Removed qs q' e := by
  refine ⟨he, fun hid => hn ?_⟩
  obtain ⟨e', he', hid'⟩ := List.mem_map.mp hid
  have he's : e' ∈ qs := hsub.subset he'
  have : e' = e := by
    unfold Queue.ids at hnd
    exact nodup_map_inj hnd he's he hid'
  exact this ▸ he'

/-! ## No resurrection -/

/-- An identifier that was used and is now absent stays absent forever (§3: an absent UUID is never recreated). -/
theorem absent_stays {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (hab : Absent s.2 u) (hu : u < s.2.counter) :
    Absent s'.2 u ∧ u < s'.2.counter := by
  obtain ⟨hl, hp⟩ := hab
  cases hs with
  | enqueue q x e => exact ⟨⟨hl, hp⟩, hu⟩
  | trans q x _ hv =>
    dsimp only at hl hp hu ⊢
    have hl' : (a.t x).live u = none := by
      cases h : (a.t x).live u with
      | none => rfl
      | some v =>
        exact absurd (hv.liveNew u hl (by simp [h])).1 (Nat.not_le.mpr hu)
    have hp' : (a.t x).pdata u = none := by
      by_cases hc : (a.t x).pdata u = x.pdata u
      · rw [hc, hp]
      · rcases hv.pdata u hc with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · simp [hl'] at h2
    exact ⟨⟨hl', hp'⟩, Nat.lt_of_lt_of_le hu hv.counter⟩
  | handle qs r x hv =>
    dsimp only at hl hp hu ⊢
    have hp' : (a.h qs x).2.pdata u = none := by
      by_cases hc : (a.h qs x).2.pdata u = x.pdata u
      · rw [hc, hp]
      · have := hv.pdata u hc; simp [hl] at this
    exact ⟨⟨hv.noEffect u hl, hp'⟩, by rw [hv.counter]; exact hu⟩
  | finish q x o _ _ _ _ => exact ⟨⟨hl, hp⟩, hu⟩
  | kill q x _ => exact ⟨⟨hl, hp⟩, hu⟩
  | refuse q x e _ _ _ => exact ⟨⟨hl, hp⟩, hu⟩

/-- Over any run: an identifier used and then absent never returns. -/
theorem absent_stays_reach {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hr : Reach a s s') (u : UUID) (hab : Absent s.2 u) (hu : u < s.2.counter) : Absent s'.2 u := by
  have : Absent s'.2 u ∧ u < s'.2.counter := by
    induction hr with
    | refl => exact ⟨hab, hu⟩
    | tail _ hs ih => exact absent_stays hs u ih.1 ih.2
  exact this.1

/-! ## Deterministic effect creation -/

/-- The effects a transition requests are a function of its input: re-evaluating the same `x` requests the same
    executions with the same identities (§2). -/
theorem effects_deterministic (a : Agent R St Dat Hnd PD Fr Pay) {x₁ x₂ : Ctx R St Dat Hnd PD Fr} (h : x₁ = x₂) :
    requested x₁ (a.t x₁) = requested x₂ (a.t x₂) := by
  subst h; rfl

/-- Every requested execution is named from the counter range the transition advanced over (§2). -/
theorem requested_in_range {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidT x x') (u : UUID) (v : Hnd)
    (hr : requested x x' u = some v) : x.counter ≤ u ∧ u < x'.counter := by
  unfold requested at hr
  cases h : x.live u with
  | some w => simp [h] at hr
  | none =>
    simp [h] at hr
    exact hv.liveNew u h (by simp [hr])

/-- The counter advances by exactly the new requests (§4: "advanced by exactly the new promises"): the
    requested identifiers are precisely the range `[counter, counter')`. -/
theorem requested_exact {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidT x x') (hf : Fresh x) (u : UUID) :
    (requested x x' u).isSome ↔ x.counter ≤ u ∧ u < x'.counter := by
  constructor
  · intro h
    cases hr : requested x x' u with
    | none => simp [hr] at h
    | some v => exact requested_in_range hv u v hr
  · rintro ⟨h1, h2⟩
    have hl := (hf u h1).1
    unfold requested; simp only [hl]
    exact hv.liveExact u h1 h2

/-! ## Lifecycle (§9) -/

/-- The lifecycle changes a step may make: a transition starts ending (finish or fail); a handler applies
    STOP, CONT or TERM; the engine ends an ending agent with its recorded outcome, or KILLs. -/
inductive LifeEdge : Life → Life → Prop where
  | same (l : Life) : LifeEdge l l
  | start (o : Outcome) : (o = .ok ∨ o = .failed) → LifeEdge .active (.ending o)
  | control (c : Control) (l l' : Life) : c.apply l = some l' → LifeEdge l l'
  | finish (o : Outcome) : LifeEdge (.ending o) (.ended o)
  | kill (l : Life) : ¬ l.IsEnded → LifeEdge l (.ended .cancelled)

/-- Every step follows the lifecycle graph. -/
theorem life_step {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') : LifeEdge s.2.life s'.2.life := by
  cases hs with
  | enqueue q x e => exact .same _
  | trans q x _ hv =>
    rcases hv.life with h | ⟨h1, h2 | h2⟩
    · dsimp only; rw [h]; exact .same _
    · dsimp only; rw [h1, h2]; exact .start _ (Or.inl rfl)
    · dsimp only; rw [h1, h2]; exact .start _ (Or.inr rfl)
  | handle qs r x hv =>
    rcases hv.life with h | ⟨e, c, _, _, hc⟩
    · dsimp only; rw [h]; exact .same _
    · exact .control c _ _ hc
  | finish q x o he _ _ _ => dsimp only; rw [he]; exact .finish o
  | kill q x hn => exact .kill _ hn
  | refuse q x e _ _ _ => exact .same _

/-- Neither the transition nor the handler ever ends an agent: ending is the engine's (§9). -/
theorem only_engine_ends {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (hn : ¬ s.2.life.IsEnded) (he : s'.2.life.IsEnded) :
    (∃ o, s.2.life = .ending o ∧ s'.2.life = .ended o ∧ NoLive s.2 ∧ s.2.held = [] ∧ s'.1 = s.1) ∨
    (s'.2.life = .ended .cancelled ∧ s'.1 = s.1) := by
  cases hs with
  | enqueue q x e => exact absurd he hn
  | trans q x _ hv =>
    dsimp only at hn he
    rcases hv.life with h | ⟨_, h2 | h2⟩
    · rw [h] at he; exact absurd he hn
    · rw [h2] at he; exact absurd he id
    · rw [h2] at he; exact absurd he id
  | handle qs r x hv =>
    dsimp only at hn he
    rcases hv.life with h | ⟨e, c, _, _, hc⟩
    · rw [h] at he; exact absurd he hn
    · exfalso
      cases c <;> cases hl : x.life <;> rw [hl] at hc <;> simp [Control.apply] at hc <;>
        rw [← hc] at he <;> exact he
  | finish q x o hl hnl hh _ => exact Or.inl ⟨o, hl, rfl, hnl, hh, rfl⟩
  | kill q x _ => exact Or.inr ⟨rfl, rfl⟩
  | refuse q x e _ _ _ => exact absurd he hn

/-- An ended agent stays ended with the same context; late events may still be recorded in its queue (§9). -/
theorem ended_stable {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (he : s.2.life.IsEnded) : s'.2 = s.2 := by
  cases hs with
  | enqueue q x e => rfl
  | trans q x _ hv => exact hv.ended he
  | handle qs r x hv => exact (hv.ended he).1
  | finish q x o hl _ _ _ => dsimp only at he; rw [hl] at he; exact absurd he id
  | kill q x hn => exact absurd he hn
  | refuse q x e _ _ _ => rfl

/-- KILL pre-empts: from every state of an agent not ended, KILL is enabled at once — whatever is queued, whatever
    is being computed — and leaves the queue as it was (§9). -/
theorem kill_enabled (a : Agent R St Dat Hnd PD Fr Pay) (s : AState R St Dat Hnd PD Fr Pay) (hn : ¬ s.2.life.IsEnded) :
    ∃ s', Step a s s' ∧ s'.2.life = .ended .cancelled ∧ s'.1 = s.1 :=
  ⟨(s.1, { s.2 with life := .ended .cancelled }), Step.kill s.1 s.2 hn, rfl, rfl⟩

/-- A stopped agent computes nothing, and the events it may not handle stay queued: only controls are disposed of
    while stopped (§9, "events arriving while stopped are kept, not run"). -/
theorem stopped_keeps_events {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (hnd : s.1.ids.Nodup) (hst : s.2.life = .stopped) (e : Event R Pay) (he : e ∈ s.1)
    (hk : ∀ c, e.kind ≠ Kind.control c) : e ∈ s'.1 := by
  cases hs with
  | enqueue q x e' => exact List.mem_append_left _ he
  | trans q x hc _ => dsimp only at hst hc; rw [hst] at hc; exact absurd hc id
  | handle qs r x hv =>
    dsimp only at hst he ⊢
    rcases List.mem_append.mp he with h | h
    · by_cases hq : e ∈ (a.h qs x).1
      · exact List.mem_append_left _ hq
      · have := hv.admissible e (removed_of_not_mem (ids_nodup_left hnd) hv.queue h hq)
        rw [hst] at this
        cases hke : e.kind with
        | control c => exact absurd hke (hk c)
        | completion => rw [hke] at this; exact absurd this id
        | message => rw [hke] at this; exact absurd this id
    · exact List.mem_append_right _ h
  | finish q x o _ _ _ _ => exact he
  | kill q x _ => exact he
  | refuse q x e' hl _ _ => dsimp only at hst hl; rw [hst] at hl; simp [Life.IsEnding, Life.IsEnded] at hl

/-! ## Duties to answer (§7, §9): conservation within one agent -/

/-- The callbacks with a duty to answer an agent is responsible for: held in its context, or carried by a queued
    event. -/
def Duties (s : AState R St Dat Hnd PD Fr Pay) : List R := s.2.held ++ s.1.filterMap (·.replyTo)

theorem mem_duties {s : AState R St Dat Hnd PD Fr Pay} {c : R} :
    c ∈ Duties s ↔ c ∈ s.2.held ∨ ∃ e ∈ s.1, e.replyTo = some c := by
  simp [Duties, List.mem_filterMap]

/-- No duty disappears: after any step, a duty is still the agent's, or a new request of that very step answers or
    forwards it, or the engine refused it at an ending or ended agent (duty-to-answer conservation, one agent). -/
theorem duty_conserved {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (hnd : s.1.ids.Nodup) (c : R) (hc : c ∈ Duties s) :
    c ∈ Duties s' ∨ (∃ u v, s.2.live u = none ∧ s'.2.live u = some v ∧ Discharge.discharges v = some c) ∨
    ((s.2.life.IsEnding ∨ s.2.life.IsEnded) ∧ s'.2 = s.2) := by
  rw [mem_duties] at hc
  cases hs with
  | enqueue q x e =>
    left; rw [mem_duties]
    rcases hc with h | ⟨e', he', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e', List.mem_append_left _ he', h⟩
  | trans q x _ hv =>
    dsimp only at hc ⊢
    rcases hc with h | ⟨e', he', h⟩
    · by_cases h' : c ∈ (a.t x).held
      · exact Or.inl (mem_duties.mpr (Or.inl h'))
      · exact Or.inr (Or.inl (hv.heldGone c h h'))
    · exact Or.inl (mem_duties.mpr (Or.inr ⟨e', he', h⟩))
  | handle qs r x hv =>
    left; rw [mem_duties]; dsimp only at hc ⊢
    rcases hc with h | ⟨e', he', h⟩
    · exact Or.inl (hv.heldKeep c h)
    · rcases List.mem_append.mp he' with hq | hr
      · by_cases hk : e' ∈ (a.h qs x).1
        · exact Or.inr ⟨e', List.mem_append_left _ hk, h⟩
        · exact Or.inl (hv.heldTake e' c (removed_of_not_mem (ids_nodup_left hnd) hv.queue hq hk) h)
      · exact Or.inr ⟨e', List.mem_append_right _ hr, h⟩
  | finish q x o _ _ _ _ => left; exact mem_duties.mpr hc
  | kill q x _ => left; exact mem_duties.mpr hc
  | refuse q x e' hl _ _ =>
    dsimp only at hc ⊢
    rcases hc with h | ⟨e'', he'', h⟩
    · exact Or.inl (mem_duties.mpr (Or.inl h))
    · by_cases hk : e'' ∈ q.drop e'.id
      · exact Or.inl (mem_duties.mpr (Or.inr ⟨e'', hk, h⟩))
      · exact Or.inr (Or.inr ⟨hl, rfl⟩)

/-- No duty is forged: a duty after a step was already the agent's, or arrived with the enqueued event. -/
theorem duty_not_forged {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (c : R) (hc : c ∈ Duties s') :
    c ∈ Duties s ∨ ∃ e, s'.1 = s.1 ++ [e] ∧ e.replyTo = some c := by
  rw [mem_duties] at hc
  cases hs with
  | enqueue q x e =>
    dsimp only at hc ⊢
    rcases hc with h | ⟨e', he', h⟩
    · exact Or.inl (mem_duties.mpr (Or.inl h))
    · rcases List.mem_append.mp he' with hq | hl
      · exact Or.inl (mem_duties.mpr (Or.inr ⟨e', hq, h⟩))
      · simp at hl; subst hl; exact Or.inr ⟨e', rfl, h⟩
  | trans q x _ hv =>
    left; rw [mem_duties]; dsimp only at hc ⊢
    rcases hc with h | h
    · exact Or.inl (hv.heldNew c h)
    · exact Or.inr h
  | handle qs r x hv =>
    left; rw [mem_duties]; dsimp only at hc ⊢
    rcases hc with h | ⟨e', he', h⟩
    · rcases hv.heldFrom c h with h' | ⟨e', ⟨hq, _⟩, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e', List.mem_append_left _ hq, h'⟩
    · rcases List.mem_append.mp he' with hq | hr
      · exact Or.inr ⟨e', List.mem_append_left _ (hv.queue.subset hq), h⟩
      · exact Or.inr ⟨e', List.mem_append_right _ hr, h⟩
  | finish q x o _ _ _ _ => left; exact mem_duties.mpr hc
  | kill q x _ => left; exact mem_duties.mpr hc
  | refuse q x e' _ _ _ =>
    left; rw [mem_duties]; dsimp only at hc ⊢
    rcases hc with h | ⟨e'', he'', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e'', (List.mem_filter.mp he'').1, h⟩

/-- A request answers or hands on only a callback the agent holds (authority over callbacks). -/
theorem discharge_needs_duty {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidT x x') (u : UUID) (v : Hnd) (c : R)
    (hr : requested x x' u = some v) (hd : Discharge.discharges v = some c) : c ∈ x.held := by
  unfold requested at hr
  cases h : x.live u with
  | some w => simp [h] at hr
  | none => simp [h] at hr; exact hv.dischargeHeld u v c h hr hd

/-- A request that discharges a duty gives it up, and one duty is discharged by one request only (§7). -/
theorem discharge_unique {x x' : Ctx R St Dat Hnd PD Fr} (hv : ValidT x x') (u u' : UUID) (v v' : Hnd) (c : R)
    (h1 : requested x x' u = some v) (h2 : requested x x' u' = some v')
    (d1 : Discharge.discharges v = some c) (d2 : Discharge.discharges v' = some c) : u = u' ∧ c ∉ x'.held := by
  unfold requested at h1 h2
  cases hu : x.live u with
  | some _ => simp [hu] at h1
  | none =>
    cases hu' : x.live u' with
    | some _ => simp [hu'] at h2
    | none =>
      simp [hu] at h1; simp [hu'] at h2
      exact ⟨hv.dischargeOnce u u' v v' c hu h1 d1 hu' h2 d2, hv.dischargeDrop u v c hu h1 d1⟩

/-- An orderly end leaves no duty held and no execution outstanding (Ending ⇒ ResolveOrTransferObligations). -/
theorem orderly_end_resolved {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (o : Outcome) (hl : s.2.life = .ending o) (he : s'.2.life = .ended o) (ho : o ≠ .cancelled) :
    NoLive s.2 ∧ s.2.held = [] := by
  rcases only_engine_ends hs (by rw [hl]; exact id) (by rw [he]; exact trivial) with
    ⟨o', _, _, hn, hh, _⟩ | ⟨hc, _⟩
  · exact ⟨hn, hh⟩
  · rw [he] at hc; cases hc; exact absurd rfl ho

/-- A step creates a live handle only at or above the counter: only a transition requests, from the counter. -/
theorem new_live_from_counter {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (h0 : s.2.live u = none) (h1 : (s'.2.live u).isSome) : s.2.counter ≤ u := by
  cases hs with
  | enqueue q x e => dsimp only at h0 h1; rw [h0] at h1; cases h1
  | trans q x _ hv => exact (hv.liveNew u h0 h1).1
  | handle qs r x hv => dsimp only at h0 h1; rw [hv.noEffect u h0] at h1; cases h1
  | finish q x o _ _ _ _ => dsimp only at h0 h1; rw [h0] at h1; cases h1
  | kill q x _ => dsimp only at h0 h1; rw [h0] at h1; cases h1
  | refuse q x e _ _ _ => dsimp only at h0 h1; rw [h0] at h1; cases h1

/-! ## Identity and frames -/

/-- An agent's identity never changes (§4: `I` unchanged except the counter). -/
theorem ident_stable {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') : s'.2.ident = s.2.ident := by
  cases hs with
  | enqueue q x e => rfl
  | trans q x _ hv => exact hv.ident
  | handle qs r x hv => exact hv.ident
  | finish q x o _ _ _ _ => rfl
  | kill q x _ => rfl
  | refuse q x e _ _ _ => rfl

/-- The identifier counter never goes back, so identities are never reused (§2). -/
theorem counter_monotone {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') : s.2.counter ≤ s'.2.counter := by
  cases hs with
  | enqueue q x e => exact Nat.le_refl _
  | trans q x _ hv => exact hv.counter
  | handle qs r x hv => exact Nat.le_of_eq hv.counter.symm
  | finish q x o _ _ _ _ => exact Nat.le_refl _
  | kill q x _ => exact Nat.le_refl _
  | refuse q x e _ _ _ => exact Nat.le_refl _

/-- Only the transition progresses or removes an existing frame (§5: handlers create frames, `t` progresses them). -/
theorem frames_progressed_only_by_t {a : Agent R St Dat Hnd PD Fr Pay} {s s' : AState R St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (f : FrameId) (hf : (s.2.frames f).isSome) (hc : s'.2.frames f ≠ s.2.frames f) :
    s'.2 = a.t s.2 := by
  cases hs with
  | enqueue q x e => exact absurd rfl hc
  | trans q x _ _ => rfl
  | handle qs r x hv => exact absurd (hv.frames f hf) hc
  | finish q x o _ _ _ _ => exact absurd rfl hc
  | kill q x _ => exact absurd rfl hc
  | refuse q x e _ _ _ => exact absurd rfl hc


/-! ## The engine: what runs when (§10) -/

/-- The engine is idle exactly when the transition is known to be at a fixpoint (or the agent does not compute) and the
    handler is known to be at a fixpoint (or there is nothing to handle, or the agent ended). -/
theorem idle_iff (s : EState R St Dat Hnd PD Fr Pay) :
    Idle s ↔ (¬ s.x.life.Computes ∨ s.memoT = some s.x) ∧
             (s.x.life.IsEnded ∨ s.q = [] ∨ s.memoH = some (s.q, s.x)) := by
  unfold Idle RunT RunH
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_cases hc : s.x.life.Computes
      · exact Or.inr (Classical.byContradiction fun h => h1 ⟨hc, h⟩)
      · exact Or.inl hc
    · by_cases he : s.x.life.IsEnded
      · exact Or.inl he
      · by_cases hq : s.q = []
        · exact Or.inr (Or.inl hq)
        · exact Or.inr (Or.inr (Classical.byContradiction fun h => h2 ⟨he, hq, h⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨hc, hm⟩
      rcases h1 with h | h
      · exact h hc
      · exact hm h
    · rintro ⟨he, hq, hm⟩
      rcases h2 with h | h | h
      · exact he h
      · exact hq h
      · exact hm h

/-- The memo is sound: it records only inputs on which the valid-applied functions change nothing. -/
def MemoSound (a : Agent R St Dat Hnd PD Fr Pay) (s : EState R St Dat Hnd PD Fr Pay) : Prop :=
  (∀ m, s.memoT = some m → tbar a m = m) ∧ (∀ p, s.memoH = some p → hbar a p.1 p.2 = p)

theorem memo_sound_empty (a : Agent R St Dat Hnd PD Fr Pay) (q : Queue R Pay) (x : Ctx R St Dat Hnd PD Fr) (b : Bool) :
    MemoSound a { q := q, x := x, memoT := none, memoH := none, turnH := b } :=
  ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩

/-- Every engine step keeps the memo sound. -/
theorem memo_sound_step {a : Agent R St Dat Hnd PD Fr Pay} {s s' : EState R St Dat Hnd PD Fr Pay}
    (hs : EStep a s s') (hm : MemoSound a s) : MemoSound a s' := by
  cases hs with
  | enqueue e => exact hm
  | evalT ht =>
    cases ht with
    | commit _ _ _ _ => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
    | still _ _ hn =>
      refine ⟨fun m h => ?_, hm.2⟩
      simp only [Option.some.injEq] at h; subst h
      unfold tbar
      rcases hn with hn | hn
      · simp [hn]
      · split <;> simp [hn]
  | evalH hh =>
    cases hh with
    | commit _ _ _ _ => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
    | still _ _ hn =>
      refine ⟨hm.1, fun p h => ?_⟩
      simp only [Option.some.injEq] at h; subst h
      unfold hbar
      rcases hn with hn | hn
      · simp [hn]
      · split <;> simp [hn]
  | finish o _ _ _ _ => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
  | kill _ => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩

/-- Quiescence: when the engine is idle, no valid evaluation of the transition or the handler would change anything —
    idle is a fixpoint of the valid-applied functions (Rest ⇒ Idle, corrected for validity and the lifecycle). -/
theorem idle_quiescent {a : Agent R St Dat Hnd PD Fr Pay} {s : EState R St Dat Hnd PD Fr Pay}
    (hm : MemoSound a s) (hi : Idle s) :
    (s.x.life.Computes → tbar a s.x = s.x) ∧
    (¬ s.x.life.IsEnded → s.q ≠ [] → hbar a s.q s.x = (s.q, s.x)) := by
  rw [idle_iff] at hi
  obtain ⟨h1, h2⟩ := hi
  refine ⟨fun hc => ?_, fun he hq => ?_⟩
  · rcases h1 with h | h
    · exact absurd hc h
    · exact hm.1 _ h
  · rcases h2 with h | h | h
    · exact absurd h he
    · exact absurd h hq
    · exact hm.2 _ h

/-- Execution completeness: whenever a valid evaluation would change something, the engine is not idle — it will run
    it. Nothing runnable is ever left unevaluated (no lost wake, for any memo). -/
theorem runnable_if_change_t {a : Agent R St Dat Hnd PD Fr Pay} {s : EState R St Dat Hnd PD Fr Pay}
    (hm : MemoSound a s) (hc : s.x.life.Computes) (hch : tbar a s.x ≠ s.x) : RunT s :=
  ⟨hc, fun h => hch (hm.1 _ h)⟩

theorem runnable_if_change_h {a : Agent R St Dat Hnd PD Fr Pay} {s : EState R St Dat Hnd PD Fr Pay}
    (hm : MemoSound a s) (he : ¬ s.x.life.IsEnded) (hq : s.q ≠ []) (hch : hbar a s.q s.x ≠ (s.q, s.x)) : RunH s :=
  ⟨he, hq, fun h => hch (hm.2 _ h)⟩

theorem heval_turn {a : Agent R St Dat Hnd PD Fr Pay} {s s' : EState R St Dat Hnd PD Fr Pay}
    (h : HEval a s s') : s'.turnH = false := by
  cases h <;> rfl

theorem teval_turn {a : Agent R St Dat Hnd PD Fr Pay} {s s' : EState R St Dat Hnd PD Fr Pay}
    (h : TEval a s s') : s'.turnH = true := by
  cases h <;> rfl

theorem heval_guard {a : Agent R St Dat Hnd PD Fr Pay} {s s' : EState R St Dat Hnd PD Fr Pay}
    (h : HEval a s s') : s.turnH = true ∨ ¬ RunT s := by
  cases h with
  | commit _ hg _ _ => exact hg
  | still _ hg _ => exact hg

theorem teval_guard {a : Agent R St Dat Hnd PD Fr Pay} {s s' : EState R St Dat Hnd PD Fr Pay}
    (h : TEval a s s') : s.turnH = false ∨ ¬ RunH s := by
  cases h with
  | commit _ hg _ _ => exact hg
  | still _ hg _ => exact hg

/-- Turns: the handler is never evaluated twice in a row while the transition is ready. -/
theorem handler_turns {a : Agent R St Dat Hnd PD Fr Pay} {s₁ s₂ s₃ : EState R St Dat Hnd PD Fr Pay}
    (h₁ : HEval a s₁ s₂) (h₂ : HEval a s₂ s₃) : ¬ RunT s₂ := by
  rcases heval_guard h₂ with h | h
  · rw [heval_turn h₁] at h; cases h
  · exact h

/-- Turns: the transition is never evaluated twice in a row while the handler is ready. -/
theorem transition_turns {a : Agent R St Dat Hnd PD Fr Pay} {s₁ s₂ s₃ : EState R St Dat Hnd PD Fr Pay}
    (h₁ : TEval a s₁ s₂) (h₂ : TEval a s₂ s₃) : ¬ RunH s₂ := by
  rcases teval_guard h₂ with h | h
  · rw [teval_turn h₁] at h; cases h
  · exact h

/-- An ended agent is idle for ever: nothing is evaluated (§9). -/
theorem ended_idle (s : EState R St Dat Hnd PD Fr Pay) (he : s.x.life.IsEnded) : Idle s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hc, _⟩
    cases h : s.x.life <;> rw [h] at he hc <;> simp [Life.IsEnded, Life.Computes] at he hc
  · rintro ⟨hn, _⟩; exact hn he

/-- An arrival wakes the handler of a live agent whenever the memo was for the current state or empty. -/
theorem enqueue_wakes (s : EState R St Dat Hnd PD Fr Pay) (e : Event R Pay) (hn : ¬ s.x.life.IsEnded)
    (hm : s.memoH = some (s.q, s.x) ∨ s.memoH = none) :
    RunH { s with q := s.q ++ [e] } := by
  unfold RunH
  refine ⟨hn, by simp, ?_⟩
  intro h
  rcases hm with hm | hm
  · simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
    have := congrArg List.length h.1
    simp at this
  · simp [hm] at h

/-- KILL needs no evaluation and waits for none: in every engine state of an agent not ended it is enabled. -/
theorem kill_preempts (a : Agent R St Dat Hnd PD Fr Pay) (s : EState R St Dat Hnd PD Fr Pay) (hn : ¬ s.x.life.IsEnded) :
    EStep a s { s with x := { s.x with life := .ended .cancelled }, memoT := none, memoH := none } :=
  EStep.kill s hn

end Entelia
