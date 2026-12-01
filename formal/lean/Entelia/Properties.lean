module

/-
  agent model properties of the core model v2.1 (formal/core.md §13): proved for every agent — any `t`, any `h` —
  because the engine commits only valid results. No axioms are used beyond Lean's core.
-/
public import Entelia.Core

@[expose] public section

namespace Entelia

set_option linter.unusedSectionVars false

variable {St Dat Hnd PD Fr Pay : Type} [Discharge Hnd]

/-! ## Context and queue isolation -/

/-- Enqueue never changes the context (§3, A2). -/
theorem enqueue_isolation (q : Queue Pay) (x : Ctx St Dat Hnd PD Fr) (e : Event Pay) :
    ((q ++ [e], x) : AState St Dat Hnd PD Fr Pay).2 = x := rfl

/-- Events that arrive while a handler runs are kept by its commit (§10). -/
theorem arrivals_preserved (a : Agent St Dat Hnd PD Fr Pay) (qs r : Queue Pay) (x : Ctx St Dat Hnd PD Fr)
    (e : Event Pay) (he : e ∈ r) : e ∈ (a.h qs x).1 ++ r :=
  List.mem_append_right _ he

/-- A valid handler never inserts an event: what remains of its snapshot came from its snapshot (§4). -/
theorem handler_no_insert {qs q' : Queue Pay} {x x' : Ctx St Dat Hnd PD Fr}
    (hv : ValidH qs x q' x') (e : Event Pay) (he : e ∈ q') : e ∈ qs :=
  hv.queue.subset he

/-! ## Freshness: identifiers at or above the counter are unused -/

/-- Every identifier at or above the counter names no promise. -/
def Fresh (x : Ctx St Dat Hnd PD Fr) : Prop :=
  ∀ u, x.counter ≤ u → x.live u = none ∧ x.pdata u = none

theorem fresh_trans {x x' : Ctx St Dat Hnd PD Fr} (hv : ValidT x x') (hf : Fresh x) : Fresh x' := by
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

theorem fresh_handle {qs q' : Queue Pay} {x x' : Ctx St Dat Hnd PD Fr}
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
theorem fresh_step {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (hf : Fresh s.2) : Fresh s'.2 := by
  cases hs with
  | enqueue q x e => exact hf
  | trans q x _ hv => exact fresh_trans hv hf
  | handle qs r x hv => exact fresh_handle hv hf
  | finish q x o _ _ _ => exact hf
  | kill q x _ => exact hf

theorem fresh_reach {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hr : Reach a s s') (hf : Fresh s.2) : Fresh s'.2 := by
  induction hr with
  | refl => exact hf
  | tail _ hs ih => exact fresh_step hs ih

/-! ## Observation conservation -/

/-- A ready result is never changed: it stays ready with the same data, or a transition consumed it (§6).
    Together these give ObservationSoundness, UnobservedDataRetention and SingleSettlement. -/
theorem ready_retained {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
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
  | finish q x o _ _ _ => exact Or.inl ⟨⟨hl, hp⟩, rfl⟩
  | kill q x _ => exact Or.inl ⟨⟨hl, hp⟩, rfl⟩

/-- Only a transition consumes a result, and only one that is not live (ObservationSoundness). -/
theorem t_consumes_only_nonlive {x x' : Ctx St Dat Hnd PD Fr} (hv : ValidT x x') (u : UUID)
    (hsome : (x.pdata u).isSome) (hnone : x'.pdata u = none) : x.live u = none := by
  have hc : x'.pdata u ≠ x.pdata u := by
    intro h; rw [h] at hnone; simp [hnone] at hsome
  rcases hv.pdata u hc with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h

/-- A handler never removes a ready result. -/
theorem h_keeps_ready {qs q' : Queue Pay} {x x' : Ctx St Dat Hnd PD Fr}
    (hv : ValidH qs x q' x') (u : UUID) (hr : Ready x u) : x'.pdata u = x.pdata u := by
  by_cases hc : x'.pdata u = x.pdata u
  · exact hc
  · have := hv.pdata u hc; simp [hr.1] at this

/-- A live execution keeps its handle until its completion retires it, which leaves the result ready (§6). -/
theorem live_until_completed {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (hl : (s.2.live u).isSome) :
    s'.2.live u = s.2.live u ∨ Ready s'.2 u := by
  cases hs with
  | enqueue q x e => exact Or.inl rfl
  | trans q x _ hv => exact Or.inl (hv.liveKeep u hl)
  | handle qs r x hv =>
    dsimp only at hl ⊢
    cases h : (a.h qs x).2.live u with
    | none => exact Or.inr ⟨h, hv.retire u hl h⟩
    | some v => exact Or.inl (h ▸ hv.liveKeep u (by simp [h]))
  | finish q x o _ _ _ => exact Or.inl rfl
  | kill q x _ => exact Or.inl rfl

/-- A live handle is retired only on the execution's own completion event, taken from the queue (§3, §6):
    `id(Completion_u) = u`, and no other event can settle `u`. -/
theorem retired_by_own_completion {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (hl : (s.2.live u).isSome) (hn : s'.2.live u = none) :
    ∃ e ∈ s.1, e.kind = Kind.completion ∧ e.id = u := by
  cases hs with
  | enqueue q x e => dsimp only at hl hn; simp [hn] at hl
  | trans q x _ hv =>
    dsimp only at hl hn; have := hv.liveKeep u hl; rw [hn] at this; simp [← this] at hl
  | handle qs r x hv =>
    dsimp only at hl hn
    obtain ⟨e, ⟨hmem, _⟩, hk, hid⟩ := hv.retireOn u hl hn
    exact ⟨e, List.mem_append_left _ hmem, hk, hid⟩
  | finish q x o _ _ _ => dsimp only at hl hn; simp [hn] at hl
  | kill q x _ => dsimp only at hl hn; simp [hn] at hl

/-! ## No resurrection -/

/-- An identifier that was used and is now absent stays absent forever (§3: an absent UUID is never recreated). -/
theorem absent_stays {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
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
  | finish q x o _ _ _ => exact ⟨⟨hl, hp⟩, hu⟩
  | kill q x _ => exact ⟨⟨hl, hp⟩, hu⟩

/-- Over any run: an identifier used and then absent never returns. -/
theorem absent_stays_reach {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hr : Reach a s s') (u : UUID) (hab : Absent s.2 u) (hu : u < s.2.counter) : Absent s'.2 u := by
  have : Absent s'.2 u ∧ u < s'.2.counter := by
    induction hr with
    | refl => exact ⟨hab, hu⟩
    | tail _ hs ih => exact absent_stays hs u ih.1 ih.2
  exact this.1

/-! ## Deterministic effect creation -/

/-- The effects a transition requests are a function of its input: re-evaluating the same `x` requests the same
    executions with the same identities (§2). -/
theorem effects_deterministic (a : Agent St Dat Hnd PD Fr Pay) {x₁ x₂ : Ctx St Dat Hnd PD Fr} (h : x₁ = x₂) :
    requested x₁ (a.t x₁) = requested x₂ (a.t x₂) := by
  subst h; rfl

/-- Every requested execution is named from the counter range the transition advanced over (§2). -/
theorem requested_in_range {x x' : Ctx St Dat Hnd PD Fr} (hv : ValidT x x') (u : UUID) (v : Hnd)
    (hr : requested x x' u = some v) : x.counter ≤ u ∧ u < x'.counter := by
  unfold requested at hr
  cases h : x.live u with
  | some w => simp [h] at hr
  | none =>
    simp [h] at hr
    exact hv.liveNew u h (by simp [hr])

/-- The counter advances by exactly the new requests (§4: "advanced by exactly the new promises"): the
    requested identifiers are precisely the range `[counter, counter')`. -/
theorem requested_exact {x x' : Ctx St Dat Hnd PD Fr} (hv : ValidT x x') (hf : Fresh x) (u : UUID) :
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
theorem life_step {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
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
  | finish q x o he _ _ => dsimp only; rw [he]; exact .finish o
  | kill q x hn => exact .kill _ hn

/-- Neither the transition nor the handler ever ends an agent: ending is the engine's (§9). -/
theorem only_engine_ends {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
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
  | finish q x o hl hnl hh => exact Or.inl ⟨o, hl, rfl, hnl, hh, rfl⟩
  | kill q x _ => exact Or.inr ⟨rfl, rfl⟩

/-- An ended agent stays ended with the same context; late events may still be recorded in its queue (§9). -/
theorem ended_stable {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (he : s.2.life.IsEnded) : s'.2 = s.2 := by
  cases hs with
  | enqueue q x e => rfl
  | trans q x _ hv => exact hv.ended he
  | handle qs r x hv => exact (hv.ended he).1
  | finish q x o hl _ _ => dsimp only at he; rw [hl] at he; exact absurd he id
  | kill q x hn => exact absurd he hn

/-- KILL pre-empts: from every state of an agent not ended, KILL is enabled at once — whatever is queued, whatever
    is being computed — and leaves the queue as it was (§9). -/
theorem kill_enabled (a : Agent St Dat Hnd PD Fr Pay) (s : AState St Dat Hnd PD Fr Pay) (hn : ¬ s.2.life.IsEnded) :
    ∃ s', Step a s s' ∧ s'.2.life = .ended .cancelled ∧ s'.1 = s.1 :=
  ⟨(s.1, { s.2 with life := .ended .cancelled }), Step.kill s.1 s.2 hn, rfl, rfl⟩

/-- A stopped agent computes nothing, and the events it may not handle stay queued: only controls are disposed of
    while stopped (§9, "events arriving while stopped are kept, not run"). -/
theorem stopped_keeps_events {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (hst : s.2.life = .stopped) (e : Event Pay) (he : e ∈ s.1)
    (hk : ∀ c, e.kind ≠ Kind.control c) : e ∈ s'.1 := by
  cases hs with
  | enqueue q x e' => exact List.mem_append_left _ he
  | trans q x hc _ => dsimp only at hst hc; rw [hst] at hc; exact absurd hc id
  | handle qs r x hv =>
    dsimp only at hst he ⊢
    rcases List.mem_append.mp he with h | h
    · by_cases hq : e ∈ (a.h qs x).1
      · exact List.mem_append_left _ hq
      · have := hv.admissible e ⟨h, hq⟩
        rw [hst] at this
        cases hke : e.kind with
        | control c => exact absurd hke (hk c)
        | completion => rw [hke] at this; exact absurd this id
        | message => rw [hke] at this; exact absurd this id
    · exact List.mem_append_right _ h
  | finish q x o _ _ _ => exact he
  | kill q x _ => exact he

/-! ## Duties to answer (§7, §9): conservation within one agent -/

/-- The callbacks with a duty to answer an agent is responsible for: held in its context, or carried by a queued
    event. -/
def Duties (s : AState St Dat Hnd PD Fr Pay) : List CbId := s.2.held ++ s.1.filterMap (·.cb)

theorem mem_duties {s : AState St Dat Hnd PD Fr Pay} {c : CbId} :
    c ∈ Duties s ↔ c ∈ s.2.held ∨ ∃ e ∈ s.1, e.cb = some c := by
  simp [Duties, List.mem_filterMap]

/-- No duty disappears: after any step, a duty is still the agent's, or a new request of that very step answers or
    hands it on (CallbackResponsibilityConservation, agent model part). -/
theorem duty_conserved {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (c : CbId) (hc : c ∈ Duties s) :
    c ∈ Duties s' ∨ ∃ u v, s.2.live u = none ∧ s'.2.live u = some v ∧ Discharge.discharges v = some c := by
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
      · exact Or.inr (hv.heldGone c h h')
    · exact Or.inl (mem_duties.mpr (Or.inr ⟨e', he', h⟩))
  | handle qs r x hv =>
    left; rw [mem_duties]; dsimp only at hc ⊢
    rcases hc with h | ⟨e', he', h⟩
    · exact Or.inl (hv.heldKeep c h)
    · rcases List.mem_append.mp he' with hq | hr
      · by_cases hk : e' ∈ (a.h qs x).1
        · exact Or.inr ⟨e', List.mem_append_left _ hk, h⟩
        · exact Or.inl (hv.heldTake e' c ⟨hq, hk⟩ h)
      · exact Or.inr ⟨e', List.mem_append_right _ hr, h⟩
  | finish q x o _ _ _ => left; exact mem_duties.mpr hc
  | kill q x _ => left; exact mem_duties.mpr hc

/-- No duty is forged: a duty after a step was already the agent's, or arrived with the enqueued event. -/
theorem duty_not_forged {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (c : CbId) (hc : c ∈ Duties s') :
    c ∈ Duties s ∨ ∃ e, s'.1 = s.1 ++ [e] ∧ e.cb = some c := by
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
  | finish q x o _ _ _ => left; exact mem_duties.mpr hc
  | kill q x _ => left; exact mem_duties.mpr hc

/-- A request answers or hands on only a callback the agent holds (authority over callbacks). -/
theorem discharge_needs_duty {x x' : Ctx St Dat Hnd PD Fr} (hv : ValidT x x') (u : UUID) (v : Hnd) (c : CbId)
    (hr : requested x x' u = some v) (hd : Discharge.discharges v = some c) : c ∈ x.held := by
  unfold requested at hr
  cases h : x.live u with
  | some w => simp [h] at hr
  | none => simp [h] at hr; exact hv.dischargeHeld u v c h hr hd

/-- An orderly end leaves no duty held and no execution outstanding (Ending ⇒ ResolveOrTransferObligations). -/
theorem orderly_end_resolved {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (o : Outcome) (hl : s.2.life = .ending o) (he : s'.2.life = .ended o) (ho : o ≠ .cancelled) :
    NoLive s.2 ∧ s.2.held = [] := by
  rcases only_engine_ends hs (by rw [hl]; exact id) (by rw [he]; exact trivial) with
    ⟨o', _, _, hn, hh, _⟩ | ⟨hc, _⟩
  · exact ⟨hn, hh⟩
  · rw [he] at hc; cases hc; exact absurd rfl ho

/-- A step creates a live handle only at or above the counter: only a transition requests, from the counter. -/
theorem new_live_from_counter {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (h0 : s.2.live u = none) (h1 : (s'.2.live u).isSome) : s.2.counter ≤ u := by
  cases hs with
  | enqueue q x e => dsimp only at h0 h1; rw [h0] at h1; cases h1
  | trans q x _ hv => exact (hv.liveNew u h0 h1).1
  | handle qs r x hv => dsimp only at h0 h1; rw [hv.noEffect u h0] at h1; cases h1
  | finish q x o _ _ _ => dsimp only at h0 h1; rw [h0] at h1; cases h1
  | kill q x _ => dsimp only at h0 h1; rw [h0] at h1; cases h1

/-! ## Identity and frames -/

/-- An agent's identity never changes (§4: `I` unchanged except the counter). -/
theorem ident_stable {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') : s'.2.ident = s.2.ident := by
  cases hs with
  | enqueue q x e => rfl
  | trans q x _ hv => exact hv.ident
  | handle qs r x hv => exact hv.ident
  | finish q x o _ _ _ => rfl
  | kill q x _ => rfl

/-- The identifier counter never goes back, so identities are never reused (§2). -/
theorem counter_monotone {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') : s.2.counter ≤ s'.2.counter := by
  cases hs with
  | enqueue q x e => exact Nat.le_refl _
  | trans q x _ hv => exact hv.counter
  | handle qs r x hv => exact Nat.le_of_eq hv.counter.symm
  | finish q x o _ _ _ => exact Nat.le_refl _
  | kill q x _ => exact Nat.le_refl _

/-- Only the transition progresses or removes an existing frame (§5: handlers create frames, `t` progresses them). -/
theorem frames_progressed_only_by_t {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (f : FrameId) (hf : (s.2.frames f).isSome) (hc : s'.2.frames f ≠ s.2.frames f) :
    s'.2 = a.t s.2 := by
  cases hs with
  | enqueue q x e => exact absurd rfl hc
  | trans q x _ _ => rfl
  | handle qs r x hv => exact absurd (hv.frames f hf) hc
  | finish q x o _ _ _ => exact absurd rfl hc
  | kill q x _ => exact absurd rfl hc

/-! ## Fixpoint quiescence (engine, §10) -/

/-- The engine is idle exactly when it has evaluated `t` on the current context (or the agent does not compute)
    and `h` on the current queue and context (or there is nothing to handle, or the agent ended). -/
theorem idle_iff (s : EState St Dat Hnd PD Fr Pay) :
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

/-- No redundant evaluation: once `t` was evaluated on a context it maps to itself, `t` is not run again until
    the context changes (A21, FixpointQuiescence). -/
theorem fixpoint_no_rerun {a : Agent St Dat Hnd PD Fr Pay} (s : EState St Dat Hnd PD Fr Pay)
    (hfix : a.t s.x = s.x) :
    ¬ RunT { s with x := a.t s.x, memoT := some s.x } := by
  unfold RunT; simp [hfix]

/-- At rest, once both functions have been evaluated, the engine is idle (Rest ⇒ Idle). -/
theorem rest_idle {a : Agent St Dat Hnd PD Fr Pay} (s : EState St Dat Hnd PD Fr Pay)
    (_hrest : Rest a (s.q, s.x)) (hT : s.memoT = some s.x) (hH : s.memoH = some (s.q, s.x)) : Idle s :=
  (idle_iff s).2 ⟨Or.inr hT, Or.inr (Or.inr hH)⟩

/-- At rest, evaluating either function changes nothing (Rest is a fixpoint of the engine's evaluations); only the
    engine's lifecycle operations (orderly end, KILL) or an arrival change the agent. -/
theorem rest_stable {a : Agent St Dat Hnd PD Fr Pay} {s s' : EState St Dat Hnd PD Fr Pay}
    (hrest : Rest a (s.q, s.x)) (hs : EStep a s s') (hne : ∀ e, s' ≠ { s with q := s.q ++ [e] })
    (hlife : s'.x.life = s.x.life) :
    s'.q = s.q ∧ s'.x = s.x := by
  obtain ⟨ht, hh⟩ := hrest
  cases hs with
  | enqueue e => exact absurd rfl (hne e)
  | evalT _ _ => exact ⟨rfl, ht⟩
  | refuseT _ _ => exact ⟨rfl, rfl⟩
  | evalH _ _ => simp [hh]
  | refuseH _ _ => exact ⟨rfl, rfl⟩
  | finish o hl _ _ => dsimp only at hlife; rw [hl] at hlife; cases hlife
  | kill hn => dsimp only at hlife; rw [← hlife] at hn; exact absurd trivial hn

/-- An ended agent is idle for ever: nothing is evaluated (§9). -/
theorem ended_idle (s : EState St Dat Hnd PD Fr Pay) (he : s.x.life.IsEnded) : Idle s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hc, _⟩
    cases h : s.x.life <;> rw [h] at he hc <;> simp [Life.IsEnded, Life.Computes] at he hc
  · rintro ⟨hn, _⟩; exact hn he

/-- No lost wake: if the engine's handler memo is for the current queue (or empty), an arriving event makes the
    handler of a live agent runnable again, whatever was evaluated before. -/
theorem enqueue_wakes (s : EState St Dat Hnd PD Fr Pay) (e : Event Pay) (hn : ¬ s.x.life.IsEnded)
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
theorem kill_preempts (a : Agent St Dat Hnd PD Fr Pay) (s : EState St Dat Hnd PD Fr Pay) (hn : ¬ s.x.life.IsEnded) :
    EStep a s { s with x := { s.x with life := .ended .cancelled } } :=
  EStep.kill s hn

end Entelia
