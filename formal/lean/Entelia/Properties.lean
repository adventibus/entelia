module

/-
  K1 properties of the core model v2.1 (formal/core.md §13): proved for every agent — any `t`, any `h` —
  because the engine commits only valid results. No axioms are used beyond Lean's core.
-/
public import Entelia.Core

@[expose] public section

namespace Entelia

variable {St Dat Hnd PD Fr Pay : Type}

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
  | trans q x hv => exact fresh_trans hv hf
  | handle qs r x hv => exact fresh_handle hv hf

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
  | trans q x hv =>
    dsimp only at hf hl hp ⊢
    -- a ready identifier is below the counter, so the transition cannot create a handle for it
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
  | trans q x hv => exact Or.inl (hv.liveKeep u hl)
  | handle qs r x hv =>
    dsimp only at hl ⊢
    cases h : (a.h qs x).2.live u with
    | none => exact Or.inr ⟨h, hv.retire u hl h⟩
    | some v => exact Or.inl (h ▸ hv.liveKeep u (by simp [h]))

/-! ## No resurrection -/

/-- An identifier that was used and is now absent stays absent forever (§3: an absent UUID is never recreated). -/
theorem absent_stays {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (u : UUID) (hab : Absent s.2 u) (hu : u < s.2.counter) :
    Absent s'.2 u ∧ u < s'.2.counter := by
  obtain ⟨hl, hp⟩ := hab
  cases hs with
  | enqueue q x e => exact ⟨⟨hl, hp⟩, hu⟩
  | trans q x hv =>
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

/-! ## Terminal stability -/

/-- An ended agent's context never changes; late events may still be recorded in its queue (§9). -/
theorem ended_stable {a : Agent St Dat Hnd PD Fr Pay} {s s' : AState St Dat Hnd PD Fr Pay}
    (hs : Step a s s') (he : s.2.life = Life.ended) : s'.2 = s.2 := by
  cases hs with
  | enqueue q x e => rfl
  | trans q x hv => exact hv.ended he
  | handle qs r x hv => exact (hv.ended he).1

/-! ## Fixpoint quiescence (engine, §10) -/

/-- The engine is idle exactly when it has evaluated `t` on the current context and `h` on the current queue
    and context (or the queue is empty). -/
theorem idle_iff (s : EState St Dat Hnd PD Fr Pay) :
    Idle s ↔ s.memoT = some s.x ∧ (s.q = [] ∨ s.memoH = some (s.q, s.x)) := by
  unfold Idle RunT RunH
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Classical.byContradiction h1, ?_⟩
    by_cases hq : s.q = []
    · exact Or.inl hq
    · exact Or.inr (Classical.byContradiction fun h => h2 ⟨hq, h⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h h1, ?_⟩
    rintro ⟨hq, hm⟩
    rcases h2 with h | h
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
  (idle_iff s).2 ⟨hT, Or.inr hH⟩

/-- At rest, evaluating either function changes nothing (Rest is a fixpoint of the engine's evaluations). -/
theorem rest_stable {a : Agent St Dat Hnd PD Fr Pay} {s s' : EState St Dat Hnd PD Fr Pay}
    (hrest : Rest a (s.q, s.x)) (hs : EStep a s s') (hne : ∀ e, s' ≠ { s with q := s.q ++ [e] }) :
    s'.q = s.q ∧ s'.x = s.x := by
  obtain ⟨ht, hh⟩ := hrest
  cases hs with
  | enqueue e => exact absurd rfl (hne e)
  | evalT _ _ => exact ⟨rfl, ht⟩
  | refuseT _ _ => exact ⟨rfl, rfl⟩
  | evalH _ _ => simp [hh]
  | refuseH _ _ => exact ⟨rfl, rfl⟩

/-- No lost wake: if the engine's handler memo is for the current queue (or empty), an arriving event makes the
    handler runnable again, whatever was evaluated before. -/
theorem enqueue_wakes (s : EState St Dat Hnd PD Fr Pay) (e : Event Pay)
    (hm : s.memoH = some (s.q, s.x) ∨ s.memoH = none) :
    RunH { s with q := s.q ++ [e] } := by
  unfold RunH
  refine ⟨by simp, ?_⟩
  intro h
  rcases hm with hm | hm
  · simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
    have := congrArg List.length h.1
    simp at this
  · simp [hm] at h

end Entelia
