module

/-
  Executable kernel objects: a finite context and decidable validity.

  `Ctx` keeps its promise and frame tables as functions, which is the right shape for proofs but cannot be
  hashed, compared or enumerated. `FCtx` keeps the same tables as association lists; `FCtx.toCtx` gives
  its meaning as a `Ctx`. Validity of a step between finite contexts is decidable, and the decision is
  proved equal to the kernel's `ValidT` / `ValidH` (`validT_iff`, `validH_iff`), so a model checker or an
  oracle that runs `decide (ValidT x.toCtx x'.toCtx)` uses the kernel's guard, not a copy of it.
-/
public import Entelia.Core

@[expose] public section

namespace Entelia

/-- Lookup in an association list: the first entry for the key. -/
def lookup {β : Type} (l : List (Nat × β)) (k : Nat) : Option β :=
  (l.find? (fun p => p.1 == k)).map (·.2)

theorem lookup_none_of_not_mem {β : Type} (l : List (Nat × β)) (k : Nat) (h : k ∉ l.map (·.1)) :
    lookup l k = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (p.1 == k) = false := by simp; exact fun e => h.1 e.symm
    have ih' := ih h.2
    simp only [lookup, List.find?_cons, hne] at ih' ⊢
    exact ih'

/-- A finite context: `Ctx` with its tables as association lists. -/
structure FCtx (St Dat Hnd PD Fr : Type) where
  ident   : Nat
  counter : UUID
  life    : Life
  state   : St
  data    : Dat
  live    : List (UUID × Hnd)
  pdata   : List (UUID × PD)
  frames  : List (FrameId × Fr)
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace FCtx
variable {St Dat Hnd PD Fr : Type}

/-- The meaning of a finite context. -/
def toCtx (x : FCtx St Dat Hnd PD Fr) : Ctx St Dat Hnd PD Fr :=
  { ident := x.ident, counter := x.counter, life := x.life, state := x.state, data := x.data,
    live := lookup x.live, pdata := lookup x.pdata, frames := lookup x.frames }

/-- The UUIDs a finite context mentions: outside them both tables are empty. -/
def keys (x : FCtx St Dat Hnd PD Fr) : List UUID := x.live.map (·.1) ++ x.pdata.map (·.1)

theorem live_none {x : FCtx St Dat Hnd PD Fr} {u : UUID} (h : u ∉ x.keys) : x.toCtx.live u = none :=
  lookup_none_of_not_mem _ _ fun m => h (List.mem_append_left _ m)

theorem pdata_none {x : FCtx St Dat Hnd PD Fr} {u : UUID} (h : u ∉ x.keys) : x.toCtx.pdata u = none :=
  lookup_none_of_not_mem _ _ fun m => h (List.mem_append_right _ m)

theorem frames_none {x : FCtx St Dat Hnd PD Fr} {f : FrameId} (h : f ∉ x.frames.map (·.1)) :
    x.toCtx.frames f = none :=
  lookup_none_of_not_mem _ _ h

end FCtx

section Decide
variable {St Dat Hnd PD Fr Pay : Type}

/-! ### Equality of meanings -/

/-- Finite check that two finite contexts mean the same `Ctx`. -/
def SameCtx (x x' : FCtx St Dat Hnd PD Fr) : Prop :=
  x'.ident = x.ident ∧ x'.counter = x.counter ∧ x'.life = x.life ∧ x'.state = x.state ∧ x'.data = x.data ∧
  (∀ u ∈ x.keys ++ x'.keys, x'.toCtx.live u = x.toCtx.live u ∧ x'.toCtx.pdata u = x.toCtx.pdata u) ∧
  (∀ f ∈ x.frames.map (·.1) ++ x'.frames.map (·.1), x'.toCtx.frames f = x.toCtx.frames f)

theorem sameCtx_iff (x x' : FCtx St Dat Hnd PD Fr) : SameCtx x x' ↔ x'.toCtx = x.toCtx := by
  constructor
  · rintro ⟨hi, hc, hl, hs, hd, hu, hf⟩
    have hlive : x'.toCtx.live = x.toCtx.live := by
      funext u
      by_cases m : u ∈ x.keys ++ x'.keys
      · exact (hu u m).1
      · simp only [List.mem_append, not_or] at m
        rw [FCtx.live_none m.1, FCtx.live_none m.2]
    have hpdata : x'.toCtx.pdata = x.toCtx.pdata := by
      funext u
      by_cases m : u ∈ x.keys ++ x'.keys
      · exact (hu u m).2
      · simp only [List.mem_append, not_or] at m
        rw [FCtx.pdata_none m.1, FCtx.pdata_none m.2]
    have hframes : x'.toCtx.frames = x.toCtx.frames := by
      funext f
      by_cases m : f ∈ x.frames.map (·.1) ++ x'.frames.map (·.1)
      · exact hf f m
      · simp only [List.mem_append, not_or] at m
        rw [FCtx.frames_none m.1, FCtx.frames_none m.2]
    have e1 : x'.toCtx.live = lookup x'.live := rfl
    have e2 : x.toCtx.live = lookup x.live := rfl
    have e3 : x'.toCtx.pdata = lookup x'.pdata := rfl
    have e4 : x.toCtx.pdata = lookup x.pdata := rfl
    have e5 : x'.toCtx.frames = lookup x'.frames := rfl
    have e6 : x.toCtx.frames = lookup x.frames := rfl
    rw [e1, e2] at hlive; rw [e3, e4] at hpdata; rw [e5, e6] at hframes
    simp only [FCtx.toCtx, hi, hc, hl, hs, hd, hlive, hpdata, hframes]
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg Ctx.ident h
    · exact congrArg Ctx.counter h
    · exact congrArg Ctx.life h
    · exact congrArg Ctx.state h
    · exact congrArg Ctx.data h
    · intro u _; exact ⟨congrFun (congrArg Ctx.live h) u, congrFun (congrArg Ctx.pdata h) u⟩
    · intro f _; exact congrFun (congrArg Ctx.frames h) f

instance [DecidableEq St] [DecidableEq Dat] [DecidableEq Hnd] [DecidableEq PD] [DecidableEq Fr]
    (x x' : FCtx St Dat Hnd PD Fr) : Decidable (x'.toCtx = x.toCtx) :=
  have : Decidable (SameCtx x x') := by unfold SameCtx; infer_instance
  decidable_of_iff _ (sameCtx_iff x x')

/-! ### `ValidT` -/

/-- The per-UUID clauses of `ValidT` (`liveKeep`, `liveNew`, `pdata`), at one UUID. -/
def ValidTAt (x x' : Ctx St Dat Hnd PD Fr) (u : UUID) : Prop :=
  ((x.live u).isSome → x'.live u = x.live u) ∧
  (x.live u = none → (x'.live u).isSome → x.counter ≤ u ∧ u < x'.counter) ∧
  (x'.pdata u ≠ x.pdata u →
    (x'.pdata u = none ∧ x.live u = none) ∨ ((x'.live u).isSome ∧ x.live u = none))

instance [DecidableEq Hnd] [DecidableEq PD] (x x' : Ctx St Dat Hnd PD Fr) (u : UUID) :
    Decidable (ValidTAt x x' u) := by unfold ValidTAt; infer_instance

/-- `ValidT` between finite contexts, with the per-UUID clauses checked only where the contexts have entries. -/
def ValidTF (x x' : FCtx St Dat Hnd PD Fr) : Prop :=
  x'.ident = x.ident ∧ x.counter ≤ x'.counter ∧ (x.life = Life.ended → x'.toCtx = x.toCtx) ∧
  (x'.life = x.life ∨ (x.life = Life.active ∧ x'.life = Life.ending)) ∧
  ∀ u ∈ x.keys ++ x'.keys, ValidTAt x.toCtx x'.toCtx u

theorem validTAt_outside {x x' : FCtx St Dat Hnd PD Fr} {u : UUID} (h : u ∉ x.keys ++ x'.keys) :
    ValidTAt x.toCtx x'.toCtx u := by
  simp only [List.mem_append, not_or] at h
  simp [ValidTAt, FCtx.live_none h.1, FCtx.live_none h.2, FCtx.pdata_none h.1, FCtx.pdata_none h.2]

/-- The finite decision is exactly the kernel's `ValidT`. -/
theorem validT_iff (x x' : FCtx St Dat Hnd PD Fr) : ValidTF x x' ↔ ValidT x.toCtx x'.toCtx := by
  constructor
  · rintro ⟨hi, hc, he, hl, hu⟩
    have at_ : ∀ u, ValidTAt x.toCtx x'.toCtx u := fun u =>
      if m : u ∈ x.keys ++ x'.keys then hu u m else validTAt_outside m
    exact { ident := hi, counter := hc, ended := he, life := hl,
            liveKeep := fun u => (at_ u).1, liveNew := fun u => (at_ u).2.1, pdata := fun u => (at_ u).2.2 }
  · intro v
    exact ⟨v.ident, v.counter, v.ended, v.life, fun u _ => ⟨v.liveKeep u, v.liveNew u, v.pdata u⟩⟩

instance [DecidableEq St] [DecidableEq Dat] [DecidableEq Hnd] [DecidableEq PD] [DecidableEq Fr]
    (x x' : FCtx St Dat Hnd PD Fr) : Decidable (ValidT x.toCtx x'.toCtx) :=
  have : Decidable (ValidTF x x') := by unfold ValidTF; infer_instance
  decidable_of_iff _ (validT_iff x x')

/-! ### `ValidH` -/

/-- The per-UUID clauses of `ValidH` (`noEffect`, `liveKeep`, `retire`, `pdata`), at one UUID. -/
def ValidHAt (x x' : Ctx St Dat Hnd PD Fr) (u : UUID) : Prop :=
  (x.live u = none → x'.live u = none) ∧
  ((x'.live u).isSome → x'.live u = x.live u) ∧
  ((x.live u).isSome → x'.live u = none → (x'.pdata u).isSome) ∧
  (x'.pdata u ≠ x.pdata u → (x.live u).isSome)

instance [DecidableEq Hnd] [DecidableEq PD] (x x' : Ctx St Dat Hnd PD Fr) (u : UUID) :
    Decidable (ValidHAt x x' u) := by unfold ValidHAt; infer_instance

/-- `ValidH` between finite contexts. -/
def ValidHF (q : Queue Pay) (x : FCtx St Dat Hnd PD Fr) (q' : Queue Pay) (x' : FCtx St Dat Hnd PD Fr) : Prop :=
  x'.ident = x.ident ∧ x'.counter = x.counter ∧ (x.life = Life.ended → x'.toCtx = x.toCtx ∧ q' = q) ∧
  (x'.life = Life.ended → x.life = Life.ended) ∧
  (∀ u ∈ x.keys ++ x'.keys, ValidHAt x.toCtx x'.toCtx u) ∧
  (∀ f ∈ x.frames.map (·.1), x'.toCtx.frames f = x.toCtx.frames f) ∧
  q'.Sublist q

theorem validHAt_outside {x x' : FCtx St Dat Hnd PD Fr} {u : UUID} (h : u ∉ x.keys ++ x'.keys) :
    ValidHAt x.toCtx x'.toCtx u := by
  simp only [List.mem_append, not_or] at h
  simp [ValidHAt, FCtx.live_none h.1, FCtx.live_none h.2, FCtx.pdata_none h.1, FCtx.pdata_none h.2]

/-- The finite decision is exactly the kernel's `ValidH`. -/
theorem validH_iff (q : Queue Pay) (x : FCtx St Dat Hnd PD Fr) (q' : Queue Pay) (x' : FCtx St Dat Hnd PD Fr) :
    ValidHF q x q' x' ↔ ValidH q x.toCtx q' x'.toCtx := by
  constructor
  · rintro ⟨hi, hc, he, hn, hu, hf, hq⟩
    have at_ : ∀ u, ValidHAt x.toCtx x'.toCtx u := fun u =>
      if m : u ∈ x.keys ++ x'.keys then hu u m else validHAt_outside m
    refine { ident := hi, counter := hc, ended := he, noEnd := hn,
             noEffect := fun u => (at_ u).1, liveKeep := fun u => (at_ u).2.1,
             retire := fun u => (at_ u).2.2.1, pdata := fun u => (at_ u).2.2.2,
             frames := ?_, queue := hq }
    intro f hs
    by_cases m : f ∈ x.frames.map (·.1)
    · exact hf f m
    · rw [FCtx.frames_none m] at hs; simp at hs
  · intro v
    exact ⟨v.ident, v.counter, v.ended, v.noEnd,
           fun u _ => ⟨v.noEffect u, v.liveKeep u, v.retire u, v.pdata u⟩,
           fun f m => v.frames f (by
             -- `f` is a key of `x.frames`, so the lookup finds an entry
             obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
             simp only [FCtx.toCtx, lookup, Option.isSome_map]
             exact List.find?_isSome.mpr ⟨p, hp, by simp⟩),
           v.queue⟩

instance [DecidableEq St] [DecidableEq Dat] [DecidableEq Hnd] [DecidableEq PD] [DecidableEq Fr] [DecidableEq Pay]
    (q q' : Queue Pay) (x x' : FCtx St Dat Hnd PD Fr) : Decidable (ValidH q x.toCtx q' x'.toCtx) :=
  have : Decidable (ValidHF q x q' x') := by unfold ValidHF; infer_instance
  decidable_of_iff _ (validH_iff q x q' x')

end Decide

end Entelia
