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

set_option linter.unusedSectionVars false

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

theorem mem_of_lookup_isSome {β : Type} {l : List (Nat × β)} {k : Nat} (h : (lookup l k).isSome) :
    k ∈ l.map (·.1) :=
  Classical.byContradiction fun hn => by rw [lookup_none_of_not_mem l k hn] at h; simp at h

/-- A finite context: `Ctx` with its tables as association lists. -/
structure FCtx (R St Dat Hnd PD Fr : Type) where
  ident   : Nat
  counter : UUID
  life    : Life
  state   : St
  data    : Dat
  live    : List (UUID × Hnd)
  pdata   : List (UUID × PD)
  frames  : List (FrameId × Fr)
  held    : List R
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace FCtx
variable {R St Dat Hnd PD Fr : Type}

/-- The meaning of a finite context. -/
def toCtx (x : FCtx R St Dat Hnd PD Fr) : Ctx R St Dat Hnd PD Fr :=
  { ident := x.ident, counter := x.counter, life := x.life, state := x.state, data := x.data,
    live := lookup x.live, pdata := lookup x.pdata, frames := lookup x.frames, held := x.held }

/-- The UUIDs a finite context mentions: outside them both tables are empty. -/
def keys (x : FCtx R St Dat Hnd PD Fr) : List UUID := x.live.map (·.1) ++ x.pdata.map (·.1)

theorem live_none {x : FCtx R St Dat Hnd PD Fr} {u : UUID} (h : u ∉ x.keys) : x.toCtx.live u = none :=
  lookup_none_of_not_mem _ _ fun m => h (List.mem_append_left _ m)

theorem pdata_none {x : FCtx R St Dat Hnd PD Fr} {u : UUID} (h : u ∉ x.keys) : x.toCtx.pdata u = none :=
  lookup_none_of_not_mem _ _ fun m => h (List.mem_append_right _ m)

theorem frames_none {x : FCtx R St Dat Hnd PD Fr} {f : FrameId} (h : f ∉ x.frames.map (·.1)) :
    x.toCtx.frames f = none :=
  lookup_none_of_not_mem _ _ h

theorem mem_keys_of_live {x : FCtx R St Dat Hnd PD Fr} {u : UUID} (h : (x.toCtx.live u).isSome) : u ∈ x.keys :=
  List.mem_append_left _ (mem_of_lookup_isSome h)

end FCtx

section Decide
variable {R St Dat Hnd PD Fr Pay : Type} {α : Type} [Discharge Hnd R] [Observe Pay PD]

/-! ### Equality of meanings -/

/-- Finite check that two finite contexts mean the same `Ctx`. -/
def SameCtx (x x' : FCtx R St Dat Hnd PD Fr) : Prop :=
  x'.ident = x.ident ∧ x'.counter = x.counter ∧ x'.life = x.life ∧ x'.state = x.state ∧ x'.data = x.data ∧
  x'.held = x.held ∧
  (∀ u ∈ x.keys ++ x'.keys, x'.toCtx.live u = x.toCtx.live u ∧ x'.toCtx.pdata u = x.toCtx.pdata u) ∧
  (∀ f ∈ x.frames.map (·.1) ++ x'.frames.map (·.1), x'.toCtx.frames f = x.toCtx.frames f)

theorem sameCtx_iff (x x' : FCtx R St Dat Hnd PD Fr) : SameCtx x x' ↔ x'.toCtx = x.toCtx := by
  constructor
  · rintro ⟨hi, hc, hl, hs, hd, hh, hu, hf⟩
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
    simp only [FCtx.toCtx, hi, hc, hl, hs, hd, hh, hlive, hpdata, hframes]
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg Ctx.ident h
    · exact congrArg Ctx.counter h
    · exact congrArg Ctx.life h
    · exact congrArg Ctx.state h
    · exact congrArg Ctx.data h
    · exact congrArg Ctx.held h
    · intro u _; exact ⟨congrFun (congrArg Ctx.live h) u, congrFun (congrArg Ctx.pdata h) u⟩
    · intro f _; exact congrFun (congrArg Ctx.frames h) f

instance [DecidableEq R] [DecidableEq St] [DecidableEq Dat] [DecidableEq Hnd] [DecidableEq PD] [DecidableEq Fr]
    (x x' : FCtx R St Dat Hnd PD Fr) : Decidable (x'.toCtx = x.toCtx) :=
  have : Decidable (SameCtx x x') := by unfold SameCtx; infer_instance
  decidable_of_iff _ (sameCtx_iff x x')

/-! ### Helpers on handles -/

/-- A handle discharges `c`. -/
def DischOk (c : R) : Option Hnd → Prop
  | some v => Discharge.discharges v = some c
  | none => False

instance [DecidableEq R] (c : R) (o : Option Hnd) : Decidable (DischOk c o) := by
  cases o <;> unfold DischOk <;> infer_instance

/-- `u` was requested with a handle that discharges `c`. -/
def DischargesAt (x x' : Ctx R St Dat Hnd PD Fr) (c : R) (u : UUID) : Prop :=
  x.live u = none ∧ DischOk c (x'.live u)

instance [DecidableEq R] [DecidableEq Hnd] (x x' : Ctx R St Dat Hnd PD Fr) (c : R) (u : UUID) :
    Decidable (DischargesAt x x' c u) := by unfold DischargesAt; infer_instance

/-- A reference, if any, satisfies `P`. -/
def OptAll (P : R → Prop) : Option R → Prop
  | some c => P c
  | none => True

instance (P : R → Prop) [DecidablePred P] (o : Option R) : Decidable (OptAll P o) := by
  cases o <;> unfold OptAll <;> infer_instance

/-- A handle, if any, discharges only a reference satisfying `P`. -/
def HndAll (P : R → Prop) : Option Hnd → Prop
  | some v => OptAll P (Discharge.discharges v)
  | none => True

instance (P : R → Prop) [DecidablePred P] (o : Option Hnd) : Decidable (HndAll P o) := by
  cases o <;> unfold HndAll <;> infer_instance

/-- Two new handles discharge the same reference. -/
def SameDischarge (x x' : Ctx R St Dat Hnd PD Fr) (u u' : UUID) : Prop :=
  x.live u = none ∧ x.live u' = none ∧
  match x'.live u, x'.live u' with
  | some v, some v' => (Discharge.discharges v).isSome ∧ Discharge.discharges v = Discharge.discharges v'
  | _, _ => False

instance [DecidableEq R] [DecidableEq Hnd] (x x' : Ctx R St Dat Hnd PD Fr) (u u' : UUID) :
    Decidable (SameDischarge x x' u u') := by
  unfold SameDischarge; split <;> infer_instance

/-! ### `ValidT` -/

/-- The per-UUID clauses of `ValidT`. -/
def ValidTAt (x x' : Ctx R St Dat Hnd PD Fr) (u : UUID) : Prop :=
  ((x.live u).isSome → x'.live u = x.live u) ∧
  (x.live u = none → (x'.live u).isSome → x.counter ≤ u ∧ u < x'.counter) ∧
  (x'.pdata u ≠ x.pdata u →
    (x'.pdata u = none ∧ x.live u = none) ∨ ((x'.live u).isSome ∧ x.live u = none)) ∧
  (x.live u = none → HndAll (· ∈ x.held) (x'.live u)) ∧
  (x.live u = none → HndAll (· ∉ x'.held) (x'.live u))

instance [DecidableEq R] [DecidableEq Hnd] [DecidableEq PD] (x x' : Ctx R St Dat Hnd PD Fr) (u : UUID) :
    Decidable (ValidTAt x x' u) := by unfold ValidTAt; infer_instance

/-- `ValidT` between finite contexts, with every quantifier bounded by what the contexts mention. -/
def ValidTF (x x' : FCtx R St Dat Hnd PD Fr) : Prop :=
  x'.ident = x.ident ∧ x.counter ≤ x'.counter ∧ (x.life.IsEnded → x'.toCtx = x.toCtx) ∧
  (x'.life = x.life ∨ (x.life = Life.active ∧ (x'.life = Life.ending .ok ∨ x'.life = Life.ending .failed))) ∧
  (∀ u ∈ x.keys ++ x'.keys, ValidTAt x.toCtx x'.toCtx u) ∧
  (∀ u, u < x'.counter → x.counter ≤ u → (x'.toCtx.live u).isSome) ∧
  (∀ c ∈ x'.held, c ∈ x.held) ∧
  (∀ c ∈ x.held, c ∉ x'.held → ∃ u ∈ x'.keys, DischargesAt x.toCtx x'.toCtx c u) ∧
  (∀ u ∈ x'.keys, ∀ u' ∈ x'.keys, SameDischarge x.toCtx x'.toCtx u u' → u = u')

theorem validTAt_outside {x x' : FCtx R St Dat Hnd PD Fr} {u : UUID} (h : u ∉ x.keys ++ x'.keys) :
    ValidTAt x.toCtx x'.toCtx u := by
  simp only [List.mem_append, not_or] at h
  simp [ValidTAt, HndAll, FCtx.live_none h.1, FCtx.live_none h.2, FCtx.pdata_none h.1, FCtx.pdata_none h.2]

/-- The finite decision is exactly the kernel's `ValidT`. -/
theorem validT_iff (x x' : FCtx R St Dat Hnd PD Fr) : ValidTF x x' ↔ ValidT x.toCtx x'.toCtx := by
  constructor
  · rintro ⟨hi, hc, he, hl, hu, hx, hn, hg, ho⟩
    have at_ : ∀ u, ValidTAt x.toCtx x'.toCtx u := fun u =>
      if m : u ∈ x.keys ++ x'.keys then hu u m else validTAt_outside m
    refine { ident := hi, counter := hc, ended := he, life := hl,
             liveKeep := fun u => (at_ u).1, liveNew := fun u => (at_ u).2.1,
             liveExact := fun u h1 h2 => hx u h2 h1, pdata := fun u => (at_ u).2.2.1,
             heldNew := hn, heldGone := ?_, dischargeHeld := ?_, dischargeDrop := ?_, dischargeOnce := ?_ }
    · intro c hc hc'
      obtain ⟨u, _, hlu, hd⟩ := hg c hc hc'
      cases hv : x'.toCtx.live u with
      | none => rw [hv] at hd; exact hd.elim
      | some v => rw [hv] at hd; exact ⟨u, v, hlu, hv, hd⟩
    · intro u v c hlu hv hd
      have := (at_ u).2.2.2.1 hlu
      rw [hv] at this; simp only [HndAll, OptAll, hd] at this; exact this
    · intro u v c hlu hv hd
      have := (at_ u).2.2.2.2 hlu
      rw [hv] at this; simp only [HndAll, OptAll, hd] at this; exact this
    · intro u u' v v' c hlu hv hd hlu' hv' hd'
      refine ho u (FCtx.mem_keys_of_live (by rw [hv]; rfl)) u' (FCtx.mem_keys_of_live (by rw [hv']; rfl)) ?_
      refine ⟨hlu, hlu', ?_⟩
      simp [hv, hv', hd, hd']
  · intro v
    refine ⟨v.ident, v.counter, v.ended, v.life, ?_, fun u h2 h1 => v.liveExact u h1 h2, v.heldNew, ?_, ?_⟩
    · intro u _
      refine ⟨v.liveKeep u, v.liveNew u, v.pdata u, ?_, ?_⟩
      · intro hlu
        cases hv : x'.toCtx.live u with
        | none => simp [HndAll]
        | some w =>
          cases hd : Discharge.discharges w with
          | none => simp [HndAll, OptAll, hd]
          | some c => simp only [HndAll, OptAll, hd]; exact v.dischargeHeld u w c hlu hv hd
      · intro hlu
        cases hv : x'.toCtx.live u with
        | none => simp [HndAll]
        | some w =>
          cases hd : Discharge.discharges w with
          | none => simp [HndAll, OptAll, hd]
          | some c => simp only [HndAll, OptAll, hd]; exact v.dischargeDrop u w c hlu hv hd
    · intro c hc hc'
      obtain ⟨u, w, hlu, hv, hd⟩ := v.heldGone c hc hc'
      refine ⟨u, FCtx.mem_keys_of_live (by rw [hv]; rfl), hlu, ?_⟩
      rw [hv]; exact hd
    · intro u _ u' _ ⟨hlu, hlu', hm⟩
      cases hv : x'.toCtx.live u with
      | none => rw [hv] at hm; exact hm.elim
      | some w =>
        cases hv' : x'.toCtx.live u' with
        | none => rw [hv, hv'] at hm; exact hm.elim
        | some w' =>
          rw [hv, hv'] at hm
          obtain ⟨hs, heq⟩ := hm
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
          exact v.dischargeOnce u u' w w' c hlu hv hc hlu' hv' (heq ▸ hc)

instance [DecidableEq R] [DecidableEq St] [DecidableEq Dat] [DecidableEq Hnd] [DecidableEq PD] [DecidableEq Fr]
    (x x' : FCtx R St Dat Hnd PD Fr) : Decidable (ValidT x.toCtx x'.toCtx) :=
  have : Decidable (ValidTF x x') := by
    unfold ValidTF
    repeat' (first | (apply instDecidableAnd) | infer_instance)
  decidable_of_iff _ (validT_iff x x')

/-! ### `ValidH` -/

instance [DecidableEq α] (l₁ l₂ : List α) : Decidable (l₁.Sublist l₂) :=
  decidable_of_iff _ List.isSublist_iff_sublist

instance [DecidableEq R] [DecidableEq Pay] (qs q' : Queue R Pay) (e : Event R Pay) : Decidable (Removed qs q' e) := by
  unfold Removed; infer_instance

/-- What a consumed completion leaves for `u`, where `u` was live. -/
def RetireDataAt (q q' : Queue R Pay) (x x' : Ctx R St Dat Hnd PD Fr) (u : UUID) (e : Event R Pay) : Prop :=
  match x.live u with
  | some v => Removed q q' e → e.kind = Kind.completion → e.about = some u →
              x'.pdata u = completionData (R := R) v e.payload
  | none => True

instance [DecidableEq R] [DecidableEq Pay] [DecidableEq PD] (q q' : Queue R Pay) (x x' : Ctx R St Dat Hnd PD Fr)
    (u : UUID) (e : Event R Pay) : Decidable (RetireDataAt q q' x x' u e) := by
  unfold RetireDataAt; split <;> infer_instance

/-- The per-UUID clauses of `ValidH`. -/
def ValidHAt (q q' : Queue R Pay) (x x' : Ctx R St Dat Hnd PD Fr) (u : UUID) : Prop :=
  (x.live u = none → x'.live u = none) ∧
  ((x'.live u).isSome → x'.live u = x.live u) ∧
  ((x.live u).isSome → (x'.live u = none ↔ ∃ e ∈ q, Removed q q' e ∧ e.kind = Kind.completion ∧ e.about = some u)) ∧
  (∀ e ∈ q, RetireDataAt q q' x x' u e) ∧
  (x'.pdata u ≠ x.pdata u → (x.live u).isSome ∧
    ∃ e ∈ q, Removed q q' e ∧ e.about = some u ∧
      (x'.pdata u = some (Observe.obs e.payload) ∨ e.kind = Kind.completion))

instance [DecidableEq R] [DecidableEq Hnd] [DecidableEq PD] [DecidableEq Pay] (q q' : Queue R Pay)
    (x x' : Ctx R St Dat Hnd PD Fr) (u : UUID) : Decidable (ValidHAt q q' x x' u) := by
  unfold ValidHAt; infer_instance

/-- `e` is a control that moves `l` to `l'`. -/
def ControlTo (e : Event R Pay) (l l' : Life) : Prop :=
  match e.kind with
  | .control c => c.apply l = some l'
  | _ => False

instance (e : Event R Pay) (l l' : Life) : Decidable (ControlTo e l l') := by
  unfold ControlTo; cases e.kind <;> infer_instance

/-- `ValidH` between finite contexts. -/
def ValidHF (q : Queue R Pay) (x : FCtx R St Dat Hnd PD Fr) (q' : Queue R Pay) (x' : FCtx R St Dat Hnd PD Fr) : Prop :=
  x'.ident = x.ident ∧ x'.counter = x.counter ∧ (x.life.IsEnded → x'.toCtx = x.toCtx ∧ q' = q) ∧
  (x'.life = x.life ∨ ∃ e ∈ q, Removed q q' e ∧ ControlTo e x.life x'.life) ∧
  (∀ e ∈ q, Removed q q' e → Admissible x.life e.kind) ∧
  ((∀ e ∈ q, ¬ Removed q q' e) → x'.toCtx = x.toCtx) ∧
  (∀ u ∈ x.keys ++ x'.keys, ValidHAt q q' x.toCtx x'.toCtx u) ∧
  (∀ f ∈ x.frames.map (·.1), x'.toCtx.frames f = x.toCtx.frames f) ∧
  (∀ c ∈ x.held, c ∈ x'.held) ∧
  (∀ e ∈ q, Removed q q' e → OptAll (· ∈ x'.held) e.replyTo) ∧
  (∀ c ∈ x'.held, c ∈ x.held ∨ ∃ e ∈ q, Removed q q' e ∧ e.replyTo = some c) ∧
  q'.Sublist q

theorem validHAt_outside {q q' : Queue R Pay} {x x' : FCtx R St Dat Hnd PD Fr} {u : UUID}
    (h : u ∉ x.keys ++ x'.keys) : ValidHAt q q' x.toCtx x'.toCtx u := by
  simp only [List.mem_append, not_or] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [RetireDataAt, FCtx.live_none h.1, FCtx.live_none h.2, FCtx.pdata_none h.1, FCtx.pdata_none h.2]

/-- The finite decision is exactly the kernel's `ValidH`. -/
theorem validH_iff (q : Queue R Pay) (x : FCtx R St Dat Hnd PD Fr) (q' : Queue R Pay) (x' : FCtx R St Dat Hnd PD Fr) :
    ValidHF q x q' x' ↔ ValidH q x.toCtx q' x'.toCtx := by
  constructor
  · rintro ⟨hi, hc, he, hl, ha, hqt, hu, hf, hk, ht, hfr, hq⟩
    have at_ : ∀ u, ValidHAt q q' x.toCtx x'.toCtx u := fun u =>
      if m : u ∈ x.keys ++ x'.keys then hu u m else validHAt_outside m
    refine { ident := hi, counter := hc, ended := he, life := ?_, admissible := ?_, quiet := ?_,
             noEffect := fun u => (at_ u).1, liveKeep := fun u => (at_ u).2.1,
             retire := ?_, retireData := ?_, pdata := ?_,
             frames := ?_, heldKeep := hk, heldTake := ?_, heldFrom := ?_, queue := hq }
    · rcases hl with h | ⟨e, _, hr, hct⟩
      · exact Or.inl h
      · right
        unfold ControlTo at hct
        cases hke : e.kind with
        | control c => rw [hke] at hct; exact ⟨e, c, hr, hke, hct⟩
        | completion => rw [hke] at hct; exact hct.elim
        | message => rw [hke] at hct; exact hct.elim
    · intro e hr; exact ha e hr.1 hr
    · intro hno; exact hqt (fun e _ hr => hno e hr)
    · intro u hlu
      rw [(at_ u).2.2.1 hlu]
      constructor
      · rintro ⟨e, _, hr, hk', ha'⟩; exact ⟨e, hr, hk', ha'⟩
      · rintro ⟨e, hr, hk', ha'⟩; exact ⟨e, hr.1, hr, hk', ha'⟩
    · intro u v e hlu hr hk' ha'
      have := (at_ u).2.2.2.1 e hr.1
      unfold RetireDataAt at this; rw [hlu] at this; exact this hr hk' ha'
    · intro u hch
      obtain ⟨hl', e, _, hr, ha', hd⟩ := (at_ u).2.2.2.2 hch
      exact ⟨hl', e, hr, ha', hd⟩
    · intro f hs
      by_cases m : f ∈ x.frames.map (·.1)
      · exact hf f m
      · rw [FCtx.frames_none m] at hs; simp at hs
    · intro e c hr hcb
      have := ht e hr.1 hr
      unfold OptAll at this; rw [hcb] at this; exact this
    · intro c hc'
      rcases hfr c hc' with h | ⟨e, _, hr, hcb⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, hr, hcb⟩
  · intro v
    refine ⟨v.ident, v.counter, v.ended, ?_, fun e _ hr => v.admissible e hr,
            fun hno => v.quiet (fun e hr => hno e hr.1 hr), ?_, ?_, v.heldKeep, ?_, ?_, v.queue⟩
    · rcases v.life with h | ⟨e, c, hr, hk, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, hr.1, hr, by unfold ControlTo; rw [hk]; exact hc⟩
    · intro u _
      refine ⟨v.noEffect u, v.liveKeep u, ?_, ?_, ?_⟩
      · intro hlu
        rw [v.retire u hlu]
        constructor
        · rintro ⟨e, hr, hk', ha'⟩; exact ⟨e, hr.1, hr, hk', ha'⟩
        · rintro ⟨e, _, hr, hk', ha'⟩; exact ⟨e, hr, hk', ha'⟩
      · intro e _
        unfold RetireDataAt
        split
        · next w hw => exact fun hr hk' ha' => v.retireData u w e hw hr hk' ha'
        · trivial
      · intro hch
        obtain ⟨hl', e, hr, ha', hd⟩ := v.pdata u hch
        exact ⟨hl', e, hr.1, hr, ha', hd⟩
    · intro f m
      apply v.frames f
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
      simp only [FCtx.toCtx, lookup, Option.isSome_map]
      exact List.find?_isSome.mpr ⟨p, hp, by simp⟩
    · intro e _ hr
      unfold OptAll
      cases hcb : e.replyTo with
      | none => trivial
      | some c => exact v.heldTake e c hr hcb
    · intro c hc'
      rcases v.heldFrom c hc' with h | ⟨e, hr, hcb⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, hr.1, hr, hcb⟩

instance [DecidableEq R] [DecidableEq St] [DecidableEq Dat] [DecidableEq Hnd] [DecidableEq PD] [DecidableEq Fr]
    [DecidableEq Pay] (q q' : Queue R Pay) (x x' : FCtx R St Dat Hnd PD Fr) :
    Decidable (ValidH q x.toCtx q' x'.toCtx) :=
  have : Decidable (ValidHF q x q' x') := by
    unfold ValidHF
    repeat' (first | (apply instDecidableAnd) | infer_instance)
  decidable_of_iff _ (validH_iff q x q' x')

/-! ### Engine guards on finite contexts -/

/-- No outstanding execution, decided on what the context mentions. -/
theorem noLive_iff (x : FCtx R St Dat Hnd PD Fr) : (∀ u ∈ x.keys, x.toCtx.live u = none) ↔ NoLive x.toCtx := by
  constructor
  · intro h u
    by_cases m : u ∈ x.keys
    · exact h u m
    · exact FCtx.live_none m
  · intro h u _; exact h u

instance (x : FCtx R St Dat Hnd PD Fr) : Decidable (NoLive x.toCtx) :=
  decidable_of_iff _ (noLive_iff x)

end Decide

end Entelia
