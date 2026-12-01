module

/-
  How each primitive moves interaction resources: for every primitive, the locations (`At`) and live EffectRefs
  (`Live`) of the new state in terms of the old. Rule proofs compose these.
-/
public import Entelia.Model.Invariant

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Entelia.Model

variable {V : Type} {σ : Sys V}

/-! ### Counters and the ghost record -/

@[simp] theorem At_tick (p : Principal) (u : IxId) (L : Loc) : At (σ.tick p) u L ↔ At σ u L := by
  cases L <;> rfl

@[simp] theorem At_tickE (u : IxId) (L : Loc) : At σ.tickE u L ↔ At σ u L := by
  cases L <;> rfl

theorem At_markFin (v u : IxId) (L : Loc) : At (σ.markFin v) u L ↔ At σ u L ∨ (L = .fin ∧ u = v) := by
  cases L <;> simp [At]

@[simp] theorem Live_tick (p : Principal) (u : IxId) : Live (σ.tick p) u ↔ Live σ u := Iff.rfl
@[simp] theorem Live_tickE (u : IxId) : Live σ.tickE u ↔ Live σ u := Iff.rfl
@[simp] theorem Live_markFin (v u : IxId) : Live (σ.markFin v) u ↔ Live σ u := Iff.rfl

theorem Born_tick (p : Principal) (u : IxId) : Born (σ.tick p) u ↔ Born σ u ∨ u = σ.fresh p := by
  unfold Born Sys.fresh
  simp only [Sys.ctr_tick, upd]
  obtain ⟨o, n⟩ := u
  simp only
  by_cases h : o = p
  · subst h; simp; omega
  · simp [h]

@[simp] theorem Born_tickE (u : IxId) : Born σ.tickE u ↔ Born σ u := Iff.rfl
@[simp] theorem Born_markFin (v u : IxId) : Born (σ.markFin v) u ↔ Born σ u := Iff.rfl
@[simp] theorem Born_modBox (p : Principal) (f : Box V → Box V) (u : IxId) :
    Born (σ.modBox p f) u ↔ Born σ u := by unfold Born; simp

theorem fresh_unborn (p : Principal) : ¬ Born σ (σ.fresh p) := by unfold Born Sys.fresh; simp

/-! ### Queues -/

theorem At_enq (t : Principal) (e : Event V) (u : IxId) (L : Loc) :
    At (σ.enq t e) u L ↔ At σ u L ∨ ((σ.box t).isSome ∧
      ((L = .queued t e.id ∧ e.ref = some u) ∨ (L = .comp ∧ u.owner = t ∧ e.id = .comp u))) := by
  cases L with
  | pin q => simp only [At, Sys.enq_eq, Sys.box_modBox]; by_cases h : q = t <;> cases hb : σ.box t <;> simp_all
  | own x => simp [At, Sys.enq_eq]
  | queued q i =>
    simp only [At, Sys.enq_eq, Sys.box_modBox]
    by_cases h : q = t
    · subst h; cases hb : σ.box q <;> simp <;> grind
    · simp [h]
  | comp =>
    simp only [At, Sys.enq_eq, Sys.box_modBox]
    by_cases h : u.owner = t
    · subst h; cases hb : σ.box u.owner <;> simp <;> grind
    · simp [h]
  | ready => simp only [At, Sys.enq_eq, Sys.box_modBox]; by_cases h : u.owner = t <;> cases hb : σ.box t <;> simp_all
  | fin => simp [At, Sys.enq_eq]

theorem Live_enq (t : Principal) (e : Event V) (u : IxId) : Live (σ.enq t e) u ↔ Live σ u := by
  simp only [Live, Sys.enq_eq, Sys.box_modBox]
  by_cases h : u.owner = t <;> cases hb : σ.box t <;> simp_all

/-! ### Requested interactions (`P_out`) -/

theorem At_addOut (p : Principal) (w : IxId) (s : EStat V) (u : IxId) (L : Loc) :
    At (σ.addOut p w s) u L ↔ At σ u L ∨
      ((σ.box p).isSome ∧ L = .ready ∧ u = w ∧ u.owner = p ∧ s.isReady = true) := by
  cases L with
  | pin q => simp only [At, Sys.addOut_eq, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all
  | own x => simp [At, Sys.addOut_eq]
  | queued q i =>
    simp only [At, Sys.addOut_eq, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all
  | comp =>
    simp only [At, Sys.addOut_eq, Sys.box_modBox]; by_cases h : u.owner = p <;> cases hb : σ.box p <;> simp_all
  | ready =>
    simp only [At, Sys.addOut_eq, Sys.box_modBox]
    by_cases h : u.owner = p
    · subst h; cases hb : σ.box u.owner <;> cases s <;> simp [EStat.isReady] <;> grind
    · simp [h]
  | fin => simp [At, Sys.addOut_eq]

theorem Live_addOut (p : Principal) (w : IxId) (s : EStat V) (u : IxId) :
    Live (σ.addOut p w s) u ↔ Live σ u ∨ ((σ.box p).isSome ∧ u = w ∧ u.owner = p ∧ s.isLive = true) := by
  simp only [Live, Sys.addOut_eq, Sys.box_modBox]
  by_cases h : u.owner = p
  · subst h; cases hb : σ.box u.owner <;> cases s <;> simp [EStat.isLive] <;> grind
  · simp [h]

/-! ### Basic consequences of the invariant -/

theorem Inv.unborn (h : Inv σ) {u : IxId} (hu : ¬ Born σ u) (L : Loc) : ¬ At σ u L :=
  fun hL => hu (h.cons.born u L hL)

theorem Inv.unborn_live (h : Inv σ) {u : IxId} (hu : ¬ Born σ u) : ¬ Live σ u := by
  intro hl
  obtain ⟨L, hL, -⟩ := (h.cons.live u).mp hl
  exact h.unborn hu L hL

/-- Every EffectRef names a created interaction. -/
theorem Inv.pout_born (h : Inv σ) {p : Principal} {b : Box V} (hb : σ.box p = some b) {x : IxId × EStat V}
    (hx : x ∈ b.pout) : Born σ x.1 := by
  have ho := (h.wf p b hb).owner x hx
  obtain ⟨w, s⟩ := x
  simp only at ho ⊢
  cases s with
  | live d =>
    obtain ⟨L, hL, -⟩ := (h.cons.live w).mp ⟨b, d, by rw [ho]; exact hb, hx⟩
    exact h.cons.born w L hL
  | ready o v => exact h.cons.born w .ready ⟨b, o, v, by rw [ho]; exact hb, hx⟩

/-! ### Conservation under a step that moves a known set of interactions -/

/-- If a step gives every interaction of `C` an explicit new location `nl`, and leaves every other interaction where it
    was, conservation carries over. -/
theorem Conserved.change {σ' : Sys V} (h : Conserved σ) (C : IxId → Prop) (nl : IxId → Loc)
    (hb : ∀ w, Born σ' w ↔ Born σ w ∨ C w)
    (hc : ∀ w, C w → ∀ L, At σ' w L ↔ L = nl w)
    (hcl : ∀ w, C w → (Live σ' w ↔ (nl w).Open))
    (hs : ∀ w, ¬ C w → ∀ L, At σ' w L ↔ At σ w L)
    (hsl : ∀ w, ¬ C w → (Live σ' w ↔ Live σ w)) :
    Conserved σ' where
  ex := by
    intro w hw
    by_cases hC : C w
    · exact ⟨nl w, (hc w hC _).mpr rfl⟩
    · rcases (hb w).mp hw with hw | hw
      · obtain ⟨L, hL⟩ := h.ex w hw; exact ⟨L, (hs w hC L).mpr hL⟩
      · exact absurd hw hC
  uniq := by
    intro w L L' hL hL'
    by_cases hC : C w
    · rw [(hc w hC L).mp hL, (hc w hC L').mp hL']
    · exact h.uniq w L L' ((hs w hC L).mp hL) ((hs w hC L').mp hL')
  born := by
    intro w L hL
    by_cases hC : C w
    · exact (hb w).mpr (Or.inr hC)
    · exact (hb w).mpr (Or.inl (h.born w L ((hs w hC L).mp hL)))
  live := by
    intro w
    by_cases hC : C w
    · rw [hcl w hC]
      exact ⟨fun ho => ⟨nl w, (hc w hC _).mpr rfl, ho⟩, fun ⟨L, hL, ho⟩ => by rw [(hc w hC L).mp hL] at ho; exact ho⟩
    · rw [hsl w hC, h.live w]
      exact ⟨fun ⟨L, hL, ho⟩ => ⟨L, (hs w hC L).mpr hL, ho⟩, fun ⟨L, hL, ho⟩ => ⟨L, (hs w hC L).mp hL, ho⟩⟩

/-- If a step moves no interaction, conservation carries over. -/
theorem Conserved.same {σ' : Sys V} (h : Conserved σ) (hb : ∀ w, Born σ' w ↔ Born σ w)
    (hs : ∀ w L, At σ' w L ↔ At σ w L) (hsl : ∀ w, Live σ' w ↔ Live σ w) : Conserved σ' :=
  h.change (fun _ => False) (fun _ => .fin) (fun w => by simp [hb w]) (fun _ h => h.elim) (fun _ h => h.elim)
    (fun w _ => hs w) (fun w _ => hsl w)

/-! ### Box edits used by the rules -/

theorem Sys.modBox_comp (σ : Sys V) (p : Principal) (f g : Box V → Box V) :
    σ.modBox p (g ∘ f) = (σ.modBox p f).modBox p g := by
  unfold Sys.modBox
  cases h : σ.node p with
  | none => simp [h]
  | some nd =>
    simp only [upd_same, Function.comp]
    congr 1; funext q; by_cases e : q = p <;> simp [upd, e]

/-- Remove the event with `e`'s identity from `p`'s queue. -/
def takeF (e : Event V) (b : Box V) : Box V := { b with inbox := b.take e }
def pinAddF (l : List IxId) (b : Box V) : Box V := { b with pin := b.pin ++ l }
def pinEraseF (u : IxId) (b : Box V) : Box V := { b with pin := b.pin.erase u }
def poutSetF (u : IxId) (s : EStat V) (b : Box V) : Box V :=
  { b with pout := b.pout.map (fun x => if x.1 = u then (u, s) else x) }
def poutDropF (u : IxId) (b : Box V) : Box V := { b with pout := b.pout.filter (fun x => x.1 != u) }

theorem pair_unique {l : List (IxId × EStat V)} (hn : (l.map (·.1)).Nodup) {u : IxId} {a c : EStat V}
    (ha : (u, a) ∈ l) (hc : (u, c) ∈ l) : a = c := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hc with hc | hc
    · rw [← ha] at hc; cases hc; rfl
    · exfalso; exact hn.1 ⟨(u, c), hc, by rw [← ha]⟩
    · exfalso; exact hn.1 ⟨(u, a), ha, by rw [← hc]⟩
    · exact ih hn.2 ha hc

theorem mem_poutSet {b : Box V} {u w : IxId} {s t : EStat V} :
    (w, t) ∈ (poutSetF u s b).pout ↔ (w ≠ u ∧ (w, t) ∈ b.pout) ∨ (w = u ∧ t = s ∧ ∃ t0, (u, t0) ∈ b.pout) := by
  simp only [poutSetF, List.mem_map]
  constructor
  · rintro ⟨⟨a, c⟩, hm, he⟩
    by_cases ha : a = u
    · simp only [ha, if_true, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inr ⟨rfl, rfl, c, ha ▸ hm⟩
    · simp only [ha, if_false, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inl ⟨ha, hm⟩
  · rintro (⟨hw, hm⟩ | ⟨rfl, rfl, t0, hm⟩)
    · exact ⟨(w, t), hm, by simp [hw]⟩
    · exact ⟨(w, t0), hm, by simp⟩

theorem At_take (p : Principal) (e : Event V) (w : IxId) (L : Loc) :
    At (σ.modBox p (takeF e)) w L ↔
      At σ w L ∧ ¬ (L = .queued p e.id) ∧ ¬ (L = .comp ∧ w.owner = p ∧ e.id = .comp w) := by
  cases L with
  | pin q => simp only [At, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all [takeF]
  | own x => simp [At, takeF]
  | queued q i =>
    simp only [At, Sys.box_modBox]
    by_cases h : q = p
    · subst h; cases hb : σ.box q <;> simp [takeF, Box.take] <;> grind
    · simp [h]
  | comp =>
    simp only [At, Sys.box_modBox]
    by_cases h : w.owner = p
    · subst h; cases hb : σ.box w.owner <;> simp [takeF, Box.take] <;> grind
    · simp [h]
  | ready => simp only [At, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [takeF]
  | fin => simp [At, takeF]

theorem Live_take (p : Principal) (e : Event V) (w : IxId) : Live (σ.modBox p (takeF e)) w ↔ Live σ w := by
  simp only [Live, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [takeF]

/-! ### Stripping an EventRef from queued events (withdraw, M21) -/


@[simp] theorem stripE_id (u : IxId) (e : Event V) : (stripE u e).id = e.id := by unfold stripE; split <;> rfl
@[simp] theorem stripE_kind (u : IxId) (e : Event V) : (stripE u e).kind = e.kind := by unfold stripE; split <;> rfl
@[simp] theorem stripE_body (u : IxId) (e : Event V) : (stripE u e).body = e.body := by unfold stripE; split <;> rfl
@[simp] theorem stripE_about (u : IxId) (e : Event V) : (stripE u e).about = e.about := by
  unfold stripE; split <;> rfl
theorem stripE_ref (u w : IxId) (e : Event V) : (stripE u e).ref = some w ↔ e.ref = some w ∧ w ≠ u := by
  unfold stripE
  by_cases h : e.ref = some u
  · rw [if_pos h]; simp only [reduceCtorEq, false_iff, not_and]
    intro h1 h2; rw [h1] at h; exact h2 (Option.some.inj h)
  · rw [if_neg h]
    exact ⟨fun h1 => ⟨h1, fun e' => h (e' ▸ h1)⟩, fun h1 => h1.1⟩
theorem stripE_ref_none (u : IxId) (e : Event V) (h : e.ref = none) : stripE u e = e := by
  unfold stripE; rw [h]; simp

theorem At_stripF (q : Principal) (u w : IxId) (L : Loc) :
    At (σ.modBox q (stripF u)) w L ↔ At σ w L ∧ ¬ (w = u ∧ ∃ i, L = .queued q i) := by
  cases L with
  | pin p => simp only [At, Sys.box_modBox]; by_cases h : p = q <;> cases hb : σ.box q <;> simp_all [stripF]
  | own x => simp [At, stripF]
  | queued p i =>
    simp only [At, Sys.box_modBox]
    by_cases h : p = q
    · subst h
      rw [if_pos rfl]
      cases hb : σ.box p with
      | none => simp
      | some b =>
        simp only [Option.map_some]
        constructor
        · rintro ⟨b', hb', e', he', hi, hr⟩
          cases hb'
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
          rw [stripE_ref] at hr; rw [stripE_id] at hi
          exact ⟨⟨b, rfl, e, he, hi, hr.1⟩, fun ⟨h1, _⟩ => hr.2 h1⟩
        · rintro ⟨⟨b', hb', e, he, hi, hr⟩, hn⟩
          cases hb'
          exact ⟨_, rfl, stripE u e, List.mem_map.mpr ⟨e, he, rfl⟩, by rw [stripE_id]; exact hi,
            (stripE_ref u w e).mpr ⟨hr, fun e' => hn ⟨e', i, rfl⟩⟩⟩
    · simp [h]
  | comp =>
    simp only [At, Sys.box_modBox]
    by_cases h : w.owner = q
    · subst h; cases hb : σ.box w.owner <;> simp [stripF]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hi⟩ => ⟨a, ha, by simpa using hi⟩,
        fun ⟨a, ha, hi⟩ => ⟨_, ⟨a, ha, rfl⟩, by simpa using hi⟩⟩
    · simp [h]
  | ready => simp only [At, Sys.box_modBox]; by_cases h : w.owner = q <;> cases hb : σ.box q <;> simp_all [stripF]
  | fin => simp [At, stripF]

theorem Live_stripF (q : Principal) (u w : IxId) : Live (σ.modBox q (stripF u)) w ↔ Live σ w := by
  simp only [Live, Sys.box_modBox]; by_cases h : w.owner = q <;> cases hb : σ.box q <;> simp_all [stripF]

theorem At_pinAdd (p : Principal) (l : List IxId) (w : IxId) (L : Loc) :
    At (σ.modBox p (pinAddF l)) w L ↔ At σ w L ∨ ((σ.box p).isSome ∧ L = .pin p ∧ w ∈ l) := by
  cases L with
  | pin q =>
    simp only [At, Sys.box_modBox]
    by_cases h : q = p
    · subst h; cases hb : σ.box q <;> simp [pinAddF] <;> grind
    · simp [h]
  | own x => simp [At, pinAddF]
  | queued q i => simp only [At, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all [pinAddF]
  | comp => simp only [At, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [pinAddF]
  | ready => simp only [At, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [pinAddF]
  | fin => simp [At, pinAddF]

theorem Live_pinAdd (p : Principal) (l : List IxId) (w : IxId) : Live (σ.modBox p (pinAddF l)) w ↔ Live σ w := by
  simp only [Live, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [pinAddF]

theorem At_pinErase (p : Principal) (u : IxId) (hnd : ∀ b, σ.box p = some b → b.pin.Nodup) (w : IxId) (L : Loc) :
    At (σ.modBox p (pinEraseF u)) w L ↔ At σ w L ∧ ¬ (L = .pin p ∧ w = u) := by
  cases L with
  | pin q =>
    simp only [At, Sys.box_modBox]
    by_cases h : q = p
    · subst h; cases hb : σ.box q with
      | none => simp
      | some b => simp [pinEraseF, (hnd b hb).mem_erase_iff, and_comm]
    · simp [h]
  | own x => simp [At, pinEraseF]
  | queued q i => simp only [At, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all [pinEraseF]
  | comp => simp only [At, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [pinEraseF]
  | ready => simp only [At, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [pinEraseF]
  | fin => simp [At, pinEraseF]

theorem Live_pinErase (p : Principal) (u w : IxId) : Live (σ.modBox p (pinEraseF u)) w ↔ Live σ w := by
  simp only [Live, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [pinEraseF]

/-- Setting the status of a live EffectRef. -/
theorem At_poutSet (p : Principal) (u : IxId) (s : EStat V) (hp : u.owner = p)
    (hnd : ∀ b, σ.box p = some b → (b.pout.map (·.1)).Nodup) (hu : Live σ u) (w : IxId) (L : Loc) :
    At (σ.modBox p (poutSetF u s)) w L ↔
      (At σ w L ∧ ¬ (w = u ∧ L = .ready)) ∨ (w = u ∧ L = .ready ∧ s.isReady = true) := by
  obtain ⟨b0, d0, hb0, hx0⟩ := hu
  rw [hp] at hb0
  have hn := hnd b0 hb0
  cases L with
  | pin q => simp only [At, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all [poutSetF]
  | own x => simp [At, poutSetF]
  | queued q i => simp only [At, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all [poutSetF]
  | comp => simp only [At, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [poutSetF]
  | ready =>
    simp only [At, Sys.box_modBox]
    by_cases h : w.owner = p
    · rw [if_pos h, h, hb0]
      simp only [Option.map_some, Option.some.injEq, exists_eq_left', mem_poutSet]
      have hno : ∀ o v, (u, EStat.ready o v) ∉ b0.pout := fun o v hm => by
        have := pair_unique hn hx0 hm; cases this
      cases s with
      | live d => simp [EStat.isReady, mem_poutSet]; grind
      | ready o v => simp [EStat.isReady, mem_poutSet]; grind
    · rw [if_neg h]
      have : w ≠ u := fun e => h (e ▸ hp)
      simp [this]
  | fin => simp [At, poutSetF]

theorem Live_poutSet (p : Principal) (u : IxId) (s : EStat V) (hp : u.owner = p) (hu : Live σ u) (w : IxId) :
    Live (σ.modBox p (poutSetF u s)) w ↔ (Live σ w ∧ w ≠ u) ∨ (w = u ∧ s.isLive = true) := by
  obtain ⟨b0, d0, hb0, hx0⟩ := hu
  rw [hp] at hb0
  simp only [Live, Sys.box_modBox]
  by_cases h : w.owner = p
  · rw [if_pos h, h, hb0]
    simp only [Option.map_some, Option.some.injEq, exists_eq_left', mem_poutSet]
    cases s with
    | live d => simp [EStat.isLive, mem_poutSet]; grind
    | ready o v => simp [EStat.isLive, mem_poutSet]; grind
  · rw [if_neg h]
    have : w ≠ u := fun e => h (e ▸ hp)
    simp [this]

theorem At_poutDrop (p : Principal) (u : IxId) (w : IxId) (L : Loc) :
    At (σ.modBox p (poutDropF u)) w L ↔ At σ w L ∧ ¬ (w = u ∧ L = .ready ∧ w.owner = p) := by
  cases L with
  | pin q => simp only [At, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all [poutDropF]
  | own x => simp [At, poutDropF]
  | queued q i => simp only [At, Sys.box_modBox]; by_cases h : q = p <;> cases hb : σ.box p <;> simp_all [poutDropF]
  | comp => simp only [At, Sys.box_modBox]; by_cases h : w.owner = p <;> cases hb : σ.box p <;> simp_all [poutDropF]
  | ready =>
    simp only [At, Sys.box_modBox]
    by_cases h : w.owner = p
    · subst h; cases hb : σ.box w.owner <;> simp [poutDropF] <;> grind
    · simp [h]
  | fin => simp [At, poutDropF]

theorem Live_poutDrop (p : Principal) (u w : IxId) :
    Live (σ.modBox p (poutDropF u)) w ↔ Live σ w ∧ ¬ (w = u ∧ w.owner = p) := by
  simp only [Live, Sys.box_modBox]
  by_cases h : w.owner = p
  · subst h; cases hb : σ.box w.owner <;> simp [poutDropF] <;> grind
  · simp [h]

end Entelia.Model
