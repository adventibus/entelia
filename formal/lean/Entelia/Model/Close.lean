module

/-
  KILL and a worker's final end (core.md §6): closing an execution subtree preserves the invariant. The subtree's
  executions end and empty; the EventRefs they held resolve (their owners outside receive completions); the
  interactions they requested finish, and those requests' EventRefs are revoked everywhere.
-/
public import Entelia.Model.Preserve

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Entelia.Model

variable {V : Type} {σ : Sys V}

/-! ## The closed state -/

theorem close_box (σ : Sys V) (b : ExecId) (o : Outcome) (p : Principal) :
    (σ.closeSubtree b o vb).box p =
      if σ.pSub b p then (σ.box p).map (fun _ => Box.empty) else (σ.box p).map (σ.fixBox b o vb) := by
  unfold Sys.closeSubtree Sys.box
  simp only
  cases hn : σ.node p with
  | none => simp
  | some nd =>
    simp only [Option.map_some]
    cases p with
    | user n => simp [Sys.closeNode, Sys.pSub]
    | exec x =>
      cases hx : nd.x with
      | none =>
        have : σ.inSub b x = false := by simp [Sys.inSub, Sys.xi, hn, hx]
        simp [Sys.closeNode, Sys.pSub, hx, this]
      | some i =>
        simp only [Sys.closeNode, Sys.pSub, hx]
        split <;> simp_all

theorem close_xi (σ : Sys V) (b : ExecId) (o : Outcome) (x : ExecId) :
    (σ.closeSubtree b o vb).xi x = (σ.xi x).map (fun i =>
      if σ.inSub b x then { i with life := .ended (if x = b then o else .cancelled), holdsOwn := false } else i) := by
  unfold Sys.closeSubtree Sys.xi
  simp only
  cases hn : σ.node (.exec x) with
  | none => simp
  | some nd =>
    simp only [Option.map_some, Option.bind_some]
    cases hx : nd.x with
    | none => simp [Sys.closeNode, hx]
    | some i =>
      simp only [Sys.closeNode, hx]
      split <;> simp

@[simp] theorem close_ctr (σ : Sys V) (b : ExecId) (o : Outcome) : (σ.closeSubtree b o vb).ctr = σ.ctr := rfl
@[simp] theorem close_evN (σ : Sys V) (b : ExecId) (o : Outcome) : (σ.closeSubtree b o vb).evN = σ.evN := rfl
@[simp] theorem close_fin (σ : Sys V) (b : ExecId) (o : Outcome) :
    (σ.closeSubtree b o vb).fin = σ.fin ++ σ.outSub b := rfl
@[simp] theorem close_execs (σ : Sys V) (b : ExecId) (o : Outcome) : (σ.closeSubtree b o vb).execs = σ.execs := rfl

theorem close_node_isSome (σ : Sys V) (b : ExecId) (o : Outcome) (p : Principal) :
    ((σ.closeSubtree b o vb).node p).isSome = (σ.node p).isSome := by
  unfold Sys.closeSubtree; simp

/-! ## Membership in the subtree's resources -/

theorem mem_sub {b x : ExecId} : x ∈ σ.sub b ↔ x ∈ σ.execs ∧ σ.inSub b x = true := by
  simp [Sys.sub]

theorem mem_outSub {b : ExecId} {u : IxId} :
    u ∈ σ.outSub b ↔ ∃ x, x ∈ σ.sub b ∧ ∃ nd, σ.node (.exec x) = some nd ∧ u ∈ nd.box.pout.map (·.1) := by
  unfold Sys.outSub
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hu⟩
    cases hn : σ.node (.exec x) with
    | none => rw [hn] at hu; cases hu
    | some nd => rw [hn] at hu; exact ⟨x, hx, nd, hn, hu⟩
  · rintro ⟨x, hx, nd, hn, hu⟩
    exact ⟨x, hx, by rw [hn]; exact hu⟩

theorem mem_heldSub {b : ExecId} {u : IxId} :
    u ∈ σ.heldSub b ↔ ∃ x, x ∈ σ.sub b ∧ ∃ nd, σ.node (.exec x) = some nd ∧ u ∈ Sys.heldBy nd x := by
  unfold Sys.heldSub
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hu⟩
    cases hn : σ.node (.exec x) with
    | none => rw [hn] at hu; cases hu
    | some nd => rw [hn] at hu; exact ⟨x, hx, nd, hn, hu⟩
  · rintro ⟨x, hx, nd, hn, hu⟩
    exact ⟨x, hx, by rw [hn]; exact hu⟩

/-- With the invariant: the subtree requested `u` exactly when `u`'s owner is in the subtree and `u` has an
    EffectRef. -/
theorem Inv.outSub_iff (h : Inv σ) {b : ExecId} {u : IxId} :
    u ∈ σ.outSub b ↔ σ.pSub b u.owner = true ∧ (Live σ u ∨ At σ u .ready) := by
  rw [mem_outSub]
  constructor
  · rintro ⟨x, hx, nd, hn, hu⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
    have ho := (h.wf _ _ hb).owner y hy
    refine ⟨by rw [ho]; exact (mem_sub.mp hx).2, ?_⟩
    obtain ⟨w, st⟩ := y
    simp only at ho ⊢
    cases st with
    | live d => exact Or.inl ⟨nd.box, d, by rw [ho]; exact hb, hy⟩
    | ready o v => exact Or.inr ⟨nd.box, o, v, by rw [ho]; exact hb, hy⟩
  · rintro ⟨hs, hl⟩
    cases ho : u.owner with
    | user n => rw [ho] at hs; simp [Sys.pSub] at hs
    | exec x =>
      rw [ho] at hs
      simp only [Sys.pSub] at hs
      have hb : ∃ bx s, σ.box (.exec x) = some bx ∧ (u, s) ∈ bx.pout := by
        rcases hl with ⟨bx, d, hb, hx⟩ | ⟨bx, o', v, hb, hx⟩
        · rw [ho] at hb; exact ⟨bx, _, hb, hx⟩
        · rw [ho] at hb; exact ⟨bx, _, hb, hx⟩
      obtain ⟨bx, s, hb, hx⟩ := hb
      unfold Sys.box at hb
      obtain ⟨nd, hn, rfl⟩ := Option.map_eq_some_iff.mp hb
      refine ⟨x, mem_sub.mpr ⟨(h.shape.exec x nd hn).2.2.2, hs⟩, nd, hn, List.mem_map.mpr ⟨_, hx, rfl⟩⟩

/-- With the invariant: the subtree holds `u` exactly when `u` is located in one of its executions. -/
theorem Inv.heldSub_iff (h : Inv σ) {b : ExecId} {u : IxId} :
    u ∈ σ.heldSub b ↔ ∃ x, σ.inSub b x = true ∧
      (At σ u (.own x) ∨ At σ u (.pin (.exec x)) ∨ ∃ i, At σ u (.queued (.exec x) i)) := by
  rw [mem_heldSub]
  constructor
  · rintro ⟨x, hx, nd, hn, hu⟩
    have hs := (mem_sub.mp hx).2
    have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
    refine ⟨x, hs, ?_⟩
    unfold Sys.heldBy at hu
    rcases List.mem_append.mp hu with hu | hu
    · rcases List.mem_append.mp hu with hu | hu
      · split at hu
        · next ho =>
          simp at hu; subst hu
          cases hx' : nd.x with
          | none => rw [hx'] at ho; simp at ho
          | some i => rw [hx'] at ho; simp at ho; exact Or.inl ⟨i, by simp [Sys.xi, hn, hx'], ho, rfl⟩
        · cases hu
      · exact Or.inr (Or.inl ⟨nd.box, hb, hu⟩)
    · obtain ⟨e, he, hr⟩ := List.mem_filterMap.mp hu
      exact Or.inr (Or.inr ⟨e.id, nd.box, hb, e, he, rfl, hr⟩)
  · rintro ⟨x, hs, hl⟩
    have hxn : ∃ nd, σ.node (.exec x) = some nd := by
      simp only [Sys.inSub, Sys.xi] at hs
      cases hn : σ.node (.exec x) with
      | none => rw [hn] at hs; simp at hs
      | some nd => exact ⟨nd, rfl⟩
    obtain ⟨nd, hn⟩ := hxn
    have hb : σ.box (.exec x) = some nd.box := by simp [Sys.box, hn]
    refine ⟨x, mem_sub.mpr ⟨(h.shape.exec x nd hn).2.2.2, hs⟩, nd, hn, ?_⟩
    unfold Sys.heldBy
    rcases hl with ⟨i, hi, ho, rfl⟩ | ⟨bx, hbx, hu⟩ | ⟨j, bx, hbx, e, he, hid, hr⟩
    · simp [Sys.xi, hn] at hi
      apply List.mem_append_left; apply List.mem_append_left
      rw [hi]; simp [ho]
    · rw [hb] at hbx; cases hbx; exact List.mem_append_left _ (List.mem_append_right _ hu)
    · rw [hb] at hbx; cases hbx; exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨e, he, hr⟩)

/-- An open execution whose requester is closed is closed too: the subtree is closed under children. -/
theorem Inv.own_inSub (h : Inv σ) {b y : ExecId} {u : IxId} (hu : At σ u (.own y))
    (hs : σ.pSub b u.owner = true) : σ.inSub b y = true := by
  obtain ⟨i, hi, ho, rfl⟩ := hu
  rw [ExecId.creation_owner] at hs
  unfold ExecId.parent at hs
  split at hs
  · simp [Sys.pSub] at hs
  · simp only [Sys.pSub, Sys.inSub, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨hu', hp⟩, -⟩ := hs
    have hend : i.life.isEnded = false := by
      cases he : i.life.isEnded with
      | false => rfl
      | true =>
        unfold Sys.xi at hi
        cases hn : σ.node (.exec y) with
        | none => rw [hn] at hi; cases hi
        | some nd =>
          rw [hn] at hi; simp only [Option.bind_some] at hi
          have := (h.shape.ended y nd i hn hi he).2
          rw [this] at ho; cases ho
    simp only [Sys.inSub, Bool.and_eq_true, beq_iff_eq, hi, hend]
    refine ⟨⟨hu', ?_⟩, by simp⟩
    rw [List.isPrefixOf_iff_prefix] at hp ⊢
    exact hp.trans (List.dropLast_prefix _)

theorem strip_id (l : List IxId) (e : Event V) :
    (if (e.ref.map (fun u => l.contains u)).getD false then { e with ref := none } else e).id = e.id := by
  split <;> rfl

theorem strip_ref (l : List IxId) (e : Event V) (u : IxId) :
    (if (e.ref.map (fun u => l.contains u)).getD false then { e with ref := none } else e).ref = some u ↔
      e.ref = some u ∧ u ∉ l := by
  cases hr : e.ref with
  | none => simp [hr]
  | some w =>
    by_cases hw : w ∈ l
    · simp [hw]; intro e; subst e; exact hw
    · simp [hw, hr]; intro e; subst e; exact hw

theorem fixBox_queued {b : ExecId} {o : Outcome} {bx : Box V} {i : EvId} {u : IxId} :
    (∃ e ∈ (σ.fixBox b o vb bx).inbox, e.id = i ∧ e.ref = some u) ↔
      (∃ e ∈ bx.inbox, e.id = i ∧ e.ref = some u) ∧ u ∉ σ.outSub b := by
  unfold Sys.fixBox
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro ⟨e', (⟨e, he, rfl⟩ | ⟨x, -, rfl⟩), hid, hr⟩
    · rw [strip_id] at hid; rw [strip_ref] at hr
      exact ⟨⟨e, he, hid, hr.1⟩, hr.2⟩
    · simp [compEv] at hr
  · rintro ⟨⟨e, he, hid, hr⟩, hno⟩
    exact ⟨_, Or.inl ⟨e, he, rfl⟩, by rw [strip_id]; exact hid, by rw [strip_ref]; exact ⟨hr, hno⟩⟩

theorem fixBox_comp {b : ExecId} {o : Outcome} {bx : Box V} {u : IxId} :
    (∃ e ∈ (σ.fixBox b o vb bx).inbox, e.id = .comp u) ↔
      (∃ e ∈ bx.inbox, e.id = .comp u) ∨ ((∃ d, (u, EStat.live d) ∈ bx.pout) ∧ u ∈ σ.heldSub b) := by
  unfold Sys.fixBox
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e', (⟨e, he, rfl⟩ | ⟨x, ⟨hx, hc⟩, rfl⟩), hid⟩
    · left; refine ⟨e, he, ?_⟩; rw [strip_id] at hid; exact hid
    · right
      simp [compEv] at hid; subst hid
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      obtain ⟨hl, hm⟩ := hc
      obtain ⟨w, st⟩ := x
      cases st with
      | live d => exact ⟨⟨d, hx⟩, hm⟩
      | ready _ _ => simp [EStat.isLive] at hl
  · rintro (⟨e, he, hid⟩ | ⟨⟨d, hx⟩, hm⟩)
    · exact ⟨_, Or.inl ⟨e, he, rfl⟩, by rw [strip_id]; exact hid⟩
    · refine ⟨_, Or.inr ⟨(u, .live d), ⟨hx, by simp [EStat.isLive, hm]⟩, rfl⟩, rfl⟩

/-! ## Locations in the closed state -/

theorem At_close (b : ExecId) (o : Outcome) (u : IxId) (L : Loc) :
    At (σ.closeSubtree b o vb) u L ↔
      match L with
      | .pin q => σ.pSub b q = false ∧ At σ u (.pin q) ∧ u ∉ σ.outSub b
      | .own y => σ.inSub b y = false ∧ At σ u (.own y)
      | .queued q i => σ.pSub b q = false ∧ At σ u (.queued q i) ∧ u ∉ σ.outSub b
      | .comp => σ.pSub b u.owner = false ∧ (At σ u .comp ∨ (Live σ u ∧ u ∈ σ.heldSub b))
      | .ready => σ.pSub b u.owner = false ∧ At σ u .ready
      | .fin => u ∈ σ.fin ∨ u ∈ σ.outSub b := by
  cases L with
  | pin q =>
    simp only [At, close_box]
    split
    · next hs => simp [Box.empty, hs]
    · next hs =>
      simp only [hs, true_and]
      cases hb : σ.box q with
      | none => simp
      | some bx => simp [Sys.fixBox, and_comm]
  | own y =>
    simp only [At, close_xi]
    cases hx : σ.xi y with
    | none => simp
    | some i => by_cases hs : σ.inSub b y <;> simp [hs]
  | queued q i =>
    simp only [At, close_box]
    split
    · next hs => simp [Box.empty, hs]
    · next hs =>
      simp only [hs, true_and]
      cases hb : σ.box q with
      | none => simp
      | some bx => simp only [Option.map_some, Option.some.injEq, exists_eq_left', fixBox_queued]
  | comp =>
    simp only [At, close_box, Live]
    split
    · next hs => simp [Box.empty, hs]
    · next hs =>
      simp only [hs, true_and]
      cases hb : σ.box u.owner with
      | none => simp
      | some bx => simp only [Option.map_some, Option.some.injEq, exists_eq_left', fixBox_comp]; simp
  | ready =>
    simp only [At, close_box]
    split
    · next hs => simp [Box.empty, hs]
    · next hs =>
      simp only [hs, true_and]
      cases hb : σ.box u.owner with
      | none => simp
      | some bx => simp [Sys.fixBox]
  | fin => simp [At]

theorem Live_close (b : ExecId) (o : Outcome) (u : IxId) :
    Live (σ.closeSubtree b o vb) u ↔ σ.pSub b u.owner = false ∧ Live σ u := by
  simp only [Live, close_box]
  split
  · next hs => simp [Box.empty, hs]
  · next hs =>
    simp only [hs, true_and]
    cases hb : σ.box u.owner with
    | none => simp
    | some bx => simp [Sys.fixBox]

/-! ## Conservation under the close -/

theorem Inv.open_live (h : Inv σ) {u : IxId} {L : Loc} (hL : At σ u L) (ho : L.Open) : Live σ u :=
  (h.cons.live u).mpr ⟨L, hL, ho⟩

theorem Inv.held_loc (h : Inv σ) {b : ExecId} {u : IxId} (hu : u ∈ σ.heldSub b) :
    ∃ L0, At σ u L0 ∧ L0.Open ∧ (∀ q, L0 = .pin q → σ.pSub b q = true) ∧
      (∀ q i, L0 = .queued q i → σ.pSub b q = true) ∧ (∀ y, L0 = .own y → σ.inSub b y = true) := by
  obtain ⟨x, hs, hl⟩ := h.heldSub_iff.mp hu
  rcases hl with hl | hl | ⟨i, hl⟩
  · refine ⟨.own x, hl, trivial, ⟨?_, ?_, ?_⟩⟩
    · intro q hq; cases hq
    · intro q i hq; cases hq
    · intro y hy; cases hy; exact hs
  · refine ⟨.pin (.exec x), hl, trivial, ⟨?_, ?_, ?_⟩⟩
    · intro q hq; cases hq; exact hs
    · intro q i hq; cases hq
    · intro y hy; cases hy
  · refine ⟨.queued (.exec x) i, hl, trivial, ⟨?_, ?_, ?_⟩⟩
    · intro q hq; cases hq
    · intro q j hq; cases hq; exact hs
    · intro y hy; cases hy

theorem Conserved.close (h : Inv σ) (b : ExecId) (o : Outcome) : Conserved (σ.closeSubtree b o vb) := by
  have liveOut : ∀ u, Live σ u → σ.pSub b u.owner = true → u ∈ σ.outSub b :=
    fun u hl hs => h.outSub_iff.mpr ⟨hs, Or.inl hl⟩
  have readyOut : ∀ u, At σ u .ready → σ.pSub b u.owner = true → u ∈ σ.outSub b :=
    fun u hr hs => h.outSub_iff.mpr ⟨hs, Or.inr hr⟩
  have outBorn : ∀ u, u ∈ σ.outSub b → Born σ u := by
    intro u hu
    obtain ⟨-, hl | hr⟩ := h.outSub_iff.mp hu
    · obtain ⟨L, hL, -⟩ := (h.cons.live u).mp hl; exact h.cons.born _ _ hL
    · exact h.cons.born _ _ hr
  refine h.cons.change (fun u => Born σ u ∧ (σ.pSub b u.owner = true ∨ u ∈ σ.heldSub b))
    (fun u => if σ.pSub b u.owner = true then .fin else .comp) (fun u => ?_) (fun u hu L => ?_)
    (fun u hu => ?_) (fun u hu L => ?_) (fun u hu => ?_)
  · simp only [Born, close_ctr]
    exact ⟨Or.inl, fun hh => hh.elim id (fun h2 => h2.1)⟩
  · obtain ⟨hb, hc⟩ := hu
    rw [At_close]
    by_cases hs : σ.pSub b u.owner = true
    · rw [if_pos hs]
      cases L with
      | pin q =>
        simp only [Loc.pin.injEq, reduceCtorEq, iff_false]
        rintro ⟨-, h1, h2⟩; exact h2 (liveOut u (h.open_live h1 trivial) hs)
      | own y =>
        simp only [reduceCtorEq, iff_false]
        rintro ⟨h1, h2⟩; rw [h.own_inSub h2 hs] at h1; cases h1
      | queued q i =>
        simp only [reduceCtorEq, iff_false]
        rintro ⟨-, h1, h2⟩; exact h2 (liveOut u (h.open_live h1 trivial) hs)
      | comp => simp only [reduceCtorEq, iff_false]; rintro ⟨h1, -⟩; rw [hs] at h1; cases h1
      | ready => simp only [reduceCtorEq, iff_false]; rintro ⟨h1, -⟩; rw [hs] at h1; cases h1
      | fin =>
        simp only [iff_true]
        obtain ⟨L0, hL0⟩ := h.cons.ex u hb
        cases L0 with
        | fin => exact Or.inl hL0
        | ready => exact Or.inr (readyOut u hL0 hs)
        | _ => exact Or.inr (liveOut u (h.open_live hL0 trivial) hs)
    · have hs' : σ.pSub b u.owner = false := by simpa using hs
      rw [if_neg hs]
      have hh : u ∈ σ.heldSub b := hc.resolve_left hs
      obtain ⟨L0, hL0, ho0, hinP, hinQ, hinO⟩ := h.held_loc hh
      have hlive := h.open_live hL0 ho0
      have hno : u ∉ σ.outSub b := fun hm => hs (h.outSub_iff.mp hm).1
      cases L with
      | pin q =>
        simp only [reduceCtorEq, iff_false]
        rintro ⟨h1, h2, -⟩
        have := h.cons.uniq _ _ _ h2 hL0; subst this
        rw [hinP q rfl] at h1; cases h1
      | own y =>
        simp only [reduceCtorEq, iff_false]
        rintro ⟨h1, h2⟩
        have := h.cons.uniq _ _ _ h2 hL0; subst this
        rw [hinO y rfl] at h1; cases h1
      | queued q i =>
        simp only [reduceCtorEq, iff_false]
        rintro ⟨h1, h2, -⟩
        have := h.cons.uniq _ _ _ h2 hL0; subst this
        rw [hinQ q i rfl] at h1; cases h1
      | comp =>
        simp only [iff_true]; exact ⟨hs', Or.inr ⟨hlive, hh⟩⟩
      | ready =>
        simp only [reduceCtorEq, iff_false]
        rintro ⟨-, h2⟩
        have := h.cons.uniq _ _ _ h2 hL0; subst this; exact ho0
      | fin =>
        simp only [reduceCtorEq, iff_false]
        rintro (h1 | h1)
        · have := h.cons.uniq u .fin L0 h1 hL0; subst this; exact ho0
        · exact hno h1
  · obtain ⟨hb, hc⟩ := hu
    rw [Live_close]
    by_cases hs : σ.pSub b u.owner = true
    · rw [if_pos hs, hs]; simp [Loc.Open]
    · rw [if_neg hs]
      have hh : u ∈ σ.heldSub b := hc.resolve_left hs
      obtain ⟨L0, hL0, ho0, -⟩ := h.held_loc hh
      simp only [Loc.Open, iff_true]
      exact ⟨by simpa using hs, h.open_live hL0 ho0⟩
  · -- an interaction neither requested nor held by the subtree stays where it was
    have hcase : ¬ Born σ u ∨ (σ.pSub b u.owner = false ∧ u ∉ σ.heldSub b) := by
      by_cases hb : Born σ u
      · right
        refine ⟨?_, fun hm => hu ⟨hb, Or.inr hm⟩⟩
        cases hs : σ.pSub b u.owner
        · rfl
        · exact absurd ⟨hb, Or.inl hs⟩ hu
      · exact Or.inl hb
    rw [At_close]
    rcases hcase with hb | ⟨hs, hh⟩
    · -- not created: nowhere before, nowhere after
      have hnone := h.unborn hb
      cases L with
      | pin q => exact ⟨fun ⟨_, h1, _⟩ => absurd h1 (hnone _), fun h1 => absurd h1 (hnone _)⟩
      | own y => exact ⟨fun ⟨_, h1⟩ => absurd h1 (hnone _), fun h1 => absurd h1 (hnone _)⟩
      | queued q i => exact ⟨fun ⟨_, h1, _⟩ => absurd h1 (hnone _), fun h1 => absurd h1 (hnone _)⟩
      | comp =>
        refine ⟨fun hh => ?_, fun h1 => absurd h1 (hnone _)⟩
        rcases hh with ⟨-, h1 | ⟨h1, -⟩⟩
        · exact absurd h1 (hnone _)
        · exact absurd h1 (h.unborn_live hb)
      | ready => exact ⟨fun ⟨_, h1⟩ => absurd h1 (hnone _), fun h1 => absurd h1 (hnone _)⟩
      | fin =>
        refine ⟨fun hh => ?_, fun h1 => absurd h1 (hnone .fin)⟩
        rcases hh with h1 | h1
        · exact absurd h1 (hnone .fin)
        · exact absurd (outBorn u h1) hb
    · have hno : u ∉ σ.outSub b := fun hm => by rw [(h.outSub_iff.mp hm).1] at hs; cases hs
      cases L with
      | pin q =>
        constructor
        · rintro ⟨-, h1, -⟩; exact h1
        · intro h1
          refine ⟨?_, h1, hno⟩
          cases hq : σ.pSub b q
          · rfl
          · exfalso; apply hh
            cases q with
            | user n => simp [Sys.pSub] at hq
            | exec x => exact h.heldSub_iff.mpr ⟨x, hq, Or.inr (Or.inl h1)⟩
      | own y =>
        constructor
        · rintro ⟨-, h1⟩; exact h1
        · intro h1
          refine ⟨?_, h1⟩
          cases hq : σ.inSub b y
          · rfl
          · exact absurd (h.heldSub_iff.mpr ⟨y, hq, Or.inl h1⟩) hh
      | queued q i =>
        constructor
        · rintro ⟨-, h1, -⟩; exact h1
        · intro h1
          refine ⟨?_, h1, hno⟩
          cases hq : σ.pSub b q
          · rfl
          · exfalso; apply hh
            cases q with
            | user n => simp [Sys.pSub] at hq
            | exec x => exact h.heldSub_iff.mpr ⟨x, hq, Or.inr (Or.inr ⟨i, h1⟩)⟩
      | comp =>
        constructor
        · rintro ⟨-, h1 | ⟨-, h2⟩⟩
          · exact h1
          · exact absurd h2 hh
        · intro h1; exact ⟨hs, Or.inl h1⟩
      | ready =>
        exact ⟨fun hh' => hh'.2, fun h1 => ⟨hs, h1⟩⟩
      | fin =>
        constructor
        · rintro (h1 | h1)
          · exact h1
          · exact absurd h1 hno
        · intro h1; exact Or.inl h1
  · rw [Live_close]
    by_cases hb : Born σ u
    · have hs : σ.pSub b u.owner = false := by
        cases hs : σ.pSub b u.owner
        · rfl
        · exact absurd ⟨hb, Or.inl hs⟩ hu
      exact ⟨fun hh => hh.2, fun hh => ⟨hs, hh⟩⟩
    · exact ⟨fun hh => absurd hh.2 (h.unborn_live hb), fun hh => absurd hh (h.unborn_live hb)⟩

/-! ## Well-formed boxes and shape after the close -/

theorem nodup_map_of_inj {α β γ : Type} {f : α → β} {g : β → γ} (hg : ∀ a c, g a = g c → a = c) {l : List α}
    (h : (l.map f).Nodup) : (l.map (fun x => g (f x))).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, hy, he⟩ => h.1 ⟨y, hy, hg _ _ he⟩, ih h.2⟩

theorem wf_fixBox (h : Inv σ) {b : ExecId} {o : Outcome} {q : Principal} {bx : Box V} (hb : σ.box q = some bx) :
    BoxWF (σ.closeSubtree b o vb) q (σ.fixBox b o vb bx) := by
  have w := h.wf q bx hb
  have hstrip : ∀ e ∈ bx.inbox.map (fun e => if (e.ref.map (fun u => (σ.outSub b).contains u)).getD false
      then { e with ref := none } else e), ∃ e0 ∈ bx.inbox, e.id = e0.id ∧ e.kind = e0.kind ∧ e.about = e0.about ∧
        (e.ref = none ∨ e.ref = e0.ref) := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    refine ⟨e0, he0, strip_id _ _, ?_, ?_, ?_⟩ <;> split <;> simp
  have hcomps : ∀ e ∈ (bx.pout.filter (fun x => x.2.isLive && (σ.heldSub b).contains x.1)).map
      (fun x => (compEv x.1 (Sys.closeOut b o x.1) (.exec b) (Sys.closeVal b vb x.1) : Event V)), ∃ x ∈ bx.pout, x.2.isLive = true ∧
        x.1 ∈ σ.heldSub b ∧ e = (compEv x.1 (Sys.closeOut b o x.1) (.exec b) (Sys.closeVal b vb x.1) : Event V) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    have := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact ⟨x, this.1, this.2.1, this.2.2, rfl⟩
  unfold Sys.fixBox
  refine { pin := w.pin.sublist List.filter_sublist, pout := w.pout, owner := w.owner, inbox := ?_, comp := ?_,
           msg := ?_, cid := ?_, refm := ?_ }
  · rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have : (bx.inbox.map (fun e => if (e.ref.map (fun u => (σ.outSub b).contains u)).getD false
          then { e with ref := none } else e)).map (·.id) = bx.inbox.map (·.id) := by
        rw [List.map_map]; congr 1; funext e; exact strip_id _ e
      rw [this]; exact w.inbox
    · rw [List.map_map]
      have : ((fun e : Event V => e.id) ∘ fun x : IxId × EStat V => (compEv x.1 (Sys.closeOut b o x.1) (.exec b) (Sys.closeVal b vb x.1) : Event V)) =
          (fun x => EvId.comp x.1) := rfl
      rw [this]
      exact nodup_map_of_inj (f := fun x : IxId × EStat V => x.1) (g := EvId.comp) (fun a c hac => by cases hac; rfl)
        (w.pout.sublist (List.filter_sublist.map _))
    · intro a ha c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc
      obtain ⟨e0, he0, hid, -⟩ := hstrip e he
      obtain ⟨x, hx, hl, hm, rfl⟩ := hcomps e' he'
      intro heq
      rw [hid] at heq; simp only [compEv] at heq
      -- `x.1` would have its completion queued and its EventRef held by the subtree: two locations
      have ho := w.owner x hx
      have hc1 : At σ x.1 .comp := ⟨bx, by rw [ho]; exact hb, e0, he0, heq⟩
      obtain ⟨y, -, hl'⟩ := h.heldSub_iff.mp hm
      rcases hl' with hl' | hl' | ⟨i, hl'⟩ <;> exact absurd (h.cons.uniq _ _ _ hc1 hl') (by simp)
  · intro e he u hu
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e0, he0, hid, -, hab, hr⟩ := hstrip e he
      rw [hid] at hu
      obtain ⟨h1, h2, h3⟩ := w.comp e0 he0 u hu
      refine ⟨h1, ?_, by rw [hab]; exact h3⟩
      rcases hr with hr | hr
      · exact hr
      · rw [hr]; exact h2
    · obtain ⟨x, hx, -, -, rfl⟩ := hcomps e he
      simp only [compEv, EvId.comp.injEq] at hu; subst hu
      exact ⟨w.owner x hx, rfl, rfl⟩
  · intro e he n hn
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e0, he0, hid, -⟩ := hstrip e he
      rw [hid] at hn; simp only [close_evN]; exact w.msg e0 he0 n hn
    · obtain ⟨x, -, -, -, rfl⟩ := hcomps e he
      simp [compEv] at hn
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e0, he0, hid, hk, -⟩ := hstrip e he
      rw [hid, hk]; exact w.cid e0 he0
    · obtain ⟨x, -, -, -, rfl⟩ := hcomps e he
      simp [compEv]
  · intro e he hr
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e0, he0, -, hk, -, hr'⟩ := hstrip e he
      rcases hr' with hr' | hr'
      · rw [hr'] at hr; cases hr
      · rw [hk]; exact w.refm e0 he0 (by rw [← hr']; exact hr)
    · obtain ⟨x, -, -, -, rfl⟩ := hcomps e he
      simp [compEv] at hr

theorem BoxWF.empty' (σ : Sys V) (q : Principal) : BoxWF σ q (Box.empty : Box V) :=
  { pin := by simp [Box.empty], pout := by simp [Box.empty], inbox := by simp [Box.empty],
    owner := by simp [Box.empty], comp := by simp [Box.empty], msg := by simp [Box.empty],
    cid := by simp [Box.empty], refm := by simp [Box.empty] }

theorem fixBox_empty (b : ExecId) (o : Outcome) : σ.fixBox b o vb (Box.empty : Box V) = Box.empty := by
  simp [Sys.fixBox, Box.empty]

theorem close_node (σ : Sys V) (b : ExecId) (o : Outcome) (p : Principal) :
    (σ.closeSubtree b o vb).node p = (σ.node p).map (σ.closeNode b o vb p) := rfl

/-- Closing a subtree preserves the invariant. -/
theorem inv_close (h : Inv σ) (b : ExecId) (o : Outcome) : Inv (σ.closeSubtree b o vb) := by
  refine ⟨Conserved.close h b o, fun q bx hb => ?_, ?_⟩
  · rw [close_box] at hb
    split at hb
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb; exact BoxWF.empty' _ _
    · obtain ⟨bx0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb; exact wf_fixBox h hb0
  · refine ⟨fun x nd hn => ?_, fun m nd hm => ?_, ⟨by simp; exact h.shape.execs.1, fun x hx => ?_⟩,
      fun x nd i hn hi he => ?_, fun x i hx he => ?_⟩
    · rw [close_node] at hn
      obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hn
      obtain ⟨a1, a2, a3, a4⟩ := h.shape.exec x nd0 h0
      refine ⟨?_, a2, a3, by simp; exact a4⟩
      unfold Sys.closeNode
      cases hx : nd0.x with
      | none => rw [hx] at a1; cases a1
      | some i => simp only; split <;> simp [hx]
    · rw [close_node] at hm
      obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hm
      have := h.shape.user m nd0 h0
      simp [Sys.closeNode, this]
    · rw [close_node_isSome]; exact h.shape.execs.2 x hx
    · rw [close_node] at hn
      obtain ⟨nd0, h0, rfl⟩ := Option.map_eq_some_iff.mp hn
      unfold Sys.closeNode at hi ⊢
      cases hx : nd0.x with
      | none => rw [hx] at hi; simp at hi
      | some i0 =>
        try rw [hx] at hi
        simp only at hi ⊢
        split at hi
        · next hs => simp at hi; subst hi; simp [hs]
        · next hs =>
          simp at hi; subst hi
          obtain ⟨h1, h2⟩ := h.shape.ended x nd0 i0 h0 hx he
          rw [if_neg hs]; simp [h1, fixBox_empty, h2]
    · rw [close_xi] at hx
      obtain ⟨i0, h0, rfl⟩ := Option.map_eq_some_iff.mp hx
      split at he
      · simp [Life.isEnded] at he
      · next hs => rw [if_neg hs]; exact h.shape.open_ x i0 h0 he

end Entelia.Model
