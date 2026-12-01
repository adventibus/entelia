module

/-
  The global invariant of the execution model (core.md §4, §6, §7; STATUS.md §3.4), defined on the actual state.

  Conservation is counted on real locations, not on a phase enum. An interaction `u` is at one of: an EventRef in a
  principal's `P_in`, the creation EventRef of an execution, an EventRef carried by a queued event, its completion
  queued at its owner, a Ready result at its owner, or finished. With duplicate-free lists, "exactly one location"
  is the count `r + c + d + z = 1`; `Live` is the EffectRef count `#EffectRef_live = r + c`, and a Ready location is
  `#EffectRef_ready = d`.
-/
public import Entelia.Model.Frame

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type}

/-- Where an interaction's resource can be. -/
inductive Loc where
  | pin (p : Principal)
  | own (x : ExecId)
  | queued (p : Principal) (i : EvId)
  | comp
  | ready
  | fin
  deriving DecidableEq, Repr

/-- The open locations: the interaction is unresolved (an EventRef) or its completion is in transit. -/
def Loc.Open : Loc → Prop
  | .pin _ | .own _ | .queued _ _ | .comp => True
  | _ => False

/-- `u` was created: its number is below its owner's counter. -/
def Born (σ : Sys V) (u : IxId) : Prop := u.n < σ.ctr u.owner

/-- `u` is at location `L`, read from the actual state. -/
def At (σ : Sys V) (u : IxId) : Loc → Prop
  | .pin p => ∃ b, σ.box p = some b ∧ u ∈ b.pin
  | .own x => ∃ i, σ.xi x = some i ∧ i.holdsOwn = true ∧ x.creation = u
  | .queued p id => ∃ b, σ.box p = some b ∧ ∃ e ∈ b.inbox, e.id = id ∧ e.ref = some u
  | .comp => ∃ b, σ.box u.owner = some b ∧ ∃ e ∈ b.inbox, e.id = .comp u
  | .ready => ∃ b o v, σ.box u.owner = some b ∧ (u, .ready o v) ∈ b.pout
  | .fin => u ∈ σ.fin

/-- The owner holds a live EffectRef for `u`. -/
def Live (σ : Sys V) (u : IxId) : Prop := ∃ b d, σ.box u.owner = some b ∧ (u, EStat.live d) ∈ b.pout

/-- Resource conservation (core.md §4). -/
structure Conserved (σ : Sys V) : Prop where
  /-- every created interaction is somewhere ... -/
  ex   : ∀ u, Born σ u → ∃ L, At σ u L
  /-- ... in exactly one place ... -/
  uniq : ∀ u L L', At σ u L → At σ u L' → L = L'
  /-- ... and nothing uncreated is anywhere -/
  born : ∀ u L, At σ u L → Born σ u
  /-- the EffectRef is live exactly while the interaction is open -/
  live : ∀ u, Live σ u ↔ ∃ L, At σ u L ∧ L.Open

/-- Well-formed boxes: no duplicates, EffectRefs at their owner, completions only at the owner and carrying no
    EventRef, message identities below the counter. -/
structure BoxWF (σ : Sys V) (p : Principal) (b : Box V) : Prop where
  pin   : b.pin.Nodup
  pout  : (b.pout.map (·.1)).Nodup
  inbox : (b.inbox.map (·.id)).Nodup
  owner : ∀ x ∈ b.pout, x.1.owner = p
  comp  : ∀ e ∈ b.inbox, ∀ u, e.id = .comp u → u.owner = p ∧ e.ref = none ∧ e.about = some u
  msg   : ∀ e ∈ b.inbox, ∀ n, e.id = .msg n → n < σ.evN
  /-- an event has a completion identity exactly when it is a completion -/
  cid   : ∀ e ∈ b.inbox, (∃ u, e.id = .comp u) ↔ (∃ o, e.kind = .completion o)
  /-- only messages carry EventRefs -/
  refm  : ∀ e ∈ b.inbox, e.ref.isSome = true → e.kind = .message

/-- Identity and lifecycle structure (core.md §2, §6). -/
structure Shape (σ : Sys V) : Prop where
  /-- an execution node has execution info, a non-empty path, a created creation interaction, and is listed -/
  exec  : ∀ x nd, σ.node (.exec x) = some nd → nd.x.isSome ∧ x.path ≠ [] ∧ Born σ x.creation ∧ x ∈ σ.execs
  /-- a user node has none -/
  user  : ∀ n nd, σ.node (.user n) = some nd → nd.x = none
  /-- the list of executions names existing executions, once each -/
  execs : σ.execs.Nodup ∧ ∀ x ∈ σ.execs, (σ.node (.exec x)).isSome
  /-- an ended execution holds nothing -/
  ended : ∀ x nd i, σ.node (.exec x) = some nd → nd.x = some i → i.life.isEnded = true →
            nd.box = Box.empty ∧ i.holdsOwn = false
  /-- an open execution holds its creation EventRef -/
  open_ : ∀ x i, σ.xi x = some i → i.life.isEnded = false → i.holdsOwn = true

/-- The invariant of the execution model. -/
structure Inv (σ : Sys V) : Prop where
  cons  : Conserved σ
  wf    : ∀ p b, σ.box p = some b → BoxWF σ p b
  shape : Shape σ

/-! ## Basic facts -/

theorem ExecId.creation_owner (x : ExecId) : x.creation.owner = x.parent := rfl

/-- The execution an interaction creates has that interaction as its creation ref. -/
theorem child_creation (p : Principal) (n : Nat) (hp : ∀ x, p = .exec x → x.path ≠ []) :
    (p.child n).creation = ⟨p, n⟩ := by
  cases p with
  | user m => simp [Principal.child, ExecId.creation, ExecId.parent]
  | exec x =>
    have hx := hp x rfl
    simp [Principal.child, ExecId.creation, ExecId.parent, hx]

/-- An execution is the child of its creation interaction. -/
theorem creation_child (x : ExecId) (hx : x.path ≠ []) : x.creation.owner.child x.creation.n = x := by
  obtain ⟨u, path⟩ := x
  simp only at hx
  rcases List.eq_nil_or_concat path with rfl | ⟨xs, a, rfl⟩
  · exact absurd rfl hx
  · by_cases h : xs = []
    · subst h; simp [ExecId.creation, ExecId.parent, Principal.child]
    · simp [ExecId.creation, ExecId.parent, Principal.child, h]

/-- Distinct executions have distinct creation refs. -/
theorem creation_injective {x y : ExecId} (hx : x.path ≠ []) (hy : y.path ≠ []) (h : x.creation = y.creation) :
    x = y := by
  rw [← creation_child x hx, ← creation_child y hy, h]

/-! ## The initial state -/

theorem inv_init : Inv (Sys.init : Sys V) where
  cons :=
    { ex := by intro u h; simp [Born, Sys.init] at h
      uniq := by intro u L L' h; cases L <;> simp [At, Sys.box, Sys.xi, Sys.init] at h
      born := by intro u L h; cases L <;> simp [At, Sys.box, Sys.xi, Sys.init] at h
      live := by intro u; simp [Live, Sys.box, Sys.init]
                 intro L hL; cases L <;> simp [At, Sys.box, Sys.xi, Sys.init] at hL }
  wf := by intro p b h; simp [Sys.box, Sys.init] at h
  shape :=
    { exec := by intro x nd h; simp [Sys.init] at h
      user := by intro n nd h; simp [Sys.init] at h
      execs := by simp [Sys.init]
      ended := by intro x nd i h; simp [Sys.init] at h
      open_ := by intro x i h; simp [Sys.xi, Sys.init] at h }

/-! ## Conservation moves along a map of locations -/

/-- If, apart from the interactions `F` this step creates, every location of the new state comes from a location of
    the old one by `g`, and every old location goes to `g` of it, then conservation carries over for the old
    interactions. Fresh interactions and the EffectRef clause are given directly. -/
theorem Conserved.transfer {σ σ' : Sys V} (h : Conserved σ) (g : IxId → Loc → Loc) (F : IxId → Prop)
    (hborn : ∀ u, Born σ' u ↔ Born σ u ∨ F u)
    (hfresh : ∀ u, F u → ¬ Born σ u ∧ (∃ L, At σ' u L) ∧ ∀ L L', At σ' u L → At σ' u L' → L = L')
    (back : ∀ u L, ¬ F u → At σ' u L → ∃ L0, At σ u L0 ∧ L = g u L0)
    (fwd : ∀ u L0, At σ u L0 → At σ' u (g u L0))
    (hlive : ∀ u, Live σ' u ↔ ∃ L, At σ' u L ∧ L.Open) :
    Conserved σ' where
  ex := by
    intro u hu
    rcases (hborn u).mp hu with hb | hf
    · obtain ⟨L, hL⟩ := h.ex u hb
      exact ⟨_, fwd u L hL⟩
    · exact (hfresh u hf).2.1
  uniq := by
    intro u L L' hL hL'
    by_cases hf : F u
    · exact (hfresh u hf).2.2 L L' hL hL'
    · obtain ⟨L0, hL0, rfl⟩ := back u L hf hL
      obtain ⟨L0', hL0', rfl⟩ := back u L' hf hL'
      rw [h.uniq u L0 L0' hL0 hL0']
  born := by
    intro u L hL
    apply (hborn u).mpr
    by_cases hf : F u
    · exact Or.inr hf
    · obtain ⟨L0, hL0, -⟩ := back u L hf hL
      exact Or.inl (h.born u L0 hL0)
  live := hlive

end Entelia.Model
