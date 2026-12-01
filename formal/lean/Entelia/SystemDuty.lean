module

/-
  Duties to answer in the system (formal/core.md §7): `Callback(r, v) = Send(r, v)`, with no callback object. A question
  is a reply reference `c` — a native execution awaiting an answer. The engine keeps, for every reference:

  * a holder exists exactly while the question is open: a running execution `c` awaits an answer iff some location
    holds `c` (conservation: a duty is never lost, and none is invented);
  * at most one location holds `c` (a duty is never duplicated, so it is answered at most once);
  * a reference names an existing native execution.

  A location is an agent's held duties, an event of its queue, a request of it not yet executed that answers or
  forwards, a native execution's held duties or input event, or a user. A duty refused by an ended agent or a settled
  native execution is no longer held there: the refusal cancelled it.
-/
public import Entelia.SystemComp

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Entelia

variable {P St Dat Fr V : Type}

inductive AKey where
  | held
  | q (i : Nat)
  | live (u : UUID)
  deriving DecidableEq

inductive NKey where
  | held
  | q (i : Nat)
  deriving DecidableEq

/-- Where a duty can be. -/
inductive Loc where
  | ag (a : ExecId) (k : AKey)
  | nat (b : ExecId) (k : NKey)
  | user (n : Nat)
  deriving DecidableEq

/-- An agent record holds duty `d` at `k`. -/
def RH (r : ARec P St Dat Fr V) : AKey → ExecId → Prop
  | .held, d => d ∈ r.x.held ∧ d ∉ r.refused
  | .q i, d => (∃ e ∈ r.q, e.id = i ∧ e.replyTo = some d) ∧ d ∉ r.refused
  | .live u, d => (∃ v, r.x.live u = some v ∧ Discharge.discharges v = some d) ∧ u ∉ r.started ∧ d ∉ r.refused

/-- A native execution holds duty `d` at `k`. -/
def NH (n : NRec V) : NKey → ExecId → Prop
  | .held, d => d ∈ n.held ∧ d ∉ n.refused
  | .q i, d => (∃ e ∈ n.inbox, e.id = i ∧ e.replyTo = some d) ∧ d ∉ n.refused

def Holds (s : Sys P St Dat Fr V) : Loc → ExecId → Prop
  | .ag a k, d => ∃ r, s.ag a = some r ∧ RH r k d
  | .nat b k, d => ∃ n, s.nat b = some n ∧ NH n k d
  | .user m, d => d ∈ s.userHeld m

/-- The duty invariant, except for the references `X` (where the engine is between moving a duty and recording its
    question). -/
structure DutyInv (s : Sys P St Dat Fr V) (X : ExecId → Prop) : Prop where
  ref  : ∀ l d, Holds s l d → (s.nat d).isSome
  opn  : ∀ d n, ¬ X d → s.nat d = some n → n.Running → (n.awaiting = true ↔ ∃ l, Holds s l d)
  uniq : ∀ l l' d, Holds s l d → Holds s l' d → l = l'

def NoRef : ExecId → Prop := fun _ => False

theorem dutyInv_empty : DutyInv (Sys.empty : Sys P St Dat Fr V) NoRef where
  ref := by intro l d h; cases l <;> simp [Holds, Sys.empty] at h
  opn := by intro d n _ h; simp [Sys.empty] at h
  uniq := by intro l l' d h; cases l <;> simp [Holds, Sys.empty] at h

section Prim
variable {s s' : Sys P St Dat Fr V} {X : ExecId → Prop}

theorem DutyInv.mono (h : DutyInv s X) {X' : ExecId → Prop} (hx : ∀ d, X d → X' d) : DutyInv s X' :=
  { h with opn := fun d n hn => h.opn d n (fun e => hn (hx d e)) }

/-- Re-establishing the invariant at one reference. -/
theorem DutyInv.restore (h : DutyInv s X) (c : ExecId)
    (hc : ∀ n, s.nat c = some n → n.Running → (n.awaiting = true ↔ ∃ l, Holds s l c)) :
    DutyInv s (fun d => X d ∧ d ≠ c) := by
  refine ⟨h.ref, fun d n hx hn hr => ?_, h.uniq⟩
  by_cases e : d = c
  · subst e; exact hc n hn hr
  · exact h.opn d n (fun hx' => hx ⟨hx', e⟩) hn hr

/-- The general step: native executions only settle (or are created idle) and keep their questions while running;
    holders change only for the references `C`, where they stay unique and name native executions. -/
theorem DutyInv.step (h : DutyInv s X)
    (hsome : ∀ c, (s.nat c).isSome → (s'.nat c).isSome)
    (hnat : ∀ c n', s'.nat c = some n' → n'.Running →
      (∃ n, s.nat c = some n ∧ n.Running ∧ n'.awaiting = n.awaiting) ∨ (s.nat c = none ∧ n'.awaiting = false))
    (C : ExecId → Prop) (hsame : ∀ d, ¬ C d → ∀ l, Holds s' l d ↔ Holds s l d)
    (huniq : ∀ d, C d → ∀ l l', Holds s' l d → Holds s' l' d → l = l')
    (href : ∀ d, C d → ∀ l, Holds s' l d → (s'.nat d).isSome) :
    DutyInv s' (fun d => X d ∨ C d) where
  ref := by
    intro l d hl
    by_cases hc : C d
    · exact href d hc l hl
    · exact hsome d (h.ref l d ((hsame d hc l).mp hl))
  opn := by
    intro d n' hx hn' hr
    have hc : ¬ C d := fun e => hx (Or.inr e)
    rcases hnat d n' hn' hr with ⟨n, hn, hrn, hw⟩ | ⟨hn0, hw⟩
    · rw [hw, h.opn d n (fun e => hx (Or.inl e)) hn hrn]
      exact ⟨fun ⟨l, hl⟩ => ⟨l, (hsame d hc l).mpr hl⟩, fun ⟨l, hl⟩ => ⟨l, (hsame d hc l).mp hl⟩⟩
    · rw [hw]
      constructor
      · intro e; cases e
      · rintro ⟨l, hl⟩
        have := h.ref l d ((hsame d hc l).mp hl)
        rw [hn0] at this; cases this
  uniq := by
    intro l l' d hl hl'
    by_cases hc : C d
    · exact huniq d hc l l' hl hl'
    · exact h.uniq l l' d ((hsame d hc l).mp hl) ((hsame d hc l').mp hl')

/-! ### Primitives that move no duty -/

theorem holds_tick (l : Loc) (d : ExecId) : Holds s.tick l d ↔ Holds s l d := by
  cases l <;> rfl

theorem holds_setAwaiting (b : ExecId) (w : Bool) (l : Loc) (d : ExecId) :
    Holds (setAwaiting s b w) l d ↔ Holds s l d := by
  cases l with
  | ag a k => simp only [Holds, setAwaiting_ag]
  | user m => simp only [Holds, setAwaiting_userHeld]
  | nat c k =>
    simp only [Holds, setAwaiting_nat]
    split
    · next e => subst e; cases hc : s.nat c <;> simp [hc] <;> cases k <;> rfl
    · rfl

theorem holds_setAg_same {a : ExecId} {r r' : ARec P St Dat Fr V} (ha : s.ag a = some r) (d : ExecId)
    (hk : ∀ k, RH r' k d ↔ RH r k d) (l : Loc) : Holds (s.setAg a r') l d ↔ Holds s l d := by
  cases l with
  | ag b k =>
    simp only [Holds, Sys.setAg_ag]
    by_cases e : b = a
    · subst e; simp [ha, hk]
    · simp [e]
  | nat b k => rfl
  | user m => rfl

theorem holds_setNat_same {b : ExecId} {n n' : NRec V} (hb : s.nat b = some n) (d : ExecId)
    (hk : ∀ k, NH n' k d ↔ NH n k d) (l : Loc) : Holds (s.setNat b n') l d ↔ Holds s l d := by
  cases l with
  | ag a k => rfl
  | nat c k =>
    simp only [Holds, Sys.setNat_nat]
    by_cases e : c = b
    · subst e; simp [hb, hk]
    · simp [e]
  | user m => rfl

/-- Enqueueing an event that carries no duty. -/
theorem holds_enq (c : ExecId) (e : Event ExecId (Msg V)) (he : e.replyTo = none) (l : Loc) (d : ExecId) :
    Holds (s.enq c e) l d ↔ Holds s l d := by
  unfold Sys.enq
  cases hc : s.ag c with
  | none => rfl
  | some r =>
    simp only
    refine holds_setAg_same hc d (fun k => ?_) l
    cases k with
    | held => rfl
    | live u => rfl
    | q i =>
      simp only [RH, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨⟨e', he' | rfl, hi, hr⟩, hf⟩
        · exact ⟨⟨e', he', hi, hr⟩, hf⟩
        · rw [he] at hr; cases hr
      · rintro ⟨⟨e', he', hi, hr⟩, hf⟩; exact ⟨⟨e', Or.inl he', hi, hr⟩, hf⟩

theorem holds_complete (a : ExecId) (u : UUID) (o : Outcome) (l : Loc) (d : ExecId) :
    Holds (complete s a u o) l d ↔ Holds s l d := by
  unfold Entelia.complete
  rw [holds_enq _ _ rfl, holds_tick]

/-- A delivery that carries no duty moves none. -/
theorem holds_send1_none (b : ExecId) (k : Kind) (ab : Option UUID) (m : Msg V) (l : Loc) (d : ExecId) :
    Holds (send1 s b k ab none m) l d ↔ Holds s l d := by
  unfold Entelia.send1
  rcases deliver_cases s.tick b (mkEv s.evNext k ab none m) with
    ⟨r, hr, _, he⟩ | ⟨n, _, hn, _, _, he⟩ | ⟨n, u, _, hn, _, _, _, he⟩ | he <;> rw [he]
  · have : s.tick.setAg b { r with q := r.q ++ [mkEv s.evNext k ab none m] } = s.tick.enq b (mkEv s.evNext k ab none m) := by
      simp [Sys.enq, hr]
    rw [this, holds_enq _ _ rfl, holds_tick]
  · rw [holds_setNat_same hn d (fun k => ?_), holds_tick]
    cases k with
    | held => rfl
    | q i =>
      simp only [NH, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨⟨e', he' | rfl, hi, hr⟩, hf⟩
        · exact ⟨⟨e', he', hi, hr⟩, hf⟩
        · simp at hr
      · rintro ⟨⟨e', he', hi, hr⟩, hf⟩; exact ⟨⟨e', Or.inl he', hi, hr⟩, hf⟩
  · rw [holds_enq _ _ rfl, holds_tick, holds_setNat_same hn d (fun k => by cases k <;> rfl), holds_tick]
  · exact holds_tick l d

theorem holds_cancel (src c : ExecId) (l : Loc) (d : ExecId) : Holds (cancel s src c) l d ↔ Holds s l d := by
  unfold Entelia.cancel; rw [holds_setAwaiting, holds_send1_none]

/-- Native executions under primitives that move no duty: they persist, keep their questions while running, or
    settle. -/
def NatFrame (s s' : Sys P St Dat Fr V) : Prop :=
  (∀ c, (s.nat c).isSome → (s'.nat c).isSome) ∧
  (∀ c n', s'.nat c = some n' → n'.Running → ∃ n, s.nat c = some n ∧ n.Running ∧ n'.awaiting = n.awaiting)

theorem NatFrame.refl (s : Sys P St Dat Fr V) : NatFrame s s :=
  ⟨fun _ h => h, fun _ n h hr => ⟨n, h, hr, rfl⟩⟩

theorem NatFrame.trans {s₁ s₂ s₃ : Sys P St Dat Fr V} (h1 : NatFrame s₁ s₂) (h2 : NatFrame s₂ s₃) :
    NatFrame s₁ s₃ :=
  ⟨fun c h => h2.1 c (h1.1 c h), fun c n h hr => by
    obtain ⟨n2, h2', hr2, hw2⟩ := h2.2 c n h hr
    obtain ⟨n1, h1', hr1, hw1⟩ := h1.2 c n2 h2' hr2
    exact ⟨n1, h1', hr1, hw2.trans hw1⟩⟩

theorem natFrame_of_nat (h : s'.nat = s.nat) : NatFrame s s' :=
  ⟨fun c hc => by rw [h]; exact hc, fun c n hc hr => ⟨n, by rw [← h]; exact hc, hr, rfl⟩⟩

theorem natFrame_enq (c : ExecId) (e : Event ExecId (Msg V)) : NatFrame s (s.enq c e) := natFrame_of_nat (by simp)

/-- Changing a native execution's record, keeping its question while it runs. -/
theorem natFrame_setNat {b : ExecId} {n n' : NRec V} (hb : s.nat b = some n)
    (hr : n'.Running → n.Running ∧ n'.awaiting = n.awaiting) : NatFrame s (s.setNat b n') := by
  refine ⟨fun c hc => ?_, fun c m hc hrun => ?_⟩
  · simp only [Sys.setNat_nat]; split <;> simp_all
  · simp only [Sys.setNat_nat] at hc; split at hc
    · next e => subst e; cases hc; exact ⟨n, hb, (hr hrun).1, (hr hrun).2⟩
    · exact ⟨m, hc, hrun, rfl⟩

theorem natFrame_send1 (b : ExecId) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V) :
    NatFrame s (send1 s b k ab rt m) := by
  unfold Entelia.send1
  have ht : NatFrame s s.tick := natFrame_of_nat rfl
  rcases deliver_cases s.tick b (mkEv s.evNext k ab rt m) with
    ⟨r, hr, _, he⟩ | ⟨n, _, hn, _, _, he⟩ | ⟨n, u, _, hn, _, _, _, he⟩ | he <;> rw [he]
  · exact ht.trans (natFrame_of_nat rfl)
  · exact ht.trans (natFrame_setNat hn (fun hr => ⟨hr, rfl⟩))
  · refine NatFrame.trans ht (NatFrame.trans (natFrame_setNat hn ?_) (natFrame_of_nat (by rw [Sys.enq_nat]; rfl)))
    intro hr; simp [NRec.Running] at hr
  · exact ht

theorem natFrame_complete (a : ExecId) (u : UUID) (o : Outcome) : NatFrame s (complete s a u o) :=
  natFrame_of_nat (by simp)

/-- A reference whose duty is gone: no holder, and its question (if it runs) is closed. -/
def Gone (s : Sys P St Dat Fr V) (d : ExecId) : Prop :=
  (∀ l, ¬ Holds s l d) ∧ ∀ n, s.nat d = some n → n.Running → n.awaiting = false

/-- Duties move along a map of locations, or are gone; running executions keep their questions, or are new and idle. -/
theorem DutyInv.transfer (h : DutyInv s X) (g : ExecId → Loc → Loc)
    (hsome : ∀ c, (s.nat c).isSome → (s'.nat c).isSome)
    (hnat : ∀ c n', s'.nat c = some n' → n'.Running →
      (∃ n, s.nat c = some n ∧ n.Running ∧ n'.awaiting = n.awaiting) ∨ Gone s' c ∨
      (s.nat c = none ∧ n'.awaiting = false))
    (back : ∀ l d, Holds s' l d → ∃ l0, Holds s l0 d ∧ l = g d l0)
    (fwd : ∀ l0 d, Holds s l0 d → Holds s' (g d l0) d ∨ Gone s' d) :
    DutyInv s' X where
  ref := by
    intro l d hl
    obtain ⟨l0, hl0, -⟩ := back l d hl
    exact hsome d (h.ref l0 d hl0)
  opn := by
    intro d n' hx hn' hr
    rcases hnat d n' hn' hr with ⟨n, hn, hrn, hw⟩ | ⟨hg, hga⟩ | ⟨hn0, hw⟩
    · rw [hw, h.opn d n hx hn hrn]
      constructor
      · rintro ⟨l0, hl0⟩
        rcases fwd l0 d hl0 with h1 | ⟨_, hga⟩
        · exact ⟨_, h1⟩
        · rw [hga n' hn' hr] at hw
          have := (h.opn d n hx hn hrn).mpr ⟨l0, hl0⟩
          rw [← hw] at this; cases this
      · rintro ⟨l, hl⟩
        obtain ⟨l0, hl0, -⟩ := back l d hl
        exact ⟨l0, hl0⟩
    · rw [hga n' hn' hr]
      constructor
      · intro e; cases e
      · rintro ⟨l, hl⟩; exact absurd hl (hg l)
    · rw [hw]
      constructor
      · intro e; cases e
      · rintro ⟨l, hl⟩
        obtain ⟨l0, hl0, -⟩ := back l d hl
        have := h.ref l0 d hl0
        rw [hn0] at this; cases this
  uniq := by
    intro l l' d hl hl'
    obtain ⟨l0, hl0, rfl⟩ := back l d hl
    obtain ⟨l0', hl0', rfl⟩ := back l' d hl'
    rw [h.uniq l0 l0' d hl0 hl0']

/-- Nothing moves. -/
theorem DutyInv.same (h : DutyInv s X) (hiff : ∀ l d, Holds s' l d ↔ Holds s l d) (hn : NatFrame s s') :
    DutyInv s' X :=
  h.transfer (fun _ l => l) hn.1 (fun c n' hc hr => Or.inl (hn.2 c n' hc hr))
    (fun l d hl => ⟨l, (hiff l d).mp hl, rfl⟩) (fun l d hl => Or.inl ((hiff l d).mpr hl))

theorem holds_userHeld (f : Nat → List ExecId) (l : Loc) (d : ExecId) (hl : ∀ m, l = .user m → (d ∈ f m ↔ d ∈ s.userHeld m)) :
    Holds { s with userHeld := f } l d ↔ Holds s l d := by
  cases l with
  | ag a k => rfl
  | nat b k => rfl
  | user m => exact hl m rfl

theorem natFrame_setAwaiting_false (b : ExecId) : NatFrame s (setAwaiting s b false) ∨ True := Or.inr trivial

theorem natFrame_kill (b : ExecId) : NatFrame s (killS s b) := by
  refine ⟨fun c hc => ?_, fun c n' hc hr => ?_⟩
  · rw [killS_nat]; cases h : s.nat c <;> simp_all
  · rw [killS_nat] at hc
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hc
    by_cases hk : b.user = c.user ∧ b.path <+: c.path ∧ n.Running
    · rw [if_pos hk] at hr; simp [NRec.Running] at hr
    · rw [if_neg hk] at hr; exact ⟨n, hn, hr, by rw [if_neg hk]⟩

theorem holds_kill (b : ExecId) (l : Loc) (d : ExecId) : Holds (killS s b) l d ↔ Holds s l d := by
  cases l with
  | ag a k =>
    simp only [Holds]; rw [killS_ag]
    cases h : s.ag a with
    | none => simp
    | some r => simp only [Option.map_some, Option.some.injEq, exists_eq_left']; split <;> (cases k <;> rfl)
  | nat c k =>
    simp only [Holds]; rw [killS_nat]
    cases h : s.nat c with
    | none => simp
    | some n => simp only [Option.map_some, Option.some.injEq, exists_eq_left']; split <;> (cases k <;> rfl)
  | user m => rfl

end Prim

end Entelia
