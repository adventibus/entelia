module

/-
  Completion correlation in the system (formal/core.md §2, §6): for every agent `a` and invocation `u`,

  * while the execution `a.child u` is open, `u` is executed and live at `a`, and no completion of `u` is queued;
  * a queued completion of `u` is unique, `u` is executed and live, and its execution is closed;
  * an executed live invocation of an agent not ended has an open execution or a queued completion — no completion is
    lost.

  With observation integrity (Properties.lean), a completion is consumed exactly once, by retiring the promise it
  completes, and every executed promise of a running agent is eventually completable.
-/
public import Entelia.SystemInv

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Entelia

variable {P St Dat Fr V : Type}

/-- An execution is open: an agent whose end is not yet reported, or a running native execution. -/
def Open (s : Sys P St Dat Fr V) (c : ExecId) : Prop :=
  (∃ rc, s.ag c = some rc ∧ rc.reported = false) ∨ (∃ n, s.nat c = some n ∧ n.Running)

/-- A completion of `u` is queued. -/
def HasComp (q : Queue ExecId (Msg V)) (u : UUID) : Prop := ∃ e ∈ q, e.kind = .completion ∧ e.about = some u

/-- The completion invariant, except for the pairs `ex` (where the engine is between closing and completing). -/
structure CompInv (s : Sys P St Dat Fr V) (ex : ExecId → UUID → Prop) : Prop where
  opn  : ∀ a ra u, s.ag a = some ra → Open s (a.child u) →
           u ∈ ra.started ∧ (ra.x.live u).isSome ∧ ¬ HasComp ra.q u
  comp : ∀ a ra e u, s.ag a = some ra → e ∈ ra.q → e.kind = .completion → e.about = some u →
           u ∈ ra.started ∧ (ra.x.live u).isSome ∧ ¬ Open s (a.child u) ∧
           ∀ e' ∈ ra.q, e'.kind = .completion → e'.about = some u → e'.id = e.id
  lost : ∀ a ra u, ¬ ex a u → s.ag a = some ra → ¬ ra.x.life.IsEnded → u ∈ ra.started → (ra.x.live u).isSome →
           Open s (a.child u) ∨ HasComp ra.q u

/-- No exception. -/
def NoEx : ExecId → UUID → Prop := fun _ _ => False

theorem compInv_empty : CompInv (Sys.empty : Sys P St Dat Fr V) NoEx where
  opn := by intro a ra u h; simp [Sys.empty] at h
  comp := by intro a ra e u h; simp [Sys.empty] at h
  lost := by intro a ra u _ h; simp [Sys.empty] at h

section Prim
variable {s : Sys P St Dat Fr V} {ex : ExecId → UUID → Prop}

theorem CompInv.mono (h : CompInv s ex) {ex' : ExecId → UUID → Prop} (hex : ∀ a u, ex a u → ex' a u) :
    CompInv s ex' :=
  { h with lost := fun a ra u hn => h.lost a ra u (fun he => hn (hex a u he)) }

/-- Changes that keep every agent record and which executions are open keep the invariant. -/
theorem CompInv.congr (h : CompInv s ex) {s' : Sys P St Dat Fr V} (hag : s'.ag = s.ag)
    (hopen : ∀ c, Open s' c ↔ Open s c) : CompInv s' ex where
  opn := fun a ra u ha ho => h.opn a ra u (hag ▸ ha) ((hopen _).mp ho)
  comp := fun a ra e u ha he hk hu => by
    obtain ⟨h1, h2, h3, h4⟩ := h.comp a ra e u (hag ▸ ha) he hk hu
    exact ⟨h1, h2, fun ho => h3 ((hopen _).mp ho), h4⟩
  lost := fun a ra u hx ha hne hst hl => by
    rcases h.lost a ra u hx (hag ▸ ha) hne hst hl with ho | hc
    · exact Or.inl ((hopen _).mpr ho)
    · exact Or.inr hc

theorem CompInv.tick (h : CompInv s ex) : CompInv s.tick ex :=
  h.congr rfl (fun _ => Iff.rfl)

theorem CompInv.userHeld (h : CompInv s ex) (f : Nat → List ExecId) : CompInv { s with userHeld := f } ex :=
  h.congr rfl (fun _ => Iff.rfl)

/-- Changing a native execution without changing its status. -/
theorem CompInv.setNat_keep (h : CompInv s ex) {b : ExecId} {n n' : NRec V} (hb : s.nat b = some n)
    (hst : n'.status = n.status) : CompInv (s.setNat b n') ex := by
  refine h.congr rfl (fun c => ?_)
  unfold Open
  simp only [Sys.setNat_ag, Sys.setNat_nat]
  by_cases hc : c = b
  · subst hc; simp [hb, NRec.Running, hst]
  · simp [hc]

theorem CompInv.setAwaiting (h : CompInv s ex) (b : ExecId) (w : Bool) : CompInv (setAwaiting s b w) ex := by
  unfold Entelia.setAwaiting
  cases hb : s.nat b with
  | none => exact h
  | some n => exact h.setNat_keep hb rfl

theorem open_setAg (s : Sys P St Dat Fr V) {a : ExecId} {r r' : ARec P St Dat Fr V} (ha : s.ag a = some r)
    (hrep : r'.reported = r.reported) (c : ExecId) : Open (s.setAg a r') c ↔ Open s c := by
  unfold Open
  simp only [Sys.setAg_ag, Sys.setAg_nat]
  by_cases hc : c = a
  · subst hc; simp [ha, hrep]
  · simp [hc]

/-- Replacing an agent's record without changing whether its end is reported, given the invariant's clauses for its
    new record. -/
theorem CompInv.setAg (h : CompInv s ex) {a : ExecId} {r r' : ARec P St Dat Fr V} (ha : s.ag a = some r)
    {ex' : ExecId → UUID → Prop} (hex : ∀ b w, b ≠ a → ¬ ex' b w → ¬ ex b w)
    (hrep : r'.reported = r.reported)
    (hA : ∀ u, Open s (a.child u) → u ∈ r'.started ∧ (r'.x.live u).isSome ∧ ¬ HasComp r'.q u)
    (hB : ∀ e u, e ∈ r'.q → e.kind = .completion → e.about = some u →
           u ∈ r'.started ∧ (r'.x.live u).isSome ∧ ¬ Open s (a.child u) ∧
           ∀ e' ∈ r'.q, e'.kind = .completion → e'.about = some u → e'.id = e.id)
    (hC : ∀ u, ¬ ex' a u → ¬ r'.x.life.IsEnded → u ∈ r'.started → (r'.x.live u).isSome →
           Open s (a.child u) ∨ HasComp r'.q u) :
    CompInv (s.setAg a r') ex' where
  opn := by
    intro b rb u hb ho
    rw [open_setAg s ha hrep] at ho
    simp only [Sys.setAg_ag] at hb; split at hb
    · next e => subst e; cases hb; exact hA u ho
    · exact h.opn b rb u hb ho
  comp := by
    intro b rb e u hb he hk hu
    rw [open_setAg s ha hrep]
    simp only [Sys.setAg_ag] at hb; split at hb
    · next e' => subst e'; cases hb; exact hB e u he hk hu
    · exact h.comp b rb e u hb he hk hu
  lost := by
    intro b rb u hx hb hne hst hl
    rw [open_setAg s ha hrep]
    simp only [Sys.setAg_ag] at hb; split at hb
    · next e => subst e; cases hb; exact hC u hx hne hst hl
    · next hba => exact h.lost b rb u (hex b u hba hx) hb hne hst hl

/-- Enqueueing an event that is not a completion. -/
theorem CompInv.enq (h : CompInv s ex) (c : ExecId) (e : Event ExecId (Msg V)) (hk : e.kind ≠ .completion) :
    CompInv (s.enq c e) ex := by
  unfold Sys.enq
  cases hc : s.ag c with
  | none => exact h
  | some r =>
    simp only
    refine h.setAg hc (fun _ _ _ hx => hx) rfl ?_ ?_ ?_
    · intro u ho
      obtain ⟨h1, h2, h3⟩ := h.opn c r u hc ho
      refine ⟨h1, h2, ?_⟩
      rintro ⟨e', he', hk', hu'⟩
      rcases List.mem_append.mp he' with he' | he'
      · exact h3 ⟨e', he', hk', hu'⟩
      · simp at he'; subst he'; exact hk hk'
    · intro e' u he' hk' hu'
      rcases List.mem_append.mp he' with he' | he'
      · obtain ⟨h1, h2, h3, h4⟩ := h.comp c r e' u hc he' hk' hu'
        refine ⟨h1, h2, h3, fun e'' he'' hk'' hu'' => ?_⟩
        rcases List.mem_append.mp he'' with he'' | he''
        · exact h4 e'' he'' hk'' hu''
        · simp at he''; subst he''; exact absurd hk'' hk
      · simp at he'; subst he'; exact absurd hk' hk
    · intro u hx hne hst hl
      rcases h.lost c r u hx hc hne hst hl with ho | ⟨e', he', hk', hu'⟩
      · exact Or.inl ho
      · exact Or.inr ⟨e', List.mem_append_left _ he', hk', hu'⟩

/-- The condition under which `u` of `a` may be completed: executed, live, its execution closed, no completion
    queued. -/
def Completable (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) : Prop :=
  ∀ ra, s.ag a = some ra → u ∈ ra.started ∧ (ra.x.live u).isSome ∧ ¬ Open s (a.child u) ∧ ¬ HasComp ra.q u

/-- Completing `u` of `a` lifts the exception for `(a, u)`. -/
theorem CompInv.enqComp (h : CompInv s ex) (a : ExecId) (u : UUID) (m : Msg V) (hc : Completable s a u) :
    CompInv (s.tick.enq a (mkEv s.evNext .completion (some u) none m))
      (fun a' u' => ex a' u' ∧ ¬ (a' = a ∧ u' = u)) := by
  have ht := h.tick
  unfold Sys.enq
  cases ha : s.tick.ag a with
  | none =>
    refine ⟨ht.opn, ht.comp, ?_⟩
    intro a' ra u' hx ha' hne hst hl
    by_cases e : a' = a ∧ u' = u
    · obtain ⟨rfl, rfl⟩ := e; simp only [Sys.tick_ag] at ha ha'; rw [ha] at ha'; cases ha'
    · exact ht.lost a' ra u' (fun hx' => hx ⟨hx', e⟩) ha' hne hst hl
  | some r =>
    simp only
    obtain ⟨h1, h2, h3, h4⟩ := hc r ha
    have hopen : ∀ c, Open s.tick c ↔ Open s c := fun _ => Iff.rfl
    refine (ht.setAg ha (fun b w hb hx hx' => hx ⟨hx', fun ⟨e1, _⟩ => hb e1⟩) rfl ?_ ?_ ?_)
    · intro w ho
      obtain ⟨g1, g2, g3⟩ := ht.opn a r w ha ho
      refine ⟨g1, g2, ?_⟩
      rintro ⟨e', he', hk', hu'⟩
      rcases List.mem_append.mp he' with he' | he'
      · exact g3 ⟨e', he', hk', hu'⟩
      · simp at he'; subst he'; simp [mkEv] at hu'; subst hu'; exact h3 ho
    · intro e w he hk hw
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g1, g2, g3, g4⟩ := ht.comp a r e w ha he hk hw
        refine ⟨g1, g2, g3, fun e' he' hk' hw' => ?_⟩
        rcases List.mem_append.mp he' with he' | he'
        · exact g4 e' he' hk' hw'
        · simp at he'; subst he'; simp [mkEv] at hw'; subst hw'; exact absurd ⟨e, he, hk, hw⟩ h4
      · simp at he; subst he; simp [mkEv] at hw; subst hw
        refine ⟨h1, h2, h3, fun e' he' hk' hw' => ?_⟩
        rcases List.mem_append.mp he' with he' | he'
        · exact absurd ⟨e', he', hk', hw'⟩ h4
        · simp at he'; subst he'; rfl
    · intro w hx hne hst hl
      by_cases hw : w = u
      · subst hw; exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
      · rcases ht.lost a r w (fun hx' => hx ⟨hx', fun ⟨_, e2⟩ => hw e2⟩) ha hne hst hl with ho | ⟨e', he', hk', hu'⟩
        · exact Or.inl ho
        · exact Or.inr ⟨e', List.mem_append_left _ he', hk', hu'⟩

theorem CompInv.complete (h : CompInv s ex) (a : ExecId) (u : UUID) (o : Outcome) (hc : Completable s a u) :
    CompInv (complete s a u o) (fun a' u' => ex a' u' ∧ ¬ (a' = a ∧ u' = u)) :=
  h.enqComp a u _ hc

/-- Closing executions: agent records keep their queues, contexts and executed requests, no execution opens, and the
    executions that close are `cl`'s. -/
theorem CompInv.close (h : CompInv s ex) {s' : Sys P St Dat Fr V}
    (hag : ∀ c r', s'.ag c = some r' → ∃ r, s.ag c = some r ∧ r'.q = r.q ∧ r'.x = r.x ∧ r'.started = r.started)
    (hopen : ∀ c, Open s' c → Open s c) {cl : ExecId → UUID → Prop}
    (hcl : ∀ b w, Open s (b.child w) → ¬ Open s' (b.child w) → cl b w) :
    CompInv s' (fun b w => ex b w ∨ cl b w) where
  opn := by
    intro b rb u hb ho
    obtain ⟨r, hr, hq, hx, hst⟩ := hag b rb hb
    rw [hq, hx, hst]; exact h.opn b r u hr (hopen _ ho)
  comp := by
    intro b rb e u hb he hk hu
    obtain ⟨r, hr, hq, hx, hst⟩ := hag b rb hb
    rw [hq] at he ⊢; rw [hx, hst]
    obtain ⟨h1, h2, h3, h4⟩ := h.comp b r e u hr he hk hu
    exact ⟨h1, h2, fun ho => h3 (hopen _ ho), h4⟩
  lost := by
    intro b rb u hx hb hne hst hl
    obtain ⟨r, hr, hq, hx', hst'⟩ := hag b rb hb
    rw [hq]
    rw [hx'] at hne hl; rw [hst'] at hst
    rcases h.lost b r u (fun he => hx (Or.inl he)) hr hne hst hl with ho | hc
    · by_cases ho' : Open s' (b.child u)
      · exact Or.inl ho'
      · exact absurd (Or.inr (hcl b u ho ho')) hx
    · exact Or.inr hc

/-- Settling a native execution closes it. -/
theorem CompInv.closeNat (h : CompInv s ex) {a : ExecId} {u : UUID} {n : NRec V} (hn : s.nat (a.child u) = some n)
    (o : Outcome) :
    CompInv (s.setNat (a.child u) { n with status := some o, awaiting := false })
      (fun b w => ex b w ∨ (b = a ∧ w = u)) := by
  refine h.close (cl := fun b w => b = a ∧ w = u) ?_ ?_ ?_
  · intro c r' hc; simp only [Sys.setNat_ag] at hc; exact ⟨r', hc, rfl, rfl, rfl⟩
  · intro c ho
    unfold Open at ho ⊢
    simp only [Sys.setNat_ag, Sys.setNat_nat] at ho
    rcases ho with ho | ⟨m, hm, hrun⟩
    · exact Or.inl ho
    · split at hm
      · cases hm; simp [NRec.Running] at hrun
      · exact Or.inr ⟨m, hm, hrun⟩
  · intro b w ho ho'
    by_cases e : b.child w = a.child u
    · exact child_injective e
    · exfalso; apply ho'
      unfold Open at ho ⊢
      simp only [Sys.setNat_ag, Sys.setNat_nat, e, if_false]
      exact ho

/-- Reporting an agent's end closes it. -/
theorem CompInv.closeAg (h : CompInv s ex) {a : ExecId} {u : UUID} {r : ARec P St Dat Fr V}
    (hr : s.ag (a.child u) = some r) (hn : s.nat (a.child u) = none) :
    CompInv (s.setAg (a.child u) { r with reported := true }) (fun b w => ex b w ∨ (b = a ∧ w = u)) := by
  refine h.close (cl := fun b w => b = a ∧ w = u) ?_ ?_ ?_
  · intro c r' hc
    simp only [Sys.setAg_ag] at hc; split at hc
    · next e => subst e; cases hc; exact ⟨r, hr, rfl, rfl, rfl⟩
    · exact ⟨r', hc, rfl, rfl, rfl⟩
  · intro c ho
    unfold Open at ho ⊢
    simp only [Sys.setAg_ag, Sys.setAg_nat] at ho
    rcases ho with ⟨rc, hc, hrep⟩ | ho
    · split at hc
      · cases hc; simp at hrep
      · exact Or.inl ⟨rc, hc, hrep⟩
    · exact Or.inr ho
  · intro b w ho ho'
    by_cases e : b.child w = a.child u
    · exact child_injective e
    · exfalso; apply ho'
      unfold Open at ho ⊢
      simp only [Sys.setAg_ag, Sys.setAg_nat, e, if_false]
      exact ho

/-- A delivery of a fresh event that is not a completion. -/
theorem CompInv.send1 (h : CompInv s ex) (b : ExecId) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V)
    (hk : k ≠ .completion) : CompInv (send1 s b k ab rt m) ex := by
  unfold Entelia.send1
  have ht := h.tick
  rcases deliver_cases s.tick b (mkEv s.evNext k ab rt m) with
    ⟨r, hr, _, he⟩ | ⟨n, _, hn, _, _, he⟩ | ⟨n, u, hna, hn, hrun, _, hl, he⟩ | he <;> rw [he]
  · have : s.tick.setAg b { r with q := r.q ++ [mkEv s.evNext k ab rt m] } = s.tick.enq b (mkEv s.evNext k ab rt m) := by
      simp [Sys.enq, hr]
    rw [this]; exact ht.enq _ _ (by simpa using hk)
  · exact ht.setNat_keep hn rfl
  · obtain ⟨a, rfl⟩ : ∃ a : ExecId, a.child u = b := ⟨_, child_of_last b u hl⟩
    have hpar : (⟨(a.child u).user, (a.child u).path.dropLast⟩ : ExecId) = a := by simp [ExecId.child]
    rw [hpar]
    have h1 := ht.closeNat hn ((mkEv s.evNext k ab rt m).payload.out.getD .ok)
    have hopen : Open s.tick (a.child u) := Or.inr ⟨n, hn, hrun⟩
    have hcomp : Completable (s.tick.setNat (a.child u) { n with status := some ((mkEv s.evNext k ab rt m).payload.out.getD .ok), awaiting := false }) a u := by
      intro ra hra
      simp only [Sys.setNat_ag] at hra
      obtain ⟨g1, g2, g3⟩ := ht.opn a ra u hra hopen
      refine ⟨g1, g2, ?_, g3⟩
      unfold Open; simp only [Sys.setNat_ag, Sys.setNat_nat, hna]
      rintro (⟨rc, hc, _⟩ | ⟨m', hm', hrun'⟩)
      · cases hc
      · cases hm'; simp [NRec.Running] at hrun'
    have h2 := h1.enqComp a u (compMsg (a.child u) ((mkEv s.evNext k ab rt m).payload.out.getD Outcome.ok)
      (mkEv s.evNext k ab rt m).payload.body) hcomp
    refine h2.mono (fun a' u' hx => ?_)
    rcases hx with ⟨hx | hx, hne⟩
    · exact hx
    · exact absurd hx hne
  · exact ht

theorem CompInv.cancel (h : CompInv s ex) (src c : ExecId) : CompInv (cancel s src c) ex := by
  unfold Entelia.cancel
  exact (h.send1 _ _ _ _ _ (by simp)).setAwaiting _ _

/-- `X` is a delivery step from `s` that leaves `(a, u)` alone: `a.child u` does not exist in either, and `a`'s record
    keeps its executed requests and live table and gains no completion of `u`. -/
structure Mild (s X : Sys P St Dat Fr V) (a : ExecId) (u : UUID) : Prop where
  ag0  : X.ag (a.child u) = none
  nat0 : X.nat (a.child u) = none
  recs : ∀ ra', X.ag a = some ra' → ∃ ra, s.ag a = some ra ∧ ra'.started = ra.started ∧ ra'.x.live = ra.x.live ∧
           (HasComp ra'.q u → HasComp ra.q u)

theorem not_open_of (X : Sys P St Dat Fr V) (c : ExecId) (h1 : X.ag c = none) (h2 : X.nat c = none) : ¬ Open X c := by
  rintro (⟨r, hr, _⟩ | ⟨n, hn, _⟩)
  · rw [h1] at hr; cases hr
  · rw [h2] at hn; cases hn

theorem Mild.completable {X : Sys P St Dat Fr V} {a : ExecId} {u : UUID} (h : Mild s X a u)
    (hc : Completable s a u) : Completable X a u := by
  intro ra' hra'
  obtain ⟨ra, hra, hst, hlv, hhc⟩ := h.recs ra' hra'
  obtain ⟨g1, g2, -, g4⟩ := hc ra hra
  exact ⟨hst ▸ g1, by rw [hlv]; exact g2, not_open_of X _ h.ag0 h.nat0, fun hh => g4 (hhc hh)⟩

theorem Mild.trans {X Y : Sys P St Dat Fr V} {a : ExecId} {u : UUID} (h1 : Mild s X a u) (h2 : Mild X Y a u) :
    Mild s Y a u where
  ag0 := h2.ag0
  nat0 := h2.nat0
  recs := by
    intro ry hy
    obtain ⟨rx, hx, s2, l2, c2⟩ := h2.recs ry hy
    obtain ⟨r, hr, s1, l1, c1⟩ := h1.recs rx hx
    exact ⟨r, hr, s2.trans s1, l2.trans l1, fun hh => c1 (c2 hh)⟩

theorem mild_refl (hab : s.ag (a.child u) = none) (han : s.nat (a.child u) = none) : Mild s s a u :=
  ⟨hab, han, fun ra h => ⟨ra, h, rfl, rfl, id⟩⟩

theorem mild_setAwaiting {a : ExecId} {u : UUID} (hab : s.ag (a.child u) = none) (han : s.nat (a.child u) = none)
    (b : ExecId) (w : Bool) : Mild s (setAwaiting s b w) a u :=
  ⟨by simp [hab], by rw [setAwaiting_nat]; split <;> simp [han], fun ra h => ⟨ra, by simpa using h, rfl, rfl, id⟩⟩

theorem mild_send1 {a : ExecId} {u : UUID} (hab : s.ag (a.child u) = none) (han : s.nat (a.child u) = none)
    (b : ExecId) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V) (hk : k ≠ .completion) :
    Mild s (send1 s b k ab rt m) a u := by
  unfold Entelia.send1
  rcases deliver_cases s.tick b (mkEv s.evNext k ab rt m) with
    ⟨r, hr, _, he⟩ | ⟨n, _, hn, _, _, he⟩ | ⟨n, u', hna, hn, hrun, _, hl, he⟩ | he <;> rw [he]
  · have hb : b ≠ a.child u := by intro e; subst e; simp [hab] at hr
    refine ⟨by simp [Ne.symm hb, hab], by simp [han], fun ra' h => ?_⟩
    simp only [Sys.setAg_ag] at h; split at h
    · next e =>
      subst e; cases h
      refine ⟨r, hr, rfl, rfl, fun ⟨e', he', hk', hu'⟩ => ?_⟩
      rcases List.mem_append.mp he' with he' | he'
      · exact ⟨e', he', hk', hu'⟩
      · simp at he'; subst he'; exact absurd hk' hk
    · exact ⟨ra', h, rfl, rfl, id⟩
  · have hb : b ≠ a.child u := by intro e; subst e; simp [han] at hn
    exact ⟨by simp [hab], by simp [Ne.symm hb, han], fun ra' h => ⟨ra', by simpa using h, rfl, rfl, id⟩⟩
  · have hb : b ≠ a.child u := by intro e; subst e; simp [han] at hn
    refine ⟨by simp [Sys.enq_ag, hab], by simp [Ne.symm hb, han], fun ra' h => ?_⟩
    rw [Sys.enq_ag] at h
    split at h
    · next e =>
      simp only [Sys.tick_ag, Sys.setNat_ag] at h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨r, hr, rfl, rfl, fun ⟨e', he', hk', hu'⟩ => ?_⟩
      rcases List.mem_append.mp he' with he' | he'
      · exact ⟨e', he', hk', hu'⟩
      · simp at he'; subst he'
        simp [mkEv] at hu'; subst hu'
        exfalso; apply hb
        rw [← child_of_last b u' hl, ← e]
    · exact ⟨ra', by simpa using h, rfl, rfl, id⟩
  · exact ⟨by simp [hab], by simp [han], fun ra' h => ⟨ra', by simpa using h, rfl, rfl, id⟩⟩

theorem mild_cancel {a : ExecId} {u : UUID} (hab : s.ag (a.child u) = none) (han : s.nat (a.child u) = none)
    (src c : ExecId) : Mild s (cancel s src c) a u := by
  unfold Entelia.cancel
  have h1 := mild_send1 hab han c .message none none
    { origin := .exec src, sender := .exec src, out := some .cancelled, body := none } (by simp)
  exact h1.trans (mild_setAwaiting h1.ag0 h1.nat0 _ _)

/-- Executing a send: deliver, then complete `u` of `a`. -/
theorem CompInv.sendAndComplete (h : CompInv s ex) {a : ExecId} {u : UUID} (hc : Completable s a u)
    (hab : s.ag (a.child u) = none) (han : s.nat (a.child u) = none) (b : ExecId) (k : Kind) (rt : Option ExecId)
    (ans : Bool) (m : Msg V) (hk : k ≠ .completion) :
    CompInv (sendAndComplete s a u b k rt ans m) (fun a' u' => ex a' u' ∧ ¬ (a' = a ∧ u' = u)) := by
  unfold Entelia.sendAndComplete
  split
  · exact (h.send1 _ _ _ _ _ hk).complete _ _ _ ((mild_send1 hab han b k none rt m hk).completable hc)
  · cases rt with
    | none => exact h.complete _ _ _ hc
    | some c => exact (h.cancel _ _).complete _ _ _ ((mild_cancel hab han _ c).completable hc)

/-- Opening a new execution `c` whose requester (if an agent) has `c`'s invocation executed, live and uncompleted. -/
theorem CompInv.openExec (h : CompInv s ex) {s' : Sys P St Dat Fr V} {c : ExecId}
    (hag : ∀ d r', s'.ag d = some r' → (d = c ∧ r'.q = [] ∧ r'.started = []) ∨ s.ag d = some r')
    (hold : ∀ d r, s.ag d = some r → d ≠ c → s'.ag d = some r)
    (hopen : ∀ d, Open s' d ↔ Open s d ∨ d = c)
    (hpar : ∀ p w rp, p.child w = c → s.ag p = some rp →
      w ∈ rp.started ∧ (rp.x.live w).isSome ∧ ¬ HasComp rp.q w)
    (hkids : ∀ w, ¬ Open s' (c.child w)) (hc0 : s.ag c = none) :
    CompInv s' (fun p w => ex p w ∧ p.child w ≠ c) where
  opn := by
    intro p rp w hp ho
    rcases hag p rp hp with ⟨rfl, -⟩ | hp'
    · exact absurd ho (hkids w)
    · rcases (hopen _).mp ho with ho | he
      · exact h.opn p rp w hp' ho
      · exact hpar p w rp he hp'
  comp := by
    intro p rp e w hp he hk hw
    rcases hag p rp hp with ⟨rfl, hq, -⟩ | hp'
    · rw [hq] at he; cases he
    · obtain ⟨g1, g2, g3, g4⟩ := h.comp p rp e w hp' he hk hw
      refine ⟨g1, g2, fun ho => ?_, g4⟩
      rcases (hopen _).mp ho with ho | hcw
      · exact g3 ho
      · exact (hpar p w rp hcw hp').2.2 ⟨e, he, hk, hw⟩
  lost := by
    intro p rp w hx hp hne hst hl
    rcases hag p rp hp with ⟨rfl, -, hs⟩ | hp'
    · rw [hs] at hst; cases hst
    · by_cases hcw : p.child w = c
      · exact Or.inl ((hopen _).mpr (Or.inr hcw))
      · rcases h.lost p rp w (fun he => hx ⟨he, hcw⟩) hp' hne hst hl with ho | hh
        · exact Or.inl ((hopen _).mpr (Or.inl ho))
        · exact Or.inr hh

/-- Dropping exceptions at requesters that are not agents. -/
theorem CompInv.dropEx (h : CompInv s ex) {ex' : ExecId → UUID → Prop}
    (hx : ∀ p w, ex p w → ex' p w ∨ s.ag p = none) : CompInv s ex' := by
  refine ⟨h.opn, h.comp, fun p rp w hn hp hne hst hl => ?_⟩
  refine h.lost p rp w (fun he => ?_) hp hne hst hl
  rcases hx p w he with h1 | h1
  · exact hn h1
  · rw [h1] at hp; cases hp

theorem prefix_concat {α : Type} {l xs : List α} {u : α} (h : l <+: xs ++ [u]) : l <+: xs ∨ l = xs ++ [u] := by
  obtain ⟨t, ht⟩ := h
  rcases List.eq_nil_or_concat t with rfl | ⟨t', v, rfl⟩
  · right; simpa using ht
  · left
    simp only [List.concat_eq_append, ← List.append_assoc] at ht
    obtain ⟨h1, -⟩ := List.append_inj' ht rfl
    exact ⟨t', h1⟩

theorem killS_ag (s : Sys P St Dat Fr V) (b c : ExecId) :
    (killS s b).ag c = (s.ag c).map (fun r =>
      if b.user = c.user ∧ b.path <+: c.path ∧ ¬ r.x.life.IsEnded then
        { r with x := { r.x with life := .ended .cancelled } } else r) := by
  simp only [killS]; cases s.ag c with
  | none => rfl
  | some r => simp only [Option.map_some]; split <;> rfl

theorem killS_nat (s : Sys P St Dat Fr V) (b c : ExecId) :
    (killS s b).nat c = (s.nat c).map (fun n =>
      if b.user = c.user ∧ b.path <+: c.path ∧ n.Running then { n with status := some .cancelled, awaiting := false }
      else n) := by
  simp only [killS]; cases s.nat c with
  | none => rfl
  | some r => simp only [Option.map_some]; split <;> rfl

/-- KILL closes the native executions of the subtree; every agent it touches ends. -/
theorem CompInv.kill (h : CompInv s ex) (h0 : Inv0 s) (b : ExecId) (hb : (s.ag b).isSome) :
    CompInv (killS s b) ex := by
  have hopen : ∀ c, Open (killS s b) c → Open s c := by
    intro c ho
    unfold Open at ho ⊢
    rw [killS_ag, killS_nat] at ho
    rcases ho with ⟨rc, hc, hrep⟩ | ⟨n, hn, hrun⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hc
      left; refine ⟨r, hr, ?_⟩; split at hrep <;> exact hrep
    · obtain ⟨n0, hn0, rfl⟩ := Option.map_eq_some_iff.mp hn
      right; refine ⟨n0, hn0, ?_⟩; split at hrun
      · simp [NRec.Running] at hrun
      · exact hrun
  have hrec : ∀ c r', (killS s b).ag c = some r' →
      ∃ r, s.ag c = some r ∧ r'.q = r.q ∧ r'.x.live = r.x.live ∧ r'.started = r.started ∧
        (¬ r'.x.life.IsEnded → ¬ r.x.life.IsEnded ∧ ¬ (b.user = c.user ∧ b.path <+: c.path)) := by
    intro c r' hc
    rw [killS_ag] at hc
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine ⟨r, hr, ?_⟩
    split
    · next hk => exact ⟨rfl, rfl, rfl, fun hn => absurd trivial hn⟩
    · next hk =>
      refine ⟨rfl, rfl, rfl, fun hn => ⟨hn, fun hsub => hk ⟨hsub.1, hsub.2, hn⟩⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ra u ha ho
    obtain ⟨r, hr, hq, hl, hst, -⟩ := hrec a ra ha
    rw [hq, hl, hst]; exact h.opn a r u hr (hopen _ ho)
  · intro a ra e u ha he hk hu
    obtain ⟨r, hr, hq, hl, hst, -⟩ := hrec a ra ha
    rw [hq] at he ⊢; rw [hl, hst]
    obtain ⟨g1, g2, g3, g4⟩ := h.comp a r e u hr he hk hu
    exact ⟨g1, g2, fun ho => g3 (hopen _ ho), g4⟩
  · intro a ra u hx ha hne hst hl
    obtain ⟨r, hr, hq, hl', hst', hend⟩ := hrec a ra ha
    obtain ⟨hne', hsub⟩ := hend hne
    rw [hq]; rw [hl'] at hl; rw [hst'] at hst
    rcases h.lost a r u hx hr hne' hst hl with ho | hh
    · left
      rcases ho with ⟨rc, hc, hrep⟩ | ⟨n, hn, hrun⟩
      · left
        simp only [killS, hc]
        by_cases hk : b.user = (a.child u).user ∧ b.path <+: (a.child u).path ∧ ¬rc.x.life.IsEnded
        · exact ⟨_, if_pos hk, hrep⟩
        · exact ⟨_, if_neg hk, hrep⟩
      · right
        simp only [killS, hn]
        by_cases hk : b.user = (a.child u).user ∧ b.path <+: (a.child u).path ∧ n.Running
        · exfalso
          exfalso
          obtain ⟨hu, hp, -⟩ := hk
          rcases prefix_concat (show b.path <+: a.path ++ [u] from hp) with hp' | hp'
          · exact hsub ⟨hu, hp'⟩
          · obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp hb
            have hbc : b = a.child u := by
              cases b; simp only [ExecId.child] at hu hp' ⊢; rw [hu, hp']
            rw [hbc] at hrb; rw [h0.disj _ _ hrb] at hn; cases hn
        · exact ⟨_, if_neg hk, hrun⟩
    · exact Or.inr hh

theorem ids_disjoint {qs rest : Queue ExecId (Msg V)} (h : (qs ++ rest).ids.Nodup) {e1 e2 : Event ExecId (Msg V)}
    (h1 : e1 ∈ qs) (h2 : e2 ∈ rest) : e1.id ≠ e2.id := by
  unfold Queue.ids at h; rw [List.map_append] at h
  exact (List.nodup_append.mp h).2.2 _ (List.mem_map_of_mem h1) _ (List.mem_map_of_mem h2)

/-- A transition keeps the invariant: it never retires, and new requests are unexecuted. -/
theorem CompInv.trans (h : CompInv s ex) (h0 : Inv0 s) {a : ExecId} {r : ARec P St Dat Fr V}
    (ha : s.ag a = some r) (hc : r.x.life.Computes) {x' : Ctx ExecId St Dat (Eff P V) (Msg V) Fr}
    (hv : ValidT r.x x') : CompInv (s.setAg a { r with x := x' }) ex := by
  have hok := h0.recs a r ha
  refine h.setAg ha (fun _ _ _ hx => hx) rfl ?_ ?_ ?_
  · intro u ho
    obtain ⟨g1, g2, g3⟩ := h.opn a r u ha ho
    exact ⟨g1, by simp only; rw [hv.liveKeep u g2]; exact g2, g3⟩
  · intro e u he hk hu
    obtain ⟨g1, g2, g3, g4⟩ := h.comp a r e u ha he hk hu
    exact ⟨g1, by simp only; rw [hv.liveKeep u g2]; exact g2, g3, g4⟩
  · intro u hx _ hst hl
    have hl0 : (r.x.live u).isSome := by
      cases h1 : r.x.live u with
      | some _ => rfl
      | none =>
        exfalso
        have := (hv.liveNew u h1 hl).1
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hok.startedLt u hst) this)
    have hne : ¬ r.x.life.IsEnded := by
      intro he; cases hl' : r.x.life <;> simp_all [Life.Computes, Life.IsEnded]
    exact h.lost a r u hx ha hne hst hl0

/-- A handler keeps the invariant: it retires a promise exactly when it consumes its (unique) completion. -/
theorem CompInv.handle (h : CompInv s ex) (h0 : Inv0 s) {a : ExecId} {r : ARec P St Dat Fr V}
    (ha : s.ag a = some r) {qs rest q' : Queue ExecId (Msg V)} (hq : r.q = qs ++ rest)
    {x' : Ctx ExecId St Dat (Eff P V) (Msg V) Fr} (hv : ValidH qs r.x q' x') :
    CompInv (s.setAg a { r with q := q' ++ rest, x := x' }) ex := by
  have hnd : (qs ++ rest).ids.Nodup := hq ▸ (h0.recs a r ha).nodup
  have hsub : (q' ++ rest).Sublist r.q := hq ▸ hv.queue.append (List.Sublist.refl _)
  -- a kept promise: no completion of it was disposed of
  have hkeep : ∀ u, (r.x.live u).isSome → ¬ (∃ e, Removed qs q' e ∧ e.kind = .completion ∧ e.about = some u) →
      (x'.live u).isSome := by
    intro u hl hn
    cases h1 : x'.live u with
    | some _ => rfl
    | none => exact absurd ((hv.retire u hl).mp h1) hn
  refine h.setAg ha (fun _ _ _ hx => hx) rfl ?_ ?_ ?_
  · intro u ho
    obtain ⟨g1, g2, g3⟩ := h.opn a r u ha ho
    refine ⟨g1, hkeep u g2 ?_, fun ⟨e, he, hk, hu⟩ => g3 ⟨e, hsub.subset he, hk, hu⟩⟩
    rintro ⟨e, ⟨he, -⟩, hk, hu⟩
    exact g3 ⟨e, hq ▸ List.mem_append_left _ he, hk, hu⟩
  · intro e u he hk hu
    obtain ⟨g1, g2, g3, g4⟩ := h.comp a r e u ha (hsub.subset he) hk hu
    refine ⟨g1, hkeep u g2 ?_, g3, fun e' he' hk' hu' => g4 e' (hsub.subset he') hk' hu'⟩
    rintro ⟨e'', ⟨he'', hid⟩, hk'', hu''⟩
    have hid' := g4 e'' (hq ▸ List.mem_append_left _ he'') hk'' hu''
    rcases List.mem_append.mp he with he | he
    · exact hid (hid' ▸ List.mem_map_of_mem he)
    · exact ids_disjoint hnd he'' he hid'
  · intro u hx hne hst hl
    have hl0 : (r.x.live u).isSome := by
      have := hv.liveKeep u hl; rw [this] at hl; exact hl
    have hne0 : ¬ r.x.life.IsEnded := by
      intro he'; exact hne (by simp only; rw [(hv.ended he').1]; exact he')
    rcases h.lost a r u hx ha hne0 hst hl0 with ho | ⟨e, he, hk, hu⟩
    · exact Or.inl ho
    · right
      rw [hq] at he
      rcases List.mem_append.mp he with he | he
      · by_cases hin : e ∈ q'
        · exact ⟨e, List.mem_append_left _ hin, hk, hu⟩
        · exfalso
          have hrem := removed_of_not_mem (ids_nodup_left hnd) hv.queue he hin
          have := (hv.retire u hl0).mpr ⟨e, hrem, hk, hu⟩
          rw [this] at hl; cases hl
      · exact ⟨e, List.mem_append_right _ he, hk, hu⟩

/-- An update of an agent's record that keeps everything the invariant reads, except that it may end. -/
theorem CompInv.keep (h : CompInv s ex) {a : ExecId} {r r' : ARec P St Dat Fr V} (ha : s.ag a = some r)
    (hrep : r'.reported = r.reported) (hq : ∀ u, HasComp r'.q u ↔ HasComp r.q u)
    (hqs : r'.q.Sublist r.q) (hlv : r'.x.live = r.x.live) (hst : r'.started = r.started)
    (hend : ¬ r'.x.life.IsEnded → ¬ r.x.life.IsEnded) :
    CompInv (s.setAg a r') ex := by
  refine h.setAg ha (fun _ _ _ hx => hx) hrep ?_ ?_ ?_
  · intro u ho
    obtain ⟨g1, g2, g3⟩ := h.opn a r u ha ho
    exact ⟨hst ▸ g1, hlv ▸ g2, fun hc => g3 ((hq u).mp hc)⟩
  · intro e u he hk hu
    obtain ⟨g1, g2, g3, g4⟩ := h.comp a r e u ha (hqs.subset he) hk hu
    exact ⟨hst ▸ g1, hlv ▸ g2, g3, fun e' he' => g4 e' (hqs.subset he')⟩
  · intro u hx hne hs hl
    rw [hst] at hs; rw [hlv] at hl
    rcases h.lost a r u hx ha (hend hne) hs hl with ho | hc
    · exact Or.inl ho
    · exact Or.inr ((hq u).mpr hc)

theorem no_kids (h0 : Inv0 s) {c : ExecId} (hc : s.ag c = none) (hp : c.path ≠ []) (w : UUID) :
    s.ag (c.child w) = none ∧ s.nat (c.child w) = none := by
  constructor
  · cases h1 : s.ag (c.child w) with
    | none => rfl
    | some r =>
      exfalso
      have hl : 2 ≤ (c.child w).path.length := by
        cases hpc : c.path with
        | nil => exact absurd hpc hp
        | cons x xs => simp [ExecId.child, hpc]
      obtain ⟨a', u', ra', he, ha', -⟩ := h0.agPar (c.child w) r h1 hl
      obtain ⟨rfl, -⟩ := child_injective he
      rw [hc] at ha'; cases ha'
  · cases h1 : s.nat (c.child w) with
    | none => rfl
    | some n =>
      exfalso
      obtain ⟨a', u', ra', he, ha', -⟩ := h0.natPar (c.child w) n h1
      obtain ⟨rfl, -⟩ := child_injective he
      rw [hc] at ha'; cases ha'

theorem child_path_ne (a : ExecId) (u : UUID) : (a.child u).path ≠ [] := by simp [ExecId.child]

end Prim

section Rules
variable (progs : P → Agent ExecId St Dat (Eff P V) (Msg V) Fr (Msg V)) (init : P → St × Dat)
variable {s : Sys P St Dat Fr V} {ex : ExecId → UUID → Prop}

theorem open_updAg_ne (X : Sys P St Dat Fr V) {c d : ExecId} (r : Option (ARec P St Dat Fr V)) (h : d ≠ c) :
    Open { X with ag := upd X.ag c r } d ↔ Open X d := by
  unfold Open; simp only [upd, if_neg h]

theorem open_setNat_ne (X : Sys P St Dat Fr V) {c d : ExecId} (n : NRec V) (h : d ≠ c) :
    Open (X.setNat c n) d ↔ Open X d := by
  unfold Open; simp only [Sys.setNat_ag, Sys.setNat_nat, if_neg h]

/-- Opening a fresh child `a.child u` of `s₁` (where `a`'s request `u` is completable) lifts `(a, u)`. -/
theorem CompInv.openChild {s₁ s' : Sys P St Dat Fr V} {a : ExecId} {u : UUID}
    (h : CompInv s₁ (fun b w => ex b w ∨ (b = a ∧ w = u))) (h0 : Inv0 s₁) (hc : Completable s₁ a u) (hfa : s₁.ag (a.child u) = none)
    (hag : ∀ d r', s'.ag d = some r' → (d = a.child u ∧ r'.q = [] ∧ r'.started = []) ∨ s₁.ag d = some r')
    (hold : ∀ d r, s₁.ag d = some r → d ≠ a.child u → s'.ag d = some r)
    (hopen : ∀ d, Open s' d ↔ Open s₁ d ∨ d = a.child u)
    (hsame : ∀ w, Open s' ((a.child u).child w) ↔ Open s₁ ((a.child u).child w)) :
    CompInv s' ex := by
  have h1 := h.openExec hag hold hopen ?_ ?_ hfa
  · refine h1.mono (fun b w hx => ?_)
    rcases hx with ⟨hx | ⟨hb, hw⟩, hne⟩
    · exact hx
    · exact absurd (by rw [hb, hw]) hne
  · intro p w rp he hp
    obtain ⟨rfl, rfl⟩ := child_injective he
    obtain ⟨g1, g2, -, g4⟩ := hc rp hp
    exact ⟨g1, g2, g4⟩
  · intro w ho
    rw [hsame] at ho
    obtain ⟨k1, k2⟩ := no_kids h0 hfa (child_path_ne a u) w
    exact not_open_of _ _ k1 k2 ho

theorem CompInv.execEff (h : CompInv s ex) (h0 : Inv0 s) {a : ExecId} {r : ARec P St Dat Fr V} {u : UUID}
    {v : Eff P V} (hr : s.ag a = some r) (hl : r.x.live u = some v) (hst : u ∉ r.started)
    (hfa : s.ag (a.child u) = none) (hfn : s.nat (a.child u) = none)
    (hask : ∀ b w q, v = .ask b w q →
      ∃ n, s.nat (a.child q) = some n ∧ n.Running ∧ n.kind = .reply ∧ n.awaiting = false) :
    CompInv (execEff init s a r u v) ex := by
  let r1 : ARec P St Dat Fr V := { r with started := u :: r.started }
  have h1 : CompInv (s.setAg a r1) (fun b w => ex b w ∨ (b = a ∧ w = u)) := by
    refine h.setAg hr (fun b w hb hx hx' => hx (Or.inl hx')) rfl ?_ ?_ ?_
    · intro w ho
      obtain ⟨g1, g2, g3⟩ := h.opn a r w hr ho
      exact ⟨List.mem_cons_of_mem _ g1, g2, g3⟩
    · intro e w he hk hw
      obtain ⟨g1, g2, g3, g4⟩ := h.comp a r e w hr he hk hw
      exact ⟨List.mem_cons_of_mem _ g1, g2, g3, g4⟩
    · intro w hx hne hs hlw
      have hwu : w ≠ u := fun e => hx (Or.inr ⟨rfl, e⟩)
      have hs' : w ∈ r.started := by
        rcases List.mem_cons.mp hs with e | e
        · exact absurd e hwu
        · exact e
      exact h.lost a r w (fun e => hx (Or.inl e)) hr hne hs' hlw
  have hab1 : (s.setAg a r1).ag (a.child u) = none := by simp [hfa]
  have han1 : (s.setAg a r1).nat (a.child u) = none := by simp [hfn]
  have hc1 : Completable (s.setAg a r1) a u := by
    intro ra hra
    simp only [Sys.setAg_ag, if_pos rfl] at hra; cases hra
    refine ⟨List.mem_cons_self, by rw [hl]; rfl, not_open_of _ _ hab1 han1, fun ⟨e, he, hk, hu⟩ => ?_⟩
    exact hst (h.comp a r e u hr he hk hu).1
  have h01 : Inv0 (s.setAg a r1) := by
    have hok := h0.recs a r hr
    refine h0.setAg hr (fun w hw => List.mem_cons_of_mem _ hw) (hok.of (List.Sublist.refl _) hok.liveLt ?_ hok.refused)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hok.liveLt w (by rw [hl]; rfl)
    · exact hok.startedLt w hw
  have fin : ∀ ex', (∀ b w, ex' b w → (ex b w ∨ (b = a ∧ w = u)) ∧ ¬ (b = a ∧ w = u)) →
      ∀ X : Sys P St Dat Fr V, CompInv X ex' → CompInv X ex := by
    intro ex' hex X hX
    refine hX.mono (fun b w hx => ?_)
    obtain ⟨hx | hx, hn⟩ := hex b w hx
    · exact hx
    · exact absurd hx hn
  have fin' := fin _ (fun b w hx => hx)
  unfold Entelia.execEff
  cases v with
  | create p =>
    refine h1.openChild h01 hc1 hab1 ?_ ?_ ?_ ?_
    · intro d r' hd; simp only [upd] at hd; split at hd
      · next e => cases hd; exact Or.inl ⟨e, rfl, rfl⟩
      · exact Or.inr hd
    · intro d r hd hne; simp only [upd, if_neg hne]; exact hd
    · intro d
      by_cases e : d = a.child u
      · subst e
        exact ⟨fun _ => Or.inr rfl, fun _ => Or.inl ⟨newRec init p, by simp only [upd, if_pos rfl, if_true], rfl⟩⟩
      · rw [open_updAg_ne _ _ e]; exact ⟨Or.inl, fun h => h.resolve_right e⟩
    · intro w; exact open_updAg_ne _ _ (child_ne_self _ _)
  | native op =>
    refine h1.openChild h01 hc1 hab1 (fun d r' hd => Or.inr hd) (fun d r hd _ => hd) ?_ ?_
    · intro d
      by_cases e : d = a.child u
      · subst e
        exact ⟨fun _ => Or.inr rfl, fun _ => Or.inr ⟨newNat _ _, by simp only [Sys.setNat_nat, if_pos rfl, if_true]; rfl, rfl⟩⟩
      · rw [open_setNat_ne _ _ e]; exact ⟨Or.inl, fun h => h.resolve_right e⟩
    · intro w; exact open_setNat_ne _ _ (child_ne_self _ _)
  | reply =>
    refine h1.openChild h01 hc1 hab1 (fun d r' hd => Or.inr hd) (fun d r hd _ => hd) ?_ ?_
    · intro d
      by_cases e : d = a.child u
      · subst e
        exact ⟨fun _ => Or.inr rfl, fun _ => Or.inr ⟨newNat _ _, by simp only [Sys.setNat_nat, if_pos rfl, if_true]; rfl, rfl⟩⟩
      · rw [open_setNat_ne _ _ e]; exact ⟨Or.inl, fun h => h.resolve_right e⟩
    · intro w; exact open_setNat_ne _ _ (child_ne_self _ _)
  | send b w => exact fin' _ (h1.sendAndComplete hc1 hab1 han1 _ _ _ _ _ (by simp))
  | ask b w q =>
    simp only
    have h2 := fin' _ (h1.sendAndComplete hc1 hab1 han1 b .message (some (a.child q)) false
      { origin := .exec a, sender := .exec a, out := none, body := some w } (by simp))
    split
    · exact h2.setAwaiting _ _
    · exact h2
  | answer q w => exact (fin' _ (h1.sendAndComplete hc1 hab1 han1 _ _ _ _ _ (by simp))).setAwaiting _ _
  | forward q w =>
    simp only
    split
    · exact fin' _ (h1.sendAndComplete hc1 hab1 han1 _ _ _ _ _ (by simp))
    · refine fin' _ ((h1.userHeld _).complete _ _ _ ?_)
      intro ra hra; obtain ⟨g1, g2, -, g4⟩ := hc1 ra hra
      exact ⟨g1, g2, not_open_of _ _ hab1 han1, g4⟩
  | control b c =>
    simp only
    split
    · exact fin' _ (h1.sendAndComplete hc1 hab1 han1 _ _ _ _ _ (by simp))
    · exact fin' _ (h1.complete _ _ _ hc1)

theorem noEx_of {X : Sys P St Dat Fr V} {ex' : ExecId → UUID → Prop} (h : CompInv X ex')
    (hx : ∀ b w, ex' b w → False) : CompInv X NoEx :=
  h.mono (fun b w e => (hx b w e).elim)

theorem compInv_step {s s' : Sys P St Dat Fr V} (h : CompInv s NoEx) (h0 : Inv0 s)
    (hs : SStep progs init s s') : CompInv s' NoEx := by
  cases hs with
  | trans a r hr hc hv => exact h.trans h0 hr hc hv
  | handle a r qs rest hr hq hv => exact h.handle h0 hr hq hv
  | finish a r o hr hl _ _ _ =>
    exact h.keep hr rfl (fun _ => Iff.rfl) (List.Sublist.refl _) rfl rfl
      (fun _ he => by rw [hl] at he; exact he)
  | exec a r u v hr hl hst _ hfa hfn hask => exact h.execEff init h0 hr hl hst hfa hfn hask
  | report a u r o hr _ hrep =>
    have hn := h0.disj _ _ hr
    have h1 := h.closeAg hr hn
    refine noEx_of (h1.complete a u o ?_) (fun b w ⟨hx, hne⟩ => ?_)
    · intro ra hra
      simp only [Sys.setAg_ag, if_neg (self_ne_child a u)] at hra
      obtain ⟨g1, g2, g3⟩ := h.opn a ra u hra (Or.inl ⟨r, hr, hrep⟩)
      refine ⟨g1, g2, ?_, g3⟩
      rintro (⟨rc, hc, hrc⟩ | ⟨m, hm, _⟩)
      · simp only [Sys.setAg_ag, if_pos rfl] at hc; cases hc; simp at hrc
      · simp only [Sys.setAg_nat, hn] at hm; cases hm
    · rcases hx with hx | hx
      · exact hx
      · exact hne hx
  | reportRoot b r o hr hlen _ hrep =>
    have hn := h0.disj _ _ hr
    have h1 := h.close (s' := s.setAg b { r with reported := true }) (cl := fun p w => p.child w = b) ?_ ?_ ?_
    · refine (h1.dropEx (ex' := NoEx) (fun p w hx => ?_))
      rcases hx with hx | hx
      · exact hx.elim
      · right
        have hp : p.path = [] := by
          have := congrArg (fun e => e.path.length) hx
          simp [ExecId.child] at this; rw [hlen] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hpb : p ≠ b := by intro e; rw [← e] at hx; exact child_ne_self _ _ hx
        simp only [Sys.setAg_ag, if_neg hpb]
        cases hsp : s.ag p with
        | none => rfl
        | some rp => exact absurd hp (h0.path p rp hsp)
    · intro c r' hc
      simp only [Sys.setAg_ag] at hc; split at hc
      · next e => subst e; cases hc; exact ⟨r, hr, rfl, rfl, rfl⟩
      · exact ⟨r', hc, rfl, rfl, rfl⟩
    · intro c ho
      unfold Open at ho ⊢
      simp only [Sys.setAg_ag, Sys.setAg_nat] at ho
      rcases ho with ⟨rc, hc, hrc⟩ | ho
      · split at hc
        · cases hc; simp at hrc
        · exact Or.inl ⟨rc, hc, hrc⟩
      · exact Or.inr ho
    · intro p w ho ho'
      by_cases e : p.child w = b
      · exact e
      · exfalso; apply ho'
        unfold Open at ho ⊢
        simp only [Sys.setAg_ag, Sys.setAg_nat, e, if_false]
        exact ho
  | kill b hb => exact h.kill h0 b hb
  | refuseQueued a r e c hr _ he hc _ =>
    have hok := h0.recs a r hr
    apply CompInv.cancel
    refine h.keep hr rfl (fun u => ⟨fun ⟨e', he', hk, hu⟩ => ⟨e', (List.mem_filter.mp he').1, hk, hu⟩,
      fun ⟨e', he', hk, hu⟩ => ⟨e', List.mem_filter.mpr ⟨he', ?_⟩, hk, hu⟩⟩) List.filter_sublist rfl rfl id
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    intro hid
    have : e' = e := nodup_map_inj hok.nodup he' he hid
    subst this
    rw [(hok.comp e' he' hk).1] at hc; cases hc
  | refuseHeld a r c hr _ _ _ =>
    apply CompInv.cancel
    exact h.keep hr rfl (fun _ => Iff.rfl) (List.Sublist.refl _) rfl rfl id
  | nAccept b n e hn _ _ => exact h.setNat_keep hn rfl
  | nReject b n e hn _ _ =>
    split
    · apply CompInv.cancel; exact h.setNat_keep hn rfl
    · exact h.setNat_keep hn rfl
  | nEmit a u n w _ _ _ => exact h.send1 _ _ _ _ _ (by simp)
  | nAsk a u n w hn _ _ _ _ =>
    have h1 := h.send1 a .message (some u) (some (a.child u))
      { origin := .exec (a.child u), sender := .exec (a.child u), out := none, body := some w } (by simp)
    refine h1.setNat_keep (n := n) ?_ rfl
    rw [send1_nat_ne _ _ _ _ _ _ _ (child_ne_self a u)]; exact hn
  | nAnswer b n c w hn _ _ =>
    refine CompInv.setAwaiting (CompInv.send1 ?_ _ _ _ _ _ ?_) _ _
    · exact h.setNat_keep hn rfl
    · simp
  | settle a u n o hn hrun _ =>
    have h1 := h.closeNat hn o
    have hna : s.ag (a.child u) = none := by
      cases h' : s.ag (a.child u) with
      | none => rfl
      | some r' => rw [h0.disj _ _ h'] at hn; cases hn
    refine noEx_of (h1.complete a u o ?_) (fun b w ⟨hx, hne⟩ => ?_)
    · intro ra hra
      simp only [Sys.setNat_ag] at hra
      obtain ⟨g1, g2, g3⟩ := h.opn a ra u hra (Or.inr ⟨n, hn, hrun⟩)
      refine ⟨g1, g2, ?_, g3⟩
      rintro (⟨rc, hc, _⟩ | ⟨m, hm, hm'⟩)
      · simp only [Sys.setNat_ag, hna] at hc; cases hc
      · simp only [Sys.setNat_nat, if_pos rfl] at hm; cases hm; simp [NRec.Running] at hm'
    · rcases hx with hx | hx
      · exact hx
      · exact hne hx
  | nRefuse b n c hn _ _ _ => apply CompInv.cancel; exact h.setNat_keep hn rfl
  | rootCreate n p hfa hfn =>
    have hroot : (⟨n, [s.uc n]⟩ : ExecId).path ≠ [] := by simp
    refine noEx_of (h.openExec (c := ⟨n, [s.uc n]⟩) ?_ ?_ ?_ ?_ ?_ hfa) (fun b w ⟨hx, _⟩ => hx)
    · intro d r' hd
      change upd s.ag ⟨n, [s.uc n]⟩ (some (newRec init p)) d = some r' at hd
      simp only [upd] at hd; split at hd
      · next e => cases hd; exact Or.inl ⟨e, rfl, rfl⟩
      · exact Or.inr hd
    · intro d r hd hne
      change upd s.ag ⟨n, [s.uc n]⟩ (some (newRec init p)) d = some r
      simp only [upd, if_neg hne]; exact hd
    · intro d
      by_cases e : d = ⟨n, [s.uc n]⟩
      · subst e
        refine ⟨fun _ => Or.inr rfl, fun _ => Or.inl ⟨newRec init p, ?_, rfl⟩⟩
        change upd s.ag _ (some (newRec init p)) _ = _
        simp only [upd, if_pos rfl, if_true]
      · unfold Open
        change ((∃ rc, upd s.ag _ (some (newRec init p)) d = some rc ∧ _) ∨ _) ↔ _
        simp only [upd, if_neg e]
        exact ⟨fun h => Or.inl h, fun h => h.resolve_right e⟩
    · intro q w rq he hq
      exfalso
      have := congrArg (fun e => e.path.length) he
      simp [ExecId.child] at this
      exact h0.path q _ hq this
    · intro w ho
      obtain ⟨k1, k2⟩ := no_kids h0 hfa hroot w
      have hne : (⟨n, [s.uc n]⟩ : ExecId).child w ≠ ⟨n, [s.uc n]⟩ := child_ne_self _ _
      unfold Open at ho
      change (∃ rc, upd s.ag _ (some (newRec init p)) _ = some rc ∧ _) ∨ _ at ho
      simp only [upd, if_neg hne, k1, k2] at ho
      rcases ho with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
  | userSend n b w _ _ => exact h.send1 _ _ _ _ _ (by simp)
  | userControl n b c _ _ => exact h.send1 _ _ _ _ _ (by simp)
  | userAnswer n c w _ => exact ((h.userHeld _).send1 _ _ _ _ _ (by simp)).setAwaiting _ _

/-- Completion correlation holds in every reachable system. -/
theorem compInv_reachable {s : Sys P St Dat Fr V} (hr : SReach progs init Sys.empty s) : CompInv s NoEx ∧ Inv0 s := by
  induction hr with
  | refl => exact ⟨compInv_empty, inv0_empty⟩
  | tail _ hs ih => exact ⟨compInv_step progs init ih.1 ih.2 hs, inv0_step progs init ih.2 hs⟩

end Rules

end Entelia
