module

/-
  The system's structural invariants (System.lean), proved for every program and every run: the hierarchy of
  identities, event identity (every queue's identities distinct and below the counter), control authority, the shape
  of completions, and the engine's bookkeeping of refusals and questions.

  The proofs are compositional: each engine primitive (record update, fresh event, delivery, completion, cancellation,
  KILL) preserves the invariant under a local condition, and each rule is a composition of primitives.
-/
public import Entelia.SystemLocal

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Entelia

variable {P St Dat Fr V : Type}

/-! ## The engine's primitives -/

namespace Sys
variable (s : Sys P St Dat Fr V)

@[simp] theorem setAg_ag (a b : ExecId) (r : ARec P St Dat Fr V) :
    (s.setAg a r).ag b = if b = a then some r else s.ag b := by simp [setAg, upd]
@[simp] theorem setAg_nat (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).nat = s.nat := rfl
@[simp] theorem setAg_uc (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).uc = s.uc := rfl
@[simp] theorem setAg_evNext (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).evNext = s.evNext := rfl
@[simp] theorem setAg_userHeld (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).userHeld = s.userHeld := rfl

@[simp] theorem setNat_ag (b : ExecId) (n : NRec V) : (s.setNat b n).ag = s.ag := rfl
@[simp] theorem setNat_nat (b c : ExecId) (n : NRec V) :
    (s.setNat b n).nat c = if c = b then some n else s.nat c := by simp [setNat, upd]
@[simp] theorem setNat_uc (b : ExecId) (n : NRec V) : (s.setNat b n).uc = s.uc := rfl
@[simp] theorem setNat_evNext (b : ExecId) (n : NRec V) : (s.setNat b n).evNext = s.evNext := rfl
@[simp] theorem setNat_userHeld (b : ExecId) (n : NRec V) : (s.setNat b n).userHeld = s.userHeld := rfl

@[simp] theorem tick_ag : s.tick.ag = s.ag := rfl
@[simp] theorem tick_nat : s.tick.nat = s.nat := rfl
@[simp] theorem tick_uc : s.tick.uc = s.uc := rfl
@[simp] theorem tick_evNext : s.tick.evNext = s.evNext + 1 := rfl
@[simp] theorem tick_userHeld : s.tick.userHeld = s.userHeld := rfl

theorem enq_ag (c b : ExecId) (e : Event ExecId (Msg V)) :
    (s.enq c e).ag b = if b = c then (s.ag b).map (fun r => { r with q := r.q ++ [e] }) else s.ag b := by
  unfold enq
  cases hc : s.ag c with
  | none => by_cases h : b = c <;> simp [h, hc]
  | some r => by_cases h : b = c <;> simp [h, hc]

@[simp] theorem enq_nat (c : ExecId) (e : Event ExecId (Msg V)) : (s.enq c e).nat = s.nat := by
  unfold enq; split <;> rfl
@[simp] theorem enq_uc (c : ExecId) (e : Event ExecId (Msg V)) : (s.enq c e).uc = s.uc := by
  unfold enq; split <;> rfl
@[simp] theorem enq_evNext (c : ExecId) (e : Event ExecId (Msg V)) : (s.enq c e).evNext = s.evNext := by
  unfold enq; split <;> rfl
@[simp] theorem enq_userHeld (c : ExecId) (e : Event ExecId (Msg V)) : (s.enq c e).userHeld = s.userHeld := by
  unfold enq; split <;> rfl

end Sys

@[simp] theorem setAwaiting_ag (s : Sys P St Dat Fr V) (b : ExecId) (w : Bool) : (setAwaiting s b w).ag = s.ag := by
  unfold setAwaiting; split <;> rfl
@[simp] theorem setAwaiting_evNext (s : Sys P St Dat Fr V) (b : ExecId) (w : Bool) :
    (setAwaiting s b w).evNext = s.evNext := by unfold setAwaiting; split <;> rfl
@[simp] theorem setAwaiting_uc (s : Sys P St Dat Fr V) (b : ExecId) (w : Bool) : (setAwaiting s b w).uc = s.uc := by
  unfold setAwaiting; split <;> rfl
@[simp] theorem setAwaiting_userHeld (s : Sys P St Dat Fr V) (b : ExecId) (w : Bool) :
    (setAwaiting s b w).userHeld = s.userHeld := by unfold setAwaiting; split <;> rfl
theorem setAwaiting_nat (s : Sys P St Dat Fr V) (b c : ExecId) (w : Bool) :
    (setAwaiting s b w).nat c = if c = b then (s.nat c).map (fun n => { n with awaiting := w }) else s.nat c := by
  unfold setAwaiting
  cases hb : s.nat b with
  | none => by_cases h : c = b <;> simp [h, hb]
  | some n => by_cases h : c = b <;> simp [h, hb]

@[simp] theorem mkEv_id (i : Nat) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V) :
    (mkEv i k ab rt m).id = i := rfl
@[simp] theorem mkEv_kind (i : Nat) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V) :
    (mkEv i k ab rt m).kind = k := rfl
@[simp] theorem mkEv_about (i : Nat) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V) :
    (mkEv i k ab rt m).about = ab := rfl
@[simp] theorem mkEv_replyTo (i : Nat) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V) :
    (mkEv i k ab rt m).replyTo = rt := rfl
@[simp] theorem mkEv_payload (i : Nat) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V) :
    (mkEv i k ab rt m).payload = m := rfl

@[simp] theorem child_ne_self (a : ExecId) (u : UUID) : a.child u ≠ a := by
  intro h; have := congrArg (fun e => e.path.length) h; simp [ExecId.child] at this

@[simp] theorem self_ne_child (a : ExecId) (u : UUID) : a ≠ a.child u := fun h => child_ne_self a u h.symm

/-- The requester of a native execution, recovered from its identity. -/
theorem child_of_last (b : ExecId) (u : UUID) (h : b.path.getLast? = some u) :
    (⟨b.user, b.path.dropLast⟩ : ExecId).child u = b := by
  obtain ⟨user, path⟩ := b
  simp only [ExecId.child]
  congr
  simp only at h
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨ys, rfl⟩ := h
  simp

theorem last_of_child (a : ExecId) (u : UUID) : (a.child u).path.getLast? = some u := by simp [ExecId.child]

/-- What a delivery does (§2, §3): enqueue at an agent not ended; put into the input of a running general native
    execution; complete a running reply execution, which completes its requester's invocation; or nothing. -/
theorem deliver_cases (s : Sys P St Dat Fr V) (b : ExecId) (e : Event ExecId (Msg V)) :
    (∃ r, s.ag b = some r ∧ ¬ r.x.life.IsEnded ∧ deliver s b e = s.setAg b { r with q := r.q ++ [e] }) ∨
    (∃ n, s.ag b = none ∧ s.nat b = some n ∧ n.Running ∧ n.kind = .general ∧
       deliver s b e = s.setNat b { n with inbox := n.inbox ++ [e] }) ∨
    (∃ n u, s.ag b = none ∧ s.nat b = some n ∧ n.Running ∧ n.kind = .reply ∧ b.path.getLast? = some u ∧
       deliver s b e =
         (s.setNat b { n with status := some (e.payload.out.getD .ok), awaiting := false }).tick.enq
           ⟨b.user, b.path.dropLast⟩
           (mkEv s.evNext .completion (some u) none (compMsg b (e.payload.out.getD .ok) e.payload.body))) ∨
    deliver s b e = s := by
  unfold deliver
  cases ha : s.ag b with
  | some r =>
    simp only
    by_cases he : r.x.life.IsEnded
    · exact Or.inr (Or.inr (Or.inr (by simp [he])))
    · exact Or.inl ⟨r, rfl, he, by simp [he]⟩
  | none =>
    simp only
    cases hn : s.nat b with
    | none => exact Or.inr (Or.inr (Or.inr rfl))
    | some n =>
      obtain ⟨k, o, st, ib, hd, aw, rf⟩ := n
      cases st with
      | some x => exact Or.inr (Or.inr (Or.inr (by simp [NRec.Running])))
      | none =>
        cases k with
        | general => exact Or.inr (Or.inl ⟨_, trivial, rfl, rfl, rfl, by simp [NRec.Running]⟩)
        | reply =>
          cases hl : b.path.getLast? with
          | none => exact Or.inr (Or.inr (Or.inr (by simp [NRec.Running])))
          | some u => exact Or.inr (Or.inr (Or.inl ⟨_, u, trivial, rfl, rfl, rfl, rfl, by simp [NRec.Running]⟩))

/-! ## The structural invariant -/

/-- What every agent record satisfies, given the event counter `ev`. -/
structure RecOK (a : ExecId) (r : ARec P St Dat Fr V) (ev : Nat) : Prop where
  /-- live requests are named below the counter -/
  liveLt    : ∀ u, (r.x.live u).isSome → u < r.x.counter
  /-- executed requests are named below the counter -/
  startedLt : ∀ u ∈ r.started, u < r.x.counter
  /-- event identity: the queue's identities are distinct ... -/
  nodup     : r.q.ids.Nodup
  /-- ... and were issued by the counter -/
  idLt      : ∀ e ∈ r.q, e.id < ev
  /-- control authority: a queued control comes from an ancestor (or the owning user) -/
  ctl       : ∀ e c, e ∈ r.q → e.kind = .control c → Ancestor e.payload.sender a
  /-- a completion concerns an invocation and carries no duty -/
  comp      : ∀ e ∈ r.q, e.kind = .completion → e.replyTo = none ∧ e.about.isSome
  /-- refusals are made only at an ended agent -/
  refused   : ¬ r.x.life.IsEnded → r.refused = []

/-- What every native execution satisfies. -/
structure NatOK (n : NRec V) (ev : Nat) : Prop where
  nodup   : n.inbox.ids.Nodup
  idLt    : ∀ e ∈ n.inbox, e.id < ev
  refused : n.Running → n.refused = []
  /-- a question is open only while the execution runs -/
  await   : n.awaiting = true → n.Running

structure Inv0 (s : Sys P St Dat Fr V) : Prop where
  path   : ∀ b r, s.ag b = some r → b.path ≠ []
  /-- every non-root agent was requested by an existing agent, which executed that request -/
  agPar  : ∀ b r, s.ag b = some r → 2 ≤ b.path.length → ∃ a u ra, b = a.child u ∧ s.ag a = some ra ∧ u ∈ ra.started
  /-- so was every native execution -/
  natPar : ∀ b n, s.nat b = some n → ∃ a u ra, b = a.child u ∧ s.ag a = some ra ∧ u ∈ ra.started
  /-- an identity names an agent or a native execution, not both -/
  disj   : ∀ b r, s.ag b = some r → s.nat b = none
  /-- roots are named below their user's counter -/
  roots  : ∀ n k r, s.ag ⟨n, [k]⟩ = some r → k < s.uc n
  recs   : ∀ a r, s.ag a = some r → RecOK a r s.evNext
  nrecs  : ∀ b n, s.nat b = some n → NatOK n s.evNext

theorem RecOK.mono {a : ExecId} {r : ARec P St Dat Fr V} {ev ev' : Nat} (h : RecOK a r ev) (hle : ev ≤ ev') :
    RecOK a r ev' :=
  { h with idLt := fun e he => Nat.lt_of_lt_of_le (h.idLt e he) hle }

theorem NatOK.mono {n : NRec V} {ev ev' : Nat} (h : NatOK n ev) (hle : ev ≤ ev') : NatOK n ev' :=
  { h with idLt := fun e he => Nat.lt_of_lt_of_le (h.idLt e he) hle }

theorem inv0_empty : Inv0 (Sys.empty : Sys P St Dat Fr V) where
  path := by intro b r h; simp [Sys.empty] at h
  agPar := by intro b r h; simp [Sys.empty] at h
  natPar := by intro b n h; simp [Sys.empty] at h
  disj := by intro b r h; simp [Sys.empty] at h
  roots := by intro n k r h; simp [Sys.empty] at h
  recs := by intro a r h; simp [Sys.empty] at h
  nrecs := by intro b n h; simp [Sys.empty] at h

/-! ### Each primitive preserves the invariant -/

section Prim
variable {s : Sys P St Dat Fr V}

theorem Inv0.tick (h : Inv0 s) : Inv0 s.tick where
  path := h.path
  agPar := h.agPar
  natPar := h.natPar
  disj := h.disj
  roots := h.roots
  recs := fun a r hr => (h.recs a r hr).mono (Nat.le_succ _)
  nrecs := fun b n hn => (h.nrecs b n hn).mono (Nat.le_succ _)

/-- Replacing an existing agent's record by one that keeps its executed requests and satisfies the record invariant. -/
theorem Inv0.setAg (h : Inv0 s) {a : ExecId} {r r' : ARec P St Dat Fr V} (ha : s.ag a = some r)
    (hst : ∀ u ∈ r.started, u ∈ r'.started) (hok : RecOK a r' s.evNext) : Inv0 (s.setAg a r') where
  path := by
    intro b rb hb; simp only [Sys.setAg_ag] at hb; split at hb
    · next e => subst e; exact h.path _ _ ha
    · exact h.path _ _ hb
  agPar := by
    intro b rb hb hl; simp only [Sys.setAg_ag] at hb
    have : ∃ rb₀, s.ag b = some rb₀ := by
      by_cases e : b = a
      · subst e; exact ⟨r, ha⟩
      · simp [e] at hb; exact ⟨rb, hb⟩
    obtain ⟨rb₀, hb₀⟩ := this
    obtain ⟨a', u, ra, hb', ha', hu⟩ := h.agPar b rb₀ hb₀ hl
    by_cases e : a' = a
    · subst e; rw [ha] at ha'; cases ha'; exact ⟨a', u, r', hb', by simp, hst u hu⟩
    · exact ⟨a', u, ra, hb', by simp [e, ha'], hu⟩
  natPar := by
    intro b n hn; simp only [Sys.setAg_nat] at hn
    obtain ⟨a', u, ra, hb', ha', hu⟩ := h.natPar b n hn
    by_cases e : a' = a
    · subst e; rw [ha] at ha'; cases ha'; exact ⟨a', u, r', hb', by simp, hst u hu⟩
    · exact ⟨a', u, ra, hb', by simp [e, ha'], hu⟩
  disj := by
    intro b rb hb; simp only [Sys.setAg_ag] at hb; simp only [Sys.setAg_nat]; split at hb
    · next e => subst e; exact h.disj _ _ ha
    · exact h.disj _ _ hb
  roots := by
    intro n k rb hb; simp only [Sys.setAg_ag] at hb; simp only [Sys.setAg_uc]; split at hb
    · next e => rw [← e] at ha; exact h.roots _ _ _ ha
    · exact h.roots _ _ _ hb
  recs := by
    intro b rb hb; simp only [Sys.setAg_ag] at hb; simp only [Sys.setAg_evNext]; split at hb
    · next e => subst e; cases hb; exact hok
    · exact h.recs _ _ hb
  nrecs := h.nrecs

/-- Replacing an existing native execution's record. -/
theorem Inv0.setNat (h : Inv0 s) {b : ExecId} {n n' : NRec V} (hb : s.nat b = some n) (hok : NatOK n' s.evNext) :
    Inv0 (s.setNat b n') where
  path := h.path
  agPar := h.agPar
  natPar := by
    intro c m hc; simp only [Sys.setNat_nat] at hc; split at hc
    · next e => subst e; exact h.natPar _ _ hb
    · exact h.natPar _ _ hc
  disj := by
    intro c r hc; simp only [Sys.setNat_nat, Sys.setNat_ag] at hc ⊢; split
    · next e => subst e; rw [h.disj _ _ hc] at hb; cases hb
    · exact h.disj _ _ hc
  roots := h.roots
  recs := h.recs
  nrecs := by
    intro c m hc; simp only [Sys.setNat_nat, Sys.setNat_evNext] at hc ⊢; split at hc
    · cases hc; exact hok
    · exact h.nrecs _ _ hc

/-- Enqueueing a fresh event at an agent: its identity is the counter's, then the counter advances. -/
theorem Inv0.enqFresh (h : Inv0 s) (a : ExecId) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V)
    (hctl : ∀ c, k = .control c → Ancestor m.sender a) (hcomp : k = .completion → rt = none ∧ ab.isSome) :
    Inv0 (s.tick.enq a (mkEv s.evNext k ab rt m)) := by
  have ht := h.tick
  unfold Sys.enq
  cases ha : s.tick.ag a with
  | none => exact ht
  | some r =>
    simp only
    have hr := h.recs a r ha
    refine ht.setAg ha (fun u hu => hu) ?_
    refine { hr with nodup := ?_, idLt := ?_, ctl := ?_, comp := ?_ }
    · simp only [Queue.ids, List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hr.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro x hx y hy; simp at hy; subst hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact Nat.ne_of_lt (hr.idLt e he)
    · intro e he; simp only [Sys.tick_evNext]
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (hr.idLt e he)
      · simp at he; subst he; simp
    · intro e c he hk
      rcases List.mem_append.mp he with he | he
      · exact hr.ctl e c he hk
      · simp at he; subst he; exact hctl c hk
    · intro e he hk
      rcases List.mem_append.mp he with he | he
      · exact hr.comp e he hk
      · simp at he; subst he; exact hcomp hk

/-- Completing an invocation. -/
theorem Inv0.complete (h : Inv0 s) (a : ExecId) (u : UUID) (o : Outcome) : Inv0 (complete s a u o) :=
  h.enqFresh a .completion (some u) none _ (fun _ hc => by cases hc) (fun _ => ⟨rfl, rfl⟩)

/-- A delivery of a fresh event that is not itself a completion. -/
theorem Inv0.send1 (h : Inv0 s) (b : ExecId) (k : Kind) (ab : Option UUID) (rt : Option ExecId) (m : Msg V)
    (hctl : ∀ c, k = .control c → Ancestor m.sender b) (hk : k ≠ .completion) :
    Inv0 (send1 s b k ab rt m) := by
  unfold Entelia.send1
  have ht := h.tick
  rcases deliver_cases s.tick b (mkEv s.evNext k ab rt m) with
    ⟨r, hr, _, he⟩ | ⟨n, _, hn, _, _, he⟩ | ⟨n, u, _, hn, hrun, _, _, he⟩ | he <;> rw [he]
  · have hok := h.recs b r hr
    refine ht.setAg hr (fun u hu => hu) ?_
    refine { hok with nodup := ?_, idLt := ?_, ctl := ?_, comp := ?_ }
    · simp only [Queue.ids, List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hok.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro x hx y hy; simp at hy; subst hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact Nat.ne_of_lt (hok.idLt e he)
    · intro e he; simp only [Sys.tick_evNext]
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (hok.idLt e he)
      · simp at he; subst he; simp
    · intro e c he hk'
      rcases List.mem_append.mp he with he | he
      · exact hok.ctl e c he hk'
      · simp at he; subst he; exact hctl c hk'
    · intro e he hk'
      rcases List.mem_append.mp he with he | he
      · exact hok.comp e he hk'
      · simp at he; subst he; exact absurd hk' hk
  · have hok := h.nrecs b n hn
    refine ht.setNat hn { hok with nodup := ?_, idLt := ?_ }
    · simp only [Queue.ids, List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hok.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro x hx y hy; simp at hy; subst hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact Nat.ne_of_lt (hok.idLt e he)
    · intro e he; simp only [Sys.tick_evNext]
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (hok.idLt e he)
      · simp at he; subst he; simp
  · have hok := h.nrecs b n hn
    have hok' := hok.mono (Nat.le_succ s.evNext)
    refine Inv0.enqFresh (ht.setNat hn ?_) _ .completion (some u) none _ (fun _ hc => by cases hc)
      (fun _ => ⟨rfl, rfl⟩)
    exact { nodup := hok'.nodup, idLt := hok'.idLt, refused := fun hr => by simp [NRec.Running] at hr,
            await := fun hw => by simp at hw }
  · exact ht

/-- Setting whether a question is open; opening one only at a running execution. -/
theorem Inv0.setAwaiting (h : Inv0 s) (b : ExecId) (w : Bool) (hw : w = true → ∀ n, s.nat b = some n → n.Running) :
    Inv0 (setAwaiting s b w) := by
  unfold Entelia.setAwaiting
  cases hb : s.nat b with
  | none => exact h
  | some n =>
    simp only
    have hok := h.nrecs b n hb
    exact h.setNat hb { hok with await := fun hw' => hw hw' n hb }

theorem Inv0.cancel (h : Inv0 s) (src c : ExecId) : Inv0 (cancel s src c) := by
  unfold Entelia.cancel
  exact (h.send1 _ _ _ _ _ (fun _ hc => by cases hc) (by simp)).setAwaiting _ _ (fun hw => by cases hw)

theorem Inv0.sendAndComplete (h : Inv0 s) (a : ExecId) (u : UUID) (b : ExecId) (k : Kind) (rt : Option ExecId)
    (ans : Bool) (m : Msg V) (hctl : ∀ c, k = .control c → Ancestor m.sender b) (hk : k ≠ .completion) :
    Inv0 (sendAndComplete s a u b k rt ans m) := by
  unfold Entelia.sendAndComplete
  split
  · exact (h.send1 _ _ _ _ _ hctl hk).complete _ _ _
  · cases rt with
    | none => exact h.complete _ _ _
    | some c => exact (h.cancel _ _).complete _ _ _

theorem Inv0.userHeld (h : Inv0 s) (f : Nat → List ExecId) : Inv0 { s with userHeld := f } :=
  { path := h.path, agPar := h.agPar, natPar := h.natPar, disj := h.disj, roots := h.roots, recs := h.recs,
    nrecs := h.nrecs }

theorem RecOK.of {a : ExecId} {r r' : ARec P St Dat Fr V} {ev : Nat} (h : RecOK a r ev) (hq : r'.q.Sublist r.q)
    (hlive : ∀ u, (r'.x.live u).isSome → u < r'.x.counter) (hst : ∀ u ∈ r'.started, u < r'.x.counter)
    (href : ¬ r'.x.life.IsEnded → r'.refused = []) : RecOK a r' ev where
  liveLt := hlive
  startedLt := hst
  nodup := h.nodup.sublist (hq.map _)
  idLt := fun e he => h.idLt e (hq.subset he)
  ctl := fun e c he hk => h.ctl e c (hq.subset he) hk
  comp := fun e he hk => h.comp e (hq.subset he) hk
  refused := href

theorem natOK_new (k : NKind) (o : Principal) (ev : Nat) : NatOK (newNat k o : NRec V) ev where
  nodup := by simp [newNat, Queue.ids]
  idLt := by simp [newNat]
  refused := fun _ => rfl
  await := by simp [newNat]

/-- A new agent at a fresh identity requested by an existing agent's executed request `u`. -/
theorem Inv0.newAg (h : Inv0 s) {a : ExecId} {ra : ARec P St Dat Fr V} {u : UUID} (ha : s.ag a = some ra)
    (hu : u ∈ ra.started) (hfa : s.ag (a.child u) = none) (hfn : s.nat (a.child u) = none)
    (r : ARec P St Dat Fr V) (hok : RecOK (a.child u) r s.evNext) :
    Inv0 { s with ag := upd s.ag (a.child u) (some r) } where
  path := by
    intro b rb hb; simp only [upd] at hb; split at hb
    · next e => subst e; simp [ExecId.child]
    · exact h.path _ _ hb
  agPar := by
    intro b rb hb hl; simp only [upd] at hb ⊢; split at hb
    · next e => subst e; exact ⟨a, u, ra, rfl, by simp [ha], hu⟩
    · obtain ⟨a', u', ra', hb', ha', hu'⟩ := h.agPar b rb hb hl
      refine ⟨a', u', ra', hb', ?_, hu'⟩
      have : a' ≠ a.child u := by intro e; subst e; rw [hfa] at ha'; cases ha'
      simp [this, ha']
  natPar := by
    intro b n hn
    obtain ⟨a', u', ra', hb', ha', hu'⟩ := h.natPar b n hn
    refine ⟨a', u', ra', hb', ?_, hu'⟩
    have : a' ≠ a.child u := by intro e; subst e; rw [hfa] at ha'; cases ha'
    simp [upd, this, ha']
  disj := by
    intro b rb hb; simp only [upd] at hb; split at hb
    · next e => subst e; exact hfn
    · exact h.disj _ _ hb
  roots := by
    intro n k rb hb; simp only [upd] at hb; split at hb
    · next e =>
      exfalso
      have hp := h.path a ra ha
      have := congrArg (fun e => e.path.length) e
      simp [ExecId.child] at this
      cases hpa : a.path with
      | nil => exact hp hpa
      | cons x xs => rw [hpa] at this; simp at this
    · exact h.roots _ _ _ hb
  recs := by
    intro b rb hb; simp only [upd] at hb; split at hb
    · next e => subst e; cases hb; exact hok
    · exact h.recs _ _ hb
  nrecs := h.nrecs

/-- A new native execution at a fresh identity requested by an existing agent's executed request `u`. -/
theorem Inv0.newNat (h : Inv0 s) {a : ExecId} {ra : ARec P St Dat Fr V} {u : UUID} (ha : s.ag a = some ra)
    (hu : u ∈ ra.started) (hfa : s.ag (a.child u) = none) (hfn : s.nat (a.child u) = none)
    (n : NRec V) (hok : NatOK n s.evNext) : Inv0 (s.setNat (a.child u) n) where
  path := h.path
  agPar := h.agPar
  natPar := by
    intro b m hb; simp only [Sys.setNat_nat] at hb; split at hb
    · next e => subst e; exact ⟨a, u, ra, rfl, ha, hu⟩
    · exact h.natPar _ _ hb
  disj := by
    intro b rb hb; simp only [Sys.setNat_nat, Sys.setNat_ag] at hb ⊢; split
    · next e => subst e; rw [hfa] at hb; cases hb
    · exact h.disj _ _ hb
  roots := h.roots
  recs := h.recs
  nrecs := by
    intro b m hb; simp only [Sys.setNat_nat, Sys.setNat_evNext] at hb ⊢; split at hb
    · cases hb; exact hok
    · exact h.nrecs _ _ hb

theorem killS_ag_some (b c : ExecId) {r : ARec P St Dat Fr V} (h : s.ag c = some r) :
    ∃ r', (killS s b).ag c = some r' ∧ r'.started = r.started ∧ r'.prog = r.prog ∧ r'.q = r.q := by
  simp only [killS, h]; split
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem Inv0.kill (h : Inv0 s) (b : ExecId) : Inv0 (killS s b) where
  path := by
    intro c r hc; simp only [killS] at hc
    cases h0 : s.ag c with
    | none => rw [h0] at hc; cases hc
    | some r0 => exact h.path c r0 h0
  agPar := by
    intro c r hc hl; simp only [killS] at hc
    cases h0 : s.ag c with
    | none => rw [h0] at hc; cases hc
    | some r0 =>
      obtain ⟨a, u, ra, hca, ha, hu⟩ := h.agPar c r0 h0 hl
      obtain ⟨ra', ha', hst, -⟩ := killS_ag_some b a ha
      exact ⟨a, u, ra', hca, ha', hst ▸ hu⟩
  natPar := by
    intro c n hc; simp only [killS] at hc
    cases h0 : s.nat c with
    | none => rw [h0] at hc; cases hc
    | some n0 =>
      obtain ⟨a, u, ra, hca, ha, hu⟩ := h.natPar c n0 h0
      obtain ⟨ra', ha', hst, -⟩ := killS_ag_some b a ha
      exact ⟨a, u, ra', hca, ha', hst ▸ hu⟩
  disj := by
    intro c r hc; simp only [killS] at hc ⊢
    cases h0 : s.ag c with
    | none => rw [h0] at hc; cases hc
    | some r0 => rw [h.disj c r0 h0]
  roots := by
    intro n k r hc; simp only [killS] at hc
    cases h0 : s.ag ⟨n, [k]⟩ with
    | none => rw [h0] at hc; cases hc
    | some r0 => exact h.roots _ _ _ h0
  recs := by
    intro c r hc; simp only [killS] at hc
    cases h0 : s.ag c with
    | none => rw [h0] at hc; cases hc
    | some r0 =>
      have hok := h.recs c r0 h0
      rw [h0] at hc; simp only at hc
      split at hc
      · cases hc
        exact hok.of (List.Sublist.refl _) hok.liveLt hok.startedLt (fun hn => by simp [Life.IsEnded] at hn)
      · cases hc; exact hok
  nrecs := by
    intro c n hc; simp only [killS] at hc
    cases h0 : s.nat c with
    | none => rw [h0] at hc; cases hc
    | some n0 =>
      have hok := h.nrecs c n0 h0
      rw [h0] at hc; simp only at hc
      split at hc
      · cases hc
        exact { nodup := hok.nodup, idLt := hok.idLt, refused := fun hr => by simp [NRec.Running] at hr,
                await := fun hw => by simp at hw }
      · cases hc; exact hok

end Prim

/-! ### Native executions are not touched by a delivery elsewhere -/

theorem deliver_nat_ne (s : Sys P St Dat Fr V) (b c : ExecId) (e : Event ExecId (Msg V)) (hc : c ≠ b) :
    (deliver s b e).nat c = s.nat c := by
  rcases deliver_cases s b e with ⟨r, _, _, he⟩ | ⟨n, _, _, _, _, he⟩ | ⟨n, u, _, _, _, _, _, he⟩ | he <;>
    rw [he] <;> simp [hc]

theorem deliver_nat_some (s : Sys P St Dat Fr V) (b c : ExecId) (e : Event ExecId (Msg V)) (hc : (s.nat c).isSome) :
    ((deliver s b e).nat c).isSome := by
  by_cases hcb : c = b
  · subst hcb
    rcases deliver_cases s c e with ⟨r, _, _, he⟩ | ⟨n, _, _, _, _, he⟩ | ⟨n, u, _, _, _, _, _, he⟩ | he <;>
      rw [he] <;> simp [hc]
  · rw [deliver_nat_ne _ _ _ _ hcb]; exact hc

theorem send1_nat_ne (s : Sys P St Dat Fr V) (b c : ExecId) (k : Kind) (ab : Option UUID) (rt : Option ExecId)
    (m : Msg V) (hc : c ≠ b) : (send1 s b k ab rt m).nat c = s.nat c := by
  unfold send1; rw [deliver_nat_ne _ _ _ _ hc]; rfl

@[simp] theorem complete_nat (s : Sys P St Dat Fr V) (a : ExecId) (u : UUID) (o : Outcome) :
    (complete s a u o).nat = s.nat := by simp [complete]

/-! ### Every rule preserves the invariant -/

section Rules
variable (progs : P → Agent ExecId St Dat (Eff P V) (Msg V) Fr (Msg V)) (init : P → St × Dat)

theorem recOK_new (b : ExecId) (p : P) (ev : Nat) : RecOK b (newRec init p : ARec P St Dat Fr V) ev where
  liveLt := by simp [newRec, newCtx]
  startedLt := by simp [newRec]
  nodup := by simp [newRec, Queue.ids]
  idLt := by simp [newRec]
  ctl := by simp [newRec]
  comp := by simp [newRec]
  refused := fun _ => rfl

theorem Inv0.execEff {s : Sys P St Dat Fr V} (h : Inv0 s) {a : ExecId} {r : ARec P St Dat Fr V} {u : UUID}
    {v : Eff P V} (hr : s.ag a = some r) (hl : r.x.live u = some v) (hfa : s.ag (a.child u) = none)
    (hfn : s.nat (a.child u) = none)
    (hask : ∀ b w q, v = .ask b w q →
      ∃ n, s.nat (a.child q) = some n ∧ n.Running ∧ n.kind = .reply ∧ n.awaiting = false) :
    Inv0 (execEff init s a r u v) := by
  have hok := h.recs a r hr
  have h1 : Inv0 (s.setAg a { r with started := u :: r.started }) := by
    refine h.setAg hr (fun w hw => List.mem_cons_of_mem _ hw) ?_
    refine hok.of (List.Sublist.refl _) hok.liveLt ?_ hok.refused
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hok.liveLt w (by rw [hl]; rfl)
    · exact hok.startedLt w hw
  have hfa1 : (s.setAg a { r with started := u :: r.started }).ag (a.child u) = none := by simp [hfa]
  have ha1 : (s.setAg a { r with started := u :: r.started }).ag a = some { r with started := u :: r.started } := by
    simp
  unfold Entelia.execEff
  cases v with
  | create p => exact h1.newAg ha1 List.mem_cons_self hfa1 hfn _ (recOK_new init _ p _)
  | native op => exact h1.newNat ha1 List.mem_cons_self hfa1 hfn _ (natOK_new _ _ _)
  | reply => exact h1.newNat ha1 List.mem_cons_self hfa1 hfn _ (natOK_new _ _ _)
  | send b w => exact h1.sendAndComplete _ _ _ _ _ _ _ (fun _ hc => by cases hc) (by simp)
  | ask b w q =>
    simp only
    have h2 := h1.sendAndComplete a u b .message (some (a.child q)) false
      { origin := .exec a, sender := .exec a, out := none, body := some w } (fun _ hc => by cases hc) (by simp)
    split
    · next hacc =>
      refine h2.setAwaiting _ _ (fun _ n hn => ?_)
      obtain ⟨n0, hn0, hrun, hk, -⟩ := hask b w q rfl
      have hb : a.child q ≠ b := by
        intro e; subst e
        simp only [Sys.accepts, Sys.setAg_ag, Sys.setAg_nat, hn0, h.disj] at hacc
        have : s.ag (a.child q) = none := by
          cases h' : s.ag (a.child q) with
          | none => rfl
          | some r' => rw [h.disj _ _ h'] at hn0; cases hn0
        by_cases e : a.child q = a
        · exact child_ne_self a q e
        · simp [e, this, hn0, hk] at hacc
      unfold Entelia.sendAndComplete at hn
      simp only [hacc, if_true, complete_nat] at hn
      rw [send1_nat_ne _ _ _ _ _ _ _ hb] at hn
      simp [hn0] at hn; subst hn; exact hrun
    · exact h2
  | answer q w =>
    exact (h1.sendAndComplete _ _ _ _ _ _ _ (fun _ hc => by cases hc) (by simp)).setAwaiting _ _ (fun hw => by cases hw)
  | forward q w =>
    simp only
    split
    · exact h1.sendAndComplete _ _ _ _ _ _ _ (fun _ hc => by cases hc) (by simp)
    · exact (h1.userHeld _).complete _ _ _
  | control b c =>
    simp only
    split
    · next hanc => exact h1.sendAndComplete _ _ _ _ _ _ _ (fun _ hc => by cases hc; exact of_decide_eq_true hanc) (by simp)
    · exact h1.complete _ _ _

theorem inv0_step {s s' : Sys P St Dat Fr V} (h : Inv0 s) (hs : SStep progs init s s') : Inv0 s' := by
  cases hs with
  | trans a r hr hc hv =>
    have hok := h.recs a r hr
    refine h.setAg hr (fun w hw => hw) (hok.of (List.Sublist.refl _) ?_ ?_ ?_)
    · intro w hw
      by_cases h0 : (r.x.live w).isSome
      · exact Nat.lt_of_lt_of_le (hok.liveLt w h0) hv.counter
      · have h0' : r.x.live w = none := by simpa using h0
        exact (hv.liveNew w h0' hw).2
    · intro w hw; exact Nat.lt_of_lt_of_le (hok.startedLt w hw) hv.counter
    · intro _; apply hok.refused; intro he
      cases hl : r.x.life <;> simp_all [Life.Computes, Life.IsEnded]
  | handle a r qs rest hr hq hv =>
    have hok := h.recs a r hr
    refine h.setAg hr (fun w hw => hw) (hok.of ?_ ?_ ?_ ?_)
    · simp only [hq]; exact hv.queue.append (List.Sublist.refl _)
    · intro w hw; simp only [hv.counter]; rw [hv.liveKeep w hw] at hw; exact hok.liveLt w hw
    · intro w hw; simp only [hv.counter]; exact hok.startedLt w hw
    · intro hne
      by_cases hend : r.x.life.IsEnded
      · exfalso; apply hne; simp only [(hv.ended hend).1]; exact hend
      · exact hok.refused hend
  | finish a r o hr hl hn hh hnq =>
    have hok := h.recs a r hr
    exact h.setAg hr (fun w hw => hw) (hok.of (List.Sublist.refl _) hok.liveLt hok.startedLt
      (fun hne => by simp [Life.IsEnded] at hne))
  | exec a r u v hr hl hst hne hfa hfn hask => exact h.execEff init hr hl hfa hfn hask
  | report a u r o hr _ _ =>
    have hok := h.recs _ r hr
    apply Inv0.complete
    exact h.setAg hr (fun w hw => hw) (hok.of (List.Sublist.refl _) hok.liveLt hok.startedLt hok.refused)
  | reportRoot b r o hr _ _ _ =>
    have hok := h.recs _ r hr
    exact h.setAg hr (fun w hw => hw) (hok.of (List.Sublist.refl _) hok.liveLt hok.startedLt hok.refused)
  | kill b _ => exact h.kill b
  | refuseQueued a r e c hr _ _ _ _ =>
    have hok := h.recs _ r hr
    apply Inv0.cancel
    exact h.setAg hr (fun w hw => hw) (hok.of List.filter_sublist hok.liveLt hok.startedLt hok.refused)
  | refuseHeld a r c hr hend _ _ =>
    have hok := h.recs _ r hr
    apply Inv0.cancel
    exact h.setAg hr (fun w hw => hw) (hok.of (List.Sublist.refl _) hok.liveLt hok.startedLt
      (fun hne => absurd hend hne))
  | nAccept b n e hn hrun _ =>
    have hok := h.nrecs b n hn
    exact h.setNat hn { nodup := hok.nodup.sublist (List.filter_sublist.map _),
                        idLt := fun e' he' => hok.idLt e' (List.filter_sublist.subset he'),
                        refused := hok.refused, await := hok.await }
  | nReject b n e hn hrun _ =>
    have hok := h.nrecs b n hn
    have h1 := h.setNat hn (n' := { n with inbox := n.inbox.drop e.id })
      { nodup := hok.nodup.sublist (List.filter_sublist.map _),
        idLt := fun e' he' => hok.idLt e' (List.filter_sublist.subset he'),
        refused := hok.refused, await := hok.await }
    split
    · exact h1.cancel _ _
    · exact h1
  | nEmit a u n w _ _ _ => exact h.send1 _ _ _ _ _ (fun _ hc => by cases hc) (by simp)
  | nAsk a u n w hn hrun _ _ _ =>
    have h1 := h.send1 a .message (some u) (some (a.child u))
      { origin := .exec (a.child u), sender := .exec (a.child u), out := none, body := some w }
      (fun _ hc => by cases hc) (by simp)
    have hok := h.nrecs _ n hn
    have hs : ((send1 s a .message (some u) (some (a.child u))
        { origin := .exec (a.child u), sender := .exec (a.child u), out := none, body := some w }).nat
          (a.child u)).isSome :=
      deliver_nat_some _ _ _ _ (by simp [hn])
    obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp hs
    refine h1.setNat hn1 { nodup := hok.nodup, idLt := fun e he => ?_, refused := hok.refused,
                           await := fun _ => hrun }
    have := hok.idLt e he
    unfold Entelia.send1; simp only [] at *
    rcases deliver_cases s.tick a (mkEv s.evNext .message (some u) (some (a.child u))
      { origin := .exec (a.child u), sender := .exec (a.child u), out := none, body := some w }) with
      ⟨r, _, _, he'⟩ | ⟨n', _, _, _, _, he'⟩ | ⟨n', u', _, _, _, _, _, he'⟩ | he' <;> rw [he'] <;> simp <;> omega
  | nAnswer b n c w hn hrun _ =>
    have hok := h.nrecs b n hn
    have h1 := h.setNat hn (n' := { n with held := n.held.filter (· != c) })
      { nodup := hok.nodup, idLt := hok.idLt, refused := hok.refused, await := hok.await }
    exact (h1.send1 _ _ _ _ _ (fun _ hc => by cases hc) (by simp)).setAwaiting _ _ (fun hw => by cases hw)
  | settle a u n o hn _ _ =>
    have hok := h.nrecs _ n hn
    apply Inv0.complete
    exact h.setNat hn { nodup := hok.nodup, idLt := hok.idLt, refused := fun hr => by simp [NRec.Running] at hr,
                        await := fun hw => by simp at hw }
  | nRefuse b n c hn hrun _ _ =>
    have hok := h.nrecs _ n hn
    apply Inv0.cancel
    exact h.setNat hn { nodup := hok.nodup, idLt := hok.idLt, refused := fun hr => absurd hr hrun,
                        await := fun hw => absurd (hok.await hw) hrun }
  | rootCreate n p hfa hfn =>
    exact
    { path := by
        intro b rb hb; simp only [upd] at hb; split at hb
        · next e => subst e; simp
        · exact h.path _ _ hb
      agPar := by
        intro b rb hb hl; simp only [upd] at hb ⊢; split at hb
        · next e => subst e; simp at hl
        · obtain ⟨a', u', ra', hb', ha', hu'⟩ := h.agPar b rb hb hl
          refine ⟨a', u', ra', hb', ?_, hu'⟩
          have : a' ≠ ⟨n, [s.uc n]⟩ := by intro e; subst e; rw [hfa] at ha'; cases ha'
          simp [this, ha']
      natPar := by
        intro b m hb
        obtain ⟨a', u', ra', hb', ha', hu'⟩ := h.natPar b m hb
        refine ⟨a', u', ra', hb', ?_, hu'⟩
        have : a' ≠ ⟨n, [s.uc n]⟩ := by intro e; subst e; rw [hfa] at ha'; cases ha'
        simp [upd, this, ha']
      disj := by
        intro b rb hb; simp only [upd] at hb; split at hb
        · next e => subst e; exact hfn
        · exact h.disj _ _ hb
      roots := by
        intro m k rb hb
        show k < upd s.uc n (s.uc n + 1) m
        simp only [upd] at hb
        by_cases hm : m = n
        · subst hm
          split at hb
          · next e => cases e; simp [upd]
          · have := h.roots _ _ _ hb; simp only [upd, if_pos]; exact Nat.lt_succ_of_lt this
        · simp only [upd, if_neg hm]
          split at hb
          · next e => cases e; exact absurd rfl hm
          · exact h.roots _ _ _ hb
      recs := by
        intro b rb hb; simp only [upd] at hb; split at hb
        · next e => subst e; cases hb; exact recOK_new init _ p _
        · exact h.recs _ _ hb
      nrecs := h.nrecs }
  | userSend n b w _ _ => exact h.send1 _ _ _ _ _ (fun _ hc => by cases hc) (by simp)
  | userControl n b c hb _ =>
    exact h.send1 _ _ _ _ _ (fun _ _ => by simp [Ancestor, hb]) (by simp)
  | userAnswer n c w _ =>
    exact ((h.userHeld _).send1 _ _ _ _ _ (fun _ hc => by cases hc) (by simp)).setAwaiting _ _ (fun hw => by cases hw)

theorem inv0_reach {s s' : Sys P St Dat Fr V} (hr : SReach progs init s s') (h : Inv0 s) : Inv0 s' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact inv0_step progs init ih hs

theorem inv0_reachable {s : Sys P St Dat Fr V} (hr : SReach progs init Sys.empty s) : Inv0 s :=
  inv0_reach progs init hr inv0_empty

end Rules

end Entelia
