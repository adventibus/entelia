module

/-
  system properties: the system invariant `Inv` holds in every reachable system state, for every program family.
-/
public import Entelia.SystemInv

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Entelia

variable {P St Dat Fr V : Type}

/-- Where an open callback is: some agent is responsible for it (holds it, has it queued, or is answering or handing
    it on), or it was handed on to a user. -/
def Located (s : Sys P St Dat Fr V) (cb : CbId) : Prop :=
  (∃ a r, s.ag a = some r ∧ Resp r cb) ∨ ∃ n, cb ∈ s.userHeld n

/-- The system system invariant. -/
structure Inv (s : Sys P St Dat Fr V) : Prop where
  /-- every execution has a non-empty path: it is a root of a user or a child of an execution -/
  path        : ∀ b r, s.ag b = some r → b.path ≠ []
  /-- the parent of every agent exists (§8) -/
  parent      : ∀ b r p, s.ag b = some r → b.parent = .exec p → (s.ag p).isSome
  /-- every native execution is the child of an agent that executed the request -/
  natChild    : ∀ b o, s.nat b = some o → ∃ a u r, b = a.child u ∧ s.ag a = some r ∧ u ∈ r.started
  /-- an identity names an agent or a native execution, not both -/
  disj        : ∀ b, (s.ag b).isSome → s.nat b = none
  /-- a child agent exists only once its parent executed the request -/
  started     : ∀ a r u, s.ag a = some r → (s.ag (a.child u)).isSome → u ∈ r.started
  /-- executed requests were named from the counter -/
  startedLt   : ∀ a r u, s.ag a = some r → u ∈ r.started → u < r.x.counter
  /-- every agent's identifiers at or above its counter are unused (agent `Fresh`) -/
  fresh       : ∀ a r, s.ag a = some r → Fresh r.x
  /-- roots are named from their user's counter -/
  roots       : ∀ n k, (s.ag ⟨n, [k]⟩).isSome → k < s.uc n
  /-- every queued completion is for an executed request (`id(Completion_u) = u`) -/
  compStarted : ∀ a r e, s.ag a = some r → e ∈ r.q → e.kind = .completion → e.id ∈ r.started
  /-- while a child execution is open, its parent's promise is live and no completion for it is queued -/
  childLive   : ∀ a r u, s.ag a = some r → OpenExec s (a.child u) →
                  (r.x.live u).isSome ∧ ∀ e ∈ r.q, e.kind = .completion → e.id ≠ u
  /-- every queued control comes from an ancestor (authority, §8) -/
  ctlAuth     : ∀ b r e c, s.ag b = some r → e ∈ r.q → e.kind = .control c → Ancestor e.payload.src b
  /-- open callbacks were minted -/
  cbFresh     : ∀ cb d, s.cbs cb = some d → cb < s.cbNext
  /-- every open callback is located with a responsible principal (CallbackResponsibilityConservation) -/
  cbLocated   : ∀ cb d, s.cbs cb = some d → Located s cb

theorem inv_empty : Inv (Sys.empty : Sys P St Dat Fr V) := by
  constructor <;> intros <;> simp_all [Sys.empty]

theorem root_ne_child (n k : Nat) (a : ExecId) (u : UUID) (ha : a.path ≠ []) : (⟨n, [k]⟩ : ExecId) ≠ a.child u := by
  intro h
  have := congrArg (fun e => e.path.length) h
  simp [ExecId.child] at this
  exact ha (by simpa using this)

section Preservation
variable {progs : P → Agent St Dat (Eff P V) Outcome Fr (Msg V)} {init : P → St × Dat}
variable {s s' : Sys P St Dat Fr V}

theorem started_mono (h : SStep progs init s s') {a : ExecId} {r r' : ARec P St Dat Fr V}
    (ha : s.ag a = some r) (ha' : s'.ag a = some r') {u : UUID} (hu : u ∈ r.started) : u ∈ r'.started := by
  rcases (rec_step progs init h ha ha').2 with ⟨-, hs, -⟩ | ⟨-, -, hs, -⟩
  · rw [hs]; exact hu
  · rcases hs with hs | ⟨_, _, hs, -⟩
    · rw [hs]; exact hu
    · rw [hs]; exact List.mem_cons_of_mem _ hu

theorem counter_mono (h : SStep progs init s s') {a : ExecId} {r r' : ARec P St Dat Fr V}
    (ha : s.ag a = some r) (ha' : s'.ag a = some r') : r.x.counter ≤ r'.x.counter := by
  rcases (rec_step progs init h ha ha').2 with ⟨hs, -⟩ | ⟨hx, -⟩
  · exact counter_monotone hs
  · rw [hx]; exact Nat.le_refl _

theorem fresh_new (p : P) : Fresh (newCtx init p : Ctx St Dat (Eff P V) Outcome Fr) := fun _ _ => ⟨rfl, rfl⟩

theorem inv_path (I : Inv s) (h : SStep progs init s s') : ∀ b r, s'.ag b = some r → b.path ≠ [] := by
  intro b r' hb'
  cases hb : s.ag b with
  | some r => exact I.path b r hb
  | none =>
    rcases new_agent progs init h hb hb' with ⟨a, ra, u, p, -, -, -, rfl, -⟩ | ⟨n, p, rfl, -⟩
    · simp [ExecId.child]
    · simp

theorem inv_parent (I : Inv s) (h : SStep progs init s s') :
    ∀ b r p, s'.ag b = some r → b.parent = .exec p → (s'.ag p).isSome := by
  intro b r' p hb' hp
  cases hb : s.ag b with
  | some r => exact ag_kept progs init h (I.parent b r p hb hp)
  | none =>
    rcases new_agent progs init h hb hb' with ⟨a, ra, u, pp, ha, -, -, rfl, -, -, ra', ha', -⟩ | ⟨n, pp, rfl, -⟩
    · rw [parent_child a u (I.path a ra ha)] at hp; cases hp; simp [ha']
    · simp [ExecId.parent] at hp

theorem inv_natChild (I : Inv s) (h : SStep progs init s s') :
    ∀ b o, s'.nat b = some o → ∃ a u r, b = a.child u ∧ s'.ag a = some r ∧ u ∈ r.started := by
  have old : ∀ b o, s.nat b = some o → ∃ a u r, b = a.child u ∧ s'.ag a = some r ∧ u ∈ r.started := by
    intro b o hb
    obtain ⟨a, u, r, rfl, ha, hu⟩ := I.natChild b o hb
    obtain ⟨r', ha', -⟩ := sstep_grows progs init h a r ha
    exact ⟨a, u, r', rfl, ha', started_mono h ha ha' hu⟩
  intro b o hb'
  by_cases hn : s'.nat b = s.nat b
  · rw [hn] at hb'; exact old b o hb'
  · rcases nat_step progs init h hn with ⟨a, ra, u, op, -, -, -, rfl, -, -, -, ra', ha', hu⟩ | ⟨o', hs, -⟩
    · exact ⟨a, u, ra', rfl, ha', hu⟩
    · exact old b none hs

theorem inv_disj (I : Inv s) (h : SStep progs init s s') : ∀ b, (s'.ag b).isSome → s'.nat b = none := by
  intro b hb'
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hb'
  -- a native identity is a child of an agent, so a root never names one
  have rootNat : ∀ n k, s.nat ⟨n, [k]⟩ = none := by
    intro n k
    cases hn : s.nat ⟨n, [k]⟩ with
    | none => rfl
    | some o =>
      obtain ⟨a, u, r, he, ha, -⟩ := I.natChild _ o hn
      exact absurd he (root_ne_child n k a u (I.path a r ha))
  cases hb : s.ag b with
  | some r =>
    have h0 := I.disj b (by simp [hb])
    refine Classical.byContradiction fun hne => ?_
    have : s'.nat b ≠ s.nat b := by rw [h0]; exact hne
    rcases nat_step progs init h this with ⟨-, -, -, -, -, -, -, -, -, hagb, -⟩ | ⟨o, hs, -⟩
    · rw [hb] at hagb; cases hagb
    · rw [h0] at hs; cases hs
  | none =>
    rcases new_agent progs init h hb hr' with ⟨a, ra, u, p, ha, hl, -, rfl, -, hnat, -⟩ | ⟨n, p, rfl, -⟩
    · refine Classical.byContradiction fun hne => ?_
      have : s'.nat (a.child u) ≠ s.nat (a.child u) := by rw [hnat]; exact hne
      rcases nat_step progs init h this with ⟨a', ra'', u', op, ha', hl', -, he, -⟩ | ⟨o, hs, -⟩
      · obtain ⟨rfl, rfl⟩ := child_injective he
        rw [ha] at ha'; cases ha'; rw [hl] at hl'; cases hl'
      · rw [hnat] at hs; cases hs
    · refine Classical.byContradiction fun hne => ?_
      have h0 := rootNat n (s.uc n)
      have : s'.nat ⟨n, [s.uc n]⟩ ≠ s.nat ⟨n, [s.uc n]⟩ := by rw [h0]; exact hne
      rcases nat_step progs init h this with ⟨a', ra'', u', op, ha', -, -, he, -⟩ | ⟨o, hs, -⟩
      · exact root_ne_child n _ a' u' (I.path a' ra'' ha') he
      · rw [h0] at hs; cases hs

theorem inv_started (I : Inv s) (h : SStep progs init s s') :
    ∀ a r u, s'.ag a = some r → (s'.ag (a.child u)).isSome → u ∈ r.started := by
  intro a r' u ha' hc'
  obtain ⟨rc', hrc'⟩ := Option.isSome_iff_exists.mp hc'
  have hpath : a.path ≠ [] := inv_path I h a r' ha'
  cases ha : s.ag a with
  | some r =>
    cases hc : s.ag (a.child u) with
    | some rc => exact started_mono h ha ha' (I.started a r u ha (by simp [hc]))
    | none =>
      rcases new_agent progs init h hc hrc' with ⟨a2, ra, u2, p, -, -, -, he, -, -, ra', ha2', hu⟩ | ⟨n, p, he, -⟩
      · obtain ⟨rfl, rfl⟩ := child_injective he.symm
        rw [ha'] at ha2'; cases ha2'; exact hu
      · exact absurd he.symm (root_ne_child n _ a u hpath)
  | none =>
    exfalso
    cases hc : s.ag (a.child u) with
    | some rc =>
      have := I.parent (a.child u) rc a hc (parent_child a u hpath)
      rw [ha] at this; cases this
    | none =>
      rcases new_agent progs init h hc hrc' with ⟨a2, ra, u2, p, ha2, -, -, he, -⟩ | ⟨n, p, he, -⟩
      · obtain ⟨rfl, rfl⟩ := child_injective he.symm
        rw [ha] at ha2; cases ha2
      · exact root_ne_child n _ a u hpath he.symm

theorem inv_startedLt (I : Inv s) (h : SStep progs init s s') :
    ∀ a r u, s'.ag a = some r → u ∈ r.started → u < r.x.counter := by
  intro a r' u ha' hu'
  cases ha : s.ag a with
  | some r =>
    rcases (rec_step progs init h ha ha').2 with ⟨hs, hst, -⟩ | ⟨hx, -, hst, -⟩
    · rw [hst] at hu'; exact Nat.lt_of_lt_of_le (I.startedLt a r u ha hu') (counter_monotone hs)
    · rw [hx]
      rcases hst with hst | ⟨u0, v, hst, hl, -, -⟩
      · rw [hst] at hu'; exact I.startedLt a r u ha hu'
      · rw [hst] at hu'
        rcases List.mem_cons.mp hu' with rfl | hu
        · refine Classical.byContradiction fun hlt => ?_
          have := (I.fresh a r ha u (Nat.le_of_not_lt hlt)).1
          rw [hl] at this; cases this
        · exact I.startedLt a r u ha hu
  | none =>
    rcases new_agent progs init h ha ha' with ⟨_, _, _, _, _, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ <;>
      (rw [hr] at hu'; simp [newRec] at hu')

theorem inv_fresh (I : Inv s) (h : SStep progs init s s') : ∀ a r, s'.ag a = some r → Fresh r.x := by
  intro a r' ha'
  cases ha : s.ag a with
  | some r =>
    rcases (rec_step progs init h ha ha').2 with ⟨hs, -⟩ | ⟨hx, -⟩
    · exact fresh_step hs (I.fresh a r ha)
    · rw [hx]; exact I.fresh a r ha
  | none =>
    rcases new_agent progs init h ha ha' with ⟨-, -, -, p, -, -, -, -, rfl, -⟩ | ⟨-, p, -, rfl, -⟩ <;>
      exact fresh_new p

theorem inv_roots (I : Inv s) (h : SStep progs init s s') : ∀ n k, (s'.ag ⟨n, [k]⟩).isSome → k < s'.uc n := by
  intro n k hk'
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hk'
  cases hb : s.ag ⟨n, [k]⟩ with
  | some r => exact Nat.lt_of_lt_of_le (I.roots n k (by simp [hb])) ((k_step progs init h).2.1 n)
  | none =>
    rcases new_agent progs init h hb hr' with ⟨a, ra, u, p, ha, -, -, he, -⟩ | ⟨m, p, he, -, huc⟩
    · exact absurd he (root_ne_child n k a u (I.path a ra ha))
    · simp only [ExecId.mk.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [huc]

theorem open_started (I : Inv s) {a : ExecId} {r : ARec P St Dat Fr V} (ha : s.ag a = some r) {u : UUID}
    (ho : OpenExec s (a.child u)) : u ∈ r.started := by
  rcases ho with ⟨rc, hc, -⟩ | hn
  · exact I.started a r u ha (by simp [hc])
  · obtain ⟨a', u', r', he, ha', hu'⟩ := I.natChild _ _ hn
    obtain ⟨rfl, rfl⟩ := child_injective he
    rw [ha] at ha'; cases ha'; exact hu'

theorem inv_compStarted (I : Inv s) (h : SStep progs init s s') :
    ∀ a r e, s'.ag a = some r → e ∈ r.q → e.kind = .completion → e.id ∈ r.started := by
  intro a r' e ha' he' hk
  cases ha : s.ag a with
  | none =>
    rcases new_agent progs init h ha ha' with ⟨_, _, _, _, _, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ <;>
      (rw [hr] at he'; simp [newRec] at he')
  | some r =>
    by_cases he : e ∈ r.q
    · exact started_mono h ha ha' (I.compStarted a r e ha he hk)
    · rcases (queue_new progs init h I.disj ha ha' e he' he).1 hk with ⟨-, h2, -⟩ | ⟨hopen, -, hs⟩
      · exact h2
      · rw [hs]; exact open_started I ha hopen

theorem inv_ctlAuth (I : Inv s) (h : SStep progs init s s') :
    ∀ b r e c, s'.ag b = some r → e ∈ r.q → e.kind = .control c → Ancestor e.payload.src b := by
  intro b r' e c hb' he' hk
  cases hb : s.ag b with
  | none =>
    rcases new_agent progs init h hb hb' with ⟨_, _, _, _, _, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ <;>
      (rw [hr] at he'; simp [newRec] at he')
  | some r =>
    by_cases he : e ∈ r.q
    · exact I.ctlAuth b r e c hb he hk
    · exact (queue_new progs init h I.disj hb hb' e he' he).2 c hk

theorem inv_cbFresh (I : Inv s) (h : SStep progs init s s') : ∀ cb d, s'.cbs cb = some d → cb < s'.cbNext := by
  intro cb d h'
  rcases (k_step progs init h).2.2.2 cb d h' with h0 | ⟨rfl, hlt⟩
  · exact Nat.lt_of_lt_of_le (I.cbFresh cb d h0) (k_step progs init h).1
  · exact hlt

theorem inv_childLive (I : Inv s) (h : SStep progs init s s') :
    ∀ a r u, s'.ag a = some r → OpenExec s' (a.child u) →
      (r.x.live u).isSome ∧ ∀ e ∈ r.q, e.kind = .completion → e.id ≠ u := by
  intro a r' u ha' ho'
  have hpath := inv_path I h a r' ha'
  cases ha : s.ag a with
  | none =>
    exfalso
    rcases ho' with ⟨rc', hc', -⟩ | hn'
    · cases hc : s.ag (a.child u) with
      | some rc => have := I.parent _ rc a hc (parent_child a u hpath); rw [ha] at this; cases this
      | none =>
        rcases new_agent progs init h hc hc' with ⟨a2, ra, u2, p, ha2, _, _, he, _⟩ | ⟨n, p, he, _⟩
        · obtain ⟨rfl, rfl⟩ := child_injective he.symm; rw [ha] at ha2; cases ha2
        · exact root_ne_child n _ a u hpath he.symm
    · have viaOld : ∀ o, s.nat (a.child u) = some o → False := by
        intro o hs
        obtain ⟨a2, u2, r2, he, ha2, -⟩ := I.natChild _ _ hs
        obtain ⟨rfl, rfl⟩ := child_injective he; rw [ha] at ha2; cases ha2
      by_cases hn : s'.nat (a.child u) = s.nat (a.child u)
      · rw [hn] at hn'; exact viaOld _ hn'
      · rcases nat_step progs init h hn with ⟨a2, ra, u2, op, ha2, _, _, he, _⟩ | ⟨o, hs, -⟩
        · obtain ⟨rfl, rfl⟩ := child_injective he; rw [ha] at ha2; cases ha2
        · exact viaOld _ hs
  | some r =>
    -- a child that became open in this step was created by executing request `u`, which was live and unexecuted
    have newly : ¬ OpenExec s (a.child u) → u ∉ r.started ∧ (r.x.live u).isSome := by
      intro hno
      rcases ho' with ⟨rc', hc', hrep'⟩ | hn'
      · cases hc : s.ag (a.child u) with
        | some rc =>
          exfalso
          have hrep : rc.reported = true := by
            cases hr : rc.reported with
            | true => rfl
            | false => exact absurd (Or.inl ⟨rc, hc, hr⟩) hno
          rcases (rec_step progs init h hc hc').2 with ⟨-, -, hr2⟩ | ⟨-, -, -, hr2⟩
          · rw [hr2, hrep] at hrep'; cases hrep'
          · rcases hr2 with hr2 | ⟨hr2, -⟩
            · rw [hr2, hrep] at hrep'; cases hrep'
            · rw [hr2] at hrep'; cases hrep'
        | none =>
          rcases new_agent progs init h hc hc' with ⟨a2, ra, u2, p, ha2, hl, hst, he, _⟩ | ⟨n, p, he, _⟩
          · obtain ⟨rfl, rfl⟩ := child_injective he.symm
            rw [ha] at ha2; cases ha2; exact ⟨hst, by rw [hl]; rfl⟩
          · exact absurd he.symm (root_ne_child n _ a u (I.path a r ha))
      · have hn : s'.nat (a.child u) ≠ s.nat (a.child u) := by
          intro he; rw [he] at hn'; exact hno (Or.inr hn')
        rcases nat_step progs init h hn with ⟨a2, ra, u2, op, ha2, hl, hst, he, _⟩ | ⟨o, -, hs'⟩
        · obtain ⟨rfl, rfl⟩ := child_injective he
          rw [ha] at ha2; cases ha2; exact ⟨hst, by rw [hl]; rfl⟩
        · rw [hs'] at hn'; cases hn'
    -- no completion for `u` was queued before the step
    have noOld : ∀ e ∈ r.q, e.kind = .completion → e.id ≠ u := by
      intro e he hk heq
      by_cases ho : OpenExec s (a.child u)
      · exact (I.childLive a r u ha ho).2 e he hk heq
      · exact (newly ho).1 (heq ▸ I.compStarted a r e ha he hk)
    have hl0 : (r.x.live u).isSome := by
      by_cases ho : OpenExec s (a.child u)
      · exact (I.childLive a r u ha ho).1
      · exact (newly ho).2
    refine ⟨?_, ?_⟩
    · rcases (rec_step progs init h ha ha').2 with ⟨hs, -⟩ | ⟨hx, -⟩
      · rcases live_until_completed hs u hl0 with hk | hrdy
        · simp only at hk; rw [hk]; exact hl0
        · obtain ⟨e, he, hk, hid⟩ := retired_by_own_completion hs u hl0 hrdy.1
          exact absurd hid (noOld e he hk)
      · rw [hx]; exact hl0
    · intro e he' hk heq
      by_cases he : e ∈ r.q
      · exact noOld e he hk heq
      · rcases (queue_new progs init h I.disj ha ha' e he' he).1 hk with ⟨-, -, hno⟩ | ⟨-, hnot, -⟩
        · rw [heq] at hno; exact hno ho'
        · rw [heq] at hnot; exact hnot ho'

/-! ### Callback conservation -/

theorem enq_fwd (s : Sys P St Dat Fr V) (c b : ExecId) (e : Event (Msg V)) {r : ARec P St Dat Fr V}
    (hb : s.ag b = some r) : ∃ r', (s.enq c e).ag b = some r' ∧ r.q <+: r'.q ∧ (b = c → e ∈ r'.q) := by
  rw [Sys.enq_ag]
  split
  · next hbc => rw [hb]; exact ⟨_, rfl, List.prefix_append _ _, fun _ => by simp⟩
  · next hbc => exact ⟨r, hb, List.prefix_refl _, fun h => absurd h hbc⟩

theorem deliver_fwd (s : Sys P St Dat Fr V) (d : Principal) (b : ExecId) (e : Event (Msg V))
    {r : ARec P St Dat Fr V} (hb : s.ag b = some r) : ∃ r', (s.deliver d e).ag b = some r' ∧ r.q <+: r'.q := by
  cases d with
  | user n => exact ⟨r, hb, List.prefix_refl _⟩
  | exec c => obtain ⟨r', h1, h2, -⟩ := enq_fwd s c b e hb; exact ⟨r', h1, h2⟩

/-- An agent with a queued event carrying `cb` is responsible for `cb`. -/
theorem located_of_event {s : Sys P St Dat Fr V} {b : ExecId} {r : ARec P St Dat Fr V} {e : Event (Msg V)}
    {cb : CbId} (hb : s.ag b = some r) (he : e ∈ r.q) (hc : e.cb = some cb) : Located s cb :=
  Or.inl ⟨b, r, hb, Or.inl (mem_duties.mpr (Or.inr ⟨e, he, hc⟩))⟩

/-- Enqueueing at an agent and then enqueueing elsewhere keeps the event. -/
theorem located_after_enq2 (s : Sys P St Dat Fr V) (c c2 : ExecId) (e e2 : Event (Msg V)) {r : ARec P St Dat Fr V}
    (hc : s.ag c = some r) {cb : CbId} (hcb : e.cb = some cb) : Located ((s.enq c e).enq c2 e2) cb := by
  obtain ⟨r1, h1, -, hm1⟩ := enq_fwd s c c e hc
  obtain ⟨r2, h2, hp2, -⟩ := enq_fwd _ c2 c e2 h1
  exact located_of_event h2 (hp2.subset (hm1 rfl)) hcb

theorem minted_located (_I : Inv s) (h : SStep progs init s s') {cb : CbId} {d : Principal}
    (h0 : s.cbs cb = none) (h1 : s'.cbs cb = some d) : Located s' cb := by
  cases h with
  | exec a ra u v ha hl hst hne hfa hfn =>
    unfold execEff at h1 ⊢
    cases v with
    | create p => simp only at h1; rw [Sys.setAg_cbs, h0] at h1; cases h1
    | native op => simp only at h1; rw [Sys.setAg_cbs, h0] at h1; cases h1
    | send tgt w ask =>
      simp only at h1 ⊢
      by_cases htgt : (s.ag tgt).isSome = true
      · rw [if_pos htgt] at h1 ⊢
        by_cases hask : ask = true
        · rw [if_pos hask] at h1 ⊢
          simp only [Sys.enq_cbs] at h1
          by_cases hcb : cb = s.cbNext
          · subst hcb
            obtain ⟨rt, hrt⟩ := Option.isSome_iff_exists.mp htgt
            have hr1 : ((s.setAg a { ra with started := u :: ra.started }).ag tgt).isSome := by
              simp only [Sys.setAg_ag]; split <;> simp [hrt]
            obtain ⟨r1, hr1'⟩ := Option.isSome_iff_exists.mp hr1
            let s1 := s.setAg a { ra with started := u :: ra.started }
            exact located_after_enq2
              ({ s1 with cbs := upd s1.cbs s.cbNext (some (.exec a)), cbNext := s.cbNext + 1 } : Sys P St Dat Fr V)
              tgt a (msgEv (.exec a) (some s.cbNext) (some w)) (compEv u (a.child u) .ok) (r := r1) hr1' rfl
          · simp [upd, hcb, h0] at h1
        · rw [if_neg hask] at h1; simp [h0] at h1
      · rw [if_neg htgt] at h1; simp [h0] at h1
    | answer cb' w =>
      simp only at h1; split at h1
      · simp only [Sys.enq_cbs, Sys.deliver_cbs, upd] at h1; split at h1
        · cases h1
        · rw [Sys.setAg_cbs, h0] at h1; cases h1
      · simp [h0] at h1
    | forward cb' w =>
      simp only at h1; split at h1 <;> simp [h0] at h1
    | control tgt c =>
      simp only at h1; split at h1 <;> simp [h0] at h1
  | userSend n tgt w ask htgt =>
    by_cases hask : ask = true
    · rw [if_pos hask] at h1 ⊢
      simp only [Sys.enq_cbs] at h1
      by_cases hcb : cb = s.cbNext
      · subst hcb
        obtain ⟨rt, hrt⟩ := Option.isSome_iff_exists.mp htgt
        obtain ⟨r1, h1', -, hm⟩ := enq_fwd
          ({ s with cbs := upd s.cbs s.cbNext (some (.user n)), cbNext := s.cbNext + 1 } : Sys P St Dat Fr V)
          tgt tgt (msgEv (.user n) (some s.cbNext) (some w)) hrt
        exact located_of_event h1' (hm rfl) rfl
      · simp [upd, hcb, h0] at h1
    · rw [if_neg hask] at h1; simp [h0] at h1
  | refuse a ra cb' d' =>
    simp only [Sys.deliver_cbs, upd] at h1; split at h1
    · cases h1
    · rw [h0] at h1; cases h1
  | userAnswer n cb' d' w =>
    simp only [Sys.deliver_cbs, upd] at h1; split at h1
    · cases h1
    · rw [h0] at h1; cases h1
  | _ => simp_all [killS]

/-- Executing a request that answers or hands on an open callback: an answer closes it; a hand-on delivers it to
    the parent (or the user at the root), so it stays located. -/
theorem exec_discharge (I : Inv s) {a : ExecId} {r : ARec P St Dat Fr V} {u : UUID} {v : Eff P V} {cb : CbId}
    {d d' : Principal} (ha : s.ag a = some r) (hd : Discharge.discharges v = some cb) (hopen : s.cbs cb = some d)
    (h1 : (execEff init s a r u v).cbs cb = some d') : Located (execEff init s a r u v) cb := by
  unfold execEff at h1 ⊢
  cases v with
  | create p => cases hd
  | native op => cases hd
  | send tgt w ask => cases hd
  | control tgt c => cases hd
  | answer cb' w =>
    have hc : cb' = cb := by cases hd; rfl
    subst hc
    simp only at h1; rw [hopen] at h1
    simp [upd] at h1
  | forward cb' w =>
    have hc : cb' = cb := by cases hd; rfl
    subst hc
    simp only
    split
    · next p hp =>
      obtain ⟨rp, hrp⟩ := Option.isSome_iff_exists.mp (I.parent a r p ha hp)
      have hr1 : ((s.setAg a { r with started := u :: r.started }).ag p).isSome := by
        simp only [Sys.setAg_ag]; split <;> simp [hrp]
      obtain ⟨r1, hr1'⟩ := Option.isSome_iff_exists.mp hr1
      exact located_after_enq2 _ p a (msgEv (.exec a) (some cb') (some w)) (compEv u (a.child u) .ok)
        (r := r1) hr1' rfl
    · next n hp =>
      exact Or.inr ⟨n, by simp [upd]⟩

theorem inv_cbLocated (I : Inv s) (h : SStep progs init s s') : ∀ cb d, s'.cbs cb = some d → Located s' cb := by
  intro cb d h'
  rcases (k_step progs init h).2.2.2 cb d h' with h0 | ⟨rfl, -⟩
  · rcases I.cbLocated cb _ h0 with ⟨a, r, ha, hresp⟩ | ⟨n, hn⟩
    · obtain ⟨r', ha', -⟩ := sstep_grows progs init h a r ha
      rcases (rec_step progs init h ha ha').2 with ⟨hs, hst, -⟩ | ⟨hx, hq, hst, -⟩
      · -- the agent took a agent step of its own
        rcases hresp with hdu | ⟨u, v, hl, hd, hu⟩
        · rcases duty_conserved hs cb hdu with hdu' | ⟨u, v, h0', h1', hd⟩
          · exact Or.inl ⟨a, r', ha', Or.inl hdu'⟩
          · refine Or.inl ⟨a, r', ha', Or.inr ⟨u, v, h1', hd, ?_⟩⟩
            rw [hst]; intro hu
            have hlt := I.startedLt a r u ha hu
            have hge := new_live_from_counter hs u h0' (by simp only; rw [h1']; rfl)
            exact absurd hge (Nat.not_le.mpr hlt)
        · rcases live_until_completed hs u (by rw [hl]; rfl) with hk | hrdy
          · refine Or.inl ⟨a, r', ha', Or.inr ⟨u, v, ?_, hd, by rw [hst]; exact hu⟩⟩
            simp only at hk; rw [hk, hl]
          · obtain ⟨e, he, hk, hid⟩ := retired_by_own_completion hs u (by rw [hl]; rfl) hrdy.1
            exact absurd (hid ▸ I.compStarted a r e ha he hk) hu
      · -- the engine only appended to its queue, or executed one of its requests
        rcases hresp with hdu | ⟨u, v, hl, hd, hu⟩
        · refine Or.inl ⟨a, r', ha', Or.inl ?_⟩
          rw [mem_duties] at hdu ⊢
          rcases hdu with h2 | ⟨e, he, hc⟩
          · left; simp only at h2 ⊢; rw [hx]; exact h2
          · right; exact ⟨e, hq.subset he, hc⟩
        · rcases hst with hst | ⟨u0, v0, hst, hl0, hu0, -, hs', -, -⟩
          · exact Or.inl ⟨a, r', ha', Or.inr ⟨u, v, by rw [hx]; exact hl, hd, by rw [hst]; exact hu⟩⟩
          · by_cases huu : u = u0
            · subst huu; rw [hl] at hl0; cases hl0
              subst hs'
              exact exec_discharge I ha hd h0 h'
            · refine Or.inl ⟨a, r', ha', Or.inr ⟨u, v, by rw [hx]; exact hl, hd, ?_⟩⟩
              rw [hst]; simp [huu, hu]
    · exact Or.inr ⟨n, (k_step progs init h).2.2.1 n cb hn⟩
  · have h0 : s.cbs s.cbNext = none := by
      cases hc : s.cbs s.cbNext with
      | none => rfl
      | some d0 => exact absurd (I.cbFresh _ d0 hc) (Nat.lt_irrefl _)
    exact minted_located I h h0 h'

/-- The system invariant is preserved by every system step. -/
theorem inv_step (I : Inv s) (h : SStep progs init s s') : Inv s' where
  path := inv_path I h
  parent := inv_parent I h
  natChild := inv_natChild I h
  disj := inv_disj I h
  started := inv_started I h
  startedLt := inv_startedLt I h
  fresh := inv_fresh I h
  roots := inv_roots I h
  compStarted := inv_compStarted I h
  childLive := inv_childLive I h
  ctlAuth := inv_ctlAuth I h
  cbFresh := inv_cbFresh I h
  cbLocated := inv_cbLocated I h

end Preservation

/-! ## The system theorems -/

section Theorems
variable (progs : P → Agent St Dat (Eff P V) Outcome Fr (Msg V)) (init : P → St × Dat)

/-- The invariant holds in every reachable system state. -/
theorem inv_reach {s s' : Sys P St Dat Fr V} (hr : SReach progs init s s') (I : Inv s) : Inv s' := by
  induction hr with
  | refl => exact I
  | tail _ hs ih => exact inv_step ih hs

theorem inv_reachable {s : Sys P St Dat Fr V} (hr : SReach progs init Sys.empty s) : Inv s :=
  inv_reach progs init hr inv_empty

/-- Every agent of the system evolves by a agent run of its own program (the system refines the agent model, agent by agent), so every agent model
    theorem holds for it. -/
theorem local_reach {s s' : Sys P St Dat Fr V} (hr : SReach progs init s s') : Grows progs s s' := by
  induction hr with
  | refl => exact Grows.refl progs _
  | tail _ hs ih => exact ih.trans progs (sstep_grows progs init hs)

/-- The chain of parents of an agent: it reaches a user through existing agents (§8). -/
inductive ChainToUser (s : Sys P St Dat Fr V) : ExecId → Prop where
  | root (b : ExecId) (n : Nat) : b.parent = .user n → ChainToUser s b
  | step (b p : ExecId) : b.parent = .exec p → (s.ag p).isSome → ChainToUser s p → ChainToUser s b

/-- Hierarchy (§8): every agent's chain of parents reaches a user in finitely many steps. -/
theorem chain_to_user {s : Sys P St Dat Fr V} (I : Inv s) : ∀ b r, s.ag b = some r → ChainToUser s b := by
  suffices H : ∀ n b r, b.path.length ≤ n → s.ag b = some r → ChainToUser s b from
    fun b r hb => H _ b r (Nat.le_refl _) hb
  intro n
  induction n with
  | zero =>
    intro b r hl hb
    cases hp : b.parent with
    | user m => exact .root b m hp
    | exec p => have := parent_shorter b p hp; omega
  | succ n ih =>
    intro b r hl hb
    cases hp : b.parent with
    | user m => exact .root b m hp
    | exec p =>
      have hps := I.parent b r p hb hp
      obtain ⟨rp, hrp⟩ := Option.isSome_iff_exists.mp hps
      have := parent_shorter b p hp
      exact .step b p hp hps (ih p rp (by omega) hrp)

/-- Identities are never reused: an agent, once created, stays, with its program. -/
theorem agent_kept {s s' : Sys P St Dat Fr V} (hr : SReach progs init s s') {b : ExecId}
    {r : ARec P St Dat Fr V} (hb : s.ag b = some r) : ∃ r', s'.ag b = some r' ∧ r'.prog = r.prog := by
  obtain ⟨r', h1, h2, -⟩ := local_reach progs init hr b r hb
  exact ⟨r', h1, h2⟩

/-- Single settlement (§2): a native execution's outcome, once fixed, never changes. -/
theorem native_settles_once {s s' : Sys P St Dat Fr V} (hr : SReach progs init s s') {b : ExecId} {o : Outcome}
    (hb : s.nat b = some (some o)) : s'.nat b = some (some o) := by
  induction hr with
  | refl => exact hb
  | tail _ hs ih => exact nat_settled_kept progs init hs ih

/-- An agent's end is reported to its parent at most once, and only after it ended. -/
theorem reported_stays {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId}
    {r r' : ARec P St Dat Fr V} (hb : s.ag b = some r) (hb' : s'.ag b = some r') (hrep : r.reported = true) :
    r'.reported = true := by
  rcases (rec_step progs init h hb hb').2 with ⟨-, -, h2⟩ | ⟨-, -, -, h2⟩
  · rw [h2]; exact hrep
  · rcases h2 with h2 | ⟨h2, -⟩ <;> rw [h2]; exact hrep

/-- Ending resolves owned executions (§9): an agent with no outstanding promise — the condition of its orderly
    end — owns no open child execution: every child agent it created has ended and been reported, and every native
    execution it started has settled. -/
theorem orderly_end_children {s : Sys P St Dat Fr V} (I : Inv s) {a : ExecId} {r : ARec P St Dat Fr V}
    (ha : s.ag a = some r) (hn : NoLive r.x) (u : UUID) : ¬ OpenExec s (a.child u) := by
  intro ho
  have := (I.childLive a r u ha ho).1
  rw [hn u] at this; cases this

/-- A completion delivered to an agent is for one of its own executed requests (`id(Completion_u) = u`), and never
    for a child still open. -/
theorem completion_identity {s : Sys P St Dat Fr V} (I : Inv s) {a : ExecId} {r : ARec P St Dat Fr V}
    (ha : s.ag a = some r) {e : Event (Msg V)} (he : e ∈ r.q) (hk : e.kind = .completion) :
    e.id ∈ r.started ∧ ¬ OpenExec s (a.child e.id) := by
  refine ⟨I.compStarted a r e ha he hk, fun ho => ?_⟩
  exact (I.childLive a r e.id ha ho).2 e he hk rfl

/-- CallbackResponsibilityConservation (§7): every open callback has a responsible holder — an agent that holds it,
    has it queued, or is answering or handing it on — or was handed on to a user. -/
theorem callback_located {s : Sys P St Dat Fr V} (I : Inv s) {cb : CbId} {d : Principal}
    (h : s.cbs cb = some d) : Located s cb := I.cbLocated cb d h

/-- A callback is answered at most once: once closed it never reopens. -/
theorem callback_closed_stays {s s' : Sys P St Dat Fr V} (_I : Inv s) (h : SStep progs init s s') {cb : CbId}
    (hc : s.cbs cb = none) (hu : cb < s.cbNext) : s'.cbs cb = none := by
  cases h' : s'.cbs cb with
  | none => rfl
  | some d =>
    rcases (k_step progs init h).2.2.2 cb d h' with h0 | ⟨rfl, -⟩
    · rw [hc] at h0; cases h0
    · exact absurd hu (Nat.lt_irrefl _)

/-- Authority (§8): every control an agent can receive comes from an ancestor — its parent chain or its user. -/
theorem control_from_ancestor {s : Sys P St Dat Fr V} (I : Inv s) {b : ExecId} {r : ARec P St Dat Fr V}
    (hb : s.ag b = some r) {e : Event (Msg V)} (he : e ∈ r.q) {c : Control} (hk : e.kind = .control c) :
    Ancestor e.payload.src b := I.ctlAuth b r e c hb he hk

/-- Isolation (§8, §11): an agent's context changes only by a agent step of its own — its transition, its handler,
    the engine's end, or KILL; deliveries and every other agent's steps never change it. A parent never changes
    its children's context. -/
theorem ctx_isolation {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId}
    {r r' : ARec P St Dat Fr V} (hb : s.ag b = some r) (hb' : s'.ag b = some r') (hx : r'.x ≠ r.x) :
    Step (progs r.prog) (r.q, r.x) (r'.q, r'.x) := by
  rcases (rec_step progs init h hb hb').2 with ⟨hs, -⟩ | ⟨hx', -⟩
  · exact hs
  · exact absurd hx' hx

/-- The engine can always execute a committed request (no stuck request): its child identity is free. -/
theorem exec_enabled {s : Sys P St Dat Fr V} (I : Inv s) {a : ExecId} {r : ARec P St Dat Fr V} {u : UUID}
    {v : Eff P V} (ha : s.ag a = some r) (hl : r.x.live u = some v) (hu : u ∉ r.started)
    (hn : ¬ r.x.life.IsEnded) : SStep progs init s (execEff init s a r u v) := by
  have hfa : (s.ag (a.child u)).isNone := by
    cases hc : s.ag (a.child u) with
    | none => rfl
    | some rc => exact absurd (I.started a r u ha (by simp [hc])) hu
  have hfn : (s.nat (a.child u)).isNone := by
    cases hc : s.nat (a.child u) with
    | none => rfl
    | some o =>
      obtain ⟨a', u', r', he, ha', hu'⟩ := I.natChild _ _ hc
      obtain ⟨rfl, rfl⟩ := child_injective he
      rw [ha] at ha'; cases ha'; exact absurd hu' hu
  exact SStep.exec s a r u v ha hl hu hn hfa hfn

/-- `Ended(b, o) ⇒ Completion(u_b, o)` (§9): while a child agent has ended and its end is not reported, the report
    — delivering the completion of the request that created it to its parent — is enabled, and stays enabled until
    taken; under fair scheduling it is taken. -/
theorem report_enabled {s : Sys P St Dat Fr V} {a : ExecId} {u : UUID} {r : ARec P St Dat Fr V} {o : Outcome}
    (hc : s.ag (a.child u) = some r) (hl : r.x.life = .ended o) (hrep : r.reported = false) :
    SStep progs init s ((s.setAg (a.child u) { r with reported := true }).enq a (compEv u (a.child u) o)) :=
  SStep.report s a u r o hc hl hrep

/-- The duties of an ended (for instance KILLed) agent are refused by the engine — answered `Cancelled` — so no
    asker waits for ever on an agent that will never answer (§9, open point 4). -/
theorem refuse_enabled {s : Sys P St Dat Fr V} {a : ExecId} {r : ARec P St Dat Fr V} {cb : CbId} {d : Principal}
    (ha : s.ag a = some r) (he : r.x.life.IsEnded) (hr : Resp r cb) (hc : s.cbs cb = some d) :
    SStep progs init s ({ s with cbs := upd s.cbs cb none }.deliver d (msgEv (.exec a) none none (some .cancelled))) :=
  SStep.refuse s a r cb d ha he hr hc

/-- A user can always create a root: its identity is fresh. -/
theorem root_enabled {s : Sys P St Dat Fr V} (I : Inv s) (n : Nat) :
    s.ag ⟨n, [s.uc n]⟩ = none := by
  cases hc : s.ag ⟨n, [s.uc n]⟩ with
  | none => rfl
  | some r => exact absurd (I.roots n _ (by simp [hc])) (Nat.lt_irrefl _)

end Theorems

end Entelia
