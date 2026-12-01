module

/-
  system invariants of the interaction model (System.lean), proved for every program and every run.
-/
public import Entelia.SystemLocal

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Entelia

variable {P St Dat Fr V : Type}

/-! ## How the engine's primitives change an agent's record -/

namespace Sys
variable (s : Sys P St Dat Fr V)

@[simp] theorem setAg_ag (a b : ExecId) (r : ARec P St Dat Fr V) :
    (s.setAg a r).ag b = if b = a then some r else s.ag b := by simp [setAg, upd]
@[simp] theorem setAg_nat (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).nat = s.nat := rfl
@[simp] theorem setAg_cbs (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).cbs = s.cbs := rfl
@[simp] theorem setAg_cbNext (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).cbNext = s.cbNext := rfl
@[simp] theorem setAg_uc (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).uc = s.uc := rfl
@[simp] theorem setAg_userHeld (a : ExecId) (r : ARec P St Dat Fr V) : (s.setAg a r).userHeld = s.userHeld := rfl

theorem enq_ag (c b : ExecId) (e : Event (Msg V)) :
    (s.enq c e).ag b = if b = c then (s.ag b).map (fun r => { r with q := r.q ++ [e] }) else s.ag b := by
  unfold enq
  cases hc : s.ag c with
  | none => by_cases h : b = c <;> simp [h, hc]
  | some r => by_cases h : b = c <;> simp [h, hc]

@[simp] theorem enq_nat (c : ExecId) (e : Event (Msg V)) : (s.enq c e).nat = s.nat := by
  unfold enq; split <;> rfl
@[simp] theorem enq_cbs (c : ExecId) (e : Event (Msg V)) : (s.enq c e).cbs = s.cbs := by
  unfold enq; split <;> rfl
@[simp] theorem enq_cbNext (c : ExecId) (e : Event (Msg V)) : (s.enq c e).cbNext = s.cbNext := by
  unfold enq; split <;> rfl
@[simp] theorem enq_uc (c : ExecId) (e : Event (Msg V)) : (s.enq c e).uc = s.uc := by
  unfold enq; split <;> rfl
@[simp] theorem enq_userHeld (c : ExecId) (e : Event (Msg V)) : (s.enq c e).userHeld = s.userHeld := by
  unfold enq; split <;> rfl

theorem deliver_ag (d : Principal) (b : ExecId) (e : Event (Msg V)) :
    (s.deliver d e).ag b = if d = .exec b then (s.ag b).map (fun r => { r with q := r.q ++ [e] }) else s.ag b := by
  cases d with
  | user n => simp [deliver]
  | exec c => simp only [deliver, enq_ag, Principal.exec.injEq]; by_cases h : b = c <;> simp [h, eq_comm]

@[simp] theorem deliver_nat (d : Principal) (e : Event (Msg V)) : (s.deliver d e).nat = s.nat := by
  cases d <;> simp [deliver]
@[simp] theorem deliver_cbs (d : Principal) (e : Event (Msg V)) : (s.deliver d e).cbs = s.cbs := by
  cases d <;> simp [deliver]
@[simp] theorem deliver_cbNext (d : Principal) (e : Event (Msg V)) : (s.deliver d e).cbNext = s.cbNext := by
  cases d <;> simp [deliver]
@[simp] theorem deliver_uc (d : Principal) (e : Event (Msg V)) : (s.deliver d e).uc = s.uc := by
  cases d <;> simp [deliver]
@[simp] theorem deliver_userHeld (d : Principal) (e : Event (Msg V)) :
    (s.deliver d e).userHeld = s.userHeld := by
  cases d <;> simp [deliver]

end Sys

@[simp] theorem compEv_id (u : UUID) (b : ExecId) (o : Outcome) : (compEv u b o : Event (Msg V)).id = u := rfl
@[simp] theorem compEv_kind (u : UUID) (b : ExecId) (o : Outcome) :
    (compEv u b o : Event (Msg V)).kind = .completion := rfl
@[simp] theorem compEv_cb (u : UUID) (b : ExecId) (o : Outcome) : (compEv u b o : Event (Msg V)).cb = none := rfl
@[simp] theorem msgEv_kind (src : Principal) (cb : Option CbId) (v : Option V) (o : Option Outcome) :
    (msgEv src cb v o).kind = .message := rfl
@[simp] theorem msgEv_cb (src : Principal) (cb : Option CbId) (v : Option V) (o : Option Outcome) :
    (msgEv src cb v o).cb = cb := rfl
@[simp] theorem ctlEv_kind (src : Principal) (c : Control) : (ctlEv src c : Event (Msg V)).kind = .control c := rfl
@[simp] theorem ctlEv_src (src : Principal) (c : Control) : (ctlEv src c : Event (Msg V)).payload.src = src := rfl
@[simp] theorem ctlEv_cb (src : Principal) (c : Control) : (ctlEv src c : Event (Msg V)).cb = none := rfl

@[simp] theorem child_ne_self (a : ExecId) (u : UUID) : a.child u ≠ a := by
  intro h; have := congrArg (fun e => e.path.length) h; simp [ExecId.child] at this

@[simp] theorem self_ne_child (a : ExecId) (u : UUID) : a ≠ a.child u := fun h => child_ne_self a u h.symm

/-! ## Agents and native executions are never removed; identities are never reused -/

section
variable (progs : P → Agent St Dat (Eff P V) Outcome Fr (Msg V)) (init : P → St × Dat)

theorem ag_kept {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId} (hb : (s.ag b).isSome) :
    (s'.ag b).isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨r', hr', _⟩ := sstep_grows progs init h b r hr
  simp [hr']

theorem nat_kept {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId} (hb : (s.nat b).isSome) :
    (s'.nat b).isSome := by
  cases h with
  | exec a r u v =>
    unfold execEff
    cases v <;> simp only <;> (try split) <;> (try split) <;> simp [upd] <;> (try split) <;> simp_all
  | settle a u o => simp [upd]; split <;> simp_all
  | refuse => simp_all
  | rootCreate => simp_all
  | userSend n tgt w ask => split <;> simp_all
  | userAnswer => simp_all
  | _ => simp_all [killS]

/-- A settled native execution's outcome is fixed for ever (single settlement, §2). -/
theorem nat_settled_kept {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId} {o : Outcome}
    (hb : s.nat b = some (some o)) : s'.nat b = some (some o) := by
  cases h with
  | exec a r u v _ _ _ _ _ hn =>
    have hne : b ≠ a.child u := by intro e; subst e; simp [hb] at hn
    unfold execEff
    cases v <;> simp only <;> (try split) <;> (try split) <;> simp [upd, hne, hb]
  | settle a u o' hs =>
    have hne : b ≠ a.child u := by intro e; subst e; rw [hb] at hs; cases hs
    simp [upd, hne, hb]
  | userSend n tgt w ask => split <;> simp_all
  | _ => simp_all [killS]

end

section
variable (progs : P → Agent St Dat (Eff P V) Outcome Fr (Msg V)) (init : P → St × Dat)

/-- Where a new agent comes from: a committed `create` request executed by the engine, or a user's root. -/
theorem new_agent {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId} {r' : ARec P St Dat Fr V}
    (hb : s.ag b = none) (hb' : s'.ag b = some r') :
    (∃ a ra u p, s.ag a = some ra ∧ ra.x.live u = some (.create p) ∧ u ∉ ra.started ∧ b = a.child u ∧
       r' = newRec init p ∧ s.nat b = none ∧ ∃ ra', s'.ag a = some ra' ∧ u ∈ ra'.started) ∨
    (∃ n p, b = ⟨n, [s.uc n]⟩ ∧ r' = newRec init p ∧ s'.uc n = s.uc n + 1) := by
  cases h with
  | exec a r u v hr hl hst hne hfa hfn =>
    have hba : b ≠ a := by intro e; subst e; rw [hr] at hb; cases hb
    unfold execEff at hb'
    cases v with
    | create p =>
      simp only [upd] at hb'
      split at hb'
      · next e =>
        cases hb'; subst e
        exact Or.inl ⟨a, r, u, p, hr, hl, hst, rfl, rfl, Option.isNone_iff_eq_none.mp hfn,
          { r with started := u :: r.started }, by simp [execEff, upd, Sys.setAg_ag], List.mem_cons_self⟩
      · simp [hba, hb] at hb'
    | native op => simp [hba, hb] at hb'
    | send tgt w ask =>
      simp only at hb'; split at hb' <;> (try split at hb') <;> simp [Sys.enq_ag, hba, hb] at hb' <;>
        split at hb' <;> simp_all
    | answer cb w =>
      simp only at hb'; split at hb' <;> simp [Sys.enq_ag, Sys.deliver_ag, hba, hb] at hb' <;>
        (try split at hb') <;> simp_all
    | forward cb w =>
      simp only at hb'; split at hb' <;> simp [Sys.enq_ag, hba, hb] at hb' <;> (try split at hb') <;> simp_all
    | control tgt c =>
      simp only at hb'; split at hb' <;> simp [Sys.enq_ag, hba, hb] at hb' <;> (try split at hb') <;> simp_all
  | rootCreate n p _ =>
    simp only [upd] at hb'
    split at hb'
    · next e => cases hb'; exact Or.inr ⟨n, p, e, rfl, by simp [upd]⟩
    · rw [hb] at hb'; cases hb'
  | trans a r hr => simp [Sys.setAg_ag] at hb'; split at hb' <;> simp_all
  | handle a r qs rest hr => simp [Sys.setAg_ag] at hb'; split at hb' <;> simp_all
  | finish a r o hr => simp [Sys.setAg_ag] at hb'; split at hb' <;> simp_all
  | settle a u o => simp [Sys.enq_ag] at hb'; split at hb' <;> simp_all
  | report a u r o hr =>
    simp [Sys.enq_ag, Sys.setAg_ag] at hb'; split at hb' <;> (try split at hb') <;> simp_all
  | reportRoot b' r o hr => simp [Sys.setAg_ag] at hb'; split at hb' <;> simp_all
  | kill b' => simp [killS, hb] at hb'
  | refuse a r cb d => simp [Sys.deliver_ag] at hb'; split at hb' <;> simp_all
  | userSend n tgt w ask => split at hb' <;> simp [Sys.enq_ag] at hb' <;> split at hb' <;> simp_all
  | userControl n tgt c => simp [Sys.enq_ag] at hb'; split at hb' <;> simp_all
  | userAnswer n cb d w => simp [Sys.deliver_ag] at hb'; split at hb' <;> simp_all



/-! ### Tracing deliveries -/

/-- After an enqueue at `c`, an agent's record is the old one, with `e` appended if it is `c`. -/
theorem enq_rec {s : Sys P St Dat Fr V} {c b : ExecId} {e : Event (Msg V)} {r' : ARec P St Dat Fr V}
    (h : (s.enq c e).ag b = some r') :
    ∃ r, s.ag b = some r ∧ r'.prog = r.prog ∧ r'.x = r.x ∧ r'.started = r.started ∧ r'.reported = r.reported ∧
      (∀ x ∈ r'.q, x ∈ r.q ∨ (x = e ∧ b = c)) ∧ r.q <+: r'.q := by
  rw [Sys.enq_ag] at h
  split at h
  · next hbc =>
    cases hb : s.ag b with
    | none => rw [hb] at h; cases h
    | some r =>
      rw [hb] at h; cases h
      refine ⟨r, rfl, rfl, rfl, rfl, rfl, ?_, List.prefix_append _ _⟩
      intro x hx; simp at hx; rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx, hbc⟩
  · exact ⟨r', h, rfl, rfl, rfl, rfl, fun x hx => Or.inl hx, List.prefix_refl _⟩

theorem deliver_rec {s : Sys P St Dat Fr V} {d : Principal} {b : ExecId} {e : Event (Msg V)}
    {r' : ARec P St Dat Fr V} (h : (s.deliver d e).ag b = some r') :
    ∃ r, s.ag b = some r ∧ r'.prog = r.prog ∧ r'.x = r.x ∧ r'.started = r.started ∧ r'.reported = r.reported ∧
      (∀ x ∈ r'.q, x ∈ r.q ∨ (x = e ∧ d = .exec b)) ∧ r.q <+: r'.q := by
  cases d with
  | user n => exact ⟨r', h, rfl, rfl, rfl, rfl, fun x hx => Or.inl hx, List.prefix_refl _⟩
  | exec c =>
    obtain ⟨r, hr, h1, h2, h3, h4, h5, h6⟩ := enq_rec h
    refine ⟨r, hr, h1, h2, h3, h4, fun x hx => ?_, h6⟩
    rcases h5 x hx with h | ⟨h, hbc⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [hbc]⟩

theorem setAg_rec {s : Sys P St Dat Fr V} {a b : ExecId} {R r1 : ARec P St Dat Fr V}
    (h : (s.setAg a R).ag b = some r1) : (b = a ∧ r1 = R) ∨ (b ≠ a ∧ s.ag b = some r1) := by
  simp only [Sys.setAg_ag] at h
  split at h
  · next hb => cases h; exact Or.inl ⟨hb, rfl⟩
  · next hb => exact Or.inr ⟨hb, h⟩

/-- An open child execution: an agent whose end is not yet reported, or a running native execution. -/
def OpenExec (s : Sys P St Dat Fr V) (b : ExecId) : Prop :=
  (∃ rc, s.ag b = some rc ∧ rc.reported = false) ∨ s.nat b = some none

/-- What a newly delivered event can be. -/
def NewEv (s s' : Sys P St Dat Fr V) (b : ExecId) (r r' : ARec P St Dat Fr V) (e : Event (Msg V)) : Prop :=
  (e.kind = .completion →
     (e.id ∉ r.started ∧ e.id ∈ r'.started ∧ ¬ OpenExec s' (b.child e.id)) ∨
     (OpenExec s (b.child e.id) ∧ ¬ OpenExec s' (b.child e.id) ∧ r'.started = r.started)) ∧
  (∀ c, e.kind = .control c → Ancestor e.payload.src b)

/-- Executing a request that creates no execution leaves its child identity unused. -/
theorem execEff_noopen {s : Sys P St Dat Fr V} {a : ExecId} {ra : ARec P St Dat Fr V} {u : UUID}
    {v : Eff P V} (hfa : (s.ag (a.child u)).isNone) (hfn : (s.nat (a.child u)).isNone)
    (hv : ∀ p, v ≠ .create p) (hv' : ∀ op, v ≠ .native op) :
    ¬ OpenExec (execEff init s a ra u v) (a.child u) := by
  have hfa' := Option.isNone_iff_eq_none.mp hfa
  have hfn' := Option.isNone_iff_eq_none.mp hfn
  have base : ∀ rc, (s.setAg a { ra with started := u :: ra.started }).ag (a.child u) = some rc → False := by
    intro rc h1
    rcases setAg_rec h1 with ⟨he, -⟩ | ⟨-, h2⟩
    · exact child_ne_self a u he
    · rw [hfa'] at h2; cases h2
  rintro (⟨rc, hc, -⟩ | hn)
  · unfold execEff at hc
    cases v with
    | create p => exact hv p rfl
    | native op => exact hv' op rfl
    | send tgt w ask =>
      simp only at hc
      split at hc
      · split at hc
        · obtain ⟨r2, h2, -⟩ := enq_rec hc; obtain ⟨r1, h1, -⟩ := enq_rec h2; exact base r1 h1
        · obtain ⟨r2, h2, -⟩ := enq_rec hc; obtain ⟨r1, h1, -⟩ := enq_rec h2; exact base r1 h1
      · obtain ⟨r1, h1, -⟩ := enq_rec hc; exact base r1 h1
    | answer cb w =>
      simp only at hc
      split at hc
      · obtain ⟨r2, h2, -⟩ := enq_rec hc; obtain ⟨r1, h1, -⟩ := deliver_rec h2; exact base r1 h1
      · obtain ⟨r1, h1, -⟩ := enq_rec hc; exact base r1 h1
    | forward cb w =>
      simp only at hc
      split at hc
      · obtain ⟨r2, h2, -⟩ := enq_rec hc; obtain ⟨r1, h1, -⟩ := enq_rec h2; exact base r1 h1
      · obtain ⟨r1, h1, -⟩ := enq_rec hc; exact base r1 h1
    | control tgt c =>
      simp only at hc
      split at hc
      · obtain ⟨r2, h2, -⟩ := enq_rec hc; obtain ⟨r1, h1, -⟩ := enq_rec h2; exact base r1 h1
      · obtain ⟨r1, h1, -⟩ := enq_rec hc; exact base r1 h1
  · unfold execEff at hn
    cases v with
    | create p => exact hv p rfl
    | native op => exact hv' op rfl
    | send tgt w ask =>
      simp only at hn; split at hn <;> (try split at hn) <;> simp [hfn'] at hn
    | answer cb w => simp only at hn; split at hn <;> simp [hfn'] at hn
    | forward cb w => simp only at hn; split at hn <;> simp [hfn'] at hn
    | control tgt c => simp only at hn; split at hn <;> simp [hfn'] at hn

theorem queue_new {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId}
    {r r' : ARec P St Dat Fr V} (hdisj : ∀ c, (s.ag c).isSome → s.nat c = none)
    (hr : s.ag b = some r) (hr' : s'.ag b = some r') (e : Event (Msg V))
    (he' : e ∈ r'.q) (he : e ∉ r.q) : NewEv s s' b r r' e := by
  cases h with
  | trans a ra ha =>
    simp only [Sys.setAg_ag] at hr'; split at hr'
    · next hba => subst hba; rw [ha] at hr; cases hr; cases hr'; exact absurd he' he
    · rw [hr] at hr'; cases hr'; exact absurd he' he
  | handle a ra qs rest ha hq hv =>
    simp only [Sys.setAg_ag] at hr'; split at hr'
    · next hba =>
      subst hba; rw [ha] at hr; cases hr; cases hr'
      exfalso; apply he; rw [hq]
      rcases List.mem_append.mp he' with h1 | h1
      · exact List.mem_append_left _ (hv.queue.subset h1)
      · exact List.mem_append_right _ h1
    · rw [hr] at hr'; cases hr'; exact absurd he' he
  | finish a ra o ha =>
    simp only [Sys.setAg_ag] at hr'; split at hr'
    · next hba => subst hba; rw [ha] at hr; cases hr; cases hr'; exact absurd he' he
    · rw [hr] at hr'; cases hr'; exact absurd he' he
  | settle a u o hs =>
    simp only [Sys.enq_ag] at hr'
    split at hr'
    · next hba =>
      subst hba; simp [hr] at hr'; subst hr'
      simp at he'; rcases he' with h1 | h1
      · exact absurd h1 he
      · subst h1
        refine ⟨fun _ => Or.inr ⟨Or.inr hs, ?_, rfl⟩, fun c hc => by simp [compEv] at hc⟩
        have hn : s.ag (b.child u) = none := by
          cases hc : s.ag (b.child u) with
          | none => rfl
          | some w => have := hdisj (b.child u) (by rw [hc]; rfl); rw [hs] at this; cases this
        simp [OpenExec, upd, Sys.enq_ag, hn]
    · rw [hr] at hr'; cases hr'; exact absurd he' he
  | report a u rc o hc hl hrep =>
    obtain ⟨r1, h1, -, -, hst, -, hq, -⟩ := enq_rec hr'
    simp only [Sys.setAg_ag] at h1
    split at h1
    · next hbc =>
      subst hbc; rw [hc] at hr; cases hr; cases h1
      rcases hq e he' with h2 | ⟨_, h3⟩
      · exact absurd h2 he
      · exact absurd h3 (child_ne_self a u)
    · rw [hr] at h1; cases h1
      rcases hq e he' with h2 | ⟨rfl, rfl⟩
      · exact absurd h2 he
      · refine ⟨fun _ => Or.inr ⟨Or.inl ⟨rc, hc, hrep⟩, ?_, hst⟩, fun c hk => by simp at hk⟩
        have hn : s.nat (b.child u) = none := hdisj _ (by rw [hc]; rfl)
        simp [OpenExec, Sys.enq_ag, Sys.setAg_ag, hn]
  | reportRoot b' rc o hc _ _ _ =>
    simp only [Sys.setAg_ag] at hr'
    split at hr'
    · next hbc => subst hbc; rw [hc] at hr; cases hr; cases hr'; exact absurd he' he
    · rw [hr] at hr'; cases hr'; exact absurd he' he
  | kill b' _ =>
    simp only [killS, hr] at hr'
    split at hr' <;> (cases hr'; exact absurd he' he)
  | refuse a ra cb d _ _ _ _ =>
    obtain ⟨r1, h1, -, -, -, -, hq, -⟩ := deliver_rec hr'
    rw [hr] at h1; cases h1
    rcases hq e he' with h2 | ⟨rfl, _⟩
    · exact absurd h2 he
    · exact ⟨fun hk => by simp at hk, fun c hk => by simp at hk⟩
  | rootCreate n p hfree =>
    simp only [upd] at hr'
    split at hr'
    · next hbc => subst hbc; rw [hfree] at hr; cases hr
    · rw [hr] at hr'; cases hr'; exact absurd he' he
  | userSend n tgt w ask _ =>
    split at hr'
    · obtain ⟨r1, h1, -, -, -, -, hq, -⟩ := enq_rec hr'
      simp only at h1; rw [hr] at h1; cases h1
      rcases hq e he' with h2 | ⟨rfl, _⟩
      · exact absurd h2 he
      · exact ⟨fun hk => by simp at hk, fun c hk => by simp at hk⟩
    · obtain ⟨r1, h1, -, -, -, -, hq, -⟩ := enq_rec hr'
      rw [hr] at h1; cases h1
      rcases hq e he' with h2 | ⟨rfl, _⟩
      · exact absurd h2 he
      · exact ⟨fun hk => by simp at hk, fun c hk => by simp at hk⟩
  | userControl n tgt c hn =>
    obtain ⟨r1, h1, -, -, -, -, hq, -⟩ := enq_rec hr'
    rw [hr] at h1; cases h1
    rcases hq e he' with h2 | ⟨rfl, rfl⟩
    · exact absurd h2 he
    · refine ⟨fun hk => by simp at hk, fun c' hk => ?_⟩
      simp only [ctlEv_src]; exact hn.symm
  | userAnswer n cb d w _ _ =>
    obtain ⟨r1, h1, -, -, -, -, hq, -⟩ := deliver_rec hr'
    rw [hr] at h1; cases h1
    rcases hq e he' with h2 | ⟨rfl, _⟩
    · exact absurd h2 he
    · exact ⟨fun hk => by simp at hk, fun c hk => by simp at hk⟩
  | exec a ra u v ha hl hst hne hfa hfn =>
    suffices key : (e.kind = .completion → e.id ∉ r.started ∧ e.id ∈ r'.started ∧
          ¬ OpenExec (execEff init s a ra u v) (b.child e.id)) ∧
        (∀ c, e.kind = .control c → Ancestor e.payload.src b) by
      exact ⟨fun hk => Or.inl (key.1 hk), key.2⟩
    have hbc : b ≠ a.child u := by
      intro e; subst e; rw [Option.isNone_iff_eq_none.mp hfa] at hr; cases hr
    -- the record after the bookkeeping update, and what was delivered to `b` after it
    have base : ∀ r1 : ARec P St Dat Fr V,
        (s.setAg a { ra with started := u :: ra.started }).ag b = some r1 →
        r1.q = r.q ∧ (b = a → r = ra ∧ r1.started = u :: ra.started) := by
      intro r1 h1
      rcases setAg_rec h1 with ⟨rfl, rfl⟩ | ⟨hba, h2⟩
      · rw [ha] at hr; cases hr; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
      · rw [hr] at h2; cases h2; exact ⟨rfl, fun h => absurd h hba⟩
    -- an event delivered to `b` by `exec`: a completion of `u` (to `a`), a message, or an authorised control
    have fin : ∀ (r1 : ARec P St Dat Fr V),
        (s.setAg a { ra with started := u :: ra.started }).ag b = some r1 →
        ¬ OpenExec (execEff init s a ra u v) (a.child u) →
        r'.started = r1.started →
        ∀ x, x ∈ r'.q → x ∉ r.q →
        (x.kind = .completion → b = a ∧ x.id = u) →
        (∀ c, x.kind = .control c → Ancestor x.payload.src b) →
        (x.kind = .completion → x.id ∉ r.started ∧ x.id ∈ r'.started ∧
          ¬ OpenExec (execEff init s a ra u v) (b.child x.id)) ∧
        (∀ c, x.kind = .control c → Ancestor x.payload.src b) := by
      intro r1 h1 hno hs1 x _ _ hc hk
      obtain ⟨_, hra⟩ := base r1 h1
      refine ⟨fun hx => ?_, hk⟩
      obtain ⟨rfl, hid⟩ := hc hx
      obtain ⟨rfl, hs2⟩ := hra rfl
      rw [hid, hs1, hs2]; exact ⟨hst, List.mem_cons_self, hno⟩
    unfold execEff at hr'
    cases v with
    | create p =>
      simp only [upd] at hr'
      rw [if_neg hbc] at hr'
      obtain ⟨hq, -⟩ := base r' hr'
      exact absurd (hq ▸ he') he
    | native op =>
      obtain ⟨hq, -⟩ := base r' hr'
      exact absurd (hq ▸ he') he
    | send tgt w ask =>
      simp only at hr'
      split at hr'
      · split at hr'
        · obtain ⟨r2, h2, -, -, hs2, -, hq2, -⟩ := enq_rec hr'
          obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec h2
          obtain ⟨hb1, -⟩ := base r1 h1
          refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) (hs2.trans hs1) e he' he (fun hk => ?_) (fun c hk => ?_)
          · rcases hq2 e he' with h | ⟨rfl, rfl⟩
            · rcases hq1 e h with h | ⟨rfl, _⟩
              · exact absurd (hb1 ▸ h) he
              · simp at hk
            · exact ⟨rfl, rfl⟩
          · rcases hq2 e he' with h | ⟨rfl, rfl⟩
            · rcases hq1 e h with h | ⟨rfl, _⟩
              · exact absurd (hb1 ▸ h) he
              · simp at hk
            · simp at hk
        · obtain ⟨r2, h2, -, -, hs2, -, hq2, -⟩ := enq_rec hr'
          obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec h2
          obtain ⟨hb1, -⟩ := base r1 h1
          refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) (hs2.trans hs1) e he' he (fun hk => ?_) (fun c hk => ?_)
          · rcases hq2 e he' with h | ⟨rfl, rfl⟩
            · rcases hq1 e h with h | ⟨rfl, _⟩
              · exact absurd (hb1 ▸ h) he
              · simp at hk
            · exact ⟨rfl, rfl⟩
          · rcases hq2 e he' with h | ⟨rfl, rfl⟩
            · rcases hq1 e h with h | ⟨rfl, _⟩
              · exact absurd (hb1 ▸ h) he
              · simp at hk
            · simp at hk
      · obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec hr'
        obtain ⟨hb1, -⟩ := base r1 h1
        refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) hs1 e he' he (fun hk => ?_) (fun c hk => ?_)
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · exact ⟨rfl, rfl⟩
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · simp at hk
    | answer cb w =>
      simp only at hr'
      split at hr'
      · obtain ⟨r2, h2, -, -, hs2, -, hq2, -⟩ := enq_rec hr'
        obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := deliver_rec h2
        obtain ⟨hb1, -⟩ := base r1 h1
        refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) (hs2.trans hs1) e he' he (fun hk => ?_) (fun c hk => ?_)
        · rcases hq2 e he' with h | ⟨rfl, rfl⟩
          · rcases hq1 e h with h | ⟨rfl, _⟩
            · exact absurd (hb1 ▸ h) he
            · simp at hk
          · exact ⟨rfl, rfl⟩
        · rcases hq2 e he' with h | ⟨rfl, rfl⟩
          · rcases hq1 e h with h | ⟨rfl, _⟩
            · exact absurd (hb1 ▸ h) he
            · simp at hk
          · simp at hk
      · obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec hr'
        obtain ⟨hb1, -⟩ := base r1 h1
        refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) hs1 e he' he (fun hk => ?_) (fun c hk => ?_)
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · exact ⟨rfl, rfl⟩
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · simp at hk
    | forward cb w =>
      simp only at hr'
      split at hr'
      · obtain ⟨r2, h2, -, -, hs2, -, hq2, -⟩ := enq_rec hr'
        obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec h2
        obtain ⟨hb1, -⟩ := base r1 h1
        refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) (hs2.trans hs1) e he' he (fun hk => ?_) (fun c hk => ?_)
        · rcases hq2 e he' with h | ⟨rfl, rfl⟩
          · rcases hq1 e h with h | ⟨rfl, _⟩
            · exact absurd (hb1 ▸ h) he
            · simp at hk
          · exact ⟨rfl, rfl⟩
        · rcases hq2 e he' with h | ⟨rfl, rfl⟩
          · rcases hq1 e h with h | ⟨rfl, _⟩
            · exact absurd (hb1 ▸ h) he
            · simp at hk
          · simp at hk
      · obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec hr'
        obtain ⟨hb1, -⟩ := base r1 h1
        refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) hs1 e he' he (fun hk => ?_) (fun c hk => ?_)
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · exact ⟨rfl, rfl⟩
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · simp at hk
    | control tgt c =>
      simp only at hr'
      split at hr'
      · next hauth =>
        obtain ⟨r2, h2, -, -, hs2, -, hq2, -⟩ := enq_rec hr'
        obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec h2
        obtain ⟨hb1, -⟩ := base r1 h1
        refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) (hs2.trans hs1) e he' he (fun hk => ?_) (fun c' hk => ?_)
        · rcases hq2 e he' with h | ⟨rfl, rfl⟩
          · rcases hq1 e h with h | ⟨rfl, _⟩
            · exact absurd (hb1 ▸ h) he
            · simp at hk
          · exact ⟨rfl, rfl⟩
        · rcases hq2 e he' with h | ⟨rfl, rfl⟩
          · rcases hq1 e h with h | ⟨rfl, rfl⟩
            · exact absurd (hb1 ▸ h) he
            · simp only [ctlEv_src]; exact hauth.2
          · simp at hk
      · obtain ⟨r1, h1, -, -, hs1, -, hq1, -⟩ := enq_rec hr'
        obtain ⟨hb1, -⟩ := base r1 h1
        refine fin r1 h1 (execEff_noopen init hfa hfn (by simp) (by simp)) hs1 e he' he (fun hk => ?_) (fun c hk => ?_)
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · exact ⟨rfl, rfl⟩
        · rcases hq1 e he' with h | ⟨rfl, rfl⟩
          · exact absurd (hb1 ▸ h) he
          · simp at hk



/-- The engine's bookkeeping on an existing agent: what an `exec` step leaves of every record other than the new
    child's. -/
theorem execEff_rec {s : Sys P St Dat Fr V} {a b : ExecId} {ra r' : ARec P St Dat Fr V} {u : UUID} {v : Eff P V}
    (hfa : s.ag (a.child u) = none) (hb : (s.ag b).isSome)
    (h : (execEff init s a ra u v).ag b = some r') :
    ∃ r1, (s.setAg a { ra with started := u :: ra.started }).ag b = some r1 ∧ r'.prog = r1.prog ∧
      r'.x = r1.x ∧ r'.started = r1.started ∧ r'.reported = r1.reported ∧ r1.q <+: r'.q := by
  have hbc : b ≠ a.child u := by intro e; subst e; rw [hfa] at hb; cases hb
  unfold execEff at h
  cases v with
  | create p => simp only [upd] at h; rw [if_neg hbc] at h; exact ⟨r', h, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
  | native op => exact ⟨r', h, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
  | send tgt w ask =>
    simp only at h
    split at h
    · split at h
      · obtain ⟨r2, h2, p2, x2, s2, d2, -, q2⟩ := enq_rec h
        obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h2
        exact ⟨r1, h1, p2.trans p1, x2.trans x1, s2.trans s1, d2.trans d1, q1.trans q2⟩
      · obtain ⟨r2, h2, p2, x2, s2, d2, -, q2⟩ := enq_rec h
        obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h2
        exact ⟨r1, h1, p2.trans p1, x2.trans x1, s2.trans s1, d2.trans d1, q1.trans q2⟩
    · obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h
      exact ⟨r1, h1, p1, x1, s1, d1, q1⟩
  | answer cb w =>
    simp only at h
    split at h
    · obtain ⟨r2, h2, p2, x2, s2, d2, -, q2⟩ := enq_rec h
      obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := deliver_rec h2
      exact ⟨r1, h1, p2.trans p1, x2.trans x1, s2.trans s1, d2.trans d1, q1.trans q2⟩
    · obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h
      exact ⟨r1, h1, p1, x1, s1, d1, q1⟩
  | forward cb w =>
    simp only at h
    split at h
    · obtain ⟨r2, h2, p2, x2, s2, d2, -, q2⟩ := enq_rec h
      obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h2
      exact ⟨r1, h1, p2.trans p1, x2.trans x1, s2.trans s1, d2.trans d1, q1.trans q2⟩
    · obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h
      exact ⟨r1, h1, p1, x1, s1, d1, q1⟩
  | control tgt c =>
    simp only at h
    split at h
    · obtain ⟨r2, h2, p2, x2, s2, d2, -, q2⟩ := enq_rec h
      obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h2
      exact ⟨r1, h1, p2.trans p1, x2.trans x1, s2.trans s1, d2.trans d1, q1.trans q2⟩
    · obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec h
      exact ⟨r1, h1, p1, x1, s1, d1, q1⟩

/-- How one system step changes an existing agent's record. Either (A) the agent takes one agent step of its own —
    its transition, its handler, the engine's end, or KILL — and the engine's records of it are unchanged; or (B) the
    engine only appends to its queue, records the one live request it executes, or records that its end was
    reported. Its program never changes. -/
theorem rec_step {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId}
    {r r' : ARec P St Dat Fr V} (hr : s.ag b = some r) (hr' : s'.ag b = some r') :
    r'.prog = r.prog ∧
    ((Step (progs r.prog) (r.q, r.x) (r'.q, r'.x) ∧ r'.started = r.started ∧ r'.reported = r.reported) ∨
     (r'.x = r.x ∧ r.q <+: r'.q ∧
      (r'.started = r.started ∨ ∃ u v, r'.started = u :: r.started ∧ r.x.live u = some v ∧ u ∉ r.started ∧
         ¬ r.x.life.IsEnded ∧ s' = execEff init s b r u v ∧ s.ag (b.child u) = none ∧
         s.nat (b.child u) = none) ∧
      (r'.reported = r.reported ∨ (r'.reported = true ∧ r.x.life.IsEnded)))) := by
  cases h with
  | trans a ra ha hc hv =>
    rcases setAg_rec hr' with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rw [ha] at hr; cases hr; exact ⟨rfl, Or.inl ⟨Step.trans _ _ hc hv, rfl, rfl⟩⟩
    · rw [hr] at h2; cases h2; exact ⟨rfl, Or.inr ⟨rfl, List.prefix_refl _, Or.inl rfl, Or.inl rfl⟩⟩
  | handle a ra qs rest ha hq hv =>
    rcases setAg_rec hr' with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rw [ha] at hr; cases hr
      refine ⟨rfl, Or.inl ⟨?_, rfl, rfl⟩⟩
      simp only [hq]; exact Step.handle qs rest _ hv
    · rw [hr] at h2; cases h2; exact ⟨rfl, Or.inr ⟨rfl, List.prefix_refl _, Or.inl rfl, Or.inl rfl⟩⟩
  | finish a ra o ha hl hn hh =>
    rcases setAg_rec hr' with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rw [ha] at hr; cases hr; exact ⟨rfl, Or.inl ⟨Step.finish _ _ o hl hn hh, rfl, rfl⟩⟩
    · rw [hr] at h2; cases h2; exact ⟨rfl, Or.inr ⟨rfl, List.prefix_refl _, Or.inl rfl, Or.inl rfl⟩⟩
  | exec a ra u v ha hl hst hne hfa hfn =>
    obtain ⟨r1, h1, p1, x1, s1, d1, q1⟩ :=
      execEff_rec init (Option.isNone_iff_eq_none.mp hfa) (by rw [hr]; rfl) hr'
    rcases setAg_rec h1 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rw [ha] at hr; cases hr
      exact ⟨p1, Or.inr ⟨x1, q1, Or.inr ⟨u, v, s1, hl, hst, hne, rfl, Option.isNone_iff_eq_none.mp hfa,
        Option.isNone_iff_eq_none.mp hfn⟩, Or.inl d1⟩⟩
    · rw [hr] at h2; cases h2; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩
  | settle a u o _ =>
    obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec hr'
    simp only at h1; rw [hr] at h1; cases h1; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩
  | report a u rc o hc hl hrep =>
    obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec hr'
    rcases setAg_rec h1 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rw [hc] at hr; cases hr
      refine ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inr ⟨d1, ?_⟩⟩⟩
      rw [hl]; trivial
    · rw [hr] at h2; cases h2; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩
  | reportRoot b' rc o hc _ hl _ =>
    rcases setAg_rec hr' with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rw [hc] at hr; cases hr
      refine ⟨rfl, Or.inr ⟨rfl, List.prefix_refl _, Or.inl rfl, Or.inr ⟨rfl, ?_⟩⟩⟩; rw [hl]; trivial
    · rw [hr] at h2; cases h2; exact ⟨rfl, Or.inr ⟨rfl, List.prefix_refl _, Or.inl rfl, Or.inl rfl⟩⟩
  | kill b' _ =>
    simp only [killS, hr] at hr'
    split at hr'
    · next hk => cases hr'; exact ⟨rfl, Or.inl ⟨Step.kill _ _ hk.2.2, rfl, rfl⟩⟩
    · cases hr'; exact ⟨rfl, Or.inr ⟨rfl, List.prefix_refl _, Or.inl rfl, Or.inl rfl⟩⟩
  | refuse a ra cb d _ _ _ _ =>
    obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := deliver_rec hr'
    rw [hr] at h1; cases h1; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩
  | rootCreate n p hfree =>
    simp only [upd] at hr'
    split at hr'
    · next hbc => subst hbc; rw [hfree] at hr; cases hr
    · rw [hr] at hr'; cases hr'; exact ⟨rfl, Or.inr ⟨rfl, List.prefix_refl _, Or.inl rfl, Or.inl rfl⟩⟩
  | userSend n tgt w ask _ =>
    split at hr'
    · obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec hr'
      simp only at h1; rw [hr] at h1; cases h1; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩
    · obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec hr'
      rw [hr] at h1; cases h1; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩
  | userControl n tgt c _ =>
    obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := enq_rec hr'
    rw [hr] at h1; cases h1; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩
  | userAnswer n cb d w _ _ =>
    obtain ⟨r1, h1, p1, x1, s1, d1, -, q1⟩ := deliver_rec hr'
    rw [hr] at h1; cases h1; exact ⟨p1, Or.inr ⟨x1, q1, Or.inl s1, Or.inl d1⟩⟩

/-- How native executions change: one is started by executing a `native` request, or a running one settles. -/
theorem nat_step {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') {b : ExecId}
    (hne : s'.nat b ≠ s.nat b) :
    (∃ a ra u op, s.ag a = some ra ∧ ra.x.live u = some (.native op) ∧ u ∉ ra.started ∧ b = a.child u ∧
       s.nat b = none ∧ s.ag b = none ∧ s'.nat b = some none ∧
       ∃ ra', s'.ag a = some ra' ∧ u ∈ ra'.started) ∨
    (∃ o, s.nat b = some none ∧ s'.nat b = some (some o)) := by
  cases h with
  | exec a ra u v ha hl hst hnd hfa hfn =>
    unfold execEff at hne ⊢
    cases v with
    | native op =>
      simp only [upd] at hne ⊢
      split at hne
      · next hb =>
        subst hb
        refine Or.inl ⟨a, ra, u, op, ha, hl, hst, rfl, Option.isNone_iff_eq_none.mp hfn,
          Option.isNone_iff_eq_none.mp hfa, by simp, { ra with started := u :: ra.started },
          by simp [Sys.setAg_ag], List.mem_cons_self⟩
      · exact absurd rfl hne
    | create p => exact absurd rfl hne
    | send tgt w ask => simp only at hne; split at hne <;> (try split at hne) <;> simp at hne
    | answer cb w => simp only at hne; split at hne <;> simp at hne
    | forward cb w => simp only at hne; split at hne <;> simp at hne
    | control tgt c => simp only at hne; split at hne <;> simp at hne
  | settle a u o hs =>
    simp only [Sys.enq_nat, upd] at hne ⊢
    split at hne
    · next hb => subst hb; exact Or.inr ⟨o, hs, by simp⟩
    · exact absurd rfl hne
  | userSend n tgt w ask => split at hne <;> simp at hne
  | _ => simp_all [killS]



theorem k_step {s s' : Sys P St Dat Fr V} (h : SStep progs init s s') :
    s.cbNext ≤ s'.cbNext ∧ (∀ n, s.uc n ≤ s'.uc n) ∧ (∀ n cb, cb ∈ s.userHeld n → cb ∈ s'.userHeld n) ∧
    (∀ cb d, s'.cbs cb = some d → s.cbs cb = some d ∨ (cb = s.cbNext ∧ s.cbNext < s'.cbNext)) := by
  cases h with
  | exec a ra u v =>
    unfold execEff
    cases v with
    | create p => simp
    | native op => simp
    | send tgt w ask =>
      simp only
      split
      · split
        · refine ⟨by simp, by simp, by simp, fun cb d hc => ?_⟩
          simp [upd] at hc; split at hc
          · next he => exact Or.inr ⟨he, by simp⟩
          · exact Or.inl hc
        · simp
      · simp
    | answer cb w =>
      simp only
      split
      · refine ⟨by simp, by simp, by simp, fun cb' d hc => ?_⟩
        simp [upd] at hc; exact Or.inl hc.2
      · simp
    | forward cb w =>
      simp only
      split
      · simp
      · refine ⟨by simp, by simp, fun n c hc => ?_, by simp⟩
        simp [upd]; split
        · next he => subst he; exact List.mem_cons_of_mem _ hc
        · exact hc
    | control tgt c => simp only; split <;> simp
  | rootCreate n p _ =>
    refine ⟨Nat.le_refl _, fun m => ?_, by simp, by simp⟩
    simp only [upd]; split
    · next he => subst he; omega
    · exact Nat.le_refl _
  | refuse a ra cb d =>
    refine ⟨by simp, by simp, by simp, fun cb' d' hc => ?_⟩
    simp [upd] at hc; exact Or.inl hc.2
  | userAnswer n cb d w =>
    refine ⟨by simp, by simp, by simp, fun cb' d' hc => ?_⟩
    simp [upd] at hc; exact Or.inl hc.2
  | userSend n tgt w ask =>
    split
    · refine ⟨by simp, by simp, by simp, fun cb d hc => ?_⟩
      simp [upd] at hc; split at hc
      · next he => exact Or.inr ⟨he, by simp⟩
      · exact Or.inl hc
    · simp
  | _ => simp [killS]

end

end Entelia
