module

/-
  T7, conditional progress (core.md §10, §13), over infinite runs and for every size.

  A run is an infinite sequence of states, each step a rule step or a stutter. Weak fairness of an action: if it is
  enabled from some point on for ever, it is taken at some later point. Under the weak fairness the engine owes
  (and finitely many interruptions, which a run need not have at all), the theorems below show:
  * a completion queued at a receiving principal is eventually reflected (or its principal ends, or it is otherwise
    taken) — `completion_eventually_reflected`;
  * an EventRef queued at a receiving principal eventually leaves that queue — `queued_eventref_leaves`;
  * a committed native intent is eventually dispatched (or its execution ends) — `intent_eventually_dispatched`;
  * the engine's alternation of transition and handler: whenever a transition is ready at two consecutive scheduling
    points, it runs at one of them, however many messages arrive — `alternation_no_starvation`.
  All rest on one lemma (`wf_leads_to`): a pending condition that its action ends, and that keeps the action enabled,
  does not last for ever under weak fairness.
-/
public import Entelia.Model.Concurrent
public import Entelia.Model.Progress

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

/-! ## Weak fairness -/

/-- Weak fairness of an action along a run: if `enabled` holds from `n` on for ever, the action is taken at some
    `m ≥ n`. -/
def WeakFair {α : Type} (r : Nat → α) (enabled : α → Prop) (taken : α → α → Prop) : Prop :=
  ∀ n, (∀ m, n ≤ m → enabled (r m)) → ∃ m, n ≤ m ∧ taken (r m) (r (m + 1))

/-- **Leads-to under weak fairness.** If `pending` keeps the action enabled, and taking the action ends `pending`,
    then whatever is pending is eventually not. -/
theorem wf_leads_to {α : Type} {r : Nat → α} {enabled : α → Prop} {taken : α → α → Prop} {pending : α → Prop}
    (hwf : WeakFair r enabled taken) (hen : ∀ m, pending (r m) → enabled (r m))
    (hend : ∀ m, pending (r m) → taken (r m) (r (m + 1)) → ¬ pending (r (m + 1))) (n : Nat) :
    ∃ m, n ≤ m ∧ ¬ pending (r m) := by
  refine Classical.byContradiction fun hno => ?_
  have always : ∀ m, n ≤ m → pending (r m) := fun m hm =>
    Classical.byContradiction fun h => hno ⟨m, hm, h⟩
  obtain ⟨m, hm, ht⟩ := hwf n (fun m hm => hen m (always m hm))
  exact hend m (always m hm) ht (always (m + 1) (Nat.le_succ_of_le hm))

variable {V : Type}

/-! ## Runs of the execution model -/

/-- A run: every step is a rule step or a stutter. -/
def IsRun (r : Nat → Sys V) : Prop := ∀ n, Step (r n) (r (n + 1)) ∨ r (n + 1) = r n

theorem run_reach {r : Nat → Sys V} (hr : IsRun r) (h0 : Reach Sys.init (r 0)) (n : Nat) : Reach Sys.init (r n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rcases hr n with h | h
    · exact Reach.tail ih h
    · rw [h]; exact ih

/-- Event `e` is queued at `p`. -/
def Queued (σ : Sys V) (p : Principal) (e : Event V) : Prop := ∃ b, σ.box p = some b ∧ e ∈ b.inbox

theorem not_queued_after_take (σ : Sys V) (p : Principal) (e : Event V) (f : Box V → Box V)
    (hf : ∀ b, (f b).inbox = b.take e) : ¬ Queued (σ.modBox p f) p e := by
  rintro ⟨b', hb', he⟩
  rw [Sys.box_modBox, if_pos rfl] at hb'
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp hb'
  rw [hf] at he
  simp [Box.take] at he

/-- After the engine resolves a queued message from the queue, that message is no longer queued. -/
theorem not_queued_resolveQ (σ : Sys V) (p : Principal) (e : Event V) (u : IxId) (o : Outcome)
    (hk : e.kind = .message) : ¬ Queued (σ.doResolveQ p e u o) p e := by
  rintro ⟨b', hb', he'⟩
  simp only [Sys.doResolveQ, Sys.box_recRes, Sys.box_markFin, Sys.box_tick] at hb'
  have base : ¬ Queued (σ.modBox p (fun b => { b with inbox := b.take e })) p e :=
    not_queued_after_take σ p e _ (fun _ => rfl)
  unfold Sys.complete at hb'
  split at hb'
  · rw [Sys.enq_eq, Sys.box_modBox] at hb'
    split at hb'
    · next eq =>
      obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb'
      rcases List.mem_append.mp he' with h | h
      · exact base ⟨b1, by rw [← eq] at hb1; exact hb1, h⟩
      · simp only [List.mem_singleton] at h; rw [h] at hk; simp [compEv] at hk
    · exact base ⟨b', hb', he'⟩
  · exact base ⟨b', hb', he'⟩

/-- **Completions are reflected.** Under weak fairness of reflecting a completion `e` queued at `p`, a completion queued
    at a receiving principal does not stay queued there for ever (while `p` receives). -/
theorem completion_eventually_reflected {r : Nat → Sys V} (hr : IsRun r) (h0 : Reach Sys.init (r 0))
    (p : Principal) (e : Event V) (o : Outcome) (hk : e.kind = .completion o)
    (hwf : WeakFair r (fun σ => ∃ u, Step σ (σ.doReflect p e u o))
      (fun σ σ' => ∃ u, σ' = σ.doReflect p e u o)) (n : Nat) :
    ∃ m, n ≤ m ∧ ¬ (Queued (r m) p e ∧ (r m).receives p = true) := by
  refine wf_leads_to (pending := fun σ => Queued σ p e ∧ σ.receives p = true) hwf
    (fun m ⟨⟨b, hb, he⟩, hp⟩ => ?_) (fun m _ ⟨u, ht⟩ ⟨hq, _⟩ => ?_) n
  · exact completion_reflectable (global_validity_full (run_reach hr h0 m)).inv hp hb he hk
  · rw [ht] at hq; exact not_queued_after_take _ p e _ (fun _ => rfl) hq

/-- **A queued EventRef leaves the queue.** Under weak fairness of the engine resolving a queued message `e` carrying an
    EventRef at `p`, such a message does not stay queued at a receiving `p` for ever: it is resolved, forwarded or taken
    in. (That every interaction is finally resolved is deliberately not claimed: a holder may keep an EventRef.) -/
theorem queued_eventref_leaves {r : Nat → Sys V} (p : Principal) (e : Event V) (u : IxId)
    (hk : e.kind = .message) (hu : e.ref = some u) (o : Outcome)
    (hwf : WeakFair r (fun σ => Step σ (σ.doResolveQ p e u o)) (fun σ σ' => σ' = σ.doResolveQ p e u o)) (n : Nat) :
    ∃ m, n ≤ m ∧ ¬ (Queued (r m) p e ∧ (r m).receives p = true) := by
  refine wf_leads_to (pending := fun σ => Queued σ p e ∧ σ.receives p = true) hwf
    (fun m ⟨⟨b, hb, he⟩, hp⟩ => queued_resolvable hp hb he hk hu o) (fun m _ ht ⟨hq, _⟩ => ?_) n
  rw [ht] at hq
  exact not_queued_resolveQ (r m) p e u o hk hq

/-! ## Runs of the concurrent engine -/

variable {S D : Type}

def IsCRun (P : Program V S D) (r : Nat → CState V S D) : Prop := ∀ n, CStep P (r n) (r (n + 1)) ∨ r (n + 1) = r n

/-- **Committed intents are dispatched.** Under weak fairness of the provider's dispatch of native execution `x`, a
    committed, unended native intent that has not been executed does not stay so for ever. -/
theorem intent_eventually_dispatched {P : Program V S D} {r : Nat → CState V S D} (x : ExecId)
    (hwf : WeakFair r (fun c => ∃ i, c.store.sys.xi x = some i ∧ i.kind = .native ∧ i.life.isEnded = false ∧ c.exec x = 0)
      (fun c c' => c' = { c with exec := upd c.exec x (c.exec x + 1) })) (n : Nat) :
    ∃ m, n ≤ m ∧ ¬ ((∃ i, (r m).store.sys.xi x = some i ∧ i.kind = .native ∧ i.life.isEnded = false) ∧
      (r m).exec x = 0) := by
  refine wf_leads_to (pending := fun c => (∃ i, c.store.sys.xi x = some i ∧ i.kind = .native ∧ i.life.isEnded = false) ∧
    c.exec x = 0) hwf (fun m ⟨⟨i, h1, h2, h3⟩, h4⟩ => ⟨i, h1, h2, h3, h4⟩) (fun m _ ht ⟨_, h⟩ => ?_) n
  rw [ht] at h; simp [upd] at h

/-! ## The engine's scheduling: alternation -/

/-- One scheduling decision for an agent: run its transition or its handler. With alternation, the engine prefers the
    side whose turn it is, and runs the other only when the preferred one cannot run. -/
def schedule (turnT canT canH : Bool) : Option Bool × Bool :=
  if canT && (turnT || !canH) then (some true, false)       -- run the transition; the handler's turn next
  else if canH then (some false, true)                       -- run the handler; the transition's turn next
  else (none, turnT)

/-- A sequence of scheduling decisions from a turn and the readiness at each point. -/
def turns (turn0 : Bool) (canT canH : Nat → Bool) : Nat → Bool
  | 0 => turn0
  | n + 1 => (schedule (turns turn0 canT canH n) (canT n) (canH n)).2

/-- **No starvation by alternation.** Whatever arrives, if the transition is ready at two consecutive scheduling
    points, it runs at one of them. Messages arriving for ever cannot starve the transition, and symmetrically. -/
theorem alternation_no_starvation (turn0 : Bool) (canT canH : Nat → Bool) (n : Nat)
    (h1 : canT n = true) (h2 : canT (n + 1) = true) :
    (schedule (turns turn0 canT canH n) (canT n) (canH n)).1 = some true ∨
      (schedule (turns turn0 canT canH (n + 1)) (canT (n + 1)) (canH (n + 1))).1 = some true := by
  by_cases h : (schedule (turns turn0 canT canH n) (canT n) (canH n)).1 = some true
  · exact Or.inl h
  · right
    have hturn : turns turn0 canT canH (n + 1) = true := by
      simp only [turns]
      unfold schedule at h ⊢
      rw [h1] at h ⊢
      cases ht : turns turn0 canT canH n <;> cases hh : canH n <;> simp_all
    unfold schedule; rw [h2, hturn]; simp

theorem alternation_no_starvation_handler (turn0 : Bool) (canT canH : Nat → Bool) (n : Nat)
    (h1 : canH n = true) (h2 : canH (n + 1) = true) :
    (schedule (turns turn0 canT canH n) (canT n) (canH n)).1 = some false ∨
      (schedule (turns turn0 canT canH (n + 1)) (canT (n + 1)) (canH (n + 1))).1 = some false := by
  by_cases h : (schedule (turns turn0 canT canH n) (canT n) (canH n)).1 = some false
  · exact Or.inl h
  · right
    have hturn : turns turn0 canT canH (n + 1) = false := by
      simp only [turns]
      unfold schedule at h ⊢
      rw [h1] at h ⊢
      cases ht : turns turn0 canT canH n <;> cases hc : canT n <;> simp_all
    unfold schedule; rw [h2, hturn]; cases canT (n + 1) <;> simp

/-! ## Runs of the agent system -/

theorem parent_ne_self (x : ExecId) : x.parent ≠ .exec x := by
  unfold ExecId.parent; split
  · exact fun e => Principal.noConfusion e
  · next h =>
    intro e
    have := congrArg (fun y => y.path.length) (Principal.exec.inj e)
    simp only [List.length_dropLast] at this; omega

def IsARun (P : Program V S D) (r : Nat → AState V S D) : Prop :=
  ∀ n, AgentStep P (r n) (r (n + 1)) ∨ r (n + 1) = r n

/-- **An agent's undeclared message leaves its queue** (T7 on agent-system runs). Under weak fairness of the engine's
    default for agent `x` and message `e`, a business message `e` that `x` neither declares nor gives to engine handling
    does not stay queued for ever at `x` while `x` is a receiving agent: the default drops it, forwards it to the
    parent, or resolves its EventRef Failed. -/
theorem undeclared_message_leaves {P : Program V S D} {r : Nat → AState V S D} (x : ExecId) (e : Event V)
    (hk : e.kind = .message) (hd : P.declared e = false) (hE : P.engineHandled e = false)
    (hwf : WeakFair r (fun a => ∃ a', EngineDefault P x a a')
      (fun a a' => a'.sys = a.sys.doIgnore (.exec x) e ∨ a'.sys = a.sys.doForwardQ (.exec x) e x.parent ∨
        ∃ u, a'.sys = a.sys.doResolveQ (.exec x) e u .failed)) (n : Nat) :
    ∃ m, n ≤ m ∧ ¬ (Queued (r m).sys (.exec x) e ∧ (r m).sys.receives (.exec x) = true ∧ isAgent (r m).sys x) := by
  refine wf_leads_to (pending := fun a => Queued a.sys (.exec x) e ∧ a.sys.receives (.exec x) = true ∧ isAgent a.sys x)
    hwf (fun m ⟨⟨b, hb, he⟩, hrx, hx⟩ => ?_) (fun m _ ht ⟨hq, _⟩ => ?_) n
  · cases hr : e.ref with
    | none => exact ⟨_, EngineDefault.drop _ e b hx (Or.inl hd) hE hrx hb he hk hr⟩
    | some u =>
      by_cases hp : (r m).sys.can (.exec x) x.parent .msg = true ∧ (r m).sys.receives x.parent = true
      · exact ⟨_, EngineDefault.toParent _ e u b hx (Or.inl hd) hE hrx hb he hk hr hp.1 hp.2⟩
      · exact ⟨_, EngineDefault.fail _ e u b hx (Or.inl hd) hE hrx hb he hk hr hp⟩
  · rcases ht with ht | ht | ⟨u, ht⟩ <;> rw [ht] at hq
    · exact not_queued_after_take _ _ e _ (fun _ => rfl) hq
    · obtain ⟨b', hb', he'⟩ := hq
      unfold Sys.doForwardQ at hb'
      rw [Sys.box_markFin, Sys.box_tick, Sys.box_tickE, Sys.enq_eq, Sys.box_modBox,
        if_neg (fun h => parent_ne_self x h.symm)] at hb'
      exact not_queued_after_take _ _ e _ (fun _ => rfl) ⟨b', hb', he'⟩
    · exact not_queued_resolveQ _ _ e u .failed hk hq

end Entelia.Model
