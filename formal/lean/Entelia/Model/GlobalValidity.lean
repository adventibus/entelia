module

/-
  T1, structural part (core.md §13): every reachable state of the execution model satisfies the structural invariant
  `Inv` — derived from the rules, never assumed. Causal integrity, the rest of T1, is in Causal.lean/Integrity.lean.
  Every rule's preservation is a separate theorem (Preserve.lean, Close.lean); here they are
  combined by cases on the step and by induction on reachability.

  The invariant gives:
  * Resource conservation (T2): every created interaction is in exactly one place — an EventRef held, carried by a
    queued event, or an execution's creation ref; its completion in transit; a Ready result; or finished — and the
    EffectRef is live exactly while the interaction is open (`#EffectRef_live = r + c`, `#EffectRef_ready = d`).
  * Well-formed boxes: unique event identities per queue, completions only at their owner and carrying nothing,
    only messages carry EventRefs.
  * Identity and lifecycle shape: executions are named by their creating interaction; ended executions hold nothing;
    open executions hold their creation ref.

  Execution uniformity (T3) holds by construction: agents, native workers and users use the same rules.
-/
public import Entelia.Model.Close

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type}

/-- Every atomic operation preserves the invariant. -/
theorem inv_step {σ σ' : Sys V} (h : Inv σ) (hs : Step σ σ') : Inv σ' := by
  cases hs with
  | join n hn => exact inv_join h hn
  | spawn p k a hp => exact inv_spawn h k a hp
  | ask p t body hp _ ht => exact inv_ask h body hp ht
  | askFail p t hp _ _ => exact inv_fail h (receives_of_active hp)
  | send p t k body r hk hp _ ht =>
    refine inv_send h k body (receives_of_active hp) ht (fun o ho => ?_)
    rcases hk with ⟨hk, -⟩ | ⟨c, hk, -⟩ <;> rw [hk] at ho <;> cases ho
  | sendFail p t r hp _ _ => exact inv_fail h (receives_of_active hp)
  | grant p q t r hp _ => exact inv_grant h p q t r hp
  | forward p u t b hp hb hu _ ht => exact inv_forward h hp hb hu ht
  | forwardFail p u t b hp _ _ _ _ => exact inv_fail h hp
  | forwardQ p e u t b hp hb he hk hr _ ht => exact inv_forwardQ h hp hb he hk hr ht
  | resolve p u o body b hp hb hu => exact inv_resolve h o body hp hb hu
  | resolveQ p e u o b hp hb he hk hr => exact inv_resolveQ h o hp hb he hk hr
  | withdraw p q u b hp _ hq hb hu => exact inv_withdraw h hp hq hb hu
  | withdrawQ p q e u b hp _ hq hb he hk hr => exact inv_withdrawQ h hp hq hb he hk hr
  | emit p u body b hp _ _ ht => exact inv_emit h body hp ht
  | admit p e b hp hb he hk => exact inv_admit h hp hb he hk
  | ignore p e b hp hb he hd => exact inv_ignore h hp hb he hd
  | reflect p e u o b hp hb he hk ha hl => exact inv_reflect h hp hb he hk ha hl
  | observe p e u b hp hb he hk _ hl => exact inv_observe h hp hb he hk hl
  | consume p u o v b hp hb hx => exact inv_consume h hp hb hx
  | control x nd i e c l hn hi he hk hl => exact inv_control h hn hi he hk hl
  | beginEnd x nd i o hn hi hl => exact inv_beginEnd h o hn hi hl
  | finish x nd i o vF hn hi hl hpo hpi hq => exact inv_finish h vF hn hi hl hpo hpi hq
  | kill p b _ _ _ => exact inv_close h b .cancelled
  | nativeEnd x i o vF _ _ _ => exact inv_close h x o

/-- The invariant holds along every run from a valid state. -/
theorem inv_reach {σ σ' : Sys V} (hr : Reach σ σ') (h : Inv σ) : Inv σ' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact inv_step ih hs

/-- **T1, structural part.** Every reachable state satisfies the structural invariant `Inv`. The full T1 adds causal
    integrity: `global_validity_full` (Integrity.lean). -/
theorem structural_validity {σ : Sys V} (hr : Reach Sys.init σ) : Inv σ :=
  inv_reach hr inv_init

/-- **T2, Resource conservation.** In every reachable state, every created interaction is in exactly one place, and
    nothing uncreated is anywhere. -/
theorem resource_conservation {σ : Sys V} (hr : Reach Sys.init σ) (u : IxId) (hu : Born σ u) :
    ∃ L, At σ u L ∧ ∀ L', At σ u L' → L' = L := by
  have h := structural_validity hr
  obtain ⟨L, hL⟩ := h.cons.ex u hu
  exact ⟨L, hL, fun L' hL' => h.cons.uniq u L' L hL' hL⟩

/-- **T2, EffectRef count.** The requester's EffectRef is live exactly while the interaction is open (an EventRef or
    its completion in transit), and Ready exactly when its result is held: no duplicated or orphaned EffectRef. -/
theorem effect_ref_correspondence {σ : Sys V} (hr : Reach Sys.init σ) (u : IxId) :
    (Live σ u ↔ ∃ L, At σ u L ∧ L.Open) ∧
    ∀ b, σ.box u.owner = some b → ((b.pout.map (·.1)).Nodup ∧ ∀ x ∈ b.pout, x.1.owner = u.owner) := by
  have h := structural_validity hr
  exact ⟨h.cons.live u, fun b hb => ⟨(h.wf _ b hb).pout, (h.wf _ b hb).owner⟩⟩

end Entelia.Model
