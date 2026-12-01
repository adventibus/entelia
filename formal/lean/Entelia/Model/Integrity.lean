module

/-
  T1 in full (core.md §13): every reachable state satisfies the structural invariant `Inv` (GlobalValidity.lean)
  and causal integrity `Causal` (Causal.lean). Together they are the global invariant `GlobalInv`.

  Causal integrity says that results agree with resolutions, which conservation alone does not fix:
  * a completion in transit and a Ready result carry exactly the outcome and value their EventRef was resolved with;
  * a held EventRef is unresolved;
  * a recorded resolution never changes (an outcome is immutable), so a consumed result is the resolved one.
-/
public import Entelia.Model.Causal

@[expose] public section

set_option linter.unusedSectionVars false

namespace Entelia.Model

variable {V : Type} {σ σ' : Sys V}

/-- Every atomic operation preserves causal integrity. -/
theorem causal_step (h : Inv σ) (hc : Causal σ) (hs : Step σ σ') : Causal σ' := by
  cases hs with
  | join n _ => exact causal_join hc n
  | spawn p k a hp => exact causal_spawn h hc k a hp
  | ask p t body _ _ _ => exact causal_ask hc body
  | askFail p t hp _ _ => exact causal_fail h hc (receives_of_active hp)
  | send p t k body r _ _ _ _ =>
    unfold Sys.doSend; exact causal_sendLike hc _ (fun u e => by cases e) rfl
  | sendFail p t r hp _ _ => exact causal_fail h hc (receives_of_active hp)
  | grant p q t r _ _ => exact causal_grant hc p q t r
  | forward p u t b _ hb hu _ _ => exact causal_forward hc hb hu
  | forwardFail p u t b hp _ _ _ _ => exact causal_fail h hc hp
  | forwardQ p e u t b _ hb he _ _ _ _ => exact causal_forwardQ hc hb he
  | resolve p u o body b _ hb hu => exact causal_resolve h hc o body hb hu
  | resolveQ p e u o b _ hb he _ hr => exact causal_resolveQ h hc o hb he hr
  | withdraw p q u b _ _ _ hb hu => exact causal_withdraw h hc hb hu
  | withdrawQ p q e u b _ _ _ hb he _ hr => exact causal_withdrawQ h hc hb he hr
  | emit p u body b _ _ _ _ =>
    unfold Sys.doEmit; exact causal_sendLike hc _ (fun u e => by cases e) rfl
  | admit p e b _ hb he _ => exact causal_admit hc hb he
  | ignore p e b _ _ _ _ => exact causal_ignore hc p e
  | reflect p e u o b _ hb he hk ha hl => exact causal_reflect h hc hb he hk ha hl
  | observe p e u b _ _ _ _ _ _ => exact causal_observe hc p e u
  | consume p u o v b _ _ _ => exact causal_consume hc p u
  | control x nd i e c l hn hi _ _ _ => exact causal_control hc hn hi
  | beginEnd x nd i o hn hi _ => exact causal_beginEnd hc o hn hi
  | finish x nd i o vF hn hi hl hpo hpi hq => exact causal_finish h hc vF hn hi hl hpo hpi hq
  | kill p b _ _ _ => exact causal_close h hc b .cancelled
  | nativeEnd x i o vF _ _ _ => exact causal_close h hc x o

/-- The global invariant: structural validity and causal integrity. -/
structure GlobalInv (σ : Sys V) : Prop where
  inv : Inv σ
  causal : Causal σ

theorem globalInv_init : GlobalInv (Sys.init : Sys V) := ⟨inv_init, causal_init⟩

theorem globalInv_step (h : GlobalInv σ) (hs : Step σ σ') : GlobalInv σ' :=
  ⟨inv_step h.inv hs, causal_step h.inv h.causal hs⟩

theorem globalInv_reach (hr : Reach σ σ') (h : GlobalInv σ) : GlobalInv σ' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact globalInv_step ih hs

/-- **T1, Global validity (full).** Every reachable state satisfies the structural invariant and causal integrity. -/
theorem global_validity_full (hr : Reach Sys.init σ) : GlobalInv σ :=
  globalInv_reach hr globalInv_init

/-! ## Causal guarantees -/

/-- **A completion carries its resolution.** -/
theorem completion_matches_resolution (hr : Reach Sys.init σ) {u : IxId} {o : Outcome} {v : Option V}
    (hcm : CompAt σ u o v) : σ.res u = some (o, v) :=
  (global_validity_full hr).causal.comp u o v hcm

/-- **A Ready result is the resolution.** -/
theorem ready_matches_resolution (hr : Reach Sys.init σ) {u : IxId} {o : Outcome} {v : Option V}
    (hrd : ReadyAt σ u o v) : σ.res u = some (o, v) :=
  (global_validity_full hr).causal.ready u o v hrd

/-- **A held EventRef is unresolved.** -/
theorem held_unresolved (hr : Reach Sys.init σ) {u : IxId} (hh : Held σ u) : σ.res u = none :=
  (global_validity_full hr).causal.held u hh

/-- One step leaves every recorded resolution alone. -/
theorem res_step (h : Inv σ) (hc : Causal σ) (hs : Step σ σ') {u : IxId} (hu : (σ.res u).isSome) :
    σ'.res u = σ.res u := by
  -- recording a resolution for a ref that is held (or unborn) does not touch `u`
  have away : ∀ w, σ.res w = none → w ≠ u := by
    intro w hw e; subst e; rw [hw] at hu; cases hu
  cases hs with
  | join n _ => rfl
  | spawn p k a _ => unfold Sys.doSpawn; simp [Sys.addOut_eq, modBox_res]
  | ask p t body _ _ _ => unfold Sys.doAsk; simp [Sys.addOut_eq, Sys.enq_eq, modBox_res]
  | askFail p t _ _ _ | sendFail p t r _ _ _ | forwardFail p u t b _ _ _ _ _ =>
    unfold Sys.doFail
    have := away _ (hc.res_unborn (fresh_unborn p))
    simp [Sys.addOut_eq, modBox_res, upd, Ne.symm this]
  | send p t k body r _ _ _ _ => unfold Sys.doSend; simp [Sys.enq_eq, modBox_res]
  | grant p q t r _ _ => rfl
  | forward p w t b _ _ _ _ _ => unfold Sys.doForward; simp [Sys.enq_eq, modBox_res]
  | forwardQ p e w t b _ _ _ _ _ _ _ => unfold Sys.doForwardQ; simp [Sys.enq_eq, modBox_res]
  | resolve p w o body b _ hb hw =>
    unfold Sys.doResolve
    have := away _ (hc.held_none hb (Or.inl hw))
    simp [modBox_res, res_complete, upd, Ne.symm this]
  | resolveQ p e w o b _ hb he _ hr =>
    unfold Sys.doResolveQ
    have := away _ (hc.held_none hb (Or.inr ⟨e, he, hr⟩))
    simp [modBox_res, res_complete, upd, Ne.symm this]
  | withdraw p q w b _ _ _ hb hw =>
    unfold Sys.doWithdraw
    have := away _ (hc.held_none hb (Or.inl hw))
    simp [modBox_res, res_complete, upd, Ne.symm this]
  | withdrawQ p q e w b _ _ _ hb he _ hr =>
    unfold Sys.doWithdrawQ
    have := away _ (hc.held_none hb (Or.inr ⟨e, he, hr⟩))
    simp [modBox_res, res_complete, upd, Ne.symm this]
  | emit p w body b _ _ _ _ => unfold Sys.doEmit; simp [Sys.enq_eq, modBox_res]
  | admit p e b _ _ _ _ => exact congrFun (modBox_res _ _ _) u
  | ignore p e b _ _ _ _ => exact congrFun (modBox_res _ _ _) u
  | reflect p e w o b _ _ _ _ _ _ => exact congrFun (modBox_res _ _ _) u
  | observe p e w b _ _ _ _ _ _ => exact congrFun (modBox_res _ _ _) u
  | consume p w o v b _ _ _ => unfold Sys.doConsume; simp [modBox_res]
  | control x nd i e c l _ _ _ _ _ => rfl
  | beginEnd x nd i o _ _ _ => rfl
  | finish x nd i o vF hn hi hl _ _ _ =>
    unfold Sys.doFinish
    have hxi : σ.xi x = some i := by simp [Sys.xi, hn, hi]
    have hown : i.holdsOwn = true := h.shape.open_ x i hxi (by rw [hl]; rfl)
    have := away _ (hc.held _ (Or.inr (Or.inl ⟨x, i, hxi, hown, rfl⟩)))
    simp [res_complete, upd, Ne.symm this]
  | kill p b _ _ _ | nativeEnd b _ _ vF _ _ _ =>
    show (if (σ.heldSub b).contains u && !σ.pSub b u.owner then _ else σ.res u) = σ.res u
    split
    · next hcnd =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcnd
      rw [hc.held u (h.held_of_heldSub hcnd.1)] at hu; cases hu
    · rfl

/-- **An outcome is immutable.** Once an interaction is resolved, every later state records the same outcome and
    value. -/
theorem outcome_immutable {σ₀ : Sys V} (h0 : Reach Sys.init σ₀) (h1 : Reach σ₀ σ') {u : IxId}
    {r : Outcome × Option V} (hu : σ₀.res u = some r) : σ'.res u = some r := by
  have g0 := global_validity_full h0
  induction h1 with
  | refl => exact hu
  | tail hr hs ih =>
    have g := globalInv_reach hr g0
    rw [res_step g.inv g.causal hs (by rw [ih]; rfl), ih]

/-- **A consumed result is the resolved one.** The value a computation consumes is the one its EventRef was resolved
    with, and that record stays fixed afterwards. -/
theorem consumed_is_resolved (hr : Reach Sys.init σ) {p : Principal} {u : IxId} {o : Outcome} {v : Option V}
    {b : Box V} (hb : σ.box p = some b) (hx : (u, EStat.ready o v) ∈ b.pout) :
    σ.res u = some (o, v) ∧ (σ.doConsume p u).res u = some (o, v) := by
  have g := global_validity_full hr
  have hown : u.owner = p := (g.inv.wf p b hb).owner _ hx
  have hres := g.causal.ready u o v ⟨b, by rw [hown]; exact hb, hx⟩
  refine ⟨hres, ?_⟩
  unfold Sys.doConsume; simp [modBox_res, hres]

end Entelia.Model
