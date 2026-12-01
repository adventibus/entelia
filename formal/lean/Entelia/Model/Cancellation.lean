module

public import Entelia.Model.Integrity
public import Entelia.Model.Agent

/-!
# M21 — cancellation from the requester's side

* **Withdraw.** The requester of a live interaction `u` withdraws it (`Req.withdraw u`). The engine locates the
  EventRef (`holderOf`). It is revoked in `P_in`, or stripped from the queued event (the event stays, as with KILL).
  `u` resolves `Cancelled` to the requester, whose own pair for the withdrawal finishes. As every step, it preserves
  global validity (`inv_withdraw`, `inv_withdrawQ`, `causal_withdraw`, `causal_withdrawQ`).
* **KILL of an ended target** is a no-op, so a race with an unreflected end refuses no batch.
* **Independence.** A withdrawal changes the holder's view, so `independent_commit_keeps_view` excludes it, as it
  excludes KILL.
-/

@[expose] public section

namespace Entelia.Model

variable {V : Type}

/-- **A withdrawal resolves the interaction as Cancelled.** -/
theorem withdraw_records (σ : Sys V) (p q : Principal) (u : IxId) :
    (σ.doWithdraw p q u).res u = some (.cancelled, none) := by
  unfold Sys.doWithdraw Sys.recRes; simp [upd]

theorem withdrawQ_records (σ : Sys V) (p q : Principal) (u : IxId) :
    (σ.doWithdrawQ p q u).res u = some (.cancelled, none) := by
  unfold Sys.doWithdrawQ Sys.recRes; simp [upd]

/-- **No other outcome after a withdrawal**: once withdrawn, `u` stays Cancelled in every later state — a late answer
    by the former holder can never complete it. -/
theorem withdrawn_final {σ₀ σ' : Sys V} (h0 : Reach Sys.init σ₀) (h1 : Reach σ₀ σ') {u : IxId}
    (hu : σ₀.res u = some (.cancelled, none)) : σ'.res u = some (.cancelled, none) :=
  outcome_immutable h0 h1 hu

/-- **Only the requester withdraws**: an accepted withdrawal by `x` is of an interaction `x` requested. -/
theorem withdraw_by_requester {σ σ' : Sys V} {x : ExecId} {u : IxId} (h : σ.applyReq x (.withdraw u) = some σ') :
    u.owner = .exec x := by
  simp only [Sys.applyReq] at h
  split at h
  · split at h
    · split at h
      · next hg => exact hg.2.1
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · next hg => exact hg.2.1
        · cases h
      · cases h
    · cases h
  · cases h

end Entelia.Model
