module

public import Entelia.Model.Agent

/-!
# M1 — the result value of an ended execution

An execution ends with an outcome and a value (`execution/core.md` v2.5, M1):

* an agent's orderly end: `beginEnd o`, then the engine's `finish` completes the creation ref with `(o, v)`, where `v`
  is the value the agent's program reads from its context (`Program.result`, `AgentEnd`);
* a native worker's end: `nativeEnd o v` closes its subtree and completes the creation ref with `(o, v)`;
* KILL completes it with `(Cancelled, none)`.
-/

@[expose] public section

namespace Entelia.Model

variable {V S D : Type}

/-- **An orderly end records its outcome and value** on the creation ref. -/
theorem finish_records (σ : Sys V) (x : ExecId) (i : XInfo) (o : Outcome) (v : Option V) :
    (σ.doFinish x i o v).res x.creation = some (o, v) := by
  unfold Sys.doFinish Sys.recRes; simp [upd]

/-- **The root of a closed subtree records its end value**: the creation ref of the closed root, when held by the
    subtree and requested from outside it, resolves with `(o, vb)`. -/
theorem close_records (σ : Sys V) (b : ExecId) (o : Outcome) (vb : Option V)
    (hh : (σ.heldSub b).contains b.creation = true) (hp : σ.pSub b b.creation.owner = false) :
    (σ.closeSubtree b o vb).res b.creation = some (o, vb) := by
  have hm : b.creation ∈ σ.heldSub b := by simpa using hh
  unfold Sys.closeSubtree; simp [hm, hp, Sys.closeOut, Sys.closeVal]

/-- **KILL carries no value.** -/
theorem kill_records_none (σ : Sys V) (b : ExecId)
    (hh : (σ.heldSub b).contains b.creation = true) (hp : σ.pSub b b.creation.owner = false) :
    (σ.closeSubtree b .cancelled none).res b.creation = some (.cancelled, none) :=
  close_records σ b .cancelled none hh hp

/-- **An agent ends with its program's value.** When the engine finishes agent `x`, whose context is `c`, the value
    delivered is `P.result c`. -/
theorem agent_end_value (P : Program V S D) (a : AState V S D) {x : ExecId} {c : Ctx S D} (hc : a.ctx x = some c)
    {v : Option V} (h : AgentEnd P a x v) : v = P.result c := h c hc

end Entelia.Model
