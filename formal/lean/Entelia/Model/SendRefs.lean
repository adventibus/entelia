module

public import Entelia.Model.Agent

/-!
# M4 — SendRefs in the view

The view shows, read-only, the SendRefs an execution holds (`View.rights = Sys.rightsOf`). Every one of them is real
authority: the execution may send with that right to that principal. A grant to `x` changes `x`'s view, so
`independent_commit_keeps_view` assumes no grant to `x` in the other batch (Concurrent.lean).
-/

@[expose] public section

namespace Entelia.Model

variable {V : Type}

/-- **A SendRef shown in the view is authority.** -/
theorem rightsOf_can (σ : Sys V) (x : ExecId) {t : Principal} {r : Right} (h : (t, r) ∈ σ.rightsOf x) :
    σ.can (.exec x) t r = true := by
  unfold Sys.rightsOf at h
  obtain ⟨⟨g1, g2, g3⟩, hg, he⟩ := List.mem_filterMap.mp h
  by_cases hx : g1 = .exec x
  · subst hx
    simp only [if_true, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    unfold Sys.can; simp [hg]
  · simp [hx] at he

end Entelia.Model
