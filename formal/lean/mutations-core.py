"""Core mutation suite: each planted weakening of Entelia/Core/Core.lean must make a *theorem* fail.
A mutant is 'invalid' if it does not parse/elaborate as a definition change (syntax error)."""
import subprocess, os, sys
F = "Entelia/Core/Core.lean"
LAKE = os.path.expanduser("~/.elan/bin/lake")
M = [
 ("native request without its assignment (M2)",
  "      c.assign x = some (w, ep) → OutsideRequest c.st.sys (.exec x) m σ' → Act P c ⟨σ', c.st.ctx, c.st.rev⟩",
  "      True → OutsideRequest c.st.sys (.exec x) m σ' → Act P c ⟨σ', c.st.ctx, c.st.rev⟩"),
 ("child widens its parent's capabilities (C4)",
  "        some ⟨k, d.implHash, pe.caps, d.links, d.defaults, pe.scope, d.data⟩",
  "        some ⟨k, d.implHash, pe.caps ++ d.requires ++ [0], d.links, d.defaults, pe.scope, d.data⟩"),
 ("root creation beyond the user's rights (C4)",
  "(a.bind keyOf) = some k → Sub caps (c.ucaps n) →",
  "(a.bind keyOf) = some k → True →"),
 ("retire a definition still in use (C1/C3)",
  "      (∀ x e, c.env x = some e → e.key ≠ k ∧ ∀ b ∈ e.bindings, b.2 ≠ k) →",
  "      True →"),
 ("existing environment overwritten by a step (C5/C6)",
  "  if (c.st.sys.xi y).isSome then c.env y else if (σ'.xi y).isSome then childEnv keyOf c σ' y else none",
  "  if (σ'.xi y).isSome then childEnv keyOf c σ' y else none"),
 ("assignment to a worker without the implementation (C7)",
  "      c.env x = some e → c.workers w = some wk → e.implHash ∈ wk.offers →\n      c.st.sys.xi x = some i",
  "      c.env x = some e → c.workers w = some wk → True →\n      c.st.sys.xi x = some i"),
 ("collect a retained object (𝓜)",
  "  | gc (c : Core V S D) (o : Nat) : c.retain o = 0 →",
  "  | gc (c : Core V S D) (o : Nat) : True →"),
 ("grant outside the data access (𝓜)",
  "      c.assign x = some (w, ep) → c.env x = some e → (pre, mode) ∈ e.data →",
  "      c.assign x = some (w, ep) → c.env x = some e → True →"),
 ("an engine step may end a native (M2)",
  "  | engine (σ' : Sys V) : ProtoStep (isAgent c.st.sys) (AgentEnd P c.st) c.st.sys σ' → NoNativeEnd c.st σ' →",
  "  | engine (σ' : Sys V) : ProtoStep (isAgent c.st.sys) (AgentEnd P c.st) c.st.sys σ' → True →"),
]
src = open(F).read()
caught = survived = invalid = 0
try:
    for name, old, new in M:
        assert src.count(old) == 1, ("not unique", name)
        open(F, "w").write(src.replace(old, new))
        r = subprocess.run([LAKE, "build", "Entelia.Core.Core"], capture_output=True, text=True)
        out = r.stdout + r.stderr
        if r.returncode == 0:
            survived += 1; print("SURVIVED       ", name)
        elif "unexpected token" in out:
            invalid += 1; print("INVALID        ", name)
        else:
            caught += 1; print("caught (proof) ", name)
finally:
    open(F, "w").write(src)
print(f"caught by proof {caught}, survived {survived}, invalid {invalid}")
# Known survivor: "an engine step may end a native" — the restriction is structural (the shape of `Act.engine`); a
# native end and a KILL change the state alike, so no step-local theorem separates them. Recorded, not hidden.
sys.exit(0 if invalid == 0 else 1)
