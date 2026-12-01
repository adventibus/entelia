"""Core mutation suite: each planted weakening of Entelia/Core/Core.lean must make a *theorem* fail.
A mutant is 'invalid' if it does not parse/elaborate as a definition change (syntax error)."""
import subprocess, os, sys
F = "Entelia/Core/Core.lean"
LAKE = os.path.expanduser("~/.elan/bin/lake")
M = [
 ("native request without its assignment (M2)",
  "      c.assign x = some (w, ep) → OutsideRequest c.st.sys (.exec x) m σ' → Act Prog c ⟨σ', c.st.ctx, c.st.rev⟩",
  "      True → OutsideRequest c.st.sys (.exec x) m σ' → Act Prog c ⟨σ', c.st.ctx, c.st.rev⟩"),
 ("child widens its parent's capabilities (C4)",
  "        some ⟨k, d.implHash, caps, d.links, cfg ++ d.defaults, pe.scope, d.data.filter (· ∈ pe.data)⟩",
  "        some ⟨k, d.implHash, pe.caps ++ [0], d.links, cfg ++ d.defaults, pe.scope, d.data.filter (· ∈ pe.data)⟩"),
 ("child exceeds its parent's data access",
  "        some ⟨k, d.implHash, caps, d.links, cfg ++ d.defaults, pe.scope, d.data.filter (· ∈ pe.data)⟩",
  "        some ⟨k, d.implHash, caps, d.links, cfg ++ d.defaults, pe.scope, d.data⟩"),
 ("root creation beyond the user's rights (C4)",
  "((a.bind keyOf).map (·.1)) = some k → Sub caps (c.ucaps n) →",
  "((a.bind keyOf).map (·.1)) = some k → True →"),
 ("retire a definition still in use (C1/C3)",
  "      (∀ x e, c.env x = some e → e.key ≠ k ∧ ∀ b ∈ e.bindings, b.2 ≠ k) →",
  "      True →"),
 ("existing environment overwritten by a step (C5/C6)",
  "  if (c.st.sys.xi y).isSome then c.env y else if (σ'.xi y).isSome then childEnv keyOf c σ' y else none",
  "  if (σ'.xi y).isSome then childEnv keyOf c σ' y else none"),
 ("assignment to a worker without the implementation (C7)",
  "      c.env x = some e → c.workers w = some wk → e.implHash ∈ wk.offers →\n      c.st.sys.xi x = some i",
  "      c.env x = some e → c.workers w = some wk → True →\n      c.st.sys.xi x = some i"),
 ("collect an object that has a holder (𝓜)",
  "  | gc (c : Core V S D) (o : Nat) : (∀ h, (o, h) ∉ c.holders) →",
  "  | gc (c : Core V S D) (o : Nat) : True →"),
 ("grant outside the data access (𝓜)",
  "(pre, mode) ∈ e.data → liveIn c.st.sys x = true →",
  "True → liveIn c.st.sys x = true →"),
 ("a reassigned worker keeps its grants (𝓜, M2)",
  "epoch := c.epoch + 1, grants := c.grants.filter (fun g => decide (g.exec ≠ x)) }",
  "epoch := c.epoch + 1 }"),
 ("an ended execution keeps its grants (𝓜)",
  "grants := c.grants.filter (fun g => liveIn a'.sys g.exec) }",
  "grants := c.grants }"),
 ("a definition spawned as another kind (4.1)",
  "pe.scope.contains k &&\n          ((σ'.xi y).map (·.kind) == some d.kind) then",
  "pe.scope.contains k then"),
 ("the engine finishes a native (M2)",
  "σ.node (.exec x) = some nd → nd.x = some i → i.kind = .agent → i.life = .ending o → nd.box.pout = [] →",
  "σ.node (.exec x) = some nd → nd.x = some i → True → i.life = .ending o → nd.box.pout = [] →"),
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
sys.exit(0 if survived == 0 and invalid == 0 else 1)
