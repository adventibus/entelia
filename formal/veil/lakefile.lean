import Lake
open Lake DSL

-- Veil model checks that run the Lean kernel (formal/lean) itself: its transition and handler, and its decidable validity.
require veil from git "https://github.com/verse-lab/veil.git" @ "b1128cc5e0df337443b268e3c78dd2aaabf2706e"
require entelia from "../lean"

package entelia_veil

@[default_target]
lean_lib ModelChecks
