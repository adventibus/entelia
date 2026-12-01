import Lake
open Lake DSL

-- F0 spike: can Veil check models built on the existing Lean kernel (formal/lean) directly?
require veil from git "https://github.com/verse-lab/veil.git" @ "b1128cc5e0df337443b268e3c78dd2aaabf2706e"
require entelia from "../../lean"

package spike

@[default_target]
lean_lib Spike
