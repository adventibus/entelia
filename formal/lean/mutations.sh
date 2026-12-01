#!/usr/bin/env bash
# Planted mutations: each weakens one validity condition to `True`; the build must then FAIL.
# A mutation that still builds means a property does not depend on that condition — investigate.
set -u
here=$(cd "$(dirname "$0")" && pwd); work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
pass=0; fail=0
mutate() {  # name, original text, replacement
  rm -rf "$work/m"; cp -r "$here" "$work/m"; rm -rf "$work/m/.lake"
  python3 - "$work/m/Entelia/Core.lean" "$2" "$3" <<'PY'
import sys; p,a,b=sys.argv[1:]; s=open(p).read(); assert a in s, a; open(p,'w').write(s.replace(a,b,1))
PY
  if (cd "$work/m" && lake build Entelia.Properties >/dev/null 2>&1); then echo "SURVIVED  $1"; fail=$((fail+1)); else echo "caught    $1"; pass=$((pass+1)); fi
}
mutate "ValidH.noEffect" "noEffect : ∀ u, x.live u = none → x'.live u = none" "noEffect : True"
mutate "ValidT.liveNew"  "liveNew  : ∀ u, x.live u = none → (x'.live u).isSome → x.counter ≤ u ∧ u < x'.counter" "liveNew  : True"
mutate "ValidH.queue"    "queue    : q'.Sublist q" "queue    : True"
mutate "ValidH.pdata"    "pdata    : ∀ u, x'.pdata u ≠ x.pdata u → (x.live u).isSome" "pdata    : True"
mutate "ValidT.pdata"    "pdata    : ∀ u, x'.pdata u ≠ x.pdata u →
               (x'.pdata u = none ∧ x.live u = none) ∨ ((x'.live u).isSome ∧ x.live u = none)" "pdata    : True"
mutate "ValidH.liveKeep" "liveKeep : ∀ u, (x'.live u).isSome → x'.live u = x.live u" "liveKeep : True"
mutate "ValidT.ended"    "ended    : x.life = Life.ended → x' = x
  /-- a transition may only start ending" "ended    : True
  /-- a transition may only start ending"
echo "caught $pass, survived $fail"; [ "$fail" -eq 0 ]
