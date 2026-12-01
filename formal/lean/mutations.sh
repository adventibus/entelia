#!/usr/bin/env bash
# Planted mutations: each weakens one validity condition to `True`; the build must then FAIL.
# A mutation that still builds means a property does not depend on that condition — investigate.
set -u
export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || { echo "lake not found"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
pass=0; fail=0
mutate() {  # name, original text, replacement
  rm -rf "$work/m"; cp -r "$here" "$work/m"; rm -rf "$work/m/.lake"
  python3 - "$work/m/Entelia/Core.lean" "$2" "$3" <<'PY'
import sys; p,a,b=sys.argv[1:]; s=open(p).read(); assert a in s, a; open(p,'w').write(s.replace(a,b,1))
PY
  [ $? -eq 0 ] || { echo "PATCH FAILED  $1"; exit 2; }
  if (cd "$work/m" && lake build Entelia.Properties >/dev/null 2>&1); then echo "SURVIVED  $1"; fail=$((fail+1)); else echo "caught    $1"; pass=$((pass+1)); fi
}
mutate "ValidT.ident" $'  ident    : x\'.ident = x.ident' $'  ident    : True'
mutate "ValidT.counter" $'  counter  : x.counter ≤ x\'.counter' $'  counter  : True'
mutate "ValidT.ended" $'  ended    : x.life.IsEnded → x\' = x' $'  ended    : True'
mutate "ValidT.life" $'  life     : x\'.life = x.life ∨ (x.life = Life.active ∧ (x\'.life = Life.ending .ok ∨ x\'.life = Life.ending .failed))' $'  life     : True'
mutate "ValidT.liveKeep" $'  liveKeep : ∀ u, (x.live u).isSome → x\'.live u = x.live u' $'  liveKeep : True'
mutate "ValidT.liveNew" $'  liveNew  : ∀ u, x.live u = none → (x\'.live u).isSome → x.counter ≤ u ∧ u < x\'.counter' $'  liveNew  : True'
mutate "ValidT.liveExact" $'  liveExact : ∀ u, x.counter ≤ u → u < x\'.counter → (x\'.live u).isSome' $'  liveExact : True'
mutate "ValidT.pdata" $'  pdata    : ∀ u, x\'.pdata u ≠ x.pdata u →\n               (x\'.pdata u = none ∧ x.live u = none) ∨ ((x\'.live u).isSome ∧ x.live u = none)' $'  pdata    : True'
mutate "ValidT.heldNew" $'  heldNew  : ∀ c ∈ x\'.held, c ∈ x.held' $'  heldNew  : True'
mutate "ValidT.heldGone" $'  heldGone : ∀ c ∈ x.held, c ∉ x\'.held →\n               ∃ u v, x.live u = none ∧ x\'.live u = some v ∧ Discharge.discharges v = some c' $'  heldGone : True'
mutate "ValidT.dischargeHeld" $'  dischargeHeld : ∀ u v c, x.live u = none → x\'.live u = some v → Discharge.discharges v = some c → c ∈ x.held' $'  dischargeHeld : True'
mutate "ValidT.dischargeDrop" $'  dischargeDrop : ∀ u v c, x.live u = none → x\'.live u = some v → Discharge.discharges v = some c → c ∉ x\'.held' $'  dischargeDrop : True'
mutate "ValidT.dischargeOnce" $'  dischargeOnce : ∀ u u\' v v\' c, x.live u = none → x\'.live u = some v → Discharge.discharges v = some c →\n                    x.live u\' = none → x\'.live u\' = some v\' → Discharge.discharges v\' = some c → u = u\'' $'  dischargeOnce : True'
mutate "ValidH.ident" $'  ident    : x\'.ident = x.ident' $'  ident    : True'
mutate "ValidH.counter" $'  counter  : x\'.counter = x.counter' $'  counter  : True'
mutate "ValidH.ended" $'  ended    : x.life.IsEnded → x\' = x ∧ q\' = q' $'  ended    : True'
mutate "ValidH.life" $'  life     : x\'.life = x.life ∨ ∃ e c, Removed q q\' e ∧ e.kind = Kind.control c ∧ c.apply x.life = some x\'.life' $'  life     : True'
mutate "ValidH.admissible" $'  admissible : ∀ e, Removed q q\' e → Admissible x.life e.kind' $'  admissible : True'
mutate "ValidH.quiet" $'  quiet    : (∀ e, ¬ Removed q q\' e) → x\' = x' $'  quiet    : True'
mutate "ValidH.noEffect" $'  noEffect : ∀ u, x.live u = none → x\'.live u = none' $'  noEffect : True'
mutate "ValidH.liveKeep" $'  liveKeep : ∀ u, (x\'.live u).isSome → x\'.live u = x.live u' $'  liveKeep : True'
mutate "ValidH.retire" $'  retire   : ∀ u, (x.live u).isSome →\n               (x\'.live u = none ↔ ∃ e, Removed q q\' e ∧ e.kind = Kind.completion ∧ e.about = some u)' $'  retire   : True'
mutate "ValidH.retireData" $'  retireData : ∀ u v e, x.live u = some v → Removed q q\' e → e.kind = Kind.completion → e.about = some u →\n                 x\'.pdata u = completionData (R := R) v e.payload' $'  retireData : True'
mutate "ValidH.pdata" $'  pdata    : ∀ u, x\'.pdata u ≠ x.pdata u → (x.live u).isSome ∧\n               ∃ e, Removed q q\' e ∧ e.about = some u ∧\n                 (x\'.pdata u = some (Observe.obs e.payload) ∨ e.kind = Kind.completion)' $'  pdata    : True'
mutate "ValidH.frames" $'  frames   : ∀ f, (x.frames f).isSome → x\'.frames f = x.frames f' $'  frames   : True'
mutate "ValidH.heldKeep" $'  heldKeep : ∀ c ∈ x.held, c ∈ x\'.held' $'  heldKeep : True'
mutate "ValidH.heldTake" $'  heldTake : ∀ e c, Removed q q\' e → e.replyTo = some c → c ∈ x\'.held' $'  heldTake : True'
mutate "ValidH.heldFrom" $'  heldFrom : ∀ c ∈ x\'.held, c ∈ x.held ∨ ∃ e, Removed q q\' e ∧ e.replyTo = some c' $'  heldFrom : True'
mutate "ValidH.queue" $'  queue    : q\'.Sublist q' $'  queue    : True'
mutate "Step.trans guard (stopped computes)" $'      x.life.Computes → ValidT x (a.t x) → Step a (q, x) (q, a.t x)' $'      True → ValidT x (a.t x) → Step a (q, x) (q, a.t x)'
mutate "Step.finish guard (no live execution)" $'      x.life = Life.ending o → NoLive x → x.held = [] → NoQueuedDuty q →\n      Step a (q, x)' $'      x.life = Life.ending o → True → x.held = [] → NoQueuedDuty q →\n      Step a (q, x)'
mutate "Step.finish guard (no duty held)" $'      x.life = Life.ending o → NoLive x → x.held = [] → NoQueuedDuty q →\n      Step a (q, x)' $'      x.life = Life.ending o → NoLive x → True → NoQueuedDuty q →\n      Step a (q, x)'
mutate "Step.kill guard (not ended)" $'      ¬ x.life.IsEnded → Step a (q, x) (q, { x with life := Life.ended .cancelled })' $'      True → Step a (q, x) (q, { x with life := Life.ended .cancelled })'
mutate "TEval.still records only no-change" $'      RunT s → (s.turnH = false ∨ ¬ RunH s) → (¬ ValidT s.x (a.t s.x) ∨ a.t s.x = s.x) →' $'      RunT s → (s.turnH = false ∨ ¬ RunH s) → True →'
mutate "HEval.still records only no-change" $'      (¬ ValidH s.q s.x (a.h s.q s.x).1 (a.h s.q s.x).2 ∨ a.h s.q s.x = (s.q, s.x)) →' $'      True →'
mutate "TEval turn guard" $'      RunT s → (s.turnH = false ∨ ¬ RunH s) → (¬ ValidT' $'      RunT s → True → (¬ ValidT'
mutate "HEval turn guard" $'      RunH s → (s.turnH = true ∨ ¬ RunT s) →\n      (¬ ValidH' $'      RunH s → True →\n      (¬ ValidH'
echo "caught $pass, survived $fail"; [ "$fail" -eq 0 ]
