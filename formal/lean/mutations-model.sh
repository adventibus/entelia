#!/usr/bin/env bash
# Planted mutations of the v2.4 execution model (Entelia/Model/Semantics.lean, Ops.lean). Each weakens one rule.
#
# Criterion (per mutant):
#   invalid          the mutated rules themselves do not build: the mutation is not a model, and does not count;
#   caught (proof)   the rules build but a theorem module fails: some proved property depends on the weakened rule;
#   caught (run)     every theorem still builds, but a concrete run in ModelChecks.lean fails (weaker evidence);
#   SURVIVED         nothing fails: no property covers the weakened rule.
# The suite passes when no mutant is invalid or survives.
set -u
export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || { echo "lake not found"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
proofs="Entelia.Model.Integrity Entelia.Model.Guarantees Entelia.Model.Authority Entelia.Model.Durability Entelia.Model.Progress"
proof=0; run=0; survived=0; invalid=0
mutate() {  # name, file (under Entelia/Model), original text, replacement
  rm -rf "$work/m"; mkdir -p "$work/m"
  cp -r "$here/Entelia" "$here/Entelia.lean" "$here/ModelChecks.lean" "$here/Checks.lean" "$here/lakefile.toml" \
    "$here/lean-toolchain" "$here/lake-manifest.json" "$work/m/"
  [ -d "$here/.lake" ] && cp -r "$here/.lake" "$work/m/"
  python3 - "$work/m/Entelia/Model/$2" "$3" "$4" <<'PY'
import sys; p,a,b=sys.argv[1:]; s=open(p).read(); assert s.count(a)==1, ("not unique", a); open(p,'w').write(s.replace(a,b,1))
PY
  [ $? -eq 0 ] || { echo "PATCH FAILED  $1"; exit 2; }
  if ! (cd "$work/m" && lake build Entelia.Model.Semantics >/dev/null 2>&1); then
    echo "invalid          $1"; invalid=$((invalid+1)); return
  fi
  if ! (cd "$work/m" && lake build $proofs >/dev/null 2>&1); then
    echo "caught (proof)   $1"; proof=$((proof+1))
  elif ! (cd "$work/m" && lake build ModelChecks >/dev/null 2>&1); then
    echo "caught (run)     $1"; run=$((run+1))
  else
    echo "SURVIVED         $1"; survived=$((survived+1))
  fi
}
S=Semantics.lean
# --- the pair of an effect
mutate "ask: no EffectRef" $S \
  $'(((σ.addOut p u (.live none)).enq t (σ.msgEv .message p none (some u) body)).tickE).tick p' \
  $'((σ.enq t (σ.msgEv .message p none (some u) body)).tickE).tick p'
mutate "fail: pair left open" $S \
  $'((σ.addOut p (σ.fresh p) (.ready .failed none)).tick p).recRes' \
  $'((σ.addOut p (σ.fresh p) (.live none)).tick p).recRes'
mutate "send: own pair not finished" $S \
  $'(((σ.enq t (σ.msgEv k p none none body)).tickE).tick p).markFin u' \
  $'(((σ.enq t (σ.msgEv k p none none body)).tickE).tick p)'
mutate "grant: own pair not finished" $S \
  $'({ σ with grants := σ.grants ++ [(q, t, r)] }.tick p).markFin (σ.fresh p)' \
  $'({ σ with grants := σ.grants ++ [(q, t, r)] }.tick p)'
# --- EventRefs are linear
mutate "forward: EventRef copied" $S \
  $'((((σ.modBox p (fun b => { b with pin := b.pin.erase u })).enq t' \
  $'((((σ.modBox p (fun b => { b with pin := b.pin })).enq t'
mutate "resolve: EventRef kept" $S \
  $'((((σ.modBox p (fun b => { b with pin := b.pin.erase u })).complete u o p body)' \
  $'((((σ.modBox p (fun b => { b with pin := b.pin })).complete u o p body)'
mutate "resolve: no completion" $S \
  $'((((σ.modBox p (fun b => { b with pin := b.pin.erase u })).complete u o p body).tick p)' \
  $'((((σ.modBox p (fun b => { b with pin := b.pin.erase u }))).tick p)'
mutate "consume: not finished" $S \
  $'(σ.modBox p (fun b => { b with pout := b.pout.filter (fun x => x.1 != u) })).markFin u' \
  $'(σ.modBox p (fun b => { b with pout := b.pout.filter (fun x => x.1 != u) }))'
# --- causal integrity
mutate "resolve: wrong outcome recorded" $S \
  $'.markFin w).recRes u o body' \
  $'.markFin w).recRes u .ok body'
mutate "reflect: value dropped" $S \
  $'pout := b.pout.map (fun x => if x.1 = u then (u, .ready o e.body) else x) })' \
  $'pout := b.pout.map (fun x => if x.1 = u then (u, .ready o none) else x) })'
mutate "finish: wrong outcome recorded" $S \
  $'.recRes x.creation o none' \
  $'.recRes x.creation .ok none'
# --- authority
mutate "ask: no authority" $S \
  $'σ.active p = true → σ.can p t .msg = true → σ.receives t = true →\n      Step σ (σ.doAsk p t body)' \
  $'σ.active p = true → True → σ.receives t = true →\n      Step σ (σ.doAsk p t body)'
mutate "send: no authority" $S \
  $'σ.active p = true → σ.can p t r = true → σ.receives t = true →\n      Step σ (σ.doSend p t k body)' \
  $'σ.active p = true → True → σ.receives t = true →\n      Step σ (σ.doSend p t k body)'
mutate "forward: no authority" $S \
  $'u ∈ b.pin → σ.can p t .msg = true → σ.receives t = true →\n      Step σ (σ.doForward p u t)' \
  $'u ∈ b.pin → True → σ.receives t = true →\n      Step σ (σ.doForward p u t)'
mutate "forward: ref not held" $S \
  $'u ∈ b.pin → σ.can p t .msg = true → σ.receives t = true →\n      Step σ (σ.doForward p u t)' \
  $'True → σ.can p t .msg = true → σ.receives t = true →\n      Step σ (σ.doForward p u t)'
mutate "emit: ref not held" $S \
  $'(u ∈ b.pin ∨ ∃ x i, p = .exec x ∧ σ.xi x = some i ∧ i.holdsOwn = true ∧ x.creation = u) →' \
  $'True →'
mutate "grant: no authority (amplification)" $S \
  $'σ.receives p = true → σ.can p t r = true →\n      Step σ (σ.doGrant p q t r)' \
  $'σ.receives p = true → True →\n      Step σ (σ.doGrant p q t r)'
mutate "kill: no authority" $S \
  $'σ.receives p = true → σ.can p (.exec b) .ctl = true → σ.receives (.exec b) = true →' \
  $'σ.receives p = true → True → σ.receives (.exec b) = true →'
# --- lifecycle
mutate "finish: requests still open" $S \
  $'i.life = .ending o → nd.box.pout = [] → nd.box.pin = [] →' \
  $'i.life = .ending o → True → nd.box.pin = [] →'
mutate "finish: EventRefs still held" $S \
  $'i.life = .ending o → nd.box.pout = [] → nd.box.pin = [] →' \
  $'i.life = .ending o → nd.box.pout = [] → True →'
mutate "control: any lifecycle move" $S \
  $'c.apply i.life = some l →' \
  $'True →'
mutate "close: requests not revoked" Ops.lean \
  $'fin := σ.fin ++ σ.outSub b,' \
  $'fin := σ.fin,'
mutate "spawn: by an ended requester" $S \
  $'σ.active p = true →\n      Step σ (σ.doSpawn p k)' \
  $'True →\n      Step σ (σ.doSpawn p k)'
echo "caught by proof $proof, by run only $run, survived $survived, invalid $invalid"
[ "$survived" -eq 0 ] && [ "$invalid" -eq 0 ]
