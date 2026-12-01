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
proofs="Entelia.Model.Integrity Entelia.Model.Guarantees Entelia.Model.Authority Entelia.Model.Agent Entelia.Model.Durability Entelia.Model.Progress Entelia.Model.Uniformity Entelia.Model.Expressiveness Entelia.Model.Concurrent Entelia.Model.Liveness"
proof=0; run=0; survived=0; invalid=0
mutate() {  # name, file (under Entelia/Model), original text, replacement
  rm -rf "$work/m"; mkdir -p "$work/m"
  cp -r "$here/Entelia" "$here/Entelia.lean" "$here/ModelChecks.lean" "$here/lakefile.toml" \
    "$here/lean-toolchain" "$here/lake-manifest.json" "$work/m/"
  [ -d "$here/.lake" ] && cp -r "$here/.lake" "$work/m/"
  range=$(python3 - "$work/m/Entelia/Model/$2" "$3" "$4" <<'PY'
import sys; p,a,b=sys.argv[1:]; s=open(p).read(); assert s.count(a)==1, ("not unique", a)
i=s.index(a); start=s[:i].count("\n")+1; open(p,'w').write(s.replace(a,b,1)); print(start, start+b.count("\n"))
PY
) || { echo "PATCH FAILED  $1"; exit 2; }
  if [ "$2" = Semantics.lean ] || [ "$2" = Ops.lean ]; then
    # the rules alone must still build
    if ! (cd "$work/m" && lake build Entelia.Model.Semantics >/dev/null 2>&1); then
      echo "invalid          $1"; invalid=$((invalid+1)); return
    fi
  fi
  out=$(cd "$work/m" && lake build $proofs 2>&1); rc=$?
  if [ $rc -ne 0 ]; then
    set -- "$1" "$2" $range
    # an error inside the mutated definition itself means the mutant is not a model
    if echo "$out" | grep -E "^error: Entelia/Model/$2:[0-9]+" | sed -E "s/^error: Entelia\/Model\/$2:([0-9]+).*/\1/" |
        awk -v lo="$3" -v hi="$4" '$1>=lo && $1<=hi+1 {f=1} END {exit !f}'; then
      echo "invalid          $1"; invalid=$((invalid+1)); return
    fi
    echo "caught (proof)   $1"; proof=$((proof+1))
  elif ! (cd "$work/m" && lake build ModelChecks >/dev/null 2>&1); then
    echo "caught (run)     $1"; run=$((run+1))
  else
    echo "SURVIVED         $1"; survived=$((survived+1))
  fi
}
S=Semantics.lean
O=Ops.lean
A=Agent.lean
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
  $'.recRes x.creation o v' \
  $'.recRes x.creation .ok v'
mutate "finish: end value dropped (M1)" $S \
  $'.recRes x.creation o v' \
  $'.recRes x.creation o none'
mutate "finish: completion carries no end value (M1)" $S \
  $'(.exec x) v).recRes' \
  $'(.exec x) none).recRes'
mutate "close: end value dropped (M1)" $O \
  $'some (closeOut b o u, closeVal b vb u)' \
  $'some (closeOut b o u, none)'
mutate "withdraw: EventRef kept at its holder (M21)" $S \
  $'((((σ.modBox q (fun b => { b with pin := b.pin.erase u })).complete u .cancelled p none)' \
  $'((((σ.modBox q (fun b => b)).complete u .cancelled p none)'
mutate "withdraw: a queued event is dropped from another queue (M21)" $S \
  $'(fun b => { b with inbox := b.inbox.map (stripE u) })).complete' \
  $'(fun b => { b with inbox := b.inbox.filter (fun e => e.ref != some u) })).complete'
mutate "withdraw: by anyone, not only the requester (M21)" $A \
  $'if σ.receives (.exec x) = true ∧ u.owner = .exec x ∧ σ.receives q = true ∧ u ∈ b.pin then' \
  $'if σ.receives (.exec x) = true ∧ True ∧ σ.receives q = true ∧ u ∈ b.pin then'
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
  $'σ.active p = true →\n      Step σ (σ.doSpawn p k a)' \
  $'True →\n      Step σ (σ.doSpawn p k a)'
# --- the agent layer (Actors.lean, Agent.lean, Durability.lean)
A=Agent.lean
mutate "agent: acts as an outside principal" $A \
  $'NotAgent σ p ∧ n = σ.ctr p ∧ ActorStep p σ σ\'' \
  $'True ∧ n = σ.ctr p ∧ ActorStep p σ σ\''
mutate "outside request: id not checked (duplicate on retry)" $A \
  $'NotAgent σ p ∧ n = σ.ctr p ∧ ActorStep p σ σ\'' \
  $'NotAgent σ p ∧ True ∧ ActorStep p σ σ\''
mutate "intake: by an agent, bypassing its handler" $A \
  $'NotAgent a.sys p → a.sys.active p = true → a.sys.box p = some b → e ∈ b.inbox → e.kind = .message →\n      AgentStep P a ⟨a.sys.doAdmit p e, a.ctx, a.rev⟩' \
  $'True → a.sys.active p = true → a.sys.box p = some b → e ∈ b.inbox → e.kind = .message →\n      AgentStep P a ⟨a.sys.doAdmit p e, a.ctx, a.rev⟩'
mutate "protocol: drops a message queued at an agent" Actors.lean \
  $'(e.kind ≠ .message ∨ ∀ x, p = .exec x → ¬ agent x) → ProtoStep agent endOk σ (σ.doIgnore p e)' \
  $'True → ProtoStep agent endOk σ (σ.doIgnore p e)'
mutate "commit: revision not moved" $A \
  $'Commit P x a ⟨σ\', upd a.ctx x (some (P.t v).1), upd a.rev x (a.rev x + 1)⟩' \
  $'Commit P x a ⟨σ\', upd a.ctx x (some (P.t v).1), a.rev⟩'
mutate "commit: a resting transition commits" $A \
  $'a.view x = some v → ¬ P.Rest v →' \
  $'a.view x = some v → True →'
mutate "an Ending agent's declared message is stuck (no default)" $A \
  $'isAgent a.sys x → (P.declared e = false ∨ IsEnding a.sys x) → P.engineHandled e = false → a.sys.receives (.exec x) = true →\n      a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message → e.ref = none →' \
  $'isAgent a.sys x → P.declared e = false → P.engineHandled e = false → a.sys.receives (.exec x) = true →\n      a.sys.box (.exec x) = some b → e ∈ b.inbox → e.kind = .message → e.ref = none →'
mutate "default: invents a success" $A \
  $'EngineDefault P x a ⟨a.sys.doResolveQ (.exec x) e u .failed, a.ctx, a.rev⟩' \
  $'EngineDefault P x a ⟨a.sys.doResolveQ (.exec x) e u .ok, a.ctx, a.rev⟩'
mutate "engine handling leaves its failed send to the transition" $A \
  $'            else (σ.doFail (.exec x)).doConsume (.exec x) (σ.fresh (.exec x)))' \
  $'            else σ.doFail (.exec x))'
mutate "engine handling leaves a failed forward to the transition" $A \
  $'some (if σ.receives t = true then σ.doForward (.exec x) u t else σ.doResolve (.exec x) u .failed none)' \
  $'some (if σ.receives t = true then σ.doForward (.exec x) u t else σ.doFail (.exec x))'
mutate "engine handling: S not restored" $A \
  $'({ r.1 with s := v.ctx.s }, r.2.1)' \
  $'(r.1, r.2.1)'
mutate "pending: commits on another revision" Durability.lean \
  $'pd.rev = a.rev pd.x ∧ a.view pd.x = some pd.view ∧ Commit P pd.x a a\'' \
  $'True ∧ a.view pd.x = some pd.view ∧ Commit P pd.x a a\''
mutate "pending: commits on another view" Durability.lean \
  $'pd.rev = a.rev pd.x ∧ a.view pd.x = some pd.view ∧ Commit P pd.x a a\'' \
  $'pd.rev = a.rev pd.x ∧ True ∧ Commit P pd.x a a\''
# --- the concurrent engine (T5) and liveness (T7)
mutate "concurrent commit without the view check" Concurrent.lean \
  $'c.Holds i x → (c.workers i).job = some (x, r, v) → r = c.store.rev x → c.store.view x = some v →\n      Commit P x' \
  $'c.Holds i x → (c.workers i).job = some (x, r, v) → r = c.store.rev x → True →\n      Commit P x'
mutate "concurrent commit without the revision check (ABA)" Concurrent.lean \
  $'c.Holds i x → (c.workers i).job = some (x, r, v) → r = c.store.rev x → c.store.view x = some v →\n      Commit P x' \
  $'c.Holds i x → (c.workers i).job = some (x, r, v) → True → c.store.view x = some v →\n      Commit P x'
mutate "handler commit without the view check (M5)" Concurrent.lean \
  $'c.Holds i x → (c.workers i).job = some (x, r, v) → r = c.store.rev x → c.store.view x = some v →\n      isAgent' \
  $'c.Holds i x → (c.workers i).job = some (x, r, v) → r = c.store.rev x → True →\n      isAgent'
mutate "provider not idempotent" Concurrent.lean \
  $'i.life.isEnded = false → c.exec x = 0 →' \
  $'i.life.isEnded = false → True →'
mutate "dispatch of an uncommitted intent" Concurrent.lean \
  $'c.store.sys.xi x = some i → i.kind = .native →' \
  $'i.kind = .native →'
mutate "reflect leaves the completion queued" Semantics.lean \
  $'σ.modBox p (fun b => { b with inbox := b.take e,\n                                pout := b.pout.map (fun x => if x.1 = u then (u, .ready o e.body) else x) })' \
  $'σ.modBox p (fun b => { b with inbox := b.inbox,\n                                pout := b.pout.map (fun x => if x.1 = u then (u, .ready o e.body) else x) })'
mutate "scheduler always prefers the handler (no alternation)" Liveness.lean \
  $'if canT && (turnT || !canH) then (some true, false)' \
  $'if canT && !canH then (some true, false)'
echo "caught by proof $proof, by run only $run, survived $survived, invalid $invalid"
[ "$survived" -eq 0 ] && [ "$invalid" -eq 0 ]
