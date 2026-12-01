#!/usr/bin/env bash
# Planted mutations of the system rules (System.lean): each weakens one engine rule; the system theorems must then FAIL to build.
set -u
export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || { echo "lake not found"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
pass=0; fail=0
mutate() {  # name, original text, replacement
  rm -rf "$work/m"; cp -r "$here" "$work/m"; rm -rf "$work/m/.lake"
  python3 - "$work/m/Entelia/System.lean" "$2" "$3" <<'PY'
import sys; p,a,b=sys.argv[1:]; s=open(p).read(); assert a in s, a; open(p,'w').write(s.replace(a,b,1))
PY
  [ $? -eq 0 ] || { echo "PATCH FAILED  $1"; exit 2; }
  if (cd "$work/m" && lake build Entelia.SystemProps >/dev/null 2>&1); then echo "SURVIVED  $1"; fail=$((fail+1)); else echo "caught    $1"; pass=$((pass+1)); fi
}
mutate "exec: request already executed" $'s.ag a = some r → r.x.live u = some v → u ∉ r.started → ¬ r.x.life.IsEnded →' $'s.ag a = some r → r.x.live u = some v → True → ¬ r.x.life.IsEnded →'
mutate "exec: requester ended" $'s.ag a = some r → r.x.live u = some v → u ∉ r.started → ¬ r.x.life.IsEnded →' $'s.ag a = some r → r.x.live u = some v → u ∉ r.started → True →'
mutate "exec control: no authority check" $'if (s.ag tgt).isSome ∧ Ancestor (.exec a) tgt then' $'if (s.ag tgt).isSome then'
mutate "user control: any tree" $'tgt.user = n → SStep s (s.enq tgt (ctlEv (.user n) c))' $'True → SStep s (s.enq tgt (ctlEv (.user n) c))'
mutate "user ask: absent target" $'      (s.ag tgt).isSome →\n      SStep s (if ask then' $'      True →\n      SStep s (if ask then'
mutate "root: identity reuse" $'      s.ag ⟨n, [s.uc n]⟩ = none →\n' $'      True →\n'
mutate "settle: twice" $'      s.nat (a.child u) = some none →\n      SStep s ({ s with nat' $'      True →\n      SStep s ({ s with nat'
mutate "report: twice" $'s.ag (a.child u) = some r → r.x.life = .ended o → r.reported = false →' $'s.ag (a.child u) = some r → r.x.life = .ended o → True →'
mutate "report: before the end" $'s.ag (a.child u) = some r → r.x.life = .ended o → r.reported = false →' $'s.ag (a.child u) = some r → True → r.reported = false →'
mutate "refuse: a live agent's duty" $'s.ag a = some r → r.x.life.IsEnded → Resp r cb → s.cbs cb = some d →' $'s.ag a = some r → True → Resp r cb → s.cbs cb = some d →'
mutate "finish: obligations open" $'s.ag a = some r → r.x.life = .ending o → NoLive r.x → r.x.held = [] →' $'s.ag a = some r → r.x.life = .ending o → True → True →'
mutate "answer: callback not closed" $'(({ s1 with cbs := upd s1.cbs cb none } : Sys P St Dat Fr V).deliver d' $'(s1.deliver d'
mutate "forward: callback dropped" $'(s1.enq p (msgEv (.exec a) (some cb) (some w)))' $'(s1.enq p (msgEv (.exec a) none (some w)))'
mutate "forward to user: duty dropped" $'({ s1 with userHeld := upd s1.userHeld n (cb :: s1.userHeld n) } : Sys P St Dat Fr V).enq a' $'s1.enq a'
mutate "ask: callback not delivered" $'(s2.enq tgt (msgEv (.exec a) (some cb) (some w))).enq a (compEv u b .ok)' $'(s2.enq tgt (msgEv (.exec a) none (some w))).enq a (compEv u b .ok)'
mutate "completion: wrong identity" $'    else s1.enq a (compEv u b .failed)\n  | .answer' $'    else s1.enq a (compEv (u + 1) b .failed)\n  | .answer'
mutate "kill: no agent kill step (revives ended)" $'if b.user = c.user ∧ b.path <+: c.path ∧ ¬ r.x.life.IsEnded then' $'if b.user = c.user ∧ b.path <+: c.path then'
echo "caught $pass, survived $fail"; [ "$fail" -eq 0 ]
