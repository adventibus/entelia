"""Mutation check of the differential tests: each mutant changes one rule of src/sys.rs (the execution model) or
src/core.rs (the Core); the Lean–Rust differential tests must fail on it. Run from core/kernel: python3 tests/mutations.py. The source is restored afterwards.
Equivalent mutants (guards implied by the invariants, so no reachable state distinguishes them) are marked."""
import subprocess, sys
M = [
 ("src/sys.rs", "cancel-not-failed", "let oc = if is_root { o } else { Outcome::Cancelled };", "let oc = if is_root { o } else { Outcome::Failed };"),
 ("src/sys.rs", "withdrawQ-no-strip", "                    e.r#ref = None;\n", ""),
 ("src/sys.rs", "kill-no-noop", "} else if is_exec && self.receives(p)", "} else if false && self.receives(p)"),
 ("src/sys.rs", "finish-pin", "nd.bx.pout.is_empty() && nd.bx.pin.is_empty()", "nd.bx.pout.is_empty()"),
 ("src/sys.rs", "can-parent-live", "&e.parent() == p && self.live_at(p, &e.creation())", "&e.parent() == p"),
 ("src/sys.rs", "forward-body", "Some(u.clone()), None)", "Some(u.clone()), Some(\"x\".into()))"),
 ("src/sys.rs", "holder-grants", ".chain(self.grants.iter().map(|g| g.1.clone()))", ""),
 ("src/sys.rs", "spawn-grant", "        s.grants.push((Principal::Exec(c.clone()), p.clone(), Right::Msg));\n", ""),
 ("src/sys.rs", "consume-active", "(self.computing(p) && b.pout", "(self.active(p) && b.pout"),
 ("src/sys.rs", "send-fin", "        s.tick(p);\n        s.mark_fin(u);\n        s\n    }\n    /// `doGrant`", "        s.tick(p);\n        s\n    }\n    /// `doGrant`"),
 # equivalent: doEmit always sets `about`, so an observation without one is unreachable
 ("src/sys.rs", "EQUIV ignore-about-none", ".map(|u| !self.live_at(p, u)).unwrap_or(true))", ".map(|u| !self.live_at(p, u)).unwrap_or(false))"),
 # equivalent: held refs are stripped when their owner's subtree closes, and a parent cannot finish with a live child
 ("src/sys.rs", "EQUIV emit-owner-recv", "|| own) && self.receives(&u.owner))", "|| own))"),
 # the Core: one mutant per semantic gap
 ("src/core.rs", "kind-consistency", "&& s2.xi(y).map(|i| i.kind) == Some(d.kind)", ""),
 ("src/core.rs", "creation-linking", "if !self.children_ok(&s2) {", "if false && !self.children_ok(&s2) {"),
 ("src/core.rs", "config-schema", "cfg.iter().all(|kv| d.schema.contains(&kv.0))", "cfg.iter().all(|_| true)"),
 ("src/core.rs", "link-slot-cardinality", ".count() as u64 <= m)", ".count() as u64 <= m + 1)"),
 ("src/core.rs", "link-import-interface", "self.defs.get(&k).map(|t| t.def_hash == req).unwrap_or(false)", "self.defs.contains_key(&k)"),
 ("src/core.rs", "link-binding-scope", "&& self.defs.get(&k).map(|t| sub(&t.requires, caps)).unwrap_or(false) && scope.contains(&k))", "&& self.defs.get(&k).map(|t| sub(&t.requires, caps)).unwrap_or(false))"),
 ("src/core.rs", "child-caps-narrowed", ".filter(|c| rc.contains(c)).cloned().collect();", ".cloned().collect();"),
 ("src/core.rs", "create-user-caps", "&& sub(&caps, self.ucaps.get(&n).unwrap_or(&none))", ""),
 ("src/core.rs", "object-reference-exists", "self.objects.contains_key(&o).then(|| {\n                    n.holders.insert", "true.then(|| {\n                    n.holders.insert"),
 ("src/core.rs", "object-release-owner", "self.holders.iter().position(|x| *x == (o, h))", "self.holders.iter().position(|x| x.0 == o)"),
 ("src/core.rs", "object-gc-held", "self.holders.iter().all(|x| x.0 != o).then", "true.then"),
 ("src/core.rs", "assign-native-only", "&& i.kind == XKind::Native && !i.life.is_ended()", "&& !i.life.is_ended()"),
 ("src/core.rs", "assign-revokes-grants", "n.assign.insert(x.clone(), (w, n.epoch));\n                        n.grants.retain(|g| g.exec != x);", "n.assign.insert(x.clone(), (w, n.epoch));"),
 ("src/core.rs", "grants-dropped-on-end", ".filter(|g| live_in(&s2, &g.exec))", ".filter(|_| true)"),
 ("src/core.rs", "native-needs-assignment", "(!is_agent(s, x) && self.assign.contains_key(x))", "(!is_agent(s, x))"),
 # equivalent: every agent has an environment (Core `envAll`): ChildrenOK refuses any creation that is not linked
 ("src/core.rs", "EQUIV commit-needs-env", "&& self.env.contains_key(x))\n                .then(|| w(s.apply_reqs(x, rs)))", ")\n                .then(|| w(s.apply_reqs(x, rs)))"),
 ("src/core.rs", "finish-agents-only", "Cmd::Finish(x, v) => is_agent(s, x).then", "Cmd::Finish(x, v) => true.then"),
 ("src/core.rs", "grantdata-epoch", "if self.assign.get(&x) == Some(&(w, ep))", "if self.assign.get(&x).map(|a| a.0) == Some(w)"),
]
srcs = {f: open(f).read() for f in {m[0] for m in M}}
killed = need = 0
try:
    for f, name, a, b in M:
        src = srcs[f]
        assert src.count(a) == 1, f"{name}: pattern not unique"
        open(f, "w").write(src.replace(a, b))
        r = subprocess.run(["cargo", "test", "-q", "--release", "--test", "differential", "--test", "core_differential"],
                           capture_output=True, text=True)
        open(f, "w").write(src)
        if "error[" in r.stderr:
            sys.exit(f"{name}: the mutant does not compile; fix the mutant")
        k = r.returncode != 0
        print(f"{name}: {'killed' if k else 'survived'}", flush=True)
        if not name.startswith("EQUIV"):
            need += 1
            killed += k
finally:
    for f, src in srcs.items():
        open(f, "w").write(src)
print(f"{killed}/{need} non-equivalent mutants killed")
sys.exit(0 if killed == need else 1)
