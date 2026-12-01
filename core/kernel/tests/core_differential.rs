//! Lean–Rust differential conformance of the Core: the Lean Core oracle (`reference/runtime/kernel/CoreLib.lean`, the
//! audited Core's definitions with decided guards) and `entelia_kernel::core` receive the same seeded streams; every
//! reply and the full Core dump after every command must agree.
//!
//! The generator aims at the semantic gaps this layer closes: kind consistency (spawns whose kind may differ from the
//! definition's), creation-time linking (intents naming bound or unbound definitions, in or out of scope, with
//! capabilities that may not cover the requirements), configuration (keys inside and outside the schema), assignment
//! and epochs, workspace grants, object references, and rejection atomicity (batches that create a child and then
//! fail).

mod common;
use common::*;
use entelia_kernel::core::{core_dump, core_line, CoreState};
use entelia_kernel::delta::Delta;
use entelia_kernel::types::*;
use serde_json::{json, Value as J};

fn subset(r: &mut Rng, xs: &[u64]) -> Vec<u64> {
    xs.iter().filter(|_| r.below(3) != 0).cloned().collect()
}
fn intent(r: &mut Rng, k: u64, caps: &[u64]) -> J {
    let cfg = match r.below(4) { 0 => json!([[9, 1]]), 1 => json!([[7, r.below(5)]]), _ => json!([]) };
    let text = if r.below(12) == 0 { json!({"def": k}).to_string() } else { json!({"def": k, "caps": subset(r, caps), "config": cfg}).to_string() };
    J::from(text)
}
fn def(r: &mut Rng, k: u64) -> J {
    let links: Vec<J> = (1..=5u64).filter(|_| r.below(3) == 0).map(|t| json!([5, t])).collect();
    let imports = if r.below(4) == 0 { json!([[6, 10 * (1 + r.below(5) as u64)]]) } else { json!([]) };
    json!({"defHash": 10 * k + if r.below(8) == 0 { 1 } else { 0 }, "implHash": 100 + k,
           "kind": if r.below(2) == 0 { "agent" } else { "native" }, "requires": subset(r, &[1, 2, 3]),
           "imports": imports, "slots": [[5, 1 + r.below(3)]], "schema": [7, 8],
           "defaults": if r.below(2) == 0 { json!([[8, 1]]) } else { json!([]) }, "links": links,
           "data": [[1, 1], [2, 0]]})
}

fn execs_where(c: &CoreState, f: impl Fn(&ExecId, XInfo) -> bool) -> Vec<ExecId> {
    c.st.sys.execs.iter().filter(|x| c.st.sys.xi(x).map(|i| f(x, i)).unwrap_or(false)).cloned().collect()
}
fn jx(x: &ExecId) -> J {
    json!({"user": x.user, "path": x.path})
}

/// A root creation that satisfies the guards when the registry allows it: the user's own capabilities, every import
/// bound to a published definition with the required interface, slot targets within the capabilities, everything in scope.
fn good_create(r: &mut Rng, c: &CoreState) -> J {
    let keys: Vec<u64> = c.defs.keys().cloned().collect();
    let k = r.pick(&keys).unwrap();
    let d = &c.defs[&k];
    let user = 1 + (r.below(5) == 0) as u64;
    // sometimes beyond the user's capabilities
    let caps = if r.below(6) == 0 { vec![1, 2, 3, 4] } else { c.ucaps.get(&user).cloned().unwrap_or_default() };
    let mut binds = vec![];
    for (i, req) in &d.imports {
        // usually a target with the required interface; sometimes any definition
        let t = if r.below(4) == 0 { r.pick(&keys) } else { keys.iter().find(|t| c.defs[t].def_hash == *req && c.published.get(t) == Some(&true)).cloned() };
        if let Some(t) = t {
            binds.push(json!([i, t]));
        }
    }
    let fits: Vec<u64> = keys.iter().filter(|t| c.defs[t].requires.iter().all(|q| caps.contains(q))).cloned().collect();
    for (i, m) in &d.slots {
        for _ in 0..r.below(*m as usize + 1) {
            if let Some(t) = r.pick(&fits) { binds.push(json!([i, t])); }
        }
    }
    json!({"cmd": "create", "user": user, "key": k, "intent": json!({"def": k, "caps": caps, "config": []}).to_string(),
           "caps": caps, "config": [[7, 2]], "binds": binds, "scope": keys})
}

fn core_command(r: &mut Rng, c: &CoreState) -> J {
    let agents = execs_where(c, |x, i| i.kind == XKind::Agent && c.env.contains_key(x));
    let natives: Vec<ExecId> = c.assign.keys().cloned().collect();
    let any_exec = |r: &mut Rng| r.pick(&c.st.sys.execs).map(|x| jx(&x)).unwrap_or(json!({"user": 1, "path": [0]}));
    match r.below(26) {
        0..=2 => { let k = 1 + r.below(5) as u64; json!({"cmd": "register", "key": k, "def": def(r, k)}) }
        3 => json!({"cmd": "grantUser", "user": 1 + r.below(2), "caps": if r.below(3) == 0 { subset(r, &[1, 2, 3]) } else { vec![1, 2, 3] }}),
        4 | 5 if !c.defs.is_empty() => good_create(r, c),
        6 => {
            let k = 1 + r.below(5) as u64;
            let binds: Vec<J> = (1..=5u64).filter(|_| r.below(3) == 0).map(|t| json!([5, t])).collect();
            let ik = if r.below(6) == 0 { k + 1 } else { k };
            let it = intent(r, ik, &[1, 2, 3]);
            json!({"cmd": "create", "user": 1 + r.below(2), "key": k, "intent": it,
                   "caps": subset(r, &[1, 2, 3]), "config": if r.below(4) == 0 { json!([[9, 0]]) } else { json!([[7, 2]]) },
                   "binds": binds, "scope": subset(r, &[1, 2, 3, 4, 5])})
        }
        7..=10 => match r.pick(&agents) {
            // an agent's commit: spawns of bound definitions (kind possibly wrong), sometimes followed by a failing request
            Some(x) => {
                let e = &c.env[&x];
                let k = r.pick(&e.bindings).map(|b| b.1).unwrap_or(1 + r.below(5) as u64);
                let kind = match c.defs.get(&k) { Some(d) if r.below(5) != 0 => d.kind, _ => if r.below(2) == 0 { XKind::Agent } else { XKind::Native } };
                let it = if r.below(3) == 0 { intent(r, k, &e.caps) } else { J::from(json!({"def": k, "caps": e.caps, "config": [[7, 1]]}).to_string()) };
                let mut reqs = vec![json!({"op": "spawn", "kind": if kind == XKind::Agent { "agent" } else { "native" }, "intent": it})];
                if r.below(5) == 0 { reqs.push(json!({"op": "consume", "ref": {"owner": {"user": 1}, "n": 99}})); }
                if r.below(3) == 0 { reqs.push(json!({"op": "beginEnd", "outcome": "ok"})); }
                json!({"cmd": "batch", "exec": jx(&x), "reqs": reqs})
            }
            None => command(r, &c.st),
        },
        11 => json!({"cmd": "registerWorker", "worker": 1 + r.below(3), "offers": subset(r, &[101, 102, 103, 104, 105])}),
        12 | 13 => json!({"cmd": "assign", "exec": any_exec(r), "worker": 1 + r.below(3)}),
        14 => json!({"cmd": "recover", "exec": any_exec(r)}),
        15 => match r.pick(&natives) {
            Some(x) => { let (w, ep) = c.assign[&x]; json!({"cmd": "grantData", "exec": jx(&x), "worker": w, "epoch": if r.below(5) == 0 { ep + 1 } else { ep }, "pre": 1 + r.below(2), "mode": r.below(2)}) }
            None => json!({"cmd": "grantData", "exec": any_exec(r), "worker": 1, "epoch": 1, "pre": 1, "mode": 1}),
        },
        16 | 17 => match r.pick(&natives) {
            Some(x) => {
                let p = Principal::Exec(x.clone());
                let (ps, ixs, _) = pools(&c.st);
                if r.below(4) == 0 {
                    json!({"cmd": "nativeEnd", "exec": jx(&x), "outcome": outcome(r), "value": body(r)})
                } else {
                    json!({"cmd": "req", "actor": {"exec": jx(&x)}, "req": held_req(r, &c.st, &p, &ps, &ixs)})
                }
            }
            None => command(r, &c.st),
        },
        18 => json!({"cmd": (["publishObject", "reference", "release", "gc"][r.below(4)]), "object": 1 + r.below(3), "hash": 7, "holder": 1 + r.below(2)}),
        19 => json!({"cmd": (["deprecate", "retire"][r.below(2)]), "key": 1 + r.below(5)}),
        20 => json!({"cmd": "restrict", "exec": any_exec(r), "caps": subset(r, &[1, 2, 3])}),
        _ => command(r, &c.st),
    }
}

#[test]
fn core_random_streams() {
    let seeds: u64 = std::env::var("ENTELIA_DIFF_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(60);
    let mut writes = 0usize;
    let (mut n, mut acc, mut kinds) = (0, 0, std::collections::BTreeMap::<String, (u32, u32)>::new());
    for seed in 1..=seeds {
        let mut r = Rng(0xD1B5_4A32_D192_ED03 ^ seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut o = Oracle::start("entelia-core");
        let mut c = CoreState::default();
        let mut lines: Vec<String> = vec![r#"{"cmd":"join","user":1}"#.into(), r#"{"cmd":"join","user":2}"#.into(),
            r#"{"cmd":"grantUser","user":1,"caps":[1,2,3]}"#.into()];
        for i in 0..400 {
            let line = if i < lines.len() { lines[i].clone() } else { let l = core_command(&mut r, &c).to_string(); lines.push(l.clone()); l };
            let lean = o.send(&line);
            let (next, rust) = core_line(&c, &line);
            let both_err = lean.get("error").is_some() && rust.get("error").is_some();
            assert!(both_err || lean == rust, "seed {seed} #{i}: reply differs\n cmd  {line}\n lean {lean}\n rust {rust}");
            let name = serde_json::from_str::<J>(&line).unwrap()["cmd"].as_str().unwrap_or("?").to_string();
            let e = kinds.entry(name).or_default();
            e.0 += 1;
            if let Some(nc) = next {
                // atomic state delta: the exact difference, applied in place, gives the successor
                let d = Delta::diff(&c, &nc);
                let mut via = c.clone();
                d.apply(&mut via);
                assert!(via == nc, "seed {seed} #{i}: delta does not reproduce the successor of {line}");
                writes += d.writes();
                c = nc;
                acc += 1;
                e.1 += 1;
            }
            let ld = o.send(r#"{"cmd":"dump"}"#);
            let rd = json!({"ok": true, "state": core_dump(&c)});
            assert!(ld == rd, "seed {seed} #{i}: Core state differs after {line}\n lean {ld}\n rust {rd}");
            n += 1;
        }
    }
    eprintln!("core random streams: {seeds} seeds, {n} commands, {acc} accepted, all replies and Core states identical");
    eprintln!("  deltas: every accepted step reproduced by its delta; {:.1} entries written per step", writes as f64 / acc.max(1) as f64);
    for (k, (t, a)) in &kinds {
        eprintln!("  {k:>15}: {a:>5} accepted / {t:>5}");
    }
}
