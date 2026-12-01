//! The Core: registry, frozen environments, user capabilities, workers and assignments, workspace grants, objects and
//! their holders, over the execution state. Ported from `formal/lean/Entelia/Core/Core.lean` and the Core oracle
//! (`reference/runtime/kernel/CoreLib.lean`), whose name each function carries.
//!
//! Semantic decisions this layer makes explicit (all of them the Lean Core's):
//! - **Kind consistency**: a child's definition has the kind of the execution (`childEnv`); a root runs as its
//!   definition's kind (`afterCreate`); only natives are assigned to workers; only agents finish by the engine.
//! - **Creation-time linking**: every execution an `Act` creates gets its environment in the same step (`ChildrenOK`),
//!   checked by `LinkOK` and `ConfigOK`; otherwise the whole `Act` is refused.
//! - **Configuration**: only keys of the definition's schema, for the overrides and the defaults (`ConfigOK`).
//! - **Object references**: an object is referenced only if it exists, released only by a holder that holds it, and
//!   collected only when nobody holds it.
//! - **Rejection atomicity**: every command is a pure function to `Option<CoreState>`; a refusal changes nothing.
//! - **Intents** are canonical JSON `{"def": k, "caps": [..], "config": [[key, value], ..]}`, all three required.

use crate::json::{d_exec, d_outcome, d_principal, d_req, Cmd, State};
use crate::sys::Sys;
use crate::types::*;
use serde_json::{json, Value as J};
use std::collections::BTreeMap;

type R<T> = Result<T, String>;
type Pairs = Vec<(u64, u64)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Def {
    pub def_hash: u64,
    pub impl_hash: u64,
    pub kind: XKind,
    pub requires: Vec<u64>,
    pub imports: Pairs,
    pub slots: Pairs,
    pub schema: Vec<u64>,
    pub defaults: Pairs,
    pub links: Pairs,
    pub data: Pairs,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Env {
    pub key: u64,
    pub impl_hash: u64,
    pub caps: Vec<u64>,
    pub bindings: Pairs,
    pub config: Pairs,
    pub scope: Vec<u64>,
    pub data: Pairs,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grant {
    pub exec: ExecId,
    pub worker: u64,
    pub epoch: u64,
    pub pre: u64,
    pub mode: u64,
}

/// Σ_Core with the keys seen (for dumps), as the oracle's `KC`.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct CoreState {
    pub st: State,
    pub defs: BTreeMap<u64, Def>,
    pub hist: BTreeMap<u64, (u64, u64)>,
    pub published: BTreeMap<u64, bool>,
    pub env: BTreeMap<ExecId, Env>,
    pub ucaps: BTreeMap<u64, Vec<u64>>,
    pub workers: BTreeMap<u64, Vec<u64>>,
    pub assign: BTreeMap<ExecId, (u64, u64)>,
    pub epoch: u64,
    pub grants: Vec<Grant>,
    pub objects: BTreeMap<u64, u64>,
    pub holders: Pairs,
    pub def_keys: Vec<u64>,
    pub ucap_keys: Vec<u64>,
    pub worker_keys: Vec<u64>,
    pub obj_keys: Vec<u64>,
}

// ------------------------------------------------------------------ decoding helpers (as the oracle's)
fn get<'a>(j: &'a J, k: &str) -> R<&'a J> {
    j.as_object().ok_or("object expected")?.get(k).ok_or_else(|| format!("property not found: {k}"))
}
fn g_nat(j: &J, k: &str) -> R<u64> {
    get(j, k)?.as_u64().ok_or_else(|| "Natural number expected".into())
}
fn g_str(j: &J, k: &str) -> R<String> {
    get(j, k)?.as_str().map(str::to_string).ok_or_else(|| "String expected".into())
}
fn nat_list(j: &J) -> Option<Vec<u64>> {
    j.as_array()?.iter().map(|x| x.as_u64()).collect()
}
fn pair_list(j: &J) -> Option<Pairs> {
    j.as_array()?.iter().map(|p| match p.as_array()?.as_slice() {
        [a, b] => Some((a.as_u64()?, b.as_u64()?)),
        _ => None,
    }).collect()
}
fn g_nats(j: &J, k: &str) -> R<Vec<u64>> {
    nat_list(get(j, k)?).ok_or_else(|| format!("{k}: list of naturals expected"))
}
fn g_pairs(j: &J, k: &str) -> R<Pairs> {
    pair_list(get(j, k)?).ok_or_else(|| format!("{k}: list of pairs expected"))
}
fn d_body(j: &J, k: &str) -> Option<Value> {
    j.as_object().and_then(|o| o.get(k)).and_then(|v| v.as_str()).map(str::to_string)
}
fn d_evid(j: &J) -> R<EvId> {
    match get(j, "msg") {
        Ok(n) => Ok(EvId::Msg(n.as_u64().ok_or("Natural number expected")?)),
        Err(_) => Ok(EvId::Comp(crate::json::d_ix(get(j, "comp")?)?)),
    }
}
pub fn d_def(j: &J) -> R<Def> {
    let kind = match g_str(j, "kind")?.as_str() {
        "agent" => XKind::Agent,
        "native" => XKind::Native,
        s => return Err(format!("kind {s}")),
    };
    Ok(Def {
        def_hash: g_nat(j, "defHash")?,
        impl_hash: g_nat(j, "implHash")?,
        kind,
        requires: g_nats(j, "requires")?,
        imports: g_pairs(j, "imports")?,
        slots: g_pairs(j, "slots")?,
        schema: g_nats(j, "schema")?,
        defaults: g_pairs(j, "defaults")?,
        links: g_pairs(j, "links")?,
        data: g_pairs(j, "data")?,
    })
}

/// `keyOf`
pub fn key_of(v: &str) -> Option<(u64, Vec<u64>, Pairs)> {
    let j: J = serde_json::from_str(v).ok()?;
    Some((get(&j, "def").ok()?.as_u64()?, nat_list(get(&j, "caps").ok()?)?, pair_list(get(&j, "config").ok()?)?))
}

fn add_key(ks: &mut Vec<u64>, k: u64) {
    if !ks.contains(&k) {
        ks.push(k);
    }
}
fn sub(a: &[u64], b: &[u64]) -> bool {
    a.iter().all(|z| b.contains(z))
}
fn is_agent(s: &Sys, x: &ExecId) -> bool {
    s.xi(x).map(|i| i.kind == XKind::Agent).unwrap_or(false)
}
fn live_in(s: &Sys, x: &ExecId) -> bool {
    s.xi(x).map(|i| !i.life.is_ended()).unwrap_or(false)
}
/// `Under`
fn under(b: &ExecId, x: &ExecId) -> bool {
    x.user == b.user && x.path.starts_with(&b.path)
}

impl CoreState {
    fn sys(&self) -> &Sys {
        &self.st.sys
    }
    fn published(&self, k: u64) -> bool {
        *self.published.get(&k).unwrap_or(&false)
    }
    /// `LinkOK`, decided (`linkOKb`)
    pub fn link_ok(&self, d: &Def, binds: &Pairs, scope: &[u64], caps: &[u64]) -> bool {
        let is_import = |i: u64| d.imports.iter().any(|x| x.0 == i);
        d.imports.iter().all(|&(i, req)| binds.iter().any(|&(bi, k)| bi == i && self.published(k)
            && self.defs.get(&k).map(|t| t.def_hash == req).unwrap_or(false) && scope.contains(&k)))
            && binds.iter().all(|&(i, k)| (is_import(i) || d.slots.iter().any(|x| x.0 == i))
                && self.defs.get(&k).map(|t| sub(&t.requires, caps)).unwrap_or(false) && scope.contains(&k))
            && binds.iter().all(|b| binds.iter().all(|b2| !(b.0 == b2.0 && is_import(b.0)) || b.1 == b2.1))
            && d.slots.iter().all(|&(i, m)| binds.iter().filter(|b| b.0 == i).count() as u64 <= m)
    }
    /// `ConfigOK`
    pub fn config_ok(d: &Def, cfg: &Pairs) -> bool {
        cfg.iter().all(|kv| d.schema.contains(&kv.0))
    }
    /// `childEnv`
    pub fn child_env(&self, s2: &Sys, y: &ExecId) -> Option<Env> {
        let (k, rc, cfg) = key_of(s2.intent.get(y)?.as_ref()?)?;
        let Principal::Exec(px) = y.parent() else { return None };
        let pe = self.env.get(&px)?;
        let d = self.defs.get(&k)?;
        let caps: Vec<u64> = pe.caps.iter().filter(|c| rc.contains(c)).cloned().collect();
        let ok = pe.bindings.iter().any(|b| b.1 == k) && sub(&d.requires, &caps) && pe.scope.contains(&k)
            && s2.xi(y).map(|i| i.kind) == Some(d.kind);
        ok.then(|| {
            let mut config = cfg;
            config.extend(d.defaults.iter().cloned());
            Env { key: k, impl_hash: d.impl_hash, caps, bindings: d.links.clone(), config, scope: pe.scope.clone(),
                  data: d.data.iter().filter(|z| pe.data.contains(z)).cloned().collect() }
        })
    }
    /// `ChildrenOK`, decided (`childrenOKb`)
    fn children_ok(&self, s2: &Sys) -> bool {
        s2.execs.iter().all(|y| self.sys().xi(y).is_some() || s2.xi(y).is_none() || match self.child_env(s2, y) {
            Some(e) => self.defs.get(&e.key).map(|d| self.link_ok(d, &e.bindings, &e.scope, &e.caps) && Self::config_ok(d, &e.config)).unwrap_or(false),
            None => false,
        })
    }
    /// `CoreStep.step`: an `Act` with system part `s2`, with `afterAct`
    fn act_with(&self, s2: Option<Sys>, users: Vec<u64>) -> Option<CoreState> {
        let s2 = s2?;
        if !self.children_ok(&s2) {
            return None;
        }
        let mut env = BTreeMap::new();
        for y in s2.execs.iter() {
            let e = if self.sys().xi(y).is_some() { self.env.get(y).cloned() } else if s2.xi(y).is_some() { self.child_env(&s2, y) } else { None };
            if let Some(e) = e {
                env.insert(y.clone(), e);
            }
        }
        let grants = self.grants.iter().filter(|g| live_in(&s2, &g.exec)).cloned().collect();
        Some(CoreState { st: State { sys: s2, users }, env, grants, ..self.clone() })
    }

    /// The execution commands, gated as `Act` (oracle `act`).
    fn act(&self, c: &Cmd) -> Option<CoreState> {
        let s = self.sys();
        let users = self.st.users.clone();
        let w = |s2: Option<Sys>| self.act_with(s2, users.clone());
        match c {
            Cmd::Join(n) => {
                let mut us = users.clone();
                us.push(*n);
                self.act_with(s.join(*n), us)
            }
            Cmd::Req(p, r) => match p {
                Principal::User(_) => w(s.apply_req(p, r)),
                Principal::Exec(x) => (!is_agent(s, x) && self.assign.contains_key(x)).then(|| w(s.apply_req(p, r))).flatten(),
            },
            Cmd::Batch(x, rs) => (is_agent(s, x) && s.computing(&Principal::Exec(x.clone())) && self.env.contains_key(x))
                .then(|| w(s.apply_reqs(x, rs))).flatten(),
            Cmd::Admit(p, i) => {
                let ok = match p {
                    Principal::User(_) => s.active(p),
                    Principal::Exec(x) => s.active(p) && if is_agent(s, x) { self.env.contains_key(x) } else { self.assign.contains_key(x) },
                };
                ok.then(|| w(s.admit(p, i))).flatten()
            }
            Cmd::ForwardQ(p, i, t) => match p {
                Principal::Exec(x) => (is_agent(s, x) && self.env.contains_key(x) && *t == x.parent()).then(|| w(s.forward_q(p, i, t))).flatten(),
                Principal::User(_) => None,
            },
            Cmd::ResolveQ(p, i, o) => match p {
                Principal::Exec(x) => (is_agent(s, x) && self.env.contains_key(x) && *o == Outcome::Failed
                    && !(s.can(p, &x.parent(), Right::Msg) && s.receives(&x.parent())))
                    .then(|| w(s.resolve_q(p, i, *o))).flatten(),
                Principal::User(_) => None,
            },
            Cmd::Ignore(p, i) => {
                let ok = match p {
                    Principal::Exec(x) => {
                        let msg_at_agent = is_agent(s, x) && s.bx(p).and_then(|b| b.inbox.iter().find(|e| &e.id == i)).map(|e| e.kind == Kind::Message).unwrap_or(false);
                        !msg_at_agent || self.env.contains_key(x)
                    }
                    Principal::User(_) => true,
                };
                ok.then(|| w(s.ignore(p, i))).flatten()
            }
            Cmd::Reflect(p, i) => w(s.reflect(p, i)),
            Cmd::Observe(p, i) => w(s.observe(p, i)),
            Cmd::Control(x, i) => w(s.control(x, i)),
            Cmd::Finish(x, v) => is_agent(s, x).then(|| w(s.finish(x, v.clone()))).flatten(),
            Cmd::NativeEnd(x, o, v) => self.assign.contains_key(x).then(|| w(s.native_end(x, *o, v.clone()))).flatten(),
            Cmd::Dump => Some(self.clone()),
        }
    }

    /// `CoreStep.create`
    pub fn create(&self, n: u64, k: u64, a: Option<Value>, caps: Vec<u64>, cfg: Pairs, binds: Pairs, scope: Vec<u64>) -> Option<CoreState> {
        let d = self.defs.get(&k)?;
        let mut full = cfg.clone();
        full.extend(d.defaults.iter().cloned());
        let none: Vec<u64> = Vec::new();
        let ok = self.published(k) && a.as_deref().and_then(key_of).map(|x| x.0) == Some(k)
            && sub(&caps, self.ucaps.get(&n).unwrap_or(&none)) && sub(&d.requires, &caps) && Self::config_ok(d, &full)
            && self.link_ok(d, &binds, &scope, &caps) && self.sys().active(&Principal::User(n));
        if !ok {
            return None;
        }
        let u = Principal::User(n);
        let child = u.child(self.sys().fresh(&u).n);
        let mut next = self.clone();
        next.st.sys = self.sys().do_spawn(&u, d.kind, a);
        next.env.insert(child, Env { key: k, impl_hash: d.impl_hash, caps, bindings: binds, config: full, scope, data: d.data.clone() });
        Some(next)
    }

    /// One Core command (oracle `metaStep`): `Err` is a decoding error, `Ok(None)` a refusal.
    pub fn step(&self, j: &J) -> R<Option<CoreState>> {
        let cmd = g_str(j, "cmd")?;
        let mut n = self.clone();
        Ok(match cmd.as_str() {
            "register" => {
                let k = g_nat(j, "key")?;
                let d = d_def(get(j, "def")?)?;
                let h = (d.def_hash, d.impl_hash);
                match self.hist.get(&k) {
                    Some(x) if *x != h => None,
                    _ => {
                        n.defs.insert(k, d);
                        n.hist.insert(k, h);
                        n.published.insert(k, true);
                        add_key(&mut n.def_keys, k);
                        Some(n)
                    }
                }
            }
            "deprecate" => {
                n.published.insert(g_nat(j, "key")?, false);
                Some(n)
            }
            "retire" => {
                let k = g_nat(j, "key")?;
                let in_use = self.sys().execs.iter().any(|x| self.env.get(x).map(|e| e.key == k || e.bindings.iter().any(|b| b.1 == k)).unwrap_or(false));
                (!in_use).then(|| {
                    n.defs.remove(&k);
                    n.published.insert(k, false);
                    n
                })
            }
            "grantUser" => {
                let u = g_nat(j, "user")?;
                n.ucaps.insert(u, g_nats(j, "caps")?);
                add_key(&mut n.ucap_keys, u);
                Some(n)
            }
            "restrict" => {
                let b = d_exec(get(j, "exec")?)?;
                let cs = g_nats(j, "caps")?;
                for (y, e) in n.env.iter_mut() {
                    if under(&b, y) {
                        e.caps.retain(|c| cs.contains(c));
                    }
                }
                Some(n)
            }
            "registerWorker" => {
                let w = g_nat(j, "worker")?;
                let offers = g_nats(j, "offers")?;
                (!self.workers.contains_key(&w)).then(|| {
                    n.workers.insert(w, offers);
                    add_key(&mut n.worker_keys, w);
                    n
                })
            }
            "assign" => {
                let x = d_exec(get(j, "exec")?)?;
                let w = g_nat(j, "worker")?;
                match (self.env.get(&x), self.workers.get(&w), self.sys().xi(&x)) {
                    (Some(e), Some(offers), Some(i)) if offers.contains(&e.impl_hash) && i.kind == XKind::Native && !i.life.is_ended() => {
                        n.epoch += 1;
                        n.assign.insert(x.clone(), (w, n.epoch));
                        n.grants.retain(|g| g.exec != x);
                        Some(n)
                    }
                    _ => None,
                }
            }
            "recover" => {
                let x = d_exec(get(j, "exec")?)?;
                n.assign.remove(&x);
                n.grants.retain(|g| g.exec != x);
                Some(n)
            }
            "grantData" => {
                let x = d_exec(get(j, "exec")?)?;
                let (w, ep, pre, mode) = (g_nat(j, "worker")?, g_nat(j, "epoch")?, g_nat(j, "pre")?, g_nat(j, "mode")?);
                match self.env.get(&x) {
                    Some(e) if self.assign.get(&x) == Some(&(w, ep)) && e.data.contains(&(pre, mode)) && live_in(self.sys(), &x) => {
                        n.grants.insert(0, Grant { exec: x, worker: w, epoch: ep, pre, mode });
                        Some(n)
                    }
                    _ => None,
                }
            }
            "publishObject" => {
                let o = g_nat(j, "object")?;
                let h = g_nat(j, "hash")?;
                (!self.objects.contains_key(&o)).then(|| {
                    n.objects.insert(o, h);
                    add_key(&mut n.obj_keys, o);
                    n
                })
            }
            "reference" => {
                let (o, h) = (g_nat(j, "object")?, g_nat(j, "holder")?);
                self.objects.contains_key(&o).then(|| {
                    n.holders.insert(0, (o, h));
                    n
                })
            }
            "release" => {
                let (o, h) = (g_nat(j, "object")?, g_nat(j, "holder")?);
                self.holders.iter().position(|x| *x == (o, h)).map(|i| {
                    n.holders.remove(i);
                    n
                })
            }
            "gc" => {
                let o = g_nat(j, "object")?;
                self.holders.iter().all(|x| x.0 != o).then(|| {
                    n.objects.remove(&o);
                    n
                })
            }
            "create" => {
                let (u, k) = (g_nat(j, "user")?, g_nat(j, "key")?);
                let a = d_body(j, "intent");
                let (caps, cfg, binds, scope) = (g_nats(j, "caps")?, g_pairs(j, "config")?, g_pairs(j, "binds")?, g_nats(j, "scope")?);
                self.create(u, k, a, caps, cfg, binds, scope)
            }
            _ => self.act(&d_kernel_cmd(j, &cmd)?),
        })
    }
}

/// The execution commands, decoded as the kernel protocol (but `dump` is the Core's).
fn d_kernel_cmd(j: &J, cmd: &str) -> R<Cmd> {
    let at = || d_principal(get(j, "at")?);
    let ev = || d_evid(get(j, "event")?);
    Ok(match cmd {
        "join" => Cmd::Join(g_nat(j, "user")?),
        "req" => Cmd::Req(d_principal(get(j, "actor")?)?, d_req(get(j, "req")?)?),
        "batch" => {
            let x = d_exec(get(j, "exec")?)?;
            let rs = get(j, "reqs")?.as_array().ok_or("array expected")?.iter().map(d_req).collect::<R<_>>()?;
            Cmd::Batch(x, rs)
        }
        "admit" => Cmd::Admit(at()?, ev()?),
        "forwardQ" => Cmd::ForwardQ(at()?, ev()?, d_principal(get(j, "to")?)?),
        "resolveQ" => Cmd::ResolveQ(at()?, ev()?, d_outcome(&g_str(j, "outcome")?)?),
        "ignore" => Cmd::Ignore(at()?, ev()?),
        "reflect" => Cmd::Reflect(at()?, ev()?),
        "observe" => Cmd::Observe(at()?, ev()?),
        "control" => Cmd::Control(d_exec(get(j, "exec")?)?, ev()?),
        "finish" => Cmd::Finish(d_exec(get(j, "exec")?)?, d_body(j, "value")),
        "nativeEnd" => Cmd::NativeEnd(d_exec(get(j, "exec")?)?, d_outcome(&g_str(j, "outcome")?)?, d_body(j, "value")),
        s => return Err(format!("unknown command {s}")),
    })
}

// ------------------------------------------------------------------ dump (oracle `coreDump`)
fn j_nats(l: &[u64]) -> J {
    json!(l)
}
fn j_pairs(l: &Pairs) -> J {
    J::Array(l.iter().map(|p| json!([p.0, p.1])).collect())
}
fn j_exec(x: &ExecId) -> J {
    json!({"user": x.user, "path": x.path})
}
fn j_def(d: &Def) -> J {
    json!({"defHash": d.def_hash, "implHash": d.impl_hash, "kind": if d.kind == XKind::Agent { "agent" } else { "native" },
           "requires": j_nats(&d.requires), "imports": j_pairs(&d.imports), "slots": j_pairs(&d.slots), "schema": j_nats(&d.schema),
           "defaults": j_pairs(&d.defaults), "links": j_pairs(&d.links), "data": j_pairs(&d.data)})
}
fn j_env(e: &Env) -> J {
    json!({"key": e.key, "implHash": e.impl_hash, "caps": j_nats(&e.caps), "bindings": j_pairs(&e.bindings),
           "config": j_pairs(&e.config), "scope": j_nats(&e.scope), "data": j_pairs(&e.data)})
}
pub fn core_dump(c: &CoreState) -> J {
    let opt = |o: Option<J>| o.unwrap_or(J::Null);
    json!({
        "kernel": crate::json::dump(&c.st),
        "defs": c.def_keys.iter().map(|k| json!({"key": k, "def": opt(c.defs.get(k).map(j_def)),
            "hist": opt(c.hist.get(k).map(|h| j_pairs(&vec![*h]))), "published": c.published(*k)})).collect::<Vec<_>>(),
        "env": c.sys().execs.iter().map(|x| json!({"exec": j_exec(x), "env": opt(c.env.get(x).map(j_env)),
            "assign": opt(c.assign.get(x).map(|a| j_pairs(&vec![*a])))})).collect::<Vec<_>>(),
        "ucaps": c.ucap_keys.iter().map(|n| json!({"user": n, "caps": j_nats(c.ucaps.get(n).map(|v| v.as_slice()).unwrap_or(&[]))})).collect::<Vec<_>>(),
        "workers": c.worker_keys.iter().map(|w| json!({"worker": w, "offers": opt(c.workers.get(w).map(|o| j_nats(o)))})).collect::<Vec<_>>(),
        "epoch": c.epoch,
        "grants": c.grants.iter().map(|g| json!({"exec": j_exec(&g.exec), "worker": g.worker, "epoch": g.epoch, "pre": g.pre, "mode": g.mode})).collect::<Vec<_>>(),
        "objects": c.obj_keys.iter().map(|o| json!({"object": o, "hash": opt(c.objects.get(o).map(|h| json!(h)))})).collect::<Vec<_>>(),
        "holders": j_pairs(&c.holders),
    })
}

/// One Core protocol line (oracle `CoreMain`): the next state and the reply.
pub fn core_line(c: &CoreState, line: &str) -> (Option<CoreState>, J) {
    let err = |e: String| (None, json!({"ok": false, "error": e}));
    let j: J = match serde_json::from_str(line) {
        Ok(j) => j,
        Err(e) => return err(e.to_string()),
    };
    let cmd = match g_str(&j, "cmd") {
        Ok(c) => c,
        Err(e) => return err(e),
    };
    if cmd == "dump" {
        return (None, json!({"ok": true, "state": core_dump(c)}));
    }
    match c.step(&j) {
        Ok(Some(n)) => (Some(n), json!({"ok": true})),
        Ok(None) => (None, json!({"ok": false, "refused": cmd})),
        Err(e) => err(e),
    }
}
