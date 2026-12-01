//! Atomic state deltas. The reducer is a pure function of the state; a delta is the exact difference between a state
//! and its successor: the map entries that changed (set or removed), and for every list either the appended suffix
//! (the execution list, `fin`, the users, the model's grants: append-only in the model) or a replacement (the Core's
//! grants and holders, which are filtered). `apply(s, diff(s, s')) == s'` for every step, checked on every command of
//! the differential streams; the store applies a step only as one delta, and its journal is the sequence of deltas.

use crate::core::{CoreState, Def, Env, Grant};
use crate::json::State;
use crate::sys::Sys;
use crate::types::*;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ListChange<T> {
    Append(Vec<T>),
    Replace(Vec<T>),
}

pub type MapChange<K, V> = Vec<(K, Option<V>)>;

fn list_diff<T: Clone + PartialEq>(a: &[T], b: &[T]) -> Option<ListChange<T>> {
    if a == b {
        None
    } else if b.starts_with(a) {
        Some(ListChange::Append(b[a.len()..].to_vec()))
    } else {
        Some(ListChange::Replace(b.to_vec()))
    }
}
fn list_apply<T: Clone>(a: &mut Vec<T>, c: &Option<ListChange<T>>) {
    match c {
        None => {}
        Some(ListChange::Append(x)) => a.extend(x.iter().cloned()),
        Some(ListChange::Replace(x)) => *a = x.clone(),
    }
}
fn map_diff<K: Ord + Clone, V: Clone + PartialEq>(a: &BTreeMap<K, V>, b: &BTreeMap<K, V>) -> MapChange<K, V> {
    let mut out: MapChange<K, V> = b.iter().filter(|(k, v)| a.get(k) != Some(v)).map(|(k, v)| (k.clone(), Some(v.clone()))).collect();
    out.extend(a.keys().filter(|k| !b.contains_key(k)).map(|k| (k.clone(), None)));
    out
}
fn map_apply<K: Ord + Clone, V: Clone>(a: &mut BTreeMap<K, V>, c: &MapChange<K, V>) {
    for (k, v) in c {
        match v {
            Some(v) => {
                a.insert(k.clone(), v.clone());
            }
            None => {
                a.remove(k);
            }
        }
    }
}
fn scalar<T: Copy + PartialEq>(a: T, b: T) -> Option<T> {
    (a != b).then_some(b)
}

/// The difference between two execution states.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct SysDelta {
    pub node: MapChange<Principal, Node>,
    pub execs: Option<ListChange<ExecId>>,
    pub ctr: MapChange<Principal, u64>,
    pub ev_n: Option<u64>,
    pub grants: Option<ListChange<(Principal, Principal, Right)>>,
    pub fin: Option<ListChange<IxId>>,
    pub intent: MapChange<ExecId, Option<Value>>,
    pub users: Option<ListChange<u64>>,
}

/// The difference between two Core states.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Delta {
    pub sys: SysDelta,
    pub defs: MapChange<u64, Def>,
    pub hist: MapChange<u64, (u64, u64)>,
    pub published: MapChange<u64, bool>,
    pub env: MapChange<ExecId, Env>,
    pub ucaps: MapChange<u64, Vec<u64>>,
    pub workers: MapChange<u64, Vec<u64>>,
    pub assign: MapChange<ExecId, (u64, u64)>,
    pub epoch: Option<u64>,
    pub grants: Option<ListChange<Grant>>,
    pub objects: MapChange<u64, u64>,
    pub holders: Option<ListChange<(u64, u64)>>,
    pub def_keys: Option<ListChange<u64>>,
    pub ucap_keys: Option<ListChange<u64>>,
    pub worker_keys: Option<ListChange<u64>>,
    pub obj_keys: Option<ListChange<u64>>,
}

impl SysDelta {
    pub fn diff(a: &State, b: &State) -> SysDelta {
        let (x, y): (&Sys, &Sys) = (&a.sys, &b.sys);
        SysDelta {
            node: map_diff(&x.node, &y.node),
            execs: list_diff(&x.execs, &y.execs),
            ctr: map_diff(&x.ctr, &y.ctr),
            ev_n: scalar(x.ev_n, y.ev_n),
            grants: list_diff(&x.grants, &y.grants),
            fin: list_diff(&x.fin, &y.fin),
            intent: map_diff(&x.intent, &y.intent),
            users: list_diff(&a.users, &b.users),
        }
    }
    pub fn apply(&self, s: &mut State) {
        map_apply(&mut s.sys.node, &self.node);
        list_apply(&mut s.sys.execs, &self.execs);
        map_apply(&mut s.sys.ctr, &self.ctr);
        if let Some(n) = self.ev_n {
            s.sys.ev_n = n;
        }
        list_apply(&mut s.sys.grants, &self.grants);
        list_apply(&mut s.sys.fin, &self.fin);
        map_apply(&mut s.sys.intent, &self.intent);
        list_apply(&mut s.users, &self.users);
    }
}

impl Delta {
    pub fn diff(a: &CoreState, b: &CoreState) -> Delta {
        Delta {
            sys: SysDelta::diff(&a.st, &b.st),
            defs: map_diff(&a.defs, &b.defs),
            hist: map_diff(&a.hist, &b.hist),
            published: map_diff(&a.published, &b.published),
            env: map_diff(&a.env, &b.env),
            ucaps: map_diff(&a.ucaps, &b.ucaps),
            workers: map_diff(&a.workers, &b.workers),
            assign: map_diff(&a.assign, &b.assign),
            epoch: scalar(a.epoch, b.epoch),
            grants: list_diff(&a.grants, &b.grants),
            objects: map_diff(&a.objects, &b.objects),
            holders: list_diff(&a.holders, &b.holders),
            def_keys: list_diff(&a.def_keys, &b.def_keys),
            ucap_keys: list_diff(&a.ucap_keys, &b.ucap_keys),
            worker_keys: list_diff(&a.worker_keys, &b.worker_keys),
            obj_keys: list_diff(&a.obj_keys, &b.obj_keys),
        }
    }
    /// Apply in place. Infallible: a delta is computed in full before anything is applied.
    pub fn apply(&self, c: &mut CoreState) {
        self.sys.apply(&mut c.st);
        map_apply(&mut c.defs, &self.defs);
        map_apply(&mut c.hist, &self.hist);
        map_apply(&mut c.published, &self.published);
        map_apply(&mut c.env, &self.env);
        map_apply(&mut c.ucaps, &self.ucaps);
        map_apply(&mut c.workers, &self.workers);
        map_apply(&mut c.assign, &self.assign);
        if let Some(e) = self.epoch {
            c.epoch = e;
        }
        list_apply(&mut c.grants, &self.grants);
        map_apply(&mut c.objects, &self.objects);
        list_apply(&mut c.holders, &self.holders);
        list_apply(&mut c.def_keys, &self.def_keys);
        list_apply(&mut c.ucap_keys, &self.ucap_keys);
        list_apply(&mut c.worker_keys, &self.worker_keys);
        list_apply(&mut c.obj_keys, &self.obj_keys);
    }
    /// The number of entries the delta writes (a measure of its size).
    pub fn writes(&self) -> usize {
        let l = |o: bool| o as usize;
        self.sys.node.len() + self.sys.ctr.len() + self.sys.intent.len() + l(self.sys.execs.is_some()) + l(self.sys.ev_n.is_some())
            + l(self.sys.grants.is_some()) + l(self.sys.fin.is_some()) + l(self.sys.users.is_some()) + self.defs.len() + self.hist.len()
            + self.published.len() + self.env.len() + self.ucaps.len() + self.workers.len() + self.assign.len()
            + l(self.epoch.is_some()) + l(self.grants.is_some()) + self.objects.len() + l(self.holders.is_some())
            + l(self.def_keys.is_some()) + l(self.ucap_keys.is_some()) + l(self.worker_keys.is_some()) + l(self.obj_keys.is_some())
    }
}
