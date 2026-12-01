//! The system state Σ and its operations, ported one-to-one from `formal/lean/Entelia/Model/{Types,Ops,Semantics}.lean`,
//! `Agent.lean` (`applyReq`, `holderOf`) and the kernel oracle's guarded protocol steps
//! (`reference/runtime/kernel/KernelLib.lean`). Every function names its Lean counterpart. The ghost record `res` of the
//! model is a proof device and is not kept.

use crate::types::*;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Sys {
    pub node: BTreeMap<Principal, Node>,
    pub execs: Vec<ExecId>,
    pub ctr: BTreeMap<Principal, u64>,
    pub ev_n: u64,
    pub grants: Vec<(Principal, Principal, Right)>,
    pub fin: Vec<IxId>,
    pub intent: BTreeMap<ExecId, Option<Value>>,
}

/// `compEv`
pub fn comp_ev(u: &IxId, o: Outcome, s: &Principal, body: Option<Value>) -> Event {
    Event { id: EvId::Comp(u.clone()), kind: Kind::Completion(o), sender: s.clone(), about: Some(u.clone()), r#ref: None, body }
}

/// `Box.take`: the inbox without event `e` (by identity)
pub fn take(b: &BoxV, e: &Event) -> Vec<Event> {
    b.inbox.iter().filter(|x| x.id != e.id).cloned().collect()
}

fn erase(v: &[IxId], u: &IxId) -> Vec<IxId> {
    let mut out = v.to_vec();
    if let Some(i) = out.iter().position(|x| x == u) {
        out.remove(i);
    }
    out
}

impl Sys {
    // ------------------------------------------------------------------ Ops.lean
    pub fn bx(&self, p: &Principal) -> Option<&BoxV> {
        self.node.get(p).map(|n| &n.bx)
    }
    pub fn xi(&self, x: &ExecId) -> Option<XInfo> {
        self.node.get(&Principal::Exec(x.clone())).and_then(|n| n.x)
    }
    pub fn ctr_of(&self, p: &Principal) -> u64 {
        *self.ctr.get(p).unwrap_or(&0)
    }
    /// `modBox`
    pub fn mod_box(&mut self, p: &Principal, f: impl FnOnce(&mut BoxV)) {
        if let Some(nd) = self.node.get_mut(p) {
            f(&mut nd.bx);
        }
    }
    /// `fresh`
    pub fn fresh(&self, p: &Principal) -> IxId {
        IxId { owner: p.clone(), n: self.ctr_of(p) }
    }
    /// `tick`
    pub fn tick(&mut self, p: &Principal) {
        let n = self.ctr_of(p) + 1;
        self.ctr.insert(p.clone(), n);
    }
    /// `markFin`
    pub fn mark_fin(&mut self, u: IxId) {
        self.fin.push(u);
    }
    /// `receives`
    pub fn receives(&self, p: &Principal) -> bool {
        match self.node.get(p) {
            Some(nd) => match nd.x {
                Some(i) => !i.life.is_ended(),
                None => true,
            },
            None => false,
        }
    }
    /// `active`
    pub fn active(&self, p: &Principal) -> bool {
        match self.node.get(p) {
            Some(nd) => match nd.x {
                Some(i) => i.life == Life::Active,
                None => true,
            },
            None => false,
        }
    }
    /// `computing`
    pub fn computing(&self, p: &Principal) -> bool {
        match self.node.get(p) {
            Some(nd) => match nd.x {
                Some(i) => matches!(i.life, Life::Active | Life::Ending(_)),
                None => true,
            },
            None => false,
        }
    }
    /// `enq`
    pub fn enq(&mut self, t: &Principal, e: Event) {
        self.mod_box(t, |b| b.inbox.push(e));
    }
    /// `addOut`
    pub fn add_out(&mut self, p: &Principal, u: IxId, s: EStat) {
        self.mod_box(p, |b| b.pout.push((u, s)));
    }
    /// `liveAt`
    pub fn live_at(&self, p: &Principal, u: &IxId) -> bool {
        self.bx(p).map(|b| b.pout.iter().any(|x| &x.0 == u && x.1.is_live())).unwrap_or(false)
    }
    /// `can`
    pub fn can(&self, p: &Principal, t: &Principal, r: Right) -> bool {
        let by_parent = match t {
            Principal::Exec(e) => &e.parent() == p && self.live_at(p, &e.creation()),
            Principal::User(_) => false,
        };
        by_parent || self.grants.contains(&(p.clone(), t.clone(), r))
    }
    /// `msgEv`
    pub fn msg_ev(&self, k: Kind, s: &Principal, about: Option<IxId>, r: Option<IxId>, body: Option<Value>) -> Event {
        Event { id: EvId::Msg(self.ev_n), kind: k, sender: s.clone(), about, r#ref: r, body }
    }
    /// `complete`
    pub fn complete(&mut self, u: &IxId, o: Outcome, s: &Principal, body: Option<Value>) {
        if self.receives(&u.owner) {
            let ev = comp_ev(u, o, s, body);
            self.enq(&u.owner.clone(), ev);
        } else {
            self.mark_fin(u.clone());
        }
    }
    /// `inSub`
    pub fn in_sub(&self, b: &ExecId, e: &ExecId) -> bool {
        e.user == b.user && e.path.starts_with(&b.path) && self.xi(e).map(|i| !i.life.is_ended()).unwrap_or(false)
    }
    /// `sub`
    pub fn sub(&self, b: &ExecId) -> Vec<ExecId> {
        self.execs.iter().filter(|e| self.in_sub(b, e)).cloned().collect()
    }
    /// `heldBy`
    pub fn held_by(nd: &Node, e: &ExecId) -> Vec<IxId> {
        let mut out = Vec::new();
        if nd.x.map(|i| i.holds_own).unwrap_or(false) {
            out.push(e.creation());
        }
        out.extend(nd.bx.pin.iter().cloned());
        out.extend(nd.bx.inbox.iter().filter_map(|ev| ev.r#ref.clone()));
        out
    }
    /// `heldSub`
    pub fn held_sub(&self, b: &ExecId) -> Vec<IxId> {
        self.sub(b).iter().flat_map(|e| match self.node.get(&Principal::Exec(e.clone())) {
            Some(nd) => Sys::held_by(nd, e),
            None => vec![],
        }).collect()
    }
    /// `outSub`
    pub fn out_sub(&self, b: &ExecId) -> Vec<IxId> {
        self.sub(b).iter().flat_map(|e| match self.node.get(&Principal::Exec(e.clone())) {
            Some(nd) => nd.bx.pout.iter().map(|x| x.0.clone()).collect(),
            None => vec![],
        }).collect()
    }
    /// `fixBox`
    fn fix_box(&self, b: &ExecId, o: Outcome, vb: &Option<Value>, bx: &BoxV, out: &[IxId], held: &[IxId]) -> BoxV {
        let mut inbox: Vec<Event> = bx.inbox.iter().map(|e| {
            if e.r#ref.as_ref().map(|u| out.contains(u)).unwrap_or(false) {
                Event { r#ref: None, ..e.clone() }
            } else {
                e.clone()
            }
        }).collect();
        for (u, s) in bx.pout.iter() {
            if s.is_live() && held.contains(u) {
                let is_root = *u == b.creation();
                let oc = if is_root { o } else { Outcome::Cancelled };
                let v = if is_root { vb.clone() } else { None };
                inbox.push(comp_ev(u, oc, &Principal::Exec(b.clone()), v));
            }
        }
        BoxV { inbox, pin: bx.pin.iter().filter(|u| !out.contains(u)).cloned().collect(), pout: bx.pout.clone() }
    }
    /// `closeSubtree` (with `closeNode`)
    pub fn close_subtree(&self, b: &ExecId, o: Outcome, vb: Option<Value>) -> Sys {
        let out = self.out_sub(b);
        let held = self.held_sub(b);
        let mut next = self.clone();
        for (p, nd) in self.node.iter() {
            let nd2 = match (p, nd.x) {
                (Principal::Exec(x), Some(i)) if self.in_sub(b, x) => Node {
                    bx: BoxV::default(),
                    x: Some(XInfo { life: Life::Ended(if x == b { o } else { Outcome::Cancelled }), holds_own: false, ..i }),
                },
                _ => Node { bx: self.fix_box(b, o, &vb, &nd.bx, &out, &held), x: nd.x },
            };
            next.node.insert(p.clone(), nd2);
        }
        next.fin.extend(out);
        next
    }

    // ------------------------------------------------------------------ Semantics.lean
    /// `doSpawn`
    pub fn do_spawn(&self, p: &Principal, k: XKind, a: Option<Value>) -> Sys {
        let u = self.fresh(p);
        let c = p.child(u.n);
        let mut s = self.clone();
        s.add_out(p, u, EStat::Live(None));
        s.tick(p);
        s.node.insert(Principal::Exec(c.clone()), Node { bx: BoxV::default(), x: Some(XInfo { kind: k, life: Life::Active, holds_own: true }) });
        s.execs.push(c.clone());
        s.grants.push((Principal::Exec(c.clone()), p.clone(), Right::Msg));
        s.intent.insert(c, a);
        s
    }
    /// `doAsk`
    pub fn do_ask(&self, p: &Principal, t: &Principal, body: Option<Value>) -> Sys {
        let u = self.fresh(p);
        let ev = self.msg_ev(Kind::Message, p, None, Some(u.clone()), body);
        let mut s = self.clone();
        s.add_out(p, u, EStat::Live(None));
        s.enq(t, ev);
        s.ev_n += 1;
        s.tick(p);
        s
    }
    /// `doFail`
    pub fn do_fail(&self, p: &Principal) -> Sys {
        let u = self.fresh(p);
        let mut s = self.clone();
        s.add_out(p, u, EStat::Ready(Outcome::Failed, None));
        s.tick(p);
        s
    }
    /// `doSend`
    pub fn do_send(&self, p: &Principal, t: &Principal, k: Kind, body: Option<Value>) -> Sys {
        let u = self.fresh(p);
        let ev = self.msg_ev(k, p, None, None, body);
        let mut s = self.clone();
        s.enq(t, ev);
        s.ev_n += 1;
        s.tick(p);
        s.mark_fin(u);
        s
    }
    /// `doGrant`
    pub fn do_grant(&self, p: &Principal, q: &Principal, t: &Principal, r: Right) -> Sys {
        let u = self.fresh(p);
        let mut s = self.clone();
        s.grants.push((q.clone(), t.clone(), r));
        s.tick(p);
        s.mark_fin(u);
        s
    }
    /// `doForward`
    pub fn do_forward(&self, p: &Principal, u: &IxId, t: &Principal) -> Sys {
        let v = self.fresh(p);
        let ev = self.msg_ev(Kind::Message, p, None, Some(u.clone()), None);
        let mut s = self.clone();
        s.mod_box(p, |b| b.pin = erase(&b.pin, u));
        s.enq(t, ev);
        s.ev_n += 1;
        s.tick(p);
        s.mark_fin(v);
        s
    }
    /// `doForwardQ`
    pub fn do_forward_q(&self, p: &Principal, e: &Event, t: &Principal) -> Sys {
        let v = self.fresh(p);
        let ev = self.msg_ev(Kind::Message, p, None, e.r#ref.clone(), e.body.clone());
        let mut s = self.clone();
        s.mod_box(p, |b| b.inbox = take(b, e));
        s.enq(t, ev);
        s.ev_n += 1;
        s.tick(p);
        s.mark_fin(v);
        s
    }
    /// `doResolve`
    pub fn do_resolve(&self, p: &Principal, u: &IxId, o: Outcome, body: Option<Value>) -> Sys {
        let w = self.fresh(p);
        let mut s = self.clone();
        s.mod_box(p, |b| b.pin = erase(&b.pin, u));
        s.complete(u, o, p, body);
        s.tick(p);
        s.mark_fin(w);
        s
    }
    /// `doResolveQ`
    pub fn do_resolve_q(&self, p: &Principal, e: &Event, u: &IxId, o: Outcome) -> Sys {
        let w = self.fresh(p);
        let mut s = self.clone();
        s.mod_box(p, |b| b.inbox = take(b, e));
        s.complete(u, o, p, None);
        s.tick(p);
        s.mark_fin(w);
        s
    }
    /// `doWithdraw` (M21)
    pub fn do_withdraw(&self, p: &Principal, q: &Principal, u: &IxId) -> Sys {
        let w = self.fresh(p);
        let mut s = self.clone();
        s.mod_box(q, |b| b.pin = erase(&b.pin, u));
        s.complete(u, Outcome::Cancelled, p, None);
        s.tick(p);
        s.mark_fin(w);
        s
    }
    /// `doWithdrawQ` (M21): the EventRef is stripped from the queued event, which stays
    pub fn do_withdraw_q(&self, p: &Principal, q: &Principal, u: &IxId) -> Sys {
        let w = self.fresh(p);
        let mut s = self.clone();
        s.mod_box(q, |b| {
            for e in b.inbox.iter_mut() {
                if e.r#ref.as_ref() == Some(u) {
                    e.r#ref = None;
                }
            }
        });
        s.complete(u, Outcome::Cancelled, p, None);
        s.tick(p);
        s.mark_fin(w);
        s
    }
    /// `doEmit`
    pub fn do_emit(&self, p: &Principal, u: &IxId, body: Option<Value>) -> Sys {
        let w = self.fresh(p);
        let ev = self.msg_ev(Kind::Observation, p, Some(u.clone()), None, body);
        let mut s = self.clone();
        s.enq(&u.owner.clone(), ev);
        s.ev_n += 1;
        s.tick(p);
        s.mark_fin(w);
        s
    }
    /// `doAdmit`
    pub fn do_admit(&self, p: &Principal, e: &Event) -> Sys {
        let mut s = self.clone();
        s.mod_box(p, |b| {
            b.inbox = take(b, e);
            if let Some(u) = &e.r#ref {
                b.pin.push(u.clone());
            }
        });
        s
    }
    /// `doIgnore`
    pub fn do_ignore(&self, p: &Principal, e: &Event) -> Sys {
        let mut s = self.clone();
        s.mod_box(p, |b| b.inbox = take(b, e));
        s
    }
    /// `doReflect`
    pub fn do_reflect(&self, p: &Principal, e: &Event, u: &IxId, o: Outcome) -> Sys {
        let mut s = self.clone();
        s.mod_box(p, |b| {
            b.inbox = take(b, e);
            for x in b.pout.iter_mut() {
                if &x.0 == u {
                    x.1 = EStat::Ready(o, e.body.clone());
                }
            }
        });
        s
    }
    /// `doObserve`
    pub fn do_observe(&self, p: &Principal, e: &Event, u: &IxId) -> Sys {
        let mut s = self.clone();
        s.mod_box(p, |b| {
            b.inbox = take(b, e);
            for x in b.pout.iter_mut() {
                if &x.0 == u {
                    x.1 = EStat::Live(e.body.clone());
                }
            }
        });
        s
    }
    /// `doConsume`
    pub fn do_consume(&self, p: &Principal, u: &IxId) -> Sys {
        let mut s = self.clone();
        s.mod_box(p, |b| b.pout.retain(|x| &x.0 != u));
        s.mark_fin(u.clone());
        s
    }
    /// `doControl`
    pub fn do_control(&self, x: &ExecId, nd: &Node, i: XInfo, e: &Event, l: Life) -> Sys {
        let mut s = self.clone();
        s.node.insert(Principal::Exec(x.clone()), Node { bx: BoxV { inbox: take(&nd.bx, e), ..nd.bx.clone() }, x: Some(XInfo { life: l, ..i }) });
        s
    }
    /// `doBeginEnd`
    pub fn do_begin_end(&self, x: &ExecId, nd: &Node, i: XInfo, o: Outcome) -> Sys {
        let mut s = self.clone();
        s.node.insert(Principal::Exec(x.clone()), Node { bx: nd.bx.clone(), x: Some(XInfo { life: Life::Ending(o), ..i }) });
        s
    }
    /// `doFinish` (M1: the creation ref completes with the end value)
    pub fn do_finish(&self, x: &ExecId, i: XInfo, o: Outcome, v: Option<Value>) -> Sys {
        let mut s = self.clone();
        s.node.insert(Principal::Exec(x.clone()), Node { bx: BoxV::default(), x: Some(XInfo { life: Life::Ended(o), holds_own: false, ..i }) });
        s.complete(&x.creation(), o, &Principal::Exec(x.clone()), v);
        s
    }

    // ------------------------------------------------------------------ Agent.lean
    /// `ownRef`
    pub fn own_ref(&self, x: &ExecId, u: &IxId) -> bool {
        self.xi(x).map(|i| i.holds_own && &x.creation() == u).unwrap_or(false)
    }
    /// `holderOf` (M21): where `u`'s EventRef is; principals are executions and grant targets
    pub fn holder_of(&self, u: &IxId) -> Option<(Principal, Option<Event>)> {
        let cands = self.execs.iter().map(|e| Principal::Exec(e.clone())).chain(self.grants.iter().map(|g| g.1.clone()));
        for q in cands {
            if let Some(b) = self.bx(&q) {
                if b.pin.contains(u) {
                    return Some((q, None));
                }
                if let Some(e) = b.inbox.iter().find(|e| e.r#ref.as_ref() == Some(u)) {
                    return Some((q, Some(e.clone())));
                }
            }
        }
        None
    }
    fn withdraw(&self, p: &Principal, u: &IxId) -> Option<Sys> {
        match self.holder_of(u)? {
            (q, None) => {
                let b = self.bx(&q)?;
                (self.receives(p) && &u.owner == p && self.receives(&q) && b.pin.contains(u)).then(|| self.do_withdraw(p, &q, u))
            }
            (q, Some(_)) => {
                let b = self.bx(&q)?;
                let e = b.inbox.iter().find(|e| e.r#ref.as_ref() == Some(u))?;
                (self.receives(p) && &u.owner == p && self.receives(&q) && e.kind == Kind::Message).then(|| self.do_withdraw_q(p, &q, u))
            }
        }
    }
    /// `applyReq` for an execution `x`, or `applyReqU` (KernelLib) for a user `p`: exactly the rule's guard, or `None`.
    pub fn apply_req(&self, p: &Principal, r: &Req) -> Option<Sys> {
        let is_exec = matches!(p, Principal::Exec(_));
        match r {
            Req::Ask(t, body) => (self.active(p) && self.can(p, t, Right::Msg))
                .then(|| if self.receives(t) { self.do_ask(p, t, body.clone()) } else { self.do_fail(p) }),
            Req::Spawn(k, a) => self.active(p).then(|| self.do_spawn(p, *k, a.clone())),
            Req::Send(t, k, body, r) => (valid_kr(*k, *r) && self.active(p) && self.can(p, t, *r))
                .then(|| if self.receives(t) { self.do_send(p, t, *k, body.clone()) } else { self.do_fail(p) }),
            Req::Grant(q, t, r) => (self.receives(p) && self.can(p, t, *r)).then(|| self.do_grant(p, q, t, *r)),
            Req::Forward(u, t) => {
                let b = self.bx(p)?;
                (self.receives(p) && b.pin.contains(u) && self.can(p, t, Right::Msg))
                    .then(|| if self.receives(t) { self.do_forward(p, u, t) } else { self.do_fail(p) })
            }
            Req::Resolve(u, o, body) => {
                let b = self.bx(p)?;
                (self.receives(p) && b.pin.contains(u)).then(|| self.do_resolve(p, u, *o, body.clone()))
            }
            Req::Emit(u, body) => {
                let b = self.bx(p)?;
                let own = match p {
                    Principal::Exec(x) => self.own_ref(x, u),
                    Principal::User(_) => false,
                };
                (self.receives(p) && (b.pin.contains(u) || own) && self.receives(&u.owner)).then(|| self.do_emit(p, u, body.clone()))
            }
            Req::Consume(u) => {
                let b = self.bx(p)?;
                (self.computing(p) && b.pout.iter().any(|y| &y.0 == u && !y.1.is_live())).then(|| self.do_consume(p, u))
            }
            Req::Kill(b) => {
                let tb = Principal::Exec(b.clone());
                if self.receives(p) && self.can(p, &tb, Right::Ctl) && self.receives(&tb) {
                    Some(self.close_subtree(b, Outcome::Cancelled, None))
                } else if is_exec && self.receives(p) && self.xi(b).is_some() && !self.receives(&tb) {
                    Some(self.clone()) // M21: KILL of an ended target is a no-op (executions only, as in Lean)
                } else {
                    None
                }
            }
            Req::Withdraw(u) => self.withdraw(p, u),
            Req::BeginEnd(o) => match p {
                Principal::Exec(x) => {
                    let nd = self.node.get(p)?;
                    let i = nd.x?;
                    (i.life == Life::Active).then(|| self.do_begin_end(x, nd, i, *o))
                }
                Principal::User(_) => None,
            },
        }
    }
    /// `applyReqs`: all requests of a batch apply in order, or none
    pub fn apply_reqs(&self, x: &ExecId, rs: &[Req]) -> Option<Sys> {
        let p = Principal::Exec(x.clone());
        let mut s = self.clone();
        for r in rs {
            s = s.apply_req(&p, r)?;
        }
        Some(s)
    }

    // ------------------------------------------------------------------ the engine's protocol steps (KernelLib.lean)
    fn find_ev(&self, p: &Principal, i: &EvId) -> Option<Event> {
        self.bx(p)?.inbox.iter().find(|e| &e.id == i).cloned()
    }
    pub fn join(&self, n: u64) -> Option<Sys> {
        let p = Principal::User(n);
        if self.node.contains_key(&p) {
            return None;
        }
        let mut s = self.clone();
        s.node.insert(p, Node { bx: BoxV::default(), x: None });
        Some(s)
    }
    pub fn reflect(&self, p: &Principal, i: &EvId) -> Option<Sys> {
        let e = self.find_ev(p, i)?;
        match (e.kind, &e.about) {
            (Kind::Completion(o), Some(u)) => (self.receives(p) && self.live_at(p, u)).then(|| self.do_reflect(p, &e, u, o)),
            _ => None,
        }
    }
    pub fn observe(&self, p: &Principal, i: &EvId) -> Option<Sys> {
        let e = self.find_ev(p, i)?;
        match (e.kind, &e.about) {
            (Kind::Observation, Some(u)) => (self.receives(p) && self.live_at(p, u)).then(|| self.do_observe(p, &e, u)),
            _ => None,
        }
    }
    pub fn admit(&self, p: &Principal, i: &EvId) -> Option<Sys> {
        let e = self.find_ev(p, i)?;
        (self.receives(p) && e.kind == Kind::Message).then(|| self.do_admit(p, &e))
    }
    pub fn forward_q(&self, p: &Principal, i: &EvId, t: &Principal) -> Option<Sys> {
        let e = self.find_ev(p, i)?;
        e.r#ref.as_ref()?;
        (self.receives(p) && e.kind == Kind::Message && self.can(p, t, Right::Msg) && self.receives(t)).then(|| self.do_forward_q(p, &e, t))
    }
    pub fn resolve_q(&self, p: &Principal, i: &EvId, o: Outcome) -> Option<Sys> {
        let e = self.find_ev(p, i)?;
        let u = e.r#ref.clone()?;
        (self.receives(p) && e.kind == Kind::Message).then(|| self.do_resolve_q(p, &e, &u, o))
    }
    pub fn ignore(&self, p: &Principal, i: &EvId) -> Option<Sys> {
        let e = self.find_ev(p, i)?;
        let drop = (e.kind == Kind::Message && e.r#ref.is_none())
            || (e.kind == Kind::Observation && e.about.as_ref().map(|u| !self.live_at(p, u)).unwrap_or(true))
            || match (e.kind, p) {
                (Kind::Control(c), Principal::Exec(x)) => self.xi(x).map(|xi| c.apply(xi.life).is_none()).unwrap_or(false),
                _ => false,
            };
        (self.receives(p) && drop).then(|| self.do_ignore(p, &e))
    }
    pub fn control(&self, x: &ExecId, i: &EvId) -> Option<Sys> {
        let nd = self.node.get(&Principal::Exec(x.clone()))?;
        let xi = nd.x?;
        let e = nd.bx.inbox.iter().find(|e| &e.id == i)?.clone();
        match e.kind {
            Kind::Control(c) => c.apply(xi.life).map(|l| self.do_control(x, nd, xi, &e, l)),
            _ => None,
        }
    }
    pub fn finish(&self, x: &ExecId, v: Option<Value>) -> Option<Sys> {
        let nd = self.node.get(&Principal::Exec(x.clone()))?;
        let i = nd.x?;
        match i.life {
            Life::Ending(o) if nd.bx.pout.is_empty() && nd.bx.pin.is_empty() && nd.bx.inbox.iter().all(|e| e.r#ref.is_none()) => {
                Some(self.do_finish(x, i, o, v))
            }
            _ => None,
        }
    }
    pub fn native_end(&self, x: &ExecId, o: Outcome, v: Option<Value>) -> Option<Sys> {
        let i = self.xi(x)?;
        (i.kind == XKind::Native && !i.life.is_ended()).then(|| self.close_subtree(x, o, v))
    }
}
