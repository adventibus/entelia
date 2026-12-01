//! Shared by the differential tests: the oracle processes and the stream generators.
#![allow(dead_code)]

use entelia_kernel::json::*;
use entelia_kernel::types::*;
use serde_json::{json, Value as J};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub struct Oracle {
    child: Child,
    inp: ChildStdin,
    out: BufReader<ChildStdout>,
}

impl Oracle {
    pub fn start(bin: &str) -> Oracle {
        let path = std::env::var(format!("ENTELIA_ORACLE_{}", bin.replace('-', "_").to_uppercase())).unwrap_or_else(|_| {
            format!("{}/../../reference/runtime/kernel/.lake/build/bin/{bin}", env!("CARGO_MANIFEST_DIR"))
        });
        let mut child = Command::new(&path).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()
            .unwrap_or_else(|e| panic!("Lean oracle {path} not runnable ({e}); build it: cd reference/runtime/kernel && lake build"));
        let inp = child.stdin.take().unwrap();
        let out = BufReader::new(child.stdout.take().unwrap());
        Oracle { child, inp, out }
    }
    pub fn send(&mut self, line: &str) -> J {
        writeln!(self.inp, "{line}").unwrap();
        self.inp.flush().unwrap();
        let mut s = String::new();
        self.out.read_line(&mut s).unwrap();
        serde_json::from_str(&s).unwrap_or_else(|e| panic!("oracle reply {s:?}: {e}"))
    }
}

impl Drop for Oracle {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

// ------------------------------------------------------------------ random streams
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    pub fn pick<T: Clone>(&mut self, v: &[T]) -> Option<T> {
        (!v.is_empty()).then(|| v[self.below(v.len())].clone())
    }
}

/// The entities currently in the state: principals, interaction ids, event ids.
pub fn pools(st: &State) -> (Vec<Principal>, Vec<IxId>, Vec<(Principal, EvId)>) {
    let mut ps: Vec<Principal> = st.users.iter().map(|n| Principal::User(*n)).collect();
    ps.extend(st.sys.execs.iter().map(|x| Principal::Exec(x.clone())));
    let mut ixs = vec![];
    let mut evs = vec![];
    for p in &ps {
        if let Some(b) = st.sys.bx(p) {
            ixs.extend(b.pin.iter().cloned());
            ixs.extend(b.pout.iter().map(|x| x.0.clone()));
            for e in &b.inbox {
                evs.push((p.clone(), e.id.clone()));
                ixs.extend(e.r#ref.iter().cloned());
                ixs.extend(e.about.iter().cloned());
            }
        }
    }
    for x in &st.sys.execs {
        ixs.push(x.creation());
    }
    (ps, ixs, evs)
}

pub fn outcome(r: &mut Rng) -> J {
    j_outcome([Outcome::Ok, Outcome::Failed, Outcome::Cancelled, Outcome::Rejected][r.below(4)])
}
pub fn body(r: &mut Rng) -> J {
    if r.below(3) == 0 { J::Null } else { J::from(format!("{{\"v\":{}}}", r.below(100))) }
}

pub fn req(r: &mut Rng, ps: &[Principal], ixs: &[IxId]) -> J {
    let p = |r: &mut Rng| j_principal(&r.pick(ps).unwrap_or(Principal::User(9)));
    let u = |r: &mut Rng| j_ix(&r.pick(ixs).unwrap_or(IxId { owner: Principal::User(1), n: 0 }));
    match r.below(12) {
        0 | 1 => json!({"op":"ask","to":p(r),"body":body(r)}),
        2 => json!({"op":"spawn","kind": if r.below(3)==0 {"native"} else {"agent"},"intent":body(r)}),
        3 => if r.below(2) == 0 { json!({"op":"send","to":p(r),"body":body(r)}) }
             else { json!({"op":"send","to":p(r),"control":(["stop","cont","term"][r.below(3)])}) },
        4 => json!({"op":"grant","holder":p(r),"to":p(r),"right": if r.below(2)==0 {"msg"} else {"ctl"}}),
        5 => json!({"op":"forward","ref":u(r),"to":p(r)}),
        6 => json!({"op":"resolve","ref":u(r),"outcome":outcome(r),"value":body(r)}),
        7 => json!({"op":"emit","ref":u(r),"body":body(r)}),
        8 => json!({"op":"consume","ref":u(r)}),
        9 => match r.pick(ps) {
            Some(Principal::Exec(x)) => json!({"op":"kill","exec":{"user":x.user,"path":x.path}}),
            _ => json!({"op":"kill","exec":{"user":1,"path":[0]}}),
        },
        10 => json!({"op":"withdraw","ref":u(r)}),
        _ => json!({"op":"beginEnd","outcome":outcome(r)}),
    }
}

pub fn held_req(r: &mut Rng, st: &State, a: &Principal, ps: &[Principal], ixs: &[IxId]) -> J {
    let Some(b) = st.sys.bx(a) else { return req(r, ps, ixs) };
    let mut targets: Vec<Principal> = st.sys.grants.iter().filter(|g| &g.0 == a).map(|g| g.1.clone()).collect();
    targets.extend(st.sys.execs.iter().filter(|x| &x.parent() == a).map(|x| Principal::Exec(x.clone())));
    let t = |r: &mut Rng| j_principal(&r.pick(&targets).unwrap_or(Principal::User(1)));
    let pin = |r: &mut Rng| r.pick(&b.pin).map(|u| j_ix(&u));
    let mine: Vec<IxId> = ixs.iter().filter(|u| &u.owner == a).cloned().collect();
    let ready: Vec<IxId> = b.pout.iter().filter(|x| !x.1.is_live()).map(|x| x.0.clone()).collect();
    let own = match a { Principal::Exec(x) => Some(x.creation()), _ => None };
    let o = match r.below(9) {
        0 => pin(r).map(|u| json!({"op":"forward","ref":u,"to":t(r)})),
        1 => pin(r).map(|u| json!({"op":"resolve","ref":u,"outcome":outcome(r),"value":body(r)})),
        2 => pin(r).or(own.as_ref().map(j_ix)).map(|u| json!({"op":"emit","ref":u,"body":body(r)})),
        3 => r.pick(&ready).map(|u| json!({"op":"consume","ref":j_ix(&u)})),
        4 => r.pick(&mine).map(|u| json!({"op":"withdraw","ref":j_ix(&u)})),
        5 => Some(json!({"op":"ask","to":t(r),"body":body(r)})),
        6 => Some(json!({"op":"send","to":t(r),"body":body(r)})),
        7 => match r.pick(&targets) {
            Some(Principal::Exec(x)) => Some(json!({"op":"kill","exec":{"user":x.user,"path":x.path}})),
            _ => None,
        },
        _ => Some(json!({"op":"grant","holder":j_principal(&r.pick(ps).unwrap()),"to":t(r),"right":"msg"})),
    };
    o.unwrap_or_else(|| req(r, ps, ixs))
}

pub fn exec_of(r: &mut Rng, ps: &[Principal]) -> J {
    let xs: Vec<&ExecId> = ps.iter().filter_map(|p| match p { Principal::Exec(x) => Some(x), _ => None }).collect();
    match r.pick(&xs) {
        Some(x) => json!({"user":x.user,"path":x.path}),
        None => json!({"user":1,"path":[0]}),
    }
}

pub fn command(r: &mut Rng, st: &State) -> J {
    let (ps, ixs, evs) = pools(st);
    let at_ev = |r: &mut Rng| match r.pick(&evs) {
        Some((p, e)) => (j_principal(&p), j_evid(&e)),
        None => (json!({"user":1}), json!({"msg":0})),
    };
    let actor = |r: &mut Rng| j_principal(&r.pick(&ps).unwrap_or(Principal::User(1)));
    match r.below(20) {
        0 => json!({"cmd":"join","user": r.below(3) + 1}),
        1..=3 => json!({"cmd":"req","actor":actor(r),"req":req(r, &ps, &ixs)}),
        4..=6 => {
            // actor-aware: a request built from what the actor holds, so guards are mostly enabled
            let a = r.pick(&ps).unwrap_or(Principal::User(1));
            json!({"cmd":"req","actor":j_principal(&a),"req":held_req(r, st, &a, &ps, &ixs)})
        }
        7 => {
            let n = 1 + r.below(3);
            let reqs: Vec<J> = (0..n).map(|_| req(r, &ps, &ixs)).collect();
            json!({"cmd":"batch","exec":exec_of(r, &ps),"reqs":reqs})
        }
        8 | 9 => { let (a, e) = at_ev(r); json!({"cmd":"reflect","at":a,"event":e}) }
        10 => { let (a, e) = at_ev(r); json!({"cmd":"observe","at":a,"event":e}) }
        11 | 12 => { let (a, e) = at_ev(r); json!({"cmd":"admit","at":a,"event":e}) }
        13 => { let (a, e) = at_ev(r); json!({"cmd":"forwardQ","at":a,"event":e,"to":actor(r)}) }
        14 => { let (a, e) = at_ev(r); json!({"cmd":"resolveQ","at":a,"event":e,"outcome":outcome(r)}) }
        15 => { let (a, e) = at_ev(r); json!({"cmd":"ignore","at":a,"event":e}) }
        16 => { let (_, e) = at_ev(r); json!({"cmd":"control","exec":exec_of(r, &ps),"event":e}) }
        17 => json!({"cmd":"finish","exec":exec_of(r, &ps),"value":body(r)}),
        18 => json!({"cmd":"nativeEnd","exec":exec_of(r, &ps),"outcome":outcome(r),"value":body(r)}),
        _ => json!({"cmd":(["dump","bogus"][r.below(2)])}),
    }
}

