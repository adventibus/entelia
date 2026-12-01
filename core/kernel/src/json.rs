//! The kernel protocol: JSON lines, encoded and decoded exactly as the Lean oracle
//! (`reference/runtime/kernel/Main.lean`), so the two binaries can be compared reply by reply.

use crate::sys::Sys;
use crate::types::*;
use serde_json::{json, Map, Value as J};

type R<T> = Result<T, String>;

// ------------------------------------------------------------------ encoding
pub fn j_principal(p: &Principal) -> J {
    match p {
        Principal::User(n) => json!({ "user": n }),
        Principal::Exec(e) => json!({ "exec": { "user": e.user, "path": e.path } }),
    }
}
pub fn j_ix(u: &IxId) -> J {
    json!({ "owner": j_principal(&u.owner), "n": u.n })
}
pub fn j_outcome(o: Outcome) -> J {
    J::from(match o {
        Outcome::Ok => "ok",
        Outcome::Failed => "failed",
        Outcome::Cancelled => "cancelled",
        Outcome::Rejected => "rejected",
    })
}
pub fn j_evid(i: &EvId) -> J {
    match i {
        EvId::Msg(n) => json!({ "msg": n }),
        EvId::Comp(u) => json!({ "comp": j_ix(u) }),
    }
}
pub fn j_kind(k: Kind) -> J {
    match k {
        Kind::Message => J::from("message"),
        Kind::Observation => J::from("observation"),
        Kind::Completion(o) => json!({ "completion": j_outcome(o) }),
        Kind::Control(c) => json!({ "control": match c { Control::Stop => "stop", Control::Cont => "cont", Control::Term => "term" } }),
    }
}
fn j_opt<T>(f: impl Fn(&T) -> J, o: &Option<T>) -> J {
    o.as_ref().map(f).unwrap_or(J::Null)
}
fn j_val(v: &Value) -> J {
    J::from(v.as_str())
}
fn j_event(e: &Event) -> J {
    json!({ "id": j_evid(&e.id), "kind": j_kind(e.kind), "sender": j_principal(&e.sender),
            "about": j_opt(j_ix, &e.about), "ref": j_opt(j_ix, &e.r#ref), "body": j_opt(j_val, &e.body) })
}
fn j_life(l: Life) -> J {
    match l {
        Life::Active => J::from("active"),
        Life::Stopped => J::from("stopped"),
        Life::Ending(o) => json!({ "ending": j_outcome(o) }),
        Life::Ended(o) => json!({ "ended": j_outcome(o) }),
    }
}
fn j_estat(s: &EStat) -> J {
    match s {
        EStat::Live(d) => json!({ "live": j_opt(j_val, d) }),
        EStat::Ready(o, v) => json!({ "ready": { "outcome": j_outcome(*o), "value": j_opt(j_val, v) } }),
    }
}
fn j_right(r: Right) -> J {
    J::from(match r {
        Right::Msg => "msg",
        Right::Ctl => "ctl",
    })
}

// ------------------------------------------------------------------ decoding
fn get<'a>(j: &'a J, k: &str) -> R<&'a J> {
    j.as_object().ok_or_else(|| "object expected".to_string())?.get(k).ok_or_else(|| format!("property not found: {k}"))
}
fn nat(j: &J) -> R<u64> {
    j.as_u64().ok_or_else(|| "Natural number expected".to_string())
}
fn g_nat(j: &J, k: &str) -> R<u64> {
    nat(get(j, k)?)
}
fn g_str(j: &J, k: &str) -> R<String> {
    get(j, k)?.as_str().map(str::to_string).ok_or_else(|| "String expected".to_string())
}
fn path(j: &J) -> R<Vec<u64>> {
    get(j, "path")?.as_array().ok_or_else(|| "array expected".to_string())?.iter().map(nat).collect()
}
pub fn d_exec(j: &J) -> R<ExecId> {
    let p = path(j)?;
    Ok(ExecId { user: g_nat(j, "user")?, path: p })
}
pub fn d_principal(j: &J) -> R<Principal> {
    match get(j, "user") {
        Ok(u) => Ok(Principal::User(nat(u)?)),
        Err(_) => Ok(Principal::Exec(d_exec(get(j, "exec")?)?)),
    }
}
pub fn d_ix(j: &J) -> R<IxId> {
    Ok(IxId { owner: d_principal(get(j, "owner")?)?, n: g_nat(j, "n")? })
}
pub fn d_outcome(s: &str) -> R<Outcome> {
    match s {
        "ok" => Ok(Outcome::Ok),
        "failed" => Ok(Outcome::Failed),
        "cancelled" => Ok(Outcome::Cancelled),
        "rejected" => Ok(Outcome::Rejected),
        _ => Err(format!("outcome {s}")),
    }
}
fn d_evid(j: &J) -> R<EvId> {
    match get(j, "msg") {
        Ok(n) => Ok(EvId::Msg(nat(n)?)),
        Err(_) => Ok(EvId::Comp(d_ix(get(j, "comp")?)?)),
    }
}
fn d_body(j: &J, k: &str) -> Option<Value> {
    j.as_object().and_then(|o| o.get(k)).and_then(|v| v.as_str()).map(str::to_string)
}
fn d_control(s: &str) -> R<Control> {
    match s {
        "stop" => Ok(Control::Stop),
        "cont" => Ok(Control::Cont),
        "term" => Ok(Control::Term),
        _ => Err(format!("control {s}")),
    }
}
pub fn d_req(j: &J) -> R<Req> {
    let op = g_str(j, "op")?;
    Ok(match op.as_str() {
        "ask" => Req::Ask(d_principal(get(j, "to")?)?, d_body(j, "body")),
        "spawn" => {
            let k = match g_str(j, "kind")?.as_str() {
                "native" => XKind::Native,
                "agent" => XKind::Agent,
                s => return Err(format!("kind {s}")),
            };
            Req::Spawn(k, d_body(j, "intent"))
        }
        "send" => {
            let to = d_principal(get(j, "to")?)?;
            match get(j, "control").ok().and_then(|c| c.as_str()) {
                Some(c) => Req::Send(to, Kind::Control(d_control(c)?), None, Right::Ctl),
                None => Req::Send(to, Kind::Message, d_body(j, "body"), Right::Msg),
            }
        }
        "grant" => {
            let r = match g_str(j, "right")?.as_str() {
                "msg" => Right::Msg,
                "ctl" => Right::Ctl,
                s => return Err(format!("right {s}")),
            };
            Req::Grant(d_principal(get(j, "holder")?)?, d_principal(get(j, "to")?)?, r)
        }
        "forward" => Req::Forward(d_ix(get(j, "ref")?)?, d_principal(get(j, "to")?)?),
        "resolve" => Req::Resolve(d_ix(get(j, "ref")?)?, d_outcome(&g_str(j, "outcome")?)?, d_body(j, "value")),
        "emit" => Req::Emit(d_ix(get(j, "ref")?)?, d_body(j, "body")),
        "consume" => Req::Consume(d_ix(get(j, "ref")?)?),
        "kill" => Req::Kill(d_exec(get(j, "exec")?)?),
        "withdraw" => Req::Withdraw(d_ix(get(j, "ref")?)?),
        "beginEnd" => Req::BeginEnd(d_outcome(&g_str(j, "outcome")?)?),
        s => return Err(format!("unknown request {s}")),
    })
}

// ------------------------------------------------------------------ commands
/// A decoded kernel command. Decoding never touches the state; `reduce` is the pure transition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cmd {
    Join(u64),
    Req(Principal, Req),
    Batch(ExecId, Vec<Req>),
    Reflect(Principal, EvId),
    Observe(Principal, EvId),
    Admit(Principal, EvId),
    ForwardQ(Principal, EvId, Principal),
    ResolveQ(Principal, EvId, Outcome),
    Ignore(Principal, EvId),
    Control(ExecId, EvId),
    Finish(ExecId, Option<Value>),
    NativeEnd(ExecId, Outcome, Option<Value>),
    Dump,
}

impl Cmd {
    pub fn name(&self) -> &'static str {
        match self {
            Cmd::Join(_) => "join",
            Cmd::Req(..) => "req",
            Cmd::Batch(..) => "batch",
            Cmd::Reflect(..) => "reflect",
            Cmd::Observe(..) => "observe",
            Cmd::Admit(..) => "admit",
            Cmd::ForwardQ(..) => "forwardQ",
            Cmd::ResolveQ(..) => "resolveQ",
            Cmd::Ignore(..) => "ignore",
            Cmd::Control(..) => "control",
            Cmd::Finish(..) => "finish",
            Cmd::NativeEnd(..) => "nativeEnd",
            Cmd::Dump => "dump",
        }
    }
}

pub fn d_cmd(j: &J) -> R<Cmd> {
    let cmd = g_str(j, "cmd")?;
    let at = || d_principal(get(j, "at")?);
    let ev = || d_evid(get(j, "event")?);
    Ok(match cmd.as_str() {
        "join" => Cmd::Join(g_nat(j, "user")?),
        "req" => Cmd::Req(d_principal(get(j, "actor")?)?, d_req(get(j, "req")?)?),
        "batch" => {
            let x = d_exec(get(j, "exec")?)?;
            let rs = get(j, "reqs")?.as_array().ok_or_else(|| "array expected".to_string())?.iter().map(d_req).collect::<R<_>>()?;
            Cmd::Batch(x, rs)
        }
        "reflect" => Cmd::Reflect(at()?, ev()?),
        "observe" => Cmd::Observe(at()?, ev()?),
        "admit" => Cmd::Admit(at()?, ev()?),
        "forwardQ" => Cmd::ForwardQ(at()?, ev()?, d_principal(get(j, "to")?)?),
        "resolveQ" => Cmd::ResolveQ(at()?, ev()?, d_outcome(&g_str(j, "outcome")?)?),
        "ignore" => Cmd::Ignore(at()?, ev()?),
        "control" => Cmd::Control(d_exec(get(j, "exec")?)?, ev()?),
        "finish" => Cmd::Finish(d_exec(get(j, "exec")?)?, d_body(j, "value")),
        "nativeEnd" => Cmd::NativeEnd(d_exec(get(j, "exec")?)?, d_outcome(&g_str(j, "outcome")?)?, d_body(j, "value")),
        "dump" => Cmd::Dump,
        s => return Err(format!("unknown command {s}")),
    })
}

/// The kernel's logical state: Σ plus the joined users, in join order (as the oracle).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct State {
    pub sys: Sys,
    pub users: Vec<u64>,
}

/// The pure reducer: the successor state, or `None` when the command's rule guard fails (a refusal).
/// `Dump` is read-only and returns the state unchanged.
pub fn reduce(st: &State, c: &Cmd) -> Option<State> {
    let s = &st.sys;
    let next = match c {
        Cmd::Join(n) => {
            let sys = s.join(*n)?;
            let mut users = st.users.clone();
            users.push(*n);
            return Some(State { sys, users });
        }
        Cmd::Req(p, r) => s.apply_req(p, r),
        Cmd::Batch(x, rs) => s.apply_reqs(x, rs),
        Cmd::Reflect(p, i) => s.reflect(p, i),
        Cmd::Observe(p, i) => s.observe(p, i),
        Cmd::Admit(p, i) => s.admit(p, i),
        Cmd::ForwardQ(p, i, t) => s.forward_q(p, i, t),
        Cmd::ResolveQ(p, i, o) => s.resolve_q(p, i, *o),
        Cmd::Ignore(p, i) => s.ignore(p, i),
        Cmd::Control(x, i) => s.control(x, i),
        Cmd::Finish(x, v) => s.finish(x, v.clone()),
        Cmd::NativeEnd(x, o, v) => s.native_end(x, *o, v.clone()),
        Cmd::Dump => Some(s.clone()),
    }?;
    Some(State { sys: next, users: st.users.clone() })
}

// ------------------------------------------------------------------ views
fn box_json(s: &Sys, p: &Principal) -> J {
    match s.bx(p) {
        Some(b) => json!({
            "inbox": b.inbox.iter().map(j_event).collect::<Vec<_>>(),
            "pin": b.pin.iter().map(j_ix).collect::<Vec<_>>(),
            "pout": b.pout.iter().map(|x| json!([j_ix(&x.0), j_estat(&x.1)])).collect::<Vec<_>>(),
        }),
        None => J::Null,
    }
}
fn exec_json(s: &Sys, x: &ExecId) -> J {
    let Some(i) = s.xi(x) else { return J::Null };
    let p = Principal::Exec(x.clone());
    let rights: Vec<J> = s.grants.iter().filter(|g| g.0 == p).map(|g| json!([j_principal(&g.1), j_right(g.2)])).collect();
    json!({ "id": j_principal(&p), "kind": if i.kind == XKind::Agent { "agent" } else { "native" },
            "life": j_life(i.life), "next": s.ctr_of(&p), "box": box_json(s, &p), "rights": rights,
            "intent": j_opt(j_val, &s.intent.get(x).cloned().flatten()) })
}
pub fn dump(st: &State) -> J {
    let s = &st.sys;
    json!({
        "execs": s.execs.iter().map(|x| exec_json(s, x)).collect::<Vec<_>>(),
        "users": st.users.iter().map(|n| { let p = Principal::User(*n); json!({ "user": n, "next": s.ctr_of(&p), "box": box_json(s, &p) }) }).collect::<Vec<_>>(),
        "fin": s.fin.iter().map(j_ix).collect::<Vec<_>>(),
    })
}

/// One protocol line: the oracle's `step` plus its parse-error handling. Returns the next state and the reply.
pub fn step_line(st: &State, line: &str) -> (Option<State>, J) {
    let err = |e: String| (None, json!({ "ok": false, "error": e }));
    let j: J = match serde_json::from_str(line) {
        Ok(j) => j,
        Err(e) => return err(e.to_string()),
    };
    let c = match d_cmd(&j) {
        Ok(c) => c,
        Err(e) => return err(e),
    };
    if c == Cmd::Dump {
        let mut m = Map::new();
        m.insert("ok".into(), J::Bool(true));
        m.insert("state".into(), dump(st));
        return (None, J::Object(m));
    }
    match reduce(st, &c) {
        Some(n) => (Some(n), json!({ "ok": true })),
        None => (None, json!({ "ok": false, "refused": c.name() })),
    }
}
