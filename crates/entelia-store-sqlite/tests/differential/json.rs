//! The Engine's values in the JSON forms of `api.md` §2.2–§2.4 and the logical snapshot of
//! `engine.md` §14: the only form the Engine and the oracle share (`verification.md` §4).

use entelia_engine::engine::{InitialConfig, LogicalSnapshot};
use entelia_engine::{
    ChannelName, Context, Endpoint, Identity, LocalStep, Payload, RealizedStep, Record, Sign,
};
use serde_json::{Map, Value, json};

/// RFC 4648 §4 base64, padded.
pub fn base64(bytes: &[u8]) -> String {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [chunk[0], *chunk.get(1).unwrap_or(&0), *chunk.get(2).unwrap_or(&0)];
        let n = (u32::from(b[0]) << 16) | (u32::from(b[1]) << 8) | u32::from(b[2]);
        for k in 0..4 {
            if k <= chunk.len() {
                out.push(ALPHABET[(n >> (18 - 6 * k) & 63) as usize] as char);
            } else {
                out.push('=');
            }
        }
    }
    out
}

pub fn payload(p: &Payload) -> Value {
    Value::Array(p.iter().map(|(m, c)| json!({"msg": base64(m), "count": c})).collect())
}

pub fn channel(name: &ChannelName) -> Value {
    match name {
        ChannelName::Init(k) => json!({"init": k}),
        ChannelName::Alloc { x, n, i } => json!({"alloc": [x, n, i]}),
    }
}

/// The canonical text of a channel name, used as a key of the snapshot's `channels`.
pub fn channel_key(name: &ChannelName) -> String {
    match name {
        ChannelName::Init(k) => format!("init:{k}"),
        ChannelName::Alloc { x, n, i } => format!("alloc:{x}:{n}:{i}"),
    }
}

pub fn sign(s: Sign) -> Value {
    match s {
        Sign::Plus => json!("+"),
        Sign::Minus => json!("-"),
    }
}

pub fn endpoint(p: &Endpoint) -> Value {
    json!({"chan": channel(&p.chan), "sign": sign(p.sign)})
}

pub fn identity(c: &Identity) -> String {
    match c {
        Identity::Gen(k) => format!("gen:{k}"),
        Identity::At { generation, record, step } => format!("at:{generation}:{record}:{step}"),
    }
}

pub fn view(v: &Context) -> Value {
    let endpoints: Vec<Value> =
        v.endpoints.iter().map(|(p, h)| json!({"ep": endpoint(p), "incoming": payload(h)})).collect();
    json!({"data": payload(&v.data), "endpoints": endpoints})
}

/// A local step (`api.md` §2.3).
pub fn local_step(s: &LocalStep) -> Value {
    match s {
        LocalStep::Comp { data } => json!({"op": "comp", "data": payload(data)}),
        LocalStep::Write { p, d0, v } => {
            json!({"op": "write", "ep": endpoint(p), "rest": payload(d0), "value": payload(v)})
        }
        LocalStep::Read { p, u, v } => {
            json!({"op": "read", "ep": endpoint(p), "rest": payload(u), "value": payload(v)})
        }
        LocalStep::Spawn { v, e, sigma } => {
            json!({"op": "spawn", "init": payload(v), "chan": channel(e), "sign": sign(*sigma)})
        }
        LocalStep::Dup { q, f, sigma } => {
            json!({"op": "dup", "via": endpoint(q), "chan": channel(f), "sign": sign(*sigma)})
        }
        LocalStep::Xfer { p, q } => json!({"op": "xfer", "ep": endpoint(p), "via": endpoint(q)}),
        LocalStep::Close { e } => json!({"op": "close", "chan": channel(e)}),
        LocalStep::Term => json!({"op": "term"}),
    }
}

pub fn local_steps(steps: &[LocalStep]) -> Value {
    Value::Array(steps.iter().map(local_step).collect())
}

/// A realized step (`api.md` §2.4).
pub fn realized_step(s: &RealizedStep) -> Value {
    match s {
        RealizedStep::Comp { actor, data } => {
            json!({"op": "comp", "actor": identity(actor), "data": payload(data)})
        }
        RealizedStep::Write { p, d0, v } => {
            json!({"op": "write", "ep": endpoint(p), "rest": payload(d0), "value": payload(v)})
        }
        RealizedStep::Read { q, u, v } => {
            json!({"op": "read", "ep": endpoint(q), "rest": payload(u), "value": payload(v)})
        }
        RealizedStep::Spawn { actor, child, v, e, sigma } => json!({
            "op": "spawn", "actor": identity(actor), "child": identity(child), "init": payload(v),
            "chan": channel(e), "sign": sign(*sigma)
        }),
        RealizedStep::Dup { actor, target, q, f, sigma } => json!({
            "op": "dup", "actor": identity(actor), "target": identity(target), "via": endpoint(q),
            "chan": channel(f), "sign": sign(*sigma)
        }),
        RealizedStep::Xfer { p, q, target } => {
            json!({"op": "xfer", "ep": endpoint(p), "via": endpoint(q), "target": identity(target)})
        }
        RealizedStep::Redc { e } => json!({"op": "close", "chan": channel(e)}),
        RealizedStep::Rede { actor } => json!({"op": "term", "actor": identity(actor)}),
    }
}

pub fn record(index: u64, r: &Record) -> Value {
    json!({
        "index": index,
        "generation": r.generation,
        "actor": identity(&r.actor),
        "steps": r.steps.iter().map(realized_step).collect::<Vec<_>>(),
        "decl": r.decl.as_ref().map(view).unwrap_or(Value::Null),
    })
}

/// The logical snapshot (`engine.md` §14).
pub fn snapshot(s: &LogicalSnapshot) -> Value {
    let journal: Vec<Value> =
        s.journal.iter().enumerate().map(|(i, r)| record(s.horizon + i as u64 + 1, r)).collect();
    let executors: Map<String, Value> =
        s.executors.iter().map(|(c, d)| (identity(c), json!({"data": payload(d)}))).collect();
    let channels: Map<String, Value> = s
        .channels
        .iter()
        .map(|c| {
            let end = |(owner, h): &(Identity, Payload)| json!({"owner": identity(owner), "h": payload(h)});
            (
                channel_key(&c.name),
                json!({"ref": identity(&c.identity), "+": end(&c.plus), "-": end(&c.minus)}),
            )
        })
        .collect();
    let rights: Map<String, Value> = s
        .rights
        .iter()
        .map(|r| {
            let value = json!({
                "worker": r.worker, "right": r.x, "n": r.n, "view": view(&r.view), "observed_at": r.observed_at
            });
            (identity(&r.executor), value)
        })
        .collect();
    json!({
        "generation": s.generation,
        "journal": journal,
        "executors": executors,
        "channels": channels,
        "rights": rights,
        "issued": s.issued,
        "executable": s.executable.iter().map(identity).collect::<Vec<_>>(),
        "horizon": s.horizon,
    })
}

/// `M0` in the oracle's input form.
pub fn m0(m: &InitialConfig) -> Value {
    let executors: Vec<Value> =
        m.executors.iter().map(|(k, d)| json!({"cre": format!("gen:{k}"), "data": payload(d)})).collect();
    let channels: Vec<Value> = m
        .channels
        .iter()
        .map(|c| {
            let end =
                |(owner, p): &(u64, Payload)| json!({"owner": format!("gen:{owner}"), "payload": payload(p)});
            json!({"name": {"init": c.k}, "plus": end(&c.plus), "minus": end(&c.minus)})
        })
        .collect();
    json!({"executors": executors, "channels": channels})
}

#[test]
fn base64_matches_rfc_4648_test_vectors() {
    for (input, output) in [
        ("", ""),
        ("f", "Zg=="),
        ("fo", "Zm8="),
        ("foo", "Zm9v"),
        ("foob", "Zm9vYg=="),
        ("fooba", "Zm9vYmE="),
        ("foobar", "Zm9vYmFy"),
    ] {
        assert_eq!(base64(input.as_bytes()), output);
    }
}
