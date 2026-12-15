//! The wire encoding (`api.md` §2; `architecture.md` §3.13): the JSON forms of the Engine's values,
//! both ways. Requests are parsed strictly (unknown fields, malformed identities and bytes are
//! errors); responses are canonical (the Engine's payloads and views are already in canonical
//! order, `engine.md` §1.2).

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD;
use entelia_engine::engine::{
    InitialChannel, InitialConfig, LogicalSnapshot, SnapshotChannel, StateAtPrefix,
};
use entelia_engine::{
    ChannelName, Context, Endpoint, Identity, LocalStep, Payload, RealizedStep, Record, Sign,
};
use serde::Deserialize;
use serde_json::{Map, Value, json};

// ---- bytes, payloads, names --------------------------------------------------------------------

/// RFC 4648 §4 base64, padded.
pub fn bytes(b: &[u8]) -> String {
    STANDARD.encode(b)
}

/// Strict: padded, canonical (no stray bits), standard alphabet.
pub fn parse_bytes(text: &str) -> Result<Vec<u8>, String> {
    STANDARD.decode(text).map_err(|e| format!("not base64 (RFC 4648 §4, padded): {e}"))
}

pub fn payload(p: &Payload) -> Value {
    Value::Array(p.iter().map(|(m, c)| json!({"msg": bytes(m), "count": c})).collect())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireMessage {
    msg: String,
    count: u64,
}

pub type WirePayload = Vec<WireMessage>;

/// Messages in any order, repeats summed (`api.md` §2.2); a count of 0 is malformed.
pub fn parse_payload(p: &WirePayload) -> Result<Payload, String> {
    let pairs = p.iter().map(|m| Ok((parse_bytes(&m.msg)?, m.count))).collect::<Result<Vec<_>, String>>()?;
    Payload::from_pairs(pairs).map_err(|e| format!("payload: {e:?}"))
}

pub fn channel(name: &ChannelName) -> Value {
    match name {
        ChannelName::Init(k) => json!({"init": k}),
        ChannelName::Alloc { x, n, i } => json!({"alloc": [x, n, i]}),
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireChannel {
    init: Option<u64>,
    alloc: Option<(u64, u64, u64)>,
}

pub fn parse_channel(c: &WireChannel) -> Result<ChannelName, String> {
    match (c.init, c.alloc) {
        (Some(k), None) => Ok(ChannelName::Init(k)),
        (None, Some((x, n, i))) if i >= 1 => Ok(ChannelName::Alloc { x, n, i }),
        (None, Some(_)) => Err("channel name: alloc step index i starts at 1".into()),
        _ => Err("channel name: exactly one of init, alloc".into()),
    }
}

pub fn sign(s: Sign) -> &'static str {
    match s {
        Sign::Plus => "+",
        Sign::Minus => "-",
    }
}

pub fn parse_sign(s: &str) -> Result<Sign, String> {
    match s {
        "+" => Ok(Sign::Plus),
        "-" => Ok(Sign::Minus),
        _ => Err(format!("sign: {s:?} is not \"+\" or \"-\"")),
    }
}

pub fn endpoint(p: &Endpoint) -> Value {
    json!({"chan": channel(&p.chan), "sign": sign(p.sign)})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireEndpoint {
    chan: WireChannel,
    sign: String,
}

pub fn parse_endpoint(p: &WireEndpoint) -> Result<Endpoint, String> {
    Ok(Endpoint::new(parse_channel(&p.chan)?, parse_sign(&p.sign)?))
}

/// `gen:<k>` or `at:<generation>:<record>:<step>` (E4.1).
pub fn identity(c: &Identity) -> String {
    match c {
        Identity::Gen(k) => format!("gen:{k}"),
        Identity::At { generation, record, step } => format!("at:{generation}:{record}:{step}"),
    }
}

pub fn parse_identity(text: &str) -> Result<Identity, String> {
    let bad = || format!("executor identity: {text:?} is not gen:<k> or at:<generation>:<record>:<step>");
    // Decimal without sign or leading zeros, as the API's pattern.
    let number = |s: &str| -> Result<u64, String> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0')) {
            return Err(bad());
        }
        s.parse().map_err(|_| bad())
    };
    let parts: Vec<&str> = text.split(':').collect();
    match parts.as_slice() {
        ["gen", k] => Ok(Identity::Gen(number(k)?)),
        ["at", g, r, s] => {
            let (generation, record, step) = (number(g)?, number(r)?, number(s)?);
            if record == 0 || step == 0 {
                return Err(bad());
            }
            Ok(Identity::At { generation, record, step })
        }
        _ => Err(bad()),
    }
}

pub fn view(v: &Context) -> Value {
    let endpoints: Vec<Value> =
        v.endpoints.iter().map(|(p, h)| json!({"ep": endpoint(p), "incoming": payload(h)})).collect();
    json!({"data": payload(&v.data), "endpoints": endpoints})
}

// ---- steps and records ---------------------------------------------------------------------------

/// A local step as requested (`api.md` §2.3).
#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "lowercase", deny_unknown_fields)]
pub enum WireStep {
    Comp { data: WirePayload },
    Write { ep: WireEndpoint, rest: WirePayload, value: WirePayload },
    Read { ep: WireEndpoint, rest: WirePayload, value: WirePayload },
    Spawn { init: WirePayload, chan: WireChannel, sign: String },
    Dup { via: WireEndpoint, chan: WireChannel, sign: String },
    Xfer { ep: WireEndpoint, via: WireEndpoint },
    Close { chan: WireChannel },
    Term {},
}

pub fn parse_step(s: &WireStep) -> Result<LocalStep, String> {
    Ok(match s {
        WireStep::Comp { data } => LocalStep::Comp { data: parse_payload(data)? },
        WireStep::Write { ep, rest, value } => {
            LocalStep::Write { p: parse_endpoint(ep)?, d0: parse_payload(rest)?, v: parse_payload(value)? }
        }
        WireStep::Read { ep, rest, value } => {
            LocalStep::Read { p: parse_endpoint(ep)?, u: parse_payload(rest)?, v: parse_payload(value)? }
        }
        WireStep::Spawn { init, chan, sign } => {
            LocalStep::Spawn { v: parse_payload(init)?, e: parse_channel(chan)?, sigma: parse_sign(sign)? }
        }
        WireStep::Dup { via, chan, sign } => {
            LocalStep::Dup { q: parse_endpoint(via)?, f: parse_channel(chan)?, sigma: parse_sign(sign)? }
        }
        WireStep::Xfer { ep, via } => LocalStep::Xfer { p: parse_endpoint(ep)?, q: parse_endpoint(via)? },
        WireStep::Close { chan } => LocalStep::Close { e: parse_channel(chan)? },
        WireStep::Term {} => LocalStep::Term,
    })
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

/// A journal record (`/v1/admin/journal`): `decl` only on empty records.
pub fn record(index: u64, r: &Record) -> Value {
    let mut value = json!({
        "index": index,
        "generation": r.generation,
        "actor": identity(&r.actor),
        "steps": r.steps.iter().map(realized_step).collect::<Vec<_>>(),
    });
    if let Some(decl) = &r.decl {
        value["decl"] = view(decl);
    }
    value
}

/// The logical snapshot (`engine.md` §14).
pub fn snapshot(s: &LogicalSnapshot) -> Value {
    let journal: Vec<Value> = s
        .journal
        .iter()
        .enumerate()
        .map(|(i, r)| {
            json!({
                "index": s.horizon + i as u64 + 1,
                "generation": r.generation,
                "actor": identity(&r.actor),
                "steps": r.steps.iter().map(realized_step).collect::<Vec<_>>(),
                "decl": r.decl.as_ref().map(view).unwrap_or(Value::Null),
            })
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
        "executors": executors(&s.executors),
        "channels": channels(&s.channels),
        "rights": rights,
        "issued": s.issued,
        "executable": s.executable.iter().map(identity).collect::<Vec<_>>(),
        "horizon": s.horizon,
    })
}

/// The executors and channels after a journal prefix (`/v1/admin/snapshot?prefix=i`): the
/// snapshot's `executors` and `channels`, with the position; no rights, `issued` or journal.
pub fn state_at(s: &StateAtPrefix) -> Value {
    json!({
        "generation": s.generation,
        "journal_length": s.journal_length,
        "prefix": s.prefix,
        "executors": executors(&s.executors),
        "channels": channels(&s.channels),
    })
}

/// The snapshot's `executors`: each executor's data, keyed by identity.
fn executors(executors: &[(Identity, Payload)]) -> Map<String, Value> {
    executors.iter().map(|(c, d)| (identity(c), json!({"data": payload(d)}))).collect()
}

/// The snapshot's `channels`, keyed by [`channel_key`].
fn channels(channels: &[SnapshotChannel]) -> Map<String, Value> {
    let end = |(owner, h): &(Identity, Payload)| json!({"owner": identity(owner), "h": payload(h)});
    channels
        .iter()
        .map(|c| {
            (
                channel_key(&c.name),
                json!({"ref": identity(&c.identity), "+": end(&c.plus), "-": end(&c.minus)}),
            )
        })
        .collect()
}

/// The canonical text of a channel name, a key of the snapshot's `channels`.
pub fn channel_key(name: &ChannelName) -> String {
    match name {
        ChannelName::Init(k) => format!("init:{k}"),
        ChannelName::Alloc { x, n, i } => format!("alloc:{x}:{n}:{i}"),
    }
}

// ---- the initial configuration (api.md §6) -------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireInitial {
    executors: Vec<WireInitialExecutor>,
    #[serde(default)]
    channels: Vec<WireInitialChannel>,
    #[serde(default)]
    exposure: std::collections::BTreeMap<String, u64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireInitialExecutor {
    id: u64,
    data: WirePayload,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireInitialChannel {
    id: u64,
    plus: WireInitialEnd,
    minus: WireInitialEnd,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireInitialEnd {
    owner: u64,
    payload: WirePayload,
}

/// `M0` from its JSON form; its validity (K5) is the Engine's to check at `init`.
pub fn parse_initial(text: &str) -> Result<InitialConfig, String> {
    let m: WireInitial = serde_json::from_str(text).map_err(|e| format!("initial configuration: {e}"))?;
    let end = |e: &WireInitialEnd| Ok::<_, String>((e.owner, parse_payload(&e.payload)?));
    Ok(InitialConfig {
        executors: m
            .executors
            .iter()
            .map(|e| Ok((e.id, parse_payload(&e.data)?)))
            .collect::<Result<_, String>>()?,
        channels: m
            .channels
            .iter()
            .map(|c| Ok(InitialChannel { k: c.id, plus: end(&c.plus)?, minus: end(&c.minus)? }))
            .collect::<Result<_, String>>()?,
        exposure: m.exposure.into_iter().collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base64_is_strict_rfc_4648() {
        for (input, output) in
            [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"), ("foobar", "Zm9vYmFy")]
        {
            assert_eq!(bytes(input.as_bytes()), output);
            assert_eq!(parse_bytes(output).unwrap(), input.as_bytes());
        }
        for bad in ["Zg", "Zh==", "Zm9v YmFy", "Zm9v_", "=="] {
            assert!(parse_bytes(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn identities_round_trip_and_reject_the_malformed() {
        for text in ["gen:0", "gen:17", "at:0:1:1", "at:3:12:4"] {
            assert_eq!(identity(&parse_identity(text).unwrap()), text);
        }
        for bad in ["gen:", "gen:01", "gen:-1", "at:0:0:1", "at:0:1:0", "at:1:2", "x:1", "gen:1:2", "gen:+1"]
        {
            assert!(parse_identity(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn payloads_sum_repeats_and_reject_zero_counts() {
        let p: WirePayload = serde_json::from_str(
            r#"[{"msg":"Yg==","count":1},{"msg":"YQ==","count":2},{"msg":"Yg==","count":3}]"#,
        )
        .unwrap();
        assert_eq!(
            payload(&parse_payload(&p).unwrap()),
            json!([{"msg":"YQ==","count":2},{"msg":"Yg==","count":4}])
        );
        let zero: WirePayload = serde_json::from_str(r#"[{"msg":"YQ==","count":0}]"#).unwrap();
        assert!(parse_payload(&zero).is_err());
        assert!(serde_json::from_str::<WirePayload>(r#"[{"msg":"YQ==","count":1,"x":1}]"#).is_err());
    }

    #[test]
    fn steps_parse_strictly() {
        let ok = [
            r#"{"op":"comp","data":[]}"#,
            r#"{"op":"write","ep":{"chan":{"init":0},"sign":"+"},"rest":[],"value":[]}"#,
            r#"{"op":"spawn","init":[],"chan":{"alloc":[1,0,2]},"sign":"-"}"#,
            r#"{"op":"term"}"#,
        ];
        for text in ok {
            let step: WireStep = serde_json::from_str(text).unwrap();
            parse_step(&step).unwrap();
        }
        for bad in [
            r#"{"op":"term","extra":1}"#,
            r#"{"op":"jump"}"#,
            r#"{"op":"comp"}"#,
            r#"{"op":"close","chan":{"init":0,"alloc":[0,0,1]}}"#,
            r#"{"op":"close","chan":{"alloc":[0,0,0]}}"#,
            r#"{"op":"spawn","init":[],"chan":{"init":1},"sign":"*"}"#,
        ] {
            let parsed =
                serde_json::from_str::<WireStep>(bad).map_err(|e| e.to_string()).and_then(|s| parse_step(&s));
            assert!(parsed.is_err(), "{bad}");
        }
    }
}
