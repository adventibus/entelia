//! Reading the formal-run vectors (`tests/vectors/runs/README.md`): payloads as `[[key, count]]`,
//! everything else in the API's shape (`api.md` §2).

use entelia_engine::resources::{Channel, End, MemoryResources};
use entelia_engine::{
    ChannelName, Context, Cre, Endpoint, Identity, LocalStep, Payload, RealizedStep, Sign, View,
};
use serde_json::Value;

pub const CEM_RUN: &str = include_str!("../../../../tests/vectors/runs/cem-run.json");

pub fn payload(value: &Value) -> Payload {
    let pairs = value
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| (pair[0].as_str().unwrap().as_bytes().to_vec(), pair[1].as_u64().unwrap()));
    Payload::from_pairs(pairs).unwrap()
}

pub fn channel(value: &Value) -> ChannelName {
    if let Some(k) = value.get("init") {
        return ChannelName::Init(k.as_u64().unwrap());
    }
    let xni = &value["alloc"];
    ChannelName::Alloc {
        x: xni[0].as_u64().unwrap(),
        n: xni[1].as_u64().unwrap(),
        i: xni[2].as_u64().unwrap(),
    }
}

pub fn sign(value: &Value) -> Sign {
    match value.as_str().unwrap() {
        "+" => Sign::Plus,
        "-" => Sign::Minus,
        other => panic!("sign {other}"),
    }
}

pub fn endpoint(value: &Value) -> Endpoint {
    Endpoint::new(channel(&value["chan"]), sign(&value["sign"]))
}

/// `gen:k` or `at:η:i:s`.
pub fn identity(value: &Value) -> Cre {
    let text = value.as_str().unwrap();
    let parts: Vec<u64> = text.split(':').skip(1).map(|n| n.parse().unwrap()).collect();
    match (text.split(':').next().unwrap(), parts.as_slice()) {
        ("gen", [k]) => Identity::Gen(*k),
        ("at", [generation, record, step]) => {
            Identity::At { generation: *generation, record: *record, step: *step }
        }
        _ => panic!("identity {text}"),
    }
}

pub fn view(value: &Value) -> View {
    let endpoints = value["endpoints"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| (endpoint(&entry["ep"]), payload(&entry["incoming"])))
        .collect();
    Context { data: payload(&value["data"]), endpoints }
}

/// A local step in the API form (`api.md` §2.3).
pub fn local_step(value: &Value) -> LocalStep {
    match value["op"].as_str().unwrap() {
        "comp" => LocalStep::Comp { data: payload(&value["data"]) },
        "write" => LocalStep::Write {
            p: endpoint(&value["ep"]),
            d0: payload(&value["rest"]),
            v: payload(&value["value"]),
        },
        "read" => LocalStep::Read {
            p: endpoint(&value["ep"]),
            u: payload(&value["rest"]),
            v: payload(&value["value"]),
        },
        "spawn" => LocalStep::Spawn {
            v: payload(&value["init"]),
            e: channel(&value["chan"]),
            sigma: sign(&value["sign"]),
        },
        "dup" => LocalStep::Dup {
            q: endpoint(&value["via"]),
            f: channel(&value["chan"]),
            sigma: sign(&value["sign"]),
        },
        "xfer" => LocalStep::Xfer { p: endpoint(&value["ep"]), q: endpoint(&value["via"]) },
        "close" => LocalStep::Close { e: channel(&value["chan"]) },
        "term" => LocalStep::Term,
        other => panic!("local step {other}"),
    }
}

/// A realized step in the API form (`api.md` §2.4).
pub fn realized_step(value: &Value) -> RealizedStep {
    match value["op"].as_str().unwrap() {
        "comp" => RealizedStep::Comp { actor: identity(&value["actor"]), data: payload(&value["data"]) },
        "write" => RealizedStep::Write {
            p: endpoint(&value["ep"]),
            d0: payload(&value["rest"]),
            v: payload(&value["value"]),
        },
        "read" => RealizedStep::Read {
            q: endpoint(&value["ep"]),
            u: payload(&value["rest"]),
            v: payload(&value["value"]),
        },
        "spawn" => RealizedStep::Spawn {
            actor: identity(&value["actor"]),
            child: identity(&value["child"]),
            v: payload(&value["init"]),
            e: channel(&value["chan"]),
            sigma: sign(&value["sign"]),
        },
        "dup" => RealizedStep::Dup {
            actor: identity(&value["actor"]),
            target: identity(&value["target"]),
            q: endpoint(&value["via"]),
            f: channel(&value["chan"]),
            sigma: sign(&value["sign"]),
        },
        "xfer" => RealizedStep::Xfer {
            p: endpoint(&value["ep"]),
            q: endpoint(&value["via"]),
            target: identity(&value["target"]),
        },
        "close" => RealizedStep::Redc { e: channel(&value["chan"]) },
        "term" => RealizedStep::Rede { actor: identity(&value["actor"]) },
        other => panic!("realized step {other}"),
    }
}

/// The initial resource state `M0` of a vector: executors `gen(k)`, channels `init(k)` with
/// identity `gen(k)`.
pub fn m0(value: &Value) -> MemoryResources {
    let mut state = MemoryResources::default();
    for executor in value["executors"].as_array().unwrap() {
        state.executors.insert(identity(&executor["cre"]), payload(&executor["data"]));
    }
    for entry in value["channels"].as_array().unwrap() {
        let name = channel(&entry["name"]);
        let ChannelName::Init(k) = name else { panic!("M0 channel {name:?}") };
        let end = |side: &Value| End { owner: identity(&side["owner"]), h: payload(&side["payload"]) };
        state.channels.insert(
            name,
            Channel {
                name,
                identity: Identity::Gen(k),
                plus: end(&entry["plus"]),
                minus: end(&entry["minus"]),
            },
        );
    }
    state
}
