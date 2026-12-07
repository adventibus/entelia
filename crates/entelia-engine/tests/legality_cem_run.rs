//! The formal CEM run (`tests/vectors/runs/cem-run.json`, from `CEM/Run.lean`) at the level of
//! local legality: every commit's steps are `LExec_n` on the view its right holds, and give the
//! view the run records after the commit (`⊥` for `term`). The run's Workers use canonical names
//! (K3.2), so the local result equals the updated view `Upd^ρ` (engine.md §5.3).

use std::collections::BTreeMap;

use entelia_engine::legality::check;
use entelia_engine::{ChannelName, Context, Endpoint, LocalStep, Payload, Sign, View};
use serde_json::Value;

const RUN: &str = include_str!("../../../tests/vectors/runs/cem-run.json");

#[test]
fn every_commit_of_the_formal_run_is_legal_on_its_view() {
    let run: Value = serde_json::from_str(RUN).unwrap();
    let mut held: BTreeMap<u64, View> = BTreeMap::new();
    let mut commits = 0;
    for transition in run["transitions"].as_array().unwrap() {
        let lean = transition["lean"].as_str().unwrap_or("");
        match transition["op"].as_str().unwrap() {
            "acquire" => {
                held.insert(right(transition), view(&transition["expect"]["view"]));
            }
            "commit" => {
                let before = &held[&right(transition)];
                let n = transition["n"].as_u64().unwrap();
                let steps: Vec<_> = transition["steps"].as_array().unwrap().iter().map(step).collect();
                let expected = match &transition["expect"]["view"] {
                    Value::Null => None,
                    after => Some(view(after)),
                };
                let result = check(before, n, &steps).unwrap_or_else(|e| panic!("{lean}: {e}"));
                assert_eq!(result, expected, "{lean}");
                match expected {
                    Some(after) => held.insert(right(transition), after),
                    None => held.remove(&right(transition)),
                };
                commits += 1;
            }
            _ => {}
        }
    }
    assert_eq!(commits, 17, "the run has 17 commits");
}

fn right(transition: &Value) -> u64 {
    transition["right"].as_u64().unwrap()
}

/// Vector payloads are `[[key, count], …]`; a message's bytes are the UTF-8 of its key.
fn payload(value: &Value) -> Payload {
    let pairs = value
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| (pair[0].as_str().unwrap().as_bytes().to_vec(), pair[1].as_u64().unwrap()));
    Payload::from_pairs(pairs).unwrap()
}

fn channel(value: &Value) -> ChannelName {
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

fn sign(value: &Value) -> Sign {
    match value.as_str().unwrap() {
        "+" => Sign::Plus,
        "-" => Sign::Minus,
        other => panic!("sign {other}"),
    }
}

fn endpoint(value: &Value) -> Endpoint {
    Endpoint::new(channel(&value["chan"]), sign(&value["sign"]))
}

fn view(value: &Value) -> View {
    let endpoints = value["endpoints"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| (endpoint(&entry["ep"]), payload(&entry["incoming"])))
        .collect();
    Context { data: payload(&value["data"]), endpoints }
}

/// Local steps in the API form (`api.md` §2.3).
fn step(value: &Value) -> LocalStep {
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
