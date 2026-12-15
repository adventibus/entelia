//! The run vectors (`tests/vectors/runs/`) and the CEM scenarios (`tests/scenarios/`) replayed
//! through the Engine and through the independent oracle in lockstep (`verification.md` §3): every
//! `expect` must match on both, and the logical snapshots must be equal after every transition.

#[path = "differential/json.rs"]
#[allow(dead_code)]
mod json;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineError, InitialChannel, InitialConfig, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::{ChannelName, Identity, Payload};
use entelia_store_sqlite::SqliteStore;
use entelia_test_oracle::{Oracle, Rejection};
use serde_json::{Value, json};

/// A vector payload `[[key, count], …]` (`tests/vectors/runs/README.md`).
fn is_vector_payload(items: &[Value]) -> bool {
    !items.is_empty()
        && items.iter().all(|item| {
            item.as_array().is_some_and(|pair| pair.len() == 2 && pair[0].is_string() && pair[1].is_u64())
        })
}

/// Every vector payload in the API form `[{"msg": base64(UTF-8(key)), "count"}]`.
fn to_api(value: &Value) -> Value {
    match value {
        Value::Array(items) if is_vector_payload(items) => Value::Array(
            items
                .iter()
                .map(|pair| json!({"msg": json::base64(pair[0].as_str().unwrap().as_bytes()), "count": pair[1]}))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(to_api).collect()),
        Value::Object(map) => Value::Object(map.iter().map(|(k, v)| (k.clone(), to_api(v))).collect()),
        other => other.clone(),
    }
}

// ---- API JSON to Engine values ------------------------------------------------------------------

fn base64_decode(text: &str) -> Vec<u8> {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let digits: Vec<u32> = text
        .bytes()
        .filter(|b| *b != b'=')
        .map(|b| ALPHABET.iter().position(|a| *a == b).unwrap() as u32)
        .collect();
    let mut out = Vec::new();
    for chunk in digits.chunks(4) {
        let n = chunk.iter().enumerate().fold(0u32, |acc, (i, d)| acc | d << (18 - 6 * i));
        for i in 0..chunk.len() - 1 {
            out.push((n >> (16 - 8 * i)) as u8);
        }
    }
    out
}

fn payload(v: &Value) -> Payload {
    Payload::from_pairs(
        v.as_array()
            .unwrap()
            .iter()
            .map(|m| (base64_decode(m["msg"].as_str().unwrap()), m["count"].as_u64().unwrap())),
    )
    .unwrap()
}

fn channel(v: &Value) -> ChannelName {
    if let Some(k) = v.get("init") {
        return ChannelName::Init(k.as_u64().unwrap());
    }
    let a = v["alloc"].as_array().unwrap();
    ChannelName::Alloc { x: a[0].as_u64().unwrap(), n: a[1].as_u64().unwrap(), i: a[2].as_u64().unwrap() }
}

fn sign(v: &Value) -> entelia_engine::Sign {
    match v.as_str().unwrap() {
        "+" => entelia_engine::Sign::Plus,
        "-" => entelia_engine::Sign::Minus,
        other => panic!("sign {other}"),
    }
}

fn endpoint(v: &Value) -> entelia_engine::Endpoint {
    entelia_engine::Endpoint::new(channel(&v["chan"]), sign(&v["sign"]))
}

fn identity(v: &Value) -> Identity {
    let text = v.as_str().unwrap();
    let parts: Vec<&str> = text.split(':').collect();
    match parts.as_slice() {
        ["gen", k] => Identity::Gen(k.parse().unwrap()),
        ["at", g, r, s] => Identity::At {
            generation: g.parse().unwrap(),
            record: r.parse().unwrap(),
            step: s.parse().unwrap(),
        },
        _ => panic!("identity {text}"),
    }
}

fn local_step(v: &Value) -> entelia_engine::LocalStep {
    use entelia_engine::LocalStep as L;
    match v["op"].as_str().unwrap() {
        "comp" => L::Comp { data: payload(&v["data"]) },
        "write" => L::Write { p: endpoint(&v["ep"]), d0: payload(&v["rest"]), v: payload(&v["value"]) },
        "read" => L::Read { p: endpoint(&v["ep"]), u: payload(&v["rest"]), v: payload(&v["value"]) },
        "spawn" => L::Spawn { v: payload(&v["init"]), e: channel(&v["chan"]), sigma: sign(&v["sign"]) },
        "dup" => L::Dup { q: endpoint(&v["via"]), f: channel(&v["chan"]), sigma: sign(&v["sign"]) },
        "xfer" => L::Xfer { p: endpoint(&v["ep"]), q: endpoint(&v["via"]) },
        "close" => L::Close { e: channel(&v["chan"]) },
        "term" => L::Term,
        other => panic!("step {other}"),
    }
}

fn initial_config(m0: &Value) -> InitialConfig {
    let k = |cre: &Value| match identity(cre) {
        Identity::Gen(k) => k,
        other => panic!("M0 executor {other:?}"),
    };
    InitialConfig {
        executors: m0["executors"]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| (k(&e["cre"]), payload(&e["data"])))
            .collect(),
        channels: m0["channels"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| {
                let ChannelName::Init(n) = channel(&c["name"]) else { panic!("M0 channel") };
                let end = |side: &Value| (k(&side["owner"]), payload(&side["payload"]));
                InitialChannel { k: n, plus: end(&c["plus"]), minus: end(&c["minus"]) }
            })
            .collect(),
        exposure: vec![],
    }
}

/// A rejection in the vector form: `{"error": code}` and, for `illegal_step`, `index` and
/// `premise`.
fn rejection(r: &Rejection) -> Value {
    match r {
        Rejection::NotLive => json!({"error": "not_live"}),
        Rejection::RightHeld => json!({"error": "right_held"}),
        Rejection::NotExecutable => json!({"error": "not_executable"}),
        Rejection::StaleRight => json!({"error": "stale_right"}),
        Rejection::BadPrefix => json!({"error": "bad_prefix"}),
        Rejection::Forgotten => json!({"error": "beyond_retention"}),
        Rejection::IllegalStep { index, premise } => {
            json!({"error": "illegal_step", "index": index, "premise": premise})
        }
    }
}

fn engine_rejection(e: &EngineError) -> Value {
    match e {
        EngineError::NotLive => json!({"error": "not_live"}),
        EngineError::RightHeld => json!({"error": "right_held"}),
        EngineError::NotExecutable => json!({"error": "not_executable"}),
        EngineError::StaleRight => json!({"error": "stale_right"}),
        EngineError::BadPrefix => json!({"error": "bad_prefix"}),
        EngineError::BeyondRetention { .. } => json!({"error": "beyond_retention"}),
        EngineError::IllegalStep(s) => {
            json!({"error": "illegal_step", "index": s.index, "premise": s.premise.code()})
        }
        other => panic!("not a rejection: {other:?}"),
    }
}

// ---- the replay ---------------------------------------------------------------------------------

/// Replays one vector on the Engine and the oracle; returns the number of transitions.
fn replay(path: &str) -> usize {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let vector = to_api(&serde_json::from_str::<Value>(&text).unwrap());
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, &ManualClock, &RecordingNotifier, Fifo>::init(
        &store,
        &Fifo,
        &&clock,
        &initial_config(&vector["m0"]),
    )
    .unwrap();
    let engine = Engine::open(store, &clock, &notifier, Fifo).unwrap();
    let mut oracle = Oracle::new(&vector["m0"]);
    let transitions = vector["transitions"].as_array().unwrap();
    for (i, t) in transitions.iter().enumerate() {
        let at = format!("{path} transition {} ({})", i + 1, t["lean"].as_str().unwrap_or(""));
        let expect = &t["expect"];
        let cre = || identity(&t["executor"]);
        let text = || t["executor"].as_str().unwrap().to_string();
        let worker = || t["worker"].as_str().unwrap().to_string();
        match t["op"].as_str().unwrap() {
            "acquire" => {
                let e = engine.acquire(&AcquireRequest {
                    classes: None,
                    worker: worker(),
                    executor: Some(cre()),
                    lease_ms: None,
                });
                let o = oracle.acquire(&text(), &worker());
                let (e, o) = match (e, o) {
                    (Ok(Some(a)), Ok((x, view, j))) => (
                        json!({"right": a.x, "view": json::view(&a.view), "observed_at": a.observed_at}),
                        json!({"right": x, "view": view, "observed_at": j}),
                    ),
                    (Err(e), Err(r)) => (engine_rejection(&e), rejection(&r)),
                    (e, o) => panic!("{at}: engine {e:?}, oracle {o:?}"),
                };
                assert_eq!(e, o, "{at}: engine and oracle");
                let mut expected = expect.clone();
                if expected.get("error").is_none() {
                    expected["right"] = t["right"].clone();
                }
                assert_eq!(e, expected, "{at}: expected");
            }
            "commit" => {
                let (x, n) = (t["right"].as_u64().unwrap(), t["n"].as_u64().unwrap());
                let steps: Vec<_> = t["steps"].as_array().unwrap().iter().map(local_step).collect();
                let request =
                    CommitRequest { executor: cre(), worker: worker(), x, n, steps, inputs: vec![] };
                let e = engine.commit(&request);
                let o = oracle.commit(&text(), &worker(), x, n, &t["steps"]);
                let (e, o) = match (e, o) {
                    (Ok(r), Ok(view)) => {
                        let (index, record) = engine.journal(r.record, 1).unwrap().pop().unwrap();
                        let mut record = json::record(index, &record);
                        if record["decl"].is_null() {
                            record.as_object_mut().unwrap().remove("decl");
                        }
                        let oracle_record =
                            oracle.snapshot()["journal"].as_array().unwrap().last().cloned().unwrap();
                        let mut oracle_record = oracle_record;
                        if oracle_record["decl"].is_null() {
                            oracle_record.as_object_mut().unwrap().remove("decl");
                        }
                        (
                            json!({"record": record, "view": r.next.map(|(_, v)| json::view(&v))}),
                            json!({"record": oracle_record, "view": view}),
                        )
                    }
                    (Err(e), Err(r)) => (engine_rejection(&e), rejection(&r)),
                    (e, o) => panic!("{at}: engine {e:?}, oracle {o:?}"),
                };
                assert_eq!(e, o, "{at}: engine and oracle");
                assert_eq!(&e, expect, "{at}: expected");
            }
            "release" => {
                let x = t["right"].as_u64().unwrap();
                engine
                    .release(&ReleaseRequest { executor: cre(), worker: worker(), x, retry_after_ms: None })
                    .unwrap_or_else(|e| panic!("{at}: {e:?}"));
                oracle.release(&text(), &worker(), x).unwrap_or_else(|e| panic!("{at}: oracle {e:?}"));
            }
            "revoke" => {
                assert!(engine.revoke(&cre()).unwrap(), "{at}: a right ended");
                oracle.revoke(&text());
            }
            "restore" => {
                let prefix = t["prefix"].as_u64().unwrap();
                let restored = engine.restore(prefix).unwrap_or_else(|e| panic!("{at}: {e:?}"));
                oracle.restore(prefix).unwrap_or_else(|e| panic!("{at}: oracle {e:?}"));
                assert_eq!(json!({"generation": restored.generation}), *expect, "{at}");
            }
            other => panic!("{at}: op {other}"),
        }
        assert_eq!(json::snapshot(&engine.snapshot().unwrap()), oracle.snapshot(), "{at}: snapshots");
        engine.verify().unwrap_or_else(|e| panic!("{at}: verify {e:?}"));
    }
    transitions.len()
}

fn root(relative: &str) -> String {
    format!("{}/../../{relative}", env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn the_formal_cem_run_on_engine_and_oracle() {
    assert_eq!(replay(&root("tests/vectors/runs/cem-run.json")), 38);
}

/// `Execution/Run.lean` (E10) re-expressed as a CEM scenario.
#[test]
fn the_execution_run_scenario() {
    assert!(replay(&root("tests/scenarios/execution-run.json")) > 20);
}

/// `Distributed/Run.lean` (D10) re-expressed as a CEM scenario.
#[test]
fn the_distributed_run_scenario() {
    assert!(replay(&root("tests/scenarios/distributed-run.json")) > 25);
}

/// Every file in `tests/scenarios/` is replayed by one of the tests above.
#[test]
fn every_scenario_is_replayed() {
    let mut files: Vec<String> = std::fs::read_dir(root("tests/scenarios"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|f| f.ends_with(".json"))
        .collect();
    files.sort();
    assert_eq!(files, ["distributed-run.json", "execution-run.json"]);
}
