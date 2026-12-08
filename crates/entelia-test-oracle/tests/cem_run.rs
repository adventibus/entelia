//! The formal CEM run (`tests/vectors/runs/cem-run.json`, transcribed from
//! `lean/Entelia/CEM/Run.lean` at `c6e3dbb`) replayed through the oracle: every expected view,
//! observation position, record, updated view and the restore's generation must be equal.

use entelia_test_oracle::Oracle;
use serde_json::{Value, json};

/// Padded base64 (RFC 4648 §4), written here again so the test does not trust the crate's.
fn base64(bytes: &[u8]) -> String {
    const ALPHABET: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let n = chunk.iter().enumerate().fold(0u32, |acc, (i, b)| acc | (*b as u32) << (16 - 8 * i));
        for i in 0..4 {
            out.push(if i <= chunk.len() {
                ALPHABET[(n >> (18 - 6 * i)) as usize & 63] as char
            } else {
                '='
            });
        }
    }
    out
}

/// A vector payload `[[key, count], …]` is an array whose items are `[string, number]` pairs.
fn is_vector_payload(items: &[Value]) -> bool {
    !items.is_empty()
        && items.iter().all(|item| {
            item.as_array().is_some_and(|pair| pair.len() == 2 && pair[0].is_string() && pair[1].is_u64())
        })
}

/// Converts every vector payload to the API form `[{"msg": base64(UTF-8(key)), "count"}]`
/// (`tests/vectors/runs/README.md`). The empty payload `[]` is the same in both forms.
fn to_api(value: &Value) -> Value {
    match value {
        Value::Array(items) if is_vector_payload(items) => Value::Array(
            items
                .iter()
                .map(|pair| json!({"msg": base64(pair[0].as_str().unwrap().as_bytes()), "count": pair[1]}))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(to_api).collect()),
        Value::Object(map) => Value::Object(map.iter().map(|(k, v)| (k.clone(), to_api(v))).collect()),
        other => other.clone(),
    }
}

#[test]
fn base64_of_the_test_matches_rfc4648() {
    assert_eq!(base64(b""), "");
    assert_eq!(base64(b"f"), "Zg==");
    assert_eq!(base64(b"fo"), "Zm8=");
    assert_eq!(base64(b"foo"), "Zm9v");
    assert_eq!(base64(b"foobar"), "Zm9vYmFy");
}

#[test]
fn cem_run_replays_exactly() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/vectors/runs/cem-run.json");
    let vector: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let vector = to_api(&vector);
    let mut oracle = Oracle::new(&vector["m0"]);
    let mut checked = 0;

    for (number, t) in vector["transitions"].as_array().unwrap().iter().enumerate() {
        let at = format!("transition {} ({})", number + 1, t["lean"]);
        let executor = t["executor"].as_str().unwrap_or_default();
        let worker = t["worker"].as_str().unwrap_or_default();
        match t["op"].as_str().unwrap() {
            "acquire" => {
                let (x, view, j) = oracle.acquire(executor, worker).unwrap_or_else(|e| panic!("{at}: {e:?}"));
                assert_eq!(json!(x), t["right"], "{at}: right");
                assert_eq!(view, t["expect"]["view"], "{at}: view");
                assert_eq!(json!(j), t["expect"]["observed_at"], "{at}: observed_at");
            }
            "commit" => {
                let x = t["right"].as_u64().unwrap();
                let n = t["n"].as_u64().unwrap();
                let view = oracle
                    .commit(executor, worker, x, n, &t["steps"])
                    .unwrap_or_else(|e| panic!("{at}: {e:?}"));
                assert_eq!(view.unwrap_or(Value::Null), t["expect"]["view"], "{at}: updated view");
                let snapshot = oracle.snapshot();
                let record = snapshot["journal"].as_array().unwrap().last().unwrap().clone();
                let expected = &t["expect"]["record"];
                for key in ["index", "generation", "actor", "steps"] {
                    assert_eq!(record[key], expected[key], "{at}: record {key}");
                }
                assert_eq!(record["decl"], Value::Null, "{at}: a non-empty record declares nothing");
            }
            "release" => {
                let x = t["right"].as_u64().unwrap();
                oracle.release(executor, worker, x).unwrap_or_else(|e| panic!("{at}: {e:?}"));
            }
            "revoke" => oracle.revoke(executor),
            "restore" => {
                oracle.restore(t["prefix"].as_u64().unwrap()).unwrap_or_else(|e| panic!("{at}: {e:?}"));
                assert_eq!(oracle.snapshot()["generation"], t["expect"]["generation"], "{at}: generation");
                assert!(oracle.snapshot()["rights"].as_object().unwrap().is_empty(), "{at}: rights end");
            }
            other => panic!("{at}: unknown op {other}"),
        }
        // D-4: every held right is related to the actual state.
        for cre in oracle.snapshot()["rights"].as_object().unwrap().keys() {
            assert_eq!(oracle.rel_holds(cre), Some(true), "{at}: Rel for {cre}");
        }
        checked += 1;
    }
    assert_eq!(checked, 38);

    // The restore's `checks` (step38): Root's data at prefix 9, P alive, a and b alive, P2 gone.
    let snapshot = oracle.snapshot();
    let executors = snapshot["executors"].as_object().unwrap();
    let keys: Vec<&str> = executors.keys().map(String::as_str).collect();
    assert_eq!(keys, ["at:0:2:3", "at:0:8:4", "at:0:9:4", "gen:0", "gen:1"]);
    assert_eq!(snapshot["journal"].as_array().unwrap().len(), 9);
    assert_eq!(snapshot["issued"], json!(12));
    assert_eq!(snapshot["executable"], json!(["gen:0", "gen:1", "at:0:2:3", "at:0:8:4", "at:0:9:4"]));
}
