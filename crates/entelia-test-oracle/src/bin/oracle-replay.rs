//! Replays a transcript of Engine API transitions on the oracle and compares (`verification.md`
//! §8a: the SDK's Level 2 tests run "also through the oracle").
//!
//! Input on stdin: `{"m0": M0 as the API takes it (api.md §6), "events": [...], "snapshot": the
//! server's logical snapshot at the end}`. Events, in the server's order:
//! - `{"acquire": {"executor", "worker", "right", "view", "observed_at"}}`: the oracle acquires
//!   the same executor (after ending a right it still holds for it: a release or lease expiry the
//!   transcript does not show) and must give the same right, view and observation point;
//! - `{"commit": {"executor", "worker", "right", "n", "steps", "record", "generation", "view"}}`:
//!   the oracle commits the same local steps; it must accept them, append the same record, and
//!   give the same view after (`null` after `term`);
//! - `{"restore": {"prefix", "generation"}}`.
//!
//! At the end the oracle's snapshot must equal the server's, rights and leases aside (releases
//! and expiries are not in the transcript). Exits 0 when everything agrees; panics with the first
//! difference otherwise.

use std::io::Read;

use entelia_test_oracle::Oracle;
use serde_json::{Value, json};

fn oracle_m0(m0: &Value) -> Value {
    let gen_ = |v: &Value| format!("gen:{v}");
    json!({
        "executors": m0["executors"].as_array().expect("m0.executors").iter()
            .map(|e| json!({"cre": gen_(&e["id"]), "data": e["data"]})).collect::<Vec<_>>(),
        "channels": m0["channels"].as_array().expect("m0.channels").iter().map(|c| json!({
            "name": {"init": c["id"]},
            "plus": {"owner": gen_(&c["plus"]["owner"]), "payload": c["plus"]["payload"]},
            "minus": {"owner": gen_(&c["minus"]["owner"]), "payload": c["minus"]["payload"]},
        })).collect::<Vec<_>>(),
    })
}

fn main() {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).expect("stdin");
    let input: Value = serde_json::from_str(&input).expect("input: JSON");
    let mut oracle = Oracle::new(&oracle_m0(&input["m0"]));
    let events = input["events"].as_array().expect("events");
    for (t, event) in events.iter().enumerate() {
        let what = format!("event {t}: {event}");
        if let Some(a) = event.get("acquire") {
            let executor = a["executor"].as_str().expect("executor");
            oracle.revoke(executor);
            let (x, view, obs) = oracle
                .acquire(executor, a["worker"].as_str().expect("worker"))
                .unwrap_or_else(|r| panic!("{what}: the oracle refuses: {r:?}"));
            assert_eq!(
                (Some(x), &view, Some(obs)),
                (a["right"].as_u64(), &a["view"], a["observed_at"].as_u64()),
                "{what}: (right, view, observed_at) differ (oracle first)"
            );
        } else if let Some(c) = event.get("commit") {
            let after = oracle
                .commit(
                    c["executor"].as_str().expect("executor"),
                    c["worker"].as_str().expect("worker"),
                    c["right"].as_u64().expect("right"),
                    c["n"].as_u64().expect("n"),
                    &c["steps"],
                )
                .unwrap_or_else(|r| panic!("{what}: the oracle refuses: {r:?}"));
            assert_eq!(after.as_ref().unwrap_or(&Value::Null), &c["view"], "{what}: the views after differ");
            let journal = oracle.snapshot()["journal"].as_array().expect("journal").len() as u64;
            assert_eq!(Some(journal), c["record"].as_u64(), "{what}: the record index differs");
        } else if let Some(r) = event.get("restore") {
            oracle
                .restore(r["prefix"].as_u64().expect("prefix"))
                .unwrap_or_else(|e| panic!("{what}: the oracle refuses: {e:?}"));
        } else {
            panic!("{what}: not an event");
        }
    }
    let mut server = input["snapshot"].clone();
    let mut reference = oracle.snapshot();
    for key in ["rights", "leases"] {
        server.as_object_mut().expect("snapshot").remove(key);
        reference.as_object_mut().expect("snapshot").remove(key);
    }
    assert_eq!(server, reference, "the snapshots differ (server first)");
    println!("{} events agree with the oracle", events.len());
}
