//! The server on a full disk and on a damaged store (`store-sqlite.md` §5.1, §5.2; directive gate
//! G1, E-05). A full disk (`SQLITE_FULL` from every `write`, through the fault-injecting VFS of
//! `entelia-sqlite-faults`) makes requests answer `503` (`store_unavailable` or `outcome_unknown`),
//! changes nothing, and does not stop the server; once space is back the server answers, and the
//! store verifies. A damaged record, meta, receipt, input or output row is `Corrupt` at the first
//! request that reads it: that request answers `outcome_unknown`, the server stops serving, and its
//! loop ends with an error, never answering from the damaged data.
//!
//! The VFS wrapper is the process's default VFS; this file is its own test binary.

mod common;

use std::sync::Arc;
use std::time::Duration;

use axum::http::Method;
use axum::http::StatusCode;
use common::{Server, WORKER_TOKEN, b64, payload, ring};
use entelia_sqlite_faults::{arm_full, disarm, register};
use serde_json::{Value, json};

fn comp(key: &str) -> Value {
    json!([{"op": "comp", "data": payload(&[key])}])
}

/// The fault plan is global, and every store of this binary goes through the wrapper.
static SERIAL: tokio::sync::Mutex<()> = tokio::sync::Mutex::const_new(());

/// A commit of `gen:0` whose computation makes its data `key`.
async fn commit(s: &Server, key: &str) -> (StatusCode, Value) {
    let (status, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    assert_eq!(status, StatusCode::OK, "{a}");
    let answer = s.commit(&a, "w", 0, comp(key)).await;
    s.release(&a, "w").await;
    answer
}

fn journal_length(s: &Server) -> u64 {
    s.app.engine.position().unwrap().1
}

#[tokio::test(flavor = "multi_thread")]
async fn a_full_disk_refuses_requests_without_stopping_and_the_server_recovers() {
    let _serial = SERIAL.lock().await;
    register();
    let s = Server::start(&ring(2, 0), |_| {});
    assert_eq!(commit(&s, "before").await.0, StatusCode::OK);
    let length = journal_length(&s);
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;

    arm_full(1);
    let (status, body) = s.commit(&a, "w", 0, comp("while-full")).await;
    assert_eq!(status, StatusCode::SERVICE_UNAVAILABLE, "{body}");
    assert!(matches!(body["error"].as_str(), Some("store_unavailable" | "outcome_unknown")), "{body}");
    // Still full: every request that writes, or reads past an undecided commit, is refused.
    let (status, body) = s.acquire("other", Some("gen:1"), Some(60_000)).await;
    assert_eq!(status, StatusCode::SERVICE_UNAVAILABLE, "{body}");
    assert!(!s.app.stopped.load(std::sync::atomic::Ordering::SeqCst), "a full disk does not stop the server");
    assert!(entelia_sqlite_faults::disarm(), "the disk was full");

    // Space is back: the commit was not applied (decided absent); it is applied when sent again.
    let outcome = s.app.engine.outcome(a["right"].as_u64().unwrap(), 0).unwrap();
    assert!(matches!(outcome, entelia_engine::engine::Outcome::NotApplied { .. }), "{outcome:?}");
    assert_eq!(journal_length(&s), length);
    let (status, body) = s.commit(&a, "w", 0, comp("while-full")).await;
    assert_eq!(status, StatusCode::OK, "{body}");
    assert_eq!(journal_length(&s), length + 1);
    s.app.engine.verify().unwrap();
    disarm();
}

/// Starts serving `s`; returns the serving task.
async fn serving(s: &Server) -> tokio::task::JoinHandle<std::io::Result<()>> {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    tokio::spawn(entelia_server::serve::serve(Arc::clone(&s.app), listener))
}

async fn stops(s: &Server, serving: tokio::task::JoinHandle<std::io::Result<()>>) {
    let (status, body) = s.acquire("w", Some("gen:1"), Some(60_000)).await;
    assert_eq!(
        (status, body["error"].as_str()),
        (StatusCode::SERVICE_UNAVAILABLE, Some("store_unavailable"))
    );
    let result =
        tokio::time::timeout(Duration::from_secs(10), serving).await.expect("the server stops").unwrap();
    assert!(result.unwrap_err().to_string().contains("verify"));
}

fn damage(s: &Server, sql: &str) {
    let raw = rusqlite::Connection::open(&s.config.store.path).unwrap();
    assert_eq!(raw.execute(sql, []).unwrap(), 1, "{sql}");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_damaged_record_stops_the_server_at_the_first_read_of_it() {
    let _serial = SERIAL.lock().await;
    let s = Server::start(&ring(2, 0), |_| {});
    for key in ["one", "two", "three"] {
        assert_eq!(commit(&s, key).await.0, StatusCode::OK);
    }
    let serving = serving(&s).await;
    damage(&s, "UPDATE record SET generation = generation + 1 WHERE idx = 2");
    // Requests that do not read the record are served as before.
    assert_eq!(commit(&s, "four").await.0, StatusCode::OK);
    let (status, body) = s
        .call(
            axum::http::Method::GET,
            "/v1/admin/journal",
            "/v1/admin/journal?from=1",
            Some(common::ADMIN_TOKEN),
            None,
        )
        .await;
    assert_eq!(
        (status, body["error"].as_str()),
        (StatusCode::SERVICE_UNAVAILABLE, Some("outcome_unknown")),
        "{body}"
    );
    stops(&s, serving).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_damaged_meta_row_stops_the_server_at_the_next_request() {
    let _serial = SERIAL.lock().await;
    let s = Server::start(&ring(2, 0), |_| {});
    assert_eq!(commit(&s, "one").await.0, StatusCode::OK);
    let serving = serving(&s).await;
    damage(&s, "UPDATE meta SET next_right = next_right - 1");
    let (status, body) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    assert_eq!(
        (status, body["error"].as_str()),
        (StatusCode::SERVICE_UNAVAILABLE, Some("outcome_unknown")),
        "{body}"
    );
    stops(&s, serving).await;
}

/// Asserts that a request answered `outcome_unknown` (`503`), as a `Corrupt` read does.
fn outcome_unknown((status, body): (StatusCode, Value)) {
    assert_eq!(
        (status, body["error"].as_str()),
        (StatusCode::SERVICE_UNAVAILABLE, Some("outcome_unknown")),
        "{body}"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_damaged_receipt_stops_the_server_at_the_first_read_of_it() {
    let _serial = SERIAL.lock().await;
    let s = Server::start(&ring(2, 0), |_| {});
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    assert_eq!(s.commit(&a, "w", 0, comp("one")).await.0, StatusCode::OK);
    let serving = serving(&s).await;
    // The receipt now names another record: an `outcome` from it would be false.
    damage(&s, "UPDATE receipt SET idx = idx + 1");
    let path = format!("/v1/engine/commits/{}/0", a["right"]);
    let template = "/v1/engine/commits/{right}/{n}";
    outcome_unknown(s.call(Method::GET, template, &path, Some(WORKER_TOKEN), None).await);
    stops(&s, serving).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_damaged_input_stops_the_server_at_the_first_read_of_it() {
    let _serial = SERIAL.lock().await;
    let s = Server::start(&ring(2, 1), |_| {});
    s.alias_token("x0", "x0-secret");
    let input = serde_json::json!({"input": b64(b"hello")});
    let template = "/v1/external/{alias}/inputs";
    let (status, _) =
        s.call(Method::POST, template, "/v1/external/x0/inputs", Some("x0-secret"), Some(&input)).await;
    assert_eq!(status, StatusCode::ACCEPTED);
    let serving = serving(&s).await;
    damage(&s, "UPDATE input SET body = CAST('hellp' AS BLOB)");
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    let q = format!("/v1/engine/inputs?executor=gen:0&worker=w&right={}", a["right"]);
    outcome_unknown(s.call(Method::GET, "/v1/engine/inputs", &q, Some(WORKER_TOKEN), None).await);
    stops(&s, serving).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_damaged_output_stops_the_server_at_the_first_read_of_it() {
    let _serial = SERIAL.lock().await;
    let s = Server::start(&ring(2, 1), |_| {});
    s.alias_token("x0", "x0-secret");
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    let out = serde_json::json!({"executor": "gen:0", "worker": "w", "right": a["right"], "key": "k1", "output": b64(b"bye")});
    assert_eq!(s.engine_post("outputs", &out).await.1, serde_json::json!({"stored": true}));
    let serving = serving(&s).await;
    damage(&s, "UPDATE output SET key = 'k2'");
    let (template, path) = ("/v1/external/{alias}/outputs", "/v1/external/x0/outputs?after=0");
    outcome_unknown(s.call(Method::GET, template, path, Some("x0-secret"), None).await);
    stops(&s, serving).await;
}
