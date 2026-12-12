//! Scoped Worker credentials (api.md §2.1; production.md A5): a credential acquires only executors
//! of its classes and acts only as its own Workers; the unscoped token keeps working.

mod common;

use axum::http::StatusCode;
use common::{Server, payload};
use serde_json::{Value, json};

/// Typed-state data `{"type": τ, "state": 0}` in deterministic CBOR (classify.rs).
fn typed(t: &str) -> Value {
    let mut m = vec![0xa2, 0x64, b't', b'y', b'p', b'e', 0x60 | u8::try_from(t.len()).unwrap()];
    m.extend_from_slice(t.as_bytes());
    m.extend_from_slice(&[0x65, b's', b't', b'a', b't', b'e', 0x00]);
    json!([{"msg": common::b64(&m), "count": 1}])
}

fn m0() -> Value {
    json!({
        "executors": [{"id": 0, "data": typed("a.tool")}, {"id": 1, "data": typed("b.agent")}],
        "channels": [{"id": 0, "plus": {"owner": 0, "payload": payload(&["hi"])}, "minus": {"owner": 1, "payload": []}}],
        "exposure": {},
    })
}

const TOOLS: &str = "tools-secret";

async fn acquire_as(s: &Server, token: &str, body: Value) -> (StatusCode, Value) {
    s.call(axum::http::Method::POST, "/v1/engine/acquire", "/v1/engine/acquire", Some(token), Some(&body))
        .await
}

#[tokio::test]
async fn a_scoped_credential_acquires_only_its_classes_as_its_own_workers() {
    let s = Server::start(&m0(), |c| {
        let dir = c.store.path.parent().unwrap().to_path_buf();
        std::fs::write(dir.join("tools.token"), TOOLS).unwrap();
        std::fs::write(
            dir.join("workers.json"),
            json!({"credentials": [{"name": "tools", "token_file": "tools.token", "classes": ["a.tool"]}]})
                .to_string(),
        )
        .unwrap();
        c.server.worker_credentials_file = Some(dir.join("workers.json"));
    });
    // an offer lists only its classes
    let (st, a) = acquire_as(&s, TOOLS, json!({"worker": "tools/1", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::OK, "{a}");
    assert_eq!(a["executor"], json!("gen:0"));
    let (st, _) = acquire_as(&s, TOOLS, json!({"worker": "tools/2", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::NO_CONTENT); // b.agent is outside its classes
    let (st, _) =
        acquire_as(&s, TOOLS, json!({"worker": "tools/2", "lease_ms": 5000, "types": ["b.agent"]})).await;
    assert_eq!(st, StatusCode::NO_CONTENT);
    // a named acquire of another class is refused
    let (st, e) =
        acquire_as(&s, TOOLS, json!({"worker": "tools/2", "executor": "gen:1", "lease_ms": 5000})).await;
    assert_eq!((st, e["error"].clone()), (StatusCode::FORBIDDEN, json!("forbidden")));
    // it acts only as its own Workers
    let (st, _) = acquire_as(&s, TOOLS, json!({"worker": "agents", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::FORBIDDEN);
    let (st, _) = acquire_as(&s, TOOLS, json!({"worker": "toolsmith", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::FORBIDDEN);
    // the unscoped token still acquires anything, and its right is not the scoped credential's
    let (st, b) = s.acquire("w", Some("gen:1"), Some(5000)).await;
    assert_eq!(st, StatusCode::OK, "{b}");
    let body = json!({"executor": b["executor"], "worker": "w", "right": b["right"], "n": 0, "steps": []});
    let (st, _) = s
        .call(axum::http::Method::POST, "/v1/engine/commit", "/v1/engine/commit", Some(TOOLS), Some(&body))
        .await;
    assert_eq!(st, StatusCode::FORBIDDEN);
    // its own right works as before
    let (st, out) = s.commit(&a, "tools/1", 0, json!([])).await;
    assert_ne!(st, StatusCode::FORBIDDEN, "{out}");
}

#[tokio::test]
async fn credentials_are_checked_at_start() {
    let dir = tempfile::tempdir().unwrap();
    let mut c = common::config_in(dir.path());
    std::fs::write(
        dir.path().join("workers.json"),
        json!({"credentials": [
        {"name": "a/b", "token_file": "t"}]})
        .to_string(),
    )
    .unwrap();
    c.server.worker_credentials_file = Some(dir.path().join("workers.json"));
    let store = entelia_store_sqlite::SqliteStore::create(&c.store.path).unwrap();
    drop(store);
    assert!(entelia_server::serve::build(c).is_err_and(|e| e.contains("no '/'")));
}
