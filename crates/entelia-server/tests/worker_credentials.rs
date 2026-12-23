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
    // its own right works with its own token; the unrestricted token does not use it (E10-06)
    let (st, out) = s.commit(&a, "tools/1", 0, json!([])).await;
    assert_eq!((st, out["reason"].clone()), (StatusCode::FORBIDDEN, json!("other_credential")), "{out}");
    let body =
        json!({"executor": a["executor"], "worker": "tools/1", "right": a["right"], "n": 0, "steps": []});
    let (st, out) = s
        .call(axum::http::Method::POST, "/v1/engine/commit", "/v1/engine/commit", Some(TOOLS), Some(&body))
        .await;
    assert_eq!(st, StatusCode::OK, "{out}");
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

// ---- E-10: Worker credentials held in the store (engine.md §18) ----------------------------------

use axum::http::Method;
use entelia_server::http::{hex, sha256};

const A: &str = "a-secret";
const B: &str = "b-secret";

fn ring4() -> Value {
    common::ring(4, 0)
}

async fn admin(
    s: &Server,
    method: Method,
    template: &str,
    path: &str,
    body: Option<&Value>,
) -> (StatusCode, Value) {
    s.call(method, template, path, Some(common::ADMIN_TOKEN), body).await
}

async fn add(s: &Server, name: &str, token: &str, classes: Option<&[&str]>) -> (StatusCode, Value) {
    let mut body = json!({"name": name, "token_sha256": hex(&sha256(token))});
    if let Some(c) = classes {
        body["classes"] = json!(c);
    }
    admin(s, Method::POST, "/v1/admin/worker-credentials", "/v1/admin/worker-credentials", Some(&body)).await
}

async fn disable(s: &Server, name: &str) -> (StatusCode, Value) {
    let path = format!("/v1/admin/worker-credentials/{name}/disable");
    admin(s, Method::POST, "/v1/admin/worker-credentials/{name}/disable", &path, None).await
}

async fn listed(s: &Server) -> Value {
    s.admin_get("worker-credentials").await
}

async fn post_as(s: &Server, token: &str, op: &str, body: &Value) -> (StatusCode, Value) {
    let path = format!("/v1/engine/{op}");
    s.call(Method::POST, &path, &path, Some(token), Some(body)).await
}

async fn get_as(s: &Server, token: &str, template: &str, path: &str) -> (StatusCode, Value) {
    s.call(Method::GET, template, path, Some(token), None).await
}

fn right_body(a: &Value, worker: &str) -> Value {
    json!({"executor": a["executor"], "worker": worker, "right": a["right"]})
}

/// Every Worker endpoint with `token` on the right `a` of `worker`: the statuses and error bodies.
async fn every_endpoint(s: &Server, token: &str, a: &Value, worker: &str) -> Vec<(StatusCode, Value)> {
    let mut out = vec![
        post_as(s, token, "acquire", &json!({"worker": worker, "lease_ms": 5000})).await,
        post_as(s, token, "acquire", &json!({"worker": worker, "executor": "gen:3", "lease_ms": 5000})).await,
    ];
    let mut commit = right_body(a, worker);
    commit["n"] = json!(0);
    commit["steps"] = json!([]);
    out.push(post_as(s, token, "commit", &commit).await);
    out.push(post_as(s, token, "release", &right_body(a, worker)).await);
    let renew = json!({"worker": worker, "lease_ms": 5000, "rights": [{"executor": a["executor"], "right": a["right"]}]});
    out.push(post_as(s, token, "heartbeat", &renew).await);
    out.push(get_as(s, token, "/v1/engine/rights", &format!("/v1/engine/rights?worker={worker}")).await);
    let outcome = format!("/v1/engine/commits/{}/0", a["right"]);
    out.push(get_as(s, token, "/v1/engine/commits/{right}/{n}", &outcome).await);
    let inputs = format!(
        "/v1/engine/inputs?executor={}&worker={worker}&right={}",
        a["executor"].as_str().unwrap(),
        a["right"]
    );
    out.push(get_as(s, token, "/v1/engine/inputs", &inputs).await);
    let mut output = right_body(a, worker);
    output["key"] = json!("k");
    output["output"] = json!(common::b64(b"o"));
    out.push(post_as(s, token, "outputs", &output).await);
    out
}

#[tokio::test]
async fn credentials_are_added_listed_and_disabled_through_the_admin_api() {
    let s = Server::start(&m0(), |_| {});
    let (st, c) = add(&s, "a", A, Some(&["b.agent", "a.tool", "a.tool"])).await;
    assert_eq!(st, StatusCode::CREATED, "{c}");
    assert_eq!((c["state"].clone(), c["classes"].clone()), (json!("enabled"), json!(["a.tool", "b.agent"])));
    let (st, again) = add(&s, "a", A, Some(&["a.tool", "b.agent"])).await;
    assert_eq!((st, again), (StatusCode::OK, c.clone()));
    // a name or a token used before, or the unrestricted token: 409 exists
    for (name, token) in [("a", B), ("z", A), ("z", common::WORKER_TOKEN)] {
        let (st, e) = add(&s, name, token, None).await;
        assert_eq!((st, e["error"].clone()), (StatusCode::CONFLICT, json!("exists")), "{name}");
    }
    let (st, e) = add(&s, "x/y", B, None).await;
    assert_eq!((st, e["error"].clone()), (StatusCode::BAD_REQUEST, json!("malformed")));
    let body = json!({"name": "b", "token_sha256": "00"});
    let (st, _) =
        admin(&s, Method::POST, "/v1/admin/worker-credentials", "/v1/admin/worker-credentials", Some(&body))
            .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    // acquire under it: the answer and the admin listing name the credential
    let (st, a) = acquire_as(&s, A, json!({"worker": "a/1", "lease_ms": 5000})).await;
    assert_eq!((st, a["credential"].clone()), (StatusCode::OK, json!("a")), "{a}");
    let rights = s.admin_get("rights").await;
    assert_eq!(rights["rights"][0]["credential"], json!("a"));
    let list = listed(&s).await;
    assert_eq!((list["unrestricted_token"].clone(), list["quiesced"].clone()), (json!(true), json!(false)));
    assert_eq!(list["credentials"][0]["rights"][0]["right"], a["right"]);
    // disabled: its right revoked in the same request; permanent; a repeat changes nothing
    let (st, d) = disable(&s, "a").await;
    assert_eq!(st, StatusCode::OK, "{d}");
    assert_eq!(
        (d["credential"]["state"].clone(), d["revoked"].clone()),
        (json!("disabled"), json!([{"executor": a["executor"], "right": a["right"]}]))
    );
    assert!(s.admin_get("rights").await["rights"].as_array().unwrap().is_empty());
    let (st, d2) = disable(&s, "a").await;
    assert_eq!(
        (st, d2["revoked"].clone(), d2["credential"]["disabled_ms"].clone()),
        (StatusCode::OK, json!([]), d["credential"]["disabled_ms"].clone())
    );
    let (st, back) = add(&s, "a", A, Some(&["a.tool", "b.agent"])).await;
    assert_eq!((st, back["state"].clone()), (StatusCode::OK, json!("disabled")));
    let (st, e) = add(&s, "a2", A, None).await;
    assert_eq!((st, e["error"].clone()), (StatusCode::CONFLICT, json!("exists")), "a token is never reused");
    let (st, e) = disable(&s, "nobody").await;
    assert_eq!((st, e["error"].clone()), (StatusCode::NOT_FOUND, json!("unknown_credential")));
}

#[tokio::test]
async fn a_disabled_credential_is_refused_on_every_worker_endpoint() {
    let s = Server::start(&ring4(), |_| {});
    add(&s, "a", A, None).await;
    let (st, a) = acquire_as(&s, A, json!({"worker": "a/1", "executor": "gen:0", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::OK, "{a}");
    // a second server on the store learns of the credential, then of its disable, in the
    // transaction of the request (its cache holds it enabled)
    let other = Server::open(tempfile::tempdir().unwrap(), s.config.clone());
    let (st, _) = get_as(&other, A, "/v1/engine/rights", "/v1/engine/rights?worker=a/1").await;
    assert_eq!(st, StatusCode::OK);
    disable(&s, "a").await;
    for server in [&s, &other] {
        for (st, e) in every_endpoint(server, A, &a, "a/1").await {
            assert_eq!(st, StatusCode::FORBIDDEN, "{e}");
            assert_eq!(
                (e["error"].clone(), e["reason"].clone(), e["credential"].clone()),
                (json!("forbidden"), json!("disabled"), json!("a"))
            );
        }
    }
    // the unrestricted token is not affected
    let (st, t) = s.acquire("w", Some("gen:1"), Some(5000)).await;
    assert_eq!(st, StatusCode::OK, "{t}");
    let (st, _) = s.commit(&t, "w", 0, json!([])).await;
    assert_eq!(st, StatusCode::OK);
}

/// E10-06: neither the unrestricted token nor another credential uses a credential's right, and no
/// credential uses the unrestricted token's.
#[tokio::test]
async fn no_other_credential_uses_a_right() {
    let s = Server::start(&ring4(), |_| {});
    add(&s, "a", A, None).await;
    add(&s, "b", B, None).await;
    let (_, a) = acquire_as(&s, A, json!({"worker": "a", "executor": "gen:0", "lease_ms": 5000})).await;
    // the unrestricted token acts as any Worker name, but not under a's right
    let mut commit = right_body(&a, "a");
    commit["n"] = json!(0);
    commit["steps"] = json!([]);
    let (st, e) = post_as(&s, common::WORKER_TOKEN, "commit", &commit).await;
    assert_eq!((st, e["reason"].clone()), (StatusCode::FORBIDDEN, json!("other_credential")), "{e}");
    let (st, _) = post_as(&s, common::WORKER_TOKEN, "release", &right_body(&a, "a")).await;
    assert_eq!(st, StatusCode::FORBIDDEN);
    // b acts only as its own Workers
    let (st, _) = post_as(&s, B, "commit", &commit).await;
    assert_eq!(st, StatusCode::FORBIDDEN);
    // a right of the unrestricted token, under a Worker name of a's: a does not use it
    let (_, t) = s.acquire("a/x", Some("gen:1"), Some(5000)).await;
    let mut theirs = right_body(&t, "a/x");
    theirs["n"] = json!(0);
    theirs["steps"] = json!([]);
    let (st, e) = post_as(&s, A, "commit", &theirs).await;
    assert_eq!((st, e["reason"].clone()), (StatusCode::FORBIDDEN, json!("other_credential")), "{e}");
    // each its own
    let (st, _) = post_as(&s, A, "commit", &commit).await;
    assert_eq!(st, StatusCode::OK);
    let (st, _) = post_as(&s, common::WORKER_TOKEN, "commit", &theirs).await;
    assert_eq!(st, StatusCode::OK);
}

/// E10-03, E10-04: three servers on one store see one table; it survives their restart; a
/// credential of the initial file stays disabled across restarts.
#[tokio::test]
async fn three_servers_share_the_table_and_it_survives_a_restart() {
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
    let others: Vec<Server> =
        (0..2).map(|_| Server::open(tempfile::tempdir().unwrap(), s.config.clone())).collect();
    let (st, _) = add(&others[0], "a", A, None).await;
    assert_eq!(st, StatusCode::CREATED);
    let (st, a) = acquire_as(&others[1], A, json!({"worker": "a", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::OK, "{a}");
    for server in [&s, &others[0], &others[1]] {
        let names: Vec<Value> = listed(server).await["credentials"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c["name"].clone())
            .collect();
        assert_eq!(names, [json!("a"), json!("tools")]);
    }
    disable(&s, "a").await;
    disable(&others[0], "tools").await;
    for server in [&s, &others[0], &others[1]] {
        let (st, _) = acquire_as(server, A, json!({"worker": "a", "lease_ms": 5000})).await;
        assert_eq!(st, StatusCode::FORBIDDEN);
        let (st, _) = acquire_as(server, TOOLS, json!({"worker": "tools", "lease_ms": 5000})).await;
        assert_eq!(st, StatusCode::FORBIDDEN);
    }
    let before = listed(&s).await;
    drop(others);
    let s = s.restart(|_| {});
    assert_eq!(listed(&s).await, before, "kept across the restart, the initial file's included");
    let (st, _) = acquire_as(&s, TOOLS, json!({"worker": "tools", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::FORBIDDEN, "the initial file does not enable it again");
}

#[tokio::test]
async fn an_initial_credential_unlike_the_stores_refuses_the_start() {
    let s = Server::start(&m0(), |_| {});
    add(&s, "tools", A, None).await;
    let dir = s.config.store.path.parent().unwrap().to_path_buf();
    std::fs::write(dir.join("tools.token"), TOOLS).unwrap();
    std::fs::write(
        dir.join("workers.json"),
        json!({"credentials": [{"name": "tools", "token_file": "tools.token"}]}).to_string(),
    )
    .unwrap();
    let mut config = s.config.clone();
    config.server.worker_credentials_file = Some(dir.join("workers.json"));
    let error = entelia_server::serve::build(config.clone()).err().expect("refused");
    assert!(error.contains("used once"), "{error}");
    // the unrestricted token as an initial credential: refused too
    std::fs::write(dir.join("tools.token"), common::WORKER_TOKEN).unwrap();
    std::fs::write(
        dir.join("workers.json"),
        json!({"credentials": [{"name": "fresh", "token_file": "tools.token"}]}).to_string(),
    )
    .unwrap();
    let error = entelia_server::serve::build(config).err().expect("refused");
    assert!(error.contains("unrestricted"), "{error}");
}

/// E10-08: without the unrestricted token, disabling every credential stops every Worker; with it,
/// the listing says that it is configured and that nothing is quiesced.
#[tokio::test]
async fn quiesced_only_without_the_unrestricted_token() {
    let s = Server::start(&m0(), |_| {});
    add(&s, "a", A, None).await;
    let (st, d) = admin(
        &s,
        Method::POST,
        "/v1/admin/worker-credentials/disable-all",
        "/v1/admin/worker-credentials/disable-all",
        None,
    )
    .await;
    assert_eq!((st, d["disabled"].clone()), (StatusCode::OK, json!(["a"])));
    let list = listed(&s).await;
    assert_eq!((list["unrestricted_token"].clone(), list["quiesced"].clone()), (json!(true), json!(false)));
    let (st, _) = s.acquire("w", None, Some(5000)).await;
    assert_eq!(st, StatusCode::OK, "the unrestricted token still acts: not quiesced");

    let s = s.restart(|c| c.server.unrestricted_worker_token = false);
    let (st, _) = s.acquire("w", None, Some(5000)).await;
    assert_eq!(st, StatusCode::UNAUTHORIZED, "no unrestricted token");
    let list = listed(&s).await;
    assert_eq!((list["unrestricted_token"].clone(), list["quiesced"].clone()), (json!(false), json!(true)));
    add(&s, "b", B, None).await;
    assert_eq!(listed(&s).await["quiesced"], json!(false));
    let (st, _) = acquire_as(&s, B, json!({"worker": "b", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::OK);
    disable(&s, "b").await;
    assert_eq!(listed(&s).await["quiesced"], json!(true));
}

#[tokio::test]
async fn without_the_unrestricted_token_its_file_is_neither_read_nor_created() {
    let dir = tempfile::tempdir().unwrap();
    let mut c = common::config_in(dir.path());
    std::fs::remove_file(&c.server.worker_token_file).unwrap();
    c.server.unrestricted_worker_token = false;
    let store = entelia_store_sqlite::SqliteStore::create(&c.store.path).unwrap();
    let m0 = entelia_server::wire::parse_initial(&m0().to_string()).unwrap();
    entelia_server::http::ServerEngine::init(
        &store,
        &entelia_server::serve::scheduler(&c),
        &entelia_engine::clock::SystemClock,
        &m0,
    )
    .unwrap();
    drop(store);
    entelia_server::serve::build(c.clone()).unwrap();
    assert!(!c.server.worker_token_file.exists());
}

/// E10-10: after the store is replaced by an older backup, a credential disabled after the backup
/// is enabled there; the recovery step (`disable-all`) refuses it again.
#[tokio::test]
async fn after_a_restore_from_backup_the_recovery_step_refuses_old_credentials() {
    let s = Server::start(&ring4(), |_| {});
    add(&s, "a", A, None).await;
    let backup = s.dir.path().join("backup.db");
    entelia_store_sqlite::SqliteStore::backup(&s.config.store.path, &backup).unwrap();
    disable(&s, "a").await;
    // disaster recovery: the backup replaces the store
    let s = s.restart(|c| c.store.path = backup.clone());
    let (st, _) = acquire_as(&s, A, json!({"worker": "a", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::OK, "the backup has it enabled");
    let (st, d) = admin(
        &s,
        Method::POST,
        "/v1/admin/worker-credentials/disable-all",
        "/v1/admin/worker-credentials/disable-all",
        None,
    )
    .await;
    assert_eq!(
        (st, d["disabled"].clone(), d["revoked"].as_array().unwrap().len()),
        (StatusCode::OK, json!(["a"]), 1)
    );
    let (st, e) = acquire_as(&s, A, json!({"worker": "a", "lease_ms": 5000})).await;
    assert_eq!((st, e["reason"].clone()), (StatusCode::FORBIDDEN, json!("disabled")));
    // fresh credentials only
    let (st, _) = add(&s, "a-new", A, None).await;
    assert_eq!(st, StatusCode::CONFLICT);
    let (st, _) = add(&s, "c", B, None).await;
    assert_eq!(st, StatusCode::CREATED);
    let (st, _) = acquire_as(&s, B, json!({"worker": "c", "lease_ms": 5000})).await;
    assert_eq!(st, StatusCode::OK);
}
