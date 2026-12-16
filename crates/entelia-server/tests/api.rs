//! Every operation of the API (`api.md` §3–§5), its successes and its errors, each response checked
//! against `api/openapi.yaml` (tests/common).

mod common;

use axum::http::{Method, StatusCode};
use common::{ADMIN_TOKEN, Server, WORKER_TOKEN, b64, payload, ring};
use serde_json::{Value, json};

fn ep(k: u64, sign: &str) -> Value {
    json!({"chan": {"init": k}, "sign": sign})
}

#[tokio::test(flavor = "multi_thread")]
async fn engine_operations() {
    let s = Server::start(&ring(3, 0), |_| {});

    // Offered acquire: gen:0 first (fair, arrival order), with its view and a lease.
    let (status, a) = s.acquire("w1", None, Some(60_000)).await;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(a["executor"], "gen:0");
    assert_eq!(
        (a["right"].as_u64(), a["n"].as_u64(), a["observed_at"].as_u64()),
        (Some(0), Some(0), Some(0))
    );
    assert_eq!(a["view"]["data"], payload(&["e0"]));
    assert_eq!(
        a["view"]["endpoints"],
        json!([{"ep": ep(0, "+"), "incoming": []}, {"ep": ep(2, "-"), "incoming": []}])
    );
    assert!(a["lease_expires_ms"].as_u64().unwrap() > 0);

    // Named acquire: premises in order.
    assert_eq!(s.acquire("w2", Some("gen:9"), Some(60_000)).await.1["error"], "not_live");
    let (status, e) = s.acquire("w2", Some("gen:0"), Some(60_000)).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::CONFLICT, Some("right_held")));

    // Commit: write `m` toward gen:1; the result view is the local result.
    let steps = json!([
        {"op": "comp", "data": payload(&["e0", "m"])},
        {"op": "write", "ep": ep(0, "+"), "rest": payload(&["e0"]), "value": payload(&["m"])},
    ]);
    let (status, c) = s.commit(&a, "w1", 0, steps.clone()).await;
    assert_eq!(status, StatusCode::OK, "{c}");
    assert_eq!(
        (c["record"].as_u64(), c["generation"].as_u64(), c["n"].as_u64()),
        (Some(1), Some(0), Some(1))
    );
    assert_eq!(c["inputs_ignored"], json!([]));
    // The same (right, n) again: stale; its outcome is applied.
    assert_eq!(s.commit(&a, "w1", 0, steps).await.1["error"], "stale_right");
    let path = format!("/v1/engine/commits/{}/0", a["right"]);
    let (_, outcome) =
        s.call(Method::GET, "/v1/engine/commits/{right}/{n}", &path, Some(WORKER_TOKEN), None).await;
    assert_eq!(outcome, json!({"status": "applied", "record": 1, "generation": 0}));
    let path = format!("/v1/engine/commits/{}/5", a["right"]);
    let (_, outcome) =
        s.call(Method::GET, "/v1/engine/commits/{right}/{n}", &path, Some(WORKER_TOKEN), None).await;
    assert_eq!(outcome, json!({"status": "not_applied", "possible": true}));

    // An illegal step: 422 with its index and premise.
    let bad = json!([{"op": "read", "ep": ep(2, "-"), "rest": [], "value": payload(&["nothing"])}]);
    let (status, e) = s.commit(&a, "w1", 1, bad).await;
    assert_eq!(status, StatusCode::UNPROCESSABLE_ENTITY);
    assert_eq!(
        (e["error"].as_str(), e["index"].as_u64(), e["premise"].as_str()),
        (Some("illegal_step"), Some(1), Some("payload_mismatch"))
    );

    // Heartbeat renews; rights lists it; release ends it; heartbeat then reports it ended.
    let r = json!({"executor": a["executor"], "right": a["right"]});
    let (status, h) =
        s.engine_post("heartbeat", &json!({"worker": "w1", "lease_ms": 30_000, "rights": [r]})).await;
    assert_eq!((status, h), (StatusCode::OK, json!({"ended": []})));
    let (_, rights) = s
        .call(Method::GET, "/v1/engine/rights", "/v1/engine/rights?worker=w1", Some(WORKER_TOKEN), None)
        .await;
    assert_eq!(rights["rights"][0]["n"], 1);
    assert_eq!(s.release(&a, "w1").await, StatusCode::NO_CONTENT);
    assert_eq!(s.release(&a, "w1").await, StatusCode::CONFLICT);
    let (_, h) =
        s.engine_post("heartbeat", &json!({"worker": "w1", "lease_ms": 30_000, "rights": [r]})).await;
    assert_eq!(h, json!({"ended": [r]}));

    // gen:1 now has `m` arriving; an empty commit, then a release with a hint.
    let (_, b) = s.acquire("w1", Some("gen:1"), Some(60_000)).await;
    assert_eq!(b["view"]["endpoints"][0]["incoming"], payload(&["m"]));
    let (status, c) = s.commit(&b, "w1", 0, json!([])).await;
    assert_eq!((status, c["record"].as_u64()), (StatusCode::OK, Some(2)));
    let release = json!({"executor": "gen:1", "worker": "w1", "right": b["right"], "retry_after_ms": 50});
    assert_eq!(s.engine_post("release", &release).await.0, StatusCode::NO_CONTENT);
    // gen:1 declared its context and nothing changed: not executable.
    assert_eq!(s.acquire("w1", Some("gen:1"), Some(60_000)).await.1["error"], "not_executable");
}

#[tokio::test(flavor = "multi_thread")]
async fn term_ends_the_execution() {
    // One executor owning both ends of init(0): it may close it and end.
    let m0 = json!({"executors": [{"id": 0, "data": []}], "channels": [{"id": 0, "plus": {"owner": 0, "payload": []}, "minus": {"owner": 0, "payload": []}}]});
    let s = Server::start(&m0, |_| {});
    let (_, a) = s.acquire("w", None, Some(60_000)).await;
    let (status, c) =
        s.commit(&a, "w", 0, json!([{"op": "close", "chan": {"init": 0}}, {"op": "term"}])).await;
    assert_eq!(status, StatusCode::OK, "{c}");
    assert_eq!(c, json!({"record": 1, "generation": 0, "ended": true, "inputs_ignored": []}));
    let journal = s.admin_get("journal").await;
    assert_eq!(
        journal["records"][0]["steps"],
        json!([{"op": "close", "chan": {"init": 0}}, {"op": "term", "actor": "gen:0"}])
    );
    assert_eq!(s.admin_get("executors").await, json!({"executors": []}));
}

#[tokio::test(flavor = "multi_thread")]
async fn external_inputs_and_outputs() {
    let s = Server::start(&ring(2, 1), |_| {});
    s.alias_token("x0", "x0-secret");
    let path = "/v1/external/x0/inputs";
    let template = "/v1/external/{alias}/inputs";
    // The alias token, not another.
    let input = json!({"input": b64(b"hello")});
    assert_eq!(
        s.call(Method::POST, template, path, Some(WORKER_TOKEN), Some(&input)).await.0,
        StatusCode::UNAUTHORIZED
    );
    let (status, id) = s.call(Method::POST, template, path, Some("x0-secret"), Some(&input)).await;
    assert_eq!(status, StatusCode::ACCEPTED);
    let id = id["id"].as_u64().unwrap();
    let status_path = format!("/v1/external/x0/inputs/{id}");
    let status_template = "/v1/external/{alias}/inputs/{id}";
    let (_, st) = s.call(Method::GET, status_template, &status_path, Some("x0-secret"), None).await;
    assert_eq!(st, json!({"status": "pending"}));

    // The holder of gen:0 reads the input, takes it in, posts an output.
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    let q = format!("/v1/engine/inputs?executor=gen:0&worker=w&right={}", a["right"]);
    let (_, inputs) = s.call(Method::GET, "/v1/engine/inputs", &q, Some(WORKER_TOKEN), None).await;
    assert_eq!(inputs["inputs"][0]["input"], b64(b"hello"));
    let body = json!({"executor": "gen:0", "worker": "w", "right": a["right"], "n": 0,
        "steps": [{"op": "comp", "data": payload(&["e0", "hello"])}], "inputs": [id, 999]});
    let (status, c) = s.engine_post("commit", &body).await;
    assert_eq!((status, &c["inputs_ignored"]), (StatusCode::OK, &json!([999])));
    let (_, st) = s.call(Method::GET, status_template, &status_path, Some("x0-secret"), None).await;
    assert_eq!(st, json!({"status": "committed", "record": 1, "generation": 0}));
    let out =
        json!({"executor": "gen:0", "worker": "w", "right": a["right"], "key": "k1", "output": b64(b"bye")});
    assert_eq!(s.engine_post("outputs", &out).await.1, json!({"stored": true}));
    assert_eq!(s.engine_post("outputs", &out).await.1, json!({"stored": false}));
    let (_, outputs) = s
        .call(
            Method::GET,
            "/v1/external/{alias}/outputs",
            "/v1/external/x0/outputs?after=0",
            Some("x0-secret"),
            None,
        )
        .await;
    assert_eq!(outputs["outputs"][0]["output"], b64(b"bye"));
    assert_eq!(outputs["outputs"][0]["seq"], 1);
    // Unknown input; an alias without a token file is unauthorized.
    let (status, e) =
        s.call(Method::GET, status_template, "/v1/external/x0/inputs/77", Some("x0-secret"), None).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::NOT_FOUND, Some("unknown_input")));
    assert_eq!(
        s.call(Method::POST, template, "/v1/external/x9/inputs", Some("x0-secret"), Some(&input)).await.0,
        StatusCode::UNAUTHORIZED
    );
    // A token file for an unbound alias: unknown_alias.
    s.alias_token("x9", "x9-secret");
    let (status, e) =
        s.call(Method::POST, template, "/v1/external/x9/inputs", Some("x9-secret"), Some(&input)).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::NOT_FOUND, Some("unknown_alias")));
}

/// Forget (api.md §5) and output acknowledgement (§4): the answers below the horizon, and the
/// documented forms of every response.
#[tokio::test(flavor = "multi_thread")]
async fn forget_and_acknowledgement() {
    let s = Server::start(&ring(2, 1), |_| {});
    s.alias_token("x0", "x0-secret");
    let mut rights = Vec::new();
    for i in 0..4 {
        let cre = if i % 2 == 0 { "gen:1" } else { "gen:0" }; // gen:0, exposed as x0, is held last
        let (_, a) = s.acquire("w", Some(cre), Some(60_000)).await;
        let steps = json!([{"op": "comp", "data": payload(&[&format!("e{}", i % 2), &format!("v{i}")])}]);
        assert_eq!(s.commit(&a, "w", 0, steps).await.0, StatusCode::OK);
        if i < 3 {
            assert_eq!(s.release(&a, "w").await, StatusCode::NO_CONTENT);
        }
        rights.push(a);
    }
    let f = "/v1/admin/forget";
    let (status, _) = s.call(Method::POST, f, f, Some(ADMIN_TOKEN), Some(&json!({"before": 2}))).await;
    assert_eq!(status, StatusCode::BAD_REQUEST, "the generation is required");
    let other = json!({"before": 2, "expected_generation": 1});
    let (status, e) = s.call(Method::POST, f, f, Some(ADMIN_TOKEN), Some(&other)).await;
    assert_eq!(
        (status, e["error"].as_str(), &e["generation"]),
        (StatusCode::CONFLICT, Some("generation_changed"), &json!(0))
    );
    assert_eq!(s.snapshot().await["horizon"], 0);
    let (status, e) = s
        .call(Method::POST, f, f, Some(ADMIN_TOKEN), Some(&json!({"before": 9, "expected_generation": 0})))
        .await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::UNPROCESSABLE_ENTITY, Some("bad_prefix")));
    for _ in 0..2 {
        let (status, body) = s
            .call(
                Method::POST,
                f,
                f,
                Some(ADMIN_TOKEN),
                Some(&json!({"before": 2, "expected_generation": 0})),
            )
            .await;
        assert_eq!(
            (status, body),
            (StatusCode::OK, json!({"horizon": 2, "generation": 0, "journal_length": 4}))
        );
    }
    let snapshot = s.snapshot().await;
    assert_eq!(snapshot["horizon"], 2);
    assert_eq!(
        snapshot["journal"].as_array().unwrap().iter().map(|r| r["index"].clone()).collect::<Vec<_>>(),
        [3, 4]
    );
    let r = "/v1/admin/restore";
    let (status, e) = s.call(Method::POST, r, r, Some(ADMIN_TOKEN), Some(&json!({"prefix": 1}))).await;
    assert_eq!(
        (status, e["error"].as_str(), &e["horizon"]),
        (StatusCode::UNPROCESSABLE_ENTITY, Some("beyond_retention"), &json!(2))
    );
    let (status, e) = s
        .call(Method::GET, "/v1/admin/journal", "/v1/admin/journal?from=1&limit=10", Some(ADMIN_TOKEN), None)
        .await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::UNPROCESSABLE_ENTITY, Some("beyond_retention")));
    let (status, e) = s
        .call(Method::GET, "/v1/admin/snapshot", "/v1/admin/snapshot?prefix=1", Some(ADMIN_TOKEN), None)
        .await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::UNPROCESSABLE_ENTITY, Some("beyond_retention")));
    let outcome = |a: &Value| format!("/v1/engine/commits/{}/0", a["right"]);
    let t = "/v1/engine/commits/{right}/{n}";
    let (_, o) = s.call(Method::GET, t, &outcome(&rights[0]), Some(WORKER_TOKEN), None).await;
    assert_eq!(o, json!({"status": "beyond_retention", "horizon": 2}));
    let (_, o) = s.call(Method::GET, t, &outcome(&rights[2]), Some(WORKER_TOKEN), None).await;
    assert_eq!(o, json!({"status": "applied", "record": 3, "generation": 0}));

    // Outputs of the exposed executor, acknowledged.
    let out = |key: &str| json!({"executor": "gen:0", "worker": "w", "right": rights[3]["right"], "key": key, "output": b64(b"o")});
    for key in ["k1", "k2"] {
        assert_eq!(s.engine_post("outputs", &out(key)).await.1, json!({"stored": true}));
    }
    let a = "/v1/external/{alias}/outputs/ack";
    let (status, body) = s
        .call(Method::POST, a, "/v1/external/x0/outputs/ack", Some("x0-secret"), Some(&json!({"through": 1})))
        .await;
    assert_eq!((status, body), (StatusCode::OK, json!({"deleted": 1})));
    let (_, outputs) = s
        .call(
            Method::GET,
            "/v1/external/{alias}/outputs",
            "/v1/external/x0/outputs?after=0",
            Some("x0-secret"),
            None,
        )
        .await;
    assert_eq!(outputs["outputs"].as_array().unwrap().len(), 1);
    assert_eq!(s.engine_post("outputs", &out("k1")).await.1, json!({"stored": false}));
}

#[tokio::test(flavor = "multi_thread")]
async fn admin_operations() {
    let s = Server::start(&ring(3, 0), |_| {});
    let (_, a) = s.acquire("w", Some("gen:2"), Some(60_000)).await;
    let steps = json!([{"op": "comp", "data": payload(&["e2", "x"])}]);
    assert_eq!(s.commit(&a, "w", 0, steps).await.0, StatusCode::OK);

    let executable = s.admin_get("executable").await;
    assert!(
        executable["executable"]
            .as_array()
            .unwrap()
            .contains(&json!({"executor": "gen:2", "right_held": true}))
    );
    let rights = s.admin_get("rights?worker=w").await;
    assert_eq!(rights["rights"][0]["executor"], "gen:2");
    assert_eq!(rights["rights"][0]["n"], 1);
    assert!(rights["rights"][0]["lease_expires_ms"].is_u64());
    assert_eq!(s.admin_get("rights?worker=other").await, json!({"rights": []}));
    assert_eq!(s.admin_get("channels").await["channels"].as_array().unwrap().len(), 3);
    let journal = s.admin_get("journal?from=1&limit=10").await;
    assert_eq!((journal["generation"].as_u64(), journal["journal_length"].as_u64()), (Some(0), Some(1)));

    // Exposure: bind, conflicting alias for the same executor, unbind.
    let put = |alias: &str| format!("/v1/admin/exposure/{alias}");
    let t = "/v1/admin/exposure/{alias}";
    let (status, _) =
        s.call(Method::PUT, t, &put("user"), Some(ADMIN_TOKEN), Some(&json!({"executor": "gen:1"}))).await;
    assert_eq!(status, StatusCode::NO_CONTENT);
    let (status, e) =
        s.call(Method::PUT, t, &put("other"), Some(ADMIN_TOKEN), Some(&json!({"executor": "gen:1"}))).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::CONFLICT, Some("alias_in_use")));
    let (status, e) =
        s.call(Method::PUT, t, &put("ghost"), Some(ADMIN_TOKEN), Some(&json!({"executor": "gen:7"}))).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::NOT_FOUND, Some("not_live")));
    assert_eq!(
        s.call(Method::DELETE, t, &put("user"), Some(ADMIN_TOKEN), None).await.0,
        StatusCode::NO_CONTENT
    );

    // Revoke ends the right; revoking again succeeds.
    let revoke = json!({"executor": "gen:2"});
    for _ in 0..2 {
        let (status, _) = s
            .call(Method::POST, "/v1/admin/revoke", "/v1/admin/revoke", Some(ADMIN_TOKEN), Some(&revoke))
            .await;
        assert_eq!(status, StatusCode::NO_CONTENT);
    }
    assert_eq!(s.admin_get("rights").await, json!({"rights": []}));

    // Restore: a bad prefix, then to 0.
    let r = "/v1/admin/restore";
    let (status, e) = s.call(Method::POST, r, r, Some(ADMIN_TOKEN), Some(&json!({"prefix": 5}))).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::UNPROCESSABLE_ENTITY, Some("bad_prefix")));
    let (status, body) = s.call(Method::POST, r, r, Some(ADMIN_TOKEN), Some(&json!({"prefix": 0}))).await;
    assert_eq!((status, body), (StatusCode::OK, json!({"generation": 1, "journal_length": 0})));
    let path = format!("/v1/engine/commits/{}/0", a["right"]);
    let (_, outcome) =
        s.call(Method::GET, "/v1/engine/commits/{right}/{n}", &path, Some(WORKER_TOKEN), None).await;
    assert_eq!(outcome, json!({"status": "rolled_back", "record": 1, "generation": 0}));
    let snapshot = s.snapshot().await;
    assert_eq!((snapshot["generation"].as_u64(), snapshot["issued"].as_u64()), (Some(1), Some(1)));
}

/// The exposure listing and the state after a journal prefix: both read only; the prefix state is
/// the snapshot's executors and channels at that length, and nothing else.
#[tokio::test(flavor = "multi_thread")]
async fn exposure_listing_and_snapshot_at_a_prefix() {
    let s = Server::start(&ring(3, 1), |_| {});
    let at_m0 = s.snapshot().await;
    let (_, a) = s.acquire("w", Some("gen:2"), Some(60_000)).await;
    let steps = json!([{"op": "comp", "data": payload(&["e2", "x"])}]);
    assert_eq!(s.commit(&a, "w", 0, steps).await.0, StatusCode::OK);
    let at_one = s.snapshot().await;
    assert_ne!(at_m0["executors"], at_one["executors"]);

    let logical = |v: &Value| (v["executors"].clone(), v["channels"].clone());
    for (prefix, expected) in [(0, &at_m0), (1, &at_one)] {
        let state = s.admin_get(&format!("snapshot?prefix={prefix}")).await;
        assert_eq!(logical(&state), logical(expected), "prefix {prefix}");
        assert_eq!(
            (&state["generation"], &state["journal_length"], &state["prefix"]),
            (&json!(0), &json!(1), &json!(prefix))
        );
        for absent in ["journal", "rights", "issued", "executable"] {
            assert!(state.get(absent).is_none(), "{absent}");
        }
    }
    let t = "/v1/admin/snapshot";
    let (status, e) = s.call(Method::GET, t, &format!("{t}?prefix=2"), Some(ADMIN_TOKEN), None).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::UNPROCESSABLE_ENTITY, Some("bad_prefix")));
    let (status, e) = s.call(Method::GET, t, &format!("{t}?prefix=one"), Some(ADMIN_TOKEN), None).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::BAD_REQUEST, Some("malformed")));
    assert_eq!(s.snapshot().await, at_one, "nothing written");

    // Exposure: listed by alias, after bind and unbind, and kept by a restore.
    assert_eq!(
        s.admin_get("exposure").await,
        json!({"generation": 0, "exposure": [{"alias": "x0", "executor": "gen:0"}]})
    );
    let bind = "/v1/admin/exposure/{alias}";
    let (status, _) = s
        .call(
            Method::PUT,
            bind,
            "/v1/admin/exposure/a1",
            Some(ADMIN_TOKEN),
            Some(&json!({"executor": "gen:2"})),
        )
        .await;
    assert_eq!(status, StatusCode::NO_CONTENT);
    let both = json!([{"alias": "a1", "executor": "gen:2"}, {"alias": "x0", "executor": "gen:0"}]);
    assert_eq!(s.admin_get("exposure").await, json!({"generation": 0, "exposure": both}));
    let r = "/v1/admin/restore";
    let (status, _) = s.call(Method::POST, r, r, Some(ADMIN_TOKEN), Some(&json!({"prefix": 0}))).await;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(s.admin_get("exposure").await, json!({"generation": 1, "exposure": both}));
    let state = s.admin_get("snapshot?prefix=0").await;
    assert_eq!(logical(&state), logical(&at_m0));
    assert_eq!((&state["generation"], &state["journal_length"]), (&json!(1), &json!(0)));
    let (status, _) = s.call(Method::DELETE, bind, "/v1/admin/exposure/a1", Some(ADMIN_TOKEN), None).await;
    assert_eq!(status, StatusCode::NO_CONTENT);
    assert_eq!(
        s.admin_get("exposure").await,
        json!({"generation": 1, "exposure": [{"alias": "x0", "executor": "gen:0"}]})
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn requests_are_authenticated_parsed_and_bounded() {
    let s = Server::start(&ring(2, 0), |c| c.server.max_request_bytes = 4096);
    let acquire = "/v1/engine/acquire";
    let body = json!({"worker": "w", "lease_ms": 60_000});
    // Tokens: none, wrong, the admin's on the worker plane, the worker's on the admin plane.
    for token in [None, Some("nope"), Some(ADMIN_TOKEN)] {
        let (status, e) = s.call(Method::POST, acquire, acquire, token, Some(&body)).await;
        assert_eq!((status, e["error"].as_str()), (StatusCode::UNAUTHORIZED, Some("unauthorized")));
    }
    let (status, _) =
        s.call(Method::GET, "/v1/admin/snapshot", "/v1/admin/snapshot", Some(WORKER_TOKEN), None).await;
    assert_eq!(status, StatusCode::UNAUTHORIZED);

    // Malformed: unknown field, missing lease (unleased not allowed), out-of-range lease and wait,
    // bad identity, bad worker.
    for bad in [
        json!({"worker": "w", "lease_ms": 60_000, "extra": 1}),
        json!({"worker": "w"}),
        json!({"worker": "w", "lease_ms": 10}),
        json!({"worker": "w", "lease_ms": 60_000, "wait_ms": 60_000}),
        json!({"worker": "w", "lease_ms": 60_000, "executor": "gen:01"}),
        json!({"worker": "", "lease_ms": 60_000}),
        json!({"worker": "x".repeat(129), "lease_ms": 60_000}),
    ] {
        let (status, e) = s.call(Method::POST, acquire, acquire, Some(WORKER_TOKEN), Some(&bad)).await;
        assert_eq!((status, e["error"].as_str()), (StatusCode::BAD_REQUEST, Some("malformed")), "{bad}");
    }
    // A step that does not parse; bad base64 in a payload.
    let (_, a) = s.acquire("w", None, Some(60_000)).await;
    for steps in [json!([{"op": "fly"}]), json!([{"op": "comp", "data": [{"msg": "!!", "count": 1}]}])] {
        let (status, e) = s.commit(&a, "w", 0, steps).await;
        assert_eq!((status, e["error"].as_str()), (StatusCode::BAD_REQUEST, Some("malformed")));
    }
    // Too large.
    let big = json!({"executor": "gen:0", "worker": "w", "right": 0, "n": 0,
        "steps": [{"op": "comp", "data": [{"msg": b64(&[7u8; 5000]), "count": 1}]}]});
    let (status, e) = s.engine_post("commit", &big).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::PAYLOAD_TOO_LARGE, Some("too_large")));
    // A bad query.
    let (status, e) =
        s.call(Method::GET, "/v1/engine/rights", "/v1/engine/rights", Some(WORKER_TOKEN), None).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::BAD_REQUEST, Some("malformed")));
}

#[tokio::test(flavor = "multi_thread")]
async fn offered_acquire_waits_for_an_offer() {
    let s = std::sync::Arc::new(Server::start(&ring(1, 0), |c| c.acquire.recheck_ms = 10_000));
    let (_, a) = s.acquire("w", None, Some(60_000)).await;
    // Nothing offerable: 204 after the wait.
    let start = std::time::Instant::now();
    let (status, _) =
        s.engine_post("acquire", &json!({"worker": "w2", "lease_ms": 60_000, "wait_ms": 200})).await;
    assert_eq!(status, StatusCode::NO_CONTENT);
    assert!(start.elapsed() >= std::time::Duration::from_millis(200));
    // A waiter is woken by the release's notice, well before its wait or the recheck ends.
    let waiter = {
        let s = std::sync::Arc::clone(&s);
        tokio::spawn(async move {
            let start = std::time::Instant::now();
            let r = s
                .engine_post("acquire", &json!({"worker": "w2", "lease_ms": 60_000, "wait_ms": 20_000}))
                .await;
            (r, start.elapsed())
        })
    };
    tokio::time::sleep(std::time::Duration::from_millis(100)).await;
    assert_eq!(s.release(&a, "w").await, StatusCode::NO_CONTENT);
    let ((status, b), waited) = waiter.await.unwrap();
    assert_eq!((status, b["executor"].as_str()), (StatusCode::OK, Some("gen:0")));
    assert!(waited < std::time::Duration::from_secs(5), "woken by the notice: {waited:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn authentication_comes_before_anything_else() {
    let s = Server::start(&ring(2, 1), |c| c.server.max_request_bytes = 4096);
    // Every operation, without a token: 401, whatever the body or the path parameters.
    let bad_body = json!({"bogus": 1});
    let big = json!({"pad": "x".repeat(10_000)});
    let routes: [(Method, &str, &str); 24] = [
        (Method::POST, "/v1/engine/acquire", "/v1/engine/acquire"),
        (Method::POST, "/v1/engine/commit", "/v1/engine/commit"),
        (Method::POST, "/v1/engine/release", "/v1/engine/release"),
        (Method::POST, "/v1/engine/heartbeat", "/v1/engine/heartbeat"),
        (Method::GET, "/v1/engine/rights", "/v1/engine/rights"),
        (Method::GET, "/v1/engine/commits/{right}/{n}", "/v1/engine/commits/x/y"),
        (Method::GET, "/v1/engine/inputs", "/v1/engine/inputs"),
        (Method::POST, "/v1/engine/outputs", "/v1/engine/outputs"),
        (Method::POST, "/v1/external/{alias}/inputs", "/v1/external/x0/inputs"),
        (Method::GET, "/v1/external/{alias}/inputs/{id}", "/v1/external/x0/inputs/zz"),
        (Method::GET, "/v1/external/{alias}/outputs", "/v1/external/x0/outputs?after=q"),
        (Method::POST, "/v1/admin/revoke", "/v1/admin/revoke"),
        (Method::POST, "/v1/admin/restore", "/v1/admin/restore"),
        (Method::POST, "/v1/admin/forget", "/v1/admin/forget"),
        (Method::POST, "/v1/external/{alias}/outputs/ack", "/v1/external/x0/outputs/ack"),
        (Method::GET, "/v1/admin/exposure", "/v1/admin/exposure"),
        (Method::PUT, "/v1/admin/exposure/{alias}", "/v1/admin/exposure/x0"),
        (Method::GET, "/v1/admin/executable", "/v1/admin/executable"),
        (Method::GET, "/v1/admin/journal", "/v1/admin/journal?from=zero"),
        (Method::GET, "/v1/admin/executors", "/v1/admin/executors"),
        (Method::GET, "/v1/admin/channels", "/v1/admin/channels"),
        (Method::GET, "/v1/admin/rights", "/v1/admin/rights"),
        (Method::GET, "/v1/admin/snapshot", "/v1/admin/snapshot"),
        (Method::GET, "/v1/admin/snapshot", "/v1/admin/snapshot?prefix=zero"),
    ];
    for (method, template, path) in routes {
        let body = (method != Method::GET).then_some(&bad_body);
        for token in [None, Some("wrong"), Some("")] {
            let (status, e) = s.call(method.clone(), template, path, token, body).await;
            assert_eq!(
                (status, e["error"].as_str()),
                (StatusCode::UNAUTHORIZED, Some("unauthorized")),
                "{method} {path}"
            );
        }
        if method != Method::GET {
            let (status, _) = s.call(method.clone(), template, path, None, Some(&big)).await;
            assert_eq!(status, StatusCode::UNAUTHORIZED, "{method} {path}: too large but unauthenticated");
        }
    }
    // Each plane's token is refused on the others.
    let (status, _) = s
        .call(Method::POST, "/v1/engine/release", "/v1/engine/release", Some(ADMIN_TOKEN), Some(&bad_body))
        .await;
    assert_eq!(status, StatusCode::UNAUTHORIZED);
    let (status, _) =
        s.call(Method::GET, "/v1/admin/rights", "/v1/admin/rights", Some(WORKER_TOKEN), None).await;
    assert_eq!(status, StatusCode::UNAUTHORIZED);
    // An alias never names another path: an encoded `../worker.token` is refused before any file is read.
    let t = "/v1/external/{alias}/inputs";
    let input = json!({"input": b64(b"x")});
    for path in
        ["/v1/external/..%2Fworker.token/inputs", "/v1/external/.hidden/inputs", "/v1/external/X0/inputs"]
    {
        let (status, e) = s.call(Method::POST, t, path, Some(WORKER_TOKEN), Some(&input)).await;
        assert_eq!((status, e["error"].as_str()), (StatusCode::BAD_REQUEST, Some("malformed")), "{path}");
    }
    // An empty alias token file grants nothing, not even to an empty token.
    s.alias_token("x0", "");
    for token in [Some(""), Some("x")] {
        let (status, _) = s.call(Method::POST, t, "/v1/external/x0/inputs", token, Some(&input)).await;
        assert_eq!(status, StatusCode::UNAUTHORIZED);
    }
    // The scheme is case-insensitive.
    s.alias_token("x0", "x0-secret");
    let request = axum::http::Request::builder()
        .method(Method::POST)
        .uri("/v1/external/x0/inputs")
        .header("authorization", "bearer x0-secret")
        .header("content-type", "application/json")
        .body(axum::body::Body::from(input.to_string()))
        .unwrap();
    let response =
        tower::ServiceExt::oneshot(entelia_server::http::router(std::sync::Arc::clone(&s.app)), request)
            .await
            .unwrap();
    assert_eq!(response.status(), StatusCode::ACCEPTED);
}

#[tokio::test(flavor = "multi_thread")]
async fn every_bound_is_enforced() {
    let s = Server::start(&ring(2, 1), |_| {});
    s.alias_token("x0", "x0-secret");
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    let r = json!({"executor": "gen:0", "right": a["right"]});
    let base = json!({"executor": "gen:0", "worker": "w", "right": a["right"]});
    let with = |extra: Value| {
        let mut b = base.clone();
        b.as_object_mut().unwrap().extend(extra.as_object().unwrap().clone());
        b
    };
    for (op, body) in [
        ("heartbeat", json!({"worker": "w", "lease_ms": 999, "rights": [r]})),
        ("heartbeat", json!({"worker": "w", "lease_ms": 600_001, "rights": [r]})),
        ("outputs", with(json!({"key": "", "output": "AA=="}))),
        ("outputs", with(json!({"key": "k".repeat(257), "output": "AA=="}))),
        ("release", with(json!({"retry_after_ms": 86_400_001u64}))),
    ] {
        let (status, e) = s.engine_post(op, &body).await;
        assert_eq!(
            (status, e["error"].as_str()),
            (StatusCode::BAD_REQUEST, Some("malformed")),
            "{op} {body}"
        );
    }
    let t = "/v1/external/{alias}/outputs";
    for q in ["limit=0", "limit=1001"] {
        let path = format!("/v1/external/x0/outputs?{q}");
        let (status, _) = s.call(Method::GET, t, &path, Some("x0-secret"), None).await;
        assert_eq!(status, StatusCode::BAD_REQUEST, "{q}");
    }
    // The limits themselves are accepted.
    let (status, _) =
        s.engine_post("outputs", &with(json!({"key": "k".repeat(256), "output": "AA=="}))).await;
    assert_eq!(status, StatusCode::OK);
    let (status, _) =
        s.call(Method::GET, t, "/v1/external/x0/outputs?limit=1000", Some("x0-secret"), None).await;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(
        s.engine_post("release", &with(json!({"retry_after_ms": 86_400_000u64}))).await.0,
        StatusCode::NO_CONTENT
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn an_undecodable_alias_is_a_json_error() {
    let s = Server::start(&ring(1, 0), |_| {});
    let t = "/v1/external/{alias}/inputs";
    let (status, e) =
        s.call(Method::POST, t, "/v1/external/%FF/inputs", Some("x"), Some(&json!({"input": "AA=="}))).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::BAD_REQUEST, Some("malformed")));
}

/// A legal commit whose effect exceeds the count range is `422 limit_exceeded`, not
/// `illegal_step`, and changes nothing (engine.md §4, §17; audit C1). The executor's own earlier
/// write fills `h(init(0)+)`; its dual is outside the view, so the view cannot show the limit.
#[tokio::test(flavor = "multi_thread")]
async fn a_count_beyond_the_representation_is_limit_exceeded() {
    let s = Server::start(&ring(3, 0), |_| {});
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    let many = |count: u64| json!([{"msg": b64(b"m"), "count": count}]);
    let send = |count: u64| {
        json!([
            {"op": "comp", "data": many(count)},
            {"op": "write", "ep": ep(0, "+"), "rest": [], "value": many(count)},
        ])
    };
    let (status, c) = s.commit(&a, "w", 0, send(u64::MAX)).await;
    assert_eq!(status, StatusCode::OK, "{c}");
    let before = s.admin_get("snapshot").await;
    let (status, e) = s.commit(&a, "w", 1, send(1)).await;
    assert_eq!(status, StatusCode::UNPROCESSABLE_ENTITY);
    assert_eq!(
        (e["error"].as_str(), e["index"].as_u64(), e["limit"].as_str()),
        (Some("limit_exceeded"), Some(2), Some("count"))
    );
    let after = s.admin_get("snapshot").await;
    assert_eq!(before, after, "nothing applied");
    // The right is still held at n = 1: a smaller commit goes through.
    let (status, c) = s.commit(&a, "w", 1, json!([{"op": "comp", "data": []}])).await;
    assert_eq!(status, StatusCode::OK, "{c}");
}

/// The admin guards (api.md §2.1, audit B2, B3): a restore applied only at the generation named,
/// so a repeated one answers `409 generation_changed` and does nothing; a revoke naming a right
/// ends no other.
#[tokio::test(flavor = "multi_thread")]
async fn guarded_restores_and_revokes_apply_at_most_once() {
    let s = Server::start(&ring(2, 0), |_| {});
    let admin = |path: &'static str, body: Value| {
        let s = &s;
        async move { s.call(Method::POST, path, path, Some(ADMIN_TOKEN), Some(&body)).await }
    };
    let r = "/v1/admin/restore";
    let (status, body) = admin(r, json!({"prefix": 0, "expected_generation": 0})).await;
    assert_eq!((status, body), (StatusCode::OK, json!({"generation": 1, "journal_length": 0})));
    let (status, e) = admin(r, json!({"prefix": 0, "expected_generation": 0})).await;
    assert_eq!(
        (status, e["error"].as_str(), e["generation"].as_u64()),
        (StatusCode::CONFLICT, Some("generation_changed"), Some(1))
    );
    assert_eq!(s.snapshot().await["generation"].as_u64(), Some(1), "the repeat did nothing");

    let (_, old) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    let revoke = "/v1/admin/revoke";
    let (status, _) = admin(revoke, json!({"executor": "gen:0", "right": old["right"]})).await;
    assert_eq!(status, StatusCode::NO_CONTENT);
    let (_, new) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    let (status, _) = admin(revoke, json!({"executor": "gen:0", "right": old["right"]})).await;
    assert_eq!(status, StatusCode::NO_CONTENT);
    let held = s.admin_get("rights").await;
    assert_eq!(held["rights"][0]["right"], new["right"], "the newer right is held: {held}");
}
