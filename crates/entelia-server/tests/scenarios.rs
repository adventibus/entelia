//! The Phase 6 scenarios over HTTP (`milestone-1.md` Phase 6): a zombie commit after its lease
//! expired, a lost commit response and the outcome query, restore during activations, restart with
//! held rights, and no busy loop on idle exposed executors.

mod common;

use std::sync::Arc;
use std::time::{Duration, Instant};

use axum::http::{Method, StatusCode};
use common::{ADMIN_TOKEN, Server, WORKER_TOKEN, payload, ring};
use entelia_engine::store::{ReadTx, Store};
use entelia_server::config::UnleasedOnStart;
use serde_json::{Value, json};

async fn outcome(s: &Server, right: &Value, n: u64) -> Value {
    let path = format!("/v1/engine/commits/{right}/{n}");
    let (status, body) =
        s.call(Method::GET, "/v1/engine/commits/{right}/{n}", &path, Some(WORKER_TOKEN), None).await;
    assert_eq!(status, StatusCode::OK, "{body}");
    body
}

fn comp(tag: &str) -> Value {
    json!([{"op": "comp", "data": payload(&[tag])}])
}

#[tokio::test(flavor = "multi_thread")]
async fn a_zombie_commit_after_its_lease_expired_is_refused() {
    let s = Server::start(&ring(2, 0), |c| c.lease.reaper_interval_ms = 20);
    let reaper = tokio::spawn(entelia_server::serve::reaper(Arc::clone(&s.app)));
    let (_, a) = s.acquire("slow", Some("gen:0"), Some(1_000)).await;
    assert_eq!(s.commit(&a, "slow", 0, comp("one")).await.0, StatusCode::OK);
    // The Worker stalls past its lease; the reaper revokes the right.
    tokio::time::sleep(Duration::from_millis(1_300)).await;
    assert_eq!(s.admin_get("rights").await, json!({"rights": []}));
    // Another Worker takes the executor over and commits.
    let (_, b) = s.acquire("fresh", Some("gen:0"), Some(60_000)).await;
    assert_eq!(s.commit(&b, "fresh", 0, comp("two")).await.0, StatusCode::OK);
    // The zombie's commit, heartbeat, inputs and outputs are refused; nothing it sends applies.
    let (status, e) = s.commit(&a, "slow", 1, comp("zombie")).await;
    assert_eq!((status, e["error"].as_str()), (StatusCode::CONFLICT, Some("stale_right")));
    let r = json!({"executor": "gen:0", "right": a["right"]});
    let (_, h) =
        s.engine_post("heartbeat", &json!({"worker": "slow", "lease_ms": 60_000, "rights": [r]})).await;
    assert_eq!(h, json!({"ended": [r]}));
    let out =
        json!({"executor": "gen:0", "worker": "slow", "right": a["right"], "key": "k", "output": "AA=="});
    assert_eq!(s.engine_post("outputs", &out).await.1["error"], "stale_right");
    // Its outcome is final: applied up to n = 0, never n = 1.
    assert_eq!(outcome(&s, &a["right"], 0).await["status"], "applied");
    assert_eq!(outcome(&s, &a["right"], 1).await, json!({"status": "not_applied", "possible": false}));
    let data = &s.snapshot().await["executors"]["gen:0"]["data"];
    assert_eq!(data, &payload(&["two"]));
    reaper.abort();
}

#[tokio::test(flavor = "multi_thread")]
async fn a_lost_commit_response_is_settled_by_the_outcome_query() {
    let s = Server::start(&ring(2, 0), |_| {});
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    // Sent, applied, response lost: the Worker asks before resending (worker.md §4.2).
    assert_eq!(s.commit(&a, "w", 0, comp("x")).await.0, StatusCode::OK);
    let o = outcome(&s, &a["right"], 0).await;
    assert_eq!(o, json!({"status": "applied", "record": 1, "generation": 0}));
    // Not sent at all (lost on the way): not applied and still possible; the resend applies once.
    assert_eq!(outcome(&s, &a["right"], 1).await, json!({"status": "not_applied", "possible": true}));
    assert_eq!(s.commit(&a, "w", 1, comp("y")).await.0, StatusCode::OK);
    // A resend of an applied (right, n) is refused and applies nothing.
    assert_eq!(s.commit(&a, "w", 1, comp("y")).await.1["error"], "stale_right");
    assert_eq!(s.snapshot().await["journal"].as_array().unwrap().len(), 2);
    // After the right ends, every unapplied number is final.
    assert_eq!(s.release(&a, "w").await, StatusCode::NO_CONTENT);
    assert_eq!(outcome(&s, &a["right"], 2).await, json!({"status": "not_applied", "possible": false}));
    assert_eq!(outcome(&s, &a["right"], 1).await["status"], "applied");
}

#[tokio::test(flavor = "multi_thread")]
async fn restore_during_activations() {
    let s = Arc::new(Server::start(&ring(6, 0), |_| {}));
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    // Workers acquire, commit and release as fast as they can; every acknowledged commit is noted.
    let workers: Vec<_> = (0..4)
        .map(|w| {
            let (s, stop) = (Arc::clone(&s), Arc::clone(&stop));
            tokio::spawn(async move {
                let worker = format!("w{w}");
                let mut applied = vec![];
                while !stop.load(std::sync::atomic::Ordering::Relaxed) {
                    let executor = format!("gen:{}", (w + applied.len()) % 6);
                    let (status, a) = s.acquire(&worker, Some(&executor), Some(60_000)).await;
                    if status != StatusCode::OK {
                        continue;
                    }
                    for n in 0..3 {
                        let (status, c) = s.commit(&a, &worker, n, comp(&format!("{worker}-{n}"))).await;
                        if status != StatusCode::OK {
                            assert_eq!(c["error"], "stale_right", "{c}");
                            break;
                        }
                        applied.push((
                            a["right"].clone(),
                            n,
                            c["record"].as_u64().unwrap(),
                            c["generation"].as_u64().unwrap(),
                        ));
                    }
                    s.release(&a, &worker).await;
                }
                applied
            })
        })
        .collect();
    // Restores to earlier prefixes while they run.
    let mut restores = vec![];
    for _ in 0..5 {
        tokio::time::sleep(Duration::from_millis(60)).await;
        let length = s.snapshot().await["journal"].as_array().unwrap().len() as u64;
        let prefix = length / 2;
        let path = "/v1/admin/restore";
        let (status, r) =
            s.call(Method::POST, path, path, Some(ADMIN_TOKEN), Some(&json!({"prefix": prefix}))).await;
        assert_eq!(status, StatusCode::OK, "{r}");
        restores.push((prefix, r["generation"].as_u64().unwrap()));
    }
    tokio::time::sleep(Duration::from_millis(60)).await;
    stop.store(true, std::sync::atomic::Ordering::Relaxed);
    let mut applied = vec![];
    for w in workers {
        applied.extend(w.await.unwrap());
    }
    assert!(applied.len() > 20, "the workers made progress: {}", applied.len());
    // Every acknowledged commit is applied or rolled back by exactly the first restore that cut it.
    s.app.engine.verify().unwrap();
    let mut rolled_back = 0;
    for (right, n, record, generation) in applied {
        let cut = restores.iter().find(|(prefix, g)| *g > generation && record > *prefix);
        let o = outcome(&s, &right, n).await;
        match cut {
            Some(_) => {
                assert_eq!(o, json!({"status": "rolled_back", "record": record, "generation": generation}));
                rolled_back += 1;
            }
            None => assert_eq!(o, json!({"status": "applied", "record": record, "generation": generation})),
        }
    }
    assert!(rolled_back > 0, "some commits were rolled back");
}

#[tokio::test(flavor = "multi_thread")]
async fn restart_with_held_rights() {
    // Leased and unleased rights, then restarts under each start rule.
    let s = Server::start(&ring(3, 0), |c| c.lease.allow_unleased = true);
    let (_, leased) = s.acquire("w", Some("gen:0"), Some(600_000)).await;
    let (_, unleased) = s.acquire("w", Some("gen:1"), None).await;
    assert_eq!(s.commit(&leased, "w", 0, comp("a")).await.0, StatusCode::OK);
    assert_eq!(s.commit(&unleased, "w", 0, comp("b")).await.0, StatusCode::OK);

    let s = s.restart(|c| c.lease.unleased_on_start = UnleasedOnStart::Keep);
    let held: Vec<Value> = s.admin_get("rights").await["rights"].as_array().unwrap().clone();
    assert_eq!(held.len(), 2, "kept: {held:?}");

    let s = s.restart(|c| c.lease.unleased_on_start = UnleasedOnStart::Revoke);
    let held = s.admin_get("rights").await;
    assert_eq!(held["rights"].as_array().unwrap().len(), 1, "{held}");
    assert_eq!(held["rights"][0]["executor"], "gen:0");
    // The leased right continues where it was; the unleased one is gone.
    assert_eq!(s.commit(&leased, "w", 1, comp("c")).await.0, StatusCode::OK);
    assert_eq!(s.commit(&unleased, "w", 1, comp("d")).await.1["error"], "stale_right");
    assert_eq!(outcome(&s, &unleased["right"], 0).await["status"], "applied");
    // The leased right expires by its absolute time across a restart (reaper's first pass).
    let (_, short) = s.acquire("w", Some("gen:2"), Some(1_000)).await;
    let s = s.restart(|_| {});
    tokio::time::sleep(Duration::from_millis(1_100)).await;
    let expired = s.app.engine.expire_leases().unwrap();
    assert_eq!(expired.len(), 1);
    assert_eq!(s.commit(&short, "w", 0, comp("e")).await.1["error"], "stale_right");
    s.app.engine.verify().unwrap();
}

#[tokio::test(flavor = "multi_thread")]
async fn no_busy_loop_on_idle_exposed_executors() {
    // Two exposed executors, nothing arriving: each is offered at most once per interval.
    let interval = 500;
    let s = Server::start(&ring(2, 2), |c| c.scheduler.idle_offer_interval_ms = interval);
    let start = Instant::now();
    let window = Duration::from_millis(1_800);
    let mut acquired = std::collections::BTreeMap::<String, u32>::new();
    let mut requests = 0;
    while start.elapsed() < window {
        requests += 1;
        let (status, a) =
            s.engine_post("acquire", &json!({"worker": "w", "lease_ms": 60_000, "wait_ms": 300})).await;
        if status == StatusCode::OK {
            *acquired.entry(a["executor"].as_str().unwrap().into()).or_default() += 1;
            // Nothing to do: released without a declaration (exposed executors never declare, K4).
            assert_eq!(s.release(&a, "w").await, StatusCode::NO_CONTENT);
        }
    }
    // At start (Created), then at most once per interval: ≤ 1 + ⌈1800 / 500⌉ each.
    let bound = 1 + window.as_millis() as u32 / interval as u32 + 1;
    assert_eq!(acquired.len(), 2, "both offered: {acquired:?}");
    assert!(acquired.values().all(|&k| k <= bound), "offered too often: {acquired:?} (bound {bound})");
    assert!(acquired.values().all(|&k| k >= 2), "offered again after the interval: {acquired:?}");
    // The idle waits were long polls, not spins.
    assert!(requests < 40, "{requests} acquire requests in {window:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_corrupt_store_stops_the_server() {
    let s = Server::start(&ring(2, 0), |_| {});
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let serving = tokio::spawn(entelia_server::serve::serve(Arc::clone(&s.app), listener));
    // A transition that applied and then hit a corrupt store (engine.md §9): the outcome is
    // unknown to the caller, and the server stops.
    let failed =
        s.app.call(|_| Err::<(), _>(entelia_engine::engine::EngineError::Corrupt("test".into()))).await;
    let e = failed.unwrap_err();
    assert_eq!((e.status, e.code), (StatusCode::SERVICE_UNAVAILABLE, "outcome_unknown"));
    // Nothing more is served by this Engine; the server's loop ends.
    let (status, body) = s.acquire("w", None, Some(60_000)).await;
    assert_eq!(
        (status, body["error"].as_str()),
        (StatusCode::SERVICE_UNAVAILABLE, Some("store_unavailable"))
    );
    let result =
        tokio::time::timeout(Duration::from_secs(10), serving).await.expect("the server stops").unwrap();
    // A failure, so a supervisor restarts it and alerts (and the process exits non-zero).
    assert!(result.unwrap_err().to_string().contains("verify"));
}

/// A waiting offered acquire, started now: its answer and how long it waited.
fn waiter(s: &Arc<Server>, wait_ms: u64) -> tokio::task::JoinHandle<((StatusCode, Value), Duration)> {
    let s = Arc::clone(s);
    tokio::spawn(async move {
        let start = Instant::now();
        let r = s
            .engine_post("acquire", &json!({"worker": "waiter", "lease_ms": 60_000, "wait_ms": wait_ms}))
            .await;
        (r, start.elapsed())
    })
}

#[tokio::test(flavor = "multi_thread")]
async fn an_input_wakes_a_waiting_acquire() {
    // An idle exposed executor, its idle interval far away, no re-check soon: only the input's
    // notice can wake the waiter in time.
    let s = Arc::new(Server::start(&ring(1, 1), |c| {
        c.scheduler.idle_offer_interval_ms = 600_000;
        c.acquire.recheck_ms = 20_000;
    }));
    s.alias_token("x0", "x0-secret");
    let (_, a) = s.acquire("w", None, Some(60_000)).await;
    assert_eq!(s.release(&a, "w").await, StatusCode::NO_CONTENT);
    let w = waiter(&s, 20_000);
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert!(!w.is_finished(), "nothing is offerable before the input");
    let path = "/v1/external/x0/inputs";
    let (status, _) = s
        .call(
            Method::POST,
            "/v1/external/{alias}/inputs",
            path,
            Some("x0-secret"),
            Some(&json!({"input": "AA=="})),
        )
        .await;
    assert_eq!(status, StatusCode::ACCEPTED);
    let ((status, b), waited) = w.await.unwrap();
    assert_eq!((status, b["executor"].as_str()), (StatusCode::OK, Some("gen:0")));
    assert!(waited < Duration::from_secs(5), "woken by the input: {waited:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_waiter_rechecks_without_a_notice() {
    // An idle exposed executor becomes eligible when its interval passes: no transition, no notice.
    let s = Arc::new(Server::start(&ring(1, 1), |c| {
        c.scheduler.idle_offer_interval_ms = 600;
        c.acquire.recheck_ms = 100;
    }));
    let (_, a) = s.acquire("w", None, Some(60_000)).await;
    assert_eq!(s.release(&a, "w").await, StatusCode::NO_CONTENT);
    let ((status, _), waited) = waiter(&s, 20_000).await.unwrap();
    assert_eq!(status, StatusCode::OK);
    assert!(waited < Duration::from_secs(3), "found by a re-check after the interval: {waited:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn one_transition_with_two_offers_wakes_two_waiters() {
    // gen:1 and gen:2 declare and are not executable; gen:0 then writes to gen:1 and spawns a
    // child in one commit: two offers from one notice. Re-checks are far away.
    let s = Arc::new(Server::start(&ring(3, 0), |c| c.acquire.recheck_ms = 20_000));
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    for k in [1, 2] {
        let (_, b) = s.acquire("w", Some(&format!("gen:{k}")), Some(60_000)).await;
        assert_eq!(s.commit(&b, "w", 0, json!([])).await.0, StatusCode::OK);
        assert_eq!(s.release(&b, "w").await, StatusCode::NO_CONTENT);
    }
    let waiters = [waiter(&s, 20_000), waiter(&s, 20_000)];
    tokio::time::sleep(Duration::from_millis(200)).await;
    let ep = json!({"chan": {"init": 0}, "sign": "+"});
    let steps = json!([
        {"op": "spawn", "init": payload(&["e0"]), "chan": {"alloc": [a["right"], 0, 1]}, "sign": "+"},
        {"op": "write", "ep": ep, "rest": [], "value": payload(&["e0"])},
    ]);
    let (status, c) = s.commit(&a, "w", 0, steps).await;
    assert_eq!(status, StatusCode::OK, "{c}");
    let mut offered = vec![];
    for w in waiters {
        let ((status, b), waited) = w.await.unwrap();
        assert_eq!(status, StatusCode::OK);
        assert!(waited < Duration::from_secs(5), "woken by the notice or passed on: {waited:?}");
        offered.push(b["executor"].as_str().unwrap().to_string());
    }
    offered.sort();
    assert_eq!(offered[0], "at:0:3:1");
    assert_eq!(offered[1], "gen:1");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_shutdown_ends_waiting_acquires() {
    let s = Arc::new(Server::start(&ring(1, 0), |_| {}));
    let (_, _held) = s.acquire("w", None, Some(60_000)).await;
    let w = waiter(&s, 30_000);
    tokio::time::sleep(Duration::from_millis(100)).await;
    s.app.drain();
    let ((status, _), waited) = w.await.unwrap();
    assert_eq!(status, StatusCode::NO_CONTENT);
    assert!(waited < Duration::from_secs(2), "{waited:?}");
    // New acquires do not wait either.
    let start = Instant::now();
    let (status, _) =
        s.engine_post("acquire", &json!({"worker": "x", "lease_ms": 60_000, "wait_ms": 30_000})).await;
    assert_eq!(status, StatusCode::NO_CONTENT);
    assert!(start.elapsed() < Duration::from_secs(2));
}

/// Checkpoints are written by the server's own task (engine.md §9): commits that make one due are
/// answered, and it appears; one due when the server starts is written without a commit. A
/// `Corrupt` state, which only a checkpoint reads here, stops the server after the commit that made
/// it due was answered as applied.
#[tokio::test(flavor = "multi_thread")]
async fn the_server_writes_the_checkpoints_commits_make_due() {
    async fn until(what: &str, f: impl Fn() -> bool) {
        for _ in 0..1_000 {
            if f() {
                return;
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        panic!("{what}");
    }
    fn last(s: &Server) -> Option<u64> {
        s.app.engine.store().read(|tx| tx.last_checkpoint()).unwrap()
    }
    let s = Server::start(&ring(2, 0), |c| c.checkpoint.interval_records = 3);
    let (_, a) = s.acquire("w", Some("gen:0"), Some(60_000)).await;
    for n in 0..4 {
        assert_eq!(s.commit(&a, "w", n, comp("x")).await.0, StatusCode::OK);
    }
    assert_eq!(last(&s), None, "no task runs");
    let task = tokio::spawn(entelia_server::serve::checkpointer(Arc::clone(&s.app)));
    until("the one due at start", || last(&s) == Some(4)).await;
    for n in 4..7 {
        assert_eq!(s.commit(&a, "w", n, comp("x")).await.0, StatusCode::OK);
    }
    until("the one the commits made due", || last(&s) == Some(7)).await;

    let raw = rusqlite::Connection::open(&s.config.store.path).unwrap();
    let damage = "UPDATE executor SET data = x'ff' WHERE cre LIKE '0:%1'";
    assert_eq!(raw.execute(damage, []).unwrap(), 1);
    for n in 7..10 {
        assert_eq!(s.commit(&a, "w", n, comp("x")).await.0, StatusCode::OK, "applied and answered");
    }
    until("stopped", || s.app.stopped.load(std::sync::atomic::Ordering::SeqCst)).await;
    assert_eq!((last(&s), s.app.engine.checkpoint_failures()), (Some(7), 1));
    task.abort();
}
