//! A random workload through the HTTP API, each transition also applied to the independent oracle
//! (`entelia-test-oracle`): results, error codes and the full logical snapshots must agree after
//! every transition (`verification.md` §4, over the server's wire forms). Steps are drawn from the
//! view the right holds, so most commits are legal and some are not; the oracle decides which.
//!
//! `ENTELIA_SERVER_WORKLOAD_LEN` sets the number of transitions per case (default 400).

mod common;

use axum::http::StatusCode;
use common::{ADMIN_TOKEN, Server, oracle_m0, payload, ring};
use entelia_test_oracle::{Oracle, Rejection};
use serde_json::{Value, json};

/// A small deterministic generator (xorshift), so a failure is reproduced by its seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len() as u64) as usize]
    }
}

fn code(rejection: &Rejection) -> &'static str {
    match rejection {
        Rejection::NotLive => "not_live",
        Rejection::RightHeld => "right_held",
        Rejection::NotExecutable => "not_executable",
        Rejection::StaleRight => "stale_right",
        Rejection::IllegalStep { .. } => "illegal_step",
        Rejection::BadPrefix => "bad_prefix",
        Rejection::Forgotten => "beyond_retention",
    }
}

/// The server's answer must be the oracle's: success, or the same error (with index and premise).
fn agree<T>(what: &str, status: StatusCode, body: &Value, oracle: &Result<T, Rejection>) {
    match oracle {
        Ok(_) => {
            assert!(status.is_success(), "{what}: the oracle accepts, the server answers {status} {body}")
        }
        Err(r) => {
            assert_eq!(body["error"].as_str(), Some(code(r)), "{what}: {status} {body}, oracle {r:?}");
            if let Rejection::IllegalStep { index, premise } = r {
                assert_eq!(body["index"].as_u64(), Some(*index as u64), "{what}: {body}");
                assert_eq!(body["premise"].as_str(), Some(premise.as_str()), "{what}: {body}");
            }
        }
    }
}

/// A multiset of distinct-message JSON entries, split at random into (rest, part).
fn split(rng: &mut Rng, p: &Value) -> (Value, Value) {
    let (mut rest, mut part) = (vec![], vec![]);
    for entry in p.as_array().unwrap() {
        let count = entry["count"].as_u64().unwrap();
        let taken = rng.below(count + 1);
        if taken > 0 {
            part.push(json!({"msg": entry["msg"], "count": taken}));
        }
        if count > taken {
            rest.push(json!({"msg": entry["msg"], "count": count - taken}));
        }
    }
    (Value::Array(rest), Value::Array(part))
}

/// The sum of two payloads in the JSON form (entries by message, counts added).
fn plus(a: &Value, b: &Value) -> Value {
    let mut sum = std::collections::BTreeMap::<String, u64>::new();
    for entry in a.as_array().unwrap().iter().chain(b.as_array().unwrap()) {
        *sum.entry(entry["msg"].as_str().unwrap().to_string()).or_default() +=
            entry["count"].as_u64().unwrap();
    }
    sum.into_iter().map(|(msg, count)| json!({"msg": msg, "count": count})).collect()
}

/// One local step drawn from the view as the earlier steps of the commit left it; the view is
/// updated as the step would (data and what arrived; a step the oracle refuses only makes the
/// rest of the commit moot).
fn step(rng: &mut Rng, view: &mut Value) -> Value {
    let count = view["endpoints"].as_array().unwrap().len() as u64;
    let choice = if count == 0 { 0 } else { rng.below(7) };
    let k = if count == 0 { 0 } else { rng.below(count) as usize };
    match choice {
        0 => {
            let messages = [format!("v{}", rng.below(4)), format!("w{}", rng.below(4))];
            let data = payload(&[&messages[0], &messages[1]]);
            view["data"] = data.clone();
            json!({"op": "comp", "data": data})
        }
        1..=3 => {
            let (rest, value) = split(rng, &view["data"]);
            view["data"] = rest.clone();
            json!({"op": "write", "ep": view["endpoints"][k]["ep"], "rest": rest, "value": value})
        }
        4..=5 => {
            let (rest, value) = split(rng, &view["endpoints"][k]["incoming"]);
            view["data"] = plus(&view["data"], &value);
            view["endpoints"][k]["incoming"] = rest.clone();
            json!({"op": "read", "ep": view["endpoints"][k]["ep"], "rest": rest, "value": value})
        }
        _ => json!({"op": "close", "chan": view["endpoints"][k]["ep"]["chan"]}),
    }
}

struct Held {
    executor: String,
    worker: String,
    right: u64,
    n: u64,
    view: Value,
}

async fn run(seed: u64, executors: u64, len: usize) -> std::collections::BTreeMap<&'static str, u64> {
    let m0 = ring(executors, 0);
    let s = Server::start(&m0, |_| {});
    let mut oracle = Oracle::new(&oracle_m0(&m0));
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut held: Vec<Held> = vec![];
    let workers = ["w0", "w1", "w2"];
    let mut seen = std::collections::BTreeMap::<&str, u64>::new();

    for t in 0..len {
        let what = format!("seed {seed} transition {t}");
        match rng.below(20) {
            // Offered acquire: the server chooses; the oracle is asked for the same executor.
            0..=4 => {
                let worker = *rng.pick(&workers);
                let body = json!({"worker": worker, "lease_ms": 60_000});
                let (status, a) = s.engine_post("acquire", &body).await;
                if status == StatusCode::NO_CONTENT {
                    assert!(
                        oracle.executable_dem().is_empty(),
                        "{what}: 204 with {:?} offerable",
                        oracle.executable_dem()
                    );
                    continue;
                }
                let executor = a["executor"].as_str().unwrap().to_string();
                let (x, view, obs) = oracle.acquire(&executor, worker).expect(&what);
                assert_eq!(
                    (a["right"].as_u64(), &a["view"], a["observed_at"].as_u64()),
                    (Some(x), &view, Some(obs)),
                    "{what}"
                );
                held.push(Held { executor, worker: worker.into(), right: x, n: 0, view });
            }
            // Named acquire of any identity, live or not.
            5..=6 => {
                let executor = format!("gen:{}", rng.below(executors + 1));
                let worker = *rng.pick(&workers);
                let (status, a) = s.acquire(worker, Some(&executor), Some(60_000)).await;
                let expected = oracle.acquire(&executor, worker);
                agree(&what, status, &a, &expected);
                *seen.entry(expected.as_ref().map_or_else(code, |_| "named acquire")).or_default() += 1;
                if let Ok((x, view, _)) = expected {
                    assert_eq!((a["right"].as_u64(), &a["view"]), (Some(x), &view), "{what}");
                    held.push(Held { executor, worker: worker.into(), right: x, n: 0, view });
                }
            }
            // Commit: 0–3 steps from the view; sometimes a stale n.
            7..=13 if !held.is_empty() => {
                let i = rng.below(held.len() as u64) as usize;
                let h = &held[i];
                let mut view = h.view.clone();
                let steps: Vec<Value> = (0..rng.below(4)).map(|_| step(&mut rng, &mut view)).collect();
                let n = if rng.below(10) == 0 { h.n + 1 } else { h.n };
                let body = json!({"executor": h.executor, "worker": h.worker, "right": h.right, "n": n, "steps": steps});
                let (status, c) = s.engine_post("commit", &body).await;
                let expected = oracle.commit(&h.executor, &h.worker, h.right, n, &Value::Array(steps));
                agree(&what, status, &c, &expected);
                let case = match &expected {
                    Ok(_) if body["steps"].as_array().unwrap().is_empty() => "empty commit",
                    Ok(Some(_)) => "commit",
                    Ok(None) => "term",
                    Err(r) => code(r),
                };
                *seen.entry(case).or_default() += 1;
                match expected {
                    Ok(Some(view)) => {
                        held[i].n += 1;
                        held[i].view = view;
                    }
                    Ok(None) => {
                        assert_eq!(c["ended"], true, "{what}");
                        held.remove(i);
                    }
                    Err(_) => {}
                }
            }
            14..=16 if !held.is_empty() => {
                let h = held.remove(rng.below(held.len() as u64) as usize);
                let body = json!({"executor": h.executor, "worker": h.worker, "right": h.right});
                let (status, r) = s.engine_post("release", &body).await;
                agree(&what, status, &r, &oracle.release(&h.executor, &h.worker, h.right));
            }
            17 => {
                let executor = format!("gen:{}", rng.below(executors));
                let path = "/v1/admin/revoke";
                let (status, _) = s
                    .call(
                        axum::http::Method::POST,
                        path,
                        path,
                        Some(ADMIN_TOKEN),
                        Some(&json!({"executor": executor})),
                    )
                    .await;
                assert_eq!(status, StatusCode::NO_CONTENT, "{what}");
                oracle.revoke(&executor);
                held.retain(|h| h.executor != executor);
            }
            18 if rng.below(8) == 0 => {
                let length = s.snapshot().await["journal"].as_array().unwrap().len() as u64;
                let prefix = if rng.below(3) == 0 { length + 1 } else { rng.below(length + 1) };
                let path = "/v1/admin/restore";
                let (status, r) = s
                    .call(
                        axum::http::Method::POST,
                        path,
                        path,
                        Some(ADMIN_TOKEN),
                        Some(&json!({"prefix": prefix})),
                    )
                    .await;
                let expected = oracle.restore(prefix);
                agree(&what, status, &r, &expected);
                *seen.entry(if expected.is_ok() { "restore" } else { "bad_prefix" }).or_default() += 1;
                if expected.is_ok() {
                    held.clear();
                }
            }
            _ => continue,
        }
        let mut server = s.snapshot().await;
        let mut reference = oracle.snapshot();
        // Leases are the server's; the oracle has none.
        server.as_object_mut().unwrap().remove("leases");
        reference.as_object_mut().unwrap().remove("leases");
        assert_eq!(server, reference, "{what}: the snapshots differ");
    }
    eprintln!("seed {seed}: {seen:?}");
    seen
}

fn len() -> usize {
    std::env::var("ENTELIA_SERVER_WORKLOAD_LEN").ok().and_then(|v| v.parse().ok()).unwrap_or(400)
}

#[tokio::test(flavor = "multi_thread")]
async fn the_http_workload_agrees_with_the_oracle() {
    let mut seen = std::collections::BTreeMap::new();
    for (seed, executors) in [(1, 1), (2, 2), (3, 3), (4, 5), (5, 8)] {
        for (case, count) in run(seed, executors, len()).await {
            *seen.entry(case).or_insert(0) += count;
        }
    }
    for case in [
        "commit",
        "empty commit",
        "illegal_step",
        "stale_right",
        "named acquire",
        "not_live",
        "right_held",
        "not_executable",
        "restore",
        "bad_prefix",
    ] {
        assert!(seen.get(case).copied().unwrap_or(0) > 0, "the workload never reached {case}: {seen:?}");
    }
}
