//! A disable of a Worker credential through the admin API of a server whose Workers commit without a
//! pause (engine.md §18): the path an operator uses. It must not wait behind them without end.
//! Writers of one store share batches (`store-sqlite.md` §3.1): a batch stays open while a writer
//! waits for it, and a writer whose transaction it has returns only when it has ended. A disable that
//! waits therefore joins the open batch, or, if that is full, a later one.

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};

use axum::http::{Method, StatusCode};
use common::{ADMIN_TOKEN, Server, ring};
use entelia_engine::engine::{AcquireRequest, CommitRequest};
use entelia_engine::{Identity, LocalStep};

/// `writers` threads commit without a pause on the server's Engine; meanwhile `disables` credentials
/// are disabled through the admin API, one at a time. For each: how long it took, and how many of
/// the others' commits were answered in that time.
async fn under_load(writers: u64, disables: u64) -> Vec<(Duration, u64)> {
    let s = Server::start(&ring(writers, 0), |_| {});
    for k in 0..disables {
        let digest = entelia_server::http::sha256(&format!("secret-{k}"));
        s.app.engine.add_credential(&format!("c{k}"), &digest, None).unwrap();
    }
    let (stop, commits) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicU64::new(0)));
    let threads: Vec<_> = (0..writers)
        .map(|k| {
            let (app, stop, commits) = (Arc::clone(&s.app), Arc::clone(&stop), Arc::clone(&commits));
            std::thread::spawn(move || {
                let worker = format!("w{k}");
                let request = AcquireRequest {
                    worker: worker.clone(),
                    executor: Some(Identity::Gen(k)),
                    lease_ms: None,
                    classes: None,
                };
                let a = app.engine.acquire(&request).unwrap().unwrap();
                let mut n = a.n;
                while !stop.load(Ordering::SeqCst) {
                    let request = CommitRequest {
                        executor: a.executor,
                        worker: worker.clone(),
                        x: a.x,
                        n,
                        steps: vec![LocalStep::Comp { data: a.view.data.clone() }],
                        inputs: vec![],
                    };
                    app.engine.commit(&request).unwrap();
                    commits.fetch_add(1, Ordering::SeqCst);
                    n += 1;
                }
            })
        })
        .collect();
    // every writer is at work
    while commits.load(Ordering::SeqCst) < 10 * writers {
        std::thread::sleep(Duration::from_millis(1));
    }
    let mut out = vec![];
    for k in 0..disables {
        let path = format!("/v1/admin/worker-credentials/c{k}/disable");
        let template = "/v1/admin/worker-credentials/{name}/disable";
        let (before, start) = (commits.load(Ordering::SeqCst), Instant::now());
        let (status, body) = s.call(Method::POST, template, &path, Some(ADMIN_TOKEN), None).await;
        out.push((start.elapsed(), commits.load(Ordering::SeqCst) - before));
        assert_eq!(status, StatusCode::OK, "disable {k}: {body}");
    }
    stop.store(true, Ordering::SeqCst);
    for t in threads {
        t.join().unwrap();
    }
    out
}

/// Never refused, and never long: under as many writers as fit in a batch, half of the disables or
/// more wait for two batches at most (the one that was closing, and their own), counted in the others'
/// commits, which does not depend on the disk; and each, also under more writers than a batch holds,
/// is answered before the five seconds after which another Engine's would be refused (§3.2).
/// Measured when this was written: 16 writers, 4.7 ms in the median and 12 ms at most, with at most 18
/// commits answered meanwhile; 200 writers, 33 ms and 304 ms.
#[tokio::test(flavor = "multi_thread")]
async fn a_disable_through_the_busy_servers_admin_api_does_not_wait_behind_its_workers() {
    for (writers, fit) in [(16, true), (200, false)] {
        let mut measured = under_load(writers, 100).await;
        measured.sort();
        let (median, longest) = (measured[50].0, measured[99].0);
        let mut passed: Vec<u64> = measured.iter().map(|m| m.1).collect();
        passed.sort();
        println!(
            "{writers} writers: median {median:?}, longest {longest:?}; commits answered meanwhile: \
             median {}, most {}",
            passed[50], passed[99]
        );
        assert!(longest < Duration::from_secs(5), "{writers} writers: a disable took {longest:?}");
        assert!(!fit || passed[50] <= 2 * writers, "{} commits passed the median disable", passed[50]);
    }
}
