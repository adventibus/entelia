//! What the view costs in a commit's answer, by its size: bytes of the answer and the share of the
//! view in them, the Engine's commit, and the encoding of the answer (which no transaction waits
//! for). The store is in memory, so a disk's time is not in it.
//!
//! `cargo run --release -p entelia-server --example commit_answers`

use std::time::{Duration, Instant};

use entelia_engine::clock::SystemClock;
use entelia_engine::engine::{AcquireRequest, CommitRequest, Engine, InitialChannel, InitialConfig};
use entelia_engine::notify::NoNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_server::wire;
use entelia_store_sqlite::SqliteStore;
use serde_json::json;

const COMMITS: usize = 60;

fn median(mut times: Vec<Duration>) -> f64 {
    times.sort();
    times[times.len() / 2].as_secs_f64() * 1e3
}

/// `bytes` of messages of 1 KiB each, or one smaller.
fn payload(bytes: usize) -> Payload {
    let each = bytes.min(1024);
    let message = |i: usize| (0..each).map(|b| (i.wrapping_mul(31) >> (b % 24)) as u8 ^ b as u8).collect();
    Payload::from_pairs((0..bytes / each).map(|i| (message(i), 1))).unwrap()
}

fn main() {
    println!("| where the view is large | view | answer KiB | view's share | commit ms | encoding ms |");
    println!("|---|---|---|---|---|---|");
    for (shape, in_data) in [("data", true), ("messages not read", false)] {
        for kib in [0.1, 1.0, 10.0, 100.0, 1024.0] {
            let large = payload((kib * 1024.0) as usize);
            let (data, incoming) =
                if in_data { (large, Payload::default()) } else { (Payload::default(), large) };
            let m0 = InitialConfig {
                executors: vec![(0, data), (1, Payload::default())],
                channels: vec![InitialChannel { k: 0, plus: (0, Payload::default()), minus: (1, incoming) }],
                exposure: vec![],
            };
            let store = SqliteStore::memory().unwrap();
            Engine::<_, _, NoNotifier, _>::init(&store, &Fifo, &SystemClock, &m0).unwrap();
            let engine = Engine::open(store, SystemClock, NoNotifier, Fifo).unwrap();
            let executor = Some(Identity::Gen(0));
            let r = AcquireRequest { classes: None, worker: "w".into(), executor, lease_ms: None };
            let a = engine.acquire(&r).unwrap().unwrap();
            let (mut commits, mut encodings, mut sizes) = (Vec::new(), Vec::new(), (0, 0));
            for n in 0..COMMITS as u64 {
                let steps = vec![LocalStep::Comp { data: a.view.data.clone() }];
                let request = CommitRequest {
                    executor: a.executor,
                    worker: "w".into(),
                    x: a.x,
                    n,
                    steps,
                    inputs: vec![],
                };
                let t0 = Instant::now();
                let done = engine.commit(&request).unwrap();
                let t1 = Instant::now();
                let (n, view) = done.next.unwrap();
                let view = wire::view(&view);
                let answer = json!({
                    "record": done.record, "generation": done.generation, "inputs_ignored": done.inputs_ignored,
                    "n": n, "view": view,
                });
                let bytes = serde_json::to_vec(&answer).unwrap().len();
                encodings.push(t1.elapsed());
                commits.push(t1 - t0);
                sizes = (bytes, serde_json::to_vec(&answer["view"]).unwrap().len());
            }
            println!(
                "| {shape} | {kib} KiB | {:.1} | {:.0} % | {:.2} | {:.2} |",
                sizes.0 as f64 / 1024.0,
                100.0 * sizes.1 as f64 / sizes.0 as f64,
                median(commits),
                median(encodings)
            );
        }
    }
}
