//! Phase 5 measurements (`milestone-1.md`): throughput and latency of the Engine over the SQLite
//! store on a file, the cost of checkpoints, restore time by checkpoint interval, and offered
//! acquires among many executors. Results are recorded in `docs/measurements/phase-5.md`.
//!
//! `cargo run --release -p entelia-store-sqlite --example measure [-- [quick] [section…]]`, where a
//! section is a number 1–9; none selects all. Section 6 (history growth, `history-lifecycle.md`
//! §7) takes `ENTELIA_MEASURE_TURNS` (default 2 000) and `ENTELIA_MEASURE_TURN_BYTES` (200).
//! Sections 7–9 (idle exposed executors, delays due at once, commits by Workers, Engines and
//! commits per activation) are recorded in `docs/measurements/engine-kernel.md`; section 9 runs
//! each cell for `ENTELIA_MEASURE_CELL_MS` (1 500).
//!
//! `… --example measure -- check` is the automated performance check (directive gate G1, E-08;
//! `scripts/perf-check.sh`): the workloads of sections 1 and 2 (1 Worker; 4 and 16 Workers; 16
//! Workers through 3 Engines), five runs each; per configuration the median of the runs'
//! activations per second and of their p95 activation latency, against the committed baseline
//! `examples/perf-baseline.txt` (`ENTELIA_PERF_BASELINE` names another): a rate below its
//! minimum, or a p95 more than 20 % above the baseline's, is a regression, and so is a run whose
//! store does not `verify`. It exits 1 on a regression.
//!
//! `… --example measure -- scope` measures what a Worker credential's scope costs (engine.md §18):
//! the same one-Worker activations with the global token, a credential without classes, and a
//! credential limited to one class of two (each acquire checks the credential, narrows the offer to
//! its classes and checks the executor's class, in the acquire's transaction). A report, not a gate.

use std::sync::Arc;
use std::time::{Duration, Instant};

use entelia_engine::clock::SystemClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig, ReleaseRequest,
};
use entelia_engine::notify::NoNotifier;
use entelia_engine::scheduler::{Classifier, Fair};
use entelia_engine::store::{ReadTx, Store};
use entelia_engine::{LocalStep, Payload, Sign};
use entelia_store_sqlite::SqliteStore;

type Bench = Engine<SqliteStore, SystemClock, NoNotifier, Fair>;

fn p(key: &str) -> Payload {
    Payload::single(key.as_bytes().to_vec())
}

/// `n` executors in a ring of channels, the first `exposed` of them exposed.
fn ring(n: u64, exposed: u64) -> InitialConfig {
    InitialConfig {
        executors: (0..n).map(|k| (k, p(&format!("e{k}")))).collect(),
        channels: (0..n)
            .map(|k| InitialChannel {
                k,
                plus: (k, Payload::default()),
                minus: ((k + 1) % n, Payload::default()),
            })
            .collect(),
        exposure: (0..exposed).map(|k| (format!("x{k}"), k)).collect(),
    }
}

fn open(dir: &std::path::Path, m0: &InitialConfig, interval: u64) -> Bench {
    let path = dir.join("state.db");
    let store = SqliteStore::create(&path).unwrap();
    Bench::init(&store, &Fair::default(), &SystemClock, m0).unwrap();
    let config = EngineConfig { checkpoint_interval_records: interval, ..EngineConfig::default() };
    Engine::open_with(store, SystemClock, NoNotifier, Fair::default(), config).unwrap()
}

/// One activation: an offered acquire, a commit that reads what arrived and writes one message
/// on its `+` endpoint, a release. Returns the three latencies.
fn cycle(engine: &Bench, worker: &str, round: u64) -> Option<[Duration; 3]> {
    let t0 = Instant::now();
    let a = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: worker.into(),
            executor: None,
            lease_ms: Some(60_000),
        })
        .unwrap()?;
    let t1 = Instant::now();
    let mut steps = Vec::new();
    for (ep, incoming) in &a.view.endpoints {
        if !incoming.is_empty() {
            steps.push(LocalStep::Read { p: *ep, u: Payload::default(), v: incoming.clone() });
        }
    }
    // Keep data small: the data becomes the executor's name plus one counter message.
    let plus = a.view.endpoints.keys().find(|e| e.sign == Sign::Plus).copied();
    let v = p(&format!("m{round}"));
    let kept = p(&format!("{worker}:{round}"));
    steps.push(LocalStep::Comp { data: kept.checked_add(&v).unwrap() });
    if let Some(ep) = plus {
        steps.push(LocalStep::Write { p: ep, d0: kept, v });
    }
    let commit =
        CommitRequest { executor: a.executor, worker: worker.into(), x: a.x, n: 0, steps, inputs: vec![] };
    engine.commit(&commit).unwrap();
    let t2 = Instant::now();
    engine
        .release(&ReleaseRequest {
            executor: a.executor,
            worker: worker.into(),
            x: a.x,
            retry_after_ms: None,
        })
        .unwrap();
    let t3 = Instant::now();
    engine.checkpoint_if_due().unwrap();
    Some([t1 - t0, t2 - t1, t3 - t2])
}

fn percentile(sorted: &[Duration], q: f64) -> Duration {
    sorted[((sorted.len() - 1) as f64 * q).round() as usize]
}

fn ms(d: Duration) -> String {
    format!("{:.2}", d.as_secs_f64() * 1e3)
}

fn report(name: &str, samples: &mut [Duration]) {
    samples.sort();
    println!(
        "| {name} | {} | {} | {} |",
        ms(percentile(samples, 0.5)),
        ms(percentile(samples, 0.99)),
        ms(*samples.last().unwrap())
    );
}

fn main() {
    let quick = std::env::args().any(|a| a == "quick");
    let scale = if quick { 10 } else { 1 };
    let sections: Vec<u32> = std::env::args().filter_map(|a| a.parse().ok()).collect();
    let want = |k: u32| sections.is_empty() || sections.contains(&k);
    // On a real disk, not a tmpfs: the fsync cost is part of what is measured. The directory is
    // `ENTELIA_MEASURE_DIR`, else the workspace's `target`; its filesystem is printed.
    let base = std::env::var_os("ENTELIA_MEASURE_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../../target").into());
    std::fs::create_dir_all(&base).unwrap();
    let dir = tempfile::tempdir_in(&base).unwrap();
    let filesystem = std::process::Command::new("stat")
        .args(["-f", "-c", "%T"])
        .arg(dir.path())
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|_| "unknown".into());
    println!("store directory on a {filesystem} filesystem");
    if std::env::var_os("ENTELIA_MEASURE_KEEP").is_some() {
        println!("stores kept in {}", dir.path().display());
    }
    if std::env::args().any(|a| a == "check") {
        check(&dir);
        return;
    }
    if std::env::args().any(|a| a == "scope") {
        scope(&dir, scale);
        return;
    }
    let all: [fn(&tempfile::TempDir, bool, u64); 9] =
        [section1, section2, section3, section4, section5, section6, section7, section8, section9];
    for (k, run) in (1..).zip(all) {
        if want(k) {
            run(&dir, quick, scale);
        }
    }
    if std::env::var_os("ENTELIA_MEASURE_KEEP").is_some() {
        let _ = dir.keep(); // for inspecting the stores afterwards
    }
}

/// One measured run: `workers` Workers, each through Engine `w mod engines` over one file of a
/// ring of `executors`, doing `cycles` activations between them. Returns activations per second
/// and each activation's three latencies; the store must then `verify` (no safety violation).
fn workload(
    at: &std::path::Path,
    workers: u64,
    engines: usize,
    executors: u64,
    cycles: u64,
) -> (f64, [Vec<Duration>; 3]) {
    let first = open(at, &ring(executors, 0), 0);
    let mut all = vec![Arc::new(first)];
    for _ in 1..engines {
        let store = SqliteStore::open(&at.join("state.db")).unwrap();
        all.push(Arc::new(
            Engine::open_with(store, SystemClock, NoNotifier, Fair::default(), EngineConfig::default())
                .unwrap(),
        ));
    }
    let per = cycles / workers;
    let start = Instant::now();
    let handles: Vec<_> = (0..workers)
        .map(|w| {
            let engine = Arc::clone(&all[w as usize % engines]);
            std::thread::spawn(move || {
                let mut lat: [Vec<Duration>; 3] = Default::default();
                for round in 0..per {
                    if let Some(l) = cycle(&engine, &format!("w{w}"), round) {
                        for i in 0..3 {
                            lat[i].push(l[i]);
                        }
                    }
                }
                lat
            })
        })
        .collect();
    let mut lat: [Vec<Duration>; 3] = Default::default();
    for handle in handles {
        for (all, own) in lat.iter_mut().zip(handle.join().unwrap()) {
            all.extend(own);
        }
    }
    let rate = lat[0].len() as f64 / start.elapsed().as_secs_f64();
    all[0].verify().expect("the store verifies after the run");
    (rate, lat)
}

fn section1(dir: &tempfile::TempDir, _quick: bool, scale: u64) {
    // 1. One Worker, sequential activations: latency of each transition, cycles per second.
    let cycles = 5_000 / scale;
    let (rate, mut lat) = workload(&dir.path().join("seq").tap_mkdir(), 1, 1, 100, cycles);
    println!("## One Worker, {cycles} activations over 100 executors (file store, synchronous = FULL)\n");
    println!("{rate:.0} activations/s (3 write transactions each)\n");
    println!("| transition | p50 ms | p99 ms | max ms |\n|---|---|---|---|");
    for (name, samples) in ["acquire (offered)", "commit", "release"].iter().zip(lat.iter_mut()) {
        report(name, samples);
    }
}

fn section2(dir: &tempfile::TempDir, _quick: bool, scale: u64) {
    // 2. Concurrent Workers, through one Engine or several over the same file (engine.md §10).
    for (workers, engines) in [(4u64, 1usize), (16, 1), (16, 3)] {
        let at = dir.path().join(format!("par{workers}-{engines}")).tap_mkdir();
        let (rate, lat) = workload(&at, workers, engines, 1_000, 2_000 / scale);
        println!(
            "\n{workers} Workers over 1 000 executors, {engines} Engine(s): {rate:.0} activations/s ({} activations)",
            lat[0].len()
        );
    }
}

// ---- the automated performance check (E-08) -----------------------------------------------------

/// The configurations of the check: Workers, Engines, executors, activations per run (those of
/// sections 1 and 2).
const CONFIGURATIONS: [(u64, usize, u64, u64); 4] =
    [(1, 1, 100, 5_000), (4, 1, 1_000, 2_000), (16, 1, 1_000, 2_000), (16, 3, 1_000, 2_000)];
const RUNS: usize = 5;
/// The most a p95 latency may rise above the baseline's.
const P95_SLACK: f64 = 1.20;

/// One line of the baseline: `workers engines minimum-activations/s baseline-p95-ms`.
struct Baseline {
    workers: u64,
    engines: usize,
    minimum: f64,
    p95_ms: f64,
}

fn baselines() -> (std::path::PathBuf, Vec<Baseline>) {
    let path = std::env::var_os("ENTELIA_PERF_BASELINE")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/examples/perf-baseline.txt").into());
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let lines = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            assert_eq!(w.len(), 4, "{}: {l}", path.display());
            Baseline {
                workers: w[0].parse().unwrap(),
                engines: w[1].parse().unwrap(),
                minimum: w[2].parse().unwrap(),
                p95_ms: w[3].parse().unwrap(),
            }
        })
        .collect();
    (path, lines)
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

/// Runs every configuration `RUNS` times, compares the medians with the baseline; exits 1 on a
/// regression.
fn check(dir: &tempfile::TempDir) {
    let (path, baselines) = baselines();
    println!("baseline {}\n", path.display());
    println!(
        "| Workers | Engines | runs (activations/s) | median | minimum | p95 ms (runs) | median p95 | limit | |"
    );
    println!("|---|---|---|---|---|---|---|---|---|");
    let mut regressions = Vec::new();
    let mut measured = Vec::new();
    for (workers, engines, executors, cycles) in CONFIGURATIONS {
        let base = baselines
            .iter()
            .find(|b| b.workers == workers && b.engines == engines)
            .unwrap_or_else(|| panic!("no baseline for {workers} Workers, {engines} Engines"));
        let (mut rates, mut p95s) = (Vec::new(), Vec::new());
        for run in 0..RUNS {
            let at = dir.path().join(format!("check{workers}-{engines}-{run}")).tap_mkdir();
            let (rate, lat) = workload(&at, workers, engines, executors, cycles);
            let mut whole: Vec<Duration> =
                (0..lat[0].len()).map(|i| lat[0][i] + lat[1][i] + lat[2][i]).collect();
            whole.sort();
            rates.push(rate);
            p95s.push(percentile(&whole, 0.95).as_secs_f64() * 1e3);
            let _ = std::fs::remove_dir_all(&at);
        }
        let (rate, p95) = (median(rates.clone()), median(p95s.clone()));
        let limit = base.p95_ms * P95_SLACK;
        let mut verdict = vec![];
        if rate < base.minimum {
            verdict.push(format!("rate {rate:.0} < {:.0}", base.minimum));
        }
        if p95 > limit {
            verdict.push(format!("p95 {p95:.2} ms > {limit:.2} ms"));
        }
        let list = |v: &[f64], digits: usize| {
            v.iter().map(|x| format!("{x:.digits$}")).collect::<Vec<_>>().join(", ")
        };
        println!(
            "| {workers} | {engines} | {} | {rate:.0} | {:.0} | {} | {p95:.2} | {limit:.2} | {} |",
            list(&rates, 0),
            base.minimum,
            list(&p95s, 2),
            if verdict.is_empty() { "pass".to_string() } else { format!("FAIL: {}", verdict.join("; ")) }
        );
        if !verdict.is_empty() {
            regressions.push(format!("{workers} Workers, {engines} Engines: {}", verdict.join("; ")));
        }
        measured.push((workers, engines, base.minimum, p95));
    }
    println!("\nmeasured, as baseline lines (workers engines minimum p95-ms):");
    for (workers, engines, minimum, p95) in measured {
        println!("{workers} {engines} {minimum:.0} {p95:.2}");
    }
    if regressions.is_empty() {
        println!("\nno regression");
    } else {
        println!("\nREGRESSION:\n  {}", regressions.join("\n  "));
        std::process::exit(1);
    }
}

fn section3(dir: &tempfile::TempDir, _quick: bool, scale: u64) {
    // 3. Checkpoint interval: commit cost, restore time, verify time.
    let records = 20_000 / scale;
    println!("\n## Checkpoint interval, journal of {records} records over 100 executors\n");
    println!(
        "| interval | activations/s | checkpoints | restore to |J| − 1 (ms) | restore to |J|/2 (ms) | verify (ms) |"
    );
    println!("|---|---|---|---|---|---|---|");
    for interval in [0, 100, 1_000, 10_000] {
        let engine = open(&dir.path().join(format!("ckpt{interval}")).tap_mkdir(), &ring(100, 0), interval);
        let start = Instant::now();
        for round in 0..records {
            cycle(&engine, "w", round).expect("offered");
        }
        let rate = records as f64 / start.elapsed().as_secs_f64();
        let checkpoints = records.checked_div(interval).unwrap_or(0);
        let t = Instant::now();
        engine.verify().unwrap();
        let verify = t.elapsed();
        let t = Instant::now();
        engine.restore(records - 1).unwrap();
        let near = t.elapsed();
        let t = Instant::now();
        engine.restore(records / 2).unwrap();
        let half = t.elapsed();
        println!("| {interval} | {rate:.0} | {checkpoints} | {} | {} | {} |", ms(near), ms(half), ms(verify));
    }
}

fn section4(dir: &tempfile::TempDir, quick: bool, scale: u64) {
    // 4. Offered acquires among many executable executors (the page is E + 1, not all of them).
    println!("\n## Offered acquire among n executable executors (100 of them exposed and idle)\n");
    println!("| n | p50 ms | p99 ms | max ms |\n|---|---|---|---|");
    for n in if quick { vec![1_000u64, 10_000] } else { vec![1_000u64, 10_000, 100_000] } {
        let engine = open(&dir.path().join(format!("offer{n}")).tap_mkdir(), &ring(n, 100), 0);
        let mut samples = Vec::new();
        for _ in 0..(2_000 / scale) {
            let t = Instant::now();
            let a = engine
                .acquire(&AcquireRequest {
                    classes: None,
                    worker: "w".into(),
                    executor: None,
                    lease_ms: Some(60_000),
                })
                .unwrap()
                .expect("offered");
            samples.push(t.elapsed());
            engine
                .release(&ReleaseRequest {
                    executor: a.executor,
                    worker: "w".into(),
                    x: a.x,
                    retry_after_ms: None,
                })
                .unwrap();
        }
        report(&n.to_string(), &mut samples);
    }
}

fn section5(dir: &tempfile::TempDir, quick: bool, _scale: u64) {
    // 5. The cost of one checkpoint and of a restore as the state grows.
    println!("\n## State size: one checkpoint and one restore among n executors (100 records)\n");
    println!("| n | checkpoint (ms) | checkpoint size (KiB) | restore to 99 (ms) |\n|---|---|---|---|");
    for n in if quick { vec![1_000u64, 10_000] } else { vec![1_000u64, 10_000, 100_000] } {
        let engine = open(&dir.path().join(format!("state{n}")).tap_mkdir(), &ring(n, 0), 0);
        for round in 0..100 {
            cycle(&engine, "w", round).expect("offered");
        }
        let t = Instant::now();
        engine.checkpoint().unwrap();
        let write = t.elapsed();
        let size = engine.store().read(|tx| tx.checkpoint_at_or_before(100)).unwrap().unwrap().state.len();
        let t = Instant::now();
        engine.restore(99).unwrap();
        let restore = t.elapsed();
        println!("| {n} | {} | {} | {} |", ms(write), size / 1024, ms(restore));
    }
}

/// The process's peak resident memory so far (KiB), from `/proc/self/status`; 0 elsewhere.
fn peak_kib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM:")).map(str::to_string))
        .and_then(|l| l.split_whitespace().nth(1).and_then(|v| v.parse().ok()))
        .unwrap_or(0)
}

/// Bytes of the store's files (database and WAL) under `dir`.
fn store_bytes(dir: &std::path::Path) -> u64 {
    std::fs::read_dir(dir).unwrap().filter_map(|e| e.ok()?.metadata().ok()).map(|m| m.len()).sum()
}

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn section6(dir: &tempfile::TempDir, quick: bool, scale: u64) {
    // 6. History growth: one executor whose data grows every turn, as an Agent's transcript does;
    // each commit carries the whole data (a `comp`), so the logical journal grows quadratically.
    let turns = env_u64("ENTELIA_MEASURE_TURNS", 2_000) / if quick { scale } else { 1 };
    let each = env_u64("ENTELIA_MEASURE_TURN_BYTES", 200) as usize;
    let at = dir.path().join("history").tap_mkdir();
    let engine = open(&at, &ring(2, 0), 0);
    println!("\n## History growth: {turns} turns of one executor, {each} bytes more data each turn\n");
    println!(
        "| turns | commit p50 ms | commit p99 ms | data KiB | logical journal MiB | store MiB | store B/record |"
    );
    println!("|---|---|---|---|---|---|---|");
    let window = (turns / 10).max(1);
    let (mut samples, mut logical, mut data) = (Vec::new(), 0u64, Payload::default());
    for turn in 0..turns {
        let a = engine
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(entelia_engine::Identity::Gen(0)),
                lease_ms: Some(60_000),
            })
            .unwrap()
            .expect("offered");
        // varied words, as text is: a periodic filler would hide the chunk boundaries
        const WORDS: [&str; 16] = [
            "the", "file", "was", "read", "and", "its", "summary", "lists", "three", "changes", "to", "make",
            "before", "tests", "run", "again",
        ];
        let mut entry = format!("{{\"turn\":{turn},\"text\":\"");
        let mut r = turn.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        while entry.len() < each.saturating_sub(2) {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            entry.push_str(WORDS[(r % 16) as usize]);
            entry.push(' ');
        }
        entry.truncate(each.saturating_sub(2));
        entry.push_str("\"}");
        let next = a.view.data.checked_add(&p(&entry)).unwrap();
        logical += entry.len() as u64 * (turn + 1);
        data = next.clone();
        let commit = CommitRequest {
            executor: a.executor,
            worker: "w".into(),
            x: a.x,
            n: 0,
            steps: vec![LocalStep::Comp { data: next }],
            inputs: vec![],
        };
        let t = Instant::now();
        engine.commit(&commit).unwrap();
        samples.push(t.elapsed());
        engine
            .release(&ReleaseRequest {
                executor: a.executor,
                worker: "w".into(),
                x: a.x,
                retry_after_ms: None,
            })
            .unwrap();
        if (turn + 1) % window == 0 {
            samples.sort();
            let bytes = store_bytes(&at);
            println!(
                "| {} | {} | {} | {} | {:.1} | {:.1} | {} |",
                turn + 1,
                ms(percentile(&samples, 0.5)),
                ms(percentile(&samples, 0.99)),
                (turn + 1) * each as u64 / 1024,
                logical as f64 / (1 << 20) as f64,
                bytes as f64 / (1 << 20) as f64,
                bytes / (turn + 1)
            );
            samples.clear();
        }
    }
    drop(data);
    let before = peak_kib();
    let t = Instant::now();
    engine.verify().unwrap();
    let verify = t.elapsed();
    let t = Instant::now();
    engine.checkpoint().unwrap();
    let checkpoint = t.elapsed();
    // Archive everything below the checkpoint (history-lifecycle.md §5), then read it again.
    let t = Instant::now();
    let mut segments = 0;
    while engine.store().archive(turns, 1024).unwrap().is_some() {
        segments += 1;
    }
    let archiving = t.elapsed();
    let archived: u64 = std::fs::read_dir(at.join("state.db.archive"))
        .map(|d| d.filter_map(|e| e.ok()?.metadata().ok()).map(|m| m.len()).sum())
        .unwrap_or(0);
    let t = Instant::now();
    engine.verify().unwrap();
    let verify_archived = t.elapsed();
    println!(
        "\narchived {segments} segments in {} ms: {:.1} MiB of files for {:.1} MiB logical; verify over them {} ms",
        ms(archiving),
        archived as f64 / (1 << 20) as f64,
        logical as f64 / (1 << 20) as f64,
        ms(verify_archived)
    );
    let t = Instant::now();
    engine.restore(turns - 1).unwrap();
    let near = t.elapsed();
    let t = Instant::now();
    engine.restore(turns / 2).unwrap();
    let half = t.elapsed();
    println!(
        "\nverify {} ms; checkpoint {} ms; restore to |J| − 1 (from the checkpoint before it: none) {} ms; \
         restore to |J|/2 {} ms; peak RSS {} MiB before verify, {} MiB after",
        ms(verify),
        ms(checkpoint),
        ms(near),
        ms(half),
        before / 1024,
        peak_kib() / 1024
    );

    // Forget (engine.md §3.7) the first three quarters of what is left, then collect the files
    // wholly below the horizon. Sizes are of the files: database, WAL and archive.
    let length = engine.position().unwrap().1;
    let horizon = length * 3 / 4;
    let archive_bytes = || -> u64 {
        std::fs::read_dir(at.join("state.db.archive"))
            .map(|d| d.filter_map(|e| e.ok()?.metadata().ok()).map(|m| m.len()).sum())
            .unwrap_or(0)
    };
    let (store_before, archive_before) = (store_bytes(&at), archive_bytes());
    let t = Instant::now();
    engine.forget(horizon, engine.position().unwrap().0).unwrap();
    let forget = t.elapsed();
    let t = Instant::now();
    let collected = engine.store().collect_archive().unwrap();
    let collect = t.elapsed();
    let t = Instant::now();
    engine.verify().unwrap();
    let verify_after = t.elapsed();
    let t = Instant::now();
    engine.restore(horizon).unwrap();
    let restore_horizon = t.elapsed();
    println!(
        "
forget below {horizon} of {length}: {} ms; {collected} archive files collected in {} ms; \
         store {:.1} → {:.1} MiB (pages freed for reuse, not returned to the file system), archive \
         {:.1} → {:.1} MiB; verify from the base {} ms; restore to the horizon {} ms",
        ms(forget),
        ms(collect),
        store_before as f64 / (1 << 20) as f64,
        store_bytes(&at) as f64 / (1 << 20) as f64,
        archive_before as f64 / (1 << 20) as f64,
        archive_bytes() as f64 / (1 << 20) as f64,
        ms(verify_after),
        ms(restore_horizon)
    );
}

/// An Engine over a store in memory: what a transaction computes, without the disk.
fn in_memory(m0: &InitialConfig) -> Bench {
    let store = SqliteStore::memory().unwrap();
    Bench::init(&store, &Fair::default(), &SystemClock, m0).unwrap();
    Engine::open(store, SystemClock, NoNotifier, Fair::default()).unwrap()
}

fn take(engine: &Bench, executor: Option<u64>) -> Option<entelia_engine::engine::Activation> {
    let executor = executor.map(entelia_engine::Identity::Gen);
    engine
        .acquire(&AcquireRequest { classes: None, worker: "w".into(), executor, lease_ms: Some(60_000) })
        .unwrap()
}

fn give_back(engine: &Bench, a: &entelia_engine::engine::Activation, hint: Option<u64>) {
    let release = ReleaseRequest { executor: a.executor, worker: "w".into(), x: a.x, retry_after_ms: hint };
    engine.release(&release).unwrap();
}

fn section7(_: &tempfile::TempDir, _: bool, scale: u64) {
    // 7. Offered acquires while n exposed executors are idle, all ahead of the one that is ready.
    println!("\n## Offered acquire among n idle exposed executors (store in memory)\n");
    println!("| n, answer | p50 ms | p99 ms | max ms |\n|---|---|---|---|");
    for n in [100u64, 1_000, 10_000] {
        let mut m0 = ring(n, n);
        m0.executors.push((n, p("ready")));
        let engine = in_memory(&m0);
        for k in 0..n {
            let a = take(&engine, Some(k)).expect("executable");
            give_back(&engine, &a, None);
        }
        let (mut found, mut nothing) = (Vec::new(), Vec::new());
        for _ in 0..(200 / scale) {
            let t = Instant::now();
            let a = take(&engine, None).expect("the ready executor");
            found.push(t.elapsed());
            let t = Instant::now();
            assert!(take(&engine, None).is_none(), "the others are idle");
            nothing.push(t.elapsed());
            give_back(&engine, &a, None);
        }
        report(&format!("{n}, an executor"), &mut found);
        report(&format!("{n}, nothing"), &mut nothing);
    }
}

fn section8(dir: &tempfile::TempDir, _: bool, _: u64) {
    // 8. n delays due at the same time: the acquire that finds them, and the next ones.
    println!("\n## n retry delays due at once (file store)\n");
    println!("| n | first acquire ms | next acquires p50 ms |\n|---|---|---|");
    for n in [100u64, 1_000, 10_000] {
        let engine = open(&dir.path().join(format!("due{n}")).tap_mkdir(), &ring(n, 0), 0);
        // by many Workers, so that their transactions share the disk's syncs
        std::thread::scope(|scope| {
            for w in 0..50 {
                let engine = &engine;
                scope.spawn(move || {
                    for k in (w..n).step_by(50) {
                        let a = take(engine, Some(k)).expect("executable");
                        give_back(engine, &a, Some(1));
                    }
                });
            }
        });
        std::thread::sleep(Duration::from_millis(5));
        let mut samples = Vec::new();
        for _ in 0..20 {
            let t = Instant::now();
            take(&engine, None).expect("due");
            samples.push(t.elapsed());
        }
        let first = samples.remove(0);
        samples.sort();
        println!("| {n} | {} | {} |", ms(first), ms(percentile(&samples, 0.5)));
    }
}

/// The processor time of this process so far, user and system, and the bytes it wrote to disk.
fn used() -> (Duration, u64) {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
    // after the command's closing parenthesis; `utime` and `stime` in ticks of 10 ms
    let fields: Vec<&str> = stat.rsplit(')').next().unwrap_or("").split_whitespace().collect();
    let ticks = |i: usize| fields.get(i).and_then(|v| v.parse::<u64>().ok()).unwrap_or(0);
    let io = std::fs::read_to_string("/proc/self/io").unwrap_or_default();
    let written = io.lines().find_map(|l| l.strip_prefix("write_bytes: ")?.parse().ok()).unwrap_or(0);
    (Duration::from_millis(10 * (ticks(11) + ticks(12))), written)
}

/// One Worker until `end`: offered acquires, `commits` commits in each activation, releases.
/// Returns the latency of each commit.
fn commits_until(engine: &Bench, worker: &str, commits: u64, end: Instant) -> Vec<Duration> {
    let mut latencies = Vec::new();
    let mut round = 0u64;
    while Instant::now() < end {
        let request =
            AcquireRequest { classes: None, worker: worker.into(), executor: None, lease_ms: Some(60_000) };
        let Some(a) = engine.acquire(&request).unwrap() else { continue };
        let mut view = a.view;
        for n in 0..commits {
            round += 1;
            let mut steps: Vec<LocalStep> = view
                .endpoints
                .iter()
                .filter(|(_, incoming)| !incoming.is_empty())
                .map(|(ep, incoming)| LocalStep::Read { p: *ep, u: Payload::default(), v: incoming.clone() })
                .collect();
            let (kept, v) = (p(&format!("{worker}:{round}")), p("m"));
            let ep = *view.endpoints.keys().find(|e| e.sign == Sign::Plus).expect("its end of the ring");
            steps.push(LocalStep::Comp { data: kept.checked_add(&v).unwrap() });
            steps.push(LocalStep::Write { p: ep, d0: kept, v });
            let commit = CommitRequest {
                executor: a.executor,
                worker: worker.into(),
                x: a.x,
                n,
                steps,
                inputs: vec![],
            };
            let t = Instant::now();
            let done = engine.commit(&commit).unwrap();
            latencies.push(t.elapsed());
            view = done.next.expect("the right goes on").1;
        }
        let release =
            ReleaseRequest { executor: a.executor, worker: worker.into(), x: a.x, retry_after_ms: None };
        engine.release(&release).unwrap();
    }
    latencies
}

fn section9(dir: &tempfile::TempDir, quick: bool, _: u64) {
    // 9. Commits by Workers, Engines over one store, and commits per activation.
    let cell = Duration::from_millis(env_u64("ENTELIA_MEASURE_CELL_MS", if quick { 300 } else { 1_500 }));
    println!(
        "\n## Commits, {} ms a cell, 1 000 executors (file store, synchronous = FULL)\n",
        cell.as_millis()
    );
    println!(
        "| Workers | Engines | commits per activation | commits/s | CPU µs/commit | p50 ms | p95 ms | p99 ms | KiB written/commit |"
    );
    println!("|---|---|---|---|---|---|---|---|---|");
    for engines in [1usize, 3] {
        for workers in [1u64, 4, 16, 64] {
            for commits in [1u64, 4, 16, 64] {
                let at = dir.path().join(format!("commits{workers}-{engines}-{commits}")).tap_mkdir();
                let mut all = vec![open(&at, &ring(1_000, 0), 10_000)];
                for _ in 1..engines {
                    let store = SqliteStore::open(&at.join("state.db")).unwrap();
                    all.push(Engine::open(store, SystemClock, NoNotifier, Fair::default()).unwrap());
                }
                let (cpu, written) = used();
                let start = Instant::now();
                let mut latencies: Vec<Duration> = std::thread::scope(|scope| {
                    let running: Vec<_> = (0..workers)
                        .map(|w| {
                            let engine = &all[w as usize % engines];
                            scope
                                .spawn(move || commits_until(engine, &format!("w{w}"), commits, start + cell))
                        })
                        .collect();
                    running.into_iter().flat_map(|r| r.join().unwrap()).collect()
                });
                let took = start.elapsed();
                let (cpu_after, written_after) = used();
                all[0].verify().expect("the store verifies after the run");
                latencies.sort();
                let n = latencies.len() as f64;
                println!(
                    "| {workers} | {engines} | {commits} | {:.0} | {:.0} | {} | {} | {} | {:.1} |",
                    n / took.as_secs_f64(),
                    (cpu_after - cpu).as_secs_f64() * 1e6 / n,
                    ms(percentile(&latencies, 0.5)),
                    ms(percentile(&latencies, 0.95)),
                    ms(percentile(&latencies, 0.99)),
                    (written_after - written) as f64 / 1024.0 / n,
                );
                let _ = std::fs::remove_dir_all(&at);
            }
        }
    }
}

trait TapMkdir {
    fn tap_mkdir(self) -> Self;
}

impl TapMkdir for std::path::PathBuf {
    fn tap_mkdir(self) -> Self {
        std::fs::create_dir_all(&self).unwrap();
        self
    }
}

/// The class of a datum `<class>:…` held once (a classifier for this measurement only).
const PREFIX: Classifier = Classifier {
    id: "measure-prefix",
    classify: |data| {
        let mut messages = data.iter();
        let (message, count) = messages.next()?;
        if count != 1 || messages.next().is_some() {
            return None;
        }
        let text = std::str::from_utf8(message).ok()?;
        text.split_once(':').map(|(class, _)| class.to_string())
    },
};

/// One activation under `credential` (`None`: the global token), as [`cycle`] but keeping the
/// executor's class in its data. Returns its class, the acquire's latency and the whole activation's.
fn scoped_cycle(
    engine: &Bench,
    credential: Option<&str>,
    round: u64,
) -> Option<(String, Duration, Duration)> {
    let t0 = Instant::now();
    let a = engine
        .acquire_as(
            credential,
            &AcquireRequest { classes: None, worker: "w".into(), executor: None, lease_ms: Some(60_000) },
        )
        .unwrap()?;
    let t1 = Instant::now();
    let class = (PREFIX.classify)(&a.view.data).expect("a classified executor");
    let mut steps = Vec::new();
    for (ep, incoming) in &a.view.endpoints {
        if !incoming.is_empty() {
            steps.push(LocalStep::Read { p: *ep, u: Payload::default(), v: incoming.clone() });
        }
    }
    steps.push(LocalStep::Comp { data: p(&format!("{class}:{round}")) });
    engine
        .commit_as(
            credential,
            &CommitRequest { executor: a.executor, worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] },
        )
        .unwrap();
    engine
        .release_as(
            credential,
            &ReleaseRequest { executor: a.executor, worker: "w".into(), x: a.x, retry_after_ms: None },
        )
        .unwrap();
    engine.checkpoint_if_due().unwrap();
    Some((class, t1 - t0, Instant::now() - t0))
}

fn scope(dir: &tempfile::TempDir, scale: u64) {
    const EXECUTORS: u64 = 128; // half of class a, half of class b
    let cycles = 4_000 / scale;
    let m0 = InitialConfig {
        executors: (0..EXECUTORS)
            .map(|k| (k, p(&format!("{}:{k}", if k % 2 == 0 { "a" } else { "b" }))))
            .collect(),
        channels: vec![],
        exposure: Default::default(),
    };
    println!(
        "## What a Worker credential's scope costs ({EXECUTORS} executors of two classes, 1 Worker, {cycles} activations, 3 runs)\n"
    );
    println!(
        "| acquire under | activations/s (runs) | acquire p50 ms | acquire p95 ms | activation p50 ms |"
    );
    println!("|---|---|---|---|---|");
    for (label, credential, classes) in [
        ("the global token", None, None),
        ("a credential without classes", Some("plain"), None),
        ("a credential of class a (of a, b)", Some("scoped"), Some(vec!["a".to_string()])),
    ] {
        let (mut rates, mut acquires, mut whole) = (Vec::new(), Vec::new(), Vec::new());
        for run in 0..3 {
            let at = dir.path().join(format!("scope-{}-{run}", credential.unwrap_or("global"))).tap_mkdir();
            let path = at.join("state.db");
            let store = SqliteStore::create(&path).unwrap();
            Bench::init(&store, &Fair::default(), &SystemClock, &m0).unwrap();
            let config = EngineConfig { classifier: PREFIX, ..EngineConfig::default() };
            let engine = Engine::open_with(store, SystemClock, NoNotifier, Fair::default(), config).unwrap();
            if let Some(name) = credential {
                engine.add_credential(name, &[run as u8 + 1; 32], classes.as_deref()).unwrap();
            }
            let start = Instant::now();
            let mut done = 0u64;
            for round in 0..cycles {
                let (class, a, w) = scoped_cycle(&engine, credential, round).expect("an executor to acquire");
                assert!(classes.is_none() || class == "a", "a scoped credential was given class {class}");
                acquires.push(a);
                whole.push(w);
                done += 1;
            }
            rates.push(done as f64 / start.elapsed().as_secs_f64());
        }
        acquires.sort();
        whole.sort();
        let runs = rates.iter().map(|r| format!("{r:.0}")).collect::<Vec<_>>().join(", ");
        println!(
            "| {label} | {runs} | {} | {} | {} |",
            ms(percentile(&acquires, 0.5)),
            ms(percentile(&acquires, 0.95)),
            ms(percentile(&whole, 0.5))
        );
    }
}
