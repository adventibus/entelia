//! Power loss (`store-sqlite.md` §5.1; directive gate G1, E-03): the operating system loses every
//! write not yet synced. The VFS wrapper keeps each file of the store as of its last `sync` and,
//! at each `sync` call SQLite makes, writes what a power loss just then leaves ([`power_track`]):
//! the database file and its WAL as last synced (every unsynced write lost), and as last synced
//! with the first half of each file's unsynced writes (some reached the disk, in order). The WAL
//! index (`-shm`) is never durable; SQLite rebuilds it from the WAL.
//!
//! A workload of one-transaction operations runs through it: acquires, commits (large ones in
//! chunks), releases, inputs submitted, outputs posted and acknowledged, Engine checkpoints, a
//! restore, and SQLite checkpoints that move the WAL into the database file and truncate it (the
//! `sync`s of the database file). Each image, opened:
//!
//! - opens, and `verify`, `check_archive` and `check_rows` pass;
//! - holds exactly the state after some operation, nothing between;
//! - holds every operation acknowledged (returned `Ok`) before the power loss: that state is the
//!   one after the last acknowledged operation, or after a later one.
//!
//! Not modelled: a file's directory entry (the store's files exist before the workload starts),
//! and writes reordered within one file between two `sync`s beyond "a prefix of them".

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig, OutputRequest,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_sqlite_faults::{power_note, power_stop, power_track, register};
use entelia_store_sqlite::SqliteStore;
use rusqlite::{Connection, OpenFlags};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

/// No checkpoint after a commit: each Engine operation is at most one write transaction.
const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 0, classifier: Classifier::NONE };

fn m0() -> InitialConfig {
    InitialConfig {
        executors: vec![(0, Payload::single(b"a".to_vec())), (1, Payload::single(b"b".to_vec()))],
        channels: vec![InitialChannel {
            k: 0,
            plus: (0, Payload::default()),
            minus: (1, Payload::default()),
        }],
        exposure: vec![("u".into(), 0)],
    }
}

/// Bytes no compressor shortens (xorshift).
fn noise(seed: u64, len: usize) -> Vec<u8> {
    let mut s = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..len)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s as u8
        })
        .collect()
}

/// Every table and index definition and every row, sorted, through a read-only connection.
fn dump(path: &Path) -> Vec<String> {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    let version: i64 = c.query_row("PRAGMA user_version", [], |r| r.get(0)).unwrap();
    let mut out = vec![format!("user_version {version}")];
    let mut schema = c.prepare("SELECT type, name, sql FROM sqlite_master ORDER BY name").unwrap();
    let schema: Vec<(String, String, Option<String>)> = schema
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    for (kind, name, sql) in &schema {
        out.push(format!("{kind} {name}: {sql:?}"));
        if kind != "table" {
            continue;
        }
        let mut select = c.prepare(&format!("SELECT * FROM \"{name}\"")).unwrap();
        let n = select.column_count();
        let mut rows: Vec<String> = select
            .query_map([], |r| {
                Ok((0..n).map(|i| format!("{:?}", r.get_ref(i).unwrap())).collect::<Vec<_>>().join(", "))
            })
            .unwrap()
            .map(Result::unwrap)
            .collect();
        rows.sort();
        out.extend(rows.into_iter().map(|row| format!("{name}: {row}")));
    }
    out
}

/// Runs the workload on the store at `state`; returns the state before it and after each of its
/// operations. `done` counts the operations that have returned.
fn workload(state: &Path, done: &AtomicUsize) -> Vec<Vec<String>> {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine: TestEngine<'_> =
        Engine::open_with(SqliteStore::open(state).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    let mut states = vec![dump(state)];
    let step = |states: &mut Vec<Vec<String>>| {
        states.push(dump(state));
        done.store(states.len() - 1, Ordering::SeqCst);
    };
    let holder = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    let mut held = engine.acquire(&holder).unwrap().unwrap();
    step(&mut states);
    let side = Connection::open(state).unwrap();
    for round in 0..8u64 {
        let request = AcquireRequest {
            classes: None,
            worker: "h".into(),
            executor: Some(Identity::Gen(1)),
            lease_ms: None,
        };
        let a = engine.acquire(&request).unwrap().unwrap();
        step(&mut states);
        let data = if round % 2 == 0 { noise(round, 30_000) } else { format!("small-{round}").into_bytes() };
        let steps = vec![LocalStep::Comp { data: Payload::single(data) }];
        let commit =
            CommitRequest { executor: a.executor, worker: "h".into(), x: a.x, n: a.n, steps, inputs: vec![] };
        engine.commit(&commit).unwrap();
        step(&mut states);
        engine
            .release(&ReleaseRequest {
                executor: a.executor,
                worker: "h".into(),
                x: a.x,
                retry_after_ms: None,
            })
            .unwrap();
        step(&mut states);
        engine.submit_input("u", format!("input-{round}").as_bytes(), None).unwrap();
        step(&mut states);
        let output = OutputRequest {
            executor: held.executor,
            worker: "w".into(),
            x: held.x,
            key: format!("out-{round}"),
            body: format!("body-{round}").into_bytes(),
        };
        assert!(engine.post_output(&output).unwrap());
        step(&mut states);
        if round % 3 == 2 {
            engine.ack_outputs("u", round).unwrap();
            step(&mut states);
            engine.checkpoint().unwrap();
            step(&mut states);
        }
        if round == 5 {
            engine.restore(2).unwrap();
            step(&mut states);
            // a restore ends every right
            held = engine.acquire(&holder).unwrap().unwrap();
            step(&mut states);
        }
        if round % 2 == 1 {
            // SQLite's checkpoint: the WAL into the database file (its `sync`s), the WAL truncated
            side.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
            step(&mut states);
        }
    }
    states
}

/// The image's store, opened: it verifies; returns its state.
fn opened(image: &Path) -> Result<Vec<String>, String> {
    let state = image.join("state.db");
    let store = SqliteStore::open(&state).map_err(|e| format!("open: {e:?}"))?;
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine: TestEngine<'_> = Engine::open_with(store, &clock, &notifier, Fifo, CONFIG)
        .map_err(|e| format!("Engine::open: {e:?}"))?;
    engine.verify().map_err(|e| format!("verify: {e:?}"))?;
    engine.store().check_archive().map_err(|e| format!("check_archive: {e}"))?;
    engine.store().check_rows().map_err(|e| format!("check_rows: {e}"))?;
    drop(engine);
    Ok(dump(&state))
}

#[test]
fn a_power_loss_at_each_sync_keeps_every_acknowledged_operation() {
    register();
    let dir = tempfile::tempdir().unwrap();
    // SQLite names files by their full, canonical path.
    let root = std::fs::canonicalize(dir.path()).unwrap();
    let state = root.join("state.db");
    {
        let store = SqliteStore::create(&state).unwrap();
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0()).unwrap();
    }
    let images = root.join("images");
    let done = Arc::new(AtomicUsize::new(0));
    let files: Vec<PathBuf> = vec![state.clone(), root.join("state.db-wal")];
    power_track(&files, &images);
    let noted = Arc::clone(&done);
    power_note(move || noted.load(Ordering::SeqCst).to_string());
    let states = workload(&state, &done);
    let points = power_stop();

    let mut checked = 0;
    let mut lost_in_flight = 0;
    let mut failures = vec![];
    let mut names: Vec<_> = std::fs::read_dir(&images).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    for image in names.iter().filter(|p| p.is_dir()) {
        let name = image.file_name().unwrap().to_string_lossy().into_owned();
        let point = &name[..5];
        let acknowledged: usize =
            std::fs::read_to_string(images.join(format!("{point}-note"))).unwrap().parse().unwrap();
        checked += 1;
        match opened(image) {
            Err(e) => failures.push(format!("{name}: {e}")),
            Ok(found) => match states.iter().rposition(|s| *s == found) {
                None => failures.push(format!("{name}: a state after no operation")),
                Some(_) if !states[acknowledged..].contains(&found) => failures
                    .push(format!("{name}: an acknowledged operation is lost ({acknowledged} acknowledged)")),
                Some(_) => {
                    if states[acknowledged] == found && states.get(acknowledged + 1) != Some(&found) {
                        lost_in_flight += 1;
                    }
                }
            },
        }
    }
    eprintln!(
        "{points} sync points, {checked} images checked, {lost_in_flight} lost an operation in flight, {} operations",
        states.len() - 1
    );
    assert!(failures.is_empty(), "{} of {checked} images fail:\n{}", failures.len(), failures.join("\n"));
    assert!(points > 40, "{points} sync points: fewer than the workload's write transactions");
    assert!(lost_in_flight > 0, "no image lost anything: the power loss is not simulated");
}
