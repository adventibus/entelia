//! Corruption detection (`store-sqlite.md` §5.2; directive gate G1, E-05): a store damaged at
//! rest, then opened. Each damage is one changed byte, or one changed value, in a place the
//! Engine reads: a record row (its steps, its generation, its actor), a chunk of a record's
//! steps, an archived segment file, the meta row (each of its fields), an executor's data, a
//! receipt, an input, an output, a right, an exposure (more of the rows that decide access in
//! `access.rs`); and a truncated database file. `open`, then `verify`,
//! `check_archive` and `check_rows` (what `entelia-server verify` runs) must report each one; never
//! pass on a store that answers differently from the one written. An Engine reading a damaged
//! receipt, input or output answers `Corrupt` and changes nothing. A damaged or truncated WAL is
//! SQLite's: recovery ends before the damage, at a committed state (`wal.rs`).

use std::path::{Path, PathBuf};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialChannel, InitialConfig,
    OutputRequest, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_store_sqlite::SqliteStore;
use rusqlite::Connection;

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 4, classifier: Classifier::NONE };

/// Bytes that occur nowhere else (xorshift).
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

/// The payload `gen:1` computes in record `index` of generation `generation`: large and stored in
/// chunks for the first 8 records, small and inline (with a marker found nowhere else) after.
fn payload(generation: u64, index: u64) -> Vec<u8> {
    if index <= 8 {
        noise(index, 40_000)
    } else {
        format!("marker-g{generation}-r{index:04}-{}", "x".repeat(40)).into_bytes()
    }
}

fn commit(engine: &TestEngine<'_>, executor: u64, data: Vec<u8>) -> u64 {
    let request = AcquireRequest {
        classes: None,
        worker: "h".into(),
        executor: Some(Identity::Gen(executor)),
        lease_ms: None,
    };
    let a = engine.acquire(&request).unwrap().unwrap();
    let steps = vec![LocalStep::Comp { data: Payload::single(data) }];
    let commit =
        CommitRequest { executor: a.executor, worker: "h".into(), x: a.x, n: a.n, steps, inputs: vec![] };
    let record = engine.commit(&commit).unwrap().record;
    engine.checkpoint_if_due().unwrap();
    let release = ReleaseRequest { executor: a.executor, worker: "h".into(), x: a.x, retry_after_ms: None };
    engine.release(&release).unwrap();
    record
}

/// 12 records of generation 0, a restore to 8, 6 records of generation 1 (9–14); checkpoints at
/// 4, 8 and 12; records 1–4 archived; `gen:0` holds a right, an input pending for it, two outputs
/// posted by it, the first acknowledged. Closed, its WAL merged.
fn prepare(dir: &Path) -> PathBuf {
    let path = dir.join("state.db");
    {
        let store = SqliteStore::create(&path).unwrap();
        let m0 = InitialConfig {
            executors: vec![
                (0, Payload::single(b"a".to_vec())),
                (1, Payload::single(b"m0-of-gen-1".to_vec())),
            ],
            channels: vec![InitialChannel {
                k: 0,
                plus: (0, Payload::default()),
                minus: (1, Payload::default()),
            }],
            exposure: vec![("u".into(), 0)],
        };
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0).unwrap();
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    for index in 1..=12 {
        assert_eq!(commit(&engine, 1, payload(0, index)), index);
    }
    engine.restore(8).unwrap();
    for index in 9..=14 {
        assert_eq!(commit(&engine, 1, payload(1, index)), index);
    }
    assert_eq!(engine.store().archive(4, 4).unwrap(), Some((1, 4)));
    let request = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    let a = engine.acquire(&request).unwrap().unwrap();
    engine.submit_input("u", b"submitted-input-body", None).unwrap();
    for key in ["out-1", "out-2"] {
        let output = OutputRequest {
            executor: a.executor,
            worker: "w".into(),
            x: a.x,
            key: key.into(),
            body: format!("body-of-{key}").into_bytes(),
        };
        assert!(engine.post_output(&output).unwrap());
    }
    assert_eq!(engine.ack_outputs("u", 1).unwrap(), 1);
    engine.verify().unwrap();
    assert_eq!(engine.store().check_archive().unwrap(), 1);
    assert!(engine.store().check_rows().unwrap() > 0);
    drop(engine);
    let c = Connection::open(&path).unwrap();
    c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
    drop(c);
    assert!(!dir.join("state.db-wal").exists());
    path
}

/// A copy of the prepared store and its archive in a new directory.
fn copy(template: &Path) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    for entry in std::fs::read_dir(template.parent().unwrap()).unwrap() {
        let entry = entry.unwrap();
        let target = dir.path().join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            std::fs::create_dir(&target).unwrap();
            for file in std::fs::read_dir(entry.path()).unwrap() {
                let file = file.unwrap();
                std::fs::copy(file.path(), target.join(file.file_name())).unwrap();
            }
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
    let path = dir.path().join("state.db");
    (dir, path)
}

/// What `entelia-server verify` runs: open, `verify`, `check_archive`, `check_rows`. The first
/// error, as text.
fn check(path: &Path) -> Result<(), String> {
    let store = SqliteStore::open(path).map_err(|e| format!("open: {e}"))?;
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, CONFIG)
        .map_err(|e| format!("Engine::open: {e:?}"))?;
    engine.verify().map_err(|e| format!("verify: {e:?}"))?;
    engine.store().check_archive().map_err(|e| format!("check_archive: {e}"))?;
    engine.store().check_rows().map_err(|e| format!("check_rows: {e}"))?;
    Ok(())
}

/// Flips the low bit of the byte at `offset` into the one occurrence of `needle` in `file`.
fn flip_in(file: &Path, needle: &[u8], offset: usize) {
    let mut bytes = std::fs::read(file).unwrap();
    let found: Vec<usize> =
        bytes.windows(needle.len()).enumerate().filter(|(_, w)| *w == needle).map(|(i, _)| i).collect();
    assert_eq!(found.len(), 1, "{} occurrences of the needle in {}", found.len(), file.display());
    bytes[found[0] + offset] ^= 1;
    std::fs::write(file, bytes).unwrap();
}

/// One change by SQL, as a damaged byte of the value would make it.
fn change(path: &Path, sql: &str) {
    let c = Connection::open(path).unwrap();
    assert_eq!(c.execute(sql, []).unwrap(), 1, "{sql}");
}

fn segment_file(path: &Path) -> PathBuf {
    let dir = path.with_file_name("state.db.archive");
    std::fs::read_dir(dir).unwrap().next().unwrap().unwrap().path()
}

type Damage = (&'static str, Box<dyn Fn(&Path)>);

fn damages() -> Vec<Damage> {
    let marker = payload(1, 10);
    let large = noise(6, 40_000);
    vec![
        ("a record row: a byte of its steps", Box::new(move |p: &Path| flip_in(p, &marker[..20], 15))),
        (
            "a record row: its generation",
            Box::new(|p: &Path| change(p, "UPDATE record SET generation = 0 WHERE idx = 10")),
        ),
        (
            "a record row: its actor",
            Box::new(|p: &Path| {
                change(
                    p,
                    "UPDATE record SET actor = (SELECT actor FROM record WHERE idx = 9) || ' ' WHERE idx = 10",
                )
            }),
        ),
        (
            "a record row: its declaration",
            Box::new(|p: &Path| change(p, "UPDATE record SET decl = x'00' WHERE idx = 10")),
        ),
        (
            "a chunk: a byte of a record's steps",
            Box::new(move |p: &Path| flip_in(p, &large[20_000..20_032], 7)),
        ),
        (
            "an archived segment file: one byte",
            Box::new(|p: &Path| {
                let file = segment_file(p);
                let mut bytes = std::fs::read(&file).unwrap();
                bytes[200] ^= 1;
                std::fs::write(file, bytes).unwrap();
            }),
        ),
        (
            "the meta row: generation",
            Box::new(|p: &Path| change(p, "UPDATE meta SET generation = generation - 1")),
        ),
        (
            "the meta row: journal_length + 1",
            Box::new(|p: &Path| change(p, "UPDATE meta SET journal_length = journal_length + 1")),
        ),
        (
            "the meta row: journal_length - 1",
            Box::new(|p: &Path| change(p, "UPDATE meta SET journal_length = journal_length - 1")),
        ),
        (
            "the meta row: next_right",
            Box::new(|p: &Path| change(p, "UPDATE meta SET next_right = next_right - 2")),
        ),
        ("the meta row: next_seq", Box::new(|p: &Path| change(p, "UPDATE meta SET next_seq = next_seq - 1"))),
        ("the meta row: a byte of m0", Box::new(|p: &Path| flip_in(p, b"m0-of-gen-1", 3))),
        ("the meta row: horizon", Box::new(|p: &Path| change(p, "UPDATE meta SET horizon = 4"))),
        ("the meta row: x_floor", Box::new(|p: &Path| change(p, "UPDATE meta SET x_floor = 3"))),
        ("the meta row: input_floor", Box::new(|p: &Path| change(p, "UPDATE meta SET input_floor = 5"))),
        (
            "an executor row: its data",
            Box::new(|p: &Path| {
                change(
                    p,
                    "UPDATE executor SET data = (SELECT data FROM executor WHERE cre LIKE '%0') WHERE cre LIKE '%1'",
                )
            }),
        ),
        (
            "a receipt: its index",
            Box::new(|p: &Path| {
                change(p, "UPDATE receipt SET idx = idx - 1 WHERE idx = 10 AND generation = 1")
            }),
        ),
        (
            "a receipt: its generation",
            Box::new(|p: &Path| {
                change(p, "UPDATE receipt SET generation = 0 WHERE idx = 10 AND generation = 1")
            }),
        ),
        (
            "a receipt: its right",
            Box::new(|p: &Path| {
                change(p, "UPDATE receipt SET x = x + 1000 WHERE idx = 10 AND generation = 1")
            }),
        ),
        (
            "a receipt: its commit number",
            Box::new(|p: &Path| change(p, "UPDATE receipt SET n = n + 1 WHERE idx = 14 AND generation = 1")),
        ),
        ("an input: a byte of its body", Box::new(|p: &Path| flip_in(p, b"submitted-input-body", 4))),
        ("an input: its alias", Box::new(|p: &Path| change(p, "UPDATE input SET alias = 'v'"))),
        ("an input: its fence", Box::new(|p: &Path| change(p, "UPDATE input SET fence = 1"))),
        (
            "an input: taken",
            Box::new(|p: &Path| change(p, "UPDATE input SET taken_idx = 9, taken_generation = 1")),
        ),
        ("an input: its time", Box::new(|p: &Path| change(p, "UPDATE input SET submitted = submitted + 1"))),
        ("an output: a byte of its body", Box::new(|p: &Path| flip_in(p, b"body-of-out-2", 9))),
        (
            "an output: its key",
            Box::new(|p: &Path| change(p, "UPDATE output SET key = 'out-3' WHERE acked = 0")),
        ),
        (
            "an output: its executor",
            Box::new(|p: &Path| {
                change(p, "UPDATE output SET cre = '0:00000000000000000001' WHERE acked = 0")
            }),
        ),
        (
            "an output: acknowledged",
            Box::new(|p: &Path| change(p, "UPDATE output SET acked = 1, body = x'' WHERE acked = 0")),
        ),
        (
            "an output: no longer acknowledged",
            Box::new(|p: &Path| change(p, "UPDATE output SET acked = 0 WHERE acked = 1")),
        ),
        (
            "a right: its time",
            Box::new(|p: &Path| change(p, r#"UPDATE "right" SET observed_at = observed_at - 1"#)),
        ),
        ("an exposure: its alias", Box::new(|p: &Path| change(p, "UPDATE exposure SET alias = 'v'"))),
        (
            "the database file truncated to half",
            Box::new(|p: &Path| {
                let file = std::fs::OpenOptions::new().write(true).open(p).unwrap();
                let size = file.metadata().unwrap().len();
                file.set_len(size / 2).unwrap();
            }),
        ),
    ]
}

#[test]
fn every_damage_is_reported() {
    let dir = tempfile::tempdir().unwrap();
    let template = prepare(dir.path());
    check(&template).unwrap();
    let mut missed = vec![];
    for (name, damage) in damages() {
        let (_dir, path) = copy(&template);
        damage(&path);
        match check(&path) {
            Ok(()) => {
                eprintln!("NOT REPORTED  {name}");
                missed.push(name);
            }
            Err(e) => {
                eprintln!("reported      {name}: {}", e.chars().take(160).collect::<String>());
                // what a digest covers (§4.7) is reported by its digest, not by chance elsewhere
                let by = if name.starts_with("a chunk") {
                    Some("differs from its key")
                } else if [
                    "a record row",
                    "the meta row",
                    "a receipt",
                    "an input",
                    "an output",
                    "a right",
                    "an exposure",
                ]
                .iter()
                .any(|covered| name.starts_with(covered))
                {
                    Some("differs from its digest")
                } else {
                    None
                };
                if let Some(by) = by
                    && !e.contains(by)
                {
                    missed.push(name);
                }
            }
        }
    }
    assert!(missed.is_empty(), "damage not reported, or not by its digest: {missed:?}");
}

/// Rows that no digest covers and `verify` does not derive (`store-sqlite.md` §5.2): an executor's
/// scheduling columns. Pinned, so that the limit is known and this test changes with it.
#[test]
fn damage_to_scheduling_columns_is_not_reported() {
    let dir = tempfile::tempdir().unwrap();
    let template = prepare(dir.path());
    let unchecked = [
        "UPDATE executor SET last_acquired = 77 WHERE cre LIKE '%0'",
        "UPDATE executor SET offer_key = offer_key + 1 WHERE cre LIKE '%0'",
    ];
    for sql in unchecked {
        let (_dir, path) = copy(&template);
        change(&path, sql);
        assert_eq!(check(&path), Ok(()), "{sql}");
    }
}

/// An Engine over a store whose receipt, input or output is damaged while it is open: the read
/// that meets it answers `Corrupt`, never an answer from the damage, and a write that would rest
/// on it changes nothing (the store stops: the server, at `Corrupt`, stops serving; its tests).
#[test]
fn an_engine_reading_a_damaged_receipt_input_or_output_answers_corrupt() {
    let dir = tempfile::tempdir().unwrap();
    let template = prepare(dir.path());
    let corrupt = |r: Result<String, EngineError>| match r {
        Err(EngineError::Corrupt(m)) => assert!(m.contains("differs from its digest"), "{m}"),
        other => panic!("not Corrupt: {other:?}"),
    };
    let (_dir, path) = copy(&template);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    let rights: Vec<(i64, i64)> = {
        let c = Connection::open(&path).unwrap();
        let mut q = c.prepare("SELECT x, n FROM receipt WHERE idx = 10 AND generation = 1").unwrap();
        q.query_map([], |r| Ok((r.get(0)?, r.get(1)?))).unwrap().map(Result::unwrap).collect()
    };
    let (x, n) = (rights[0].0 as u64, rights[0].1 as u64);
    assert!(engine.outcome(x, n).is_ok());
    change(&path, "UPDATE receipt SET idx = idx - 1 WHERE idx = 10 AND generation = 1");
    corrupt(engine.outcome(x, n).map(|o| format!("{o:?}")));

    assert!(engine.input_status("u", 1).is_ok());
    change(&path, "UPDATE input SET fence = 1");
    corrupt(engine.input_status("u", 1).map(|o| format!("{o:?}")));

    assert!(engine.outputs("u", 0, 10).is_ok());
    change(&path, "UPDATE output SET key = 'out-3' WHERE acked = 0");
    corrupt(engine.outputs("u", 0, 10).map(|o| format!("{o:?}")));
    let before: i64 = Connection::open(&path)
        .unwrap()
        .query_row("SELECT count(*) FROM output WHERE acked = 1", [], |r| r.get(0))
        .unwrap();
    corrupt(engine.ack_outputs("u", 10).map(|o| format!("{o:?}")));
    let after: i64 = Connection::open(&path)
        .unwrap()
        .query_row("SELECT count(*) FROM output WHERE acked = 1", [], |r| r.get(0))
        .unwrap();
    assert_eq!(before, after, "an acknowledgement resting on a damaged output changes nothing");
}

/// A damaged WAL frame (SQLite's, `store-sqlite.md` §5.2): recovery ends the WAL before it. The
/// store opens at an earlier committed state, which verifies; the commits from that frame on are
/// gone. A copy of the files of an open store stands for a crash.
#[test]
fn a_damaged_wal_frame_ends_recovery_before_it() {
    let dir = tempfile::tempdir().unwrap();
    let template = prepare(dir.path());
    let (_dir, path) = copy(&template);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    let (_, before) = engine.position().unwrap();
    for index in 1..=3 {
        commit(&engine, 1, format!("in-the-wal-{index}").into_bytes());
    }
    // Two crashes: the files copied while the store is open, its archive with them.
    let (whole_dir, whole) = self::copy(&path);
    let (crashed, copy) = self::copy(&path);
    drop(engine);
    // The first frame of the second commit: the first to hold its data (frames are appended).
    let wal = copy.with_extension("db-wal");
    let mut bytes = std::fs::read(&wal).unwrap();
    let at = bytes.windows(12).position(|w| w == b"in-the-wal-2").unwrap();
    assert!(!bytes[..at].windows(12).any(|w| w == b"in-the-wal-3"));
    bytes[at + 3] ^= 1;
    std::fs::write(&wal, bytes).unwrap();
    let _keep = (whole_dir, crashed);
    let length = |p: &Path| {
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = Engine::open(SqliteStore::open(p).unwrap(), &clock, &notifier, Fifo).unwrap();
        engine.verify().unwrap();
        engine.position().unwrap().1
    };
    assert_eq!(length(&whole), before + 3, "undamaged, every commit is recovered");
    assert_eq!(length(&copy), before + 1, "the commits from the damaged frame on are lost, unreported");
}
