//! A damaged or truncated WAL at open (`store-sqlite.md` §5.2; directive gate G1, E-05). A store
//! is crashed with commits only in its WAL (its files copied while it is open), then its WAL is
//! cut at every frame boundary and inside frames and headers, or one byte of it is changed: in the
//! WAL header (magic, page size, salt, checksum) and in each frame (its page number, salt,
//! checksum, and data; and a byte of a value the last commits wrote). Each such store, opened, is either refused (`open`, `verify`,
//! `check_archive` or `check_rows` fails) or holds exactly the state after one of the commits:
//! SQLite's recovery keeps the frames up to the last whole, valid commit before the damage. Never
//! a state between commits, and never one no commit made. A cut WAL keeps more commits the longer
//! it is; the whole WAL keeps all of them.

use std::path::Path;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig, OutputRequest,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_store_sqlite::SqliteStore;
use rusqlite::{Connection, OpenFlags};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 0, classifier: Classifier::NONE };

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

/// Every table and index definition and every row, sorted.
fn dump(path: &Path) -> Vec<String> {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    let mut out = vec![];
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

/// A store whose WAL holds a few commits of every kind, crashed: its database file and WAL, and
/// the state after each commit (the first: none of them).
fn crashed(dir: &Path) -> (Vec<u8>, Vec<u8>, Vec<Vec<String>>) {
    let path = dir.join("state.db");
    {
        let store = SqliteStore::create(&path).unwrap();
        let m0 = InitialConfig {
            executors: vec![(0, Payload::single(b"a".to_vec())), (1, Payload::single(b"b".to_vec()))],
            channels: vec![InitialChannel {
                k: 0,
                plus: (0, Payload::default()),
                minus: (1, Payload::default()),
            }],
            exposure: vec![("u".into(), 0)],
        };
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0).unwrap();
    }
    let c = Connection::open(&path).unwrap();
    c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
    drop(c);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine =
        Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, CONFIG).unwrap();
    let mut states = vec![dump(&path)];
    let holder = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    let held = engine.acquire(&holder).unwrap().unwrap();
    states.push(dump(&path));
    for round in 0..4u64 {
        let request = AcquireRequest {
            classes: None,
            worker: "h".into(),
            executor: Some(Identity::Gen(1)),
            lease_ms: None,
        };
        let a = engine.acquire(&request).unwrap().unwrap();
        states.push(dump(&path));
        let data = if round % 2 == 0 { noise(round, 12_000) } else { format!("small-{round}").into_bytes() };
        let steps = vec![LocalStep::Comp { data: Payload::single(data) }];
        let commit =
            CommitRequest { executor: a.executor, worker: "h".into(), x: a.x, n: a.n, steps, inputs: vec![] };
        engine.commit(&commit).unwrap();
        states.push(dump(&path));
        engine
            .release(&ReleaseRequest {
                executor: a.executor,
                worker: "h".into(),
                x: a.x,
                retry_after_ms: None,
            })
            .unwrap();
        states.push(dump(&path));
        engine.submit_input("u", format!("input-{round}").as_bytes(), None).unwrap();
        states.push(dump(&path));
        let output = OutputRequest {
            executor: held.executor,
            worker: "w".into(),
            x: held.x,
            key: format!("out-{round}"),
            body: format!("body-{round}").into_bytes(),
        };
        engine.post_output(&output).unwrap();
        states.push(dump(&path));
    }
    // The crash: the files as they are while the store is open.
    let files = (std::fs::read(&path).unwrap(), std::fs::read(path.with_extension("db-wal")).unwrap());
    drop(engine);
    (files.0, files.1, states)
}

/// The store made of `db` and `wal`, opened: its state, or why it is refused.
fn opened(db: &[u8], wal: &[u8]) -> Result<Vec<String>, String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    std::fs::write(&path, db).unwrap();
    std::fs::write(path.with_extension("db-wal"), wal).unwrap();
    let store = SqliteStore::open(&path).map_err(|e| format!("open: {e:?}"))?;
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine: TestEngine<'_> = Engine::open_with(store, &clock, &notifier, Fifo, CONFIG)
        .map_err(|e| format!("Engine::open: {e:?}"))?;
    engine.verify().map_err(|e| format!("verify: {e:?}"))?;
    engine.store().check_archive().map_err(|e| format!("check_archive: {e}"))?;
    engine.store().check_rows().map_err(|e| format!("check_rows: {e}"))?;
    drop(engine);
    Ok(dump(&path))
}

/// The commit whose state `found` is, if any (the latest of equal ones).
fn which(states: &[Vec<String>], found: &[String]) -> Option<usize> {
    states.iter().rposition(|s| s == found)
}

#[test]
fn a_cut_or_damaged_wal_opens_at_a_commit_or_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let (db, wal, states) = crashed(dir.path());
    let page = u32::from_be_bytes(wal[8..12].try_into().unwrap()) as usize;
    let frame = 24 + page;
    let frames = (wal.len() - 32) / frame;
    assert_eq!(wal.len(), 32 + frames * frame);
    assert!(frames > 10, "{frames} frames");
    let last = states.len() - 1;
    assert_eq!(which(&states, &opened(&db, &wal).unwrap()), Some(last), "the whole WAL keeps every commit");

    let mut wrong = vec![];
    let (mut kept, mut refused) = (0, 0);
    let mut judge = |what: String, result: Result<Vec<String>, String>| -> Option<usize> {
        match result {
            Err(_) => {
                refused += 1;
                None
            }
            Ok(found) => match which(&states, &found) {
                Some(index) => {
                    kept += 1;
                    Some(index)
                }
                None => {
                    wrong.push(what);
                    None
                }
            },
        }
    };

    // Cut: inside the header, at each frame's end, and inside each frame.
    let mut lengths = vec![0, 1, 16, 31];
    for k in 0..=frames {
        let end = 32 + k * frame;
        lengths.push(end);
        if k < frames {
            lengths.extend([end + 1, end + 24, end + 24 + page / 2]);
        }
    }
    let mut previous = 0;
    for length in lengths {
        let index = judge(format!("cut at {length}"), opened(&db, &wal[..length]));
        let index = index.unwrap_or_else(|| panic!("a WAL cut at {length} is refused or wrong"));
        assert!(index >= previous, "a longer WAL keeps fewer commits ({length}: {index} < {previous})");
        previous = index;
    }
    assert_eq!(previous, last);

    // One byte changed: in the header, and in each frame's page number, salt, checksum and data.
    let mut offsets = vec![0, 8, 16, 24];
    for k in 0..frames {
        let start = 32 + k * frame;
        offsets.extend([start + 3, start + 8, start + 16, start + 24 + page / 2]);
    }
    // and a byte of a value the last commits wrote, in its latest frame
    for needle in [&b"input-3"[..], b"body-3", b"small-3"] {
        let at = wal.windows(needle.len()).rposition(|w| w == needle).unwrap();
        offsets.push(at + needle.len() - 1);
    }
    for offset in offsets {
        let mut damaged = wal.clone();
        damaged[offset] ^= 1;
        judge(format!("a byte changed at {offset}"), opened(&db, &damaged));
    }
    eprintln!("{frames} frames of {page} bytes; {kept} opened at a commit, {refused} refused");
    assert!(wrong.is_empty(), "states after no commit: {wrong:?}");
}
