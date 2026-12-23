//! Archived segments (`store-sqlite.md` §4.3, `history-lifecycle.md` §5): moving the oldest
//! records into immutable files changes nothing the Engine reads. Replay, `verify`, restores to
//! any prefix (inside archived ranges too), receipts and `outcome()`, and backups give what the
//! same history gives unarchived; a missing or changed file is an error, never a shorter history.

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig, Outcome,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{ReadTx, RecordRow, Store};
use entelia_engine::{ChannelName, Endpoint, Identity, LocalStep, Payload, Sign};
use entelia_store_sqlite::SqliteStore;

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

fn m0() -> InitialConfig {
    InitialConfig {
        executors: vec![(0, p(&["a"])), (1, p(&["b"]))],
        channels: vec![InitialChannel {
            k: 0,
            plus: (0, Payload::default()),
            minus: (1, Payload::default()),
        }],
        exposure: vec![],
    }
}

fn open<'a>(
    path: &std::path::Path,
    clock: &'a ManualClock,
    notifier: &'a RecordingNotifier,
    interval: u64,
) -> TestEngine<'a> {
    let store = if path.exists() {
        SqliteStore::open(path).unwrap()
    } else {
        let store = SqliteStore::create(path).unwrap();
        TestEngine::init(&store, &Fifo, &clock, &m0()).unwrap();
        store
    };
    let config = EngineConfig { checkpoint_interval_records: interval, ..EngineConfig::default() };
    Engine::open_with(store, clock, notifier, Fifo, config).unwrap()
}

/// `count` commits: `gen:0` writes a growing message, `gen:1` reads it. Returns each commit's
/// `(x, n)`.
fn history(engine: &TestEngine<'_>, count: u64, tag: &str) -> Vec<(u64, u64)> {
    let e = |sign| Endpoint::new(ChannelName::Init(0), sign);
    let mut rights = Vec::new();
    for round in 0..count {
        let cre = Identity::Gen(round % 2);
        let a = engine
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(cre),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        let steps = if round % 2 == 0 {
            let v = p(&[&format!("{tag}{round}-{}", "x".repeat(round as usize % 300))]);
            let d = a.view.data.clone();
            vec![
                LocalStep::Comp { data: d.checked_add(&v).unwrap() },
                LocalStep::Write { p: e(Sign::Plus), d0: d, v },
            ]
        } else {
            let incoming = a.view.endpoints[&e(Sign::Minus)].clone();
            vec![LocalStep::Read { p: e(Sign::Minus), u: Payload::default(), v: incoming }]
        };
        engine
            .commit(&CommitRequest { executor: cre, worker: "w".into(), x: a.x, n: 0, steps, inputs: vec![] })
            .unwrap();
        engine.checkpoint_if_due().unwrap();
        engine
            .release(&ReleaseRequest { executor: cre, worker: "w".into(), x: a.x, retry_after_ms: None })
            .unwrap();
        rights.push((a.x, 0));
    }
    rights
}

fn archive_all(store: &SqliteStore, upto: u64, each: u64) -> Vec<(u64, u64)> {
    let mut ranges = Vec::new();
    while let Some(r) = store.archive(upto, each).unwrap() {
        ranges.push(r);
    }
    ranges
}

#[test]
fn an_archived_history_reads_restores_and_answers_as_the_same_history_unarchived() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let plain = open(&dir.path().join("plain.db"), &clock, &notifier, 40);
    let archived = open(&dir.path().join("archived.db"), &clock, &notifier, 40);
    let rights = history(&plain, 200, "m");
    assert_eq!(history(&archived, 200, "m"), rights);

    // Archive below the latest checkpoint (160), 25 records a file.
    assert_eq!(archive_all(archived.store(), 160, 25).len(), 7, "1..=160 minus nothing past 160");
    assert_eq!(archived.store().archive(160, 25).unwrap(), None, "nothing more below the bound");
    archived.verify().unwrap();
    assert_eq!(archived.snapshot().unwrap(), plain.snapshot().unwrap());
    // Read by byte budgets, across files and into the live rows: the same records, each answer
    // ending with the record that reaches its budget.
    let whole = |store: &SqliteStore| store.read(|tx| tx.records(1, u64::MAX)).unwrap();
    assert_eq!(whole(archived.store()), whole(plain.store()));
    for budget in [1, 300, 5_000, 1 << 20] {
        let (mut paged, mut next) = (Vec::<RecordRow>::new(), 1);
        loop {
            let page = archived.store().read(|tx| tx.records_within(next, u64::MAX, budget)).unwrap();
            let Some(last) = page.last() else { break };
            let before: u64 = page[..page.len() - 1].iter().map(RecordRow::bytes).sum();
            assert!(before < budget, "only the last record of an answer reaches the budget");
            next = last.index + 1;
            paged.extend(page);
        }
        assert_eq!(paged, whole(plain.store()), "budget {budget}");
    }
    let total: u64 = whole(plain.store()).iter().map(RecordRow::bytes).sum();
    assert_eq!(archived.snapshot_within(total).unwrap(), Some(plain.snapshot().unwrap()));
    assert_eq!(
        archived.snapshot_within(total - 1).unwrap(),
        None,
        "a journal over the budget is read by pages"
    );
    for (x, n) in [rights[0], rights[99], rights[170]] {
        let (a, b) = (archived.outcome(x, n).unwrap(), plain.outcome(x, n).unwrap());
        assert_eq!(a, b);
        assert!(matches!(a, Outcome::Applied { .. }), "an archived commit is applied, never rolled back");
    }

    // A restore into an archived range, then new history, then archival again.
    for engine in [&plain, &archived] {
        engine.restore(130).unwrap();
        history(engine, 60, "n");
        engine.verify().unwrap();
    }
    assert_eq!(archived.snapshot().unwrap(), plain.snapshot().unwrap());
    assert_eq!(archived.outcome(rights[150].0, 0).unwrap(), plain.outcome(rights[150].0, 0).unwrap());
    assert!(matches!(archived.outcome(rights[150].0, 0).unwrap(), Outcome::RolledBack { .. }));
    let more = archive_all(archived.store(), 180, 25);
    assert_eq!(more.first().map(|r| r.0), Some(131), "archival goes on after the restore's end");
    archived.verify().unwrap();
    assert_eq!(archived.snapshot().unwrap(), plain.snapshot().unwrap());
    for prefix in [0, 1, 24, 25, 26, 100, 130, 131, 175, 190] {
        let snapshot = |engine: &TestEngine<'_>| engine.state_at(prefix).unwrap();
        assert_eq!(snapshot(&archived), snapshot(&plain), "state at {prefix}");
    }

    // A backup carries its segments; the copy verifies on its own.
    let copy = dir.path().join("copy.db");
    SqliteStore::backup(&dir.path().join("archived.db"), &copy).unwrap();
    let restored = open(&copy, &clock, &notifier, 40);
    restored.verify().unwrap();
    assert_eq!(restored.snapshot().unwrap(), plain.snapshot().unwrap());
}

#[test]
fn a_missing_or_changed_segment_is_an_error_and_leftovers_are_collected() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let path = dir.path().join("s.db");
    let engine = open(&path, &clock, &notifier, 0);
    let rights = history(&engine, 60, "m");
    assert_eq!(archive_all(engine.store(), 40, 20), [(1, 20), (21, 40)]);
    let archive = dir.path().join("s.db.archive");
    let files: Vec<_> = std::fs::read_dir(&archive).unwrap().map(|e| e.unwrap().path()).collect();
    assert_eq!(files.len(), 2);

    // A file left by an archive interrupted before its transaction: collected, the others kept.
    std::fs::write(archive.join("seg-00000000000000000041-00000000000000000060-1"), b"partial").unwrap();
    std::fs::write(archive.join("seg-x.tmp"), b"partial").unwrap();
    assert_eq!(engine.store().collect_archive().unwrap(), 2);
    assert_eq!(engine.store().check_archive().unwrap(), 2);
    engine.verify().unwrap();

    // A changed byte, then a missing file: verify, restore and outcome fail; nothing reads as empty.
    let target = files.iter().find(|f| f.to_string_lossy().contains("-00000000000000000020-")).unwrap();
    let good = std::fs::read(target).unwrap();
    let mut bad = good.clone();
    bad[100] ^= 1;
    std::fs::write(target, &bad).unwrap();
    assert!(engine.verify().is_err());
    assert!(engine.store().check_archive().is_err(), "a changed file is reported");
    assert_eq!(engine.store().collect_archive().unwrap(), 0, "and never collected");
    std::fs::remove_file(target).unwrap();
    assert!(engine.verify().is_err());
    assert!(engine.restore(10).is_err());
    assert!(engine.outcome(rights[5].0, 0).is_err(), "never rolled_back for want of a file");
    std::fs::write(target, &good).unwrap();
    engine.verify().unwrap();
    assert!(matches!(engine.outcome(rights[5].0, 0).unwrap(), Outcome::Applied { record: 6, .. }));
}

/// Records whose bytes neither repeat nor compress, 64 of them larger together than any block
/// should be: a block ends by size, so they are archived and read back like any others.
#[test]
fn large_incompressible_records_are_archived() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&dir.path().join("state.db"), &clock, &notifier, 1_000);
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    for _ in 0..64 {
        let bytes: Vec<u8> = (0..(3 << 20) / 16)
            .flat_map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed.to_le_bytes()
            })
            .collect();
        let cre = Identity::Gen(0);
        let worker = || "w".to_owned();
        let request = AcquireRequest { classes: None, worker: worker(), executor: Some(cre), lease_ms: None };
        let x = engine.acquire(&request).unwrap().unwrap().x;
        let steps = vec![LocalStep::Comp { data: Payload::from_pairs([(bytes, 1)]).unwrap() }];
        engine
            .commit(&CommitRequest { executor: cre, worker: worker(), x, n: 0, steps, inputs: vec![] })
            .unwrap();
        engine.release(&ReleaseRequest { executor: cre, worker: worker(), x, retry_after_ms: None }).unwrap();
    }
    let before: Vec<_> = (1..=64).map(|i| engine.journal(i, 1).unwrap()).collect();
    assert_eq!(engine.store().archive(64, 64).unwrap(), Some((1, 64)));
    assert_eq!(engine.store().check_archive().unwrap(), 1);
    for (i, records) in (1..=64).zip(before) {
        assert_eq!(engine.journal(i, 1).unwrap(), records, "record {i}");
    }
    engine.verify().unwrap();
}
