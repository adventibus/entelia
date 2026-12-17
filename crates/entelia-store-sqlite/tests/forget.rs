//! Forgetting (`engine.md` §3.7, `store-sqlite.md` §4.4): DEM D13's forget, realized as a
//! horizon. At and above the horizon everything reads, restores and answers as the same history
//! never forgotten; below it the answers are `beyond_retention`; the base is checked against its
//! digest; archived segments wholly below the horizon are released and collected, one that
//! straddles it serves its kept records; a version-4 store upgrades and can forget.

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialChannel, InitialConfig,
    InputStatus, Outcome, OutputRequest, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{ExternalWrite, NewInput, ReadTx, Store};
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
        exposure: vec![("ext".into(), 1)],
    }
}

fn open<'a>(
    path: &std::path::Path,
    clock: &'a ManualClock,
    notifier: &'a RecordingNotifier,
) -> TestEngine<'a> {
    let store = if path.exists() {
        SqliteStore::open(path).unwrap()
    } else {
        let store = SqliteStore::create(path).unwrap();
        TestEngine::init(&store, &Fifo, &clock, &m0()).unwrap();
        store
    };
    let config = EngineConfig { checkpoint_interval_records: 40, ..EngineConfig::default() };
    Engine::open_with(store, clock, notifier, Fifo, config).unwrap()
}

/// One round: `gen:0` writes a message, or `gen:1` reads what arrived, taking `inputs`.
fn round(engine: &TestEngine<'_>, i: u64, inputs: Vec<u64>) -> (u64, u64, u64) {
    let e = |sign| Endpoint::new(ChannelName::Init(0), sign);
    let cre = Identity::Gen(i % 2);
    let a = engine
        .acquire(&AcquireRequest { classes: None, worker: "w".into(), executor: Some(cre), lease_ms: None })
        .unwrap()
        .unwrap();
    let steps = if i % 2 == 0 {
        let v = p(&[&format!("m{i}")]);
        let d = a.view.data.clone();
        vec![
            LocalStep::Comp { data: d.checked_add(&v).unwrap() },
            LocalStep::Write { p: e(Sign::Plus), d0: d, v },
        ]
    } else {
        let incoming = a.view.endpoints[&e(Sign::Minus)].clone();
        vec![LocalStep::Read { p: e(Sign::Minus), u: Payload::default(), v: incoming }]
    };
    let inputs = if i % 2 == 1 { inputs } else { vec![] };
    let r = engine
        .commit(&CommitRequest { executor: cre, worker: "w".into(), x: a.x, n: 0, steps, inputs })
        .unwrap();
    engine.checkpoint_if_due().unwrap();
    engine
        .release(&ReleaseRequest { executor: cre, worker: "w".into(), x: a.x, retry_after_ms: None })
        .unwrap();
    (a.x, 0, r.record)
}

fn history(engine: &TestEngine<'_>, count: u64) -> Vec<(u64, u64, u64)> {
    (0..count).map(|i| round(engine, i, vec![])).collect()
}

fn files(dir: &std::path::Path) -> usize {
    std::fs::read_dir(dir.join("forgot.db.archive")).map_or(0, |d| d.count())
}

#[test]
fn above_the_horizon_everything_answers_as_the_same_history_never_forgotten() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let plain = open(&dir.path().join("plain.db"), &clock, &notifier);
    let forgot = open(&dir.path().join("forgot.db"), &clock, &notifier);
    let commits = history(&plain, 120);
    assert_eq!(history(&forgot, 120), commits);

    // Records 1..=100 archived, 25 a file; then the horizon at 60, inside the third file.
    while forgot.store().archive(100, 25).unwrap().is_some() {}
    assert_eq!(files(dir.path()), 4);
    let r = forgot.forget(60, forgot.position().unwrap().0).unwrap();
    assert_eq!((r.horizon, r.journal_length), (60, 120));
    assert_eq!(
        forgot.forget(30, forgot.position().unwrap().0).unwrap().horizon,
        60,
        "the horizon never moves back"
    );
    assert!(matches!(forgot.forget(121, forgot.position().unwrap().0), Err(EngineError::BadPrefix)));
    forgot.verify().unwrap();
    // The two files wholly at or below 60 are released, then collected; the straddling one stays.
    assert_eq!(forgot.store().collect_archive().unwrap(), 2);
    assert_eq!(files(dir.path()), 2);
    forgot.store().check_archive().unwrap();
    forgot.verify().unwrap();

    // The current state, the kept records, the states at restorable points: as never forgotten.
    let (mine, theirs) = (forgot.snapshot().unwrap(), plain.snapshot().unwrap());
    assert_eq!(mine.horizon, 60);
    assert_eq!(mine.journal[..], theirs.journal[60..]);
    assert_eq!(
        (&mine.executors, &mine.channels, mine.issued),
        (&theirs.executors, &theirs.channels, theirs.issued)
    );
    assert_eq!(forgot.journal(61, 200).unwrap(), plain.journal(61, 200).unwrap());
    for prefix in [60, 61, 74, 75, 76, 100, 101, 120] {
        assert_eq!(forgot.state_at(prefix).unwrap(), plain.state_at(prefix).unwrap(), "state at {prefix}");
    }
    let beyond = |e| matches!(e, Err(EngineError::BeyondRetention { horizon: 60 }));
    assert!(beyond(forgot.state_at(59).map(drop)));
    assert!(beyond(forgot.journal(60, 10).map(drop)));
    assert!(beyond(forgot.journal(1, 10).map(drop)));

    // Outcomes: above the horizon exact; below it beyond the retention, never "not applied".
    for &(x, n, record) in &commits {
        let o = forgot.outcome(x, n).unwrap();
        if record > 60 {
            assert_eq!(o, plain.outcome(x, n).unwrap());
        } else {
            assert_eq!(o, Outcome::BeyondRetention { horizon: 60 }, "({x}, {n}) at {record}");
        }
    }

    // Restores: refused below the horizon, changing nothing; at or above it as never forgotten.
    let before = forgot.snapshot().unwrap();
    assert!(beyond(forgot.restore(59).map(drop)));
    assert_eq!(forgot.snapshot().unwrap(), before);
    for engine in [&plain, &forgot] {
        engine.restore(70).unwrap();
        history(engine, 30);
        engine.verify().unwrap();
    }
    let (mine, theirs) = (forgot.snapshot().unwrap(), plain.snapshot().unwrap());
    assert_eq!(mine.journal[..], theirs.journal[60..]);
    assert_eq!(mine.executors, theirs.executors);
    assert_eq!(mine.generation, theirs.generation);
    forgot.restore(60).unwrap();
    forgot.verify().unwrap();

    // A second forget to the current point: nothing kept, appends go on.
    history(&forgot, 5);
    let length = forgot.position().unwrap().1;
    assert_eq!(length, 65);
    forgot.forget(length, forgot.position().unwrap().0).unwrap();
    assert_eq!(forgot.store().collect_archive().unwrap(), 2);
    assert_eq!(files(dir.path()), 0);
    assert!(forgot.snapshot().unwrap().journal.is_empty());
    history(&forgot, 3);
    forgot.verify().unwrap();
    forgot.restore(length).unwrap();
    forgot.verify().unwrap();

    // A backup carries the base and the kept history; the copy verifies on its own.
    let copy = dir.path().join("copy.db");
    SqliteStore::backup(&dir.path().join("forgot.db"), &copy).unwrap();
    let restored = open(&copy, &clock, &notifier);
    restored.verify().unwrap();
    assert_eq!(restored.snapshot().unwrap(), forgot.snapshot().unwrap());
}

#[test]
fn a_changed_base_fails_verify_restore_state_at_and_forget() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    history(&engine, 30);
    engine.forget(17, engine.position().unwrap().0).unwrap();
    engine.verify().unwrap();
    drop(engine);
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute("UPDATE checkpoint SET state = CAST(state || x'00' AS BLOB) WHERE idx = 17", []).unwrap();
    drop(raw);
    let engine = open(&path, &clock, &notifier);
    let failed = engine.verify();
    assert!(matches!(&failed, Err(EngineError::VerifyFailed(m)) if m.contains("digest")), "{failed:?}");
    // Every path that starts from the base refuses it, and changes nothing.
    let before = engine.snapshot().unwrap();
    let changed =
        |r: Result<(), EngineError>| matches!(&r, Err(EngineError::Corrupt(m)) if m.contains("digest"));
    assert!(changed(engine.state_at(17).map(drop)));
    assert!(changed(engine.state_at(25).map(drop)));
    assert!(changed(engine.restore(20).map(drop)));
    assert!(changed(engine.forget(25, engine.position().unwrap().0).map(drop)));
    assert_eq!(engine.snapshot().unwrap(), before);
}

/// E-02: a store whose base checkpoint is gone (the row deleted) cannot rebuild any state above the
/// horizon: verify fails, and restore, state_at and forget answer `Corrupt` and change nothing.
#[test]
fn a_missing_base_fails_verify_restore_state_at_and_forget() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    history(&engine, 30);
    engine.forget(17, engine.position().unwrap().0).unwrap();
    drop(engine);
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute("DELETE FROM checkpoint WHERE idx = 17", []).unwrap();
    drop(raw);
    let engine = open(&path, &clock, &notifier);
    assert!(engine.verify().is_err());
    let before = engine.snapshot().unwrap();
    let missing =
        |r: Result<(), EngineError>| matches!(&r, Err(EngineError::Corrupt(m)) if m.contains("missing"));
    assert!(missing(engine.state_at(25).map(drop)));
    assert!(missing(engine.restore(20).map(drop)));
    assert!(engine.forget(25, engine.position().unwrap().0).is_err());
    assert_eq!(engine.snapshot().unwrap(), before);
}

/// A checkpoint that decodes but is not the replay at its index (written wrong, or changed on
/// disk): a forget through it or at it deletes nothing (engine.md §3.7).
#[test]
fn a_forget_never_deletes_history_on_a_checkpoint_that_differs_from_the_replay() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    history(&engine, 10);
    engine.checkpoint().unwrap();
    history(&engine, 10);
    engine.checkpoint().unwrap();
    history(&engine, 10);
    engine.verify().unwrap();
    let at15 = engine.state_at(15).unwrap();
    // The checkpoint at 20 now holds the state at 10: valid, and wrong.
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute(
        "UPDATE checkpoint SET state = (SELECT state FROM checkpoint WHERE idx = 10) WHERE idx = 20",
        [],
    )
    .unwrap();
    drop(raw);
    let before = engine.snapshot().unwrap();
    let records = engine.journal(1, 100).unwrap();
    for at in [20, 25] {
        let refused = engine.forget(at, engine.position().unwrap().0);
        assert!(
            matches!(&refused, Err(EngineError::Corrupt(m)) if m.contains("checkpoint at 20")),
            "forget({at}): {refused:?}"
        );
        assert_eq!(engine.snapshot().unwrap(), before, "forget({at}) changed the state");
        assert_eq!(engine.journal(1, 100).unwrap(), records, "forget({at}) deleted records");
    }
    // Below the bad checkpoint the history is sound, and forgetting it is too.
    engine.forget(15, engine.position().unwrap().0).unwrap();
    assert_eq!(engine.state_at(15).unwrap(), at15);
}

/// A read transaction that saw a segment's row reads its file to the end, though a forget
/// released the segment and a collection runs meanwhile, from another instance (as from another
/// process): the collection waits for the read, then removes the file (store-sqlite.md §4.3).
#[test]
fn a_read_keeps_the_segments_it_sees_until_it_ends() {
    use entelia_engine::store::StoreFault;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("forgot.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    history(&engine, 60);
    while engine.store().archive(50, 25).unwrap().is_some() {}
    assert_eq!(files(dir.path()), 2);
    let other = SqliteStore::open(&path).unwrap();
    let (ready, started) = std::sync::mpsc::channel();
    let (go, wait) = std::sync::mpsc::channel::<()>();
    std::thread::scope(|scope| {
        let other = &other;
        let reader = scope.spawn(move || {
            other.read(|tx| {
                tx.meta()?; // the read's snapshot: both segments named
                ready.send(()).unwrap();
                // bounded, so a failed assertion below cannot leave this thread waiting
                let _ = wait.recv_timeout(std::time::Duration::from_secs(5));
                Ok::<_, StoreFault>(tx.records(1, 25)?.len())
            })
        });
        started.recv().unwrap();
        engine.forget(30, engine.position().unwrap().0).unwrap(); // releases the first segment
        let collector = scope.spawn(|| engine.store().collect_archive().unwrap());
        std::thread::sleep(std::time::Duration::from_millis(400));
        assert!(!collector.is_finished(), "the collection waits for the older read");
        assert_eq!(files(dir.path()), 2, "the released file stays while a read can see its row");
        go.send(()).unwrap();
        assert_eq!(reader.join().unwrap(), Ok(25), "the old read reads its records whole");
        assert_eq!(collector.join().unwrap(), 1);
    });
    assert_eq!(files(dir.path()), 1);
    engine.store().check_archive().unwrap();
    engine.verify().unwrap();
}

#[test]
fn a_held_right_observed_below_the_horizon_commits_after_it() {
    // No horizon guard (engine.md §3.7, D-R2 on views): the right observed at 4, arrivals came
    // after it, everything up to them is forgotten, and its commit is the same as without.
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let plain = open(&dir.path().join("plain.db"), &clock, &notifier);
    let forgot = open(&dir.path().join("forgot.db"), &clock, &notifier);
    let e = |sign| Endpoint::new(ChannelName::Init(0), sign);
    for engine in [&plain, &forgot] {
        history(engine, 4);
        let reader = engine
            .acquire(&AcquireRequest {
                classes: None,
                worker: "r".into(),
                executor: Some(Identity::Gen(1)),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        assert_eq!(reader.observed_at, 4);
        for i in 0..3 {
            round(engine, 2 * i, vec![]); // gen:0 writes; gen:1 is held
        }
        if std::ptr::eq(engine, &forgot) {
            engine.forget(7, engine.position().unwrap().0).unwrap();
            engine.verify().unwrap();
            assert_eq!(engine.outcome(reader.x, 0).unwrap(), Outcome::NotApplied { possible: true });
        }
        let incoming = reader.view.endpoints[&e(Sign::Minus)].clone();
        let steps = vec![LocalStep::Read { p: e(Sign::Minus), u: Payload::default(), v: incoming }];
        let request = CommitRequest {
            executor: Identity::Gen(1),
            worker: "r".into(),
            x: reader.x,
            n: 0,
            steps,
            inputs: vec![],
        };
        engine.commit(&request).unwrap();
        engine.checkpoint_if_due().unwrap();
    }
    assert_eq!(forgot.journal(8, 10).unwrap(), plain.journal(8, 10).unwrap());
    assert_eq!(forgot.snapshot().unwrap().channels, plain.snapshot().unwrap().channels);
    forgot.verify().unwrap();
}

#[test]
fn inputs_and_receipts_below_the_horizon_are_reclaimed_and_outputs_by_acknowledgement() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&dir.path().join("forgot.db"), &clock, &notifier);
    let early = engine.submit_input("ext", b"early", None).unwrap();
    let mut commits = vec![round(&engine, 0, vec![]), round(&engine, 1, vec![early])];
    let late = engine.submit_input("ext", b"late", None).unwrap();
    let pending = engine.submit_input("ext", b"pending", None).unwrap();
    commits.extend((2..10).map(|i| round(&engine, i, if i == 5 { vec![late] } else { vec![] })));
    assert!(matches!(engine.input_status("ext", early).unwrap(), InputStatus::Committed { record: 2, .. }));

    // Outputs of the exposed executor, acknowledged in part.
    let a = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: "o".into(),
            executor: Some(Identity::Gen(1)),
            lease_ms: None,
        })
        .unwrap()
        .unwrap();
    for key in ["k1", "k2", "k3"] {
        let output = OutputRequest {
            executor: Identity::Gen(1),
            worker: "o".into(),
            x: a.x,
            key: key.into(),
            body: key.into(),
        };
        assert!(engine.post_output(&output).unwrap());
    }
    let seqs: Vec<u64> = engine.outputs("ext", 0, 10).unwrap().iter().map(|o| o.seq).collect();
    assert_eq!(engine.ack_outputs("ext", seqs[1]).unwrap(), 2);
    assert_eq!(engine.ack_outputs("ext", seqs[1]).unwrap(), 0);
    assert_eq!(
        engine.outputs("ext", 0, 10).unwrap().iter().map(|o| o.key.as_str()).collect::<Vec<_>>(),
        ["k3"]
    );
    let again = OutputRequest {
        executor: Identity::Gen(1),
        worker: "o".into(),
        x: a.x,
        key: "k1".into(),
        body: vec![],
    };
    assert!(!engine.post_output(&again).unwrap(), "an acknowledged key is still taken");

    engine.forget(4, engine.position().unwrap().0).unwrap();
    let beyond = InputStatus::BeyondRetention { horizon: 4 };
    assert_eq!(engine.input_status("ext", early).unwrap(), beyond, "taken at 2, reclaimed");
    assert!(engine.store().read(|tx| tx.input(early)).unwrap().is_none());
    assert!(matches!(engine.input_status("ext", late).unwrap(), InputStatus::Committed { record: 6, .. }));
    assert_eq!(engine.input_status("ext", pending).unwrap(), InputStatus::Pending);
    assert!(matches!(engine.input_status("ext", 1_000), Err(EngineError::UnknownInput)));
    // Receipts of rights whose commits are all at or below the horizon are reclaimed; the held
    // right's are kept, and its commits still answer exactly.
    for &(x, n, record) in &commits {
        let o = engine.outcome(x, n).unwrap();
        assert_eq!(
            matches!(o, Outcome::BeyondRetention { .. }),
            record <= 4,
            "({x}, {n}) at {record}: {o:?}"
        );
    }
    assert!(engine.store().read(|tx| tx.receipt(commits[0].0, 0)).unwrap().is_none());
    assert_eq!(engine.outcome(a.x, 0).unwrap(), Outcome::NotApplied { possible: true });
    engine.verify().unwrap();
}

/// Version 6 adds `input.fence` (store-sqlite.md §4.5): a version-5 store opens with its history
/// and its inputs unchanged, every one unfenced.
#[test]
fn a_version_5_store_upgrades_with_its_inputs_unfenced() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    history(&engine, 10);
    let input = NewInput {
        alias: "a".into(),
        cre: Identity::Gen(0),
        body: b"in".to_vec(),
        submitted: 1,
        fence: None,
    };
    let id = engine.store().write(|tx| tx.insert_input(&input)).unwrap();
    let before = engine.snapshot().unwrap();
    drop(engine);
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute_batch(include_str!("fixtures/to-version-8.sql")).unwrap();
    raw.execute_batch(
        "ALTER TABLE record DROP COLUMN digest; ALTER TABLE meta DROP COLUMN digest; ALTER TABLE receipt DROP COLUMN digest; ALTER TABLE input DROP COLUMN digest; ALTER TABLE output DROP COLUMN digest; DROP INDEX input_offer; ALTER TABLE input DROP COLUMN fence; PRAGMA user_version = 5;",
    )
    .unwrap();
    drop(raw);
    let engine = open(&path, &clock, &notifier);
    assert_eq!(engine.snapshot().unwrap(), before);
    let row = engine.store().read(|tx| tx.input(id)).unwrap().expect("kept");
    assert_eq!((row.body.as_slice(), row.fence, row.taken), (b"in".as_slice(), None, None));
    let raw = rusqlite::Connection::open(&path).unwrap();
    assert_eq!(raw.query_row("PRAGMA user_version", [], |r| r.get::<_, i64>(0)).unwrap(), 9);
    let index = "SELECT count(*) FROM sqlite_master WHERE type = 'index' AND name = 'input_offer'";
    assert_eq!(raw.query_row(index, [], |r| r.get::<_, i64>(0)).unwrap(), 1, "the offer index is added");
    // The upgraded store fences: refused at another generation, fenced by a restore.
    let (generation, length) = engine.position().unwrap();
    assert_eq!(
        engine.submit_input("ext", b"stale", Some(generation + 1)),
        Err(EngineError::GenerationChanged { generation })
    );
    let fenced = engine.submit_input("ext", b"fenced", Some(generation)).unwrap();
    engine.restore(length).unwrap();
    assert_eq!(engine.input_status("ext", fenced).unwrap(), InputStatus::Fenced { generation });
    let offered =
        |cre| engine.store().read(|tx| tx.pending_input_count(&Identity::Gen(cre), generation + 1)).unwrap();
    assert_eq!((offered(0), offered(1)), (1, 0), "the old unfenced input stays offered, the fenced one not");
    engine.verify().unwrap();
}

#[test]
fn a_version_4_store_upgrades_and_forgets() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = open(&path, &clock, &notifier);
    history(&engine, 50);
    let before = engine.snapshot().unwrap();
    drop(engine);
    let raw = rusqlite::Connection::open(&path).unwrap();
    raw.execute_batch(include_str!("fixtures/to-version-8.sql")).unwrap();
    raw.execute_batch(
        "ALTER TABLE record DROP COLUMN digest; ALTER TABLE meta DROP COLUMN digest; ALTER TABLE receipt DROP COLUMN digest; ALTER TABLE input DROP COLUMN digest; ALTER TABLE output DROP COLUMN digest; DROP INDEX input_offer; ALTER TABLE input DROP COLUMN fence; DROP INDEX input_taken; DROP INDEX receipt_idx;
         ALTER TABLE output DROP COLUMN acked; ALTER TABLE segment DROP COLUMN kept_from;
         ALTER TABLE meta DROP COLUMN horizon; ALTER TABLE meta DROP COLUMN base_digest;
         ALTER TABLE meta DROP COLUMN x_floor; ALTER TABLE meta DROP COLUMN input_floor;
         PRAGMA user_version = 4;",
    )
    .unwrap();
    drop(raw);
    let engine = open(&path, &clock, &notifier);
    assert_eq!(engine.snapshot().unwrap(), before);
    engine.verify().unwrap();
    engine.forget(45, engine.position().unwrap().0).unwrap();
    engine.verify().unwrap();
    assert_eq!(engine.state_at(50).unwrap().executors, before.executors);
}
