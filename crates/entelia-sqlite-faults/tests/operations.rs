//! Every store write path, killed and faulted (`store-sqlite.md` §5.1; directive gate G1: E-03 a
//! crash at every store point, E-05 disk full and write failure). `crash.rs` kills a workload of
//! acquires, commits (with their checkpoints), heartbeats, releases, revokes, lease expiries,
//! restores and forgets; this file takes each other write path of the store on its own:
//!
//! - an input submitted, unfenced and fenced; a commit that takes an input; an output posted and
//!   acknowledged; an exposure set; a checkpoint written; a forget; a restore;
//! - an archive (its segment file, then its transaction) and a collection of released segments;
//! - a backup (the database copy, then the segment files);
//! - a Worker credential added, and one disabled with the right held under it;
//! - the schema upgrades 8 → 9 and 6 → … → 9 (the old builds' own stores, `develop-v8.db` and
//!   `pre-e02-v6.db`) and 4 → … → 9;
//! - the deciding transaction of an indeterminate commit (store-sqlite.md §3).
//!
//! Each operation runs on a copy of one prepared store. **Kills**: a child process runs it and is
//! killed (`SIGKILL`, through the VFS wrapper) at each `write` and `sync` call SQLite makes, and,
//! for the segment files written outside SQLite, by `SIGXFSZ` at a file-size limit (the write
//! that crosses it). **Faults**: in this process, each `write` call fails in turn with
//! `SQLITE_FULL` and the disk stays full until the test frees it, then each `write` and each
//! `sync` fails once with an I/O error; a segment file write fails with `EFBIG` under a file-size
//! limit. After each, whole or absent:
//!
//! - the store opens and `verify`, `check_archive` and `check_rows` pass;
//! - every table is as before the operation or as after it, nothing between (a crash copy taken
//!   at the fault, and the store once the fault is gone); an operation that answered `Ok` is
//!   there, one that answered `store_unavailable` is not; an upgrade, reopened, completes;
//! - a backup, or a copy taken before an upgrade, is absent or whole (it opens and verifies as
//!   the store it copied); never a partial file under its name;
//! - a collection then leaves exactly the segment files that rows name;
//! - the store continues: the operation, if absent, runs again and is there; an input is
//!   submitted.
//!
//! The VFS wrapper is the process's default VFS; this file is its own test binary, and its tests
//! run one at a time.

use std::collections::BTreeSet;
use std::os::unix::process::ExitStatusExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialChannel, InitialConfig,
    OutputRequest, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_sqlite_faults::{
    Op, Step, arm, arm_full, arm_kill, arm_steps, calls, disarm, register, reset_calls,
};
use entelia_store_sqlite::SqliteStore;
use rusqlite::{Connection, OpenFlags};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const SIGKILL: i32 = 9;
const SIGXFSZ: i32 = 25;
const FIXTURE_V6: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../entelia-store-sqlite/tests/fixtures/pre-e02-v6.db");

const TO_VERSION_8: &str = include_str!("../../entelia-store-sqlite/tests/fixtures/to-version-8.sql");

/// Written by the version-8 build (`fixtures/README.md`).
const FIXTURE_V8: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../entelia-store-sqlite/tests/fixtures/develop-v8.db");

/// The fault plan is global, and every test here opens stores through the wrapper.
static SERIAL: Mutex<()> = Mutex::new(());

fn serial() -> std::sync::MutexGuard<'static, ()> {
    SERIAL.lock().unwrap_or_else(|e| e.into_inner())
}

// ---- the operations -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operation {
    Submit,
    SubmitFenced,
    CommitTakingInput,
    PostOutput,
    AckOutputs,
    SetExposure,
    Checkpoint,
    Forget,
    Restore,
    Archive,
    Collect,
    Backup,
    UpgradeFrom6,
    UpgradeFrom4,
    UpgradeFrom8,
    AddCredential,
    DisableCredential,
    /// A commit whose `COMMIT` fails at its `sync`, then the deciding transaction.
    Decide,
}

use Operation as O;

const ALL: [Operation; 18] = [
    O::Submit,
    O::SubmitFenced,
    O::CommitTakingInput,
    O::PostOutput,
    O::AckOutputs,
    O::SetExposure,
    O::Checkpoint,
    O::Forget,
    O::Restore,
    O::Archive,
    O::Collect,
    O::Backup,
    O::UpgradeFrom6,
    O::UpgradeFrom4,
    O::UpgradeFrom8,
    O::AddCredential,
    O::DisableCredential,
    O::Decide,
];

impl Operation {
    fn parse(name: &str) -> Operation {
        *ALL.iter().find(|o| format!("{o:?}") == name).unwrap_or_else(|| panic!("{name}"))
    }

    fn is_upgrade(self) -> bool {
        matches!(self, O::UpgradeFrom6 | O::UpgradeFrom4 | O::UpgradeFrom8)
    }
}

/// The Engine's settings for the operations: no checkpoint after a commit, so each Engine
/// operation is one write transaction (`crash.rs` kills commits with their checkpoints).
const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 0, classifier: Classifier::NONE };

fn engine<'a>(state: &Path, clock: &'a ManualClock, notifier: &'a RecordingNotifier) -> TestEngine<'a> {
    Engine::open_with(SqliteStore::open(state).unwrap(), clock, notifier, Fifo, CONFIG).unwrap()
}

/// Runs `op` on the store at `state`, calling `arm` just before its first store call that may
/// write. Returns its answer, `Ok` or the error, as text.
fn run(op: Operation, state: &Path, arm: impl FnOnce()) -> Result<String, String> {
    let backup = state.with_file_name("backup.db");
    match op {
        O::UpgradeFrom6 | O::UpgradeFrom4 | O::UpgradeFrom8 => {
            arm();
            return SqliteStore::open(state).map(drop).map(|()| "opened".into()).map_err(|e| e.0);
        }
        O::Backup => {
            arm();
            return SqliteStore::backup(state, &backup).map(|()| "copied".into()).map_err(|e| e.0);
        }
        _ => {}
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = engine(state, &clock, &notifier);
    let right = engine.rights().unwrap().into_iter().find(|r| r.executor == Identity::Gen(0));
    let debug = |r: Result<String, EngineError>| r.map_err(|e| format!("{e:?}"));
    let store = engine.store();
    match op {
        O::Submit => {
            arm();
            debug(engine.submit_input("u", b"submitted", None).map(|id| format!("{id}")))
        }
        O::SubmitFenced => {
            let (generation, _) = engine.position().unwrap();
            arm();
            debug(engine.submit_input("u", b"fenced", Some(generation)).map(|id| format!("{id}")))
        }
        O::CommitTakingInput | O::Decide => {
            let right = right.expect("gen:0 is held");
            let pending = engine.pending_inputs(&Identity::Gen(0), "w", right.x).unwrap();
            let data = engine.snapshot().unwrap().executors.into_iter().find(|(c, _)| *c == Identity::Gen(0));
            let data = data.unwrap().1.checked_add(&Payload::single(b"taken".to_vec())).unwrap();
            let request = CommitRequest {
                executor: Identity::Gen(0),
                worker: "w".into(),
                x: right.x,
                n: right.n,
                steps: vec![LocalStep::Comp { data }],
                inputs: if op == O::Decide { vec![] } else { pending.iter().map(|i| i.id).collect() },
            };
            arm();
            debug(engine.commit(&request).map(|r| format!("{r:?}")))
        }
        O::PostOutput => {
            let right = right.expect("gen:0 is held");
            let request = OutputRequest {
                executor: Identity::Gen(0),
                worker: "w".into(),
                x: right.x,
                key: "k3".into(),
                body: b"third".to_vec(),
            };
            arm();
            debug(engine.post_output(&request).map(|r| format!("{r}")))
        }
        O::AckOutputs => {
            arm();
            debug(engine.ack_outputs("u", 2).map(|r| format!("{r}")))
        }
        O::SetExposure => {
            arm();
            debug(engine.set_exposure("v", Some(&Identity::Gen(1))).map(|()| "set".into()))
        }
        O::Checkpoint => {
            arm();
            debug(engine.checkpoint().map(|()| "written".into()))
        }
        O::Forget => {
            let (generation, _) = engine.position().unwrap();
            arm();
            debug(engine.forget(FORGET, generation).map(|r| format!("{r:?}")))
        }
        O::Restore => {
            arm();
            debug(engine.restore(9).map(|r| format!("{r:?}")))
        }
        O::Archive => {
            arm();
            store.archive(8, 4).map(|r| format!("{r:?}")).map_err(|e| e.0)
        }
        O::Collect => {
            arm();
            store.collect_archive().map(|r| format!("{r}")).map_err(|e| e.0)
        }
        O::AddCredential => {
            arm();
            debug(engine.add_credential("d", &[4; 32], Some(&["t".into()])).map(|c| format!("{c:?}")))
        }
        O::DisableCredential => {
            arm();
            debug(engine.disable_credential("c").map(|c| format!("{c:?}")))
        }
        O::Backup | O::UpgradeFrom6 | O::UpgradeFrom4 | O::UpgradeFrom8 => unreachable!(),
    }
}

/// The forget of the operations; the collection's store was forgotten as far.
const FORGET: u64 = 10;

// ---- the prepared store -------------------------------------------------------------------------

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

/// Bytes no compressor shortens (xorshift), so segment files are as large as their records.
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

/// The store every operation starts from, in `dir`: 13 records by `gen:1` (the first 4 of 150 kB
/// each, the next 4 of 20 kB, stored in chunks; the rest small), checkpoints at 4, 8 and 12, the
/// records 1–4 archived in one segment (larger than a backup's database copy), then `gen:0` held by `w` with an input pending and two outputs posted. For
/// the collection, a forget below 10 has released the segment; for the upgrades, the store is
/// an old build's (6, 8) or this one taken back to version 4.
fn prepare(op: Operation, dir: &Path) -> PathBuf {
    let state = dir.join("state.db");
    if op == O::UpgradeFrom6 || op == O::UpgradeFrom8 {
        std::fs::copy(if op == O::UpgradeFrom6 { FIXTURE_V6 } else { FIXTURE_V8 }, &state).unwrap();
        return state;
    }
    {
        let store = SqliteStore::create(&state).unwrap();
        TestEngine::init(&store, &Fifo, &&ManualClock::new(0), &m0()).unwrap();
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let config = EngineConfig { checkpoint_interval_records: 4, classifier: Classifier::NONE };
    let engine =
        Engine::open_with(SqliteStore::open(&state).unwrap(), &clock, &notifier, Fifo, config).unwrap();
    for i in 0..13 {
        let request = AcquireRequest {
            classes: None,
            worker: "h".into(),
            executor: Some(Identity::Gen(1)),
            lease_ms: None,
        };
        let a = engine.acquire(&request).unwrap().unwrap();
        let size = match i {
            0..4 => 150_000,
            4..8 => 20_000,
            _ => 100,
        };
        let data = Payload::single(noise(i, size));
        let steps = vec![LocalStep::Comp { data }];
        let commit =
            CommitRequest { executor: a.executor, worker: "h".into(), x: a.x, n: a.n, steps, inputs: vec![] };
        engine.commit(&commit).unwrap();
        engine.checkpoint_if_due().unwrap();
        let release =
            ReleaseRequest { executor: a.executor, worker: "h".into(), x: a.x, retry_after_ms: None };
        engine.release(&release).unwrap();
    }
    assert_eq!(engine.store().archive(4, 4).unwrap(), Some((1, 4)));
    let request = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    let a = engine.acquire(&request).unwrap().unwrap();
    engine.submit_input("u", b"pending", None).unwrap();
    for k in 1..=2 {
        let output = OutputRequest {
            executor: a.executor,
            worker: "w".into(),
            x: a.x,
            key: format!("k{k}"),
            body: format!("output {k}").into_bytes(),
        };
        assert!(engine.post_output(&output).unwrap());
    }
    if op == O::DisableCredential {
        // a credential with a right under it, which the disable revokes
        engine.add_credential("c", &[3; 32], None).unwrap();
        let request = AcquireRequest {
            classes: None,
            worker: "c".into(),
            executor: Some(Identity::Gen(1)),
            lease_ms: None,
        };
        engine.acquire_as(Some("c"), &request).unwrap().unwrap();
    }
    if op == O::Collect {
        engine.forget(FORGET, engine.position().unwrap().0).unwrap();
    }
    engine.verify().unwrap();
    drop(engine);
    if op == O::UpgradeFrom4 {
        let raw = Connection::open(&state).unwrap();
        raw.execute_batch(TO_VERSION_8).unwrap();
        raw.execute_batch(
            "ALTER TABLE record DROP COLUMN digest; ALTER TABLE meta DROP COLUMN digest; ALTER TABLE receipt DROP COLUMN digest; ALTER TABLE input DROP COLUMN digest; ALTER TABLE output DROP COLUMN digest; DROP INDEX input_offer; ALTER TABLE input DROP COLUMN fence; DROP INDEX input_taken;
             DROP INDEX receipt_idx; ALTER TABLE output DROP COLUMN acked;
             ALTER TABLE segment DROP COLUMN kept_from; ALTER TABLE meta DROP COLUMN horizon;
             ALTER TABLE meta DROP COLUMN base_digest; ALTER TABLE meta DROP COLUMN x_floor;
             ALTER TABLE meta DROP COLUMN input_floor; PRAGMA user_version = 4;",
        )
        .unwrap();
    }
    state
}

/// Ends the WAL of a store no one has open: its frames moved into the database file, the WAL and
/// its index removed (the last connection to close does so).
fn settle(state: &Path) {
    let c = Connection::open(state).unwrap();
    c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
    drop(c);
    for leftover in ["db-wal", "db-shm"] {
        assert!(!state.with_extension(leftover).exists(), "{leftover} of {}", state.display());
    }
}

/// Copies the prepared store (closed and settled: no WAL) and its archive into a new directory.
fn copy_store(from: &Path, into: &Path) -> PathBuf {
    for entry in std::fs::read_dir(from.parent().unwrap()).unwrap() {
        let entry = entry.unwrap();
        let target = into.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            std::fs::create_dir(&target).unwrap();
            for file in std::fs::read_dir(entry.path()).unwrap() {
                let file = file.unwrap();
                std::fs::copy(file.path(), target.join(file.file_name())).unwrap();
            }
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
    into.join(from.file_name().unwrap())
}

// ---- what a store holds -------------------------------------------------------------------------

/// Every table and index definition and every row, sorted, through a connection of its own (the
/// committed state, after SQLite's recovery if no one had opened the file since a crash).
/// Segment file names carry the time they were written; they are left out.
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
        let columns: Vec<String> = select.column_names().map(String::from).collect();
        let mut rows: Vec<String> = select
            .query_map([], |r| {
                let values: Vec<String> = (0..columns.len())
                    .map(|i| {
                        if name == "segment" && columns[i] == "file" {
                            "<file>".into()
                        } else {
                            format!("{:?}", r.get_ref(i).unwrap())
                        }
                    })
                    .collect();
                Ok(values.join(", "))
            })
            .unwrap()
            .map(Result::unwrap)
            .collect();
        rows.sort();
        out.extend(rows.into_iter().map(|row| format!("{name}: {row}")));
    }
    out
}

/// The files of the store's archive directory, and those its rows name.
fn archive_files(state: &Path) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut dir = state.as_os_str().to_owned();
    dir.push(".archive");
    let present = match std::fs::read_dir(PathBuf::from(dir)) {
        Ok(entries) => entries.map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect(),
        Err(_) => BTreeSet::new(),
    };
    let c = Connection::open_with_flags(state, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    let mut q = c.prepare("SELECT file FROM segment").unwrap();
    let named = q.query_map([], |r| r.get::<_, String>(0)).unwrap().map(Result::unwrap).collect();
    (present, named)
}

/// A copy of the store's files as they are now, opened (SQLite's recovery): what a crash leaves.
fn crash_copy(state: &Path) -> Vec<String> {
    let into = tempfile::tempdir().unwrap();
    let copy = into.path().join("copy.db");
    std::fs::copy(state, &copy).unwrap();
    let wal = state.with_extension("db-wal");
    if wal.exists() {
        std::fs::copy(&wal, into.path().join("copy.db-wal")).unwrap();
    }
    // A writer's connection runs the recovery; the dump reads the recovered file.
    drop(Connection::open(&copy).unwrap());
    dump(&copy)
}

/// The states an operation may leave: before it and after it (from a free run).
struct Expected {
    before: Vec<String>,
    after: Vec<String>,
}

impl Expected {
    fn which(&self, op: Operation, now: &[String], context: &str) -> &'static str {
        if now == self.after.as_slice() {
            "after"
        } else if now == self.before.as_slice() {
            "before"
        } else {
            let diff = |a: &[String], b: &[String]| -> Vec<String> {
                a.iter().filter(|l| !b.contains(l)).take(6).cloned().collect()
            };
            panic!(
                "{op:?} {context}: neither before nor after it\n  not in after: {:?}\n  missing from after: {:?}",
                diff(now, &self.after),
                diff(&self.after, now)
            )
        }
    }
}

/// After a kill or a fault: the store opens (an upgrade completes), verifies, its archive checks,
/// and its tables are before or after `op` (always after, for an upgrade). Returns which. A backup
/// or pre-upgrade copy is whole or absent. A collection then leaves exactly the named files, and
/// the store goes on.
fn recovered(op: Operation, dir: &Path, expected: &Expected, context: &str) -> &'static str {
    let state = dir.join("state.db");
    check_copies(op, dir, expected, context);
    let store =
        SqliteStore::open(&state).unwrap_or_else(|e| panic!("{op:?} {context}: open after the fault: {e}"));
    // Taken once the store is open (recovered, upgraded), before the Engine classifies anew.
    let which = expected.which(op, &dump(&state), context);
    if op.is_upgrade() {
        assert_eq!(which, "after", "{op:?} {context}: the upgrade completes on open");
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open_with(store, &clock, &notifier, Fifo, CONFIG)
        .unwrap_or_else(|e| panic!("{op:?} {context}: the Engine opens: {e:?}"));
    engine.verify().unwrap_or_else(|e| panic!("{op:?} {context}: verify: {e:?}"));
    engine.store().check_archive().unwrap_or_else(|e| panic!("{op:?} {context}: check_archive: {e}"));
    engine.store().check_rows().unwrap_or_else(|e| panic!("{op:?} {context}: check_rows: {e}"));
    engine.store().collect_archive().unwrap_or_else(|e| panic!("{op:?} {context}: collect: {e}"));
    let (present, named) = archive_files(&state);
    assert_eq!(present, named, "{op:?} {context}: after a collection, the files the rows name");
    // The store goes on: a restore to the journal's end, a write of every executor's row.
    let (_, length) = engine.position().unwrap();
    engine.restore(length).unwrap_or_else(|e| panic!("{op:?} {context}: continuing: {e:?}"));
    engine.verify().unwrap();
    which
}

/// A backup, and every copy taken before an upgrade, is absent or whole: it opens, verifies, and
/// holds what it copied. Beside the store, nothing else is left but its own files and files
/// named as partial.
fn check_copies(op: Operation, dir: &Path, expected: &Expected, context: &str) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let name = entry.unwrap().file_name().to_string_lossy().into_owned();
        let path = dir.join(&name);
        if name.contains(".partial") {
            continue;
        }
        if name == "backup.db" {
            assert!(
                dump(&path) == expected.before,
                "{op:?} {context}: the backup is not the store it copied"
            );
            let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
            let engine = engine(&path, &clock, &notifier);
            engine.verify().unwrap_or_else(|e| panic!("{op:?} {context}: the backup verifies: {e:?}"));
            engine
                .store()
                .check_archive()
                .unwrap_or_else(|e| panic!("{op:?} {context}: the backup's archive: {e}"));
            engine
                .store()
                .check_rows()
                .unwrap_or_else(|e| panic!("{op:?} {context}: the backup's rows: {e}"));
        } else if name.starts_with("state.db.v") {
            assert!(dump(&path) == expected.before, "{op:?} {context}: the copy {name} is not the old store");
        } else {
            let own = [
                "state.db",
                "state.db-wal",
                "state.db-shm",
                "state.db.archive",
                "state.db.archive-lock",
                "state.db.archive-lock-journal",
                "state.db.undecided",
                "done",
            ];
            let of_the_backup =
                ["backup.db-wal", "backup.db-shm", "backup.db.archive", "backup.db.archive-lock"];
            assert!(
                own.contains(&name.as_str()) || of_the_backup.contains(&name.as_str()),
                "{op:?} {context}: an unexpected file {name}"
            );
        }
    }
}

// ---- kills --------------------------------------------------------------------------------------

/// How the child is stopped.
fn child_arm(mode: &str) -> Box<dyn FnOnce()> {
    let (kind, value) = mode.split_once(':').unwrap_or((mode, "0"));
    let value: u64 = value.parse().unwrap();
    match kind {
        "never" => Box::new(reset_calls),
        "io" => Box::new(move || arm_kill(value)),
        // The `COMMIT` fails at its `sync`; the deciding transaction is killed at its `value`-th
        // `write` or `sync` (never, with 0).
        "decide" => Box::new(move || {
            reset_calls();
            if value == 0 {
                arm_steps(&[Step::Fail(Op::Sync, 1)]);
            } else {
                arm_steps(&[Step::Fail(Op::Sync, 1), Step::Kill(value)]);
            }
        }),
        // Killed by `SIGXFSZ` at the write that takes a file past `value` bytes: a file the store
        // writes itself (a segment, a copied segment), outside SQLite.
        "fsize" => Box::new(move || file_size_limit(value, false)),
        _ => panic!("{mode}"),
    }
}

fn largest_segment(state: &Path) -> u64 {
    let mut dir = state.as_os_str().to_owned();
    dir.push(".archive");
    std::fs::read_dir(PathBuf::from(dir))
        .unwrap()
        .map(|e| e.unwrap().metadata().unwrap().len())
        .max()
        .unwrap()
}

/// The size of a `VACUUM INTO` copy of the store, as a backup writes it.
fn copy_size(state: &Path) -> u64 {
    let dir = tempfile::tempdir().unwrap();
    let copy = dir.path().join("copy.db");
    let c = Connection::open_with_flags(state, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    c.execute("VACUUM INTO ?1", [copy.to_str().unwrap()]).unwrap();
    std::fs::metadata(&copy).unwrap().len()
}

/// A file size between the store's (its backup copy is no larger) and its segment's: a backup
/// writes its database copy whole, then fails or is killed copying the segment.
fn between_copy_and_segment(state: &Path) -> u64 {
    let (copy, segment) = (copy_size(state), largest_segment(state));
    assert!(segment > copy + 16_384, "the segment ({segment} bytes) is larger than the store ({copy})");
    copy + (segment - copy) / 2
}

/// Limits every file this process writes to `bytes`: a write past it fails with `EFBIG` if
/// `fail`, or kills the process (`SIGXFSZ`, no core dump) otherwise.
fn file_size_limit(bytes: u64, fail: bool) {
    // SAFETY: plain system calls on this process's own limits and signal disposition.
    unsafe {
        if fail {
            libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
        }
        let none = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        assert_eq!(libc::setrlimit(libc::RLIMIT_CORE, &none), 0);
        let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        assert_eq!(libc::getrlimit(libc::RLIMIT_FSIZE, &mut limit), 0);
        limit.rlim_cur = bytes;
        assert_eq!(libc::setrlimit(libc::RLIMIT_FSIZE, &limit), 0);
    }
}

/// Lifts the limit of [`file_size_limit`] (the soft limit back to the hard one).
fn no_file_size_limit() {
    // SAFETY: as above.
    unsafe {
        let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        assert_eq!(libc::getrlimit(libc::RLIMIT_FSIZE, &mut limit), 0);
        limit.rlim_cur = limit.rlim_max;
        assert_eq!(libc::setrlimit(libc::RLIMIT_FSIZE, &limit), 0);
    }
}

/// The child: runs `ENTELIA_OP` on the store in `ENTELIA_OP_DIR`, stopped as `ENTELIA_OP_MODE`
/// says; if it is not stopped, writes its answer and its `write` and `sync` calls to `done`.
/// Without these variables (a normal test run) it does nothing.
#[test]
fn operation_child() {
    let (Ok(op), Ok(mode), Ok(dir)) =
        (std::env::var("ENTELIA_OP"), std::env::var("ENTELIA_OP_MODE"), std::env::var("ENTELIA_OP_DIR"))
    else {
        return;
    };
    register();
    let dir = Path::new(&dir);
    let answer = run(Operation::parse(&op), &dir.join("state.db"), child_arm(&mode));
    let io = (calls(Op::Write), calls(Op::Sync));
    disarm();
    std::fs::write(dir.join("done"), format!("{} {} {answer:?}", io.0, io.1)).unwrap();
}

/// Runs the child on a copy of the store `template` in a new directory under `parent`.
fn child(
    op: Operation,
    template: &Path,
    parent: &Path,
    mode: &str,
) -> (tempfile::TempDir, std::process::ExitStatus) {
    let run = tempfile::tempdir_in(parent).unwrap();
    copy_store(template, run.path());
    let status = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "operation_child", "--nocapture", "--test-threads=1"])
        .env("ENTELIA_OP", format!("{op:?}"))
        .env("ENTELIA_OP_MODE", mode)
        .env("ENTELIA_OP_DIR", run.path())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .unwrap();
    (run, status)
}

/// The prepared store of `op` in `parent`, what it holds before and after `op` (a free run in a
/// child), and the free run's `write` and `sync` calls.
fn expectations(op: Operation, parent: &Path) -> (PathBuf, Expected, u64) {
    let template_dir = parent.join("template");
    std::fs::create_dir(&template_dir).unwrap();
    let template = prepare(op, &template_dir);
    let before = dump(&template);
    settle(&template);
    let free = |mode: &str| {
        let (run, status) = child(op, &template, parent, mode);
        assert!(status.success(), "{op:?} {mode}: the free run: {status:?}");
        let done = std::fs::read_to_string(run.path().join("done")).unwrap();
        let mut words = done.splitn(3, ' ');
        let io: u64 =
            words.next().unwrap().parse::<u64>().unwrap() + words.next().unwrap().parse::<u64>().unwrap();
        (dump(&run.path().join("state.db")), io, words.next().unwrap().to_string())
    };
    let (after, mut io, answer) = free("never");
    assert!(answer.starts_with("Ok"), "{op:?}: the free run answered {answer}");
    if op == O::Decide {
        // `after` is the commit applied; with its `COMMIT` failed, it is decided absent.
        let (decided, calls, answer) = free("decide:0");
        assert!(answer.contains("OutcomeUnknown"), "{op:?}: {answer}");
        assert!(decided == before, "{op:?}: decided absent");
        io = calls;
    }
    let expected = Expected { before, after };
    if !matches!(op, O::Collect | O::Backup) {
        assert_ne!(expected.before, expected.after, "{op:?} changes the store");
    }
    (template, expected, io)
}

/// Kills the child at each `write` and `sync` call of `op`, and checks each store it leaves.
fn killed_at_each_call(op: Operation) {
    let _serial = serial();
    let parent = tempfile::tempdir().unwrap();
    let (template, expected, io) = expectations(op, parent.path());
    let mut seen = std::collections::BTreeMap::new();
    for k in 1..=io {
        let mode = if op == O::Decide { format!("decide:{k}") } else { format!("io:{k}") };
        let (run, status) = child(op, &template, parent.path(), &mode);
        // The deciding transaction makes fewer calls than the whole free run counted.
        if op == O::Decide && status.success() {
            continue;
        }
        assert_eq!(status.signal(), Some(SIGKILL), "{op:?} {mode}: {status:?}");
        let which = recovered(op, run.path(), &expected, &mode);
        *seen.entry(which).or_insert(0) += 1;
    }
    eprintln!("{op:?}: {io} calls; killed at each, the store after recovery: {seen:?}");
    assert!(!seen.is_empty(), "{op:?}: killed at least once");
}

#[test]
fn a_submit_killed_at_each_call() {
    killed_at_each_call(O::Submit);
}

#[test]
fn a_fenced_submit_killed_at_each_call() {
    killed_at_each_call(O::SubmitFenced);
}

#[test]
fn a_commit_taking_an_input_killed_at_each_call() {
    killed_at_each_call(O::CommitTakingInput);
}

#[test]
fn an_output_posted_killed_at_each_call() {
    killed_at_each_call(O::PostOutput);
}

#[test]
fn outputs_acknowledged_killed_at_each_call() {
    killed_at_each_call(O::AckOutputs);
}

#[test]
fn an_exposure_set_killed_at_each_call() {
    killed_at_each_call(O::SetExposure);
}

#[test]
fn a_checkpoint_killed_at_each_call() {
    killed_at_each_call(O::Checkpoint);
}

#[test]
fn a_forget_killed_at_each_call() {
    killed_at_each_call(O::Forget);
}

#[test]
fn a_restore_killed_at_each_call() {
    killed_at_each_call(O::Restore);
}

#[test]
fn an_archive_killed_at_each_call() {
    killed_at_each_call(O::Archive);
}

#[test]
fn a_collection_killed_at_each_call() {
    killed_at_each_call(O::Collect);
}

#[test]
fn a_backup_killed_at_each_call() {
    killed_at_each_call(O::Backup);
}

#[test]
fn an_upgrade_from_6_killed_at_each_call() {
    killed_at_each_call(O::UpgradeFrom6);
}

#[test]
fn an_upgrade_from_4_killed_at_each_call() {
    killed_at_each_call(O::UpgradeFrom4);
}

#[test]
fn an_upgrade_from_8_killed_at_each_call() {
    killed_at_each_call(O::UpgradeFrom8);
}

#[test]
fn a_credential_added_killed_at_each_call() {
    killed_at_each_call(O::AddCredential);
}

#[test]
fn a_credential_disabled_killed_at_each_call() {
    killed_at_each_call(O::DisableCredential);
}

#[test]
fn a_decision_killed_at_each_call() {
    killed_at_each_call(O::Decide);
}

/// The segment files are written outside SQLite: the child is killed by the file-size limit at
/// writes across the file, and for a backup, across its copy of the segment (the database copy,
/// smaller than the segment, is whole by then).
#[test]
fn an_archive_and_a_backup_killed_while_writing_segment_files() {
    let _serial = serial();
    for op in [O::Archive, O::Backup] {
        let parent = tempfile::tempdir().unwrap();
        let (template, expected, _) = expectations(op, parent.path());
        let limits: Vec<u64> = if op == O::Archive {
            // above the archive lock's journal, across the 80 kB segment
            vec![8_192, 20_000, 40_000, 70_000]
        } else {
            let (copy, segment) = (copy_size(&template), largest_segment(&template));
            vec![between_copy_and_segment(&template), segment - 1, copy + (segment - copy) / 4]
        };
        for limit in limits {
            let mode = format!("fsize:{limit}");
            let (run, status) = child(op, &template, parent.path(), &mode);
            assert_eq!(status.signal(), Some(SIGXFSZ), "{op:?} {mode}: {status:?}");
            let copied = run.path().join("backup.db").exists();
            let which = recovered(op, run.path(), &expected, &mode);
            if op == O::Archive {
                assert_eq!(which, "before", "{op:?} {mode}: killed before its transaction");
            } else {
                assert!(!copied, "{op:?} {mode}: killed before the copy was whole, yet named");
            }
        }
    }
}

// ---- faults -------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
enum Fault {
    /// Every `write` from the `k`-th on fails with `SQLITE_FULL` until the disk is freed.
    Full(u64),
    /// The `k`-th `write` fails with an I/O error.
    Write(u64),
    /// The `k`-th `sync` fails with an I/O error.
    Sync(u64),
}

/// Runs `op` on a copy of `template` in this process through `fault`, and checks: the answer is
/// `Ok` or a store error, never `Corrupt`; a crash copy at the fault is before or after `op`;
/// while the disk is full, another write is refused and nothing changes; once the fault is gone,
/// the next transaction decides, and the store is before or after, the same in the store and
/// after a crash: after if it answered `Ok`, before if `store_unavailable`; if before, `op` runs
/// again and is applied; then [`recovered`]. Returns which state the fault left, or `None` if
/// `op` made no such call.
fn faulted(op: Operation, template: &Path, expected: &Expected, fault: Fault) -> Option<&'static str> {
    let run_dir = tempfile::tempdir().unwrap();
    let state = copy_store(template, run_dir.path());
    let context = format!("{fault:?}");
    let answer = run(op, &state, || match fault {
        Fault::Full(k) => arm_full(k),
        Fault::Write(k) => arm(Op::Write, k),
        Fault::Sync(k) => arm(Op::Sync, k),
    });
    if !entelia_sqlite_faults::hit() {
        disarm();
        return None;
    }
    // Answered `Ok`, the operation is there (a backup and a collection change no table).
    let applied_if_ok = |which: &str, when: &str| {
        if answer.is_ok() && !matches!(op, O::Backup | O::Collect) {
            assert_eq!(which, "after", "{op:?} {context}: answered {answer:?}, absent {when}");
        }
    };
    if !op.is_upgrade() {
        let which = expected.which(op, &crash_copy(&state), &format!("{context}: a crash at the fault"));
        applied_if_ok(which, "after a crash");
    }
    match &answer {
        Ok(_) => {}
        Err(e) if e.contains("Corrupt") || e.contains("VerifyFailed") => panic!("{op:?} {context}: {e}"),
        // Engine operations: the store's two failures; the store's own: its error, as text.
        Err(e) => assert!(
            e.starts_with("StoreUnavailable")
                || e.starts_with("OutcomeUnknown")
                || op.is_upgrade()
                || matches!(op, O::Archive | O::Collect | O::Backup),
            "{op:?} {context}: answered {e}"
        ),
    }
    if matches!(fault, Fault::Full(_)) && !op.is_upgrade() && op != O::Backup {
        // The disk is still full: another write, by another instance, is refused; nothing changes.
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let refused = SqliteStore::open(&state)
            .map_err(|e| e.0)
            .and_then(|s| Engine::open_with(s, &clock, &notifier, Fifo, CONFIG).map_err(|e| format!("{e:?}")))
            .and_then(|e| e.submit_input("u", b"while full", None).map_err(|e| format!("{e:?}")));
        assert!(
            refused.as_ref().is_err_and(|e| !e.contains("Corrupt")),
            "{op:?} {context}: a write while the disk is full: {refused:?}"
        );
        expected.which(op, &crash_copy(&state), &format!("{context}: while full"));
    }
    disarm(); // space is back
    let mut which = "after";
    if !op.is_upgrade() {
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = engine(&state, &clock, &notifier);
        engine.snapshot().unwrap_or_else(|e| panic!("{op:?} {context}: the store once freed: {e:?}"));
        which = expected.which(op, &dump(&state), &format!("{context}: once freed"));
        let crashed = expected.which(op, &crash_copy(&state), &format!("{context}: a crash once freed"));
        assert_eq!(crashed, which, "{op:?} {context}: a crash copy and the store disagree");
        applied_if_ok(which, "once freed");
        if answer.as_ref().is_err_and(|e| e.starts_with("StoreUnavailable")) {
            assert_eq!(which, "before", "{op:?} {context}: store_unavailable, yet applied");
        }
        drop(engine);
        // Not applied (or, for a backup, not copied): it runs again, and is.
        let copied = run_dir.path().join("backup.db").exists();
        if (which == "before" && op != O::Collect) || (op == O::Backup && !copied) {
            let again = run(op, &state, || {});
            assert!(again.is_ok(), "{op:?} {context}: run again: {again:?}");
            if op != O::Backup {
                assert_eq!(dump(&state), expected.after, "{op:?} {context}: run again");
            }
        }
    }
    recovered(op, run_dir.path(), expected, &context);
    Some(which)
}

/// The `write` and `sync` calls of `op`, run in this process.
fn calls_of(op: Operation, template: &Path) -> (u64, u64) {
    let dir = tempfile::tempdir().unwrap();
    let state = copy_store(template, dir.path());
    let answer = run(op, &state, reset_calls);
    assert!(answer.is_ok(), "{op:?}: {answer:?}");
    (calls(Op::Write), calls(Op::Sync))
}

fn faulted_at_each_call(op: Operation) {
    let _serial = serial();
    register();
    let parent = tempfile::tempdir().unwrap();
    let (template, expected, _) = expectations(op, parent.path());
    let (writes, syncs) = calls_of(op, &template);
    let mut seen = std::collections::BTreeMap::new();
    let faults = (1..=writes)
        .map(Fault::Full)
        .chain((1..=writes).map(Fault::Write))
        .chain((1..=syncs).map(Fault::Sync));
    for fault in faults {
        if let Some(which) = faulted(op, &template, &expected, fault) {
            let kind = format!("{fault:?}").split('(').next().unwrap().to_string();
            *seen.entry((kind, which)).or_insert(0) += 1;
        }
    }
    eprintln!("{op:?}: {writes} writes, {syncs} syncs; faulted at each: {seen:?}");
    assert!(seen.keys().any(|(kind, _)| kind == "Full"), "{op:?}: a full disk was injected");
}

#[test]
fn a_submit_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::Submit);
}

#[test]
fn a_fenced_submit_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::SubmitFenced);
}

#[test]
fn a_commit_taking_an_input_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::CommitTakingInput);
}

#[test]
fn outputs_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::PostOutput);
    faulted_at_each_call(O::AckOutputs);
}

#[test]
fn a_checkpoint_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::Checkpoint);
}

#[test]
fn a_forget_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::Forget);
}

#[test]
fn a_restore_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::Restore);
}

#[test]
fn an_archive_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::Archive);
}

#[test]
fn a_collection_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::Collect);
}

#[test]
fn a_backup_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::Backup);
}

#[test]
fn an_upgrade_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::UpgradeFrom6);
    faulted_at_each_call(O::UpgradeFrom4);
}

#[test]
fn an_upgrade_from_8_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::UpgradeFrom8);
}

#[test]
fn credentials_on_a_full_or_failing_disk() {
    faulted_at_each_call(O::AddCredential);
    faulted_at_each_call(O::DisableCredential);
}

/// A segment file that cannot be written (`EFBIG` under a file-size limit, as `ENOSPC` would
/// be): the archive and the backup fail, nothing is installed or left under the backup's name,
/// and both succeed once the limit is lifted. Run in a child: the limit is the process's.
#[test]
fn segment_files_that_cannot_be_written() {
    let _serial = serial();
    for op in [O::Archive, O::Backup] {
        let parent = tempfile::tempdir().unwrap();
        let (template, expected, _) = expectations(op, parent.path());
        let run = tempfile::tempdir_in(parent.path()).unwrap();
        copy_store(&template, run.path());
        let status = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "segment_file_child", "--nocapture", "--test-threads=1"])
            .env("ENTELIA_OP", format!("{op:?}"))
            .env("ENTELIA_OP_DIR", run.path())
            .status()
            .unwrap();
        assert!(status.success(), "{op:?}: {status:?}");
        let which = recovered(op, run.path(), &expected, "a segment file not written, then written");
        // The archive installed on its second attempt; the backup, copied on its second, was
        // checked whole by `recovered`.
        if op == O::Archive {
            assert_eq!(which, "after");
        } else {
            assert!(run.path().join("backup.db").exists());
        }
    }
}

/// The child of the test above; without its variables it does nothing.
#[test]
fn segment_file_child() {
    let (Ok(op), Ok(dir)) = (std::env::var("ENTELIA_OP"), std::env::var("ENTELIA_OP_DIR")) else { return };
    let (op, dir) = (Operation::parse(&op), Path::new(&dir));
    let state = dir.join("state.db");
    let before = dump(&state);
    let limit = if op == O::Archive { 8_192 } else { between_copy_and_segment(&state) };
    let failed = run(op, &state, || file_size_limit(limit, true));
    no_file_size_limit();
    let failed = failed.expect_err("a segment file past the limit cannot be written");
    assert!(failed.contains("File too large") || failed.contains("FileTooLarge"), "{failed}");
    assert_eq!(dump(&state), before, "{op:?}: nothing installed");
    assert!(!dir.join("backup.db").exists(), "no partial backup under its name");
    let answer = run(op, &state, || {});
    assert!(answer.is_ok(), "{op:?} once the files can be written: {answer:?}");
}
