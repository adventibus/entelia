//! Group commit under a crash and under faults (`store-sqlite.md` §3.1, §5.1; directive gate G1:
//! ENG-03). Several Workers commit at once; their commits run as members of one batch, one SQLite
//! transaction made durable by one `COMMIT` and one `sync`. The batch is then:
//!
//! - **killed** (`SIGKILL`, a child process, through the VFS wrapper) at each `write` and `sync`
//!   call of its `COMMIT`;
//! - **faulted** in this process: each `write` and each `sync` of its `COMMIT` fails once, and the
//!   disk is full from each `write` on until the test frees it.
//!
//! After each, with the store reopened (a kill) or the fault gone:
//!
//! - **all or nothing**: every commit of the batch is applied, or none is; the whole store (every
//!   table and row) is as before the batch or as after it, and a crash copy taken at the fault
//!   agrees;
//! - **the answers agree**: no member answers before the batch's `COMMIT` returned (a kill leaves
//!   every member unanswered); `Ok` only if applied; `outcome_unknown` or `store_unavailable`
//!   otherwise, alike for every member, and the commit-outcome API (`outcome(x, n)`) then tells
//!   each member the truth: `applied` for all, or `not_applied` for all;
//! - the store verifies, and continues: each commit not applied, sent again, applies.
//!
//! **One batch.** Batching depends on timing, so the test makes it: another connection holds
//! SQLite's write lock while the Workers start; the first member waits for it holding the writer,
//! the others wait for the writer; once all are waiting the lock is let go, and each member, seeing
//! others waiting, leaves the batch open for them. A fault hook records, at the fault, the batch's
//! members and the batches committed since the start; a run whose batch was split (a member took
//! the batch over early, `store-sqlite.md` §3.1) is checked as it is and repeated until one batch
//! carries every commit.
//!
//! The VFS wrapper is the process's default VFS; this file is its own test binary, and its tests
//! run one at a time.

use std::io::Write as _;
use std::os::unix::process::ExitStatusExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialConfig, Outcome,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_sqlite_faults::{
    Op, arm, arm_full, arm_kill, calls, disarm, no_fault_hook, on_fault, register, reset_calls,
};
use entelia_store_sqlite::SqliteStore;
use rusqlite::{Connection, OpenFlags};

type TestEngine = Engine<SqliteStore, &'static ManualClock, &'static RecordingNotifier, Fifo>;

/// Workers committing at once: the members of the batch.
const N: usize = 6;
const SIGKILL: i32 = 9;
/// Tries for one batch carrying every commit, per fault point.
const TRIES: usize = 8;

/// One write transaction per commit: no checkpoint after it.
const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 0, classifier: Classifier::NONE };

/// The fault plan is global, and every test here opens stores through the wrapper.
static SERIAL: Mutex<()> = Mutex::new(());

fn serial() -> std::sync::MutexGuard<'static, ()> {
    SERIAL.lock().unwrap_or_else(|e| e.into_inner())
}

fn p(key: &str) -> Payload {
    Payload::single(key.as_bytes().to_vec())
}

fn open(state: &Path) -> TestEngine {
    static CLOCK: std::sync::LazyLock<ManualClock> = std::sync::LazyLock::new(|| ManualClock::new(0));
    static NOTIFIER: std::sync::LazyLock<RecordingNotifier> =
        std::sync::LazyLock::new(RecordingNotifier::default);
    Engine::open_with(SqliteStore::open(state).unwrap(), &*CLOCK, &*NOTIFIER, Fifo, CONFIG).unwrap()
}

// ---- the store and the batch --------------------------------------------------------------------

/// A store of `N` executors, each held by Worker `w`, no record yet; closed and settled (no WAL).
fn prepare(dir: &Path) -> PathBuf {
    let state = dir.join("state.db");
    {
        let store = SqliteStore::create(&state).unwrap();
        let m0 = InitialConfig {
            executors: (0..N as u64).map(|k| (k, p(&format!("e{k}")))).collect(),
            channels: vec![],
            exposure: vec![],
        };
        Engine::<SqliteStore, &ManualClock, &RecordingNotifier, Fifo>::init(
            &store,
            &Fifo,
            &&ManualClock::new(0),
            &m0,
        )
        .unwrap();
    }
    {
        let engine = open(&state);
        for k in 0..N as u64 {
            let request = AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(Identity::Gen(k)),
                lease_ms: None,
            };
            engine.acquire(&request).unwrap().expect("named");
        }
        engine.verify().unwrap();
    }
    let c = Connection::open(&state).unwrap();
    c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
    drop(c);
    state
}

/// The commits of the batch, one per held right, in executor order: `(x, n)` and the request.
fn requests(engine: &TestEngine) -> Vec<((u64, u64), CommitRequest)> {
    let data = engine.snapshot().unwrap().executors;
    let mut rights = engine.rights().unwrap();
    rights.sort_by_key(|r| r.executor);
    assert_eq!(rights.len(), N);
    rights
        .into_iter()
        .map(|r| {
            let now = &data.iter().find(|(c, _)| *c == r.executor).unwrap().1;
            let steps = vec![LocalStep::Comp { data: now.checked_add(&p("committed")).unwrap() }];
            let request = CommitRequest {
                executor: r.executor,
                worker: "w".into(),
                x: r.x,
                n: r.n,
                steps,
                inputs: vec![],
            };
            ((r.x, r.n), request)
        })
        .collect()
}

/// What the fault hook saw: the open batch's members, and the batches committed (and their
/// transactions) since the batch's Workers started.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct AtFault {
    members: usize,
    committed: u64,
    transactions: u64,
}

impl AtFault {
    /// One batch carried every commit, and the fault fell in it.
    fn whole(self) -> bool {
        self == AtFault { members: N, committed: 0, transactions: 0 }
    }
}

/// Records [`AtFault`] at the first fault into `into` (and the file `file`, if given).
fn hook(engine: &Arc<TestEngine>, into: &Arc<Mutex<Option<AtFault>>>, file: Option<PathBuf>) {
    let (engine, into) = (Arc::downgrade(engine), into.clone());
    let base = engine.upgrade().unwrap().store().group_commits();
    on_fault(move || {
        let Some(engine) = engine.upgrade() else { return };
        let mut into = into.lock().unwrap();
        if into.is_some() {
            return;
        }
        let ((transactions, committed), (_, members)) =
            (engine.store().group_commits(), engine.store().group_now());
        let seen = AtFault { members, committed: committed - base.1, transactions: transactions - base.0 };
        *into = Some(seen);
        if let Some(file) = &file {
            std::fs::write(file, format!("{} {} {}", seen.members, seen.committed, seen.transactions))
                .unwrap();
        }
    });
}

/// Commits every request at once, as one batch: holds SQLite's write lock from another connection
/// until every Worker waits, calls `arm`, then lets the lock go. `answered` is called with each
/// member's answer as soon as it returns. Returns the answers in request order.
fn batch(
    engine: &TestEngine,
    state: &Path,
    requests: &[((u64, u64), CommitRequest)],
    arm: impl FnOnce(),
    answered: impl Fn(usize, &Result<(), EngineError>) + Sync,
) -> Vec<Result<(), EngineError>> {
    let blocker = Connection::open(state).unwrap();
    blocker.execute_batch("BEGIN IMMEDIATE").unwrap();
    std::thread::scope(|scope| {
        let threads: Vec<_> = requests
            .iter()
            .enumerate()
            .map(|(i, (_, request))| {
                let answered = &answered;
                scope.spawn(move || {
                    let answer = engine.commit(request).map(drop);
                    answered(i, &answer);
                    answer
                })
            })
            .collect();
        // One member holds the writer, waiting for the lock; the others wait for the writer.
        let deadline = Instant::now() + Duration::from_secs(3);
        let mut steady = 0;
        while steady < 20 {
            steady = if engine.store().group_now() == (N - 1, 0) { steady + 1 } else { 0 };
            assert!(
                Instant::now() < deadline,
                "the Workers never all waited: {:?}",
                engine.store().group_now()
            );
            std::thread::yield_now();
            std::thread::park_timeout(Duration::from_millis(1));
        }
        arm();
        blocker.execute_batch("ROLLBACK").unwrap();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    })
}

// ---- what a store holds -------------------------------------------------------------------------

/// Columns that depend on the order in which the batch's members ran, which is the threads'
/// order: a record's index and the digest chained through it, a receipt's record and its digest,
/// a right's last observed record. A dump leaves them out; `verify` and `check_rows` check them.
const ORDER: [(&str, &str); 6] = [
    ("record", "idx"),
    ("record", "digest"),
    ("receipt", "idx"),
    ("receipt", "digest"),
    ("meta", "digest"),
    ("right", "observed_at"),
];

/// Every table and every row, sorted, through a connection of its own (after SQLite's recovery);
/// the columns of [`ORDER`] left out.
fn dump(path: &Path) -> Vec<String> {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    let mut tables = c.prepare("SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name").unwrap();
    let tables: Vec<String> = tables.query_map([], |r| r.get(0)).unwrap().map(Result::unwrap).collect();
    let mut out = vec![];
    for name in tables {
        let mut select = c.prepare(&format!("SELECT * FROM \"{name}\"")).unwrap();
        let columns: Vec<String> = select.column_names().map(String::from).collect();
        let kept: Vec<usize> =
            (0..columns.len()).filter(|&i| !ORDER.contains(&(name.as_str(), columns[i].as_str()))).collect();
        let mut rows: Vec<String> = select
            .query_map([], |r| {
                Ok(kept
                    .iter()
                    .map(|&i| format!("{:?}", r.get_ref(i).unwrap()))
                    .collect::<Vec<_>>()
                    .join(", "))
            })
            .unwrap()
            .map(Result::unwrap)
            .collect();
        rows.sort();
        out.extend(rows.into_iter().map(|row| format!("{name}: {row}")));
    }
    out
}

/// The store's files as they are now, copied and opened (SQLite's recovery): what a crash leaves.
fn crash_copy(state: &Path) -> Vec<String> {
    let into = tempfile::tempdir().unwrap();
    let copy = into.path().join("copy.db");
    std::fs::copy(state, &copy).unwrap();
    let wal = state.with_extension("db-wal");
    if wal.exists() {
        std::fs::copy(&wal, into.path().join("copy.db-wal")).unwrap();
    }
    drop(Connection::open(&copy).unwrap());
    dump(&copy)
}

/// The store before the batch and after it (applied whole).
struct Expected {
    before: Vec<String>,
    after: Vec<String>,
}

impl Expected {
    /// Whether `now` is the batch applied (`true`) or absent (`false`); anything else fails.
    fn applied(&self, now: &[String], context: &str) -> bool {
        if now == self.after.as_slice() {
            true
        } else if now == self.before.as_slice() {
            false
        } else {
            let journal = now.iter().filter(|l| l.starts_with("record:")).count();
            let diff = |a: &[String], b: &[String]| -> Vec<String> {
                a.iter().filter(|l| !b.contains(l)).take(6).cloned().collect()
            };
            panic!(
                "{context}: the store is neither before the batch nor after it ({journal} records of {N})\n  \
                 not in after: {:?}\n  missing from after: {:?}",
                diff(now, &self.after),
                diff(&self.after, now)
            )
        }
    }
}

/// After the batch (the store reopened, or the fault gone): every commit's outcome agrees with
/// `applied`, and with its answer; `Ok` answers only if applied. Then the store verifies and
/// continues: every commit not applied, sent again, applies.
fn outcomes_agree(
    engine: &TestEngine,
    requests: &[((u64, u64), CommitRequest)],
    answers: &[Option<Result<(), EngineError>>],
    applied: bool,
    context: &str,
) {
    engine.verify().unwrap_or_else(|e| panic!("{context}: verify: {e:?}"));
    engine.store().check_rows().unwrap_or_else(|e| panic!("{context}: check_rows: {e}"));
    for (((x, n), request), answer) in requests.iter().zip(answers) {
        let outcome = engine.outcome(*x, *n).unwrap_or_else(|e| panic!("{context}: outcome: {e:?}"));
        match (applied, &outcome) {
            (true, Outcome::Applied { .. }) | (false, Outcome::NotApplied { possible: true }) => {}
            _ => panic!("{context}: commit ({x}, {n}): {outcome:?}, the batch applied: {applied}"),
        }
        match answer {
            None => {}
            Some(Ok(())) => assert!(applied, "{context}: ({x}, {n}) answered Ok, not applied"),
            Some(Err(EngineError::OutcomeUnknown(_))) => {}
            Some(Err(EngineError::StoreUnavailable(_))) => {
                assert!(!applied, "{context}: ({x}, {n}) answered store_unavailable, applied")
            }
            Some(other) => panic!("{context}: ({x}, {n}): {other:?}"),
        }
        if !applied {
            engine.commit(request).unwrap_or_else(|e| panic!("{context}: sent again: {e:?}"));
        }
    }
    assert_eq!(engine.snapshot().unwrap().journal.len(), N, "{context}: every commit once");
    engine.verify().unwrap();
    engine.store().check_rows().unwrap();
}

/// The answers of one batch are alike: all `Ok`, or none.
fn alike(answers: &[Result<(), EngineError>], context: &str) {
    let ok = answers.iter().filter(|a| a.is_ok()).count();
    assert!(ok == 0 || ok == N, "{context}: {ok} of {N} members answered Ok: {answers:?}");
}

// ---- kills --------------------------------------------------------------------------------------

/// The child: commits the batch on the store in `ENTELIA_GROUP_DIR`; with `ENTELIA_GROUP_KILL=k`,
/// killed at the `k`-th `write` or `sync` call from the lock's release on (the batch's `COMMIT`).
/// Writes each member's answer to `answers` as it returns, what the hook saw to `at-fault`, and,
/// if not killed, its `write` and `sync` calls to `done`. Without the variables it does nothing.
#[test]
fn group_child() {
    let (Ok(dir), Ok(kill)) = (std::env::var("ENTELIA_GROUP_DIR"), std::env::var("ENTELIA_GROUP_KILL"))
    else {
        return;
    };
    register();
    let dir = PathBuf::from(dir);
    let kill: u64 = kill.parse().unwrap();
    let state = dir.join("state.db");
    let engine = Arc::new(open(&state));
    let requests = requests(&engine);
    let seen = Arc::new(Mutex::new(None));
    hook(&engine, &seen, Some(dir.join("at-fault")));
    let answers =
        Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(dir.join("answers")).unwrap());
    let arm = || {
        reset_calls();
        if kill > 0 {
            arm_kill(kill);
        }
    };
    let record = |i: usize, answer: &Result<(), EngineError>| {
        let line = format!("{i} {}\n", if answer.is_ok() { "ok" } else { "err" });
        answers.lock().unwrap().write_all(line.as_bytes()).unwrap();
    };
    let base = engine.store().group_commits();
    let results = batch(&engine, &state, &requests, arm, record);
    let io = calls(Op::Write) + calls(Op::Sync);
    disarm();
    no_fault_hook();
    let (transactions, commits) = engine.store().group_commits();
    let (transactions, commits) = (transactions - base.0, commits - base.1);
    let ok = results.iter().all(Result::is_ok);
    std::fs::write(dir.join("done"), format!("{io} {transactions} {commits} {ok}")).unwrap();
}

/// Runs the child on a copy of `template` in a new directory under `parent`.
fn child(template: &Path, parent: &Path, kill: u64) -> (tempfile::TempDir, std::process::ExitStatus) {
    let run = tempfile::tempdir_in(parent).unwrap();
    std::fs::copy(template, run.path().join("state.db")).unwrap();
    let status = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "group_child", "--nocapture", "--test-threads=1"])
        .env("ENTELIA_GROUP_DIR", run.path())
        .env("ENTELIA_GROUP_KILL", kill.to_string())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .unwrap();
    (run, status)
}

/// The answers a child gave before it ended, by member.
fn child_answers(dir: &Path) -> Vec<Option<Result<(), EngineError>>> {
    let mut answers = vec![None; N];
    let text = std::fs::read_to_string(dir.join("answers")).unwrap_or_default();
    for line in text.lines() {
        let (i, answer) = line.split_once(' ').unwrap();
        answers[i.parse::<usize>().unwrap()] = Some(match answer {
            "ok" => Ok(()),
            // a child answers only after its batch ended; an error there is checked in-process
            _ => Err(EngineError::OutcomeUnknown("an error, in the child".into())),
        });
    }
    answers
}

/// Kills the batch at each `write` and `sync` call of its `COMMIT` (a child process each), and
/// checks each store it leaves: all or nothing, no member answered, every outcome agreeing, the
/// store verifying and continuing.
#[test]
fn a_batch_killed_at_each_write_and_sync() {
    let _serial = serial();
    let parent = tempfile::tempdir().unwrap();
    let template_dir = parent.path().join("template");
    std::fs::create_dir(&template_dir).unwrap();
    let template = prepare(&template_dir);
    let before = dump(&template);

    // A free run: one batch of every commit, one COMMIT; its calls are the kill points.
    let (after, io) = (0..TRIES)
        .find_map(|_| {
            let (run, status) = child(&template, parent.path(), 0);
            assert!(status.success(), "the free run: {status:?}");
            let done = std::fs::read_to_string(run.path().join("done")).unwrap();
            let words: Vec<&str> = done.split(' ').collect();
            assert_eq!(words[3], "true", "the free run: every commit answered Ok");
            (words[1] == N.to_string() && words[2] == "1")
                .then(|| (dump(&run.path().join("state.db")), words[0].parse::<u64>().unwrap()))
        })
        .expect("one batch carried every commit");
    let expected = Expected { before, after };
    let requests = requests_of(&template);
    assert_ne!(expected.before, expected.after);
    assert!(io >= 2, "the COMMIT writes and syncs: {io} calls");

    let (mut applied, mut absent, mut split) = (0, 0, 0);
    // The last call first: a kill early in the COMMIT is the likeliest to find a member
    // committed apart from the batch.
    for k in (1..=io).rev() {
        let mut whole = false;
        for _ in 0..TRIES {
            let (run, status) = child(&template, parent.path(), k);
            let context = format!("killed at call {k} of {io}");
            assert_eq!(status.signal(), Some(SIGKILL), "{context}: {status:?}");
            let at = std::fs::read_to_string(run.path().join("at-fault")).unwrap();
            let at: Vec<usize> = at.split(' ').map(|w| w.parse().unwrap()).collect();
            let at = AtFault { members: at[0], committed: at[1] as u64, transactions: at[2] as u64 };
            let answers = child_answers(run.path());
            let state = run.path().join("state.db");
            // The store opens (SQLite's recovery); what it holds is read before the Engine opens.
            drop(SqliteStore::open(&state).unwrap_or_else(|e| panic!("{context}: open: {e}")));
            let now = dump(&state);
            let length = now.iter().filter(|l| l.starts_with("record:")).count();
            let ok = answers.iter().filter(|a| matches!(a, Some(Ok(())))).count();
            if !at.whole() {
                // A split batch, checked as it is: the batches committed before the kill, and the
                // one killed, whole or absent.
                split += 1;
                let done = at.transactions as usize;
                assert!(length == done || length == done + at.members, "{context}: {at:?}, {length} records");
                assert!(ok <= done, "{context}: {ok} answered Ok, {at:?}");
                continue;
            }
            assert!(answers.iter().all(Option::is_none), "{context}: a member answered before its COMMIT");
            let is_applied = expected.applied(&now, &context);
            let engine = open(&state);
            outcomes_agree(&engine, &requests, &answers, is_applied, &context);
            if is_applied {
                applied += 1;
            } else {
                absent += 1;
            }
            whole = true;
            break;
        }
        assert!(whole, "killed at call {k}: no try made one batch of every commit");
    }
    eprintln!(
        "batch of {N} killed at each of {io} calls: applied {applied}, absent {absent}; split runs {split}"
    );
    assert!(absent > 0, "a kill inside the COMMIT leaves the batch absent");
}

/// The batch's requests, as the template's rights and data make them (a batch absent has not
/// moved them).
fn requests_of(template: &Path) -> Vec<((u64, u64), CommitRequest)> {
    let dir = tempfile::tempdir().unwrap();
    let copy = dir.path().join("state.db");
    std::fs::copy(template, &copy).unwrap();
    requests(&open(&copy))
}

// ---- faults in this process ---------------------------------------------------------------------

/// How the batch's `COMMIT` is faulted.
#[derive(Clone, Copy, Debug)]
enum Fault {
    /// The `k`-th call of `op` fails once.
    Once(Op, u64),
    /// The disk is full from the `k`-th `write` on, until the test frees it.
    Full(u64),
}

/// Runs the batch under `fault` on a fresh store until one batch carries every commit, and checks
/// it. Returns whether the batch was applied.
fn faulted(fault: Fault) -> bool {
    for _ in 0..TRIES {
        let dir = tempfile::tempdir().unwrap();
        let state = prepare(dir.path());
        let engine = Arc::new(open(&state));
        let requests = requests(&engine);
        let seen = Arc::new(Mutex::new(None));
        hook(&engine, &seen, None);
        let context = format!("{fault:?}");
        let arm = || match fault {
            Fault::Once(op, k) => arm(op, k),
            Fault::Full(k) => arm_full(k),
        };
        let answers = batch(&engine, &state, &requests, arm, |_, _| {});
        let full = matches!(fault, Fault::Full(_));
        if full {
            // While the disk is full the batch stays undecided: every transaction is refused.
            if answers.iter().any(Result::is_err) {
                let refused = engine.outcome(requests[0].0.0, requests[0].0.1);
                assert!(matches!(refused, Err(EngineError::StoreUnavailable(_))), "{context}: {refused:?}");
            }
        }
        let crash_at_fault = crash_copy(&state);
        let injected = disarm();
        no_fault_hook();
        let at = (*seen.lock().unwrap()).unwrap_or_default();
        assert!(injected, "{context}: the fault was injected");
        for answer in &answers {
            assert!(
                matches!(
                    answer,
                    Ok(()) | Err(EngineError::OutcomeUnknown(_) | EngineError::StoreUnavailable(_))
                ),
                "{context}: {answer:?}"
            );
        }
        if !at.whole() {
            continue; // split: run again for one batch of every commit
        }
        alike(&answers, &context);
        // Decided by the next transaction; a crash then agrees.
        let length = engine.snapshot().unwrap().journal.len();
        assert!(length == 0 || length == N, "{context}: {length} of {N} commits of one batch applied");
        let applied = length == N;
        let crash_after = crash_copy(&state);
        let crashed_journal = |d: &[String]| d.iter().filter(|l| l.starts_with("record:")).count();
        assert_eq!(crashed_journal(&crash_after), length, "{context}: a crash after the decision disagrees");
        let at_fault = crashed_journal(&crash_at_fault);
        assert!(at_fault == 0 || at_fault == N, "{context}: a crash at the fault holds {at_fault} of {N}");
        if answers[0].is_ok() {
            assert_eq!(at_fault, N, "{context}: answered Ok, a crash then loses it");
        }
        let answers: Vec<_> = answers.into_iter().map(Some).collect();
        outcomes_agree(&engine, &requests, &answers, applied, &context);
        return applied;
    }
    panic!("{fault:?}: no try made one batch of every commit");
}

/// The calls of `op` a batch of every commit makes, from the lock's release on (a free run).
fn batch_calls(op: Op) -> u64 {
    for _ in 0..TRIES {
        let dir = tempfile::tempdir().unwrap();
        let state = prepare(dir.path());
        let engine = open(&state);
        let requests = requests(&engine);
        let base = engine.store().group_commits();
        let answers = batch(&engine, &state, &requests, reset_calls, |_, _| {});
        let count = calls(op);
        assert!(answers.iter().all(Result::is_ok), "the free run: {answers:?}");
        let (transactions, commits) = engine.store().group_commits();
        if (transactions - base.0, commits - base.1) == (N as u64, 1) {
            return count;
        }
    }
    panic!("no try made one batch of every commit");
}

/// Each `write` and each `sync` of the batch's `COMMIT` fails once (the last call first).
#[test]
fn a_batch_under_each_failed_write_and_sync() {
    let _serial = serial();
    register();
    for op in [Op::Write, Op::Sync] {
        let count = batch_calls(op);
        let (mut applied, mut absent) = (0, 0);
        for k in (1..=count).rev() {
            if faulted(Fault::Once(op, k)) {
                applied += 1;
            } else {
                absent += 1;
            }
        }
        eprintln!("{op:?} failed once, at each of {count}: applied {applied}, absent {absent}");
        assert!(absent > 0, "{op:?}: a failed call of the COMMIT leaves the batch absent");
    }
}

/// The disk is full from each `write` of the batch's `COMMIT` on, until freed (the last first).
#[test]
fn a_batch_on_a_full_disk() {
    let _serial = serial();
    register();
    let count = batch_calls(Op::Write);
    let (mut applied, mut absent) = (0, 0);
    for k in (1..=count).rev() {
        if faulted(Fault::Full(k)) {
            applied += 1;
        } else {
            absent += 1;
        }
    }
    eprintln!("full from each of {count} writes: applied {applied}, absent {absent}");
    assert!(absent > 0, "a full disk at the COMMIT leaves the batch absent");
}
