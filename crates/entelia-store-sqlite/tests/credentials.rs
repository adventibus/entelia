//! Worker credentials held in the store (engine.md §18; E-10): added once per name and per token,
//! ever; disabled permanently, atomically with the revocation of their rights; checked in the
//! transaction of every Worker operation; used only by the credential a right was acquired under;
//! shared by every Engine on the store, kept across restarts, untouched by a restore, and disabled
//! all at once by the recovery step after a store is replaced by a backup. A store written by the
//! build before E-10 (schema 7) upgrades.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, Activation, CommitRequest, Engine, EngineError, HeartbeatRequest, InitialConfig,
    OutputRequest, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{ReadTx, Store};
use entelia_engine::{Identity, Payload};
use entelia_store_sqlite::SqliteStore;

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const EXECUTORS: u64 = 8;
/// Rounds of the race test, each on executors of its own (an empty commit leaves its executor not
/// executable).
const ROUNDS: u64 = 30;

fn digest(seed: u8) -> Vec<u8> {
    vec![seed; 32]
}

fn classes(c: &[&str]) -> Vec<String> {
    c.iter().map(|s| s.to_string()).collect()
}

fn create(dir: &Path, clock: &ManualClock) -> PathBuf {
    create_with(dir, clock, EXECUTORS)
}

fn create_with(dir: &Path, clock: &ManualClock, executors: u64) -> PathBuf {
    let path = dir.join("state.db");
    let store = SqliteStore::create(&path).unwrap();
    let m0 = InitialConfig {
        executors: (0..executors).map(|k| (k, Payload::single(format!("e{k}").into_bytes()))).collect(),
        channels: vec![],
        exposure: vec![],
    };
    TestEngine::init(&store, &Fifo, &clock, &m0).unwrap();
    path
}

fn open<'a>(path: &Path, clock: &'a ManualClock, notifier: &'a RecordingNotifier) -> TestEngine<'a> {
    Engine::open(SqliteStore::open(path).unwrap(), clock, notifier, Fifo).unwrap()
}

fn acquire(e: &TestEngine<'_>, credential: Option<&str>, k: u64) -> Result<Activation, EngineError> {
    let request = AcquireRequest {
        worker: "w".into(),
        executor: Some(Identity::Gen(k)),
        lease_ms: Some(60_000),
        classes: None,
    };
    e.acquire_as(credential, &request).map(|a| a.expect("named"))
}

fn commit(e: &TestEngine<'_>, credential: Option<&str>, a: &Activation, n: u64) -> Result<u64, EngineError> {
    let request =
        CommitRequest { executor: a.executor, worker: "w".into(), x: a.x, n, steps: vec![], inputs: vec![] };
    e.commit_as(credential, &request).map(|r| r.record)
}

fn release(e: &TestEngine<'_>, credential: Option<&str>, a: &Activation) -> Result<(), EngineError> {
    let request = ReleaseRequest { executor: a.executor, worker: "w".into(), x: a.x, retry_after_ms: None };
    e.release_as(credential, &request)
}

fn renew(e: &TestEngine<'_>, credential: Option<&str>, a: &Activation) -> Result<bool, EngineError> {
    let request = HeartbeatRequest { worker: "w".into(), rights: vec![(a.executor, a.x)], lease_ms: 60_000 };
    e.heartbeat_as(credential, &request).map(|r| r.ended.is_empty())
}

fn output(e: &TestEngine<'_>, credential: Option<&str>, a: &Activation) -> Result<bool, EngineError> {
    let request =
        OutputRequest { executor: a.executor, worker: "w".into(), x: a.x, key: "k".into(), body: vec![1] };
    e.post_output_as(credential, &request)
}

fn disabled(name: &str) -> EngineError {
    EngineError::CredentialDisabled { credential: name.into() }
}

/// Every Worker operation under `credential` on the right `a`, each refused as `expected`.
fn refused_everywhere(e: &TestEngine<'_>, credential: Option<&str>, a: &Activation, expected: &EngineError) {
    let length = e.position().unwrap().1;
    assert_eq!(commit(e, credential, a, a.n).unwrap_err(), *expected, "commit");
    assert_eq!(release(e, credential, a).unwrap_err(), *expected, "release");
    assert_eq!(renew(e, credential, a).unwrap_err(), *expected, "renew");
    assert_eq!(e.pending_inputs_as(credential, &a.executor, "w", a.x).unwrap_err(), *expected, "inputs");
    assert_eq!(output(e, credential, a).unwrap_err(), *expected, "output");
    assert_eq!(e.position().unwrap().1, length, "nothing was committed");
}

#[test]
fn add_list_disable_and_neither_a_name_nor_a_token_is_used_twice() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(100), RecordingNotifier::default());
    let e = open(&create(dir.path(), &clock), &clock, &notifier);
    // classes are a set
    let added = e.add_credential("a", &digest(1), Some(&classes(&["t2", "t1", "t2"]))).unwrap();
    assert!(added.created);
    assert_eq!(added.credential.classes, Some(classes(&["t1", "t2"])));
    assert_eq!((added.credential.added, added.credential.disabled), (100, None));
    // the same request again answers the existing credential
    let again = e.add_credential("a", &digest(1), Some(&classes(&["t1", "t2"]))).unwrap();
    assert_eq!((again.created, again.credential.clone()), (false, added.credential.clone()));
    // the name with another token or other classes, or the token under another name: exists
    for (name, d, c) in [("a", 2, Some(classes(&["t1", "t2"]))), ("a", 1, None), ("b", 1, None)] {
        assert_eq!(
            e.add_credential(name, &digest(d), c.as_deref()).unwrap_err(),
            EngineError::CredentialExists
        );
    }
    e.add_credential("b", &digest(2), None).unwrap();
    // forms
    for (name, d) in [("", digest(3)), ("x/y", digest(3)), (&"n".repeat(65), digest(3)), ("c", vec![3; 31])] {
        assert!(
            matches!(e.add_credential(name, &d, None), Err(EngineError::InvalidCredential(_))),
            "{name:?}"
        );
    }
    assert!(matches!(e.add_credential("c", &digest(3), Some(&[])), Err(EngineError::InvalidCredential(_))));
    // disabled, permanently; a repeat changes nothing
    clock.set(200);
    let done = e.disable_credential("a").unwrap();
    assert_eq!(done.credential.disabled, Some(200));
    clock.set(300);
    assert_eq!(e.disable_credential("a").unwrap().credential.disabled, Some(200));
    assert_eq!(e.disable_credential("zz").unwrap_err(), EngineError::UnknownCredential);
    // never enabled again, nor its token reused under another name (E10-07)
    let back = e.add_credential("a", &digest(1), Some(&classes(&["t1", "t2"]))).unwrap();
    assert_eq!((back.created, back.credential.disabled), (false, Some(200)));
    assert_eq!(e.add_credential("a2", &digest(1), None).unwrap_err(), EngineError::CredentialExists);
    assert_eq!(e.add_credential("a", &digest(9), None).unwrap_err(), EngineError::CredentialExists);
    // listed by name, with state and rights
    let x = acquire(&e, Some("b"), 0).unwrap();
    let listed = e.credentials().unwrap();
    let summary: Vec<_> = listed.iter().map(|c| (c.name.as_str(), c.disabled, c.rights.len())).collect();
    assert_eq!(summary, [("a", Some(200), 0), ("b", None, 1)]);
    assert_eq!(listed[1].rights[0].x, x.x);
    assert_eq!(listed[1].rights[0].credential.as_deref(), Some("b"));
    assert_eq!(e.credential_for_token(&digest(2)).unwrap().map(|c| c.name), Some("b".into()));
    assert_eq!(e.credential_for_token(&digest(7)).unwrap(), None);
}

/// E10-01: the disable and the revocation of every right under it are one transaction. A reader
/// running throughout never sees the credential disabled with a right still under it, nor a right
/// revoked with the credential enabled.
#[test]
fn disabling_and_revoking_are_one_transaction() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let path = create(dir.path(), &clock);
    let e = open(&path, &clock, &notifier);
    e.add_credential("other", &digest(200), None).unwrap();
    let theirs = acquire(&e, Some("other"), 7).unwrap();
    let mine = acquire(&e, None, 6).unwrap();
    for round in 0..20u8 {
        let name = format!("c{round}");
        e.add_credential(&name, &digest(round), None).unwrap();
        let held: Vec<_> = (0..3).map(|k| acquire(&e, Some(&name), k).unwrap()).collect();
        let stop = AtomicBool::new(false);
        let reader = SqliteStore::open(&path).unwrap();
        let done = std::thread::scope(|scope| {
            let watcher = scope.spawn(|| {
                let mut seen = 0;
                while !stop.load(Ordering::SeqCst) {
                    let (state, rights) = reader
                        .read(|tx| {
                            let c = tx.credential(&name)?.expect("added");
                            Ok::<_, entelia_engine::store::StoreFault>((
                                c.disabled.is_some(),
                                tx.rights_of_credential(&name)?.len(),
                            ))
                        })
                        .unwrap();
                    assert!(
                        matches!((state, rights), (false, 3) | (true, 0)),
                        "{state} with {rights} rights"
                    );
                    seen += 1;
                }
                seen
            });
            let done = e.disable_credential(&name).unwrap();
            stop.store(true, Ordering::SeqCst);
            assert!(watcher.join().unwrap() > 0);
            done
        });
        let mut revoked: Vec<_> = done.revoked.clone();
        revoked.sort();
        assert_eq!(revoked, held.iter().map(|a| (a.executor, a.x)).collect::<Vec<_>>());
        // the executors are free again; the other credential's right and the unrestricted
        // token's are untouched
        for a in &held {
            release(&e, None, &acquire(&e, None, a.executor_k()).unwrap()).unwrap();
        }
        assert!(renew(&e, Some("other"), &theirs).unwrap());
        assert!(renew(&e, None, &mine).unwrap());
    }
}

trait Gen {
    fn executor_k(&self) -> u64;
}

impl Gen for Activation {
    fn executor_k(&self) -> u64 {
        match self.executor {
            Identity::Gen(k) => k,
            _ => unreachable!(),
        }
    }
}

#[test]
fn a_disabled_credential_is_refused_by_every_worker_operation() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let e = open(&create(dir.path(), &clock), &clock, &notifier);
    e.add_credential("a", &digest(1), None).unwrap();
    let a = acquire(&e, Some("a"), 0).unwrap();
    commit(&e, Some("a"), &a, 0).unwrap();
    e.disable_credential("a").unwrap();
    assert_eq!(acquire(&e, Some("a"), 1).unwrap_err(), disabled("a"));
    let offered = AcquireRequest { worker: "w".into(), executor: None, lease_ms: Some(1000), classes: None };
    assert_eq!(e.acquire_as(Some("a"), &offered).unwrap_err(), disabled("a"));
    refused_everywhere(&e, Some("a"), &Activation { n: 1, ..a.clone() }, &disabled("a"));
    assert_eq!(e.rights_of_as(Some("a"), "w").unwrap_err(), disabled("a"));
    assert_eq!(e.outcome_as(Some("a"), a.x, 0).unwrap_err(), disabled("a"));
    // an unknown name is refused the same way
    assert_eq!(acquire(&e, Some("nobody"), 1).unwrap_err(), disabled("nobody"));
    // the unrestricted token is not affected
    let free = acquire(&e, None, 2).unwrap();
    commit(&e, None, &free, 0).unwrap();
}

/// E10-06: a right is used only under the credential it was acquired under.
#[test]
fn no_credential_uses_another_credentials_right() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let e = open(&create(dir.path(), &clock), &clock, &notifier);
    e.add_credential("a", &digest(1), None).unwrap();
    e.add_credential("b", &digest(2), None).unwrap();
    let of_a = acquire(&e, Some("a"), 0).unwrap();
    let of_token = acquire(&e, None, 1).unwrap();
    refused_everywhere(&e, Some("b"), &of_a, &EngineError::OtherCredential);
    refused_everywhere(&e, None, &of_a, &EngineError::OtherCredential);
    refused_everywhere(&e, Some("a"), &of_token, &EngineError::OtherCredential);
    // each with its own right, as before
    commit(&e, Some("a"), &of_a, 0).unwrap();
    commit(&e, None, &of_token, 0).unwrap();
    // disabling b leaves a's right
    e.disable_credential("b").unwrap();
    commit(&e, Some("a"), &of_a, 1).unwrap();
}

/// E10-02: commits, acquires and renewals racing a disable. Each either is serialized before the
/// disable (applied, and its right revoked by the disable) or after it (refused); never applied
/// after. Of three rounds, one is free: which comes first is up to the scheduler and to SQLite's
/// write lock. The other two are arranged, so that every run checks both orders: the disable
/// begins once a commit was applied, or the others begin once it has returned.
#[test]
fn commits_acquires_and_renewals_racing_a_disable() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let path = create_with(dir.path(), &clock, ROUNDS * EXECUTORS);
    let (e, other) = (open(&path, &clock, &notifier), open(&path, &clock, &notifier));
    let (mut before, mut after) = (0, 0);
    for round in 0..ROUNDS as u8 {
        let name = format!("c{round}");
        let base = u64::from(round) * EXECUTORS;
        e.add_credential(&name, &digest(round), None).unwrap();
        let committing = acquire(&e, Some(&name), base).unwrap();
        let renewing = acquire(&e, Some(&name), base + 1).unwrap();
        let (go, stop) = (AtomicBool::new(false), AtomicBool::new(false));
        let applied = AtomicBool::new(false); // a commit was answered
        let (commit_first, disable_first) = (round % 3 == 1, round % 3 == 2);
        // Where the commit is first, each racer has one success and then lets the disable come:
        // without a pause they could hold it back for long (§3.2, the write lock is not fair).
        let rest = || {
            while commit_first && !stop.load(Ordering::SeqCst) {
                std::thread::yield_now();
            }
        };
        // Each racer stops at its first refusal, or after one attempt begun once the disable has
        // returned: that attempt must be refused.
        let (commits, acquires, renewals, done) = std::thread::scope(|scope| {
            let commits = scope.spawn(|| {
                while !go.load(Ordering::SeqCst) {
                    std::hint::spin_loop();
                }
                let mut n = 0;
                loop {
                    let late = stop.load(Ordering::SeqCst);
                    match commit(&other, Some(&name), &committing, n) {
                        Ok(_) => {
                            assert!(!late, "a commit applied after the disable returned");
                            applied.store(true, Ordering::SeqCst);
                            rest();
                        }
                        Err(error) => return (n, error),
                    }
                    n += 1;
                }
            });
            let acquires = scope.spawn(|| {
                while !go.load(Ordering::SeqCst) {
                    std::hint::spin_loop();
                }
                let mut got = Vec::new();
                for k in base + 2..base + EXECUTORS {
                    let late = stop.load(Ordering::SeqCst);
                    match acquire(&other, Some(&name), k) {
                        Ok(a) => {
                            assert!(!late, "an acquire granted after the disable returned");
                            got.push((a.executor, a.x));
                            rest();
                        }
                        Err(error) => return (got, Some(error)),
                    }
                }
                (got, None)
            });
            let renewals = scope.spawn(|| {
                while !go.load(Ordering::SeqCst) {
                    std::hint::spin_loop();
                }
                let mut renewed = 0;
                loop {
                    let late = stop.load(Ordering::SeqCst);
                    match renew(&other, Some(&name), &renewing) {
                        Ok(true) => {
                            assert!(!late, "a renewal after the disable returned");
                            rest();
                        }
                        Ok(false) => return (renewed, None),
                        Err(error) => return (renewed, Some(error)),
                    }
                    renewed += 1;
                }
            });
            // also if the disable panics, so that no racer waits for ever
            struct Stop<'a>(&'a AtomicBool, &'a AtomicBool);
            impl Drop for Stop<'_> {
                fn drop(&mut self) {
                    self.0.store(true, Ordering::SeqCst);
                    self.1.store(true, Ordering::SeqCst);
                }
            }
            let guard = Stop(&stop, &go);
            if !disable_first {
                go.store(true, Ordering::SeqCst);
                std::thread::yield_now();
            }
            while commit_first && !applied.load(Ordering::SeqCst) && !commits.is_finished() {
                std::thread::yield_now();
            }
            let done = loop {
                match e.disable_credential(&name) {
                    Err(EngineError::StoreUnavailable(_)) => continue, // the racers hold the writer
                    other => break other.unwrap(),
                }
            };
            drop(guard); // what begins from here on must be refused
            (commits.join().unwrap(), acquires.join().unwrap(), renewals.join().unwrap(), done)
        });
        // commits: those applied form a prefix 0..n, all before the disable, which revoked the
        // right; the next was refused, and nothing was applied at n
        let (n, error) = commits;
        assert!(!commit_first || n > 0, "round {round}: a commit was applied before the disable");
        assert!(!disable_first || n == 0, "round {round}: none after it");
        assert_eq!(error, disabled(&name), "round {round}");
        assert!(done.revoked.contains(&(committing.executor, committing.x)));
        assert!(matches!(
            e.outcome(committing.x, n).unwrap(),
            entelia_engine::engine::Outcome::NotApplied { possible: false }
        ));
        for m in 0..n {
            assert!(matches!(
                e.outcome(committing.x, m).unwrap(),
                entelia_engine::engine::Outcome::Applied { .. }
            ));
        }
        // acquires: every right granted was held at the disable, so it revoked it
        let (got, error) = acquires;
        assert!(!disable_first || got.is_empty(), "round {round}: {got:?} acquired after the disable");
        for right in &got {
            assert!(done.revoked.contains(right), "round {round}: {right:?} acquired after the disable");
        }
        if let Some(error) = error {
            assert_eq!(error, disabled(&name));
        }
        // renewals: refused once the disable came; the renewed right was revoked by it
        let (_, error) = renewals;
        assert_eq!(error, Some(disabled(&name)));
        assert!(done.revoked.contains(&(renewing.executor, renewing.x)));
        assert!(e.credentials().unwrap().iter().all(|c| c.rights.is_empty()));
        if n > 0 {
            before += 1;
        } else {
            after += 1;
        }
    }
    // both orders happened, so both were checked
    assert!(before >= ROUNDS / 3, "no commit was applied before a disable ({after} rounds)");
    assert!(after >= ROUNDS / 3, "no commit was refused after a disable ({before} rounds)");
}

/// E10-03, E10-04: three Engines on one store see one table, and it survives their restart.
#[test]
fn three_engines_see_one_table_and_it_survives_a_restart() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let path = create(dir.path(), &clock);
    let engines: Vec<_> = (0..3).map(|_| open(&path, &clock, &notifier)).collect();
    engines[0].add_credential("a", &digest(1), None).unwrap();
    let a = acquire(&engines[1], Some("a"), 0).unwrap();
    commit(&engines[2], Some("a"), &a, 0).unwrap();
    assert_eq!(engines[2].add_credential("a", &digest(2), None).unwrap_err(), EngineError::CredentialExists);
    assert_eq!(engines[1].add_credential("z", &digest(1), None).unwrap_err(), EngineError::CredentialExists);
    let done = engines[2].disable_credential("a").unwrap();
    assert_eq!(done.revoked, [(a.executor, a.x)]);
    for e in &engines {
        assert_eq!(acquire(e, Some("a"), 1).unwrap_err(), disabled("a"));
        assert_eq!(commit(e, Some("a"), &a, 1).unwrap_err(), disabled("a"));
        assert!(e.credentials().unwrap()[0].disabled.is_some());
    }
    let before = engines[0].credentials().unwrap();
    drop(engines);
    let e = open(&path, &clock, &notifier);
    assert_eq!(e.credentials().unwrap(), before);
    assert_eq!(acquire(&e, Some("a"), 1).unwrap_err(), disabled("a"));
    assert_eq!(e.add_credential("a", &digest(1), None).unwrap().credential.disabled, before[0].disabled);
    e.verify().unwrap();
}

/// E10-05: a restore leaves the table as it was; it revives no credential and no right.
#[test]
fn a_restore_never_changes_the_credentials_or_revives_a_right() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let e = open(&create(dir.path(), &clock), &clock, &notifier);
    e.add_credential("a", &digest(1), None).unwrap();
    e.add_credential("b", &digest(2), None).unwrap();
    let of_a = acquire(&e, Some("a"), 0).unwrap();
    let of_b = acquire(&e, Some("b"), 1).unwrap();
    commit(&e, Some("a"), &of_a, 0).unwrap();
    commit(&e, Some("b"), &of_b, 0).unwrap();
    e.disable_credential("a").unwrap();
    let table: Vec<_> =
        e.credentials().unwrap().into_iter().map(|c| (c.name, c.token_sha256, c.disabled)).collect();
    for (prefix, k) in [(2, 2), (1, 3), (0, 4)] {
        e.restore(prefix).unwrap();
        let after: Vec<_> =
            e.credentials().unwrap().into_iter().map(|c| (c.name, c.token_sha256, c.disabled)).collect();
        assert_eq!(after, table, "restore to {prefix}");
        assert!(e.credentials().unwrap().iter().all(|c| c.rights.is_empty()), "a restore ends every right");
        assert_eq!(acquire(&e, Some("a"), 0).unwrap_err(), disabled("a"));
        // the enabled one works on, with fresh rights
        let fresh = acquire(&e, Some("b"), k).unwrap();
        assert_eq!(commit(&e, Some("b"), &of_b, 1).unwrap_err(), EngineError::StaleRight);
        release(&e, Some("b"), &fresh).unwrap();
    }
}

/// E10-10: a store replaced by an older backup has the credentials of the backup, so one disabled
/// after the backup is enabled there; the recovery step disables every credential, and only fresh
/// ones, under new names and tokens, act again.
#[test]
fn the_recovery_step_after_a_backup_disables_every_credential() {
    let dir = tempfile::tempdir().unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let path = create(dir.path(), &clock);
    let backup = dir.path().join("backup.db");
    {
        let e = open(&path, &clock, &notifier);
        e.add_credential("a", &digest(1), None).unwrap();
        e.add_credential("b", &digest(2), None).unwrap();
        acquire(&e, Some("a"), 0).unwrap();
        SqliteStore::backup(&path, &backup).unwrap();
        e.disable_credential("a").unwrap();
    }
    // disaster recovery: the backup replaces the store
    let e = open(&backup, &clock, &notifier);
    assert!(e.credentials().unwrap().iter().all(|c| c.disabled.is_none()), "as of the backup");
    let done = e.disable_all_credentials().unwrap();
    assert_eq!(done.disabled, ["a", "b"]);
    assert_eq!(done.revoked.len(), 1);
    assert_eq!(acquire(&e, Some("a"), 1).unwrap_err(), disabled("a"));
    assert_eq!(e.disable_all_credentials().unwrap(), Default::default(), "a repeat changes nothing");
    // fresh credentials only
    assert_eq!(e.add_credential("a2", &digest(1), None).unwrap_err(), EngineError::CredentialExists);
    assert!(e.add_credential("a", &digest(1), None).unwrap().credential.disabled.is_some());
    e.add_credential("c", &digest(3), None).unwrap();
    let c = acquire(&e, Some("c"), 1).unwrap();
    commit(&e, Some("c"), &c, 0).unwrap();
}

/// E10-09: a store written by the build before E-10 (schema 7; `fixtures/README.md`) upgrades: no
/// credential, its held right acquired under the unrestricted token, which goes on using it, and
/// no credential can.
#[test]
fn a_store_of_the_build_before_e10_upgrades() {
    const FIXTURE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/develop-v7.db");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    std::fs::copy(FIXTURE, &path).unwrap();
    let version = |path: &Path| -> i64 {
        rusqlite::Connection::open(path).unwrap().query_row("PRAGMA user_version", [], |r| r.get(0)).unwrap()
    };
    assert_eq!(version(&path), 7);
    // before the held right's lease ends (the fixture's server ran at this time)
    let clock = ManualClock::new(1_797_415_551_922 - 300_000);
    let notifier = RecordingNotifier::default();
    let e = open(&path, &clock, &notifier);
    assert_eq!(version(&path), 9);
    e.verify().unwrap();
    assert!(e.credentials().unwrap().is_empty());
    let rights = e.rights().unwrap();
    assert_eq!(rights.len(), 1);
    let (cre, x, n) = (rights[0].executor, rights[0].x, rights[0].n);
    assert_eq!((rights[0].worker.as_str(), rights[0].credential.clone()), ("old", None));
    e.add_credential("a", &digest(1), None).unwrap();
    let request =
        |n| CommitRequest { executor: cre, worker: "old".into(), x, n, steps: vec![], inputs: vec![] };
    assert_eq!(e.commit_as(Some("a"), &request(n)).unwrap_err(), EngineError::OtherCredential);
    let length = e.position().unwrap().1;
    assert_eq!(e.commit(&request(n)).unwrap().record, length + 1);
    let request = ReleaseRequest { executor: cre, worker: "old".into(), x, retry_after_ms: None };
    assert_eq!(e.release_as(Some("a"), &request).unwrap_err(), EngineError::OtherCredential);
    e.release(&request).unwrap();
    e.verify().unwrap();
}
