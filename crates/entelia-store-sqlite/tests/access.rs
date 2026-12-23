//! The rows that decide access (`store-sqlite.md` §4.9): the Worker credentials (token digest,
//! classes, disabled or not), the held rights (Worker, credential, lease) and the exposures. Damage to
//! one, a row that is missing, and an older row put back must never authenticate or authorize
//! anyone: an Engine that meets one answers `Corrupt` and changes nothing, and the store no longer
//! opens. Also the executors' offer classes, by which a scoped credential acquires.
//!
//! An older row is the very row an earlier state of the store had, with its own valid digest: it is
//! copied from a copy of the store taken before the change it takes back.

use std::path::{Path, PathBuf};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, Activation, CommitRequest, Engine, EngineConfig, EngineError, InitialConfig,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Classifier, Fifo};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_store_sqlite::SqliteStore;
use rusqlite::{Connection, OpenFlags};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

/// The class of an executor is its first message, as text.
const FIRST: Classifier = Classifier {
    id: "first-message",
    classify: |p: &Payload| p.iter().next().map(|(m, _)| String::from_utf8_lossy(m).into_owned()),
};

const CONFIG: EngineConfig = EngineConfig { checkpoint_interval_records: 0, classifier: FIRST };

const TOKEN_A: [u8; 32] = [1; 32];
const TOKEN_B: [u8; 32] = [2; 32];

fn open<'a>(path: &Path, clock: &'a ManualClock, notifier: &'a RecordingNotifier) -> TestEngine<'a> {
    Engine::open_with(SqliteStore::open(path).unwrap(), clock, notifier, Fifo, CONFIG).unwrap()
}

fn acquire(e: &TestEngine<'_>, credential: &str, k: u64) -> Result<Activation, EngineError> {
    let classes = (credential == "a").then(|| vec!["t".to_string()]);
    let request = AcquireRequest {
        worker: credential.into(),
        executor: Some(Identity::Gen(k)),
        lease_ms: Some(60_000),
        classes,
    };
    e.acquire_as(Some(credential), &request).map(|a| a.expect("named"))
}

fn commit(e: &TestEngine<'_>, credential: &str, a: &Activation, n: u64) -> Result<u64, EngineError> {
    let request = CommitRequest {
        executor: a.executor,
        worker: credential.into(),
        x: a.x,
        n,
        steps: vec![LocalStep::Comp { data: a.view.data.clone() }],
        inputs: vec![],
    };
    e.commit_as(Some(credential), &request).map(|r| r.record)
}

/// Executors 0–2 of class `t` and 3 of class `s`, `gen:2` exposed as `u`; the credentials `a`
/// (class `t` only) and `b` (every class); `gen:0` held under `a`, `gen:1` under `b`.
fn prepare(dir: &Path) -> (PathBuf, Activation, Activation) {
    let path = dir.join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let m0 = InitialConfig {
        executors: (0..4)
            .map(|k| (k, Payload::single(if k == 3 { b"s".to_vec() } else { b"t".to_vec() })))
            .collect(),
        channels: vec![],
        exposure: vec![("u".into(), 2)],
    };
    TestEngine::init(&SqliteStore::create(&path).unwrap(), &Fifo, &&clock, &m0).unwrap();
    let e = open(&path, &clock, &notifier);
    e.add_credential("a", &TOKEN_A, Some(&["t".to_string()])).unwrap();
    e.add_credential("b", &TOKEN_B, None).unwrap();
    let (a, b) = (acquire(&e, "a", 0).unwrap(), acquire(&e, "b", 1).unwrap());
    (path, a, b)
}

/// The store as it is now, whole, in a file of its own: where older rows are taken from.
fn keep(path: &Path) -> PathBuf {
    let old = path.with_file_name("old.db");
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    c.execute("VACUUM INTO ?1", [old.to_str().unwrap()]).unwrap();
    old
}

/// Runs `sql` on the store, `old` being the store kept by [`keep`]; with foreign keys off, as damage
/// knows none.
fn damage(path: &Path, sql: &str) {
    let c = Connection::open(path).unwrap();
    let old = path.with_file_name("old.db");
    c.execute("ATTACH ?1 AS old", [old.to_str().unwrap()]).unwrap();
    c.execute_batch(&format!("PRAGMA foreign_keys = OFF; {sql}")).unwrap();
}

/// The rows of `table` that `which` selects as they were in the kept store.
fn put_back(table: &str, which: &str) -> String {
    format!(
        "DELETE FROM main.\"{table}\" WHERE {which}; INSERT INTO main.\"{table}\" SELECT * FROM old.\"{table}\" WHERE {which};"
    )
}

fn dump(path: &Path) -> Vec<String> {
    let c = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    let mut out = vec![];
    for table in [
        "meta",
        "access",
        "worker_credential",
        "worker_credential_class",
        "right",
        "exposure",
        "executor",
        "record",
    ] {
        let mut q = c.prepare(&format!("SELECT * FROM \"{table}\"")).unwrap();
        let columns = q.column_count();
        let rows = q.query_map([], |r| {
            Ok((0..columns).map(|i| format!("{:?}", r.get_ref(i).unwrap())).collect::<Vec<_>>().join(", "))
        });
        out.extend(rows.unwrap().map(|r| format!("{table}: {}", r.unwrap())));
    }
    out
}

/// What `SqliteStore::open` says of the store.
fn opens(path: &Path) -> Result<(), String> {
    SqliteStore::open(path).map(drop).map_err(|e| e.0)
}

type Attempt =
    (&'static str, Box<dyn Fn(&TestEngine<'_>, &Activation, &Activation) -> Result<String, EngineError>>);

/// Runs `sql` on a store that an Engine has open, and that has already used its rows. Then `attempts`,
/// each on its own copy of the open store's state, answer `Corrupt` with `says` and change nothing,
/// and the store does not open, for `refused`.
fn detected(
    name: &str,
    before: &dyn Fn(&TestEngine<'_>, &Activation, &Activation),
    sql: &str,
    attempts: &[Attempt],
    says: &str,
    refused: &str,
) {
    let dir = tempfile::tempdir().unwrap();
    let (path, a, b) = prepare(dir.path());
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let e = open(&path, &clock, &notifier);
    keep(&path);
    before(&e, &a, &b);
    // what this process remembers of the tables (§4.9) is of the state before the damage
    e.credentials().unwrap();
    e.exposures().unwrap();
    damage(&path, sql);
    let damaged = dump(&path);
    for (what, attempt) in attempts {
        match attempt(&e, &a, &b) {
            Err(EngineError::Corrupt(m)) => assert!(m.contains(says), "{name}, {what}: {m}"),
            other => panic!("{name}, {what}: not Corrupt: {other:?}"),
        }
    }
    assert_eq!(dump(&path), damaged, "{name}: nothing was changed");
    let error = e.store().check_rows().expect_err(name).0;
    assert!(error.contains(refused), "{name}: check_rows: {error}");
    drop(e);
    let error = opens(&path).expect_err(name);
    assert!(error.contains(refused), "{name}: open: {error}");
}

fn none(_: &TestEngine<'_>, _: &Activation, _: &Activation) {}

fn acquires(credential: &'static str, k: u64) -> Attempt {
    ("acquire", Box::new(move |e, _, _| acquire(e, credential, k).map(|a| format!("{a:?}"))))
}

/// `a` (or `b`) commits on the right it was prepared with.
fn commits(credential: &'static str) -> Attempt {
    (
        "commit",
        Box::new(move |e, a, b| {
            let right = if credential == "a" { a } else { b };
            commit(e, credential, right, right.n).map(|r| r.to_string())
        }),
    )
}

fn authenticates(token: [u8; 32]) -> Attempt {
    ("authenticate", Box::new(move |e, _, _| e.credential_for_token(&token).map(|c| format!("{c:?}"))))
}

fn lists() -> Attempt {
    ("list", Box::new(|e, _, _| e.credentials().map(|c| format!("{c:?}"))))
}

fn submits(alias: &'static str) -> Attempt {
    ("submit", Box::new(move |e, _, _| e.submit_input(alias, b"in", None).map(|id| id.to_string())))
}

#[test]
fn a_damaged_credential_authenticates_and_authorizes_no_one() {
    const SAYS: &str = "differs from its digest";
    let all = || [acquires("a", 2), commits("a"), authenticates(TOKEN_A), lists()];
    let column = |set: &str| format!("UPDATE worker_credential SET {set} WHERE name = 'a'");
    for (name, sql) in [
        ("its classes not limited", column("scoped = 0")),
        ("its time", column("added = added + 1")),
        ("disabled", column("disabled = 7")),
        ("its digest", column("digest = x'00'")),
        ("a class more", "INSERT INTO worker_credential_class VALUES ('a', 's')".into()),
        ("another class", "UPDATE worker_credential_class SET class = 's' WHERE name = 'a'".into()),
        ("no class", "DELETE FROM worker_credential_class WHERE name = 'a'".into()),
    ] {
        detected(name, &none, &sql, &all(), SAYS, SAYS);
    }
    // another token: the one it has now is refused as well
    let token = format!("x'{}'", "09".repeat(32));
    let attempts = [acquires("a", 2), commits("a"), authenticates([9; 32]), lists()];
    detected("its token", &none, &column(&format!("token_sha256 = {token}")), &attempts, SAYS, SAYS);
    // a disabled one enabled again
    let disable = |e: &TestEngine<'_>, _: &Activation, _: &Activation| {
        e.disable_credential("a").unwrap();
    };
    detected("enabled again", &disable, &column("disabled = NULL"), &all(), SAYS, SAYS);
    // a name changed: it is missing under its own, and damaged under the other
    let sql = "UPDATE worker_credential SET name = 'c' WHERE name = 'a'; UPDATE worker_credential_class SET name = 'c'";
    detected("its name", &none, sql, &[acquires("c", 2), authenticates(TOKEN_A), lists()], SAYS, SAYS);
    detected("its name", &none, sql, &[acquires("a", 2), commits("a")], "a row is missing", SAYS);
}

/// The old row of a disabled credential, put back as it was: it would be enabled again.
#[test]
fn an_older_credential_put_back_is_not_enabled_again() {
    let disable = |e: &TestEngine<'_>, _: &Activation, _: &Activation| {
        e.disable_credential("a").unwrap();
    };
    let attempts = [acquires("a", 2), commits("a"), authenticates(TOKEN_A), lists()];
    let row = put_back("worker_credential", "name = 'a'");
    let says = "is not the last written";
    detected("the row", &disable, &row, &attempts, says, says);
    // with the right it had, and that right's mark at its executor
    let right = put_back("right", "cre LIKE '0:%0'") + &put_back("executor", "cre LIKE '0:%0'");
    detected("the row and its right", &disable, &(row.clone() + &right), &attempts, says, says);
    // with the `access` row, after any transition since
    let then = |e: &TestEngine<'_>, a: &Activation, b: &Activation| {
        disable(e, a, b);
        commit(e, "b", b, 0).unwrap();
    };
    let says = "is not of the meta row's journal position";
    let sql = row + &right + &put_back("access", "id = 1");
    detected("with the access row", &then, &sql, &attempts, says, says);
}

/// A deleted row of a disabled credential: its name and its token would be free, and the server's
/// initial set, or an administrator, would add it again, enabled.
#[test]
fn a_missing_credential_is_not_added_again() {
    let disable = |e: &TestEngine<'_>, _: &Activation, _: &Activation| {
        e.disable_credential("a").unwrap();
    };
    let classes = || Some(vec!["t".to_string()]);
    let adds = |name: &'static str, token: [u8; 32]| -> Attempt {
        (
            "add",
            Box::new(move |e, _, _| {
                e.add_credential(name, &token, classes().as_deref()).map(|c| format!("{c:?}"))
            }),
        )
    };
    let attempts = [
        adds("a", TOKEN_A),
        adds("a", [9; 32]),
        adds("c", TOKEN_A),
        acquires("a", 2),
        authenticates(TOKEN_A),
        lists(),
    ];
    let sql = "DELETE FROM worker_credential_class WHERE name = 'a'; DELETE FROM worker_credential WHERE name = 'a'";
    detected("deleted", &disable, sql, &attempts, "a row is missing", "not the 2 the access row records");
    // and a row that was never added
    let sql = "INSERT INTO worker_credential SELECT 'c', zeroblob(32), scoped, added, disabled, digest FROM worker_credential WHERE name = 'b'";
    detected(
        "made up",
        &none,
        sql,
        &[acquires("c", 2), authenticates([0; 32]), lists()],
        "differs from its digest",
        "differs from its digest",
    );
}

#[test]
fn a_damaged_right_authorizes_no_one() {
    const SAYS: &str = "differs from its digest";
    for (name, set) in [
        ("another credential's", "credential = 'b', worker = 'b'"),
        ("the unrestricted token's", "credential = NULL"),
        ("its lease", "lease_expires = lease_expires + 1"),
        ("no lease", "lease_expires = NULL"),
        ("its identity", "x = 77"),
        ("its commits", "n = 5"),
        ("its view", "view = x'00'"),
        ("its observation", "observed_at = observed_at + 1"),
    ] {
        let sql = format!(r#"UPDATE "right" SET {set} WHERE credential = 'a'"#);
        let on_the_right: Attempt = (
            "commit",
            Box::new(|e, a, _| {
                // as the Worker, under the credential and on the identity the damaged row names
                let row = Connection::open(e.store().path().unwrap()).unwrap();
                let query = r#"SELECT worker, credential, x, n FROM "right" WHERE cre LIKE '0:%0'"#;
                let (worker, credential, x, n): (String, Option<String>, u64, u64) = row
                    .query_row(query, [], |r| {
                        Ok((r.get(0)?, r.get(1)?, r.get::<_, i64>(2)? as u64, r.get::<_, i64>(3)? as u64))
                    })
                    .unwrap();
                let request =
                    CommitRequest { executor: a.executor, worker, x, n, steps: vec![], inputs: vec![] };
                e.commit_as(credential.as_deref(), &request).map(|r| format!("{r:?}"))
            }),
        );
        let rights: Attempt = ("rights", Box::new(|e, _, _| e.rights().map(|r| format!("{r:?}"))));
        detected(name, &none, &sql, &[on_the_right, rights], SAYS, SAYS);
    }
}

/// A right that was taken away, put back: revoked, or released and acquired by another since. Its
/// old holder, whose credential is enabled, would commit under it, on a view of a past state.
#[test]
fn an_older_right_put_back_is_not_held_again() {
    let revoke = |e: &TestEngine<'_>, a: &Activation, _: &Activation| {
        e.revoke(&a.executor).unwrap();
    };
    let row = put_back("right", "cre LIKE '0:%0'");
    let says = "is not the last written";
    detected("revoked", &revoke, &row, &[commits("a"), acquires("a", 0)], says, says);
    let passed_on = |e: &TestEngine<'_>, a: &Activation, b: &Activation| {
        revoke(e, a, b);
        acquire(e, "b", 0).unwrap();
    };
    detected("another's", &passed_on, &row, &[commits("a"), acquires("a", 0)], says, says);
    // put back with its executor's row, which agrees with it: the store no longer opens
    let sql = row.clone() + &put_back("executor", "cre LIKE '0:%0'");
    let refused = "rights: 2 rows, not the 1 the access row records";
    detected("with its executor", &revoke, &sql, &[], "", refused);
    // and with the `access` row: it is of an earlier journal position
    let then = |e: &TestEngine<'_>, a: &Activation, b: &Activation| {
        revoke(e, a, b);
        commit(e, "b", b, 0).unwrap();
    };
    let sql = sql + &put_back("access", "id = 1");
    let refused = "is not of the meta row's journal position";
    detected("with the access row", &then, &sql, &[acquires("a", 2)], refused, refused);
    // an older row of a right still held: its commits taken back
    let committed = |e: &TestEngine<'_>, a: &Activation, _: &Activation| {
        commit(e, "a", a, 0).unwrap();
    };
    detected("before its commit", &committed, &row, &[commits("a")], says, says);
}

/// A deleted right: its executor would be free while its holder works on it.
#[test]
fn a_missing_right_does_not_free_its_executor() {
    let sql = r#"DELETE FROM "right" WHERE credential = 'a'"#;
    detected(
        "deleted",
        &none,
        sql,
        &[acquires("b", 0), commits("a")],
        "the right of 0:00000000000000000000 is missing",
        "rights: 1 rows, not the 2",
    );
}

/// An executor's record of its right is checked by `check_rows` (`entelia-server verify`) both ways.
#[test]
fn an_executor_that_disagrees_with_the_rights_is_reported() {
    for sql in [
        "UPDATE executor SET has_right = 0 WHERE cre LIKE '0:%0'",
        "UPDATE executor SET has_right = 1 WHERE cre LIKE '0:%2'",
        "UPDATE executor SET right_digest = randomblob(32) WHERE cre LIKE '0:%2'",
    ] {
        let dir = tempfile::tempdir().unwrap();
        let (path, ..) = prepare(dir.path());
        keep(&path);
        damage(&path, sql);
        let error = SqliteStore::open(&path).unwrap().check_rows().expect_err(sql).0;
        assert!(error.contains("executors disagree with the rights held"), "{sql}: {error}");
    }
}

#[test]
fn a_damaged_missing_or_older_exposure_reaches_no_executor() {
    let exposures = || -> Attempt { ("list", Box::new(|e, _, _| e.exposures().map(|x| format!("{x:?}")))) };
    let digest = "differs from its digest";
    let to_1 = "UPDATE exposure SET cre = '0:00000000000000000001'";
    detected("another executor", &none, to_1, &[submits("u"), exposures()], digest, digest);
    detected(
        "another alias",
        &none,
        "UPDATE exposure SET alias = 'v'",
        &[submits("v"), exposures()],
        digest,
        digest,
    );
    detected(
        "another alias",
        &none,
        "UPDATE exposure SET alias = 'v'",
        &[submits("u")],
        "a row is missing",
        digest,
    );
    let binds = |alias: &'static str, k: u64| -> Attempt {
        (
            "bind",
            Box::new(move |e, _, _| e.set_exposure(alias, Some(&Identity::Gen(k))).map(|()| String::new())),
        )
    };
    // unbound, then put back
    let unbind = |e: &TestEngine<'_>, _: &Activation, _: &Activation| e.set_exposure("u", None).unwrap();
    let back = put_back("exposure", "alias = 'u'");
    detected(
        "put back",
        &unbind,
        &back,
        &[submits("u"), exposures()],
        "is not the last written",
        "exposures: 1 rows, not the 0",
    );
    // bound to another executor, then put back
    let rebind = |e: &TestEngine<'_>, _: &Activation, _: &Activation| {
        e.set_exposure("u", Some(&Identity::Gen(3))).unwrap();
    };
    let last = "is not the last written";
    // also when its executor is bound: not answered from that row, nor written over it
    let attempts = [submits("u"), exposures(), binds("v", 2), binds("u", 2)];
    detected("as it was", &rebind, &back, &attempts, last, last);
    // deleted: the alias, or its executor, would be free for another
    let missing = "a row is missing";
    let attempts = [submits("u"), binds("v", 2), exposures()];
    detected("deleted", &none, "DELETE FROM exposure", &attempts, missing, "exposures: 0 rows, not the 1");
}

/// The `access` row itself: damaged, missing, or older than the tables.
#[test]
fn a_damaged_missing_or_older_access_row_lets_no_one_in() {
    let attempts = || [acquires("b", 2), commits("b"), authenticates(TOKEN_B), submits("u")];
    for set in [
        "generation = generation + 1",
        "journal_length = journal_length + 1",
        "next_right = next_right + 1",
        "credentials = credentials - 1",
        "credential_sum = zeroblob(32)",
        "exposures = 0",
        "exposure_sum = zeroblob(32)",
        "rights = rights + 1",
        "right_sum = zeroblob(32)",
        "digest = zeroblob(32)",
    ] {
        let says = "the access row differs from its digest";
        detected(set, &none, &format!("UPDATE access SET {set}"), &attempts(), says, says);
    }
    let missing = "the access row is missing";
    detected("deleted", &none, "DELETE FROM access", &attempts(), missing, missing);
    let disable = |e: &TestEngine<'_>, _: &Activation, _: &Activation| {
        e.disable_credential("a").unwrap();
    };
    let older = put_back("access", "id = 1");
    let says = "is not the last written";
    let attempts = [acquires("a", 2), commits("a"), authenticates(TOKEN_A), lists()];
    detected("older", &disable, &older, &attempts, says, says);

    // `b`, whose row is the last written, goes on until someone meets the difference; its transition
    // moves the older row to the new position, and `a` is let in no more than before.
    let dir = tempfile::tempdir().unwrap();
    let (path, ..) = prepare(dir.path());
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let e = open(&path, &clock, &notifier);
    keep(&path);
    e.disable_credential("a").unwrap();
    damage(&path, &older);
    acquire(&e, "b", 2).unwrap();
    for result in [acquire(&e, "a", 0).map(drop), e.credential_for_token(&TOKEN_A).map(drop)] {
        assert!(matches!(&result, Err(EngineError::Corrupt(m)) if m.contains(says)), "{result:?}");
    }
    drop(e);
    assert!(opens(&path).unwrap_err().contains(says));
}

/// The limit (§4.9): a disable undone whole, every row it wrote as it was, and no transition since, is
/// the store as it was before it, as an older backup is. Nothing in the store tells them apart; the
/// recovery step of engine.md §18 is for that. Pinned, so that this test changes with it.
#[test]
fn a_whole_transaction_undone_is_the_store_before_it() {
    let dir = tempfile::tempdir().unwrap();
    let (path, ..) = prepare(dir.path());
    let before = dump(&path);
    keep(&path);
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    open(&path, &clock, &notifier).disable_credential("a").unwrap();
    assert_ne!(dump(&path), before);
    let tables = ["worker_credential", "right", "executor", "meta", "access"];
    damage(&path, &tables.map(|t| put_back(t, "true")).concat());
    assert_eq!(dump(&path), before);
    assert_eq!(opens(&path), Ok(()));
}

/// A scoped credential acquires by the executor's stored class: one that is not its data's is
/// `Corrupt`, offered or named, and `verify` reports it.
#[test]
fn a_damaged_class_does_not_widen_a_credentials_scope() {
    let dir = tempfile::tempdir().unwrap();
    let (path, ..) = prepare(dir.path());
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let e = open(&path, &clock, &notifier);
    keep(&path);
    assert_eq!(e.offer_class(&Identity::Gen(3)).unwrap().as_deref(), Some("s"));
    damage(
        &path,
        "UPDATE executor SET class = 't' WHERE cre LIKE '0:%3'; UPDATE executor SET executable = 0 WHERE cre LIKE '0:%2'",
    );
    let corrupt = |r: Result<String, EngineError>| match r {
        Err(EngineError::Corrupt(m)) => assert!(m.contains("is not its data's"), "{m}"),
        other => panic!("not Corrupt: {other:?}"),
    };
    let offered = AcquireRequest {
        worker: "a".into(),
        executor: None,
        lease_ms: Some(1000),
        classes: Some(vec!["t".into()]),
    };
    corrupt(e.acquire_as(Some("a"), &offered).map(|a| format!("{a:?}")));
    corrupt(acquire(&e, "a", 3).map(|a| format!("{a:?}")));
    corrupt(e.offer_class(&Identity::Gen(3)).map(|c| format!("{c:?}")));
    damage(&path, "UPDATE executor SET executable = 1 WHERE cre LIKE '0:%2'");
    match e.verify() {
        Err(EngineError::VerifyFailed(m)) => assert!(m.contains("is not its data's"), "{m}"),
        other => panic!("{other:?}"),
    }
}

/// What is remembered of the tables (§4.9) never stands for another state of them: two stores with
/// the same names and tokens, one disabled, used in turn; and a change by another Engine.
#[test]
fn what_is_remembered_never_stands_for_another_state() {
    let (one, two) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let (p1, a1, _) = prepare(one.path());
    let (p2, a2, _) = prepare(two.path());
    let (e1, other, e2) =
        (open(&p1, &clock, &notifier), open(&p1, &clock, &notifier), open(&p2, &clock, &notifier));
    commit(&e1, "a", &a1, 0).unwrap();
    commit(&e2, "a", &a2, 0).unwrap();
    other.disable_credential("a").unwrap();
    for _ in 0..3 {
        let disabled = EngineError::CredentialDisabled { credential: "a".into() };
        assert_eq!(commit(&e1, "a", &a1, 1).unwrap_err(), disabled);
        assert_eq!(acquire(&e1, "a", 2).unwrap_err(), disabled);
        assert!(e1.credential_for_token(&TOKEN_A).unwrap().unwrap().disabled.is_some());
        assert!(e2.credential_for_token(&TOKEN_A).unwrap().unwrap().disabled.is_none());
    }
    commit(&e2, "a", &a2, 1).unwrap();
    for e in [&e1, &other, &e2] {
        e.verify().unwrap();
        e.store().check_rows().unwrap();
    }
}
