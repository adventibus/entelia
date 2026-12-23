//! Several Engines, one logical CEM (`engine.md` §10, `store-sqlite.md` §3.2): Engines, each on
//! its own `SqliteStore` over one file, serve one Worker's acquire, commit and release in turn,
//! while an administrator forgets, restores and checkpoints through them, archives, collects and
//! backs up, and replaces one Engine by another, so retention moves while rights are held and
//! commits run. One history results: fresh right identities, at most one
//! application per `(x, n)`, every applied commit at its own `(generation, record)`, every answer
//! consistent with the outcome any Engine reports, and `verify` passing in every Engine.

use std::collections::BTreeSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialConfig, Outcome, ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{ReadTx, Store};
use entelia_engine::{Identity, LocalStep, Payload};
use entelia_store_sqlite::SqliteStore;

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

const ENGINES: usize = 3;
const WORKERS: u64 = 6;
const ROUNDS: u64 = 80;
/// The most rounds a Worker runs while waiting for the keeper to have archived and collected a
/// segment, so that the test covers collection under load however the threads were scheduled.
const MAX_ROUNDS: u64 = 10 * ROUNDS;

fn p(key: &str) -> Payload {
    Payload::single(key.as_bytes().to_vec())
}

/// What a Worker saw: right identities acquired, and commits answered applied, as
/// `(x, n, generation, record)`.
#[derive(Default)]
struct Seen {
    rights: Vec<u64>,
    applied: Vec<(u64, u64, u64, u64)>,
}

/// Rounds of `gen:k` by its Worker; round `i` uses Engine `i`, `i + 1` and `i + 2` (mod) for its
/// acquire, commits and release. Restores end rights: `stale_right` and `not_executable` end a round.
fn worker(engines: &[TestEngine<'_>], k: u64, seen: &Mutex<Seen>, kept: &AtomicBool) {
    let name = format!("w{k}");
    for i in (0..MAX_ROUNDS).take_while(|&i| i < ROUNDS || !kept.load(Ordering::SeqCst)) {
        let at = |j: u64| &engines[((i + j) % ENGINES as u64) as usize];
        let request = AcquireRequest {
            classes: None,
            worker: name.clone(),
            executor: Some(Identity::Gen(k)),
            lease_ms: None,
        };
        let a = match at(0).acquire(&request) {
            Ok(a) => a.expect("named"),
            Err(EngineError::NotExecutable) => continue,
            Err(e) => panic!("acquire {k}:{i}: {e:?}"),
        };
        seen.lock().unwrap().rights.push(a.x);
        let (mut n, mut data) = (a.n, a.view.data.clone());
        for c in 0..2 {
            data = data.checked_add(&p(&format!("{k}:{i}:{c}"))).unwrap();
            let commit = CommitRequest {
                executor: a.executor,
                worker: name.clone(),
                x: a.x,
                n,
                steps: vec![LocalStep::Comp { data: data.clone() }],
                inputs: vec![],
            };
            match at(1 + c).commit(&commit) {
                Ok(done) => {
                    seen.lock().unwrap().applied.push((a.x, n, done.generation, done.record));
                    n += 1;
                    at(1 + c).checkpoint_if_due().unwrap();
                }
                Err(EngineError::StaleRight) => break,
                Err(e) => panic!("commit {k}:{i}: {e:?}"),
            }
        }
        let release =
            ReleaseRequest { executor: a.executor, worker: name.clone(), x: a.x, retry_after_ms: None };
        match at(2).release(&release) {
            Ok(_) | Err(EngineError::StaleRight) => {}
            Err(e) => panic!("release {k}:{i}: {e:?}"),
        }
    }
}

/// Archives, collects, checks the archive, verifies and backs up through fresh Engines, each
/// opened on the file and dropped again, until the Workers are done; sets `kept` once something
/// was archived and collected, which the Workers wait for (up to `MAX_ROUNDS`). Returns the records archived,
/// the files collected and the Engines used.
fn keeper(
    path: &std::path::Path,
    clock: &ManualClock,
    done: &AtomicBool,
    kept: &AtomicBool,
) -> (u64, usize, u64) {
    let notifier = RecordingNotifier::default();
    let (mut archived, mut collected, mut opened) = (0, 0, 0);
    while !done.load(Ordering::SeqCst) || opened < 5 {
        let engine: TestEngine<'_> =
            Engine::open(SqliteStore::open(path).unwrap(), clock, &notifier, Fifo).unwrap();
        let (_, length) = engine.position().unwrap();
        match engine.store().archive(length.saturating_sub(1), 2) {
            Ok(Some((lo, hi))) => archived += hi - lo + 1,
            Ok(None) => {}
            // a restore or a forget came between the segment's reads: nothing was archived
            Err(e) if e.0.contains("changed while they were archived") => {}
            Err(e) => panic!("archive: {e}"),
        }
        engine.verify().unwrap();
        engine.store().check_archive().unwrap();
        collected += engine.store().collect_archive().unwrap();
        if archived > 0 && collected > 0 {
            kept.store(true, Ordering::SeqCst);
        }
        if opened % 4 == 0 {
            let dir = tempfile::tempdir().unwrap();
            let copy = dir.path().join("copy.db");
            SqliteStore::backup(path, &copy).unwrap();
            let copied: TestEngine<'_> =
                Engine::open(SqliteStore::open(&copy).unwrap(), clock, &notifier, Fifo).unwrap();
            copied.verify().unwrap();
        }
        opened += 1;
    }
    (archived, collected, opened)
}

/// Forgets below recent points, restores to the horizon or above, and checkpoints, each through
/// the next Engine, until the Workers are done.
fn administrator(engines: &[TestEngine<'_>], done: &AtomicBool) -> (u64, u64, u64) {
    let (mut forgets, mut restores, mut refused) = (0, 0, 0);
    let mut i = 0usize;
    while !done.load(Ordering::SeqCst) {
        let engine = &engines[i % ENGINES];
        let (generation, length) = engine.position().unwrap();
        match i % 5 {
            0 | 2 => {
                // this thread alone restores, so the generation it read is still the store's
                engine.forget(length.saturating_sub(4), generation).unwrap();
                forgets += 1;
            }
            3 => match engine.restore(length.saturating_sub(2)) {
                Ok(_) => restores += 1,
                // a forget through another Engine went past it
                Err(EngineError::BeyondRetention { .. }) => refused += 1,
                Err(e) => panic!("restore: {e:?}"),
            },
            _ => engine.checkpoint().unwrap(),
        }
        i += 1;
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    (forgets, restores, refused)
}

#[test]
fn engines_over_one_store_realize_one_history() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::create(&path).unwrap();
    let m0 = InitialConfig {
        executors: (0..WORKERS).map(|k| (k, p(&format!("e{k}")))).collect(),
        channels: vec![],
        exposure: vec![],
    };
    TestEngine::init(&store, &Fifo, &&clock, &m0).unwrap();
    drop(store);
    let config = EngineConfig { checkpoint_interval_records: 7, ..EngineConfig::default() };
    let engines: Vec<TestEngine<'_>> = (0..ENGINES)
        .map(|_| {
            Engine::open_with(SqliteStore::open(&path).unwrap(), &clock, &notifier, Fifo, config).unwrap()
        })
        .collect();

    let seen = Mutex::new(Seen::default());
    let (done, kept) = (AtomicBool::new(false), AtomicBool::new(false));
    let ((forgets, restores, refused), kept) = std::thread::scope(|scope| {
        let keeper = scope.spawn(|| keeper(&path, &clock, &done, &kept));
        let admin = scope.spawn(|| administrator(&engines, &done));
        let workers: Vec<_> = (0..WORKERS)
            .map(|k| {
                let (engines, seen, kept) = (&engines, &seen, &kept);
                scope.spawn(move || worker(engines, k, seen, kept))
            })
            .collect();
        for w in workers {
            w.join().unwrap();
        }
        done.store(true, Ordering::SeqCst);
        (admin.join().unwrap(), keeper.join().unwrap())
    });
    let (archived, collected, opened) = kept;
    eprintln!(
        "{archived} records archived, {collected} files collected, {opened} Engines opened and dropped"
    );
    assert!(archived > 0 && collected > 0, "segments were archived and collected");
    let seen = seen.into_inner().unwrap();
    eprintln!(
        "{} rights, {} commits applied; {forgets} forgets, {restores} restores, {refused} restores beyond retention",
        seen.rights.len(),
        seen.applied.len()
    );
    assert!(forgets > 0 && restores > 0, "the administrator ran");

    // Fresh identities: no right number issued twice, whichever Engine issued it.
    let rights: BTreeSet<_> = seen.rights.iter().collect();
    assert_eq!(rights.len(), seen.rights.len(), "a right identity was issued twice");
    // At most once: each (x, n) applied once, and no two commits at one (generation, record).
    let applications: BTreeSet<_> = seen.applied.iter().map(|&(x, n, _, _)| (x, n)).collect();
    let places: BTreeSet<_> = seen.applied.iter().map(|&(_, _, g, r)| (g, r)).collect();
    assert_eq!(applications.len(), seen.applied.len());
    assert_eq!(places.len(), seen.applied.len(), "two commits applied at one place");
    // A restore ends every right: no right commits in two generations, so none commits after a
    // restore through any Engine ended it.
    let mut generation_of = std::collections::BTreeMap::new();
    for &(x, n, g, _) in &seen.applied {
        let first = *generation_of.entry(x).or_insert(g);
        assert_eq!(first, g, "right {x} committed ({x}, {n}) in generation {g} after {first}");
    }
    // Every Engine reports the same outcomes, consistent with the answers.
    let (generation, _) = engines[0].position().unwrap();
    for &(x, n, g, record) in &seen.applied {
        let outcomes: Vec<_> = engines.iter().map(|e| e.outcome(x, n).unwrap()).collect();
        assert!(outcomes.windows(2).all(|w| w[0] == w[1]), "{outcomes:?}");
        match &outcomes[0] {
            Outcome::Applied { record: r, generation: og } => assert_eq!((*r, *og), (record, g)),
            Outcome::RolledBack { record: r, generation: og } => {
                assert_eq!((*r, *og), (record, g));
                assert!(g < generation, "rolled back by a restore");
            }
            Outcome::BeyondRetention { .. } => {}
            other => panic!("({x}, {n}) answered applied, now {other:?}"),
        }
    }
    for engine in &engines {
        engine.verify().unwrap();
        assert_eq!(engine.position().unwrap(), engines[0].position().unwrap());
    }
}

/// A store that runs `hook` once, before the write transaction after it is armed.
struct Interleaved {
    store: SqliteStore,
    hook: Mutex<Option<Box<dyn FnOnce() + Send>>>,
}

impl entelia_engine::store::Store for Interleaved {
    type Read<'a>
        = <SqliteStore as entelia_engine::store::Store>::Read<'a>
    where
        Self: 'a;
    type Write<'a>
        = <SqliteStore as entelia_engine::store::Store>::Write<'a>
    where
        Self: 'a;

    fn read<T, E: From<entelia_engine::store::StoreFault>>(
        &self,
        f: impl FnMut(&Self::Read<'_>) -> Result<T, E>,
    ) -> Result<T, entelia_engine::store::TxError<E>> {
        self.store.read(f)
    }

    fn write<T, E: From<entelia_engine::store::StoreFault>>(
        &self,
        f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, entelia_engine::store::TxError<E>> {
        if let Some(hook) = self.hook.lock().unwrap().take() {
            hook();
        }
        self.store.write(f)
    }
}

/// A checkpoint is read in one transaction and written in another (engine.md §9); a forget by
/// another Engine between the two must not leave a checkpoint below the horizon, which `verify`
/// would reject. Regression: the write re-checked the generation and length only.
#[test]
fn a_forget_between_a_checkpoints_read_and_write_leaves_no_checkpoint_below_the_horizon() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    // 'static, for the hook the store holds
    let clock: &'static ManualClock = Box::leak(Box::new(ManualClock::new(0)));
    let notifier: &'static RecordingNotifier = Box::leak(Box::default());
    let store = SqliteStore::create(&path).unwrap();
    let m0 = InitialConfig { executors: vec![(0, p("e0"))], channels: vec![], exposure: vec![] };
    TestEngine::init(&store, &Fifo, &clock, &m0).unwrap();
    drop(store);
    let other =
        std::sync::Arc::new(Engine::open(SqliteStore::open(&path).unwrap(), clock, notifier, Fifo).unwrap());
    let config = EngineConfig { checkpoint_interval_records: 1_000, ..EngineConfig::default() };
    for i in 0..10 {
        let a = other
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(Identity::Gen(0)),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        let data = a.view.data.checked_add(&p(&format!("{i}"))).unwrap();
        let commit = CommitRequest {
            executor: a.executor,
            worker: "w".into(),
            x: a.x,
            n: a.n,
            steps: vec![LocalStep::Comp { data }],
            inputs: vec![],
        };
        other.commit(&commit).unwrap();
        other
            .release(&ReleaseRequest {
                executor: a.executor,
                worker: "w".into(),
                x: a.x,
                retry_after_ms: None,
            })
            .unwrap();
    }
    let interleaved = Interleaved { store: SqliteStore::open(&path).unwrap(), hook: Mutex::new(None) };
    let engine = Engine::open_with(interleaved, clock, notifier, Fifo, config).unwrap();
    // The checkpoint reads the state at 10; then, before it writes, the other Engine forgets
    // below 10 and appends one record, so 10 stays within the journal.
    let hooked = other.clone();
    *engine.store().hook.lock().unwrap() = Some(Box::new(move || {
        let other = hooked;
        other.forget(10, other.position().unwrap().0).unwrap();
        let a = other
            .acquire(&AcquireRequest {
                classes: None,
                worker: "w".into(),
                executor: Some(Identity::Gen(0)),
                lease_ms: None,
            })
            .unwrap()
            .unwrap();
        let data = a.view.data.checked_add(&p("after")).unwrap();
        let commit = CommitRequest {
            executor: a.executor,
            worker: "w".into(),
            x: a.x,
            n: a.n,
            steps: vec![LocalStep::Comp { data }],
            inputs: vec![],
        };
        other.commit(&commit).unwrap();
        other.forget(11, other.position().unwrap().0).unwrap();
    }));
    engine.checkpoint().unwrap();
    other.verify().unwrap();
    engine.verify().unwrap();
}

/// One round of `gen:0` on `engine`, adding `key` to its data.
fn add(engine: &TestEngine<'_>, key: &str) {
    let (executor, worker) = (Some(Identity::Gen(0)), String::from("w"));
    let a = engine
        .acquire(&AcquireRequest { classes: None, worker: worker.clone(), executor, lease_ms: None })
        .unwrap()
        .unwrap();
    let steps = vec![LocalStep::Comp { data: a.view.data.checked_add(&p(key)).unwrap() }];
    let (executor, x) = (a.executor, a.x);
    engine
        .commit(&CommitRequest { executor, worker: worker.clone(), x, n: a.n, steps, inputs: vec![] })
        .unwrap();
    engine.release(&ReleaseRequest { executor, worker, x, retry_after_ms: None }).unwrap();
}

/// A forget replays its base in one transaction and installs it in another (engine.md §3.7). A
/// restore and other commits by another Engine between the two change the records below the point:
/// the forget was asked of the history restored away, so it forgets nothing. Asked again at the new
/// generation, it installs the new history's base. Another forget between the two only moves the
/// base: the replay is done again from there.
#[test]
fn a_forget_whose_history_changes_after_its_replay_forgets_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let clock: &'static ManualClock = Box::leak(Box::new(ManualClock::new(0)));
    let notifier: &'static RecordingNotifier = Box::leak(Box::default());
    let store = SqliteStore::create(&path).unwrap();
    let m0 = InitialConfig { executors: vec![(0, p("e0"))], channels: vec![], exposure: vec![] };
    TestEngine::init(&store, &Fifo, &clock, &m0).unwrap();
    let other = std::sync::Arc::new(Engine::open(store, clock, notifier, Fifo).unwrap());
    for i in 0..10 {
        add(&other, &format!("old{i}"));
    }
    let old = other.state_at(8).unwrap().executors;
    let interleaved = Interleaved { store: SqliteStore::open(&path).unwrap(), hook: Mutex::new(None) };
    let engine = Engine::open(interleaved, clock, notifier, Fifo).unwrap();
    let hooked = other.clone();
    *engine.store().hook.lock().unwrap() = Some(Box::new(move || {
        hooked.restore(5).unwrap();
        for i in 0..5 {
            add(&hooked, &format!("new{i}"));
        }
    }));
    let before = engine.position().unwrap().0;
    let refused = engine.forget(8, before).unwrap_err();
    assert_eq!(refused, EngineError::GenerationChanged { generation: before + 1 });
    let now = other.snapshot().unwrap();
    assert_eq!((now.horizon, now.journal.len()), (0, 10), "nothing was forgotten");
    let hooked = other.clone();
    *engine.store().hook.lock().unwrap() = Some(Box::new(move || {
        hooked.forget(3, before + 1).unwrap();
    }));
    assert_eq!(engine.forget(8, before + 1).unwrap().horizon, 8);
    let base = other.state_at(8).unwrap().executors;
    assert_ne!(base, old, "the base of the history that was restored away");
    other.verify().unwrap();
    other.restore(8).unwrap();
    assert_eq!(other.snapshot().unwrap().executors, base);
    other.verify().unwrap();
}

/// E-09 across Engines over one store: one Engine restores, another submits inputs fenced to the
/// generation it last read, a third serves the exposed executor and takes every input it is offered.
/// No fenced input is ever stored after a restore its submitter had already seen, none is taken by a
/// commit of another generation than its own, and the store holds exactly what was answered.
///
/// Each round makes three interleavings. In the free one the restore and the submissions race, and
/// either may come first. The other two are arranged, since which Engine gets SQLite's write lock
/// next, and after how long, is not determined (`store-sqlite.md` §3.2): a restore between the
/// submitter's read of the generation and its submission, which must be refused, and none until
/// the input is taken, which must be accepted.
#[test]
fn fenced_inputs_hold_across_engines_while_another_restores() {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::atomic::AtomicU64;
    use std::sync::mpsc::channel;
    const ROUNDS: usize = 40;
    const FREE: usize = 5;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("state.db");
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::create(&path).unwrap();
    let m0 =
        InitialConfig { executors: vec![(0, p("u"))], channels: vec![], exposure: vec![("u".into(), 0)] };
    TestEngine::init(&store, &Fifo, &&clock, &m0).unwrap();
    drop(store);
    let engines: Vec<TestEngine<'_>> = (0..3)
        .map(|_| {
            Engine::open_with(
                SqliteStore::open(&path).unwrap(),
                &clock,
                &notifier,
                Fifo,
                EngineConfig::default(),
            )
            .unwrap()
        })
        .collect();
    let restored = AtomicU64::new(0); // the newest generation whose restore has been answered
    let (restore, restores) = channel::<()>();
    let (restore_done, restores_done) = channel::<u64>();
    let (serve, serves) = channel::<()>();
    let (served, servings) = channel::<Vec<(u64, u64)>>(); // (input, generation of the taking commit)
    let mut accepted = BTreeMap::<u64, (u64, Vec<u8>)>::new(); // input: its fence and body
    let mut taken = Vec::<(u64, u64)>::new();
    let mut refused = 0u64;
    std::thread::scope(|scope| {
        let (engines, restored) = (&engines, &restored);
        scope.spawn(move || {
            for () in restores {
                let (_, length) = engines[0].position().unwrap();
                let g = engines[0].restore(length).unwrap().generation;
                restored.fetch_max(g, Ordering::SeqCst);
                restore_done.send(g).unwrap();
            }
        });
        // One activation of the executor for each request: it takes the inputs it is offered, unless
        // a restore ends its right.
        scope.spawn(move || {
            for () in serves {
                let worker = String::from("w");
                let request = AcquireRequest {
                    classes: None,
                    worker: worker.clone(),
                    executor: Some(Identity::Gen(0)),
                    lease_ms: None,
                };
                let a = engines[2].acquire(&request).unwrap().expect("named");
                let mut took = vec![];
                match engines[2].pending_inputs(&a.executor, &worker, a.x) {
                    Ok(inputs) => {
                        let ids: Vec<u64> = inputs.iter().map(|i| i.id).collect();
                        let request = CommitRequest {
                            executor: a.executor,
                            worker: worker.clone(),
                            x: a.x,
                            n: a.n,
                            steps: vec![LocalStep::Comp { data: a.view.data.clone() }],
                            inputs: ids.clone(),
                        };
                        match engines[2].commit(&request) {
                            Ok(r) => {
                                let applied = ids.iter().filter(|id| !r.inputs_ignored.contains(id));
                                took = applied.map(|id| (*id, r.generation)).collect();
                            }
                            Err(EngineError::StaleRight) => {}
                            Err(e) => panic!("commit: {e:?}"),
                        }
                    }
                    Err(EngineError::StaleRight) => {}
                    Err(e) => panic!("pending inputs: {e:?}"),
                }
                let release = ReleaseRequest {
                    executor: a.executor,
                    worker: worker.clone(),
                    x: a.x,
                    retry_after_ms: None,
                };
                match engines[2].release(&release) {
                    Ok(_) | Err(EngineError::StaleRight) => {}
                    Err(e) => panic!("release: {e:?}"),
                }
                served.send(took).unwrap();
            }
        });

        let mut k = 0u32;
        // Submits fenced to `g`; the input's id, or the generation that refused it.
        let mut submit = |g: u64| {
            k += 1;
            let body = k.to_be_bytes();
            let seen = restored.load(Ordering::SeqCst);
            match engines[1].submit_input("u", &body, Some(g)) {
                Ok(id) => {
                    assert!(seen <= g, "input {id} stored fenced to {g} after restore {seen} was seen");
                    assert!(accepted.insert(id, (g, body.to_vec())).is_none(), "input {id} twice");
                    Ok(id)
                }
                Err(EngineError::GenerationChanged { generation }) => {
                    assert!(generation > g);
                    refused += 1;
                    Err(generation)
                }
                Err(e) => panic!("submit: {e:?}"),
            }
        };
        for _ in 0..ROUNDS {
            // free: a restore and an activation while submissions run
            restore.send(()).unwrap();
            serve.send(()).unwrap();
            for _ in 0..FREE {
                let (g, _) = engines[1].position().unwrap();
                let _ = submit(g);
            }
            restores_done.recv().unwrap();
            taken.extend(servings.recv().unwrap());

            // a restore between the read of the generation and the submission
            let (g, _) = engines[1].position().unwrap();
            restore.send(()).unwrap();
            let newer = restores_done.recv().unwrap();
            assert_eq!(submit(g), Err(newer), "fenced to {g}, after the restore to {newer}");

            // no restore until the input is taken; those of older generations never are
            let (g, _) = engines[1].position().unwrap();
            assert_eq!(g, newer);
            let id = submit(g).expect("no restore since");
            serve.send(()).unwrap();
            assert_eq!(servings.recv().unwrap(), [(id, g)], "only the input of this generation is taken");
            taken.push((id, g));
        }
        drop((restore, serve));
    });
    eprintln!("{} fenced inputs accepted, {refused} refused, {} taken", accepted.len(), taken.len());
    assert!(accepted.len() >= ROUNDS && refused >= ROUNDS as u64, "both outcomes occurred");
    assert!(taken.len() >= ROUNDS, "inputs were taken");
    let distinct: BTreeSet<u64> = taken.iter().map(|(id, _)| *id).collect();
    assert_eq!(distinct.len(), taken.len(), "none taken twice");
    for (id, g) in &taken {
        assert_eq!(accepted.get(id).map(|a| a.0), Some(*g), "input {id} taken by a commit of generation {g}");
    }
    // the store holds the accepted inputs, each once, as submitted, taken as answered
    let taken: BTreeMap<u64, u64> = taken.into_iter().collect();
    let raw = rusqlite::Connection::open(&path).unwrap();
    let mut rows = raw.prepare("SELECT id, fence, body, taken_generation FROM input").unwrap();
    let rows: Vec<(i64, i64, Vec<u8>, Option<i64>)> = rows
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    assert_eq!(rows.len(), accepted.len(), "none lost, none of those refused");
    for (id, fence, body, taken_generation) in rows {
        let id = id as u64;
        assert_eq!(accepted.get(&id), Some(&(fence as u64, body)), "input {id}");
        assert_eq!(taken_generation.map(|g| g as u64), taken.get(&id).copied(), "input {id}");
    }
    // The store agrees: every fenced row taken, if at all, in its own generation.
    let (final_generation, _) = engines[0].position().unwrap();
    for (id, (g, _)) in &accepted {
        let row = engines[0].store().read(|tx| tx.input(*id)).unwrap().expect("kept");
        assert_eq!(row.fence, Some(*g));
        if let Some((_, tg)) = row.taken {
            assert_eq!(tg, *g, "input {id}");
        } else if *g != final_generation {
            let status = engines[0].input_status("u", *id).unwrap();
            assert_eq!(status, entelia_engine::engine::InputStatus::Fenced { generation: *g });
        }
    }
    for e in &engines {
        e.verify().unwrap();
    }
}
