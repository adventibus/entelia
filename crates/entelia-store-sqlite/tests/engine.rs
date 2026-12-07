//! The Engine's transitions (engine.md §3–§13) over the SQLite store: the formal CEM run through
//! the Engine, each premise and its order, empty commits and `Executable`, leases, restore and
//! receipts, the external boundary, and random histories checked by `verify` after every
//! transition.

use std::collections::BTreeMap;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineError, HeartbeatRequest, InitialChannel, InitialConfig,
    InputStatus, Outcome, OutputRequest, ReleaseRequest,
};
use entelia_engine::legality::Premise;
use entelia_engine::notify::{Notice, RecordingNotifier};
use entelia_engine::scheduler::{Candidate, Fifo, OfferCause, OfferEvent, OfferMeta, Scheduler};
use entelia_engine::{ChannelName, Cre, Endpoint, Identity, LocalStep, Payload, Sign, View};
use entelia_store_sqlite::SqliteStore;
use proptest::prelude::*;
use serde_json::Value;

#[path = "../../entelia-engine/tests/common/mod.rs"]
mod common;
use common::vector::{self, CEM_RUN};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

fn start<'a>(m0: &InitialConfig, clock: &'a ManualClock, notifier: &'a RecordingNotifier) -> TestEngine<'a> {
    let store = SqliteStore::memory().unwrap();
    TestEngine::init(&store, &Fifo, &clock, m0).unwrap();
    Engine::open(store, clock, notifier, Fifo).unwrap()
}

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

fn acquire(worker: &str, executor: Option<Cre>) -> AcquireRequest {
    AcquireRequest { worker: worker.into(), executor, lease_ms: None }
}

fn commit(executor: Cre, worker: &str, x: u64, n: u64, steps: Vec<LocalStep>) -> CommitRequest {
    CommitRequest { executor, worker: worker.into(), x, n, steps, inputs: vec![] }
}

/// `M0` of the C7 bootstrap: `u = gen(0)`, `r = gen(1)`, `init(0)` from `u` (+) to `r` (−).
fn bootstrap() -> InitialConfig {
    InitialConfig {
        executors: vec![(0, p(&["user"])), (1, p(&["root"]))],
        channels: vec![InitialChannel {
            k: 0,
            plus: (0, Payload::default()),
            minus: (1, Payload::default()),
        }],
        exposure: vec![("user".into(), 0)],
    }
}

fn e0(sign: Sign) -> Endpoint {
    Endpoint::new(ChannelName::Init(0), sign)
}

/// Sends `v` on `p`: a `comp` adds it to the data, then `write(p, d, v)` moves it to `p`
/// (`write(p, d0, v)` needs `d = d0 + v`).
fn send(view: &View, p: Endpoint, v: &[&str]) -> Vec<LocalStep> {
    let v = self::p(v);
    let data = view.data.checked_add(&v).unwrap();
    vec![LocalStep::Comp { data }, LocalStep::Write { p, d0: view.data.clone(), v }]
}

// ---- the formal run -------------------------------------------------------------------------

fn initial_config(m0: &Value) -> InitialConfig {
    let k = |cre: &Value| match vector::identity(cre) {
        Identity::Gen(k) => k,
        other => panic!("M0 executor {other:?}"),
    };
    let executors = m0["executors"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| (k(&e["cre"]), vector::payload(&e["data"])))
        .collect();
    let channels = m0["channels"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| {
            let ChannelName::Init(n) = vector::channel(&c["name"]) else { panic!("M0 channel") };
            let end = |side: &Value| (k(&side["owner"]), vector::payload(&side["payload"]));
            InitialChannel { k: n, plus: end(&c["plus"]), minus: end(&c["minus"]) }
        })
        .collect();
    InitialConfig { executors, channels, exposure: vec![] }
}

/// The CEM run through the Engine: right numbers, views, `j`, records (index, generation, realized
/// steps), updated views and the restore's generation are compared literally with the run, and
/// `verify` passes after every transition.
#[test]
fn the_formal_run_through_the_engine() {
    let run: Value = serde_json::from_str(CEM_RUN).unwrap();
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&initial_config(&run["m0"]), &clock, &notifier);
    let mut counts = BTreeMap::<&str, usize>::new();

    for transition in run["transitions"].as_array().unwrap() {
        let lean = transition["lean"].as_str().unwrap_or("");
        let op = transition["op"].as_str().unwrap();
        *counts.entry(op).or_default() += 1;
        match op {
            "acquire" => {
                let cre = vector::identity(&transition["executor"]);
                let a = engine.acquire(&acquire("w", Some(cre))).unwrap().expect("named");
                assert_eq!(Some(a.x), transition["right"].as_u64(), "x: {lean}");
                assert_eq!(a.view, vector::view(&transition["expect"]["view"]), "view: {lean}");
                assert_eq!(Some(a.observed_at), transition["expect"]["observed_at"].as_u64(), "j: {lean}");
            }
            "commit" => {
                let x = transition["right"].as_u64().unwrap();
                let n = transition["n"].as_u64().unwrap();
                let actor = vector::identity(&transition["executor"]);
                let steps = transition["steps"].as_array().unwrap().iter().map(vector::local_step).collect();
                let result = engine
                    .commit(&commit(actor, "w", x, n, steps))
                    .unwrap_or_else(|e| panic!("{lean}: {e:?}"));
                let expected = &transition["expect"]["record"];
                assert_eq!(Some(result.record), expected["index"].as_u64(), "{lean}");
                assert_eq!(Some(result.generation), expected["generation"].as_u64(), "{lean}");
                let (_, record) = engine.journal(result.record, 1).unwrap().pop().unwrap();
                let steps: Vec<_> =
                    expected["steps"].as_array().unwrap().iter().map(vector::realized_step).collect();
                assert_eq!(record.steps, steps, "record: {lean}");
                assert_eq!(record.actor, actor);
                match (&result.next, &transition["expect"]["view"]) {
                    (None, Value::Null) => {}
                    (Some((next_n, view)), after) => {
                        assert_eq!(*next_n, n + 1);
                        assert_eq!(*view, vector::view(after), "Upd^ρ: {lean}");
                    }
                    (None, after) => panic!("{lean}: ended, the run expects {after}"),
                }
                assert_eq!(
                    engine.outcome(x, n).unwrap(),
                    Outcome::Applied { record: result.record, generation: 0 }
                );
            }
            "release" => {
                let x = transition["right"].as_u64().unwrap();
                let cre = vector::identity(&transition["executor"]);
                engine
                    .release(&ReleaseRequest { executor: cre, worker: "w".into(), x, retry_after_ms: None })
                    .unwrap();
            }
            "revoke" => {
                assert!(engine.revoke(&vector::identity(&transition["executor"])).unwrap(), "{lean}");
            }
            "restore" => {
                let prefix = transition["prefix"].as_u64().unwrap();
                let restored = engine.restore(prefix).unwrap();
                assert_eq!(Some(restored.generation), transition["expect"]["generation"].as_u64(), "{lean}");
                assert_eq!(restored.journal_length, prefix);
                let snapshot = engine.snapshot().unwrap();
                assert!(snapshot.rights.is_empty(), "restore ends every right");
                assert_eq!(snapshot.journal.len() as u64, prefix);
            }
            other => panic!("transition {other}"),
        }
        engine.verify().unwrap_or_else(|e| panic!("verify after {op} ({lean}): {e:?}"));
    }
    assert_eq!(
        (counts["acquire"], counts["commit"], counts["restore"]),
        (12, 17, 1),
        "the whole run went through the Engine"
    );
    // Issued is kept across restore: the next right is the run's count.
    assert_eq!(engine.snapshot().unwrap().issued, 12);
    // A commit recorded after the kept prefix is now rolled back; one inside it is applied.
    assert_eq!(engine.outcome(7, 1).unwrap(), Outcome::RolledBack { record: 15, generation: 0 });
    assert_eq!(engine.outcome(0, 0).unwrap(), Outcome::Applied { record: 1, generation: 0 });
}

// ---- acquire (§3.1) -------------------------------------------------------------------------

#[test]
fn acquire_premises_in_order() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    assert_eq!(engine.acquire(&acquire("w", Some(g(9)))), Err(EngineError::NotLive));
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert_eq!((a.x, a.n, a.observed_at), (0, 0, 0));
    assert_eq!(engine.acquire(&acquire("v", Some(g(0)))), Err(EngineError::RightHeld));
    // An empty commit declares the view; g(0) is not executable until its context changes.
    engine.commit(&commit(g(0), "w", 0, 0, vec![])).unwrap();
    engine
        .release(&ReleaseRequest { executor: g(0), worker: "w".into(), x: 0, retry_after_ms: None })
        .unwrap();
    assert_eq!(engine.acquire(&acquire("w", Some(g(0)))), Err(EngineError::NotExecutable));
    // A refused acquire issues no right.
    assert_eq!(engine.acquire(&acquire("w", Some(g(1)))).unwrap().unwrap().x, 1);
}

/// Offered acquires follow the Scheduler (`Fifo`: the oldest offer first) and skip executors with
/// a right or not executable; `None` when nothing is offered.
#[test]
fn offered_acquire_follows_the_scheduler() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let first = engine.acquire(&acquire("w", None)).unwrap().unwrap();
    let second = engine.acquire(&acquire("w", None)).unwrap().unwrap();
    assert_eq!((first.executor, second.executor), (g(0), g(1)), "created in ascending order");
    assert_eq!(engine.acquire(&acquire("w", None)).unwrap(), None);
    // g(0) released: offered again, after nothing else.
    engine
        .release(&ReleaseRequest { executor: g(0), worker: "w".into(), x: 0, retry_after_ms: None })
        .unwrap();
    assert_eq!(engine.acquire(&acquire("w", None)).unwrap().unwrap().executor, g(0));
}

// ---- commit (§3.2, §3.3) --------------------------------------------------------------------

#[test]
fn commit_premises_and_refusals_change_nothing() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    let before = engine.snapshot().unwrap();
    let good = send(&a.view, e0(Sign::Plus), &["hello"]);
    for (request, error) in [
        (commit(g(0), "v", 0, 0, good.clone()), EngineError::StaleRight),
        (commit(g(0), "w", 5, 0, good.clone()), EngineError::StaleRight),
        (commit(g(0), "w", 0, 1, good.clone()), EngineError::StaleRight),
        (commit(g(1), "w", 0, 0, good.clone()), EngineError::StaleRight),
    ] {
        assert_eq!(engine.commit(&request), Err(error));
    }
    // A step on an endpoint the view does not hold.
    let illegal = send(&a.view, e0(Sign::Minus), &["x"]);
    match engine.commit(&commit(g(0), "w", 0, 0, illegal)) {
        Err(EngineError::IllegalStep(e)) => assert_eq!((e.index, e.premise), (2, Premise::EndpointNotOwned)),
        other => panic!("{other:?}"),
    }
    assert_eq!(engine.snapshot().unwrap(), before, "refused commits change nothing");
    assert_eq!(engine.outcome(0, 0).unwrap(), Outcome::NotApplied { possible: true });

    let result = engine.commit(&commit(g(0), "w", 0, 0, good)).unwrap();
    assert_eq!((result.record, result.generation), (1, 0));
    let (n, view) = result.next.unwrap();
    assert_eq!(n, 1);
    assert_eq!(view.endpoints[&e0(Sign::Plus)], Payload::default(), "the write is not in the writer's view");
    // The same (x, n) again is stale: the right moved on.
    assert_eq!(engine.commit(&commit(g(0), "w", 0, 0, vec![])), Err(EngineError::StaleRight));
    assert_eq!(engine.outcome(0, 0).unwrap(), Outcome::Applied { record: 1, generation: 0 });
    assert_eq!(engine.outcome(0, 7).unwrap(), Outcome::NotApplied { possible: true });
    assert_eq!(engine.outcome(9, 0).unwrap(), Outcome::NotApplied { possible: false });
    engine.verify().unwrap();
}

/// §3.3, §6: an empty commit makes its actor non-executable until a commit of another executor
/// changes its context; then it is offered again (`BecameExecutable`).
#[test]
fn empty_commits_and_executable() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let r = engine.acquire(&acquire("w", Some(g(1)))).unwrap().unwrap();
    let empty = engine.commit(&commit(g(1), "w", r.x, 0, vec![])).unwrap();
    assert_eq!(empty.next, Some((1, r.view.clone())), "the view is kept");
    let record = engine.journal(empty.record, 1).unwrap().pop().unwrap().1;
    assert_eq!((record.steps.len(), record.decl.as_ref()), (0, Some(&r.view)));
    engine
        .release(&ReleaseRequest { executor: g(1), worker: "w".into(), x: r.x, retry_after_ms: None })
        .unwrap();
    assert_eq!(engine.executable().unwrap(), vec![g(0)]);
    engine.verify().unwrap();

    let u = engine.acquire(&acquire("w", None)).unwrap().unwrap();
    assert_eq!(u.executor, g(0));
    notifier.take();
    engine.commit(&commit(g(0), "w", u.x, 0, send(&u.view, e0(Sign::Plus), &["create"]))).unwrap();
    assert!(notifier.take().contains(&Notice::Offerable));
    assert_eq!(engine.executable().unwrap(), vec![g(0), g(1)]);
    assert_eq!(engine.acquire(&acquire("w", None)).unwrap().unwrap().executor, g(1), "offered again");
    engine.verify().unwrap();
}

// ---- leases (§3.5) --------------------------------------------------------------------------

#[test]
fn leases_expire_and_heartbeats_renew() {
    let (clock, notifier) = (ManualClock::new(1_000), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let lease =
        |executor| AcquireRequest { worker: "w".into(), executor: Some(executor), lease_ms: Some(100) };
    let a = engine.acquire(&lease(g(0))).unwrap().unwrap();
    assert_eq!(a.lease_expires, Some(1_100));
    clock.advance(90);
    let beat = engine
        .heartbeat(&HeartbeatRequest {
            worker: "w".into(),
            rights: vec![(g(0), a.x), (g(1), 9)],
            lease_ms: 100,
        })
        .unwrap();
    assert_eq!((beat.held, beat.ended), (vec![(g(0), a.x, Some(1_190))], vec![(g(1), 9)]));
    clock.advance(100);
    // At the lease's end the commit is refused, writes nothing, and the right is expired.
    let steps = send(&a.view, e0(Sign::Plus), &["late"]);
    assert_eq!(engine.commit(&commit(g(0), "w", a.x, 0, steps)), Err(EngineError::StaleRight));
    assert!(engine.rights().unwrap().is_empty());
    assert!(engine.journal(1, 10).unwrap().is_empty());
    // The reaper expires the others.
    let b = engine.acquire(&lease(g(1))).unwrap().unwrap();
    assert_eq!(engine.expire_leases().unwrap(), Vec::<Cre>::new());
    clock.advance(100);
    assert_eq!(engine.expire_leases().unwrap(), vec![g(1)]);
    assert!(!engine.expire(&g(1), b.x).unwrap(), "already ended");
    engine.verify().unwrap();
}

// ---- restore, receipts (§3.6, §8) ------------------------------------------------------------

#[test]
fn restore_rolls_back_and_keeps_issued() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    engine.commit(&commit(g(0), "w", a.x, 0, send(&a.view, e0(Sign::Plus), &["one"]))).unwrap();
    let after_one = engine.snapshot().unwrap();
    engine.commit(&commit(g(0), "w", a.x, 1, vec![LocalStep::Comp { data: p(&["user", "two"]) }])).unwrap();
    assert_eq!(engine.restore(3), Err(EngineError::BadPrefix));
    let restored = engine.restore(1).unwrap();
    assert_eq!((restored.generation, restored.journal_length), (1, 1));
    let snapshot = engine.snapshot().unwrap();
    assert_eq!((&snapshot.executors, &snapshot.channels), (&after_one.executors, &after_one.channels));
    assert_eq!(snapshot.issued, 1);
    assert_eq!(engine.outcome(a.x, 0).unwrap(), Outcome::Applied { record: 1, generation: 0 });
    assert_eq!(engine.outcome(a.x, 1).unwrap(), Outcome::RolledBack { record: 2, generation: 0 });
    // The pre-restore right is gone: its late commit is refused.
    assert_eq!(engine.commit(&commit(g(0), "w", a.x, 2, vec![])), Err(EngineError::StaleRight));
    let b = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert_eq!((b.x, b.observed_at), (1, 1));
    let again = engine.commit(&commit(g(0), "w", b.x, 0, vec![])).unwrap();
    assert_eq!((again.record, again.generation), (2, 1), "record 2 again, in the new generation");
    assert_eq!(engine.restore(0).unwrap().generation, 2);
    engine.verify().unwrap();
}

// ---- external boundary (§13) ----------------------------------------------------------------

#[test]
fn exposure_inputs_and_outputs() {
    let (clock, notifier) = (ManualClock::new(5), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    assert_eq!(engine.submit_input("nobody", b"x"), Err(EngineError::UnknownAlias));
    assert_eq!(engine.set_exposure("root", Some(&g(0))), Err(EngineError::AliasInUse));
    assert_eq!(engine.set_exposure("ghost", Some(&g(7))), Err(EngineError::NotLive));
    engine.set_exposure("root", Some(&g(1))).unwrap();

    let id = engine.submit_input("user", b"hello").unwrap();
    assert!(notifier.take().contains(&Notice::InputPending { executor: g(0) }));
    assert_eq!(engine.input_status("user", id).unwrap(), InputStatus::Pending);
    assert_eq!(engine.input_status("root", id), Err(EngineError::UnknownInput));
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert_eq!(
        engine.pending_inputs(&g(0), "w", a.x).unwrap().iter().map(|i| i.id).collect::<Vec<_>>(),
        [id]
    );
    assert_eq!(engine.pending_inputs(&g(0), "v", a.x), Err(EngineError::StaleRight));
    let output = |key: &str, body: &[u8]| OutputRequest {
        executor: g(0),
        worker: "w".into(),
        x: a.x,
        key: key.into(),
        body: body.to_vec(),
    };
    assert!(engine.post_output(&output("k", b"first")).unwrap());
    assert!(!engine.post_output(&output("k", b"second")).unwrap(), "the first per key is kept");

    let mut request = commit(g(0), "w", a.x, 0, send(&a.view, e0(Sign::Plus), &["hello"]));
    request.inputs = vec![id, 999];
    let result = engine.commit(&request).unwrap();
    assert_eq!(result.inputs_ignored, vec![999]);
    assert_eq!(engine.input_status("user", id).unwrap(), InputStatus::Committed { record: 1, generation: 0 });
    assert!(engine.pending_inputs(&g(0), "w", a.x).unwrap().is_empty());
    let outputs = engine.outputs("user", 0, 10).unwrap();
    assert_eq!(outputs.iter().map(|o| o.body.as_slice()).collect::<Vec<_>>(), [b"first".as_slice()]);
    engine.restore(0).unwrap();
    assert_eq!(
        engine.input_status("user", id).unwrap(),
        InputStatus::RolledBack { record: 1, generation: 0 }
    );
    engine.set_exposure("root", None).unwrap();
    assert_eq!(engine.submit_input("root", b"x"), Err(EngineError::UnknownAlias));
}

// ---- random histories -----------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Action {
    Commit(Vec<common::RawStep>),
    Empty,
    Release,
    Revoke,
    Restore(u64),
}

fn action() -> impl Strategy<Value = Action> {
    prop_oneof![
        6 => common::raw_steps().prop_map(Action::Commit),
        1 => Just(Action::Empty),
        2 => Just(Action::Release),
        1 => Just(Action::Revoke),
        1 => any::<u64>().prop_map(Action::Restore),
    ]
}

fn many() -> InitialConfig {
    let d = |k: &str| p(&[k, "a", "b"]);
    InitialConfig {
        executors: (0..4).map(|k| (k, d(&format!("e{k}")))).collect(),
        channels: vec![
            InitialChannel { k: 0, plus: (0, p(&["a"])), minus: (1, Payload::default()) },
            InitialChannel { k: 1, plus: (1, Payload::default()), minus: (2, p(&["b"])) },
            InitialChannel { k: 2, plus: (2, Payload::default()), minus: (3, Payload::default()) },
            InitialChannel { k: 3, plus: (3, p(&["a", "b"])), minus: (0, Payload::default()) },
        ],
        exposure: vec![],
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 48, ..ProptestConfig::default() })]

    /// Random histories of offered acquires, commits (legal and not), empty commits, releases,
    /// revokes and restores: after every transition the materialized state, `decl` and
    /// `Executable` equal the replay of the journal (`verify`), and a refused commit changes
    /// nothing.
    #[test]
    fn random_histories_keep_the_materialized_state_exact(actions in prop::collection::vec(action(), 1..40)) {
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = start(&many(), &clock, &notifier);
        let (mut commits, mut refused) = (0, 0);
        for action in actions {
            let Some(a) = engine.acquire(&acquire("w", None)).unwrap() else { break };
            let (x, mut n, mut view) = (a.x, a.n, a.view.clone());
            let release = |engine: &TestEngine<'_>| {
                engine.release(&ReleaseRequest { executor: a.executor, worker: "w".into(), x, retry_after_ms: None })
            };
            match action {
                Action::Commit(raw) => {
                    let steps = common::guided_execution(&view, &raw);
                    let before = engine.snapshot().unwrap();
                    match engine.commit(&commit(a.executor, "w", x, n, steps)) {
                        Ok(result) => {
                            commits += 1;
                            if let Some((next_n, next_view)) = result.next {
                                (n, view) = (next_n, next_view);
                                let _ = (n, &view);
                                release(&engine).unwrap();
                            }
                        }
                        Err(EngineError::IllegalStep(_)) => {
                            refused += 1;
                            prop_assert_eq!(engine.snapshot().unwrap(), before);
                            release(&engine).unwrap();
                        }
                        Err(other) => prop_assert!(false, "{:?}", other),
                    }
                }
                Action::Empty => {
                    engine.commit(&commit(a.executor, "w", x, n, vec![])).unwrap();
                    release(&engine).unwrap();
                }
                Action::Release => release(&engine).unwrap(),
                Action::Revoke => prop_assert!(engine.revoke(&a.executor).unwrap()),
                Action::Restore(seed) => {
                    let length = engine.snapshot().unwrap().journal.len() as u64;
                    engine.restore(seed % (length + 1)).unwrap();
                }
            }
            if let Err(e) = engine.verify() {
                prop_assert!(false, "verify: {:?}", e);
            }
        }
        let _ = (commits, refused);
    }
}

// ---- offer events (§7) ----------------------------------------------------------------------

/// `Fifo` that also records every event it is told of.
#[derive(Default)]
struct Recorder(std::sync::Mutex<Vec<OfferEvent>>);

impl Scheduler for Recorder {
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, now: u64, seq: u64) {
        self.0.lock().unwrap().push(event.clone());
        Fifo.on_event(event, meta, now, seq);
    }
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        Fifo.select(candidates, now)
    }
    fn page_size(&self, exposed_count: u32) -> u32 {
        Fifo.page_size(exposed_count)
    }
}

impl Recorder {
    fn take(&self) -> Vec<OfferEvent> {
        std::mem::take(&mut self.0.lock().unwrap())
    }
}

/// Every transition reports its events: `Created` at init, `Acquired`, `Touched` for the executors
/// a commit changes, `BecameExecutable` for one that left its declaration, `Released`, `Revoked`,
/// `Restored`, `InputPending`.
#[test]
fn transitions_report_their_offer_events() {
    use OfferCause::*;
    let offerable = |cause| OfferEvent::Offerable { cause };
    let (clock, notifier, recorder) =
        (ManualClock::new(0), RecordingNotifier::default(), Recorder::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &&recorder, &&clock, &bootstrap()).unwrap();
    let engine = Engine::open(store, &clock, &notifier, &recorder).unwrap();
    assert_eq!(recorder.take(), [offerable(Created), offerable(Created)]);

    let r = engine.acquire(&acquire("w", Some(g(1)))).unwrap().unwrap();
    engine.commit(&commit(g(1), "w", r.x, 0, vec![])).unwrap();
    engine
        .release(&ReleaseRequest { executor: g(1), worker: "w".into(), x: r.x, retry_after_ms: Some(5) })
        .unwrap();
    // g(1) declared its view: released, it is not executable and not offered.
    assert_eq!(recorder.take(), [OfferEvent::Acquired]);

    let u = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    engine.commit(&commit(g(0), "w", u.x, 0, send(&u.view, e0(Sign::Plus), &["create"]))).unwrap();
    assert_eq!(recorder.take(), [OfferEvent::Acquired, OfferEvent::Touched, offerable(BecameExecutable)]);
    engine
        .release(&ReleaseRequest { executor: g(0), worker: "w".into(), x: u.x, retry_after_ms: Some(5) })
        .unwrap();
    assert_eq!(recorder.take(), [offerable(Released { retry_after_ms: Some(5) })]);
    engine.submit_input("user", b"x").unwrap();
    assert_eq!(recorder.take(), [OfferEvent::InputPending]);
    engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert!(engine.revoke(&g(0)).unwrap());
    assert_eq!(recorder.take(), [OfferEvent::Acquired, offerable(Revoked)]);
    engine.restore(0).unwrap();
    assert_eq!(recorder.take(), [offerable(Restored), offerable(Restored)]);
}
