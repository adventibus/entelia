//! The Engine's transitions (engine.md §3–§13) over the SQLite store: the formal CEM run through
//! the Engine, each premise and its order, empty commits and `Executable`, leases, restore and
//! receipts, the external boundary, and random histories checked by `verify` after every
//! transition.

use std::collections::BTreeMap;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    self, AcquireRequest, CommitRequest, Engine, EngineError, HeartbeatRequest, InitialChannel,
    InitialConfig, InputStatus, Outcome, OutputRequest, ReleaseRequest,
};
use entelia_engine::legality::Premise;
use entelia_engine::notify::{Notice, RecordingNotifier};
use entelia_engine::scheduler::{
    Adversarial, Candidate, Fair, Fifo, OfferCause, OfferEvent, OfferFacts, OfferMeta, Random, Scheduler,
};
use entelia_engine::{ChannelName, Cre, Endpoint, Identity, LocalStep, Payload, Sign, View};
use entelia_store_sqlite::SqliteStore;
use proptest::prelude::*;
use serde_json::Value;

#[path = "../../entelia-engine/tests/common/mod.rs"]
mod common;
use common::vector::{self, CEM_RUN};

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Policy>;

/// Every policy of scheduler.md, so the property suites run under each (scheduler.md §6,
/// verification.md §6a). The adversary's delay is short, so its delayed executors come back.
#[derive(Clone, Copy, Debug)]
enum Policy {
    Fifo,
    Fair,
    Random(u64),
    Adversarial,
}

impl Policy {
    fn each(&self) -> &dyn Scheduler {
        const FAIR: Fair = Fair { idle_offer_interval_ms: 60_000, max_retry_delay_ms: 300_000 };
        const ADVERSARIAL: Adversarial = Adversarial { delay_ms: 500 };
        match self {
            Policy::Fifo => &Fifo,
            Policy::Fair => &FAIR,
            Policy::Random(_) => &Random { seed: 0 },
            Policy::Adversarial => &ADVERSARIAL,
        }
    }
}

impl Scheduler for Policy {
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
        match self {
            Policy::Random(seed) => Random { seed: *seed }.on_event(event, facts, meta, now, seq),
            other => other.each().on_event(event, facts, meta, now, seq),
        }
    }
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        match self {
            Policy::Random(seed) => Random { seed: *seed }.select(candidates, now),
            other => other.each().select(candidates, now),
        }
    }
    fn page_size(&self) -> u32 {
        self.each().page_size()
    }
}

fn policy() -> impl Strategy<Value = Policy> {
    prop_oneof![
        Just(Policy::Fifo),
        Just(Policy::Fair),
        any::<u64>().prop_map(Policy::Random),
        Just(Policy::Adversarial),
    ]
}

fn start<'a>(m0: &InitialConfig, clock: &'a ManualClock, notifier: &'a RecordingNotifier) -> TestEngine<'a> {
    start_with(Policy::Fifo, m0, clock, notifier)
}

fn start_with<'a>(
    policy: Policy,
    m0: &InitialConfig,
    clock: &'a ManualClock,
    notifier: &'a RecordingNotifier,
) -> TestEngine<'a> {
    let store = SqliteStore::memory().unwrap();
    TestEngine::init(&store, &policy, &clock, m0).unwrap();
    Engine::open(store, clock, notifier, policy).unwrap()
}

/// An offered acquire that waits out delays and declines (a policy may decline or delay; the
/// clock moves on, as it would for a waiting worker).
fn offered(engine: &TestEngine<'_>, clock: &ManualClock) -> Option<engine::Activation> {
    for _ in 0..32 {
        if let Some(a) = engine.acquire(&acquire("w", None)).unwrap() {
            return Some(a);
        }
        clock.advance(100);
    }
    None
}

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

fn acquire(worker: &str, executor: Option<Cre>) -> AcquireRequest {
    AcquireRequest { classes: None, worker: worker.into(), executor, lease_ms: None }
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
    let lease = |executor| AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(executor),
        lease_ms: Some(100),
    };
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

/// `inspect` is the snapshot without the journal, with each right's lease; `journal_page` is the
/// snapshot's journal with its position.
#[test]
fn inspection_agrees_with_the_snapshot() {
    let (clock, notifier) = (ManualClock::new(1_000), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let leased =
        AcquireRequest { classes: None, worker: "w".into(), executor: Some(g(0)), lease_ms: Some(500) };
    let a = engine.acquire(&leased).unwrap().unwrap();
    engine.commit(&commit(g(0), "w", a.x, 0, send(&a.view, e0(Sign::Plus), &["m"]))).unwrap();
    engine
        .acquire(&AcquireRequest { classes: None, worker: "u".into(), executor: Some(g(1)), lease_ms: None })
        .unwrap()
        .unwrap();
    let snapshot = engine.snapshot().unwrap();
    let inspection = engine.inspect().unwrap();
    assert_eq!(inspection.generation, snapshot.generation);
    assert_eq!(inspection.journal_length, snapshot.journal.len() as u64);
    assert_eq!(inspection.executors, snapshot.executors);
    assert_eq!(inspection.channels, snapshot.channels);
    assert_eq!(inspection.executable, snapshot.executable);
    let rights: Vec<_> = inspection.rights.iter().map(|(r, _)| r.clone()).collect();
    assert_eq!(rights, snapshot.rights);
    let leases: Vec<_> = inspection.rights.iter().map(|(r, l)| (r.executor, *l)).collect();
    assert_eq!(leases, vec![(g(0), Some(1_500)), (g(1), None)]);
    let page = engine.journal_page(1, 10).unwrap();
    assert_eq!((page.generation, page.journal_length), (snapshot.generation, 1));
    let records: Vec<_> = page.records.into_iter().map(|(_, r)| r).collect();
    assert_eq!(records, snapshot.journal);
    assert!(engine.journal_page(2, 10).unwrap().records.is_empty());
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
    assert_eq!(engine.submit_input("nobody", b"x", None), Err(EngineError::UnknownAlias));
    assert_eq!(engine.set_exposure("root", Some(&g(0))), Err(EngineError::AliasInUse));
    assert_eq!(engine.set_exposure("ghost", Some(&g(7))), Err(EngineError::NotLive));
    engine.set_exposure("root", Some(&g(1))).unwrap();

    let id = engine.submit_input("user", b"hello", None).unwrap();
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
    assert_eq!(engine.submit_input("root", b"x", None), Err(EngineError::UnknownAlias));
}

/// The exposure listing: ascending by alias, with the generation; it follows bind and unbind, and
/// a restore keeps it (§3.6, §13).
#[test]
fn exposure_listing_follows_bind_unbind_and_restore() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let listed = |generation: u64, pairs: &[(&str, Cre)]| engine::ExposureListing {
        generation,
        exposures: pairs.iter().map(|(a, c)| (a.to_string(), *c)).collect(),
    };
    assert_eq!(engine.exposures().unwrap(), listed(0, &[("user", g(0))]));
    engine.set_exposure("root", Some(&g(1))).unwrap();
    assert_eq!(engine.exposures().unwrap(), listed(0, &[("root", g(1)), ("user", g(0))]));
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    engine.commit(&commit(g(0), "w", a.x, 0, vec![])).unwrap();
    engine.restore(0).unwrap();
    assert_eq!(engine.exposures().unwrap(), listed(1, &[("root", g(1)), ("user", g(0))]));
    engine.set_exposure("root", None).unwrap();
    assert_eq!(engine.exposures().unwrap(), listed(1, &[("user", g(0))]));
    assert_eq!(engine.position().unwrap(), (1, 0), "listing writes nothing");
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
    fn random_histories_keep_the_materialized_state_exact(
        policy in policy(),
        actions in prop::collection::vec(action(), 1..40),
    ) {
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = start_with(policy, &many(), &clock, &notifier);
        let (mut commits, mut refused) = (0, 0);
        for action in actions {
            let Some(a) = offered(&engine, &clock) else { break };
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
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
        self.0.lock().unwrap().push(event.clone());
        Fifo.on_event(event, facts, meta, now, seq);
    }
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        Fifo.select(candidates, now)
    }
    fn page_size(&self) -> u32 {
        Fifo.page_size()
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
    engine.submit_input("user", b"x", None).unwrap();
    assert_eq!(recorder.take(), [OfferEvent::InputPending]);
    engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert!(engine.revoke(&g(0)).unwrap());
    assert_eq!(recorder.take(), [OfferEvent::Acquired, offerable(Revoked)]);
    engine.restore(0).unwrap();
    assert_eq!(recorder.take(), [offerable(Restored), offerable(Restored)]);
}

// ---- review additions -----------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Multi {
    Acquire(usize),
    Commit(usize, Vec<common::RawStep>),
    Empty(usize),
    Release(usize),
    Revoke(usize),
    Restore(u64),
    /// The clock moves on: leases (50 ms) may end.
    Wait(u64),
    /// An offered acquire under the policy.
    Offered,
}

fn multi() -> impl Strategy<Value = Multi> {
    prop_oneof![
        3 => (0usize..4).prop_map(Multi::Acquire),
        5 => ((0usize..4), common::raw_steps()).prop_map(|(k, raw)| Multi::Commit(k, raw)),
        2 => (0usize..4).prop_map(Multi::Empty),
        2 => (0usize..4).prop_map(Multi::Release),
        1 => (0usize..4).prop_map(Multi::Revoke),
        1 => any::<u64>().prop_map(Multi::Restore),
        1 => (0u64..3).prop_map(|k| Multi::Wait(k * 40)),
        1 => Just(Multi::Offered),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 48, ..ProptestConfig::default() })]

    /// Several rights held at once and several commits per right: executors are touched while
    /// they hold a right (§6.2), commits apply on views older than the state (D-T at the DEM), and
    /// `verify` passes after every transition.
    #[test]
    fn concurrent_rights_keep_the_materialized_state_exact(
        policy in policy(),
        actions in prop::collection::vec(multi(), 1..60),
    ) {
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let engine = start_with(policy, &many(), &clock, &notifier);
        let leased = |executor| AcquireRequest { classes: None, worker: "w".into(), executor, lease_ms: Some(50) };
        let mut held: BTreeMap<Cre, (u64, u64, View)> = BTreeMap::new();
        let live = |engine: &TestEngine<'_>| -> Vec<Cre> {
            engine.snapshot().unwrap().executors.into_iter().map(|(c, _)| c).collect()
        };
        for action in actions {
            let pick = |k: usize| { let l = live(&engine); if l.is_empty() { None } else { Some(l[k % l.len()]) } };
            match action {
                Multi::Acquire(k) => {
                    let Some(cre) = pick(k) else { break };
                    if let Ok(Some(a)) = engine.acquire(&leased(Some(cre))) {
                        held.insert(cre, (a.x, a.n, a.view));
                    }
                }
                Multi::Offered => {
                    if let Some(a) = engine.acquire(&leased(None)).unwrap() {
                        prop_assert!(!held.contains_key(&a.executor));
                        held.insert(a.executor, (a.x, a.n, a.view));
                    }
                }
                Multi::Wait(ms) => {
                    clock.advance(ms);
                    if ms % 80 == 0 {
                        for cre in engine.expire_leases().unwrap() {
                            prop_assert!(held.remove(&cre).is_some());
                        }
                    }
                }
                Multi::Commit(k, raw) => {
                    let Some(cre) = pick(k) else { break };
                    let Some((x, n, view)) = held.get(&cre).cloned() else { continue };
                    let before = engine.snapshot().unwrap();
                    match engine.commit(&commit(cre, "w", x, n, common::guided_execution(&view, &raw))) {
                        Ok(r) => match r.next {
                            Some((n, view)) => { held.insert(cre, (x, n, view)); }
                            None => { held.remove(&cre); }
                        },
                        Err(EngineError::IllegalStep(_)) => prop_assert_eq!(engine.snapshot().unwrap(), before),
                        Err(EngineError::StaleRight) => { held.remove(&cre); }
                        Err(other) => prop_assert!(false, "{:?}", other),
                    }
                }
                Multi::Empty(k) => {
                    let Some(cre) = pick(k) else { break };
                    if let Some((x, n, view)) = held.get(&cre).cloned() {
                        match engine.commit(&commit(cre, "w", x, n, vec![])) {
                            Ok(_) => { held.insert(cre, (x, n + 1, view)); }
                            Err(EngineError::StaleRight) => { held.remove(&cre); }
                            Err(other) => prop_assert!(false, "{:?}", other),
                        }
                    }
                }
                Multi::Release(k) => {
                    let Some(cre) = pick(k) else { break };
                    if let Some((x, _, _)) = held.remove(&cre) {
                        let hint = if k % 2 == 0 { None } else { Some(200) };
                        match engine.release(&ReleaseRequest { executor: cre, worker: "w".into(), x, retry_after_ms: hint }) {
                            Ok(()) | Err(EngineError::StaleRight) => {}
                            Err(other) => prop_assert!(false, "{:?}", other),
                        }
                    }
                }
                Multi::Revoke(k) => {
                    let Some(cre) = pick(k) else { break };
                    prop_assert_eq!(engine.revoke(&cre).unwrap(), held.remove(&cre).is_some());
                }
                Multi::Restore(seed) => {
                    let length = engine.snapshot().unwrap().journal.len() as u64;
                    engine.restore(seed % (length + 1)).unwrap();
                    held.clear();
                }
            }
            if let Err(e) = engine.verify() {
                prop_assert!(false, "verify: {:?}", e);
            }
        }
    }
}

/// Premise order: a held right is reported before non-executability (§3.1).
#[test]
fn right_held_comes_before_not_executable() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let a = engine.acquire(&acquire("w", Some(g(1)))).unwrap().unwrap();
    engine.commit(&commit(g(1), "w", a.x, 0, vec![])).unwrap();
    assert_eq!(engine.acquire(&acquire("v", Some(g(1)))), Err(EngineError::RightHeld));
}

/// After a restore, executable executors are offered in their previous order (§3.6 step 7), not
/// by executor.
#[test]
fn restore_keeps_the_previous_offer_order() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let mut m0 = bootstrap();
    m0.executors.push((2, p(&["other"])));
    let engine = start(&m0, &clock, &notifier);
    // Offer order becomes g(2), g(0), g(1): acquire and release g(0) then g(1).
    for k in [0, 1] {
        let a = engine.acquire(&acquire("w", Some(g(k)))).unwrap().unwrap();
        engine
            .release(&ReleaseRequest { executor: g(k), worker: "w".into(), x: a.x, retry_after_ms: None })
            .unwrap();
    }
    engine.restore(0).unwrap();
    let order: Vec<Cre> =
        (0..3).map(|_| engine.acquire(&acquire("w", None)).unwrap().unwrap().executor).collect();
    assert_eq!(order, [g(2), g(0), g(1)]);
}

/// A heartbeat on an expired right reports it ended and expires it (§3.5).
#[test]
fn heartbeat_expires_an_expired_right() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let a = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: "w".into(),
            executor: Some(g(0)),
            lease_ms: Some(10),
        })
        .unwrap()
        .unwrap();
    clock.advance(10);
    let beat = engine
        .heartbeat(&HeartbeatRequest { worker: "w".into(), rights: vec![(g(0), a.x)], lease_ms: 100 })
        .unwrap();
    assert_eq!((beat.held, beat.ended), (vec![], vec![(g(0), a.x)]));
    assert!(engine.rights().unwrap().is_empty());
    // pending_inputs and post_output follow the same rule.
    let b = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: "w".into(),
            executor: Some(g(0)),
            lease_ms: Some(10),
        })
        .unwrap()
        .unwrap();
    clock.advance(10);
    assert_eq!(engine.pending_inputs(&g(0), "w", b.x), Err(EngineError::StaleRight));
    assert!(engine.rights().unwrap().is_empty(), "expired by pending_inputs");
    let c = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: "w".into(),
            executor: Some(g(0)),
            lease_ms: Some(10),
        })
        .unwrap()
        .unwrap();
    clock.advance(10);
    let out = OutputRequest { executor: g(0), worker: "w".into(), x: c.x, key: "k".into(), body: vec![] };
    assert_eq!(engine.post_output(&out), Err(EngineError::StaleRight));
    assert!(engine.rights().unwrap().is_empty(), "expired by post_output");
    assert!(engine.outputs("user", 0, 10).unwrap().is_empty());
    // A lease beyond 2^63 is clamped, not a store failure.
    let d = engine
        .acquire(&AcquireRequest {
            classes: None,
            worker: "w".into(),
            executor: Some(g(0)),
            lease_ms: Some(u64::MAX),
        })
        .unwrap()
        .unwrap();
    assert_eq!(d.lease_expires, Some(engine::COUNTER_BOUND));
}

/// A policy's delay keeps an executor out of offered acquires until it passes; the offered
/// acquire then clears it (`clear_due_delays`, §3.1).
#[test]
fn delays_hold_offers_back_and_are_cleared() {
    #[derive(Clone, Copy)]
    struct Delay;
    impl Scheduler for Delay {
        fn on_event(&self, event: &OfferEvent, _: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
            if let OfferEvent::Offerable { cause } = event {
                meta.key = seq;
                meta.not_before = match cause {
                    OfferCause::Released { retry_after_ms: Some(h) } => Some(now + h),
                    _ => None,
                };
            }
        }
        fn select(&self, c: &[Candidate<'_>], _: u64) -> Option<usize> {
            if c.is_empty() { None } else { Some(0) }
        }
        fn page_size(&self) -> u32 {
            4
        }
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let store = SqliteStore::memory().unwrap();
    Engine::<_, _, &RecordingNotifier, _>::init(&store, &Delay, &&clock, &bootstrap()).unwrap();
    let engine = Engine::open(store, &clock, &notifier, Delay).unwrap();
    for k in [0, 1] {
        let a = engine.acquire(&acquire("w", Some(g(k)))).unwrap().unwrap();
        engine
            .release(&ReleaseRequest { executor: g(k), worker: "w".into(), x: a.x, retry_after_ms: Some(50) })
            .unwrap();
    }
    assert_eq!(engine.acquire(&acquire("w", None)).unwrap(), None, "both delayed");
    clock.advance(50);
    let a = engine.acquire(&acquire("w", None)).unwrap().unwrap();
    assert_eq!(a.executor, g(0));
    use entelia_engine::store::{ReadTx, Store};
    let not_before = |cre: Cre| {
        engine
            .store()
            .read(|tx| Ok::<_, entelia_engine::store::StoreFault>(tx.executor(&cre)?.unwrap().not_before))
            .unwrap()
    };
    assert_eq!((not_before(g(0)), not_before(g(1))), (None, None), "due delays cleared");
}

/// `next_right` at its bound refuses acquires and issues nothing (§2); one below still issues.
#[test]
fn rights_are_bounded() {
    use entelia_engine::store::{LogicalWrite, ReadTx, Store, StoreFault};
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let set = |next: u64| {
        engine
            .store()
            .write(|tx| {
                let mut meta = tx.meta()?.unwrap();
                meta.next_right = next;
                tx.put_meta(&meta)
            })
            .map_err(|e: entelia_engine::store::TxError<StoreFault>| e)
            .unwrap()
    };
    set(engine::COUNTER_BOUND - 1);
    assert_eq!(engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap().x, engine::COUNTER_BOUND - 1);
    assert_eq!(engine.acquire(&acquire("w", Some(g(1)))), Err(EngineError::RightsExhausted));
    // g(1) is offerable: the offered acquire selects it and is refused at the bound.
    assert_eq!(engine.acquire(&acquire("w", None)), Err(EngineError::RightsExhausted));
    assert_eq!(engine.snapshot().unwrap().issued, engine::COUNTER_BOUND);
    assert_eq!(engine.rights().unwrap().len(), 1);
}

#[test]
fn invalid_initial_configurations_are_refused() {
    let clock = ManualClock::new(0);
    let refused = |m0: InitialConfig| {
        let store = SqliteStore::memory().unwrap();
        matches!(
            TestEngine::init(&store, &Policy::Fifo, &&clock, &m0),
            Err(EngineError::InvalidInitialConfig(_))
        )
    };
    let mut twice = bootstrap();
    twice.executors.push((0, p(&["again"])));
    assert!(refused(twice));
    let mut orphan = bootstrap();
    orphan.channels.push(InitialChannel {
        k: 1,
        plus: (0, Payload::default()),
        minus: (9, Payload::default()),
    });
    assert!(refused(orphan));
    let mut channel_twice = bootstrap();
    channel_twice.channels.push(channel_twice.channels[0].clone());
    assert!(refused(channel_twice));
    let mut ghost = bootstrap();
    ghost.exposure.push(("ghost".into(), 9));
    assert!(refused(ghost));
    let mut two_aliases = bootstrap();
    two_aliases.exposure.push(("again".into(), 0));
    assert!(refused(two_aliases));
    let store = SqliteStore::memory().unwrap();
    TestEngine::init(&store, &Policy::Fifo, &&clock, &bootstrap()).unwrap();
    assert!(matches!(
        TestEngine::init(&store, &Policy::Fifo, &&clock, &bootstrap()),
        Err(EngineError::InvalidInitialConfig(_))
    ));
}

/// `term` through the Engine: the actor, its right and its offers are gone; it takes inputs;
/// a restore before it revives it, with its alias and pending input (§3.6 step 8, §13).
#[test]
fn term_and_restore_of_an_exposed_executor() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let mut m0 = bootstrap();
    m0.executors.push((2, p(&["leaf"])));
    m0.exposure.push(("leaf".into(), 2));
    let engine = start(&m0, &clock, &notifier);
    let first = engine.submit_input("leaf", b"one", None).unwrap();
    let a = engine.acquire(&acquire("w", Some(g(2)))).unwrap().unwrap();
    let mut end = commit(g(2), "w", a.x, 0, vec![LocalStep::Term]);
    end.inputs = vec![first];
    let result = engine.commit(&end).unwrap();
    assert_eq!(result.next, None);
    assert!(engine.rights().unwrap().is_empty());
    assert_eq!(engine.acquire(&acquire("w", Some(g(2)))), Err(EngineError::NotLive));
    assert!(!engine.executable().unwrap().contains(&g(2)));
    // The alias stays bound to the dead executor; its input waits.
    let second = engine.submit_input("leaf", b"two", None).unwrap();
    assert_eq!(engine.input_status("leaf", second).unwrap(), InputStatus::Pending);
    engine.verify().unwrap();
    // Restored before the term: live again, the first input rolled back, the second pending.
    engine.restore(0).unwrap();
    let b = engine.acquire(&acquire("w", Some(g(2)))).unwrap().unwrap();
    assert_eq!(
        engine.input_status("leaf", first).unwrap(),
        InputStatus::RolledBack { record: 1, generation: 0 }
    );
    let pending: Vec<u64> = engine.pending_inputs(&g(2), "w", b.x).unwrap().iter().map(|i| i.id).collect();
    assert_eq!(pending, [second]);
    engine.verify().unwrap();
}

/// Audit C1: a commit legal on the right's view whose realization would exceed the count range is
/// `LimitExceeded`, a representation limit, never `IllegalStep`; nothing changes, and the right is
/// kept. `h(init(0)+)` was filled by the executor's own earlier write: `init(0)−` is outside its view,
/// so the view cannot show it, and no other executor's commit can make it larger (only the owner of
/// `+` writes there).
#[test]
fn a_legal_commit_beyond_the_count_range_is_a_limit_not_illegal() {
    use entelia_engine::engine::ErrorClass;
    use entelia_engine::legality::{Limit, LimitExceeded, check};

    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let m0 = InitialConfig {
        executors: vec![(0, Payload::default()), (1, Payload::default())],
        channels: vec![InitialChannel {
            k: 0,
            plus: (0, Payload::default()),
            minus: (1, Payload::default()),
        }],
        exposure: vec![],
    };
    let store = SqliteStore::memory().unwrap();
    Engine::<SqliteStore, &ManualClock, &RecordingNotifier, Fifo>::init(&store, &Fifo, &&clock, &m0).unwrap();
    let engine = Engine::open(store, &clock, &notifier, Fifo).unwrap();
    let plus = Endpoint::new(ChannelName::Init(0), Sign::Plus);
    let many = |n: u64| Payload::from_pairs([(b"m".to_vec(), n)]).unwrap();
    let send = |v: Payload| {
        vec![LocalStep::Comp { data: v.clone() }, LocalStep::Write { p: plus, d0: Payload::default(), v }]
    };
    let request = AcquireRequest {
        classes: None,
        worker: "w".into(),
        executor: Some(Identity::Gen(0)),
        lease_ms: None,
    };
    let a = engine.acquire(&request).unwrap().unwrap();
    let commit = |n: u64, steps: Vec<LocalStep>| {
        engine.commit(&CommitRequest {
            executor: Identity::Gen(0),
            worker: "w".into(),
            x: a.x,
            n,
            steps,
            inputs: vec![],
        })
    };
    let (n, view) = commit(0, send(many(u64::MAX))).unwrap().next.unwrap();
    assert!(check(&view, n, &send(many(1))).is_ok(), "legal on the right's view");
    let before = engine.snapshot().unwrap();
    let refused = commit(n, send(many(1))).unwrap_err();
    assert_eq!(refused, EngineError::LimitExceeded(LimitExceeded { index: 2, limit: Limit::Count }));
    assert_eq!(refused.class(), ErrorClass::RepresentationLimit);
    assert_eq!(engine.snapshot().unwrap(), before, "nothing applied; the right is kept");
    commit(n, vec![LocalStep::Comp { data: many(1) }]).unwrap();
}

/// A guarded restore (api.md §2.1, audit B2): applied only at the generation the caller names, so
/// repeating an uncertain one never restores twice.
#[test]
fn a_guarded_restore_applies_at_most_once() {
    let (clock, notifier) = (ManualClock::new(1_000), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    engine.commit(&commit(g(0), "w", a.x, 0, send(&a.view, e0(Sign::Plus), &["m"]))).unwrap();
    let g0 = engine.journal_page(1, 1).unwrap().generation;
    let first = engine.restore_if(0, Some(g0)).unwrap();
    assert_eq!((first.generation, first.journal_length), (g0 + 1, 0));
    let before = engine.snapshot().unwrap();
    let again = engine.restore_if(0, Some(g0)).unwrap_err();
    assert_eq!(again, EngineError::GenerationChanged { generation: g0 + 1 });
    assert_eq!(again.class(), entelia_engine::engine::ErrorClass::Refused);
    assert_eq!(engine.snapshot().unwrap(), before, "nothing done");
    assert_eq!(engine.restore_if(0, None).unwrap().generation, g0 + 2, "unguarded as before");
    engine.verify().unwrap();
}

/// A guarded revoke (audit B3): ends the executor's right only if it is the one named, so a
/// repeated request never ends a newer right.
#[test]
fn a_guarded_revoke_never_ends_a_newer_right() {
    let (clock, notifier) = (ManualClock::new(1_000), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let old = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert!(engine.revoke_if(&g(0), Some(old.x)).unwrap());
    let new = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert!(!engine.revoke_if(&g(0), Some(old.x)).unwrap(), "the repeated revoke ends nothing");
    assert_eq!(engine.rights().unwrap().len(), 1, "the newer right is held");
    assert!(engine.revoke_if(&g(0), Some(new.x)).unwrap());
    assert!(!engine.revoke_if(&g(0), Some(new.x)).unwrap());
    engine.verify().unwrap();
}

/// A clock that answers the times it is given, in order, then its last one: a wall clock that
/// steps back between two reads.
struct Steps(std::sync::Mutex<Vec<u64>>);

impl entelia_engine::clock::Clock for Steps {
    fn now_ms(&self) -> u64 {
        let mut times = self.0.lock().unwrap();
        if times.len() > 1 { times.remove(0) } else { times[0] }
    }
}

/// engine.md §3.5 (audit B4): a request refused because its lease has passed ends the right in the
/// same transaction. With the clock stepping back after the refusal, the right is still ended:
/// never `stale_right` with the right held.
#[test]
fn a_lease_expiry_refusal_and_its_end_are_one_transaction() {
    type StepEngine<'a> = Engine<SqliteStore, &'a Steps, &'a RecordingNotifier, Policy>;
    for request in ["commit", "heartbeat", "inputs", "output"] {
        let (clock, notifier) = (Steps(std::sync::Mutex::new(vec![1_000])), RecordingNotifier::default());
        let mut m0 = bootstrap();
        m0.exposure = vec![("svc".into(), 1)];
        let store = SqliteStore::memory().unwrap();
        StepEngine::init(&store, &Policy::Fifo, &&clock, &m0).unwrap();
        let engine = Engine::open(store, &clock, &notifier, Policy::Fifo).unwrap();
        let leased =
            AcquireRequest { classes: None, worker: "w".into(), executor: Some(g(1)), lease_ms: Some(100) };
        let a = engine.acquire(&leased).unwrap().unwrap();
        // The first read sees the lease passed; every later read is back before its end.
        *clock.0.lock().unwrap() = vec![1_200, 1_050];
        let refused = match request {
            "commit" => engine.commit(&commit(g(1), "w", a.x, 0, vec![])).map(|_| ()),
            "heartbeat" => {
                let beat = engine
                    .heartbeat(&HeartbeatRequest {
                        worker: "w".into(),
                        rights: vec![(g(1), a.x)],
                        lease_ms: 100,
                    })
                    .unwrap();
                assert_eq!(beat.ended, vec![(g(1), a.x)]);
                Err(EngineError::StaleRight)
            }
            "inputs" => engine.pending_inputs(&g(1), "w", a.x).map(|_| ()),
            _ => engine
                .post_output(&OutputRequest {
                    executor: g(1),
                    worker: "w".into(),
                    x: a.x,
                    key: "k".into(),
                    body: vec![],
                })
                .map(|_| ()),
        };
        // Refused exactly when the right ended. `inputs` reads first and decides in a write
        // transaction, which sees the clock back: it answers and the right stays held.
        let ended = engine.rights().unwrap().is_empty();
        assert_eq!(refused.is_err(), ended, "{request}: {refused:?}, ended {ended}");
        if request == "inputs" {
            assert_eq!(refused, Ok(()));
        } else {
            assert_eq!(refused, Err(EngineError::StaleRight), "{request}");
        }
        engine.verify().unwrap();
    }
}

// ---- fenced inputs (§13, E-09) -------------------------------------------------------------

/// A fenced input is refused at another generation and stores nothing; one submitted before a
/// restore is never offered nor taken after it, and reads `fenced`; unfenced inputs are as before.
#[test]
fn fenced_inputs_are_refused_offered_and_taken_only_in_their_generation() {
    let (clock, notifier) = (ManualClock::new(5), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    let request = commit(g(0), "w", a.x, 0, send(&a.view, e0(Sign::Plus), &["one"]));
    engine.commit(&request).unwrap();

    // stale at submit: refused, nothing stored
    assert_eq!(
        engine.submit_input("user", b"x", Some(1)),
        Err(EngineError::GenerationChanged { generation: 0 })
    );
    let fenced = engine.submit_input("user", b"fenced", Some(0)).unwrap();
    let open = engine.submit_input("user", b"open", None).unwrap();
    assert_eq!(engine.input_status("user", fenced).unwrap(), InputStatus::Pending);
    let offered = |x| engine.pending_inputs(&g(0), "w", x).unwrap().iter().map(|i| i.id).collect::<Vec<_>>();
    assert_eq!(offered(a.x), [fenced, open]);

    // restore after submit, before the input is consumed
    assert_eq!(engine.restore(0).unwrap().generation, 1);
    assert_eq!(engine.input_status("user", fenced).unwrap(), InputStatus::Fenced { generation: 0 });
    assert_eq!(engine.input_status("user", open).unwrap(), InputStatus::Pending, "unfenced: as before");
    let b = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    assert_eq!(offered(b.x), [open], "the old fenced input is not offered");

    // a commit in the new generation that names it does not take it
    let mut request = commit(g(0), "w", b.x, b.n, send(&b.view, e0(Sign::Plus), &["two"]));
    request.inputs = vec![fenced, open];
    let result = engine.commit(&request).unwrap();
    assert_eq!(result.inputs_ignored, vec![fenced]);
    assert_eq!(engine.input_status("user", fenced).unwrap(), InputStatus::Fenced { generation: 0 });
    assert!(matches!(
        engine.input_status("user", open).unwrap(),
        InputStatus::Committed { generation: 1, .. }
    ));

    // a fresh fenced input in the new generation is offered and taken normally
    let fresh = engine.submit_input("user", b"fresh", Some(1)).unwrap();
    assert_eq!(offered(b.x), [fresh]);
    let (n, view) = result.next.unwrap();
    let mut request = commit(g(0), "w", b.x, n, send(&view, e0(Sign::Plus), &["three"]));
    request.inputs = vec![fresh];
    assert!(engine.commit(&request).unwrap().inputs_ignored.is_empty());
    assert!(matches!(
        engine.input_status("user", fresh).unwrap(),
        InputStatus::Committed { generation: 1, .. }
    ));
    engine.verify().unwrap();
}

/// A restore that lands between a client's generation check and its submit: the submit, guarded
/// by the generation it read, is refused in the write transaction (E-09: no check-then-act gap).
#[test]
fn a_restore_between_the_generation_check_and_the_submit_refuses_the_submit() {
    let (clock, notifier) = (ManualClock::new(5), RecordingNotifier::default());
    let engine = start(&bootstrap(), &clock, &notifier);
    let a = engine.acquire(&acquire("w", Some(g(0)))).unwrap().unwrap();
    engine.commit(&commit(g(0), "w", a.x, 0, send(&a.view, e0(Sign::Plus), &["one"]))).unwrap();
    let read = engine.exposures().unwrap().generation; // the client's check
    engine.restore(0).unwrap(); // the restore lands here
    assert_eq!(
        engine.submit_input("user", b"late", Some(read)),
        Err(EngineError::GenerationChanged { generation: 1 })
    );
    let b = engine.acquire(&acquire("v", Some(g(0)))).unwrap().unwrap();
    assert_eq!(engine.pending_inputs(&g(0), "v", b.x).unwrap(), vec![], "nothing is stored");
}
