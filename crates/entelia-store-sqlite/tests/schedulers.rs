//! Scheduling policies (`scheduler.md` §6): safety is policy-independent (random histories under
//! `fifo`, `fair`, `random` and `adversarial`), policies have no logical effect, and the
//! properties of `fair` (order, retry hints, idle exposed executors, no starvation).

use std::collections::BTreeSet;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineError, InitialChannel, InitialConfig, LogicalSnapshot,
    ReleaseRequest,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::{Adversarial, Fair, Fifo, Random, Scheduler};
use entelia_engine::{Cre, Identity, LocalStep, Payload, View};
use entelia_store_sqlite::SqliteStore;
use proptest::prelude::*;

#[path = "../../entelia-engine/tests/common/mod.rs"]
mod common;

type TestEngine<'a, P> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, P>;

fn start<'a, P: Scheduler + Clone>(
    m0: &InitialConfig,
    clock: &'a ManualClock,
    notifier: &'a RecordingNotifier,
    policy: P,
) -> TestEngine<'a, P> {
    let store = SqliteStore::memory().unwrap();
    TestEngine::init(&store, &policy, &clock, m0).unwrap();
    Engine::open(store, clock, notifier, policy).unwrap()
}

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

fn acquire(executor: Option<Cre>) -> AcquireRequest {
    AcquireRequest { worker: "w".into(), executor, lease_ms: None }
}

fn release(executor: Cre, x: u64, hint: Option<u64>) -> ReleaseRequest {
    ReleaseRequest { executor, worker: "w".into(), x, retry_after_ms: hint }
}

fn commit(executor: Cre, x: u64, n: u64, steps: Vec<LocalStep>) -> CommitRequest {
    CommitRequest { executor, worker: "w".into(), x, n, steps, inputs: vec![] }
}

/// Four executors in a ring of channels, `k` exposed of them.
fn ring(exposed: u64) -> InitialConfig {
    InitialConfig {
        executors: (0..4).map(|k| (k, p(&[&format!("e{k}"), "a", "b"]))).collect(),
        channels: vec![
            InitialChannel { k: 0, plus: (0, p(&["a"])), minus: (1, Payload::default()) },
            InitialChannel { k: 1, plus: (1, Payload::default()), minus: (2, p(&["b"])) },
            InitialChannel { k: 2, plus: (2, Payload::default()), minus: (3, Payload::default()) },
            InitialChannel { k: 3, plus: (3, p(&["a", "b"])), minus: (0, Payload::default()) },
        ],
        exposure: (0..exposed).map(|k| (format!("x{k}"), k)).collect(),
    }
}

/// `Executable_DEM`: executable executors without a right.
fn offerable<P: Scheduler>(engine: &TestEngine<'_, P>) -> BTreeSet<Cre> {
    let held: BTreeSet<Cre> = engine.rights().unwrap().into_iter().map(|r| r.executor).collect();
    engine.executable().unwrap().into_iter().filter(|c| !held.contains(c)).collect()
}

// ---- policy independence --------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Action {
    Commit(Vec<common::RawStep>),
    Empty,
    Release(Option<u64>),
    Revoke,
    Restore(u64),
    Wait(u64),
}

fn action() -> impl Strategy<Value = Action> {
    prop_oneof![
        6 => common::raw_steps().prop_map(Action::Commit),
        1 => Just(Action::Empty),
        2 => prop::option::of(0u64..500).prop_map(Action::Release),
        1 => Just(Action::Revoke),
        1 => any::<u64>().prop_map(Action::Restore),
        1 => (0u64..1_000).prop_map(Action::Wait),
    ]
}

/// One random history under `policy`. Offered acquires are checked against `Executable_DEM`; when a
/// policy offers nothing, a named acquire of an offerable executor keeps the history going (a
/// policy may decline). After every transition `verify` passes, and a refused commit changes
/// nothing. Returns the number of offered acquires that the policy answered.
fn history<P: Scheduler + Clone>(policy: P, actions: &[Action]) -> Result<usize, TestCaseError> {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&ring(1), &clock, &notifier, policy);
    let mut offered = 0;
    for action in actions {
        let candidates = offerable(&engine);
        let a = match engine.acquire(&acquire(None)).unwrap() {
            Some(a) => {
                prop_assert!(candidates.contains(&a.executor), "selection outside Executable_DEM");
                offered += 1;
                a
            }
            None => match candidates.iter().next() {
                Some(cre) => engine.acquire(&acquire(Some(*cre))).unwrap().unwrap(),
                None => break,
            },
        };
        let (cre, x, n, view) = (a.executor, a.x, a.n, a.view.clone());
        match action {
            Action::Commit(raw) => {
                let before = engine.snapshot().unwrap();
                match engine.commit(&commit(cre, x, n, common::guided_execution(&view, raw))) {
                    Ok(result) => {
                        if result.next.is_some() {
                            engine.release(&release(cre, x, None)).unwrap();
                        }
                    }
                    Err(EngineError::IllegalStep(_)) => {
                        prop_assert_eq!(engine.snapshot().unwrap(), before);
                        engine.release(&release(cre, x, None)).unwrap();
                    }
                    Err(other) => prop_assert!(false, "{:?}", other),
                }
            }
            Action::Empty => {
                engine.commit(&commit(cre, x, n, vec![])).unwrap();
                engine.release(&release(cre, x, None)).unwrap();
            }
            Action::Release(hint) => engine.release(&release(cre, x, *hint)).unwrap(),
            Action::Revoke => prop_assert!(engine.revoke(&cre).unwrap()),
            Action::Restore(seed) => {
                let length = engine.snapshot().unwrap().journal.len() as u64;
                engine.restore(seed % (length + 1)).unwrap();
            }
            Action::Wait(ms) => {
                engine.release(&release(cre, x, None)).unwrap();
                clock.advance(*ms);
            }
        }
        if let Err(e) = engine.verify() {
            prop_assert!(false, "verify: {:?}", e);
        }
    }
    Ok(offered)
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 24, ..ProptestConfig::default() })]

    /// Safety is policy-independent (`scheduler.md` §1, §6): the same random histories under four
    /// policies keep every invariant `verify` checks, select only from `Executable_DEM`, and
    /// refuse illegal commits without effect.
    #[test]
    fn every_policy_keeps_the_state_exact(actions in prop::collection::vec(action(), 1..30), seed in any::<u64>()) {
        history(Fifo, &actions)?;
        history(Fair { idle_offer_interval_ms: 300, max_retry_delay_ms: 200 }, &actions)?;
        history(Random { seed }, &actions)?;
        history(Adversarial::default(), &actions)?;
    }

    /// No logical effect (`scheduler.md` §6): the same named acquires, commits, releases with and
    /// without hints, and restores give equal logical snapshots under every policy.
    #[test]
    fn policies_have_no_logical_effect(actions in prop::collection::vec((0u64..4, action()), 1..30), seed in any::<u64>()) {
        let fifo = scripted(Fifo, &actions);
        prop_assert_eq!(&scripted(Fair::default(), &actions), &fifo);
        prop_assert_eq!(&scripted(Random { seed }, &actions), &fifo);
        prop_assert_eq!(&scripted(Adversarial::default(), &actions), &fifo);
    }
}

/// A script of named transitions; returns the logical snapshot after each one.
fn scripted<P: Scheduler + Clone>(policy: P, actions: &[(u64, Action)]) -> Vec<LogicalSnapshot> {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&ring(1), &clock, &notifier, policy);
    let mut snapshots = Vec::new();
    for (k, action) in actions {
        let Ok(Some(a)) = engine.acquire(&acquire(Some(g(*k)))) else {
            snapshots.push(engine.snapshot().unwrap());
            continue;
        };
        let (cre, x, n, view): (Cre, u64, u64, View) = (a.executor, a.x, a.n, a.view);
        match action {
            Action::Commit(raw) => {
                if let Ok(result) = engine.commit(&commit(cre, x, n, common::guided_execution(&view, raw))) {
                    if result.next.is_some() {
                        engine.release(&release(cre, x, None)).unwrap();
                    }
                } else {
                    engine.release(&release(cre, x, None)).unwrap();
                }
            }
            Action::Empty => {
                engine.commit(&commit(cre, x, n, vec![])).unwrap();
                engine.release(&release(cre, x, Some(50))).unwrap();
            }
            Action::Release(hint) => engine.release(&release(cre, x, *hint)).unwrap(),
            Action::Revoke => assert!(engine.revoke(&cre).unwrap()),
            Action::Restore(seed) => {
                let length = engine.snapshot().unwrap().journal.len() as u64;
                engine.restore(seed % (length + 1)).unwrap();
            }
            Action::Wait(ms) => {
                engine.release(&release(cre, x, Some(*ms))).unwrap();
                clock.advance(*ms);
            }
        }
        snapshots.push(engine.snapshot().unwrap());
    }
    snapshots
}

#[test]
fn every_policy_answers_offered_acquires() {
    // Not vacuous: each policy selects in most histories (adversarial delays every release, so it
    // answers fewer; random sometimes declines).
    let actions: Vec<Action> =
        (0..40).map(|i| if i % 3 == 0 { Action::Empty } else { Action::Release(None) }).collect();
    for (name, offered) in [
        ("fifo", history(Fifo, &actions).unwrap()),
        ("fair", history(Fair::default(), &actions).unwrap()),
        ("random", history(Random { seed: 7 }, &actions).unwrap()),
        ("adversarial", history(Adversarial::default(), &actions).unwrap()),
    ] {
        assert!(offered >= 4, "{name}: {offered} offered acquires");
    }
}

// ---- fair --------------------------------------------------------------------------------------

/// Executors that are never exposed, with nothing to read: `n` of them.
fn plain(n: u64) -> InitialConfig {
    InitialConfig { executors: (0..n).map(|k| (k, p(&["s"]))).collect(), channels: vec![], exposure: vec![] }
}

fn take<P: Scheduler>(engine: &TestEngine<'_, P>) -> Option<(Cre, u64)> {
    engine.acquire(&acquire(None)).unwrap().map(|a| (a.executor, a.x))
}

/// FIFO by entry into `Executable_DEM`; a returned executor goes to the back.
#[test]
fn fair_offers_in_arrival_order() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&plain(3), &clock, &notifier, Fair::default());
    let (a, xa) = take(&engine).unwrap();
    assert_eq!(a, g(0));
    engine.release(&release(a, xa, None)).unwrap();
    let order: Vec<Cre> = (0..3).map(|_| take(&engine).unwrap().0).collect();
    assert_eq!(order, [g(1), g(2), g(0)]);
}

/// A hint delays the next offer by `min(h, max_retry_delay_ms)` and never longer.
#[test]
fn fair_follows_retry_hints_up_to_the_bound() {
    let (clock, notifier) = (ManualClock::new(1_000), RecordingNotifier::default());
    let fair = Fair { idle_offer_interval_ms: 60_000, max_retry_delay_ms: 100 };
    let engine = start(&plain(1), &clock, &notifier, fair);
    let (a, x) = take(&engine).unwrap();
    engine.release(&release(a, x, Some(40))).unwrap();
    clock.advance(39);
    assert_eq!(take(&engine), None);
    clock.advance(1);
    let (_, x) = take(&engine).unwrap();
    engine.release(&release(a, x, Some(1_000_000))).unwrap();
    clock.advance(99);
    assert_eq!(take(&engine), None);
    clock.advance(1);
    let (_, x) = take(&engine).expect("bounded by max_retry_delay_ms");
    // A release without a hint clears an earlier delay: hinted, named again before the delay
    // ends, then released without a hint.
    engine.release(&release(a, x, Some(50))).unwrap();
    let again = engine.acquire(&acquire(Some(a))).unwrap().unwrap();
    engine.release(&release(a, again.x, None)).unwrap();
    assert!(take(&engine).is_some(), "no delay after a release without a hint");
}

/// A revoked, expired or restored executor also goes to the back (`key := seq`, §3).
#[test]
fn fair_puts_revoked_expired_and_restored_executors_at_the_back() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&plain(3), &clock, &notifier, Fair::default());
    let order = |engine: &TestEngine<'_, Fair>| -> Vec<Cre> {
        let taken: Vec<(Cre, u64)> = (0..3).map(|_| take(engine).unwrap()).collect();
        for &(cre, x) in &taken {
            engine.release(&release(cre, x, None)).unwrap();
        }
        taken.into_iter().map(|t| t.0).collect()
    };
    assert_eq!(order(&engine), [g(0), g(1), g(2)]);
    // Revoked: g(0) goes behind g(1) and g(2).
    engine.acquire(&acquire(Some(g(0)))).unwrap().unwrap();
    assert!(engine.revoke(&g(0)).unwrap());
    assert_eq!(order(&engine), [g(1), g(2), g(0)]);
    // Lease expired: g(1) goes to the back.
    let leased = AcquireRequest { worker: "w".into(), executor: Some(g(1)), lease_ms: Some(10) };
    engine.acquire(&leased).unwrap().unwrap();
    clock.advance(10);
    assert_eq!(engine.expire_leases().unwrap(), vec![g(1)]);
    assert_eq!(order(&engine), [g(2), g(0), g(1)]);
    // Restored with g(0) held: the restore keeps the previous order of the offerable ones and
    // puts no one ahead of them out of turn.
    engine.acquire(&acquire(Some(g(2)))).unwrap().unwrap();
    engine.restore(0).unwrap();
    let after = order(&engine);
    assert_eq!(after.iter().filter(|c| **c != g(2)).copied().collect::<Vec<_>>(), [g(0), g(1)]);
}

/// An idle exposed executor is offered at most once per interval, and at once when it has a
/// pending input or was touched.
#[test]
fn fair_offers_idle_exposed_executors_once_per_interval() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    // u = g(0), exposed; r = g(1) owns the writing end of init(0) towards u.
    let m0 = InitialConfig {
        executors: vec![(0, p(&["user"])), (1, p(&["root"]))],
        channels: vec![InitialChannel {
            k: 0,
            plus: (1, Payload::default()),
            minus: (0, Payload::default()),
        }],
        exposure: vec![("user".into(), 0)],
    };
    let fair = Fair { idle_offer_interval_ms: 1_000, max_retry_delay_ms: u64::MAX / 4 };
    let engine = start(&m0, &clock, &notifier, fair);
    let park = 1u64 << 40; // keeps r delayed: a hint far beyond the test
    // Never acquired: eligible.
    let (u, x) = take(&engine).unwrap();
    assert_eq!(u, g(0));
    engine.release(&release(u, x, None)).unwrap();
    // The non-exposed r is selected past the idle u; then parked.
    let (r, xr) = take(&engine).unwrap();
    assert_eq!(r, g(1));
    engine.release(&release(r, xr, Some(park))).unwrap();
    clock.advance(999);
    assert_eq!(take(&engine), None, "idle and within the interval");
    clock.advance(1);
    let (_, x) = take(&engine).expect("offered again after the interval");
    engine.release(&release(u, x, None)).unwrap();
    assert_eq!(take(&engine), None, "at most once per interval");

    // A pending input makes it eligible at once, until a commit takes the input.
    let id = engine.submit_input("user", b"hello").unwrap();
    let a = engine.acquire(&acquire(None)).unwrap().expect("pending input");
    engine.release(&release(u, a.x, None)).unwrap();
    let a = engine.acquire(&acquire(None)).unwrap().expect("still pending");
    let mut taken = commit(u, a.x, 0, vec![LocalStep::Comp { data: a.view.data.clone() }]);
    taken.inputs = vec![id];
    engine.commit(&taken).unwrap();
    engine.release(&release(u, a.x, None)).unwrap();
    assert_eq!(take(&engine), None, "input taken, not touched, within the interval");

    // A touch makes it eligible at once: r writes to u.
    let a = engine.acquire(&acquire(Some(r))).unwrap().unwrap();
    let v = p(&["ping"]);
    let steps = vec![
        LocalStep::Comp { data: a.view.data.checked_add(&v).unwrap() },
        LocalStep::Write {
            p: entelia_engine::Endpoint::new(
                entelia_engine::ChannelName::Init(0),
                entelia_engine::Sign::Plus,
            ),
            d0: a.view.data.clone(),
            v,
        },
    ];
    engine.commit(&commit(r, a.x, 0, steps)).unwrap();
    engine.release(&release(r, a.x, Some(park))).unwrap();
    assert_eq!(take(&engine).map(|t| t.0), Some(u), "touched");
}

/// No starvation (§5): with continuous acquires and releases, every executor that stays offerable
/// is acquired within (offerable executors ahead of it) + E acquires, here with E = 2 exposed
/// executors that are idle (never eligible after their first offer).
#[test]
fn fair_starves_no_executor() {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let mut m0 = plain(12);
    m0.exposure = vec![("a".into(), 0), ("b".into(), 1)];
    let engine =
        start(&m0, &clock, &notifier, Fair { idle_offer_interval_ms: u64::MAX / 4, max_retry_delay_ms: 0 });
    let mut last_acquired = std::collections::BTreeMap::<Cre, usize>::new();
    for round in 0..240 {
        let (cre, x) = take(&engine).expect("some executor is always selectable");
        if let Some(previous) = last_acquired.insert(cre, round) {
            // 10 non-exposed executors cycle: each waits for the 9 others.
            assert!(round - previous <= 10, "{cre:?} waited {} acquires", round - previous);
        }
        engine.release(&release(cre, x, None)).unwrap();
    }
    for k in 2..12 {
        assert!(last_acquired[&g(k)] >= 228, "g({k}) keeps being acquired");
    }
}

/// `random` and `adversarial` differ from `fair` in which executor is acquired, but only select
/// candidates the Engine listed (checked in `every_policy_keeps_the_state_exact`); here they visibly
/// reorder.
#[test]
fn test_policies_reorder() {
    let order = |policy: &dyn Fn(&ManualClock, &RecordingNotifier) -> Vec<Cre>| {
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        policy(&clock, &notifier)
    };
    let fair = order(&|c, n| {
        let e = start(&plain(6), c, n, Fair::default());
        (0..6).filter_map(|_| take(&e).map(|t| t.0)).collect()
    });
    let adversarial = order(&|c, n| {
        let e = start(&plain(6), c, n, Adversarial::default());
        (0..6).filter_map(|_| take(&e).map(|t| t.0)).collect()
    });
    assert_eq!(fair, (0..6).map(g).collect::<Vec<_>>());
    assert_eq!(adversarial, (0..6).rev().map(g).collect::<Vec<_>>());
    let random = order(&|c, n| {
        let e = start(&plain(6), c, n, Random { seed: 3 });
        let mut got = Vec::new();
        for _ in 0..40 {
            if let Some((cre, _)) = take(&e) {
                got.push(cre);
            }
        }
        got
    });
    assert_eq!(random.len(), 6, "all six acquired eventually");
    assert_ne!(random, fair);
}

/// A policy's out-of-range values are clamped (`scheduler.md` §2, rule 2): no value of `key` or
/// `not_before` can make a transition fail; a selection outside the list offers nothing.
#[test]
fn a_policy_cannot_stop_the_engine() {
    use entelia_engine::scheduler::{Candidate, OfferEvent, OfferMeta};
    #[derive(Clone)]
    struct Hostile;
    impl Scheduler for Hostile {
        fn on_event(&self, _: &OfferEvent, meta: &mut OfferMeta, _: u64, _: u64) {
            meta.key = u64::MAX;
            meta.not_before = Some(u64::MAX);
        }
        fn select(&self, c: &[Candidate<'_>], _: u64) -> Option<usize> {
            c.len().checked_sub(1)
        }
        fn page_size(&self, _: u32) -> u32 {
            u32::MAX
        }
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&plain(3), &clock, &notifier, Hostile);
    // Every executor is delayed "forever": nothing is offered, and named acquires still work.
    assert_eq!(take(&engine), None);
    let a = engine.acquire(&acquire(Some(g(1)))).unwrap().unwrap();
    engine.release(&release(a.executor, a.x, Some(u64::MAX))).unwrap();
    engine.restore(0).unwrap();
    engine.verify().unwrap();
}

/// A selection outside the listed candidates offers nothing and changes nothing.
#[test]
fn a_selection_outside_the_list_offers_nothing() {
    use entelia_engine::scheduler::{Candidate, OfferEvent, OfferMeta};
    #[derive(Clone)]
    struct OutOfRange;
    impl Scheduler for OutOfRange {
        fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, now: u64, seq: u64) {
            Fifo.on_event(event, meta, now, seq);
        }
        fn select(&self, c: &[Candidate<'_>], _: u64) -> Option<usize> {
            Some(c.len())
        }
        fn page_size(&self, e: u32) -> u32 {
            Fifo.page_size(e)
        }
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = start(&plain(3), &clock, &notifier, OutOfRange);
    let before = engine.snapshot().unwrap();
    assert_eq!(take(&engine), None);
    assert_eq!(engine.snapshot().unwrap(), before);
    assert!(engine.rights().unwrap().is_empty());
    engine.verify().unwrap();
}
