//! `fair` says from when an executor may be offered (`scheduler.md` §3); what it means is the rule
//! here, asked of every executor at every acquire: not exposed, or with a pending input, or touched,
//! or its right not ended by a release without a hint, or idle for long enough; and no retry delay
//! running. The test keeps that rule
//! and compares: in random histories the same executors are eligible at every time, and an acquire
//! takes the same one.

use std::collections::{BTreeMap, BTreeSet};

use entelia_engine::clock::{Clock, ManualClock};
use entelia_engine::engine::{
    AcquireRequest, Activation, CommitRequest, Engine, EngineConfig, InitialChannel, InitialConfig,
    ReleaseRequest,
};
use entelia_engine::notify::NoNotifier;
use entelia_engine::scheduler::{
    Candidate, Classifier, Fair, OfferCause, OfferEvent, OfferFacts, OfferMeta, Scheduler,
};
use entelia_engine::store::{OfferWrite, ReadTx, Store, StoreFault};
use entelia_engine::{Cre, Identity, LocalStep, Payload};
use entelia_store_sqlite::SqliteStore;

const IDLE_MS: u64 = 100;
const MAX_RETRY_MS: u64 = 80;
const FAIR: Fair = Fair { idle_offer_interval_ms: IDLE_MS, max_retry_delay_ms: MAX_RETRY_MS };

const CLASSES: Classifier = Classifier {
    id: "eligibility",
    classify: |data| {
        ["a", "b", "c"].iter().find(|c| data.iter().any(|(m, _)| m == c.as_bytes())).map(|c| c.to_string())
    },
};

// ---- the rule, asked at each acquire ----------------------------------------------------------------

/// `fair`, with the key, the retry delay and the release without a hint the rule works on kept beside its own metadata, in
/// front of its state, so that they are in the same transactions.
#[derive(Clone, Copy)]
struct Watched(Fair);

/// What the rule keeps of the last `Offerable`.
#[derive(Clone, Copy, Default)]
struct Kept {
    key: u64,
    retry: Option<u64>,
    /// A release without a hint: there was nothing more to do.
    idle: bool,
}

fn unpack(state: &[u8]) -> (Kept, Vec<u8>) {
    if state.is_empty() {
        return (Kept::default(), Vec::new());
    }
    let int = |at: usize| u64::from_be_bytes(state[at..at + 8].try_into().unwrap());
    let kept = Kept { key: int(0), retry: (state[8] == 1).then(|| int(9)), idle: state[17] == 1 };
    (kept, state[18..].to_vec())
}

fn pack(kept: Kept, state: &[u8]) -> Vec<u8> {
    let mut out = kept.key.to_be_bytes().to_vec();
    out.push(kept.retry.is_some().into());
    out.extend(kept.retry.unwrap_or(0).to_be_bytes());
    out.push(kept.idle.into());
    out.extend(state);
    out
}

impl Scheduler for Watched {
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
        let (mut kept, state) = unpack(&meta.state);
        meta.state = state;
        self.0.on_event(event, facts, meta, now, seq);
        if let OfferEvent::Offerable { cause } = event {
            let retry = match cause {
                OfferCause::Released { retry_after_ms: Some(h) } => {
                    Some(now.saturating_add((*h).min(self.0.max_retry_delay_ms)))
                }
                _ => None,
            };
            let idle = matches!(cause, OfferCause::Released { retry_after_ms: None });
            kept = Kept { key: seq, retry, idle };
        }
        meta.state = pack(kept, &meta.state);
    }
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        self.0.select(candidates, now)
    }
    fn page_size(&self) -> u32 {
        self.0.page_size()
    }
}

/// What the rule knows of an executor that is executable and not held.
struct Offerable {
    kept: Kept,
    cre: Cre,
    /// Exposed, without a pending input, not touched: after a release without a hint the last
    /// acquire decides.
    idle_since: Option<u64>,
    /// The same, but its right ended another way: it does not wait.
    unfinished: bool,
}

fn offerable<T: ReadTx + ?Sized>(tx: &T, classes: Option<&[String]>) -> Result<Vec<Offerable>, StoreFault> {
    let generation = tx.meta()?.unwrap().generation;
    let mut all = Vec::new();
    for row in tx.all_executors()? {
        if row.executable
            && tx.right(&row.cre)?.is_none()
            && classes.is_none_or(|of| row.class.as_ref().is_some_and(|c| of.contains(c)))
        {
            let idle = tx.exposure_of(&row.cre)?.is_some()
                && tx.pending_input_count(&row.cre, generation)? == 0
                && !row.touched;
            let kept = unpack(&row.sched_state).0;
            let idle_since = row.last_acquired.filter(|_| idle && kept.idle);
            let unfinished = idle && !kept.idle && row.last_acquired.is_some();
            all.push(Offerable { kept, cre: row.cre, idle_since, unfinished });
        }
    }
    all.sort_by_key(|o| (o.kept.key, o.cre));
    Ok(all)
}

/// Whom the rule offers at `now`, in its order.
fn by_rule(all: &[Offerable], fair: Fair, now: u64) -> Vec<Cre> {
    all.iter()
        .filter(|o| o.kept.retry.is_none_or(|t| t <= now))
        .filter(|o| o.idle_since.is_none_or(|t| now >= t.saturating_add(fair.idle_offer_interval_ms)))
        .map(|o| o.cre)
        .collect()
}

// ---- Engines --------------------------------------------------------------------------------------

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, NoNotifier, Watched>;

fn config() -> EngineConfig {
    EngineConfig { checkpoint_interval_records: 0, classifier: CLASSES }
}

fn open<'a>(store: SqliteStore, clock: &'a ManualClock, fair: Fair) -> TestEngine<'a> {
    Engine::open_with(store, clock, NoNotifier, Watched(fair), config()).unwrap()
}

fn start<'a>(m0: &InitialConfig, clock: &'a ManualClock) -> TestEngine<'a> {
    let store = SqliteStore::memory().unwrap();
    TestEngine::init(&store, &Watched(FAIR), &clock, m0).unwrap();
    open(store, clock, FAIR)
}

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

/// `n` executors, of no class and of the classes a, b, c in turn, in a ring of channels; `exposed`
/// of them.
fn ring(n: u64, exposed: u64) -> InitialConfig {
    InitialConfig {
        executors: (0..n).map(|k| (k, p(&[["-", "a", "b", "c"][k as usize % 4]]))).collect(),
        channels: (0..n)
            .map(|k| InitialChannel {
                k,
                plus: (k, Payload::default()),
                minus: ((k + 1) % n, Payload::default()),
            })
            .collect(),
        exposure: (0..exposed).map(|k| (format!("x{k}"), k)).collect(),
    }
}

fn request(executor: Option<Cre>, classes: Option<&[&str]>) -> AcquireRequest {
    let classes = classes.map(|c| c.iter().map(|s| s.to_string()).collect());
    AcquireRequest { classes, worker: "w".into(), executor, lease_ms: None }
}

fn release(engine: &TestEngine<'_>, a: &Activation, retry_after_ms: Option<u64>) {
    let r = ReleaseRequest { executor: a.executor, worker: "w".into(), x: a.x, retry_after_ms };
    engine.release(&r).unwrap();
}

/// Asserts that the Engine offers whom the rule offers, now and at each time something may change.
fn compare(engine: &TestEngine<'_>, fair: Fair, now: u64, classes: Option<&[&str]>) -> Vec<Cre> {
    let classes: Option<Vec<String>> = classes.map(|c| c.iter().map(|s| s.to_string()).collect());
    let read = engine.store().read(|tx| {
        let all = offerable(tx, classes.as_deref())?;
        let mut times: BTreeSet<u64> = [now, u64::MAX >> 2].into();
        for o in &all {
            let idle = o.idle_since.map(|t| t + fair.idle_offer_interval_ms);
            for t in [o.kept.retry, idle].into_iter().flatten() {
                times.extend([t - 1, t]);
            }
        }
        for at in times.into_iter().filter(|t| *t >= now) {
            let offered = tx.offer_candidates(at, u32::MAX, classes.as_deref())?;
            let offered: Vec<Cre> = offered.into_iter().map(|e| e.cre).collect();
            assert_eq!(offered, by_rule(&all, fair, at), "at {at}, now {now}");
        }
        Ok::<_, StoreFault>(by_rule(&all, fair, now))
    });
    read.unwrap()
}

/// Compares, then acquires: the answer is the rule's first.
fn acquire(
    engine: &TestEngine<'_>,
    fair: Fair,
    clock: &ManualClock,
    classes: Option<&[&str]>,
) -> Option<Activation> {
    let eligible = compare(engine, fair, clock.now_ms(), classes);
    let a = engine.acquire(&request(None, classes)).unwrap();
    assert_eq!(a.as_ref().map(|a| a.executor), eligible.first().copied());
    a
}

// ---- random histories ------------------------------------------------------------------------------

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}

/// A commit: what arrived is read, a message may be written to a neighbour, the data stay.
fn commit(engine: &TestEngine<'_>, a: &mut Activation, rng: &mut Rng) {
    let data = a.view.data.clone();
    let mut steps = Vec::new();
    for (p, incoming) in &a.view.endpoints {
        if !incoming.is_empty() && rng.below(2) == 0 {
            steps.push(LocalStep::Read { p: *p, u: Payload::default(), v: incoming.clone() });
        }
    }
    let ends: Vec<_> = a.view.endpoints.keys().copied().collect();
    if rng.below(2) == 0 && !ends.is_empty() {
        let v = p(&["m"]);
        steps.push(LocalStep::Comp { data: data.checked_add(&v).unwrap() });
        let to = ends[rng.below(ends.len() as u64) as usize];
        steps.push(LocalStep::Write { p: to, d0: data, v });
    } else {
        steps.push(LocalStep::Comp { data });
    }
    if rng.below(3) == 0 {
        steps.clear(); // declares
    }
    let inputs = engine.pending_inputs(&a.executor, "w", a.x).unwrap();
    let inputs = inputs.iter().map(|i| i.id).filter(|_| rng.below(3) > 0).collect();
    let r = CommitRequest { executor: a.executor, worker: "w".into(), x: a.x, n: a.n, steps, inputs };
    let next = engine.commit(&r).unwrap().next.unwrap();
    (a.n, a.view) = next;
}

/// What the histories met, so that a change which stops them from meeting it is noticed.
#[derive(Default, Debug)]
struct Met {
    acquired: u64,
    nothing: u64,
    waiting_idle: u64,
    unfinished: u64,
    restored: u64,
}

fn history(seed: u64, steps: u64, engines: &[TestEngine<'_>], clock: &ManualClock, met: &mut Met) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut held: BTreeMap<Cre, Activation> = BTreeMap::new();
    for _ in 0..steps {
        let engine = &engines[rng.below(engines.len() as u64) as usize];
        let some = |rng: &mut Rng| g(rng.below(8));
        match rng.below(20) {
            0..=6 => {
                let of: Option<&[&str]> =
                    [None, None, Some(&["a"][..]), Some(&["b", "c"][..]), Some(&["none"][..])]
                        [rng.below(5) as usize];
                match acquire(engine, FAIR, clock, of) {
                    Some(a) => {
                        met.acquired += 1;
                        held.insert(a.executor, a);
                    }
                    None => met.nothing += 1,
                }
            }
            7..=8 => {
                let key = held.keys().nth(rng.below(held.len().max(1) as u64) as usize).copied();
                if let Some(a) = key.and_then(|k| held.get_mut(&k)) {
                    commit(engine, a, &mut rng);
                }
            }
            9..=12 => {
                let key = held.keys().nth(rng.below(held.len().max(1) as u64) as usize).copied();
                if let Some(a) = key.and_then(|k| held.remove(&k)) {
                    let hint = [None, Some(0), Some(30), Some(50), Some(500)][rng.below(5) as usize];
                    release(engine, &a, hint);
                }
            }
            13 => {
                let cre = some(&mut rng);
                engine.revoke(&cre).unwrap();
                held.remove(&cre);
            }
            14..=15 => {
                let _ = engine.submit_input(&format!("x{}", rng.below(5)), b"in", None);
            }
            16 => {
                let to = (rng.below(3) > 0).then(|| some(&mut rng));
                let _ = engine.set_exposure(&format!("x{}", rng.below(5)), to.as_ref());
            }
            17 if rng.below(8) == 0 => {
                let (_, length) = engine.position().unwrap();
                engine.restore(length - rng.below(length.min(6) + 1)).unwrap();
                held.clear();
                met.restored += 1;
            }
            _ => clock.advance(rng.below(60)),
        }
        compare(engine, FAIR, clock.now_ms(), None);
        let (now, all) = (clock.now_ms(), engine.store().read(|tx| offerable(tx, None)).unwrap());
        let waits = |o: &&Offerable| o.idle_since.is_some_and(|t| t + IDLE_MS > now);
        met.waiting_idle += all.iter().filter(waits).count() as u64;
        met.unfinished += all.iter().filter(|o| o.unfinished && o.kept.retry.is_none()).count() as u64;
    }
    engines[0].verify().unwrap();
}

#[test]
fn random_histories_offer_whom_the_rule_offers() {
    let mut met = Met::default();
    for seed in 1..=60 {
        let clock = ManualClock::new(1_000);
        history(seed, 300, &[start(&ring(8, 4), &clock)], &clock, &mut met);
    }
    eprintln!("{met:?}");
    let each = [met.acquired, met.nothing, met.waiting_idle, met.unfinished, met.restored];
    assert!(each.iter().all(|n| *n > 50), "{met:?}");
}

/// Several Engines on one store: the times one wrote serve the others.
#[test]
fn random_histories_of_several_engines() {
    let mut met = Met::default();
    for seed in 101..=106 {
        let clock = ManualClock::new(1_000);
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("e.db");
        let store = SqliteStore::create(&path).unwrap();
        TestEngine::init(&store, &Watched(FAIR), &&clock, &ring(8, 4)).unwrap();
        let engines: Vec<_> = (0..3).map(|_| open(SqliteStore::open(&path).unwrap(), &clock, FAIR)).collect();
        history(seed, 200, &engines, &clock, &mut met);
    }
    assert!(met.acquired > 50 && met.waiting_idle > 50, "{met:?}");
}

// ---- named cases -----------------------------------------------------------------------------------

/// 10,000 idle executors of four kinds become due at once. Workers of class a and of b and c
/// together acquire in turn: each acquire takes one of its classes, none is passed over, and those
/// of no class, which nobody here asks for, hide nobody.
#[test]
fn ten_thousand_due_at_once() {
    const N: u64 = 10_000;
    let clock = ManualClock::new(1_000);
    let m0 = InitialConfig { channels: vec![], ..ring(N, N) };
    let engine = start(&m0, &clock);
    for k in 0..N {
        let a = engine.acquire(&request(Some(g(k)), None)).unwrap().unwrap();
        release(&engine, &a, None);
    }
    assert!(acquire(&engine, FAIR, &clock, None).is_none(), "all idle");
    clock.advance(IDLE_MS - 1);
    assert!(acquire(&engine, FAIR, &clock, Some(&["a"])).is_none(), "a millisecond early");
    clock.advance(1);
    assert_eq!(compare(&engine, FAIR, clock.now_ms(), None).len() as u64, N);

    let mut taken: [Vec<Cre>; 2] = Default::default();
    for i in 0..N * 3 / 4 + 4 {
        let turn = (i % 3 > 0) as usize;
        let of: &[&str] = [&["a"][..], &["b", "c"][..]][turn];
        taken[turn].extend(engine.acquire(&request(None, Some(of))).unwrap().map(|a| a.executor));
    }
    let kind = |of: &[u64]| (0..N).filter(|k| of.contains(&(k % 4))).map(g).collect::<Vec<_>>();
    assert_eq!(taken, [kind(&[1]), kind(&[2, 3])]);
    assert_eq!(compare(&engine, FAIR, clock.now_ms(), None), kind(&[0]));
}

/// Work that never stops: plain executors are offerable again as soon as they are released. One
/// that becomes eligible is acquired after those ahead of it, whoever comes after.
#[test]
fn work_that_never_stops_passes_nobody_over() {
    const N: u64 = 24;
    let clock = ManualClock::new(1_000);
    let engine = start(&ring(N, 8), &clock);
    let mut since: BTreeMap<Cre, u64> = BTreeMap::new();
    let mut idle_taken = 0;
    for i in 0..4_000u64 {
        for cre in compare(&engine, FAIR, clock.now_ms(), None) {
            since.entry(cre).or_insert(i);
        }
        let a = acquire(&engine, FAIR, &clock, None).expect("plain work is always there");
        let waited = i - since.remove(&a.executor).unwrap();
        assert!(waited < N, "{:?} waited {waited} acquires", a.executor);
        idle_taken += u64::from(a.executor < g(8));
        release(&engine, &a, (i % 7 == 0).then_some(20));
        clock.advance(1);
    }
    assert!(idle_taken > 8 * 4_000 / (IDLE_MS + N) / 2, "{idle_taken}");
}

#[test]
fn an_input_does_not_end_a_retry_delay() {
    let clock = ManualClock::new(1_000);
    let engine = start(&ring(1, 1), &clock);
    let offered = |classes| acquire(&engine, FAIR, &clock, classes);
    let a = offered(None).unwrap();
    release(&engine, &a, Some(50));
    clock.advance(10);
    engine.submit_input("x0", b"in", None).unwrap();
    clock.advance(39);
    assert!(offered(None).is_none());
    clock.advance(1);
    let a = offered(None).expect("the input waits, the delay is over");

    // Released with the input still pending: at once. Then without: after the interval, which a
    // longer exposure does not shorten and unbinding ends.
    release(&engine, &a, None);
    let mut a = offered(None).unwrap();
    let inputs = engine.pending_inputs(&a.executor, "w", a.x).unwrap().iter().map(|i| i.id).collect();
    let steps = vec![LocalStep::Comp { data: a.view.data.clone() }];
    let r = CommitRequest { executor: a.executor, worker: "w".into(), x: a.x, n: a.n, steps, inputs };
    a.n = engine.commit(&r).unwrap().next.unwrap().0;
    release(&engine, &a, None);
    clock.advance(50);
    assert!(offered(None).is_none(), "the interval is not over");
    engine.set_exposure("y", Some(&g(0))).unwrap_err();
    engine.set_exposure("x0", None).unwrap();
    let a = offered(None).expect("not exposed");
    release(&engine, &a, None);
    engine.set_exposure("y", Some(&g(0))).unwrap();
    clock.advance(99);
    assert!(offered(None).is_none());
    clock.advance(1);
    assert!(offered(None).is_some());
}

/// A right that ended before its Worker said there was nothing to do: the exposed executor may have
/// work left, committed and unfinished, so it is offered at once, or after the delay asked for.
/// Binding an alias again, or an Engine that opens the store, does not make it wait either.
#[test]
fn unfinished_work_does_not_wait_for_the_interval() {
    let clock = ManualClock::new(1_000);
    let engine = start(&ring(1, 1), &clock);
    let offered = || acquire(&engine, FAIR, &clock, None);
    let commit_one = |a: &Activation| {
        let steps = vec![LocalStep::Comp { data: a.view.data.clone() }];
        let r =
            CommitRequest { executor: a.executor, worker: "w".into(), x: a.x, n: a.n, steps, inputs: vec![] };
        engine.commit(&r).unwrap();
    };

    let leased = AcquireRequest { lease_ms: Some(10), ..request(None, None) };
    commit_one(&engine.acquire(&leased).unwrap().unwrap());
    clock.advance(10);
    assert_eq!(engine.expire_leases().unwrap(), [g(0)]);
    engine.set_exposure("x0", None).unwrap();
    engine.set_exposure("x0", Some(&g(0))).unwrap();
    commit_one(&offered().expect("its lease expired"));

    assert!(engine.revoke(&g(0)).unwrap());
    let a = offered().expect("revoked");
    commit_one(&a);

    release(&engine, &a, Some(0));
    let a = offered().expect("it asked to go on at once");
    release(&engine, &a, Some(30));
    clock.advance(29);
    assert!(offered().is_none(), "the delay asked for");
    clock.advance(1);
    offered().expect("the delay is over, whatever the interval");

    engine.restore(engine.position().unwrap().1).unwrap();
    let a = offered().expect("restored");
    release(&engine, &a, None);
    assert!(offered().is_none(), "nothing more to do: the interval");
    clock.advance(IDLE_MS);
    assert!(offered().is_some());
}

#[test]
fn a_restore_offers_everyone_at_once() {
    let clock = ManualClock::new(1_000);
    let engine = start(&ring(8, 8), &clock);
    for _ in 0..8 {
        let a = acquire(&engine, FAIR, &clock, None).unwrap();
        release(&engine, &a, Some(70));
    }
    assert!(acquire(&engine, FAIR, &clock, None).is_none());
    engine.restore(0).unwrap();
    for k in 0..8 {
        assert_eq!(acquire(&engine, FAIR, &clock, None).map(|a| a.executor), Some(g(k)));
    }
}

/// An Engine that opens a store written under another interval, or by an Engine that kept no times
/// for idle executors, offers by its own rule from the start.
#[test]
fn opening_a_store_works_the_times_out_again() {
    let clock = ManualClock::new(1_000);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("e.db");
    let store = SqliteStore::create(&path).unwrap();
    TestEngine::init(&store, &Watched(FAIR), &&clock, &ring(8, 4)).unwrap();
    let reopen = |fair| open(SqliteStore::open(&path).unwrap(), &clock, fair);
    let engine = reopen(FAIR);
    for k in 0..8 {
        let a = acquire(&engine, FAIR, &clock, None).unwrap();
        release(&engine, &a, (k % 2 == 0).then_some(60));
    }
    drop(engine);
    for idle_offer_interval_ms in [1_000, 20, 70, 100] {
        let fair = Fair { idle_offer_interval_ms, ..FAIR };
        compare(&reopen(fair), fair, clock.now_ms(), None);
        compare(&reopen(fair), fair, clock.now_ms(), Some(&["a", "c"]));
    }
    // as an Engine before this rule kept them: the retry delay is `not_before`, and nothing else is
    // there, so nobody is known to be idle
    let written = store.write(|tx| {
        for row in tx.all_executors()? {
            let (kept, _) = unpack(&row.sched_state);
            let kept = Kept { idle: false, ..kept };
            tx.put_offer(
                &row.cre,
                &OfferMeta { key: kept.key, not_before: kept.retry, state: pack(kept, &[]) },
            )?;
        }
        Ok::<_, StoreFault>(())
    });
    written.unwrap();
    let engine = reopen(FAIR);
    compare(&engine, FAIR, clock.now_ms(), None);
    clock.advance(60);
    compare(&engine, FAIR, clock.now_ms(), None);
}
