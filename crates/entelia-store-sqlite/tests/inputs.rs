//! The Worker's rule for inputs (engine.md §13): a commit lists only ids received under its own
//! right, each once, and has steps. A Worker that keeps it never gets an id back in `inputs_ignored`,
//! whatever happens meanwhile: restores, aliases bound to another executor, fenced inputs, lost
//! answers, another Engine. Each way of breaking it is ignored, with the commit applied.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, CommitResult, Engine, EngineError, InitialConfig, Outcome, ReleaseRequest,
};
use entelia_engine::notify::NoNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::{InputRow, ReadTx, Store, StoreFault, TxError};
use entelia_engine::{Cre, Identity, LocalStep, Payload};
use entelia_store_sqlite::{SqliteStore, SqliteTx};

/// A store that loses the answer of its next write transaction, after running it or without.
struct Lossy {
    inner: SqliteStore,
    lose: Mutex<Option<Lost>>,
}

#[derive(Clone, Copy, PartialEq)]
enum Lost {
    Applied,
    NotApplied,
}

impl Store for Lossy {
    type Read<'a> = SqliteTx<'a>;
    type Write<'a> = SqliteTx<'a>;

    fn read<T, E: From<StoreFault>>(
        &self,
        f: impl FnMut(&Self::Read<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        self.inner.read(f)
    }

    fn write<T, E: From<StoreFault>>(
        &self,
        f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        let lose = self.lose.lock().unwrap().take();
        let lost = || TxError::Indeterminate("lost".into());
        match lose {
            None => self.inner.write(f),
            Some(Lost::NotApplied) => Err(lost()),
            Some(Lost::Applied) => self.inner.write(f).and_then(|_| Err(lost())),
        }
    }
}

type TestEngine<'a> = Engine<Lossy, &'a ManualClock, NoNotifier, Fifo>;

const EXECUTORS: u64 = 3;

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn start(store: &SqliteStore, clock: &ManualClock) {
    let m0 = InitialConfig {
        executors: (0..EXECUTORS).map(|k| (k, Payload::single(b"e".to_vec()))).collect(),
        channels: vec![],
        exposure: (0..EXECUTORS).map(|k| (format!("x{k}"), k)).collect(),
    };
    Engine::<_, _, NoNotifier, _>::init(store, &Fifo, &clock, &m0).unwrap();
}

fn open(store: SqliteStore, clock: &ManualClock) -> TestEngine<'_> {
    Engine::open(Lossy { inner: store, lose: Mutex::new(None) }, clock, NoNotifier, Fifo).unwrap()
}

fn input(engine: &TestEngine<'_>, id: u64) -> InputRow {
    engine.store().read(|tx| tx.input(id)).unwrap().expect("inserted")
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}

/// An activation of a Worker that keeps the rule.
struct Activation {
    cre: Cre,
    x: u64,
    n: u64,
    data: Payload,
    /// Received under this right and not listed yet.
    received: BTreeSet<u64>,
    listed: BTreeSet<u64>,
}

impl Activation {
    fn acquire(engine: &TestEngine<'_>, cre: Cre) -> Activation {
        let r = AcquireRequest { classes: None, worker: "w".into(), executor: Some(cre), lease_ms: None };
        let a = engine.acquire(&r).unwrap().unwrap();
        let (received, listed) = Default::default();
        Activation { cre, x: a.x, n: 0, data: a.view.data, received, listed }
    }

    fn request(&self, steps: Vec<LocalStep>, inputs: Vec<u64>) -> CommitRequest {
        CommitRequest { executor: self.cre, worker: "w".into(), x: self.x, n: self.n, steps, inputs }
    }

    fn comp(&self) -> Vec<LocalStep> {
        vec![LocalStep::Comp { data: self.data.clone() }]
    }

    fn receive(&mut self, engine: &TestEngine<'_>) {
        for i in engine.pending_inputs(&self.cre, "w", self.x).unwrap() {
            assert!(!self.listed.contains(&i.id), "an input taken is not given again");
            self.received.insert(i.id);
        }
    }
}

#[derive(Default, Debug)]
struct Met {
    taken: u64,
    lost_applied: u64,
    lost_not_applied: u64,
    restored: u64,
    rebound: u64,
    fenced_out: u64,
}

/// Commits under the rule, sending the same request again until its outcome is known. `false`: the
/// right is gone.
fn commit(engines: &[TestEngine<'_>], a: &mut Activation, rng: &mut Rng, met: &mut Met) -> bool {
    let inputs: Vec<u64> = a.received.iter().copied().filter(|_| rng.below(3) > 0).collect();
    let request = a.request(a.comp(), inputs.clone());
    let at = loop {
        let engine = &engines[rng.below(engines.len() as u64) as usize];
        let lose = [Some(Lost::Applied), Some(Lost::NotApplied), None, None, None][rng.below(5) as usize];
        *engine.store().lose.lock().unwrap() = lose;
        match engine.commit(&request) {
            Ok(CommitResult { record, generation, inputs_ignored, .. }) => {
                assert_eq!(inputs_ignored, Vec::<u64>::new(), "{request:?}");
                break (record, generation);
            }
            Err(EngineError::OutcomeUnknown(_)) => {}
            Err(EngineError::StaleRight) => return false,
            Err(e) => panic!("{e:?}"),
        }
        // no answer: another Engine is asked
        match engines[rng.below(engines.len() as u64) as usize].outcome(a.x, a.n).unwrap() {
            Outcome::Applied { record, generation } => {
                assert!(lose == Some(Lost::Applied));
                met.lost_applied += 1;
                break (record, generation);
            }
            Outcome::NotApplied { possible: true } => met.lost_not_applied += 1,
            Outcome::NotApplied { possible: false } => return false,
            other => panic!("{other:?}"),
        }
    };
    for id in &inputs {
        assert_eq!(input(&engines[0], *id).taken, Some(at), "each taken by this commit");
        a.received.remove(id);
        a.listed.insert(*id);
        met.taken += 1;
    }
    a.n += 1;
    true
}

#[test]
fn a_worker_that_keeps_the_rule_never_gets_an_ignored_input() {
    let mut met = Met::default();
    for seed in 1..=12u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let clock = ManualClock::new(0);
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("i.db");
        let store = SqliteStore::create(&path).unwrap();
        start(&store, &clock);
        let engines: Vec<_> = (0..2).map(|_| open(SqliteStore::open(&path).unwrap(), &clock)).collect();
        let mut held: BTreeMap<Cre, Activation> = BTreeMap::new();
        for _ in 0..400 {
            let engine = &engines[rng.below(2) as usize];
            let cre = g(rng.below(EXECUTORS));
            match rng.below(14) {
                0..=3 => {
                    let (generation, _) = engine.position().unwrap();
                    let fence = (rng.below(2) == 0).then_some(generation);
                    match engine.submit_input(&format!("x{}", rng.below(EXECUTORS)), b"in", fence) {
                        Ok(_) | Err(EngineError::UnknownAlias) => {}
                        Err(e) => panic!("{e:?}"),
                    }
                }
                4 => {
                    let alias = format!("x{}", rng.below(EXECUTORS));
                    let to = (rng.below(4) > 0).then_some(cre);
                    met.rebound += u64::from(engine.set_exposure(&alias, to.as_ref()).is_ok());
                }
                5 => {
                    // the Worker is not told: its activations end at their next commit
                    if rng.below(4) == 0 {
                        let (_, length) = engine.position().unwrap();
                        engine.restore(length - rng.below(length.min(5) + 1)).unwrap();
                        met.restored += 1;
                        for id in 1..=engine.store().read(|tx| tx.last_input_id()).unwrap() {
                            let fence = input(engine, id).fence;
                            met.fenced_out += u64::from(fence.is_some_and(|g| g < met.restored));
                        }
                    }
                }
                6..=7 => {
                    if let Some(a) = held.remove(&cre) {
                        let r = ReleaseRequest {
                            executor: cre,
                            worker: "w".into(),
                            x: a.x,
                            retry_after_ms: None,
                        };
                        match engine.release(&r) {
                            Ok(()) | Err(EngineError::StaleRight) => {}
                            Err(e) => panic!("{e:?}"),
                        }
                    }
                }
                _ => {
                    let a = held.entry(cre).or_insert_with(|| {
                        engine.revoke(&cre).unwrap();
                        Activation::acquire(engine, cre)
                    });
                    let alive = match engine.pending_inputs(&cre, "w", a.x) {
                        Ok(_) if rng.below(3) > 0 => {
                            a.receive(engine);
                            true
                        }
                        Ok(_) => true,
                        // half the time it commits without knowing that its right is gone
                        Err(EngineError::StaleRight) => rng.below(2) == 0,
                        Err(e) => panic!("{e:?}"),
                    };
                    if !alive || !commit(&engines, a, &mut rng, &mut met) {
                        held.remove(&cre);
                    }
                }
            }
        }
        engines[0].verify().unwrap();
    }
    eprintln!("{met:?}");
    let Met { taken, lost_applied, lost_not_applied, restored, rebound, fenced_out } = met;
    let each = [taken, lost_applied, lost_not_applied, restored, rebound, fenced_out];
    assert!(each.iter().all(|n| *n > 20), "{each:?}");
}

/// Every way to break the rule: the commit is applied, the id comes back, and the input stays as it
/// was.
#[test]
fn an_input_listed_against_the_rule_is_ignored_and_the_commit_applied() {
    let clock = ManualClock::new(0);
    let store = SqliteStore::memory().unwrap();
    start(&store, &clock);
    let engine = open(store, &clock);
    let submit = |alias: &str, fence| engine.submit_input(alias, b"in", fence).unwrap();
    let fenced_out = submit("x0", Some(0));
    let first = submit("x0", None);
    engine.restore(0).unwrap();
    let mut a = Activation::acquire(&engine, g(0));
    let mut apply = |steps: Option<Vec<LocalStep>>, inputs: &[u64], ignored: &[u64]| {
        let before: Vec<_> =
            ignored.iter().map(|id| engine.store().read(|tx| tx.input(*id)).unwrap()).collect();
        let (_, length) = engine.position().unwrap();
        let r = a.request(steps.unwrap_or_else(|| a.comp()), inputs.to_vec());
        let done = engine.commit(&r).unwrap();
        assert_eq!((done.record, done.next.map(|(n, _)| n)), (length + 1, Some(a.n + 1)), "applied");
        assert_eq!(done.inputs_ignored, ignored);
        a.n += 1;
        for (id, before) in ignored.iter().zip(before) {
            assert_eq!(engine.store().read(|tx| tx.input(*id)).unwrap(), before);
        }
        (done.record, done.generation)
    };

    // fenced to a generation that a restore ended; never received, so listed from elsewhere
    apply(None, &[fenced_out], &[fenced_out]);
    // another executor's
    let others = submit("x1", None);
    apply(None, &[others], &[others]);
    // the alias names this executor now; the input is still the other's
    engine.set_exposure("x1", None).unwrap();
    engine.set_exposure("x0", None).unwrap();
    engine.set_exposure("x1", Some(&g(0))).unwrap();
    apply(None, &[others], &[others]);
    // with an empty commit, which takes no input
    apply(Some(vec![]), &[first], &[first]);
    // no such input
    apply(None, &[999], &[999]);
    // beside one that is listed by the rule, and twice in one commit: taken once
    let at = apply(None, &[first, others, first], &[others]);
    assert_eq!(input(&engine, first).taken, Some(at));
    // taken before
    apply(None, &[first], &[first]);
    assert_eq!(input(&engine, first).taken, Some(at));
    engine.verify().unwrap();
}
