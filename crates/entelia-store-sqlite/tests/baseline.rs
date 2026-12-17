//! The Engine's recorded behaviour: deterministic command sequences with a fixed clock, replayed
//! and compared step by step with `tests/baseline/`. A change of the Engine's structure changes
//! nothing here.
//!
//! - `engine.txt`: for each step, a digest of the command, its answer or refusal, the notices it
//!   sent and every row of the store but the scheduling policy's own: state, declarations,
//!   journal, rights, receipts, checkpoints, credentials, exposures, inputs, outputs, and the order
//!   in which the executors are offered.
//! - `offers.txt`: for each step, a digest of the policy's own metadata (key, time, state) and of
//!   the event counter. Another scheduling representation may change it, and nothing else.
//!
//! The first difference is printed with its command, answer and rows. To see what it was before:
//! run `ENTELIA_BASELINE_DUMP=<dir>` on both builds and compare the directories. To record
//! again: `ENTELIA_BASELINE=record`; `record-offers` rewrites `offers.txt` only, and only if
//! `engine.txt` still holds.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{Debug, Write as _};
use std::path::PathBuf;

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, Activation, CommitRequest, CommitResult, Engine, EngineConfig, EngineError,
    HeartbeatRequest, InitialChannel, InitialConfig, OutputRequest, ReleaseRequest,
};
use entelia_engine::notify::{Notice, RecordingNotifier};
use entelia_engine::scheduler::{Classifier, Fair, Fifo, Scheduler};
use entelia_engine::store::{ReadTx, Store, StoreFault};
use entelia_engine::{ChannelName, Cre, Endpoint, Identity, LocalStep, Payload, Sign, View};
use entelia_store_sqlite::SqliteStore;
use sha2::{Digest, Sha256};

#[path = "../../entelia-engine/tests/common/mod.rs"]
mod common;

/// The class of an executor: the first of `a`, `b` its data holds.
const CLASSES: Classifier = Classifier {
    id: "baseline",
    classify: |data| {
        ["a", "b"].iter().find(|c| data.iter().any(|(m, _)| m == c.as_bytes())).map(|c| c.to_string())
    },
};

const FAIR: Fair = Fair { idle_offer_interval_ms: 100, max_retry_delay_ms: 80 };

struct Step {
    text: String,
    offers: String,
}

/// One sequence against one Engine.
struct Run<P: Scheduler> {
    name: String,
    clock: &'static ManualClock,
    notifier: &'static RecordingNotifier,
    engine: Engine<SqliteStore, &'static ManualClock, &'static RecordingNotifier, P>,
    steps: Vec<Step>,
    /// Every executor ever live: an ended one keeps its outputs.
    seen: BTreeSet<Cre>,
    refusals: BTreeSet<&'static str>,
}

impl<P: Scheduler> Run<P> {
    fn new(name: &str, m0: &InitialConfig, policy: P) -> Self {
        let clock: &'static ManualClock = Box::leak(Box::new(ManualClock::new(1_000)));
        let notifier: &'static RecordingNotifier = Box::leak(Box::default());
        let store = SqliteStore::memory().unwrap();
        Engine::<_, _, &RecordingNotifier, _>::init(&store, &policy, &clock, m0).unwrap();
        let config = EngineConfig { checkpoint_interval_records: 0, classifier: CLASSES };
        let engine = Engine::open_with(store, clock, notifier, policy, config).unwrap();
        let mut run = Run {
            name: name.into(),
            clock,
            notifier,
            engine,
            steps: Vec::new(),
            seen: BTreeSet::new(),
            refusals: BTreeSet::new(),
        };
        run.log("init".into(), &());
        run
    }

    /// Records one command with its answer, the notices and the rows after it.
    fn log(&mut self, command: String, answer: &impl Debug) {
        // the wake-ups: a notice of another kind wakes nobody
        let notices: Vec<Notice> = self
            .notifier
            .take()
            .into_iter()
            .filter(|n| matches!(n, Notice::Offerable | Notice::InputPending { .. }))
            .collect();
        let mut text = format!("{command}\n-> {answer:?}\nnotices {notices:?}\n");
        let mut offers = String::new();
        self.rows(&mut text, &mut offers);
        self.steps.push(Step { text, offers });
    }

    fn done<T: Debug>(&mut self, command: String, answer: Result<T, EngineError>) -> Option<T> {
        self.log(command, &answer);
        match answer {
            Ok(value) => Some(value),
            Err(error) => {
                self.refusals.insert(error.code());
                None
            }
        }
    }

    fn rows(&mut self, text: &mut String, offers: &mut String) {
        let seen = &mut self.seen;
        self.engine
            .store()
            .read(|tx| {
                let mut meta = tx.meta()?.unwrap();
                writeln!(offers, "next_seq {}", meta.next_seq).unwrap();
                meta.next_seq = 0;
                writeln!(text, "{meta:?}").unwrap();
                let executors = tx.all_executors()?;
                let mut order = Vec::new();
                for mut e in executors {
                    seen.insert(e.cre);
                    writeln!(offers, "{:?} {:?} {:?} {:?}", e.cre, e.offer_key, e.not_before, e.sched_state)
                        .unwrap();
                    if e.executable && tx.right(&e.cre)?.is_none() {
                        order.push((e.offer_key, e.cre));
                    }
                    (e.offer_key, e.not_before) = (None, None);
                    e.sched_state.clear();
                    writeln!(text, "{e:?}").unwrap();
                }
                order.sort();
                writeln!(text, "offered in order {:?}", order.iter().map(|o| o.1).collect::<Vec<_>>())
                    .unwrap();
                writeln!(text, "executable {:?}", tx.executable_executors()?).unwrap();
                for row in tx.all_channels()? {
                    writeln!(text, "{row:?}").unwrap();
                }
                for row in tx.all_rights()? {
                    writeln!(text, "{row:?}").unwrap();
                }
                for row in tx.records(0, u64::MAX)? {
                    writeln!(text, "{row:?}").unwrap();
                }
                for x in 0..meta.next_right {
                    for n in 0.. {
                        let Some(receipt) = tx.receipt(x, n)? else { break };
                        writeln!(text, "{receipt:?}").unwrap();
                    }
                }
                let mut below = u64::MAX;
                while let Some(c) = tx.checkpoint_at_or_before(below)? {
                    writeln!(text, "checkpoint {} {}", c.index, digest(&c.state)).unwrap();
                    let Some(next) = c.index.checked_sub(1) else { break };
                    below = next;
                }
                writeln!(text, "{:?}\n{:?}", tx.credentials()?, tx.exposures()?).unwrap();
                for id in 0..=tx.last_input_id()? {
                    writeln!(text, "{:?}", tx.input(id)?).unwrap();
                }
                for cre in seen.iter() {
                    for output in tx.outputs(cre, 0, u32::MAX)? {
                        writeln!(text, "{output:?}").unwrap();
                    }
                }
                Ok::<_, StoreFault>(())
            })
            .unwrap();
    }

    // ---- commands ---------------------------------------------------------------------------

    fn acquire(
        &mut self,
        credential: Option<&str>,
        worker: &str,
        executor: Option<Cre>,
        lease_ms: Option<u64>,
        classes: Option<&[&str]>,
    ) -> Option<Activation> {
        let classes = classes.map(|c| c.iter().map(|s| s.to_string()).collect());
        let r = AcquireRequest { worker: worker.into(), executor, lease_ms, classes };
        let answer = self.engine.acquire_as(credential, &r);
        self.done(format!("acquire as {credential:?} {r:?}"), answer).flatten()
    }

    /// An offered acquire by `w`, unleased.
    fn take(&mut self) -> Option<Activation> {
        self.acquire(None, "w", None, None, None)
    }

    fn named(&mut self, cre: Cre) -> Option<Activation> {
        self.acquire(None, "w", Some(cre), None, None)
    }

    fn commit(&mut self, credential: Option<&str>, r: CommitRequest) -> Option<CommitResult> {
        let answer = self.engine.commit_as(credential, &r);
        self.done(format!("commit as {credential:?} {r:?}"), answer)
    }

    fn release(
        &mut self,
        credential: Option<&str>,
        executor: Cre,
        worker: &str,
        x: u64,
        hint: Option<u64>,
    ) -> Option<()> {
        let r = ReleaseRequest { executor, worker: worker.into(), x, retry_after_ms: hint };
        let answer = self.engine.release_as(credential, &r);
        self.done(format!("release as {credential:?} {r:?}"), answer)
    }

    fn heartbeat(&mut self, credential: Option<&str>, worker: &str, rights: Vec<(Cre, u64)>, lease_ms: u64) {
        let r = HeartbeatRequest { worker: worker.into(), rights, lease_ms };
        let answer = self.engine.heartbeat_as(credential, &r);
        self.done(format!("heartbeat as {credential:?} {r:?}"), answer);
    }

    fn wait(&mut self, ms: u64) {
        self.clock.advance(ms);
        self.log(format!("wait {ms}"), &());
    }

    fn revoke(&mut self, cre: Cre, x: Option<u64>) {
        let answer = self.engine.revoke_if(&cre, x);
        self.done(format!("revoke {cre:?} {x:?}"), answer);
    }

    fn expire(&mut self, cre: Cre, x: u64) {
        let answer = self.engine.expire(&cre, x);
        self.done(format!("expire {cre:?} {x}"), answer);
    }

    fn expire_leases(&mut self) {
        let answer = self.engine.expire_leases();
        self.done("expire leases".into(), answer);
    }

    fn restore(&mut self, prefix: u64, generation: Option<u64>) {
        let answer = self.engine.restore_if(prefix, generation);
        self.done(format!("restore {prefix} {generation:?}"), answer);
    }

    fn forget(&mut self, before: u64, generation: u64) {
        let answer = self.engine.forget(before, generation);
        self.done(format!("forget {before} {generation}"), answer);
    }

    fn checkpoint(&mut self) {
        let answer = self.engine.checkpoint();
        self.done("checkpoint".into(), answer);
    }

    fn outcome(&mut self, credential: Option<&str>, x: u64, n: u64) {
        let answer = self.engine.outcome_as(credential, x, n);
        self.done(format!("outcome as {credential:?} {x} {n}"), answer);
    }

    fn add_credential(&mut self, name: &str, token: u8, classes: Option<&[&str]>) {
        let classes: Option<Vec<String>> = classes.map(|c| c.iter().map(|s| s.to_string()).collect());
        let answer = self.engine.add_credential(name, &[token; 32], classes.as_deref());
        self.done(format!("add credential {name} {token} {classes:?}"), answer);
    }

    fn disable(&mut self, name: &str) {
        let answer = self.engine.disable_credential(name);
        self.done(format!("disable {name}"), answer);
    }

    fn disable_all(&mut self) {
        let answer = self.engine.disable_all_credentials();
        self.done("disable all".into(), answer);
    }

    fn expose(&mut self, alias: &str, cre: Option<Cre>) {
        let answer = self.engine.set_exposure(alias, cre.as_ref());
        self.done(format!("expose {alias} {cre:?}"), answer);
    }

    fn claim(&mut self, alias: &str, cre: Cre, worker: &str, x: u64) {
        let answer = self.engine.claim_exposure(alias, &cre, worker, x);
        self.done(format!("claim {alias} {cre:?} {worker} {x}"), answer);
    }

    fn submit(&mut self, alias: &str, body: &[u8], fence: Option<u64>) -> Option<u64> {
        let answer = self.engine.submit_input(alias, body, fence);
        self.done(format!("submit {alias} {body:?} {fence:?}"), answer)
    }

    fn pending(&mut self, credential: Option<&str>, cre: Cre, worker: &str, x: u64) -> Vec<u64> {
        let answer = self.engine.pending_inputs_as(credential, &cre, worker, x);
        let inputs = self.done(format!("pending as {credential:?} {cre:?} {worker} {x}"), answer);
        inputs.unwrap_or_default().into_iter().map(|i| i.id).collect()
    }

    fn input_status(&mut self, alias: &str, id: u64) {
        let answer = self.engine.input_status(alias, id);
        self.done(format!("input status {alias} {id}"), answer);
    }

    fn post(&mut self, credential: Option<&str>, executor: Cre, worker: &str, x: u64, key: &str) {
        let r = OutputRequest { executor, worker: worker.into(), x, key: key.into(), body: b"out".to_vec() };
        let answer = self.engine.post_output_as(credential, &r);
        self.done(format!("post as {credential:?} {r:?}"), answer);
    }

    fn outputs(&mut self, alias: &str) {
        let answer = self.engine.outputs(alias, 0, 10);
        self.done(format!("outputs {alias}"), answer);
    }

    fn ack(&mut self, alias: &str, through: u64) {
        let answer = self.engine.ack_outputs(alias, through);
        self.done(format!("ack {alias} {through}"), answer);
    }

    /// The reads that answer for the whole state.
    fn inspect(&mut self) {
        let inspection = self.engine.inspect();
        self.done("inspect".into(), inspection);
        let snapshot = self.engine.snapshot();
        self.done("snapshot".into(), snapshot);
        let credentials = self.engine.credentials();
        self.done("credentials".into(), credentials);
        let exposures = self.engine.exposures();
        self.done("exposures".into(), exposures);
        let verified = self.engine.verify();
        assert!(verified.is_ok(), "{}: {verified:?}", self.name);
    }
}

// ---- values -----------------------------------------------------------------------------------

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

fn plus(chan: ChannelName) -> Endpoint {
    Endpoint::new(chan, Sign::Plus)
}

fn minus(chan: ChannelName) -> Endpoint {
    Endpoint::new(chan, Sign::Minus)
}

fn request(a: &Activation, n: u64, steps: Vec<LocalStep>) -> CommitRequest {
    CommitRequest { executor: a.executor, worker: "w".into(), x: a.x, n, steps, inputs: vec![] }
}

/// The steps that put `v` into the data and write it through `at`.
fn send(view: &View, at: Endpoint, v: &[&str]) -> Vec<LocalStep> {
    let v = p(v);
    let d0 = view.data.clone();
    vec![LocalStep::Comp { data: d0.checked_add(&v).unwrap() }, LocalStep::Write { p: at, d0, v }]
}

/// A ring of four executors, `ring` of them exposed, and two executors without an endpoint.
fn m0() -> InitialConfig {
    InitialConfig {
        executors: vec![
            (0, p(&["a"])),
            (1, p(&["b"])),
            (2, p(&["a", "b"])),
            (3, p(&["c"])),
            (4, p(&["b"])),
            (5, p(&[])),
        ],
        channels: vec![
            InitialChannel { k: 0, plus: (0, p(&["a"])), minus: (1, p(&[])) },
            InitialChannel { k: 1, plus: (1, p(&[])), minus: (2, p(&["b"])) },
            InitialChannel { k: 2, plus: (2, p(&[])), minus: (3, p(&[])) },
            InitialChannel { k: 3, plus: (3, p(&["a", "b"])), minus: (0, p(&[])) },
        ],
        exposure: vec![("x0".into(), 0), ("x4".into(), 4)],
    }
}

// ---- handwritten sequences --------------------------------------------------------------------

/// Every refusal a request can meet, each changing nothing.
fn refusals() -> Run<Fair> {
    let mut r = Run::new("refusals", &m0(), FAIR);
    r.named(g(99));
    let a = r.named(g(0)).unwrap();
    r.named(g(0));
    let idle = r.named(g(3)).unwrap();
    r.commit(None, request(&idle, 0, vec![]));
    r.release(None, g(3), "w", idle.x, None);
    r.named(g(3));
    let view = a.view.clone();
    let (own, far) = (plus(ChannelName::Init(0)), plus(ChannelName::Init(1)));
    let big = Payload::from_pairs([(b"a".to_vec(), u64::MAX)]).unwrap();
    let illegal = [
        vec![LocalStep::Write { p: far, d0: view.data.clone(), v: p(&[]) }],
        vec![LocalStep::Write { p: own, d0: p(&["z"]), v: p(&[]) }],
        vec![LocalStep::Read { p: own, u: p(&["z"]), v: p(&[]) }],
        vec![LocalStep::Spawn { v: p(&["z"]), e: ChannelName::Init(9), sigma: Sign::Plus }],
        vec![LocalStep::Spawn { v: p(&[]), e: ChannelName::Init(0), sigma: Sign::Plus }],
        vec![LocalStep::Dup { q: far, f: ChannelName::Init(9), sigma: Sign::Plus }],
        vec![LocalStep::Dup { q: own, f: ChannelName::Init(3), sigma: Sign::Plus }],
        vec![LocalStep::Xfer { p: own, q: far }],
        vec![LocalStep::Close { e: ChannelName::Init(0) }],
        vec![LocalStep::Term],
        vec![LocalStep::Comp { data: p(&["z"]) }, LocalStep::Comp { data: p(&[]) }, LocalStep::Term],
    ];
    for steps in illegal {
        r.commit(None, request(&a, 0, steps));
    }
    let over = vec![
        LocalStep::Comp { data: big.clone() },
        LocalStep::Write { p: own, d0: p(&[]), v: big.clone() },
        LocalStep::Comp { data: big.clone() },
        LocalStep::Write { p: own, d0: p(&[]), v: big },
    ];
    r.commit(None, request(&a, 0, over));
    // another number, identity, worker
    r.commit(None, request(&a, 1, vec![]));
    r.commit(None, CommitRequest { x: a.x + 7, ..request(&a, 0, vec![]) });
    r.commit(None, CommitRequest { worker: "v".into(), ..request(&a, 0, vec![]) });
    r.release(None, g(0), "v", a.x, None);
    r.release(None, g(1), "w", a.x, None);
    r.pending(None, g(0), "v", a.x);
    r.post(None, g(0), "v", a.x, "k");
    // history
    r.restore(99, None);
    r.restore(0, Some(9));
    r.forget(99, 0);
    r.forget(0, 9);
    r.outcome(None, 0, 5);
    // the external boundary
    r.expose("x0", Some(g(99)));
    r.expose("y", Some(g(0)));
    r.claim("x4", g(0), "w", a.x);
    r.claim("y", g(0), "w", a.x);
    r.claim("x0", g(0), "v", a.x);
    r.submit("none", b"i", None);
    r.submit("x0", b"i", Some(3));
    r.input_status("x0", 42);
    r.outputs("none");
    r.ack("none", 1);
    // credentials
    r.add_credential("c", 1, Some(&["a"]));
    r.add_credential("c", 2, None);
    r.add_credential("d", 1, None);
    r.add_credential("a/b", 3, None);
    r.add_credential("e", 3, Some(&[]));
    r.disable("none");
    r.commit(Some("c"), request(&a, 0, vec![]));
    r.release(Some("c"), g(0), "w", a.x, None);
    r.pending(Some("c"), g(0), "w", a.x);
    r.post(Some("c"), g(0), "w", a.x, "k");
    r.heartbeat(Some("c"), "w", vec![(g(0), a.x)], 10);
    r.disable("c");
    r.acquire(Some("c"), "c", None, None, None);
    r.commit(Some("c"), request(&a, 0, vec![]));
    r.release(Some("c"), g(0), "w", a.x, None);
    r.pending(Some("c"), g(0), "w", a.x);
    r.post(Some("c"), g(0), "w", a.x, "k");
    r.heartbeat(Some("c"), "w", vec![(g(0), a.x)], 10);
    r.outcome(Some("c"), a.x, 0);
    r.inspect();
    let kinds: BTreeSet<&str> = [
        "not_live",
        "right_held",
        "not_executable",
        "stale_right",
        "illegal_step",
        "limit_exceeded",
        "bad_prefix",
        "generation_changed",
        "unknown_alias",
        "unknown_input",
        "alias_in_use",
        "forbidden",
        "exists",
        "unknown_credential",
        "invalid_credential",
    ]
    .into();
    assert_eq!(r.refusals, kinds, "every kind of refusal is in the record");
    r
}

/// Each kind of step, several steps and several commits in one activation, empty commits between.
fn steps() -> Run<Fair> {
    let mut r = Run::new("steps", &m0(), FAIR);
    let a = r.named(g(0)).unwrap();
    let (new, dup) = (ChannelName::Init(20), ChannelName::Init(21));
    let own = plus(ChannelName::Init(0));
    let mut first = send(&a.view, own, &["m1", "m2"]);
    first.push(LocalStep::Spawn { v: p(&["a"]), e: new, sigma: Sign::Plus });
    first.push(LocalStep::Dup { q: own, f: dup, sigma: Sign::Minus });
    let done = r.commit(None, request(&a, 0, first)).unwrap();
    let (n, view) = done.next.unwrap();
    // an empty commit in the middle keeps the right and its view
    let (n, view) = r.commit(None, request(&a, n, vec![])).unwrap().next.map(|(m, _)| (m, view)).unwrap();
    let to_child = *view
        .endpoints
        .keys()
        .find(|e| matches!(e.chan, ChannelName::Alloc { i: 3, .. }))
        .expect("the spawned channel");
    let given = *view.endpoints.keys().find(|e| matches!(e.chan, ChannelName::Alloc { i: 4, .. })).unwrap();
    let mut second = send(&view, to_child, &["hello"]);
    second.push(LocalStep::Xfer { p: given, q: to_child });
    let (n, _) = r.commit(None, request(&a, n, second)).unwrap().next.unwrap();
    r.commit(None, request(&a, n, vec![LocalStep::Comp { data: p(&["b"]) }]));
    r.release(None, g(0), "w", a.x, None);
    // the child reads its message, closes a channel it owns both ends of, declares, is touched
    let child = Identity::At { generation: 0, record: 1, step: 3 };
    let c = r.named(child).unwrap();
    let mine = *c.view.endpoints.iter().find(|(_, h)| !h.is_empty()).unwrap().0;
    let h = c.view.endpoints[&mine].clone();
    let local = ChannelName::Init(30);
    let read = vec![
        LocalStep::Read { p: mine, u: p(&[]), v: h },
        LocalStep::Dup { q: mine, f: local, sigma: Sign::Plus },
    ];
    let (n, _) = r.commit(None, request(&c, 0, read)).unwrap().next.unwrap();
    r.commit(None, request(&c, n, vec![]));
    r.release(None, child, "w", c.x, Some(30));
    let declared = r.named(child);
    assert!(declared.is_none(), "declared");
    let a = r.named(g(0)).unwrap();
    let touch = send(&a.view, to_child, &["again"]);
    r.commit(None, request(&a, 0, touch));
    r.release(None, g(0), "w", a.x, None);
    r.named(child).unwrap();
    // an executor without endpoints ends, with and without a commit before
    let t = r.named(g(5)).unwrap();
    r.commit(None, request(&t, 0, vec![LocalStep::Comp { data: p(&["z"]) }, LocalStep::Term]));
    r.named(g(5));
    let t = r.named(g(4)).unwrap();
    r.commit(None, request(&t, 0, vec![LocalStep::Comp { data: p(&[]) }]));
    r.commit(None, request(&t, 1, vec![LocalStep::Term]));
    // exposed and ended: the alias stays
    r.revoke(g(4), Some(t.x));
    let t = r.named(g(4)).unwrap();
    r.commit(None, request(&t, 0, vec![LocalStep::Term]));
    r.submit("x4", b"late", None);
    r.expose("x4", None);
    r.inspect();
    // both ends of one channel, then closed
    let b = r.named(g(1)).unwrap();
    let c1 = ChannelName::Init(1);
    let loopback = vec![
        LocalStep::Spawn { v: p(&[]), e: ChannelName::Init(40), sigma: Sign::Minus },
        LocalStep::Dup { q: plus(c1), f: ChannelName::Init(41), sigma: Sign::Plus },
    ];
    r.commit(None, request(&b, 0, loopback));
    r.revoke(g(1), None);
    r.inspect();
    r
}

/// Offers: arrival order, hints, idle exposed executors, inputs during a delay, classes.
fn offers() -> Run<Fair> {
    let mut r = Run::new("offers", &m0(), FAIR);
    // everyone once, released with a hint or none
    for k in 0..6u64 {
        let a = r.take().unwrap();
        r.release(None, a.executor, "w", a.x, (k % 2 == 0).then_some(20 * k));
    }
    for _ in 0..4 {
        r.take();
    }
    r.wait(15);
    r.submit("x0", b"during", None);
    r.take();
    r.wait(30);
    r.take();
    r.take();
    r.wait(200);
    while let Some(a) = r.take() {
        r.release(None, a.executor, "w", a.x, Some(1_000));
    }
    r.wait(79);
    r.take();
    r.wait(1);
    // due together, of several classes
    for class in ["b", "a", "none"] {
        while let Some(a) = r.acquire(None, "w", None, Some(40), Some(&[class])) {
            r.release(None, a.executor, "w", a.x, None);
            if a.executor == g(0) || a.executor == g(4) || a.x > 60 {
                break;
            }
        }
    }
    r.acquire(None, "w", None, Some(40), Some(&["a", "b"]));
    r.acquire(None, "w", None, Some(40), Some(&[]));
    // an exposure changes while its executor waits
    r.expose("x1", Some(g(1)));
    r.take();
    r.expose("x0", Some(g(3)));
    r.expose("x1", None);
    for _ in 0..8 {
        r.take();
    }
    r.wait(40);
    r.expire_leases();
    for _ in 0..4 {
        r.take();
    }
    r.restore(0, None);
    for _ in 0..7 {
        r.take();
    }
    r.inspect();
    r
}

/// Leases, heartbeats, expiry at each operation, revoke guards, credentials and their rights.
fn rights() -> Run<Fair> {
    let mut r = Run::new("rights", &m0(), FAIR);
    r.add_credential("c", 1, Some(&["b", "a", "b"]));
    r.add_credential("c", 1, Some(&["a", "b"]));
    r.add_credential("d", 2, None);
    let leased = |r: &mut Run<Fair>, k: u64| r.acquire(None, "w", Some(g(k)), Some(10), None).unwrap();
    let a = leased(&mut r, 0);
    let b = leased(&mut r, 1);
    let unleased = r.named(g(2)).unwrap();
    r.wait(6);
    r.heartbeat(None, "w", vec![(g(0), a.x), (g(2), unleased.x), (g(3), 9), (g(1), 77)], 10);
    r.wait(6);
    // the lease of `b` is over, that of `a` is not
    r.heartbeat(None, "w", vec![(g(0), a.x), (g(1), b.x)], 20);
    r.expire(g(0), a.x);
    r.wait(20);
    r.commit(None, request(&a, 0, vec![LocalStep::Comp { data: p(&["a"]) }]));
    let b = leased(&mut r, 1);
    r.wait(10);
    r.pending(None, g(1), "w", b.x);
    let b = leased(&mut r, 1);
    r.wait(10);
    r.post(None, g(1), "w", b.x, "k");
    let b = leased(&mut r, 1);
    r.wait(10);
    // released after its lease, before anything ended it
    r.release(None, g(1), "w", b.x, Some(5));
    let b = leased(&mut r, 1);
    let c = leased(&mut r, 3);
    r.revoke(g(1), Some(b.x + 1));
    r.revoke(g(1), Some(b.x));
    r.revoke(g(1), None);
    r.wait(11);
    r.expire(g(3), c.x + 1);
    r.expire_leases();
    r.expire_leases();
    // credentials: rights under each, commits under another, disable, disable all
    r.wait(100);
    let a = r.acquire(Some("c"), "c/1", None, Some(50), Some(&["a"])).unwrap();
    let own = CommitRequest { worker: "c/1".into(), ..request(&a, 0, vec![]) };
    r.commit(Some("d"), own.clone());
    r.commit(None, own.clone());
    r.commit(Some("c"), own.clone());
    r.acquire(Some("c"), "c/2", None, None, Some(&["b"]));
    r.acquire(Some("d"), "d", None, None, None);
    r.disable("c");
    r.disable("c");
    r.commit(Some("c"), CommitRequest { n: 1, ..own });
    r.outcome(Some("d"), a.x, 0);
    r.outcome(None, a.x, 1);
    r.add_credential("c", 1, Some(&["a", "b"]));
    r.add_credential("e", 5, Some(&["c"]));
    r.disable_all();
    r.disable_all();
    r.inspect();
    r
}

/// Inputs and outputs, exposures, and what restore, checkpoint and forget do to them.
fn history() -> Run<Fair> {
    let mut r = Run::new("history", &m0(), FAIR);
    let first = r.submit("x0", b"one", None).unwrap();
    let fenced = r.submit("x0", b"two", Some(0)).unwrap();
    let a = r.named(g(0)).unwrap();
    assert_eq!(r.pending(None, g(0), "w", a.x), [first, fenced]);
    // an empty commit takes nothing; a commit takes each once
    r.commit(None, CommitRequest { inputs: vec![first], ..request(&a, 0, vec![]) });
    let keep = vec![LocalStep::Comp { data: a.view.data.clone() }];
    r.commit(None, CommitRequest { inputs: vec![first, first, 99], ..request(&a, 1, keep.clone()) });
    r.commit(None, CommitRequest { inputs: vec![first], ..request(&a, 2, keep.clone()) });
    r.post(None, g(0), "w", a.x, "k1");
    r.post(None, g(0), "w", a.x, "k1");
    r.post(None, g(0), "w", a.x, "k2");
    r.claim("x0", g(0), "w", a.x);
    r.outputs("x0");
    r.ack("x0", 1);
    r.ack("x0", 1);
    r.outputs("x0");
    r.release(None, g(0), "w", a.x, None);
    r.checkpoint();
    r.checkpoint();
    for k in [1u64, 2, 3, 1] {
        let b = r.named(g(k)).unwrap();
        let steps = send(&b.view, plus(ChannelName::Init(k)), &["n"]);
        r.commit(None, request(&b, 0, steps));
        r.release(None, g(k), "w", b.x, Some(10));
    }
    let held = r.named(g(2)).unwrap();
    r.restore(5, Some(0));
    r.commit(None, request(&held, 0, vec![]));
    r.outcome(None, a.x, 1);
    r.outcome(None, 4, 0);
    r.input_status("x0", first);
    r.input_status("x0", fenced);
    r.submit("x0", b"late", Some(0));
    r.restore(0, None);
    r.input_status("x0", first);
    let a = r.named(g(0)).unwrap();
    let third = r.submit("x0", b"three", Some(2)).unwrap();
    r.pending(None, g(0), "w", a.x);
    r.commit(None, CommitRequest { inputs: vec![first, fenced, third], ..request(&a, 0, keep) });
    let length = r.engine.position().unwrap().1;
    r.forget(length, 2);
    r.forget(length, 2);
    r.restore(0, None);
    r.outcome(None, 0, 0);
    r.outcome(None, a.x, 0);
    r.input_status("x0", first);
    r.input_status("x0", third);
    r.commit(None, request(&a, 1, vec![LocalStep::Comp { data: p(&["a"]) }]));
    r.release(None, g(0), "w", a.x, None);
    r.checkpoint();
    r.restore(length, None);
    r.inspect();
    r
}

// ---- random sequences -------------------------------------------------------------------------

/// A small deterministic generator (xorshift*), independent of any library's version.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 8
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }

    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len() as u64) as usize]
    }
}

/// What the sequence knows of a right it acquired; it may have ended since.
#[derive(Clone)]
struct Held {
    cre: Cre,
    x: u64,
    n: u64,
    view: View,
    worker: String,
    credential: Option<String>,
}

/// A step of any kind on small alphabets, mostly illegal.
fn any_step(rng: &mut Rng, view: &View) -> LocalStep {
    let chan = |rng: &mut Rng| match rng.below(3) {
        0 => ChannelName::Init(rng.below(5)),
        _ => view
            .endpoints
            .keys()
            .nth(rng.below(view.endpoints.len().max(1) as u64) as usize)
            .map_or(ChannelName::Init(0), |e| e.chan),
    };
    let end = |rng: &mut Rng| if rng.one_in(2) { plus(chan(rng)) } else { minus(chan(rng)) };
    let few = |rng: &mut Rng| rng.pick(&[&[][..], &["a"], &["b"], &["a", "b"]]);
    match rng.below(8) {
        0 => LocalStep::Comp { data: p(few(rng)) },
        1 => LocalStep::Write { p: end(rng), d0: p(few(rng)), v: p(few(rng)) },
        2 => LocalStep::Read { p: end(rng), u: p(few(rng)), v: p(few(rng)) },
        3 => LocalStep::Spawn { v: p(few(rng)), e: chan(rng), sigma: Sign::Plus },
        4 => LocalStep::Dup { q: end(rng), f: chan(rng), sigma: Sign::Minus },
        5 => LocalStep::Xfer { p: end(rng), q: end(rng) },
        6 => LocalStep::Close { e: chan(rng) },
        _ => LocalStep::Term,
    }
}

fn random<P: Scheduler>(name: &str, seed: u64, length: usize, policy: P) -> Run<P> {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut r = Run::new(&format!("{name}-{seed}"), &m0(), policy);
    let mut held: Vec<Held> = Vec::new();
    let (mut names, mut token) = (Vec::<String>::new(), 0u8);
    let aliases = ["x0", "x4", "y", "z"];
    let leases = [None, Some(30), Some(60), Some(200)];
    while r.steps.len() < length {
        let live: Vec<Cre> = r.engine.inspect().unwrap().executors.into_iter().map(|e| e.0).collect();
        let anyone = if rng.one_in(12) { g(50) } else { rng.pick(&live) };
        let h = (!held.is_empty()).then(|| held[rng.below(held.len() as u64) as usize].clone());
        let (generation, journal) = r.engine.position().unwrap();
        match (rng.below(100), h) {
            (0..=27, _) | (28..=74, None) => {
                let named = rng.one_in(4).then_some(anyone);
                let credential =
                    (!names.is_empty() && rng.one_in(3)).then(|| rng.below(names.len() as u64) as usize);
                let credential = credential.map(|i| names[i].clone());
                let worker = credential.clone().unwrap_or_else(|| rng.pick(&["w", "v"]).into());
                let classes = rng.pick(&[None, None, None, Some(&["a"][..]), Some(&["b", "a"])]);
                let lease = rng.pick(&leases);
                if let Some(a) = r.acquire(credential.as_deref(), &worker, named, lease, classes) {
                    held.push(Held { cre: a.executor, x: a.x, n: 0, view: a.view, worker, credential });
                }
            }
            (28..=49, Some(h)) => {
                let count = 1 + rng.below(6);
                let raw: Vec<common::RawStep> = (0..count)
                    .map(|_| {
                        let choice =
                            (rng.below(7) as u8, rng.below(8) as usize, rng.below(8) as usize, rng.below(9));
                        (choice, any_step(&mut rng, &h.view), rng.one_in(14))
                    })
                    .collect();
                let mut steps = common::guided_execution(&h.view, &raw);
                if rng.one_in(7) {
                    steps.clear();
                }
                let mut inputs = Vec::new();
                if rng.one_in(2) {
                    inputs = r.pending(h.credential.as_deref(), h.cre, &h.worker, h.x);
                    if rng.one_in(4) {
                        inputs.push(rng.below(12));
                    }
                }
                let n = if rng.one_in(15) { h.n + 1 } else { h.n };
                let request =
                    CommitRequest { executor: h.cre, worker: h.worker.clone(), x: h.x, n, steps, inputs };
                let answer = r.commit(h.credential.as_deref(), request);
                let mine = held.iter().position(|o| o.x == h.x).unwrap();
                match answer.map(|a| a.next) {
                    Some(Some((n, view))) => (held[mine].n, held[mine].view) = (n, view),
                    Some(None) => drop(held.remove(mine)),
                    None => {}
                }
            }
            (50..=64, Some(h)) => {
                let hint = rng.pick(&[None, None, Some(10), Some(50), Some(500)]);
                let worker = if rng.one_in(15) { "other" } else { &h.worker };
                let released = r.release(h.credential.as_deref(), h.cre, worker, h.x, hint);
                if released.is_some() || rng.one_in(2) {
                    held.retain(|o| o.x != h.x);
                }
            }
            (65..=68, Some(h)) => {
                let mine: Vec<(Cre, u64)> =
                    held.iter().filter(|o| o.worker == h.worker).map(|o| (o.cre, o.x)).collect();
                r.heartbeat(h.credential.as_deref(), &h.worker, mine, 50);
            }
            (69..=70, Some(h)) => r.revoke(h.cre, rng.one_in(2).then_some(h.x)),
            (71, Some(h)) => r.expire(h.cre, h.x),
            (72..=73, Some(h)) => {
                let key = rng.pick(&["k1", "k2", "k3"]);
                r.post(h.credential.as_deref(), h.cre, &h.worker, h.x, key);
            }
            (74, Some(h)) => r.claim(rng.pick(&aliases), h.cre, &h.worker, h.x),
            (75..=81, _) => r.wait(rng.pick(&[1, 10, 25, 50, 100])),
            (82..=83, _) => r.expire_leases(),
            (84..=88, _) => {
                let fence = rng.one_in(3).then(|| generation.saturating_sub(u64::from(rng.one_in(4))));
                r.submit(rng.pick(&aliases), b"in", fence);
            }
            (89..=90, _) => r.expose(rng.pick(&aliases), (!rng.one_in(4)).then_some(anyone)),
            (91, _) => {
                r.input_status(rng.pick(&aliases), rng.below(10));
                r.outputs(rng.pick(&aliases));
                r.ack(rng.pick(&aliases), rng.below(6));
            }
            (92, _) => {
                let guard = rng.one_in(2).then(|| generation + u64::from(rng.one_in(3)));
                r.restore(rng.below(journal + 2), guard);
            }
            (93, _) => r.checkpoint(),
            (94, _) if rng.one_in(2) => r.forget(rng.below(journal + 2), generation),
            (95..=96, _) => r.outcome(None, rng.below(20), rng.below(3)),
            (97, _) => {
                token += 1;
                let name = format!("c{token}");
                let classes = rng.pick(&[None, Some(&["a"][..]), Some(&["a", "b"])]);
                r.add_credential(&name, token, classes);
                names.push(name);
            }
            (98, _) if !names.is_empty() => {
                let i = rng.below(names.len() as u64) as usize;
                r.disable(&names[i].clone());
            }
            (99, _) if rng.one_in(3) => r.disable_all(),
            _ => {}
        }
        if r.steps.len() % 50 == 0 {
            r.inspect();
        }
    }
    r.inspect();
    r
}

// ---- the record ---------------------------------------------------------------------------------

fn digest(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().take(5).map(|b| format!("{b:02x}")).collect()
}

fn path(file: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/baseline").join(file)
}

/// The recorded digests of each run.
fn recorded(file: &str) -> BTreeMap<String, Vec<String>> {
    let text = std::fs::read_to_string(path(file)).unwrap_or_default();
    text.lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| {
            let mut words = l.split_whitespace().map(str::to_string);
            (words.next().expect("a run's name"), words.collect())
        })
        .collect()
}

struct Recording {
    name: String,
    engine: Vec<String>,
    offers: Vec<String>,
}

fn finish<P: Scheduler>(run: Run<P>, refusals: &mut BTreeSet<&'static str>) -> Recording {
    refusals.extend(&run.refusals);
    if let Some(dir) = std::env::var_os("ENTELIA_BASELINE_DUMP") {
        let mut text = String::new();
        for (i, s) in run.steps.iter().enumerate() {
            write!(text, "==== {i}: {}---- offers\n{}", s.text, s.offers).unwrap();
        }
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(PathBuf::from(dir).join(format!("{}.txt", run.name)), text).unwrap();
    }
    if std::env::var_os("ENTELIA_BASELINE").is_none() {
        let was = recorded("engine.txt").remove(&run.name).unwrap_or_default();
        for (i, step) in run.steps.iter().enumerate() {
            if was.get(i) != Some(&digest(step.text.as_bytes())) {
                panic!("{}: step {i} differs from the record; now:\n{}", run.name, step.text);
            }
        }
        assert_eq!(was.len(), run.steps.len(), "{}: the number of steps", run.name);
        let was = recorded("offers.txt").remove(&run.name).unwrap_or_default();
        for (i, step) in run.steps.iter().enumerate() {
            if was.get(i) != Some(&digest(step.offers.as_bytes())) {
                panic!(
                    "{}: the policy's metadata at step {i} differs from the record; now:\n{}\n{}",
                    run.name, step.text, step.offers
                );
            }
        }
    }
    Recording {
        name: run.name,
        engine: run.steps.iter().map(|s| digest(s.text.as_bytes())).collect(),
        offers: run.steps.iter().map(|s| digest(s.offers.as_bytes())).collect(),
    }
}

#[test]
fn the_engine_does_what_is_recorded() {
    let mut codes = BTreeSet::new();
    let mut all = vec![
        finish(refusals(), &mut codes),
        finish(steps(), &mut codes),
        finish(offers(), &mut codes),
        finish(rights(), &mut codes),
        finish(history(), &mut codes),
    ];
    let mut codes = BTreeSet::new();
    for seed in 1..=60 {
        all.push(finish(random("fair", seed, 160, FAIR), &mut codes));
    }
    for seed in 1..=10 {
        all.push(finish(random("fifo", seed, 160, Fifo), &mut codes));
    }
    // not vacuous: the random sequences meet these refusals too
    for code in [
        "alias_in_use",
        "bad_prefix",
        "beyond_retention",
        "forbidden",
        "generation_changed",
        "illegal_step",
        "not_executable",
        "not_live",
        "right_held",
        "stale_right",
        "unknown_alias",
        "unknown_input",
    ] {
        assert!(codes.contains(code), "no random sequence is refused with {code}");
    }
    let write = |file: &str, what: &str, of: &dyn Fn(&Recording) -> &Vec<String>| {
        let mut text = format!("# {what}; tests/baseline.rs\n");
        for r in &all {
            writeln!(text, "{} {}", r.name, of(r).join(" ")).unwrap();
        }
        std::fs::create_dir_all(path("")).unwrap();
        std::fs::write(path(file), text).unwrap();
    };
    let (engine, offers) = ("each step: command, answer, notices, rows", "each step: the policy's metadata");
    match std::env::var("ENTELIA_BASELINE").as_deref() {
        Ok("record") => {
            write("engine.txt", engine, &|r| &r.engine);
            write("offers.txt", offers, &|r| &r.offers);
        }
        Ok("record-offers") => {
            let was = recorded("engine.txt");
            for r in &all {
                assert_eq!(was.get(&r.name), Some(&r.engine), "{}: engine.txt no longer holds", r.name);
            }
            write("offers.txt", offers, &|r| &r.offers);
        }
        _ => {}
    }
}
