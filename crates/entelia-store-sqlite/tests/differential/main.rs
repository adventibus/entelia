//! Differential testing against the independent oracle (`verification.md` §4) and the property
//! tests over the same histories (§5).
//!
//! A generator draws an `M0` (1–6 executors, 0–6 channels) and a history of transitions: acquires
//! (named and offered, with and without leases), commits (built by a walk over the view, mutated
//! into illegal ones, stale, replayed, empty), releases, revokes, lease expiry and restores. Each
//! transition goes to the Engine and to `entelia-test-oracle` (with the Engine's chosen executor);
//! the results and the full logical snapshots (`engine.md` §14) must be equal after every
//! transition. The properties P-1–P-10 are checked on the Engine at the same points, and coverage
//! counters make sure the histories reach every case `verification.md` §4 lists.
//!
//! Runs: SQLite in memory, SQLite on a file, and in memory through a Store that runs every
//! transaction function twice (an aborted rehearsal, then the real run).
//!
//! `ENTELIA_DIFF_CASES` sets the number of histories per run (default 12), `ENTELIA_DIFF_LEN` the
//! upper bound of their length (default 2000), and `ENTELIA_DIFF_SEED` the seed (default 1).

mod json;
mod twice;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineConfig, EngineError, InitialChannel, InitialConfig,
    ReleaseRequest,
};
use entelia_engine::legality::check;
use entelia_engine::notify::{Notice, RecordingNotifier};
use entelia_engine::scheduler::Fifo;
use entelia_engine::store::Store;
use entelia_engine::{ChannelName, Cre, Endpoint, LocalStep, Payload, RealizedStep, Sign, View};
use entelia_store_sqlite::SqliteStore;
use entelia_test_oracle::{Oracle, Rejection};
use proptest::prelude::*;
use proptest::test_runner::{
    Config, FileFailurePersistence, RngAlgorithm, TestCaseError, TestRng, TestRunner,
};
use serde_json::Value;

#[path = "../../../entelia-engine/tests/common/mod.rs"]
mod common;

const LEASE_MS: u64 = 300;

// ---- generation -------------------------------------------------------------------------------

fn small_payload() -> impl Strategy<Value = Payload> {
    prop::collection::vec((prop_oneof![Just("a"), Just("b"), Just("c")], 1u64..3), 0..3).prop_map(|pairs| {
        let mut p = Payload::default();
        for (m, c) in pairs {
            p = p.checked_add(&Payload::from_pairs([(m.as_bytes().to_vec(), c)]).unwrap()).unwrap();
        }
        p
    })
}

/// `M0`: 1–6 executors, 0–6 channels between random owners (both ends may be one executor).
fn m0() -> impl Strategy<Value = InitialConfig> {
    (1u64..=6)
        .prop_flat_map(|e| {
            let executors = prop::collection::vec(small_payload(), e as usize);
            let channel = ((0..e), small_payload(), (0..e), small_payload());
            (executors, prop::collection::vec(channel, 0..=6))
        })
        .prop_map(|(executors, channels)| InitialConfig {
            executors: executors.into_iter().enumerate().map(|(k, d)| (k as u64, d)).collect(),
            channels: channels
                .into_iter()
                .enumerate()
                .map(|(k, (po, pp, mo, mp))| InitialChannel { k: k as u64, plus: (po, pp), minus: (mo, mp) })
                .collect(),
            exposure: vec![],
        })
}

#[derive(Clone, Debug)]
enum Mutation {
    /// The walk as built (mostly legal; some steps are random).
    None,
    /// `term` appended: `term_not_empty`, `term_not_first_commit` or `term_view_not_closed`
    /// unless the walk happens to end where `term` is legal.
    AppendTerm,
    /// A step after `term`.
    AfterTerm,
    /// Step `i` replaced by a random step.
    Replace(usize, LocalStep),
}

#[derive(Clone, Debug)]
enum Act {
    /// Named acquire of a live executor (pick), by worker `w`; leased if `w` is 1.
    Named(usize, u8),
    /// Named acquire of an identity that is not live.
    NotLive(u64),
    Offered(u8),
    Commit(usize, Vec<common::RawStep>, Mutation),
    Empty(usize),
    /// A commit that reads everything incoming on the view, so that arrivals since the
    /// observation are read too (the realized residual is `u + α(p)`).
    Drain(usize),
    /// A commit under a held right with a wrong `x` (true) or a wrong `n` (false).
    Stale(usize, bool),
    /// The last applied `(x, n)` sent again (receipt uniqueness, P-4).
    Replay(usize),
    Release(usize, Option<u64>),
    /// An endpoint returned to an actor that does not see it: B, owning `q̄` hidden from A's
    /// view, transfers it across itself to A; then A, on its older view, duplicates via `q` and
    /// transfers `q` across itself — both target A itself (D5, hidden dual owned by the actor).
    Return(usize, usize),
    /// A release by another worker (true) or of another right (false): `stale_right` (D6).
    BadRelease(usize, bool),
    Revoke(usize),
    /// The clock moves on and expired leases are revoked.
    Wait(u64),
    /// The clock moves exactly to the end of a held lease, which then expires (`lease_end ≤ now`).
    WaitToLeaseEnd(usize),
    Restore(u64),
    /// A restore to exactly the horizon, the lowest restorable point (engine.md §3.7).
    RestoreToHorizon,
    /// A commit, at its next `n`, under a right a restore ended: `stale_right`, nothing applied.
    AfterRestore(usize),
    /// D13 forget as a horizon (engine.md §3.7): `forget(before)`, at or above the horizon.
    Forget(u64),
}

fn mutation() -> impl Strategy<Value = Mutation> {
    prop_oneof![
        10 => Just(Mutation::None),
        2 => Just(Mutation::AppendTerm),
        1 => Just(Mutation::AfterTerm),
        2 => (any::<usize>(), common::step()).prop_map(|(i, s)| Mutation::Replace(i, s)),
    ]
}

fn act() -> impl Strategy<Value = Act> {
    prop_oneof![
        4 => (any::<usize>(), 0u8..2).prop_map(|(k, w)| Act::Named(k, w)),
        1 => (6u64..9).prop_map(Act::NotLive),
        4 => (0u8..2).prop_map(Act::Offered),
        12 => (any::<usize>(), common::raw_steps(), mutation()).prop_map(|(k, raw, m)| Act::Commit(k, raw, m)),
        3 => any::<usize>().prop_map(Act::Empty),
        6 => any::<usize>().prop_map(Act::Drain),
        1 => (any::<usize>(), any::<bool>()).prop_map(|(k, x)| Act::Stale(k, x)),
        1 => any::<usize>().prop_map(Act::Replay),
        4 => (any::<usize>(), prop::option::of(0u64..100)).prop_map(|(k, h)| Act::Release(k, h)),
        1 => (any::<usize>(), any::<bool>()).prop_map(|(k, w)| Act::BadRelease(k, w)),
        2 => (any::<usize>(), any::<usize>()).prop_map(|(k, j)| Act::Return(k, j)),
        1 => any::<usize>().prop_map(Act::Revoke),
        1 => (0u64..400).prop_map(Act::Wait),
        1 => any::<usize>().prop_map(Act::WaitToLeaseEnd),
        1 => any::<u64>().prop_map(Act::Restore),
        1 => any::<u64>().prop_map(Act::Forget),
        1 => Just(Act::RestoreToHorizon),
        1 => any::<usize>().prop_map(Act::AfterRestore),
    ]
}

fn mutate(mut steps: Vec<LocalStep>, m: &Mutation) -> Vec<LocalStep> {
    match m {
        Mutation::None => {}
        Mutation::AppendTerm => steps.push(LocalStep::Term),
        Mutation::AfterTerm => {
            steps.push(LocalStep::Term);
            steps.push(LocalStep::Comp { data: Payload::default() });
        }
        Mutation::Replace(i, s) if !steps.is_empty() => {
            let i = i % steps.len();
            steps[i] = s.clone();
        }
        Mutation::Replace(..) => {}
    }
    if steps.is_empty() {
        steps.push(LocalStep::Comp { data: Payload::default() });
    }
    steps
}

// ---- coverage -----------------------------------------------------------------------------------

thread_local! {
    /// Counters of the cases `verification.md` §4 requires, summed over the histories of the run
    /// on this thread (each test runs its histories on its own thread).
    static COVERAGE: RefCell<BTreeMap<&'static str, u64>> = const { RefCell::new(BTreeMap::new()) };
}

fn count(name: &'static str) {
    COVERAGE.with(|c| *c.borrow_mut().entry(name).or_default() += 1);
}

const REQUIRED: &[&str] = &[
    "step:comp",
    "step:write",
    "step:read",
    "step:spawn",
    "step:dup",
    "step:xfer",
    "step:close",
    "step:term",
    "reject:not_live",
    "reject:right_held",
    "reject:not_executable",
    "reject:stale_right",
    "reject:bad_prefix",
    "reject:endpoint_not_owned",
    "reject:data_mismatch",
    "reject:payload_mismatch",
    "reject:not_contained",
    "reject:name_in_use",
    "reject:close_nonempty",
    "reject:term_not_empty",
    "reject:term_not_first_commit",
    "reject:term_view_not_closed",
    "reject:step_after_term",
    "read_with_arrivals",
    "dup_hidden_dual_own",
    "xfer_hidden_dual_own",
    "noncanonical_name",
    "hidden_channel_name",
    "term_n0_closed",
    "empty_stays_executable",
    "empty_not_executable",
    "restore_to_0",
    "restore_to_length",
    "restore_between",
    "forget_between",
    "forget_to_length",
    "forget_nothing",
    "restore_to_horizon",
    "commit_after_restore_refused",
    "reject:beyond_retention",
    "outcome_beyond_retention",
    "name_reused_in_execution",
    "name_reused_then_io",
    "read_on_channel_allocated_in_execution",
    "self_dup",
    "self_xfer",
    "touched_decl_write",
    "touched_decl_dup",
    "touched_decl_xfer",
    "change_back",
    "lease_expired",
    "offered",
    "replay_refused",
    "replay_after_restore",
    "reject:release_wrong_worker",
    "reject:release_wrong_x",
    "lease_expired_at_end",
];

// ---- the driver ---------------------------------------------------------------------------------

fn code(e: &EngineError) -> Rejection {
    match e {
        EngineError::NotLive => Rejection::NotLive,
        EngineError::RightHeld => Rejection::RightHeld,
        EngineError::NotExecutable => Rejection::NotExecutable,
        EngineError::StaleRight => Rejection::StaleRight,
        EngineError::BadPrefix => Rejection::BadPrefix,
        EngineError::BeyondRetention { .. } => Rejection::Forgotten,
        EngineError::IllegalStep(s) => {
            Rejection::IllegalStep { index: s.index, premise: s.premise.code().into() }
        }
        other => panic!("not a rejection: {other:?}"),
    }
}

fn rejection_name(r: &Rejection) -> &'static str {
    match r {
        Rejection::NotLive => "reject:not_live",
        Rejection::RightHeld => "reject:right_held",
        Rejection::NotExecutable => "reject:not_executable",
        Rejection::StaleRight => "reject:stale_right",
        Rejection::BadPrefix => "reject:bad_prefix",
        Rejection::Forgotten => "reject:beyond_retention",
        Rejection::IllegalStep { premise, .. } => match premise.as_str() {
            "endpoint_not_owned" => "reject:endpoint_not_owned",
            "data_mismatch" => "reject:data_mismatch",
            "payload_mismatch" => "reject:payload_mismatch",
            "not_contained" => "reject:not_contained",
            "name_in_use" => "reject:name_in_use",
            "close_nonempty" => "reject:close_nonempty",
            "term_not_empty" => "reject:term_not_empty",
            "term_not_first_commit" => "reject:term_not_first_commit",
            "term_view_not_closed" => "reject:term_view_not_closed",
            "step_after_term" => "reject:step_after_term",
            _ => "reject:other",
        },
    }
}

/// A right the driver holds: `(worker, x, n, view, lease end)`.
#[derive(Clone, Debug)]
struct Held {
    worker: String,
    x: u64,
    n: u64,
    view: View,
    lease_end: Option<u64>,
}

struct Run<'a, S: Store> {
    engine: Engine<S, &'a ManualClock, &'a RecordingNotifier, Fifo>,
    oracle: Oracle,
    clock: &'a ManualClock,
    m0: InitialConfig,
    held: BTreeMap<Cre, Held>,
    /// Every applied commit `(x, n)`, across restores: executor, worker, record, generation
    /// (P-4: never applied again; its outcome is `applied` while its record is retained and
    /// `rolled_back` after).
    applied: BTreeMap<(u64, u64), (Cre, String, u64, u64)>,
    notifier: &'a RecordingNotifier,
    /// Rights expired by the current transition (each sends one notice).
    expired_now: usize,
    /// P-3: rights that ended; and the executor each right was held by.
    ended: BTreeSet<u64>,
    holder: BTreeMap<u64, Cre>,
    /// Rights the last restores ended, as they were held.
    restored: Vec<(Cre, Held)>,
    /// P-8: every allocated channel name and spawned identity, across restores.
    allocated: BTreeSet<String>,
    /// Records already checked for P-8, by `(generation, index)`.
    seen_records: BTreeSet<(u64, u64)>,
    /// For `change_back`: executors made executable by another's commit, with the index of their
    /// last (empty) record.
    raised: BTreeMap<String, u64>,
    snapshot: Value,
}

macro_rules! check_eq {
    ($left:expr, $right:expr, $($msg:tt)+) => {
        let (left, right) = (&$left, &$right);
        if left != right {
            return Err(TestCaseError::fail(format!(
                "{}\n  engine: {:?}\n  oracle: {:?}", format!($($msg)+), left, right
            )));
        }
    };
}

macro_rules! ensure {
    ($cond:expr, $($msg:tt)+) => {
        if !$cond {
            return Err(TestCaseError::fail(format!($($msg)+)));
        }
    };
}

impl<'a, S: Store> Run<'a, S> {
    fn new(
        store: S,
        m0: InitialConfig,
        clock: &'a ManualClock,
        notifier: &'a RecordingNotifier,
        config: EngineConfig,
    ) -> Self {
        Engine::<S, &ManualClock, &RecordingNotifier, Fifo>::init(&store, &Fifo, &clock, &m0).unwrap();
        let engine = Engine::open_with(store, clock, notifier, Fifo, config).unwrap();
        let oracle = Oracle::new(&json::m0(&m0));
        let snapshot = json::snapshot(&engine.snapshot().unwrap());
        Run {
            engine,
            oracle,
            clock,
            m0,
            held: BTreeMap::new(),
            applied: BTreeMap::new(),
            notifier,
            expired_now: 0,
            ended: BTreeSet::new(),
            holder: BTreeMap::new(),
            restored: Vec::new(),
            allocated: BTreeSet::new(),
            seen_records: BTreeSet::new(),
            raised: BTreeMap::new(),
            snapshot,
        }
    }

    fn live(&self) -> Vec<Cre> {
        self.engine.snapshot().unwrap().executors.into_iter().map(|(c, _)| c).collect()
    }

    fn pick_held(&self, k: usize) -> Option<(Cre, Held)> {
        if self.held.is_empty() {
            return None;
        }
        self.held.iter().nth(k % self.held.len()).map(|(c, h)| (*c, h.clone()))
    }

    fn worker(w: u8) -> (String, Option<u64>) {
        (format!("w{w}"), if w == 1 { Some(LEASE_MS) } else { None })
    }

    /// The notices since the last look that an offer may be there; besides them at most one that a
    /// checkpoint is due.
    fn notices(&self) -> Result<Vec<Notice>, TestCaseError> {
        let (due, notices): (Vec<_>, Vec<_>) =
            self.notifier.take().into_iter().partition(|n| *n == Notice::CheckpointDue);
        ensure!(due.len() <= 1, "{} checkpoint notices for one transition", due.len());
        Ok(notices)
    }

    /// One transition on both sides, then the comparisons and properties.
    fn step(&mut self, act: &Act) -> Result<(), TestCaseError> {
        let before = self.snapshot.clone();
        self.notifier.take();
        self.expired_now = 0;
        self.transition(act)?;
        // Notifications are sent after commit, outside the transaction (store.md §3, engine.md
        // §15): at most one per transition, one per expired right; a Store that runs a
        // transaction function twice must not double them.
        let notices = self.notices()?;
        ensure!(
            notices.len() <= self.expired_now.max(1),
            "{} notices for one transition: {notices:?}",
            notices.len()
        );
        self.compare(&before)
    }

    fn transition(&mut self, act: &Act) -> Result<(), TestCaseError> {
        match act {
            Act::Named(k, w) => {
                let live = self.live();
                let Some(&cre) = live.get(k % live.len().max(1)) else { return Ok(()) };
                self.acquire(Some(cre), *w)?;
            }
            Act::NotLive(k) => {
                let cre = entelia_engine::Identity::Gen(*k);
                if self.live().contains(&cre) {
                    return Ok(());
                }
                self.acquire(Some(cre), 0)?;
            }
            Act::Offered(w) => self.acquire(None, *w)?,
            Act::Commit(k, raw, m) => {
                let Some((cre, h)) = self.pick_held(*k) else { return Ok(()) };
                let walk = common::guided_execution(&h.view, raw);
                let steps = mutate(walk, m);
                self.commit(cre, &h, h.x, h.n, steps)?;
            }
            Act::Empty(k) => {
                let Some((cre, h)) = self.pick_held(*k) else { return Ok(()) };
                self.commit(cre, &h, h.x, h.n, vec![])?;
            }
            Act::Drain(k) => {
                let Some((cre, h)) = self.pick_held(*k) else { return Ok(()) };
                let mut steps: Vec<LocalStep> = h
                    .view
                    .endpoints
                    .iter()
                    .map(|(p, incoming)| LocalStep::Read {
                        p: *p,
                        u: Payload::default(),
                        v: incoming.clone(),
                    })
                    .collect();
                if steps.is_empty() {
                    steps.push(LocalStep::Comp { data: h.view.data.clone() });
                }
                self.commit(cre, &h, h.x, h.n, steps)?;
            }
            Act::Stale(k, wrong_x) => {
                let Some((cre, h)) = self.pick_held(*k) else { return Ok(()) };
                let (x, n) = if *wrong_x { (h.x + 1_000_000, h.n) } else { (h.x, h.n + 1) };
                self.commit(cre, &h, x, n, vec![LocalStep::Comp { data: h.view.data.clone() }])?;
            }
            Act::Replay(k) => {
                if self.applied.is_empty() {
                    return Ok(());
                }
                let ((x, n), (cre, worker, record, generation)) =
                    self.applied.iter().nth(k % self.applied.len()).map(|(xn, a)| (*xn, a.clone())).unwrap();
                // P-4: the outcome names the record while it is retained, `rolled_back` after; a
                // forgotten record is `applied` for a held right, else beyond the retention.
                use entelia_engine::engine::Outcome;
                let horizon = self.oracle.horizon();
                let retained = self.oracle.record_generation(record) == Some(generation);
                let held = self.held.values().any(|h| h.x == x);
                let expected = if record <= horizon && !held {
                    count("outcome_beyond_retention");
                    Outcome::BeyondRetention { horizon }
                } else if retained {
                    Outcome::Applied { record, generation }
                } else {
                    Outcome::RolledBack { record, generation }
                };
                check_eq!(self.engine.outcome(x, n).unwrap(), expected, "outcome of ({x}, {n})");
                if !retained || generation < self.snapshot["generation"].as_u64().unwrap() {
                    count("replay_after_restore");
                }
                let steps = vec![LocalStep::Comp { data: Payload::default() }];
                let request = CommitRequest {
                    executor: cre,
                    worker: worker.clone(),
                    x,
                    n,
                    steps: steps.clone(),
                    inputs: vec![],
                };
                let e = self.engine.commit(&request);
                self.engine.checkpoint_if_due().unwrap();
                let o = self.oracle.commit(&json::identity(&cre), &worker, x, n, &json::local_steps(&steps));
                ensure!(
                    matches!(e, Err(EngineError::StaleRight)),
                    "replayed ({x}, {n}) applied twice: {e:?}"
                );
                check_eq!(Err::<(), _>(Rejection::StaleRight), o.map(|_| ()), "replay");
                count("replay_refused");
            }
            Act::Release(k, hint) => {
                let Some((cre, h)) = self.pick_held(*k) else { return Ok(()) };
                let request =
                    ReleaseRequest { executor: cre, worker: h.worker.clone(), x: h.x, retry_after_ms: *hint };
                let e = self.engine.release(&request).map_err(|e| code(&e));
                let o = self.oracle.release(&json::identity(&cre), &h.worker, h.x);
                check_eq!(e, o, "release {cre:?}");
                self.end(cre);
            }
            Act::Return(k, j) => {
                let Some((a, ha)) = self.pick_held(*k) else { return Ok(()) };
                let hidden: Vec<Endpoint> = ha
                    .view
                    .endpoints
                    .keys()
                    .filter(|q| !ha.view.endpoints.contains_key(&q.dual()))
                    .copied()
                    .collect();
                let Some(&q) = hidden.get(j % hidden.len().max(1)) else { return Ok(()) };
                let snapshot = self.engine.snapshot().unwrap();
                let Some(channel) = snapshot.channels.iter().find(|c| c.name == q.chan) else {
                    return Ok(());
                };
                let b = if q.sign == Sign::Plus { channel.minus.0 } else { channel.plus.0 };
                if b == a {
                    return Ok(());
                }
                if !self.held.contains_key(&b) {
                    self.acquire(Some(b), 0)?;
                }
                let Some(hb) = self.held.get(&b).cloned() else { return Ok(()) };
                if !hb.view.endpoints.contains_key(&q.dual()) {
                    return Ok(());
                }
                let back = vec![LocalStep::Xfer { p: q.dual(), q: q.dual() }];
                self.commit(b, &hb, hb.x, hb.n, back)?;
                // Two commits in this step: the first one's notice is checked here.
                let notices = self.notices()?;
                ensure!(notices.len() <= 1, "{} notices for one commit", notices.len());
                let Some(ha) = self.held.get(&a).cloned() else { return Ok(()) };
                let fresh = (0u64..)
                    .map(ChannelName::Init)
                    .find(|c| !ha.view.endpoints.keys().any(|e| e.chan == *c))
                    .unwrap();
                let steps =
                    vec![LocalStep::Dup { q, f: fresh, sigma: Sign::Plus }, LocalStep::Xfer { p: q, q }];
                self.commit(a, &ha, ha.x, ha.n, steps)?;
            }
            Act::BadRelease(k, wrong_worker) => {
                let Some((cre, h)) = self.pick_held(*k) else { return Ok(()) };
                let (worker, x) = if *wrong_worker {
                    ("intruder".to_string(), h.x)
                } else {
                    (h.worker.clone(), h.x + 1_000_000)
                };
                let request =
                    ReleaseRequest { executor: cre, worker: worker.clone(), x, retry_after_ms: None };
                let e = self.engine.release(&request).map_err(|e| code(&e));
                let o = self.oracle.release(&json::identity(&cre), &worker, x);
                check_eq!(e, o, "release {cre:?} by {worker} of {x}");
                check_eq!(e, Err::<(), _>(Rejection::StaleRight), "release by the wrong worker or right");
                count(if *wrong_worker { "reject:release_wrong_worker" } else { "reject:release_wrong_x" });
            }
            Act::WaitToLeaseEnd(k) => {
                let now = self.clock_now();
                let ends: Vec<(Cre, Held)> = self
                    .held
                    .iter()
                    .filter(|(_, h)| h.lease_end.is_some_and(|t| t >= now))
                    .map(|(c, h)| (*c, h.clone()))
                    .collect();
                let Some((cre, h)) = ends.get(k % ends.len().max(1)).cloned() else { return Ok(()) };
                self.clock.advance(h.lease_end.unwrap() - now);
                // At `now = lease_end` the lease has expired (engine.md §3.5): a commit is refused
                // and the right is expired by it, without a reaper pass.
                let steps = vec![LocalStep::Comp { data: h.view.data.clone() }];
                let request = CommitRequest {
                    executor: cre,
                    worker: h.worker.clone(),
                    x: h.x,
                    n: h.n,
                    steps: steps.clone(),
                    inputs: vec![],
                };
                let e = self.engine.commit(&request).map(|_| ()).map_err(|e| code(&e));
                self.engine.checkpoint_if_due().unwrap();
                check_eq!(e, Err::<(), _>(Rejection::StaleRight), "commit at the lease's end");
                self.oracle.revoke(&json::identity(&cre));
                let o = self.oracle.commit(
                    &json::identity(&cre),
                    &h.worker,
                    h.x,
                    h.n,
                    &json::local_steps(&steps),
                );
                check_eq!(o.map(|_| ()), Err::<(), _>(Rejection::StaleRight), "oracle after the expiry");
                self.end(cre);
                self.expired_now = 1;
                count("lease_expired_at_end");
                // Others that end now are reaped.
                let reaped = self.expired_now;
                self.wait(0)?;
                self.expired_now += reaped;
            }
            Act::Revoke(k) => {
                let live = self.live();
                let Some(&cre) = live.get(k % live.len().max(1)) else { return Ok(()) };
                let e = self.engine.revoke(&cre).unwrap();
                self.oracle.revoke(&json::identity(&cre));
                check_eq!(e, self.held.contains_key(&cre), "revoke reports whether a right ended");
                self.end(cre);
            }
            Act::Wait(ms) => self.wait(*ms)?,
            Act::Restore(seed) => {
                let length = self.engine.position().unwrap().1;
                let prefix = seed % (length + 2);
                let e = self.engine.restore(prefix).map(|_| ()).map_err(|e| code(&e));
                let o = self.oracle.restore(prefix);
                check_eq!(e, o, "restore {prefix} of {length}");
                if e.is_ok() {
                    count(match prefix {
                        0 => "restore_to_0",
                        p if p == length => "restore_to_length",
                        _ => "restore_between",
                    });
                    self.restored_now();
                } else {
                    count(rejection_name(&o.unwrap_err()));
                }
            }
            Act::RestoreToHorizon => {
                let horizon = self.oracle.horizon();
                if horizon == 0 {
                    return Ok(());
                }
                let e = self.engine.restore(horizon).map(|r| r.journal_length).map_err(|e| code(&e));
                let o = self.oracle.restore(horizon).map(|()| horizon);
                check_eq!(e, o, "restore to the horizon {horizon}");
                count("restore_to_horizon");
                self.restored_now();
            }
            Act::AfterRestore(k) => {
                let Some((cre, h)) = self.restored.get(k % self.restored.len().max(1)).cloned() else {
                    return Ok(());
                };
                let request = CommitRequest {
                    executor: cre,
                    worker: h.worker.clone(),
                    x: h.x,
                    n: h.n,
                    steps: vec![],
                    inputs: vec![],
                };
                let e = self.engine.commit(&request).map(|_| ()).map_err(|e| code(&e));
                self.engine.checkpoint_if_due().unwrap();
                let o =
                    self.oracle.commit(&json::identity(&cre), &h.worker, h.x, h.n, &json::local_steps(&[]));
                check_eq!(e, Err::<(), _>(Rejection::StaleRight), "a right ended by a restore commits");
                check_eq!(
                    o.map(|_| ()),
                    Err::<(), _>(Rejection::StaleRight),
                    "oracle: a right ended by a restore"
                );
                count("commit_after_restore_refused");
            }
            Act::Forget(seed) => {
                let (generation, length) = self.engine.position().unwrap();
                let horizon = self.oracle.horizon();
                let before = horizon + seed % (length - horizon + 2);
                let e = self.engine.forget(before, generation).map(|r| r.horizon).map_err(|e| code(&e));
                let o = self.oracle.forget_before(before).map(|()| self.oracle.horizon());
                check_eq!(e, o, "forget before {before} of {length} (horizon {horizon})");
                count(match e {
                    Ok(h) if h == horizon => "forget_nothing",
                    Ok(h) if h == length => "forget_to_length",
                    Ok(_) => "forget_between",
                    Err(_) => "reject:bad_prefix",
                });
            }
        }
        Ok(())
    }

    /// The clock moves on by `ms`; expired leases are revoked on both sides.
    fn wait(&mut self, ms: u64) -> Result<(), TestCaseError> {
        self.clock.advance(ms);
        let now = self.clock_now();
        let expired = self.engine.expire_leases().unwrap();
        let expected: BTreeSet<Cre> = self
            .held
            .iter()
            .filter(|(_, h)| h.lease_end.is_some_and(|t| t <= now))
            .map(|(c, _)| *c)
            .collect();
        check_eq!(expired.iter().copied().collect::<BTreeSet<_>>(), expected, "expired leases");
        self.expired_now = expired.len();
        for cre in expired {
            self.oracle.revoke(&json::identity(&cre));
            self.end(cre);
            count("lease_expired");
        }
        Ok(())
    }

    fn clock_now(&self) -> u64 {
        entelia_engine::clock::Clock::now_ms(self.clock)
    }

    fn acquire(&mut self, executor: Option<Cre>, w: u8) -> Result<(), TestCaseError> {
        let (worker, lease_ms) = Self::worker(w);
        let dem = self.oracle.executable_dem();
        let e = self.engine.acquire(&AcquireRequest {
            classes: None,
            worker: worker.clone(),
            executor,
            lease_ms,
        });
        let cre = match (&e, executor) {
            (Ok(Some(a)), None) => {
                // P-10: an offered executor is a member of Executable_DEM.
                ensure!(
                    dem.contains(&json::identity(&a.executor)),
                    "offered {:?} not in {dem:?}",
                    a.executor
                );
                count("offered");
                a.executor
            }
            (Ok(None), None) => {
                // Fifo without delays declines only when Executable_DEM is empty.
                ensure!(dem.is_empty(), "nothing offered, Executable_DEM = {dem:?}");
                return Ok(());
            }
            (_, Some(c)) => c,
            (Err(e), None) => return Err(TestCaseError::fail(format!("offered acquire failed: {e:?}"))),
        };
        let o = self.oracle.acquire(&json::identity(&cre), &worker);
        match (e, o) {
            (Ok(Some(a)), Ok((x, view, j))) => {
                check_eq!((a.x, json::view(&a.view), a.observed_at), (x, view, j), "acquire {cre:?}");
                ensure!(!self.ended.contains(&a.x), "right {} issued again", a.x);
                self.holder.insert(a.x, cre);
                self.held
                    .insert(cre, Held { worker, x: a.x, n: a.n, view: a.view, lease_end: a.lease_expires });
            }
            (Err(e), Err(r)) => {
                check_eq!(code(&e), r, "acquire {cre:?} rejected");
                count(rejection_name(&r));
            }
            (e, o) => {
                return Err(TestCaseError::fail(format!("acquire {cre:?}: engine {e:?}, oracle {o:?}")));
            }
        }
        Ok(())
    }

    fn commit(
        &mut self,
        cre: Cre,
        h: &Held,
        x: u64,
        n: u64,
        steps: Vec<LocalStep>,
    ) -> Result<(), TestCaseError> {
        let request = CommitRequest {
            executor: cre,
            worker: h.worker.clone(),
            x,
            n,
            steps: steps.clone(),
            inputs: vec![],
        };
        let pre = self.engine.snapshot().unwrap();
        let e = self.engine.commit(&request);
        self.engine.checkpoint_if_due().unwrap();
        let o = self.oracle.commit(&json::identity(&cre), &h.worker, x, n, &json::local_steps(&steps));
        match (e, o) {
            (Ok(r), Ok(view)) => {
                check_eq!(r.next.as_ref().map(|(_, v)| json::view(v)), view, "commit {cre:?} result");
                // P-6: a proposal that is an LExec_n on the view is applied (the oracle agreed).
                if steps.is_empty() {
                    let after = self.engine.executable().unwrap();
                    count(if after.contains(&cre) {
                        "empty_stays_executable"
                    } else {
                        "empty_not_executable"
                    });
                } else {
                    let record = self.engine.journal(r.record, 1).unwrap().remove(0).1;
                    self.coverage(cre, h, n, &steps, &record.steps, &pre);
                }
                self.applied.insert((x, n), (cre, h.worker.clone(), r.record, r.generation));
                match r.next {
                    Some((next_n, view)) => {
                        let held = self.held.get_mut(&cre).unwrap();
                        (held.n, held.view) = (next_n, view);
                    }
                    None => {
                        self.held.remove(&cre);
                        self.end_right_x(x);
                    }
                }
            }
            (Err(e), Err(r)) => {
                check_eq!(code(&e), r, "commit {cre:?} rejected");
                count(rejection_name(&r));
            }
            (e, o) => {
                return Err(TestCaseError::fail(format!(
                    "commit {cre:?} {steps:?}: engine {e:?}, oracle {o:?}"
                )));
            }
        }
        Ok(())
    }

    /// A restore applied: every held right ended; the last few kept for `AfterRestore`.
    fn restored_now(&mut self) {
        for (cre, h) in std::mem::take(&mut self.held) {
            self.end_right(cre);
            self.restored.push((cre, h));
        }
        let excess = self.restored.len().saturating_sub(8);
        self.restored.drain(..excess);
    }

    fn end(&mut self, cre: Cre) {
        if self.held.remove(&cre).is_some() {
            self.end_right(cre);
        }
    }

    fn end_right(&mut self, cre: Cre) {
        let xs: Vec<u64> = self.holder.iter().filter(|(_, c)| **c == cre).map(|(x, _)| *x).collect();
        for x in xs {
            self.end_right_x(x);
        }
    }

    fn end_right_x(&mut self, x: u64) {
        self.holder.remove(&x);
        self.ended.insert(x);
    }

    /// Coverage of an accepted non-empty commit: `steps` local, `realized` from the journal, `pre`
    /// the snapshot before it.
    fn coverage(
        &self,
        actor: Cre,
        h: &Held,
        n: u64,
        steps: &[LocalStep],
        realized: &[RealizedStep],
        pre: &entelia_engine::engine::LogicalSnapshot,
    ) {
        let owner = |p: &Endpoint| -> Option<Cre> {
            pre.channels
                .iter()
                .find(|c| c.name == p.chan)
                .map(|c| if p.sign == Sign::Plus { c.plus.0 } else { c.minus.0 })
        };
        let live_names: BTreeSet<ChannelName> = pre.channels.iter().map(|c| c.name).collect();
        let mut named_here: BTreeSet<ChannelName> = BTreeSet::new();
        let mut reused: BTreeSet<ChannelName> = BTreeSet::new();
        for (i, s) in steps.iter().enumerate() {
            let reached = match check(&h.view, n, &steps[..i]) {
                Ok(Some(v)) => v,
                _ => h.view.clone(),
            };
            let name = |kind: &'static str| {
                count(kind);
            };
            match s {
                LocalStep::Comp { .. } => name("step:comp"),
                LocalStep::Write { p, .. } => {
                    name("step:write");
                    if reused.contains(&p.chan) {
                        count("name_reused_then_io");
                    }
                }
                LocalStep::Read { p, u, .. } => {
                    name("step:read");
                    if let Some(RealizedStep::Read { u: actual, .. }) = realized.get(i) {
                        if actual != u {
                            count("read_with_arrivals");
                        }
                    }
                    if named_here.contains(&p.chan) {
                        count("read_on_channel_allocated_in_execution");
                    }
                    if reused.contains(&p.chan) {
                        count("name_reused_then_io");
                    }
                }
                LocalStep::Spawn { e, .. } | LocalStep::Dup { f: e, .. } => {
                    name(if matches!(s, LocalStep::Spawn { .. }) { "step:spawn" } else { "step:dup" });
                    let canonical = ChannelName::Alloc { x: h.x, n, i: i as u64 + 1 };
                    if *e != canonical {
                        count("noncanonical_name");
                    }
                    if live_names.contains(e) && !h.view.endpoints.keys().any(|p| p.chan == *e) {
                        count("hidden_channel_name");
                    }
                    if !named_here.insert(*e) {
                        count("name_reused_in_execution");
                        reused.insert(*e);
                    }
                    if let LocalStep::Dup { q, .. } = s {
                        if reached.endpoints.contains_key(&q.dual()) {
                            count("self_dup");
                        } else if matches!(realized.get(i), Some(RealizedStep::Dup { target, .. }) if *target == actor)
                        {
                            count("dup_hidden_dual_own");
                        }
                    }
                }
                LocalStep::Xfer { q, .. } => {
                    name("step:xfer");
                    if reached.endpoints.contains_key(&q.dual()) {
                        count("self_xfer");
                    } else if matches!(realized.get(i), Some(RealizedStep::Xfer { target, .. }) if *target == actor)
                    {
                        count("xfer_hidden_dual_own");
                    }
                }
                LocalStep::Close { .. } => name("step:close"),
                LocalStep::Term => {
                    name("step:term");
                    count("term_n0_closed");
                }
            }
        }
        // Touched executors with a declared context: not executable before, executable after,
        // and touched by this commit.
        let after = self.engine.executable().unwrap();
        let last_decl: BTreeMap<Cre, bool> = {
            let mut m = BTreeMap::new();
            for r in &pre.journal {
                m.insert(r.actor, r.decl.is_some());
            }
            m
        };
        for s in realized {
            let (target, kind) = match s {
                RealizedStep::Write { p, .. } => (owner(&p.dual()), "touched_decl_write"),
                RealizedStep::Dup { target, .. } => (Some(*target), "touched_decl_dup"),
                RealizedStep::Xfer { target, .. } => (Some(*target), "touched_decl_xfer"),
                _ => continue,
            };
            if let Some(t) = target {
                if t != actor
                    && last_decl.get(&t) == Some(&true)
                    && !pre.executable.contains(&t)
                    && after.contains(&t)
                {
                    count(kind);
                }
            }
        }
    }

    /// After every transition: the result snapshots agree, and P-1–P-10 hold.
    fn compare(&mut self, before: &Value) -> Result<(), TestCaseError> {
        let engine_snapshot = self.engine.snapshot().unwrap();
        let snapshot = json::snapshot(&engine_snapshot);
        let oracle = self.oracle.snapshot();
        if snapshot != oracle {
            return Err(TestCaseError::fail(format!(
                "snapshots differ\n  engine: {}\n  oracle: {}",
                serde_json::to_string(&snapshot).unwrap(),
                serde_json::to_string(&oracle).unwrap()
            )));
        }
        // P-1: the materialized state is the replay of the journal.
        if let Err(e) = self.engine.verify() {
            return Err(TestCaseError::fail(format!("verify: {e:?}")));
        }
        // P-2: every end of a live channel is owned by a live executor.
        let executors = snapshot["executors"].as_object().unwrap();
        for (name, c) in snapshot["channels"].as_object().unwrap() {
            for end in ["+", "-"] {
                let owner = c[end]["owner"].as_str().unwrap();
                ensure!(executors.contains_key(owner), "{name}{end} owned by {owner}, not live");
            }
        }
        // P-3 and P-5: rights.
        let length = engine_snapshot.horizon + engine_snapshot.journal.len() as u64;
        for r in &engine_snapshot.rights {
            ensure!(!self.ended.contains(&r.x), "ended right {} held again", r.x);
            ensure!(self.holder.get(&r.x) == Some(&r.executor), "right {} held by {:?}", r.x, r.executor);
            ensure!(r.observed_at <= length, "observed_at {} > |J| = {length}", r.observed_at);
            ensure!(
                self.oracle.rel_holds(&json::identity(&r.executor)) == Some(true),
                "Rel fails for the right of {:?}",
                r.executor
            );
        }
        ensure!(
            engine_snapshot.rights.len() == self.held.len(),
            "driver holds {:?}, engine {:?}",
            self.held.keys().collect::<Vec<_>>(),
            engine_snapshot.rights
        );
        // P-8: allocation names and spawned identities never repeat.
        for (i, r) in engine_snapshot.journal.iter().enumerate() {
            if !self.seen_records.insert((r.generation, engine_snapshot.horizon + i as u64 + 1)) {
                continue;
            }
            for s in &r.steps {
                let fresh = match s {
                    RealizedStep::Spawn { child, e, .. } => {
                        vec![
                            format!("chan {}", json::channel_key(e)),
                            format!("cre {}", json::identity(child)),
                        ]
                    }
                    RealizedStep::Dup { f, .. } => vec![format!("chan {}", json::channel_key(f))],
                    _ => vec![],
                };
                for name in fresh {
                    ensure!(self.allocated.insert(name.clone()), "{name} allocated twice");
                }
            }
        }
        // P-9: per channel end, initial + written − read over the retained journal = current;
        // from M0, so while nothing is forgotten (after, `verify` checks the replay from the base).
        if engine_snapshot.horizon == 0 {
            self.accounting(&engine_snapshot)?;
        }
        // P-7 (E-X1, E-X2): `Executable` changes only by a record or a restore. An executor
        // leaves it by its own empty commit (its context becomes its declared one), by ending, or
        // by a restore; it enters it as a new executor, by a commit of its own or of another
        // executor (a touch), or by a restore.
        let set = |s: &Value| -> BTreeSet<String> {
            s["executable"].as_array().unwrap().iter().map(|v| v.as_str().unwrap().to_string()).collect()
        };
        let (was, now) = (set(before), set(&snapshot));
        let journal = snapshot["journal"].as_array().unwrap();
        let journal_grew = journal.len() > before["journal"].as_array().unwrap().len();
        let restored = snapshot["generation"] != before["generation"];
        let last = journal.last().filter(|_| journal_grew);
        let last_actor = last.map(|r| r["actor"].as_str().unwrap().to_string());
        let last_empty = last.is_some_and(|r| !r["decl"].is_null());
        for c in was.difference(&now) {
            let own_empty = last_actor.as_deref() == Some(c.as_str()) && last_empty;
            let ended = !snapshot["executors"].as_object().unwrap().contains_key(c.as_str());
            ensure!(
                own_empty || ended || restored,
                "P-7: {c} left Executable without its empty commit, its end or a restore"
            );
        }
        for c in now.difference(&was) {
            ensure!(journal_grew || restored, "P-7: {c} entered Executable without a record or a restore");
        }
        // E-X2 change-back V0 → V1 → V0: an executor whose last record is an empty one (declared
        // context V0) becomes executable by another executor's commit in the same generation (V1),
        // then not executable again with that same record still its last (V0). In the CEM others
        // only add to a context (free monoid), so the way back is a restore to a prefix that keeps
        // the empty record and drops the touch.
        let last_decl_record = |snapshot: &Value, c: &str| -> Option<u64> {
            let last = snapshot["journal"].as_array().unwrap().iter().rev().find(|r| r["actor"] == c)?;
            (!last["decl"].is_null()).then(|| last["index"].as_u64().unwrap())
        };
        if let Some(a) = &last_actor {
            self.raised.remove(a);
        }
        for c in was.difference(&now) {
            if let Some(index) = self.raised.remove(c) {
                if last_decl_record(&snapshot, c) == Some(index) {
                    count("change_back");
                }
            }
        }
        if restored {
            self.raised.clear();
        }
        for c in now.difference(&was) {
            let by_another = journal_grew && !restored && last_actor.as_deref() != Some(c.as_str());
            if let (true, Some(index)) = (by_another, last_decl_record(&snapshot, c)) {
                self.raised.insert(c.clone(), index);
            }
        }
        self.snapshot = snapshot;
        Ok(())
    }

    fn accounting(&self, s: &entelia_engine::engine::LogicalSnapshot) -> Result<(), TestCaseError> {
        let mut h: BTreeMap<Endpoint, Payload> = BTreeMap::new();
        for c in &self.m0.channels {
            h.insert(Endpoint::new(ChannelName::Init(c.k), Sign::Plus), c.plus.1.clone());
            h.insert(Endpoint::new(ChannelName::Init(c.k), Sign::Minus), c.minus.1.clone());
        }
        for r in &s.journal {
            for step in &r.steps {
                match step {
                    RealizedStep::Write { p, v, .. } => {
                        let e = h.entry(*p).or_default();
                        *e = e.checked_add(v).unwrap();
                    }
                    RealizedStep::Read { q, v, .. } => {
                        let e = h.entry(*q).or_default();
                        let Some(rest) = e.checked_sub(v) else {
                            return Err(TestCaseError::fail(format!(
                                "read of {v:?} from {q:?} holding {e:?}"
                            )));
                        };
                        *e = rest;
                    }
                    RealizedStep::Redc { e } => {
                        h.remove(&Endpoint::new(*e, Sign::Plus));
                        h.remove(&Endpoint::new(*e, Sign::Minus));
                    }
                    _ => {}
                }
            }
        }
        for c in &s.channels {
            for (sign, (_, payload)) in [(Sign::Plus, &c.plus), (Sign::Minus, &c.minus)] {
                let expected = h.get(&Endpoint::new(c.name, sign)).cloned().unwrap_or_default();
                ensure!(
                    &expected == payload,
                    "accounting of {:?}{sign:?}: {expected:?} ≠ {payload:?}",
                    c.name
                );
            }
        }
        Ok(())
    }
}

fn history<S: Store>(store: S, m0: InitialConfig, acts: &[Act]) -> Result<(), TestCaseError> {
    history_with(store, m0, acts, EngineConfig::default())
}

fn history_with<S: Store>(
    store: S,
    m0: InitialConfig,
    acts: &[Act],
    config: EngineConfig,
) -> Result<(), TestCaseError> {
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let mut run = Run::new(store, m0, &clock, &notifier, config);
    run.compare(&run.snapshot.clone())?;
    for (i, act) in acts.iter().enumerate() {
        run.step(act).map_err(|e| TestCaseError::fail(format!("transition {} ({act:?}): {e}", i + 1)))?;
    }
    Ok(())
}

fn setting(name: &str, default: u32) -> u32 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn strategy() -> impl Strategy<Value = (InitialConfig, Vec<Act>)> {
    let len = setting("ENTELIA_DIFF_LEN", 2000) as usize;
    (m0(), prop::collection::vec(act(), 200.min(len)..=len))
}

fn run_all(name: &str, each: impl Fn(InitialConfig, Vec<Act>) -> Result<(), TestCaseError>) {
    run_cases(name, setting("ENTELIA_DIFF_CASES", 12), each)
}

fn run_cases(name: &str, cases: u32, each: impl Fn(InitialConfig, Vec<Act>) -> Result<(), TestCaseError>) {
    let config = Config {
        cases,
        // A failing history, shrunk, is saved here and replayed first by later runs.
        failure_persistence: Some(Box::new(FileFailurePersistence::Direct(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/regressions/differential.txt"
        )))),
        ..Config::default()
    };
    // A fixed seed by default, so that a run and its coverage are reproducible; set
    // `ENTELIA_DIFF_SEED` to explore other histories.
    let seed = u64::from(setting("ENTELIA_DIFF_SEED", 1));
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    let mut runner = TestRunner::new_with_rng(config, TestRng::from_seed(RngAlgorithm::ChaCha, &bytes));
    if let Err(e) = runner.run(&strategy(), |(m0, acts)| each(m0, acts)) {
        panic!("{name}: {e}");
    }
}

/// Coverage is checked on the in-memory run, which sees the most histories.
#[test]
fn engine_agrees_with_the_oracle_in_memory() {
    run_all("memory", |m0, acts| history(SqliteStore::memory().unwrap(), m0, &acts));
    let coverage = COVERAGE.with(|c| c.borrow().clone());
    let missing: Vec<&&str> = REQUIRED.iter().filter(|k| !coverage.contains_key(**k)).collect();
    eprintln!("coverage: {coverage:?}");
    assert!(missing.is_empty(), "never reached: {missing:?}");
}

#[test]
fn engine_agrees_with_the_oracle_on_a_file() {
    run_all("file", |m0, acts| {
        let dir = tempfile::tempdir().unwrap();
        history(SqliteStore::create(&dir.path().join("state.db")).unwrap(), m0, &acts)
    });
}

#[test]
fn engine_agrees_with_the_oracle_when_transactions_run_twice() {
    run_all("twice", |m0, acts| history(twice::Twice(SqliteStore::memory().unwrap()), m0, &acts));
}

/// Checkpoints after every record and after every third (engine.md §9): restores start from a
/// checkpoint at, or below, their prefix; `verify` compares every checkpoint with the replay.
#[test]
fn engine_agrees_with_the_oracle_with_checkpoints() {
    for interval in [1, 3] {
        let config = EngineConfig { checkpoint_interval_records: interval, ..EngineConfig::default() };
        let cases = setting("ENTELIA_DIFF_CASES", 12).div_ceil(2);
        run_cases(&format!("checkpoints every {interval}"), cases, |m0, acts| {
            history_with(SqliteStore::memory().unwrap(), m0, &acts, config)
        });
    }
}
