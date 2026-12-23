//! Conformance of a recorded HTTP history to the DEM (`verification.md` §8): is there an order of
//! the recorded operations that the oracle accepts, answer for answer?
//!
//! The history comes from a recorder outside every client and outside the server. It logs each
//! request before forwarding it, then the server's answer, which it reads to the end even when
//! the client has gone. So a Worker that dies loses nothing from it.
//!
//! **Observed facts** are the requests and their answers. **Server facts** obtained after the run
//! (commit outcomes, the final snapshot) settle only whether an operation happened and where:
//! never what it computed. **Expectations** (rights, views, records, refusals, snapshots) are
//! computed by the oracle.
//!
//! **The search.** Each operation takes effect at one point between its request and its answer
//! (linearizability). The checker searches for an order of all operations that:
//! - respects that real-time precedence;
//! - is accepted by the oracle, transition by transition;
//! - gives every answer the oracle computes at that point.
//!
//! Positional facts prune the search:
//! - record indices order commits;
//! - right numbers order acquires (the smallest unissued, D6);
//! - generations order restores.
//!
//! **What is never invented.** A right ends only by:
//! - an observed release, admin revoke, `term`, restore or server start rule; or
//! - a lease expiry, which is a revoke (D6). An expiry is admitted only where the lease evidence
//!   allows it: after the right's earliest possible lease end.
//!
//! No revoke is synthesized to fit the history. A `stale_right` answer must be explained by one
//! of those events; it is never evidence of one.
//!
//! **Worker credentials** (engine.md §18; E-10), access control outside the model, are checked
//! with it: a disable (or the recovery step that disables every credential) revokes, at its point,
//! every right acquired under the credentials it disables; no acquire succeeds and no commit
//! applies under a credential disabled at its point; and a refusal as `disabled` must come after
//! the disable. The credential of a right is the acquire answer's `credential` (absent: the
//! unrestricted token); a lost acquire is tried under each credential whose Workers its Worker
//! name could be, and under the unrestricted token. A credential's **scope** is checked too: an
//! answered acquire under a credential with classes gives an executor of one of them. Its class is
//! the facts' `classifier` applied to the answer's view (which the model checks against its own
//! state); a credential's classes are those of its add (`201`) in the log, or of the facts'
//! `credential_classes` for the initial set. Without a `classifier`, or for a credential whose
//! classes are not known, the scope is not checked.
//!
//! **Operations whose answer was lost** (a 5xx, or no answer before the server died):
//! - settled by a server fact when there is one (a commit by its outcome);
//! - otherwise tried both ways, and reported as inferred.
//!
//! **Verdicts:**
//! - **pass:** an order was found;
//! - **fail:** none exists;
//! - **inconclusive:** the evidence is missing, or the search budget ran out. Never reported as a
//!   pass.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;

use serde_json::{Value, json};

use crate::dem::LStep;
use crate::{Oracle, Rejection};

/// One recorded operation, as the checker reads it.
#[derive(Clone, Debug)]
pub struct Op {
    pub id: u64,
    /// When the recorder sent the request, and when it had the whole answer (ms, the server's
    /// clock: both run on one machine). `recv` is `f64::INFINITY` with no answer; the parser
    /// then bounds it by the next server outage.
    pub send: f64,
    pub recv: f64,
    pub kind: Kind,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Answer<T> {
    Known(T),
    /// The answer was lost: the operation may or may not have taken effect.
    Unknown,
}

#[derive(Clone, Debug)]
pub enum Kind {
    Acquire {
        worker: String,
        requested: Option<String>,
        lease_ms: Option<u64>,
        answer: Answer<Acquired>,
        /// The Worker credentials it may have been under (`None`: the unrestricted token): one,
        /// from the answer; for a lost answer, every one its Worker name allows.
        credential: Vec<Option<String>>,
        /// For an answered acquire: why its executor is outside its credential's classes (engine.md
        /// §18), read from the answer's view; `None` if it is not, or that is not known.
        outside: Option<String>,
    },
    AcquireRefused {
        worker: String,
        executor: String,
        code: String,
    },
    Commit {
        executor: String,
        worker: String,
        x: u64,
        n: u64,
        steps: Arc<Vec<LStep>>, // parsed once, when the history is read
        answer: Answer<CommitAnswer>,
    },
    Release {
        executor: String,
        worker: String,
        x: u64,
        answer: Answer<bool>,
    },
    Heartbeat {
        worker: String,
        lease_ms: u64,
        rights: Vec<(String, u64)>,
        ended: Answer<BTreeSet<u64>>,
    },
    /// Pending inputs or an output post: the right `(worker, x)` was held (`true`) or not.
    RightCheck {
        executor: String,
        worker: String,
        x: u64,
        held: bool,
    },
    RightsOf {
        worker: String,
        rights: BTreeSet<(String, u64, u64)>,
    },
    AdminRights {
        rights: BTreeSet<(String, String, u64, u64)>,
    },
    Snapshot {
        snapshot: Value,
    },
    /// Journal records from `from` on (`api.md` §5): the page, or the horizon of a refusal
    /// `beyond_retention`.
    Journal {
        from: u64,
        answer: Result<Value, u64>,
    },
    /// With `right`, the guarded revoke: it ends the right only if it is that one.
    Revoke {
        executor: String,
        right: Option<u64>,
        answer: Answer<()>,
    },
    /// With `expected`, the guarded restore: applied only at that generation. A known `None`
    /// answer is a refusal: `bad_prefix`, or `generation_changed` with the generation it saw.
    Restore {
        prefix: u64,
        expected: Option<u64>,
        answer: Answer<Option<(u64, u64)>>,
        changed: Option<u64>,
        /// Refused as `beyond_retention`: a forgotten point (D13).
        forgotten: bool,
    },
    /// The Engine's `forget(before)` (engine.md §3.7): a known `Some((h, g, l))` is the horizon
    /// after it, the generation and the journal length,
    /// a known `None` the refusal `bad_prefix`, or `generation_changed` with the generation it saw.
    /// Applied only at the generation `expected`.
    Forget {
        before: u64,
        expected: Option<u64>,
        answer: Answer<Option<(u64, u64, u64)>>,
        changed: Option<u64>,
    },
    Outcome {
        x: u64,
        n: u64,
        answer: Value,
    },
    /// The server started again: its start rule revokes every unleased right, or keeps them.
    Start {
        revoke_unleased: bool,
    },
    /// A Worker credential added (`201`): enabled from its point, even after a `DisableAll`.
    AddCredential {
        name: String,
        answer: Answer<()>,
    },
    /// A Worker credential disabled (engine.md §18): at its point it is disabled and every right
    /// acquired under it revoked. `name: None`: every credential (the recovery step).
    DisableCredential {
        name: Option<String>,
        answer: Answer<()>,
    },
    /// A request refused because its credential is disabled: the disable came before.
    RefusedDisabled {
        credential: String,
    },
    /// Recorded, with no DEM meaning or not checked here (the External API, exposure, reads).
    Other {
        what: String,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Acquired {
    pub executor: String,
    pub x: u64,
    pub view: Value,
    pub observed_at: u64,
    pub lease_expires: Option<f64>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum CommitAnswer {
    /// Applied as `record` in `generation`; the view after, `None` after `term`. `view` is
    /// `Unknown` for a commit known applied only by its outcome.
    Applied {
        record: u64,
        generation: u64,
        view: Answer<Option<Value>>,
    },
    /// Not applied, as the outcome query settled.
    NotApplied,
    Refused {
        code: String,
        index: Option<u64>,
        premise: Option<String>,
    },
}

/// What a passing check had to infer: reported, never hidden.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Inference {
    /// A leased right ended by expiry before operation `before`.
    Expiry { executor: String, x: u64, before: u64 },
    /// An operation with a lost answer did, or did not, take effect.
    Lost { op: u64, happened: bool },
    /// An offered acquire with a lost answer took this executor.
    OfferedTo { op: u64, executor: String },
}

#[derive(Debug)]
pub enum Verdict {
    Pass { inferred: Vec<Inference> },
    Fail { reason: String },
    Inconclusive { reason: String },
}

#[derive(Clone)]
struct Lease {
    /// The earliest the lease can end (ms); `None`: no lease.
    earliest_end: Option<f64>,
}

/// The credentials' states as the checker knows them: those disabled, and whether the recovery
/// step disabled every one before, except those added since.
#[derive(Clone, Default, Hash)]
struct Credentials {
    disabled: BTreeSet<String>,
    all: bool,
    added_since: BTreeSet<String>,
    /// The credential each right was acquired under, by right identity.
    of_right: BTreeMap<u64, Option<String>>,
}

impl Credentials {
    fn is_disabled(&self, name: &str) -> bool {
        self.disabled.contains(name) || (self.all && !self.added_since.contains(name))
    }
}

#[derive(Clone)]
struct State {
    oracle: Oracle,
    credentials: Credentials,
    /// `(x, n) → (record, generation)` of applied commits: the outcome contract (`api.md` §3.5).
    receipts: BTreeMap<(u64, u64), (u64, u64)>,
    leases: BTreeMap<u64, Lease>,
    /// Receipts of rights below it were reclaimed by a forget (engine.md §3.7 step 4).
    x_floor: u64,
    /// The linearization point reached (ms).
    now: f64,
    inferred: Vec<Inference>,
}

pub struct Checker {
    ops: Arc<[Op]>, // shared: a search frame borrows its operation, never copies it
    keys: Vec<u64>,
    budget: u64,
    nodes: u64,
    failed: HashSet<u64>,
    deepest: (usize, String),
}

const DEFAULT_BUDGET: u64 = 2_000_000;
/// Where the search has a choice, the state is kept whole every this many levels (`Checker::search`).
const KEPT_EVERY: usize = 8;

impl Checker {
    pub fn new(mut ops: Vec<Op>) -> Checker {
        // An operation the oracle does not model changes no state, so it fits anywhere in its own
        // window whatever the order of the others (linearizability is local): leaving it out of
        // the search changes no verdict and saves orderings.
        ops.retain(|op| !matches!(op.kind, Kind::Other { .. }));
        ops.sort_by(|a, b| a.send.total_cmp(&b.send).then(a.id.cmp(&b.id)));
        let keys = ops
            .iter()
            .map(|op| {
                let mut h = DefaultHasher::new();
                (op.id, 0x9e37_79b9_7f4a_7c15_u64).hash(&mut h);
                h.finish()
            })
            .collect();
        Checker {
            ops: ops.into(),
            keys,
            budget: DEFAULT_BUDGET,
            nodes: 0,
            failed: HashSet::new(),
            deepest: (0, String::new()),
        }
    }

    pub fn with_budget(mut self, budget: u64) -> Checker {
        self.budget = budget;
        self
    }

    pub fn run(mut self, oracle: Oracle) -> Verdict {
        let state = State {
            oracle,
            credentials: Credentials::default(),
            receipts: BTreeMap::new(),
            leases: BTreeMap::new(),
            x_floor: 0,
            now: f64::MIN,
            inferred: vec![],
        };
        let placed = vec![false; self.ops.len()];
        match self.search(state, None, &mut vec![], &placed, 0, 0) {
            Ok(Some(inferred)) => Verdict::Pass { inferred },
            Ok(None) => {
                let (depth, why) = &self.deepest;
                Verdict::Fail {
                    reason: format!(
                        "no order of the {} operations is accepted by the oracle; the longest accepted prefix \
                         has {depth}, then: {why}",
                        self.ops.len()
                    ),
                }
            }
            Err(()) => Verdict::Inconclusive {
                reason: format!(
                    "the search budget ({} states) ran out before an order was found or ruled out",
                    self.budget
                ),
            },
        }
    }

    /// Depth-first: the next operation is one that no unplaced operation precedes in real time.
    /// `path` is how this state was reached: for each level, the operation placed and which of
    /// its states was taken. `kept` is the state at a level of that path, kept whole (`KEPT_EVERY`).
    fn search(
        &mut self,
        state: State,
        kept: Option<(&State, usize)>,
        path: &mut Vec<(usize, usize)>,
        placed: &[bool],
        count: usize,
        key: u64,
    ) -> Result<Option<Vec<Inference>>, ()> {
        if count == self.ops.len() {
            return Ok(Some(state.inferred.clone()));
        }
        self.nodes += 1;
        if self.nodes > self.budget {
            return Err(());
        }
        let memo = key ^ fingerprint(&state);
        if self.failed.contains(&memo) {
            return Ok(None);
        }
        let first_answer = (0..self.ops.len())
            .filter(|&i| !placed[i])
            .map(|i| self.ops[i].recv)
            .fold(f64::INFINITY, f64::min);
        let mut candidates: Vec<usize> =
            (0..self.ops.len()).filter(|&i| !placed[i] && self.ops[i].send <= first_answer).collect();
        candidates.sort_by(|&a, &b| self.ops[a].recv.total_cmp(&self.ops[b].recv));
        // A refusal as disabled changes no state. Where its credential is disabled already, it is placed here and nowhere
        // else: an order that places it later is one with it here, every other operation then in the same state, at a
        // time no later than any unplaced answer (it is a candidate). Without this, each order of overlapping refusals
        // counted as another search.
        if let Some(&i) = candidates.iter().find(|&&i| {
            matches!(&self.ops[i].kind, Kind::RefusedDisabled { credential } if state.credentials.is_disabled(credential))
        }) {
            candidates = vec![i];
        }
        // The first candidate takes the state. The others need it again: where there is a choice, it is kept whole
        // every KEPT_EVERY levels, and in between made again, when a later candidate is tried, from the last one kept by
        // placing again the operations placed since; once made here, it is kept here. Keeping it at every level made
        // memory the depth times the state, which grows with the history, while most choices are never taken back.
        let mut here_kept = (candidates.len() > 1 && kept.is_none_or(|(_, at)| count - at >= KEPT_EVERY))
            .then(|| state.clone());
        let mut state = Some(state);
        for i in candidates {
            let here = match state.take() {
                Some(s) => s,
                None => {
                    if here_kept.is_none() {
                        here_kept = Some(self.again(kept.expect("kept where there is a choice"), path));
                    }
                    here_kept.clone().expect("kept here")
                }
            };
            let below = here_kept.as_ref().map(|h| (h, count)).or(kept);
            let ops = Arc::clone(&self.ops);
            for (b, next) in self.apply(here, &ops[i], count).into_iter().enumerate() {
                let mut placed = placed.to_vec();
                placed[i] = true;
                path.push((i, b));
                let found = self.search(next, below, path, &placed, count + 1, key ^ self.keys[i]);
                path.pop();
                if let Some(found) = found? {
                    return Ok(Some(found));
                }
            }
        }
        self.failed.insert(memo);
        Ok(None)
    }

    fn note(&mut self, depth: usize, op: &Op, why: String) {
        if depth >= self.deepest.0 {
            self.deepest = (depth, format!("operation {} ({:?}): {why}", op.id, short(&op.kind)));
        }
    }

    /// The state at the end of `path`, from the one kept at level `at`: each operation placed again leads to the
    /// same states, in the same order. What it notes was noted the first time.
    fn again(&mut self, (state, at): (&State, usize), path: &[(usize, usize)]) -> State {
        let deepest = self.deepest.clone();
        let ops = Arc::clone(&self.ops);
        let mut s = state.clone();
        for (level, &(i, b)) in path.iter().enumerate().skip(at) {
            s = self
                .apply(s, &ops[i], level)
                .into_iter()
                .nth(b)
                .expect("an operation placed again leads to the same states");
        }
        self.deepest = deepest;
        s
    }

    /// Every state the operation can lead to at this point (none: it cannot be placed here).
    fn apply(&mut self, state: State, op: &Op, depth: usize) -> Vec<State> {
        let now = state.now.max(op.send);
        if now > op.recv {
            self.note(depth, op, "an earlier expiry would have to come after its answer".into());
            return vec![];
        }
        let mut s = state;
        s.now = now;
        let result = match &op.kind {
            Kind::Acquire { worker, requested, lease_ms, answer, credential, outside } => match answer {
                Answer::Known(a) => {
                    let credential = credential.first().cloned().flatten();
                    if let Some(why) = outside {
                        Err(why.clone())
                    } else if credential.as_deref().is_some_and(|c| s.credentials.is_disabled(c)) {
                        Err(format!("right {} acquired under the disabled credential {credential:?}", a.x))
                    } else {
                        self.acquire_known(s, op, worker, requested, lease_ms, a).map(|mut s| {
                            s.credentials.of_right.insert(a.x, credential);
                            vec![s]
                        })
                    }
                }
                Answer::Unknown => {
                    let mut out = vec![];
                    for c in credential {
                        if c.as_deref().is_some_and(|c| s.credentials.is_disabled(c)) {
                            continue;
                        }
                        let issued = s.oracle.issued_count() as u64;
                        for mut t in self.acquire_lost(s.clone(), op, worker, requested, *lease_ms) {
                            if t.oracle.issued_count() as u64 > issued {
                                t.credentials.of_right.insert(issued, c.clone());
                            }
                            out.push(t);
                        }
                    }
                    if out.is_empty() {
                        // under a disabled credential only: refused, nothing happened
                        let mut not = s;
                        not.inferred.push(Inference::Lost { op: op.id, happened: false });
                        out.push(not);
                    }
                    Ok(out)
                }
            },
            Kind::AcquireRefused { worker, executor, code } => {
                expect_with_expiries(s, op, |o| match o.clone().acquire(executor, worker) {
                    Err(r) if r.code() == code => Ok(()),
                    Err(Rejection::RightHeld) => Err(Need::End(executor.clone())),
                    other => Err(Need::No(format!("the oracle gives {other:?}, the server {code}"))),
                })
                .map(|s| vec![s])
            }
            Kind::Commit { executor, worker, x, n, steps, answer } => match answer {
                Answer::Known(CommitAnswer::Applied { record, generation, view }) => {
                    match s.credentials.of_right.get(x).cloned().flatten() {
                        Some(c) if s.credentials.is_disabled(&c) => {
                            Err(format!("a commit applied under right {x} of the disabled credential {c:?}"))
                        }
                        _ => commit_applied(s, executor, worker, *x, *n, steps, *record, *generation, view)
                            .map(|s| vec![s]),
                    }
                }
                Answer::Known(CommitAnswer::NotApplied) => Ok(vec![s]),
                Answer::Known(CommitAnswer::Refused { code, index, premise }) => {
                    let (index, premise) = (*index, premise.clone());
                    expect_with_expiries(s, op, |o| {
                        match o.clone().commit_steps(executor, worker, *x, *n, steps) {
                            Err(Rejection::StaleRight) if code == "stale_right" => Ok(()),
                            // Held in the oracle: the server's refusal needs the right ended first
                            // (it checks the right before the steps, api.md §3.2).
                            _ if code == "stale_right" => Err(Need::End(executor.clone())),
                            Err(Rejection::IllegalStep { index: i, premise: p })
                                if code == "illegal_step"
                                    && index == Some(i as u64)
                                    && premise.as_deref() == Some(p.as_str()) =>
                            {
                                Ok(())
                            }
                            other => Err(Need::No(format!(
                                "the oracle gives {other:?}, the server {code} {index:?} {premise:?}"
                            ))),
                        }
                    })
                    .map(|s| vec![s])
                }
                Answer::Unknown => {
                    let mut out = vec![];
                    let mut not = s.clone();
                    not.inferred.push(Inference::Lost { op: op.id, happened: false });
                    out.push(not);
                    let mut yes = s;
                    if yes.oracle.clone().commit_steps(executor, worker, *x, *n, steps).is_ok() {
                        let (record, generation) = (yes.oracle.journal_len() + 1, yes.oracle.generation());
                        if let Ok(mut y) = commit_applied(
                            yes.clone(),
                            executor,
                            worker,
                            *x,
                            *n,
                            steps,
                            record,
                            generation,
                            &Answer::Unknown,
                        ) {
                            y.inferred.push(Inference::Lost { op: op.id, happened: true });
                            out.push(y);
                        }
                        yes.inferred.clear();
                    }
                    Ok(out)
                }
            },
            Kind::Release { executor, worker, x, answer } => match answer {
                Answer::Known(true) => s
                    .oracle
                    .release(executor, worker, *x)
                    .map(|()| vec![s.clone()])
                    .map_err(|r| format!("the oracle refuses the release: {r:?}")),
                Answer::Known(false) => {
                    expect_with_expiries(s, op, |o| match o.clone().release(executor, worker, *x) {
                        Err(Rejection::StaleRight) => Ok(()),
                        Ok(()) => Err(Need::End(executor.clone())),
                        Err(r) => Err(Need::No(format!("{r:?}"))),
                    })
                    .map(|s| vec![s])
                }
                Answer::Unknown => {
                    let mut not = s.clone();
                    not.inferred.push(Inference::Lost { op: op.id, happened: false });
                    let mut out = vec![not];
                    let mut yes = s;
                    if yes.oracle.release(executor, worker, *x).is_ok() {
                        yes.inferred.push(Inference::Lost { op: op.id, happened: true });
                        out.push(yes);
                    }
                    Ok(out)
                }
            },
            Kind::Heartbeat { worker, lease_ms, rights, ended } => match ended {
                Answer::Unknown => Ok(vec![s]),
                Answer::Known(ended) => {
                    let mut s = s;
                    let mut error = None;
                    for (executor, x) in rights {
                        let held =
                            |o: &Oracle| o.right(executor).is_some_and(|(w, r, _)| w == *worker && r == *x);
                        if ended.contains(x) {
                            if held(&s.oracle) {
                                match end_by_expiry(s.clone(), op, executor) {
                                    Some(t) => s = t,
                                    None => {
                                        error = Some(format!(
                                            "right {x} of {executor} is held and not expirable here"
                                        ));
                                        break;
                                    }
                                }
                            }
                        } else if held(&s.oracle) {
                            // The server sets the lease to its now + lease_ms, replacing the old one,
                            // which may be longer. An unleased right stays unleased (engine.md §3.5).
                            let renewed = op.send.floor() + *lease_ms as f64;
                            if let Some(lease) = s.leases.get_mut(x)
                                && lease.earliest_end.is_some()
                            {
                                lease.earliest_end = Some(renewed);
                            }
                        } else {
                            error = Some(format!("right {x} of {executor} is renewed but not held"));
                            break;
                        }
                    }
                    error.map_or(Ok(vec![s]), Err)
                }
            },
            Kind::RightCheck { executor, worker, x, held } => {
                let held = *held;
                expect_with_expiries(s, op, |o| {
                    let is = o.right(executor).is_some_and(|(w, r, _)| w == *worker && r == *x);
                    match (is, held) {
                        (a, b) if a == b => Ok(()),
                        (true, false) => Err(Need::End(executor.clone())),
                        _ => Err(Need::No("the right is not held".into())),
                    }
                })
                .map(|s| vec![s])
            }
            Kind::RightsOf { worker, rights } => expect_with_expiries(s, op, |o| {
                let mine: BTreeSet<(String, u64, u64)> = o
                    .rights()
                    .into_iter()
                    .filter(|(_, w, _, _)| w == worker)
                    .map(|(c, _, x, n)| (c, x, n))
                    .collect();
                match mine.difference(rights).next() {
                    Some((c, _, _)) if rights.is_subset(&mine) => Err(Need::End(c.clone())),
                    _ if mine == *rights => Ok(()),
                    _ => Err(Need::No(format!("the oracle has {mine:?}, the server {rights:?}"))),
                }
            })
            .map(|s| vec![s]),
            Kind::AdminRights { rights } => expect_with_expiries(s, op, |o| {
                let all: BTreeSet<(String, String, u64, u64)> = o.rights().into_iter().collect();
                match all.difference(rights).next() {
                    Some((c, _, _, _)) if rights.is_subset(&all) => Err(Need::End(c.clone())),
                    _ if all == *rights => Ok(()),
                    _ => Err(Need::No(format!("the oracle has {all:?}, the server {rights:?}"))),
                }
            })
            .map(|s| vec![s]),
            Kind::Snapshot { snapshot } => expect_with_expiries(s, op, |o| {
                if o.snapshot_is(snapshot) {
                    return Ok(());
                }
                let mine = o.snapshot(); // built whole only to say how they differ
                let theirs = snapshot["rights"].as_object();
                let extra = mine["rights"]
                    .as_object()
                    .into_iter()
                    .flat_map(|m| m.keys())
                    .find(|c| theirs.is_some_and(|t| !t.contains_key(*c)));
                match extra {
                    Some(c) => Err(Need::End(c.clone())),
                    None => {
                        Err(Need::No(format!("the snapshots differ: {}", first_difference(&mine, snapshot))))
                    }
                }
            })
            .map(|s| vec![s]),
            Kind::Journal { from, answer } => {
                let differs = match answer {
                    Ok(page) => s.oracle.page_difference(*from, page),
                    Err(h) => (*h != s.oracle.horizon() || *from > *h).then(|| {
                        format!("refused from {from} at horizon {h}, the oracle's is {}", s.oracle.horizon())
                    }),
                };
                match differs {
                    None => Ok(vec![s]),
                    Some(why) => {
                        Err(format!("the journal differs: {}", why.chars().take(2000).collect::<String>()))
                    }
                }
            }
            Kind::Revoke { executor, right, answer } => {
                let mut yes = s.clone();
                if right.is_none_or(|x| yes.oracle.right(executor).is_some_and(|r| r.1 == x)) {
                    yes.oracle.revoke(executor);
                }
                match answer {
                    Answer::Known(()) => Ok(vec![yes]),
                    Answer::Unknown => {
                        let mut not = s;
                        not.inferred.push(Inference::Lost { op: op.id, happened: false });
                        yes.inferred.push(Inference::Lost { op: op.id, happened: true });
                        Ok(vec![not, yes])
                    }
                }
            }
            Kind::Forget { before, expected, answer, changed } => match answer {
                _ if *expected != Some(s.oracle.generation()) => match (answer, changed) {
                    // The guard fails at this point: the forget does nothing here.
                    (Answer::Unknown, _) => {
                        let mut s = s;
                        s.inferred.push(Inference::Lost { op: op.id, happened: false });
                        Ok(vec![s])
                    }
                    (Answer::Known(None), Some(g)) if *g == s.oracle.generation() => Ok(vec![s]),
                    _ => Err(format!(
                        "the forget (expected generation {expected:?}) at generation {} answered {answer:?}",
                        s.oracle.generation()
                    )),
                },
                Answer::Known(None) if changed.is_some() => {
                    Err(format!("generation_changed at the expected generation {}", s.oracle.generation()))
                }
                Answer::Known(Some(theirs)) => {
                    let mut s = s;
                    match forget(&mut s, *before) {
                        Err(r) => Err(format!("the oracle refuses the forget: {r:?}")),
                        Ok(()) => {
                            let o = &s.oracle;
                            let mine = (o.horizon(), o.generation(), o.journal_len());
                            if mine == *theirs {
                                Ok(vec![s])
                            } else {
                                Err(format!(
                                    "the oracle gives (horizon, generation, length) {mine:?}, the server {theirs:?}"
                                ))
                            }
                        }
                    }
                }
                Answer::Known(None) => match forget(&mut s.clone(), *before) {
                    Err(Rejection::BadPrefix) => Ok(vec![s]),
                    other => Err(format!(
                        "the server refused the forget as bad_prefix, the oracle gives {other:?}"
                    )),
                },
                Answer::Unknown => {
                    let mut not = s.clone();
                    not.inferred.push(Inference::Lost { op: op.id, happened: false });
                    let mut out = vec![not];
                    let mut yes = s;
                    if forget(&mut yes, *before).is_ok() {
                        yes.inferred.push(Inference::Lost { op: op.id, happened: true });
                        out.push(yes);
                    }
                    Ok(out)
                }
            },
            Kind::Restore { prefix, expected, answer, changed, forgotten } => match answer {
                _ if expected.is_some_and(|g| g != s.oracle.generation()) => match (answer, changed) {
                    // The guard fails at this point: the restore does nothing here.
                    (Answer::Unknown, _) => {
                        let mut s = s;
                        s.inferred.push(Inference::Lost { op: op.id, happened: false });
                        Ok(vec![s])
                    }
                    (Answer::Known(None), Some(g)) if *g == s.oracle.generation() => Ok(vec![s]),
                    _ => Err(format!(
                        "the guarded restore (expected generation {expected:?}) at generation {} answered {answer:?}",
                        s.oracle.generation()
                    )),
                },
                Answer::Known(None) if changed.is_some() => {
                    Err(format!("generation_changed at the expected generation {}", s.oracle.generation()))
                }
                Answer::Known(Some((generation, length))) => s
                    .oracle
                    .restore(*prefix)
                    .map_err(|r| format!("the oracle refuses the restore: {r:?}"))
                    .and_then(|()| {
                        let got = (s.oracle.generation(), s.oracle.journal_len());
                        if got == (*generation, *length) {
                            Ok(vec![s.clone()])
                        } else {
                            Err(format!(
                                "the oracle gives (generation, length) {got:?}, the server {:?}",
                                (generation, length)
                            ))
                        }
                    }),
                Answer::Known(None) => match (s.oracle.clone().restore(*prefix), forgotten) {
                    (Err(Rejection::BadPrefix), false) | (Err(Rejection::Forgotten), true) => Ok(vec![s]),
                    (other, _) => Err(format!(
                        "the server refused the restore (forgotten: {forgotten}), the oracle gives {other:?}"
                    )),
                },
                Answer::Unknown => {
                    let mut not = s.clone();
                    not.inferred.push(Inference::Lost { op: op.id, happened: false });
                    let mut out = vec![not];
                    let mut yes = s;
                    if yes.oracle.restore(*prefix).is_ok() {
                        yes.inferred.push(Inference::Lost { op: op.id, happened: true });
                        out.push(yes);
                    }
                    Ok(out)
                }
            },
            Kind::Outcome { x, n, answer } => {
                let (x, n) = (*x, *n);
                let mut s = s;
                loop {
                    let mine = outcome(&s, x, n);
                    if mine == *answer {
                        break Ok(vec![s]);
                    }
                    // `possible: false` while the oracle still holds the right: it may have
                    // expired first.
                    let holder = s.oracle.rights().into_iter().find(|(_, _, r, _)| *r == x).map(|(c, ..)| c);
                    let expired = match holder {
                        Some(c) if answer["possible"] == false => end_by_expiry(s.clone(), op, &c),
                        _ => None,
                    };
                    match expired {
                        Some(t) => s = t,
                        None => {
                            break Err(format!(
                                "the outcome of ({x}, {n}) is {mine} by the oracle, {answer} by the server"
                            ));
                        }
                    }
                }
            }
            Kind::Start { revoke_unleased } => {
                if *revoke_unleased {
                    for (c, _, x, _) in s.oracle.rights() {
                        if s.leases.get(&x).is_some_and(|l| l.earliest_end.is_none()) {
                            s.oracle.revoke(&c);
                        }
                    }
                }
                Ok(vec![s])
            }
            Kind::AddCredential { name, answer } => {
                let mut yes = s.clone();
                if yes.credentials.all {
                    yes.credentials.added_since.insert(name.clone());
                }
                match answer {
                    Answer::Known(()) => Ok(vec![yes]),
                    Answer::Unknown => Ok(vec![s, yes]),
                }
            }
            Kind::DisableCredential { name, answer } => {
                let mut yes = s.clone();
                let disables = |c: &str| name.as_deref().is_none_or(|n| n == c);
                for (c, _, x, _) in yes.oracle.rights() {
                    if yes.credentials.of_right.get(&x).cloned().flatten().is_some_and(|r| disables(&r)) {
                        yes.oracle.revoke(&c);
                    }
                }
                match name {
                    Some(n) => {
                        yes.credentials.disabled.insert(n.clone());
                    }
                    None => {
                        let since = std::mem::take(&mut yes.credentials.added_since);
                        yes.credentials.disabled.extend(since);
                        yes.credentials.all = true;
                    }
                }
                match answer {
                    Answer::Known(()) => Ok(vec![yes]),
                    Answer::Unknown => {
                        let mut not = s;
                        not.inferred.push(Inference::Lost { op: op.id, happened: false });
                        yes.inferred.push(Inference::Lost { op: op.id, happened: true });
                        Ok(vec![not, yes])
                    }
                }
            }
            Kind::RefusedDisabled { credential } => {
                if s.credentials.is_disabled(credential) {
                    Ok(vec![s])
                } else {
                    Err(format!("refused as disabled before the credential {credential:?} was disabled"))
                }
            }
            Kind::Other { .. } => Ok(vec![s]),
        };
        match result {
            Ok(states) => states,
            Err(why) => {
                self.note(depth, op, why);
                vec![]
            }
        }
    }

    fn acquire_known(
        &mut self,
        mut s: State,
        op: &Op,
        worker: &str,
        requested: &Option<String>,
        lease_ms: &Option<u64>,
        a: &Acquired,
    ) -> Result<State, String> {
        if requested.as_ref().is_some_and(|r| *r != a.executor) {
            return Err(format!("asked for {requested:?}, given {}", a.executor));
        }
        if s.oracle.right(&a.executor).is_some() {
            s = end_by_expiry(s, op, &a.executor)
                .ok_or_else(|| format!("{} holds a right that cannot have ended", a.executor))?;
        }
        let (x, view, obs) =
            s.oracle.acquire(&a.executor, worker).map_err(|r| format!("the oracle refuses: {r:?}"))?;
        if (x, &view, obs) != (a.x, &a.view, a.observed_at) {
            return Err(format!(
                "(right, observed_at) by the oracle ({x}, {obs}), by the server ({}, {}){}",
                a.x,
                a.observed_at,
                if view == a.view { "" } else { "; the views differ" }
            ));
        }
        // The lease's earliest end is what the request asked for, from when it was sent; the
        // server's stated end must lie within the window of the request (whole milliseconds).
        let earliest_end = match (lease_ms, a.lease_expires) {
            (Some(ms), Some(end)) => {
                let (low, high) = (op.send.floor() + *ms as f64, op.recv.ceil() + *ms as f64);
                if end < low || end > high {
                    return Err(format!(
                        "the lease asked for {ms} ms ends at {end}, outside [{low}, {high}]"
                    ));
                }
                Some(low)
            }
            (None, None) => None,
            (asked, given) => return Err(format!("lease asked {asked:?}, the answer's end {given:?}")),
        };
        s.leases.insert(x, Lease { earliest_end });
        Ok(s)
    }

    fn acquire_lost(
        &mut self,
        s: State,
        op: &Op,
        worker: &str,
        requested: &Option<String>,
        lease_ms: Option<u64>,
    ) -> Vec<State> {
        let mut out = vec![];
        let mut not = s.clone();
        not.inferred.push(Inference::Lost { op: op.id, happened: false });
        out.push(not);
        let candidates = match requested {
            Some(c) => vec![c.clone()],
            None => s.oracle.executable_dem(),
        };
        for c in candidates {
            let mut yes = s.clone();
            if let Ok((x, _, _)) = yes.oracle.acquire(&c, worker) {
                yes.leases.insert(x, Lease { earliest_end: lease_ms.map(|l| op.send.floor() + l as f64) });
                yes.inferred.push(Inference::Lost { op: op.id, happened: true });
                if requested.is_none() {
                    yes.inferred.push(Inference::OfferedTo { op: op.id, executor: c });
                }
                out.push(yes);
            }
        }
        out
    }
}

enum Need {
    /// The answer fits if this executor's right has ended first.
    End(String),
    No(String),
}

/// Checks `test` on the state; where it needs a right to have ended, tries that right's expiry
/// (only if admissible), then checks again.
fn expect_with_expiries(
    mut s: State,
    op: &Op,
    test: impl Fn(&Oracle) -> Result<(), Need>,
) -> Result<State, String> {
    for _ in 0..64 {
        match test(&s.oracle) {
            Ok(()) => return Ok(s),
            Err(Need::No(why)) => return Err(why),
            Err(Need::End(executor)) => match end_by_expiry(s.clone(), op, &executor) {
                Some(t) => s = t,
                None => {
                    return Err(format!(
                        "it needs {executor}'s right ended, and no lease expiry can explain it here"
                    ));
                }
            },
        }
    }
    Err("too many expiries".into())
}

/// The executor's right ends by lease expiry before `op`, if admissible: the right is leased,
/// and its earliest possible lease end is no later than `op`'s answer.
fn end_by_expiry(mut s: State, op: &Op, executor: &str) -> Option<State> {
    let (_, x, _) = s.oracle.right(executor)?;
    let end = s.leases.get(&x)?.earliest_end?;
    let at = s.now.max(end);
    if at > op.recv {
        return None;
    }
    s.now = at;
    s.oracle.revoke(executor);
    s.inferred.push(Inference::Expiry { executor: executor.into(), x, before: op.id });
    Some(s)
}

#[allow(clippy::too_many_arguments)]
fn commit_applied(
    mut s: State,
    executor: &str,
    worker: &str,
    x: u64,
    n: u64,
    steps: &[LStep],
    record: u64,
    generation: u64,
    view: &Answer<Option<Value>>,
) -> Result<State, String> {
    let after = s
        .oracle
        .commit_steps(executor, worker, x, n, steps)
        .map_err(|r| format!("the oracle refuses the commit: {r:?}"))?;
    let got = (s.oracle.journal_len(), s.oracle.generation());
    if got != (record, generation) {
        return Err(format!(
            "(record, generation) by the oracle {got:?}, by the server {:?}",
            (record, generation)
        ));
    }
    if let Answer::Known(v) = view {
        if after != *v {
            return Err("the views after the commit differ".into());
        }
    }
    s.receipts.insert((x, n), (record, generation));
    Ok(s)
}

/// `api.md` §3.5 on the oracle's state: applied (in the retained journal), rolled back, or not
/// applied, `possible` iff the right `x` is held at a number `≤ n`.
fn outcome(s: &State, x: u64, n: u64) -> Value {
    let horizon = s.oracle.horizon();
    let held = s.oracle.rights().iter().any(|(_, _, r, _)| *r == x);
    let beyond = json!({"status": "beyond_retention", "horizon": horizon});
    if let Some(&(record, generation)) = s.receipts.get(&(x, n)).filter(|_| x >= s.x_floor) {
        // engine.md §8: a forgotten record is answered for a held right only
        if record < horizon + 1 && !held {
            return beyond;
        }
        let status =
            if s.oracle.record_generation(record) == Some(generation) { "applied" } else { "rolled_back" };
        return json!({"status": status, "record": record, "generation": generation});
    }
    if x < s.x_floor {
        return beyond;
    }
    let possible = s.oracle.rights().iter().any(|(_, _, r, m)| *r == x && *m <= n);
    json!({"status": "not_applied", "possible": possible})
}

/// The Engine's forget on the checker's state: the oracle's path of D13 forgets, and the receipt
/// floor of engine.md §3.7 step 4 (the least right held or with a receipt above the horizon).
fn forget(s: &mut State, before: u64) -> Result<(), Rejection> {
    let previous = s.oracle.horizon();
    s.oracle.forget_before(before)?;
    if before > previous {
        let held = s.oracle.rights().into_iter().map(|(_, _, x, _)| x);
        let above = s.receipts.iter().filter(|(_, (r, _))| *r > before).map(|((x, _), _)| *x);
        let floor = held.chain(above).min().unwrap_or(s.oracle.issued_count() as u64);
        s.x_floor = s.x_floor.max(floor);
    }
    Ok(())
}

fn fingerprint(s: &State) -> u64 {
    let mut h = DefaultHasher::new();
    // Everything the rest of the search depends on: the whole logical state, the receipts, the
    // leases and the time. (A memo hit only prunes, so a collision could only cause a false fail.)
    // The journal is fixed by which commit made each kept record: the receipts and each record's
    // generation; the rest of the logical state follows from it, the rights and what was issued.
    let o = &s.oracle;
    (o.journal_len(), o.generation(), o.rights(), o.issued_count()).hash(&mut h);
    (1..=o.journal_len()).map(|i| o.record_generation(i)).for_each(|g| g.hash(&mut h));
    s.receipts.hash(&mut h);
    (o.horizon(), s.x_floor).hash(&mut h);
    s.now.to_bits().hash(&mut h);
    for (x, l) in &s.leases {
        (x, l.earliest_end.map(f64::to_bits)).hash(&mut h);
    }
    s.credentials.hash(&mut h);
    h.finish()
}

fn short(kind: &Kind) -> String {
    let text = format!("{kind:?}");
    text.chars().take(240).collect()
}

/// The first place two JSON values differ, for the report.
fn first_difference(a: &Value, b: &Value) -> String {
    fn walk(a: &Value, b: &Value, path: String) -> Option<String> {
        match (a, b) {
            (Value::Object(x), Value::Object(y)) => {
                let keys: BTreeSet<&String> = x.keys().chain(y.keys()).collect();
                keys.into_iter().find_map(|k| match (x.get(k), y.get(k)) {
                    (Some(p), Some(q)) => walk(p, q, format!("{path}.{k}")),
                    _ => Some(format!("{path}.{k}: present on one side only")),
                })
            }
            (Value::Array(x), Value::Array(y)) if x.len() == y.len() => {
                x.iter().zip(y).enumerate().find_map(|(i, (p, q))| walk(p, q, format!("{path}[{i}]")))
            }
            _ if a == b => None,
            _ => Some(format!("{path}: oracle {}, server {}", trim(a), trim(b))),
        }
    }
    walk(a, b, String::new()).unwrap_or_default()
}

fn trim(v: &Value) -> String {
    v.to_string().chars().take(200).collect()
}

impl Rejection {
    /// The API error code of `engine.md` §17.
    pub fn code(&self) -> &'static str {
        match self {
            Rejection::NotLive => "not_live",
            Rejection::RightHeld => "right_held",
            Rejection::NotExecutable => "not_executable",
            Rejection::StaleRight => "stale_right",
            Rejection::IllegalStep { .. } => "illegal_step",
            Rejection::BadPrefix => "bad_prefix",
            Rejection::Forgotten => "beyond_retention",
        }
    }
}

// ---- reading the recorder's log ------------------------------------------------------------------

/// Reads the recorder's log (JSON lines) and the server facts gathered after the run.
///
/// **Log lines:**
/// - `{"id", "t", "send": {"method", "path", "query", "body"}}`;
/// - then `{"id", "t", "status", "answer"}`, or `{"id", "t", "error": "not_sent" | "lost"}`;
/// - marks: `{"t", "mark": "down" | "up"}`.
///
/// **Facts:** `{"outcomes": {"x/n": outcome}, "unleased_on_start": "revoke" | "keep",
/// "credentials": [name, …]}` (`credentials`: the initial set, optional).
///
/// Returns the operations, and what made the evidence insufficient (empty if nothing did).
/// A commit's steps in the JSON form of `api.md` §2.3, parsed (panics on a malformed step).
pub fn parse_steps(steps: &Value) -> Arc<Vec<LStep>> {
    Arc::new(steps.as_array().map(|a| a.iter().map(LStep::from_json).collect()).unwrap_or_default())
}

pub fn read_history(log: &str, facts: &Value) -> (Vec<Op>, Vec<String>) {
    read_history_lines(log.lines().map(|line| Ok(line.to_string())), facts)
}

/// `read_history` over the log's lines as they are read: the log is never held whole, and each
/// request and answer moves into its operation (a long history is several hundred MB).
pub fn read_history_lines(
    lines: impl Iterator<Item = std::io::Result<String>>,
    facts: &Value,
) -> (Vec<Op>, Vec<String>) {
    let mut sent: BTreeMap<u64, (f64, Value)> = BTreeMap::new();
    let mut ended: BTreeMap<u64, (f64, Value)> = BTreeMap::new();
    let mut marks: Vec<(f64, String)> = vec![];
    let mut problems = vec![];
    let mut fences = Fences::default();
    for (i, line) in lines.enumerate() {
        let Ok(line) = line else {
            problems.push(format!("log line {}: unreadable", i + 1));
            continue;
        };
        let Ok(mut v) = serde_json::from_str::<Value>(&line) else {
            problems.push(format!("log line {}: not JSON", i + 1));
            continue;
        };
        let t = v["t"].as_f64().unwrap_or(f64::NAN);
        if let Some(m) = v["mark"].as_str() {
            marks.push((t, m.to_string()));
        } else if let Some(id) = v["id"].as_u64() {
            if v.get("send").is_some() {
                sent.insert(id, (t, v["send"].take()));
            } else {
                ended.insert(id, (t, v));
            }
        }
    }
    let downs: Vec<f64> = marks.iter().filter(|(_, m)| m == "down").map(|(t, _)| *t).collect();
    // An outcome says what happened to (x, n), not which request did it: it settles a lost commit
    // only when no other request carried the same (x, n) (a Worker resends after `not_applied`).
    let mut carried: BTreeMap<String, usize> = BTreeMap::new();
    for (id, (_, request)) in &sent {
        let not_sent = ended.get(id).is_some_and(|(_, e)| e["error"] == "not_sent");
        if request["path"] == "/v1/engine/commit" && !not_sent {
            let body = &request["body"];
            *carried.entry(format!("{}/{}", body["right"], body["n"])).or_default() += 1;
        }
    }
    let mut facts = facts.clone();
    if let Some(outcomes) = facts.get_mut("outcomes").and_then(Value::as_object_mut) {
        outcomes.retain(|key, _| carried.get(key).copied().unwrap_or(0) <= 1);
    }
    let facts = &facts;
    // Credential names, for the Worker names a lost acquire may have used (api.md §2.1): those the
    // log adds or disables, and those of the facts (`credentials`: the initial set).
    let mut names: BTreeSet<String> = facts["credentials"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_string)
        .collect();
    for (_, request) in sent.values() {
        let path = request["path"].as_str().unwrap_or_default();
        if path == "/v1/admin/worker-credentials" {
            names.extend(request["body"]["name"].as_str().map(str::to_string));
        } else if let Some(name) =
            path.strip_prefix("/v1/admin/worker-credentials/").and_then(|p| p.strip_suffix("/disable"))
        {
            names.insert(name.to_string());
        }
    }
    let scope = Scope::read(facts, &sent, &ended, names);
    let revoke_unleased = facts["unleased_on_start"].as_str() != Some("keep");
    let mut ops = vec![];
    let mut next_id = sent.keys().max().map_or(0, |m| m + 1);
    for w in marks.windows(2) {
        if let [(down, a), (up, b)] = w {
            if a == "down" && b == "up" {
                // Strictly after the operations lost at this outage, which end at the mark.
                let after = down + 0.001;
                ops.push(Op {
                    id: next_id,
                    send: after,
                    recv: up.max(after),
                    kind: Kind::Start { revoke_unleased },
                });
                next_id += 1;
            }
        }
    }
    for (id, (t_send, mut request)) in sent {
        let (recv, answer) = match ended.remove(&id) {
            Some((t, e)) if e.get("error").is_some() => {
                if e["error"] == "not_sent" {
                    continue; // never reached the server
                }
                // Lost: it took effect, if at all, before the server stopped.
                let bound = downs.iter().copied().find(|d| *d >= t_send).unwrap_or(t);
                (bound.max(t_send), None)
            }
            Some((t, e)) => (t, Some(e)),
            None => {
                let bound = downs.iter().copied().find(|d| *d >= t_send);
                match bound {
                    Some(b) => (b, None),
                    // Still in flight when the log was read: it may take effect at any point
                    // after it was sent, the final snapshot included, or never.
                    None => (f64::INFINITY, None),
                }
            }
        };
        fences.observe(&request, answer.as_ref());
        let steps = request["body"]["steps"].take(); // moved, never copied: the commit's data
        let kind = classify(&request, steps, answer, facts, &scope, &mut problems, id);
        ops.push(Op { id, send: t_send, recv, kind });
    }
    problems.extend(fences.problems());
    (ops, problems)
}

/// Fenced inputs (engine.md §13, E-09), outside the model like every input: an input submitted with
/// `expected_generation` γ and accepted is taken by no commit applied in another generation. Taken:
/// listed in the commit's `inputs` and not in its answer's `inputs_ignored`. Only answered commits
/// count; a lost one says nothing.
#[derive(Default)]
struct Fences {
    fenced: BTreeMap<u64, u64>,
    taken: Vec<(u64, u64, u64)>, // (input, generation, record)
}

impl Fences {
    fn observe(&mut self, request: &Value, answer: Option<&Value>) {
        let (Some(a), body) = (answer, &request["body"]) else { return };
        let reply = &a["answer"];
        let path = request["path"].as_str().unwrap_or_default();
        match (request["method"].as_str(), a["status"].as_u64()) {
            (Some("POST"), Some(202)) if path.starts_with("/v1/external/") && path.ends_with("/inputs") => {
                if let (Some(id), Some(g)) = (reply["id"].as_u64(), body["expected_generation"].as_u64()) {
                    self.fenced.insert(id, g);
                }
            }
            (Some("POST"), Some(200)) if path == "/v1/engine/commit" => {
                let ignored: Vec<u64> = reply["inputs_ignored"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_u64)
                    .collect();
                let (g, r) = (reply["generation"].as_u64(), reply["record"].as_u64());
                for id in body["inputs"].as_array().into_iter().flatten().filter_map(Value::as_u64) {
                    if let (false, Some(g), Some(r)) = (ignored.contains(&id), g, r) {
                        self.taken.push((id, g, r));
                    }
                }
            }
            _ => {}
        }
    }

    fn problems(&self) -> Vec<String> {
        let mut out = vec![];
        for &(id, g, r) in &self.taken {
            if let Some(&f) = self.fenced.get(&id).filter(|&&f| f != g) {
                out.push(format!(
                    "input {id}, fenced to generation {f}, taken by record {r} of generation {g}"
                ));
            }
        }
        out
    }
}

fn s(v: &Value) -> String {
    v.as_str().unwrap_or_default().to_string()
}

/// One request and its answer (`None`: lost) as an operation.
fn classify(
    request: &Value,
    steps: Value,
    answer: Option<Value>,
    facts: &Value,
    scope: &Scope,
    problems: &mut Vec<String>,
    id: u64,
) -> Kind {
    let path = request["path"].as_str().unwrap_or_default();
    let method = request["method"].as_str().unwrap_or_default();
    let body = &request["body"];
    let status = answer.as_ref().and_then(|a| a["status"].as_u64());
    let reply = answer.as_ref().map(|a| &a["answer"]);
    let code = reply.and_then(|r| r["error"].as_str()).map(str::to_string);
    // A 5xx answer leaves the outcome open; a 4xx that is no DEM refusal changed nothing.
    let lost = status.is_none_or(|s| s >= 500);
    let other = |what: &str| Kind::Other { what: format!("{method} {path}: {what}") };
    // Refused because the request's credential is disabled (engine.md §18): on any Worker request.
    if path.starts_with("/v1/engine/") && status == Some(403) {
        let r = reply.cloned().unwrap_or_default();
        if r["reason"] == "disabled" {
            return Kind::RefusedDisabled { credential: s(&r["credential"]) };
        }
    }
    match (method, path) {
        ("POST", "/v1/engine/acquire") => {
            let worker = s(&body["worker"]);
            let requested = body["executor"].as_str().map(str::to_string);
            let lease_ms = body["lease_ms"].as_u64();
            match (lost, status, reply) {
                (true, _, _) => {
                    // a credential acts only as Workers named after it, or `name/…`
                    let mut credential = vec![None];
                    credential.extend(
                        scope
                            .names
                            .iter()
                            .filter(|n| {
                                worker == **n
                                    || worker.strip_prefix(n.as_str()).is_some_and(|r| r.starts_with('/'))
                            })
                            .map(|n| Some(n.clone())),
                    );
                    Kind::Acquire {
                        worker,
                        requested,
                        lease_ms,
                        answer: Answer::Unknown,
                        credential,
                        outside: None,
                    }
                }
                (_, Some(200), Some(r)) => Kind::Acquire {
                    outside: scope.outside(r),
                    credential: vec![r["credential"].as_str().map(str::to_string)],
                    worker,
                    requested,
                    lease_ms,
                    answer: Answer::Known(Acquired {
                        executor: s(&r["executor"]),
                        x: r["right"].as_u64().unwrap_or(u64::MAX),
                        view: r["view"].clone(),
                        observed_at: r["observed_at"].as_u64().unwrap_or(u64::MAX),
                        lease_expires: r["lease_expires_ms"].as_f64(),
                    }),
                },
                (_, Some(204), _) => other("nothing offered"),
                (_, _, _)
                    if matches!(code.as_deref(), Some("not_live" | "right_held" | "not_executable")) =>
                {
                    match requested {
                        Some(executor) => {
                            Kind::AcquireRefused { worker, executor, code: code.unwrap_or_default() }
                        }
                        None => other("refused without an executor"),
                    }
                }
                _ => other(&format!("refused: {code:?}")),
            }
        }
        ("POST", "/v1/engine/commit") => {
            let executor = s(&body["executor"]);
            let worker = s(&body["worker"]);
            let x = body["right"].as_u64().unwrap_or(u64::MAX);
            let n = body["n"].as_u64().unwrap_or(u64::MAX);
            let answer = if lost {
                match facts["outcomes"].get(format!("{x}/{n}")) {
                    Some(o) if o["status"] == "applied" || o["status"] == "rolled_back" => {
                        Answer::Known(CommitAnswer::Applied {
                            record: o["record"].as_u64().unwrap_or(u64::MAX),
                            generation: o["generation"].as_u64().unwrap_or(u64::MAX),
                            view: Answer::Unknown,
                        })
                    }
                    Some(o) if o["status"] == "not_applied" && o["possible"] == false => {
                        Answer::Known(CommitAnswer::NotApplied)
                    }
                    _ => Answer::Unknown,
                }
            } else if status == Some(200) {
                let r = reply.cloned().unwrap_or_default();
                Answer::Known(CommitAnswer::Applied {
                    record: r["record"].as_u64().unwrap_or(u64::MAX),
                    generation: r["generation"].as_u64().unwrap_or(u64::MAX),
                    view: Answer::Known(if r["ended"] == true { None } else { Some(r["view"].clone()) }),
                })
            } else if matches!(code.as_deref(), Some("stale_right" | "illegal_step")) {
                let r = reply.cloned().unwrap_or_default();
                Answer::Known(CommitAnswer::Refused {
                    code: code.unwrap_or_default(),
                    index: r["index"].as_u64(),
                    premise: r["premise"].as_str().map(str::to_string),
                })
            } else {
                return other(&format!("refused: {code:?}"));
            };
            Kind::Commit { executor, worker, x, n, steps: parse_steps(&steps), answer }
        }
        ("POST", "/v1/engine/release") => {
            let answer = match (lost, status) {
                (true, _) => Answer::Unknown,
                (_, Some(204)) => Answer::Known(true),
                _ if code.as_deref() == Some("stale_right") => Answer::Known(false),
                _ => return other(&format!("refused: {code:?}")),
            };
            Kind::Release {
                executor: s(&body["executor"]),
                worker: s(&body["worker"]),
                x: body["right"].as_u64().unwrap_or(u64::MAX),
                answer,
            }
        }
        ("POST", "/v1/engine/heartbeat") => {
            let rights = body["rights"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|r| (s(&r["executor"]), r["right"].as_u64().unwrap_or(u64::MAX)))
                .collect();
            let ended = match (lost, status, reply) {
                (false, Some(200), Some(r)) => Answer::Known(
                    r["ended"].as_array().into_iter().flatten().filter_map(|e| e["right"].as_u64()).collect(),
                ),
                (true, _, _) => Answer::Unknown,
                _ => return other(&format!("refused: {code:?}")),
            };
            Kind::Heartbeat {
                worker: s(&body["worker"]),
                lease_ms: body["lease_ms"].as_u64().unwrap_or(0),
                rights,
                ended,
            }
        }
        ("GET", "/v1/engine/inputs") | ("POST", "/v1/engine/outputs") => {
            let q = if method == "GET" { &request["query"] } else { body };
            let right = q["right"].as_u64().or_else(|| q["right"].as_str().and_then(|t| t.parse().ok()));
            match (lost, status, right) {
                (false, Some(200), Some(x)) => {
                    Kind::RightCheck { executor: s(&q["executor"]), worker: s(&q["worker"]), x, held: true }
                }
                (false, _, Some(x)) if code.as_deref() == Some("stale_right") => {
                    Kind::RightCheck { executor: s(&q["executor"]), worker: s(&q["worker"]), x, held: false }
                }
                _ => other("not checked"),
            }
        }
        ("GET", "/v1/engine/rights") if status == Some(200) => Kind::RightsOf {
            worker: s(&request["query"]["worker"]),
            rights: reply
                .into_iter()
                .flat_map(|r| r["rights"].as_array().into_iter().flatten())
                .map(|r| {
                    (
                        s(&r["executor"]),
                        r["right"].as_u64().unwrap_or(u64::MAX),
                        r["n"].as_u64().unwrap_or(u64::MAX),
                    )
                })
                .collect(),
        },
        ("GET", "/v1/admin/rights") if status == Some(200) && request["query"]["worker"].is_null() => {
            Kind::AdminRights {
                rights: reply
                    .into_iter()
                    .flat_map(|r| r["rights"].as_array().into_iter().flatten())
                    .map(|r| {
                        (
                            s(&r["executor"]),
                            s(&r["worker"]),
                            r["right"].as_u64().unwrap_or(u64::MAX),
                            r["n"].as_u64().unwrap_or(u64::MAX),
                        )
                    })
                    .collect(),
            }
        }
        // The state after a prefix (`?prefix=`) is a read of the past, not checked here.
        ("GET", "/v1/admin/snapshot") if status == Some(200) && request["query"]["prefix"].is_null() => {
            Kind::Snapshot { snapshot: reply.cloned().unwrap_or_default() }
        }
        ("GET", "/v1/admin/journal")
            if status == Some(200) || code.as_deref() == Some("beyond_retention") =>
        {
            let from = match &request["query"]["from"] {
                Value::Null => 1,
                from => from.as_str().and_then(|f| f.parse().ok()).unwrap_or(u64::MAX),
            };
            let reply = reply.cloned().unwrap_or_default();
            let answer = match status {
                Some(200) => Ok(reply),
                _ => Err(reply["horizon"].as_u64().unwrap_or(u64::MAX)),
            };
            Kind::Journal { from, answer }
        }
        ("POST", "/v1/admin/revoke") => match (lost, status) {
            (true, _) => Kind::Revoke {
                executor: s(&body["executor"]),
                right: body["right"].as_u64(),
                answer: Answer::Unknown,
            },
            (_, Some(204)) => Kind::Revoke {
                executor: s(&body["executor"]),
                right: body["right"].as_u64(),
                answer: Answer::Known(()),
            },
            _ => other(&format!("refused: {code:?}")),
        },
        ("POST", "/v1/admin/restore") => {
            let prefix = body["prefix"].as_u64().unwrap_or(u64::MAX);
            let expected = body["expected_generation"].as_u64();
            let mut changed = None;
            let mut forgotten = false;
            let answer = match (lost, status, reply) {
                (true, _, _) => Answer::Unknown,
                (_, Some(200), Some(r)) => Answer::Known(Some((
                    r["generation"].as_u64().unwrap_or(u64::MAX),
                    r["journal_length"].as_u64().unwrap_or(u64::MAX),
                ))),
                _ if code.as_deref() == Some("bad_prefix") => Answer::Known(None),
                _ if code.as_deref() == Some("beyond_retention") => {
                    forgotten = true;
                    Answer::Known(None)
                }
                (_, _, Some(r)) if code.as_deref() == Some("generation_changed") => {
                    changed = Some(r["generation"].as_u64().unwrap_or(u64::MAX));
                    Answer::Known(None)
                }
                _ => return other(&format!("refused: {code:?}")),
            };
            Kind::Restore { prefix, expected, answer, changed, forgotten }
        }
        ("POST", "/v1/admin/forget") => {
            let before = body["before"].as_u64().unwrap_or(u64::MAX);
            let expected = body["expected_generation"].as_u64();
            let mut changed = None;
            let answer = match (lost, status, reply) {
                (true, _, _) => Answer::Unknown,
                (_, Some(200), Some(r)) => {
                    let n = |field: &str| r[field].as_u64().unwrap_or(u64::MAX);
                    Answer::Known(Some((n("horizon"), n("generation"), n("journal_length"))))
                }
                _ if code.as_deref() == Some("bad_prefix") => Answer::Known(None),
                (_, _, Some(r)) if code.as_deref() == Some("generation_changed") => {
                    changed = Some(r["generation"].as_u64().unwrap_or(u64::MAX));
                    Answer::Known(None)
                }
                _ => {
                    if code.as_deref() == Some("beyond_retention") {
                        problems.push(format!("operation {id}: a forget answered beyond_retention"));
                    }
                    return other(&format!("refused: {code:?}"));
                }
            };
            Kind::Forget { before, expected, answer, changed }
        }
        ("POST", "/v1/admin/worker-credentials") => match (lost, status) {
            (true, _) => Kind::AddCredential { name: s(&body["name"]), answer: Answer::Unknown },
            (_, Some(201)) => Kind::AddCredential { name: s(&body["name"]), answer: Answer::Known(()) },
            _ => other("an existing credential, or refused"),
        },
        ("POST", "/v1/admin/worker-credentials/disable-all") => match (lost, status) {
            (true, _) => Kind::DisableCredential { name: None, answer: Answer::Unknown },
            (_, Some(200)) => Kind::DisableCredential { name: None, answer: Answer::Known(()) },
            _ => other("refused"),
        },
        ("POST", p) if p.starts_with("/v1/admin/worker-credentials/") && p.ends_with("/disable") => {
            let name = p.trim_start_matches("/v1/admin/worker-credentials/").trim_end_matches("/disable");
            match (lost, status) {
                (true, _) => Kind::DisableCredential { name: Some(name.into()), answer: Answer::Unknown },
                (_, Some(200)) => {
                    Kind::DisableCredential { name: Some(name.into()), answer: Answer::Known(()) }
                }
                _ => other("refused"),
            }
        }
        ("GET", p) if p.starts_with("/v1/engine/commits/") && status == Some(200) => {
            let parts: Vec<&str> = p.trim_start_matches("/v1/engine/commits/").split('/').collect();
            match parts.as_slice() {
                [x, n] => match (x.parse(), n.parse()) {
                    (Ok(x), Ok(n)) => Kind::Outcome { x, n, answer: reply.cloned().unwrap_or_default() },
                    _ => other("unparsable"),
                },
                _ => other("unparsable"),
            }
        }
        _ => {
            if path.starts_with("/v1/engine/")
                && !path.starts_with("/v1/engine/commits/")
                && path != "/v1/engine/rights"
            {
                problems.push(format!(
                    "operation {id}: an Engine request the checker does not read: {method} {path}"
                ));
            }
            other(if lost { "lost" } else { "read or no DEM meaning" })
        }
    }
}

/// `M0` as the API takes it (`api.md` §6) in the oracle's form.
pub fn oracle_m0(m0: &Value) -> Value {
    let gen_ = |v: &Value| format!("gen:{v}");
    let executors: Vec<Value> = m0["executors"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|e| json!({"cre": gen_(&e["id"]), "data": e["data"]}))
        .collect();
    let channels: Vec<Value> = m0["channels"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|c| {
            json!({
                "name": {"init": c["id"]},
                "plus": {"owner": gen_(&c["plus"]["owner"]), "payload": c["plus"]["payload"]},
                "minus": {"owner": gen_(&c["minus"]["owner"]), "payload": c["minus"]["payload"]},
            })
        })
        .collect();
    json!({"executors": executors, "channels": channels})
}

/// What the checker knows of the credentials (engine.md §18): their names (the Worker names a lost
/// acquire may have used), the classifier, and the classes of each credential whose classes are
/// known (`None`: it has none, so any class).
struct Scope {
    names: BTreeSet<String>,
    classifier: Option<String>,
    classes: BTreeMap<String, Option<Vec<String>>>,
}

impl Scope {
    fn read(
        facts: &Value,
        sent: &BTreeMap<u64, (f64, Value)>,
        ended: &BTreeMap<u64, (f64, Value)>,
        names: BTreeSet<String>,
    ) -> Self {
        let list = |v: &Value| {
            v.as_array().map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect())
        };
        let mut classes: BTreeMap<String, Option<Vec<String>>> = facts["credential_classes"]
            .as_object()
            .into_iter()
            .flatten()
            .map(|(name, c)| (name.clone(), list(c)))
            .collect();
        for (id, (_, request)) in sent {
            let added = ended.get(id).is_some_and(|(_, e)| e["status"] == 201);
            if added && request["method"] == "POST" && request["path"] == "/v1/admin/worker-credentials" {
                if let Some(name) = request["body"]["name"].as_str() {
                    classes.insert(name.to_string(), list(&request["body"]["classes"]));
                }
            }
        }
        Scope { names, classifier: facts["classifier"].as_str().map(str::to_string), classes }
    }

    /// For an acquire's answer: why its executor is outside its credential's classes, if it is.
    fn outside(&self, answer: &Value) -> Option<String> {
        let classifier = self.classifier.as_deref()?;
        let credential = answer["credential"].as_str()?;
        let classes = self.classes.get(credential)?.as_ref()?;
        let class = match classifier {
            "typed-state" => typed_state(&answer["view"]["data"]),
            _ => None,
        };
        if class.as_ref().is_some_and(|c| classes.contains(c)) {
            return None;
        }
        Some(format!(
            "right {} of {} acquired under the credential {credential:?} of classes {classes:?}, but its class is {class:?}",
            answer["right"], answer["executor"]
        ))
    }
}

/// The class of typed-state data (the server's `typed-state` classifier, written again here): data
/// holding one message once, the deterministic-CBOR map `{"type": τ, …}` with `"type"` first; τ.
fn typed_state(data: &Value) -> Option<String> {
    let [item] = data.as_array()?.as_slice() else { return None };
    if item["count"].as_u64()? != 1 {
        return None;
    }
    let message = crate::base64::decode(item["msg"].as_str()?)?;
    let rest = message.strip_prefix(&[0xa2, 0x64, b't', b'y', b'p', b'e'])?;
    let (&first, rest) = rest.split_first()?;
    if first >> 5 != 3 {
        return None;
    }
    let (len, rest) = match first & 0x1f {
        n @ 0..=23 => (usize::from(n), rest),
        24 => (usize::from(*rest.first()?), rest.get(1..)?),
        25 => (usize::from(u16::from_be_bytes(rest.get(..2)?.try_into().ok()?)), rest.get(2..)?),
        26 => (usize::try_from(u32::from_be_bytes(rest.get(..4)?.try_into().ok()?)).ok()?, rest.get(4..)?),
        _ => return None,
    };
    String::from_utf8(rest.get(..len)?.to_vec()).ok()
}
