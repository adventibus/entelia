//! Local legality, `LExec_n` (formal D3; engine.md §4).
//!
//! A pure function of the right's view, its commit number and the proposed steps. Every step must
//! be legal on the view reached by the steps before it. The premises are exactly those of D3:
//! nothing here reads actual state, other executors or physical metadata.

use std::fmt;

use crate::value::{ChannelName, Endpoint, LocalStep, Payload, PayloadError, Sign, View};

/// The premise a step failed (engine.md §4; the API's `illegal_step` details).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Premise {
    /// A local execution has at least one step (D3, `m ≥ 1`). An empty commit is a different
    /// transition (engine.md §3.3) and never reaches this check.
    EmptyExecution,
    /// `write`, `read`, `dup`, `xfer` or `close` names an endpoint not in `O`.
    EndpointNotOwned,
    /// `write(p, d0, v)` with `d ≠ d0 + v`.
    DataMismatch,
    /// `read(p, u, v)` with `h(p) ≠ u + v`.
    PayloadMismatch,
    /// `spawn(v, …)` with `v ⊄ d`.
    NotContained,
    /// `spawn` or `dup` names a channel that has an end in `O`.
    NameInUse,
    /// `close(e)` with a non-empty incoming payload on either end.
    CloseNonempty,
    /// `term` with `O ≠ ∅`.
    TermNotEmpty,
    /// `term` in a commit with number `n ≠ 0` (`LExec_n`).
    TermNotFirstCommit,
    /// `term` when the right's view is not closed (`LExec_n`).
    TermViewNotClosed,
    /// A step after `term`.
    StepAfterTerm,
}

impl Premise {
    /// The code used by the API (`api.md` §3.2, `illegal_step`).
    pub fn code(self) -> &'static str {
        match self {
            Premise::EmptyExecution => "empty_execution",
            Premise::EndpointNotOwned => "endpoint_not_owned",
            Premise::DataMismatch => "data_mismatch",
            Premise::PayloadMismatch => "payload_mismatch",
            Premise::NotContained => "not_contained",
            Premise::NameInUse => "name_in_use",
            Premise::CloseNonempty => "close_nonempty",
            Premise::TermNotEmpty => "term_not_empty",
            Premise::TermNotFirstCommit => "term_not_first_commit",
            Premise::TermViewNotClosed => "term_view_not_closed",
            Premise::StepAfterTerm => "step_after_term",
        }
    }
}

/// The first step that is not legal on the view reached before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IllegalStep {
    /// 1-based position of the step; 0 for [`Premise::EmptyExecution`].
    pub index: usize,
    pub premise: Premise,
}

impl fmt::Display for IllegalStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "step {}: {}", self.index, self.premise.code())
    }
}

impl std::error::Error for IllegalStep {}

/// A limit of the representation, not of the formal model (engine.md §4, §17).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// A count would exceed `2^64 − 1`.
    Count,
}

impl Limit {
    /// The code used by the API (`api.md` §3.2, `limit_exceeded`).
    pub fn code(self) -> &'static str {
        match self {
            Limit::Count => "count",
        }
    }
}

/// A legal execution whose step `index` (1-based) would exceed `limit`: refused before any
/// effect. Not a D3 premise; D-T at the DEM holds up to the representation's limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitExceeded {
    pub index: usize,
    pub limit: Limit,
}

impl fmt::Display for LimitExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "step {}: the {} limit", self.index, self.limit.code())
    }
}

impl std::error::Error for LimitExceeded {}

/// Why [`check`] refused an execution: it is not an `LExec_n` (D3), or it is, but its local
/// result cannot be represented.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Illegal(IllegalStep),
    Limit(LimitExceeded),
}

impl Refused {
    /// The 1-based position of the refused step.
    pub fn index(&self) -> usize {
        match self {
            Refused::Illegal(e) => e.index,
            Refused::Limit(e) => e.index,
        }
    }

    /// The same refusal with its step `by` positions later (for a suffix checked alone).
    pub fn shifted(self, by: usize) -> Refused {
        match self {
            Refused::Illegal(e) => Refused::Illegal(IllegalStep { index: e.index + by, ..e }),
            Refused::Limit(e) => Refused::Limit(LimitExceeded { index: e.index + by, ..e }),
        }
    }
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::Illegal(e) => e.fmt(f),
            Refused::Limit(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for Refused {}

/// Why one step was refused on the view.
enum StepError {
    Premise(Premise),
    Limit(Limit),
}

impl From<Premise> for StepError {
    fn from(premise: Premise) -> Self {
        StepError::Premise(premise)
    }
}

/// A view is closed if it owns the dual of every endpoint it owns (D3).
pub fn is_closed(view: &View) -> bool {
    view.endpoints.keys().all(|p| view.endpoints.contains_key(&p.dual()))
}

/// `LExec_n(Λ, ŵ, Λ')`: checks `steps` on the right's view `view` with commit number `n`.
///
/// Returns `Some(Λ')`, the local result, or `None` (`⊥`) when the execution ends with `term`.
///
/// D3 requires `m ≥ 1`; an empty `steps` is refused with [`Premise::EmptyExecution`]. A commit
/// never calls this with no steps: it routes `[]` to the empty commit (engine.md §3.3), so that
/// premise never reaches the API.
///
/// A legal execution whose local result has a count beyond `2^64 − 1` is refused with
/// [`Refused::Limit`], never as illegal.
pub fn check(view: &View, n: u64, steps: &[LocalStep]) -> Result<Option<View>, Refused> {
    if steps.is_empty() {
        return Err(Refused::Illegal(IllegalStep { index: 0, premise: Premise::EmptyExecution }));
    }
    let closed_at_observation = is_closed(view);
    let mut local = view.clone();
    let mut ended = false;
    for (position, step) in steps.iter().enumerate() {
        let index = position + 1;
        let fail = |premise| Refused::Illegal(IllegalStep { index, premise });
        if ended {
            return Err(fail(Premise::StepAfterTerm));
        }
        match step {
            LocalStep::Term => {
                if !local.endpoints.is_empty() {
                    return Err(fail(Premise::TermNotEmpty));
                }
                if n != 0 {
                    return Err(fail(Premise::TermNotFirstCommit));
                }
                if !closed_at_observation {
                    return Err(fail(Premise::TermViewNotClosed));
                }
                ended = true;
            }
            step => apply(&mut local, step).map_err(|e| match e {
                StepError::Premise(premise) => fail(premise),
                StepError::Limit(limit) => Refused::Limit(LimitExceeded { index, limit }),
            })?,
        }
    }
    Ok(if ended { None } else { Some(local) })
}

/// One step other than `term` on the local view: its D3 premise, then its effect.
fn apply(view: &mut View, step: &LocalStep) -> Result<(), StepError> {
    match step {
        LocalStep::Comp { data } => {
            // ℓ is unrestricted in the CEM (K2.2): every computation is legal.
            view.data = data.clone();
        }
        LocalStep::Write { p, d0, v } => {
            owned(view, *p)?;
            if !sum_is(d0, v, &view.data) {
                return Err(Premise::DataMismatch.into());
            }
            // The write adds to h(p), which is the incoming payload of p̄: meaningful only if
            // p̄ is in the view.
            let incoming = match view.endpoints.get(&p.dual()) {
                Some(incoming) => Some(incoming.checked_add(v).map_err(count_limit)?),
                None => None,
            };
            view.data = d0.clone();
            if let Some(incoming) = incoming {
                view.endpoints.insert(p.dual(), incoming);
            }
        }
        LocalStep::Read { p, u, v } => {
            let incoming = owned(view, *p)?;
            if !sum_is(u, v, incoming) {
                return Err(Premise::PayloadMismatch.into());
            }
            let data = view.data.checked_add(v).map_err(count_limit)?;
            view.endpoints.insert(*p, u.clone());
            view.data = data;
        }
        LocalStep::Spawn { v, e, sigma } => {
            if !view.data.contains(v) {
                return Err(Premise::NotContained.into());
            }
            fresh(view, *e)?;
            // The parent keeps its data (Rule 5.4); the child's end is not in the view.
            view.endpoints.insert(Endpoint::new(*e, *sigma), Payload::new());
        }
        LocalStep::Dup { q, f, sigma } => {
            owned(view, *q)?;
            fresh(view, *f)?;
            view.endpoints.insert(Endpoint::new(*f, *sigma), Payload::new());
            // The other new end goes to the owner of q̄: the executor itself iff q̄ is in the view.
            if view.endpoints.contains_key(&q.dual()) {
                view.endpoints.insert(Endpoint::new(*f, sigma.flip()), Payload::new());
            }
        }
        LocalStep::Xfer { p, q } => {
            owned(view, *p)?;
            owned(view, *q)?;
            // p goes to the owner of q̄; the view keeps it iff that owner is the executor itself.
            if !view.endpoints.contains_key(&q.dual()) {
                view.endpoints.remove(p);
            }
        }
        LocalStep::Close { e } => {
            let plus = Endpoint::new(*e, Sign::Plus);
            let minus = Endpoint::new(*e, Sign::Minus);
            let (plus_incoming, minus_incoming) = (owned(view, plus)?, owned(view, minus)?);
            if !plus_incoming.is_empty() || !minus_incoming.is_empty() {
                return Err(Premise::CloseNonempty.into());
            }
            view.endpoints.remove(&plus);
            view.endpoints.remove(&minus);
        }
        LocalStep::Term => unreachable!("term is checked by `check`"),
    }
    Ok(())
}

/// `p ∈ O`; returns its incoming payload.
fn owned(view: &View, p: Endpoint) -> Result<&Payload, Premise> {
    view.endpoints.get(&p).ok_or(Premise::EndpointNotOwned)
}

/// `e` names no channel of `O`: neither end is in the view.
fn fresh(view: &View, e: ChannelName) -> Result<(), Premise> {
    let in_use =
        [Sign::Plus, Sign::Minus].iter().any(|sign| view.endpoints.contains_key(&Endpoint::new(e, *sign)));
    if in_use { Err(Premise::NameInUse) } else { Ok(()) }
}

/// `a + b = total`. A sum beyond the count range cannot equal a representable total.
fn sum_is(a: &Payload, b: &Payload, total: &Payload) -> bool {
    a.checked_add(b).is_ok_and(|sum| &sum == total)
}

fn count_limit(_: PayloadError) -> StepError {
    StepError::Limit(Limit::Count)
}
