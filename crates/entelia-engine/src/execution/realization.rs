//! Realization (formal D5; engine.md §5): a local execution, legal on the right's view, walked
//! step by step on the actual state into the realized steps of the record, the renaming `ρ`, the
//! new state, and the executors the commit touched.
//!
//! Every state change goes through the functions of [`change`], which replay (§5.4) uses too, so
//! realization and replay cannot diverge.

use std::collections::{BTreeMap, BTreeSet};

use crate::execution::resources::{Channel, End, Resources};
use crate::value::{
    ChannelName, Context, Cre, Endpoint, Identity, LocalStep, Payload, RealizedStep, Sign, View,
};

/// Where a commit is realized: the right `(x, n)`, the actor, the generation `η` and the index
/// `r = |J| + 1` its record will have.
#[derive(Clone, Copy, Debug)]
pub struct Position {
    pub actor: Cre,
    pub x: u64,
    pub n: u64,
    pub generation: u64,
    pub record: u64,
}

/// The result of a realization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Realized {
    /// The realized steps, for the record.
    pub steps: Vec<RealizedStep>,
    /// `ρ`: local channel name → actual name, for every name it changed.
    pub rho: BTreeMap<ChannelName, ChannelName>,
    /// Executors other than the actor whose context the commit may have changed (§5.2),
    /// children included.
    pub touched: BTreeSet<Cre>,
    /// Executors spawned, in step order.
    pub children: Vec<Cre>,
    /// Whether the execution ended with `term`.
    pub ended: bool,
}

/// Why a realization failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RealizationError<E> {
    /// A defensive check failed: the state contradicts what D-4, D-I and the premises guarantee
    /// for every reachable state. An Engine or Store defect, never a conflict (D-T at the DEM).
    Failed { step: usize, check: &'static str },
    /// A count would exceed `2^64 − 1` in the actual state: the representation limit of
    /// engine.md §4. The commit is refused; its transaction is aborted, so it has no effect.
    CountLimit { step: usize },
    /// The resource state could not be read or written.
    Resources(E),
}

/// Walks `steps` (an `LExec_n` on `view`, checked before) on the actual state (§5.1).
///
/// The state is changed step by step. On `Err` it may be partly changed: the caller discards it
/// (the Engine aborts the Store transaction the walk ran in), so a refused commit has no effect.
/// Each step's premises are checked by [`change::apply`] before that step changes anything.
pub fn realize<R: Resources>(
    resources: &mut R,
    at: Position,
    view: &View,
    steps: &[LocalStep],
) -> Result<Realized, RealizationError<R::Error>> {
    let a = at.actor;
    let mut rho: BTreeMap<ChannelName, ChannelName> = BTreeMap::new();
    let mut touched = BTreeSet::new();
    let mut children = Vec::new();
    let mut realized = Vec::with_capacity(steps.len());
    let mut ended = false;

    // Rel clause 1: the actor's data is the view's.
    let data = resources.executor(&a).map_err(RealizationError::Resources)?;
    if data.as_ref() != Some(&view.data) {
        return Err(RealizationError::Failed { step: 0, check: "actor data equals the view's (Rel 1)" });
    }

    for (position, step) in steps.iter().enumerate() {
        let i = position as u64 + 1;
        let w = Walk { step: position + 1 };
        let actual = |p: Endpoint| Endpoint::new(rho.get(&p.chan).copied().unwrap_or(p.chan), p.sign);
        let step = match step {
            LocalStep::Comp { data } => {
                let step = RealizedStep::Comp { actor: a, data: data.clone() };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
            LocalStep::Write { p, d0, v } => {
                let p = actual(*p);
                let channel = w.channel(resources, p.chan)?;
                touched.insert(channel.end(p.sign.flip()).owner);
                let step = RealizedStep::Write { p, d0: d0.clone(), v: v.clone() };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
            LocalStep::Read { p, u: _, v } => {
                // The payload read is h(P̄); its residual is h(P̄) − v = u + α(p), by
                // cancellation in the free monoid (Rel clause 3, architecture.md §3.1).
                let p = actual(*p);
                let q = p.dual();
                let channel = w.channel(resources, p.chan)?;
                let residual = channel.end(q.sign).h.checked_sub(v);
                let residual = w.some(residual, "the read value is in the actual payload (Rel 3)")?;
                let step = RealizedStep::Read { q, u: residual, v: v.clone() };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
            LocalStep::Spawn { v, e, sigma } => {
                let fresh = ChannelName::Alloc { x: at.x, n: at.n, i };
                let child = Identity::At { generation: at.generation, record: at.record, step: i };
                rho.insert(*e, fresh);
                touched.insert(child);
                children.push(child);
                let step = RealizedStep::Spawn { actor: a, child, v: v.clone(), e: fresh, sigma: *sigma };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
            LocalStep::Dup { q, f, sigma } => {
                let q = actual(*q);
                let fresh = ChannelName::Alloc { x: at.x, n: at.n, i };
                let channel = w.channel(resources, q.chan)?;
                // The target is the current owner of q̄, possibly the actor (Rule 5.5).
                let target = channel.end(q.sign.flip()).owner;
                rho.insert(*f, fresh);
                touched.insert(target);
                let step = RealizedStep::Dup { actor: a, target, q, f: fresh, sigma: *sigma };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
            LocalStep::Xfer { p, q } => {
                let (p, q) = (actual(*p), actual(*q));
                let carrier = w.channel(resources, q.chan)?;
                // The target is the current owner of q̄, possibly the actor (Rule 5.6).
                let target = carrier.end(q.sign.flip()).owner;
                touched.insert(target);
                let step = RealizedStep::Xfer { p, q, target };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
            LocalStep::Close { e } => {
                let e = rho.get(e).copied().unwrap_or(*e);
                let step = RealizedStep::Redc { e };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
            LocalStep::Term => {
                ended = true;
                let step = RealizedStep::Rede { actor: a };
                change::apply(resources, &a, &step, at.generation, at.record, i).map_err(|e| w.lift(e))?;
                step
            }
        };
        realized.push(step);
    }
    touched.remove(&a);
    Ok(Realized { steps: realized, rho, touched, children, ended })
}

/// `Upd^ρ(Λ')` (§5.3): the local result with every endpoint renamed by `ρ`, payloads kept.
/// Nothing is read from the actual state.
pub fn updated_view(local: &View, rho: &BTreeMap<ChannelName, ChannelName>) -> View {
    let endpoints = local
        .endpoints
        .iter()
        .map(|(p, incoming)| {
            (Endpoint::new(rho.get(&p.chan).copied().unwrap_or(p.chan), p.sign), incoming.clone())
        })
        .collect();
    Context { data: local.data.clone(), endpoints }
}

/// The current step of the walk, for error reporting.
struct Walk {
    step: usize,
}

impl Walk {
    fn fail<E>(&self, check: &'static str) -> RealizationError<E> {
        RealizationError::Failed { step: self.step, check }
    }

    fn some<T, E>(&self, value: Option<T>, check: &'static str) -> Result<T, RealizationError<E>> {
        value.ok_or_else(|| self.fail(check))
    }

    fn channel<R: Resources>(
        &self,
        resources: &R,
        name: ChannelName,
    ) -> Result<Channel, RealizationError<R::Error>> {
        let channel = resources.channel(&name).map_err(RealizationError::Resources)?;
        self.some(channel, "the named channel is live")
    }

    fn lift<E>(&self, error: change::Error<E>) -> RealizationError<E> {
        match error {
            change::Error::Failed(check) => self.fail(check),
            change::Error::CountLimit => RealizationError::CountLimit { step: self.step },
            change::Error::Resources(e) => RealizationError::Resources(e),
        }
    }
}

/// The state change of one realized step (Foundation Rules 4.8–4.10, 4.14–4.15, 5.4–5.6), shared
/// by realization and replay. Names and targets come from the step. Before changing anything,
/// `apply` checks the premises of the step's rule for the record's actor (the defensive checks of
/// engine.md §5.4): ownership, the data and payloads the rule consumes, freshness of allocated
/// names, and an emptied executor at `term`. A journal that is not a legal history therefore
/// fails on replay instead of producing a wrong state. A failed check leaves the state unchanged.
pub mod change {
    use super::*;

    /// Why a state change could not be made.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Error<E> {
        Failed(&'static str),
        CountLimit,
        Resources(E),
    }

    impl<E> From<E> for Error<E> {
        fn from(error: E) -> Self {
            Error::Resources(error)
        }
    }

    /// Applies `step` of `actor`, the step at `position` (1-based) of record `record` in
    /// generation `generation`. Allocations get the identity `at(generation, record, position)`
    /// (E4).
    pub fn apply<R: Resources>(
        resources: &mut R,
        actor: &Cre,
        step: &RealizedStep,
        generation: u64,
        record: u64,
        position: u64,
    ) -> Result<(), Error<R::Error>> {
        match step {
            RealizedStep::Comp { actor: a, data } => {
                // Rule 4.8: a[d] → a[d'].
                same(a, actor)?;
                live(resources, a)?;
                resources.put_executor(a, data)?;
            }
            RealizedStep::Write { p, d0, v } => {
                // Rule 4.9: a[d0 + v] + p[u] → a[d0] + p[u + v], for o(p) = a.
                let mut channel = existing(resources, p.chan)?;
                require(channel.end(p.sign).owner == *actor, "the actor owns the written endpoint")?;
                let data = live(resources, actor)?;
                // d0 + v is the actor's data, which fits: an overflow is a failed check.
                let consumed = d0.checked_add(v).map_err(|_| Error::Failed("the actor's data is d0 + v"))?;
                require(consumed == data, "the actor's data is d0 + v")?;
                let end = channel.end_mut(p.sign);
                // The one limit of realization (engine.md §4): p̄ outside the view, h(p) full.
                end.h = end.h.checked_add(v).map_err(|_| Error::CountLimit)?;
                resources.put_executor(actor, d0)?;
                resources.put_channel(&channel)?;
            }
            RealizedStep::Read { q, u, v } => {
                // Rule 4.10: q[u + v] + b[d] → q[u] + b[d + v], for o(q̄) = b.
                let mut channel = existing(resources, q.chan)?;
                require(channel.end(q.sign.flip()).owner == *actor, "the actor owns the reading endpoint")?;
                // u + v is the read payload and d + v the actor's data after a legal read on its
                // view (equal to its actual data): both fit, so an overflow is a failed check.
                let payload = u.checked_add(v).map_err(|_| Error::Failed("the read payload is u + v"))?;
                require(channel.end(q.sign).h == payload, "the read payload is u + v")?;
                let data = live(resources, actor)?;
                let data =
                    data.checked_add(v).map_err(|_| Error::Failed("the actor's data after the read fits"))?;
                channel.end_mut(q.sign).h = u.clone();
                resources.put_executor(actor, &data)?;
                resources.put_channel(&channel)?;
            }
            RealizedStep::Spawn { actor: a, child, v, e, sigma } => {
                // Rule 5.4: the parent keeps its data; the child gets v and the other end.
                same(a, actor)?;
                let data = live(resources, a)?;
                require(data.contains(v), "the child's data is part of the actor's")?;
                fresh(resources, e)?;
                require(resources.executor(child)?.is_none(), "the child's name is fresh")?;
                resources.put_executor(child, v)?;
                let identity = Identity::At { generation, record, step: position };
                resources.put_channel(&new_channel(*e, identity, *sigma, *a, *child))?;
            }
            RealizedStep::Dup { actor: a, target, q, f, sigma } => {
                // Rule 5.5: a new channel between the actor and the owner of q̄.
                same(a, actor)?;
                live(resources, a)?;
                let channel = existing(resources, q.chan)?;
                require(channel.end(q.sign).owner == *a, "the actor owns the duplicated endpoint")?;
                require(channel.end(q.sign.flip()).owner == *target, "the target owns the dual endpoint")?;
                fresh(resources, f)?;
                let identity = Identity::At { generation, record, step: position };
                resources.put_channel(&new_channel(*f, identity, *sigma, *a, *target))?;
            }
            RealizedStep::Xfer { p, q, target } => {
                // Rule 5.6: o' = o[p ↦ target]; payloads unchanged. p = q is allowed.
                let carrier = existing(resources, q.chan)?;
                require(carrier.end(q.sign).owner == *actor, "the actor owns the carrying endpoint")?;
                require(carrier.end(q.sign.flip()).owner == *target, "the target owns the dual endpoint")?;
                let mut channel = existing(resources, p.chan)?;
                require(channel.end(p.sign).owner == *actor, "the actor owns the transferred endpoint")?;
                channel.end_mut(p.sign).owner = *target;
                resources.put_channel(&channel)?;
            }
            RealizedStep::Redc { e } => {
                // Rule 4.14: both ends at the actor, both payloads empty.
                let channel = existing(resources, *e)?;
                require(
                    channel.plus.owner == *actor && channel.minus.owner == *actor,
                    "the actor owns both ends",
                )?;
                require(channel.plus.h.is_empty() && channel.minus.h.is_empty(), "both payloads are empty")?;
                resources.delete_channel(e)?;
            }
            RealizedStep::Rede { actor: a } => {
                // Rule 4.15: an executor that owns no endpoint ends.
                same(a, actor)?;
                live(resources, a)?;
                require(resources.channels_of(a)?.is_empty(), "the actor owns no endpoint")?;
                resources.delete_executor(a)?;
            }
        }
        Ok(())
    }

    fn new_channel(name: ChannelName, identity: Identity, sigma: Sign, actor: Cre, other: Cre) -> Channel {
        let mut channel = Channel {
            name,
            identity,
            plus: End { owner: actor, h: Payload::new() },
            minus: End { owner: other, h: Payload::new() },
        };
        if sigma == Sign::Minus {
            channel.plus.owner = other;
            channel.minus.owner = actor;
        }
        channel
    }

    fn require<E>(holds: bool, check: &'static str) -> Result<(), Error<E>> {
        if holds { Ok(()) } else { Err(Error::Failed(check)) }
    }

    fn same<E>(step_actor: &Cre, actor: &Cre) -> Result<(), Error<E>> {
        require(step_actor == actor, "the step's actor is the record's")
    }

    fn fresh<R: Resources>(resources: &R, name: &ChannelName) -> Result<(), Error<R::Error>> {
        require(resources.channel(name)?.is_none(), "the allocated name is fresh")
    }

    fn existing<R: Resources>(resources: &R, name: ChannelName) -> Result<Channel, Error<R::Error>> {
        resources.channel(&name)?.ok_or(Error::Failed("the named channel is live"))
    }

    fn live<R: Resources>(resources: &R, cre: &Cre) -> Result<Payload, Error<R::Error>> {
        resources.executor(cre)?.ok_or(Error::Failed("the executor is live"))
    }
}

/// Replays one record at journal index `index` (E5, engine.md §5.4): its steps' state changes,
/// with names and targets taken from the record. An empty record changes nothing.
pub fn replay_record<R: Resources>(
    resources: &mut R,
    record: &crate::value::Record,
    index: u64,
) -> Result<(), change::Error<R::Error>> {
    for (position, step) in record.steps.iter().enumerate() {
        change::apply(resources, &record.actor, step, record.generation, index, position as u64 + 1)?;
    }
    Ok(())
}
