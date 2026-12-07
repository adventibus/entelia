//! The Scheduler contract (`scheduler.md` §2): the Engine owns which executors may be offered
//! (`Executable_DEM`) and the acquire transition; a Scheduler owns only the order (`key`), delays
//! (`not_before`) and its own opaque state, and picks among a short page of candidates. Whatever
//! it does, every reachable state is a state of the formal model.

use crate::value::Cre;

/// Physical offer metadata of one executor. Outside the logical model and the journal.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OfferMeta {
    /// Candidates are listed in ascending key, ties by executor.
    pub key: u64,
    /// Not listed before this time (ms).
    pub not_before: Option<u64>,
    /// The policy's own state; opaque to the Engine and the Store.
    pub state: Vec<u8>,
}

/// What happened to an executor, as far as offering is concerned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OfferEvent {
    /// It entered `Executable_DEM`.
    Offerable { cause: OfferCause },
    /// It left it by acquire.
    Acquired,
    /// Another executor's commit changed its context.
    Touched,
    /// An external input was submitted for it.
    InputPending,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OfferCause {
    Created,
    BecameExecutable,
    Released { retry_after_ms: Option<u64> },
    Revoked,
    LeaseExpired,
    Restored,
}

/// One listed candidate of an offered acquire.
#[derive(Clone, Debug)]
pub struct Candidate<'a> {
    pub executor: &'a Cre,
    pub meta: &'a OfferMeta,
    pub exposed: bool,
    pub pending_inputs: u32,
    /// Touched since its last acquire.
    pub touched: bool,
    pub last_acquired: Option<u64>,
}

/// A scheduling policy. Both functions are pure: they run inside transaction functions, which a
/// Store may run more than once.
pub trait Scheduler: Send + Sync {
    /// Updates the metadata for an event. `seq` increases across all events.
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, now: u64, seq: u64);
    /// Chooses one of the candidates (ascending key, `not_before` passed), or none.
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize>;
    /// How many candidates `select` needs to see.
    fn page_size(&self, exposed_count: u32) -> u32;
}

impl<S: Scheduler + ?Sized> Scheduler for &S {
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, now: u64, seq: u64) {
        (**self).on_event(event, meta, now, seq)
    }
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        (**self).select(candidates, now)
    }
    fn page_size(&self, exposed_count: u32) -> u32 {
        (**self).page_size(exposed_count)
    }
}

/// The simplest policy, for tests of the mechanism: arrival order (`key := seq` on every
/// `Offerable`), no delays, the first listed candidate. The default policy `fair` and the test
/// policies `random` and `adversarial` are increment 6.
#[derive(Clone, Copy, Debug, Default)]
pub struct Fifo;

impl Scheduler for Fifo {
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, _now: u64, seq: u64) {
        if let OfferEvent::Offerable { .. } = event {
            meta.key = seq;
            meta.not_before = None;
        }
    }

    fn select(&self, candidates: &[Candidate<'_>], _now: u64) -> Option<usize> {
        if candidates.is_empty() { None } else { Some(0) }
    }

    fn page_size(&self, _exposed_count: u32) -> u32 {
        1
    }
}
