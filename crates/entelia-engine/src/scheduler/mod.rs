//! The Scheduler contract (`scheduler.md` §2): the Engine owns which executors may be offered
//! (`Executable_DEM`) and the acquire transition; a Scheduler owns only the order (`key`), delays
//! (`not_before`) and its own opaque state, and picks among a short page of candidates. Whatever
//! it does, every reachable state is a state of the formal model.

mod fair;
pub(crate) mod offers;
mod policies;

pub use fair::Fair;
pub use policies::{Adversarial, Fifo, Random};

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
    /// An alias names it, or none does any more; or it is named and the Engine started, perhaps
    /// with another policy or another setting of it.
    Exposure,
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

/// What a policy may know of an executor when it is told an event, as it is after the event.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OfferFacts {
    /// An alias names it.
    pub exposed: bool,
    /// Inputs it would be given now; counted only while an alias names it, else 0.
    pub pending_inputs: u32,
    /// Touched since its last acquire.
    pub touched: bool,
    pub last_acquired: Option<u64>,
}

/// One listed candidate of an offered acquire.
#[derive(Clone, Debug)]
pub struct Candidate<'a> {
    pub executor: &'a Cre,
    pub meta: &'a OfferMeta,
}

/// A scheduling policy. Both functions are pure: they run inside transaction functions, which a
/// Store may run more than once.
pub trait Scheduler: Send + Sync {
    /// Updates the metadata for an event. `seq` increases across all events.
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64);
    /// Chooses one of the candidates (ascending key, `not_before` passed), or none.
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize>;
    /// How many candidates `select` needs to see.
    fn page_size(&self) -> u32;
}

impl<S: Scheduler + ?Sized> Scheduler for &S {
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
        (**self).on_event(event, facts, meta, now, seq)
    }
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        (**self).select(candidates, now)
    }
    fn page_size(&self) -> u32 {
        (**self).page_size()
    }
}

/// Derives an executor's offer class from its data, for type-aware acquire (engine.md §7.1).
///
/// The Engine does not know how programs encode their data (`architecture.md` §3.7); a
/// classifier, chosen by configuration like the Scheduler, does. The class is physical offer
/// metadata: it only narrows which candidates a filtered acquire lists, never `Executable`, and
/// no transition reads it. `id` names the classifier; a store whose classes another classifier
/// computed is reclassified when the Engine opens it.
#[derive(Clone, Copy)]
pub struct Classifier {
    pub id: &'static str,
    pub classify: fn(&crate::value::Payload) -> Option<String>,
}

impl Classifier {
    /// No classes: a filtered acquire lists nothing.
    pub const NONE: Classifier = Classifier { id: "none", classify: |_| None };
}

impl std::fmt::Debug for Classifier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Classifier({})", self.id)
    }
}

impl PartialEq for Classifier {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Classifier {}
