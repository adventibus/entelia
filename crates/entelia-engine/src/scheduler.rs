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
/// `Offerable`), no delays, the first listed candidate.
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

/// The default policy `fair` (`scheduler.md` §3): arrival order into `Executable_DEM`; a release
/// hint delays up to `max_retry_delay_ms`; exposed executors are offered only when eligible
/// (pending input, touched, or idle for `idle_offer_interval_ms`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fair {
    pub idle_offer_interval_ms: u64,
    pub max_retry_delay_ms: u64,
}

impl Default for Fair {
    fn default() -> Self {
        Self { idle_offer_interval_ms: 60_000, max_retry_delay_ms: 300_000 }
    }
}

impl Fair {
    fn eligible(&self, c: &Candidate<'_>, now: u64) -> bool {
        !c.exposed
            || c.pending_inputs > 0
            || c.touched
            || c.last_acquired.is_none_or(|t| now >= t.saturating_add(self.idle_offer_interval_ms))
    }
}

impl Scheduler for Fair {
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, now: u64, seq: u64) {
        let OfferEvent::Offerable { cause } = event else { return };
        meta.key = seq;
        meta.not_before = match cause {
            OfferCause::Released { retry_after_ms: Some(h) } => {
                Some(now.saturating_add((*h).min(self.max_retry_delay_ms)))
            }
            _ => None,
        };
    }

    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        candidates.iter().position(|c| self.eligible(c, now))
    }

    fn page_size(&self, exposed_count: u32) -> u32 {
        exposed_count.saturating_add(1)
    }
}

/// Test policy `random` (`scheduler.md` §6): keys from a hash of the event's `seq`, so the order is
/// a pseudo-random permutation; selection uniform-looking among the listed candidates, and
/// sometimes none. Pure: every choice is a function of the arguments and the seed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Random {
    pub seed: u64,
}

/// SplitMix64's finalizer: a fixed bijection that scatters consecutive inputs.
fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

impl Scheduler for Random {
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, _now: u64, seq: u64) {
        if let OfferEvent::Offerable { .. } = event {
            // Below 2^63, like every stored integer.
            meta.key = mix(seq ^ mix(self.seed)) >> 1;
            meta.not_before = None;
        }
    }

    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        let h = candidates.iter().fold(mix(self.seed ^ now), |h, c| mix(h ^ c.meta.key));
        // About one in eight selections returns none.
        if candidates.is_empty() || h % 8 == 0 {
            return None;
        }
        Some(((h >> 3) % candidates.len() as u64) as usize)
    }

    fn page_size(&self, exposed_count: u32) -> u32 {
        exposed_count.saturating_add(8)
    }
}

/// Test policy `adversarial` (`scheduler.md` §6): always the last listed candidate of a wide page
/// (the newest offer among them), release hints ignored and replaced by a delay of `delay_ms`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Adversarial {
    pub delay_ms: u64,
}

impl Default for Adversarial {
    fn default() -> Self {
        Self { delay_ms: 1 << 40 }
    }
}

impl Scheduler for Adversarial {
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, now: u64, seq: u64) {
        let OfferEvent::Offerable { cause } = event else { return };
        meta.key = seq;
        meta.not_before = match cause {
            OfferCause::Released { .. } => Some(now.saturating_add(self.delay_ms)),
            _ => None,
        };
    }

    fn select(&self, candidates: &[Candidate<'_>], _now: u64) -> Option<usize> {
        candidates.len().checked_sub(1)
    }

    fn page_size(&self, exposed_count: u32) -> u32 {
        exposed_count.saturating_add(16)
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
