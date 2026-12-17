//! The default policy (`scheduler.md` §3).

use super::{Candidate, OfferCause, OfferEvent, OfferFacts, OfferMeta, Scheduler};

/// The default policy `fair` (`scheduler.md` §3): arrival order into `Executable_DEM`; a release
/// hint delays up to `max_retry_delay_ms`; an exposed executor released without one, with nothing
/// new since (no pending input, not touched), is offered once `idle_offer_interval_ms` have passed
/// since its last acquire.
///
/// So the interval is for an executor whose Worker had nothing more to do. A right that ended any
/// other way (expiry, revoke, restore) may have left work undone: it is offered at once.
///
/// `not_before` is the one time that applies, and `state` says which: [`IDLE`] the interval's, which
/// an event can end; otherwise the hint's, which only the next `Offerable` ends.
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
    /// Until when an executor with nothing to do is left alone.
    fn idle_until(&self, facts: &OfferFacts) -> Option<u64> {
        if !facts.exposed || facts.pending_inputs > 0 || facts.touched {
            return None;
        }
        Some(facts.last_acquired?.saturating_add(self.idle_offer_interval_ms))
    }
}

/// `OfferMeta::state` after a release without a hint.
const IDLE: &[u8] = &[1];

impl Scheduler for Fair {
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
        match event {
            // Held: the next `Offerable` decides everything again.
            OfferEvent::Acquired => return,
            OfferEvent::Offerable { cause } => {
                meta.key = seq;
                (meta.state, meta.not_before) = match cause {
                    OfferCause::Released { retry_after_ms: None } => (IDLE.to_vec(), None),
                    OfferCause::Released { retry_after_ms: Some(h) } => {
                        (Vec::new(), Some(now.saturating_add((*h).min(self.max_retry_delay_ms))))
                    }
                    OfferCause::Created
                    | OfferCause::BecameExecutable
                    | OfferCause::Revoked
                    | OfferCause::LeaseExpired
                    | OfferCause::Restored => (Vec::new(), None),
                };
            }
            OfferEvent::Touched | OfferEvent::InputPending | OfferEvent::Exposure => {}
        }
        if meta.state == IDLE {
            meta.not_before = self.idle_until(facts);
        }
        meta.not_before = meta.not_before.filter(|t| *t > now);
    }

    fn select(&self, candidates: &[Candidate<'_>], _now: u64) -> Option<usize> {
        if candidates.is_empty() { None } else { Some(0) }
    }

    fn page_size(&self) -> u32 {
        1
    }
}
