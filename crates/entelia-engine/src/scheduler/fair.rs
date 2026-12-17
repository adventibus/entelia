//! The default policy (`scheduler.md` §3).

use super::{Candidate, OfferCause, OfferEvent, OfferMeta, Scheduler};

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
