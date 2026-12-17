//! The default policy (`scheduler.md` §3).

use super::{Candidate, OfferCause, OfferEvent, OfferFacts, OfferMeta, Scheduler};

/// The default policy `fair` (`scheduler.md` §3): arrival order into `Executable_DEM`; a release
/// hint delays up to `max_retry_delay_ms`; an exposed executor with nothing new (no pending input,
/// not touched) is offered once `idle_offer_interval_ms` have passed since its last acquire.
///
/// Both are times, so `not_before` is the later of them and the Store lists only whose time has
/// come. An event can end the second and not the first, so the first is kept apart: in `state`
/// while the second is there too, otherwise it is `not_before` itself.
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

/// Until when the last release asked to wait, as [`Fair::on_event`] left it.
fn retry_at(meta: &OfferMeta) -> Option<u64> {
    match <[u8; 8]>::try_from(meta.state.as_slice()) {
        Ok(kept) => Some(u64::from_be_bytes(kept)),
        Err(_) => meta.not_before,
    }
}

impl Scheduler for Fair {
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
        let retry = match event {
            // Held: the next `Offerable` decides everything again.
            OfferEvent::Acquired => return,
            OfferEvent::Offerable { cause } => {
                meta.key = seq;
                match cause {
                    OfferCause::Released { retry_after_ms: Some(h) } => {
                        Some(now.saturating_add((*h).min(self.max_retry_delay_ms)))
                    }
                    _ => None,
                }
            }
            OfferEvent::Touched | OfferEvent::InputPending | OfferEvent::Exposure => retry_at(meta),
        };
        let retry = retry.filter(|t| *t > now);
        let idle = self.idle_until(facts).filter(|t| *t > now);
        meta.not_before = retry.max(idle);
        meta.state = match idle {
            Some(_) => retry.unwrap_or(0).to_be_bytes().to_vec(),
            None => Vec::new(),
        };
    }

    fn select(&self, candidates: &[Candidate<'_>], _now: u64) -> Option<usize> {
        if candidates.is_empty() { None } else { Some(0) }
    }

    fn page_size(&self) -> u32 {
        1
    }
}
