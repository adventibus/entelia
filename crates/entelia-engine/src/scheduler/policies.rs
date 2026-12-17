//! The policies of the tests (`scheduler.md` §6): safety must hold under every one.

use super::{Candidate, OfferCause, OfferEvent, OfferMeta, Scheduler};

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
