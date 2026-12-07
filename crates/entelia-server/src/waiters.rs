//! The server's Notifier (`engine.md` §15): wakes long-poll acquires when an offer may have become
//! available. A notice may be lost (a waiter that registers just after it); a waiter re-checks
//! every `acquire.recheck_ms` regardless, so a lost notice costs at most that delay.

use std::sync::Arc;

use entelia_engine::notify::{Notice, Notifier};
use tokio::sync::Notify;

#[derive(Clone, Default)]
pub struct Waiters {
    inner: Arc<Inner>,
}

#[derive(Default)]
struct Inner {
    offers: Notify,
}

impl Waiters {
    /// Acquires waiting for an offer.
    pub fn offers(&self) -> &Notify {
        &self.inner.offers
    }
}

impl Notifier for Waiters {
    fn notify(&self, notice: Notice) {
        // Both kinds may add an offer: an input makes an exposed executor eligible.
        match notice {
            Notice::Offerable | Notice::InputPending { .. } => self.inner.offers.notify_waiters(),
        }
    }
}
