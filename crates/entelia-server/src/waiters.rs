//! The server's Notifier (`engine.md` §15): wakes long-poll acquires when an offer may have become
//! available. A notice wakes one waiter (or leaves a permit for the next): each attempt is a write
//! transaction on the single writer, so waking every waiter for every notice would cost one write
//! per waiter per commit. A waiter that acquires passes the wake-up on, so several offers made by
//! one transition reach several waiters. A notice may still be lost; every waiter re-checks every
//! `acquire.recheck_ms` regardless, so a lost notice costs at most that delay.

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
    checkpoints: Notify,
}

impl Waiters {
    /// Acquires waiting for an offer.
    pub fn offers(&self) -> &Notify {
        &self.inner.offers
    }

    /// The one task that writes checkpoints: notices while it writes are one permit.
    pub fn checkpoints(&self) -> &Notify {
        &self.inner.checkpoints
    }
}

impl Notifier for Waiters {
    fn notify(&self, notice: Notice) {
        match notice {
            // Both may add an offer: an input makes an exposed executor eligible.
            Notice::Offerable | Notice::InputPending { .. } => self.inner.offers.notify_one(),
            Notice::CheckpointDue => self.inner.checkpoints.notify_one(),
        }
    }
}
