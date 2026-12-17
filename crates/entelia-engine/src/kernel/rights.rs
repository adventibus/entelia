//! The end of a right (engine.md §3.4, §3.5): release, revoke, expiry. Whatever ends a right while
//! its executor goes on calls [`end`], so the executor is offered again in the same transaction.

use crate::clock::Clock;
use crate::notify::{Notice, Notifier};
use crate::scheduler::offers::tell;
use crate::scheduler::{OfferCause, OfferEvent, Scheduler};
use crate::store::{LogicalWrite, Meta, OfferWrite, ReadTx, RightRow, Store};
use crate::types::{EngineError, ReleaseRequest};
use crate::value::Cre;
use crate::workers::{credentials, leases};

use super::{Engine, execution_state, meta};

/// The executor's right, if it is `(worker, x)`; else `stale_right`.
pub(crate) fn held<T: ReadTx + ?Sized>(
    tx: &T,
    executor: &Cre,
    worker: &str,
    x: u64,
) -> Result<RightRow, EngineError> {
    match tx.right(executor)? {
        Some(right) if right.worker == worker && right.x == x => Ok(right),
        _ => Err(EngineError::StaleRight),
    }
}

/// Ends the executor's right and, if it can run, offers the executor again.
pub(super) fn end<P: Scheduler + ?Sized, W: LogicalWrite + OfferWrite + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    meta: &mut Meta,
    executor: &Cre,
    cause: OfferCause,
    now: u64,
) -> Result<(), EngineError> {
    tx.delete_right(executor)?;
    if execution_state::offerable(tx, executor)? {
        tell(scheduler, tx, &mut meta.next_seq, executor, &OfferEvent::Offerable { cause }, now)?;
    }
    Ok(())
}

/// `expire(cre, x)`'s effect (§3.5), inside the caller's transaction: the right's lease has passed.
/// Refusing a request and ending its right are therefore one transaction: never the refusal with
/// the right still held.
pub(super) fn end_expired<P: Scheduler + ?Sized, W: LogicalWrite + OfferWrite + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    executor: &Cre,
    now: u64,
) -> Result<(), EngineError> {
    let mut meta = meta(tx)?;
    end(scheduler, tx, &mut meta, executor, OfferCause::LeaseExpired, now)?;
    tx.put_meta(&meta)?;
    Ok(())
}

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    /// D6 release (§3.4). `retry_after_ms` is a hint to the Scheduler only.
    pub fn release(&self, r: &ReleaseRequest) -> Result<(), EngineError> {
        self.release_as(None, r)
    }

    /// [`Engine::release`] under the Worker credential `credential` (§18).
    pub fn release_as(&self, credential: Option<&str>, r: &ReleaseRequest) -> Result<(), EngineError> {
        self.write(|tx| {
            credentials::enabled(tx, credential)?;
            let now = self.clock.now_ms();
            let right = held(tx, &r.executor, &r.worker, r.x)?;
            credentials::acquired_under(credential, &right)?;
            let mut meta = meta(tx)?;
            let cause = OfferCause::Released { retry_after_ms: r.retry_after_ms };
            end(&self.scheduler, tx, &mut meta, &r.executor, cause, now)?;
            tx.put_meta(&meta)?;
            Ok(())
        })?;
        self.notifier.notify(Notice::Offerable);
        Ok(())
    }

    /// D6 revoke (§3.5): ends the executor's right, if any. Returns whether one ended.
    pub fn revoke(&self, executor: &Cre) -> Result<bool, EngineError> {
        self.revoke_if(executor, None)
    }

    /// Revoke guarded by the right's identity: with `Some(x)`, ends the executor's right only if it
    /// is `x`, so a repeated request never ends a newer right (api.md §2.1). Returns whether one
    /// ended.
    pub fn revoke_if(&self, executor: &Cre, x: Option<u64>) -> Result<bool, EngineError> {
        let ended = self.write(|tx| {
            match tx.right(executor)? {
                Some(right) if x.is_none_or(|x| right.x == x) => {}
                _ => return Ok(false),
            }
            let now = self.clock.now_ms();
            let mut meta = meta(tx)?;
            end(&self.scheduler, tx, &mut meta, executor, OfferCause::Revoked, now)?;
            tx.put_meta(&meta)?;
            Ok(true)
        })?;
        if ended {
            self.notifier.notify(Notice::Offerable);
        }
        Ok(ended)
    }

    /// `expire(cre, x)` (§3.5): a revoke guarded by the lease — only if the right still has
    /// identity `x` and its lease has expired. Returns whether it ended the right.
    pub fn expire(&self, executor: &Cre, x: u64) -> Result<bool, EngineError> {
        let ended = self.write(|tx| {
            let now = self.clock.now_ms();
            match tx.right(executor)? {
                Some(right) if right.x == x && leases::expired(&right, now) => {}
                _ => return Ok(false),
            }
            end_expired(&self.scheduler, tx, executor, now)?;
            Ok(true)
        })?;
        if ended {
            self.notifier.notify(Notice::Offerable);
        }
        Ok(ended)
    }

    /// The reaper (§3.5): expires every right whose lease has passed, each in its own
    /// transaction. Returns the executors whose right ended.
    pub fn expire_leases(&self) -> Result<Vec<Cre>, EngineError> {
        let now = self.clock.now_ms();
        let listed = self.read(|tx| Ok(tx.expired_rights(now)?))?;
        let mut ended = Vec::new();
        for (cre, x) in listed {
            if self.expire(&cre, x)? {
                ended.push(cre);
            }
        }
        Ok(ended)
    }
}
