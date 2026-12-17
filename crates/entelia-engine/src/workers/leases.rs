//! Leases (engine.md §3.5): until when a Worker holds its right without saying anything. Physical:
//! a lease is never a premise of a commit; it only decides that the right has ended before.

use crate::kernel::COUNTER_BOUND;
use crate::store::{RightRow, WriteTx};
use crate::types::EngineError;

/// `now + lease_ms`, below `2^63` like every stored integer.
pub(crate) fn end(now: u64, lease_ms: u64) -> u64 {
    now.saturating_add(lease_ms).min(COUNTER_BOUND)
}

pub(crate) fn expired(right: &RightRow, now: u64) -> bool {
    right.lease_expires.is_some_and(|t| t <= now)
}

/// Renews the lease of a right whose lease is not over; an unleased right stays unleased. Returns
/// the new expiry.
pub(crate) fn renew<W: WriteTx + ?Sized>(
    tx: &mut W,
    right: RightRow,
    now: u64,
    lease_ms: u64,
) -> Result<Option<u64>, EngineError> {
    if right.lease_expires.is_none() {
        return Ok(None);
    }
    let lease_expires = Some(end(now, lease_ms));
    tx.put_right(&RightRow { lease_expires, ..right })?;
    Ok(lease_expires)
}
