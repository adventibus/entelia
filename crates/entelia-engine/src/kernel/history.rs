//! History: restore, forget and the outcome of a commit (engine.md §3.6, §3.7, §8), and the replay
//! of the journal they rest on (§5.4).

use std::collections::{BTreeMap, BTreeSet};

use crate::EngineValue;
use crate::clock::Clock;
use crate::execution::realization::replay_record;
use crate::execution::resources::MemoryResources;
use crate::execution::stored::{channel_row, decode, decode_state, decode_steps, new_executor};
use crate::maintenance::checkpoints::{decode_checkpoint, encode_checkpoint};
use crate::notify::{Notice, Notifier};
use crate::scheduler::offers::tell;
use crate::scheduler::{OfferCause, OfferEvent, Scheduler};
use crate::store::{
    CheckpointRow, CheckpointWrite, ExecutorRow, ExternalWrite, LogicalWrite, Meta, ReadTx, RecordRow, Store,
    StoreFault,
};
use crate::types::{EngineError, ForgetResult, Outcome, RestoreResult};
use crate::value::{Context, Cre, Record};
use crate::workers::credentials;

use super::{Engine, corrupt, execution_state, meta};

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    /// D6 restore (§3.6, E6): the state replayed from `M0` with the first `prefix` records, the
    /// generation incremented, every right ended, `Issued` kept.
    pub fn restore(&self, prefix: u64) -> Result<RestoreResult, EngineError> {
        self.restore_if(prefix, None)
    }

    /// Restore guarded by the generation: with `Some(g)`, applied only if the generation is still
    /// `g`, checked in the restore's own transaction, so a repeated request applies at most once
    /// (api.md §2.1). Otherwise `GenerationChanged` with the current generation; nothing happened.
    pub fn restore_if(
        &self,
        prefix: u64,
        expected_generation: Option<u64>,
    ) -> Result<RestoreResult, EngineError> {
        let result = self.write(|tx| {
            let now = self.clock.now_ms();
            let mut meta = meta(tx)?;
            if expected_generation.is_some_and(|g| g != meta.generation) {
                return Err(EngineError::GenerationChanged { generation: meta.generation });
            }
            if prefix > meta.journal_length {
                return Err(EngineError::BadPrefix);
            }
            if prefix < meta.horizon {
                // D13: a forgotten point is not restorable
                return Err(EngineError::BeyondRetention { horizon: meta.horizon });
            }
            let (state, decls) = rebuild(tx, &meta, prefix)?;
            let previous: BTreeMap<Cre, Option<u64>> =
                tx.all_executors()?.into_iter().map(|row| (row.cre, row.offer_key)).collect();
            tx.delete_all_rights()?;
            let mut rows = Vec::with_capacity(state.executors.len());
            for (cre, data) in &state.executors {
                let decl = decls.get(cre).cloned().flatten();
                let executable = execution_state::by_definition(&state, cre, decl.as_ref());
                rows.push(ExecutorRow {
                    decl: decl.map(|d| d.encode()),
                    executable,
                    ..new_executor(*cre, data, self.config.classifier)
                });
            }
            let channels: Vec<_> = state.channels.values().map(channel_row).collect();
            tx.replace_resources(&rows, &channels)?;
            tx.truncate_records(prefix)?;
            tx.delete_checkpoints_after(prefix)?;
            meta.generation += 1;
            meta.journal_length = prefix;
            // Offers in the previous order of keys, then the others by executor (§3.6 step 7).
            let mut offered: Vec<(bool, u64, Cre)> = rows
                .iter()
                .filter(|row| row.executable)
                .map(|row| match previous.get(&row.cre).copied().flatten() {
                    Some(key) => (false, key, row.cre),
                    None => (true, 0, row.cre),
                })
                .collect();
            offered.sort();
            for (_, _, cre) in offered {
                tell(
                    &self.scheduler,
                    tx,
                    &mut meta.next_seq,
                    &cre,
                    &OfferEvent::Offerable { cause: OfferCause::Restored },
                    now,
                )?;
            }
            tx.put_meta(&meta)?;
            Ok(RestoreResult { generation: meta.generation, journal_length: prefix })
        })?;
        self.notifier.notify(Notice::Offerable);
        Ok(result)
    }

    /// D13 forget as a horizon (§3.7): every point below `before` is forgotten, if `before` is
    /// above the current horizon; `BadPrefix` beyond the journal. The records at or below the new
    /// horizon, the checkpoints below it, the receipts below `x_floor` and the inputs those
    /// records took are deleted; the base is the checkpoint at it. No EM state, right or issued
    /// identity changes (D-R1).
    ///
    /// Nothing is deleted on trust. The new base is replayed, in a read transaction, from the
    /// current base (checked against its digest) or `M0` through every record up to `before`,
    /// and every checkpoint on the way, the one at `before` included, must equal the replay at
    /// its index; otherwise `Corrupt` and nothing changes. The write transaction then installs
    /// the base only if the history it was replayed from is still the store's (same horizon:
    /// records at or below `before` change only by a restore or a forget); otherwise the replay
    /// is done again, from the new horizon.
    ///
    /// Only the history the caller saw is forgotten: the generation must be
    /// `expected_generation`, in the replay's read and in the write transaction that deletes;
    /// otherwise `GenerationChanged`, and nothing happened.
    pub fn forget(&self, before: u64, expected_generation: u64) -> Result<ForgetResult, EngineError> {
        let same_history = |m: &Meta| {
            if m.generation == expected_generation {
                Ok(())
            } else {
                Err(EngineError::GenerationChanged { generation: m.generation })
            }
        };
        let result = |m: &Meta| ForgetResult {
            horizon: m.horizon,
            generation: m.generation,
            journal_length: m.journal_length,
        };
        for _ in 0..FORGET_ATTEMPTS {
            let replayed = self.read(|tx| {
                let meta = meta(tx)?;
                same_history(&meta)?;
                if before > meta.journal_length {
                    return Err(EngineError::BadPrefix);
                }
                if before <= meta.horizon {
                    return Ok(Err(result(&meta)));
                }
                let base = verified_base(tx, &meta, before)?;
                Ok(Ok((meta.horizon, base)))
            })?;
            let (horizon, base) = match replayed {
                Ok(read) => read,
                Err(unchanged) => return Ok(unchanged),
            };
            let written = self.write(|tx| {
                let mut meta = meta(tx)?;
                same_history(&meta)?;
                if before > meta.journal_length {
                    return Err(EngineError::BadPrefix);
                }
                if before <= meta.horizon {
                    return Ok(Some(result(&meta)));
                }
                if meta.horizon != horizon {
                    return Ok(None); // another forget came first: replay from its base
                }
                // A checkpoint written at `before` since the replay is of the same history; it
                // too must equal the replay.
                let base_digest = match tx.checkpoint_at_or_before(before)? {
                    Some(c) if c.index == before => {
                        if decode_checkpoint(before, &c.state).ok() != decode_checkpoint(before, &base).ok() {
                            return Err(EngineError::Corrupt(format!(
                                "the checkpoint at {before} differs from the replay; nothing was forgotten"
                            )));
                        }
                        digest(&c.state)
                    }
                    _ => {
                        tx.put_checkpoint(&CheckpointRow { index: before, state: base.clone() })?;
                        digest(&base)
                    }
                };
                tx.forget_records(before)?;
                tx.delete_checkpoints_before(before)?;
                // Receipts: kept for every right that is held or has a commit above the horizon.
                let mut x_floor = tx.min_receipt_x_after(before)?.unwrap_or(meta.next_right);
                for right in tx.all_rights()? {
                    x_floor = x_floor.min(right.x);
                }
                let x_floor = x_floor.max(meta.x_floor);
                tx.delete_receipts_below(x_floor)?;
                let input_floor = tx.last_input_id()? + 1;
                tx.delete_inputs_taken_through(before)?;
                meta.horizon = before;
                meta.base_digest = base_digest;
                meta.x_floor = x_floor;
                meta.input_floor = input_floor;
                tx.put_meta(&meta)?;
                Ok(Some(result(&meta)))
            })?;
            if let Some(done) = written {
                return Ok(done);
            }
        }
        Err(EngineError::StoreUnavailable(
            "the horizon moved during each of the forget's replays; nothing was forgotten".into(),
        ))
    }

    /// The outcome of commit `(x, n)`, in one read transaction (§8).
    pub fn outcome(&self, x: u64, n: u64) -> Result<Outcome, EngineError> {
        self.outcome_as(None, x, n)
    }

    /// [`Engine::outcome`] for the Worker credential `credential`, checked enabled in the same read
    /// transaction (§18).
    pub fn outcome_as(&self, credential: Option<&str>, x: u64, n: u64) -> Result<Outcome, EngineError> {
        self.read(|tx| {
            credentials::enabled(tx, credential)?;
            let meta = meta(tx)?;
            let held = tx.right_by_x(x)?;
            if let Some(receipt) = tx.receipt(x, n)? {
                let (record, generation) = (receipt.index, receipt.generation);
                if record <= meta.horizon {
                    // The record is forgotten. A held right has seen no restore since its
                    // acquire (a restore ends every right), so its commits are all applied.
                    return Ok(match held {
                        Some(_) => Outcome::Applied { record, generation },
                        None => Outcome::BeyondRetention { horizon: meta.horizon },
                    });
                }
                let present = tx.records(record, record)?.first().is_some_and(|r| r.generation == generation);
                return Ok(if present {
                    Outcome::Applied { record, generation }
                } else {
                    Outcome::RolledBack { record, generation }
                });
            }
            if x < meta.x_floor {
                return Ok(Outcome::BeyondRetention { horizon: meta.horizon });
            }
            let possible = held.is_some_and(|right| right.n <= n);
            Ok(Outcome::NotApplied { possible })
        })
    }
}

// ---- the journal, read ------------------------------------------------------------------------

/// Records read at a time by replay and verification, at most (history-lifecycle.md §2).
pub const RECORD_BATCH: u64 = 256;
/// The bytes a batch holds, at most, plus one record: the store stops reading on the bytes it has
/// actually read (`ReadTx::records_within`), whatever the sizes of the records before.
pub const BATCH_BYTES: u64 = 8 << 20;

/// Calls `each` on the records `from ..= to` in ascending order, a batch at a time, all inside the
/// caller's transaction (one snapshot). A batch is at most `RECORD_BATCH` records and at most
/// `BATCH_BYTES` plus one record (at least one). Stops at the first error.
pub(crate) fn each_record<T: ReadTx + ?Sized>(
    tx: &T,
    from: u64,
    to: u64,
    mut each: impl FnMut(&RecordRow) -> Result<(), EngineError>,
) -> Result<(), EngineError> {
    let mut next = from;
    while next <= to {
        let last = next.saturating_add(RECORD_BATCH - 1).min(to);
        let rows = tx.records_within(next, last, BATCH_BYTES)?;
        // An empty range goes on after it; a short batch goes on after its last record.
        let end = rows.last().map_or(last, |r| r.index);
        for row in rows {
            each(&row)?;
        }
        if end == u64::MAX {
            break;
        }
        next = end + 1;
    }
    Ok(())
}

pub(crate) fn record(row: &RecordRow) -> Result<Record, StoreFault> {
    Ok(Record {
        generation: row.generation,
        actor: row.actor,
        steps: decode_steps(&row.steps)?,
        decl: row.decl.as_deref().map(|d| decode(d, "decl")).transpose()?,
    })
}

// ---- replay -----------------------------------------------------------------------------------

/// How often a forget replays when the history changes under it.
const FORGET_ATTEMPTS: usize = 8;

/// The encoded base at `before` (above the horizon), replayed from the checked start of the
/// history; `Corrupt` if a checkpoint on the way, the one at `before` included, differs from the
/// replay at its index (§3.7).
fn verified_base<T: ReadTx + ?Sized>(tx: &T, meta: &Meta, before: u64) -> Result<Vec<u8>, EngineError> {
    let mut checkpoints = BTreeSet::new();
    let mut below = before;
    while let Some(c) = tx.checkpoint_at_or_before(below)? {
        if c.index <= meta.horizon {
            break;
        }
        checkpoints.insert(c.index);
        below = c.index - 1;
    }
    let ((state, decls), mismatch) = checked_replay(tx, meta, before, &checkpoints).map_err(|e| match e {
        EngineError::VerifyFailed(m) => EngineError::Corrupt(m),
        other => other,
    })?;
    if let Some(index) = mismatch {
        return Err(EngineError::Corrupt(format!(
            "the checkpoint at {index} differs from the replay; nothing was forgotten"
        )));
    }
    let declared = decls.into_iter().filter_map(|(c, d)| d.map(|d| (c, d))).collect();
    Ok(encode_checkpoint(before, &state, &declared))
}

/// Replays from the checked start of the history through record `to`, comparing the checkpoints
/// at the indexes `checkpoints` with the replay there. Returns the state and the first index whose
/// checkpoint differs.
pub(crate) fn checked_replay<T: ReadTx + ?Sized>(
    tx: &T,
    meta: &Meta,
    to: u64,
    checkpoints: &BTreeSet<u64>,
) -> Result<(Rebuilt, Option<u64>), EngineError> {
    let (initial, from) = start(tx, meta)?;
    let mut mismatch = None;
    let mut fault = None;
    let rebuilt = replay(tx, initial, from, to, &mut |index, state, decls| {
        if mismatch.is_none() && fault.is_none() && checkpoints.contains(&index) {
            // one checkpoint in memory at a time, read when the replay reaches it
            match tx.checkpoint_at_or_before(index) {
                Ok(Some(c)) if c.index == index => {
                    let declared: BTreeMap<Cre, Context> =
                        decls.iter().filter_map(|(c, d)| d.clone().map(|d| (*c, d))).collect();
                    if decode_checkpoint(index, &c.state).ok() != Some((state.clone(), declared)) {
                        mismatch = Some(index);
                    }
                }
                Ok(_) => mismatch = Some(index),
                Err(e) => fault = Some(e),
            }
        }
    })?;
    match fault {
        Some(e) => Err(e.into()),
        None => Ok((rebuilt, mismatch)),
    }
}

/// The start of every full replay: `M0` at `0`, or with a horizon the base at `H`, checked
/// against its digest (§3.7, §11).
fn start<T: ReadTx + ?Sized>(tx: &T, meta: &Meta) -> Result<(Rebuilt, u64), EngineError> {
    if meta.horizon == 0 {
        return Ok(((decode_state(&meta.m0)?, BTreeMap::new()), 0));
    }
    let base = tx
        .checkpoint_at_or_before(meta.horizon)?
        .filter(|c| c.index == meta.horizon)
        .ok_or_else(|| corrupt("the base checkpoint is missing"))?;
    if digest(&base.state) != meta.base_digest {
        return Err(EngineError::VerifyFailed(format!(
            "the base at {} differs from its digest",
            meta.horizon
        )));
    }
    let (state, decls) = decode_checkpoint(meta.horizon, &base.state)
        .map_err(|e| EngineError::Corrupt(format!("the base does not decode: {e:?}")))?;
    Ok(((state, decls.into_iter().map(|(cre, d)| (cre, Some(d))).collect()), meta.horizon))
}

/// SHA-256 of a base checkpoint's stored bytes (engine.md §3.7).
fn digest(state: &[u8]) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    Sha256::digest(state).to_vec()
}

/// `Replay(M0, J≤i)` (E5) with each live executor's declaration: the context of its last record if
/// that record is empty, none otherwise (none without a record) (§3.6 step 2, §6).
pub(crate) type Rebuilt = (MemoryResources, BTreeMap<Cre, Option<Context>>);

/// Sees the state and the declared contexts after each replayed record.
type AtRecord<'a> = dyn FnMut(u64, &MemoryResources, &BTreeMap<Cre, Option<Context>>) + 'a;

pub(crate) fn rebuild<T: ReadTx + ?Sized>(tx: &T, meta: &Meta, prefix: u64) -> Result<Rebuilt, EngineError> {
    // From the latest checkpoint at or before the prefix (§9), or from M0.
    let Some(c) = tx.checkpoint_at_or_before(prefix)? else {
        if meta.horizon > 0 {
            return Err(corrupt("the base checkpoint is missing"));
        }
        return replay_from_m0(tx, meta, prefix, &mut |_, _, _| {});
    };
    // The base is trusted only as its digest says (§3.7): restore and state_at as verify does.
    if c.index < meta.horizon || (c.index == meta.horizon && digest(&c.state) != meta.base_digest) {
        return Err(EngineError::Corrupt(format!("the base at {} differs from its digest", meta.horizon)));
    }
    let (state, decls) = decode_checkpoint(c.index, &c.state)
        .map_err(|e| EngineError::Corrupt(format!("checkpoint {} does not decode: {e:?}", c.index)))?;
    let decls = decls.into_iter().map(|(cre, decl)| (cre, Some(decl))).collect();
    replay(tx, (state, decls), c.index, prefix, &mut |_, _, _| {})
}

/// `Replay(M0, J≤prefix)` with each executor's last record's `decl`; `at` sees the state after
/// every record.
fn replay_from_m0<T: ReadTx + ?Sized>(
    tx: &T,
    meta: &Meta,
    prefix: u64,
    at: &mut AtRecord<'_>,
) -> Result<Rebuilt, EngineError> {
    replay(tx, (decode_state(&meta.m0)?, BTreeMap::new()), 0, prefix, at)
}

/// Applies records `from + 1 … prefix` to a state at `from`.
fn replay<T: ReadTx + ?Sized>(
    tx: &T,
    (mut state, mut decls): Rebuilt,
    from: u64,
    prefix: u64,
    at: &mut AtRecord<'_>,
) -> Result<Rebuilt, EngineError> {
    let mut expected = from + 1;
    each_record(tx, from + 1, prefix, |row| {
        if row.index != expected {
            return Err(corrupt("the journal has gaps"));
        }
        expected += 1;
        let record = record(row)?;
        replay_record(&mut state, &record, row.index)
            .map_err(|e| EngineError::Corrupt(format!("record {} does not replay: {e:?}", row.index)))?;
        // `decl` is kept for live executors only: the actor's is replaced, or removed when the
        // record ended it. Only `term`, the last step of the actor's own record, ends an
        // executor (D3 `term`; realization.rs deletes only the actor), so no other executor's
        // `decl` can go stale here; `verify` would find it if one did.
        if state.executors.contains_key(&record.actor) {
            decls.insert(record.actor, record.decl.clone());
        } else {
            decls.remove(&record.actor);
        }
        at(row.index, &state, &decls);
        Ok(())
    })?;
    if expected != prefix + 1 {
        return Err(corrupt("the journal has gaps"));
    }
    Ok((state, decls))
}
