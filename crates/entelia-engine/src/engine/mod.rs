//! The Engine (engine.md): the DEM transitions over a Store, each one write transaction, with no
//! semantic state in memory between calls (D7). Legality (§4) and realization (§5) are the
//! modules of the same names; this module adds the right, the journal, `Executable` (§6), offers
//! (§7), receipts (§8), restore (§3.6) and the external bookkeeping (§13).

mod stored;
pub use stored::{checkpoint_content, seal_checkpoint};
mod types;

use std::collections::{BTreeMap, BTreeSet};

pub use types::*;

use crate::clock::Clock;
use crate::encoding::EngineValue;
use crate::legality::{Limit, LimitExceeded, Refused, check};
use crate::notify::{Notice, Notifier};
use crate::realization::{Position, RealizationError, realize, replay_record, updated_view};
use crate::resources::{Channel, End, MemoryResources, context, infallible};
use crate::scheduler::{Candidate, Classifier, OfferCause, OfferEvent, OfferMeta, Scheduler};
use crate::store::{
    CheckpointRow, CredentialRow, ExecutorRow, Exposure, FORMAT, Meta, NewInput, NewOutput, ReadTx, Receipt,
    RecordRow, RightRow, Store, StoreFault, WriteTx,
};
use crate::value::{ChannelName, Context, Cre, Identity, Record, View};
use stored::{
    StoreResources, channel, channel_row, decode, decode_checkpoint, decode_state, decode_steps,
    encode_checkpoint, encode_state, encode_steps, new_executor, observe,
};

/// The largest value of `next_right` and `next_seq` (engine.md §2): `2^63 − 1`, which every API
/// binding represents.
pub const COUNTER_BOUND: u64 = (1 << 63) - 1;

pub struct Engine<S, C, N, P> {
    store: S,
    clock: C,
    notifier: N,
    scheduler: P,
    config: EngineConfig,
    /// Checkpoints that failed since the last one written (§9), for operations to observe.
    checkpoint_failures: std::sync::atomic::AtomicU64,
}

/// What a commit's transaction decided.
enum Committed {
    /// Applied; and whether a checkpoint is due (§9).
    Done(CommitResult, bool),
    /// The right's lease had expired: nothing was written; the right is expired afterwards.
    Expired,
}

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    /// Creates the initial state `k0 = (M0, [], 0)` in an empty store (engine.md §12).
    pub fn init(store: &S, scheduler: &P, clock: &C, m0: &InitialConfig) -> Result<(), EngineError> {
        let state = validate(m0)?;
        store
            .write(|tx| {
                if tx.meta()?.is_some() {
                    return Err(EngineError::InvalidInitialConfig("the store is already initialized".into()));
                }
                let now = clock.now_ms();
                let mut meta = Meta {
                    format: FORMAT,
                    generation: 0,
                    journal_length: 0,
                    next_right: 0,
                    next_seq: 0,
                    m0: encode_state(&state),
                    // the rows below are classified by `none`; another classifier reclassifies
                    // them when the Engine opens the store (§7.1)
                    classifier: Classifier::NONE.id.to_string(),
                    horizon: 0,
                    base_digest: Vec::new(),
                    x_floor: 0,
                    input_floor: 0,
                };
                for (cre, data) in &state.executors {
                    tx.put_executor(&new_executor(*cre, data, Classifier::NONE))?;
                }
                for c in state.channels.values() {
                    tx.put_channel(&channel_row(c))?;
                }
                for (alias, k) in &m0.exposure {
                    tx.put_exposure(&Exposure { alias: alias.clone(), cre: Identity::Gen(*k) })?;
                }
                // Every M0 executor is executable (no record) and is offered, in ascending order.
                for cre in state.executors.keys() {
                    emit(
                        scheduler,
                        tx,
                        &mut meta,
                        cre,
                        &OfferEvent::Offerable { cause: OfferCause::Created },
                        now,
                    )?;
                }
                tx.put_meta(&meta)?;
                Ok(())
            })
            .map_err(EngineError::from)
    }

    /// Opens an initialized store of this format (engine.md §11) with the default configuration.
    pub fn open(store: S, clock: C, notifier: N, scheduler: P) -> Result<Self, EngineError> {
        Self::open_with(store, clock, notifier, scheduler, EngineConfig::default())
    }

    /// Opens an initialized store of this format (engine.md §11). Nothing is rebuilt.
    pub fn open_with(
        store: S,
        clock: C,
        notifier: N,
        scheduler: P,
        config: EngineConfig,
    ) -> Result<Self, EngineError> {
        let meta = store.read(|tx| Ok::<_, EngineError>(tx.meta()?))?;
        match meta {
            None => Err(EngineError::Corrupt("the store is not initialized".into())),
            Some(meta) if meta.format != FORMAT => {
                Err(EngineError::Corrupt(format!("store format {}; this Engine reads {FORMAT}", meta.format)))
            }
            Some(meta) => {
                if meta.classifier != config.classifier.id {
                    reclassify(&store, config.classifier)?;
                }
                Ok(Self {
                    store,
                    clock,
                    notifier,
                    scheduler,
                    config,
                    checkpoint_failures: std::sync::atomic::AtomicU64::new(0),
                })
            }
        }
    }

    pub fn store(&self) -> &S {
        &self.store
    }

    fn write<T>(&self, f: impl FnMut(&mut S::Write<'_>) -> Result<T, EngineError>) -> Result<T, EngineError> {
        self.store.write(f).map_err(EngineError::from)
    }

    fn read<T>(&self, f: impl FnMut(&S::Read<'_>) -> Result<T, EngineError>) -> Result<T, EngineError> {
        self.store.read(f).map_err(EngineError::from)
    }

    // ---- DEM transitions (§3) -----------------------------------------------------------------

    /// D6 acquire (§3.1): named, or offered through the Scheduler (`Ok(None)`: no candidate).
    pub fn acquire(&self, r: &AcquireRequest) -> Result<Option<Activation>, EngineError> {
        self.acquire_as(None, r)
    }

    /// [`Engine::acquire`] under the Worker credential `credential` (§18; `None`: the global
    /// token): refused as `CredentialDisabled` unless it is enabled, checked in the acquire's transaction;
    /// the right records it.
    pub fn acquire_as(
        &self,
        credential: Option<&str>,
        r: &AcquireRequest,
    ) -> Result<Option<Activation>, EngineError> {
        self.write(|tx| {
            authorized(tx, credential)?;
            let now = self.clock.now_ms();
            let mut meta = meta(tx)?;
            let cre = match r.executor {
                Some(cre) => cre,
                None => {
                    tx.clear_due_delays(now)?;
                    match self.select(tx, now, r.classes.as_deref())? {
                        Some(cre) => cre,
                        None => return Ok(None),
                    }
                }
            };
            // Premises 1–3, in order; an offered candidate meets them by construction.
            let row = tx.executor(&cre)?.ok_or(EngineError::NotLive)?;
            if tx.right(&cre)?.is_some() {
                return Err(EngineError::RightHeld);
            }
            if !row.executable {
                return Err(EngineError::NotExecutable);
            }
            let x = next(&mut meta.next_right)?;
            let view = observe(tx, &cre)?.ok_or(EngineError::NotLive)?;
            if r.classes.is_some() {
                check_class(&meta, self.config.classifier, &row, &view.data)?;
            }
            let observed_at = meta.journal_length;
            let lease_expires = r.lease_ms.map(|ms| lease_end(now, ms));
            tx.put_right(&RightRow {
                cre,
                worker: r.worker.clone(),
                x,
                n: 0,
                view: view.encode(),
                observed_at,
                lease_expires,
                credential: credential.map(str::to_string),
            })?;
            emit(&self.scheduler, tx, &mut meta, &cre, &OfferEvent::Acquired, now)?;
            tx.put_meta(&meta)?;
            Ok(Some(Activation { executor: cre, x, n: 0, view, observed_at, lease_expires }))
        })
    }

    /// The Scheduler's choice among the first `page_size` candidates.
    fn select<W: WriteTx + ?Sized>(
        &self,
        tx: &W,
        now: u64,
        classes: Option<&[String]>,
    ) -> Result<Option<Cre>, EngineError> {
        let page = self.scheduler.page_size(tx.exposed_count()?);
        let generation = meta(tx)?.generation;
        let rows = tx.offer_candidates(now, page, classes)?;
        let mut listed = Vec::with_capacity(rows.len());
        for row in &rows {
            let pending = tx.pending_input_count(&row.cre, generation)?;
            listed.push((offer_meta(row)?, tx.exposure_of(&row.cre)?.is_some(), pending));
        }
        let candidates: Vec<Candidate<'_>> = rows
            .iter()
            .zip(&listed)
            .map(|(row, (meta, exposed, pending_inputs))| Candidate {
                executor: &row.cre,
                meta,
                exposed: *exposed,
                pending_inputs: *pending_inputs,
                touched: row.touched,
                last_acquired: row.last_acquired,
            })
            .collect();
        Ok(self.scheduler.select(&candidates, now).and_then(|i| rows.get(i)).map(|row| row.cre))
    }

    /// D6 commit (§3.2), or the empty commit (§3.3) for `steps = []`.
    pub fn commit(&self, r: &CommitRequest) -> Result<CommitResult, EngineError> {
        self.commit_as(None, r)
    }

    /// [`Engine::commit`] under the Worker credential `credential` (§18): the request's credential
    /// is checked enabled in the commit's transaction, first, and the right must have been
    /// acquired under it; a disable serialized before it refuses it (`CredentialDisabled`), one
    /// after it finds the commit applied (and revokes the right after it).
    pub fn commit_as(
        &self,
        credential: Option<&str>,
        r: &CommitRequest,
    ) -> Result<CommitResult, EngineError> {
        // Legality (§3.3) depends only on the right's view, `n` and the steps: checked before the
        // write transaction, outside the serialized section (§10), on the right as read now. The
        // transaction uses the result only for the same `(x, n, view)`, after the same premises
        // in the same order; otherwise it checks again. The answer is the one a check inside
        // would give.
        let prepared = if r.steps.is_empty() {
            None
        } else {
            self.read(|tx| Ok(tx.right(&r.executor)?))
                .ok()
                .flatten()
                .filter(|right| right.worker == r.worker && right.x == r.x && right.n == r.n)
                .and_then(|right| {
                    let view: View = decode(&right.view, "view").ok()?;
                    Some((right.view, check(&view, r.n, &r.steps)))
                })
        };
        let committed = self.write(|tx| {
            authorized(tx, credential)?;
            let now = self.clock.now_ms();
            let right = held(tx, &r.executor, &r.worker, r.x)?;
            authorized_right(credential, &right)?;
            if right.n != r.n {
                return Err(EngineError::StaleRight);
            }
            if expired(&right, now) {
                end_expired(&self.scheduler, tx, &r.executor, now)?;
                return Ok(Committed::Expired);
            }
            let mut meta = meta(tx)?;
            let view: View = decode(&right.view, "view")?;
            let (actor, index, generation) = (r.executor, meta.journal_length + 1, meta.generation);
            let receipt = Receipt { x: r.x, n: r.n, index, generation };

            if r.steps.is_empty() {
                // §3.3: record (a, (), V) with V the right's view; the right advances, view kept.
                let decl = view.encode();
                tx.append_record(&RecordRow {
                    index,
                    generation,
                    actor,
                    steps: encode_steps(&[]),
                    decl: Some(decl.clone()),
                })?;
                tx.put_right(&RightRow { n: r.n + 1, ..right })?;
                let row = tx.executor(&actor)?.ok_or_else(|| corrupt("a right of a dead executor"))?;
                let ctx = observe(tx, &actor)?.ok_or_else(|| corrupt("a right of a dead executor"))?;
                let executable = ctx.encode() != decl;
                tx.put_executor(&ExecutorRow { decl: Some(decl), executable, ..row })?;
                tx.put_receipt(&receipt)?;
                meta.journal_length = index;
                tx.put_meta(&meta)?;
                let due = self.checkpoint_due(tx, index)?;
                return Ok(Committed::Done(
                    CommitResult {
                        record: index,
                        generation,
                        next: Some((r.n + 1, view)),
                        inputs_ignored: r.inputs.clone(),
                    },
                    due,
                ));
            }

            let local = match &prepared {
                Some((bytes, checked)) if *bytes == right.view => checked.clone(),
                _ => check(&view, r.n, &r.steps),
            };
            let local = local.map_err(|refused| match refused {
                Refused::Illegal(illegal) => EngineError::IllegalStep(illegal),
                Refused::Limit(limit) => EngineError::LimitExceeded(limit),
            })?;
            let at = Position { actor, x: r.x, n: r.n, generation, record: index };
            let realized =
                realize(&mut StoreResources(&mut *tx, self.config.classifier), at, &view, &r.steps).map_err(
                    |e| match e {
                        RealizationError::Failed { step, check } => {
                            EngineError::RealizationFailed { step, check }
                        }
                        // A legal execution whose effect on the actual state cannot be represented: a
                        // write to an end whose dual is outside the view, onto what was written
                        // before the observation (engine.md §4).
                        RealizationError::CountLimit { step } => {
                            EngineError::LimitExceeded(LimitExceeded { index: step, limit: Limit::Count })
                        }
                        RealizationError::Resources(fault) => fault.into(),
                    },
                )?;
            tx.append_record(&RecordRow {
                index,
                generation,
                actor,
                steps: encode_steps(&realized.steps),
                decl: None,
            })?;
            meta.journal_length = index;

            let next = match local {
                None => {
                    tx.delete_right(&actor)?;
                    None
                }
                Some(local) => {
                    let updated = updated_view(&local, &realized.rho);
                    tx.put_right(&RightRow { n: r.n + 1, view: updated.encode(), ..right })?;
                    Some((r.n + 1, updated))
                }
            };

            // Executable (§6.2, E-X1) and offer events (§7).
            if !realized.ended {
                let row = tx.executor(&actor)?.ok_or_else(|| corrupt("the actor vanished"))?;
                tx.put_executor(&ExecutorRow { decl: None, executable: true, ..row })?;
            }
            for child in &realized.children {
                emit(
                    &self.scheduler,
                    tx,
                    &mut meta,
                    child,
                    &OfferEvent::Offerable { cause: OfferCause::Created },
                    now,
                )?;
            }
            for b in &realized.touched {
                let Some(row) = tx.executor(b)? else { continue };
                let mut became = false;
                if let Some(decl) = &row.decl {
                    let ctx = observe(tx, b)?.ok_or_else(|| corrupt("a touched executor vanished"))?;
                    let executable = ctx.encode() != *decl;
                    became = executable && !row.executable;
                    tx.put_executor(&ExecutorRow { executable, ..row })?;
                }
                emit(&self.scheduler, tx, &mut meta, b, &OfferEvent::Touched, now)?;
                if became && tx.right(b)?.is_none() {
                    let event = OfferEvent::Offerable { cause: OfferCause::BecameExecutable };
                    emit(&self.scheduler, tx, &mut meta, b, &event, now)?;
                }
            }

            tx.put_receipt(&receipt)?;
            let mut inputs_ignored = Vec::new();
            let mut listed = BTreeSet::new();
            for id in &r.inputs {
                if !listed.insert(*id) {
                    continue; // listed twice: taken once, by its first listing
                }
                match tx.input(*id)? {
                    Some(mut input)
                        if input.cre == actor
                            && input.taken.is_none()
                            && input.fence.is_none_or(|g| g == generation) =>
                    {
                        input.taken = Some((index, generation));
                        tx.put_input(&input)?;
                    }
                    _ => inputs_ignored.push(*id),
                }
            }
            tx.put_meta(&meta)?;
            let due = self.checkpoint_due(tx, index)?;
            Ok(Committed::Done(CommitResult { record: index, generation, next, inputs_ignored }, due))
        })?;
        match committed {
            Committed::Done(result, due) => {
                self.notifier.notify(Notice::Offerable);
                if due {
                    // Derived data in its own transaction (§9): the commit is applied whatever
                    // happens here. A checkpoint that fails for want of the store is due again
                    // after the next commit and is counted; `Corrupt` stops the Engine (store.md
                    // §3), so it is reported, with the commit's record.
                    match self.checkpoint() {
                        Ok(()) => {}
                        Err(EngineError::StoreUnavailable(_) | EngineError::OutcomeUnknown(_)) => {}
                        Err(e) => {
                            return Err(EngineError::Corrupt(format!(
                                "record {} applied; its checkpoint failed: {e:?}",
                                result.record
                            )));
                        }
                    }
                }
                Ok(result)
            }
            Committed::Expired => {
                self.notifier.notify(Notice::Offerable);
                Err(EngineError::StaleRight)
            }
        }
    }

    /// D6 release (§3.4). `retry_after_ms` is a hint to the Scheduler only.
    pub fn release(&self, r: &ReleaseRequest) -> Result<(), EngineError> {
        self.release_as(None, r)
    }

    /// [`Engine::release`] under the Worker credential `credential` (§18).
    pub fn release_as(&self, credential: Option<&str>, r: &ReleaseRequest) -> Result<(), EngineError> {
        self.write(|tx| {
            authorized(tx, credential)?;
            let now = self.clock.now_ms();
            let right = held(tx, &r.executor, &r.worker, r.x)?;
            authorized_right(credential, &right)?;
            let mut meta = meta(tx)?;
            tx.delete_right(&r.executor)?;
            let cause = OfferCause::Released { retry_after_ms: r.retry_after_ms };
            offerable(&self.scheduler, tx, &mut meta, &r.executor, cause, now)?;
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
            tx.delete_right(executor)?;
            offerable(&self.scheduler, tx, &mut meta, executor, OfferCause::Revoked, now)?;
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
                Some(right) if right.x == x && expired(&right, now) => {}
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

    /// Renews the listed rights held by `worker` with unexpired leases (§3.5); physical only.
    pub fn heartbeat(&self, r: &HeartbeatRequest) -> Result<HeartbeatResult, EngineError> {
        self.heartbeat_as(None, r)
    }

    /// [`Engine::heartbeat`] under the Worker credential `credential` (§18): it is checked enabled
    /// in the renewal's transaction, and every listed right held must have been acquired under it.
    pub fn heartbeat_as(
        &self,
        credential: Option<&str>,
        r: &HeartbeatRequest,
    ) -> Result<HeartbeatResult, EngineError> {
        let (result, expired_any) = self.write(|tx| {
            authorized(tx, credential)?;
            let now = self.clock.now_ms();
            let mut result = HeartbeatResult::default();
            let mut expired_any = false;
            for (cre, x) in &r.rights {
                match tx.right(cre)? {
                    Some(right) if right.worker == r.worker && right.x == *x => {
                        authorized_right(credential, &right)?;
                        if expired(&right, now) {
                            end_expired(&self.scheduler, tx, cre, now)?;
                            expired_any = true;
                            result.ended.push((*cre, *x));
                        } else if right.lease_expires.is_some() {
                            let lease_expires = Some(lease_end(now, r.lease_ms));
                            tx.put_right(&RightRow { lease_expires, ..right })?;
                            result.held.push((*cre, *x, lease_expires));
                        } else {
                            result.held.push((*cre, *x, None));
                        }
                    }
                    _ => result.ended.push((*cre, *x)),
                }
            }
            Ok((result, expired_any))
        })?;
        if expired_any {
            self.notifier.notify(Notice::Offerable);
        }
        Ok(result)
    }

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
                let executable = executable_by_definition(&state, cre, decl.as_ref());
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
                emit(
                    &self.scheduler,
                    tx,
                    &mut meta,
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

    // ---- receipts and recovery (§8, §11) --------------------------------------------------------

    /// The outcome of commit `(x, n)`, in one read transaction (§8).
    pub fn outcome(&self, x: u64, n: u64) -> Result<Outcome, EngineError> {
        self.outcome_as(None, x, n)
    }

    /// [`Engine::outcome`] for the Worker credential `credential`, checked enabled in the same read
    /// transaction (§18).
    pub fn outcome_as(&self, credential: Option<&str>, x: u64, n: u64) -> Result<Outcome, EngineError> {
        self.read(|tx| {
            authorized(tx, credential)?;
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

    /// The rights a Worker holds (§11: finding an acquired right whose response was lost).
    /// The offer class of a live executor (engine.md §7.1): physical metadata, `None` without a
    /// classifier. Read by the server to check a Worker credential's scope (api.md §2.1).
    pub fn offer_class(&self, executor: &Cre) -> Result<Option<String>, EngineError> {
        self.read(|tx| {
            let row = tx.executor(executor)?.ok_or(EngineError::NotLive)?;
            check_class(&meta(tx)?, self.config.classifier, &row, &decode(&row.data, "data")?)?;
            Ok(row.class)
        })
    }

    pub fn rights_of(&self, worker: &str) -> Result<Vec<RightSummary>, EngineError> {
        self.rights_of_as(None, worker)
    }

    /// [`Engine::rights_of`] for the Worker credential `credential`, checked enabled in the same
    /// read transaction (§18).
    pub fn rights_of_as(
        &self,
        credential: Option<&str>,
        worker: &str,
    ) -> Result<Vec<RightSummary>, EngineError> {
        self.read(|tx| {
            authorized(tx, credential)?;
            Ok(tx.rights_of_worker(worker)?.into_iter().map(summary).collect())
        })
    }

    /// Every right, for operators.
    pub fn rights(&self) -> Result<Vec<RightSummary>, EngineError> {
        self.read(|tx| Ok(tx.all_rights()?.into_iter().map(summary).collect()))
    }

    // ---- Worker credentials (§18) ---------------------------------------------------------------

    /// Adds an enabled Worker credential, in one write transaction. A name is used once, ever: a
    /// name that exists, enabled or disabled, with another token digest or classes, and a token
    /// digest another credential has, are `CredentialExists`; the same request again answers the
    /// existing credential (`created: false`), whatever its state. `classes` is a set: sorted, and
    /// repeats dropped.
    pub fn add_credential(
        &self,
        name: &str,
        token_sha256: &[u8],
        classes: Option<&[String]>,
    ) -> Result<CredentialAdded, EngineError> {
        check_credential(name, token_sha256, classes)?;
        let classes =
            classes.map(|c| c.iter().cloned().collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>());
        self.write(|tx| {
            if let Some(existing) = tx.credential(name)? {
                if existing.token_sha256 == token_sha256 && existing.classes == classes {
                    let credential = credential(tx, existing)?;
                    return Ok(CredentialAdded { credential, created: false });
                }
                return Err(EngineError::CredentialExists);
            }
            if tx.credential_by_token(token_sha256)?.is_some() {
                return Err(EngineError::CredentialExists);
            }
            let row = CredentialRow {
                name: name.to_string(),
                token_sha256: token_sha256.to_vec(),
                classes: classes.clone(),
                added: self.clock.now_ms(),
                disabled: None,
            };
            tx.put_credential(&row)?;
            Ok(CredentialAdded { credential: credential(tx, row)?, created: true })
        })
    }

    /// Disables a Worker credential, permanently: in one write transaction it is marked disabled
    /// and every right acquired under it is revoked (D6 revoke), so a commit under one of them is
    /// either serialized before (applied) or after (refused). A repeat changes nothing.
    pub fn disable_credential(&self, name: &str) -> Result<CredentialDisabled, EngineError> {
        let disabled = self.write(|tx| {
            let mut row = tx.credential(name)?.ok_or(EngineError::UnknownCredential)?;
            if row.disabled.is_some() {
                return Ok(CredentialDisabled { credential: credential(tx, row)?, revoked: Vec::new() });
            }
            let now = self.clock.now_ms();
            row.disabled = Some(now);
            tx.put_credential(&row)?;
            let rights = tx.rights_of_credential(name)?;
            let mut revoked = Vec::with_capacity(rights.len());
            if !rights.is_empty() {
                let mut meta = meta(tx)?;
                for right in rights {
                    tx.delete_right(&right.cre)?;
                    offerable(&self.scheduler, tx, &mut meta, &right.cre, OfferCause::Revoked, now)?;
                    revoked.push((right.cre, right.x));
                }
                tx.put_meta(&meta)?;
            }
            Ok(CredentialDisabled { credential: credential(tx, row)?, revoked })
        })?;
        if !disabled.revoked.is_empty() {
            self.notifier.notify(Notice::Offerable);
        }
        Ok(disabled)
    }

    /// The recovery step after the store was replaced by a backup (§18): every enabled credential
    /// is disabled and its rights revoked, in one write transaction, so no credential disabled after
    /// the backup is enabled again. Credentials are then added afresh, under new names and tokens.
    pub fn disable_all_credentials(&self) -> Result<CredentialsDisabled, EngineError> {
        let done = self.write(|tx| {
            let now = self.clock.now_ms();
            let mut done = CredentialsDisabled::default();
            let mut meta = meta(tx)?;
            for mut row in tx.credentials()? {
                if row.disabled.is_some() {
                    continue;
                }
                row.disabled = Some(now);
                tx.put_credential(&row)?;
                for right in tx.rights_of_credential(&row.name)? {
                    tx.delete_right(&right.cre)?;
                    offerable(&self.scheduler, tx, &mut meta, &right.cre, OfferCause::Revoked, now)?;
                    done.revoked.push((right.cre, right.x));
                }
                done.disabled.push(row.name);
            }
            tx.put_meta(&meta)?;
            Ok(done)
        })?;
        if !done.revoked.is_empty() {
            self.notifier.notify(Notice::Offerable);
        }
        Ok(done)
    }

    /// Every Worker credential, ascending by name, with the rights held under it, in one read
    /// transaction.
    pub fn credentials(&self) -> Result<Vec<Credential>, EngineError> {
        self.read(|tx| tx.credentials()?.into_iter().map(|row| credential(tx, row)).collect())
    }

    /// The credential whose token has this SHA-256 digest, if any (enabled or disabled).
    pub fn credential_for_token(&self, token_sha256: &[u8]) -> Result<Option<CredentialRow>, EngineError> {
        self.read(|tx| Ok(tx.credential_by_token(token_sha256)?))
    }

    // ---- external boundary (§13) ----------------------------------------------------------------

    /// Binds `alias` to a live executor, or unbinds it (`None`). One alias per executor.
    pub fn set_exposure(&self, alias: &str, executor: Option<&Cre>) -> Result<(), EngineError> {
        self.write(|tx| {
            let Some(cre) = executor else {
                tx.delete_exposure(alias)?;
                return Ok(());
            };
            if tx.executor(cre)?.is_none() {
                return Err(EngineError::NotLive);
            }
            if tx.exposure_of(cre)?.is_some_and(|e| e.alias != alias) {
                return Err(EngineError::AliasInUse);
            }
            tx.put_exposure(&Exposure { alias: alias.into(), cre: *cre })?;
            Ok(())
        })
    }

    /// The exposure credential's binding (api.md §4): `alias` to `executor`, only by the
    /// holder of `executor`'s current right `(worker, x)`, and only if the alias is unbound or
    /// already bound to `executor` (no rebinding, no unbinding). One alias per executor.
    pub fn claim_exposure(
        &self,
        alias: &str,
        executor: &Cre,
        worker: &str,
        x: u64,
    ) -> Result<(), EngineError> {
        self.write(|tx| {
            held(tx, executor, worker, x)?;
            if tx.executor(executor)?.is_none() {
                return Err(EngineError::NotLive);
            }
            if tx.exposure(alias)?.is_some_and(|e| e.cre != *executor)
                || tx.exposure_of(executor)?.is_some_and(|e| e.alias != alias)
            {
                return Err(EngineError::AliasInUse);
            }
            tx.put_exposure(&Exposure { alias: alias.into(), cre: *executor })?;
            Ok(())
        })
    }

    /// Stores an input for the executor exposed as `alias` (engine.md §13). With
    /// `expected_generation` the input is fenced: refused with `GenerationChanged`, nothing stored,
    /// if that is not the current generation in this transaction; and offered and taken only while
    /// it stays current, so a restore leaves it `fenced`, never taken.
    pub fn submit_input(
        &self,
        alias: &str,
        body: &[u8],
        expected_generation: Option<u64>,
    ) -> Result<u64, EngineError> {
        let (id, cre) = self.write(|tx| {
            let now = self.clock.now_ms();
            let mut meta = meta(tx)?;
            if let Some(expected) = expected_generation {
                if expected != meta.generation {
                    return Err(EngineError::GenerationChanged { generation: meta.generation });
                }
            }
            let cre = tx.exposure(alias)?.ok_or(EngineError::UnknownAlias)?.cre;
            let input = NewInput {
                alias: alias.into(),
                cre,
                body: body.to_vec(),
                submitted: now,
                fence: expected_generation,
            };
            let id = tx.insert_input(&input)?;
            emit(&self.scheduler, tx, &mut meta, &cre, &OfferEvent::InputPending, now)?;
            tx.put_meta(&meta)?;
            Ok((id, cre))
        })?;
        self.notifier.notify(Notice::InputPending { executor: cre });
        self.notifier.notify(Notice::Offerable);
        Ok(id)
    }

    /// The pending inputs of an executor, oldest first, for the holder of its right.
    /// The lease rule of §3.5 applies: on an expired lease nothing is read; a write transaction
    /// checks again and, if it is still expired, ends the right and answers `stale_right`.
    pub fn pending_inputs(&self, executor: &Cre, worker: &str, x: u64) -> Result<Vec<Input>, EngineError> {
        self.pending_inputs_as(None, executor, worker, x)
    }

    /// [`Engine::pending_inputs`] under the Worker credential `credential`: it is checked enabled
    /// in the read's transaction, and the right must have been acquired under it (§18).
    pub fn pending_inputs_as(
        &self,
        credential: Option<&str>,
        executor: &Cre,
        worker: &str,
        x: u64,
    ) -> Result<Vec<Input>, EngineError> {
        let inputs = self.read(|tx| {
            authorized(tx, credential)?;
            let right = held(tx, executor, worker, x)?;
            authorized_right(credential, &right)?;
            if expired(&right, self.clock.now_ms()) {
                return Ok(None);
            }
            let inputs = tx.pending_inputs(executor, meta(tx)?.generation)?;
            Ok(Some(
                inputs
                    .into_iter()
                    .map(|i| Input { id: i.id, body: i.body, submitted: i.submitted })
                    .collect(),
            ))
        })?;
        match inputs {
            Some(inputs) => Ok(inputs),
            // Expired when read: refused and ended in one write transaction, which checks again.
            None => self.pending_inputs_expired(credential, executor, worker, x),
        }
    }

    fn pending_inputs_expired(
        &self,
        credential: Option<&str>,
        executor: &Cre,
        worker: &str,
        x: u64,
    ) -> Result<Vec<Input>, EngineError> {
        let inputs = self.write(|tx| {
            authorized(tx, credential)?;
            let now = self.clock.now_ms();
            let right = held(tx, executor, worker, x)?;
            authorized_right(credential, &right)?;
            if expired(&right, now) {
                end_expired(&self.scheduler, tx, executor, now)?;
                return Ok(None);
            }
            let inputs = tx.pending_inputs(executor, meta(tx)?.generation)?;
            Ok(Some(
                inputs
                    .into_iter()
                    .map(|i| Input { id: i.id, body: i.body, submitted: i.submitted })
                    .collect(),
            ))
        })?;
        match inputs {
            Some(inputs) => Ok(inputs),
            None => {
                self.notifier.notify(Notice::Offerable);
                Err(EngineError::StaleRight)
            }
        }
    }

    pub fn input_status(&self, alias: &str, id: u64) -> Result<InputStatus, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let Some(input) = tx.input(id)? else {
                // reclaimed by a forget, or never issued
                return if id < meta.input_floor {
                    Ok(InputStatus::BeyondRetention { horizon: meta.horizon })
                } else {
                    Err(EngineError::UnknownInput)
                };
            };
            if input.alias != alias {
                return Err(EngineError::UnknownInput);
            }
            let Some((record, generation)) = input.taken else {
                return Ok(match input.fence {
                    Some(fence) if fence != meta.generation => InputStatus::Fenced { generation: fence },
                    _ => InputStatus::Pending,
                });
            };
            if record <= meta.horizon {
                return Ok(InputStatus::BeyondRetention { horizon: meta.horizon });
            }
            let present = tx.records(record, record)?.first().is_some_and(|r| r.generation == generation);
            Ok(if present {
                InputStatus::Committed { record, generation }
            } else {
                InputStatus::RolledBack { record, generation }
            })
        })
    }

    /// Records an output of an executor for the holder of its right; keeps the first per key.
    /// The lease rule of §3.5 applies: on an expired lease the right is ended in the same
    /// transaction and nothing else is written; the result is `stale_right`.
    pub fn post_output(&self, r: &OutputRequest) -> Result<bool, EngineError> {
        self.post_output_as(None, r)
    }

    /// [`Engine::post_output`] under the Worker credential `credential` (§18).
    pub fn post_output_as(&self, credential: Option<&str>, r: &OutputRequest) -> Result<bool, EngineError> {
        let stored = self.write(|tx| {
            authorized(tx, credential)?;
            let now = self.clock.now_ms();
            let right = held(tx, &r.executor, &r.worker, r.x)?;
            authorized_right(credential, &right)?;
            if expired(&right, now) {
                end_expired(&self.scheduler, tx, &r.executor, now)?;
                return Ok(None);
            }
            let output = NewOutput { cre: r.executor, key: r.key.clone(), body: r.body.clone(), posted: now };
            Ok(Some(tx.insert_output_if_absent(&output)?))
        })?;
        match stored {
            Some(stored) => Ok(stored),
            None => {
                self.notifier.notify(Notice::Offerable);
                Err(EngineError::StaleRight)
            }
        }
    }

    pub fn outputs(&self, alias: &str, after: u64, limit: u32) -> Result<Vec<Output>, EngineError> {
        self.read(|tx| {
            let cre = tx.exposure(alias)?.ok_or(EngineError::UnknownAlias)?.cre;
            let outputs = tx.outputs(&cre, after, limit)?;
            Ok(outputs
                .into_iter()
                .map(|o| Output { seq: o.seq, key: o.key, body: o.body, posted: o.posted })
                .collect())
        })
    }

    /// The reader of an exposed executor's outputs acknowledges those with `seq ≤ through`: their
    /// bodies are deleted and they are listed no more (§13). Returns how many were newly
    /// acknowledged.
    pub fn ack_outputs(&self, alias: &str, through: u64) -> Result<u64, EngineError> {
        self.write(|tx| {
            let cre = tx.exposure(alias)?.ok_or(EngineError::UnknownAlias)?.cre;
            Ok(tx.ack_outputs_through(&cre, through)?)
        })
    }

    /// The committed data of the executor an alias is bound to, with the generation and the
    /// journal length, in one read transaction: K4 egress by observing committed data (CEM K4).
    /// `None` when the executor has ended. A read: no transition, no effect on executability.
    pub fn exposed_data(&self, alias: &str) -> Result<ExposedData, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let cre = tx.exposure(alias)?.ok_or(EngineError::UnknownAlias)?.cre;
            let data = match tx.executor(&cre)? {
                Some(row) => Some(decode(&row.data, "data")?),
                None => None,
            };
            Ok(ExposedData { generation: meta.generation, journal_length: meta.journal_length, data })
        })
    }

    // ---- inspection (read transactions; never an observation for programs, D-O) ----------------

    /// The logical snapshot (§14).
    pub fn snapshot(&self) -> Result<LogicalSnapshot, EngineError> {
        Ok(self.snapshot_within(u64::MAX)?.expect("no journal is longer than u64::MAX bytes"))
    }

    /// The logical snapshot (§14) when its journal is at most `budget` bytes (`RecordRow::bytes`);
    /// `None` when it is longer, after reading at most `budget` bytes plus one record.
    pub fn snapshot_within(&self, budget: u64) -> Result<Option<LogicalSnapshot>, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let rows = tx.records_within(meta.horizon + 1, meta.journal_length, budget.saturating_add(1))?;
            if rows.iter().map(RecordRow::bytes).sum::<u64>() > budget {
                return Ok(None);
            }
            let journal = rows.iter().map(record).collect::<Result<_, _>>()?;
            let state = state(tx)?;
            Ok(Some(LogicalSnapshot {
                generation: meta.generation,
                journal,
                executors: state.executors,
                channels: state.channels,
                rights: state.rights.into_iter().map(|(r, _)| r).collect(),
                issued: meta.next_right,
                executable: state.executable,
                horizon: meta.horizon,
            }))
        })
    }

    /// The current state without the journal, with each right's lease, in one read transaction:
    /// what the admin listings show (`api.md` §5). Its cost does not grow with the journal.
    pub fn inspect(&self) -> Result<Inspection, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let state = state(tx)?;
            Ok(Inspection {
                generation: meta.generation,
                journal_length: meta.journal_length,
                executors: state.executors,
                channels: state.channels,
                rights: state.rights,
                right_credentials: state.credentials,
                executable: state.executable,
            })
        })
    }

    /// Every exposure, ascending by alias, with the generation, in one read transaction (§13). An
    /// alias may name an executor that is no longer live (`term`); it stays bound.
    pub fn exposures(&self) -> Result<ExposureListing, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let exposures = tx.exposures()?.into_iter().map(|e| (e.alias, e.cre)).collect();
            Ok(ExposureListing { generation: meta.generation, exposures })
        })
    }

    /// The executors and channels after the journal prefix `J≤prefix`, replayed as restore does
    /// (§3.6 step 2: from the latest checkpoint at or before it, or from `M0`), in one read
    /// transaction. Nothing is written. `BadPrefix` if `prefix` exceeds the journal length.
    pub fn state_at(&self, prefix: u64) -> Result<StateAtPrefix, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            if prefix > meta.journal_length {
                return Err(EngineError::BadPrefix);
            }
            if prefix < meta.horizon {
                return Err(EngineError::BeyondRetention { horizon: meta.horizon });
            }
            let (state, _) = rebuild(tx, &meta, prefix)?;
            let channels = state
                .channels
                .into_values()
                .map(|c| SnapshotChannel {
                    name: c.name,
                    identity: c.identity,
                    plus: (c.plus.owner, c.plus.h),
                    minus: (c.minus.owner, c.minus.h),
                })
                .collect();
            Ok(StateAtPrefix {
                generation: meta.generation,
                journal_length: meta.journal_length,
                prefix,
                executors: state.executors.into_iter().collect(),
                channels,
            })
        })
    }

    /// The generation, the journal length and records `from ..` (at most `limit`), in one read
    /// transaction.
    pub fn journal_page(&self, from: u64, limit: u32) -> Result<JournalPage, EngineError> {
        self.read(|tx| {
            let m = meta(tx)?;
            kept(&m, from)?;
            let records = records_from(tx, from, limit)?;
            Ok(JournalPage { generation: m.generation, journal_length: m.journal_length, records })
        })
    }

    /// The current generation and journal length (inspection).
    pub fn position(&self) -> Result<(u64, u64), EngineError> {
        self.read(|tx| {
            let m = meta(tx)?;
            Ok((m.generation, m.journal_length))
        })
    }

    /// Records `from ..` (1-based), at most `limit`.
    pub fn journal(&self, from: u64, limit: u32) -> Result<Vec<(u64, Record)>, EngineError> {
        self.read(|tx| {
            kept(&meta(tx)?, from)?;
            records_from(tx, from, limit)
        })
    }

    /// `Executable_EM`: every executable executor, with or without a right.
    pub fn executable(&self) -> Result<Vec<Cre>, EngineError> {
        self.read(|tx| Ok(tx.executable_executors()?))
    }

    /// Whether the journal, now `index` records long, has grown by the configured interval since
    /// the last checkpoint (§9).
    fn checkpoint_due<T: ReadTx + ?Sized>(&self, tx: &T, index: u64) -> Result<bool, EngineError> {
        let interval = self.config.checkpoint_interval_records;
        if interval == 0 {
            return Ok(false);
        }
        let last = tx.checkpoint_at_or_before(index)?.map_or(0, |c| c.index);
        Ok(index - last >= interval)
    }

    /// Writes a checkpoint of the materialized state at the current journal length (§9). Nothing
    /// is written at length 0 (`M0` serves) or if one exists there. The state is read in a read
    /// transaction and encoded outside any transaction; a short write transaction installs it
    /// only if the journal it was read from is still there (same generation, not truncated
    /// below it): commits never wait for the encoding (history-lifecycle.md §3).
    pub fn checkpoint(&self) -> Result<(), EngineError> {
        use std::sync::atomic::Ordering;
        let written = self.write_checkpoint();
        match &written {
            Ok(()) => self.checkpoint_failures.store(0, Ordering::Relaxed),
            Err(_) => {
                self.checkpoint_failures.fetch_add(1, Ordering::Relaxed);
            }
        }
        written
    }

    /// Checkpoints that failed since the last one written; nonzero means each commit that makes
    /// one due pays for another attempt (§9).
    pub fn checkpoint_failures(&self) -> u64 {
        self.checkpoint_failures.load(std::sync::atomic::Ordering::Relaxed)
    }

    fn write_checkpoint(&self) -> Result<(), EngineError> {
        let read = self.read(|tx| {
            let meta = meta(tx)?;
            let index = meta.journal_length;
            if index == 0 || tx.checkpoint_at_or_before(index)?.is_some_and(|c| c.index == index) {
                return Ok(None);
            }
            let mut state = MemoryResources::default();
            let mut decls = BTreeMap::new();
            for row in tx.all_executors()? {
                state.executors.insert(row.cre, decode(&row.data, "data")?);
                if let Some(decl) = &row.decl {
                    decls.insert(row.cre, decode::<Context>(decl, "decl")?);
                }
            }
            for row in tx.all_channels()? {
                let c = channel(&row)?;
                state.channels.insert(c.name, c);
            }
            Ok(Some((meta.generation, index, state, decls)))
        })?;
        let Some((generation, index, state, decls)) = read else { return Ok(()) };
        let row = CheckpointRow { index, state: encode_checkpoint(index, &state, &decls) };
        drop((state, decls));
        self.write(|tx| {
            let now = meta(tx)?;
            let present = tx.checkpoint_at_or_before(index)?.is_some_and(|c| c.index == index);
            if now.generation != generation || now.journal_length < index || index < now.horizon || present {
                // restored, truncated or forgotten meanwhile, or written by another: nothing to do
                return Ok(());
            }
            tx.put_checkpoint(&row)?;
            Ok(())
        })
    }

    /// Replays the journal from `M0` and compares the result, `decl` and `executable` with the
    /// materialized state (§11), and every retained checkpoint with the replay at its index (§9);
    /// also the physical invariants every transition keeps.
    pub fn verify(&self) -> Result<(), EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let failed = |what: String| Err(EngineError::VerifyFailed(what));
            // Checkpoints: none beyond the journal, and each equal to the replay at its index.
            let mut checkpoints = BTreeSet::new();
            let mut below = u64::MAX;
            while let Some(c) = tx.checkpoint_at_or_before(below)? {
                if c.index > meta.journal_length || c.index == 0 || c.index < meta.horizon {
                    return failed(format!(
                        "a checkpoint at {} of a journal of {}",
                        c.index, meta.journal_length
                    ));
                }
                below = c.index - 1;
                checkpoints.insert(c.index);
            }
            if meta.horizon > 0 && !tx.records(1, meta.horizon)?.is_empty() {
                return failed(format!("records at or below the horizon {}", meta.horizon));
            }
            let ((state, decls), mismatch) = checked_replay(tx, &meta, meta.journal_length, &checkpoints)?;
            if let Some(index) = mismatch {
                return failed(format!("the checkpoint at {index} differs from the replay"));
            }
            let rows = tx.all_executors()?;
            let materialized: BTreeMap<Cre, _> = rows
                .iter()
                .map(|row| Ok((row.cre, decode(&row.data, "data")?)))
                .collect::<Result<_, StoreFault>>()?;
            if materialized != state.executors {
                return failed(format!(
                    "executors differ from the replay: {materialized:?} vs {:?}",
                    state.executors
                ));
            }
            let channels: BTreeMap<ChannelName, Channel> = tx
                .all_channels()?
                .iter()
                .map(|row| Ok((row.name, channel(row)?)))
                .collect::<Result<_, StoreFault>>()?;
            if channels != state.channels {
                return failed(format!(
                    "channels differ from the replay: {channels:?} vs {:?}",
                    state.channels
                ));
            }
            for row in &rows {
                let decl = decls.get(&row.cre).cloned().flatten();
                if row.decl != decl.as_ref().map(EngineValue::encode) {
                    return failed(format!("decl of {:?} differs from its definition", row.cre));
                }
                if row.executable != executable_by_definition(&state, &row.cre, decl.as_ref()) {
                    return failed(format!("executable of {:?} differs from its definition", row.cre));
                }
                if let Err(EngineError::Corrupt(what)) =
                    check_class(&meta, self.config.classifier, row, &materialized[&row.cre])
                {
                    return failed(what);
                }
                if row.executable && row.offer_key.is_none() {
                    return failed(format!("executable {:?} has no offer key", row.cre));
                }
            }
            if !tx.records(meta.journal_length.saturating_add(1), u64::MAX)?.is_empty() {
                return failed("records beyond journal_length".into());
            }
            let mut later = None;
            each_record(tx, meta.horizon + 1, meta.journal_length, |r| {
                if later.is_none() && r.generation > meta.generation {
                    later = Some(r.index);
                }
                Ok(())
            })?;
            if let Some(index) = later {
                return failed(format!("record {index} of a later generation"));
            }
            for right in tx.all_rights()? {
                // The right's commits so far have receipts; its next one has none.
                let previous = right.n.checked_sub(1).map(|n| tx.receipt(right.x, n)).transpose()?;
                if previous.is_some_and(|r| r.is_none()) || tx.receipt(right.x, right.n)?.is_some() {
                    return failed(format!("receipts of right {} disagree with n = {}", right.x, right.n));
                }
                if !state.executors.contains_key(&right.cre) {
                    return failed(format!("a right of the dead executor {:?}", right.cre));
                }
                if right.x >= meta.next_right || right.observed_at > meta.journal_length {
                    return failed(format!(
                        "right {} of {:?} outside Issued or the journal",
                        right.x, right.cre
                    ));
                }
            }
            Ok(())
        })
    }
}

// ---- helpers ------------------------------------------------------------------------------------

fn corrupt(message: &str) -> EngineError {
    EngineError::Corrupt(message.into())
}

fn meta<T: ReadTx + ?Sized>(tx: &T) -> Result<Meta, EngineError> {
    tx.meta()?.ok_or_else(|| corrupt("the store is not initialized"))
}

/// Takes the next value of a counter, refusing at the bound (§2).
fn next(counter: &mut u64) -> Result<u64, EngineError> {
    if *counter >= COUNTER_BOUND {
        return Err(EngineError::RightsExhausted);
    }
    *counter += 1;
    Ok(*counter - 1)
}

/// The executor's right, if it is `(worker, x)`; else `stale_right`.
fn held<T: ReadTx + ?Sized>(tx: &T, executor: &Cre, worker: &str, x: u64) -> Result<RightRow, EngineError> {
    match tx.right(executor)? {
        Some(right) if right.worker == worker && right.x == x => Ok(right),
        _ => Err(EngineError::StaleRight),
    }
}

/// The Worker credential of a request (§18), checked inside the caller's transaction: `None` (the
/// unrestricted token) or an enabled credential; otherwise `CredentialDisabled`.
fn authorized<T: ReadTx + ?Sized>(tx: &T, credential: Option<&str>) -> Result<(), EngineError> {
    let Some(name) = credential else { return Ok(()) };
    match tx.credential(name)? {
        Some(row) if row.disabled.is_none() => Ok(()),
        _ => Err(EngineError::CredentialDisabled { credential: name.to_string() }),
    }
}

/// Provenance (§18): a held right is used only under the credential it was acquired under, the
/// unrestricted token's rights only with that token. Checked after [`authorized`], so the
/// credential is enabled as well. (A disable revokes the rights under it in its own transaction.)
fn authorized_right(credential: Option<&str>, right: &RightRow) -> Result<(), EngineError> {
    if right.credential.as_deref() == credential { Ok(()) } else { Err(EngineError::OtherCredential) }
}

/// A scoped credential acquires by the executor's stored class (§7.1, §18), so a class that is not
/// its data's is `Corrupt`: never an acquire outside the scope. Classes that another classifier
/// computed are that one's (§7.1: the Engine that opens the store classifies them again).
fn check_class(
    meta: &Meta,
    classifier: Classifier,
    row: &ExecutorRow,
    data: &crate::Payload,
) -> Result<(), EngineError> {
    if meta.classifier == classifier.id && row.class != (classifier.classify)(data) {
        return Err(EngineError::Corrupt(format!("the class of {:?} is not its data's", row.cre)));
    }
    Ok(())
}

/// A credential's forms (§18): a name of 1 to 64 characters without `/`, a 32-byte digest, and
/// classes, if any, 1 to 64 of 1 to 256 bytes each.
fn check_credential(name: &str, token_sha256: &[u8], classes: Option<&[String]>) -> Result<(), EngineError> {
    let invalid = |m: &str| Err(EngineError::InvalidCredential(m.into()));
    if name.is_empty() || name.chars().count() > 64 || name.contains('/') {
        return invalid("name: 1 to 64 characters, no '/'");
    }
    if token_sha256.len() != 32 {
        return invalid("token_sha256: 32 bytes");
    }
    if let Some(classes) = classes {
        if classes.is_empty() || classes.len() > 64 || classes.iter().any(|c| c.is_empty() || c.len() > 256) {
            return invalid("classes: 1 to 64, each 1 to 256 bytes");
        }
    }
    Ok(())
}

/// A credential row with the rights held under it.
fn credential<T: ReadTx + ?Sized>(tx: &T, row: CredentialRow) -> Result<Credential, EngineError> {
    let rights = tx.rights_of_credential(&row.name)?.into_iter().map(summary).collect();
    Ok(Credential {
        name: row.name,
        token_sha256: row.token_sha256,
        classes: row.classes,
        added: row.added,
        disabled: row.disabled,
        rights,
    })
}

/// `now + lease_ms`, below `2^63` like every stored integer.
fn lease_end(now: u64, lease_ms: u64) -> u64 {
    now.saturating_add(lease_ms).min(COUNTER_BOUND)
}

/// `expire(cre, x)`'s effect (§3.5), inside the caller's transaction: the right, whose lease has
/// passed, ends and the executor is offered. Refusing a request and ending its right are therefore
/// one transaction: never the refusal with the right still held.
fn end_expired<P: Scheduler + ?Sized, W: WriteTx + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    executor: &Cre,
    now: u64,
) -> Result<(), EngineError> {
    let mut meta = meta(tx)?;
    tx.delete_right(executor)?;
    offerable(scheduler, tx, &mut meta, executor, OfferCause::LeaseExpired, now)?;
    tx.put_meta(&meta)?;
    Ok(())
}

fn expired(right: &RightRow, now: u64) -> bool {
    right.lease_expires.is_some_and(|t| t <= now)
}

fn summary(r: RightRow) -> RightSummary {
    RightSummary {
        executor: r.cre,
        worker: r.worker,
        x: r.x,
        n: r.n,
        observed_at: r.observed_at,
        lease_expires: r.lease_expires,
        credential: r.credential,
    }
}

/// Records read at a time by replay and verification, at most (history-lifecycle.md §2).
pub const RECORD_BATCH: u64 = 256;
/// The bytes a batch holds, at most, plus one record: the store stops reading on the bytes it has
/// actually read (`ReadTx::records_within`), whatever the sizes of the records before.
pub const BATCH_BYTES: u64 = 8 << 20;
/// The bytes of records one `/v1/admin/journal` page holds, at most, plus one record: a page can
/// be shorter than its `limit`; the reader goes on from its last index plus one.
pub const PAGE_BYTES: u64 = 16 << 20;
/// The journal bytes a whole logical snapshot may carry; a longer journal is read by pages.
pub const SNAPSHOT_BYTES: u64 = 64 << 20;

/// Calls `each` on the records `from ..= to` in ascending order, a batch at a time, all inside the
/// caller's transaction (one snapshot). A batch is at most `RECORD_BATCH` records and at most
/// `BATCH_BYTES` plus one record (at least one). Stops at the first error.
fn each_record<T: ReadTx + ?Sized>(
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

/// Records `from ..` (1-based), at most `limit` and at most `PAGE_BYTES` plus one record.
fn records_from<T: ReadTx + ?Sized>(
    tx: &T,
    from: u64,
    limit: u32,
) -> Result<Vec<(u64, Record)>, EngineError> {
    let from = from.max(1);
    let to = from.saturating_add(u64::from(limit)).saturating_sub(1);
    let rows = if limit == 0 { Vec::new() } else { tx.records_within(from, to, PAGE_BYTES)? };
    Ok(rows.iter().map(|row| Ok((row.index, record(row)?))).collect::<Result<_, StoreFault>>()?)
}

/// Records from `from` are kept: with a horizon `H > 0`, `from > H` (engine.md §3.7).
fn kept(meta: &Meta, from: u64) -> Result<(), EngineError> {
    if meta.horizon > 0 && from <= meta.horizon {
        return Err(EngineError::BeyondRetention { horizon: meta.horizon });
    }
    Ok(())
}

/// SHA-256 of a base checkpoint's stored bytes (engine.md §3.7).
fn digest(state: &[u8]) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    Sha256::digest(state).to_vec()
}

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
fn checked_replay<T: ReadTx + ?Sized>(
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

/// The materialized state as the snapshot and the inspection show it.
struct State {
    executors: Vec<(Cre, crate::Payload)>,
    channels: Vec<SnapshotChannel>,
    rights: Vec<(SnapshotRight, Option<u64>)>,
    /// The Worker credential of each right acquired under one (§18): access control, not logical.
    credentials: BTreeMap<Cre, String>,
    executable: Vec<Cre>,
}

fn state<T: ReadTx + ?Sized>(tx: &T) -> Result<State, EngineError> {
    let executors = tx
        .all_executors()?
        .iter()
        .map(|row| Ok((row.cre, decode(&row.data, "data")?)))
        .collect::<Result<_, StoreFault>>()?;
    let channels = tx
        .all_channels()?
        .iter()
        .map(|row| {
            let c = channel(row)?;
            Ok(SnapshotChannel {
                name: c.name,
                identity: c.identity,
                plus: (c.plus.owner, c.plus.h),
                minus: (c.minus.owner, c.minus.h),
            })
        })
        .collect::<Result<_, StoreFault>>()?;
    let mut credentials = BTreeMap::new();
    let rights = tx
        .all_rights()?
        .into_iter()
        .map(|r| {
            if let Some(name) = r.credential {
                credentials.insert(r.cre, name);
            }
            let right = SnapshotRight {
                executor: r.cre,
                view: decode(&r.view, "view")?,
                worker: r.worker,
                x: r.x,
                n: r.n,
                observed_at: r.observed_at,
            };
            Ok((right, r.lease_expires))
        })
        .collect::<Result<_, StoreFault>>()?;
    Ok(State { executors, channels, rights, credentials, executable: tx.executable_executors()? })
}

fn record(row: &RecordRow) -> Result<Record, StoreFault> {
    Ok(Record {
        generation: row.generation,
        actor: row.actor,
        steps: decode_steps(&row.steps)?,
        decl: row.decl.as_deref().map(|d| decode(d, "decl")).transpose()?,
    })
}

fn offer_meta(row: &ExecutorRow) -> Result<OfferMeta, EngineError> {
    let key = row.offer_key.ok_or_else(|| corrupt("an executable executor without an offer key"))?;
    Ok(OfferMeta { key, not_before: row.not_before, state: row.sched_state.clone() })
}

/// Reports an event to the Scheduler and writes the metadata with the transition (§7). Each event
/// takes the next `seq`.
fn emit<P: Scheduler + ?Sized, W: WriteTx + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    meta: &mut Meta,
    cre: &Cre,
    event: &OfferEvent,
    now: u64,
) -> Result<(), EngineError> {
    let Some(mut row) = tx.executor(cre)? else { return Ok(()) };
    let mut offer =
        OfferMeta { key: row.offer_key.unwrap_or(0), not_before: row.not_before, state: row.sched_state };
    let seq = next(&mut meta.next_seq)?;
    scheduler.on_event(event, &mut offer, now, seq);
    // Stored integers are below 2^63 (store.md §2.1); a policy's larger values are clamped, so no
    // policy can stop the Engine (scheduler.md §2, rule 2).
    row.offer_key = Some(offer.key.min(COUNTER_BOUND));
    row.not_before = offer.not_before.map(|t| t.min(COUNTER_BOUND));
    row.sched_state = offer.state;
    match event {
        OfferEvent::Acquired => {
            row.last_acquired = Some(now);
            row.touched = false;
        }
        OfferEvent::Touched => row.touched = true,
        _ => {}
    }
    tx.put_executor(&row)?;
    Ok(())
}

/// `Offerable` for an executor that left the right and is executable.
fn offerable<P: Scheduler + ?Sized, W: WriteTx + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    meta: &mut Meta,
    cre: &Cre,
    cause: OfferCause,
    now: u64,
) -> Result<(), EngineError> {
    match tx.executor(cre)? {
        Some(row) if row.executable => emit(scheduler, tx, meta, cre, &OfferEvent::Offerable { cause }, now),
        _ => Ok(()),
    }
}

/// `executable(a) ⇔ decl(a) = none ∨ enc(ctx(a)) ≠ decl(a)` (§6.1).
fn executable_by_definition(state: &MemoryResources, cre: &Cre, decl: Option<&Context>) -> bool {
    match decl {
        None => true,
        Some(decl) => infallible(context(state, cre)).is_none_or(|ctx| ctx.encode() != decl.encode()),
    }
}

/// `Replay(M0, J≤i)` (E5) with each live executor's declaration: the context of its last record if
/// that record is empty, none otherwise (none without a record) (§3.6 step 2, §6).
type Rebuilt = (MemoryResources, BTreeMap<Cre, Option<Context>>);

/// Sees the state and the declared contexts after each replayed record.
type AtRecord<'a> = dyn FnMut(u64, &MemoryResources, &BTreeMap<Cre, Option<Context>>) + 'a;

fn rebuild<T: ReadTx + ?Sized>(tx: &T, meta: &Meta, prefix: u64) -> Result<Rebuilt, EngineError> {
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

/// Checks `M0` (§12): executors `gen(k)` with distinct `k`; channels `init(k)` with distinct `k`,
/// each end owned by an executor; exposures of executors, one alias each.
fn validate(m0: &InitialConfig) -> Result<MemoryResources, EngineError> {
    let invalid = |message: String| Err(EngineError::InvalidInitialConfig(message));
    let mut state = MemoryResources::default();
    for (k, data) in &m0.executors {
        if state.executors.insert(Identity::Gen(*k), data.clone()).is_some() {
            return invalid(format!("executor {k} given twice"));
        }
    }
    for c in &m0.channels {
        for owner in [c.plus.0, c.minus.0] {
            if !state.executors.contains_key(&Identity::Gen(owner)) {
                return invalid(format!("channel {}: owner {owner} is not an executor", c.k));
            }
        }
        let channel = Channel {
            name: ChannelName::Init(c.k),
            identity: Identity::Gen(c.k),
            plus: End { owner: Identity::Gen(c.plus.0), h: c.plus.1.clone() },
            minus: End { owner: Identity::Gen(c.minus.0), h: c.minus.1.clone() },
        };
        if state.channels.insert(channel.name, channel).is_some() {
            return invalid(format!("channel {} given twice", c.k));
        }
    }
    let mut aliases = BTreeSet::new();
    let mut exposed = BTreeSet::new();
    for (alias, k) in &m0.exposure {
        if !state.executors.contains_key(&Identity::Gen(*k)) {
            return invalid(format!("alias {alias}: {k} is not an executor"));
        }
        if !aliases.insert(alias) || !exposed.insert(k) {
            return invalid(format!("alias {alias}: one alias per executor and per name"));
        }
    }
    Ok(state)
}

/// Computes every executor's class with `classifier` and records which classifier did it (§7.1):
/// at open, when the store's classes are from another classifier (or none). Offer metadata only.
fn reclassify<S: Store>(store: &S, classifier: Classifier) -> Result<(), EngineError> {
    store
        .write(|tx| {
            let mut meta = tx.meta()?.ok_or_else(|| corrupt("the store is not initialized"))?;
            for row in tx.all_executors()? {
                let data = decode(&row.data, "data")?;
                tx.put_executor(&ExecutorRow { class: (classifier.classify)(&data), ..row })?;
            }
            meta.classifier = classifier.id.to_string();
            tx.put_meta(&meta)?;
            Ok(())
        })
        .map_err(EngineError::from)
}
