//! The kernel: it runs the cycle (`dispatch`, `commit`), decides who can run after it
//! (`execution_state`), ends rights (`rights`) and keeps the history (`history`). Only the kernel
//! opens a write transaction; each operation is one, and everything in it is applied or nothing.
//! The Engine keeps no semantic state in memory between calls (D7).
//!
//! This file holds the Engine, its start, and the operations that serve the cycle: each calls a
//! module for what it decides and does the rest of the transition itself.

mod commit;
mod dispatch;
pub(crate) mod execution_state;
pub(crate) mod history;
mod rights;

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};

pub use history::{BATCH_BYTES, RECORD_BATCH};

use crate::clock::Clock;
use crate::execution::resources::{Channel, End, MemoryResources};
use crate::execution::stored::{channel_row, decode, encode_state, new_executor};
use crate::external::{exposures, inputs, outputs};
use crate::maintenance::checkpoints;
use crate::notify::{Notice, Notifier};
use crate::scheduler::offers::tell;
use crate::scheduler::{Classifier, OfferCause, OfferEvent, Scheduler};
use crate::store::{
    CredentialRow, ExecutorRow, Exposure, ExternalWrite, FORMAT, LogicalWrite, Meta, OfferWrite, ReadTx,
    Store, WriteTx,
};
use crate::types::{
    CommitResult, CredentialAdded, CredentialDisabled, CredentialsDisabled, EngineConfig, EngineError,
    HeartbeatRequest, HeartbeatResult, InitialConfig, Input, OutputRequest,
};
use crate::value::{ChannelName, Cre, Identity};
use crate::workers::{credentials, leases};

/// The largest value of `next_right` and `next_seq` (engine.md §2): `2^63 − 1`, which every API
/// binding represents.
pub const COUNTER_BOUND: u64 = (1 << 63) - 1;

pub struct Engine<S, C, N, P> {
    store: S,
    clock: C,
    notifier: N,
    scheduler: P,
    pub(crate) config: EngineConfig,
    /// Checkpoints that failed since the last one written (§9), for operations to observe.
    checkpoint_failures: AtomicU64,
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
                    tell(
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
                retime_exposed(&store, &scheduler, &clock)?;
                Ok(Self { store, clock, notifier, scheduler, config, checkpoint_failures: AtomicU64::new(0) })
            }
        }
    }

    pub fn store(&self) -> &S {
        &self.store
    }

    fn write<T>(&self, f: impl FnMut(&mut S::Write<'_>) -> Result<T, EngineError>) -> Result<T, EngineError> {
        self.store.write(f).map_err(EngineError::from)
    }

    pub(crate) fn read<T>(
        &self,
        f: impl FnMut(&S::Read<'_>) -> Result<T, EngineError>,
    ) -> Result<T, EngineError> {
        self.store.read(f).map_err(EngineError::from)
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
        credentials::check_form(name, token_sha256, classes)?;
        self.write(|tx| credentials::add(tx, name, token_sha256, classes, self.clock.now_ms()))
    }

    /// Disables a Worker credential, permanently: in one write transaction it is marked disabled
    /// and every right acquired under it is revoked (D6 revoke), so a commit under one of them is
    /// either serialized before (applied) or after (refused). A repeat changes nothing.
    pub fn disable_credential(&self, name: &str) -> Result<CredentialDisabled, EngineError> {
        let disabled = self.write(|tx| {
            let now = self.clock.now_ms();
            let mut row = tx.credential(name)?.ok_or(EngineError::UnknownCredential)?;
            let mut revoked = Vec::new();
            if row.disabled.is_none() {
                let mut meta = meta(tx)?;
                revoked = self.disable(tx, &mut meta, &mut row, now)?;
                tx.put_meta(&meta)?;
            }
            Ok(CredentialDisabled { credential: credentials::with_rights(tx, row)?, revoked })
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
                if row.disabled.is_none() {
                    done.revoked.extend(self.disable(tx, &mut meta, &mut row, now)?);
                    done.disabled.push(row.name);
                }
            }
            tx.put_meta(&meta)?;
            Ok(done)
        })?;
        if !done.revoked.is_empty() {
            self.notifier.notify(Notice::Offerable);
        }
        Ok(done)
    }

    /// Marks the credential disabled and ends every right under it. Returns those rights.
    fn disable<W: WriteTx + ?Sized>(
        &self,
        tx: &mut W,
        meta: &mut Meta,
        row: &mut CredentialRow,
        now: u64,
    ) -> Result<Vec<(Cre, u64)>, EngineError> {
        let mut revoked = Vec::new();
        for right in credentials::disable(tx, row, now)? {
            rights::end(&self.scheduler, tx, meta, &right.cre, OfferCause::Revoked, now)?;
            revoked.push((right.cre, right.x));
        }
        Ok(revoked)
    }

    // ---- leases (§3.5) --------------------------------------------------------------------------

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
            credentials::enabled(tx, credential)?;
            let now = self.clock.now_ms();
            let mut result = HeartbeatResult::default();
            let mut expired_any = false;
            for (cre, x) in &r.rights {
                let right = match rights::held(tx, cre, &r.worker, *x) {
                    Ok(right) => right,
                    Err(EngineError::StaleRight) => {
                        result.ended.push((*cre, *x));
                        continue;
                    }
                    Err(fault) => return Err(fault),
                };
                credentials::acquired_under(credential, &right)?;
                if leases::expired(&right, now) {
                    rights::end_expired(&self.scheduler, tx, cre, now)?;
                    expired_any = true;
                    result.ended.push((*cre, *x));
                } else {
                    let lease_expires = leases::renew(tx, &right, now, r.lease_ms)?;
                    result.held.push((*cre, *x, lease_expires));
                }
            }
            Ok((result, expired_any))
        })?;
        if expired_any {
            self.notifier.notify(Notice::Offerable);
        }
        Ok(result)
    }

    // ---- external boundary (§13) ----------------------------------------------------------------

    /// Binds `alias` to a live executor, or unbinds it (`None`). One alias per executor.
    pub fn set_exposure(&self, alias: &str, executor: Option<&Cre>) -> Result<(), EngineError> {
        self.write(|tx| {
            let changed = match executor {
                Some(cre) => exposures::bind(tx, alias, cre)?,
                None => exposures::unbind(tx, alias)?,
            };
            retime(&self.scheduler, tx, &changed, self.clock.now_ms())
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
            rights::held(tx, executor, worker, x)?;
            if tx.exposure(alias)?.is_some_and(|e| e.cre != *executor) {
                return Err(EngineError::AliasInUse);
            }
            let changed = exposures::bind(tx, alias, executor)?;
            retime(&self.scheduler, tx, &changed, self.clock.now_ms())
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
            let (id, cre) = inputs::submit(tx, &meta, alias, body, expected_generation, now)?;
            tell(&self.scheduler, tx, &mut meta, &cre, &OfferEvent::InputPending, now)?;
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
        let pending = |tx: &dyn ReadTx, now| pending_under(tx, credential, executor, worker, x, now);
        if let Some(inputs) = self.read(|tx| pending(tx, self.clock.now_ms()))? {
            return Ok(inputs);
        }
        // Expired when read: refused and ended in one write transaction, which checks again.
        let checked = self.write(|tx| {
            let now = self.clock.now_ms();
            let inputs = pending(tx, now)?;
            if inputs.is_none() {
                rights::end_expired(&self.scheduler, tx, executor, now)?;
            }
            Ok(inputs)
        })?;
        checked.ok_or_else(|| {
            self.notifier.notify(Notice::Offerable);
            EngineError::StaleRight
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
            credentials::enabled(tx, credential)?;
            let now = self.clock.now_ms();
            let right = rights::held(tx, &r.executor, &r.worker, r.x)?;
            credentials::acquired_under(credential, &right)?;
            if leases::expired(&right, now) {
                rights::end_expired(&self.scheduler, tx, &r.executor, now)?;
                return Ok(None);
            }
            outputs::post(tx, r, now).map(Some)
        })?;
        stored.ok_or_else(|| {
            self.notifier.notify(Notice::Offerable);
            EngineError::StaleRight
        })
    }

    /// The reader of an exposed executor's outputs acknowledges those with `seq ≤ through`: their
    /// bodies are deleted and they are listed no more (§13). Returns how many were newly
    /// acknowledged.
    pub fn ack_outputs(&self, alias: &str, through: u64) -> Result<u64, EngineError> {
        self.write(|tx| outputs::acknowledge(tx, alias, through))
    }

    // ---- checkpoints (§9) -----------------------------------------------------------------------

    /// Writes a checkpoint of the materialized state at the current journal length (§9). Nothing
    /// is written at length 0 (`M0` serves) or if one exists there. The state is read in a read
    /// transaction and encoded outside any transaction; a short write transaction installs it
    /// only if the journal it was read from is still there (same generation, not truncated
    /// below it): commits never wait for the encoding (history-lifecycle.md §3).
    pub fn checkpoint(&self) -> Result<(), EngineError> {
        let written = self.write_checkpoint();
        match &written {
            Ok(()) => self.checkpoint_failures.store(0, Ordering::Relaxed),
            Err(_) => {
                self.checkpoint_failures.fetch_add(1, Ordering::Relaxed);
            }
        }
        written
    }

    /// The checkpoint a commit made due. Derived data in its own transaction (§9): the commit is
    /// applied whatever happens here. A checkpoint that fails for want of the store is due again
    /// after the next commit and is counted; `Corrupt` stops the Engine (store.md §3), so it is
    /// reported, with the commit's record.
    fn checkpoint_after(&self, applied: &CommitResult) -> Result<(), EngineError> {
        match self.checkpoint() {
            Ok(()) | Err(EngineError::StoreUnavailable(_) | EngineError::OutcomeUnknown(_)) => Ok(()),
            Err(e) => Err(EngineError::Corrupt(format!(
                "record {} applied; its checkpoint failed: {e:?}",
                applied.record
            ))),
        }
    }

    /// Checkpoints that failed since the last one written; nonzero means each commit that makes
    /// one due pays for another attempt (§9).
    pub fn checkpoint_failures(&self) -> u64 {
        self.checkpoint_failures.load(Ordering::Relaxed)
    }

    fn write_checkpoint(&self) -> Result<(), EngineError> {
        let Some(state) = self.read(|tx| checkpoints::read(tx))? else { return Ok(()) };
        let checkpoint = state.encode();
        self.write(|tx| checkpoints::install(tx, &checkpoint))
    }
}

/// The inputs pending for `executor` under the right `(worker, x)`, acquired under `credential`;
/// `None`: the right's lease is over.
fn pending_under(
    tx: &dyn ReadTx,
    credential: Option<&str>,
    executor: &Cre,
    worker: &str,
    x: u64,
    now: u64,
) -> Result<Option<Vec<Input>>, EngineError> {
    credentials::enabled(tx, credential)?;
    let right = rights::held(tx, executor, worker, x)?;
    credentials::acquired_under(credential, &right)?;
    if leases::expired(&right, now) {
        return Ok(None);
    }
    inputs::pending(tx, executor, meta(tx)?.generation).map(Some)
}

pub(crate) fn corrupt(message: &str) -> EngineError {
    EngineError::Corrupt(message.into())
}

pub(crate) fn meta<T: ReadTx + ?Sized>(tx: &T) -> Result<Meta, EngineError> {
    tx.meta()?.ok_or_else(|| corrupt("the store is not initialized"))
}

/// Takes the next value of a counter, refusing at the bound (§2).
pub(crate) fn next(counter: &mut u64) -> Result<u64, EngineError> {
    if *counter >= COUNTER_BOUND {
        return Err(EngineError::RightsExhausted);
    }
    *counter += 1;
    Ok(*counter - 1)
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

/// Tells the Scheduler that the exposure of these executors changed.
fn retime<P: Scheduler + ?Sized, W: LogicalWrite + OfferWrite + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    executors: &[Cre],
    now: u64,
) -> Result<(), EngineError> {
    let mut meta = meta(tx)?;
    let mut changed = false;
    for cre in executors {
        changed |= tell(scheduler, tx, &mut meta, cre, &OfferEvent::Exposure, now)?;
    }
    if changed {
        tx.put_meta(&meta)?;
    }
    Ok(())
}

/// The times of exposed executors are the policy's, worked out at their events; an Engine that
/// opens the store with another policy or interval works them out again. Only one that a Worker has
/// acquired can have to wait.
fn retime_exposed<S: Store, P: Scheduler, C: Clock>(
    store: &S,
    scheduler: &P,
    clock: &C,
) -> Result<(), EngineError> {
    let acquired = store.read(|tx| {
        let mut acquired = Vec::new();
        for exposure in tx.exposures()? {
            if tx.executor(&exposure.cre)?.is_some_and(|row| row.last_acquired.is_some()) {
                acquired.push(exposure.cre);
            }
        }
        Ok::<_, EngineError>(acquired)
    })?;
    if acquired.is_empty() {
        return Ok(());
    }
    store.write(|tx| retime(scheduler, tx, &acquired, clock.now_ms())).map_err(EngineError::from)
}
