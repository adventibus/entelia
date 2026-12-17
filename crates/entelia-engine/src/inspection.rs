//! Reads of the whole state, the journal and the rights (engine.md §14): one read transaction each,
//! never a transition and never an observation for programs (D-O).

use std::collections::BTreeMap;

use crate::clock::Clock;
use crate::execution::stored::{channel, decode};
use crate::kernel::history::{rebuild, record};
use crate::kernel::{Engine, meta};
use crate::notify::Notifier;
use crate::scheduler::Scheduler;
use crate::store::{Meta, ReadTx, RecordRow, RightRow, Store, StoreFault};
use crate::types::{
    EngineError, Inspection, JournalPage, LogicalSnapshot, RightSummary, SnapshotChannel, SnapshotRight,
    StateAtPrefix,
};
use crate::value::{Cre, Record};
use crate::workers::credentials;

/// The bytes of records one `/v1/admin/journal` page holds, at most, plus one record: a page can
/// be shorter than its `limit`; the reader goes on from its last index plus one.
pub const PAGE_BYTES: u64 = 16 << 20;
/// The journal bytes a whole logical snapshot may carry; a longer journal is read by pages.
pub const SNAPSHOT_BYTES: u64 = 64 << 20;

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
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

    /// The offer class of a live executor (engine.md §7.1): physical metadata, `None` without a
    /// classifier. Read by the server to check a Worker credential's scope (api.md §2.1).
    pub fn offer_class(&self, executor: &Cre) -> Result<Option<String>, EngineError> {
        self.read(|tx| {
            let row = tx.executor(executor)?.ok_or(EngineError::NotLive)?;
            credentials::check_class(&meta(tx)?, self.config.classifier, &row, &decode(&row.data, "data")?)?;
            Ok(row.class)
        })
    }

    /// The rights a Worker holds (§11: finding an acquired right whose response was lost).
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
            credentials::enabled(tx, credential)?;
            Ok(tx.rights_of_worker(worker)?.into_iter().map(summary).collect())
        })
    }

    /// Every right, for operators.
    pub fn rights(&self) -> Result<Vec<RightSummary>, EngineError> {
        self.read(|tx| Ok(tx.all_rights()?.into_iter().map(summary).collect()))
    }
}

pub(crate) fn summary(r: RightRow) -> RightSummary {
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
