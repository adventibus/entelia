//! Exposures (engine.md §13): the alias under which an executor is reached from outside.

use crate::clock::Clock;
use crate::execution::stored::decode;
use crate::kernel::{Engine, meta};
use crate::notify::Notifier;
use crate::scheduler::Scheduler;
use crate::store::{Exposure, ExternalWrite, ReadTx, Store};
use crate::types::{EngineError, ExposedData, ExposureListing};
use crate::value::Cre;

/// The executor an alias names.
pub(crate) fn named<T: ReadTx + ?Sized>(tx: &T, alias: &str) -> Result<Cre, EngineError> {
    Ok(tx.exposure(alias)?.ok_or(EngineError::UnknownAlias)?.cre)
}

/// Binds `alias` to a live executor, whatever it named before. One alias per executor. Returns the
/// executors this exposed or no longer exposes.
pub(crate) fn bind<W: ExternalWrite + ?Sized>(
    tx: &mut W,
    alias: &str,
    cre: &Cre,
) -> Result<Vec<Cre>, EngineError> {
    if tx.executor(cre)?.is_none() {
        return Err(EngineError::NotLive);
    }
    if tx.exposure_of(cre)?.is_some_and(|e| e.alias != alias) {
        return Err(EngineError::AliasInUse);
    }
    let before = tx.exposure(alias)?.map(|e| e.cre);
    if before == Some(*cre) {
        return Ok(Vec::new());
    }
    tx.put_exposure(&Exposure { alias: alias.into(), cre: *cre })?;
    Ok(before.into_iter().chain([*cre]).collect())
}

/// Unbinds `alias`. Returns the executor this no longer exposes.
pub(crate) fn unbind<W: ExternalWrite + ?Sized>(tx: &mut W, alias: &str) -> Result<Vec<Cre>, EngineError> {
    let before = tx.exposure(alias)?.map(|e| e.cre);
    tx.delete_exposure(alias)?;
    Ok(before.into_iter().collect())
}

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    /// Every exposure, ascending by alias, with the generation, in one read transaction (§13). An
    /// alias may name an executor that is no longer live (`term`); it stays bound.
    pub fn exposures(&self) -> Result<ExposureListing, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let exposures = tx.exposures()?.into_iter().map(|e| (e.alias, e.cre)).collect();
            Ok(ExposureListing { generation: meta.generation, exposures })
        })
    }

    /// The committed data of the executor an alias is bound to, with the generation and the
    /// journal length, in one read transaction: K4 egress by observing committed data (CEM K4).
    /// `None` when the executor has ended. A read: no transition, no effect on executability.
    pub fn exposed_data(&self, alias: &str) -> Result<ExposedData, EngineError> {
        self.read(|tx| {
            let meta = meta(tx)?;
            let cre = named(tx, alias)?;
            let data = match tx.executor(&cre)? {
                Some(row) => Some(decode(&row.data, "data")?),
                None => None,
            };
            Ok(ExposedData { generation: meta.generation, journal_length: meta.journal_length, data })
        })
    }
}
