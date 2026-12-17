//! Outputs (engine.md §13): what an executor leaves for the reader of its alias.

use crate::clock::Clock;
use crate::kernel::Engine;
use crate::notify::Notifier;
use crate::scheduler::Scheduler;
use crate::store::{ExternalWrite, NewOutput, ReadTx, Store};
use crate::types::{EngineError, Output, OutputRequest};

use super::exposures;

/// Records an output, the first of its key. Returns whether it was.
pub(crate) fn post<W: ExternalWrite + ?Sized>(
    tx: &mut W,
    r: &OutputRequest,
    now: u64,
) -> Result<bool, EngineError> {
    let output = NewOutput { cre: r.executor, key: r.key.clone(), body: r.body.clone(), posted: now };
    Ok(tx.insert_output_if_absent(&output)?)
}

/// Acknowledges the outputs of the executor exposed as `alias` with `seq ≤ through`.
pub(crate) fn acknowledge<W: ExternalWrite + ?Sized>(
    tx: &mut W,
    alias: &str,
    through: u64,
) -> Result<u64, EngineError> {
    let cre = exposures::named(tx, alias)?;
    Ok(tx.ack_outputs_through(&cre, through)?)
}

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    pub fn outputs(&self, alias: &str, after: u64, limit: u32) -> Result<Vec<Output>, EngineError> {
        self.read(|tx| {
            let cre = exposures::named(tx, alias)?;
            let outputs = tx.outputs(&cre, after, limit)?;
            Ok(outputs
                .into_iter()
                .map(|o| Output { seq: o.seq, key: o.key, body: o.body, posted: o.posted })
                .collect())
        })
    }
}
