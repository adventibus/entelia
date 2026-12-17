//! Inputs (engine.md §13): submitted for an exposed executor, pending until a commit takes them.

use std::collections::BTreeSet;

use crate::clock::Clock;
use crate::kernel::{Engine, meta};
use crate::notify::Notifier;
use crate::scheduler::Scheduler;
use crate::store::{ExternalWrite, Meta, NewInput, ReadTx, Store};
use crate::types::{EngineError, Input, InputStatus};
use crate::value::Cre;

use super::exposures;

/// Stores an input for the executor exposed as `alias`; with `fence`, only at that generation.
/// Returns its id and the executor.
pub(crate) fn submit<W: ExternalWrite + ?Sized>(
    tx: &mut W,
    meta: &Meta,
    alias: &str,
    body: &[u8],
    fence: Option<u64>,
    now: u64,
) -> Result<(u64, Cre), EngineError> {
    if fence.is_some_and(|expected| expected != meta.generation) {
        return Err(EngineError::GenerationChanged { generation: meta.generation });
    }
    let cre = exposures::named(tx, alias)?;
    let input = NewInput { alias: alias.into(), cre, body: body.to_vec(), submitted: now, fence };
    Ok((tx.insert_input(&input)?, cre))
}

/// The inputs offered to `cre` at `generation`, oldest first.
pub(crate) fn pending<T: ReadTx + ?Sized>(
    tx: &T,
    cre: &Cre,
    generation: u64,
) -> Result<Vec<Input>, EngineError> {
    let inputs = tx.pending_inputs(cre, generation)?;
    Ok(inputs.into_iter().map(|i| Input { id: i.id, body: i.body, submitted: i.submitted }).collect())
}

/// Marks the listed inputs as taken by the commit at `record` (its index and generation), each
/// once. Returns those it may not take, which stay as they are: taken before, another executor's,
/// fenced to another generation, or unknown.
pub(crate) fn take<W: ExternalWrite + ?Sized>(
    tx: &mut W,
    actor: &Cre,
    listed: &[u64],
    record: (u64, u64),
) -> Result<Vec<u64>, EngineError> {
    let mut ignored = Vec::new();
    let mut seen = BTreeSet::new();
    for id in listed {
        if !seen.insert(*id) {
            continue; // listed twice: taken once, by its first listing
        }
        match tx.input(*id)? {
            Some(mut input)
                if input.cre == *actor
                    && input.taken.is_none()
                    && input.fence.is_none_or(|generation| generation == record.1) =>
            {
                input.taken = Some(record);
                tx.put_input(&input)?;
            }
            _ => ignored.push(*id),
        }
    }
    Ok(ignored)
}

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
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
}
