//! What the kernel calls: [`tell`] the policy what happened to an executor, and let it [`choose`].
//! The policy's metadata is written in the transaction of the event (engine.md §7).

use crate::kernel::{COUNTER_BOUND, corrupt, next};
use crate::store::{ExecutorRow, WriteTx};
use crate::types::EngineError;
use crate::value::Cre;

use super::{Candidate, OfferEvent, OfferMeta, Scheduler};

/// Reports an event of a live executor to the Scheduler and writes the metadata it decides. Each
/// event takes the next `seq`.
pub(crate) fn tell<P: Scheduler + ?Sized, W: WriteTx + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    next_seq: &mut u64,
    cre: &Cre,
    event: &OfferEvent,
    now: u64,
) -> Result<(), EngineError> {
    let Some(mut row) = tx.executor(cre)? else { return Ok(()) };
    let mut offer =
        OfferMeta { key: row.offer_key.unwrap_or(0), not_before: row.not_before, state: row.sched_state };
    let seq = next(next_seq)?;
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

/// The Scheduler's choice among the first `page_size` candidates.
pub(crate) fn choose<P: Scheduler + ?Sized, W: WriteTx + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    generation: u64,
    now: u64,
    classes: Option<&[String]>,
) -> Result<Option<Cre>, EngineError> {
    tx.clear_due_delays(now)?;
    let page = scheduler.page_size(tx.exposed_count()?);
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
    Ok(scheduler.select(&candidates, now).and_then(|i| rows.get(i)).map(|row| row.cre))
}

fn offer_meta(row: &ExecutorRow) -> Result<OfferMeta, EngineError> {
    let key = row.offer_key.ok_or_else(|| corrupt("an executable executor without an offer key"))?;
    Ok(OfferMeta { key, not_before: row.not_before, state: row.sched_state.clone() })
}
