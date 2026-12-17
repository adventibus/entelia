//! What the kernel calls: [`tell`] the policy what happened to an executor, and let it [`choose`].
//! The policy's metadata is written in the transaction of the event (engine.md §7).

use crate::kernel::{COUNTER_BOUND, corrupt, next};
use crate::store::{ExecutorRow, Meta, OfferWrite};
use crate::types::EngineError;
use crate::value::Cre;

use super::{Candidate, OfferEvent, OfferFacts, OfferMeta, Scheduler};

/// Reports an event of a live executor to the Scheduler and writes the metadata it decides, if it
/// is other than before. Each event takes the next `seq`. Returns whether it wrote.
pub(crate) fn tell<P: Scheduler + ?Sized, W: OfferWrite + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    meta: &mut Meta,
    cre: &Cre,
    event: &OfferEvent,
    now: u64,
) -> Result<bool, EngineError> {
    let Some(row) = tx.executor(cre)? else { return Ok(false) };
    let exposed = tx.exposure_of(cre)?.is_some();
    let facts = OfferFacts {
        exposed,
        pending_inputs: if exposed { tx.pending_input_count(cre, meta.generation)? } else { 0 },
        touched: row.touched,
        last_acquired: row.last_acquired,
    };
    let mut offer = OfferMeta {
        key: row.offer_key.unwrap_or(0),
        not_before: row.not_before,
        state: row.sched_state.clone(),
    };
    let seq = next(&mut meta.next_seq)?;
    scheduler.on_event(event, &facts, &mut offer, now, seq);
    // Stored integers are below 2^63 (store.md §2.1); a policy's larger values are clamped, so no
    // policy can stop the Engine (scheduler.md §2, rule 2).
    offer.key = offer.key.min(COUNTER_BOUND);
    offer.not_before = offer.not_before.map(|t| t.min(COUNTER_BOUND));
    let same = row.offer_key == Some(offer.key)
        && row.not_before == offer.not_before
        && row.sched_state == offer.state;
    if !same {
        tx.put_offer(cre, &offer)?;
    }
    Ok(!same)
}

/// The Scheduler's choice among the first `page_size` candidates whose time has come.
pub(crate) fn choose<P: Scheduler + ?Sized, W: OfferWrite + ?Sized>(
    scheduler: &P,
    tx: &mut W,
    now: u64,
    classes: Option<&[String]>,
) -> Result<Option<Cre>, EngineError> {
    tx.clear_due_delays(now)?;
    let rows = tx.offer_candidates(now, scheduler.page_size(), classes)?;
    let metas = rows.iter().map(offer_meta).collect::<Result<Vec<_>, _>>()?;
    let candidates: Vec<Candidate<'_>> =
        rows.iter().zip(&metas).map(|(row, meta)| Candidate { executor: &row.cre, meta }).collect();
    Ok(scheduler.select(&candidates, now).and_then(|i| rows.get(i)).map(|row| row.cre))
}

fn offer_meta(row: &ExecutorRow) -> Result<OfferMeta, EngineError> {
    let key = row.offer_key.ok_or_else(|| corrupt("an executable executor without an offer key"))?;
    Ok(OfferMeta { key, not_before: row.not_before, state: row.sched_state.clone() })
}
