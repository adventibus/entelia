//! Commit (engine.md §3.2, §3.3): the execution a Worker computed, applied, and who can run after
//! it. [`Engine::commit_as`] checks legality first, outside the serialized section; then one Store
//! transaction, [`Engine::apply`], does the rest.

use crate::EngineValue;
use crate::clock::Clock;
use crate::execution::legality::{Limit, LimitExceeded, Refused, check};
use crate::execution::realization::{Position, RealizationError, Realized, realize, updated_view};
use crate::execution::stored::{StoreResources, decode, encode_steps};
use crate::external::inputs;
use crate::maintenance::checkpoints;
use crate::notify::{Notice, Notifier};
use crate::scheduler::offers::tell;
use crate::scheduler::{OfferCause, OfferEvent, Scheduler};
use crate::store::{ReadTx, Receipt, RecordRow, RightRow, Store, WriteTx};
use crate::types::{CommitRequest, CommitResult, EngineError};
use crate::value::{Cre, View};
use crate::workers::{credentials, leases};

use super::{Engine, execution_state, meta, rights};

/// The view a legal execution reaches (`None`: it ended with `term`), or why it is refused.
type Checked = Result<Option<View>, Refused>;

/// What a commit's transaction decided.
enum Committed {
    Applied {
        result: CommitResult,
        checkpoint_due: bool,
    },
    /// The lease was over: the right ended, nothing was applied.
    Expired,
}

/// What an execution, empty or not, left for the rest of the transaction.
struct Executed {
    /// The right after it: its number and view; `None`: the actor ended, and its right with it.
    next: Option<(u64, View)>,
    /// What the Scheduler is told, in order.
    events: Vec<(Cre, OfferEvent)>,
}

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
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
        let checked = self.check_before(r);
        let committed = self.write(|tx| self.apply(tx, credential, r, checked.as_ref()))?;
        self.notifier.notify(Notice::Offerable);
        match committed {
            Committed::Expired => Err(EngineError::StaleRight),
            Committed::Applied { result, checkpoint_due } => {
                if checkpoint_due {
                    self.notifier.notify(Notice::CheckpointDue);
                }
                Ok(result)
            }
        }
    }

    /// Legality (§4) depends only on the right's view, its number and the steps, so it is checked
    /// before the write transaction, outside the serialized section (§10), on the right as read
    /// now. Returns the view it was checked on (encoded) and the result; the transaction uses it
    /// only for the same right, number and view, and checks again otherwise. The answer is the one
    /// a check inside would give.
    fn check_before(&self, r: &CommitRequest) -> Option<(Vec<u8>, Checked)> {
        if r.steps.is_empty() {
            return None;
        }
        let right = self.read(|tx| Ok(tx.right(&r.executor)?)).ok()??;
        if right.worker != r.worker || right.x != r.x || right.n != r.n {
            return None;
        }
        let view: View = decode(&right.view, "view").ok()?;
        Some((right.view, check(&view, r.n, &r.steps)))
    }

    /// The commit's one transaction.
    fn apply<W: WriteTx + ?Sized>(
        &self,
        tx: &mut W,
        credential: Option<&str>,
        r: &CommitRequest,
        checked: Option<&(Vec<u8>, Checked)>,
    ) -> Result<Committed, EngineError> {
        // Who asks, and under which right.
        credentials::enabled(tx, credential)?;
        let now = self.clock.now_ms();
        let right = rights::held(tx, &r.executor, &r.worker, r.x)?;
        credentials::acquired_under(credential, &right)?;
        if right.n != r.n {
            return Err(EngineError::StaleRight);
        }
        if leases::expired(&right, now) {
            rights::end_expired(&self.scheduler, tx, &r.executor, now)?;
            return Ok(Committed::Expired);
        }

        // The execution: journal, state, right and `Executable`.
        let mut meta = meta(tx)?;
        let (generation, index) = (meta.generation, meta.journal_length + 1);
        let at = Position { actor: r.executor, x: r.x, n: r.n, generation, record: index };
        let executed = if r.steps.is_empty() {
            self.declare(tx, &at, right)?
        } else {
            let checked = match checked {
                Some((view, checked)) if *view == right.view => Some(checked),
                _ => None,
            };
            self.execute(tx, &at, right, r, checked)?
        };
        meta.journal_length = index;

        // The inputs it took; an empty execution takes nothing in.
        let inputs_ignored = if r.steps.is_empty() {
            r.inputs.clone()
        } else {
            inputs::take(tx, &r.executor, &r.inputs, (index, generation))?
        };

        for (cre, event) in &executed.events {
            tell(&self.scheduler, tx, &mut meta, cre, event, now)?;
        }

        tx.put_receipt(&Receipt { x: r.x, n: r.n, index, generation })?;
        tx.put_meta(&meta)?;
        let checkpoint_due = checkpoints::due(tx, self.config.checkpoint_interval_records, index)?;
        let result = CommitResult { record: index, generation, next: executed.next, inputs_ignored };
        Ok(Committed::Applied { result, checkpoint_due })
    }

    /// The empty commit (§3.3): the record `(a, (), V)` with `V` the right's view, which the actor
    /// declares finished; the right advances, its view kept.
    fn declare<W: WriteTx + ?Sized>(
        &self,
        tx: &mut W,
        at: &Position,
        right: RightRow,
    ) -> Result<Executed, EngineError> {
        let view: View = decode(&right.view, "view")?;
        let decl = view.encode();
        tx.append_record(&RecordRow {
            index: at.record,
            generation: at.generation,
            actor: at.actor,
            steps: encode_steps(&[]),
            decl: Some(decl.clone()),
        })?;
        tx.put_right(&RightRow { n: at.n + 1, ..right })?;
        execution_state::declared(tx, &at.actor, decl)?;
        // It is held: nobody can be offered that could not be before.
        Ok(Executed { next: Some((at.n + 1, view)), events: Vec::new() })
    }

    /// A commit with steps (§3.2 steps 4–8): legality on the right's view, realization on the actual
    /// state, the record, the right with its next view, and `Executable` of every executor whose
    /// context may have changed.
    fn execute<W: WriteTx + ?Sized>(
        &self,
        tx: &mut W,
        at: &Position,
        right: RightRow,
        r: &CommitRequest,
        checked: Option<&Checked>,
    ) -> Result<Executed, EngineError> {
        let view: View = decode(&right.view, "view")?;
        let local = match checked {
            Some(checked) => checked.clone(),
            None => check(&view, r.n, &r.steps),
        };
        let local = local.map_err(|refused| match refused {
            Refused::Illegal(illegal) => EngineError::IllegalStep(illegal),
            Refused::Limit(limit) => EngineError::LimitExceeded(limit),
        })?;
        let mut resources = StoreResources(&mut *tx, self.config.classifier);
        let realized = realize(&mut resources, *at, &view, &r.steps).map_err(not_realized)?;
        tx.append_record(&RecordRow {
            index: at.record,
            generation: at.generation,
            actor: at.actor,
            steps: encode_steps(&realized.steps),
            decl: None,
        })?;

        let next = match local {
            // `term`: the right ends with its executor, which nobody can be offered.
            None => {
                tx.delete_right(&at.actor)?;
                None
            }
            Some(local) => {
                let updated = updated_view(&local, &realized.rho);
                tx.put_right(&RightRow { n: at.n + 1, view: updated.encode(), ..right })?;
                Some((at.n + 1, updated))
            }
        };
        let events = self.after(tx, &at.actor, &realized)?;
        Ok(Executed { next, events })
    }

    /// `Executable` after a realized execution (§6.2, E-X1), of the actor and of every executor it
    /// touched; and what the Scheduler is to be told (§7).
    fn after<W: WriteTx + ?Sized>(
        &self,
        tx: &mut W,
        actor: &Cre,
        realized: &Realized,
    ) -> Result<Vec<(Cre, OfferEvent)>, EngineError> {
        if !realized.ended {
            execution_state::executed(tx, actor)?;
        }
        let mut events = Vec::new();
        for child in &realized.children {
            events.push((*child, OfferEvent::Offerable { cause: OfferCause::Created }));
        }
        for cre in &realized.touched {
            let Some(became_offerable) = execution_state::touched(tx, cre)? else { continue };
            events.push((*cre, OfferEvent::Touched));
            if became_offerable {
                events.push((*cre, OfferEvent::Offerable { cause: OfferCause::BecameExecutable }));
            }
        }
        Ok(events)
    }
}

/// Why a legal execution was not realized.
fn not_realized(error: RealizationError<crate::store::StoreFault>) -> EngineError {
    match error {
        RealizationError::Failed { step, check } => EngineError::RealizationFailed { step, check },
        // A legal execution whose effect on the actual state cannot be represented: a write to an
        // end whose dual is outside the view, onto what was written before the observation (§4).
        RealizationError::CountLimit { step } => {
            EngineError::LimitExceeded(LimitExceeded { index: step, limit: Limit::Count })
        }
        RealizationError::Resources(fault) => fault.into(),
    }
}
