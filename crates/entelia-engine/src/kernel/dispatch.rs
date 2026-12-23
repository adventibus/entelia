//! Dispatch (engine.md §3.1): an executor that can run, the right to it for a Worker, and its view.

use crate::EngineValue;
use crate::clock::Clock;
use crate::execution::stored::observe;
use crate::notify::Notifier;
use crate::scheduler::offers::{choose, tell};
use crate::scheduler::{OfferEvent, Scheduler};
use crate::store::{LogicalWrite, ReadTx, RightRow, Store};
use crate::types::{AcquireRequest, Activation, EngineError};
use crate::workers::{credentials, leases};

use super::{Engine, execution_state, meta, next};

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    /// D6 acquire (§3.1): named, or offered through the Scheduler (`Ok(None)`: no candidate).
    pub fn acquire(&self, r: &AcquireRequest) -> Result<Option<Activation>, EngineError> {
        self.acquire_as(None, r)
    }

    /// [`Engine::acquire`] under the Worker credential `credential` (§18; `None`: the global
    /// token): refused as `CredentialDisabled` unless it is enabled, checked in the acquire's
    /// transaction; the right records it. A credential with classes is offered only executors of
    /// them, and a named acquire of another class is refused (`OutOfScope`), both decided in
    /// that transaction.
    pub fn acquire_as(
        &self,
        credential: Option<&str>,
        r: &AcquireRequest,
    ) -> Result<Option<Activation>, EngineError> {
        self.write(|tx| {
            credentials::enabled(tx, credential)?;
            let now = self.clock.now_ms();
            let mut meta = meta(tx)?;
            // An offer chooses from these; with them (a scoped credential too) the executor's stored
            // class is checked against its data, since the scope is decided by it.
            let classes = credentials::offer_classes(tx, credential, r.classes.as_deref())?;
            let cre = match r.executor {
                Some(cre) => cre,
                None => {
                    let choice = choose(&self.scheduler, tx, now, classes.as_deref())?;
                    match choice {
                        Some(cre) => cre,
                        None => return Ok(None),
                    }
                }
            };
            // The premises, in order, whoever named the executor: a wrong choice gives no right.
            let row = tx.executor(&cre)?.ok_or(EngineError::NotLive)?;
            credentials::in_scope(tx, credential, row.class.as_deref())?;
            if tx.right(&cre)?.is_some() {
                return Err(EngineError::RightHeld);
            }
            if !row.executable {
                return Err(EngineError::NotExecutable);
            }
            let x = next(&mut meta.next_right)?;
            let view = observe(tx, &cre)?.ok_or(EngineError::NotLive)?;
            if classes.is_some() {
                credentials::check_class(&meta, self.config.classifier, &row, &view.data)?;
            }
            let observed_at = meta.journal_length;
            let lease_expires = r.lease_ms.map(|ms| leases::end(now, ms));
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
            execution_state::acquired(tx, row, now)?;
            tell(&self.scheduler, tx, &mut meta, &cre, &OfferEvent::Acquired, now)?;
            tx.put_meta(&meta)?;
            Ok(Some(Activation { executor: cre, x, n: 0, view, observed_at, lease_expires }))
        })
    }
}
