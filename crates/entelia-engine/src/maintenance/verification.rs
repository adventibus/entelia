//! Verification (engine.md §11): the stored state against the replayed journal.

use std::collections::{BTreeMap, BTreeSet};

use crate::EngineValue;
use crate::clock::Clock;
use crate::execution::resources::Channel;
use crate::execution::stored::{channel, decode};
use crate::kernel::history::{checked_replay, each_record};
use crate::kernel::{Engine, execution_state, meta};
use crate::notify::Notifier;
use crate::scheduler::Scheduler;
use crate::store::{ReadTx, Store, StoreFault};
use crate::types::EngineError;
use crate::value::{ChannelName, Cre};
use crate::workers::credentials;

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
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
                if row.executable != execution_state::by_definition(&state, &row.cre, decl.as_ref()) {
                    return failed(format!("executable of {:?} differs from its definition", row.cre));
                }
                if let Err(EngineError::Corrupt(what)) =
                    credentials::check_class(&meta, self.config.classifier, row, &materialized[&row.cre])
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
