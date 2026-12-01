//! The in-memory store over the Core. A command is reduced on the current Core state by the pure reducer
//! ([`CoreState::step`]); the difference to the successor is computed in full as a [`Delta`] and then applied in place,
//! so a refused command leaves no trace (rejection atomicity: a commit whose child cannot be linked creates nothing).
//! The journal is the sequence of applied deltas: replaying it from the initial state gives the current state. Every outcome is recorded as a receipt under its
//! request id: a retried request returns the original receipt and is not applied twice.

use crate::core::CoreState;
use crate::delta::Delta;
use serde_json::Value as J;
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Receipt {
    /// applied; the store's revision after it
    Applied { rev: u64 },
    /// the rule's guard failed; the state is unchanged
    Refused { cmd: String, rev: u64 },
}

#[derive(Default)]
pub struct MemStore {
    state: CoreState,
    rev: u64,
    receipts: HashMap<String, Receipt>,
    journal: Vec<(String, Delta)>,
}

impl MemStore {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn state(&self) -> &CoreState {
        &self.state
    }
    pub fn rev(&self) -> u64 {
        self.rev
    }
    pub fn journal(&self) -> &[(String, Delta)] {
        &self.journal
    }
    /// The state the journal describes.
    pub fn replay(journal: &[(String, Delta)]) -> CoreState {
        let mut c = CoreState::default();
        for (_, d) in journal {
            d.apply(&mut c);
        }
        c
    }
    pub fn receipt(&self, request_id: &str) -> Option<&Receipt> {
        self.receipts.get(request_id)
    }
    /// Apply the Core command `cmd` once under `request_id`. `Err` is a malformed command (no receipt is kept).
    pub fn apply(&mut self, request_id: &str, cmd: &J) -> Result<Receipt, String> {
        if let Some(r) = self.receipts.get(request_id) {
            return Ok(r.clone());
        }
        let name = cmd.get("cmd").and_then(|c| c.as_str()).unwrap_or("").to_string();
        if name == "dump" {
            return Err("dump is a read, not a command".into());
        }
        let r = match self.state.step(cmd)? {
            Some(next) => {
                let d = Delta::diff(&self.state, &next);
                d.apply(&mut self.state);
                self.journal.push((request_id.to_string(), d));
                self.rev += 1;
                Receipt::Applied { rev: self.rev }
            }
            None => Receipt::Refused { cmd: name, rev: self.rev },
        };
        self.receipts.insert(request_id.to_string(), r.clone());
        Ok(r)
    }
}
