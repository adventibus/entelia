//! Maintenance: checkpoints, which shorten a replay, and the verification of the stored state. Both
//! are derived from the journal; neither changes the logical state.

pub(crate) mod checkpoints;
mod verification;
