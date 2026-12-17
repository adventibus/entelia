//! Entelia Engine: the execution semantics of `entelia-formal` `v0.1.2` (`1912d7b`).
//!
//! Specification: `docs/spec/engine.md`. This crate depends on no database, network stack, async
//! runtime or framework (`docs/architecture.md` §0.1).
//!
//! The Engine does two things: it gives a Worker the right to an executor that can run
//! (`kernel/dispatch.rs`), and it applies the execution the Worker computed (`kernel/commit.rs`).
//! The kernel runs this cycle and calls the other modules: `execution` (what an execution may do
//! and does), `scheduler` (who is next), `workers` (who a Worker is, and leases), `external`
//! (inputs and outputs), `maintenance` (checkpoints, verification).

pub mod cbor;
pub mod clock;
pub mod encoding;
mod execution;
mod external;
mod inspection;
mod kernel;
mod maintenance;
pub mod notify;
pub mod scheduler;
pub mod store;
#[cfg(feature = "store-conformance")]
pub mod store_conformance;
mod types;
pub mod value;
mod workers;

pub use encoding::EngineValue;
pub use execution::{legality, realization, resources};
pub use value::{
    ChannelName, Context, Cre, Endpoint, Identity, LocalStep, Message, Payload, PayloadError, RealizedStep,
    Record, Ref, Sign, View,
};

/// The Engine, its requests, answers and errors.
pub mod engine {
    pub use crate::inspection::{PAGE_BYTES, SNAPSHOT_BYTES};
    pub use crate::kernel::{BATCH_BYTES, COUNTER_BOUND, Engine, RECORD_BATCH};
    pub use crate::maintenance::checkpoints::{checkpoint_content, seal_checkpoint};
    pub use crate::types::*;
}
