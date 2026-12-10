//! Entelia Engine: the execution semantics of `entelia-formal` `v0.1.1` (`157f1ae`).
//!
//! Specification: `docs/spec/engine.md`. This crate depends on no database, network stack, async
//! runtime or framework (`docs/architecture.md` §0.1).

pub mod cbor;
pub mod clock;
pub mod encoding;
pub mod engine;
pub mod legality;
pub mod notify;
pub mod realization;
pub mod resources;
pub mod scheduler;
pub mod store;
#[cfg(feature = "store-conformance")]
pub mod store_conformance;
pub mod value;

pub use encoding::EngineValue;
pub use value::{
    ChannelName, Context, Cre, Endpoint, Identity, LocalStep, Message, Payload, PayloadError, RealizedStep,
    Record, Ref, Sign, View,
};
