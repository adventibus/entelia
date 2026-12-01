//! The Entelia 0.0.2 execution kernel: the verified model (`formal/lean/Entelia/Model`) ported to Rust.
//!
//! - [`types`]: the canonical types;
//! - [`sys`]: Σ and every rule, guarded exactly as the Lean `Step` / `ActorStep` rules;
//! - [`json`]: the kernel protocol, byte-for-byte the oracle's (`reference/runtime/kernel`), and the pure reducer
//!   `reduce(state, cmd) -> Option<state>`;
//! - [`core`]: the Core (registry, environments, linking, configuration, assignment, grants, objects), gating every
//!   execution command as an `Act` of the audited Core;
//! - [`delta`]: atomic state deltas, the exact difference between a state and its successor;
//! - [`store`]: the in-memory store, which applies each step as one delta, journals the deltas and keeps receipts by
//!   request id.
//!
//! Conformance evidence: `tests/differential.rs` runs the Lean oracle and this kernel on the same command streams and
//! compares every reply and every dump.

pub mod core;
pub mod delta;
pub mod json;
pub mod store;
pub mod sys;
pub mod types;
