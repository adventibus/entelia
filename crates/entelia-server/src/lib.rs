//! The Entelia server (`architecture.md` §2.3): the composition root and the HTTP adapter of the
//! Engine API, the External API and the admin plane (`api.md`). It implements no semantics: each
//! request is one Engine call or a read of physical metadata.

pub mod classify;
pub mod config;
pub mod http;
pub mod serve;
pub mod waiters;
pub mod wire;
