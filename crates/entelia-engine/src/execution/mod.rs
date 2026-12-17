//! Execution: what a local execution may do (`legality`), what it does to the actual state
//! (`realization`), and that state (`resources`; `stored`: in a Store's rows).

pub mod legality;
pub mod realization;
pub mod resources;
pub(crate) mod stored;
