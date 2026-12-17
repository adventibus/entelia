//! Workers: who one is and what it may run (`credentials`), and how long its right lives
//! (`leases`). Neither ends a right: the kernel does (`kernel/rights.rs`).

pub(crate) mod credentials;
pub(crate) mod leases;
