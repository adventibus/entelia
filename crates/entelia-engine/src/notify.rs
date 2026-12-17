//! The Notifier contract (engine.md §15). Notices are hints sent after a transaction committed;
//! opportunities are durable state, so a lost notice delays at most until the next re-check.

use std::sync::Mutex;

use crate::value::Cre;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Notice {
    /// `Executable_DEM` may have grown.
    Offerable,
    /// An external input was submitted for this executor.
    InputPending { executor: Cre },
    /// The journal has grown by the checkpoint interval (§9): `Engine::checkpoint_if_due` writes
    /// one. Sent by every commit until it is written.
    CheckpointDue,
}

pub trait Notifier: Send + Sync {
    /// Called after a transaction committed, never inside one. Must not block; may drop notices.
    fn notify(&self, notice: Notice);
}

/// Drops every notice.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoNotifier;

impl Notifier for NoNotifier {
    fn notify(&self, _: Notice) {}
}

/// Keeps every notice, for tests.
#[derive(Debug, Default)]
pub struct RecordingNotifier(Mutex<Vec<Notice>>);

impl RecordingNotifier {
    /// The notices so far, emptying the record.
    pub fn take(&self) -> Vec<Notice> {
        std::mem::take(&mut *self.0.lock().unwrap_or_else(|p| p.into_inner()))
    }
}

impl Notifier for RecordingNotifier {
    fn notify(&self, notice: Notice) {
        self.0.lock().unwrap_or_else(|p| p.into_inner()).push(notice);
    }
}

impl<N: Notifier + ?Sized> Notifier for &N {
    fn notify(&self, notice: Notice) {
        (**self).notify(notice)
    }
}
