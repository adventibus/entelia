//! Group commit (`store-sqlite.md` §3.1). Write transactions still run one at a time on the one
//! writer connection, each inside its own savepoint of a shared SQLite transaction. When other
//! writers are waiting, the transaction is left open for them to join, and the last of the batch
//! commits it: one `COMMIT`, one `fsync`, for the whole batch. No caller gets its answer before
//! its batch is durable, so a transaction that returned is visible to every transaction that
//! starts after it (strict serializability, store.md §3), exactly as without grouping. This
//! raises the rate of durable transactions; it does not run them in parallel.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::Duration;

/// The most transactions one `COMMIT` makes durable.
pub const MAX_BATCH: usize = 64;

/// How long a member waits before checking whether its batch was left without a committer.
pub const TAKEOVER: Duration = Duration::from_millis(2);

/// The open batch of the writer connection.
pub struct Batch {
    pub id: u64,
    pub size: usize,
    /// The store's count of decisions when the batch began (`SqliteStore::decide`).
    pub decisions: i64,
}

/// How a batch ended.
#[derive(Clone, Debug)]
pub enum Finished {
    Committed,
    Unavailable(String),
    Indeterminate(String),
    Corrupt(String),
}

#[derive(Default)]
struct State {
    next: u64,
    /// Ended batches whose members have not all collected the result: `(how, members left)`.
    finished: BTreeMap<u64, (Finished, usize)>,
}

#[derive(Default)]
pub struct Group {
    state: Mutex<State>,
    done: Condvar,
    /// Threads waiting for the writer connection: a reason to leave a batch open.
    pub waiting: AtomicUsize,
    /// Members of the open batch, 0 while none is open (tests and measurements: read without the
    /// writer's lock, so it may lag a member's join by an instant).
    pub members: AtomicUsize,
    /// Batches committed, and transactions they carried (measurements).
    pub commits: AtomicU64,
    pub transactions: AtomicU64,
}

impl Group {
    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    pub fn open(&self) -> u64 {
        let mut state = self.state();
        state.next += 1;
        state.next
    }

    /// Records how batch `id` of `size` members ended, and wakes its members.
    pub fn finish(&self, id: u64, size: usize, how: Finished) {
        self.members.store(0, Ordering::SeqCst);
        if matches!(how, Finished::Committed) {
            self.commits.fetch_add(1, Ordering::Relaxed);
            self.transactions.fetch_add(size as u64, Ordering::Relaxed);
        }
        if size > 0 {
            self.state().finished.insert(id, (how, size));
        }
        self.done.notify_all();
    }

    /// How batch `id` ended, if it has; each member collects it once.
    pub fn collect(&self, id: u64) -> Option<Finished> {
        let mut state = self.state();
        let (how, left) = state.finished.get_mut(&id)?;
        let how = how.clone();
        *left -= 1;
        if *left == 0 {
            state.finished.remove(&id);
        }
        Some(how)
    }

    /// Waits up to `TAKEOVER` for batch `id` to end.
    pub fn wait(&self, id: u64) {
        let state = self.state();
        if !state.finished.contains_key(&id) {
            let _ = self.done.wait_timeout(state, TAKEOVER);
        }
    }
}
