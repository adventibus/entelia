//! The Store contract (`docs/spec/store.md`): the logical data model, the operations of a
//! transaction, and the guarantees every backend gives. It names no product.
//!
//! Engine values are stored as opaque bytes in the Engine-values encoding (engine.md §1.3); keys
//! are typed values. Integer fields are below `2^63` (every counter is bounded there, engine.md
//! §2), so any backend with signed 64-bit integers stores them exactly.

use crate::scheduler::OfferMeta;
use crate::value::{ChannelName, Cre};

/// The format of the stored values this Engine reads and writes (engine.md §1.3).
pub const FORMAT: u32 = 1;

/// The one Meta row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Meta {
    pub format: u32,
    pub generation: u64,
    pub journal_length: u64,
    pub next_right: u64,
    pub next_seq: u64,
    /// The initial configuration, encoded by the Engine.
    pub m0: Vec<u8>,
    /// The id of the classifier that computed every executor's `class` (engine.md §7.1); empty:
    /// none has run. Physical metadata, outside the logical state.
    pub classifier: String,
    /// The horizon `H` (engine.md §3.7): the points below it are forgotten (D13, D-R5), records
    /// `≤ H` are not kept, and the checkpoint at `H` is the base. `0`: nothing forgotten.
    pub horizon: u64,
    /// SHA-256 of the base checkpoint's stored bytes; empty while `horizon = 0`.
    pub base_digest: Vec<u8>,
    /// Receipts of rights below it were deleted by a forget (engine.md §8).
    pub x_floor: u64,
    /// Inputs below it without a row were deleted by a forget (engine.md §13).
    pub input_floor: u64,
}

/// A live executor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecutorRow {
    pub cre: Cre,
    pub data: Vec<u8>,
    pub decl: Option<Vec<u8>>,
    pub executable: bool,
    /// Offer metadata ([`crate::store`] keeps it, the Scheduler owns it): set for every
    /// executable executor.
    pub offer_key: Option<u64>,
    pub not_before: Option<u64>,
    pub sched_state: Vec<u8>,
    pub touched: bool,
    pub last_acquired: Option<u64>,
    /// The executor's offer class (engine.md §7.1): a label the configured classifier derived
    /// from its data, for type-aware acquire. Physical metadata, never read by a transition.
    pub class: Option<String>,
}

/// A live channel. `identity` is the encoded channel identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChannelRow {
    pub name: ChannelName,
    pub identity: Vec<u8>,
    pub plus_owner: Cre,
    pub plus_h: Vec<u8>,
    pub minus_owner: Cre,
    pub minus_h: Vec<u8>,
}

/// A held right.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RightRow {
    pub cre: Cre,
    pub worker: String,
    pub x: u64,
    pub n: u64,
    pub view: Vec<u8>,
    pub observed_at: u64,
    pub lease_expires: Option<u64>,
    /// The Worker credential the right was acquired under (engine.md §18), `None` for the global
    /// Worker token. Access control, outside the logical state.
    pub credential: Option<String>,
}

/// A Worker credential (engine.md §18): access control on the API, outside the logical state, so
/// a restore never changes it. `classes` is sorted and without repeats, `None` for every class.
/// `disabled` is when it was disabled; it is never enabled again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CredentialRow {
    pub name: String,
    pub token_sha256: Vec<u8>,
    pub classes: Option<Vec<String>>,
    pub added: u64,
    pub disabled: Option<u64>,
}

/// A journal record at `index` (1-based).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordRow {
    pub index: u64,
    pub generation: u64,
    pub actor: Cre,
    pub steps: Vec<u8>,
    pub decl: Option<Vec<u8>>,
}

impl RecordRow {
    /// The bytes a read holds for this record: its steps and its declaration.
    pub fn bytes(&self) -> u64 {
        (self.steps.len() + self.decl.as_ref().map_or(0, Vec::len)) as u64
    }
}

/// `(x, n) → (record index, generation)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub x: u64,
    pub n: u64,
    pub index: u64,
    pub generation: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointRow {
    pub index: u64,
    pub state: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exposure {
    pub alias: String,
    pub cre: Cre,
}

/// An external input. `taken` is the `(record index, generation)` of the commit that took it.
/// `fence`: the generation a fenced input was submitted for (engine.md §13); it is offered and
/// taken only while that generation is current.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputRow {
    pub id: u64,
    pub alias: String,
    pub cre: Cre,
    pub body: Vec<u8>,
    pub submitted: u64,
    pub taken: Option<(u64, u64)>,
    pub fence: Option<u64>,
}

/// An input to insert; the backend assigns its id.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewInput {
    pub alias: String,
    pub cre: Cre,
    pub body: Vec<u8>,
    pub submitted: u64,
    pub fence: Option<u64>,
}

/// An output; `seq` is assigned by the backend, unique and increasing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputRow {
    pub seq: u64,
    pub cre: Cre,
    pub key: String,
    pub body: Vec<u8>,
    pub posted: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewOutput {
    pub cre: Cre,
    pub key: String,
    pub body: Vec<u8>,
    pub posted: u64,
}

/// A failure of the backend inside a transaction. The transaction is then poisoned: whatever
/// the transaction function returns, the backend reports the fault (`store.md` §3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreFault {
    pub kind: FaultKind,
    pub message: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultKind {
    /// The transaction did not and will not commit.
    Unavailable,
    /// The stored content violates the format, or the caller broke the contract (`store.md` §3).
    Corrupt,
}

impl StoreFault {
    pub fn unavailable(message: impl Into<String>) -> Self {
        Self { kind: FaultKind::Unavailable, message: message.into() }
    }

    pub fn corrupt(message: impl Into<String>) -> Self {
        Self { kind: FaultKind::Corrupt, message: message.into() }
    }
}

/// The outcome of a transaction that did not commit, or whose commit is unknown.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TxError<E> {
    /// The transaction function returned `Err`: nothing was written.
    Aborted(E),
    /// The transaction did not commit: nothing was written. It may be retried.
    Unavailable(String),
    /// The commit may or may not have happened; either all of it or none of it is present.
    Indeterminate(String),
    /// The stored content violates the format, or the caller broke the contract; the Engine stops.
    Corrupt(String),
}

/// Operations available in read and write transactions (`store.md` §2.2).
pub trait ReadTx {
    /// The Meta row, or `None` for a store that was never initialized.
    fn meta(&self) -> Result<Option<Meta>, StoreFault>;
    fn executor(&self, cre: &Cre) -> Result<Option<ExecutorRow>, StoreFault>;
    fn channel(&self, name: &ChannelName) -> Result<Option<ChannelRow>, StoreFault>;
    /// Every channel with an end owned by `cre`.
    fn channels_of(&self, cre: &Cre) -> Result<Vec<ChannelRow>, StoreFault>;
    fn right(&self, cre: &Cre) -> Result<Option<RightRow>, StoreFault>;
    fn right_by_x(&self, x: u64) -> Result<Option<RightRow>, StoreFault>;
    fn rights_of_worker(&self, worker: &str) -> Result<Vec<RightRow>, StoreFault>;
    /// The rights acquired under the credential `name`, ascending by executor.
    fn rights_of_credential(&self, name: &str) -> Result<Vec<RightRow>, StoreFault>;
    fn credential(&self, name: &str) -> Result<Option<CredentialRow>, StoreFault>;
    fn credential_by_token(&self, token_sha256: &[u8]) -> Result<Option<CredentialRow>, StoreFault>;
    /// Every credential, ascending by name.
    fn credentials(&self) -> Result<Vec<CredentialRow>, StoreFault>;
    /// `(cre, x)` of every right with `lease_expires ≤ now`.
    fn expired_rights(&self, now: u64) -> Result<Vec<(Cre, u64)>, StoreFault>;
    /// Records with `from ≤ index ≤ to`, ascending.
    fn records(&self, from: u64, to: u64) -> Result<Vec<RecordRow>, StoreFault> {
        self.records_within(from, to, u64::MAX)
    }
    /// Records with `from ≤ index ≤ to`, ascending, ending with the first record that brings the
    /// bytes read (`steps` and `decl`, as `RecordRow::bytes` counts them) to `budget` or more: at
    /// most `budget` bytes plus one record, and at least one record when one is in the range. A
    /// shorter answer is not the end of the range; read on from the last index plus one.
    fn records_within(&self, from: u64, to: u64, budget: u64) -> Result<Vec<RecordRow>, StoreFault>;
    fn receipt(&self, x: u64, n: u64) -> Result<Option<Receipt>, StoreFault>;
    fn checkpoint_at_or_before(&self, index: u64) -> Result<Option<CheckpointRow>, StoreFault>;
    /// The index of the last checkpoint. Reads no state.
    fn last_checkpoint(&self) -> Result<Option<u64>, StoreFault>;
    /// Up to `limit` executors that are executable, hold no right, and have `not_before` absent
    /// or `≤ now`, ascending by `(offer_key, cre)`. With `classes`, only executors whose `class`
    /// is one of them (an executor without a class is then never listed).
    fn offer_candidates(
        &self,
        now: u64,
        limit: u32,
        classes: Option<&[String]>,
    ) -> Result<Vec<ExecutorRow>, StoreFault>;
    fn executable_executors(&self) -> Result<Vec<Cre>, StoreFault>;
    fn all_executors(&self) -> Result<Vec<ExecutorRow>, StoreFault>;
    fn all_channels(&self) -> Result<Vec<ChannelRow>, StoreFault>;
    fn all_rights(&self) -> Result<Vec<RightRow>, StoreFault>;
    fn exposure(&self, alias: &str) -> Result<Option<Exposure>, StoreFault>;
    fn exposure_of(&self, cre: &Cre) -> Result<Option<Exposure>, StoreFault>;
    /// Every exposure, ascending by alias.
    fn exposures(&self) -> Result<Vec<Exposure>, StoreFault>;
    fn exposed_count(&self) -> Result<u32, StoreFault>;
    fn input(&self, id: u64) -> Result<Option<InputRow>, StoreFault>;
    /// Pending (not taken) inputs of `cre` offered at `generation`: unfenced, or fenced to
    /// `generation`; ascending by id.
    fn pending_inputs(&self, cre: &Cre, generation: u64) -> Result<Vec<InputRow>, StoreFault>;
    /// How many inputs [`ReadTx::pending_inputs`] would return, without reading their bodies.
    fn pending_input_count(&self, cre: &Cre, generation: u64) -> Result<u32, StoreFault>;
    /// Outputs of `cre` with `seq > after_seq`, ascending, at most `limit`.
    fn outputs(&self, cre: &Cre, after_seq: u64, limit: u32) -> Result<Vec<OutputRow>, StoreFault>;
    /// The least `x` with a receipt whose index is above `h`, if any.
    fn min_receipt_x_after(&self, h: u64) -> Result<Option<u64>, StoreFault>;
    /// The greatest input id ever issued, `0` if none; deletions do not lower it.
    fn last_input_id(&self) -> Result<u64, StoreFault>;
}

// ---- writes (`store.md` §2.2): one trait for each duty. Reads see earlier writes. ----------------

/// Writes of the logical state and its history (engine.md §2): executors, channels, rights, the
/// journal and its receipts. Given to the kernel and to execution, to no other module.
///
/// A module is given only the trait of its duty, so one that tries to change the logical state does
/// not compile:
///
/// ```compile_fail,E0599
/// use entelia_engine::{Cre, store::*};
/// fn external<W: ExternalWrite>(tx: &mut W, cre: &Cre) -> Result<(), StoreFault> {
///     tx.delete_right(cre)
/// }
/// ```
/// ```compile_fail,E0599
/// use entelia_engine::store::*;
/// fn workers<W: WorkerWrite>(tx: &mut W, right: &RightRow) -> Result<(), StoreFault> {
///     tx.put_right(right)
/// }
/// ```
/// ```compile_fail,E0599
/// use entelia_engine::store::*;
/// fn scheduler<W: OfferWrite>(tx: &mut W, row: &ExecutorRow) -> Result<(), StoreFault> {
///     tx.put_executor(row)
/// }
/// ```
/// ```compile_fail,E0599
/// use entelia_engine::store::*;
/// fn maintenance<W: CheckpointWrite>(tx: &mut W, meta: &Meta) -> Result<(), StoreFault> {
///     tx.put_meta(meta)
/// }
/// ```
///
/// The same four calls compile with this trait, so it is the bound that refuses them:
///
/// ```
/// use entelia_engine::{Cre, store::*};
/// fn kernel<W: LogicalWrite>(
///     tx: &mut W, cre: &Cre, right: &RightRow, row: &ExecutorRow, meta: &Meta,
/// ) -> Result<(), StoreFault> {
///     tx.delete_right(cre)?;
///     tx.put_right(right)?;
///     tx.put_executor(row)?;
///     tx.put_meta(meta)
/// }
/// ```
pub trait LogicalWrite: ReadTx {
    fn put_meta(&mut self, meta: &Meta) -> Result<(), StoreFault>;
    /// Upsert. A backend's own bookkeeping of which executors hold a right is kept.
    fn put_executor(&mut self, executor: &ExecutorRow) -> Result<(), StoreFault>;
    fn delete_executor(&mut self, cre: &Cre) -> Result<(), StoreFault>;
    fn put_channel(&mut self, channel: &ChannelRow) -> Result<(), StoreFault>;
    fn delete_channel(&mut self, name: &ChannelName) -> Result<(), StoreFault>;
    /// Deletes every executor and channel and inserts the given ones. Rights, records,
    /// receipts, inputs, outputs, exposures and credentials are untouched.
    fn replace_resources(
        &mut self,
        executors: &[ExecutorRow],
        channels: &[ChannelRow],
    ) -> Result<(), StoreFault>;
    /// Upsert by `cre`; fails if another executor's right has the same `x`.
    fn put_right(&mut self, right: &RightRow) -> Result<(), StoreFault>;
    fn delete_right(&mut self, cre: &Cre) -> Result<(), StoreFault>;
    fn delete_all_rights(&mut self) -> Result<(), StoreFault>;
    /// Inserts at `index = journal_length + 1` of the stored records; fails otherwise.
    fn append_record(&mut self, record: &RecordRow) -> Result<(), StoreFault>;
    /// Deletes records with `index > i`.
    fn truncate_records(&mut self, i: u64) -> Result<(), StoreFault>;
    /// Deletes records with `index ≤ h` (a forget, engine.md §3.7); appends continue at
    /// `journal_length + 1`.
    fn forget_records(&mut self, h: u64) -> Result<(), StoreFault>;
    /// Inserts; fails if `(x, n)` exists.
    fn put_receipt(&mut self, receipt: &Receipt) -> Result<(), StoreFault>;
    /// Deletes the receipts of rights `x' < x`.
    fn delete_receipts_below(&mut self, x: u64) -> Result<(), StoreFault>;
}

/// Writes of the scheduling policy's metadata (engine.md §7): order, time and the policy's own state.
/// Given to what calls the policy.
pub trait OfferWrite: ReadTx {
    /// Replaces the policy's metadata of a live executor and nothing else of its row; fails if the
    /// executor is not live.
    fn put_offer(&mut self, executor: &Cre, offer: &OfferMeta) -> Result<(), StoreFault>;
    /// `not_before := none` for every executor with `not_before ≤ now`.
    fn clear_due_delays(&mut self, now: u64) -> Result<(), StoreFault>;
}

/// Writes about Workers (engine.md §3.5, §18): their credentials, and the end of a right's lease,
/// nothing else of the right.
pub trait WorkerWrite: ReadTx {
    /// Upsert by name; fails if another credential has the same `token_sha256`.
    fn put_credential(&mut self, credential: &CredentialRow) -> Result<(), StoreFault>;
    /// Sets when the lease of the executor's right `x` ends and nothing else of the right; fails if
    /// the executor's right is not `x`.
    fn renew_lease(&mut self, executor: &Cre, x: u64, expires: u64) -> Result<(), StoreFault>;
}

/// Writes of the external boundary (engine.md §13): exposures, inputs, outputs.
pub trait ExternalWrite: ReadTx {
    /// Upsert by alias; fails if another alias already names the executor.
    fn put_exposure(&mut self, exposure: &Exposure) -> Result<(), StoreFault>;
    fn delete_exposure(&mut self, alias: &str) -> Result<(), StoreFault>;
    /// Inserts with a new id, greater than every id before, never reused; returns it.
    fn insert_input(&mut self, input: &NewInput) -> Result<u64, StoreFault>;
    fn put_input(&mut self, input: &InputRow) -> Result<(), StoreFault>;
    /// Deletes the inputs taken by a record with index `≤ h`.
    fn delete_inputs_taken_through(&mut self, h: u64) -> Result<(), StoreFault>;
    /// Inserts unless `(cre, key)` exists; returns whether it was inserted.
    fn insert_output_if_absent(&mut self, output: &NewOutput) -> Result<bool, StoreFault>;
    /// Acknowledges the outputs of `cre` with `seq ≤ through`: their bodies are deleted and
    /// `outputs` lists them no more; their keys stay, so `insert_output_if_absent` still keeps the
    /// first per key. Returns how many were newly acknowledged.
    fn ack_outputs_through(&mut self, cre: &Cre, through: u64) -> Result<u64, StoreFault>;
}

/// Writes of checkpoints (engine.md §9): derived data, used only to recover.
pub trait CheckpointWrite: ReadTx {
    fn put_checkpoint(&mut self, checkpoint: &CheckpointRow) -> Result<(), StoreFault>;
    fn delete_checkpoints_after(&mut self, i: u64) -> Result<(), StoreFault>;
    /// Deletes checkpoints with `index < i`.
    fn delete_checkpoints_before(&mut self, i: u64) -> Result<(), StoreFault>;
}

/// A write transaction: every write, for the kernel, which passes each module only its own.
pub trait WriteTx: LogicalWrite + OfferWrite + WorkerWrite + ExternalWrite + CheckpointWrite {}

impl<T: LogicalWrite + OfferWrite + WorkerWrite + ExternalWrite + CheckpointWrite> WriteTx for T {}

/// A storage backend (`store.md` §3).
///
/// Guarantees: atomicity, strict serializability (read transactions included), durability on
/// `Ok`, re-execution of `f` only after a definite abort, exact values, thread safety.
pub trait Store: Send + Sync {
    type Read<'a>: ReadTx
    where
        Self: 'a;
    type Write<'a>: WriteTx
    where
        Self: 'a;

    fn read<T, E: From<StoreFault>>(
        &self,
        f: impl FnMut(&Self::Read<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>>;

    fn write<T, E: From<StoreFault>>(
        &self,
        f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>>;
}
