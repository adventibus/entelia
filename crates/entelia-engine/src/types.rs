//! Requests, results and errors of the Engine (engine.md §16, §17). Plain data over the logical
//! values of §1.1.

use crate::execution::legality::{IllegalStep, LimitExceeded};
use crate::store::{StoreFault, TxError};
use crate::value::{ChannelName, Cre, LocalStep, Payload, Record, Ref, View};

/// The initial configuration `M0` (engine.md §12; api.md §6): executors `gen(k)`, channels
/// `init(k)`, and the aliases exposed at the start.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct InitialConfig {
    pub executors: Vec<(u64, Payload)>,
    pub channels: Vec<InitialChannel>,
    pub exposure: Vec<(String, u64)>,
}

/// A channel `init(k)` with each end's owner `gen(owner)` and payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitialChannel {
    pub k: u64,
    pub plus: (u64, Payload),
    pub minus: (u64, Payload),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcquireRequest {
    pub worker: String,
    /// Named acquire; `None` asks the Scheduler for an offer.
    pub executor: Option<Cre>,
    pub lease_ms: Option<u64>,
    /// For an offer: only executors of these classes are listed (§7.1). Ignored for a named
    /// acquire. A scheduling hint from the Worker, not an authorization.
    pub classes: Option<Vec<String>>,
}

/// An acquired right: `(cre, x, n = 0, Λ, j)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Activation {
    pub executor: Cre,
    pub x: u64,
    pub n: u64,
    pub view: View,
    pub observed_at: u64,
    pub lease_expires: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitRequest {
    pub executor: Cre,
    pub worker: String,
    pub x: u64,
    pub n: u64,
    pub steps: Vec<LocalStep>,
    /// Input ids the commit takes in (engine.md §13).
    pub inputs: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitResult {
    pub record: u64,
    pub generation: u64,
    /// The right after the commit: `(n + 1, Λ'')`, or `None` if the execution ended with `term`.
    pub next: Option<(u64, View)>,
    pub inputs_ignored: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseRequest {
    pub executor: Cre,
    pub worker: String,
    pub x: u64,
    pub retry_after_ms: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeartbeatRequest {
    pub worker: String,
    pub rights: Vec<(Cre, u64)>,
    pub lease_ms: u64,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HeartbeatResult {
    /// Held rights with their (renewed, or absent for unleased) expiry.
    pub held: Vec<(Cre, u64, Option<u64>)>,
    /// Listed rights that are no longer held by the worker.
    pub ended: Vec<(Cre, u64)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestoreResult {
    pub generation: u64,
    pub journal_length: u64,
}

/// The result of `forget` (engine.md §3.7): the horizon after it, with the position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForgetResult {
    pub horizon: u64,
    pub generation: u64,
    pub journal_length: u64,
}

/// The outcome of a commit `(x, n)` (engine.md §8).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Applied {
        record: u64,
        generation: u64,
    },
    RolledBack {
        record: u64,
        generation: u64,
    },
    /// No receipt; `possible` iff a right `x` is held at a number `≤ n`.
    NotApplied {
        possible: bool,
    },
    /// The answer needs what a forget deleted (engine.md §8): known once, no longer answerable;
    /// never a sign that the commit was not applied.
    BeyondRetention {
        horizon: u64,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RightSummary {
    pub executor: Cre,
    pub worker: String,
    pub x: u64,
    pub n: u64,
    pub observed_at: u64,
    pub lease_expires: Option<u64>,
    /// The Worker credential it was acquired under (§18); `None`: the global Worker token.
    pub credential: Option<String>,
}

/// A Worker credential (§18) and the rights acquired under it that are held now.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Credential {
    pub name: String,
    pub token_sha256: Vec<u8>,
    pub classes: Option<Vec<String>>,
    pub added: u64,
    /// When it was disabled; `None`: enabled.
    pub disabled: Option<u64>,
    pub rights: Vec<RightSummary>,
}

/// What `add_credential` did: added it, or found the same credential already there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CredentialAdded {
    pub credential: Credential,
    pub created: bool,
}

/// What `disable_all_credentials` did (the recovery step, §18): the credentials it disabled and
/// the rights it revoked.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CredentialsDisabled {
    pub disabled: Vec<String>,
    pub revoked: Vec<(Cre, u64)>,
}

/// What `disable_credential` did: the credential after it, and the rights it revoked (none for a
/// repeat).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CredentialDisabled {
    pub credential: Credential,
    pub revoked: Vec<(Cre, u64)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub id: u64,
    pub body: Vec<u8>,
    pub submitted: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InputStatus {
    Pending,
    Committed {
        record: u64,
        generation: u64,
    },
    RolledBack {
        record: u64,
        generation: u64,
    },
    /// Submitted fenced to a generation that is no longer current: never taken, and never will be
    /// (engine.md §13). It does not say whether a copy of it ran before the restore.
    Fenced {
        generation: u64,
    },
    /// Taken by a record at or below the horizon, or reclaimed with it (engine.md §13).
    BeyondRetention {
        horizon: u64,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputRequest {
    pub executor: Cre,
    pub worker: String,
    pub x: u64,
    pub key: String,
    pub body: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    pub seq: u64,
    pub key: String,
    pub body: Vec<u8>,
    pub posted: u64,
}

/// The logical snapshot (engine.md §14): what the Engine, the oracle and the formal-run vectors
/// are compared on. No physical metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogicalSnapshot {
    pub generation: u64,
    pub journal: Vec<Record>,
    pub executors: Vec<(Cre, Payload)>,
    pub channels: Vec<SnapshotChannel>,
    pub rights: Vec<SnapshotRight>,
    /// `Issued = {0, …, issued − 1}`.
    pub issued: u64,
    pub executable: Vec<Cre>,
    /// The horizon `H`: `journal` holds records `H + 1 ..` (engine.md §3.7).
    pub horizon: u64,
}

/// The current state without the journal, each right with its lease (`Engine::inspect`): the
/// admin listings. Physical lease data is included; it is not part of the logical snapshot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inspection {
    pub generation: u64,
    pub journal_length: u64,
    pub executors: Vec<(Cre, Payload)>,
    pub channels: Vec<SnapshotChannel>,
    /// Each right with its lease end, if leased.
    pub rights: Vec<(SnapshotRight, Option<u64>)>,
    /// The Worker credential each right was acquired under, if one (§18); absent: the
    /// unrestricted token.
    pub right_credentials: std::collections::BTreeMap<Cre, String>,
    pub executable: Vec<Cre>,
}

/// The committed data of an exposed executor (`Engine::exposed_data`); `data` is `None` once it
/// has ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExposedData {
    pub generation: u64,
    pub journal_length: u64,
    pub data: Option<Payload>,
}

/// Every alias and the executor it names, ascending by alias, with the generation, read together
/// (`Engine::exposures`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExposureListing {
    pub generation: u64,
    pub exposures: Vec<(String, Cre)>,
}

/// The executors and channels of `Replay(M0, J≤prefix)` (E5), with the current generation and
/// journal length, read together (`Engine::state_at`). Rights, leases and `Issued` are not part of
/// it: they are not recorded in the journal, so a past prefix does not determine them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateAtPrefix {
    pub generation: u64,
    pub journal_length: u64,
    pub prefix: u64,
    pub executors: Vec<(Cre, Payload)>,
    pub channels: Vec<SnapshotChannel>,
}

/// Records with the journal's position, read together (`Engine::journal_page`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JournalPage {
    pub generation: u64,
    pub journal_length: u64,
    /// `(index, record)`, from the requested index on.
    pub records: Vec<(u64, Record)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnapshotChannel {
    pub name: ChannelName,
    pub identity: Ref,
    pub plus: (Cre, Payload),
    pub minus: (Cre, Payload),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnapshotRight {
    pub executor: Cre,
    pub worker: String,
    pub x: u64,
    pub n: u64,
    pub view: View,
    pub observed_at: u64,
}

/// Errors (engine.md §17), each of one class ([`ErrorClass`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EngineError {
    NotLive,
    RightHeld,
    NotExecutable,
    StaleRight,
    IllegalStep(IllegalStep),
    /// A legal execution beyond a limit of the representation; nothing applied.
    LimitExceeded(LimitExceeded),
    BadPrefix,
    /// The point or record is below the horizon (engine.md §3.7); nothing happened.
    BeyondRetention {
        horizon: u64,
    },
    /// A guarded restore found another generation than expected; nothing happened.
    GenerationChanged {
        generation: u64,
    },
    UnknownAlias,
    UnknownInput,
    AliasInUse,
    /// A defensive check failed: an Engine or Store defect, never a conflict.
    RealizationFailed {
        step: usize,
        check: &'static str,
    },
    /// `next_right` (or the physical counter `next_seq`) reached its bound; nothing issued.
    RightsExhausted,
    StoreUnavailable(String),
    OutcomeUnknown(String),
    InvalidInitialConfig(String),
    /// The request's Worker credential is disabled or unknown (§18): refused, nothing happened.
    CredentialDisabled {
        credential: String,
    },
    /// The right was acquired under another Worker credential (or the unrestricted token) than the
    /// request's (§18): no credential uses another's right. Refused, nothing happened.
    OtherCredential,
    /// An acquire of an executor whose class is outside the request credential's classes (§18), checked
    /// in the acquire's transaction. Refused, nothing happened.
    OutOfScope,
    /// `add_credential`: the name was used before, by another credential, or the token is another
    /// credential's (§18). Nothing happened.
    CredentialExists,
    /// No credential of that name (§18).
    UnknownCredential,
    /// A credential's name, token digest or classes outside their forms (§18).
    InvalidCredential(String),
    /// The store is empty, of another format, or its content violates the format.
    Corrupt(String),
    /// `verify` found the materialized state different from the replayed journal.
    VerifyFailed(String),
}

/// The class of an error (engine.md §17). A caller acts on the class, not on the code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorClass {
    /// A premise of the formal transition fails (D6, D3, E6, K4, K5): the request is not a step of
    /// the model here. Nothing happened.
    Refused,
    /// The right named is not held (any more): ended by release, revoke, lease expiry, restore or
    /// `term`. Nothing happened.
    InvalidRight,
    /// A legal step whose result the representation cannot hold. Nothing happened.
    RepresentationLimit,
    /// A finite resource of the implementation is used up (right identities, event numbers).
    /// Nothing happened.
    ResourceExhausted,
    /// The Store did not commit: nothing happened; the request may be retried.
    Unavailable,
    /// The request may or may not have taken effect; settle it before anything else.
    Uncertain,
    /// An Engine or Store defect was detected. A transition may have applied (`Corrupt`).
    Defect,
}

impl EngineError {
    /// The error's class. Exhaustive: a new error must be given one.
    pub fn class(&self) -> ErrorClass {
        match self {
            EngineError::NotLive
            | EngineError::RightHeld
            | EngineError::NotExecutable
            | EngineError::IllegalStep(_)
            | EngineError::BadPrefix
            | EngineError::BeyondRetention { .. }
            | EngineError::GenerationChanged { .. }
            | EngineError::UnknownAlias
            | EngineError::UnknownInput
            | EngineError::AliasInUse
            | EngineError::InvalidInitialConfig(_)
            | EngineError::CredentialDisabled { .. }
            | EngineError::OtherCredential
            | EngineError::OutOfScope
            | EngineError::CredentialExists
            | EngineError::UnknownCredential
            | EngineError::InvalidCredential(_) => ErrorClass::Refused,
            EngineError::StaleRight => ErrorClass::InvalidRight,
            EngineError::LimitExceeded(_) => ErrorClass::RepresentationLimit,
            EngineError::RightsExhausted => ErrorClass::ResourceExhausted,
            EngineError::StoreUnavailable(_) => ErrorClass::Unavailable,
            EngineError::OutcomeUnknown(_) => ErrorClass::Uncertain,
            EngineError::RealizationFailed { .. }
            | EngineError::Corrupt(_)
            | EngineError::VerifyFailed(_) => ErrorClass::Defect,
        }
    }

    /// The API's code (api.md §3).
    pub fn code(&self) -> &'static str {
        match self {
            EngineError::NotLive => "not_live",
            EngineError::RightHeld => "right_held",
            EngineError::NotExecutable => "not_executable",
            EngineError::StaleRight => "stale_right",
            EngineError::IllegalStep(_) => "illegal_step",
            EngineError::LimitExceeded(_) => "limit_exceeded",
            EngineError::BadPrefix => "bad_prefix",
            EngineError::BeyondRetention { .. } => "beyond_retention",
            EngineError::GenerationChanged { .. } => "generation_changed",
            EngineError::UnknownAlias => "unknown_alias",
            EngineError::UnknownInput => "unknown_input",
            EngineError::AliasInUse => "alias_in_use",
            EngineError::RealizationFailed { .. } => "realization_failed",
            EngineError::RightsExhausted => "rights_exhausted",
            EngineError::StoreUnavailable(_) => "store_unavailable",
            EngineError::OutcomeUnknown(_) => "outcome_unknown",
            EngineError::InvalidInitialConfig(_) => "invalid_initial_config",
            EngineError::CredentialDisabled { .. }
            | EngineError::OtherCredential
            | EngineError::OutOfScope => "forbidden",
            EngineError::CredentialExists => "exists",
            EngineError::UnknownCredential => "unknown_credential",
            EngineError::InvalidCredential(_) => "invalid_credential",
            // No API code of its own: the transition may have applied (a commit whose checkpoint
            // failed, engine.md §9), so the server answers `503 outcome_unknown` and stops (api.md
            // §2.1, store.md §3).
            EngineError::Corrupt(_) | EngineError::VerifyFailed(_) => "internal",
        }
    }
}

impl From<StoreFault> for EngineError {
    fn from(fault: StoreFault) -> Self {
        match fault.kind {
            crate::store::FaultKind::Unavailable => EngineError::StoreUnavailable(fault.message),
            crate::store::FaultKind::Corrupt => EngineError::Corrupt(fault.message),
        }
    }
}

impl From<TxError<EngineError>> for EngineError {
    fn from(error: TxError<EngineError>) -> Self {
        match error {
            TxError::Aborted(error) => error,
            TxError::Unavailable(message) => EngineError::StoreUnavailable(message),
            TxError::Indeterminate(message) => EngineError::OutcomeUnknown(message),
            TxError::Corrupt(message) => EngineError::Corrupt(message),
        }
    }
}

impl From<crate::cbor::DecodeError> for EngineError {
    fn from(error: crate::cbor::DecodeError) -> Self {
        EngineError::Corrupt(format!("stored value does not decode: {error:?}"))
    }
}

/// The Engine's own parameters (`architecture.md` §6). The defaults give a complete Engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineConfig {
    /// Write a checkpoint after a commit when the journal has grown by this many records since
    /// the last one (§9); `0`: never (restore and `verify` replay from `M0`).
    pub checkpoint_interval_records: u64,
    /// Derives offer classes for type-aware acquire (§7.1).
    pub classifier: crate::scheduler::Classifier,
}

impl EngineConfig {
    /// The default checkpoint interval, from the Phase 5 measurements
    /// (`docs/measurements/phase-5.md`): a restore replays at most this many records (tens of
    /// milliseconds), and a checkpoint of even 100 000 executors costs about 2 % of the commits
    /// that make it due on a disk with ≈ 1 ms `fsync` (it holds the writer for its duration).
    pub const DEFAULT_CHECKPOINT_INTERVAL_RECORDS: u64 = 10_000;
}

impl Default for EngineConfig {
    fn default() -> Self {
        Self {
            checkpoint_interval_records: Self::DEFAULT_CHECKPOINT_INTERVAL_RECORDS,
            classifier: crate::scheduler::Classifier::NONE,
        }
    }
}
