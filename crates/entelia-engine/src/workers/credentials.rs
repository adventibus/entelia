//! Worker credentials (engine.md §18): which Worker a request is from, and what a credential is. The
//! rights acquired under a disabled credential are ended by the kernel, in the same transaction.

use std::collections::BTreeSet;

use crate::clock::Clock;
use crate::inspection::summary;
use crate::kernel::Engine;
use crate::notify::Notifier;
use crate::scheduler::Classifier;
use crate::scheduler::Scheduler;
use crate::store::{CredentialRow, ExecutorRow, Meta, ReadTx, RightRow, Store, WorkerWrite};
use crate::types::{Credential, CredentialAdded, EngineError};

/// The Worker credential of a request (§18), checked inside the caller's transaction: `None` (the
/// unrestricted token) or an enabled credential; otherwise `CredentialDisabled`.
pub(crate) fn enabled<T: ReadTx + ?Sized>(tx: &T, credential: Option<&str>) -> Result<(), EngineError> {
    let Some(name) = credential else { return Ok(()) };
    match tx.credential(name)? {
        Some(row) if row.disabled.is_none() => Ok(()),
        _ => Err(EngineError::CredentialDisabled { credential: name.to_string() }),
    }
}

/// Scope (§18): a credential with classes acquires only executors of those classes, checked in the acquire's
/// transaction on the executor as it is then (a program may change its data, and so its class, between any
/// earlier look and the acquire). The unrestricted token and a credential without classes: any class.
pub(crate) fn in_scope<T: ReadTx + ?Sized>(
    tx: &T,
    credential: Option<&str>,
    class: Option<&str>,
) -> Result<(), EngineError> {
    let Some(name) = credential else { return Ok(()) };
    match tx.credential(name)?.and_then(|row| row.classes) {
        Some(classes) if !class.is_some_and(|c| classes.iter().any(|k| k == c)) => {
            Err(EngineError::OutOfScope)
        }
        _ => Ok(()),
    }
}

/// The classes an offered acquire under `credential` chooses from (§18), read in the acquire's
/// transaction: the request's, narrowed to the credential's classes if it has any (none asked: all
/// of the credential's). The unrestricted token and a credential without classes: the request's.
pub(crate) fn offer_classes<T: ReadTx + ?Sized>(
    tx: &T,
    credential: Option<&str>,
    requested: Option<&[String]>,
) -> Result<Option<Vec<String>>, EngineError> {
    let scope = match credential {
        Some(name) => tx.credential(name)?.and_then(|row| row.classes),
        None => None,
    };
    Ok(match (scope, requested) {
        (None, r) => r.map(<[String]>::to_vec),
        (Some(scope), None) => Some(scope),
        (Some(scope), Some(r)) => Some(r.iter().filter(|c| scope.contains(c)).cloned().collect()),
    })
}

/// Provenance (§18): a held right is used only under the credential it was acquired under, the
/// unrestricted token's rights only with that token. Checked after [`enabled`], so the
/// credential is enabled as well. (A disable revokes the rights under it in its own transaction.)
pub(crate) fn acquired_under(credential: Option<&str>, right: &RightRow) -> Result<(), EngineError> {
    if right.credential.as_deref() == credential { Ok(()) } else { Err(EngineError::OtherCredential) }
}

/// Adds an enabled credential, or finds the same one there (`Engine::add_credential`).
pub(crate) fn add<W: WorkerWrite + ?Sized>(
    tx: &mut W,
    name: &str,
    token_sha256: &[u8],
    classes: Option<&[String]>,
    now: u64,
) -> Result<CredentialAdded, EngineError> {
    let classes = classes.map(|c| c.iter().cloned().collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>());
    if let Some(existing) = tx.credential(name)? {
        if existing.token_sha256 == token_sha256 && existing.classes == classes {
            return Ok(CredentialAdded { credential: with_rights(tx, existing)?, created: false });
        }
        return Err(EngineError::CredentialExists);
    }
    if tx.credential_by_token(token_sha256)?.is_some() {
        return Err(EngineError::CredentialExists);
    }
    let row = CredentialRow {
        name: name.to_string(),
        token_sha256: token_sha256.to_vec(),
        classes,
        added: now,
        disabled: None,
    };
    tx.put_credential(&row)?;
    Ok(CredentialAdded { credential: with_rights(tx, row)?, created: true })
}

/// Marks an enabled credential disabled, for good. Returns the rights held under it, which the
/// caller ends in the same transaction.
pub(crate) fn disable<W: WorkerWrite + ?Sized>(
    tx: &mut W,
    row: &mut CredentialRow,
    now: u64,
) -> Result<Vec<RightRow>, EngineError> {
    row.disabled = Some(now);
    tx.put_credential(row)?;
    Ok(tx.rights_of_credential(&row.name)?)
}

/// A scoped credential acquires by the executor's stored class (§7.1, §18), so a class that is not
/// its data's is `Corrupt`: never an acquire outside the scope. Classes that another classifier
/// computed are that one's (§7.1: the Engine that opens the store classifies them again).
pub(crate) fn check_class(
    meta: &Meta,
    classifier: Classifier,
    row: &ExecutorRow,
    data: &crate::Payload,
) -> Result<(), EngineError> {
    if meta.classifier == classifier.id && row.class != (classifier.classify)(data) {
        return Err(EngineError::Corrupt(format!("the class of {:?} is not its data's", row.cre)));
    }
    Ok(())
}

/// A credential's forms (§18): a name of 1 to 64 characters without `/`, a 32-byte digest, and
/// classes, if any, 1 to 64 of 1 to 256 bytes each.
pub(crate) fn check_form(
    name: &str,
    token_sha256: &[u8],
    classes: Option<&[String]>,
) -> Result<(), EngineError> {
    let invalid = |m: &str| Err(EngineError::InvalidCredential(m.into()));
    if name.is_empty() || name.chars().count() > 64 || name.contains('/') {
        return invalid("name: 1 to 64 characters, no '/'");
    }
    if token_sha256.len() != 32 {
        return invalid("token_sha256: 32 bytes");
    }
    if let Some(classes) = classes {
        if classes.is_empty() || classes.len() > 64 || classes.iter().any(|c| c.is_empty() || c.len() > 256) {
            return invalid("classes: 1 to 64, each 1 to 256 bytes");
        }
    }
    Ok(())
}

/// A credential row with the rights held under it.
pub(crate) fn with_rights<T: ReadTx + ?Sized>(tx: &T, row: CredentialRow) -> Result<Credential, EngineError> {
    let rights = tx.rights_of_credential(&row.name)?.into_iter().map(summary).collect();
    Ok(Credential {
        name: row.name,
        token_sha256: row.token_sha256,
        classes: row.classes,
        added: row.added,
        disabled: row.disabled,
        rights,
    })
}

impl<S: Store, C: Clock, N: Notifier, P: Scheduler> Engine<S, C, N, P> {
    /// Every Worker credential, ascending by name, with the rights held under it, in one read
    /// transaction.
    pub fn credentials(&self) -> Result<Vec<Credential>, EngineError> {
        self.read(|tx| tx.credentials()?.into_iter().map(|row| with_rights(tx, row)).collect())
    }

    /// The credential whose token has this SHA-256 digest, if any (enabled or disabled).
    pub fn credential_for_token(&self, token_sha256: &[u8]) -> Result<Option<CredentialRow>, EngineError> {
        self.read(|tx| Ok(tx.credential_by_token(token_sha256)?))
    }
}
