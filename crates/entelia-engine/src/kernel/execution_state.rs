//! `Executable` (engine.md §6): whether an executor can run. It can unless its context is the one
//! it declared finished. This is the only place that works it out, and that decides whether an
//! executor can be offered: executable, and no right held.

use crate::EngineValue;
use crate::execution::resources::{MemoryResources, context, infallible};
use crate::execution::stored::observe;
use crate::store::{ExecutorRow, LogicalWrite, ReadTx};
use crate::types::EngineError;
use crate::value::{Context, Cre};

use super::corrupt;

/// `executable(a) ⇔ decl(a) = none ∨ enc(ctx(a)) ≠ decl(a)` (§6.1), on a replayed state.
pub(crate) fn by_definition(state: &MemoryResources, cre: &Cre, decl: Option<&Context>) -> bool {
    match decl {
        None => true,
        Some(decl) => infallible(context(state, cre)).is_none_or(|ctx| ctx.encode() != decl.encode()),
    }
}

/// The actor of a commit with steps declares nothing: it can run again.
pub(super) fn executed<W: LogicalWrite + ?Sized>(tx: &mut W, actor: &Cre) -> Result<(), EngineError> {
    let row = live(tx, actor)?;
    tx.put_executor(&ExecutorRow { decl: None, executable: true, ..row })?;
    Ok(())
}

/// The actor of an empty commit declares `decl`, its view (encoded): it can run only if its
/// context is another one by now.
pub(super) fn declared<W: LogicalWrite + ?Sized>(
    tx: &mut W,
    actor: &Cre,
    decl: Vec<u8>,
) -> Result<(), EngineError> {
    let row = live(tx, actor)?;
    let executable = encoded_context(tx, actor)? != decl;
    tx.put_executor(&ExecutorRow { decl: Some(decl), executable, ..row })?;
    Ok(())
}

/// Another executor's commit may have changed the context of `cre`. Returns whether that made it
/// offerable: it could not run before, it can now, and no right is held. `None`: it has ended.
pub(super) fn touched<W: LogicalWrite + ?Sized>(tx: &mut W, cre: &Cre) -> Result<Option<bool>, EngineError> {
    let Some(row) = tx.executor(cre)? else { return Ok(None) };
    let executable = match &row.decl {
        Some(decl) => encoded_context(tx, cre)? != *decl,
        None => true,
    };
    let became = executable && !row.executable;
    tx.put_executor(&ExecutorRow { executable, touched: true, ..row })?;
    Ok(Some(became && tx.right(cre)?.is_none()))
}

/// A Worker acquired `row`'s executor: it is as if nothing had touched it since.
pub(super) fn acquired<W: LogicalWrite + ?Sized>(
    tx: &mut W,
    row: ExecutorRow,
    now: u64,
) -> Result<(), EngineError> {
    tx.put_executor(&ExecutorRow { last_acquired: Some(now), touched: false, ..row })?;
    Ok(())
}

/// Whether `cre` can be offered: it is live, executable and not held.
pub(super) fn offerable<T: ReadTx + ?Sized>(tx: &T, cre: &Cre) -> Result<bool, EngineError> {
    Ok(tx.executor(cre)?.is_some_and(|row| row.executable) && tx.right(cre)?.is_none())
}

fn live<T: ReadTx + ?Sized>(tx: &T, cre: &Cre) -> Result<ExecutorRow, EngineError> {
    tx.executor(cre)?.ok_or_else(|| corrupt("the actor of a commit is not live"))
}

fn encoded_context<T: ReadTx + ?Sized>(tx: &T, cre: &Cre) -> Result<Vec<u8>, EngineError> {
    Ok(observe(tx, cre)?.ok_or_else(|| corrupt("an executor vanished inside its transaction"))?.encode())
}
