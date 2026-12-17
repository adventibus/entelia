//! Checkpoints (engine.md §9): the state at a journal index, so that a replay need not start at `M0`.
//! Derived data: when to write one, reading the state, its stored form, and installing it only if
//! the history it was read from is still there.

use std::collections::BTreeMap;

use crate::cbor::{self, DecodeError, Item};
use crate::encoding::{EngineValue, array, fixed};
use crate::execution::resources::MemoryResources;
use crate::execution::stored::{channel, decode, state_from_item, state_item};
use crate::kernel::meta;
use crate::store::{CheckpointRow, CheckpointWrite, ReadTx};
use crate::types::EngineError;
use crate::value::{Context, Cre, Identity};

/// Whether the journal, now `index` records long, has grown by `interval` records since the last
/// checkpoint; `0`: never.
pub(crate) fn due<T: ReadTx + ?Sized>(tx: &T, interval: u64, index: u64) -> Result<bool, EngineError> {
    if interval == 0 {
        return Ok(false);
    }
    let last = tx.checkpoint_at_or_before(index)?.map_or(0, |c| c.index);
    Ok(index - last >= interval)
}

/// The state at the end of the journal, as read for a checkpoint, and where that was.
pub(crate) struct AtEnd {
    generation: u64,
    index: u64,
    state: MemoryResources,
    decls: BTreeMap<Cre, Context>,
}

/// A checkpoint to install.
pub(crate) struct Checkpoint {
    generation: u64,
    row: CheckpointRow,
}

/// Reads the state for a checkpoint at the current journal length. `None`: none is needed at
/// length 0 (`M0` serves) or where one exists.
pub(crate) fn read<T: ReadTx + ?Sized>(tx: &T) -> Result<Option<AtEnd>, EngineError> {
    let meta = meta(tx)?;
    let index = meta.journal_length;
    if index == 0 || exists(tx, index)? {
        return Ok(None);
    }
    let mut state = MemoryResources::default();
    let mut decls = BTreeMap::new();
    for row in tx.all_executors()? {
        state.executors.insert(row.cre, decode(&row.data, "data")?);
        if let Some(decl) = &row.decl {
            decls.insert(row.cre, decode::<Context>(decl, "decl")?);
        }
    }
    for row in tx.all_channels()? {
        let c = channel(&row)?;
        state.channels.insert(c.name, c);
    }
    Ok(Some(AtEnd { generation: meta.generation, index, state, decls }))
}

impl AtEnd {
    /// The stored form; outside any transaction, so that no commit waits for it.
    pub(crate) fn encode(self) -> Checkpoint {
        let state = encode_checkpoint(self.index, &self.state, &self.decls);
        Checkpoint { generation: self.generation, row: CheckpointRow { index: self.index, state } }
    }
}

/// Writes the checkpoint, if the history it was read from is still the store's: not restored,
/// truncated or forgotten since, and no checkpoint there from another. Otherwise nothing.
pub(crate) fn install<W: CheckpointWrite + ?Sized>(tx: &mut W, c: &Checkpoint) -> Result<(), EngineError> {
    let (now, index) = (meta(tx)?, c.row.index);
    let same = now.generation == c.generation && now.horizon <= index && index <= now.journal_length;
    if same && !exists(tx, index)? {
        tx.put_checkpoint(&c.row)?;
    }
    Ok(())
}

fn exists<T: ReadTx + ?Sized>(tx: &T, index: u64) -> Result<bool, EngineError> {
    Ok(tx.checkpoint_at_or_before(index)?.is_some_and(|c| c.index == index))
}

// ---- the stored form ----------------------------------------------------------------------------

/// A checkpoint (engine.md §9): `[state, [[cre, decl]…]]`, the state as for `M0` and the declared
/// context of every live executor that has one, in identity order.
/// A checkpoint as stored (engine.md §9): `[index, content, sha256(index ‖ content)]`, where
/// `content` is the encoded `[state, decls]`. Every reader passes the index of the row it read: a
/// checkpoint whose bytes were damaged, or that is stored at another index than the one it was
/// written for, does not decode. A checkpoint that is well-formed and wrong (a defect that computed
/// a wrong state) is found by `verify`, which compares it with the replay.
pub fn encode_checkpoint(index: u64, state: &MemoryResources, decls: &BTreeMap<Cre, Context>) -> Vec<u8> {
    let decls = decls.iter().map(|(cre, decl)| Item::Array(vec![cre.to_item(), decl.to_item()]));
    let content = cbor::encode(&Item::Array(vec![state_item(state), Item::Array(decls.collect())]));
    seal_checkpoint(index, &content)
}

/// The stored form of a checkpoint's `content` at `index`. The store's upgrade to schema 7 seals
/// the base of a store written before checkpoints carried their index (store-sqlite.md §4.6).
pub fn seal_checkpoint(index: u64, content: &[u8]) -> Vec<u8> {
    let sum = checkpoint_sum(index, content);
    cbor::encode(&Item::Array(vec![Item::Uint(index), Item::Bytes(content.to_vec()), Item::Bytes(sum)]))
}

/// The `content` of a checkpoint stored at `index`, if it was sealed for that index and is intact.
pub fn checkpoint_content(index: u64, bytes: &[u8]) -> Result<Vec<u8>, DecodeError> {
    let item = cbor::decode(bytes)?;
    let [at, content, sum] = fixed(&item, "checkpoint")?;
    let (Item::Uint(at), Item::Bytes(content), Item::Bytes(sum)) = (at, content, sum) else {
        return Err(DecodeError::Shape("checkpoint: not [index, content, digest]"));
    };
    if *at != index {
        return Err(DecodeError::Shape("checkpoint: written for another index"));
    }
    if *sum != checkpoint_sum(index, content) {
        return Err(DecodeError::Shape("checkpoint: digest mismatch"));
    }
    Ok(content.clone())
}

fn checkpoint_sum(index: u64, content: &[u8]) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(index.to_be_bytes());
    h.update(content);
    h.finalize().to_vec()
}

pub fn decode_checkpoint(
    index: u64,
    bytes: &[u8],
) -> Result<(MemoryResources, BTreeMap<Cre, Context>), DecodeError> {
    let content = checkpoint_content(index, bytes)?;
    let item = cbor::decode(&content)?;
    let [state, decls] = fixed(&item, "checkpoint content")?;
    let state = state_from_item(state)?;
    let mut map = BTreeMap::new();
    for item in array(decls, "checkpoint decls")? {
        let [cre, decl] = fixed(item, "checkpoint decl")?;
        let cre = Identity::from_item(cre)?;
        if !state.executors.contains_key(&cre) {
            return Err(DecodeError::Shape("checkpoint: decl of an executor that is not live"));
        }
        if map.insert(cre, Context::from_item(decl)?).is_some() {
            return Err(DecodeError::Shape("checkpoint: duplicate decl"));
        }
    }
    Ok((state, map))
}
