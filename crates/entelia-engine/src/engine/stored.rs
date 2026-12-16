//! The Engine's values in Store rows (engine.md §1.3, §2): encoding to and from the opaque bytes,
//! the resource state of a write transaction as [`Resources`] (so realization and replay change
//! the Store through `realization::change::apply`), `Observe` over any transaction, and the
//! encoding of a whole resource state (`M0`, later checkpoints).

use std::collections::BTreeMap;

use crate::cbor::{self, DecodeError, Item};
use crate::encoding::{EngineValue, array, fixed};
use crate::resources::{Channel, End, MemoryResources, Resources};
use crate::scheduler::Classifier;
use crate::store::{ChannelRow, ExecutorRow, ReadTx, StoreFault, WriteTx};
use crate::value::{ChannelName, Context, Cre, Endpoint, Identity, Payload, RealizedStep, Sign};

pub fn decode<T: EngineValue>(bytes: &[u8], what: &str) -> Result<T, StoreFault> {
    T::decode(bytes).map_err(|error| StoreFault::corrupt(format!("stored {what} does not decode: {error:?}")))
}

pub fn channel_row(channel: &Channel) -> ChannelRow {
    ChannelRow {
        name: channel.name,
        identity: channel.identity.encode(),
        plus_owner: channel.plus.owner,
        plus_h: channel.plus.h.encode(),
        minus_owner: channel.minus.owner,
        minus_h: channel.minus.h.encode(),
    }
}

pub fn channel(row: &ChannelRow) -> Result<Channel, StoreFault> {
    Ok(Channel {
        name: row.name,
        identity: decode(&row.identity, "channel identity")?,
        plus: End { owner: row.plus_owner, h: decode(&row.plus_h, "payload")? },
        minus: End { owner: row.minus_owner, h: decode(&row.minus_h, "payload")? },
    })
}

/// A new executor's row: executable, no declaration, no offer metadata yet (the Engine reports
/// its `Created` event in the same transaction), its class from `classifier` (§7.1).
pub fn new_executor(cre: Cre, data: &Payload, classifier: Classifier) -> ExecutorRow {
    ExecutorRow {
        cre,
        data: data.encode(),
        decl: None,
        executable: true,
        offer_key: None,
        not_before: None,
        sched_state: Vec::new(),
        touched: false,
        last_acquired: None,
        class: (classifier.classify)(data),
    }
}

/// `Observe(cre)` (D2): the executor's data, every endpoint it owns, and each one's incoming
/// payload `h(p̄)`, read from one transaction. `None` if the executor is not live.
pub fn observe<T: ReadTx + ?Sized>(tx: &T, cre: &Cre) -> Result<Option<Context>, StoreFault> {
    let Some(row) = tx.executor(cre)? else { return Ok(None) };
    let mut endpoints = BTreeMap::new();
    for row in tx.channels_of(cre)? {
        let channel = channel(&row)?;
        for sign in [Sign::Plus, Sign::Minus] {
            if channel.end(sign).owner == *cre {
                endpoints.insert(Endpoint::new(channel.name, sign), channel.end(sign.flip()).h.clone());
            }
        }
    }
    Ok(Some(Context { data: decode(&row.data, "data")?, endpoints }))
}

/// The resource state of a write transaction. Writing an executor's data keeps the rest of its
/// row and classifies it again; a new executor gets [`new_executor`].
pub struct StoreResources<'a, W: ?Sized>(pub &'a mut W, pub Classifier);

impl<W: WriteTx + ?Sized> Resources for StoreResources<'_, W> {
    type Error = StoreFault;

    fn executor(&self, cre: &Cre) -> Result<Option<Payload>, StoreFault> {
        self.0.executor(cre)?.map(|row| decode(&row.data, "data")).transpose()
    }

    fn put_executor(&mut self, cre: &Cre, data: &Payload) -> Result<(), StoreFault> {
        let row = match self.0.executor(cre)? {
            Some(row) => ExecutorRow { data: data.encode(), class: (self.1.classify)(data), ..row },
            None => new_executor(*cre, data, self.1),
        };
        self.0.put_executor(&row)
    }

    fn delete_executor(&mut self, cre: &Cre) -> Result<(), StoreFault> {
        self.0.delete_executor(cre)
    }

    fn channel(&self, name: &ChannelName) -> Result<Option<Channel>, StoreFault> {
        self.0.channel(name)?.as_ref().map(channel).transpose()
    }

    fn put_channel(&mut self, c: &Channel) -> Result<(), StoreFault> {
        self.0.put_channel(&channel_row(c))
    }

    fn delete_channel(&mut self, name: &ChannelName) -> Result<(), StoreFault> {
        self.0.delete_channel(name)
    }

    fn channels_of(&self, cre: &Cre) -> Result<Vec<Channel>, StoreFault> {
        self.0.channels_of(cre)?.iter().map(channel).collect()
    }
}

/// The realized steps of a record, as stored: `[step…]`.
pub fn encode_steps(steps: &[RealizedStep]) -> Vec<u8> {
    cbor::encode(&Item::Array(steps.iter().map(EngineValue::to_item).collect()))
}

pub fn decode_steps(bytes: &[u8]) -> Result<Vec<RealizedStep>, StoreFault> {
    let item = cbor::decode(bytes).map_err(|e| StoreFault::corrupt(format!("stored steps: {e:?}")))?;
    let steps = array(&item, "steps")
        .and_then(|items| items.iter().map(RealizedStep::from_item).collect::<Result<Vec<_>, _>>());
    steps.map_err(|e| StoreFault::corrupt(format!("stored steps: {e:?}")))
}

/// A whole resource state: `[[[cre, data]…], [[name, identity, plus owner, plus h, minus
/// owner, minus h]…]]`, in key order.
pub fn encode_state(state: &MemoryResources) -> Vec<u8> {
    cbor::encode(&state_item(state))
}

fn state_item(state: &MemoryResources) -> Item {
    let executors =
        state.executors.iter().map(|(cre, data)| Item::Array(vec![cre.to_item(), data.to_item()]));
    let channels = state.channels.values().map(|c| {
        Item::Array(vec![
            c.name.to_item(),
            c.identity.to_item(),
            c.plus.owner.to_item(),
            c.plus.h.to_item(),
            c.minus.owner.to_item(),
            c.minus.h.to_item(),
        ])
    });
    Item::Array(vec![Item::Array(executors.collect()), Item::Array(channels.collect())])
}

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

pub fn decode_state(bytes: &[u8]) -> Result<MemoryResources, DecodeError> {
    state_from_item(&cbor::decode(bytes)?)
}

fn state_from_item(item: &Item) -> Result<MemoryResources, DecodeError> {
    let [executors, channels] = fixed(item, "state")?;
    let mut state = MemoryResources::default();
    for item in array(executors, "state executors")? {
        let [cre, data] = fixed(item, "state executor")?;
        let cre = Identity::from_item(cre)?;
        if state.executors.insert(cre, Payload::from_item(data)?).is_some() {
            return Err(DecodeError::Shape("state: duplicate executor"));
        }
    }
    for item in array(channels, "state channels")? {
        let [name, identity, po, ph, mo, mh] = fixed(item, "state channel")?;
        let channel = Channel {
            name: ChannelName::from_item(name)?,
            identity: Identity::from_item(identity)?,
            plus: End { owner: Identity::from_item(po)?, h: Payload::from_item(ph)? },
            minus: End { owner: Identity::from_item(mo)?, h: Payload::from_item(mh)? },
        };
        if state.channels.insert(channel.name, channel).is_some() {
            return Err(DecodeError::Shape("state: duplicate channel"));
        }
    }
    Ok(state)
}
