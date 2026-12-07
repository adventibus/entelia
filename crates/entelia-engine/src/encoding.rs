//! The Engine-values encoding (engine.md §1.3): each stored value as a positional CBOR array in
//! the canonical orders of §1.2. Encoding is deterministic by construction; decoding accepts only
//! canonical forms, so bytes and values correspond one to one and contexts compare by bytes (§6.1).

use std::collections::BTreeMap;

use crate::cbor::{self, DecodeError, Item};
use crate::value::{ChannelName, Context, Endpoint, Identity, Payload, RealizedStep, Record, Sign};

/// A value with an Engine-values encoding.
pub trait EngineValue: Sized {
    fn to_item(&self) -> Item;
    fn from_item(item: &Item) -> Result<Self, DecodeError>;

    fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_item())
    }

    fn decode(bytes: &[u8]) -> Result<Self, DecodeError> {
        Self::from_item(&cbor::decode(bytes)?)
    }
}

impl EngineValue for Payload {
    /// `[[msg, count], …]`
    fn to_item(&self) -> Item {
        Item::Array(
            self.iter()
                .map(|(message, count)| Item::Array(vec![Item::Bytes(message.clone()), Item::Uint(count)]))
                .collect(),
        )
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        let mut pairs = Vec::new();
        for pair in array(item, "payload")? {
            let [message, count] = fixed(pair, "payload entry")?;
            let message = bytes(message, "message")?;
            let count = uint(count, "count")?;
            if count == 0 {
                return Err(DecodeError::NotCanonical("payload count 0"));
            }
            if pairs.last().is_some_and(|(previous, _): &(Vec<u8>, u64)| previous >= message) {
                return Err(DecodeError::NotCanonical("payload messages not ascending and distinct"));
            }
            pairs.push((message.clone(), count));
        }
        Payload::from_pairs(pairs).map_err(|_| DecodeError::NotCanonical("payload"))
    }
}

impl EngineValue for ChannelName {
    /// `[0, k]` / `[1, x, n, i]`
    fn to_item(&self) -> Item {
        match *self {
            ChannelName::Init(k) => uints(&[0, k]),
            ChannelName::Alloc { x, n, i } => uints(&[1, x, n, i]),
        }
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        match tagged(item, "channel name")? {
            (0, [k]) => Ok(ChannelName::Init(uint(k, "k")?)),
            (1, [x, n, i]) => Ok(ChannelName::Alloc { x: uint(x, "x")?, n: uint(n, "n")?, i: uint(i, "i")? }),
            _ => Err(DecodeError::Shape("channel name")),
        }
    }
}

impl EngineValue for Sign {
    /// `0` for `+`, `1` for `−`
    fn to_item(&self) -> Item {
        Item::Uint(match self {
            Sign::Plus => 0,
            Sign::Minus => 1,
        })
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        match uint(item, "sign")? {
            0 => Ok(Sign::Plus),
            1 => Ok(Sign::Minus),
            _ => Err(DecodeError::Shape("sign")),
        }
    }
}

impl EngineValue for Endpoint {
    /// `[chan, sign]`
    fn to_item(&self) -> Item {
        Item::Array(vec![self.chan.to_item(), self.sign.to_item()])
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        let [chan, sign] = fixed(item, "endpoint")?;
        Ok(Endpoint { chan: ChannelName::from_item(chan)?, sign: Sign::from_item(sign)? })
    }
}

impl EngineValue for Identity {
    /// `[0, k]` / `[1, η, i, s]`
    fn to_item(&self) -> Item {
        match *self {
            Identity::Gen(k) => uints(&[0, k]),
            Identity::At { generation, record, step } => uints(&[1, generation, record, step]),
        }
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        match tagged(item, "identity")? {
            (0, [k]) => Ok(Identity::Gen(uint(k, "k")?)),
            (1, [generation, record, step]) => Ok(Identity::At {
                generation: uint(generation, "generation")?,
                record: uint(record, "record")?,
                step: uint(step, "step")?,
            }),
            _ => Err(DecodeError::Shape("identity")),
        }
    }
}

impl EngineValue for Context {
    /// `[data, [[endpoint, incoming], …]]`, endpoints ascending, an empty incoming kept as `[]`.
    fn to_item(&self) -> Item {
        let endpoints = self
            .endpoints
            .iter()
            .map(|(endpoint, incoming)| Item::Array(vec![endpoint.to_item(), incoming.to_item()]))
            .collect();
        Item::Array(vec![self.data.to_item(), Item::Array(endpoints)])
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        let [data, endpoints] = fixed(item, "context")?;
        let mut map = BTreeMap::new();
        let mut previous: Option<Endpoint> = None;
        for entry in array(endpoints, "context endpoints")? {
            let [endpoint, incoming] = fixed(entry, "context endpoint")?;
            let endpoint = Endpoint::from_item(endpoint)?;
            if previous.is_some_and(|previous| previous >= endpoint) {
                return Err(DecodeError::NotCanonical("context endpoints not ascending and distinct"));
            }
            previous = Some(endpoint);
            map.insert(endpoint, Payload::from_item(incoming)?);
        }
        Ok(Context { data: Payload::from_item(data)?, endpoints: map })
    }
}

impl EngineValue for RealizedStep {
    /// `[tag, fields…]`, tags `0 comp, 1 write, 2 read, 3 spawn, 4 dup, 5 xfer, 6 redc, 7 rede`.
    fn to_item(&self) -> Item {
        let (tag, fields): (u64, Vec<Item>) = match self {
            RealizedStep::Comp { actor, data } => (0, vec![actor.to_item(), data.to_item()]),
            RealizedStep::Write { p, d0, v } => (1, vec![p.to_item(), d0.to_item(), v.to_item()]),
            RealizedStep::Read { q, u, v } => (2, vec![q.to_item(), u.to_item(), v.to_item()]),
            RealizedStep::Spawn { actor, child, v, e, sigma } => {
                (3, vec![actor.to_item(), child.to_item(), v.to_item(), e.to_item(), sigma.to_item()])
            }
            RealizedStep::Dup { actor, target, q, f, sigma } => {
                (4, vec![actor.to_item(), target.to_item(), q.to_item(), f.to_item(), sigma.to_item()])
            }
            RealizedStep::Xfer { p, q, target } => (5, vec![p.to_item(), q.to_item(), target.to_item()]),
            RealizedStep::Redc { e } => (6, vec![e.to_item()]),
            RealizedStep::Rede { actor } => (7, vec![actor.to_item()]),
        };
        Item::Array([vec![Item::Uint(tag)], fields].concat())
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        use RealizedStep as S;
        Ok(match tagged(item, "realized step")? {
            (0, [a, d]) => S::Comp { actor: Identity::from_item(a)?, data: Payload::from_item(d)? },
            (1, [p, d0, v]) => S::Write {
                p: Endpoint::from_item(p)?,
                d0: Payload::from_item(d0)?,
                v: Payload::from_item(v)?,
            },
            (2, [q, u, v]) => {
                S::Read { q: Endpoint::from_item(q)?, u: Payload::from_item(u)?, v: Payload::from_item(v)? }
            }
            (3, [a, c, v, e, s]) => S::Spawn {
                actor: Identity::from_item(a)?,
                child: Identity::from_item(c)?,
                v: Payload::from_item(v)?,
                e: ChannelName::from_item(e)?,
                sigma: Sign::from_item(s)?,
            },
            (4, [a, c, q, f, s]) => S::Dup {
                actor: Identity::from_item(a)?,
                target: Identity::from_item(c)?,
                q: Endpoint::from_item(q)?,
                f: ChannelName::from_item(f)?,
                sigma: Sign::from_item(s)?,
            },
            (5, [p, q, c]) => S::Xfer {
                p: Endpoint::from_item(p)?,
                q: Endpoint::from_item(q)?,
                target: Identity::from_item(c)?,
            },
            (6, [e]) => S::Redc { e: ChannelName::from_item(e)? },
            (7, [a]) => S::Rede { actor: Identity::from_item(a)? },
            _ => return Err(DecodeError::Shape("realized step")),
        })
    }
}

impl EngineValue for Record {
    /// `[η, actor, [steps…], decl or null]`; `decl` is present iff the steps are empty.
    fn to_item(&self) -> Item {
        Item::Array(vec![
            Item::Uint(self.generation),
            self.actor.to_item(),
            Item::Array(self.steps.iter().map(EngineValue::to_item).collect()),
            self.decl.as_ref().map_or(Item::Null, EngineValue::to_item),
        ])
    }

    fn from_item(item: &Item) -> Result<Self, DecodeError> {
        let [generation, actor, steps, decl] = fixed(item, "record")?;
        let steps = array(steps, "record steps")?
            .iter()
            .map(RealizedStep::from_item)
            .collect::<Result<Vec<_>, _>>()?;
        let decl = match decl {
            Item::Null => None,
            other => Some(Context::from_item(other)?),
        };
        if steps.is_empty() != decl.is_some() {
            return Err(DecodeError::Shape("record: decl present iff steps are empty"));
        }
        Ok(Record {
            generation: uint(generation, "generation")?,
            actor: Identity::from_item(actor)?,
            steps,
            decl,
        })
    }
}

pub(crate) fn uints(values: &[u64]) -> Item {
    Item::Array(values.iter().map(|value| Item::Uint(*value)).collect())
}

pub(crate) fn array<'a>(item: &'a Item, what: &'static str) -> Result<&'a [Item], DecodeError> {
    match item {
        Item::Array(items) => Ok(items),
        _ => Err(DecodeError::Shape(what)),
    }
}

pub(crate) fn fixed<'a, const N: usize>(
    item: &'a Item,
    what: &'static str,
) -> Result<&'a [Item; N], DecodeError> {
    array(item, what)?.try_into().map_err(|_| DecodeError::Shape(what))
}

/// An array whose first element is a variant tag.
pub(crate) fn tagged<'a>(item: &'a Item, what: &'static str) -> Result<(u64, &'a [Item]), DecodeError> {
    match array(item, what)? {
        [tag, rest @ ..] => Ok((uint(tag, what)?, rest)),
        [] => Err(DecodeError::Shape(what)),
    }
}

pub(crate) fn uint(item: &Item, what: &'static str) -> Result<u64, DecodeError> {
    match item {
        Item::Uint(value) => Ok(*value),
        _ => Err(DecodeError::Shape(what)),
    }
}

pub(crate) fn bytes<'a>(item: &'a Item, what: &'static str) -> Result<&'a Vec<u8>, DecodeError> {
    match item {
        Item::Bytes(bytes) => Ok(bytes),
        _ => Err(DecodeError::Shape(what)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ctx(data: &[(&str, u64)], endpoints: &[(Endpoint, &[(&str, u64)])]) -> Context {
        let payload = |pairs: &[(&str, u64)]| {
            Payload::from_pairs(pairs.iter().map(|(m, c)| (m.as_bytes().to_vec(), *c))).unwrap()
        };
        Context { data: payload(data), endpoints: endpoints.iter().map(|(e, h)| (*e, payload(h))).collect() }
    }

    #[test]
    fn equal_contexts_have_equal_bytes_and_unequal_ones_differ() {
        let a = Endpoint::new(ChannelName::Init(0), Sign::Plus);
        let b = Endpoint::new(ChannelName::Alloc { x: 1, n: 0, i: 3 }, Sign::Minus);
        let one = ctx(&[("s", 1)], &[(a, &[("m", 1), ("m", 1)]), (b, &[])]);
        let two = ctx(&[("s", 1)], &[(b, &[]), (a, &[("m", 2)])]);
        assert_eq!(one.encode(), two.encode());

        let differing = [
            ctx(&[("s", 1)], &[(a, &[("m", 1)]), (b, &[])]),
            ctx(&[("s", 1)], &[(a, &[("m", 2)])]),
            ctx(&[("s", 1)], &[(a.dual(), &[("m", 2)]), (b, &[])]),
            ctx(&[("t", 1)], &[(a, &[("m", 2)]), (b, &[])]),
        ];
        for other in differing {
            assert_ne!(one.encode(), other.encode());
        }
        assert_eq!(Context::decode(&one.encode()), Ok(one));
    }

    #[test]
    fn non_canonical_encodings_are_refused() {
        let unsorted = cbor::encode(&Item::Array(vec![
            Item::Array(vec![Item::Bytes(b"b".to_vec()), Item::Uint(1)]),
            Item::Array(vec![Item::Bytes(b"a".to_vec()), Item::Uint(1)]),
        ]));
        assert!(matches!(Payload::decode(&unsorted), Err(DecodeError::NotCanonical(_))));
        let zero = cbor::encode(&Item::Array(vec![Item::Array(vec![Item::Bytes(vec![]), Item::Uint(0)])]));
        assert!(matches!(Payload::decode(&zero), Err(DecodeError::NotCanonical(_))));
        let record_without_decl =
            Record { generation: 0, actor: Identity::Gen(0), steps: vec![], decl: None };
        assert!(matches!(Record::decode(&record_without_decl.encode()), Err(DecodeError::Shape(_))));
    }
}
