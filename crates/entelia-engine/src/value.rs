//! Logical values (engine.md §1.1) in their canonical forms and orders (§1.2).
//!
//! Every type here orders itself canonically: the derived `Ord` follows the declaration order of
//! variants and fields, which is chosen to be the order of §1.2. Collections are `BTreeMap`s, so
//! a value has exactly one representation however it was built.

use std::collections::BTreeMap;
use std::fmt;

/// A message: a byte string, never decoded (K2.1, K4). `Vec<u8>` orders lexicographically with a
/// proper prefix first, which is the message order of §1.2.
pub type Message = Vec<u8>;

/// A finite multiset of messages (K2.1). Invariant: every count is at least 1.
#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Payload(BTreeMap<Message, u64>);

/// A payload operation whose result cannot be represented.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PayloadError {
    /// A count of 0 was given; a payload lists only messages it contains.
    ZeroCount,
    /// A count would exceed `u64::MAX`.
    CountOverflow,
}

impl Payload {
    /// The empty payload, `0`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Builds a payload from `(message, count)` pairs in any order, summing repeated messages.
    pub fn from_pairs(pairs: impl IntoIterator<Item = (Message, u64)>) -> Result<Self, PayloadError> {
        let mut payload = Self::new();
        for (message, count) in pairs {
            if count == 0 {
                return Err(PayloadError::ZeroCount);
            }
            payload.insert(message, count)?;
        }
        Ok(payload)
    }

    /// A payload of one message, once.
    pub fn single(message: impl Into<Message>) -> Self {
        Self(BTreeMap::from([(message.into(), 1)]))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The pairs in canonical order: messages ascending, distinct, counts ≥ 1.
    pub fn iter(&self) -> impl Iterator<Item = (&Message, u64)> {
        self.0.iter().map(|(message, count)| (message, *count))
    }

    /// How many times `message` occurs.
    pub fn count(&self, message: &[u8]) -> u64 {
        self.0.get(message).copied().unwrap_or(0)
    }

    /// `self + other`, the multiset union.
    pub fn checked_add(&self, other: &Payload) -> Result<Payload, PayloadError> {
        let mut sum = self.clone();
        for (message, count) in other.iter() {
            sum.insert(message.clone(), count)?;
        }
        Ok(sum)
    }

    /// `other ⊆ self` in the multiset order.
    pub fn contains(&self, other: &Payload) -> bool {
        other.iter().all(|(message, count)| self.count(message) >= count)
    }

    /// `self − other`, defined only when `other ⊆ self` (free-monoid cancellation, K2.1).
    pub fn checked_sub(&self, other: &Payload) -> Option<Payload> {
        let mut rest = self.clone();
        for (message, count) in other.iter() {
            let have = rest.count(message);
            match have.checked_sub(count)? {
                0 => {
                    rest.0.remove(message);
                }
                left => {
                    rest.0.insert(message.clone(), left);
                }
            }
        }
        Some(rest)
    }

    fn insert(&mut self, message: Message, count: u64) -> Result<(), PayloadError> {
        let entry = self.0.entry(message).or_insert(0);
        *entry = entry.checked_add(count).ok_or(PayloadError::CountOverflow)?;
        Ok(())
    }
}

impl fmt::Debug for Payload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map()
            .entries(self.iter().map(|(message, count)| (String::from_utf8_lossy(message), count)))
            .finish()
    }
}

/// A channel name (K3.1): `init(k)` for a channel of `M0`, `alloc(x, n, i)` for the channel
/// allocated at step `i` of the commit `(x, n)`. Order: every `init` before every `alloc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ChannelName {
    Init(u64),
    Alloc { x: u64, n: u64, i: u64 },
}

/// The sign of an endpoint. Order: `+` before `−`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sign {
    Plus,
    Minus,
}

impl Sign {
    pub fn flip(self) -> Sign {
        match self {
            Sign::Plus => Sign::Minus,
            Sign::Minus => Sign::Plus,
        }
    }
}

/// An endpoint `(chan, sign)` (M4). Order: by channel name, then sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Endpoint {
    pub chan: ChannelName,
    pub sign: Sign,
}

impl Endpoint {
    pub fn new(chan: ChannelName, sign: Sign) -> Self {
        Self { chan, sign }
    }

    /// `p̄`: the other end of the same channel.
    pub fn dual(self) -> Endpoint {
        Endpoint { chan: self.chan, sign: self.sign.flip() }
    }
}

/// An executor or channel identity (E4.1): `gen(k)` for `M0`, `at(η, i, s)` for what step `s` of
/// record `i` in generation `η` created. Order: every `gen` before every `at`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Identity {
    Gen(u64),
    At { generation: u64, record: u64, step: u64 },
}

/// An executor identity.
pub type Cre = Identity;
/// A channel identity.
pub type Ref = Identity;

/// A context `(d, O, (h(p̄))_{p ∈ O})` (E12, Def. 5.2): data, the owned endpoints, and for each
/// the incoming payload. A view (D2) has the same shape.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Context {
    pub data: Payload,
    pub endpoints: BTreeMap<Endpoint, Payload>,
}

/// A view: the context a right holds (D2).
pub type View = Context;

/// A local step on local names (D3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LocalStep {
    Comp { data: Payload },
    Write { p: Endpoint, d0: Payload, v: Payload },
    Read { p: Endpoint, u: Payload, v: Payload },
    Spawn { v: Payload, e: ChannelName, sigma: Sign },
    Dup { q: Endpoint, f: ChannelName, sigma: Sign },
    Xfer { p: Endpoint, q: Endpoint },
    Close { e: ChannelName },
    Term,
}

/// A realized step on actual names (D5, Foundation), as recorded in the journal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RealizedStep {
    /// `comp(a, d')`
    Comp { actor: Cre, data: Payload },
    /// `write(p, d0, v)`
    Write { p: Endpoint, d0: Payload, v: Payload },
    /// `read(q, u, v)`: `q` is the endpoint whose payload is read, the dual of the reader's.
    Read { q: Endpoint, u: Payload, v: Payload },
    /// `spawn(a, c, v, e, σ)`
    Spawn { actor: Cre, child: Cre, v: Payload, e: ChannelName, sigma: Sign },
    /// `dup(a, c, q, f, σ)`
    Dup { actor: Cre, target: Cre, q: Endpoint, f: ChannelName, sigma: Sign },
    /// `xfer(p, q, c)`
    Xfer { p: Endpoint, q: Endpoint, target: Cre },
    /// `redc(e)`: a channel closed.
    Redc { e: ChannelName },
    /// `rede(a)`: an executor ended.
    Rede { actor: Cre },
}

/// A journal record (E3, E12.3): `decl` is present iff `steps` is empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub generation: u64,
    pub actor: Cre,
    pub steps: Vec<RealizedStep>,
    pub decl: Option<Context>,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(pairs: &[(&str, u64)]) -> Payload {
        Payload::from_pairs(pairs.iter().map(|(m, c)| (m.as_bytes().to_vec(), *c))).unwrap()
    }

    #[test]
    fn payload_is_normalized_whatever_the_construction() {
        assert_eq!(p(&[("b", 1), ("a", 1), ("b", 1)]), p(&[("a", 1), ("b", 2)]));
        assert_eq!(Payload::from_pairs([(b"a".to_vec(), 0)]), Err(PayloadError::ZeroCount));
        assert_eq!(
            Payload::from_pairs([(b"a".to_vec(), u64::MAX), (b"a".to_vec(), 1)]),
            Err(PayloadError::CountOverflow)
        );
    }

    #[test]
    fn payload_arithmetic_is_the_free_monoid() {
        let uv = p(&[("u", 1), ("v", 2)]);
        let v = p(&[("v", 1)]);
        assert!(uv.contains(&v));
        assert_eq!(uv.checked_sub(&v), Some(p(&[("u", 1), ("v", 1)])));
        assert_eq!(v.checked_sub(&uv), None);
        assert_eq!(uv.checked_sub(&uv), Some(Payload::new()));
        assert_eq!(uv.checked_sub(&v).unwrap().checked_add(&v).unwrap(), uv);
    }

    #[test]
    fn orders_are_those_of_section_1_2() {
        let init = ChannelName::Init(9);
        let alloc = ChannelName::Alloc { x: 0, n: 0, i: 1 };
        assert!(init < alloc);
        assert!(ChannelName::Alloc { x: 1, n: 0, i: 9 } < ChannelName::Alloc { x: 1, n: 1, i: 1 });
        assert!(Endpoint::new(init, Sign::Minus) < Endpoint::new(alloc, Sign::Plus));
        assert!(Endpoint::new(init, Sign::Plus) < Endpoint::new(init, Sign::Minus));
        assert!(Identity::Gen(5) < Identity::At { generation: 0, record: 1, step: 1 });
        assert!(b"\x01".to_vec() < b"\x01\x00".to_vec());
    }
}
