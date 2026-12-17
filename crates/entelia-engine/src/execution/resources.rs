//! The resource state `M` (Foundation Definition 4.5): live executors with their private data,
//! and live channels with their identity, the owner of each end and each end's payload `h`.
//!
//! Realization and replay read and change it through [`Resources`], so the same code runs over an
//! in-memory map (replay, tests) and over a Store transaction (the Engine).

use std::collections::BTreeMap;

use crate::value::{ChannelName, Context, Cre, Endpoint, Payload, Ref, Sign};

/// One end of a channel: its owner and `h`, the payload written through it and not yet read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct End {
    pub owner: Cre,
    pub h: Payload,
}

/// A live channel with both ends (Definition 4.5: every live channel has both endpoints).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Channel {
    pub name: ChannelName,
    pub identity: Ref,
    pub plus: End,
    pub minus: End,
}

impl Channel {
    pub fn end(&self, sign: Sign) -> &End {
        match sign {
            Sign::Plus => &self.plus,
            Sign::Minus => &self.minus,
        }
    }

    pub fn end_mut(&mut self, sign: Sign) -> &mut End {
        match sign {
            Sign::Plus => &mut self.plus,
            Sign::Minus => &mut self.minus,
        }
    }
}

/// Access to the resource state inside one transaction. Reads see earlier writes of the same
/// transaction.
pub trait Resources {
    type Error;

    /// The data of a live executor, or `None`.
    fn executor(&self, cre: &Cre) -> Result<Option<Payload>, Self::Error>;
    /// Creates or replaces a live executor's data.
    fn put_executor(&mut self, cre: &Cre, data: &Payload) -> Result<(), Self::Error>;
    fn delete_executor(&mut self, cre: &Cre) -> Result<(), Self::Error>;

    fn channel(&self, name: &ChannelName) -> Result<Option<Channel>, Self::Error>;
    fn put_channel(&mut self, channel: &Channel) -> Result<(), Self::Error>;
    fn delete_channel(&mut self, name: &ChannelName) -> Result<(), Self::Error>;
    /// Every channel with an end owned by `cre`.
    fn channels_of(&self, cre: &Cre) -> Result<Vec<Channel>, Self::Error>;
}

/// `Observe(a)`, the context of a live executor (D2, E12): its data, every endpoint it owns, and
/// for each owned `p` the incoming payload `h(p̄)`. `None` if the executor is not live.
pub fn context<R: Resources>(resources: &R, cre: &Cre) -> Result<Option<Context>, R::Error> {
    let Some(data) = resources.executor(cre)? else {
        return Ok(None);
    };
    let mut endpoints = BTreeMap::new();
    for channel in resources.channels_of(cre)? {
        for sign in [Sign::Plus, Sign::Minus] {
            if channel.end(sign).owner == *cre {
                let incoming = channel.end(sign.flip()).h.clone();
                endpoints.insert(Endpoint::new(channel.name, sign), incoming);
            }
        }
    }
    Ok(Some(Context { data, endpoints }))
}

/// The resource state held in memory: replay, checkpoints, tests.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryResources {
    pub executors: BTreeMap<Cre, Payload>,
    pub channels: BTreeMap<ChannelName, Channel>,
}

impl Resources for MemoryResources {
    type Error = std::convert::Infallible;

    fn executor(&self, cre: &Cre) -> Result<Option<Payload>, Self::Error> {
        Ok(self.executors.get(cre).cloned())
    }

    fn put_executor(&mut self, cre: &Cre, data: &Payload) -> Result<(), Self::Error> {
        self.executors.insert(*cre, data.clone());
        Ok(())
    }

    fn delete_executor(&mut self, cre: &Cre) -> Result<(), Self::Error> {
        self.executors.remove(cre);
        Ok(())
    }

    fn channel(&self, name: &ChannelName) -> Result<Option<Channel>, Self::Error> {
        Ok(self.channels.get(name).cloned())
    }

    fn put_channel(&mut self, channel: &Channel) -> Result<(), Self::Error> {
        self.channels.insert(channel.name, channel.clone());
        Ok(())
    }

    fn delete_channel(&mut self, name: &ChannelName) -> Result<(), Self::Error> {
        self.channels.remove(name);
        Ok(())
    }

    fn channels_of(&self, cre: &Cre) -> Result<Vec<Channel>, Self::Error> {
        Ok(self
            .channels
            .values()
            .filter(|c| c.plus.owner == *cre || c.minus.owner == *cre)
            .cloned()
            .collect())
    }
}

/// Unwraps a result whose error cannot occur (in-memory resources).
pub fn infallible<T>(result: Result<T, std::convert::Infallible>) -> T {
    match result {
        Ok(value) => value,
        Err(never) => match never {},
    }
}
