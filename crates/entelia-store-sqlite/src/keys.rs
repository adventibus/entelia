//! Keys as text whose byte order is the contract's key order (`store-sqlite.md` §4): a variant
//! digit, then every number zero-padded to 20 digits (`u64::MAX` has 20). `ORDER BY` on these
//! columns is therefore the canonical order of identities and channel names, which
//! `offer_candidates` (ties by `cre`) and the `all_*` operations need.
//!
//! - identity `gen(k)` → `0:<k>`, `at(η, r, s)` → `1:<η>:<r>:<s>`;
//! - channel `init(k)` → `0:<k>`, `alloc(x, n, i)` → `1:<x>:<n>:<i>`.

use entelia_engine::store::StoreFault;
use entelia_engine::{ChannelName, Cre, Identity};

pub fn cre(cre: &Cre) -> String {
    match *cre {
        Identity::Gen(k) => format!("0:{k:020}"),
        Identity::At { generation, record, step } => format!("1:{generation:020}:{record:020}:{step:020}"),
    }
}

pub fn channel(name: &ChannelName) -> String {
    match *name {
        ChannelName::Init(k) => format!("0:{k:020}"),
        ChannelName::Alloc { x, n, i } => format!("1:{x:020}:{n:020}:{i:020}"),
    }
}

pub fn parse_cre(text: &str) -> Result<Cre, StoreFault> {
    match numbers(text)?.as_slice() {
        [0, k] => Ok(Identity::Gen(*k)),
        [1, generation, record, step] => {
            Ok(Identity::At { generation: *generation, record: *record, step: *step })
        }
        _ => Err(bad(text)),
    }
}

pub fn parse_channel(text: &str) -> Result<ChannelName, StoreFault> {
    match numbers(text)?.as_slice() {
        [0, k] => Ok(ChannelName::Init(*k)),
        [1, x, n, i] => Ok(ChannelName::Alloc { x: *x, n: *n, i: *i }),
        _ => Err(bad(text)),
    }
}

/// The variant digit followed by the numbers: `0` with one number, `1` with three, each exactly
/// 20 digits, so that every key has exactly one text.
fn numbers(text: &str) -> Result<Vec<u64>, StoreFault> {
    let mut parts = text.split(':');
    let variant = match parts.next() {
        Some("0") => 0,
        Some("1") => 1,
        _ => return Err(bad(text)),
    };
    let mut values = vec![variant];
    for part in parts {
        if part.len() != 20 || !part.bytes().all(|b| b.is_ascii_digit()) {
            return Err(bad(text));
        }
        values.push(part.parse::<u64>().map_err(|_| bad(text))?);
    }
    if values.len() != if variant == 0 { 2 } else { 4 } {
        return Err(bad(text));
    }
    Ok(values)
}

fn bad(text: &str) -> StoreFault {
    StoreFault::corrupt(format!("stored key {text:?} is not a key of this schema"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_texts_sort_in_the_canonical_order_and_parse_back() {
        let identities = [
            Identity::Gen(0),
            Identity::Gen(2),
            Identity::Gen(10),
            Identity::Gen(u64::MAX),
            Identity::At { generation: 0, record: 1, step: 1 },
            Identity::At { generation: 0, record: 1, step: 10 },
            Identity::At { generation: 0, record: 2, step: 1 },
            Identity::At { generation: 1, record: 0, step: 0 },
            Identity::At { generation: u64::MAX, record: u64::MAX, step: u64::MAX },
        ];
        for pair in identities.windows(2) {
            assert!(pair[0] < pair[1] && cre(&pair[0]) < cre(&pair[1]), "{pair:?}");
        }
        for id in identities {
            assert_eq!(parse_cre(&cre(&id)), Ok(id));
        }
        let names = [
            ChannelName::Init(0),
            ChannelName::Init(9),
            ChannelName::Init(10),
            ChannelName::Alloc { x: 0, n: 0, i: 1 },
            ChannelName::Alloc { x: 0, n: 1, i: 0 },
            ChannelName::Alloc { x: 3, n: 0, i: 0 },
        ];
        for pair in names.windows(2) {
            assert!(pair[0] < pair[1] && channel(&pair[0]) < channel(&pair[1]), "{pair:?}");
        }
        for name in names {
            assert_eq!(parse_channel(&channel(&name)), Ok(name));
        }
    }

    #[test]
    fn other_texts_are_corrupt() {
        for text in [
            "",
            "0",
            "0:5",
            "2:00000000000000000000",
            "0:0000000000000000000a",
            "1:00000000000000000000",
            "0:00000000000000000000:00000000000000000000",
            "0:99999999999999999999",
            "gen:1",
        ] {
            assert!(parse_cre(text).is_err(), "{text}");
            assert!(parse_channel(text).is_err(), "{text}");
        }
    }
}
