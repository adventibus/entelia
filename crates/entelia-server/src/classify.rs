//! Offer classifiers (engine.md §7.1): the server's choice of how an executor's offer class is
//! derived from its data. The Engine knows no program encoding; this module knows one, the SDK
//! convention for typed state (`architecture.md` §3.7).

use entelia_engine::scheduler::Classifier;
use entelia_engine::value::Payload;

/// The program type of a typed state: data holding exactly one message, once, that is the
/// deterministic-CBOR map `{"type": τ, "state": s}`. Deterministic encoding orders the key
/// `"type"` before `"state"`, so the message starts with the map header, the key, and `τ`.
/// Anything else has no class. Only the prefix is read: the rest of the state is not decoded.
pub const TYPED_STATE: Classifier = Classifier { id: "typed-state", classify: typed_state };

/// The classifiers a configuration may name.
pub fn named(name: &str) -> Option<Classifier> {
    match name {
        "typed-state" => Some(TYPED_STATE),
        "none" => Some(Classifier::NONE),
        _ => None,
    }
}

fn typed_state(data: &Payload) -> Option<String> {
    let mut messages = data.iter();
    let (message, count) = messages.next()?;
    if count != 1 || messages.next().is_some() {
        return None;
    }
    // a2: a map of two entries; 64 74 79 70 65: the text "type"
    let rest = message.strip_prefix(&[0xa2, 0x64, b't', b'y', b'p', b'e'])?;
    let (len, rest) = text_header(rest)?;
    let text = rest.get(..len)?;
    String::from_utf8(text.to_vec()).ok()
}

/// A CBOR text-string header (major type 3) in its shortest form: the length and the bytes after.
fn text_header(bytes: &[u8]) -> Option<(usize, &[u8])> {
    let (&first, rest) = bytes.split_first()?;
    if first >> 5 != 3 {
        return None;
    }
    let (len, rest) = match first & 0x1f {
        n @ 0..=23 => (u64::from(n), rest),
        24 => (u64::from(*rest.first()?), &rest[1..]),
        25 => (u64::from(u16::from_be_bytes(rest.get(..2)?.try_into().ok()?)), &rest[2..]),
        26 => (u64::from(u32::from_be_bytes(rest.get(..4)?.try_into().ok()?)), &rest[4..]),
        _ => return None,
    };
    Some((usize::try_from(len).ok()?, rest))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn data(message: &[u8], count: u64) -> Payload {
        Payload::from_pairs([(message.to_vec(), count)]).unwrap()
    }

    #[test]
    fn reads_the_type_of_a_typed_state() {
        // {"type": "std.agent", "state": {}} as the SDK encodes it
        let m = b"\xa2dtypeistd.agentestate\xa0";
        assert_eq!(typed_state(&data(m, 1)), Some("std.agent".into()));
        // a 30-byte type: one length byte
        let mut long = b"\xa2dtypex\x1e".to_vec();
        long.extend([b'x'; 30]);
        long.extend(b"estate\xf6");
        assert_eq!(typed_state(&data(&long, 1)), Some("x".repeat(30)));
    }

    #[test]
    fn anything_else_has_no_class() {
        let m = b"\xa2dtypeistd.agentestate\xa0";
        assert_eq!(typed_state(&data(m, 2)), None, "twice");
        assert_eq!(typed_state(&Payload::default()), None, "empty");
        assert_eq!(typed_state(&data(b"\xa1estate\xa0", 1)), None, "no type");
        assert_eq!(typed_state(&data(b"\xa2dtype\x01estate\xa0", 1)), None, "a type that is not text");
        assert_eq!(typed_state(&data(b"\xa2dtypeistd", 1)), None, "cut short");
        let two = Payload::from_pairs([(m.to_vec(), 1), (b"x".to_vec(), 1)]).unwrap();
        assert_eq!(typed_state(&two), None, "two messages");
    }
}
