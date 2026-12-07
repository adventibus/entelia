//! The CBOR subset of the Engine-values encoding (engine.md §1.3, RFC 8949): unsigned integers in
//! shortest form, byte strings, definite-length arrays and `null`. Nothing else is written, and
//! the decoder accepts nothing else, so every value has exactly one encoding.

/// A data item of the subset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Uint(u64),
    Bytes(Vec<u8>),
    Array(Vec<Item>),
    Null,
}

/// Why bytes are not an encoding of the subset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// The input ended inside an item.
    Truncated,
    /// Bytes remain after the item.
    TrailingBytes,
    /// A major type, simple value or length form outside the subset.
    Unsupported(u8),
    /// An integer or length not in its shortest form.
    NotShortest,
    /// Arrays nested deeper than [`MAX_DEPTH`].
    TooDeep,
    /// The item is well-formed but is not the encoding of the expected value.
    Shape(&'static str),
    /// The value is not in canonical form (order, distinctness, positive counts).
    NotCanonical(&'static str),
}

/// The deepest array nesting accepted. Engine values nest at most about ten levels.
pub const MAX_DEPTH: usize = 32;

const UINT: u8 = 0;
const BYTES: u8 = 2;
const ARRAY: u8 = 4;
const NULL: u8 = 0xf6;

pub fn encode(item: &Item) -> Vec<u8> {
    let mut out = Vec::new();
    write_item(item, &mut out);
    out
}

fn write_item(item: &Item, out: &mut Vec<u8>) {
    match item {
        Item::Uint(value) => write_head(UINT, *value, out),
        Item::Bytes(bytes) => {
            write_head(BYTES, bytes.len() as u64, out);
            out.extend_from_slice(bytes);
        }
        Item::Array(items) => {
            write_head(ARRAY, items.len() as u64, out);
            for item in items {
                write_item(item, out);
            }
        }
        Item::Null => out.push(NULL),
    }
}

/// The head of an item in its shortest form (RFC 8949 §4.2.1).
fn write_head(major: u8, value: u64, out: &mut Vec<u8>) {
    let major = major << 5;
    match value {
        0..=23 => out.push(major | value as u8),
        24..=0xff => out.extend_from_slice(&[major | 24, value as u8]),
        0x100..=0xffff => {
            out.push(major | 25);
            out.extend_from_slice(&(value as u16).to_be_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            out.push(major | 26);
            out.extend_from_slice(&(value as u32).to_be_bytes());
        }
        _ => {
            out.push(major | 27);
            out.extend_from_slice(&value.to_be_bytes());
        }
    }
}

pub fn decode(bytes: &[u8]) -> Result<Item, DecodeError> {
    let mut reader = Reader { bytes, at: 0 };
    let item = reader.item(0)?;
    if reader.at != bytes.len() {
        return Err(DecodeError::TrailingBytes);
    }
    Ok(item)
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn item(&mut self, depth: usize) -> Result<Item, DecodeError> {
        let initial = self.take(1)?[0];
        if initial == NULL {
            return Ok(Item::Null);
        }
        let major = initial >> 5;
        let value = self.argument(initial & 0x1f)?;
        match major {
            UINT => Ok(Item::Uint(value)),
            BYTES => {
                let len = usize::try_from(value).map_err(|_| DecodeError::Truncated)?;
                Ok(Item::Bytes(self.take(len)?.to_vec()))
            }
            ARRAY => {
                if depth >= MAX_DEPTH {
                    return Err(DecodeError::TooDeep);
                }
                // Each element takes at least one byte, so a longer length is truncated input;
                // checking first keeps a hostile length from reserving memory.
                if value > (self.bytes.len() - self.at) as u64 {
                    return Err(DecodeError::Truncated);
                }
                let mut items = Vec::with_capacity(value as usize);
                for _ in 0..value {
                    items.push(self.item(depth + 1)?);
                }
                Ok(Item::Array(items))
            }
            _ => Err(DecodeError::Unsupported(initial)),
        }
    }

    /// The argument of a head, required in shortest form; indefinite lengths are refused.
    fn argument(&mut self, info: u8) -> Result<u64, DecodeError> {
        let (value, smallest) = match info {
            0..=23 => return Ok(u64::from(info)),
            24 => (u64::from(self.take(1)?[0]), 24),
            25 => (u64::from(u16::from_be_bytes(self.array()?)), 0x100),
            26 => (u64::from(u32::from_be_bytes(self.array()?)), 0x1_0000),
            27 => (u64::from_be_bytes(self.array()?), 0x1_0000_0000),
            _ => return Err(DecodeError::Unsupported(info)),
        };
        if value < smallest {
            return Err(DecodeError::NotShortest);
        }
        Ok(value)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], DecodeError> {
        Ok(self.take(N)?.try_into().expect("take returns N bytes"))
    }

    fn take(&mut self, len: usize) -> Result<&[u8], DecodeError> {
        let end = self.at.checked_add(len).ok_or(DecodeError::Truncated)?;
        let slice = self.bytes.get(self.at..end).ok_or(DecodeError::Truncated)?;
        self.at = end;
        Ok(slice)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integers_use_the_shortest_head() {
        let cases: [(u64, &str); 9] = [
            (0, "00"),
            (23, "17"),
            (24, "1818"),
            (255, "18ff"),
            (256, "190100"),
            (65535, "19ffff"),
            (65536, "1a00010000"),
            (u64::from(u32::MAX) + 1, "1b0000000100000000"),
            (u64::MAX, "1bffffffffffffffff"),
        ];
        for (value, hex) in cases {
            let bytes = encode(&Item::Uint(value));
            assert_eq!(to_hex(&bytes), hex);
            assert_eq!(decode(&bytes), Ok(Item::Uint(value)));
        }
    }

    #[test]
    fn decoder_refuses_everything_outside_the_subset() {
        let refused: [(&str, DecodeError); 9] = [
            ("1817", DecodeError::NotShortest),
            ("190017", DecodeError::NotShortest),
            ("9f00ff", DecodeError::Unsupported(0x1f)),
            ("20", DecodeError::Unsupported(0x20)),
            ("6161", DecodeError::Unsupported(0x61)),
            ("a0", DecodeError::Unsupported(0xa0)),
            ("f5", DecodeError::Unsupported(0xf5)),
            ("8200", DecodeError::Truncated),
            ("0000", DecodeError::TrailingBytes),
        ];
        for (hex, error) in refused {
            assert_eq!(decode(&from_hex(hex)), Err(error), "{hex}");
        }
        assert_eq!(decode(&from_hex("9bffffffffffffffff")), Err(DecodeError::Truncated));
        let deep = [vec![0x81; MAX_DEPTH + 1], vec![0x00]].concat();
        assert_eq!(decode(&deep), Err(DecodeError::TooDeep));
    }

    fn to_hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn from_hex(hex: &str) -> Vec<u8> {
        (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect()
    }
}
