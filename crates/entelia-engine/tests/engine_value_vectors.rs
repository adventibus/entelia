//! `tests/vectors/engine/values.json` (engine.md §1.3): every vector's structure encodes to its
//! exact bytes, the bytes decode to the structure, and the typed value round-trips.

use entelia_engine::cbor::{self, Item};
use entelia_engine::{ChannelName, Context, Endpoint, EngineValue, Identity, Payload, RealizedStep, Record};
use serde_json::Value;

const VECTORS: &str = include_str!("../../../tests/vectors/engine/values.json");

#[test]
fn every_engine_value_vector_matches_byte_for_byte() {
    let file: Value = serde_json::from_str(VECTORS).unwrap();
    let vectors = file["vectors"].as_array().unwrap();
    assert!(!vectors.is_empty());
    for vector in vectors {
        let name = vector["name"].as_str().unwrap();
        let item = to_item(&vector["value"]);
        let bytes = from_hex(vector["bytes"].as_str().unwrap());

        assert_eq!(cbor::encode(&item), bytes, "encode: {name}");
        assert_eq!(cbor::decode(&bytes).as_ref(), Ok(&item), "decode: {name}");
        assert_eq!(typed_round_trip(name, &bytes), bytes, "typed: {name}");
    }
}

/// Decodes the bytes as the value the vector's name announces and encodes it again.
fn typed_round_trip(name: &str, bytes: &[u8]) -> Vec<u8> {
    fn again<T: EngineValue>(bytes: &[u8]) -> Vec<u8> {
        T::decode(bytes).unwrap().encode()
    }
    type RoundTrip = fn(&[u8]) -> Vec<u8>;
    let kinds: [(&str, RoundTrip); 8] = [
        ("payload", again::<Payload>),
        ("large count", again::<Payload>),
        ("channel name", again::<ChannelName>),
        ("endpoint", again::<Endpoint>),
        ("identity", again::<Identity>),
        ("context", again::<Context>),
        ("realized step", again::<RealizedStep>),
        ("record", again::<Record>),
    ];
    let (_, round_trip) = kinds
        .iter()
        .find(|(prefix, _)| name.starts_with(prefix))
        .unwrap_or_else(|| panic!("no value kind for vector {name:?}"));
    round_trip(bytes)
}

fn to_item(value: &Value) -> Item {
    match value {
        Value::Number(n) => Item::Uint(n.as_u64().unwrap()),
        Value::Array(items) => Item::Array(items.iter().map(to_item).collect()),
        Value::Null => Item::Null,
        Value::Object(object) => Item::Bytes(from_hex(object["bytes"].as_str().unwrap())),
        other => panic!("unexpected JSON value in a vector: {other}"),
    }
}

fn from_hex(hex: &str) -> Vec<u8> {
    (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect()
}
