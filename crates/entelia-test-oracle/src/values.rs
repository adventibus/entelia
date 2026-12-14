//! Values of the CEM instance and their JSON forms.
//!
//! Formal sources: `cem.md` K2.1 (payloads), K3.1 (channel names); `foundations.md` 4.3
//! (references `e^σ`); `execution.md` E4.1 (`Cre`, `Cre_E`). JSON forms: `api.md` §2.2.
//! Canonical orders (`engine.md` §1.2) are the derived `Ord` of each type, as noted on it.

use std::collections::BTreeMap;
use std::sync::Arc;

use serde_json::{Value, json};

use crate::base64;

/// K2.1: a payload is a finite multiset of messages, `C = ℕ^(M)`, `+` is multiset union and
/// `0` is the empty multiset. A message is a byte string. The map holds only counts `≥ 1`, so
/// equal multisets are equal maps. `Vec<u8>` orders lexicographically with a proper prefix
/// first, which is the canonical message order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Payload(Arc<BTreeMap<Vec<u8>, u64>>);

impl Payload {
    /// `0`, the empty multiset.
    pub fn zero() -> Payload {
        Payload(Arc::new(BTreeMap::new()))
    }

    /// `d = 0`.
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// `d + d'`, multiset union (counts add).
    pub fn plus(&self, other: &Payload) -> Payload {
        let mut sum = (*self.0).clone();
        for (msg, count) in other.0.iter() {
            *sum.entry(msg.clone()).or_insert(0) += count;
        }
        Payload(Arc::new(sum))
    }

    /// `∃ d0. self = d0 + v`. In a free commutative monoid this holds exactly when every
    /// message occurs in `v` at most as often as in `self` (sub-multiset).
    pub fn has_part(&self, v: &Payload) -> bool {
        v.0.iter().all(|(msg, count)| self.0.get(msg).copied().unwrap_or(0) >= *count)
    }

    /// API form `[{"msg": base64, "count": n}]`, canonical order.
    pub fn to_json(&self) -> Value {
        Value::Array(
            self.0.iter().map(|(msg, count)| json!({"msg": base64::encode(msg), "count": count})).collect(),
        )
    }

    /// Parses the API form; repeated messages are summed (`api.md` §2.2). Panics on a
    /// malformed payload.
    pub fn from_json(value: &Value) -> Payload {
        let mut sum = Payload::zero();
        for item in value.as_array().expect("payload: an array") {
            let msg = base64::decode(item["msg"].as_str().expect("payload: msg is a string"))
                .expect("payload: msg is base64");
            let count = item["count"].as_u64().expect("payload: count is a number");
            assert!(count >= 1, "payload: count must be at least 1");
            sum = sum.plus(&Payload(Arc::new(BTreeMap::from([(msg, count)]))));
        }
        sum
    }
}

/// K3.1: `E_CEM = E₀ ⊔ (X × ℕ × ℕ)`: `init(k)` for a channel of `M0`, `alloc(x, n, i)` for the
/// allocation at step `i` of commit `n` under right `x`. The derived order is the canonical
/// one: every `init` before every `alloc`, `init` by `k`, `alloc` lexicographically.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ChanName {
    Init(u64),
    Alloc(u64, u64, u64),
}

impl ChanName {
    /// `{"init": k}` or `{"alloc": [x, n, i]}`.
    pub fn to_json(self) -> Value {
        match self {
            ChanName::Init(k) => json!({"init": k}),
            ChanName::Alloc(x, n, i) => json!({"alloc": [x, n, i]}),
        }
    }

    /// Parses `{"init": k}` or `{"alloc": [x, n, i]}`. Panics otherwise.
    pub fn from_json(value: &Value) -> ChanName {
        if let Some(k) = value.get("init") {
            return ChanName::Init(k.as_u64().expect("channel name: init k"));
        }
        let parts = value["alloc"].as_array().expect("channel name: init or alloc");
        assert_eq!(parts.len(), 3, "channel name: alloc [x, n, i]");
        let number = |i: usize| parts[i].as_u64().expect("channel name: alloc numbers");
        ChanName::Alloc(number(0), number(1), number(2))
    }

    /// The snapshot key: `init:k` or `alloc:x:n:i` (`engine.md` §14).
    pub fn key(self) -> String {
        match self {
            ChanName::Init(k) => format!("init:{k}"),
            ChanName::Alloc(x, n, i) => format!("alloc:{x}:{n}:{i}"),
        }
    }
}

/// Definition 4.3: `Σ = {+, −}`. The derived order puts `+` first (canonical endpoint order).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Sign {
    Plus,
    Minus,
}

impl Sign {
    /// `−σ`.
    pub fn flip(self) -> Sign {
        match self {
            Sign::Plus => Sign::Minus,
            Sign::Minus => Sign::Plus,
        }
    }

    pub fn to_json(self) -> Value {
        match self {
            Sign::Plus => json!("+"),
            Sign::Minus => json!("-"),
        }
    }

    pub fn from_json(value: &Value) -> Sign {
        match value.as_str() {
            Some("+") => Sign::Plus,
            Some("-") => Sign::Minus,
            other => panic!("sign: \"+\" or \"-\", got {other:?}"),
        }
    }
}

/// Definition 4.3: a reference (endpoint) `p = e^σ`. The derived order is by channel name,
/// then `+` before `−` (canonical endpoint order).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Endpoint {
    pub chan: ChanName,
    pub sign: Sign,
}

impl Endpoint {
    pub fn new(chan: ChanName, sign: Sign) -> Endpoint {
        Endpoint { chan, sign }
    }

    /// `p̄ = e^{−σ}`.
    pub fn dual(self) -> Endpoint {
        Endpoint { chan: self.chan, sign: self.sign.flip() }
    }

    pub fn to_json(self) -> Value {
        json!({"chan": self.chan.to_json(), "sign": self.sign.to_json()})
    }

    pub fn from_json(value: &Value) -> Endpoint {
        Endpoint { chan: ChanName::from_json(&value["chan"]), sign: Sign::from_json(&value["sign"]) }
    }
}

/// E4.1: `Cre ::= gen(a) | at(η, i, n)` and `Cre_E ::= gen(e) | at(η, i, n)`. The two formal
/// types have the same shape; they are kept apart by being values of two different maps,
/// `Id_J` and `CId_J`. In this instance `gen(k)` stands for executor `k` of `M0` or for the
/// channel `init(k)`. The derived order is the canonical identity order: every `gen` before
/// every `at`, `gen` by `k`, `at` by `(η, i, s)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reference {
    Gen(u64),
    At(u64, u64, u64),
}

impl Reference {
    /// `"gen:k"` or `"at:η:i:s"`.
    pub fn text(self) -> String {
        match self {
            Reference::Gen(k) => format!("gen:{k}"),
            Reference::At(g, i, s) => format!("at:{g}:{i}:{s}"),
        }
    }

    /// Parses `"gen:k"` or `"at:η:i:s"`; `None` if the text has another form.
    pub fn parse(text: &str) -> Option<Reference> {
        let parts: Vec<&str> = text.split(':').collect();
        let numbers: Option<Vec<u64>> = parts[1..].iter().map(|p| p.parse().ok()).collect();
        match (parts[0], numbers?.as_slice()) {
            ("gen", [k]) => Some(Reference::Gen(*k)),
            ("at", [g, i, s]) => Some(Reference::At(*g, *i, *s)),
            _ => None,
        }
    }

    pub fn to_json(self) -> Value {
        Value::String(self.text())
    }
}

/// Definition 5.2 / D2: a context or a local view `(d, O, (h(p̄))_{p ∈ O})`. The map's keys are
/// the endpoints `O`; its values are their incoming payloads. A DEM view `Λ` has a total
/// incoming function `h^Λ`, but its values outside `O^Λ` have no meaning and are never read
/// (D2), so only the values on `O^Λ` are kept. The same type is therefore the EM context
/// `V_a(k)`, the declared context `V̄` of an empty record, and the DEM view `Λ`; `Rep(Λ, V)`
/// (D12) is then the identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct View {
    pub data: Payload,
    pub incoming: BTreeMap<Endpoint, Payload>,
}

impl View {
    /// `p ∈ O`.
    pub fn owns(&self, p: Endpoint) -> bool {
        self.incoming.contains_key(&p)
    }

    /// `Λ.names e`: `e` names a channel of some endpoint of `O`.
    pub fn names(&self, e: ChanName) -> bool {
        self.owns(Endpoint::new(e, Sign::Plus)) || self.owns(Endpoint::new(e, Sign::Minus))
    }

    /// `{"data": payload, "endpoints": [{"ep", "incoming"}…]}`, endpoints in canonical order.
    pub fn to_json(&self) -> Value {
        let endpoints: Vec<Value> =
            self.incoming.iter().map(|(p, h)| json!({"ep": p.to_json(), "incoming": h.to_json()})).collect();
        json!({"data": self.data.to_json(), "endpoints": endpoints})
    }
}
