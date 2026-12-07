//! Generators shared by the property tests: small alphabets, so that many steps are legal and
//! many are not, and view-guided executions that are mostly legal.
#![allow(dead_code)]

use entelia_engine::legality::{check, is_closed};
use entelia_engine::{ChannelName, Context, Endpoint, LocalStep, Payload, Sign, View};
use proptest::prelude::*;

pub fn payload() -> impl Strategy<Value = Payload> {
    prop::collection::vec((prop::sample::select(vec!["a", "b"]), 1u64..3), 0..3).prop_map(|pairs| {
        Payload::from_pairs(pairs.into_iter().map(|(m, c)| (m.as_bytes().to_vec(), c))).unwrap()
    })
}

pub fn channel() -> impl Strategy<Value = ChannelName> {
    (0u64..3).prop_map(ChannelName::Init)
}

pub fn sign() -> impl Strategy<Value = Sign> {
    prop::bool::ANY.prop_map(|plus| if plus { Sign::Plus } else { Sign::Minus })
}

pub fn endpoint() -> impl Strategy<Value = Endpoint> {
    (channel(), sign()).prop_map(|(chan, sign)| Endpoint::new(chan, sign))
}

pub fn view() -> impl Strategy<Value = View> {
    (payload(), prop::collection::btree_map(endpoint(), payload(), 0..5))
        .prop_map(|(data, endpoints)| Context { data, endpoints })
}

/// Every local step but `term`, whose premise refers to the right's view rather than the view
/// reached so far.
pub fn step() -> impl Strategy<Value = LocalStep> {
    prop_oneof![
        payload().prop_map(|data| LocalStep::Comp { data }),
        (endpoint(), payload(), payload()).prop_map(|(p, d0, v)| LocalStep::Write { p, d0, v }),
        (endpoint(), payload(), payload()).prop_map(|(p, u, v)| LocalStep::Read { p, u, v }),
        (payload(), channel(), sign()).prop_map(|(v, e, sigma)| LocalStep::Spawn { v, e, sigma }),
        (endpoint(), channel(), sign()).prop_map(|(q, f, sigma)| LocalStep::Dup { q, f, sigma }),
        (endpoint(), endpoint()).prop_map(|(p, q)| LocalStep::Xfer { p, q }),
        channel().prop_map(|e| LocalStep::Close { e }),
    ]
}

/// A step built from `choice` on the view reached so far, legal unless `perturb` is set; with
/// `perturb` the step is the random one instead, legal or not.
pub fn guided(v: &View, choice: (u8, usize, usize, u64), random: LocalStep, perturb: bool) -> LocalStep {
    if perturb {
        return random;
    }
    let (kind, i, j, seed) = choice;
    let owned: Vec<Endpoint> = v.endpoints.keys().copied().collect();
    let pick = |k: usize| owned.get(k % owned.len().max(1)).copied();
    let fresh = (0u64..6)
        .map(ChannelName::Init)
        .find(|c| !owned.iter().any(|e| e.chan == *c))
        .unwrap_or(ChannelName::Alloc { x: seed, n: 0, i: 1 });
    let sigma = if seed % 2 == 0 { Sign::Plus } else { Sign::Minus };
    match (kind % 7, pick(i), pick(j)) {
        (1, Some(p), _) => {
            let (d0, val) = split(&v.data, seed);
            LocalStep::Write { p, d0, v: val }
        }
        (2, Some(p), _) => {
            let (u, val) = split(&v.endpoints[&p], seed);
            LocalStep::Read { p, u, v: val }
        }
        (3, _, _) => LocalStep::Spawn { v: split(&v.data, seed).1, e: fresh, sigma },
        (4, Some(q), _) => LocalStep::Dup { q, f: fresh, sigma },
        (5, Some(p), Some(q)) => LocalStep::Xfer { p, q },
        (6, Some(p), _) if v.endpoints.contains_key(&p.dual()) => LocalStep::Close { e: p.chan },
        _ => LocalStep::Comp { data: split(&v.data, seed).0 },
    }
}

/// `total = rest + part`, the part chosen by `seed`.
pub fn split(total: &Payload, seed: u64) -> (Payload, Payload) {
    let part: Vec<_> =
        total.iter().map(|(m, c)| (m.clone(), seed % (c + 1))).filter(|(_, c)| *c > 0).collect();
    let part = Payload::from_pairs(part).unwrap();
    (total.checked_sub(&part).unwrap(), part)
}

/// One raw step: the choices for a guided step, a random step, and whether to use the random one.
pub type RawStep = ((u8, usize, usize, u64), LocalStep, bool);

/// Executions built step by step on the reached view: mostly legal, some perturbed, some ending
/// with `term` (for `n = 0`).
pub fn guided_execution(v: &View, raw: &[RawStep]) -> Vec<LocalStep> {
    let mut steps = Vec::new();
    for (choice, random, perturb) in raw {
        let reached = match check(v, 0, &steps) {
            Ok(Some(reached)) => reached,
            _ if steps.is_empty() => v.clone(),
            _ => break,
        };
        // `term` where its premise holds: nothing owned, n = 0, the right's view closed.
        if choice.0 % 7 == 0 && !*perturb && reached.endpoints.is_empty() && is_closed(v) {
            steps.push(LocalStep::Term);
            break;
        }
        steps.push(guided(&reached, *choice, random.clone(), *perturb));
    }
    steps
}

pub fn raw_steps() -> impl Strategy<Value = Vec<RawStep>> {
    prop::collection::vec((any::<(u8, usize, usize, u64)>(), step(), prop::bool::weighted(0.1)), 2..9)
}

pub mod vector;
