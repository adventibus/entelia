//! Properties of `LExec` over random views and steps (small alphabets, so that many steps are
//! legal and many are not).

use entelia_engine::legality::{IllegalStep, check};
use entelia_engine::{ChannelName, Context, Endpoint, LocalStep, Payload, Sign, View};
use proptest::prelude::*;

fn payload() -> impl Strategy<Value = Payload> {
    prop::collection::vec((prop::sample::select(vec!["a", "b"]), 1u64..3), 0..3).prop_map(|pairs| {
        Payload::from_pairs(pairs.into_iter().map(|(m, c)| (m.as_bytes().to_vec(), c))).unwrap()
    })
}

fn channel() -> impl Strategy<Value = ChannelName> {
    (0u64..3).prop_map(ChannelName::Init)
}

fn sign() -> impl Strategy<Value = Sign> {
    prop::bool::ANY.prop_map(|plus| if plus { Sign::Plus } else { Sign::Minus })
}

fn endpoint() -> impl Strategy<Value = Endpoint> {
    (channel(), sign()).prop_map(|(chan, sign)| Endpoint::new(chan, sign))
}

fn view() -> impl Strategy<Value = View> {
    (payload(), prop::collection::btree_map(endpoint(), payload(), 0..5))
        .prop_map(|(data, endpoints)| Context { data, endpoints })
}

/// Every local step but `term`, whose premise refers to the right's view rather than the view
/// reached so far.
fn step() -> impl Strategy<Value = LocalStep> {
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
fn guided(v: &View, choice: (u8, usize, usize, u64), random: LocalStep, perturb: bool) -> LocalStep {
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
fn split(total: &Payload, seed: u64) -> (Payload, Payload) {
    let part: Vec<_> =
        total.iter().map(|(m, c)| (m.clone(), seed % (c + 1))).filter(|(_, c)| *c > 0).collect();
    let part = Payload::from_pairs(part).unwrap();
    (total.checked_sub(&part).unwrap(), part)
}

/// One raw step: the choices for a guided step, a random step, and whether to use the random one.
type RawStep = ((u8, usize, usize, u64), LocalStep, bool);

/// Executions built step by step on the reached view: mostly legal, some perturbed.
fn guided_execution(v: &View, raw: &[RawStep]) -> Vec<LocalStep> {
    let mut steps = Vec::new();
    for (choice, random, perturb) in raw {
        let reached = match check(v, 0, &steps) {
            Ok(Some(reached)) => reached,
            _ if steps.is_empty() => v.clone(),
            _ => break,
        };
        steps.push(guided(&reached, *choice, random.clone(), *perturb));
    }
    steps
}

fn raw_steps() -> impl Strategy<Value = Vec<RawStep>> {
    prop::collection::vec((any::<(u8, usize, usize, u64)>(), step(), prop::bool::weighted(0.1)), 2..9)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    /// `LExec(Λ, w₁w₂, Λ'')` iff `LExec(Λ, w₁, Λ')` and `LExec(Λ', w₂, Λ'')`: each step is
    /// checked on the view reached so far, and nothing else carries over between steps.
    #[test]
    fn legality_composes(v in view(), first in prop::collection::vec(step(), 1..5), second in prop::collection::vec(step(), 1..5)) {
        let whole = check(&v, 0, &[first.clone(), second.clone()].concat());
        let expected = match check(&v, 0, &first) {
            Err(e) => Err(e),
            Ok(middle) => check(&middle.unwrap(), 0, &second)
                .map_err(|e| IllegalStep { index: e.index + first.len(), ..e }),
        };
        prop_assert_eq!(whole, expected);
    }

    /// The same, on executions built to be mostly legal, split at every position.
    #[test]
    fn legality_composes_on_guided_executions(v in view(), raw in raw_steps()) {
        let steps = guided_execution(&v, &raw);
        let whole = check(&v, 0, &steps);
        for cut in 1..steps.len() {
            let (first, second) = steps.split_at(cut);
            let expected = match check(&v, 0, first) {
                Err(e) => Err(e),
                Ok(middle) => check(&middle.unwrap(), 0, second)
                    .map_err(|e| IllegalStep { index: e.index + first.len(), ..e }),
            };
            prop_assert_eq!(&whole, &expected);
        }
    }

    /// Conservation, a property a wrong effect breaks: on a closed view every write lands in the
    /// view (p̄ ∈ O), so a legal execution without `comp` and `spawn` only moves messages between
    /// the data and the incoming payloads. Their sum is unchanged.
    #[test]
    fn legal_executions_on_closed_views_conserve_messages(v in closed_view(), raw in raw_steps()) {
        let steps: Vec<_> = guided_execution(&v, &raw)
            .into_iter()
            .filter(|s| !matches!(s, LocalStep::Comp { .. } | LocalStep::Spawn { .. }))
            .collect();
        prop_assume!(!steps.is_empty());
        if let Ok(Some(after)) = check(&v, 0, &steps) {
            prop_assert_eq!(total(&after), total(&v));
        }
    }
}

/// Views that own both ends of each of their channels.
fn closed_view() -> impl Strategy<Value = View> {
    (payload(), prop::collection::btree_map(channel(), (payload(), payload()), 0..3)).prop_map(
        |(data, chans)| {
            let mut endpoints = std::collections::BTreeMap::new();
            for (chan, (plus, minus)) in chans {
                endpoints.insert(Endpoint::new(chan, Sign::Plus), plus);
                endpoints.insert(Endpoint::new(chan, Sign::Minus), minus);
            }
            Context { data, endpoints }
        },
    )
}

/// The data plus every incoming payload.
fn total(v: &View) -> Payload {
    v.endpoints.values().fold(v.data.clone(), |sum, h| sum.checked_add(h).unwrap())
}

#[test]
fn the_generator_reaches_legal_and_illegal_executions() {
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;
    let mut runner = TestRunner::deterministic();
    let (mut legal, mut total, mut long) = (0, 0, 0);
    for _ in 0..2000 {
        let v = view().new_tree(&mut runner).unwrap().current();
        let steps = guided_execution(&v, &raw_steps().new_tree(&mut runner).unwrap().current());
        let ok = check(&v, 0, &steps).is_ok();
        legal += usize::from(ok);
        long += usize::from(ok && steps.len() >= 4);
        total += 1;
    }
    // Both outcomes must be common, and legal executions must often be long, or the guided
    // property would test only one side.
    assert!(legal * 10 > total * 3 && legal * 10 < total * 9, "{legal} legal of {total}");
    assert!(long * 10 > total, "{long} legal executions of 4 or more steps of {total}");
}
