//! Properties of `LExec` over random views and steps (small alphabets, so that many steps are
//! legal and many are not).

use entelia_engine::legality::{IllegalStep, check};
use entelia_engine::{Context, Endpoint, LocalStep, Payload, Sign, View};
use proptest::prelude::*;

mod common;
use common::*;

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

    /// The same, on executions built to be mostly legal, split at every position. Executions
    /// ending with `term` are left out: its premise "the right's view is closed" refers to the
    /// view the execution starts from, which a suffix checked alone does not know.
    #[test]
    fn legality_composes_on_guided_executions(v in view(), raw in raw_steps()) {
        let steps = guided_execution(&v, &raw);
        prop_assume!(steps.last() != Some(&LocalStep::Term));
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
