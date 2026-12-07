//! Properties of realization over random valid states and view-guided local executions.

use entelia_engine::legality::check;
use entelia_engine::realization::{Position, realize, replay_record, updated_view};
use entelia_engine::resources::{Channel, End, MemoryResources, context, infallible};
use entelia_engine::{ChannelName, Cre, Identity, Record, View};
use proptest::prelude::*;

mod common;
use common::*;

const EXECUTORS: [Cre; 3] = [Identity::Gen(0), Identity::Gen(1), Identity::Gen(2)];

/// Valid states (Definition 4.5): three live executors; channels `init(0..4)` whose ends are
/// owned by live executors, in any arrangement (both ends at one executor included).
fn state() -> impl Strategy<Value = MemoryResources> {
    let channel = (0usize..3, payload(), 0usize..3, payload());
    (prop::collection::vec(payload(), 3), prop::collection::btree_map(0u64..4, channel, 0..4)).prop_map(
        |(data, channels)| {
            let mut s = MemoryResources::default();
            for (cre, d) in EXECUTORS.into_iter().zip(data) {
                s.executors.insert(cre, d);
            }
            for (k, (plus, hp, minus, hm)) in channels {
                let name = ChannelName::Init(k);
                s.channels.insert(
                    name,
                    Channel {
                        name,
                        identity: Identity::Gen(k),
                        plus: End { owner: EXECUTORS[plus], h: hp },
                        minus: End { owner: EXECUTORS[minus], h: hm },
                    },
                );
            }
            s
        },
    )
}

fn observe(s: &MemoryResources, cre: Cre) -> View {
    infallible(context(s, &cre)).unwrap()
}

fn replay(initial: &MemoryResources, journal: &[Record]) -> MemoryResources {
    let mut s = initial.clone();
    for (i, record) in journal.iter().enumerate() {
        replay_record(&mut s, record, i as u64 + 1).unwrap();
    }
    s
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(3000))]

    /// On an exact observation, a legal execution realizes; replaying its record gives the same
    /// state; and the updated view is the new observation (`Rel` with no arrivals, D-V2).
    #[test]
    fn a_legal_execution_on_an_exact_view_realizes_to_the_next_observation(
        initial in state(), actor in 0usize..3, raw in raw_steps(),
    ) {
        let actor = EXECUTORS[actor];
        let view = observe(&initial, actor);
        let steps = guided_execution(&view, &raw);
        let Ok(Some(local)) = check(&view, 0, &steps) else { return Ok(()) };

        let mut s = initial.clone();
        let at = Position { actor, x: 0, n: 0, generation: 0, record: 1 };
        let realized = realize(&mut s, at, &view, &steps).expect("D-T: a legal execution realizes");
        let record = Record { generation: 0, actor, steps: realized.steps.clone(), decl: None };
        prop_assert_eq!(&replay(&initial, &[record]), &s, "replay equals realization");
        prop_assert_eq!(updated_view(&local, &realized.rho), observe(&s, actor));
        prop_assert!(!realized.touched.contains(&actor));
    }

    /// D-T at the DEM: a local execution legal on an earlier view still realizes after another
    /// executor has committed in between, whatever that commit did; and the journal replays to
    /// the state the two realizations produced.
    #[test]
    fn a_legal_execution_realizes_after_others_committed(
        initial in state(), first in raw_steps(), second in raw_steps(),
    ) {
        let (a, b) = (EXECUTORS[0], EXECUTORS[1]);
        let view_a = observe(&initial, a);
        let view_b = observe(&initial, b);
        let steps_a = guided_execution(&view_a, &first);
        let steps_b = guided_execution(&view_b, &second);
        let (Ok(Some(_)), Ok(Some(_))) = (check(&view_a, 0, &steps_a), check(&view_b, 0, &steps_b)) else {
            return Ok(());
        };

        let mut s = initial.clone();
        let by_b = realize(&mut s, Position { actor: b, x: 1, n: 0, generation: 0, record: 1 }, &view_b, &steps_b)
            .expect("b realizes on its exact view");
        let by_a = realize(&mut s, Position { actor: a, x: 0, n: 0, generation: 0, record: 2 }, &view_a, &steps_a);
        let by_a = by_a.expect("a realizes on its earlier view (D-T at the DEM)");
        let journal = [
            Record { generation: 0, actor: b, steps: by_b.steps, decl: None },
            Record { generation: 0, actor: a, steps: by_a.steps, decl: None },
        ];
        prop_assert_eq!(&replay(&initial, &journal), &s);
    }
}

#[test]
fn the_interleaving_property_is_not_vacuous() {
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;
    let mut runner = TestRunner::deterministic();
    let (mut both, mut stale_reads) = (0, 0);
    for _ in 0..2000 {
        let s = state().new_tree(&mut runner).unwrap().current();
        let (va, vb) = (observe(&s, EXECUTORS[0]), observe(&s, EXECUTORS[1]));
        let sa = guided_execution(&va, &raw_steps().new_tree(&mut runner).unwrap().current());
        let sb = guided_execution(&vb, &raw_steps().new_tree(&mut runner).unwrap().current());
        if matches!((check(&va, 0, &sa), check(&vb, 0, &sb)), (Ok(Some(_)), Ok(Some(_)))) {
            both += 1;
            let b_writes = sb.iter().any(|t| matches!(t, entelia_engine::LocalStep::Write { .. }));
            let a_reads = sa.iter().any(|t| matches!(t, entelia_engine::LocalStep::Read { .. }));
            stale_reads += usize::from(b_writes && a_reads);
        }
    }
    assert!(both > 600, "{both} interleavings with both executions legal");
    assert!(stale_reads > 50, "{stale_reads} where a reads on a view b has since written to");
}
