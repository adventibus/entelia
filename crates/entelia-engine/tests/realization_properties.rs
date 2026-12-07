//! Properties of realization over random valid states and view-guided local executions.

use entelia_engine::legality::check;
use entelia_engine::realization::{Position, realize, replay_record, updated_view};
use entelia_engine::resources::{Channel, End, MemoryResources, context, infallible};
use entelia_engine::{ChannelName, Cre, Endpoint, Identity, LocalStep, Payload, RealizedStep, Record, View};
use proptest::prelude::*;
use proptest::test_runner::TestCaseError;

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
    /// state; and the updated view is the new observation (`Rel` with no arrivals, D-V2), or the
    /// actor has ended (`term`).
    #[test]
    fn a_legal_execution_on_an_exact_view_realizes_to_the_next_observation(
        initial in state(), actor in 0usize..3, raw in raw_steps(),
    ) {
        let actor = EXECUTORS[actor];
        let view = observe(&initial, actor);
        let steps = guided_execution(&view, &raw);
        let Ok(local) = check(&view, 0, &steps) else { return Ok(()) };

        let mut s = initial.clone();
        let at = Position { actor, x: 0, n: 0, generation: 0, record: 1 };
        let realized = realize(&mut s, at, &view, &steps).expect("D-T: a legal execution realizes");
        let record = Record { generation: 0, actor, steps: realized.steps.clone(), decl: None };
        prop_assert_eq!(&replay(&initial, &[record]), &s, "replay equals realization");
        match local {
            Some(local) => prop_assert_eq!(updated_view(&local, &realized.rho), observe(&s, actor)),
            None => prop_assert!(realized.ended && !s.executors.contains_key(&actor)),
        }
        prop_assert!(!realized.touched.contains(&actor));
    }

    /// D-T at the DEM: a local execution legal on an earlier view still realizes after another
    /// executor has committed in between, whatever that commit did (see [`interleave`]).
    #[test]
    fn a_legal_execution_realizes_after_others_committed(
        initial in state(), first in raw_steps(), second in raw_steps(),
    ) {
        let view_a = observe(&initial, EXECUTORS[0]);
        let view_b = observe(&initial, EXECUTORS[1]);
        interleave(&initial, guided_execution(&view_a, &first), guided_execution(&view_b, &second))?;
    }

    /// The same where the earlier commit begins by writing into a channel shared with `a`, and
    /// `a`'s execution begins by reading through it: reads with arrivals, every case.
    #[test]
    fn a_read_on_an_earlier_view_keeps_the_arrivals(
        initial in state(), first in raw_steps(), second in raw_steps(), seeds in (any::<u64>(), any::<u64>()),
    ) {
        let (a, b) = (EXECUTORS[0], EXECUTORS[1]);
        let view_a = observe(&initial, a);
        let view_b = observe(&initial, b);
        // A channel with a's end p_a and b's end p_b = p̄_a.
        let shared = view_a.endpoints.keys().copied().find(|p| {
            initial.channels[&p.chan].end(p.sign.flip()).owner == b
        });
        let Some(p_a) = shared else { return Ok(()) };
        let p_b = p_a.dual();
        let (d0, v) = split(&view_b.data, seeds.0);
        prop_assume!(!v.is_empty());
        let (u, read) = split(&view_a.endpoints[&p_a], seeds.1);
        let write = LocalStep::Write { p: p_b, d0: d0.clone(), v };
        let mut steps_b = vec![write];
        let after_write = View { data: d0, ..view_b.clone() };
        steps_b.extend(guided_execution(&after_write, &second));
        let mut steps_a = vec![LocalStep::Read { p: p_a, u, v: read }];
        let after_read = check(&view_a, 0, &steps_a).unwrap().unwrap();
        steps_a.extend(guided_execution(&after_read, &first));
        interleave(&initial, steps_a, steps_b)?;
    }
}

/// `b` commits `steps_b` on its exact view, then `a` commits `steps_a`, legal on the view it
/// observed before `b`'s commit. Checks: `a`'s commit realizes (D-T at the DEM); the journal
/// replays to the state the two realizations produced (E5); and every read of `a` leaves exactly
/// its local residual plus what `b` wrote to that endpoint since the observation (`u + α(p)`, D5,
/// D-V2), computed from `b`'s record, independently of `realize`. Illegal executions are skipped.
fn interleave(
    initial: &MemoryResources,
    steps_a: Vec<LocalStep>,
    steps_b: Vec<LocalStep>,
) -> Result<(), TestCaseError> {
    let (a, b) = (EXECUTORS[0], EXECUTORS[1]);
    let view_a = observe(initial, a);
    let view_b = observe(initial, b);
    let (Ok(_), Ok(_)) = (check(&view_a, 0, &steps_a), check(&view_b, 0, &steps_b)) else {
        return Ok(());
    };

    let mut s = initial.clone();
    let by_b =
        realize(&mut s, Position { actor: b, x: 1, n: 0, generation: 0, record: 1 }, &view_b, &steps_b)
            .expect("b realizes on its exact view");
    let by_a =
        realize(&mut s, Position { actor: a, x: 0, n: 0, generation: 0, record: 2 }, &view_a, &steps_a);
    let by_a = by_a.expect("a realizes on its earlier view (D-T at the DEM)");

    // α(p): b's writes, in actual names (b's commit renames nothing a observed).
    let arrived = |q: Endpoint| -> Payload {
        by_b.steps.iter().fold(Payload::new(), |sum, t| match t {
            RealizedStep::Write { p, v, .. } if *p == q => sum.checked_add(v).unwrap(),
            _ => sum,
        })
    };
    for (local, actual) in steps_a.iter().zip(&by_a.steps) {
        if let (LocalStep::Read { u, .. }, RealizedStep::Read { q, u: residual, .. }) = (local, actual) {
            prop_assert_eq!(residual, &u.checked_add(&arrived(*q)).unwrap(), "residual u + α(p)");
        }
    }
    let journal = [
        Record { generation: 0, actor: b, steps: by_b.steps, decl: None },
        Record { generation: 0, actor: a, steps: by_a.steps, decl: None },
    ];
    prop_assert_eq!(&replay(initial, &journal), &s);
    Ok(())
}

#[test]
fn the_interleaving_property_is_not_vacuous() {
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;
    let mut runner = TestRunner::deterministic();
    let (mut both, mut stale_reads, mut terms) = (0, 0, 0);
    for _ in 0..2000 {
        let s = state().new_tree(&mut runner).unwrap().current();
        let (va, vb) = (observe(&s, EXECUTORS[0]), observe(&s, EXECUTORS[1]));
        let sa = guided_execution(&va, &raw_steps().new_tree(&mut runner).unwrap().current());
        let sb = guided_execution(&vb, &raw_steps().new_tree(&mut runner).unwrap().current());
        let (Ok(la), Ok(_)) = (check(&va, 0, &sa), check(&vb, 0, &sb)) else { continue };
        both += 1;
        terms += usize::from(la.is_none());
        // b writes into the dual of an endpoint a reads through, so a's read sees arrivals.
        let b_writes: Vec<Endpoint> = sb
            .iter()
            .filter_map(|t| if let LocalStep::Write { p, .. } = t { Some(*p) } else { None })
            .collect();
        let a_reads_arrivals =
            sa.iter().any(|t| matches!(t, LocalStep::Read { p, .. } if b_writes.contains(&p.dual())));
        stale_reads += usize::from(a_reads_arrivals);
    }
    assert!(both > 600, "{both} interleavings with both executions legal");
    // Rare here; a_read_on_an_earlier_view_keeps_the_arrivals covers reads with arrivals.
    assert!(stale_reads > 0, "{stale_reads} where a reads arrivals b has written since the observation");
    assert!(terms > 20, "{terms} where a's execution ends with term");
}
