//! Realization (formal D5; engine.md §5.1–5.3), rule by rule, on actual states that differ from
//! the view as D5 allows: recorded arrivals, hidden endpoints, changed peers, actual names that a
//! local name happens to reuse.

use std::collections::{BTreeMap, BTreeSet};

use entelia_engine::legality::check;
use entelia_engine::realization::{Position, RealizationError, realize, updated_view};
use entelia_engine::resources::{Channel, End, MemoryResources, context, infallible};
use entelia_engine::{ChannelName, Cre, Endpoint, Identity, LocalStep, Payload, RealizedStep, Sign, View};

use LocalStep::*;
use Sign::{Minus, Plus};

const A: Cre = Identity::Gen(0);
const B: Cre = Identity::Gen(1);
const C: Cre = Identity::Gen(2);

fn p(pairs: &[(&str, u64)]) -> Payload {
    Payload::from_pairs(pairs.iter().map(|(m, c)| (m.as_bytes().to_vec(), *c))).unwrap()
}

fn init(k: u64) -> ChannelName {
    ChannelName::Init(k)
}

fn ep(k: u64, sign: Sign) -> Endpoint {
    Endpoint::new(init(k), sign)
}

/// A channel `init(k)`: `(k, + owner, h(+), − owner, h(−))`.
type ChannelSpec<'a> = (u64, Cre, &'a [(&'a str, u64)], Cre, &'a [(&'a str, u64)]);

/// Executors A, B, C with the given data; channels `init(k)` with `(+ owner, h(+), − owner, h(−))`.
fn state(data: [&[(&str, u64)]; 3], channels: &[ChannelSpec<'_>]) -> MemoryResources {
    let mut s = MemoryResources::default();
    for (cre, d) in [A, B, C].into_iter().zip(data) {
        s.executors.insert(cre, p(d));
    }
    for (k, plus, hp, minus, hm) in channels {
        let channel = Channel {
            name: init(*k),
            identity: Identity::Gen(*k),
            plus: End { owner: *plus, h: p(hp) },
            minus: End { owner: *minus, h: p(hm) },
        };
        s.channels.insert(init(*k), channel);
    }
    s
}

fn observe(s: &MemoryResources, cre: Cre) -> View {
    infallible(context(s, &cre)).unwrap()
}

fn at(x: u64, n: u64) -> Position {
    Position { actor: A, x, n, generation: 0, record: 1 }
}

/// Checks legality on the view, realizes, and returns the realization and the updated view.
fn commit(
    s: &mut MemoryResources,
    view: &View,
    pos: Position,
    steps: &[LocalStep],
) -> (Vec<RealizedStep>, BTreeSet<Cre>, Option<View>) {
    let local = check(view, pos.n, steps).expect("legal on the view");
    let r = realize(s, pos, view, steps).expect("realizes");
    let updated = local.map(|l| updated_view(&l, &r.rho));
    (r.steps, r.touched, updated)
}

#[test]
fn a_read_leaves_the_recorded_arrivals_in_the_residual() {
    // A reads through init(0)⁺; the payload it reads is h(init(0)⁻), written by B.
    let mut s = state([&[], &[], &[]], &[(0, A, &[], B, &[("m", 1)])]);
    let view = observe(&s, A);
    // After the observation B's further writes arrive: α(p) = {m, n}.
    s.channels.get_mut(&init(0)).unwrap().minus.h = p(&[("m", 2), ("n", 1)]);

    let read = Read { p: ep(0, Plus), u: p(&[]), v: p(&[("m", 1)]) };
    let (steps, touched, updated) = commit(&mut s, &view, at(0, 0), &[read]);
    // Realized as read(p̄, u + α(p), v), the endpoint read being the dual of A's.
    assert_eq!(
        steps,
        [RealizedStep::Read { q: ep(0, Minus), u: p(&[("m", 1), ("n", 1)]), v: p(&[("m", 1)]) }]
    );
    assert_eq!(s.channels[&init(0)].minus.h, p(&[("m", 1), ("n", 1)]));
    assert_eq!(s.executors[&A], p(&[("m", 1)]));
    assert!(touched.is_empty(), "a read changes only the actor's context");
    // The updated view holds the local residual, not the arrivals (D5: none enters the view).
    assert_eq!(updated.unwrap().endpoints[&ep(0, Plus)], p(&[]));
}

#[test]
fn a_write_reaches_whoever_owns_the_other_end_at_commit() {
    let mut s = state([&[("v", 1), ("k", 1)], &[], &[]], &[(0, A, &[("old", 1)], B, &[])]);
    let view = observe(&s, A);
    // B passed its end to C after A observed.
    s.channels.get_mut(&init(0)).unwrap().minus.owner = C;

    let write = Write { p: ep(0, Plus), d0: p(&[("k", 1)]), v: p(&[("v", 1)]) };
    let (steps, touched, _) = commit(&mut s, &view, at(0, 0), &[write]);
    assert_eq!(steps, [RealizedStep::Write { p: ep(0, Plus), d0: p(&[("k", 1)]), v: p(&[("v", 1)]) }]);
    assert_eq!(s.channels[&init(0)].plus.h, p(&[("old", 1), ("v", 1)]));
    assert_eq!(s.executors[&A], p(&[("k", 1)]));
    assert_eq!(touched, BTreeSet::from([C]));
}

#[test]
fn spawn_allocates_the_canonical_names_and_keeps_the_parents_data() {
    let mut s = state([&[("s", 1), ("v", 1)], &[], &[]], &[]);
    let view = observe(&s, A);
    let pos = Position { actor: A, x: 4, n: 2, generation: 1, record: 7 };
    let steps =
        [Comp { data: p(&[("s", 1), ("v", 1)]) }, Spawn { v: p(&[("v", 1)]), e: init(3), sigma: Minus }];
    let local = check(&view, 2, &steps).unwrap().unwrap();
    let r = realize(&mut s, pos, &view, &steps).unwrap();

    let e = ChannelName::Alloc { x: 4, n: 2, i: 2 };
    let child = Identity::At { generation: 1, record: 7, step: 2 };
    assert_eq!(r.steps[1], RealizedStep::Spawn { actor: A, child, v: p(&[("v", 1)]), e, sigma: Minus });
    assert_eq!(s.executors[&child], p(&[("v", 1)]));
    assert_eq!(s.executors[&A], p(&[("s", 1), ("v", 1)]), "Rule 5.4: the parent payload is preserved");
    let channel = &s.channels[&e];
    assert_eq!(channel.identity, child, "the channel allocated at step 2 has identity at(η, r, 2)");
    assert_eq!((channel.minus.owner, channel.plus.owner), (A, child));
    assert_eq!(r.rho, BTreeMap::from([(init(3), e)]));
    assert_eq!((r.children.clone(), r.touched.clone()), (vec![child], BTreeSet::from([child])));
    assert_eq!(
        updated_view(&local, &r.rho).endpoints.keys().copied().collect::<Vec<_>>(),
        [Endpoint::new(e, Minus)]
    );
}

#[test]
fn a_local_name_that_reuses_a_hidden_actual_name_is_renamed() {
    // init(9) exists between B and C; A cannot see it and uses the name locally (D-L5).
    let mut s = state([&[], &[], &[]], &[(0, A, &[], B, &[]), (9, B, &[("x", 1)], C, &[])]);
    let view = observe(&s, A);
    let steps =
        [Dup { q: ep(0, Plus), f: init(9), sigma: Plus }, Write { p: ep(9, Plus), d0: p(&[]), v: p(&[]) }];
    let (realized, _, updated) = commit(&mut s, &view, at(5, 0), &steps);

    let fresh = ChannelName::Alloc { x: 5, n: 0, i: 1 };
    assert_eq!(realized[1], RealizedStep::Write { p: Endpoint::new(fresh, Plus), d0: p(&[]), v: p(&[]) });
    assert_eq!(s.channels[&init(9)].plus.h, p(&[("x", 1)]), "the hidden channel is untouched");
    assert_eq!((s.channels[&fresh].plus.owner, s.channels[&fresh].minus.owner), (A, B));
    let names: Vec<_> = updated.unwrap().endpoints.keys().copied().collect();
    assert_eq!(names, [ep(0, Plus), Endpoint::new(fresh, Plus)]);
}

#[test]
fn dup_and_xfer_target_the_current_owner_of_the_dual_even_when_it_is_the_actor() {
    // A sees only init(0)⁺; it has since received init(0)⁻ (a hidden endpoint).
    let mut s = state([&[], &[], &[]], &[(0, A, &[], B, &[]), (1, A, &[], C, &[])]);
    let view = observe(&s, A);
    s.channels.get_mut(&init(0)).unwrap().minus.owner = A;

    let steps = [Dup { q: ep(0, Plus), f: init(4), sigma: Plus }, Xfer { p: ep(1, Plus), q: ep(0, Plus) }];
    let (realized, touched, updated) = commit(&mut s, &view, at(2, 0), &steps);
    let f = ChannelName::Alloc { x: 2, n: 0, i: 1 };
    assert_eq!(realized[0], RealizedStep::Dup { actor: A, target: A, q: ep(0, Plus), f, sigma: Plus });
    assert_eq!(realized[1], RealizedStep::Xfer { p: ep(1, Plus), q: ep(0, Plus), target: A });
    assert_eq!((s.channels[&f].plus.owner, s.channels[&f].minus.owner), (A, A));
    assert_eq!(s.channels[&init(1)].plus.owner, A, "a self-target leaves ownership unchanged");
    assert!(touched.is_empty());
    // The view follows the view, not the target: it drops what went to the owner of q̄.
    let names: Vec<_> = updated.unwrap().endpoints.keys().copied().collect();
    assert_eq!(names, [ep(0, Plus), Endpoint::new(f, Plus)]);

    // With B as the owner of q̄, the transferred endpoint moves to B.
    let mut s = state([&[], &[], &[]], &[(0, A, &[], B, &[]), (1, A, &[("w", 1)], C, &[])]);
    let view = observe(&s, A);
    let (realized, touched, _) = commit(&mut s, &view, at(3, 0), &[Xfer { p: ep(1, Plus), q: ep(0, Plus) }]);
    assert_eq!(realized, [RealizedStep::Xfer { p: ep(1, Plus), q: ep(0, Plus), target: B }]);
    assert_eq!(
        s.channels[&init(1)].plus,
        End { owner: B, h: p(&[("w", 1)]) },
        "payloads move with ownership unchanged"
    );
    assert_eq!(touched, BTreeSet::from([B]));
}

#[test]
fn close_and_term_reduce_the_channel_and_the_executor() {
    let mut s = state([&[("s", 1)], &[], &[]], &[(0, A, &[], A, &[])]);
    let view = observe(&s, A);
    let (realized, _, updated) = commit(&mut s, &view, at(0, 0), &[Close { e: init(0) }, Term]);
    assert_eq!(realized, [RealizedStep::Redc { e: init(0) }, RealizedStep::Rede { actor: A }]);
    assert_eq!(updated, None);
    assert!(!s.channels.contains_key(&init(0)) && !s.executors.contains_key(&A));
}

#[test]
fn defensive_checks_report_states_no_reachable_run_produces() {
    // Rel clause 1: the actor's data is the view's.
    let mut s = state([&[("s", 1)], &[], &[]], &[]);
    let mut view = observe(&s, A);
    view.data = p(&[("t", 1)]);
    let err = realize(&mut s, at(0, 0), &view, &[Comp { data: p(&[]) }]).unwrap_err();
    assert!(matches!(err, RealizationError::Failed { step: 0, .. }), "{err:?}");

    // TermSide: an endpoint the closed view does not show (D-I excludes it under a right).
    let mut s = state([&[], &[], &[]], &[(0, A, &[], B, &[])]);
    let empty = View { data: p(&[]), endpoints: BTreeMap::new() };
    assert_eq!(check(&empty, 0, &[Term]), Ok(None));
    let err = realize(&mut s, at(0, 0), &empty, &[Term]).unwrap_err();
    assert!(matches!(err, RealizationError::Failed { step: 1, .. }), "{err:?}");

    // Rel clause 3: the value read is in the actual payload.
    let mut s = state([&[], &[], &[]], &[(0, A, &[], B, &[("m", 1)])]);
    let mut view = observe(&s, A);
    view.endpoints.insert(ep(0, Plus), p(&[("z", 1)]));
    let err = realize(&mut s, at(0, 0), &view, &[Read { p: ep(0, Plus), u: p(&[]), v: p(&[("z", 1)]) }])
        .unwrap_err();
    assert!(matches!(err, RealizationError::Failed { step: 1, .. }), "{err:?}");
}

#[test]
fn arrivals_beyond_the_count_range_are_a_count_limit() {
    let max = u64::MAX;
    let mut s = state([&[("m", 1)], &[], &[]], &[(0, A, &[], B, &[])]);
    let view = observe(&s, A);
    s.channels.get_mut(&init(0)).unwrap().plus.h = p(&[("m", max)]);
    let write = Write { p: ep(0, Plus), d0: p(&[]), v: p(&[("m", 1)]) };
    assert_eq!(check(&view, 0, std::slice::from_ref(&write)).map(|v| v.is_some()), Ok(true));
    assert_eq!(realize(&mut s, at(0, 0), &view, &[write]), Err(RealizationError::CountLimit { step: 1 }));
}
