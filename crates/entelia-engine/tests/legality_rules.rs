//! Local legality (formal D3, `LExec_n`; engine.md §4): each rule's premise and effect, each
//! failure, and steps checked against the view reached so far.

use entelia_engine::legality::{IllegalStep, Limit, LimitExceeded, Premise, Refused, check, is_closed};
use entelia_engine::{ChannelName, Context, Endpoint, LocalStep, Payload, Sign, View};

use LocalStep::*;
use Sign::{Minus, Plus};

fn p(pairs: &[(&str, u64)]) -> Payload {
    Payload::from_pairs(pairs.iter().map(|(m, c)| (m.as_bytes().to_vec(), *c))).unwrap()
}

fn init(k: u64) -> ChannelName {
    ChannelName::Init(k)
}

fn ep(k: u64, sign: Sign) -> Endpoint {
    Endpoint::new(init(k), sign)
}

fn view(data: &[(&str, u64)], endpoints: &[(Endpoint, &[(&str, u64)])]) -> View {
    Context { data: p(data), endpoints: endpoints.iter().map(|(e, h)| (*e, p(h))).collect() }
}

fn legal(view: &View, steps: &[LocalStep]) -> View {
    check(view, 0, steps).unwrap().expect("not ended")
}

fn refused(view: &View, n: u64, steps: &[LocalStep]) -> (usize, Premise) {
    match check(view, n, steps).unwrap_err() {
        Refused::Illegal(IllegalStep { index, premise }) => (index, premise),
        Refused::Limit(limit) => panic!("a limit, not a premise: {limit}"),
    }
}

fn beyond_a_limit(view: &View, steps: &[LocalStep]) -> LimitExceeded {
    match check(view, 0, steps).unwrap_err() {
        Refused::Limit(limit) => limit,
        Refused::Illegal(illegal) => panic!("illegal, not a limit: {illegal}"),
    }
}

#[test]
fn an_execution_has_at_least_one_step() {
    assert_eq!(refused(&View::default(), 0, &[]), (0, Premise::EmptyExecution));
}

#[test]
fn comp_is_unrestricted() {
    let before = view(&[("a", 1)], &[(ep(0, Plus), &[("m", 1)])]);
    let after = legal(&before, &[Comp { data: p(&[("z", 9)]) }, Comp { data: p(&[]) }]);
    assert_eq!(after, view(&[], &[(ep(0, Plus), &[("m", 1)])]));
}

#[test]
fn write_needs_the_endpoint_and_an_exact_split_of_the_data() {
    let v = view(&[("a", 1), ("b", 1)], &[(ep(0, Plus), &[])]);
    let write = |e, d0: &[(&str, u64)], val: &[(&str, u64)]| Write { p: e, d0: p(d0), v: p(val) };

    assert_eq!(
        refused(&v, 0, &[write(ep(0, Minus), &[("a", 1)], &[("b", 1)])]),
        (1, Premise::EndpointNotOwned)
    );
    assert_eq!(refused(&v, 0, &[write(ep(0, Plus), &[("a", 1)], &[])]), (1, Premise::DataMismatch));
    assert_eq!(refused(&v, 0, &[write(ep(0, Plus), &[("a", 1)], &[("c", 1)])]), (1, Premise::DataMismatch));

    // p̄ not in the view: the write leaves the view's payloads alone.
    assert_eq!(
        legal(&v, &[write(ep(0, Plus), &[("a", 1)], &[("b", 1)])]),
        view(&[("a", 1)], &[(ep(0, Plus), &[])])
    );
    // An empty value is a legal write.
    assert_eq!(legal(&v, &[write(ep(0, Plus), &[("a", 1), ("b", 1)], &[])]), v);
}

#[test]
fn write_to_an_own_channel_arrives_at_the_dual_in_the_view() {
    let v = view(&[("a", 2)], &[(ep(0, Plus), &[]), (ep(0, Minus), &[("old", 1)])]);
    let after = legal(&v, &[Write { p: ep(0, Plus), d0: p(&[("a", 1)]), v: p(&[("a", 1)]) }]);
    assert_eq!(after, view(&[("a", 1)], &[(ep(0, Plus), &[]), (ep(0, Minus), &[("a", 1), ("old", 1)])]));
}

#[test]
fn read_needs_the_endpoint_and_an_exact_split_of_its_incoming_payload() {
    let v = view(&[("d", 1)], &[(ep(0, Plus), &[("m", 2), ("n", 1)])]);
    let read = |e, u: &[(&str, u64)], val: &[(&str, u64)]| Read { p: e, u: p(u), v: p(val) };

    assert_eq!(refused(&v, 0, &[read(ep(1, Plus), &[], &[])]), (1, Premise::EndpointNotOwned));
    assert_eq!(refused(&v, 0, &[read(ep(0, Plus), &[], &[("m", 2)])]), (1, Premise::PayloadMismatch));
    assert_eq!(refused(&v, 0, &[read(ep(0, Plus), &[("n", 1)], &[("m", 3)])]), (1, Premise::PayloadMismatch));

    let after = legal(&v, &[read(ep(0, Plus), &[("n", 1)], &[("m", 2)])]);
    assert_eq!(after, view(&[("d", 1), ("m", 2)], &[(ep(0, Plus), &[("n", 1)])]));
    let all = legal(&v, &[read(ep(0, Plus), &[], &[("m", 2), ("n", 1)])]);
    assert_eq!(all, view(&[("d", 1), ("m", 2), ("n", 1)], &[(ep(0, Plus), &[])]));
}

#[test]
fn spawn_needs_contained_data_and_a_fresh_channel_and_keeps_the_parents_data() {
    let v = view(&[("a", 2)], &[(ep(0, Minus), &[])]);
    let spawn = |val: &[(&str, u64)], k, sigma| Spawn { v: p(val), e: init(k), sigma };

    assert_eq!(refused(&v, 0, &[spawn(&[("a", 3)], 1, Plus)]), (1, Premise::NotContained));
    assert_eq!(refused(&v, 0, &[spawn(&[("b", 1)], 1, Plus)]), (1, Premise::NotContained));
    // Either end of the named channel in the view makes the name unusable.
    assert_eq!(refused(&v, 0, &[spawn(&[("a", 1)], 0, Plus)]), (1, Premise::NameInUse));
    assert_eq!(refused(&v, 0, &[spawn(&[("a", 1)], 0, Minus)]), (1, Premise::NameInUse));

    let after = legal(&v, &[spawn(&[("a", 2)], 1, Minus)]);
    assert_eq!(after, view(&[("a", 2)], &[(ep(0, Minus), &[]), (ep(1, Minus), &[])]));
    assert_eq!(legal(&v, &[spawn(&[], 1, Plus)]).endpoints.len(), 2);
}

#[test]
fn dup_adds_the_peer_end_only_when_the_executor_owns_the_dual() {
    let away = view(&[], &[(ep(0, Plus), &[])]);
    let dup = |q, k, sigma| Dup { q, f: init(k), sigma };

    assert_eq!(refused(&away, 0, &[dup(ep(0, Minus), 1, Plus)]), (1, Premise::EndpointNotOwned));
    assert_eq!(refused(&away, 0, &[dup(ep(0, Plus), 0, Plus)]), (1, Premise::NameInUse));
    // The named channel's other end in the view is enough to make the name unusable.
    assert_eq!(refused(&away, 0, &[dup(ep(0, Plus), 0, Minus)]), (1, Premise::NameInUse));

    // q̄ not in the view: f^−σ goes to the owner of q̄, outside the view.
    assert_eq!(
        legal(&away, &[dup(ep(0, Plus), 1, Minus)]),
        view(&[], &[(ep(0, Plus), &[]), (ep(1, Minus), &[])])
    );
    // q̄ in the view: the executor is the target and keeps both new ends (self-target).
    let both = view(&[], &[(ep(0, Plus), &[]), (ep(0, Minus), &[])]);
    let after = legal(&both, &[dup(ep(0, Plus), 1, Plus)]);
    assert_eq!(
        after.endpoints.keys().copied().collect::<Vec<_>>(),
        [ep(0, Plus), ep(0, Minus), ep(1, Plus), ep(1, Minus)]
    );
}

#[test]
fn xfer_drops_the_endpoint_unless_the_executor_owns_the_dual_of_the_carrier() {
    let v = view(&[], &[(ep(0, Plus), &[]), (ep(1, Plus), &[("m", 1)])]);
    let xfer = |a, b| Xfer { p: a, q: b };

    assert_eq!(refused(&v, 0, &[xfer(ep(2, Plus), ep(0, Plus))]), (1, Premise::EndpointNotOwned));
    assert_eq!(refused(&v, 0, &[xfer(ep(1, Plus), ep(0, Minus))]), (1, Premise::EndpointNotOwned));

    assert_eq!(legal(&v, &[xfer(ep(1, Plus), ep(0, Plus))]), view(&[], &[(ep(0, Plus), &[])]));
    // D3 has no p ≠ q premise: sending an endpoint across itself is legal, and it leaves the view.
    assert_eq!(legal(&v, &[xfer(ep(0, Plus), ep(0, Plus))]), view(&[], &[(ep(1, Plus), &[("m", 1)])]));

    // Self-target: q̄ in the view, so the executor keeps p (and its incoming payload).
    let own = view(&[], &[(ep(0, Plus), &[]), (ep(0, Minus), &[]), (ep(1, Plus), &[("m", 1)])]);
    assert_eq!(legal(&own, &[xfer(ep(1, Plus), ep(0, Plus))]), own);
    assert_eq!(legal(&own, &[xfer(ep(0, Minus), ep(0, Plus))]), own);
}

#[test]
fn close_needs_both_ends_with_empty_payloads() {
    let v = view(
        &[],
        &[
            (ep(0, Plus), &[]),
            (ep(0, Minus), &[]),
            (ep(1, Plus), &[]),
            (ep(2, Plus), &[("m", 1)]),
            (ep(2, Minus), &[]),
        ],
    );
    let close = |k| Close { e: init(k) };

    assert_eq!(refused(&v, 0, &[close(1)]), (1, Premise::EndpointNotOwned));
    let minus_only = view(&[], &[(ep(1, Minus), &[])]);
    assert_eq!(refused(&minus_only, 0, &[close(1)]), (1, Premise::EndpointNotOwned));
    assert_eq!(refused(&v, 0, &[close(3)]), (1, Premise::EndpointNotOwned));
    assert_eq!(refused(&v, 0, &[close(2)]), (1, Premise::CloseNonempty));
    let minus_full = view(&[], &[(ep(2, Plus), &[]), (ep(2, Minus), &[("m", 1)])]);
    assert_eq!(refused(&minus_full, 0, &[close(2)]), (1, Premise::CloseNonempty));

    let after = legal(&v, &[close(0)]);
    assert_eq!(after, view(&[], &[(ep(1, Plus), &[]), (ep(2, Plus), &[("m", 1)]), (ep(2, Minus), &[])]));
}

#[test]
fn term_needs_an_empty_view_the_first_commit_and_a_closed_observation() {
    let closed = view(&[("s", 1)], &[(ep(0, Plus), &[]), (ep(0, Minus), &[])]);
    assert!(is_closed(&closed));
    let close_then_term = [Close { e: init(0) }, Term];

    assert_eq!(check(&closed, 0, &close_then_term), Ok(None));
    assert_eq!(check(&View::default(), 0, &[Term]), Ok(None));
    assert_eq!(refused(&closed, 0, &[Term]), (1, Premise::TermNotEmpty));
    assert_eq!(refused(&closed, 1, &close_then_term), (2, Premise::TermNotFirstCommit));
    assert_eq!(
        refused(&closed, 0, &[Close { e: init(0) }, Term, Comp { data: p(&[]) }]),
        (3, Premise::StepAfterTerm)
    );
    assert_eq!(refused(&closed, 0, &[Term, Term]), (1, Premise::TermNotEmpty));

    // As `terminate_refused_open_view` of `Distributed/Run.lean` (D-L5): a spawned executor's view
    // {e⁻} is not closed. Emptying the view locally does not help: closedness is that of the
    // right's view at observation.
    let open = view(&[], &[(ep(0, Minus), &[])]);
    assert!(!is_closed(&open));
    assert_eq!(
        refused(&open, 0, &[Xfer { p: ep(0, Minus), q: ep(0, Minus) }, Term]),
        (2, Premise::TermViewNotClosed)
    );
    // Premises are checked in order: a non-empty view is reported first.
    assert_eq!(refused(&open, 3, &[Term]), (1, Premise::TermNotEmpty));
}

#[test]
fn each_step_is_checked_on_the_view_reached_so_far() {
    let v = view(&[("a", 1)], &[(ep(0, Plus), &[]), (ep(0, Minus), &[])]);
    // A write on e⁺ is read back on e⁻ in the same execution.
    let after = legal(
        &v,
        &[
            Write { p: ep(0, Plus), d0: p(&[]), v: p(&[("a", 1)]) },
            Read { p: ep(0, Minus), u: p(&[]), v: p(&[("a", 1)]) },
        ],
    );
    assert_eq!(after, v);

    // A local name is fresh again once its channel left the view (D5: it then names a new
    // allocation).
    let away = view(&[], &[(ep(0, Plus), &[])]);
    let reuse = [
        Spawn { v: p(&[]), e: init(5), sigma: Plus },
        Xfer { p: ep(5, Plus), q: ep(0, Plus) },
        Spawn { v: p(&[]), e: init(5), sigma: Minus },
    ];
    assert_eq!(legal(&away, &reuse), view(&[], &[(ep(0, Plus), &[]), (ep(5, Minus), &[])]));

    // A name is in use as soon as a previous step added it.
    let twice =
        [Spawn { v: p(&[]), e: init(5), sigma: Plus }, Dup { q: ep(0, Plus), f: init(5), sigma: Plus }];
    assert_eq!(refused(&away, 0, &twice), (2, Premise::NameInUse));

    // The index is that of the first failing step.
    let third =
        [Comp { data: p(&[("x", 1)]) }, Comp { data: p(&[]) }, Read { p: ep(9, Plus), u: p(&[]), v: p(&[]) }];
    assert_eq!(refused(&away, 0, &third), (3, Premise::EndpointNotOwned));
}

#[test]
fn legal_steps_beyond_the_count_range_are_a_limit_not_illegal() {
    // Both steps are legal in D3 (counts are unbounded there); their results exceed 2^64 − 1.
    let max = u64::MAX;
    let v = view(&[("m", max)], &[(ep(0, Plus), &[("m", 1)]), (ep(0, Minus), &[("m", max)])]);
    let read = Read { p: ep(0, Plus), u: p(&[]), v: p(&[("m", 1)]) };
    assert_eq!(beyond_a_limit(&v, &[read]), LimitExceeded { index: 1, limit: Limit::Count });
    let write = Write { p: ep(0, Plus), d0: p(&[("m", max - 1)]), v: p(&[("m", 1)]) };
    assert_eq!(beyond_a_limit(&v, &[write]), LimitExceeded { index: 1, limit: Limit::Count });
    // A split whose sum is unrepresentable cannot equal the data: an ordinary mismatch.
    let split = Write { p: ep(0, Plus), d0: p(&[("m", max)]), v: p(&[("m", 1)]) };
    assert_eq!(refused(&v, 0, &[split]), (1, Premise::DataMismatch));
}

#[test]
fn an_illegal_step_after_a_count_beyond_the_range_is_illegal() {
    // The check counts exactly, so it goes on after the first count beyond 2^64 − 1: an illegal
    // step later makes the execution illegal, not a limit.
    let max = u64::MAX;
    let v = view(&[("m", max)], &[(ep(0, Plus), &[("m", 1)])]);
    let read = Read { p: ep(0, Plus), u: p(&[]), v: p(&[("m", 1)]) };
    let foreign = Write { p: ep(5, Plus), d0: p(&[]), v: p(&[]) };
    assert_eq!(refused(&v, 0, &[read.clone(), foreign]), (2, Premise::EndpointNotOwned));
    let too_big = Comp { data: p(&[("m", max)]) };
    assert_eq!(
        refused(&v, 0, &[read.clone(), too_big, Close { e: init(7) }]),
        (3, Premise::EndpointNotOwned)
    );
    // A premise over the exact counts: data 2^64 split into 2^63 + 2^63 is a legal write; the
    // execution is refused only as a limit, at the step that first went beyond.
    let half = p(&[("m", 1 << 63)]);
    let split = Write { p: ep(0, Plus), d0: half.clone(), v: half };
    assert_eq!(beyond_a_limit(&v, &[read.clone(), split]), LimitExceeded { index: 1, limit: Limit::Count });
    // Back within the range at the end: still refused, at the step that went beyond.
    let small = Comp { data: p(&[]) };
    assert_eq!(beyond_a_limit(&v, &[read, small]), LimitExceeded { index: 1, limit: Limit::Count });
}

#[test]
fn premise_codes_are_the_api_codes() {
    let codes: Vec<_> = [
        Premise::EndpointNotOwned,
        Premise::DataMismatch,
        Premise::PayloadMismatch,
        Premise::NotContained,
        Premise::NameInUse,
        Premise::CloseNonempty,
        Premise::TermNotEmpty,
        Premise::TermNotFirstCommit,
        Premise::TermViewNotClosed,
        Premise::StepAfterTerm,
    ]
    .iter()
    .map(|premise| premise.code())
    .collect();
    let engine = include_str!("../../../docs/spec/engine.md");
    let api = include_str!("../../../docs/spec/api.md");
    let openapi = include_str!("../../../api/openapi.yaml");
    for code in codes {
        assert!(engine.contains(&format!("`{code}`")), "{code} is not in engine.md §4");
        assert!(api.contains(&format!("`{code}`")), "{code} is not in api.md §3.2");
        assert!(openapi.contains(code), "{code} is not in the IllegalStep premise enum");
    }
}
