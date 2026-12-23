//! The history checker's own validation (`verification.md` §8): conforming histories pass; each
//! kind of non-conformance fails; missing evidence is inconclusive, never a pass.
//!
//! The "server" answers are made by a reference run on a second oracle, then altered where a test
//! plays a faulty server.

use entelia_test_oracle::Oracle;
use entelia_test_oracle::check::{
    Acquired, Answer, Checker, CommitAnswer, Inference, Kind, Op, Verdict, parse_steps,
};
use serde_json::{Value, json};

/// `gen:0` and `gen:1`, joined by `init(0)` (`+` at `gen:0`, `-` at `gen:1`).
fn m0() -> Value {
    json!({
        "executors": [{"cre": "gen:0", "data": [{"msg": "YQ==", "count": 1}]},
                      {"cre": "gen:1", "data": []}],
        "channels": [{"name": {"init": 0},
                      "plus": {"owner": "gen:0", "payload": []},
                      "minus": {"owner": "gen:1", "payload": []}}],
    })
}

/// `gen:0` sends its message `a` on `init(0)+`.
fn send_a() -> Value {
    json!([{"op": "comp", "data": [{"msg": "YQ==", "count": 1}]},
           {"op": "write", "ep": {"chan": {"init": 0}, "sign": "+"}, "rest": [], "value": [{"msg": "YQ==", "count": 1}]}])
}

struct History {
    reference: Oracle,
    ops: Vec<Op>,
    clock: f64,
}

impl History {
    fn new() -> History {
        History { reference: Oracle::new(&m0()), ops: vec![], clock: 1000.0 }
    }

    /// An operation answered at once (a 5 ms window) after the previous one.
    fn push(&mut self, kind: Kind) -> u64 {
        let id = self.ops.len() as u64;
        self.clock += 10.0;
        self.ops.push(Op { id, send: self.clock, recv: self.clock + 5.0, kind });
        id
    }

    /// An acquire whose lease (if any) is asked to end at `lease_expires`.
    fn acquire(&mut self, cre: &str, worker: &str, lease_expires: Option<f64>) -> u64 {
        let (x, view, observed_at) = self.reference.acquire(cre, worker).expect("reference acquire");
        let send = self.clock + 10.0;
        let answer = Acquired { executor: cre.into(), x, view, observed_at, lease_expires };
        self.push(Kind::Acquire {
            worker: worker.into(),
            requested: Some(cre.into()),
            lease_ms: lease_expires.map(|end| (end - send) as u64),
            answer: Answer::Known(answer),
            credential: vec![None],
            outside: None,
        });
        x
    }

    fn commit_answered(
        &mut self,
        cre: &str,
        worker: &str,
        x: u64,
        n: u64,
        steps: Value,
        answer: CommitAnswer,
    ) {
        self.push(Kind::Commit {
            executor: cre.into(),
            worker: worker.into(),
            x,
            n,
            steps: parse_steps(&steps),
            answer: Answer::Known(answer),
        });
    }

    fn commit(&mut self, cre: &str, worker: &str, x: u64, n: u64, steps: Value) {
        let view = self.reference.commit(cre, worker, x, n, &steps).expect("reference commit");
        let (record, generation) = (self.reference.journal_len(), self.reference.generation());
        self.push(Kind::Commit {
            executor: cre.into(),
            worker: worker.into(),
            x,
            n,
            steps: parse_steps(&steps),
            answer: Answer::Known(CommitAnswer::Applied { record, generation, view: Answer::Known(view) }),
        });
    }

    fn release(&mut self, cre: &str, worker: &str, x: u64) {
        self.reference.release(cre, worker, x).expect("reference release");
        self.push(Kind::Release {
            executor: cre.into(),
            worker: worker.into(),
            x,
            answer: Answer::Known(true),
        });
    }

    fn snapshot(&mut self) {
        let snapshot = self.reference.snapshot();
        self.push(Kind::Snapshot { snapshot });
    }

    fn check(self) -> Verdict {
        Checker::new(self.ops).run(Oracle::new(&m0()))
    }
}

fn passes(v: Verdict) -> Vec<Inference> {
    match v {
        Verdict::Pass { inferred } => inferred,
        other => panic!("expected a pass, got {other:?}"),
    }
}

fn fails(v: Verdict) -> String {
    match v {
        Verdict::Fail { reason } => reason,
        other => panic!("expected a failure, got {other:?}"),
    }
}

#[test]
fn a_conforming_history_passes_with_nothing_inferred() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.commit("gen:0", "w", x, 0, send_a());
    h.release("gen:0", "w", x);
    let y = h.acquire("gen:1", "v", None);
    h.commit("gen:1", "v", y, 0, json!([]));
    h.snapshot();
    assert_eq!(passes(h.check()), vec![]);
}

#[test]
fn operations_overlapping_in_time_are_ordered_by_their_facts() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    let y = h.acquire("gen:1", "v", None);
    h.commit("gen:0", "w", x, 0, send_a());
    h.commit("gen:1", "v", y, 0, json!([]));
    h.snapshot();
    // All four overlap; the recorded order is reversed.
    for (i, op) in h.ops.iter_mut().take(4).enumerate() {
        op.send = 1000.0 + (3 - i) as f64;
        op.recv = 2000.0;
    }
    assert_eq!(passes(h.check()), vec![]);
}

#[test]
fn a_second_right_while_one_is_held_fails() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    // A faulty server issues a second right for gen:0, unleased and not released.
    h.reference.revoke("gen:0");
    let _ = h.acquire("gen:0", "v", None);
    h.snapshot();
    let _ = x;
    let why = fails(h.check());
    assert!(why.contains("cannot have ended"), "{why}");
}

#[test]
fn a_lease_expiry_is_admitted_only_after_the_lease_can_have_ended() {
    // Expirable: the first right's lease ends before the second acquire answers.
    let mut h = History::new();
    let end = h.clock + 12.0;
    let x = h.acquire("gen:0", "w", Some(end));
    h.reference.revoke("gen:0"); // the reference expires it
    let _ = h.acquire("gen:0", "v", Some(5000.0));
    h.snapshot();
    let inferred = passes(h.check());
    assert_eq!(inferred, vec![Inference::Expiry { executor: "gen:0".into(), x, before: 1 }]);

    // Not expirable: the lease ends after the second acquire's answer.
    let mut h = History::new();
    let _ = h.acquire("gen:0", "w", Some(9000.0));
    h.reference.revoke("gen:0");
    let _ = h.acquire("gen:0", "v", Some(9000.0));
    h.snapshot();
    fails(h.check());
}

#[test]
fn a_commit_after_its_release_fails() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.release("gen:0", "w", x);
    // A faulty server applies a commit under the released right: answer it from a run where the
    // right was not released.
    let mut other = Oracle::new(&m0());
    other.acquire("gen:0", "w").expect("acquire");
    let view = other.commit("gen:0", "w", x, 0, &send_a()).expect("commit");
    h.push(Kind::Commit {
        executor: "gen:0".into(),
        worker: "w".into(),
        x,
        n: 0,
        steps: parse_steps(&send_a()),
        answer: Answer::Known(CommitAnswer::Applied { record: 1, generation: 0, view: Answer::Known(view) }),
    });
    let snapshot = other.snapshot();
    h.push(Kind::Snapshot { snapshot });
    fails(h.check());
}

#[test]
fn a_stale_right_answer_needs_an_end_it_never_invents() {
    // Unleased and never released: no event can explain the refusal.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.push(Kind::Commit {
        executor: "gen:0".into(),
        worker: "w".into(),
        x,
        n: 0,
        steps: parse_steps(&send_a()),
        answer: Answer::Known(CommitAnswer::Refused {
            code: "stale_right".into(),
            index: None,
            premise: None,
        }),
    });
    h.snapshot();
    fails(h.check());

    // Leased and expired by then: the refusal is explained by the expiry, which is reported.
    let mut h = History::new();
    let end = h.clock + 12.0;
    let x = h.acquire("gen:0", "w", Some(end));
    h.reference.revoke("gen:0");
    h.push(Kind::Commit {
        executor: "gen:0".into(),
        worker: "w".into(),
        x,
        n: 0,
        steps: parse_steps(&send_a()),
        answer: Answer::Known(CommitAnswer::Refused {
            code: "stale_right".into(),
            index: None,
            premise: None,
        }),
    });
    h.snapshot();
    assert!(matches!(passes(h.check()).as_slice(), [Inference::Expiry { .. }]));
}

#[test]
fn a_release_that_does_not_end_the_right_fails() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    // A faulty server answers 204 and keeps the right: its snapshot still shows it.
    h.push(Kind::Release { executor: "gen:0".into(), worker: "w".into(), x, answer: Answer::Known(true) });
    h.snapshot();
    fails(h.check());
}

#[test]
fn a_wrong_observation_point_fails() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.commit("gen:0", "w", x, 0, send_a());
    let y = h.acquire("gen:1", "v", None);
    if let Kind::Acquire { answer: Answer::Known(a), .. } = &mut h.ops[2].kind {
        a.observed_at -= 1;
    }
    let _ = y;
    h.snapshot();
    fails(h.check());
}

#[test]
fn a_lost_commit_is_settled_by_its_outcome_or_tried_both_ways() {
    // Settled by the outcome fact: applied as record 1.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.commit("gen:0", "w", x, 0, send_a());
    if let Kind::Commit { answer, .. } = &mut h.ops[1].kind {
        *answer = Answer::Known(CommitAnswer::Applied { record: 1, generation: 0, view: Answer::Unknown });
    }
    h.snapshot();
    assert_eq!(passes(h.check()), vec![]);

    // No fact: either way is tried; the snapshot decides, and the choice is reported.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.commit("gen:0", "w", x, 0, send_a());
    if let Kind::Commit { answer, .. } = &mut h.ops[1].kind {
        *answer = Answer::Unknown;
    }
    h.snapshot();
    assert_eq!(passes(h.check()), vec![Inference::Lost { op: 1, happened: true }]);
}

#[test]
fn an_exhausted_search_is_inconclusive_not_a_pass() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.commit("gen:0", "w", x, 0, send_a());
    h.snapshot();
    match Checker::new(h.ops).with_budget(1).run(Oracle::new(&m0())) {
        Verdict::Inconclusive { .. } => {}
        other => panic!("expected inconclusive, got {other:?}"),
    }
}

#[test]
fn a_restore_ends_every_right_and_outcomes_report_rolled_back() {
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.commit("gen:0", "w", x, 0, send_a());
    h.reference.restore(0).expect("restore");
    h.push(Kind::Restore {
        prefix: 0,
        expected: None,
        answer: Answer::Known(Some((1, 0))),
        changed: None,
        forgotten: false,
    });
    h.push(Kind::Outcome { x, n: 0, answer: json!({"status": "rolled_back", "record": 1, "generation": 0}) });
    h.push(Kind::Commit {
        executor: "gen:0".into(),
        worker: "w".into(),
        x,
        n: 1,
        steps: parse_steps(&json!([])),
        answer: Answer::Known(CommitAnswer::Refused {
            code: "stale_right".into(),
            index: None,
            premise: None,
        }),
    });
    h.snapshot();
    assert_eq!(passes(h.check()), vec![]);
}

#[test]
fn operations_the_oracle_does_not_model_cost_no_search() {
    // Thirty listings overlapping everything: left out of the search, so a budget that suffices
    // without them suffices with them.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.commit("gen:0", "w", x, 0, send_a());
    h.snapshot();
    for i in 0..30 {
        h.ops.push(Op {
            id: 100 + i,
            send: 0.0,
            recv: 1e9,
            kind: Kind::Other { what: "GET /v1/admin/executors".into() },
        });
    }
    assert!(matches!(Checker::new(h.ops).with_budget(10).run(Oracle::new(&m0())), Verdict::Pass { .. }));
}

fn stale() -> CommitAnswer {
    CommitAnswer::Refused { code: "stale_right".into(), index: None, premise: None }
}

// Review of the check (PR #28): one false pass and five legal histories it refused.

#[test]
fn a_lease_shorter_than_asked_fails() {
    // Asked for 30 s; the server says the lease ends 1 ms later and refuses the next commit.
    let mut h = History::new();
    let (x, view, observed_at) = h.reference.acquire("gen:0", "w").expect("acquire");
    let send = h.clock + 10.0;
    h.push(Kind::Acquire {
        worker: "w".into(),
        requested: Some("gen:0".into()),
        lease_ms: Some(30_000),
        answer: Answer::Known(Acquired {
            executor: "gen:0".into(),
            x,
            view,
            observed_at,
            lease_expires: Some(send + 1.0),
        }),
        credential: vec![None],
        outside: None,
    });
    h.commit_answered("gen:0", "w", x, 0, send_a(), stale());
    let why = fails(h.check());
    assert!(why.contains("outside"), "{why}");
}

#[test]
fn an_outcome_settles_only_a_commit_no_other_request_repeated() {
    // The Worker's first attempt is lost; its outcome query says not_applied, possible: true; the
    // resend of the same (x, n) is applied. The end-of-test fact "applied" belongs to the resend.
    let log = |x: u64| {
        let body = json!({"executor": "gen:0", "worker": "w", "right": x, "n": 0, "steps": send_a()});
        [
            json!({"id": 1, "t": 1020.0, "send": {"method": "POST", "path": "/v1/engine/commit", "query": {}, "body": body}}),
            json!({"id": 1, "t": 1030.0, "error": "lost"}),
            json!({"id": 2, "t": 1200.0, "send": {"method": "POST", "path": "/v1/engine/commit", "query": {}, "body": body}}),
        ]
    };
    let mut lines = vec![
        json!({"id": 0, "t": 1000.0, "send": {"method": "POST", "path": "/v1/engine/acquire", "query": {},
               "body": {"worker": "w", "executor": "gen:0"}}}),
    ];
    let mut reference = Oracle::new(&m0());
    let (x, view, observed_at) = reference.acquire("gen:0", "w").expect("acquire");
    lines.push(json!({"id": 0, "t": 1005.0, "status": 200, "answer":
        {"executor": "gen:0", "right": x, "n": 0, "view": view, "observed_at": observed_at}}));
    let after = reference.commit("gen:0", "w", x, 0, &send_a()).expect("commit");
    lines.extend(log(x));
    lines.push(json!({"id": 2, "t": 1205.0, "status": 200, "answer":
        {"record": 1, "generation": 0, "n": 1, "view": after, "inputs_ignored": []}}));
    let text: String = lines.iter().map(|l| format!("{l}\n")).collect();
    let facts = json!({"outcomes": {format!("{x}/0"): {"status": "applied", "record": 1, "generation": 0}}});
    let (ops, problems) = entelia_test_oracle::check::read_history(&text, &facts);
    assert!(problems.is_empty(), "{problems:?}");
    let inferred = passes(Checker::new(ops).run(Oracle::new(&m0())));
    assert_eq!(inferred, vec![Inference::Lost { op: 1, happened: false }]);
}

#[test]
fn a_stale_right_on_illegal_steps_is_explained_by_an_expiry() {
    let mut h = History::new();
    let end = h.clock + 12.0;
    let x = h.acquire("gen:0", "w", Some(end));
    let bad = json!([{"op": "write", "ep": {"chan": {"init": 0}, "sign": "-"}, "rest": [], "value": []}]);
    h.clock += 1000.0;
    h.commit_answered("gen:0", "w", x, 0, bad, stale());
    assert!(matches!(passes(h.check()).as_slice(), [Inference::Expiry { .. }]));
}

#[test]
fn a_heartbeat_may_shorten_a_lease() {
    let mut h = History::new();
    let end = h.clock + 10.0 + 600_000.0;
    let x = h.acquire("gen:0", "w", Some(end));
    h.push(Kind::Heartbeat {
        worker: "w".into(),
        lease_ms: 1000,
        rights: vec![("gen:0".into(), x)],
        ended: Answer::Known(Default::default()),
    });
    h.clock += 4000.0;
    h.reference.revoke("gen:0");
    let end = h.clock + 10.0 + 1000.0;
    let _ = h.acquire("gen:0", "v", Some(end));
    h.snapshot();
    assert!(matches!(passes(h.check()).as_slice(), [Inference::Expiry { .. }]));
}

#[test]
fn a_heartbeat_does_not_lease_an_unleased_right() {
    // An unleased right, heartbeated, then refused with no revoke or restore: nothing explains it.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.push(Kind::Heartbeat {
        worker: "w".into(),
        lease_ms: 1000,
        rights: vec![("gen:0".into(), x)],
        ended: Answer::Known(Default::default()),
    });
    h.clock += 4000.0;
    h.commit_answered("gen:0", "w", x, 0, send_a(), stale());
    let why = fails(h.check());
    assert!(why.contains("no lease expiry"), "{why}");
}

#[test]
fn an_outcome_may_follow_a_silent_expiry() {
    let mut h = History::new();
    let end = h.clock + 12.0;
    let x = h.acquire("gen:0", "w", Some(end));
    h.clock += 4000.0;
    h.push(Kind::Outcome { x, n: 0, answer: json!({"status": "not_applied", "possible": false}) });
    assert!(matches!(passes(h.check()).as_slice(), [Inference::Expiry { .. }]));
}

#[test]
fn the_memo_tells_apart_states_that_differ_only_in_receipts() {
    // A lost commit, then a restore that drops it: only "it was applied" explains rolled_back.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    let _ = h.reference.commit("gen:0", "w", x, 0, &send_a()).expect("commit");
    h.reference.restore(0).expect("restore");
    let (g, l) = (h.reference.generation(), h.reference.journal_len());
    h.push(Kind::Commit {
        executor: "gen:0".into(),
        worker: "w".into(),
        x,
        n: 0,
        steps: parse_steps(&send_a()),
        answer: Answer::Unknown,
    });
    h.push(Kind::Restore {
        prefix: 0,
        expected: None,
        answer: Answer::Known(Some((g, l))),
        changed: None,
        forgotten: false,
    });
    h.push(Kind::Outcome { x, n: 0, answer: json!({"status": "rolled_back", "record": 1, "generation": 0}) });
    h.snapshot();
    assert_eq!(passes(h.check()), vec![Inference::Lost { op: 1, happened: true }]);
}

/// The guarded restore (api.md §2.1): applied at the expected generation; elsewhere only a
/// `generation_changed` naming the current generation, or nothing, is admitted.
#[test]
fn a_guarded_restore_applies_only_at_its_generation() {
    let restore =
        |expected, answer, changed| Kind::Restore { prefix: 0, expected, answer, changed, forgotten: false };
    // Applied at 0, then refused at 0 with generation 1: passes.
    let mut h = History::new();
    h.reference.restore(0).expect("restore");
    h.push(restore(Some(0), Answer::Known(Some((1, 0))), None));
    h.push(restore(Some(0), Answer::Known(None), Some(1)));
    h.snapshot();
    assert_eq!(passes(h.check()), vec![]);
    // A repeat answered 200: the server cannot have applied it at generation 1.
    let mut h = History::new();
    h.push(restore(Some(0), Answer::Known(Some((1, 0))), None));
    h.push(restore(Some(0), Answer::Known(Some((2, 0))), None));
    fails(h.check());
    // generation_changed naming another generation than the current one.
    let mut h = History::new();
    h.push(restore(Some(0), Answer::Known(Some((1, 0))), None));
    h.push(restore(Some(0), Answer::Known(None), Some(5)));
    fails(h.check());
    // generation_changed at the expected generation.
    let mut h = History::new();
    h.push(restore(Some(0), Answer::Known(None), Some(0)));
    fails(h.check());
}

/// A forget is of the history of its expected generation: elsewhere only a `generation_changed`
/// naming the current generation, or nothing, is admitted.
#[test]
fn a_forget_applies_only_at_its_generation() {
    let forget = |expected, answer, changed| Kind::Forget { before: 0, expected, answer, changed };
    let restored = || {
        let mut h = History::new();
        h.reference.restore(0).expect("restore");
        h.push(Kind::Restore {
            prefix: 0,
            expected: Some(0),
            answer: Answer::Known(Some((1, 0))),
            changed: None,
            forgotten: false,
        });
        h
    };
    let mut h = restored();
    h.push(forget(Some(0), Answer::Known(None), Some(1)));
    h.push(forget(Some(1), Answer::Known(Some((0, 1, 0))), None));
    h.snapshot();
    assert_eq!(passes(h.check()), vec![]);
    // Answered 200 at another generation than the expected one, or with none given.
    for expected in [Some(0), None] {
        let mut h = restored();
        h.push(forget(expected, Answer::Known(Some((0, 1, 0))), None));
        fails(h.check());
    }
    // A wrong horizon, generation or journal length in the answer.
    for wrong in [(1, 1, 0), (0, 0, 0), (0, 1, 1)] {
        let mut h = restored();
        h.push(forget(Some(1), Answer::Known(Some(wrong)), None));
        fails(h.check());
    }
    // generation_changed naming a generation that is not the current one, or at the expected one.
    for (expected, changed) in [(0, 5), (1, 1)] {
        let mut h = restored();
        h.push(forget(Some(expected), Answer::Known(None), Some(changed)));
        fails(h.check());
    }
}

/// The guarded revoke: it ends the right only if it is the one named.
#[test]
fn a_guarded_revoke_ends_only_the_right_named() {
    let revoke = |right| Kind::Revoke { executor: "gen:0".into(), right, answer: Answer::Known(()) };
    // Naming another right: the right stays held.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.push(revoke(Some(x + 1)));
    h.snapshot();
    assert_eq!(passes(h.check()), vec![]);
    // Naming it: it ends, so a snapshot that still shows it fails.
    let mut h = History::new();
    let x = h.acquire("gen:0", "w", None);
    h.push(revoke(Some(x)));
    h.snapshot();
    fails(h.check());
}

/// E-09 (engine.md §13): an input fenced to a generation and taken by a commit applied in another
/// is reported; the same commit listing it in `inputs_ignored`, or an unfenced input, is not.
#[test]
fn a_fenced_input_taken_in_another_generation_is_reported() {
    let lines = |ignored: Value, fence: Option<u64>| {
        let mut submit = json!({"input": "aW4="});
        if let Some(g) = fence {
            submit["expected_generation"] = json!(g);
        }
        let log = [
            json!({"id": 0, "t": 1000.0, "send": {"method": "POST", "path": "/v1/external/user/inputs", "query": {}, "body": submit}}),
            json!({"id": 0, "t": 1005.0, "status": 202, "answer": {"id": 7}}),
            json!({"id": 1, "t": 1010.0, "send": {"method": "POST", "path": "/v1/engine/commit", "query": {},
                   "body": {"executor": "gen:0", "worker": "w", "right": 1, "n": 0, "steps": [], "inputs": [7]}}}),
            json!({"id": 1, "t": 1015.0, "status": 200, "answer":
                   {"record": 3, "generation": 1, "n": 1, "view": {}, "inputs_ignored": ignored}}),
        ];
        log.iter().map(|l| format!("{l}\n")).collect::<String>()
    };
    let problems = |text: String| entelia_test_oracle::check::read_history(&text, &json!({})).1;
    let fenced = problems(lines(json!([]), Some(0)));
    assert!(fenced.iter().any(|p| p.contains("input 7, fenced to generation 0")), "{fenced:?}");
    assert!(!problems(lines(json!([7]), Some(0))).iter().any(|p| p.contains("fenced")));
    assert!(!problems(lines(json!([]), Some(1))).iter().any(|p| p.contains("fenced")));
    assert!(!problems(lines(json!([]), None)).iter().any(|p| p.contains("fenced")));
}

// ---- Worker credentials (engine.md §18; E-10) ----------------------------------------------------

impl History {
    /// An acquire of `cre` under the credential `credential`, no lease.
    fn acquire_under(&mut self, cre: &str, worker: &str, credential: &str) -> u64 {
        let (x, view, observed_at) = self.reference.acquire(cre, worker).expect("reference acquire");
        let answer = Acquired { executor: cre.into(), x, view, observed_at, lease_expires: None };
        self.push(Kind::Acquire {
            worker: worker.into(),
            requested: Some(cre.into()),
            lease_ms: None,
            answer: Answer::Known(answer),
            credential: vec![Some(credential.into())],
            outside: None,
        });
        x
    }

    fn disable(&mut self, name: &str) {
        self.push(Kind::DisableCredential { name: Some(name.into()), answer: Answer::Known(()) });
    }
}

fn stale_right() -> CommitAnswer {
    CommitAnswer::Refused { code: "stale_right".into(), index: None, premise: None }
}

/// A commit racing a disable: applied, it is placed before the disable, which then revokes the
/// right, so a later commit is refused; that passes.
#[test]
fn a_commit_overlapping_a_disable_lands_before_it() {
    let mut h = History::new();
    let x = h.acquire_under("gen:0", "a/1", "a");
    h.commit("gen:0", "a/1", x, 0, send_a());
    h.reference.revoke("gen:0");
    h.disable("a");
    h.commit_answered("gen:0", "a/1", x, 1, json!([]), stale_right());
    h.push(Kind::RefusedDisabled { credential: "a".into() });
    h.snapshot();
    // the commit and the disable overlap, the disable sent first
    h.ops[1].send = h.ops[2].send - 1.0;
    h.ops[1].recv = h.ops[2].recv + 1.0;
    assert_eq!(passes(h.check()), vec![]);
}

/// A commit sent after the disable answered and applied: no order explains it.
#[test]
fn a_commit_applied_after_a_disable_fails() {
    let mut h = History::new();
    let x = h.acquire_under("gen:0", "a/1", "a");
    h.disable("a");
    // a faulty server applies it: the reference keeps the right
    h.commit("gen:0", "a/1", x, 0, send_a());
    h.snapshot();
    let why = fails(h.check());
    assert!(why.contains("disabled credential") || why.contains("refuses the commit"), "{why}");
}

#[test]
fn an_acquire_under_a_disabled_credential_fails() {
    let mut h = History::new();
    h.disable("a");
    let _ = h.acquire_under("gen:0", "a/1", "a");
    h.snapshot();
    let why = fails(h.check());
    assert!(why.contains("disabled credential"), "{why}");
}

#[test]
fn a_refusal_as_disabled_before_the_disable_fails() {
    let mut h = History::new();
    h.push(Kind::RefusedDisabled { credential: "a".into() });
    h.disable("a");
    let why = fails(h.check());
    assert!(why.contains("before the credential"), "{why}");
}

/// Many requests refused as disabled at once, around a fault: the refusals change no state, so their orders are not tried one
/// by one. The fault is found, and the same history without it passes, both well within the search budget.
#[test]
fn many_overlapping_refusals_as_disabled_are_decided() {
    for faulty in [false, true] {
        let mut h = History::new();
        let x = h.acquire_under("gen:0", "a/1", "a");
        if !faulty {
            h.reference.revoke("gen:0");
        }
        h.disable("a");
        let first = h.ops.len();
        for _ in 0..40 {
            h.push(Kind::RefusedDisabled { credential: "a".into() });
        }
        if faulty {
            h.commit("gen:0", "a/1", x, 0, send_a()); // applied after the disable
        } else {
            h.commit_answered("gen:0", "a/1", x, 0, json!([]), stale_right());
        }
        h.snapshot();
        let last = h.ops.len() - 1;
        let (from, to) = (h.ops[first].send, h.ops[last - 1].recv);
        for op in &mut h.ops[first..last] {
            (op.send, op.recv) = (from, to); // every refusal and the commit overlap one another
        }
        if faulty {
            assert!(fails(h.check()).contains("disabled credential"));
        } else {
            assert_eq!(passes(h.check()), vec![]);
        }
    }
}

/// The recovery step disables every credential, except those added after it.
#[test]
fn the_recovery_step_disables_every_credential_but_later_ones() {
    let mut h = History::new();
    let x = h.acquire_under("gen:0", "a", "a");
    h.reference.revoke("gen:0");
    h.push(Kind::DisableCredential { name: None, answer: Answer::Known(()) });
    h.commit_answered("gen:0", "a", x, 0, json!([]), stale_right());
    h.push(Kind::AddCredential { name: "c".into(), answer: Answer::Known(()) });
    let _ = h.acquire_under("gen:1", "c", "c");
    h.push(Kind::RefusedDisabled { credential: "a".into() });
    h.snapshot();
    assert_eq!(passes(h.check()), vec![]);
}

/// The recorder's log of a credential's acquire, its disable, a commit refused as disabled and one
/// applied after the disable: read with their credentials, the last fails.
#[test]
fn a_recorded_disable_is_read_and_checked() {
    let view = json!({"data": [{"msg": "YQ==", "count": 1}], "endpoints": [{"ep": {"chan": {"init": 0}, "sign": "+"}, "incoming": []}]});
    let line = |id: u64, t: f64, send: Value| json!({"id": id, "t": t, "send": send}).to_string();
    let answer = |id: u64, t: f64, status: u64, answer: Value| {
        json!({"id": id, "t": t, "status": status, "answer": answer}).to_string()
    };
    let acquire = json!({"method": "POST", "path": "/v1/engine/acquire", "query": {}, "body": {"worker": "a/1", "executor": "gen:0"}});
    let disable = json!({"method": "POST", "path": "/v1/admin/worker-credentials/a/disable", "query": {}, "body": null});
    let commit = json!({"method": "POST", "path": "/v1/engine/commit", "query": {}, "body": {"executor": "gen:0", "worker": "a/1", "right": 0, "n": 0, "steps": []}});
    let mut log = vec![
        line(0, 10.0, acquire),
        answer(
            0,
            11.0,
            200,
            json!({"executor": "gen:0", "right": 0, "n": 0, "view": view, "observed_at": 0, "credential": "a"}),
        ),
        line(1, 20.0, disable),
        answer(1, 21.0, 200, json!({"credential": {}, "revoked": [{"executor": "gen:0", "right": 0}]})),
        line(2, 30.0, commit.clone()),
        answer(
            2,
            31.0,
            403,
            json!({"error": "forbidden", "message": "", "reason": "disabled", "credential": "a"}),
        ),
    ];
    let (ops, problems) = entelia_test_oracle::check::read_history(&log.join("\n"), &json!({}));
    assert!(problems.is_empty(), "{problems:?}");
    assert!(
        matches!(&ops[0].kind, Kind::Acquire { credential, .. } if *credential == vec![Some("a".to_string())])
    );
    assert!(matches!(&ops[1].kind, Kind::DisableCredential { name: Some(n), .. } if n == "a"));
    assert!(matches!(&ops[2].kind, Kind::RefusedDisabled { credential } if credential == "a"));
    passes(Checker::new(ops).run(Oracle::new(&m0())));
    // a faulty server applies a commit after the disable
    log.push(line(3, 40.0, commit));
    log.push(answer(
        3,
        41.0,
        200,
        json!({"record": 1, "generation": 0, "inputs_ignored": [], "n": 1, "view": view}),
    ));
    let (ops, _) = entelia_test_oracle::check::read_history(&log.join("\n"), &json!({}));
    fails(Checker::new(ops).run(Oracle::new(&m0())));
}

/// The journal read by pages (a history too long for one snapshot): each record is compared, and
/// the position, the horizon and a page's place in the journal.
#[test]
fn a_journal_page_is_compared_record_by_record() {
    let history = |from: u64, answer: Result<Value, u64>| {
        let mut h = History::new();
        let x = h.acquire("gen:0", "w", None);
        h.commit("gen:0", "w", x, 0, send_a());
        h.commit("gen:0", "w", x, 1, json!([{"op": "comp", "data": []}]));
        h.push(Kind::Journal { from, answer });
        h
    };
    let whole = {
        let journal = history(1, Err(0)).reference.snapshot()["journal"].clone();
        let mut records = journal.as_array().expect("records").clone();
        for r in &mut records {
            if r["decl"].is_null() {
                r.as_object_mut().expect("a record").remove("decl"); // as a page shows it
            }
        }
        json!({"generation": 0, "journal_length": 2, "records": records})
    };
    let altered = |change: &dyn Fn(&mut Value)| {
        let mut page = whole.clone();
        change(&mut page);
        page
    };
    let shorter = |from: usize, to: usize| {
        altered(&|p| p["records"] = whole["records"].as_array().expect("records")[from..to].into())
    };
    passes(history(1, Ok(whole.clone())).check());
    passes(history(1, Ok(shorter(0, 1))).check()); // a page may be short of its limit
    passes(history(2, Ok(shorter(1, 2))).check());
    passes(history(3, Ok(shorter(0, 0))).check());

    for (from, page) in [
        (1, shorter(0, 0)), // none where there is one
        (1, shorter(1, 2)), // a record missing at the start
        (2, whole.clone()),
        (1, altered(&|p| p["records"][1]["steps"] = json!([]))),
        (1, altered(&|p| p["records"][0]["actor"] = json!("gen:1"))),
        (1, altered(&|p| p["records"][1]["generation"] = json!(1))),
        (1, altered(&|p| p["records"][1]["index"] = json!(3))),
        (1, altered(&|p| p["records"].as_array_mut().expect("records").push(whole["records"][1].clone()))),
        (1, altered(&|p| p["generation"] = json!(1))),
        (1, altered(&|p| p["journal_length"] = json!(3))),
        (1, altered(&|p| p["records"] = Value::Null)),
    ] {
        assert!(fails(history(from, Ok(page)).check()).contains("the journal differs"));
    }
    assert!(fails(history(1, Err(1)).check()).contains("the journal differs")); // nothing was forgotten

    let forgotten = |from: u64, answer: Result<Value, u64>| {
        let mut h = history(1, Ok(whole.clone()));
        h.push(Kind::Forget {
            before: 1,
            expected: Some(0),
            answer: Answer::Known(Some((1, 0, 2))),
            changed: None,
        });
        h.push(Kind::Journal { from, answer });
        h.check()
    };
    passes(forgotten(1, Err(1)));
    passes(forgotten(2, Ok(shorter(1, 2))));
    fails(forgotten(1, Err(2))); // another horizon
    fails(forgotten(2, Err(1))); // a kept record refused
    fails(forgotten(1, Ok(whole.clone()))); // a forgotten record shown
}

/// The recorder's log of journal reads: a page, its default start, and a refusal with its horizon.
#[test]
fn recorded_journal_reads_are_read_and_checked() {
    let page = json!({"generation": 0, "journal_length": 0, "records": []});
    let read = |query: Value, status: u64, answer: Value| {
        let send = json!({"method": "GET", "path": "/v1/admin/journal", "query": query, "body": null});
        let log = format!(
            "{}\n{}",
            json!({"id": 0, "t": 10.0, "send": send}),
            json!({"id": 0, "t": 11.0, "status": status, "answer": answer})
        );
        let (ops, problems) = entelia_test_oracle::check::read_history(&log, &json!({}));
        assert!(problems.is_empty(), "{problems:?}");
        ops
    };
    let ops = read(json!({}), 200, page.clone());
    assert!(matches!(&ops[0].kind, Kind::Journal { from: 1, answer: Ok(p) } if *p == page));
    passes(Checker::new(ops).run(Oracle::new(&m0())));
    let ops = read(json!({"from": "7", "limit": "9"}), 200, page);
    assert!(matches!(&ops[0].kind, Kind::Journal { from: 7, answer: Ok(_) }));
    let refused = json!({"error": "beyond_retention", "message": "", "horizon": 4});
    let ops = read(json!({"from": "2"}), 422, refused);
    assert!(matches!(&ops[0].kind, Kind::Journal { from: 2, answer: Err(4) }));
    fails(Checker::new(ops).run(Oracle::new(&m0())));
}

/// A recorded acquire under a credential with classes (engine.md §18): an executor of another class
/// fails the history, one of its classes passes; without a classifier the scope is not checked.
#[test]
fn a_scoped_credential_acquires_only_its_classes() {
    // gen:0's data: one message, {"type": "a.tool", "state": 0} in deterministic CBOR, as base64
    let msg = "omR0eXBlZmEudG9vbGVzdGF0ZQA=";
    let m0 = json!({
        "executors": [{"cre": "gen:0", "data": [{"msg": msg, "count": 1}]}, {"cre": "gen:1", "data": []}],
        "channels": [{"name": {"init": 0}, "plus": {"owner": "gen:0", "payload": []}, "minus": {"owner": "gen:1", "payload": []}}],
    });
    let view = json!({"data": [{"msg": msg, "count": 1}], "endpoints": [{"ep": {"chan": {"init": 0}, "sign": "+"}, "incoming": []}]});
    let line = |id: u64, t: f64, send: Value| json!({"id": id, "t": t, "send": send}).to_string();
    let answer = |id: u64, t: f64, status: u64, answer: Value| {
        json!({"id": id, "t": t, "status": status, "answer": answer}).to_string()
    };
    let history = |classes: Value| {
        let add = json!({"method": "POST", "path": "/v1/admin/worker-credentials", "query": {},
                         "body": {"name": "a", "token_sha256": "00", "classes": classes}});
        let acquire = json!({"method": "POST", "path": "/v1/engine/acquire", "query": {}, "body": {"worker": "a/1", "executor": "gen:0"}});
        [
            line(0, 1.0, add),
            answer(0, 2.0, 201, json!({"name": "a"})),
            line(1, 10.0, acquire),
            answer(1, 11.0, 200, json!({"executor": "gen:0", "right": 0, "n": 0, "view": view, "observed_at": 0, "credential": "a"})),
        ]
        .join("\n")
    };
    let facts = json!({"classifier": "typed-state"});
    let check = |log: &str, facts: &Value| {
        let (ops, problems) = entelia_test_oracle::check::read_history(log, facts);
        assert!(problems.is_empty(), "{problems:?}");
        Checker::new(ops).run(Oracle::new(&m0))
    };
    passes(check(&history(json!(["a.tool"])), &facts));
    passes(check(&history(Value::Null), &facts)); // a credential without classes: any class
    let why = fails(check(&history(json!(["b.agent"])), &facts));
    assert!(why.contains("of classes [\"b.agent\"], but its class is Some(\"a.tool\")"), "{why}");
    // the initial set's classes come from the facts
    let initial = json!({"classifier": "typed-state", "credential_classes": {"a": ["b.agent"]}});
    let log = history(json!(["b.agent"])).lines().skip(2).collect::<Vec<_>>().join("\n");
    fails(check(&log, &initial));
    passes(check(&history(json!(["b.agent"])), &json!({}))); // no classifier: not checked
}
