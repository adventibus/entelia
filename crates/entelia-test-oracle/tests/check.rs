//! The history checker's own validation (`verification.md` §8): conforming histories pass; each
//! kind of non-conformance fails; missing evidence is inconclusive, never a pass.
//!
//! The "server" answers are made by a reference run on a second oracle, then altered where a test
//! plays a faulty server.

use entelia_test_oracle::Oracle;
use entelia_test_oracle::check::{Acquired, Answer, Checker, CommitAnswer, Inference, Kind, Op, Verdict};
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

    fn acquire(&mut self, cre: &str, worker: &str, lease_expires: Option<f64>) -> u64 {
        let (x, view, observed_at) = self.reference.acquire(cre, worker).expect("reference acquire");
        let answer = Acquired { executor: cre.into(), x, view, observed_at, lease_expires };
        self.push(Kind::Acquire {
            worker: worker.into(),
            requested: Some(cre.into()),
            lease_ms: lease_expires.map(|_| 1000),
            answer: Answer::Known(answer),
        });
        x
    }

    fn commit(&mut self, cre: &str, worker: &str, x: u64, n: u64, steps: Value) {
        let view = self.reference.commit(cre, worker, x, n, &steps).expect("reference commit");
        let (record, generation) = (self.reference.journal_len(), self.reference.generation());
        self.push(Kind::Commit {
            executor: cre.into(),
            worker: worker.into(),
            x,
            n,
            steps,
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
        steps: send_a(),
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
        steps: send_a(),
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
        steps: send_a(),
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
    h.push(Kind::Restore { prefix: 0, answer: Answer::Known(Some((1, 0))) });
    h.push(Kind::Outcome { x, n: 0, answer: json!({"status": "rolled_back", "record": 1, "generation": 0}) });
    h.push(Kind::Commit {
        executor: "gen:0".into(),
        worker: "w".into(),
        x,
        n: 1,
        steps: json!([]),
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
