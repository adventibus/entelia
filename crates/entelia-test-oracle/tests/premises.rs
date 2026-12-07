//! Unit tests of the oracle: one per rejection premise, and one per subtlety of the D5
//! realization (arrivals on reads, hidden duals, self-targets, reused local names, `term`).

use entelia_test_oracle::{Oracle, Rejection};
use serde_json::{Value, json};

fn base64(bytes: &[u8]) -> String {
    const ALPHABET: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let n = chunk.iter().enumerate().fold(0u32, |acc, (i, b)| acc | (*b as u32) << (16 - 8 * i));
        for i in 0..4 {
            out.push(if i <= chunk.len() {
                ALPHABET[(n >> (18 - 6 * i)) as usize & 63] as char
            } else {
                '='
            });
        }
    }
    out
}

/// A payload of distinct messages, each once, in canonical order (the caller sorts).
fn pl(msgs: &[&str]) -> Value {
    let mut sorted: Vec<&str> = msgs.to_vec();
    sorted.sort();
    Value::Array(sorted.iter().map(|m| json!({"msg": base64(m.as_bytes()), "count": 1})).collect())
}

fn init(k: u64) -> Value {
    json!({"init": k})
}

fn alloc(x: u64, n: u64, i: u64) -> Value {
    json!({"alloc": [x, n, i]})
}

fn ep(chan: Value, sign: &str) -> Value {
    json!({"chan": chan, "sign": sign})
}

/// `M0` from executors `(k, data)` and channels `(k, owner of +, h(+), owner of −, h(−))`.
/// A channel of `M0`: `(k, owner of +, h(+), owner of −, h(−))`.
type Channel<'a> = (u64, u64, &'a [&'a str], u64, &'a [&'a str]);

fn m0(executors: &[(u64, &[&str])], channels: &[Channel]) -> Value {
    json!({
        "executors": executors.iter().map(|(k, d)| json!({"cre": format!("gen:{k}"), "data": pl(d)})).collect::<Vec<_>>(),
        "channels": channels.iter().map(|(k, op, hp, om, hm)| json!({
            "name": init(*k),
            "plus": {"owner": format!("gen:{op}"), "payload": pl(hp)},
            "minus": {"owner": format!("gen:{om}"), "payload": pl(hm)},
        })).collect::<Vec<_>>(),
    })
}

fn illegal(index: usize, premise: &str) -> Rejection {
    Rejection::IllegalStep { index, premise: premise.to_string() }
}

fn last_record(oracle: &Oracle) -> Value {
    oracle.snapshot()["journal"].as_array().unwrap().last().unwrap().clone()
}

/// Two executors joined by `init(0)`: `gen:0` owns `+`, `gen:1` owns `−`; both have data `d`.
fn pair() -> Oracle {
    Oracle::new(&m0(&[(0, &["d"]), (1, &["d"])], &[(0, 0, &[], 1, &[])]))
}

// ---------------------------------------------------------------- acquire

#[test]
fn acquire_returns_the_observation() {
    let mut o = Oracle::new(&m0(&[(0, &["a"]), (1, &["b"])], &[(0, 0, &["to1"], 1, &["to0"])]));
    let (x, view, j) = o.acquire("gen:1", "w").unwrap();
    assert_eq!((x, j), (0, 0));
    // gen:1 owns init(0)⁻; its incoming payload is h(init(0)⁺).
    assert_eq!(
        view,
        json!({"data": pl(&["b"]), "endpoints": [{"ep": ep(init(0), "-"), "incoming": pl(&["to1"])}]})
    );
    assert_eq!(o.acquire("gen:0", "w").unwrap().0, 1, "rights are issued 0, 1, 2, …");
    assert_eq!(o.executable_em(), ["gen:0", "gen:1"]);
    assert!(o.executable_dem().is_empty());
}

#[test]
fn acquire_not_live() {
    let mut o = pair();
    assert_eq!(o.acquire("gen:7", "w"), Err(Rejection::NotLive));
    assert_eq!(o.acquire("at:0:1:1", "w"), Err(Rejection::NotLive));
    assert_eq!(o.acquire("nonsense", "w"), Err(Rejection::NotLive));
}

#[test]
fn acquire_right_held() {
    let mut o = pair();
    o.acquire("gen:0", "w").unwrap();
    assert_eq!(o.acquire("gen:0", "v"), Err(Rejection::RightHeld));
}

#[test]
fn acquire_order_right_held_before_not_executable() {
    let mut o = pair();
    o.acquire("gen:0", "w").unwrap();
    o.commit("gen:0", "w", 0, 0, &json!([])).unwrap();
    // Not executable now, and still holding the right: right_held is checked first.
    assert_eq!(o.acquire("gen:0", "w"), Err(Rejection::RightHeld));
    o.release("gen:0", "w", 0).unwrap();
    assert_eq!(o.acquire("gen:0", "w"), Err(Rejection::NotExecutable));
}

#[test]
fn empty_commit_declares_and_a_write_wakes_up() {
    let mut o = pair();
    o.acquire("gen:0", "w").unwrap();
    let view = o.commit("gen:0", "w", 0, 0, &json!([])).unwrap().unwrap();
    assert_eq!(last_record(&o)["decl"], view);
    assert_eq!(last_record(&o)["steps"], json!([]));
    assert_eq!(o.executable_em(), ["gen:1"]);
    // The right continues at n = 1 with the same view.
    assert_eq!(o.snapshot()["rights"]["gen:0"]["n"], json!(1));
    o.release("gen:0", "w", 0).unwrap();
    assert_eq!(o.acquire("gen:0", "w"), Err(Rejection::NotExecutable));

    // gen:1 writes toward gen:0: gen:0's context changes, so it is executable again (E-X1).
    o.acquire("gen:1", "v").unwrap();
    let steps = json!([
        {"op": "comp", "data": pl(&["d", "m"])},
        {"op": "write", "ep": ep(init(0), "-"), "rest": pl(&["d"]), "value": pl(&["m"])},
    ]);
    o.commit("gen:1", "v", 1, 0, &steps).unwrap();
    assert_eq!(o.executable_em(), ["gen:0", "gen:1"]);
    assert_eq!(o.executable_dem(), ["gen:0"]);

    // Change back by restore: the prefix before the write declares gen:0 done on its context.
    o.restore(1).unwrap();
    assert_eq!(o.executable_em(), ["gen:1"]);
    assert_eq!(o.acquire("gen:0", "w"), Err(Rejection::NotExecutable));
    assert_eq!(o.acquire("gen:1", "v").unwrap().0, 2, "Issued is kept across a restore");
}

#[test]
fn empty_commit_on_a_stale_view_leaves_the_executor_executable() {
    let mut o = pair();
    o.acquire("gen:0", "w").unwrap();
    o.acquire("gen:1", "v").unwrap();
    let steps = json!([
        {"op": "comp", "data": pl(&["d", "m"])},
        {"op": "write", "ep": ep(init(0), "-"), "rest": pl(&["d"]), "value": pl(&["m"])},
    ]);
    o.commit("gen:1", "v", 1, 0, &steps).unwrap();
    // gen:0 declares done on its observation, which no longer is its context.
    o.commit("gen:0", "w", 0, 0, &json!([])).unwrap();
    assert_eq!(o.executable_em(), ["gen:0", "gen:1"]);
}

// ---------------------------------------------------------------- stale rights, restore

#[test]
fn stale_right_on_commit_and_release() {
    let mut o = pair();
    let comp = json!([{"op": "comp", "data": pl(&["e"])}]);
    assert_eq!(o.commit("gen:0", "w", 0, 0, &comp), Err(Rejection::StaleRight), "no right");
    o.acquire("gen:0", "w").unwrap();
    assert_eq!(o.commit("gen:0", "v", 0, 0, &comp), Err(Rejection::StaleRight), "other worker");
    assert_eq!(o.commit("gen:0", "w", 1, 0, &comp), Err(Rejection::StaleRight), "other right");
    assert_eq!(o.commit("gen:0", "w", 0, 1, &comp), Err(Rejection::StaleRight), "other number");
    assert_eq!(o.release("gen:0", "v", 0), Err(Rejection::StaleRight));
    assert_eq!(o.release("gen:0", "w", 1), Err(Rejection::StaleRight));
    o.commit("gen:0", "w", 0, 0, &comp).unwrap();
    assert_eq!(o.commit("gen:0", "w", 0, 0, &comp), Err(Rejection::StaleRight), "a retried proposal");
    // stale_right comes before illegal_step.
    let bad = json!([{"op": "write", "ep": ep(init(5), "+"), "rest": [], "value": []}]);
    assert_eq!(o.commit("gen:0", "w", 0, 0, &bad), Err(Rejection::StaleRight));
    o.revoke("gen:0");
    assert_eq!(o.commit("gen:0", "w", 0, 1, &comp), Err(Rejection::StaleRight), "revoked");
    o.revoke("gen:0");
    o.revoke("gen:9");
}

#[test]
fn restore_bad_prefix_and_rights_end() {
    let mut o = pair();
    o.acquire("gen:0", "w").unwrap();
    o.commit("gen:0", "w", 0, 0, &json!([{"op": "comp", "data": pl(&["e"])}])).unwrap();
    assert_eq!(o.restore(2), Err(Rejection::BadPrefix));
    let before = o.snapshot();
    o.restore(1).unwrap();
    let after = o.snapshot();
    assert_eq!(after["generation"], json!(1));
    assert_eq!(after["journal"], before["journal"]);
    assert_eq!(after["rights"], json!({}));
    assert_eq!(after["issued"], json!(1));
    o.restore(0).unwrap();
    assert_eq!(o.snapshot()["executors"]["gen:0"]["data"], pl(&["d"]));
    assert_eq!(o.snapshot()["generation"], json!(2));
}

// ---------------------------------------------------------------- illegal steps

/// Commits `steps` under a fresh right of `cre` and expects the rejection; the state is
/// unchanged by it.
fn expect_illegal(o: &mut Oracle, cre: &str, n_commits_before: &[Value], steps: Value, expected: Rejection) {
    let (x, _, _) = o.acquire(cre, "w").unwrap();
    for (n, before) in n_commits_before.iter().enumerate() {
        o.commit(cre, "w", x, n as u64, before).unwrap();
    }
    let n = n_commits_before.len() as u64;
    let snapshot = o.snapshot();
    assert_eq!(o.commit(cre, "w", x, n, &steps), Err(expected));
    assert_eq!(o.snapshot(), snapshot, "a rejected commit changes nothing");
}

#[test]
fn illegal_endpoint_not_owned() {
    let comp = json!({"op": "comp", "data": pl(&["d"])});
    let cases = [
        json!([comp, {"op": "write", "ep": ep(init(0), "-"), "rest": [], "value": pl(&["d"])}]),
        json!([comp, {"op": "read", "ep": ep(init(0), "-"), "rest": [], "value": []}]),
        json!([comp, {"op": "dup", "via": ep(init(0), "-"), "chan": init(9), "sign": "+"}]),
        json!([comp, {"op": "xfer", "ep": ep(init(0), "+"), "via": ep(init(0), "-")}]),
        json!([comp, {"op": "xfer", "ep": ep(init(0), "-"), "via": ep(init(0), "+")}]),
        json!([comp, {"op": "close", "chan": init(0)}]),
    ];
    for steps in cases {
        expect_illegal(&mut pair(), "gen:0", &[], steps, illegal(2, "endpoint_not_owned"));
    }
}

#[test]
fn illegal_data_payload_and_containment() {
    let write = json!([{"op": "write", "ep": ep(init(0), "+"), "rest": [], "value": pl(&["x"])}]);
    expect_illegal(&mut pair(), "gen:0", &[], write, illegal(1, "data_mismatch"));
    let read = json!([{"op": "read", "ep": ep(init(0), "+"), "rest": [], "value": pl(&["x"])}]);
    expect_illegal(&mut pair(), "gen:0", &[], read, illegal(1, "payload_mismatch"));
    let spawn = json!([{"op": "spawn", "init": pl(&["d", "x"]), "chan": init(5), "sign": "+"}]);
    expect_illegal(&mut pair(), "gen:0", &[], spawn, illegal(1, "not_contained"));
    // The data a write leaves are checked exactly: d = rest + value, not d ⊇ value.
    let write_part = json!([
        {"op": "comp", "data": pl(&["d", "e"])},
        {"op": "write", "ep": ep(init(0), "+"), "rest": [], "value": pl(&["d"])},
    ]);
    expect_illegal(&mut pair(), "gen:0", &[], write_part, illegal(2, "data_mismatch"));
}

#[test]
fn illegal_name_in_use() {
    let spawn = json!([{"op": "spawn", "init": [], "chan": init(0), "sign": "-"}]);
    expect_illegal(&mut pair(), "gen:0", &[], spawn, illegal(1, "name_in_use"));
    let dup = json!([{"op": "dup", "via": ep(init(0), "+"), "chan": init(0), "sign": "+"}]);
    expect_illegal(&mut pair(), "gen:0", &[], dup, illegal(1, "name_in_use"));
    // A name allocated earlier in the same execution is in use too.
    let twice = json!([
        {"op": "spawn", "init": [], "chan": init(4), "sign": "+"},
        {"op": "dup", "via": ep(init(0), "+"), "chan": init(4), "sign": "+"},
    ]);
    expect_illegal(&mut pair(), "gen:0", &[], twice, illegal(2, "name_in_use"));
}

#[test]
fn illegal_close_nonempty() {
    // gen:0 owns both ends of init(0); h(init(0)⁺) = [m] is the incoming payload of init(0)⁻.
    let o = || Oracle::new(&m0(&[(0, &[])], &[(0, 0, &["m"], 0, &[])]));
    let close = json!([{"op": "close", "chan": init(0)}]);
    expect_illegal(&mut o(), "gen:0", &[], close, illegal(1, "close_nonempty"));
    let read_then_close = json!([
        {"op": "read", "ep": ep(init(0), "-"), "rest": [], "value": pl(&["m"])},
        {"op": "close", "chan": init(0)},
    ]);
    let mut oracle = o();
    oracle.acquire("gen:0", "w").unwrap();
    assert_eq!(oracle.commit("gen:0", "w", 0, 0, &read_then_close).unwrap().unwrap()["endpoints"], json!([]));
}

#[test]
fn illegal_term() {
    let term = json!([{"op": "term"}]);
    expect_illegal(&mut pair(), "gen:0", &[], term.clone(), illegal(1, "term_not_empty"));
    // No endpoint, but not the first commit of the activation.
    let lonely = || Oracle::new(&m0(&[(0, &[])], &[]));
    let comp = json!([{"op": "comp", "data": []}]);
    expect_illegal(&mut lonely(), "gen:0", &[comp], term.clone(), illegal(1, "term_not_first_commit"));
    // An empty commit counts as a commit too.
    expect_illegal(&mut lonely(), "gen:0", &[json!([])], term.clone(), illegal(1, "term_not_first_commit"));
    // The observed view is not closed: giving the endpoint away first does not help.
    let give_then_term =
        json!([{"op": "xfer", "ep": ep(init(0), "+"), "via": ep(init(0), "+")}, {"op": "term"}]);
    expect_illegal(&mut pair(), "gen:0", &[], give_then_term, illegal(2, "term_view_not_closed"));
    // Nothing follows term.
    let after = json!([{"op": "term"}, {"op": "comp", "data": []}]);
    expect_illegal(&mut lonely(), "gen:0", &[], after, illegal(2, "step_after_term"));
    // The step index is the first failing one.
    let early = json!([{"op": "comp", "data": []}, {"op": "write", "ep": ep(init(0), "+"), "rest": [], "value": pl(&["z"])}, {"op": "term"}]);
    expect_illegal(&mut pair(), "gen:0", &[], early, illegal(2, "data_mismatch"));
}

// ---------------------------------------------------------------- D5 realization

/// gen:1 owns init(0)⁺ and writes `m` through it toward gen:0, which owns init(0)⁻.
fn write_toward_gen0(o: &mut Oracle, worker: &str, m: &str) {
    let (x, view, _) = o.acquire("gen:1", worker).unwrap();
    let data = view["data"].clone();
    let mut with_m: Vec<Value> = data.as_array().unwrap().clone();
    with_m.extend(pl(&[m]).as_array().unwrap().iter().cloned());
    with_m.sort_by_key(|v| v["msg"].as_str().unwrap().to_string());
    let steps = json!([
        {"op": "comp", "data": with_m},
        {"op": "write", "ep": ep(init(0), "+"), "rest": data, "value": pl(&[m])},
    ]);
    o.commit("gen:1", worker, x, 0, &steps).unwrap();
    o.release("gen:1", worker, x).unwrap();
}

#[test]
fn read_residual_keeps_the_arrivals() {
    // h(init(0)⁺) = [m1]: the incoming payload of gen:0's init(0)⁻.
    let mut o = Oracle::new(&m0(&[(0, &[]), (1, &["b"])], &[(0, 1, &["m1"], 0, &[])]));
    let (x, view, _) = o.acquire("gen:0", "w").unwrap();
    assert_eq!(view["endpoints"][0]["incoming"], pl(&["m1"]));
    write_toward_gen0(&mut o, "v", "m2");
    assert_eq!(o.rel_holds("gen:0"), Some(true), "D-V1");
    // The view does not show m2: reading it is illegal.
    let read_m2 = json!([{"op": "read", "ep": ep(init(0), "-"), "rest": pl(&["m1"]), "value": pl(&["m2"])}]);
    assert_eq!(o.commit("gen:0", "w", x, 0, &read_m2), Err(illegal(1, "payload_mismatch")));
    // Reading m1 leaves the local residual [] plus the arrival m2.
    let read_m1 = json!([{"op": "read", "ep": ep(init(0), "-"), "rest": [], "value": pl(&["m1"])}]);
    let view = o.commit("gen:0", "w", x, 0, &read_m1).unwrap().unwrap();
    assert_eq!(view, json!({"data": pl(&["m1"]), "endpoints": [{"ep": ep(init(0), "-"), "incoming": []}]}));
    assert_eq!(
        last_record(&o)["steps"],
        json!([{"op": "read", "ep": ep(init(0), "+"), "rest": pl(&["m2"]), "value": pl(&["m1"])}])
    );
    assert_eq!(o.snapshot()["channels"]["init:0"]["+"]["h"], pl(&["m2"]));
    assert_eq!(o.rel_holds("gen:0"), Some(true), "D-V2");
    // A second commit under the same right still carries the arrival (same j).
    let read_nothing = json!([{"op": "read", "ep": ep(init(0), "-"), "rest": [], "value": []}]);
    o.commit("gen:0", "w", x, 1, &read_nothing).unwrap();
    assert_eq!(last_record(&o)["steps"][0]["rest"], pl(&["m2"]));
}

#[test]
fn arrivals_start_after_the_channel_allocation() {
    // gen:0 spawns a child; the child writes to it; gen:0's later commit under the same right
    // reads with residual [] + what the child wrote after the allocation.
    let mut o = Oracle::new(&m0(&[(0, &["c"])], &[]));
    let (x, _, _) = o.acquire("gen:0", "w").unwrap();
    let spawn = json!([{"op": "spawn", "init": pl(&["c"]), "chan": init(3), "sign": "+"}]);
    let view = o.commit("gen:0", "w", x, 0, &spawn).unwrap().unwrap();
    assert_eq!(view["endpoints"], json!([{"ep": ep(alloc(0, 0, 1), "+"), "incoming": []}]));
    assert_eq!(last_record(&o)["steps"][0]["child"], json!("at:0:1:1"));
    assert_eq!(o.snapshot()["channels"]["alloc:0:0:1"]["ref"], json!("at:0:1:1"));
    let (y, child_view, _) = o.acquire("at:0:1:1", "v").unwrap();
    assert_eq!(child_view["endpoints"], json!([{"ep": ep(alloc(0, 0, 1), "-"), "incoming": []}]));
    let write = json!([
        {"op": "comp", "data": pl(&["c", "hi"])},
        {"op": "write", "ep": ep(alloc(0, 0, 1), "-"), "rest": pl(&["c"]), "value": pl(&["hi"])},
    ]);
    o.commit("at:0:1:1", "v", y, 0, &write).unwrap();
    assert_eq!(o.rel_holds("gen:0"), Some(true));
    let read_nothing = json!([{"op": "read", "ep": ep(alloc(0, 0, 1), "+"), "rest": [], "value": []}]);
    o.commit("gen:0", "w", x, 1, &read_nothing).unwrap();
    assert_eq!(
        last_record(&o)["steps"],
        json!([{"op": "read", "ep": ep(alloc(0, 0, 1), "-"), "rest": pl(&["hi"]), "value": []}])
    );
}

#[test]
fn hidden_dual_owned_by_the_actor() {
    let mut o = pair();
    let (x, _, _) = o.acquire("gen:0", "w").unwrap();
    // gen:1 hands init(0)⁻ to gen:0 across the channel itself: gen:0 now owns both ends,
    // but its view knows only init(0)⁺.
    let (y, _, _) = o.acquire("gen:1", "v").unwrap();
    let give = json!([{"op": "xfer", "ep": ep(init(0), "-"), "via": ep(init(0), "-")}]);
    assert_eq!(o.commit("gen:1", "v", y, 0, &give).unwrap().unwrap()["endpoints"], json!([]));
    assert_eq!(o.snapshot()["channels"]["init:0"]["-"]["owner"], json!("gen:0"));
    assert_eq!(o.rel_holds("gen:0"), Some(true));
    // dup across init(0)⁺: init(0)⁻ is not in the view, so the view keeps only the new end;
    // the target is the actual owner of init(0)⁻, gen:0 itself.
    let steps = json!([
        {"op": "dup", "via": ep(init(0), "+"), "chan": init(7), "sign": "+"},
        {"op": "xfer", "ep": ep(init(7), "+"), "via": ep(init(0), "+")},
        {"op": "dup", "via": ep(init(0), "+"), "chan": init(8), "sign": "-"},
    ]);
    let view = o.commit("gen:0", "w", x, 0, &steps).unwrap().unwrap();
    assert_eq!(
        view["endpoints"],
        json!([
            {"ep": ep(init(0), "+"), "incoming": []},
            {"ep": ep(alloc(0, 0, 3), "-"), "incoming": []},
        ])
    );
    assert_eq!(
        last_record(&o)["steps"],
        json!([
            {"op": "dup", "actor": "gen:0", "target": "gen:0", "via": ep(init(0), "+"), "chan": alloc(0, 0, 1), "sign": "+"},
            {"op": "xfer", "ep": ep(alloc(0, 0, 1), "+"), "via": ep(init(0), "+"), "target": "gen:0"},
            {"op": "dup", "actor": "gen:0", "target": "gen:0", "via": ep(init(0), "+"), "chan": alloc(0, 0, 3), "sign": "-"},
        ])
    );
    let channels = o.snapshot()["channels"].clone();
    for key in ["alloc:0:0:1", "alloc:0:0:3"] {
        assert_eq!(channels[key]["+"]["owner"], json!("gen:0"));
        assert_eq!(channels[key]["-"]["owner"], json!("gen:0"));
    }
    assert_eq!(channels["alloc:0:0:3"]["ref"], json!("at:0:2:3"));
    assert_eq!(o.rel_holds("gen:0"), Some(true), "the view has a subset of the endpoints");
    // The actual context differs from the view: an empty commit leaves gen:0 executable.
    o.commit("gen:0", "w", x, 1, &json!([])).unwrap();
    assert!(o.executable_em().contains(&"gen:0".to_string()));
    // A term from this view would be refused locally: not the first commit.
    assert_eq!(o.commit("gen:0", "w", x, 2, &json!([{"op": "term"}])), Err(illegal(1, "term_not_empty")));
}

#[test]
fn self_targeted_dup_and_xfer_then_term() {
    // gen:0 owns both ends of init(0), with [m] written through init(0)⁺.
    let mut o = Oracle::new(&m0(&[(0, &[])], &[(0, 0, &["m"], 0, &[])]));
    let (x, _, _) = o.acquire("gen:0", "w").unwrap();
    let steps = json!([
        {"op": "dup", "via": ep(init(0), "+"), "chan": init(5), "sign": "+"},
        {"op": "xfer", "ep": ep(init(0), "-"), "via": ep(init(0), "+")},
        {"op": "write", "ep": ep(init(5), "+"), "rest": [], "value": []},
    ]);
    let view = o.commit("gen:0", "w", x, 0, &steps).unwrap().unwrap();
    assert_eq!(
        view["endpoints"],
        json!([
            {"ep": ep(init(0), "+"), "incoming": []},
            {"ep": ep(init(0), "-"), "incoming": pl(&["m"])},
            {"ep": ep(alloc(0, 0, 1), "+"), "incoming": []},
            {"ep": ep(alloc(0, 0, 1), "-"), "incoming": []},
        ])
    );
    assert_eq!(last_record(&o)["steps"][1]["target"], json!("gen:0"));
    assert_eq!(last_record(&o)["steps"][2]["ep"], ep(alloc(0, 0, 1), "+"));
    // The view is closed but n = 1: no term in this activation.
    let end = json!([
        {"op": "read", "ep": ep(init(0), "-"), "rest": [], "value": pl(&["m"])},
        {"op": "close", "chan": init(0)},
        {"op": "close", "chan": alloc(0, 0, 1)},
        {"op": "term"},
    ]);
    assert_eq!(o.commit("gen:0", "w", x, 1, &end), Err(illegal(4, "term_not_first_commit")));
    o.release("gen:0", "w", x).unwrap();
    // A fresh right from the closed view: read, read, close, term is one commit.
    let (y, view, j) = o.acquire("gen:0", "w").unwrap();
    assert_eq!(j, 1);
    assert_eq!(view["endpoints"].as_array().unwrap().len(), 4);
    assert_eq!(o.commit("gen:0", "w", y, 0, &end), Ok(None));
    assert_eq!(
        last_record(&o)["steps"],
        json!([
            {"op": "read", "ep": ep(init(0), "+"), "rest": [], "value": pl(&["m"])},
            {"op": "close", "chan": init(0)},
            {"op": "close", "chan": alloc(0, 0, 1)},
            {"op": "term", "actor": "gen:0"},
        ])
    );
    let snapshot = o.snapshot();
    assert_eq!(snapshot["executors"], json!({}));
    assert_eq!(snapshot["channels"], json!({}));
    assert_eq!(snapshot["rights"], json!({}));
    assert_eq!(o.acquire("gen:0", "w"), Err(Rejection::NotLive));
    assert_eq!(o.commit("gen:0", "w", y, 1, &json!([])), Err(Rejection::StaleRight));
    // Restore brings it back, with no right.
    o.restore(1).unwrap();
    assert_eq!(o.executable_dem(), ["gen:0"]);
}

#[test]
fn local_name_of_a_hidden_channel_and_reused_local_names() {
    // gen:1 owns both ends of init(1), hidden from gen:0.
    let mut o = Oracle::new(&m0(&[(0, &["v"]), (1, &[])], &[(0, 0, &[], 1, &[]), (1, 1, &[], 1, &[])]));
    let (x, _, _) = o.acquire("gen:0", "w").unwrap();
    // Local name init(1) is free in the view; it is realized as alloc(0, 0, i). The child of
    // step 1 gets the end, then the local name is allocated again at step 3 and written on.
    let steps = json!([
        {"op": "spawn", "init": pl(&["v"]), "chan": init(1), "sign": "+"},
        {"op": "xfer", "ep": ep(init(1), "+"), "via": ep(init(1), "+")},
        {"op": "spawn", "init": [], "chan": init(1), "sign": "-"},
        {"op": "comp", "data": pl(&["v", "w"])},
        {"op": "write", "ep": ep(init(1), "-"), "rest": pl(&["v"]), "value": pl(&["w"])},
    ]);
    let view = o.commit("gen:0", "w", x, 0, &steps).unwrap().unwrap();
    assert_eq!(
        view["endpoints"],
        json!([{"ep": ep(init(0), "+"), "incoming": []}, {"ep": ep(alloc(0, 0, 3), "-"), "incoming": []}])
    );
    let record = last_record(&o);
    assert_eq!(record["steps"][0]["chan"], alloc(0, 0, 1));
    assert_eq!(
        record["steps"][1],
        json!({"op": "xfer", "ep": ep(alloc(0, 0, 1), "+"), "via": ep(alloc(0, 0, 1), "+"), "target": "at:0:1:1"})
    );
    assert_eq!(record["steps"][2]["child"], json!("at:0:1:3"));
    assert_eq!(record["steps"][4]["ep"], ep(alloc(0, 0, 3), "-"));
    let channels = o.snapshot()["channels"].clone();
    assert_eq!(channels["alloc:0:0:1"]["+"]["owner"], json!("at:0:1:1"));
    assert_eq!(channels["alloc:0:0:3"]["-"]["h"], pl(&["w"]));
    assert_eq!(channels["init:1"]["+"]["owner"], json!("gen:1"), "the hidden channel is untouched");
    assert_eq!(o.rel_holds("gen:0"), Some(true));
    assert_eq!(o.rel_holds("gen:1"), None);
    assert_eq!(o.executable_em(), ["gen:0", "gen:1", "at:0:1:1", "at:0:1:3"]);
}

#[test]
fn identities_survive_restore_and_new_generations() {
    let mut o = Oracle::new(&m0(&[(0, &[])], &[]));
    let (x, _, _) = o.acquire("gen:0", "w").unwrap();
    o.commit("gen:0", "w", x, 0, &json!([{"op": "spawn", "init": [], "chan": init(0), "sign": "+"}]))
        .unwrap();
    o.restore(0).unwrap();
    let (y, _, _) = o.acquire("gen:0", "w").unwrap();
    assert_eq!(y, 1);
    o.commit("gen:0", "w", y, 0, &json!([{"op": "spawn", "init": [], "chan": init(0), "sign": "+"}]))
        .unwrap();
    let snapshot = o.snapshot();
    assert_eq!(snapshot["journal"][0]["generation"], json!(1));
    assert_eq!(snapshot["channels"]["alloc:1:0:1"]["ref"], json!("at:1:1:1"));
    assert_eq!(snapshot["executable"], json!(["gen:0", "at:1:1:1"]));
    assert_eq!(o.acquire("at:0:1:1", "w"), Err(Rejection::NotLive), "a discarded reference never resolves");
}
