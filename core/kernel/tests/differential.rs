//! Lean–Rust differential conformance: the Lean oracle (`reference/runtime/kernel`, the verified definitions compiled)
//! and this kernel receive the same command streams; every reply and the full dump after every command must agree.
//!
//! Streams: `tests/corpus/scenarios.jsonl` (every kernel command of the reference scenarios, refusals and crash
//! replays included; `#reset` starts a fresh kernel), and seeded random streams drawn from the live state so that most
//! commands hit enabled or near-enabled guards. The oracle is required: build it with
//! `cd reference/runtime/kernel && lake build`, or point `ENTELIA_ORACLE` at it.

use entelia_kernel::json::*;
use serde_json::{json, Value as J};
mod common;
use common::*;

/// Replies agree; decoding errors agree as errors (their message text is the JSON library's own).
fn same_reply(a: &J, b: &J) -> bool {
    match (a.get("error"), b.get("error")) {
        (Some(_), Some(_)) => true,
        _ => a == b,
    }
}

/// Run one stream against both kernels. Returns (commands, accepted).
fn run(label: &str, lines: &[String]) -> (usize, usize) {
    let mut o = Oracle::start("entelia-kernel");
    let mut st = State::default();
    let mut accepted = 0;
    for (i, line) in lines.iter().enumerate() {
        let lean = o.send(line);
        let (next, rust) = step_line(&st, line);
        assert!(same_reply(&lean, &rust), "{label} #{i}: reply differs\n cmd  {line}\n lean {lean}\n rust {rust}");
        if let Some(n) = next {
            st = n;
            accepted += 1;
        }
        let lean_dump = o.send(r#"{"cmd":"dump"}"#);
        let rust_dump = json!({ "ok": true, "state": dump(&st) });
        assert!(lean_dump == rust_dump, "{label} #{i}: state differs after {line}\n lean {lean_dump}\n rust {rust_dump}");
    }
    (lines.len(), accepted)
}

#[test]
fn scenario_corpus() {
    let text = include_str!("corpus/scenarios.jsonl");
    let mut segs: Vec<Vec<String>> = vec![];
    for l in text.lines() {
        if l == "#reset" {
            segs.push(vec![]);
        } else if !l.is_empty() {
            segs.last_mut().expect("corpus starts with #reset").push(l.to_string());
        }
    }
    let (mut n, mut a) = (0, 0);
    for (k, s) in segs.iter().enumerate() {
        let (c, acc) = run(&format!("scenario segment {k}"), s);
        n += c;
        a += acc;
    }
    eprintln!("scenario corpus: {} segments, {n} commands, {a} accepted, all replies and states identical", segs.len());
    assert!(n > 1000 && a > 500);
}

#[test]
fn random_streams() {
    let seeds: u64 = std::env::var("ENTELIA_DIFF_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(60);
    let (mut n, mut a) = (0, 0);
    for seed in 1..=seeds {
        let mut r = Rng(0x9E37_79B9_7F4A_7C15 ^ seed.wrapping_mul(0x2545_F491_4F6C_DD1D));
        // the stream is generated against the Rust state; both kernels then run it (a refusal changes neither)
        let mut st = State::default();
        let mut lines = vec![r#"{"cmd":"join","user":1}"#.to_string(), r#"{"cmd":"join","user":2}"#.to_string()];
        for l in &lines {
            st = step_line(&st, l).0.unwrap();
        }
        for _ in 0..300 {
            let l = command(&mut r, &st).to_string();
            if let Some(next) = step_line(&st, &l).0 {
                st = next;
            }
            lines.push(l);
        }
        let (c, acc) = run(&format!("seed {seed}"), &lines);
        n += c;
        a += acc;
    }
    eprintln!("random streams: {seeds} seeds, {n} commands, {a} accepted, all replies and states identical");
}
