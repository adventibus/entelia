//! Checks a recorded HTTP history against the DEM (`verification.md` §8; `check.rs`).
//!
//! Usage: `oracle-check <m0.json> <recorder.jsonl> <facts.json>`. Prints a JSON report:
//! - `verdict`: `pass`, `fail` or `inconclusive`;
//! - what was inferred (expiries, lost operations, offered executors);
//! - counts of operations by kind.
//!
//! Exit status: 0 pass, 1 fail, 2 inconclusive, 3 bad input.

use std::collections::BTreeMap;

use entelia_test_oracle::Oracle;
use entelia_test_oracle::check::{Checker, Kind, Verdict, oracle_m0, read_history_lines};
use serde_json::{Value, json};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, m0, log, facts] = args.as_slice() else {
        eprintln!("usage: oracle-check <m0.json> <recorder.jsonl> <facts.json>");
        std::process::exit(3);
    };
    let read = |p: &str| std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{p}: {e}"));
    let m0: Value = serde_json::from_str(&read(m0)).expect("m0: JSON");
    let facts: Value = serde_json::from_str(&read(facts)).expect("facts: JSON");
    let file = std::fs::File::open(log).unwrap_or_else(|e| panic!("{log}: {e}"));
    let (ops, problems) = read_history_lines(std::io::BufRead::lines(std::io::BufReader::new(file)), &facts);
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    for op in &ops {
        let name = format!("{:?}", op.kind);
        let name = name.split([' ', '{', '(']).next().unwrap_or_default().to_string();
        *kinds.entry(name).or_default() += 1;
    }
    let snapshots = ops.iter().filter(|o| matches!(o.kind, Kind::Snapshot { .. })).count();
    let oracle = Oracle::new(&oracle_m0(&m0));
    // Deep histories recurse deeply: search on a thread with room for it.
    let verdict = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || Checker::new(ops).run(oracle))
        .expect("thread")
        .join()
        .expect("the checker panicked");
    let (name, detail, inferred, code) = match verdict {
        _ if !problems.is_empty() => ("inconclusive", problems.join("; "), vec![], 2),
        _ if snapshots == 0 => {
            ("inconclusive", "no snapshot of the server's state was recorded".into(), vec![], 2)
        }
        Verdict::Pass { inferred } => ("pass", String::new(), inferred, 0),
        Verdict::Fail { reason } => ("fail", reason, vec![], 1),
        Verdict::Inconclusive { reason } => ("inconclusive", reason, vec![], 2),
    };
    let inferred: Vec<String> = inferred.iter().map(|i| format!("{i:?}")).collect();
    println!("{}", json!({"verdict": name, "detail": detail, "operations": kinds, "inferred": inferred}));
    std::process::exit(code);
}
