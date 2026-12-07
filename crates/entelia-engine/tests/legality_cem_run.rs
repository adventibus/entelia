//! The formal CEM run (`tests/vectors/runs/cem-run.json`, from `CEM/Run.lean`) at the level of
//! local legality: every commit's steps are `LExec_n` on the view its right holds, and give the
//! view the run records after the commit (`⊥` for `term`). The run's Workers use canonical names
//! (K3.2), so the local result equals the updated view `Upd^ρ` (engine.md §5.3).

use std::collections::BTreeMap;

mod common;
use common::vector::{CEM_RUN as RUN, local_step as step, view};

use entelia_engine::View;
use entelia_engine::legality::check;
use serde_json::Value;

#[test]
fn every_commit_of_the_formal_run_is_legal_on_its_view() {
    let run: Value = serde_json::from_str(RUN).unwrap();
    let mut held: BTreeMap<u64, View> = BTreeMap::new();
    let mut commits = 0;
    for transition in run["transitions"].as_array().unwrap() {
        let lean = transition["lean"].as_str().unwrap_or("");
        match transition["op"].as_str().unwrap() {
            "acquire" => {
                held.insert(right(transition), view(&transition["expect"]["view"]));
            }
            "commit" => {
                let before = &held[&right(transition)];
                let n = transition["n"].as_u64().unwrap();
                let steps: Vec<_> = transition["steps"].as_array().unwrap().iter().map(step).collect();
                let expected = match &transition["expect"]["view"] {
                    Value::Null => None,
                    after => Some(view(after)),
                };
                let result = check(before, n, &steps).unwrap_or_else(|e| panic!("{lean}: {e}"));
                assert_eq!(result, expected, "{lean}");
                match expected {
                    Some(after) => held.insert(right(transition), after),
                    None => held.remove(&right(transition)),
                };
                commits += 1;
            }
            _ => {}
        }
    }
    assert_eq!(commits, 17, "the run has 17 commits");
}

fn right(transition: &Value) -> u64 {
    transition["right"].as_u64().unwrap()
}
