//! The formal CEM run (`tests/vectors/runs/cem-run.json`, `CEM/Run.lean`) replayed through the
//! Engine's algorithms without a Store: the actual state starts at `M0`; every acquire observes
//! exactly the run's view; every commit is legal (D3), realizes to exactly the run's record
//! (D5), changes the state by those steps, and leaves the run's updated view (`Upd^ρ`); a restore
//! rebuilds the state by replaying the kept prefix (E5, E6).

use std::collections::BTreeMap;

use entelia_engine::legality::check;
use entelia_engine::realization::{Position, realize, replay_record, updated_view};
use entelia_engine::resources::{MemoryResources, context, infallible};
use entelia_engine::{Cre, Record, View};
use serde_json::Value;

mod common;
use common::vector::{self, CEM_RUN};

#[test]
fn the_formal_run_realizes_exactly() {
    let run: Value = serde_json::from_str(CEM_RUN).unwrap();
    let initial = vector::m0(&run["m0"]);
    let mut state = initial.clone();
    let mut journal: Vec<Record> = Vec::new();
    let mut generation = 0;
    // Held rights: x → (executor, view).
    let mut held: BTreeMap<u64, (Cre, View)> = BTreeMap::new();
    let (mut acquires, mut commits, mut restores) = (0, 0, 0);

    for transition in run["transitions"].as_array().unwrap() {
        let lean = transition["lean"].as_str().unwrap_or("");
        match transition["op"].as_str().unwrap() {
            "acquire" => {
                let cre = vector::identity(&transition["executor"]);
                let observed = infallible(context(&state, &cre)).expect("acquired executor is live");
                assert_eq!(observed, vector::view(&transition["expect"]["view"]), "Observe: {lean}");
                assert_eq!(
                    transition["expect"]["observed_at"].as_u64(),
                    Some(journal.len() as u64),
                    "j: {lean}"
                );
                held.insert(transition["right"].as_u64().unwrap(), (cre, observed));
                acquires += 1;
            }
            "commit" => {
                let x = transition["right"].as_u64().unwrap();
                let n = transition["n"].as_u64().unwrap();
                let actor = vector::identity(&transition["executor"]);
                let steps: Vec<_> =
                    transition["steps"].as_array().unwrap().iter().map(vector::local_step).collect();
                let (holder, before) = held[&x].clone();
                assert_eq!(holder, actor, "{lean}");

                let local = check(&before, n, &steps).unwrap_or_else(|e| panic!("{lean}: {e}"));
                let record = journal.len() as u64 + 1;
                let at = Position { actor, x, n, generation, record };
                let realized =
                    realize(&mut state, at, &before, &steps).unwrap_or_else(|e| panic!("{lean}: {e:?}"));

                let expected = &transition["expect"]["record"];
                assert_eq!(expected["index"].as_u64(), Some(record), "{lean}");
                assert_eq!(expected["generation"].as_u64(), Some(generation), "{lean}");
                let expected_steps: Vec<_> =
                    expected["steps"].as_array().unwrap().iter().map(vector::realized_step).collect();
                assert_eq!(realized.steps, expected_steps, "realized steps: {lean}");
                assert_eq!(realized.ended, local.is_none(), "{lean}");

                match (&local, &transition["expect"]["view"]) {
                    (None, Value::Null) => {
                        held.remove(&x);
                    }
                    (Some(local), after) => {
                        let updated = updated_view(local, &realized.rho);
                        assert_eq!(updated, vector::view(after), "Upd^ρ: {lean}");
                        held.insert(x, (actor, updated));
                    }
                    (None, after) => panic!("{lean}: ended, but the run expects the view {after}"),
                }
                journal.push(Record { generation, actor, steps: realized.steps, decl: None });
                commits += 1;
            }
            "release" => {
                held.remove(&transition["right"].as_u64().unwrap());
            }
            "revoke" => {
                let cre = vector::identity(&transition["executor"]);
                let before = held.len();
                held.retain(|_, (holder, _)| *holder != cre);
                assert_eq!(held.len(), before - 1, "{lean}: one right of {cre:?} ends");
            }
            "restore" => {
                let prefix = transition["prefix"].as_u64().unwrap() as usize;
                journal.truncate(prefix);
                state = replay(&initial, &journal);
                generation += 1;
                held.clear();
                assert_eq!(transition["expect"]["generation"].as_u64(), Some(generation), "{lean}");
                restores += 1;
            }
            other => panic!("transition {other}"),
        }
    }
    assert_eq!((acquires, commits, restores), (12, 17, 1));
    // The final state is also the replay of the final journal (E5).
    assert_eq!(state, replay(&initial, &journal));
}

fn replay(initial: &MemoryResources, journal: &[Record]) -> MemoryResources {
    let mut state = initial.clone();
    for (index, record) in journal.iter().enumerate() {
        replay_record(&mut state, record, index as u64 + 1).unwrap();
    }
    state
}
