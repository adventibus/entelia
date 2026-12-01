//! The in-memory store over the Core: a refused command leaves the state and the revision untouched (rejection
//! atomicity), a commit that would create an unlinkable or kind-mismatched child creates nothing, and a retried request
//! id returns its first receipt without re-applying.
use entelia_kernel::store::{MemStore, Receipt};
use serde_json::{json, Value as J};

fn def(kind: &str, links: J) -> J {
    json!({"defHash": 1, "implHash": 2, "kind": kind, "requires": [], "imports": [], "slots": [[5, 2]], "schema": [7],
           "defaults": [], "links": links, "data": []})
}

#[test]
fn atomic_and_idempotent() {
    let mut s = MemStore::new();
    let ok = |s: &mut MemStore, id: &str, c: J| s.apply(id, &c).unwrap();
    ok(&mut s, "j", json!({"cmd": "join", "user": 1}));
    ok(&mut s, "r1", json!({"cmd": "register", "key": 1, "def": def("agent", json!([[5, 2]]))}));
    ok(&mut s, "r2", json!({"cmd": "register", "key": 2, "def": def("native", json!([]))}));
    ok(&mut s, "g", json!({"cmd": "grantUser", "user": 1, "caps": []}));
    let create = json!({"cmd": "create", "user": 1, "key": 1, "intent": r#"{"caps":[],"config":[],"def":1}"#,
                        "caps": [], "config": [[7, 1]], "binds": [[5, 2]], "scope": [1, 2]});
    assert_eq!(ok(&mut s, "c", create.clone()), Receipt::Applied { rev: 5 });
    // retry: the first receipt, nothing applied twice
    assert_eq!(ok(&mut s, "c", create), Receipt::Applied { rev: 5 });
    assert_eq!(s.state().st.sys.execs.len(), 1);

    let before = s.state().clone();
    let batch = |kind: &str, def: u64| json!({"cmd": "batch", "exec": {"user": 1, "path": [0]}, "reqs": [
        {"op": "spawn", "kind": kind, "intent": format!(r#"{{"caps":[],"config":[],"def":{def}}}"#)}]});
    // kind consistency: an agent execution of a native definition is refused, and nothing is created
    assert_eq!(ok(&mut s, "b1", batch("agent", 2)), Receipt::Refused { cmd: "batch".into(), rev: 5 });
    // creation-time linking: definition 1 is not bound by the parent, so nothing is created
    assert_eq!(ok(&mut s, "b2", batch("agent", 1)), Receipt::Refused { cmd: "batch".into(), rev: 5 });
    // configuration: a key outside the schema
    let bad_cfg = json!({"cmd": "create", "user": 1, "key": 1, "intent": r#"{"caps":[],"config":[],"def":1}"#,
                         "caps": [], "config": [[9, 1]], "binds": [], "scope": [1]});
    assert_eq!(ok(&mut s, "c2", bad_cfg), Receipt::Refused { cmd: "create".into(), rev: 5 });
    assert_eq!(s.state(), &before);
    // the linked, kind-consistent child is created with its environment in the same step
    assert_eq!(ok(&mut s, "b3", batch("native", 2)), Receipt::Applied { rev: 6 });
    let child = s.state().st.sys.execs[1].clone();
    assert_eq!(s.state().env[&child].key, 2);
    // object references: release only by the holder that holds it; no collection while held
    ok(&mut s, "o1", json!({"cmd": "publishObject", "object": 1, "hash": 9}));
    ok(&mut s, "o2", json!({"cmd": "reference", "object": 1, "holder": 3}));
    assert!(matches!(ok(&mut s, "o3", json!({"cmd": "release", "object": 1, "holder": 4})), Receipt::Refused { .. }));
    assert!(matches!(ok(&mut s, "o4", json!({"cmd": "gc", "object": 1})), Receipt::Refused { .. }));
    assert!(matches!(ok(&mut s, "o5", json!({"cmd": "release", "object": 1, "holder": 3})), Receipt::Applied { .. }));
    assert!(matches!(ok(&mut s, "o6", json!({"cmd": "gc", "object": 1})), Receipt::Applied { .. }));
    assert!(s.apply("d", &json!({"cmd": "dump"})).is_err());
    // the journal holds one delta per applied step, and replays to the current state
    assert_eq!(s.journal().len() as u64, s.rev());
    assert_eq!(&MemStore::replay(s.journal()), s.state());
}
