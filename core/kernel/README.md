# entelia-kernel

The Entelia 0.0.2 execution kernel: the verified model (`formal/lean/Entelia/Model`) ported one rule at a time to
Rust. It is a pure reducer, `reduce(state, cmd) -> Option<state>`: `None` is a refusal (the rule's guard failed) and
leaves the state unchanged.

| File | Lean counterpart |
|---|---|
| `src/types.rs` | `Model/Types.lean` |
| `src/sys.rs` | `Model/Ops.lean`, `Model/Semantics.lean`, `Agent.applyReq` / `holderOf`, `KernelLib.lean` (protocol steps, `applyReqU`) |
| `src/json.rs` | `reference/runtime/kernel/Main.lean` (the protocol, `dump`) |
| `src/core.rs` | `Core/Core.lean` (`childEnv`, `LinkOK`, `ConfigOK`, `ChildrenOK`, `afterAct`, `afterCreate`, `afterAssign`, every `CoreStep`), as decided by the Core oracle `CoreLib.lean` |
| `src/delta.rs` | (none): atomic state deltas, the exact difference between a state and its successor (changed map entries, list appends or replacements) |
| `src/store.rs` | (none): the in-memory store over the Core. Each step is applied as one delta; it keeps a delta journal that replays to the state, and receipts by request id |
| `src/bin/entelia-kernel.rs`, `src/bin/entelia-core.rs` | the two oracle binaries' JSON-lines loops |

## The Core layer: the semantic gaps, closed as the Lean Core closes them

- **Kind consistency.** A child's definition must have the execution's kind (`childEnv`). A root runs as its
  definition's kind. Only natives are assigned. Only agents are finished by the engine.
- **Creation-time linking.** Every execution an `Act` creates gets its environment in the same step (`ChildrenOK`:
  bound by its parent, in scope, capabilities narrowed to the request and covering the requirements, `LinkOK`).
  Otherwise the whole command is refused.
- **Configuration.** Overrides and defaults use only schema keys (`ConfigOK`), for roots and for children.
- **Object references.** An object can be referenced only if it exists, released only by the holder that holds it, and
  collected only when nobody holds it.
- **Rejection atomicity.** Every command is a pure `CoreState -> Option<CoreState>`. A refusal changes nothing, which
  the store test checks.
- **Who may act.** Users act as themselves. Natives act only under an assignment. An agent's requests come only
  through a commit (an agent with an environment that is computing). The engine's default forwards only to the
  parent, and resolves `failed` only when the parent cannot be reached.
- **Intents** are `{"def": k, "caps": [..], "config": [[key, value], ..]}`, and all three fields are required.

The program's part of an agent `Act` (`P.t`, `P.declared`, `R_t`, the end value) is evaluated by the host SDK, not
here. The Lean deciders are proved sound: `linkOKb_sound`, `configOKb_sound`, `subb_sound`, `childrenOKb_sound`.

## Conformance evidence

```sh
(cd reference/runtime/kernel && lake build)          # the Lean oracles: entelia-kernel, entelia-core
cargo test -p entelia-kernel --release                # kernel + Core differential, store tests
(cd core/kernel && python3 tests/mutations.py)        # the differential tests kill every non-equivalent mutant
ENTELIA_KERNEL=$PWD/target/release/entelia-kernel python3 reference/scenarios/scenarios.py   # scenarios on Rust
```

- `tests/differential.rs` runs the Lean oracle and this kernel on the same streams and compares every reply and the
  full state after every command:
  - `tests/corpus/scenarios.jsonl`: every kernel command of the reference scenarios, refusals and crash replays
    included. Regenerate it with `ENTELIA_KERNEL_TRACE=<file> python3 reference/scenarios/scenarios.py`.
  - Seeded random streams (`ENTELIA_DIFF_SEEDS`, default 60), half of them built from what the actor holds.
- `tests/core_differential.rs` runs the Core oracle and `core.rs` on 60 seeded streams of 400 commands each. The
  streams cover registration, creation, commits that spawn, assignment, native requests and ends, workspace grants,
  objects, retirement and restriction. Every reply and the full Core dump after every command must agree.
- Deltas: on every accepted command of the Core streams, applying `Delta::diff(s, s')` to `s` gives exactly `s'`
  (about 2 entries written per step). The store test checks that the journal replays to the store's state.
- `tests/mutations.py`: 27/27 non-equivalent mutants of `sys.rs` and `core.rs` are killed, including one per
  semantic gap above. The three equivalent mutants are documented in the script.
- The oracles are found under `reference/runtime/kernel/.lake/build/bin`, or through `ENTELIA_ORACLE_ENTELIA_KERNEL`
  and `ENTELIA_ORACLE_ENTELIA_CORE`.

## Not yet here

The production engine (scheduler, host SDK protocol, `EngineHandle`'s combined admit-and-handle step) and the durable
store. They come next, under the same rule: no step without differential evidence against the Lean oracles.
