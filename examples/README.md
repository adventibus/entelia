# Examples

Each example is a set of agents and effects served by a worker for an engine. The Python ones run
with an embedded engine (`entelia engine install` once, or `cargo build -p entelia-engine`); the
TypeScript and Rust ones connect to an engine you start:

```bash
entelia-engine serve --port 8080 --data-dir .entelia &
```

## python/

| Example | What it shows | Run |
| --- | --- | --- |
| `showcase.py` | One agent graph: effects with a deadline, branches, children spawned and joined, a revision loop, a person asked, a message that stops the run | `python examples/python/showcase.py` |
| `quickstart.py` | Two children add in parallel; the parent joins both, asks a person, scales the sum | `python examples/python/quickstart.py` |
| `pipeline.py` | Fan-out and fan-in with a quorum, a deadline, and retries the agent decides | `python examples/python/pipeline.py` |
| `supervisor.py` | Nested children, respawns, a deadline, and TERM of a subtree | `python examples/python/supervisor.py` |
| `agentic.py` | A long-running `LlmAgent` on a scripted model: tools, a turn timer, a late result, a message | `python examples/python/agentic.py` |
| `recovery.py` | Faults, dead workers, unknown outcomes, reconcile, a timer across an engine restart | `entelia worker --agents recovery --effects recovery` (in `examples/python`) |
| `assistant.py` | A real model with tools (needs a model key) | see its docstring |

Tests: `pytest examples/python/tests`.

## typescript/

| Example | Run |
| --- | --- |
| `showcase.ts`: the Python showcase's agents (`demo:board`, `demo:reviewer`, the same canonical definitions) and its fake effects | `node examples/typescript/showcase.ts --url http://127.0.0.1:8080` |

Tests: `node --test examples/typescript/showcase.test.ts`.

## rust/

| Example | Run |
| --- | --- |
| `showcase/`: the same agents and fake effects in Rust | `cargo run -p showcase -- --url http://127.0.0.1:8080` |

Tests: `cargo test -p showcase`.

## survey/

One run across the three languages: a Python agent spawns inspectors in TypeScript and Rust,
whose effects are served by other workers, and a person approves the report. See
[survey/README.md](survey/README.md).

Tests that start an engine are skipped when there is no engine binary (`target/debug/entelia-engine`,
or `ENTELIA_ENGINE_BIN`).
