# Rules for this repository

entelia is one engine, one app and one protocol for durable agents. The protocol is
docs/protocol.md; the parts are docs/architecture.md; the promises are docs/guarantees.md.

- The engine (`core/engine`, Rust) owns all state and every decision. Workers (the SDKs) only
  run states and serve effects; never move a decision into an SDK.
- The engine names no provider: stores and workspaces are crates linked by feature and found by
  name. The kernel (`core/kernel`) knows no model, prompt, tool protocol or storage technology.
- Every external call is an effect with a declared policy, journaled by the engine, sent by token
  over the data plane. Results go by reference (objects), never inline through the engine.
- The UI is entelia-app (a separate repository). It only calls the management API (`/api`) and what
  it shows follows `/api/capabilities`, so the engine serves no UI files.
- Python, TypeScript and Rust SDKs keep the same model and canonical JSON; a protocol change
  changes all three and docs/protocol.md in the same commit.
- One Python package, one PyPI project: a new part is a folder and an extra.
- No application or domain names anywhere; samples use neutral examples.
- Tests need no model key (the real-model test is opt-in); server and cluster tests are
  skipped without Docker or kind.

## Branches and versions (the same in entelia and entelia-app)

- `main` is release history only: one commit per release. Never merge a feature, fix or docs pull
  request into `main`, never push to it. Work goes to `develop` through pull requests from
  `feature/*`, `fix/*`, `docs/*` or `chore/*` branches.
- A release squashes `develop` into one commit on `main`, tagged `vX.Y.Z`, only when the maintainer
  asks for it. Never bump a version, tag, or publish a release otherwise.
- A version change updates every component together (see CONTRIBUTING.md); the release workflow
  refuses a tag whose versions disagree.
