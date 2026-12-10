# Milestone 2 — status

Plan: [`milestone-2.md`](milestone-2.md). Formal baseline `entelia-formal` `v0.1.1`.

## 2026-12-11 — first end-to-end realization

The maintainer set the goal "implement the SEL and finish end to end test". This is the first
implementation, on branch `feature/std-core`. It follows the Phase 0 documents, and the deviations
are listed below. The integration gate (conditions 3 and 4) still awaits the maintainer's approval,
and every decision listed there remains open to change.

### Implemented

- **Server additions G1 and G2** (`user-api.md` §2). G1: `GET /v1/external/{alias}/data` on the
  alias credential, plus the read accessor `Engine::exposed_data`, a read transaction that leaves
  semantics unchanged. G2: an optional `exposure_token_file`, whose credential is accepted on the
  exposure operations only. Both are documented in `api.md` and `openapi.yaml`.
- **`programs/python` (`entelia-std`):**
  - the protocol and the program base;
  - the Tool record with the read, idempotent and non-repeatable invocation rules (H_NR through the
    right identity);
  - the registry (`lookup` by `dup` or `derive`, `list`, `register`);
  - Model (scripted), Workspace (scopes, `narrow`, `derive`, `attach`, fail-closed), Sandbox
    (non-repeatable, attached scope), MCP (stdio, `tools/list`, `tools/call` with a vault-resolved
    credential reference), Auth (principal-bound ends, credential references, `Allow`) and User
    Interaction (identity channel allocated in the intent commit, responses through it only);
  - the Session Provider (assertion verification, `Allow`, a narrowed Workspace end and a bound
    Auth end, the session `(R, U, UI)` created in one commit and none of its ends kept);
  - the User executor (ingress record keyed by the client's key, `BoundAuthorized`, conflicts,
    dispatch to a new Agent, prompts and responses);
  - the pure, step-local Agent with a model-driven tool loop;
  - the gateway (identity provider, short-lived ingress assertions, `Visible` filtering, no Admin
    API);
  - the Worker runtime (current right, alias binding) and a standard `M0`.
- **Tests** (`programs/python/tests`). Each runs a real server, Worker processes and the gateway,
  and the history is checked on the oracle:
  - 5-a: the whole flow through every service; a retry with the same key changes nothing, and a
    different request under the key is a conflict;
  - another user sees nothing of the first user's session, and their scope excludes the first
    user's files;
  - the store scan finds no secret, user token or assertion key;
  - an unauthenticated user is refused; a user without `Allow(createSession)` gets no session;
  - 5-b / 2-b: every Worker is killed during a non-repeatable run. The replacement answers
    `uncertain`, the Agent asks again under a new key, and no call ever ran twice;
  - 5-c: a restore to before the user's answer. The gateway shows the request dispatched and the
    question open, the command's run is not undone, and answering again completes the task;
  - G1 and G2: what each credential can do.
- **Milestone 1 suites unchanged and green** on the modified server: the SDK (271 tests, 73
  histories) and the system tests (13 tests, 13 histories).

### Found and fixed by the tests

- An exposed program must never rest. In the Milestone 1 realization of K4, an exposed executor
  whose empty commit recorded its view is not offered again, so a pending input waits forever.
  `programs.md` §8 already said this; the base now applies it to every exposed program.
- An intent must be introduced by a transition, never at intake. Intake and the transition share a
  commit, so an intent recorded at intake let the invocation happen in the commit that introduced
  it. The kill test caught a command run twice for the same call.

### Not yet implemented (against `milestone-2.md`)

- Phase 1: `M0 = {u, Root}` with Core provisioning through Root and providers (C4.1, the C6.1
  E1–E3 deliveries), and the administrator's User executor. The standard configuration is a static
  `M0` instead.
- Phase 2: `resolve` with forwarding and its budget, member records and migration, `grantAdmin`,
  the `ConfiguredProvider` with `InitLinked`, and the deduplicated effect class with idempotency
  keys.
- Contract checkers over committed histories (`entelia_std.checks`: T0–T3, I0–I4, W0–W3, A1–A2,
  SEL-21). Today the histories are checked only by the Engine oracle (the DEM), and the SEL
  properties only by the scenario assertions.
- Product work, out of scope: an LLM model adapter, a container sandbox runtime ($H_S$) and user
  screens.
