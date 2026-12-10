# Core protocol — input for the integration review

**Status: superseded** by [`programs.md`](programs.md) §3 (Milestone 2, Phase 0). Kept as the record
of the input to the integration review.

**Former status: non-normative.** Unreviewed input to the Core and SEL program-level review after
Milestone 1 ([`milestone-1.md`](../plans/milestone-1.md#after-milestone-1-the-integration-gate)),
carried over from the API draft of 2026-12-07; not part of Milestone 1, and no implementation may
rely on it. That review decides it. The Engine never reads these messages.


Programs that claim a Core contract use these encodings. They are fixed once, here (C3.5: the
Stop encoding is the protocol's, not each program's). The Engine never reads them.

**Encoding.** Deterministic CBOR over the restricted data model of `architecture.md` §3.7, with
normative vectors in `tests/vectors/`. This binds programs that claim the protocol; the Engine
never decodes or validates message bytes. The table writes values in JSON-like notation for reading;
an endpoint inside a message is the map `{"chan": …, "sign": "+"|"-"}` with the channel name as in
[`api.md`](api.md) §2.

| Meaning | Message |
|---|---|
| typed state `⟨τ, s⟩` (SEM `dec`, K2.3) | `{"type": τ, "state": s}`, alone in the data (a singleton payload) |
| registry create `create(n, k)` | `{"core":"create","name":n,"kind":k}` |
| registry register `register(n, f)` | `{"core":"register","name":n,"ep":f}` |
| registry unregister `unregister(n)` | `{"core":"unregister","name":n}` |
| registry lookup `lookup(n)` | `{"core":"lookup","name":n}` |
| provisioning request | `{"core":"provision","request":r}`, `r` the provider's own request format |
| answer `ans(v) = (m, out)` (C3.4) | `{"core":"answer","request":m,"ok":[endpoints]}` or `{"core":"answer","request":m,"refused":true}` |
| Stop (C3.5) | `{"core":"stop"}` |
| environment delivery `env(d)` (C6.1) | `{"core":"env","ep":d}` |
| `RegistryRef` in program state (C6.0) | `{"self":true}`, `{"endpoint":e}`, `{"pending":h}`, or absent |

Requests may carry any further field, for example a requester's own `"tag"`, since payloads have
no order or pairing (C3.2). An answer contains the whole request message, which is what `ans`
maps it to. A conforming E3 requester writes exactly one `env` message on the handover channel
(C6.1, H2).

The reference programs (M7) are the User (C11.1), the Generic Registry `Registry[Allow, Prov, Res]`
(C5.1) with Root as its initial instance (`Allow_r` of C11.2.1, `Res = {init:0⁻}`, Self), and the
Generic Provider (C4.1), with E0–E3 (C6.1). They are ordinary programs: a developer could replace
any of them.

