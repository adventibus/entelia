# Journal storage: logical record, physical encoding, retention

**Status:** planned (2026-12-11). Not started; first step is measurement. No Formal change, no new
Engine semantics.

## The problem

The journal stores realized steps (engine.md §4), not snapshots. But a Standard Program's state is
one complete typed value per `comp` (`comp(d') : Γ(a) := d'`; sdk.md §4), and a message carries its
whole payload. A program whose state grows by `b` bytes per turn — an Agent appending to its
transcript, and sending its context with each `infer` — writes about `b·n(n+1)/2` bytes over `n`
turns instead of `b·n`. 100 turns of 10 KB: about 50 MB instead of 1 MB, before the Model's own
record of each request.

## Four levels, kept apart

| Level | Owner | Remedy |
|---|---|---|
| LLM context (tokens) | the Agent program | budgets, compaction (`entelia-sel` sel-target.md §6.3) |
| Executor state | each program | bounded working state, versioned external references |
| **Physical journal encoding** | **the Engine's store (this plan)** | lossless deduplication, compression, delta |
| Retention | the Engine and the deployment | archive, a supported restore horizon |

Bounding an Agent's context does not shrink the journal already written; compressing the journal
does not reduce tokens. Neither replaces the other.

## Physical encoding (this plan)

The logical journal — every record's realized steps, exactly — is the contract. Below it the store
may represent payloads differently, provided reading returns the identical logical records and
replay, restore, receipts and identities are unchanged.

1. **Measure first.** A long Agent workload (`entelia-sel`, gate item 55): bytes per commit,
   executor state size, replay time, storage amplification. Measure **both** whole-payload
   repetition (what step 2 can remove) **and** partial overlap between distinct successive payloads
   of one executor (what only step 4 can remove). A state that changes a little at every commit
   gains almost nothing from whole-payload deduplication. The ratio of the two decides whether
   delta encoding is needed.
2. **Content-addressed payloads.** Each distinct payload stored once (`hash → bytes`); records
   refer to hashes. Garbage collection follows truncation and retention, never a live reference.
3. **Compression** of records and payload blocks.
4. **Binary delta** between successive payloads of one executor, with periodic full payloads to
   bound reconstruction chains — only if measurement shows deduplication and compression are not
   enough.

The Engine never interprets program state: no JSON or field-level delta, no knowledge of an Agent's
`transcript`. Payloads stay opaque bytes.

## Retention (later)

Checkpoints speed up rebuilds; they are not retention and delete nothing. A retention horizon (no
restore before a point), archival of old segments, or both, must keep the `M0`, prefix, identity,
receipt and restore contracts, and coordinate with external artifacts: a state restorable within
the horizon may refer to Workspace artifacts, which must then still exist (restore does not undo
external effects). Designed after the encoding work, with the Workspace retention contract.
