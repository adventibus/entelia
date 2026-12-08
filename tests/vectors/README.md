# Test vectors

Normative data shared by every implementation and SDK. Changing a vector is a contract change and
needs review.

| Directory | Content | Specification |
|---|---|---|
| `encoding/cbor.json` | values of the program data model with their exact deterministic CBOR bytes | `docs/architecture.md` §3.7, `docs/spec/sdk.md` §2 |
| `encoding/invalid.json` | byte strings a conforming decoder rejects | same |
| `engine/values.json` | Engine values (payloads, names, identities, contexts, steps, records) with their exact bytes; two constructions of one context with equal bytes | `docs/spec/engine.md` §1.2–1.3, §6.1 |
| `runs/cem-run.json` | `entelia-formal` `c6e3dbb` `lean/Entelia/CEM/Run.lean`, transcribed as data | `docs/spec/verification.md` §3 |

**Encoding vectors** were generated with `cbor2` (`canonical=True`) and checked byte for byte
against an independent reference encoder written from RFC 8949 §4.2.1; the strict decoder of
`sdk.md` §2 accepts every valid vector and rejects every invalid one.

**Run vectors**: format and replay rule in `docs/spec/verification.md` §3. `cem-run.json` was
transcribed from the Lean definitions (each transition names its Lean step) and replayed by an
independent checker over free multisets: all 17 records, every view and every observation position
agree. Lean theorems quantified over arguments (for example `stale_P_refused`) are kept as
`checks` strings, not as invented concrete requests.
