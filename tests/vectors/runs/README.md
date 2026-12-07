# Run vectors

Formal concrete runs transcribed as data. The format, the replay rule and the list of vectors are
in `docs/spec/verification.md` §3; this file records only what a driver needs to read a vector.

| Field | Content |
|---|---|
| `source` | `repository`, `commit`, `file` of the Lean run |
| `description` | what the run exercises |
| `messages` | message key → Lean term; a message's bytes are the UTF-8 of its key |
| `m0` | `executors: [{cre, data}]`, `channels: [{name, plus: {owner, payload}, minus: {owner, payload}}]` |
| `transitions` | in run order: `op` (`acquire`, `commit`, `release`, `revoke`, `restore`), its arguments, `expect`, and `lean` (the Lean step it transcribes) |

**Payloads** (data, channel payloads, incoming payloads in views) are written `[[key, count], …]`,
sorted by message bytes, counts positive. The API form ([`api.md`](../../../docs/spec/api.md) §2)
is `[{msg: base64(UTF-8(key)), count}]`; a driver converts between them. Names, identities,
endpoints, views and steps have the API shape.

**Rights and workers.** Rights are issued `0, 1, 2, …`, so a vector's `right` is the Engine's.
`worker` is the decimal string of the Lean worker number.

**`checks`.** Lean theorems quantified over arguments are kept as strings, not as invented
requests.
