# The SEL prototypes on the new SDK: code, evidence, limits

For the review of step 4 of [`engine-sdk-sel.md`](engine-sdk-sel.md). The interface is [`sdk-interface.md`](sdk-interface.md). The code is in
`look/` of the branch `feature/sdk-look` of `entelia-sel`; SEL's packages are not moved. It speaks SEL's present messages.

> **Done (2026-12-18).** SEL's packages are moved and `look/` is removed; this is the record of the prototypes.

## 1. The files

| File | Content |
|---|---|
| `keyed.py` | what all of them share: what we asked, what we owe, what a server may forget, channels that came back (`needs`) |
| `registry.py` | the Registry, with forwarding, migration, stop |
| `tool.py` | the Tool: the four effect classes, the ledger, resolution |
| `agent.py` | the Agent: turns, approvals, parallel tools, subagents, stop and close, unknown effects |
| `model.py` | the Model, a Tool of class `read` |
| `projection.py` | which new field is which of Formal's records, for SEL's contract checkers; the checkers are unchanged |
| `test_look.py`, `test_rules.py` | in process: the scenarios and N01 to N10 |
| `test_projection.py` | faults put into the new states, which the checkers must find through the projection |
| `bench_turns.py` | the same conversations with today's packages and with the prototypes |
| `test_real.py`, `test_model.py` | real Engine, Workers as processes, real ledger; one run with a real model |

## 2. What each criterion was checked with

| | Test | Result |
|---|---|---|
| N01, N02 | three requests beside a `Stop`, all 24 orders, a crash after every commit | pass |
| N03 | stop with a forward and a member open; a member that moves; a crash after every commit | pass |
| N04 | the same calls again, also after their release | never run twice |
| N05 | an answer over its bound, asked twice | stored = sent |
| N06 | crash before the reservation, after it, after the call (in process); SIGKILL at the same points (real); the limit of unresolved effects; resolution | pass |
| §4.4 | the right ends between reservation and call, twelve cases | §3 |
| N07, N08 | stop or close after **every** commit of three conversations, then a new turn; results of an old turn | pass |
| N09 | channels with something owed are kept; the scan of the state finds nothing that `needs` forgot, in every test | pass |
| N10 | 60 turns: no executor, channel or record is left over; only the transcript grows | pass |
| N11 | two Workers for everything, 12 SIGKILLs per run, six runs; every fourth commit answer lost | no effect made twice; each one cut off was made or told as unknown |
| N12 | every journal above | SEL's contract checkers and the oracle accept it |
| each effect | by its `call_id` (real Engine, real ledger): intent committed, that call reserved, made at most once by the process that reserved it, and recorded as what happened | pass |
| what the user is told | every effect asked for is made or named as unknown, no other is made, every unknown one is told; only what is in a message that was sent counts as told | pass |
| projection | 24 faults, such as a lost duty, a changed answer, a removed intent; and no field of a state is left out silently | all found |
| real model | gpt-oss-20b: reads a file, remembers it, files a report once, uses a subagent | pass; the key is in no state, journal or log |

## 3. A call whose right has ended

1 the old Worker reserves; 2 its right ends; 3 a new Worker answers `uncertain`; 4 the old one goes on. Did the call still start?

| Right ended by | old Worker was before its last check | after it |
|---|---|---|
| lease expiry | no | **yes** |
| revoke | **yes or no**: it depends on whether the Worker has heard of it | **yes** |
| restore | **yes or no**, the same | **yes** |

So nothing on our side excludes a late call. What does hold, in all twelve cases: the call is made at most once, the user is told that it is unknown, the
same call is refused, and nobody can record `not_happened` while it may still happen.

**What is guaranteed, and under which hypothesis**

| | Needs | Holds for the prototype |
|---|---|---|
| same-commit duties, stored = sent, intent before effect, no intent removed | the program and the Engine | yes |
| at most one call for each reservation | the ledger | yes, while every Worker uses the same ledger |
| no call after the right has ended (`H_NR`) | the Worker, at every moment | **no.** Only likely. No full Tool conformance is claimed for external effects |
| the other system runs a repeated request once | its own idempotency | only where it offers it; it does not stop a late first request |

## 4. Defects these tests found

| Where | Defect | State |
|---|---|---|
| Agent draft | an approval did not say what it was for | fixed |
| Agent draft | a subagent told to close before it had its environment never ended | fixed |
| Agent draft | a stop read in the same commit as the Model's last answer broke the turn's contract: the stop is now committed first | fixed |
| Agent draft | a subagent could not use its files, and its unknown effects reached the Model but not the user | fixed |
| Tool draft | after a restore the ledger was not told `uncertain`, so the effect could not be resolved | fixed |
| **SEL today** (`effects.py`) | the late end of an old Worker's call hid a later right's `uncertain`: the effect could never be resolved | fixed on this branch only; `feature/external-effects` still has it |
| SDK | a state function named `run` silently replaced the SDK's own method | refused when the class is made |
| SEL today (`runtime.py`) | asked the Worker's client for a commit's outcome, which a program's process does not have | uses `current().outcome`, which answers only about the activation's own right |
| Agent draft | an answer too large to send lost its list of unknown effects, and they counted as told | fixed |
| SEL's checkers | did not find a Registry change that no accepted request asked for, nor another package's Tool with an empty record | fixed on this branch, with mutations |
| SDK | after a lost answer about inputs it went on without knowing which were taken | the activation ends |
| SDK | `ctx.enter` of the present control state, with nothing done, was offered again without end | a plain return |
| SDK | type checkers did not know the constructors of `State` and `Message` | fixed; the prototypes pass `mypy` |
| Engine, SDK | an exposed executor whose work was cut off, or went on in another control state, waited up to the idle interval (60 s) with no new input | offered at once; the interval is only for a release that says there is nothing to do |
| SDK | `@on_refusal` was called for a `TooLarge` of the program's own code, and for a refusal after an attempt that may still be applied | only for the executor's own commit, and only if nothing of it can be applied |
| Agent draft | it could end with unknown effects it had not told, and always ended with the right to settle them lost | it ends only once every one is told and the right given |
| Agent draft | a decision the ledger refused was sent again without end | dropped if the operator has settled it; else it can be decided again |

## 5. Cost and size

One turn after the start, in process. *Activations / commits*; the new SDK makes an empty commit when an executor has nothing left to do.

| Turn | the Agent | all executors |
|---|---|---|
| plain answer | 4 / 4 | 6 / 6 |
| two tools | 8 / 9 | 14 / 20 |
| one subagent that writes a file | 11 / 11 | 52 / 60 |

**Against today's packages.** The same conversations (`bench_turns.py`), scripted Model, real Engine (new, release build), one Worker with 8 slots, store in
memory, 16 CPUs, median of 3 rounds, old and new in turn. 8 conversations of 10 turns at once. *Today → prototype.* The prototypes do less (§6), so part of the
gain is not the SDK's.

| | turn p50 ms | turn p95 ms | commits/s | commit p50 ms | Worker CPU ms/turn | KiB sent/turn | KiB received/turn |
|---|---|---|---|---|---|---|---|
| plain answer, threads | 347 → 97 | 433 → 132 | 193 → 465 | 15.6 → 4.5 | 47 → 15 | 48 → 36 | 37 → 29 |
| two tools, threads | 1667 → 405 | 2360 → 499 | 118 → 450 | 11.2 → 3.4 | 216 → 57 | 193 → 163 | 140 → 141 |
| subagent, threads | 3136 → 953 | 3736 → 1061 | 175 → 534 | 15.0 → 4.3 | 408 → 130 | 337 → 299 | 245 → 263 |
| plain answer, processes | 90 → 78 | 103 → 112 | 762 → 579 | 1.7 → 3.0 | 59 → 19 | 48 → 36 | 37 → 29 |
| two tools, processes | 309 → 240 | 424 → 278 | 582 → 718 | 1.2 → 2.7 | 251 → 66 | 190 → 162 | 130 → 140 |
| subagent, processes | 679 → 683 | 800 → 762 | 802 → 763 | 1.5 → 2.7 | 500 → 158 | 335 → 297 | 244 → 266 |

- **With processes a commit takes longer.** Most of it is waiting: with one conversation it is 0.5 → 0.7 ms, and the turn 52 → 18 ms (plain) and 242 → 60 ms
  (two tools). Where the waiting is, in the Worker's one parent process or in the Engine, was not measured.
- **The Engine's CPU** for a turn is up to 12 % higher with 8 conversations and 27 to 47 % higher with one or two. Not explained yet.
- With the old Engine the picture is the same.
- These runs were made before the last Engine change (the Scheduler's count of inputs), which makes a commit cheaper for both.

Lines of code without comments and text. **Not the same features** (§6), so the final numbers will be higher.

| | Today | Prototype |
|---|---|---|
| shared calls | 194 (`fragments.py`) | 143 |
| Registry | 343 | 250 |
| Tool | 289 | 184 |
| Agent | 1,175 | 409 |

## 6. What is missing or limited

- **Agent**: MCP and skill discovery, archive and compaction, credentials and consent, plans, `on_stop`. `harness.py` is a stand-in for the prompt.
- **Subagents**: an unknown effect whose Tool refuses a resolver can be settled only by an operator. Otherwise the parent, or whoever closed the Agent, has
  the right to settle it ([`sel-effects-next.md`](sel-effects-next.md) §1).
- **Model**: streaming; always of class `read`, which is not true of every backend (approved, built with the Model package: the same, §2). **All**: declared changes as `check(before, after)`.
- The services beside the prototypes (files, person, provider) are small stand-ins.
- Not run here: more than one Engine, Postgres, hours of load.

## 7. Choices made here

1. Subagents still come from the provider, where an operator's policy limits what may be made.
2. Requests stay `dict`s inside `Call`; typed messages for each operation can follow, one service at a time.
3. States change freely, with no reading of old ones: the formats are unreleased.
