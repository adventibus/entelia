# SEL: who may settle a subagent's unknown effect, and what a Model's call is

Status: **both approved (2026-12-17).** §1 is built in the prototypes (`feature/sdk-look`: `tool.py`, `agent.py`); §2 is built when the Model package moves. Both are SEL's. Neither needs the SDK,
the Engine or Formal to change, and neither adds an idea of effects to them.

## 1. A subagent's unknown effect

**The problem.** A subagent called a Tool and the outcome is unknown. Its parent tells the user. But only the channel the call was made through may ask about it or settle it, and the
subagent had that channel. After it has ended, only an operator can settle the effect. Knowing the `call_id` must not be enough: it is a name, not a permission.

**The answer: a channel that can do only this.** An unknown effect can be *checked* ("may it be said?") and *settled* ("it happened"). The Tool hands out a new channel for named calls and named
rights, and that channel can do nothing else.

| Step | Who | What |
|---|---|---|
| 1 | the subagent, before it ends, if it has unknown effects | asks the Tool, through the channel it called with: `resolver {calls: [...], rights: [check, settle]}` |
| 2 | the Tool | refuses any call that was not made through that channel. Otherwise makes a new channel, records *this end: these calls, these rights*, and answers with the other end, in one commit |
| 3 | the subagent | gives that end to its parent with its answer, in one commit; then ends |
| 4 | the parent | keeps the end with the unknown effect. The user's decision goes through it: check, decide and commit, record, as for its own |
| 5 | the Tool | once all its calls are settled, gives its own end back; the holder closes the channel |

| Requirement | How it holds |
|---|---|
| the original call is kept | nothing is called anew: `call_id` and the ledger's row stay as they are |
| who called is kept | the ledger's row names the channel of the call; the new record adds who may settle, it replaces nothing |
| works after the subagent has ended | the right is in the new channel |
| `call_id` is no permission | the Tool looks at the channel a request came through, then at its record |
| the parent gets no more of the Tool | any other operation through this channel is refused |
| checking and settling are apart | `rights` is written for each end. A monitor can be given `check` alone |
| a whole tree of agents | an end can be given on, or a narrower one asked for through it |

**An Agent does not end with something untold.** The same holds for every Agent that ends, a subagent or not: its last answer names each unknown effect and gives the channel to settle it. What
does not fit in that answer is counted (`more: n`), and the Agent stays until it has been asked for the rest (`unresolved`) and has given it. Only if nobody has the other end any more does it end with something
untold; it logs which, and the operator has them in the ledger.

| Condition of the review | How it holds |
|---|---|
| only `check` and `settle` through it | any other operation: `not_permitted` |
| nothing about a call it was not given | `unknown_call`, the answer for a call that never was |
| giving on never widens | a resolver asked for through a resolver gets a subset of its calls and of its rights |
| made as a whole | the channel, its record and the answer that gives it are one commit; a crash after every commit is tested |
| no needless channels | the same call again gets the same answer; calls and rights already given through this channel are refused (`already_given`); at most 256 live ones; a used-up one goes back |

An effect whose Tool refuses a resolver stays unknown and the operator settles it. The Agent waits for the Tool's answer, as it waits for every call it has made, also after a Stop: ending without it would lose
the right.

*Considered and not chosen:* the subagent gives back the channel it called with. It is less work, but it hands the parent every operation of that channel.

## 2. A Model's effect class

**The problem.** Every Model is `read`: after a crash the request is simply sent again. That is true of a local model. An API may charge twice, and a backend that runs tools on its side may do things twice.

**The contract.** The **driver** says what a repeated request is, because only it knows its service, in the words SEL already has for Tools. There is no default: a driver that says nothing is
refused when the package is loaded.

| The driver says | It promises | After a crash |
|---|---|---|
| `read` | repeating the request is allowed by the service's contract: no effect but the answer. It may cost again, and the answer may be another | sent again |
| `idempotent` | repeating it leaves the same effect outside as once | sent again |
| `deduplicated` | the **service** makes the effect of equal requests once | sent again with the same key, while the service keeps it; then as `nonrepeatable` |
| `nonrepeatable` | nothing: it may act, for example with tools of its own | `uncertain`; the turn ends and says so |

- A service that accepts an idempotency key is not `deduplicated` by that alone. The driver has to state: **how long** the key is kept (`dedup_ttl_ms`), **what makes two requests equal** (the key alone, or the
  key and the body, and what a different body with the same key gets), and **what a failed answer means** (whether a 5xx or a timeout may have had the effect, and whether asking again returns the first
  result or runs it again). One of them missing: `nonrepeatable`.
- The class is fixed when the executor is made, from its target, and is in its state. Another Worker, or a newer version of the driver, never loosens what was promised for calls in progress: a driver that
  now says something weaker applies to it, one that says something stronger does not.
- An operator may make a target stricter, never looser than the driver says.
- The scripted Model is `read` because its own driver says so. It says nothing about the others.
