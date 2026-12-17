# SEL: who may settle a subagent's unknown effect, and what a Model's call is

Status: **proposal, nothing is built.** Both are SEL's. Neither needs the SDK, the Engine or Formal to change.

## 1. A subagent's unknown effect

**The problem.** A subagent called a Tool and the outcome is unknown. Its parent tells the user. But only the channel the call was made through may ask about it or settle it, and the
subagent had that channel. After it has ended, only an operator can settle the effect. Knowing the `call_id` must not be enough: it is a name, not a permission.

**The proposal: a channel that can do only this.** An unknown effect can be *checked* ("may it be said?") and *settled* ("it happened"). The Tool hands out a new channel for named calls and named
rights, and that channel can do nothing else.

| Step | Who | What |
|---|---|---|
| 1 | the subagent, before it ends, if it has unknown effects | asks the Tool, through the channel it called with: `resolver {calls: [...], rights: [check, settle]}` |
| 2 | the Tool | refuses any call that was not made through that channel. Otherwise makes a new channel, records *this end: these calls, these rights*, and answers with the other end, in one commit |
| 3 | the subagent | gives that end to its parent with its answer, in one commit; then ends |
| 4 | the parent | keeps the end with the unknown effect. The user's decision goes through it: check, decide and commit, record, as for its own |
| 5 | the Tool | once all its calls are settled, the end may be closed |

| Requirement | How it holds |
|---|---|
| the original call is kept | nothing is called anew: `call_id` and the ledger's row stay as they are |
| who called is kept | the ledger's row names the channel of the call; the new record adds who may settle, it replaces nothing |
| works after the subagent has ended | the right is in the new channel |
| `call_id` is no permission | the Tool looks at the channel a request came through, then at its record |
| the parent gets no more of the Tool | any other operation through this channel is refused |
| checking and settling are apart | `rights` is written for each end. A monitor can be given `check` alone |
| a whole tree of agents | an end can be given on, or a narrower one asked for through it |

An effect with no such end (the Tool could not answer before the subagent was stopped) stays unknown and the operator settles it, as today. The subagent never waits for the Tool for ever: a Stop
ends the wait.

*Considered and not proposed:* the subagent gives back the channel it called with. It is less work, but it hands the parent every operation of that channel.

To build: one operation and one record in the Tool; one more question in `effects.serve` (the call's own channel, **or** an end with that right); one step in the Agent's ending. Tests: each
row above, with a crash after every commit, and a parent that tries another call, another operation, and to settle with `check` only.

## 2. A Model's effect class

**The problem.** Every Model is `read`: after a crash the request is simply sent again. That is true of a local model. An API may charge twice, and a backend that runs tools on its side may do things twice.

**The proposal.** The **driver** says what a repeated request is, because only it knows its service. There is no default: a driver that says nothing is refused when the package is loaded.

| The driver says | Class | After a crash |
|---|---|---|
| `repeat = "free"`: no effect but the answer, perhaps a cost | `read` | sent again |
| `repeat = "keyed"`: the service recognizes an idempotency key | `deduplicated` | sent again with the same key |
| `repeat = "never"`: it may act, for example with tools of its own | `nonrepeatable` | `uncertain`; the turn ends and says so |

- The class is fixed when the executor is made, from its target, and is in its state, so a changed driver does not change what was promised for calls in progress.
- An operator may make a target stricter (a paid API as `never`), never looser than the driver says.
- The scripted Model is `free` because its own driver says so. It says nothing about the others.
