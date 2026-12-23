# Scheduler specification

**Status:** approved (Phase 3, 2026-12-07). The contract between the Engine and a scheduling
policy, and the Milestone 1 default policy `fair`. Principle: policy–mechanism separation
(`architecture.md` §0.2). Engine: [`engine.md`](engine.md). Store: [`store.md`](store.md).

## 1. What scheduling is and is not

The formal specification fixes **which** executors may be started: `Executable_DEM`, the
executable executors without a right (E12.3, D12). It does not fix **which one is started first, or
when**. That choice is a physical policy:

| Fixed by the formal specification (Engine, never the Scheduler) | Policy (Scheduler) |
|---|---|
| `Executable`, `Executable_DEM` | the order in which executors are offered |
| the premises of acquire; issuing the right | which candidate an offered acquire gets |
| commit legality, realization, atomicity | delays (retry hints, backoff), idle offering of exposed executors |
| release, revoke, restore and their effects | fairness among executors; priorities in future policies |

**Safety is policy-independent.** Every candidate a Scheduler selects is acquired by the Engine's
normal acquire transition, with all its premises checked in the same atomic transaction. A
Scheduler cannot issue a right, change `Executable`, write the journal or touch logical state. So
whatever it selects, or if it selects nothing, every reachable state is a state of the formal
model.

**Progress depends on the policy.** E12.5's selection contract holds for every Scheduler (the
Engine offers only members of `Executable_DEM`). Opportunity fairness, latency and starvation
freedom are properties of a particular policy under its assumptions; §5 states them for `fair`.

## 2. The contract

```rust
/// Physical offer metadata of one executor. Outside the logical model and the journal.
pub struct OfferMeta {
    pub key: u64,                 // candidates are listed in ascending key
    pub not_before: Option<u64>,  // not listed before this time (ms)
    pub state: Vec<u8>,           // opaque to the Engine and the Store; the policy's own
}

/// What happened to an executor, as far as offering is concerned.
pub enum OfferEvent {
    Offerable { cause: OfferCause },  // entered Executable_DEM
    Acquired,                         // left it by acquire
    Touched,                          // another executor's commit changed its context
    InputPending,                     // an external input was submitted for it
    Exposure,                         // an alias names it, or none does any more; also when an
                                      // Engine opens the store, for the exposed ones acquired before
}
pub enum OfferCause { Created, BecameExecutable, Released { retry_after_ms: Option<u64> },
                      Revoked, LeaseExpired, Restored }

/// What a policy may know of the executor, as it is after the event.
pub struct OfferFacts {
    pub exposed: bool,
    pub pending_inputs: u32,      // the inputs offered at the current generation (engine.md §13);
                                  // counted only while exposed, else 0
    pub touched: bool,            // since its last acquire
    pub last_acquired: Option<u64>,
}

pub struct Candidate<'a> { pub executor: &'a Cre, pub meta: &'a OfferMeta }

pub trait Scheduler: Send + Sync {
    /// Update the metadata for an event. Pure: no I/O, no clock other than `now`.
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64);
    /// Choose one of the listed candidates (in ascending key, not_before passed), or none.
    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize>;
    /// How many candidates `select` needs to see; the Engine lists at most this many.
    fn page_size(&self) -> u32;
}
```

**Rules for every Scheduler:**

1. `on_event` and `select` are pure functions of their arguments. They run inside the Engine's
   transaction functions, which a Store may run more than once ([`store.md`](store.md) §3).
2. They change only `OfferMeta`. The Engine writes it with the transition that caused the event.
   `key` and `not_before` are stored like every integer of the Store, below `2^63`
   ([`store.md`](store.md) §2.1): the Engine clamps larger values to `2^63 − 1`, so no value of
   `key` or `not_before` can make a transition fail. (Clarified in implementation, increment 6.)
   A policy must still keep `state` small, return, and not panic.
3. `seq` is a counter the Engine provides, increasing across all events (Store meta `next_seq`), so
   a policy can order by arrival without a clock.
4. The Engine lists candidates with `Store::offer_candidates(now, page_size)`: executable, no right,
   `not_before` absent or passed, ascending `key`. Selection therefore never scans all executable
   executors; a policy expresses its order through `key` and everything that depends on time
   through `not_before`, worked out at the events that can change it.
5. The selected candidate is acquired by the Engine's acquire transition in the same transaction
   ([`engine.md`](engine.md) §3.1), premises re-checked.
6. If `select` returns none, or an index outside the listed candidates, the acquire returns none; the server's long-poll waits and tries again
   ([`engine.md`](engine.md) §15).

**Where the contract sits.** The trait and the types are in `entelia-engine`. The Engine calls it;
the Store stores `OfferMeta` without interpreting `state`. The server chooses the implementation
from configuration (`architecture.md` §6). No plugin loading: implementations are Rust types
compiled into the server.

## 3. The default policy `fair` (Milestone 1)

`fair` offers in order of arrival into `Executable_DEM`, each executor from the time `not_before`
on. How its last right ended decides that time:

| The last `Offerable` was | The executor is offered |
|---|---|
| `Released { None }`: its Worker had nothing more to do | if exposed, with no pending input and not touched since its last acquire: from `last_acquired + idle_offer_interval_ms` on; else at once |
| `Released { Some(h) }`: its Worker asked for a time, `0` to go on at once | from `now + min(h, max_retry_delay_ms)` on. Nothing but the next `Offerable` ends this: not an input, not a touch |
| `LeaseExpired`, `Revoked`, `Restored`: the right ended, the Worker said nothing | at once: committed work may be unfinished, and the Engine cannot know |
| `Created`, `BecameExecutable` | at once |

| Event | Effect on `OfferMeta` |
|---|---|
| `Offerable { … }` | `key := seq`; the time, by the table above |
| `Touched`, `InputPending`, `Exposure` | after `Released { None }` the time is worked out again; otherwise it stays |
| `Acquired` | none: the executor is held, and the next `Offerable` decides everything |

A time that has passed is dropped. `state` is `[1]` after `Released { None }` and empty otherwise. A
store of an earlier Engine has no such mark: there its idle exposed executors are offered once at once.

(Changed 2026-12-18. Before, the interval held for every exposed executor with nothing new, however
its right had ended, so work interrupted between two commits could wait for a whole interval.)

`select`: the first candidate. `page_size = 1`: the Store lists only executors whose time has
come, so an offered acquire reads a fixed number of rows whatever the number of exposed executors.

A time that comes makes no notice: a waiting acquire finds it at its next re-check
(`acquire.recheck_ms`). The inputs of an executor not held are never fewer than at its last event
(only a commit under a right takes one), and a restore gives every executor new metadata, so a time
is never later than the rule. An Engine that opens a store works the times of the exposed executors
out again, for its own `idle_offer_interval_ms`. Engines that run over one store at the same time
should have the same scheduler settings: a time is the one of the Engine that ran the event.

Exposed executors never declare `[]` (K4) and so are always executable; the interval keeps
Workers from spinning on them while keeping them offered at least every `idle_offer_interval_ms`. It
is for a release without a hint, so a Worker gives none only when the program says that there is nothing more to do
now (the standard model can; a raw program's return does not say it).
An executor whose Workers keep failing is paced by what ends the right: the hints of their releases,
or its lease.

**Configuration** (`[scheduler]` in the server configuration, `architecture.md` §6):

| Parameter | Default | Meaning |
|---|---|---|
| `policy` | `"fair"` | `"fair"`, or `"random"`: the test policy of §6, for running the system under another admissible policy; it gives no fairness and is not for production |
| `seed` | `0` | the seed of `random`; ignored by `fair` |
| `idle_offer_interval_ms` | `60000` | longest interval between offers of an idle exposed executor |
| `max_retry_delay_ms` | `300000` | bound on a release's `retry_after_ms` hint |

Defaults kept after the Phase 5 measurements ([`measurements/phase-5.md`](../measurements/phase-5.md)): an offered acquire costs the same whatever they are and however many executors exist; they bound waits, a deployment choice.

## 4. `retry_after_ms` is a hint

A Worker's release may carry `retry_after_ms` ([`api.md`](api.md) §3.3). The release transition is
D6 release whatever the hint: the right ends, `Executable` is unchanged, nothing is journaled. The
hint is passed to the Scheduler as `Released { retry_after_ms }`; a policy may follow it, bound it,
replace it with its own backoff, or ignore it. `fair` follows it up to `max_retry_delay_ms`, so a
hint can delay an executor but never exclude it indefinitely.

## 5. Properties of `fair`

- **Selection** (any policy): only members of `Executable_DEM` are acquired.
- **Eligible:** an executor of `Executable_DEM` whose `not_before` is absent or passed.
- **No busy loop on idle exposed executors:** without inputs or touches, an exposed executor that is
  released without a hint is acquired by offer at most once per `idle_offer_interval_ms`.
- **No wait for unfinished work:** an executor whose right ended by expiry, revoke or restore, or by
  a release with hint `0`, is eligible at once, exposed or not.
- **No starvation, under assumptions.** An eligible executor is acquired after finitely many
  acquires, **provided that** Workers whose classes include its own (or that name no classes) keep
  acquiring, their acquires succeed, the clock advances, and it stays eligible. Nothing is claimed
  without them: an executor of a class no Worker asks for waits for ever, and so does everything
  while the store refuses writes.

**Why.** `key` is fixed while an executor waits, except that a restore gives every executable
executor a new key in the order of the old ones ([`engine.md`](engine.md) §3.6), which keeps the
argument. An acquire takes the eligible executor of its classes with the least key. One acquired
before `X` gets a larger key when it returns, and new executors enter behind `X`. So the executors
ahead of `X` only become fewer, except for those whose `not_before` passes while `X` waits; each
of those has a key below `X`'s already, and there are finitely many. With the clock advancing, an
executor that is not eligible becomes so: a retry is at most `max_retry_delay_ms` away, an idle
interval at most `idle_offer_interval_ms`.

**Classes do not hide each other.** An acquire with classes lists through an index by class, so
eligible executors of one class do not stand before those of another. One acquire clears every
passed delay, of all classes; with 10,000 of them at once that acquire takes about
13 ms ([`measurements/engine-kernel.md`](../measurements/engine-kernel.md)).

These are E12.5's opportunity fairness for this policy, not guarantees of every policy; another
Scheduler may trade fairness for something else, and safety is unaffected.

## 6. Tests

| Test | What it shows |
|---|---|
| **Policy independence** | the differential and property suites ([`verification.md`](verification.md) §4–5) run with `fair` and with two test schedulers — `random` (uniform among 8 listed candidates, may return none) and `adversarial` (always the last of 16 listed, ignores hints, sets huge `not_before`) — and every transition's legality, every result and every safety property is identical in kind: only which executor is acquired differs |
| **Through the server** | the system tests ([`verification.md`](verification.md) §9) run once more with `policy = "random"` (CI; locally `ENTELIA_SCHEDULER=random:<seed>`): the same Core checks and the same history check pass under a different admissible policy, the witnesses unchanged. They check results, not pacing: `random` ignores release hints and the idle interval, so the tests of those (`fair` retry, `fair` idle) stay with `fair` |
| **No logical effect** | for the same sequence of named acquires, commits, releases with and without hints, and restores, the logical snapshots are equal whatever the policy |
| `fair` order | FIFO by entry into `Executable_DEM`; returns go to the back |
| `fair` starvation, small | with continuous acquires, an executor that stays offerable is acquired within the bound of §5 |
| `fair` starvation, at scale (`fair_starves_no_executor_at_scale`) | 10 000 executors, 100 of them exposed, new executors and new messages arriving continuously, 16 concurrent acquirers: the largest number of acquires any offerable executor waits stays below the number of offerable executors ahead of it at entry, plus `E`, plus the delays of hints and idle intervals; no executor waits unboundedly |
| `fair` by its rule (`entelia-store-sqlite/tests/eligibility.rs`) | the rule asked of every executor at every acquire (no retry delay running; and not exposed, or with an input, or touched, or its right not ended by a release without a hint, or idle for the interval) and `not_before` give the same eligible executors at every time and the same choice, in random histories with classes, inputs, exposure changes, restores and several Engines on one store; also 10,000 due at once, work that never stops, an input during a retry delay, unfinished work after an expiry, a revoke, a restore and a release with a hint, and a store written with another interval |
| `fair` retry | a hint delays the next offer by `min(h, max_retry_delay_ms)` and never longer |
| `fair` idle | an idle exposed executor is offered at most once per interval and at least once per interval while Workers ask |
| Lost notifications | with a Notifier that drops every notice, Workers still acquire within the long-poll recheck interval |
