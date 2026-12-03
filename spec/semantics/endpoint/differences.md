# Semantic Differences from Baseline `c0bed1e`

Status: **CANDIDATE — PHASE D, revision 4**. Three categories are kept strictly apart. A row in A states a *candidate correspondence* that Phase R must prove; it is not claimed as proven. Nothing in A is claimed for any row of B or C.

---

## A. Representational simplifications (candidate correspondences)

| Baseline | Revision 3 | Candidate correspondence |
|---|---|---|
| $I = X \times \mathbb{N}$, $\mathrm{owner}(i)$ | $E = X \times \mathbb{N}$, $\mathrm{req}(e)$ | identity map; renamed because it never meant the current owner |
| `Open(l, obs)` | both refs of $e$ in $\mathrm{dom}(\mathrm{loc})$ at different executors | open ↔ placed (no `obs`, B-6) |
| `Pending` / `Ready` / `Finished` | ref absent, events of $e$ queued / handled | `Finished` ↔ allocated, no ref, no queued event; `Pending`/`Ready` have no counterpart (B-5) |
| `MsgEv`, `ObsEv`, `CompEv` | `Data` events in the queue of the receiving ref | payloads correspond; there is no completion event (B-5; ending is observed through the view) |
| `RealizeOpen` | `Create` (D2 Part 2) | same reply; intermediate states not observable |
| `Settle`, `Cancel` | `[Send, Return]`, `Return` | same post-state for the requester's data under B-5 |
| `Delivery : I ⇀ DispatchState` | `Delivery : E ⇀ DispatchState` | same carrier, aligned with `EventRef` ownership |

## B. Intentional semantic changes (observable)

| # | Change | Baseline | Revision 3 |
|---|---|---|---|
| B-1 | **Pairs only with fresh executors** | `Call(Existing(y))` opened an interaction with any authorized live $y$ | no operation issues a pair to an existing executor; existing pipes are reused with `Send`; new adjacencies only by moving existing refs — which still allows one executor to serve several requesters (shared service) |
| B-2 | **Handover reach** | Forward to any live executor | only along an existing pipe, in either direction ($\mathrm{Conn}$); unknown, dead and unconnected targets refuse identically; executors in different non-root trees cannot be connected (`O-3`) |
| B-3 | **Existence** | liveness by support from requesters | an executor lives while it owns a ref; it ends only by returning all of them (root `EventRef` included, in any order within the commit) or by `Kill`; no cascade; which executors to kill is policy |
| B-4 | **Order** | none | $\prec = R^+$ over current pipes; committed results must have acyclic $R$ and unique pipes (a theorem to prove for every result except a handover to $\rho$, which they refuse; T6) |
| B-5 | **No result object** | `Settle(i, r)` with an outcome, `Reflect`, `Consume` | no outcome kind in the Engine; the last datum is an ordinary event; `Join` leaves queues untouched; ending is observed as a ref leaving the view |
| B-6 | **No stored observation** | `obs` in `View` | events only |
| B-7 | **No admission** | `Queued` → `Held` | ownership registered atomically |
| B-8 | **Handler / Transition split** | Handler could propose effects (`R_h`) | the Handler only updates the context and designates a control state; only the Transition requests operations; the Handler is always runnable; handler-designated work must return to the original control state (safety), with no termination requirement |
| B-9 | **Per-ref FIFO** | one queue order per execution | FIFO per ref; refs independent |
| B-10 | **Data across a move** | — | events stay with the owner at delivery time |
| B-11 | **Bidirectional contract** | `in` request, `out` result | `in` governs everything to the performer (signals included), `out` everything back |
| B-12 | **Authorization** | grants and ceilings checked by the Engine | Provider runtime judgements ($\mathrm{Authorize}_p$, $\Sigma \vdash_p \mathrm{Transfer}$), valid for the commit; `call` grant removed |
| B-13 | **Sessions** | bound to an execution | $\subseteq \mathrm{ActorId}$; ingress only through Auth-bound executors attributed to the actor |
| B-14 | **Kill** | killed subtree cancelled | only the killed executor ends; counterparts lose the refs and keep their queues |
| B-15 | **Collection discards queues** | — | events still queued at a collected executor are discarded |

## C. New expressive capabilities

| # | Capability | Enabled by |
|---|---|---|
| C-1 | data both ways through one pipe; multi-turn exchanges | `Send` on either ref |
| C-2 | handing over the requesting side | `Transfer` of $e^+$ |
| C-3 | tail calls and refresh (hand the obligation to a fresh copy and exit) | `[Create, Transfer, Return, Return]` in one commit |
| C-4 | root signals to every live executor | root connection + `Send` |
| C-5 | any number of concurrent user interactions without routing state | Auth-bound creations with inherited attribution |
| C-6 | long-running executors without a pending request | life on the root connection |

## D. Guarantees that must not be claimed as preserved without Phase R work

- anything about calling existing executors, the `call` grant, or Forward to arbitrary targets (B-1, B-2);
- settlement outcomes (`Ok`/`Failed`/`Cancelled`/`Rejected`) and their finality (B-5);
- liveness, collection and cascading cancellation (B-3, B-14, B-15);
- event order across refs of one executor (B-9);
- Handler-proposed effects (B-8).
