# Decisions — Endpoint Resource Algebra

Status: **CANDIDATE — PHASE D, revision 4**. Part A: choices, with the designer's review of revision 3 applied. Part B: decisions still open. Part C: closed items. Part D: the main remaining work.

---

## Part A — Choices

| # | Choice | Status |
|---|---|---|
| A-1 | $\Sigma_{\mathrm{execution}} = (X, \mathrm{loc}, Q, C, A)$; pipes, order, Effect facts and liveness derived | designer: agreed |
| A-2 | $\Sigma' = \mathrm{NF}(\llbracket a \rrbracket \Sigma)$; normal form, acyclicity, uniqueness and root connectivity are conditions on $\Sigma'$ only; intermediate states are constrained only by each primitive's precondition. Revision 3's uniform inertness of co-located pairs is **removed** (it would have forbidden the first placement of an issued pair). Using a returned ref later in the same commit is excluded by ownership (commit locality, D1.2 §4.8), not by a special rule | designer: revised as directed |
| A-3 | creation order: place $e^-$, then $e^+$, then issue and place the root pair, then the first event | designer: agreed |
| A-4 | one event kind `Data(m, s, v)` | designer: agreed |
| A-5 | Handler receives and computes internally (`Handle`); Transition acts externally (`Step`) | designer: agreed |
| A-6 | handover reach $\mathrm{Conn}(x, y) :\iff x \mathrel{R} y \lor y \mathrel{R} x$; legality decided by the transfer judgement and the committed placement | designer: revised as directed (revision 3 restricted it to $x \mathrel{R} y$ without justification) |
| A-7 | $\rho$ never moves a placed root `EffectRef`; a root `EventRef` moves only by return to $\rho$; root connectivity is a condition on the commit result ($P_x \ne \varnothing \implies \rho \mathrel{R} x$), so returns may come in any order | designer: agreed, last-ref condition judged on the result |
| A-8 | `Kill` = forced return of every ref of $y$, no cascade | designer: agreed with this composition |
| A-9 | `Collect` discards still-queued events; data never decides survival | designer: agreed |
| A-10 | unknown, dead and unconnected targets all refuse `forbidden` | designer: agreed |
| A-11 | forced return is not blocked by `Delivery`; logical termination and physical termination of work are distinct (D1.6 Δ3) | designer: agreed with that distinction |
| A-12 | new pairs only with executor creation; fresh handover is a composition | designer: agreed |
| A-13 | refs owned by $\rho$ move only in the initial placement of the creation that issued them, or by `Kill`; no proposal moves them. A committed root connection is one existing before the commit, so the transient $\rho$–child pipe during creation is placed normally | fixes review problem 1 (revision 4's rule forbade creation's own step 3) |
| A-14 | `Kill` joins each pair it reunites immediately; the commit-locality claim is argued per source of co-location (issue, return, kill) | fixes review problem 2 (`Kill(A, B)` reunites at $A$, which could re-move the ref) |
| A-15 | $\mathrm{Handler}_s : \mathrm{View} \times \mathrm{Ref} \times \mathrm{Event} \to \mathrm{Context}$ | fixes review problem 3 (the receiving ref is not recoverable from the event) |
| A-16 | requester (provenance), creator ($\rho$) and authorization issuer (inside $A_x$) are distinct; derivation keeps issuer and attribution | fixes review problem 4 |

## Part B — Open decisions

### O-1 — Handler designation while already handling
The Handler is always runnable (D1.3 §2), and while in $\mathrm{handling}(s_h, s)$ it updates the context without changing the return state. Open: may it designate further handler work at that point?
| Option | Outcome |
|---|---|
| (a) no: further events only update the context; the current Transitions react to it | no stack; one level of handler work |
| (b) yes, nested: a stack of return states | arbitrary nesting; restoration is per level |
| (c) yes, replacing $s_h$ but keeping the original return state $s$ | no stack; the newest handler work wins |
The designer noted that a stack or nesting model is not yet shown to be necessary.

### O-2 — Result of a failed creation
Settled: the failed placement is cleaned up explicitly (the Engine force-returns $e^-$ from $y$ to $\rho$), and $\mathrm{NF}$ then joins $e$ and collects $y$ (D2 Part 2). Open:
- are $y$ and $e$ consumed (allocation history advanced) or is the whole commit refused with nothing allocated?
- what the requester receives — a failure reply only (it never owned $e^+$), or something else?

### O-3 — Connecting different non-root trees
If the forest conjecture holds (D1.2 Part III), operations never connect executors in different non-root trees; e.g. two executors created directly by $\rho$ can never communicate, and neither can their descendants. Pairs only with fresh executors stays settled; open is whether any operation should ever join two trees (it would need a rule beyond moving existing refs), or whether all cooperating executors must come from one tree.

### O-4 — Distinguishing normal and forced endings
Settled: ending is observed through the view; `Join` creates no event; information needed at the end is sent before returning. Open only **if** a requirement appears to tell completion, cancellation and `Kill` apart at the survivor; then an Engine-made notice would have to be added deliberately.

### O-5 — Re-use of a pair reunited by `Kill` in the same commit
**Case:** $e: A \to B$; $A$ commits `[Kill(A, B), Transfer(A, e⁻, C)]`.
| Option | Outcome |
|---|---|
| (a) `Kill` joins what it reunites (current) | the pair ends; the second operation is refused; commit locality holds for all operations |
| (b) allow re-use | $A$ reclaims $B$'s obligation and reroutes it to $C$ ($e: A \to C$) in one commit; commit locality needs an exception for the killer |
| (c) `Kill` must be the last operation of its commit | no join inside `Kill`; restricts composition instead |

## Part C — Closed

| Item | Closed by |
|---|---|
| rev 3 O-1 (observing the end) | view change; no Engine event (D1.3 §1) |
| rev 3 O-2 (Handler scheduling) | Handler always runnable, updates the context; Transition decides from it (D1.3 §2); nesting → O-1 |
| rev 3 O-3 (restoration) | structural restoration as safety; no termination requirement (D1.3 §4) |
| rev 3 O-4 (authorization at commit) | Provider runtime judgement $\Sigma \vdash_p$, valid for the commit; mechanism is implementation; cross-attribution moves per Provider contract (D1.5 Δ1) |
| rev 3 O-5 (root return) | root connectivity on the commit result (D2 §3.4) |
| rev 3 O-6 (orphans) | core provides `Kill`; selection is Bootstrap/Provider policy |
| rev 3 O-7 (creation failure) | explicit cleanup then `NF`; remainder → O-2 |
| rev 3 O-8 (shared services) | withdrawn: revision 3's conclusion was wrong. Moving existing refs lets one executor serve several requesters (T4.1). The forest is a structural conjecture only; its real consequence is O-3 |
| rev 2 D-1…D-6, rev 1 O-1…O-7 | closed in revisions 2 and 3 |

## Part D — Main remaining work

1. **Transfer algebra:** both-direction handover, the Provider judgement, return, and their contracts stated precisely enough to prove commit locality and the forest conjecture.
2. **Commit normalization:** separation of composition and normal form; termination and uniqueness of $\mathrm{NF}$ (D1.2 §4.7).
3. **Handler–Transition composition:** a pure Handler with external action and control-state restoration expressed through the Transition (D1.3 §4, O-1).
