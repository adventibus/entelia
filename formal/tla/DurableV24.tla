----------------------------- MODULE DurableV24 -----------------------------
(* T5 (formal/execution/core.md §7, §13): store-backed, concurrent execution of the agent  *)
(* of AbstractV24 refines its atomic semantics.                                 *)
(*                                                                              *)
(* Store: the committed agent state (ss, sst, slife, srev, sinbox, shandled),  *)
(* a view version sver bumped by every change of what the transition sees, the *)
(* evaluation memo, and the outbox of committed native intents not yet         *)
(* acknowledged by the provider.                                                *)
(* Engine workers W evaluate t or h on a snapshot under a lease with an epoch, *)
(* and commit by compare-and-swap on (lease, epoch, view version): a stale     *)
(* worker - after a crash, a lease expiry, or a concurrent commit - aborts.    *)
(* A transition's requests enter the outbox in the same commit (transactional  *)
(* outbox). The provider dispatches each intent id at most once (idempotent by *)
(* id); its acknowledgement may be lost, so dispatch may be retried. A         *)
(* physical worker that finished reports its end by its request id; a report   *)
(* is committed only while its interaction is live (idempotent, and fenced     *)
(* after KILL). Message arrivals do not change the view, so they never         *)
(* invalidate a transition's evaluation (the transition does not read the      *)
(* queue).                                                                      *)
(*                                                                              *)
(* Assumptions (liveness only): finitely many crashes and lease expiries       *)
(* (MaxCrash, MaxExpire); weak fairness of engine workers, the provider and    *)
(* physical workers. The engine alternates the transition and the handler      *)
(* (`turn`) when both can run, so neither starves the other even when messages  *)
(* arrive for ever (Unbounded).                                                 *)
EXTENDS Naturals, FiniteSets

CONSTANTS MaxN, MaxMsg, CanKill, Unbounded, W, MaxCrash, MaxExpire

VARIABLES ss, sst, slife, srev, sinbox, shandled, sver, memo, outbox, exec, done,
          lease, epoch, w, crashes, expiries, turn

store == <<ss, sst, slife, srev, sinbox, shandled, sver, memo, outbox>>
phys == <<exec, done>>
leases == <<lease, epoch, expiries>>
vars == <<store, phys, leases, w, crashes, turn>>

K == 0..MaxN-1
Open(x) == {k \in K : x[k] \in {"live", "comp", "ready"}}
View == <<ss, sst, slife>>
NoView == <<MaxN + 1, [k \in K |-> "none"], "none">>
Idle == [pc |-> "idle", ep |-> 0, ver |-> 0, s |-> 0, st |-> [k \in K |-> "none"], life |-> "none"]

(* what the transition proposes on a view (the program of AbstractV24) *)
Proposal(s, st, life) ==
  IF life = "active" /\ s < MaxN /\ st[s] = "none" THEN "request"
  ELSE IF life \in {"active", "ending"} /\ s < MaxN /\ st[s] = "ready" THEN "consume"
  ELSE IF life = "active" /\ s = MaxN THEN "end"
  ELSE "rest"

TypeOK ==
  /\ ss \in 0..MaxN /\ sst \in [K -> {"none", "live", "comp", "ready", "fin"}]
  /\ slife \in {"active", "ending", "ended"} /\ srev \in Nat /\ sinbox \in Nat /\ shandled \in Nat
  /\ outbox \subseteq K /\ exec \in [K -> Nat] /\ done \subseteq K
  /\ lease \in W \cup {"none"} /\ w \in [W -> [pc : {"idle", "t", "h"}, ep : Nat, ver : Nat, s : 0..MaxN,
                                                st : [K -> {"none", "live", "comp", "ready", "fin"}],
                                                life : {"active", "ending", "ended", "none"}]]

Init == /\ ss = 0 /\ sst = [k \in K |-> "none"] /\ slife = "active" /\ srev = 0 /\ sinbox = 0 /\ shandled = 0
        /\ sver = 0 /\ memo = NoView /\ outbox = {} /\ exec = [k \in K |-> 0] /\ done = {}
        /\ lease = "none" /\ epoch = 0 /\ expiries = 0 /\ w = [i \in W |-> Idle] /\ crashes = 0 /\ turn = "t"

Holds(i) == lease = i /\ epoch = w[i].ep
CanT == slife \in {"active", "ending"} /\ memo # View
CanH == slife = "active" /\ sinbox > 0
Fresh(i) == Holds(i) /\ sver = w[i].ver

(* engine workers *)
Acquire(i) == lease = "none" /\ w[i].pc = "idle"
              /\ lease' = i /\ epoch' = epoch + 1 /\ w' = [w EXCEPT ![i].ep = epoch + 1]
              /\ UNCHANGED <<store, phys, expiries, crashes, turn>>
Expire == lease # "none" /\ expiries < MaxExpire /\ lease' = "none" /\ expiries' = expiries + 1
          /\ UNCHANGED <<store, phys, epoch, w, crashes, turn>>
Crash(i) == crashes < MaxCrash /\ crashes' = crashes + 1 /\ w' = [w EXCEPT ![i] = Idle]
            /\ lease' = (IF lease = i THEN "none" ELSE lease)
            /\ UNCHANGED <<store, phys, epoch, expiries, turn>>

BeginT(i) == Holds(i) /\ w[i].pc = "idle" /\ CanT /\ (turn = "t" \/ ~CanH)
             /\ w' = [w EXCEPT ![i] = [pc |-> "t", ep |-> w[i].ep, ver |-> sver, s |-> ss, st |-> sst, life |-> slife]]
             /\ UNCHANGED <<store, phys, leases, crashes, turn>>
CommitT(i) == /\ w[i].pc = "t" /\ Fresh(i)
              /\ LET p == Proposal(w[i].s, w[i].st, w[i].life) IN
                 CASE p = "request" -> /\ sst' = [sst EXCEPT ![ss] = "live"] /\ outbox' = outbox \cup {ss}
                                       /\ srev' = srev + 1 /\ sver' = sver + 1 /\ UNCHANGED <<ss, slife, memo>>
                   [] p = "consume" -> /\ sst' = [sst EXCEPT ![ss] = "fin"] /\ ss' = ss + 1
                                       /\ srev' = srev + 1 /\ sver' = sver + 1 /\ UNCHANGED <<slife, outbox, memo>>
                   [] p = "end"     -> /\ slife' = "ending" /\ srev' = srev + 1 /\ sver' = sver + 1
                                       /\ UNCHANGED <<ss, sst, outbox, memo>>
                   [] OTHER         -> /\ memo' = View /\ UNCHANGED <<ss, sst, slife, srev, sver, outbox>>
              /\ w' = [w EXCEPT ![i].pc = "idle"] /\ turn' = "h"
              /\ UNCHANGED <<sinbox, shandled, phys, leases, crashes>>
BeginH(i) == Holds(i) /\ w[i].pc = "idle" /\ CanH /\ (turn = "h" \/ ~CanT)
             /\ w' = [w EXCEPT ![i] = [pc |-> "h", ep |-> w[i].ep, ver |-> sver, s |-> ss, st |-> sst, life |-> slife]]
             /\ UNCHANGED <<store, phys, leases, crashes, turn>>
CommitH(i) == /\ w[i].pc = "h" /\ Fresh(i)
              /\ sinbox' = sinbox - 1 /\ shandled' = (IF Unbounded THEN shandled ELSE shandled + 1)
              /\ w' = [w EXCEPT ![i].pc = "idle"] /\ turn' = "t"
              /\ UNCHANGED <<ss, sst, slife, srev, sver, memo, outbox, phys, leases, crashes>>
Abort(i) == w[i].pc # "idle" /\ ~Fresh(i) /\ w' = [w EXCEPT ![i].pc = "idle"]
            /\ UNCHANGED <<store, phys, leases, crashes, turn>>

(* the provider and the physical workers *)
Dispatch(k) == k \in outbox /\ sst[k] = "live" /\ exec[k] = 0 /\ exec' = [exec EXCEPT ![k] = exec[k] + 1]
               /\ UNCHANGED <<store, done, leases, w, crashes, turn>>
Ack(k) == k \in outbox /\ exec[k] > 0 /\ outbox' = outbox \ {k}
          /\ UNCHANGED <<ss, sst, slife, srev, sinbox, shandled, sver, memo, phys, leases, w, crashes, turn>>
WorkerEnd(k) == exec[k] > 0 /\ k \notin done /\ done' = done \cup {k}
                /\ UNCHANGED <<store, exec, leases, w, crashes, turn>>
Report(k) == k \in done /\ sst[k] = "live" /\ sst' = [sst EXCEPT ![k] = "comp"] /\ sver' = sver + 1
             /\ UNCHANGED <<ss, slife, srev, sinbox, shandled, memo, outbox, phys, leases, w, crashes, turn>>

(* the engine's protocol rules, each one store transaction *)
Reflect(k) == slife # "ended" /\ sst[k] = "comp" /\ sst' = [sst EXCEPT ![k] = "ready"] /\ sver' = sver + 1
              /\ UNCHANGED <<ss, slife, srev, sinbox, shandled, memo, outbox, phys, leases, w, crashes, turn>>
Finish == slife = "ending" /\ Open(sst) = {} /\ slife' = "ended" /\ sinbox' = 0 /\ sver' = sver + 1
          /\ UNCHANGED <<ss, sst, srev, shandled, memo, outbox, phys, leases, w, crashes, turn>>
Kill == CanKill /\ slife # "ended" /\ slife' = "ended"
        /\ sst' = [k \in K |-> IF sst[k] = "none" THEN "none" ELSE "fin"] /\ sinbox' = 0 /\ sver' = sver + 1
        /\ UNCHANGED <<ss, srev, shandled, memo, outbox, phys, leases, w, crashes, turn>>
Arrive == slife # "ended" /\ (IF Unbounded THEN sinbox = 0 ELSE sinbox + shandled < MaxMsg) /\ sinbox' = sinbox + 1
          /\ UNCHANGED <<ss, sst, slife, srev, shandled, sver, memo, outbox, phys, leases, w, crashes, turn>>

Internal == \/ \E i \in W : Acquire(i) \/ BeginT(i) \/ CommitT(i) \/ BeginH(i) \/ CommitH(i) \/ Abort(i)
            \/ \E k \in K : Dispatch(k) \/ Ack(k) \/ WorkerEnd(k) \/ Report(k) \/ Reflect(k)
            \/ Finish
\* nothing is left to do: a terminal state, not a deadlock
Done == ~ENABLED Internal /\ UNCHANGED vars

Next == \/ Internal
        \/ \E i \in W : Crash(i)
        \/ Expire \/ Kill \/ Arrive
        \/ Done

Fairness == /\ \A i \in W : /\ WF_vars(Acquire(i)) /\ WF_vars(BeginT(i)) /\ WF_vars(CommitT(i))
                            /\ WF_vars(BeginH(i)) /\ WF_vars(CommitH(i)) /\ WF_vars(Abort(i))
            /\ \A k \in K : /\ WF_vars(Dispatch(k)) /\ WF_vars(Ack(k)) /\ WF_vars(WorkerEnd(k))
                            /\ WF_vars(Report(k)) /\ WF_vars(Reflect(k))
            /\ WF_vars(Finish)

Spec == Init /\ [][Next]_vars /\ Fairness

----------------------------------------------------------------------------
(* T5: every durable step is one atomic step of AbstractV24, or a stutter.     *)
A == INSTANCE AbstractV24 WITH s <- ss, st <- sst, life <- slife, rev <- srev, inbox <- sinbox,
                                handled <- shandled
Refines == A!ASpec

(* Safety *)
\* the view version implements the compare-and-swap on the view of the Lean model (`CCommit`): a fresh snapshot shows
\* exactly the current view
SnapshotMatches == \A i \in W : (w[i].pc # "idle" /\ Fresh(i)) => (w[i].s = ss /\ w[i].st = sst /\ w[i].life = slife)
\* physical dispatch only of a committed intent (PhysicalDispatch => CommittedIntent)
DispatchCommitted == \A k \in K : exec[k] > 0 => sst[k] # "none"
\* every intent in the outbox was committed
OutboxCommitted == \A k \in outbox : sst[k] # "none"
\* each intent is executed at most once, however often dispatch is retried
AtMostOnce == \A k \in K : exec[k] <= 1
\* after the end, nothing is open and nothing reopens (late reports are fenced)
EndedClosed == slife = "ended" => Open(sst) = {}
FencedAfterEnd == [][slife = "ended" => (sst' = sst /\ slife' = slife /\ srev' = srev)]_vars

(* T7, conditional progress (under Fairness, finitely many crashes and expiries) *)
\* every committed intent is executed, unless the agent ended first
RequestsExecuted == \A k \in K : (k \in outbox /\ sst[k] = "live") ~> (exec[k] > 0 \/ slife = "ended")
\* every completion is reflected (or the agent ended)
Reflected == \A k \in K : (sst[k] = "comp") ~> (sst[k] \in {"ready", "fin"} \/ slife = "ended")
\* every business message is handled, or dropped by the end
EventsHandled == (sinbox > 0) ~> (sinbox = 0)
\* the agent runs its program to the end
Completes == <>(slife = "ended")

(* Reach predicates: the interesting situations happen *)
StaleAborted == \E i \in W : w[i].pc # "idle" /\ ~Fresh(i) /\ sver > w[i].ver
DispatchRetried == \E k \in outbox : exec[k] > 0
RestWhileLive == memo = View /\ \E k \in K : sst[k] = "live"
LateReportFenced == slife = "ended" /\ \E k \in done : sst[k] = "fin"
HandledWhileWaiting == shandled > 0 /\ \E k \in K : sst[k] = "live"
=============================================================================
