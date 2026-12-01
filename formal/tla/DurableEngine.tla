--------------------------- MODULE DurableEngine ---------------------------
(* The durable engine for one agent, refining AbstractEngine (agent model + the     *)
(* engine's effect execution and delivery). formal/core.md §10-§11; plan       *)
(* docs/plans/0.0.2-formal.md F2 durable engine.                                           *)
(*                                                                              *)
(* Store: the committed context sx, queue sq, the ids of delivered events      *)
(* ssent (delivery dedup), a version sver bumped by every context change, and  *)
(* the outbox of committed requests not yet acknowledged by the provider.      *)
(* Workers evaluate t or h on a snapshot under a lease with an epoch, and      *)
(* commit by compare-and-swap on (lease, epoch, version): a stale worker -     *)
(* after a crash, a lease expiry, a concurrent commit, the engine's end or     *)
(* KILL - is fenced and aborts. A handler commit applies its dispositions to   *)
(* its snapshot and keeps the events that arrived meanwhile. A transition's    *)
(* requests enter the outbox in the same commit (transactional outbox); the    *)
(* provider executes each request id at most once (idempotent by id) and its  *)
(* acknowledgement may be lost, so dispatch may repeat. Deliveries may be      *)
(* repeated; the store keeps each event id once. The memo memoT is the version *)
(* t was last evaluated on: t is not re-run on an unchanged context.           *)
(*                                                                              *)
(* Assumptions: crashes and lease expiries are finite (MaxCrash, MaxExpire);   *)
(* the provider settles every executed request (its completion is available   *)
(* to deliver for ever); workers and the store are fair (weak fairness).       *)
EXTENDS AgentProg

CONSTANTS W, Ops, CanKill, MaxCrash, MaxExpire

VARIABLES sx, sq, ssent, sver, outbox, pexec, lease, epoch, w, memoT, crashes, expiries
store == <<sx, sq, ssent, sver, outbox, memoT>>
leases == <<lease, epoch, expiries>>
vars == <<store, pexec, leases, w, crashes>>

Idle == [pc |-> "idle", ep |-> 0, ver |-> 0, x |-> X0, q |-> <<>>]
Avail == {CompEv(u) : u \in pexec} \cup {CtlEv(c) : c \in Ops}

TypeOK ==
  /\ sx \in Ctx /\ sver \in Nat /\ outbox \subseteq 0..MaxN-1 /\ pexec \subseteq 0..MaxN-1
  /\ lease \in W \cup {"none"} /\ w \in [W -> [pc : {"idle", "t", "h"}, ep : Nat, ver : Nat, x : Ctx, q : Seq(Avail)]]

Init == /\ sx = X0 /\ sq = <<>> /\ ssent = {} /\ sver = 1 /\ outbox = {} /\ memoT = 0
        /\ pexec = {} /\ lease = "none" /\ epoch = 0 /\ expiries = 0 /\ w = [i \in W |-> Idle] /\ crashes = 0

Holds(i) == lease = i /\ epoch = w[i].ep
Fresh(i) == Holds(i) /\ sver = w[i].ver

Acquire(i) == lease = "none" /\ w[i].pc = "idle"
              /\ lease' = i /\ epoch' = epoch + 1 /\ w' = [w EXCEPT ![i].ep = epoch + 1]
              /\ UNCHANGED <<store, pexec, expiries, crashes>>
Expire == lease # "none" /\ expiries < MaxExpire /\ lease' = "none" /\ expiries' = expiries + 1
          /\ UNCHANGED <<store, pexec, epoch, w, crashes>>
Crash(i) == crashes < MaxCrash /\ crashes' = crashes + 1 /\ w' = [w EXCEPT ![i] = Idle]
            /\ lease' = (IF lease = i THEN "none" ELSE lease)
            /\ UNCHANGED <<store, pexec, epoch, expiries>>

BeginT(i) == Holds(i) /\ w[i].pc = "idle" /\ Computes(sx.life) /\ memoT # sver
             /\ w' = [w EXCEPT ![i] = [pc |-> "t", ep |-> w[i].ep, ver |-> sver, x |-> sx, q |-> <<>>]]
             /\ UNCHANGED <<store, pexec, leases, crashes>>
BeginH(i) == Holds(i) /\ w[i].pc = "idle" /\ CanHandle(sq, sx)
             /\ w' = [w EXCEPT ![i] = [pc |-> "h", ep |-> w[i].ep, ver |-> sver, x |-> sx, q |-> sq]]
             /\ UNCHANGED <<store, pexec, leases, crashes>>

CommitT(i) == w[i].pc = "t" /\ Fresh(i)
  /\ LET x2 == T(w[i].x) IN
       (IF x2 = sx THEN memoT' = sver /\ UNCHANGED <<sx, sver, outbox>>
        ELSE /\ sx' = x2 /\ sver' = sver + 1 /\ outbox' = outbox \cup Requested(sx, x2) /\ UNCHANGED memoT)
  /\ w' = [w EXCEPT ![i].pc = "idle"]
  /\ UNCHANGED <<sq, ssent, pexec, leases, crashes>>
CommitH(i) == w[i].pc = "h" /\ Fresh(i)
  /\ sx' = HX(w[i].q, w[i].x)
  /\ sq' = HQ(w[i].q, w[i].x) \o SubSeq(sq, Len(w[i].q) + 1, Len(sq))
  /\ sver' = sver + 1
  /\ w' = [w EXCEPT ![i].pc = "idle"]
  /\ UNCHANGED <<ssent, outbox, memoT, pexec, leases, crashes>>
Abort(i) == w[i].pc # "idle" /\ ~Fresh(i) /\ w' = [w EXCEPT ![i].pc = "idle"]
            /\ UNCHANGED <<store, pexec, leases, crashes>>

Deliver(e) == e \in Avail /\ e.id \notin ssent /\ sq' = Append(sq, e) /\ ssent' = ssent \cup {e.id}
              /\ UNCHANGED <<sx, sver, outbox, memoT, pexec, leases, w, crashes>>
Dispatch(u) == u \in outbox /\ sx.life # "ended" /\ pexec' = pexec \cup {u}
               /\ UNCHANGED <<store, leases, w, crashes>>
Ack(u) == u \in outbox /\ u \in pexec /\ outbox' = outbox \ {u}
          /\ UNCHANGED <<sx, sq, ssent, sver, memoT, pexec, leases, w, crashes>>
Finish == sx.life = "ending" /\ sx.live = {} /\ sx' = [sx EXCEPT !.life = "ended"] /\ sver' = sver + 1
          /\ UNCHANGED <<sq, ssent, outbox, memoT, pexec, leases, w, crashes>>
Kill == CanKill /\ sx.life # "ended" /\ sx' = [sx EXCEPT !.life = "ended"] /\ sver' = sver + 1
        /\ UNCHANGED <<sq, ssent, outbox, memoT, pexec, leases, w, crashes>>

\* the run has nothing left to do: a terminal state, not a deadlock
Done == ~ENABLED (\/ \E i \in W : Acquire(i) \/ BeginT(i) \/ BeginH(i) \/ CommitT(i) \/ CommitH(i) \/ Abort(i)
                  \/ \E e \in Avail : Deliver(e)
                  \/ \E u \in 0..MaxN-1 : Dispatch(u) \/ Ack(u)
                  \/ Finish)
        /\ UNCHANGED vars

Next == \/ (\E i \in W : Acquire(i) \/ Crash(i) \/ BeginT(i) \/ BeginH(i) \/ CommitT(i) \/ CommitH(i) \/ Abort(i))
        \/ Expire
        \/ (\E e \in Avail : Deliver(e))
        \/ (\E u \in 0..MaxN-1 : Dispatch(u) \/ Ack(u))
        \/ Finish \/ Kill
        \/ Done



Fairness == /\ \A i \in W : /\ WF_vars(Acquire(i)) /\ WF_vars(BeginT(i)) /\ WF_vars(BeginH(i))
                            /\ WF_vars(CommitT(i)) /\ WF_vars(CommitH(i)) /\ WF_vars(Abort(i))
            /\ \A u \in 0..MaxN-1 : WF_vars(Dispatch(u)) /\ WF_vars(Ack(u))
            /\ WF_vars(\E e \in Avail : Deliver(e)) /\ WF_vars(Finish)

Spec == Init /\ [][Next]_vars /\ Fairness

----------------------------------------------------------------------------
(* Refinement: every durable step is one abstract step or a stuttering step.  *)
A == INSTANCE AbstractEngine WITH q <- sq, x <- sx, executed <- pexec, sent <- ssent
Refines == A!Spec

(* Safety *)
\* committed requests in the outbox were requested (named from the counter)
OutboxRequested == outbox \subseteq {u \in 0..MaxN-1 : u < sx.counter}
\* each delivered event is in the store once
NoDuplicateEvent == \A i, j \in 1..Len(sq) : i # j => sq[i].id # sq[j].id
\* KILL fences: once ended, no request is executed any more
FencedAfterEnd == [][sx.life = "ended" => pexec' = pexec /\ sx' = sx]_vars

(* Liveness (under Fairness and finitely many crashes and expiries) *)
\* every committed request is executed, unless the agent ended
RequestsExecuted == \A u \in 0..MaxN-1 : (u \in outbox /\ sx.life # "ended") ~> (u \in pexec \/ sx.life = "ended")
\* the agent completes its program, or is stopped by an operator and stays stopped (no lost wake, no stuck agent)
Settles == <>[](sx.life \in {"ended", "stopped"})
\* without operator controls the agent ends
Completes == <>(sx.life = "ended")

(* Reach predicates *)
StaleCommitFenced == \E i \in W : w[i].pc # "idle" /\ ~Fresh(i) /\ sx.life = "ended" /\ sx.n < MaxN
ArrivalDuringHandler == \E i \in W : w[i].pc = "h" /\ Fresh(i) /\ Len(sq) > Len(w[i].q)
DispatchRepeatable == \E u \in outbox : u \in pexec
=============================================================================
