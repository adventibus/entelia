---------------------------- MODULE AbstractV24 ----------------------------
(* The atomic semantics of formal/execution/core.md v2.4 for one agent, as in the Lean      *)
(* agent model (formal/lean/Entelia/Model/Agent.lean), at a size TLC can check.  *)
(*                                                                              *)
(* The agent's program: for k = 0 .. MaxN-1 it requests a native worker (its    *)
(* interaction k), rests while the EffectRef is Live, and when the result is    *)
(* Ready consumes it and moves on; at MaxN it begins its end. Business messages *)
(* without an EventRef arrive from outside (at most MaxMsg, or for ever when    *)
(* Unbounded, one at a time); its declared handler takes them in while it is    *)
(* Active. With Unbounded arrivals, `handled` is not counted.                   *)
(*                                                                              *)
(* st[k] is where interaction k is (core.md §4, the Lean `Loc`):                *)
(*   "none"  not created;  "live"  EffectRef live, EventRef held by worker k;   *)
(*   "comp"  completion in transit;  "ready"  Ready result;  "fin"  finished.   *)
(* Every step is one atomic commit. rev is the agent's commit revision: every   *)
(* transition commit moves it.                                                  *)
EXTENDS Naturals, FiniteSets

CONSTANTS MaxN, MaxMsg, CanKill, Unbounded

VARIABLES s, st, life, rev, inbox, handled
avars == <<s, st, life, rev, inbox, handled>>

K == 0..MaxN-1
Open(x) == {k \in K : x[k] \in {"live", "comp", "ready"}}

AInit == /\ s = 0 /\ st = [k \in K |-> "none"] /\ life = "active" /\ rev = 0
         /\ inbox = 0 /\ handled = 0

(* the transition t: each a commit together with its requests *)
ARequest == /\ life = "active" /\ s < MaxN /\ st[s] = "none"
            /\ st' = [st EXCEPT ![s] = "live"] /\ rev' = rev + 1
            /\ UNCHANGED <<s, life, inbox, handled>>
AConsume == /\ life \in {"active", "ending"} /\ s < MaxN /\ st[s] = "ready"
            /\ st' = [st EXCEPT ![s] = "fin"] /\ s' = s + 1 /\ rev' = rev + 1
            /\ UNCHANGED <<life, inbox, handled>>
ABeginEnd == /\ life = "active" /\ s = MaxN /\ life' = "ending" /\ rev' = rev + 1
             /\ UNCHANGED <<s, st, inbox, handled>>
(* the declared handler *)
AHandle == /\ life = "active" /\ inbox > 0 /\ inbox' = inbox - 1
           /\ handled' = (IF Unbounded THEN handled ELSE handled + 1)
           /\ UNCHANGED <<s, st, life, rev>>
(* the native worker of interaction k ends: its creation EventRef resolves *)
ANativeEnd(k) == /\ st[k] = "live" /\ st' = [st EXCEPT ![k] = "comp"]
                 /\ UNCHANGED <<s, life, rev, inbox, handled>>
(* the engine's protocol rules *)
AReflect(k) == /\ life # "ended" /\ st[k] = "comp" /\ st' = [st EXCEPT ![k] = "ready"]
               /\ UNCHANGED <<s, life, rev, inbox, handled>>
AFinish == /\ life = "ending" /\ Open(st) = {} /\ life' = "ended" /\ inbox' = 0
           /\ UNCHANGED <<s, st, rev, handled>>
(* KILL by the parent: the subtree ends; every interaction it requested finishes *)
AKill == /\ CanKill /\ life # "ended" /\ life' = "ended"
         /\ st' = [k \in K |-> IF st[k] = "none" THEN "none" ELSE "fin"] /\ inbox' = 0
         /\ UNCHANGED <<s, rev, handled>>
(* outside input *)
AArrive == /\ life # "ended" /\ (IF Unbounded THEN inbox = 0 ELSE inbox + handled < MaxMsg) /\ inbox' = inbox + 1
           /\ UNCHANGED <<s, st, life, rev, handled>>

ANext == \/ ARequest \/ AConsume \/ ABeginEnd \/ AHandle
         \/ \E k \in K : ANativeEnd(k) \/ AReflect(k)
         \/ AFinish \/ AKill \/ AArrive

ASpec == AInit /\ [][ANext]_avars
=============================================================================
