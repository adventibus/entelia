---------------------------- MODULE Scheduling ----------------------------
(* Open point 1 of formal/core.md §14: can a stream of interventions starve the *)
(* agent's own flow? One engine evaluates t or h at a time; the program needs K *)
(* transitions (or frame steps) to finish; steering events keep arriving for    *)
(* ever (the queue is refilled whenever it is empty).                          *)
(*                                                                              *)
(* Weak fairness alone is not enough: evaluating t is enabled only while the   *)
(* engine is idle, so a scheduler that always picks a waiting event starves t  *)
(* (the mutation that removes `turn` shows the lasso). The engine therefore    *)
(* ALTERNATES: when both t and h are runnable, the one not chosen last goes    *)
(* next. With alternation the flow progresses and every event is handled.      *)
EXTENDS Naturals

CONSTANT K

VARIABLES x, q, pc, turn
vars == <<x, q, pc, turn>>

Init == x = 0 /\ q = 0 /\ pc = "idle" /\ turn = "t"

Arrive == q = 0 /\ q' = 1 /\ UNCHANGED <<x, pc, turn>>
BeginT == pc = "idle" /\ x < K /\ (turn = "t" \/ q = 0) /\ pc' = "t" /\ UNCHANGED <<x, q, turn>>
BeginH == pc = "idle" /\ q > 0 /\ (turn = "h" \/ x = K) /\ pc' = "h" /\ UNCHANGED <<x, q, turn>>
CommitT == pc = "t" /\ x' = x + 1 /\ pc' = "idle" /\ turn' = "h" /\ UNCHANGED q
CommitH == pc = "h" /\ q' = 0 /\ pc' = "idle" /\ turn' = "t" /\ UNCHANGED x

Next == Arrive \/ BeginT \/ BeginH \/ CommitT \/ CommitH
Spec == Init /\ [][Next]_vars /\ WF_vars(BeginT) /\ WF_vars(BeginH) /\ WF_vars(CommitT) /\ WF_vars(CommitH)

TypeOK == x \in 0..K /\ q \in 0..1 /\ pc \in {"idle", "t", "h"} /\ turn \in {"t", "h"}
\* the agent's own flow is never starved by interventions
FlowProgresses == <>(x = K)
\* and interventions are never starved by the flow
EventsHandled == [](q > 0 => <>(q = 0))

BothRunnable == pc = "idle" /\ x < K /\ q > 0
=============================================================================
