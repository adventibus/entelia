-------------------------- MODULE AbstractEngine --------------------------
(* The agent model engine of formal/core.md §10 (formal/lean/Entelia/Core.lean, EStep)  *)
(* for the program of AgentProg, with the environment of the system: the engine        *)
(* executes each committed request once, after its commit, unless the agent    *)
(* ended (a forced end fences, §9); the provider's completion and the          *)
(* operator's controls arrive as events, each once.                            *)
(* Steps are atomic. The evaluation memo is not modelled: a re-evaluation on   *)
(* an unchanged input is a stuttering step.                                    *)
EXTENDS AgentProg

CONSTANTS Ops, CanKill

VARIABLES q, x, executed, sent
vars == <<q, x, executed, sent>>

Avail == {CompEv(u) : u \in executed} \cup {CtlEv(c) : c \in Ops}

Init == q = <<>> /\ x = X0 /\ executed = {} /\ sent = {}

Enqueue == \E e \in Avail : e.id \notin sent /\ q' = Append(q, e) /\ sent' = sent \cup {e.id}
                            /\ UNCHANGED <<x, executed>>
EvalT == Computes(x.life) /\ x' = T(x) /\ UNCHANGED <<q, executed, sent>>
EvalH == CanHandle(q, x) /\ q' = HQ(q, x) /\ x' = HX(q, x) /\ UNCHANGED <<executed, sent>>
Finish == x.life = "ending" /\ x.live = {} /\ x' = [x EXCEPT !.life = "ended"] /\ UNCHANGED <<q, executed, sent>>
Kill == CanKill /\ x.life # "ended" /\ x' = [x EXCEPT !.life = "ended"] /\ UNCHANGED <<q, executed, sent>>
Execute == \E u \in 0..MaxN-1 : u < x.counter /\ u \notin executed /\ x.life # "ended"
             /\ executed' = executed \cup {u} /\ UNCHANGED <<q, x, sent>>

Next == Enqueue \/ EvalT \/ EvalH \/ Finish \/ Kill \/ Execute
Spec == Init /\ [][Next]_vars
=============================================================================
