---------------------------- MODULE AgentProg ----------------------------
(* One concrete agent program of the core model v2.1 (formal/core.md §2-§9;      *)
(* formal/lean/Entelia/Core.lean), shared by the abstract and durable engines.  *)
(*                                                                              *)
(* The context x = [life, counter, live, ready, n]: the lifecycle (§9), the    *)
(* identifier counter (§2), the live promises P_live and the unconsumed ready  *)
(* results P_data (§6), and the number of results consumed (business state S). *)
(* t: consume every ready result; while fewer than MaxN requests were made,    *)
(* request one more (a new live promise named from the counter); once every    *)
(* result was consumed, start ending (finish).                                 *)
(* h: dispose of the first event its lifecycle admits (§9's table): a          *)
(* completion retires its live promise (stray ones change nothing: an absent   *)
(* UUID is never recreated); STOP, CONT, TERM change the lifecycle.            *)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT MaxN

Lives == {"active", "stopped", "ending", "ended"}
Computes(l) == l \in {"active", "ending"}
Ctl == {"stop", "cont", "term"}

Ctx == [life : Lives, counter : 0..MaxN, live : SUBSET (0..MaxN-1), ready : SUBSET (0..MaxN-1), n : 0..MaxN]
X0 == [life |-> "active", counter |-> 0, live |-> {}, ready |-> {}, n |-> 0]

\* events: a completion of request u (its id is u's), or an operator control
CompEv(u) == [id |-> <<"c", u>>, kind |-> "comp", u |-> u]
CtlEv(c) == [id |-> <<"o", c>>, kind |-> c, u |-> 0]

T(x) ==
  IF ~Computes(x.life) THEN x
  ELSE IF x.ready # {} THEN [x EXCEPT !.ready = {}, !.n = x.n + Cardinality(x.ready)]
  ELSE IF x.life = "active" /\ x.counter < MaxN
       THEN [x EXCEPT !.live = x.live \cup {x.counter}, !.counter = x.counter + 1]
  ELSE IF x.life = "active" /\ x.n = MaxN THEN [x EXCEPT !.life = "ending"]
  ELSE x

\* the requests a transition makes: the new live promises (§2)
Requested(x, x2) == x2.live \ x.live

Admissible(l, e) ==
  \/ l = "active"
  \/ l = "stopped" /\ e.kind \in Ctl
  \/ l = "ending" /\ e.kind \in Ctl \cup {"comp"}

Apply(x, e) ==
  CASE e.kind = "comp" ->
         IF e.u \in x.live THEN [x EXCEPT !.live = x.live \ {e.u}, !.ready = x.ready \cup {e.u}] ELSE x
    [] e.kind = "stop" -> IF x.life = "active" THEN [x EXCEPT !.life = "stopped"] ELSE x
    [] e.kind = "cont" -> IF x.life = "stopped" THEN [x EXCEPT !.life = "active"] ELSE x
    [] e.kind = "term" -> IF x.life \in {"active", "stopped"} THEN [x EXCEPT !.life = "ending"] ELSE x

\* the index of the first admissible event, 0 if none
FirstAdm(q, l) ==
  IF \E i \in 1..Len(q) : Admissible(l, q[i])
  THEN CHOOSE i \in 1..Len(q) : Admissible(l, q[i]) /\ \A j \in 1..(i-1) : ~Admissible(l, q[j])
  ELSE 0

Remove(q, i) == SubSeq(q, 1, i-1) \o SubSeq(q, i+1, Len(q))

\* h on a snapshot: the handled event is disposed of, the others stay in order (Valid_H: q' a sublist of q)
HQ(q, x) == Remove(q, FirstAdm(q, x.life))
HX(q, x) == Apply(x, q[FirstAdm(q, x.life)])
CanHandle(q, x) == x.life # "ended" /\ FirstAdm(q, x.life) # 0
=============================================================================
