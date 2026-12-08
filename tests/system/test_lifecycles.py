"""Scenarios 3, 10 and 13 of core-realization.md §5: delegated lookup (a policy, not a Core rule);
reconfiguration, Stop and the ending of a provider; observed return and graceful dismantling.
Returns, closes and ``term`` are extensions outside the Generic programs: R-2 and V-0 are asserted
only on the commits that follow them, and dismantling as safety only (C6.5)."""

from __future__ import annotations

from entelia import codec, errors
from entelia.wire import Close, Term, Xfer

import witnesses as w
from core_checks import (allowed_at_read, answers_grounded, hypothesis, lookup_connects, registry_invariants,
                         retention)
from harness import ROOT, bootstrap, kind, until


def settled(s) -> bool:
    return all(not v[1].get("plan") and v[1].get("wait") is None for v in s.states().values() if v[0] != w.USER)


def only_commits(s) -> None:
    assert {next(iter(e)) for e in s.server.transcript.events()} <= {"acquire", "commit"}, "the Engine saw only commits"


# ---- scenario 3 ------------------------------------------------------------------------------------


def test_3_delegated_lookup(system):
    """A delegating registry ``A`` (E1 under Root) misses ``"service"``, gives no answer to that
    lookup, looks it up at Root through its environment endpoint and forwards the end it
    receives (``["forward", n, ref]``): a composition policy (C6.0, C12.5)."""
    client = [["send", "env", ["lookup", "service"]], ["await", "fwd:service"]]
    s = system(bootstrap({
        "provider": kind(w.PROVIDER, w.Provider.initial(), "E1"),
        "delegating": kind(w.REGISTRY, {**w.Registry.initial(), "delegate": True}, "E1"),
        "rprov": kind(w.PROVIDER, w.Provider.initial(kinds={"client": kind(w.REQUESTER, w.Requester.initial(
            plan=client), "E3")}), "E1"),
        "top": kind(w.REQUESTER, w.Requester.initial(plan=[
            ["ask", "env", ["lookup", "A"], "ra"], ["ask", "env", ["lookup", "rprov"], "rp"],
            ["ask", "rp", ["prov", "client"], "gc"], ["deliver", "gc", "subst", "ra"]]), "E1"),
    }))
    first = [["create", "service", "provider"], ["create", "A", "delegating"], ["create", "rprov", "rprov"]]
    s.submit(*[["send", r] for r in first])
    s.await_answers(*first)
    s.submit(["send", ["create", "top", "top"]])
    s.await_answers(["create", "top", "top"])
    until(lambda: settled(s) and s.quiet(), 90, "the client got its forward")
    h = s.history()
    st = {x: v[1] for x, v in s.states().items()}
    D = dict(st[ROOT]["D"])
    A, SVC = h.creation_of_entry(D["A"]), h.creation_of_entry(D["service"])
    (C,) = [x for x in st if "fwd:service" in st[x].get("slots", {})]
    # A gave no ok-answer to the missed lookup; it answers nothing it did not serve (X1).
    assert not [v for c in h.of(A) for _, v in c.writes() if v[:2] == ["ok", ["lookup", "service"]]]
    assert answers_grounded(h, A, allowed_at_read) == 0
    # Root's lookup by A connects A to the owner of the registered end's counterpart (R-5).
    a_env = w.ep(st[A]["env"][1])
    ((c, g),) = [(c, v[2][0]) for c in h.of(ROOT) for e, v in c.writes() if v[:2] == ["ok", ["lookup", "service"]]]
    assert c.before[a_env] == A
    lookup_connects(h, ROOT, c, g, D["service"])
    assert c.after[w.ep(g)] == A and c.after[w.ep(g).dual] == SVC
    # Root's table is unchanged by it.
    assert c.state_before[1]["D"] == c.state_after[1]["D"]
    # The client ends owning an endpoint whose counterpart the provider owns (ownership only).
    f = w.ep(st[C]["slots"]["fwd:service"])
    assert f == w.ep(g) and h.owners[f] == C and h.owners[f.dual] == SVC
    registry_invariants(h, A)
    retention(h, ROOT)
    only_commits(s)


# ---- scenario 10 -----------------------------------------------------------------------------------


PROVIDER = kind(w.PROVIDER, {**w.Provider.initial(kinds={
    "leaf": kind(w.LEAF, w.Leaf.initial(), "E3"),
    "ender": kind(w.LEAF, w.Leaf.initial(plan=[["return_all"], ["term"]]), "E3")}),  # Run E
                             "on_stop": [["return_all"], ["term"]]}, "E1")
C1 = [["ask", "env", ["lookup", "service"], "s1"], ["ask", "s1", ["prov", "leaf"], "g"],
      ["deliver", "g", "inherit", "env"], ["call", "g", "a"],
      ["await", "go"],  # until c2, created after the reconfiguration, shares an endpoint as "go"
      ["ask", "s1", ["prov", "leaf"], "g2"],  # the existing connection, still served
      ["send", "s1", ["stop"]], ["call", "g", "after-stop"]]
C2 = [["ask", "env", ["lookup", "service"], "s"], ["ask", "s", ["prov", "leaf"], "g"],
      ["deliver", "g", "inherit", "env"], ["call", "g", "b"],
      ["ask", "env", ["lookup", "c1"], "toC1"], ["share", "s", "toC1", "go"],
      ["ask", "env", ["lookup", "service"], "s2"],  # s was shared away: a new connection
      ["ask", "s2", ["prov", "ender"], "ge"], ["close", "ge"]]  # Run E: once the child returned its end
C3 = [["ask", "env", ["lookup", "service"], "s"], ["ask", "s", ["prov", "leaf"], "g"]]  # provisioned again


def test_10_reconfiguration_and_lifecycles(system):
    s = system(bootstrap({"prov": PROVIDER, "c1": kind(w.REQUESTER, w.Requester.initial(plan=C1), "E1"),
                          "c2": kind(w.REQUESTER, w.Requester.initial(plan=C2), "E1"),
                          "c3": kind(w.REQUESTER, w.Requester.initial(plan=C3), "E1")}))
    s.submit(["send", ["create", "prov1", "prov"]], ["send", ["create", "prov2", "prov"]])
    s.await_answers(["create", "prov1", "prov"], ["create", "prov2", "prov"])
    s.submit(["send", ["lookup", "prov1"]], ["send", ["lookup", "prov2"]])
    a1, a2 = s.await_answers(["lookup", "prov1"], ["lookup", "prov2"])
    g1, g2 = a1[2][0], a2[2][0]

    def registered(n):
        return lambda: any(x[0] == "ok" and x[1][:2] == ["register", n] for x in s.answers())

    s.submit(["regVia", "service", g1])
    until(registered("service"), 60, "service registered")
    s.submit(["send", ["create", "c1", "c1"]])
    s.await_answers(["create", "c1", "c1"])
    D = dict(s.states()[ROOT][1]["D"])
    h0 = s.history(at_quiet=False)
    P1, P2, CL1 = (h0.creation_of_entry(D[n]) for n in ("prov1", "prov2", "c1"))
    until(lambda: ["re", "a", 1] in s.states()[CL1][1]["log"], 60, "c1 served by the old service")
    # reconfiguration: unregister, then register the new provider under the same name
    s.submit(["send", ["unregister", "service"]])
    s.await_answers(["unregister", "service"])
    s.submit(["regVia", "service", g2])
    until(lambda: len([x for x in s.answers() if x[0] == "ok" and x[1][:2] == ["register", "service"]]) == 2, 60,
          "service registered again")
    s.submit(["send", ["create", "c2", "c2"]])
    s.await_answers(["create", "c2", "c2"])
    until(lambda: settled(s) and s.quiet() and P1 not in s.states(), 90, "c1 and c2 done, prov1 ended")
    # Run E: settled, c2 has closed the channel its "ender" child returned, and the child (whose
    # plan ends in term) has ended; then its provider provisions again
    s.submit(["send", ["create", "c3", "c3"]])
    s.await_answers(["create", "c3", "c3"])
    until(lambda: settled(s) and s.quiet(), 60, "c3 served")
    h = s.history()
    st = {x: v[1] for x, v in s.states().items()}
    D = dict(st[ROOT]["D"])
    CL2 = h.creation_of_entry(D["c2"])
    s1 = w.ep(st[CL1]["slots"]["s1"])
    reg2 = [c for c in h.of(ROOT) for _, v in c.writes() if v[0] == "ok" and v[1][:2] == ["register", "service"]][1]
    unreg = next(c for c in h.of(ROOT) for _, v in c.writes() if v == ["ok", ["unregister", "service"], []])
    # Existing connections are unchanged by the reconfiguration (K7) ...
    for c in (unreg, reg2):
        assert c.before[s1] == c.after[s1] == CL1 and c.before[s1.dual] == c.after[s1.dual] == P1
    # ... and still served [impl]: c1's second request through s1 answered after it.
    served = next(c for c in h.of(P1) for _, v in c.writes() if v[:2] == ["ok", ["prov", "leaf"]] and c.index > reg2.index)
    assert served.writes()[0][0] == s1.dual
    # Later lookups connect to o(q̄₂) (R-5; R-5′ under PeerRetained, checked first).
    s_ = st[CL1]["slots"]["go"]  # c2's end, shared with c1 afterwards
    lk = next(c for c in h.of(ROOT) for _, v in c.writes() if v == ["ok", ["lookup", "service"], [s_]])
    q2 = dict(lk.state_before[1]["D"])["service"]
    hypothesis(all(c.after[w.ep(q2).dual] == P2 for c in h.commits if reg2.index <= c.index <= lk.index),
               "R-5′: PeerRetained")
    lookup_connects(h, ROOT, lk, s_, q2)
    assert h.owners[w.ep(s_).dual] == P2
    # The entries still designate the executors they designated at registration (R-6).
    assert h.owners[w.ep(D["prov2"]).dual] == P2 and P2 in st
    # Stop: delivered to prov1, whose policy ends it; nothing else ends; no witness treats it as a
    # request or an answer (X2).
    stop_read = [c for c in h.of(P1) if (s1.dual, ["stop"]) in c.reads()]
    assert len(stop_read) == 1
    assert not [v for c in h.commits for _, v in c.writes() if v[0] in ("ok", "refused") and v[1] == ["stop"]]
    # Ending prov1 (returns, then term from a closed view owning nothing, at an activation's first
    # commit: K7, D-I) ends none of its children (creation independence).
    term = h.of(P1)[-1]
    assert term.steps == [Term()] and term.owned(P1, "before") == set()
    returns = [c for c in h.of(P1) if any(isinstance(x, Xfer) and x.ep == x.via for x in c.steps)]
    assert returns and all(all(x.ep == x.via for x in c.steps if isinstance(x, Xfer)) for c in returns)
    kids = [x for c in h.of(P1) for x in c.spawned.values()]
    assert len(kids) == 2 and all(k in st for k in kids)
    assert [v[:2] for v in st[CL1]["log"] if v[0] == "re"] == [["re", "a"], ["re", "after-stop"]]
    # Run E: the ender child returned every endpoint (xfer e e) and ended by term from a closed
    # view owning nothing; its provider provisioned again after that (ended, provisioned2).
    (E,) = [x for c in h.of(P2) for i, x in c.spawned.items() if codec.decode_typed(c.steps[i - 1].init)[1]["plan"]]
    assert E not in st
    (back,) = [c for c in h.of(E) if any(isinstance(x, Xfer) for x in c.steps)]
    end = h.of(E)[-1]
    assert end.steps == [Term()] and end.owned(E, "before") == set()
    assert [x for x in back.steps if isinstance(x, Xfer)] and all(x.ep == x.via for x in back.steps if isinstance(x, Xfer))
    again = [c for c in h.of(P2) if c.spawned and c.index > end.index]
    assert again, "provisioned2: the provider provisions again after its child ended"
    CL3 = h.creation_of_entry(D["c3"])
    assert h.owners[w.ep(st[CL3]["slots"]["g"]).dual] == again[0].spawned[next(iter(again[0].spawned))]
    # R-2 / V-0 on the commits that follow the Generic programs, not on the extension commits.
    generic = [c for c in h.of(P1) if c not in returns and c is not term]
    retention(h, P1, generic)
    retention(h, ROOT)
    registry_invariants(h, ROOT)
    answers_grounded(h, ROOT, allowed_at_read)


# ---- scenario 13 -----------------------------------------------------------------------------------


R_PLAN = [["ask", "env", ["lookup", "lprov"], "p"],
          ["ask", "p", ["prov", "leaf"], "g1"], ["deliver", "g1", "frame", None],
          ["ask", "p", ["prov", "leafret"], "g2"], ["deliver", "g2", "frame", None],
          ["return", "d:g1"],  # (a) R returns d̄₁ to B1 (xfer d̄ d̄)
          ["close", "d:g2"],  # (b) once B2 returned d₂ and the channel is drained
          ["keep", "svc", "q"],  # the entry B2 had R create
          ["drop"],  # entries and Res dropped before their endpoints are given away
          ["close", "q"],  # the entry's channel, once the service returned its end
          ["return", "g1"], ["return", "g2"], ["return", "p"], ["return", "env"], ["term"]]


def test_13_observed_return_and_dismantling(system):
    s = system(bootstrap({
        "R": kind(w.REGISTRY, w.Registry.initial(plan=R_PLAN, kinds={
            "svc": kind(w.LEAF, w.Leaf.initial(plan=[["return", "env"]]), "E1")}), "E1"),
        "lprov": kind(w.PROVIDER, w.Provider.initial(kinds={
            "leaf": kind(w.LEAF, w.Leaf.initial(), "E3"),
            "leafret": kind(w.LEAF, w.Leaf.initial(plan=[["ask", "env", ["create", "svc", "svc"], None],
                                                          ["return", "env"]]), "E3")}), "E1"),
        "ender": kind(w.LEAF, {**w.Leaf.initial(), "rests": False}, "E1"),
    }))
    s.submit(["send", ["create", "lprov", "lprov"]], ["send", ["create", "x", "ender"]])
    s.await_answers(["create", "lprov", "lprov"], ["create", "x", "ender"])
    s.submit(["send", ["create", "R", "R"]])
    s.await_answers(["create", "R", "R"])
    D = dict(s.states()[ROOT][1]["D"])
    h0 = s.history(at_quiet=False)
    R, X = h0.creation_of_entry(D["R"]), h0.creation_of_entry(D["x"])
    until(lambda: R not in s.states() and settled(s) and s.quiet(), 90, "R dismantled")
    h = s.history()
    st = {x: v[1] for x, v in s.states().items()}
    LP = h.creation_of_entry(D["lprov"])
    leaves = {x for c in h.of(LP) for x in c.spawned.values()}
    (B1,) = [x for x in leaves if any(v[0] == "observed-return" for v in st[x]["log"])]
    (B2,) = leaves - {B1}
    # (a) X4.3: when B1's view shows d̄, d̄ ∈ O_B1 and persistent access has failed; B1 reports it
    # and is not ended (X4.4). Non-observation proves nothing (not asserted).
    d1 = w.ep(st[B1]["env"][1])
    ret = next(c for c in h.of(R) if Xfer(d1.dual, d1.dual) in c.steps)
    obs = next(c for c in h.of(B1) if any(v[0] == "observed-return" for v in c.state_after[1]["log"]))
    assert obs.index > ret.index and obs.before[d1.dual] == B1 and obs.before[d1] == B1
    assert B1 in st
    # (b) B2 returns d₂ (xfer d d): R's later view holds both ends; R closes it once drained.
    d2 = w.ep(st[B2]["env"][1])
    back = next(c for c in h.of(B2) if Xfer(d2, d2) in c.steps)
    close = next(c for c in h.of(R) if Close(d2.chan) in c.steps)
    assert back.index < close.index and close.before[d2] == R and close.before[d2.dual] == R
    # dismantling, as safety: entries and Res dropped before any endpoint is given away; every
    # close and term committed is legal (the Engine and the oracle agree); term only from a closed
    # view while R owns nothing, alone in its commit (D-I)
    drop = next(c for c in h.of(R) if c.state_before[1].get("res") and c.state_after and not c.state_after[1]["res"])
    gives = [c for c in h.of(R) if any(isinstance(x, Xfer) and x.ep == x.via for x in c.steps)]
    assert gives
    env_return = next(c for c in gives if any(x.ep == w.ep(drop.state_before[1]["res"][0]) for x in c.steps
                                              if isinstance(x, Xfer)))
    assert drop.index < env_return.index
    # the entry: dropped before its channel is closed, closed after the service returned its end
    svc_entry = next(q for c in h.of(R) if c.state_after for n, q in c.state_after[1]["D"] if n == "svc")
    q, SVC = w.ep(svc_entry), h.creation_of_entry(svc_entry)
    q_back = next(c for c in h.commits if Xfer(q.dual, q.dual) in c.steps)
    q_close = next(c for c in h.of(R) if Close(q.chan) in c.steps)
    assert "svc" in dict(drop.state_before[1]["D"]) and drop.index < q_close.index and q_back.index < q_close.index
    assert q_close.before[q] == q_close.before[q.dual] == R and SVC in st
    term = h.of(R)[-1]
    assert term.steps == [Term()] and term.owned(R, "before") == set()
    registry_invariants(h, R)
    retention(h, R, [c for c in h.of(R) if c not in gives and c is not term
                     and not any(isinstance(x, Close) for x in c.steps)])
    # A term in the same commit as the returns is refused (Lean's terminate_refused_open_view; the
    # API names the failed premise term_view_not_closed), shown on the leaf X rather than on R: a
    # deliberately non-conforming commit through the API, by the never-resting X; nothing of it is
    # applied.
    s.stop_workers()
    engine = s.server.engine()
    right = engine.acquire("test", executor=X, lease_ms=10_000, wait_ms=5000)
    env = w.ep(st[X]["env"][1])
    before = len(s.records())
    try:
        engine.commit(right, [Xfer(env, env), Term()])
        raise AssertionError("term in the same commit as the returns was applied")
    except errors.IllegalStepError as e:
        assert e.index == 2 and e.premise == "term_view_not_closed", (e.index, e.premise)
    engine.release(right)
    assert len(s.records()) == before and s.owner(env) == X
