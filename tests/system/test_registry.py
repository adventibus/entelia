"""Scenarios 1 and 2 of core-realization.md §5: the system built from ``{u, r}`` by ordinary
executions, and the registry operations of C5.1 with contract R (C5.2) on the journal."""

from __future__ import annotations

import witnesses as w
from core_checks import (additions_accepted, answers_grounded, lookup_connects, refusals_inert,
                         registry_invariants, retention)
from harness import ROOT, bootstrap, kind, until

E0M = w.ref(w.E0_MINUS)


def through_e0(request, via) -> bool:
    """Root's ``Allow_r``: lookups through any endpoint; create, register, unregister through ``e₀⁻``."""
    return request[0] == "lookup" or via == w.E0_MINUS


def ok(answer) -> bool:
    return answer is not None and answer[0] == "ok"


def lookup_commit(h, registry: str, request: list, g_ref):
    """The commit of ``registry`` that wrote the ok-answer to ``request`` with ``g``."""
    return next(c for c in h.of(registry) for _, v in c.writes() if v == ["ok", request, [g_ref]])


def test_1_dynamic_bootstrap(system):
    """From ``{u, r}`` only: a provider (E1), a registry (E0) and a service (E1) by Root's Create,
    then lookups (Run A's construction)."""
    s = system(bootstrap({
        "provider": kind(w.PROVIDER, w.Provider.initial(), "E1"),
        "registry": kind(w.REGISTRY, w.Registry.initial(), "E0"),
        "leaf": kind(w.LEAF, w.Leaf.initial(), "E1"),
    }))
    creates = [["create", "prov", "provider"], ["create", "reg-A", "registry"], ["create", "svc", "leaf"]]
    s.submit(*[["send", r] for r in creates])
    assert all(ok(a) and a[2] == [] for a in s.await_answers(*creates))
    lookups = [["lookup", "prov"], ["lookup", "svc"], ["lookup", "reg-A"]]
    s.submit(*[["send", r] for r in lookups])
    answers = s.await_answers(*lookups)
    assert all(ok(a) and len(a[2]) == 1 for a in answers)
    until(s.quiet, 30, "quiet")
    h = s.history()

    # Every executor beyond u and r was spawned by a commit of an ordinary executor (here Root's
    # Create), and the history holds nothing but commits.
    beyond = set(s.states()) - {"gen:0", ROOT}
    assert beyond == set(h.created) and len(beyond) == 3
    assert {h.creation(x).actor for x in beyond} == {ROOT}
    events = s.server.transcript.events()
    assert {next(iter(e)) for e in events} <= {"acquire", "commit"}, "only the execution contract"

    # Root: R-1, R-3 after every commit; R-4 additions through e₀⁻; X1 answers grounded; R-2.
    registry_invariants(h, ROOT)
    additions_accepted(h, ROOT, through_e0)
    assert answers_grounded(h, ROOT, through_e0) == 6
    retention(h, ROOT)
    D = dict(s.states()[ROOT][1]["D"])
    assert set(D) == {"prov", "reg-A", "svc"}
    by_name = {}
    for name in D:
        (child,) = [x for x in beyond if h.creation(x).after.get(w.ep(D[name]).dual) == x]
        by_name[name] = child
    # E0: an independent registry; E1: the child's spawn end, owned by the child, its dual Root's.
    assert s.states()[by_name["reg-A"]][1]["env"] == ["self"]
    for name in ("prov", "svc"):
        env = s.states()[by_name[name]][1]["env"]
        assert env == ["endpoint", w.ref(w.ep(D[name]).dual)]
        assert s.owner(env[1]) == by_name[name] and s.owner(D[name]) == ROOT
    # R-5: each lookup connects u to the owner of the entry's counterpart at that commit.
    for (_, n), a in zip(lookups, answers):
        c = lookup_commit(h, ROOT, ["lookup", n], a[2][0])
        lookup_connects(h, ROOT, c, a[2][0], D[n])
        assert c.after[w.ep(a[2][0])] == "gen:0" and c.after[w.ep(a[2][0]).dual] == by_name[n]


def test_2_registry_operations(system):
    """create, register (regVia), unregister, lookup; refusals (name in use, a reserved endpoint,
    an administrative request through a non-administrative endpoint, a missing name);
    independent connections."""
    client_plan = [["ask", "env", ["unregister", "svc"], None],  # not through e₀⁻: refused (Allow_r)
                   ["ask", "env", ["lookup", "svc"], "s1"],
                   ["ask", "env", ["lookup", "svc"], "s2"],
                   ["call", "s1", "one"], ["call", "s2", "two"]]
    s = system(bootstrap({
        "leaf": kind(w.LEAF, w.Leaf.initial(), "E1"),
        "client": kind(w.REQUESTER, w.Requester.initial(plan=client_plan), "E1"),
    }))
    s.submit(["send", ["create", "svc", "leaf"]])
    s.await_answers(["create", "svc", "leaf"])
    # register: u looks svc up, then registers an alias through the register path (C11.1 regVia)
    s.submit(["send", ["lookup", "svc"]])
    (a,) = s.await_answers(["lookup", "svc"])
    g = a[2][0]
    s.submit(["regVia", "alias", g])
    until(lambda: any(x[0] == "ok" and x[1][:2] == ["register", "alias"] for x in s.answers()), 60, "alias")
    (register,) = [x[1] for x in s.answers() if x[1][:2] == ["register", "alias"]]
    refused = [["create", "svc", "leaf"], ["register", "root", E0M], ["lookup", "nope"]]
    s.submit(*[["send", r] for r in refused])
    assert all(x[0] == "refused" for x in s.await_answers(*refused))
    s.submit(["send", ["create", "client", "leaf"]], ["send", ["create", "c", "client"]])
    s.await_answers(["create", "c", "client"])
    (client,) = s.of_type(w.REQUESTER)
    until(lambda: s.plan_done(client), 60, "the client's plan")
    s.submit(["send", ["unregister", "alias"]])
    s.await_answers(["unregister", "alias"])
    s.submit(["send", ["lookup", "alias"]])
    (gone,) = s.await_answers(["lookup", "alias"])
    until(s.quiet, 30, "quiet")
    h = s.history()

    assert s.answer_to(["create", "client", "leaf"])[0] == "ok"
    assert gone[0] == "refused", "after unregister the name is gone (C5.2(2) ok-meaning)"
    registry_invariants(h, ROOT)
    additions_accepted(h, ROOT, through_e0)
    answers_grounded(h, ROOT, through_e0)
    assert refusals_inert(h, ROOT) == 5
    retention(h, ROOT)
    D = dict(s.states()[ROOT][1]["D"])
    assert set(D) == {"svc", "client", "c"} and "alias" not in D
    (svc,) = [x for x, st in s.of_type(w.LEAF).items() if h.creation(x).after.get(w.ep(D["svc"]).dual) == x]

    # The client's unregister through its environment endpoint (not e₀⁻) was refused: Allow_r.
    log = s.states()[client][1]["log"]
    assert log[0] == ["refused", ["unregister", "svc"]]
    # Independent connections: two lookups of one name, two distinct channels, both to svc (R-5).
    slots = s.states()[client][1]["slots"]
    s1, s2 = w.ep(slots["s1"]), w.ep(slots["s2"])
    assert s1.chan != s2.chan
    for e in (s1, s2):
        c = lookup_commit(h, ROOT, ["lookup", "svc"], w.ref(e))
        lookup_connects(h, ROOT, c, w.ref(e), D["svc"])
        assert s.owner(e) == client and s.owner(e.dual) == svc
    assert [v for v in log if v[0] == "re"] == [["re", "one", 1], ["re", "two", 2]]
    # The register path: the entry is the end u transferred, its counterpart svc's (R-6's
    # hypothesis: svc never transfers it while the entry stays).
    f = w.ep(register[2])
    reg_commit = next(c for c in h.of(ROOT) for _, v in c.writes() if v == ["ok", register, []])
    unreg_commit = next(c for c in h.of(ROOT) for _, v in c.writes() if v == ["ok", ["unregister", "alias"], []])
    assert reg_commit.after[f] == ROOT and reg_commit.after[f.dual] == svc
    for c in h.commits:
        if reg_commit.index <= c.index <= unreg_commit.index:
            assert c.after[f.dual] == svc, "R-6: svc keeps f̄ while the entry stays"
