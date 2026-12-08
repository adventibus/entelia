"""Scenarios 7, 8 and 9 of core-realization.md §5: two independent session-like environments with
different providers under one name, a shared provider serving both, and isolation by ownership
with explicit sharing. Session-like environments are compositions of Core registries and
providers, not SEL Sessions (§1)."""

from __future__ import annotations

from entelia import codec, errors
from entelia.wire import Comp, Write

import witnesses as w
from core_checks import (allowed_at_read, hypothesis, answers_grounded, deliveries, delivered_to, lookup_connects, persistent_access,
                         registry_invariants, retention)
from harness import ROOT, bootstrap, kind, until


def requester(service: str) -> dict:
    """A requester created in an environment: the composition unit through its own registry."""
    return kind(w.REQUESTER, w.Requester.initial(plan=[
        ["ask", "env", ["lookup", service], "p"], ["ask", "p", ["prov", "leaf"], "g"],
        ["deliver", "g", "inherit", "env"], ["call", "g", "hi"], ["call", "g", "again"],
        ["call", "g", "more"]]), "E1")


ENV_KINDS = {"requester": requester("service"), "requester-shared": requester("shared")}


def leaf_provider(tag: str) -> dict:
    """A provider whose children carry its tag: the same type serving differently ([impl])."""
    leaf = {**w.Leaf.initial(), "tag": tag}
    return kind(w.PROVIDER, w.Provider.initial(kinds={"leaf": kind(w.LEAF, leaf, "E3")}), "E1")


CONFIGURATOR = [  # in Root's environment: configures Env-A through an endpoint into it
    ["ask", "env", ["lookup", "env-A"], "ea"], ["ask", "env", ["lookup", "prov-A"], "pa"],
    ["regvia", "ea", "service", "pa"],
    ["ask", "env", ["lookup", "shared"], "ps"], ["regvia", "ea", "shared", "ps"],
    ["await", "go"],  # until Env-B's requesters exist: the two environments' requesters interleave
    ["ask", "ea", ["create", "reqA", "requester"], None],
    ["ask", "ea", ["create", "reqA2", "requester-shared"], None],
]
FRAMER = [  # a registry that frames Env-B in itself, configures it, and introduces two programs
    ["ask", "env", ["lookup", "envprov"], "ep"], ["ask", "ep", ["prov", "envreg"], "gB"],
    ["deliver", "gB", "frame", None],
    ["ask", "env", ["lookup", "prov-B"], "pb"], ["regvia", "gB", "service", "pb"],
    ["ask", "env", ["lookup", "shared"], "ps"], ["regvia", "gB", "shared", "ps"],
    ["ask", "gB", ["create", "reqB", "requester"], None],
    ["ask", "gB", ["create", "reqB2", "requester-shared"], None],
    ["ask", "env", ["lookup", "conf"], "toConf"], ["ask", "env", ["lookup", "shared"], "token"],
    ["share", "token", "toConf", "go"],  # releases the configurator (scenario 8's interleaving)
    # scenario 9: a sharer in Env-A and a receiver in Env-B (substitution), then introduced
    ["ask", "env", ["lookup", "env-A"], "ea"], ["ask", "env", ["lookup", "reqprov"], "rp"],
    ["ask", "rp", ["prov", "sharer"], "gRA"], ["deliver", "gRA", "subst", "ea"],
    ["ask", "rp", ["prov", "receiver"], "gPB"], ["deliver", "gPB", "subst", "gB"],
    ["introduce", "gRA", "gPB", "toPB"],
]
SHARER = [["ask", "env", ["lookup", "service"], "sa"], ["share", "sa", "toPB", "fromA"]]
RECEIVER = [["ask", "env", ["lookup", "service"], "sb"]]
ROOT_KINDS = {
    "envreg": kind(w.REGISTRY, w.Registry.initial(kinds=ENV_KINDS), "E0"),
    "prov-A": leaf_provider("A"), "prov-B": leaf_provider("B"), "shared": leaf_provider("S"),
    "envprov": kind(w.PROVIDER, w.Provider.initial(kinds={
        "envreg": kind(w.REGISTRY, w.Registry.initial(kinds=ENV_KINDS), "E3")}), "E1"),
    "reqprov": kind(w.PROVIDER, w.Provider.initial(kinds={
        "sharer": kind(w.REQUESTER, w.Requester.initial(plan=SHARER), "E3"),
        "receiver": kind(w.REQUESTER, {**w.Requester.initial(plan=RECEIVER), "rests": False}, "E3")}), "E1"),
    "configurator": kind(w.REQUESTER, w.Requester.initial(plan=CONFIGURATOR), "E1"),
    "framer": kind(w.REGISTRY, w.Registry.initial(plan=FRAMER), "E1"),
}


def settled(s) -> bool:
    return all(not v[1].get("plan") and v[1].get("wait") is None for v in s.states().values() if v[0] != w.USER)


def build(s, scale: float = 1.0) -> None:
    """Drives the system of scenarios 7–9 from ``u`` until every plan is done (``scale``: longer
    timeouts, for a run with failures)."""
    names = ["env-A", "prov-A", "prov-B", "shared", "envprov", "reqprov"]
    reqs = [["create", n, n if n in ROOT_KINDS else "envreg"] for n in names]
    s.submit(*[["send", r] for r in reqs])
    s.await_answers(*reqs, timeout=60 * scale)
    s.submit(["send", ["create", "conf", "configurator"]])
    s.await_answers(["create", "conf", "configurator"], timeout=60 * scale)
    # Env-B is made once Env-A has its entries; the configurator creates Env-A's requesters only
    # after the framer has created Env-B's (scenario 8: interleaved)
    def configured() -> bool:
        D = dict(s.states()[ROOT][1]["D"])
        env_a = s.history(at_quiet=False).creation_of_entry(D["env-A"])
        return {"service", "shared"} <= set(dict(s.states()[env_a][1]["D"]))
    until(configured, 90 * scale, "Env-A configured")
    s.submit(["send", ["create", "framer", "framer"]])
    s.await_answers(["create", "framer", "framer"], timeout=60 * scale)
    until(lambda: settled(s) and s.quiet(), 120 * scale, "every plan done")


def check_7_8(s, h) -> dict:
    """Scenarios 7 and 8 on the history at a quiet point; returns what scenario 9 needs."""
    D = dict(s.states()[ROOT][1]["D"])
    ids = {n: h.creation_of_entry(D[n]) for n in D}
    EA, PA, PB_, SH, FR = ids["env-A"], ids["prov-A"], ids["prov-B"], ids["shared"], ids["framer"]
    st = {x: v[1] for x, v in s.states().items()}
    typ = {x: v[0] for x, v in s.states().items()}
    (EB,) = [x for x in st if typ[x] == w.REGISTRY and x not in (ROOT, EA, FR)
             and st[x]["env"] and st[x]["env"][0] == "endpoint" and h.owners[w.ep(st[x]["env"][1]).dual] == FR]

    # Env-B is framed by FR (X4.1 at the delivery commit; reg(Env-B) = FR, a new environment)
    dl, *others = deliveries(h, FR)  # the first is Env-B's (framing); then the two substitutions
    assert dl.row == "self/frame" and [o.row for o in others] == ["inherit/subst"] * 2
    delivered_to(h, dl, FR)
    persistent_access(h, EB, FR, dl.commit.index)
    for x in (ROOT, EA, EB):
        registry_invariants(h, x)
        answers_grounded(h, x, allowed_at_read)
        retention(h, x)
    assert set(dict(st[EA]["D"])) >= {"service", "shared", "reqA", "reqA2"}
    assert set(dict(st[EB]["D"])) >= {"service", "shared", "reqB", "reqB2"}

    def in_env(env_registry):
        return [x for x in st if typ[x] == w.REQUESTER and st[x]["env"] and st[x]["env"][0] == "endpoint"
                and h.owners[w.ep(st[x]["env"][1]).dual] == env_registry]

    def child_of(x):
        g = w.ep(st[x]["slots"]["g"])
        return h.owners[g.dual]

    # ---- scenario 7: the same name, different providers per environment (R-5′) ----
    for env_registry, provider, tag in ((EA, PA, "A"), (EB, PB_, "B")):
        (req,) = [x for x in in_env(env_registry) if st[x]["plan"] == [] and ["lookup", "service"] in
                  [v[1] for v in st[x]["log"] if v[0] == "ok"] and "g" in st[x]["slots"]]
        p = st[req]["slots"]["p"]
        entry = dict(st[env_registry]["D"])["service"]
        c = next(c for c in h.of(env_registry) for _, v in c.writes() if v == ["ok", ["lookup", "service"], [p]])
        # PeerRetained first: the provider holds the entry's far end from the registration on
        reg = next(c for c in h.of(env_registry) if "service" in dict(c.state_after[1]["D"]))
        hypothesis(all(k.after[w.ep(entry).dual] == provider for k in h.commits if reg.index <= k.index <= c.index),
                   "R-5′: PeerRetained")
        lookup_connects(h, env_registry, c, p, entry)
        assert h.owners[w.ep(p).dual] == provider, "R-5′: the lookup reaches this environment's provider"
        child = child_of(req)
        assert st[child]["tag"] == tag  # [impl] the same type serving differently
        ((_, dlc),) = [(r, d) for r in (req,) for d in deliveries(h, r)]
        delivered_to(h, dlc, env_registry)  # inheritance: the child gets its requester's environment
        persistent_access(h, child, env_registry, dlc.commit.index)

    # ---- scenario 8: the shared provider serves both environments, in interleaved order ----
    spans = {x: (h.of(x)[0].index, h.of(x)[-1].index) for x in in_env(EA) + in_env(EB) if x in st}
    assert any(a0 < c.index < a1 for xa in in_env(EA) for a0, a1 in [spans[xa]] for xb in in_env(EB)
               for c in h.of(xb)), "Env-B's requesters commit while Env-A's are running"
    shared_children = {}
    for env_registry in (EA, EB):
        (req,) = [x for x in in_env(env_registry) if ["lookup", "shared"] in [v[1] for v in st[x]["log"] if v[0] == "ok"]]
        assert h.owners[w.ep(st[req]["slots"]["p"]).dual] == SH
        child = child_of(req)
        ((_, dlc),) = [(req, d) for d in deliveries(h, req)]
        delivered_to(h, dlc, env_registry)
        persistent_access(h, child, env_registry, dlc.commit.index)
        shared_children[env_registry] = child
    for c in h.of(SH):  # no provisioning commit writes or transfers anything that determines it
        for i, child in c.spawned.items():
            assert child in shared_children.values()
            assert [v[0] for _, v in c.writes()] == ["ok"]
            assert codec.decode_typed(c.steps[i - 1].init)[1]["env"][0] == "pending", "E3: Pending(h) only"
    assert h.owners[w.ep(st[SH]["env"][1]).dual] == ROOT, "the provider's own environment is neither"
    assert all(h.owners[w.ep(st[c]["env"][1]).dual] != ROOT for c in shared_children.values())
    return {"st": st, "typ": typ, "EA": EA, "PA": PA, "PB_": PB_}


def test_7_8_9_environments_shared_provider_isolation(system):
    s = system(bootstrap(ROOT_KINDS))
    build(s)
    h = s.history()
    found = check_7_8(s, h)
    st, typ, EA, PA, PB_ = (found[k] for k in ("st", "typ", "EA", "PA", "PB_"))

    # ---- scenario 9: isolation by ownership; explicit sharing ----
    (RA,) = [x for x in st if typ[x] == w.REQUESTER and "toPB" in st[x]["slots"]]
    (PB,) = [x for x in st if typ[x] == w.REQUESTER and "fromA" in st[x]["slots"]]
    shared_end = w.ep(st[PB]["slots"]["fromA"])
    # B's lookup connects to B's provider, not A's (R-5′)
    assert h.owners[w.ep(st[PB]["slots"]["sb"]).dual] == PB_
    # explicit sharing: PB gains exactly the transferred endpoint, an endpoint to A's provider
    share = next(c for c in h.of(RA) if any(v[:2] == ["slot", "fromA"] for _, v in c.writes()))
    gained = share.owned(PB) - share.owned(PB, "before")
    assert gained == {shared_end} and h.owners[shared_end] == PB and h.owners[shared_end.dual] == PA

    # Naming grants nothing (C3.3); a commit using an endpoint the actor does not own is refused
    # by the Engine: a deliberately non-conforming commit through the API, past the SDK's check.
    s.stop_workers()
    entry_a = w.ep(dict(st[EA]["D"])["service"])
    engine = s.server.engine()
    right = engine.acquire("test", executor=PB, lease_ms=10_000, wait_ms=5000)
    assert right is not None and right.executor == PB
    before = len(s.records())
    try:
        engine.commit(right, [Write(entry_a, right.view.data, w.msg(["hello"]))])
        raise AssertionError("the Engine applied a write through an endpoint PB does not own")
    except errors.IllegalStepError as e:
        assert (e.index, e.premise) == (1, "endpoint_not_owned")
    note = w.msg(["note", w.ref(entry_a)])  # naming Env-A's entry in a message
    env_b = w.ep(st[PB]["env"][1])
    engine.commit(right, [Comp(right.view.data + note), Write(env_b, right.view.data, note)])
    engine.release(right)
    assert len(s.records()) == before + 1, "only the legal commit applied"
    assert s.owner(entry_a) == EA and entry_a not in s.owned_by(PB), "naming grants nothing"
