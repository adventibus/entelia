"""Scenario 4 of core-realization.md §5: provisioning by C4.1's Generic Provider and contract P
(C4.2), V-0–V-2′ on the journal; Runs A, D and E's provisioning."""

from __future__ import annotations

from entelia import codec

import witnesses as w
from core_checks import (answers_grounded, child_typed, provisioning, refusals_inert, registry_invariants,
                         retention)
from harness import ROOT, bootstrap, kind, until

SVC_USER = [["ask", "env", ["lookup", "svc"], "s"], ["call", "s", "granted"]]  # uses its granted f_k
PROV = {
    "leaf0": kind(w.LEAF, w.Leaf.initial(), "E3"),
    "leaf1": kind(w.LEAF, w.Leaf.initial(plan=SVC_USER), "E2", grants=["env"]),
    "leaf2": kind(w.LEAF, w.Leaf.initial(), "E3", grants=["env", "env"]),
    "limited": kind(w.LEAF, w.Leaf.initial(), "E3", limit=1),
    "blocked": kind(w.LEAF, w.Leaf.initial(), "E3"),
}
SELF_REQUEST = [["ask", "env", ["lookup", "prov"], "me"], ["ask", "me", ["prov", "leaf0"], "mine"]]
REQUESTER = [
    ["ask", "env", ["lookup", "prov"], "p"],
    ["ask", "p", ["prov", "leaf0"], "g0"], ["deliver", "g0", "inherit", "env"], ["call", "g0", "hello"],
    ["ask", "p", ["prov", "leaf1"], "g1"],
    ["ask", "p", ["prov", "leaf2"], "g2"], ["deliver", "g2", "inherit", "env"],
    ["ask", "p", ["prov", "limited"], "g3"],
    ["ask", "p", ["prov", "limited"], None],  # past its limit: refused by the condition
    ["ask", "p", ["prov", "nope"], None],  # not in Prov: refused by the policy
    ["ask", "env", ["lookup", "reg-A"], "ra"],
    ["ask", "p", ["prov", "leaf0"], "g4"], ["deliver", "g4", "subst", "ra"],  # another registry
    ["ask", "ra", ["prov", "leaf"], "g5"], ["deliver", "g5", "inherit", "env"],  # Run D
    ["send", "p", ["prov", "blocked"]],  # refused at intake: no answer
]
ROOT_KINDS = {
    "provider": kind(w.PROVIDER, w.Provider.initial(kinds=PROV, blocked=["blocked"], plan=SELF_REQUEST), "E1"),
    "ext-provider": kind(w.PROVIDER, w.Provider.initial(kinds={
        "leafE2": kind(w.LEAF, w.Leaf.initial(plan=SVC_USER), "E2", grants=["env"]),
        "leafE3": kind(w.LEAF, w.Leaf.initial(), "E3")}, exposed=True), "E1"),
    "registry": kind(w.REGISTRY, w.Registry.initial(kinds={"leaf": kind(w.LEAF, w.Leaf.initial(), "E3")}), "E0"),
    "requester": kind(w.REQUESTER, w.Requester.initial(plan=REQUESTER), "E1"),
    "leaf": kind(w.LEAF, w.Leaf.initial(), "E1"),
}


def provisionings(h, x):
    """``(commit, child, spawn position, ρ or None, request)`` for each provisioning by ``x``."""
    out = []
    for c in h.of(x):
        for i, child in c.spawned.items():
            answers = [(via, v) for via, v in c.writes() if v[0] == "ok"]
            if answers:
                (via, v), = answers
                out.append((c, child, i, via, v[1]))
            else:  # external provisioning: an input taken in, no answer
                out.append((c, child, i, None, None))
    return out


def test_4_provisioning(system):
    s = system(bootstrap(ROOT_KINDS))
    creates = [["create", "prov", "provider"], ["create", "svc", "leaf"], ["create", "reg-A", "registry"],
               ["create", "ext", "ext-provider"]]
    s.submit(*[["send", r] for r in creates])
    s.await_answers(*creates)
    s.submit(["send", ["create", "req", "requester"]])
    s.await_answers(["create", "req", "requester"])
    D = dict(s.states()[ROOT][1]["D"])
    h0 = s.history(at_quiet=False)
    ids = {n: h0.creation_of_entry(D[n]) for n in D}
    P, EXT, REG_A, REQ, SVC = ids["prov"], ids["ext"], ids["reg-A"], ids["req"], ids["svc"]
    until(lambda: s.plan_done(REQ) and s.plan_done(P), 90, "the requester's and the provider's plans")
    # an external request (ρ = ext) through a deployment exposure of the provider (CEM K4)
    s.admin.set_exposure("ext", EXT)
    ext = s.server.external("ext")
    i2 = ext.submit("ext", codec.encode(["prov", "leafE2"]))
    i3 = ext.submit("ext", codec.encode(["prov", "leafE3"]))  # never E3: dropped
    ext_inputs = {i2: codec.encode(["prov", "leafE2"]), i3: codec.encode(["prov", "leafE3"])}
    until(lambda: ext.status("ext", i2)["status"] == "committed" and ext.status("ext", i3)["status"] == "committed",
          60, "the external requests taken")
    until(lambda: all(s.plan_done(x) for x in s.of_type(w.LEAF)) and s.quiet((EXT,)), 60, "quiet")
    h = s.history()
    state = {x: st for x, (_, st) in s.states().items()}

    # The requester's answers: five handovers by P, refusals by condition and by policy, none
    # for the request refused at intake.
    log = state[REQ]["log"]
    oks = [v for v in log if v[0] == "ok" and v[1][0] == "prov"]
    assert [v[1] for v in oks] == [["prov", "leaf0"], ["prov", "leaf1"], ["prov", "leaf2"], ["prov", "limited"],
                                   ["prov", "leaf0"], ["prov", "leaf"]]
    assert [v for v in log if v[0] == "refused"] == [["refused", ["prov", "limited"]], ["refused", ["prov", "nope"]]]
    assert state[P]["log"][-1][:2] == ["blocked", ["prov", "blocked"]]
    assert "blocked" not in state[P]["made"]

    # Every provisioning by P, by the external provider and by reg-A: V-1, V-2, V-2′.
    made = {}
    for x, policy in ((P, PROV), (EXT, ROOT_KINDS["ext-provider"]["init"]["kinds"]),
                      (REG_A, ROOT_KINDS["registry"]["init"]["kinds"])):
        before = h.of(x)[0].state_before[1]
        env = w.ep(before["env"][1]) if before["env"] and before["env"][0] == "endpoint" else None
        for c, child, i, rho, request in provisionings(h, x):
            if request:
                k = request[1]
            else:  # an external request: its kind is the input taken in by this commit
                (commit,) = [e["commit"] for e in s.server.transcript.events()
                             if "commit" in e and e["commit"]["record"] == c.index]
                k = codec.decode(ext_inputs[commit["inputs"][0]])[1]
            spec = policy[k]
            grants = [env if g == "env" else w.ep(g) for g in spec.get("grants", [])]
            ends = provisioning(h, c, child, i, rho, grants)
            s0 = child_typed(h, child, spec)
            env0 = {"E2": ["endpoint", w.ref(ends["f"][0])] if ends["f"] else None,
                    "E3": ["pending", w.ref(ends["h"])] if "h" in ends else None}[spec["env"]]
            assert s0["env"] == env0, "the environment clause (C6.1)"
            made[(x, child)] = (k, ends, rho)
    assert sorted(k for (x, _), (k, _, _) in made.items() if x == P) == sorted(
        ["leaf0", "leaf0", "leaf0", "leaf1", "leaf2", "limited"])  # incl. the self-request
    assert [k for (x, _), (k, _, rho) in made.items() if x == EXT] == ["leafE2"]
    assert all(rho is None for (x, _), (_, _, rho) in made.items() if x == EXT), "no handover to ext"

    # Refusals produce nothing; V-0 on every commit of P (none returns or closes); X1.
    assert refusals_inert(h, P) == 2
    retention(h, P)
    retention(h, EXT)
    # Acceptance: P accepts a prov(k) unless k is blocked at the read; reg-A accepts every lookup
    # and prov (Allow with no administrative endpoints).
    assert answers_grounded(h, P, lambda m, via, c: m[0] == "prov" and m[1] not in c.state_before[1]["blocked"]) == 6
    assert answers_grounded(h, REG_A, lambda m, via, c: m[0] in ("lookup", "prov")) == 1

    # A granted capability is usable: leaf1's request through f_k read by o(k̄) = Root, answered,
    # and the service it found answered it (Run A, arrived4, child_connected).
    granted = [x for (p, x), (k, _, _) in made.items() if k in ("leaf1", "leafE2")]
    assert len(granted) == 2
    for x in granted:
        assert [v[:2] for v in state[x]["log"]] == [["ok", ["lookup", "svc"]], ["re", "granted"]]
        f = w.ep(state[x]["env"][1])
        creating = h.creation(x)
        assert creating.after[f.dual] == ROOT, "the grant's far end is o(k̄) = Root"
        assert any((f.dual, ["lookup", "svc"]) in c.reads() for c in h.of(ROOT)), "read by o(k̄)"

    # The self-request (V-2′ self-target): P keeps the handover end g; its child's h is with P's g.
    mine = w.ep(state[P]["slots"]["mine"])
    assert s.owner(mine) == P
    (self_child,) = [x for (p, x), (k, ends, rho) in made.items() if p == P and ends.get("g") == mine]
    assert s.owner(mine.dual) == self_child

    # A child whose environment is a registry other than the provider's: g4 by substitution.
    g4 = w.ep(state[REQ]["slots"]["g4"])
    (sub_child,) = [x for (p, x), (_, ends, _) in made.items() if ends.get("g") == g4]
    env = state[sub_child]["env"]
    assert env[0] == "endpoint" and s.owner(w.ep(env[1]).dual) == REG_A

    # Run D: reg-A provisions ordinarily, hands the child over to the requester, leaves its table
    # unchanged; no entry designates the child's channels.
    (run_d,) = [(x, ends) for (p, x), (_, ends, _) in made.items() if p == REG_A]
    assert state[REG_A]["D"] == [] and s.owner(ends_g := run_d[1]["g"]) == REQ
    registry_invariants(h, REG_A)
    designated = {w.ep(q).chan for st in state.values() for _, q in st.get("D", [])}
    assert not {e.chan for e in s.owned_by(run_d[0])} & designated
    retention(h, REG_A)
    assert ends_g.dual in s.owned_by(run_d[0])
