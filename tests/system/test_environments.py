"""Scenarios 5 and 6 of core-realization.md §5: the initial environments E0–E3 (C6.1), and
delivery and acceptance by the four rows, a three-link chain, a registry child, a child working and
resting while pending, a raced second ``env``, and the composition unit (C6.4) as one statement."""

from __future__ import annotations

import witnesses as w
from core_checks import (acceptance_clause, allowed_at_read, answers_grounded, child_typed, deliveries,
                         delivered_to, hypothesis, persistent_access, provisioning, registry_invariants, retention)
from harness import ROOT, bootstrap, kind, until

# What the provider P makes (C4.1 Prov with C6.1's clause).
RELAY_PLAN = [["ask", "env", ["lookup", "prov"], "p"], ["ask", "p", ["prov", "leafE3"], "g"],
              ["deliver", "g", "inherit", "env"], ["call", "g", "link"]]
SELF_PLAN = [["ask", "env", ["lookup", "prov"], "p"],  # a lookup at itself: its table (C6.3)
             ["ask", "p", ["prov", "leafE3"], "g"], ["deliver", "g", "self", None], ["call", "g", "self"]]
FRAME_PLAN = [["ask", "env", ["lookup", "prov"], "p"],
              ["ask", "p", ["prov", "leafE3"], "g"], ["deliver", "g", "frame", None], ["call", "g", "frame"],
              ["ask", "p", ["prov", "leafE3"], "gr"],  # a raced second env (H2 violated)
              ["deliver", "gr", "frame", None], ["deliver", "gr", "frame", None]]
PROV = {
    "leafE2": kind(w.LEAF, w.Leaf.initial(), "E2", grants=["env"]),
    "leafE3": kind(w.LEAF, w.Leaf.initial(), "E3"),
    "relay": kind(w.REQUESTER, w.Requester.initial(plan=RELAY_PLAN), "E3"),
    "regE3": kind(w.REGISTRY, w.Registry.initial(), "E3"),
    # E0 by provisioning, with a non-empty table whose entry is a granted end (Run B, RInit)
    "reg0": kind(w.REGISTRY, w.Registry.initial(plan=SELF_PLAN), "E0", grants=["prov"], table=[["prov", 0]]),
}
REQUESTER = [
    ["ask", "env", ["lookup", "prov"], "p"],
    ["ask", "p", ["prov", "leafE2"], "e2"],  # E2
    ["ask", "p", ["prov", "reg0"], "r0"],  # E0 by provisioning; it then runs the Self row
    ["ask", "p", ["prov", "leafE3"], "g"], ["call", "g", "early"],  # served while pending
    ["deliver", "g", "inherit", "env"], ["call", "g", "late"],  # inheritance
    ["ask", "env", ["lookup", "env-0"], "r1"],
    ["ask", "p", ["prov", "leafE3"], "gs"], ["deliver", "gs", "subst", "r1"],  # substitution
    ["ask", "p", ["prov", "regE3"], "gr"], ["deliver", "gr", "inherit", "env"],  # a registry child
    ["ask", "p", ["prov", "relay"], "ga"], ["deliver", "ga", "inherit", "env"],  # A → B → C
]
ROOT_KINDS = {
    "provider": kind(w.PROVIDER, w.Provider.initial(kinds=PROV, plan=[["ask", "env", ["lookup", "prov"], "prov"]]),
                     "E1"),
    "registry": kind(w.REGISTRY, w.Registry.initial(), "E0"),  # E0 by Create
    "framer": kind(w.REGISTRY, w.Registry.initial(plan=FRAME_PLAN), "E1"),
    "leaf": kind(w.LEAF, w.Leaf.initial(), "E1"),  # E1 by Create
    "requester": kind(w.REQUESTER, w.Requester.initial(plan=REQUESTER), "E1"),
}


def made_by(h, provider):
    """child -> (provisioning commit, spawn position, kind, ρ)."""
    out = {}
    for c in h.of(provider):
        for i, child in c.spawned.items():
            ((rho, v),) = [(e, v) for e, v in c.writes() if v[0] == "ok"]
            out[child] = (c, i, v[1][1], rho)
    return out


def test_5_and_6_environments_delivery_acceptance(system):
    s = system(bootstrap(ROOT_KINDS))
    first = [["create", "prov", "provider"], ["create", "env-0", "registry"], ["create", "svc", "leaf"]]
    s.submit(*[["send", r] for r in first])
    s.await_answers(*first)
    D = dict(s.states()[ROOT][1]["D"])
    h0 = s.history(at_quiet=False)
    P, ENV0, SVC = (h0.creation_of_entry(D[n]) for n in ("prov", "env-0", "svc"))
    until(lambda: s.plan_done(P), 60, "the provider's lookup of itself")  # its grant for reg0
    s.submit(["send", ["create", "req", "requester"]], ["send", ["create", "framer", "framer"]])
    s.await_answers(["create", "req", "requester"], ["create", "framer", "framer"])
    D = dict(s.states()[ROOT][1]["D"])
    h0 = s.history(at_quiet=False)
    A, FR = h0.creation_of_entry(D["req"]), h0.creation_of_entry(D["framer"])

    def settled():
        st = s.states()
        return all(not v[1].get("plan") and v[1].get("wait") is None for v in st.values() if v[0] != w.USER)

    until(lambda: settled() and s.quiet(), 120, "every plan done")
    h = s.history()
    st = {x: v[1] for x, v in s.states().items()}
    made = made_by(h, P)
    kinds = {}
    for child, (c, i, k, rho) in made.items():
        kinds.setdefault(k, []).append(child)
        ends = provisioning(h, c, child, i, rho, [w.ep(st[P]["slots"]["prov"])] if k == "reg0"
                            else [w.ep(h.of(P)[0].state_before[1]["env"][1])] if k == "leafE2" else [])
        s0 = child_typed(h, child, PROV[k])
        made[child] = (c, i, k, rho, ends, s0)

    # ---- scenario 5: E0–E3 ----
    # E0 by Create: Self after the creating commit.
    assert h.states[ENV0][1]["env"] == ["self"] == child_typed(h, ENV0, ROOT_KINDS["registry"])["env"]
    # E1 by Create: Endpoint(ē), the child's spawn end, owned by it after the creating commit.
    for x, k in ((SVC, "leaf"), (P, "provider"), (A, "requester"), (FR, "framer")):
        c = h.creation(x)
        env = w.ep(child_typed(h, x, ROOT_KINDS[k])["env"][1])
        spawn = c.steps[h.created[x][1] - 1]
        assert env == w.Endpoint(spawn.chan, spawn.sign).dual, "Endpoint(ē), the child's spawn end"
        assert c.after[env] == x and c.after[env.dual] == ROOT
    # E2 by a provider grant: Endpoint(f_k), owned after the creating commit, far end o(k̄) = Root.
    (e2,) = kinds["leafE2"]
    c, _, _, _, ends, s0 = made[e2]
    assert s0["env"] == ["endpoint", w.ref(ends["f"][0])] and c.after[ends["f"][0]] == e2
    assert c.after[ends["f"][0].dual] == ROOT
    # E0 by provisioning of a registry child with a non-empty table {prov ↦ f_k}: R-1 from the
    # creating commit (RInit established by it, Run B); its entry's far end is P's.
    (r0,) = kinds["reg0"]
    c, _, _, _, ends, s0 = made[r0]
    assert s0["env"] == ["self"] and s0["D"] == [["prov", w.ref(ends["f"][0])]]
    assert c.after[ends["f"][0]] == r0 and c.after[ends["f"][0].dual] == P
    registry_invariants(h, r0)
    # E3: Pending(h) in s₀, the child's handover end; Endpoint(d) after acceptance; d owned
    # after the delivery commit. An external request never yields E3 (scenario 4).
    for child, (c, i, k, rho, ends, s0) in made.items():
        if PROV[k]["env"] == "E3":
            assert s0["env"] == ["pending", w.ref(ends["h"])]

    # ---- scenario 6: the four rows, the chain, a registry child, pending work ----
    dls = {x: deliveries(h, x) for x in st if st[x] is not None and h.states[x][0] != w.USER}
    by_child = {}
    for x, ds in dls.items():
        for dl in ds:
            (child,) = [b for b, m in made.items() if m[4].get("g") == dl.g]
            by_child.setdefault(child, []).append((x, dl))
    # inheritance (A's environment is Root), substitution (into env-0), Self (r0), framing (FR)
    g = w.ep(st[A]["slots"]["g"])
    (inh,) = [b for b, m in made.items() if m[4].get("g") == g]
    (sub,) = [b for b, m in made.items() if m[4].get("g") == w.ep(st[A]["slots"]["gs"])]
    (regc,) = kinds["regE3"]
    (self_child,) = [b for b, m in made.items() if m[4].get("g") == w.ep(st[r0]["slots"]["g"])]
    (frame_child,) = [b for b, m in made.items() if m[4].get("g") == w.ep(st[FR]["slots"]["g"])]
    (raced,) = [b for b, m in made.items() if m[4].get("g") == w.ep(st[FR]["slots"]["gr"])]
    (B,) = kinds["relay"]
    (C,) = [b for b, m in made.items() if m[4].get("g") == w.ep(st[B]["slots"]["g"])]
    expect = {inh: ROOT, sub: ENV0, regc: ROOT, self_child: r0, frame_child: FR, B: ROOT, C: ROOT}
    for child, registry in expect.items():
        ((requester, dl),) = by_child[child]
        delivered_to(h, dl, registry)  # X4.1
        d = persistent_access(h, child, registry, dl.commit.index)  # X4.2
        assert d == dl.d
        acceptance_clause(h, child)
    assert {by_child[x][0][1].row for x in (self_child, frame_child)} == {"self/frame"}
    # the chain A → B → C, each delivering by inheritance: reg(C) = reg(B) = reg(A) = Root
    assert h.owners[w.ep(st[A]["env"][1]).dual] == ROOT
    assert [v[:2] for v in st[B]["log"] if v[0] == "re"] == [["re", "link"]]
    # acceptance by a registry child: d ∈ Res
    assert st[regc]["env"][1] in st[regc]["res"]
    registry_invariants(h, regc)
    # a child doing other work while pending: it answered "early" from Pending(h); Pending is
    # committed state; and pending children rested ([impl]: offered again after delivery)
    early = [c for c in h.of(inh) if any(v[:2] == ["re", "early"] for _, v in c.writes())]
    assert early and early[0].state_after[1]["env"][0] == "pending"
    assert [v[:2] for v in st[A]["log"] if v[0] == "re"] == [["re", "early"], ["re", "late"]]
    rested = [c for b, m in made.items() if m[5]["env"] and m[5]["env"][0] == "pending" for c in h.of(b)
              if c.steps == [] and c.state_after[1]["env"][0] == "pending"]
    assert rested, "some pending child rested"
    # the raced second env (H2 violated): the acceptance clause holds all the same; the child
    # accepted one d, keeps the other unused, and the other d̄ stays with the requester (X4.4)
    ((_, d1), (_, d2)) = by_child[raced]
    acceptance_clause(h, raced)
    accepted = w.ep(st[raced]["env"][1])
    other = d2.d if accepted == d1.d else d1.d
    assert accepted in (d1.d, d2.d) and h.owners[other] == raced and h.owners[other.dual] == FR
    assert any(v[0] == "env-ignored" for v in st[raced]["log"])

    # ---- C6.4: the composition unit as one statement, for A, Root, P and inh ----
    p_ref = st[A]["slots"]["p"]
    gL = w.ep(p_ref)
    jR = next(c for c in h.of(ROOT) for _, v in c.writes() if v == ["ok", ["lookup", "prov"], [p_ref]])
    jL = next(c for c in h.of(A) if (w.ep(st[A]["env"][1]), ["ok", ["lookup", "prov"], [p_ref]]) in c.reads())
    j2, _, _, _, ends, s0 = made[inh]
    jP = next(c for c in h.of(A) if any(v[:2] == ["ok", ["prov", "leafE3"]] and v[2] == [w.ref(g)]
                                         for _, v in c.reads()))
    ((_, dl),) = by_child[inh]
    acc = next(c for c in h.of(inh) if c.state_after[1]["env"][0] == "endpoint")
    # hypotheses: the order jR < jL ≤ j₂ < jP ≤ j4 ≤ j5; A keeps gL to jP; LookupConditions
    # (A holds its end, P holds the entry's far end at jR); ProvisioningConditions (E3, no env on g
    # in the provisioning commit, nothing else moved)
    hypothesis(jR.index < jL.index <= j2.index < jP.index <= dl.commit.index <= acc.index, "C6.4: the order")
    hypothesis(all(c.after[gL] == A for c in h.commits if jR.index <= c.index <= jP.index), "C6.4: A keeps g_L")
    hypothesis(jR.before[w.ep(st[A]["env"][1])] == A and jR.before[w.ep(D["prov"]).dual] == P,
               "C6.4: LookupConditions")
    hypothesis(s0["env"] == ["pending", w.ref(ends["h"])]
               and not [v for e, v in j2.writes() if e == g and v[0] == "env"], "C6.4: ProvisioningConditions")
    # conclusion at the end: B created by the provisioning commit with typed data allowed by Prov,
    # A holds g, B holds ḡ, B has persistent access to Root through d
    assert h.creation(inh) is j2 and child_typed(h, inh, PROV["leafE3"])
    assert h.owners[g] == A and h.owners[g.dual] == inh
    persistent_access(h, inh, ROOT, dl.commit.index)

    # The roles' contracts on the same history.
    retention(h, P)
    answers_grounded(h, P, allowed_at_read)
    answers_grounded(h, ROOT, allowed_at_read)
    registry_invariants(h, ROOT)
