"""Program-level checks of Core statements on the retained journal (core-realization.md §1, §5):
an ownership replay of the history, independent of the Engine and the oracle, and one function per
statement. Each conditional statement checks its hypotheses first and reports a failed
hypothesis apart from a failed conclusion ("Hypotheses first", §5)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from entelia import codec
from entelia.wire import Close, Comp, Dup, Endpoint, Init, Payload, Read, Spawn, Write, Xfer

import witnesses as w


class HypothesisFailed(AssertionError):
    """The statement's hypotheses do not hold on this history: outside the statement, not a
    violation of it."""


def decoded(p: Payload) -> list[Any]:
    out = []
    for m, c in p.items():
        try:
            out += [codec.decode(m)] * c
        except codec.EncodingError:
            pass
    return out


@dataclass
class Commit:
    index: int
    generation: int
    actor: str
    steps: list
    before: dict[Endpoint, str]  # owners at the start of the commit
    after: dict[Endpoint, str]  # owners at its end
    state_before: tuple[str, Any] | None
    state_after: tuple[str, Any] | None  # the committed state (None after term)
    spawned: dict[int, str]  # step position -> the new executor

    def child(self, i: int) -> str:
        return self.spawned[i]

    def owned(self, x: str, when: str = "after") -> set[Endpoint]:
        m = self.after if when == "after" else self.before
        return {e for e, o in m.items() if o == x}

    def ops(self) -> list[str]:
        return [type(s).__name__.lower() for s in self.steps]

    def writes(self) -> list[tuple[Endpoint, Any]]:
        return [(s.ep, v) for s in self.steps if isinstance(s, Write) for v in decoded(s.value)]

    def reads(self) -> list[tuple[Endpoint, Any]]:
        """``(reader's endpoint, message)``: a realized read names the endpoint whose payload is
        read, the dual of the reader's (api.md §2.4)."""
        return [(s.ep.dual, v) for s in self.steps if isinstance(s, Read) for v in decoded(s.value)]


class History:
    """The retained history with the owner of every endpoint before and after each commit
    (Rules 5.4–5.6, 4.14: spawn, dup, xfer, close), and each executor's committed state."""

    def __init__(self, m0: dict, records: list[dict]) -> None:
        owners: dict[Endpoint, str] = {}
        for c in m0["channels"]:
            owners[Endpoint(Init(c["id"]), "+")] = f"gen:{c['plus']['owner']}"
            owners[Endpoint(Init(c["id"]), "-")] = f"gen:{c['minus']['owner']}"
        states = {f"gen:{e['id']}": codec.decode_typed(Payload.from_json(e["data"])) for e in m0["executors"]}
        self.created: dict[str, tuple[int, int]] = {}  # executor -> (record index, step position)
        self.commits: list[Commit] = []
        from entelia.wire import step_from_json
        for r in records:
            steps = [step_from_json(s) for s in r["steps"]]
            before = dict(owners)
            x = r["actor"]
            spawned = {}
            for i, (s, raw) in enumerate(zip(steps, r["steps"]), 1):
                if isinstance(s, Spawn):
                    child = raw["child"]  # the realized step's creation identity
                    spawned[i] = child
                    self.created[child] = (r["index"], i)
                    states[child] = codec.decode_typed(s.init)
                    owners[Endpoint(s.chan, s.sign)] = x
                    owners[Endpoint(s.chan, s.sign).dual] = child
                elif isinstance(s, Dup):
                    far = owners[s.via.dual]
                    owners[Endpoint(s.chan, s.sign)] = x
                    owners[Endpoint(s.chan, s.sign).dual] = far
                elif isinstance(s, Xfer):
                    owners[s.ep] = owners[s.via.dual]
                elif isinstance(s, Close):
                    owners.pop(Endpoint(s.chan, "+"))
                    owners.pop(Endpoint(s.chan, "-"))
            state_before = states.get(x)
            comps = [s for s in steps if isinstance(s, Comp)]
            if steps and type(steps[-1]).__name__ == "Term":
                states[x] = None
            elif comps:
                states[x] = codec.decode_typed(comps[-1].data)
            self.commits.append(Commit(r["index"], r["generation"], x, steps, before, dict(owners),
                                       state_before, states.get(x), spawned))
        self.owners = owners
        self.states = states

    def of(self, x: str) -> list[Commit]:
        return [c for c in self.commits if c.actor == x]

    def at(self, index: int) -> Commit:
        return next(c for c in self.commits if c.index == index)

    def creation_of_entry(self, q: Any) -> str:
        """The executor spawned with the dual of ``q`` (a Create's entry)."""
        e = w.ep(q)
        return next(child for c in self.commits for i, child in c.spawned.items()
                    if Endpoint(c.steps[i - 1].chan, c.steps[i - 1].sign) == e)

    def creation(self, child: str) -> Commit:
        return self.at(self.created[child][0])

    def moved_after(self, e: Endpoint, index: int) -> bool:
        """``e`` transferred by a commit after ``index`` (NoOtherMove / NoMoveAfter)."""
        return any(isinstance(s, Xfer) and s.ep == e for c in self.commits if c.index > index for s in c.steps)


# ---- C3.4 X1: answers grounded ---------------------------------------------------------------------


def answers_grounded(h: History, x: str, accepted) -> int:
    """Every ok-answer ``x`` writes through ``c̄`` has a read of its request through the same
    ``c̄`` in the same or an earlier commit, accepted by the policy (``accepted(request, via,
    commit of the read)``, on the state before that commit), and its
    effects in a commit between the two (here: the answering commit). Returns the number of
    ok-answers checked."""
    mine = h.of(x)
    checked = 0
    for j, c in enumerate(mine):
        for via, v in c.writes():
            if not (isinstance(v, list) and v and v[0] == "ok"):
                continue
            m, refs = v[1], v[2]
            reads = [d for d in mine[: j + 1] if (via, m) in d.reads()]
            assert reads, f"{x}: ok-answer {v} at {c.index} without a read of its request through {via}"
            assert any(accepted(m, via, d) for d in reads), f"{x}: {m} answered but not accepted through {via}"
            effects(h, c, m, refs, via)
            checked += 1
    return checked


def effects(h: History, c: Commit, m: list, refs: list, via: Endpoint) -> None:
    """``ResultOf`` of contracts R and P in the answering commit ``c`` (C5.2(2)(3), C4.2)."""
    kind = m[0]
    before_D = dict(c.state_before[1]["D"]) if c.state_before and "D" in c.state_before[1] else {}
    after_D = dict(c.state_after[1]["D"]) if c.state_after and "D" in c.state_after[1] else {}
    spawns = [(i, s) for i, s in enumerate(c.steps, 1) if isinstance(s, Spawn)]
    if kind == "create":
        assert len(spawns) == 1 and refs == [], (c.index, m)
        q = Endpoint(spawns[0][1].chan, spawns[0][1].sign)
        assert after_D.get(m[1]) == w.ref(q), f"create {m} records the spawn end ({c.index})"
    elif kind == "register":
        f = w.ep(m[2])
        assert after_D.get(m[1]) == m[2] and c.after.get(f) == c.actor, f"register {m} ({c.index})"
        assert m[2] not in c.state_after[1]["res"]
    elif kind == "unregister":
        assert m[1] not in after_D, f"unregister {m} ({c.index})"
    elif kind == "lookup":
        (g,) = [w.ep(r) for r in refs]
        q = [w.ep(r) for r in (before_D.get(m[1]), after_D.get(m[1])) if r is not None]
        dups = [s for s in c.steps if isinstance(s, Dup) and Endpoint(s.chan, s.sign) == g]
        assert len(dups) == 1 and dups[0].via in q, f"lookup {m}: a dup across the entry ({c.index})"
        assert Xfer(g, via) in c.steps, f"lookup {m}: the new end over {via} ({c.index})"
    elif kind == "prov":
        (g,) = [w.ep(r) for r in refs]
        assert len(spawns) == 1, (c.index, m)
        q = Endpoint(spawns[0][1].chan, spawns[0][1].sign)
        assert Dup(q, g.chan, g.sign) in c.steps and Xfer(g, via) in c.steps, f"prov {m} handover ({c.index})"
    else:
        raise AssertionError(f"an ok-answer to {m}, not a request of this role")


# ---- registries (C5.1, C5.2) ------------------------------------------------------------------------


def registry_invariants(h: History, x: str) -> None:
    """R-1 (entries owned), R-3 (distinct names, no reserved entry) from the creating commit
    (RInit established by it) and after every commit of ``x``; other executors' commits cannot
    take its endpoints (Theorem 5.10), which the ownership replay confirms at the end."""
    if x in h.created:
        c0 = h.creation(x)
        s0 = codec.decode_typed(c0.steps[h.created[x][1] - 1].init)[1]
        assert all(c0.after.get(w.ep(q)) == x for _, q in s0["D"]), "RInit: entries given by the creating commit"
        assert len({n for n, _ in s0["D"]}) == len(s0["D"]) and all(q not in s0["res"] for _, q in s0["D"])
    for _, q in (h.states[x][1]["D"] if h.states.get(x) else []):
        assert h.owners.get(w.ep(q)) == x, "R-1 now"
    for c in h.of(x):
        if c.state_after is None:
            continue
        s = c.state_after[1]
        names = [n for n, _ in s["D"]]
        assert len(names) == len(set(names)), f"R-3: duplicate names at {c.index}"
        assert all(q not in s["res"] for _, q in s["D"]), f"R-3: a reserved entry at {c.index}"
        for n, q in s["D"]:
            assert c.after.get(w.ep(q)) == x, f"R-1: entry {n} not owned by {x} after {c.index}"


def retention(h: History, x: str, commits=None) -> int:
    """R-2 / V-0: ``x`` owns after each commit every endpoint it owned before it."""
    n = 0
    for c in commits if commits is not None else h.of(x):
        lost = c.owned(x, "before") - c.owned(x, "after")
        assert not lost, f"retention: {x} gave away {lost} at {c.index}"
        n += 1
    return n


def additions_accepted(h: History, x: str, accepted) -> None:
    """R-4 / C5.2(2): every entry a commit of ``x`` adds is assigned, injectively, an accepted read
    of a ``create``/``register`` for it, in that commit or an earlier one."""
    reads: list[tuple[int, Endpoint, list]] = []
    used: set[int] = set()
    for c in h.of(x):
        for via, v in c.reads():
            if isinstance(v, list) and v and v[0] in ("create", "register") and accepted(v, via):
                reads.append((c.index, via, v))
        before = {n for n, _ in c.state_before[1]["D"]} if c.state_before else set()
        after = dict(c.state_after[1]["D"]) if c.state_after else {}
        for n in after.keys() - before:
            k = next((k for k, (_, _, v) in enumerate(reads) if k not in used and v[1] == n
                      and (v[0] == "create" or v[2] == after[n])), None)
            assert k is not None, f"R-4: entry {n} added at {c.index} without an accepted request"
            used.add(k)


def refusals_inert(h: History, x: str) -> int:
    """A commit that writes ``refused`` and no ok-answer transfers nothing and creates nothing, and
    leaves the table unchanged (C4.1 refusal, C4.2)."""
    n = 0
    for c in h.of(x):
        answers = [v[0] for _, v in c.writes() if isinstance(v, list) and v and v[0] in ("ok", "refused")]
        if "refused" in answers and "ok" not in answers:
            assert not any(isinstance(s, (Xfer, Spawn, Dup)) for s in c.steps), f"refusal at {c.index} moves"
            if c.state_before and "D" in c.state_before[1]:
                assert c.state_before[1]["D"] == c.state_after[1]["D"], f"refusal at {c.index} changes D"
            n += 1
    return n


def lookup_connects(h: History, registry: str, c: Commit, g_ref: Any, entry: Any) -> None:
    """R-5: after the lookup commit ``c``, the owner of ``p̄`` at the commit holds an endpoint whose
    dual is owned by the owner of ``q̄`` at the commit."""
    g = w.ep(g_ref)
    q = w.ep(entry)
    (p,) = [s.via for s in c.steps if isinstance(s, Xfer) and s.ep == g]
    assert c.after[g] == c.before[p.dual], "R-5: the requester holds g"
    assert c.after[g.dual] == c.before[q.dual], "R-5: the dual is the service's"


# ---- providers (C4.1, C4.2) -------------------------------------------------------------------------


def provisioning(h: History, c: Commit, child: str, spawn_at: int, rho: Endpoint | None,
                 grants: list[Endpoint]) -> dict:
    """V-1, V-2 and V-2′ for the child spawned at position ``spawn_at`` of ``c``: the endpoints
    given to it are exactly ``ē``, ``h`` (unless external) and the ``f_k``, with their
    counterparts as V-2′ says (under its hypotheses, checked first). Returns the child's ends."""
    s = c.steps[spawn_at - 1]
    q = Endpoint(s.chan, s.sign)
    provider = c.actor
    fs = []
    for k in grants:
        found = [d for d in c.steps if isinstance(d, Dup) and d.via == k
                 and Xfer(Endpoint(d.chan, d.sign), q) in c.steps and Endpoint(d.chan, d.sign) not in fs]
        assert found, f"a grant across {k} transferred over q ({c.index})"
        fs.append(Endpoint(found[0].chan, found[0].sign))  # grants across one k, in step order
    hand = [d for d in c.steps if isinstance(d, Dup) and d.via == q]
    # hypotheses (NoOtherMove for q, the access ends, k̄, ρ̄; NoMoveAfter for g): in this commit, only
    # the steps of S move them
    moved = [st.ep for st in c.steps if isinstance(st, Xfer)]
    if q in moved or any(moved.count(f) != 1 for f in fs) or any(k.dual in moved for k in grants) \
            or (rho is not None and rho.dual in moved):
        raise HypothesisFailed("V-2′: NoOtherMove for q, the access ends, k̄ or ρ̄")
    expected = {q.dual, *fs}
    out = {"q": q, "f": fs}
    if rho is not None:
        (d,) = hand
        g = Endpoint(d.chan, d.sign)
        if moved.count(g) != 1:
            raise HypothesisFailed("V-2′: g moved again after its transfer (NoMoveAfter)")
        expected.add(g.dual)
        out["g"], out["h"] = g, g.dual
        assert c.after[g] == c.before[rho.dual], "V-2′: h's counterpart is o(ρ̄) at the start"
    else:
        assert not hand, "external provisioning hands nothing over"
    assert c.owned(child) == expected, f"V-2: {child} owns {c.owned(child)}, not {expected}"
    assert c.after[q] == provider, "V-2′: ē's counterpart is the provider"
    for k, f in zip(grants, fs):
        assert c.after[f.dual] == c.before[k.dual], "V-2′: f_k's counterpart is o(k̄)"
    return out


def child_typed(h: History, child: str, spec: dict) -> Any:
    """V-1: a new executor whose typed initial state is the policy's, an initial state of its type."""
    t, s0 = codec.decode_typed(h.creation(child).steps[h.created[child][1] - 1].init)
    assert t == spec["type"]
    program = w.TYPES[t]
    program.check_initial(s0)
    assert {k: v for k, v in s0.items() if k not in ("env", "res", "D")} == \
        {k: v for k, v in spec["init"].items() if k not in ("env", "res", "D")}, "s₀ is the policy's"
    return s0
