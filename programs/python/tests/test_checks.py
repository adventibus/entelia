"""The contract checkers find violations (they are not vacuous): each is fed a history with one
injected fault."""

import copy

from entelia_std import checks


def snap(states: dict, channels: dict | None = None) -> checks.Snapshot:
    s = checks.Snapshot({"executors": {}, "channels": channels or {}})
    s.states = copy.deepcopy(states)
    return s


def ref(x, sign):
    return {"chan": {"alloc": [x, 0, 1]}, "sign": sign}


def chan(plus, minus):
    return {"+": {"owner": plus, "h": []}, "-": {"owner": minus, "h": []}}


DONE = {"via": ref(1, "-"), "key": 0, "req": {"op": "run", "argv": ["x"]}, "st": "done", "out": {"ok": {}}, "x": 1}


def test_tool_records():
    a = snap({"s": ("std.sandbox", {"record": []})})
    b = snap({"s": ("std.sandbox", {"record": [DONE]})})  # entered as done: H_NR's precondition broken
    assert any("not as an intent" in v for v in checks.tool_records([a, b]))
    c = snap({"s": ("std.sandbox", {"record": [{**DONE, "out": {"ok": {"other": 1}}}]})})
    assert any("changed" in v for v in checks.tool_records([b, c]))
    assert any("removed" in v for v in checks.tool_records([b, a]))


def user(**requests):
    return {"principal": "alice", "alias": "session.a", "requests": requests, "r": None, "ui": None}


def test_ingress():
    r = {"digest": "d", "status": "done", "out": {"ok": {}}}
    a = snap({"u": ("std.session", user(k=r))})
    assert any("went back" in v for v in checks.ingress([a, snap({"u": ("std.session", user(k={**r, "status": "accepted"}))})]))
    assert any("changed" in v for v in checks.ingress([a, snap({"u": ("std.session", user(k={**r, "digest": "e"}))})]))
    assert any("removed" in v for v in checks.ingress([a, snap({"u": ("std.session", user())})]))


def test_table_and_confinement():
    u1 = {**user(), "r": ref(1, "+"), "ui": None}
    u2 = {**user(), "principal": "bob", "alias": "session.b", "r": ref(2, "+"), "ui": None}
    states = {"u1": ("std.session", u1), "r1": ("std.registry", {"D": [["sandbox", ref(9, "+"), "dup"]]}),
              "u2": ("std.session", u2), "r2": ("std.registry", {"D": []}),
              "w": ("std.workspace", {"scopes": [[ref(4, "-"), "/users/bob", "rw"]]})}
    channels = {"alloc:1:0:1": chan("u1", "r1"), "alloc:2:0:1": chan("u2", "r2"),
                "alloc:3:0:1": chan("r1", "u2"), "alloc:4:0:1": chan("r1", "w")}
    s = snap(states, channels)
    assert checks.sessions(s) == {"u1": "alice", "r1": "alice", "u2": "bob", "r2": "bob"}
    assert any("'sandbox' not allowed" in v for v in checks.table_granted([s], lambda p, a: False))
    found = checks.confinement([s])
    assert any("joins sessions of alice and bob" in v for v in found)
    assert any("/users/bob reachable from alice" in v for v in found)


def test_member_records():
    e = ref(7, "-")  # the registry's end; the member's environment end is its dual
    states = {"r": ("std.registry", {"members": [e]}), "a": ("std.agent", {"env": {"endpoint": ref(7, "+")}})}
    channels = {"alloc:7:0:1": chan("a", "r")}
    assert checks.member_records([snap(states, channels)]) == []
    states["a"] = ("std.agent", {"env": {"pending": ref(8, "-")}})  # not its parent: a stale record
    assert any("is not a member" in v for v in checks.member_records([snap(states, channels)]))


def test_acyclic():
    states = {"a": ("std.registry", {"env": {"endpoint": ref(1, "+")}}),
              "b": ("std.registry", {"env": {"endpoint": ref(2, "+")}})}
    channels = {"alloc:1:0:1": chan("a", "b"), "alloc:2:0:1": chan("b", "c")}
    assert checks.acyclic([snap(states, channels)]) == []
    channels["alloc:2:0:1"] = chan("b", "a")
    assert any("cycle" in v for v in checks.acyclic([snap(states, channels)]))
