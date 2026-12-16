"""Level 2, the Standard Program Model (sdk.md §4, Core C9; verification.md §8a).

Local tests call ``translate`` on hand-built views and compare the steps with C9.3 exactly. Server
tests run sample programs (``standard_programs.py``) on a Worker against a real server with the
SDK's checks on; every transition they make is recorded and replayed on the oracle when the test
ends (``start_server(...)``), and every response is checked against the API document.
"""

from __future__ import annotations

import itertools
import json
import random
import signal
import subprocess
import sys
import time
from pathlib import Path

import pytest

from entelia import codec
from entelia.errors import ProgramError
from entelia.execution import Execution, IllegalStep
from entelia.program import (
    NOT_DECODED,
    ChannelEvent,
    DefaultSchedule,
    StandardProgram,
    StateAfter,
    Transition,
    check_spawn,
    run_standard,
    translate,
)
from entelia.wire import (
    Alloc,
    Comp,
    Init,
    Payload,
    Read,
    Spawn,
    Term,
    View,
    Write,
    minus,
    plus,
    step_from_json,
)
from entelia.worker import Backoff, Worker

from . import standard_programs as sp
from .programs import TEST_ISOLATION
from .standard_programs import (
    SPY,
    BadDoor,
    BatchInbox,
    Child,
    Collect,
    Door,
    ExternalFirstInbox,
    Idle,
    Inbox,
    Ledger,
    Lossy,
    Parent,
    Picky,
    Ticker,
    Worklist,
    m0,
    text,
)

FAST = {"wait_ms": 500, "backoff": Backoff(0.02, 0.2), "error_retry_ms": 100, "max_error_retry_ms": 200,
        "isolation": TEST_ISOLATION}
HERE = Path(__file__).resolve().parent


# ---- helpers ------------------------------------------------------------------------------------------


def until(condition, timeout: float = 30.0, what: str = "") -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        assert time.monotonic() < deadline, f"timed out: {what}"
        time.sleep(0.05)


def states(admin) -> dict[str, object]:
    out = {}
    for e in admin.executors():
        decoded = codec.decode_typed(Payload.from_json(e["data"]))
        out[e["executor"]] = decoded
    return out


def quiet(admin) -> bool:
    return not admin.executable() and not admin.rights()


def run(server, programs, done=None, *, timeout: float = 30.0, **kw) -> Worker:
    """A Worker with ``programs`` until ``done(admin)`` (default: nothing executable, no right)."""
    admin = server.admin()
    w = Worker(server.url, programs, client=server.engine(), **{**FAST, **kw})
    t = w.start()
    try:
        until(lambda: (done or quiet)(admin), timeout, "the programs finish")
    finally:
        w.stop()
        t.join(15)
    return w


def commits(server, executor: str) -> list[dict]:
    """This executor's commits as the Worker sent them (from the recorder), in record order;
    ``steps`` parsed."""
    events = server.recorder.commits()
    mine = sorted((c for c in events if c["executor"] == executor), key=lambda c: (c["generation"], c["record"]))
    for c in mine:
        c["parsed"] = [step_from_json(s) for s in c["steps"]]
    return mine


def typed(program, x) -> Payload:
    return codec.typed(program.type, x)


def expansion(program, commit) -> list:
    """The states the commit's ``comp`` steps write, in order (decoding the typed state)."""
    out = []
    for step in commit["parsed"]:
        if isinstance(step, Comp):
            decoded = codec.decode_typed(step.data)
            if decoded is not None and decoded[0] == program.type:
                out.append(decoded[1])
    return out


E, F = Init(0), Init(1)


def view(program, x, endpoints=None) -> View:
    return View(typed(program, x), endpoints or {})


# ---- translation (C9.3), locally -----------------------------------------------------------------


@pytest.mark.parametrize("final", [0, "", [], None], ids=repr)
def test_translation_structure_and_falsy_final_state(final):
    """``[read, comp]`` per channel event, the fragment, then the final ``comp`` of ``t.state``,
    even when falsy; ``admit`` and ``handle`` see the same pre-event view."""
    program = type("FalsyCollect", (Collect,), {"type": "sp.collect", "final": final})()
    incoming = Payload.of("a", "b", "c")
    v = view(program, [], {minus(E): incoming})
    SPY.calls.clear()
    c = translate(program, v, x=7, n=0)
    a, b, cc = Payload.of("a"), Payload.of("b"), Payload.of("c")
    assert c.kind == "step" and c.inputs == []
    assert c.steps == [
        Read(minus(E), Payload.of("b", "c"), a), Comp(typed(program, ["a"])),
        Read(minus(E), cc, b), Comp(typed(program, ["a", "b"])),
        Read(minus(E), Payload.zero, cc), Comp(typed(program, ["a", "b", "c"])),
        Comp(typed(program, final)),
    ]
    assert c.states == [[], ["a"], ["a", "b"], ["a", "b", "c"], final]
    admits, handles = SPY.of("sp.collect", "admit"), SPY.of("sp.collect", "handle")
    assert [h[4] for h in handles] == [a[4] for a in admits]  # the same view for admit and handle
    pre = [v.endpoints[minus(E)], Payload.of("b", "c"), cc]
    for (_, _, x, event, seen), incoming_before in zip(handles, pre, strict=True):
        assert seen.data == typed(program, x) and seen.endpoints[minus(E)] == incoming_before


def test_no_transition_keeps_x_k_and_a_handler_only_commit():
    program = Collect()
    c = translate(program, view(program, [], {minus(E): Payload.of("a", "b")}), x=1, n=0)
    assert c.steps[-1] == Comp(typed(program, ["a", "b"])) and len(c.steps) == 5


def test_neither_rest_nor_step():
    collect, inbox = Collect(), Inbox()
    assert translate(collect, view(collect, ["z"]), x=1, n=0).kind == "rest"
    assert translate(inbox, view(inbox, {"total": 0, "words": []}), x=1, n=0).kind == "none"


def test_transition_only_also_keeping_the_state_is_a_step():
    class Keep(StandardProgram):
        type = "sp.keep"

        def transition(self, view, x):
            return Transition(x)

        def rest(self, view, x):
            return True

    keep = Keep()
    c = translate(keep, view(keep, 4), x=1, n=0)
    assert (c.kind, c.steps) == ("step", [Comp(typed(keep, 4))])

    class PreferRest(DefaultSchedule):
        def prefer_rest(self, view, x):
            return True

    keep.schedule = PreferRest()
    assert translate(keep, view(keep, 4), x=1, n=0).kind == "rest"


def test_typed_input_and_mixed_intake():
    inbox = Inbox()
    v = view(inbox, {"total": 0, "words": []}, {minus(E): Payload.of("w")})
    SPY.calls.clear()
    c = translate(inbox, v, x=1, n=0, inputs=[(10, b"junk"), (11, b"n:5"), (12, b"n:7")])
    assert c.inputs == [11, 12]  # junk is never offered
    s1, s2, s3 = ({"total": 0, "words": ["w"]}, {"total": 5, "words": ["w"]}, {"total": 12, "words": ["w"]})
    assert c.steps == [Read(minus(E), Payload.zero, Payload.of("w")), Comp(typed(inbox, s1)),
                       Comp(typed(inbox, s2)), Comp(typed(inbox, s3)), Comp(typed(inbox, s3))]
    events = [h[3] for h in SPY.of("sp.inbox")]
    assert [e.value for e in events[1:]] == [5, 7]  # decoded
    # Each handler sees the view after the previous intake.
    assert [h[4].data for h in SPY.of("sp.inbox")] == [typed(inbox, {"total": 0, "words": []}),
                                                       typed(inbox, s1), typed(inbox, s2)]


def test_a_batch_schedule_reads_several_occurrences_at_once():
    batch = BatchInbox()
    v = view(batch, {"total": 0, "words": []}, {minus(E): Payload.of("x", "y", "x")})
    c = translate(batch, v, x=1, n=0)
    after = {"total": 0, "words": ["x", "x", "y"]}
    assert c.steps == [Read(minus(E), Payload.zero, Payload.of("x", "x", "y")), Comp(typed(batch, after)),
                       Comp(typed(batch, after))]


def test_external_first_schedule():
    program = ExternalFirstInbox()
    v = view(program, {"total": 0, "words": []}, {minus(E): Payload.of("w")})
    c = translate(program, v, x=1, n=0, inputs=[(3, b"n:1")])
    assert isinstance(c.steps[0], Comp) and isinstance(c.steps[1], Read)


def test_graph_invariant_projection_and_codec_checks():
    door = Door()
    x0 = door.make_initial()
    v = view(door, x0, {minus(E): Payload.of("open", "junk"), plus(F): Payload.zero})
    c = translate(door, v, x=1, n=0)
    controls = [s["ctl"] for s in c.states]
    assert controls == ["closed", "closed", "open", "closed"]  # junk kept (P-4), open, then closed
    assert c.steps[-3:] == [Comp(typed(door, c.states[-2]) + Payload.of("closed")),
                            Write(plus(F), typed(door, c.states[-2]), Payload.of("closed")),
                            Comp(typed(door, c.states[-1]))]
    bad = BadDoor()
    with pytest.raises(ProgramError, match="handler edge 'closed' -> 'jammed' outside the graph"):
        translate(bad, view(bad, x0, {minus(E): Payload.of("x"), plus(F): Payload.zero}), x=1, n=0)
    # Without graphs nothing is checked: the same edge passes.
    free = type("FreeDoor", (BadDoor,), {"handler_graph": None, "transition_graph": None, "projection": None})()
    assert translate(free, view(free, x0, {minus(E): Payload.of("x"), plus(F): Payload.zero}), x=1, n=0).kind == "step"
    # A projection whose base relation the edge leaves.
    jumpy = type("JumpyDoor", (Door,), {"projection": sp.Projection(image=lambda x: x["opened"], base=frozenset())})()
    with pytest.raises(ProgramError, match="outside the base relation"):
        translate(jumpy, v, x=1, n=0)
    ledger = Ledger()
    with pytest.raises(ProgramError, match="invariant"):
        translate(ledger, view(ledger, {"total": 0, "items": []}, {minus(E): Payload.of("1", "bad")}), x=1, n=0)
    lossy = Lossy()
    with pytest.raises(ProgramError, match=r"decode\(encode\(x\)\) != x"):
        translate(lossy, view(lossy, {"n": 0}, {minus(E): Payload.of("m")}), x=1, n=0)
    with pytest.raises(ProgramError, match="not one typed state"):
        translate(door, View(Payload.of("raw"), {}), x=1, n=0)
    # With checks off (measurement only) the graph is not checked.
    assert translate(bad, view(bad, x0, {minus(E): Payload.of("x"), plus(F): Payload.zero}), x=1, n=0,
                     checks=False).kind == "step"


def test_typed_spawn_and_spawn_checks():
    parent = Parent()
    v = view(parent, {"spawned": 0})
    c = translate(parent, v, x=3, n=2, hosted={"sp.child": Child()})
    child = typed(Child(), {"born": False, "name": "c0"})
    d = typed(parent, {"spawned": 0})
    assert c.steps == [Comp(d + child), Spawn(child, Alloc(3, 2, 2), "+"), Comp(typed(parent, {"spawned": 1}))]
    with pytest.raises(ProgramError, match="not an initial state"):
        Execution(v, 3, 2).spawn_typed(Child, {"born": True, "name": "c0"})
    hosted = {"sp.child": Child()}
    for payload, error in [(Payload.of("raw"), "not exactly one typed state"),
                           (typed(Child(), {"born": True, "name": "c"}), "not an initial state"),
                           (codec.typed("sp.child", [1, 2]), "does not decode")]:
        with pytest.raises(ProgramError, match=error):
            check_spawn(payload, hosted)
    check_spawn(codec.typed("elsewhere.type", {"any": 1}), hosted)  # not hosted: the typed form only

    class RawSpawner(StandardProgram):
        type = "sp.raw"

        def transition(self, view, x):
            return Transition(x + 1, lambda ex: (ex.comp(ex.view.data + Payload.of("raw")),
                                                 ex.spawn(Payload.of("raw"))))

    raw = RawSpawner()
    with pytest.raises(ProgramError, match="not exactly one typed state"):
        translate(raw, view(raw, 0), x=1, n=0)

    class Reader(StandardProgram):
        type = "sp.reader"

        def transition(self, view, x):
            return Transition(x, lambda ex: ex.read(minus(E), Payload.of("m")))

    reader = Reader()
    with pytest.raises(ProgramError, match="a read in a transition fragment"):
        translate(reader, view(reader, 0, {minus(E): Payload.of("m")}), x=1, n=0)


def test_schedule_misbehaviour_is_refused():
    class Liar(DefaultSchedule):
        def next_event(self, view, x, external, declined):
            return ChannelEvent(minus(E), Payload.of("never-sent"))

    program = type("LiarCollect", (Collect,), {"schedule": Liar()})()
    with pytest.raises(ProgramError, match="has not arrived"):
        translate(program, view(program, [], {minus(E): Payload.of("a")}), x=1, n=0)


def test_illegal_fragment_is_a_program_error():
    class Bad(StandardProgram):
        type = "sp.bad"

        def transition(self, view, x):
            return Transition(x + 1, lambda ex: ex.write(plus(Init(9)), Payload.zero))

    bad = Bad()
    with pytest.raises(ProgramError, match="endpoint_not_owned"):
        translate(bad, view(bad, 0), x=1, n=0)
    with pytest.raises(IllegalStep):
        Execution(view(bad, 0), 1, 0).write(plus(Init(9)), Payload.zero)


# ---- against a real server, through the oracle --------------------------------------------------------


@pytest.mark.parametrize("final", [0, "", [], None], ids=repr)
def test_translation_on_the_server(start_server, final):
    """P-1: after every commit the data is one typed state of τ; the commits are C9.3's."""
    program = type("FalsyCollect", (Collect,), {"type": "sp.collect", "final": final})
    server = start_server(m0([("sp.collect", []), ("sp.idle", {})], [(1, 0, [], ["a", "b", "c"])]))
    run(server, [program, Idle])
    assert states(server.admin())["gen:0"] == ("sp.collect", final)
    first, second = commits(server, "gen:0")
    assert [type(s).__name__ for s in first["parsed"]] == ["Read", "Comp"] * 3 + ["Comp"]
    assert expansion(Collect(), first)[-1] == final
    assert second["steps"] == []  # then the rest
    for c in commits(server, "gen:0") + commits(server, "gen:1"):
        if c["view"] is not None:
            assert codec.decode_typed(View.from_json(c["view"]).data)[0] in ("sp.collect", "sp.idle")


def test_typed_input_on_the_server(start_server):
    server = start_server(m0([("sp.inbox", {"total": 0, "words": []})], exposure={"in": 0}))
    ext = server.external("in")
    junk, five, seven = ext.submit("in", b"junk"), ext.submit("in", b"n:5"), ext.submit("in", b"n:7")
    admin = server.admin()
    run(server, [Inbox], lambda a: states(a)["gen:0"][1]["total"] == 12)
    assert ext.status("in", junk)["status"] == "pending"  # never offered
    assert {ext.status("in", i)["status"] for i in (five, seven)} == {"committed"}
    [c] = [c for c in commits(server, "gen:0") if c["steps"]]
    assert c["inputs"] == [five, seven]  # taken by exactly this commit (P-5)
    assert [type(s).__name__ for s in c["parsed"]] == ["Comp", "Comp", "Comp"]
    assert states(admin)["gen:0"] == ("sp.inbox", {"total": 12, "words": []})


def test_graphs_invariants_and_projection_on_the_server(start_server):
    """P-2, P-4, P-6: every committed expansion follows ``Rh``/``Rt`` and the invariant; the
    π-image is a base run up to stuttering. ``BadDoor`` is refused locally: nothing committed."""
    door = Door()
    server = start_server(m0(
        [("sp.door", door.make_initial()), ("sp.idle", {}), ("sp.door.bad", door.make_initial()), ("sp.idle", {})],
        [(1, 0, [], ["open", "x", "open", "y"]), (0, 1), (3, 2, [], ["z"]), (2, 3)],
    ))
    admin = server.admin()
    run(server, [Door, Idle, BadDoor], lambda a: states(a)["gen:0"][1]["count"] == 4 and quiet_but(a, "gen:2"))
    xs = [door.make_initial()] + [x for c in commits(server, "gen:0") for x in expansion(door, c)]
    for a, b in itertools.pairwise(xs):
        ca, cb = a["ctl"], b["ctl"]
        assert ca == cb or (ca, cb) in Door.handler_graph | Door.transition_graph
        assert b["opened"] in (a["opened"], a["opened"] + 1)
        assert door.invariant(b)
    assert xs[-1]["opened"] == 2 and xs[-1]["kept"] == ["x", "y"] and xs[-1]["ctl"] == "closed"
    assert commits(server, "gen:2") == []  # refused locally, never sent
    assert incoming(admin, 2, "minus") == Payload.of("z")  # its message still waits
    assert states(admin)["gen:2"][1] == door.make_initial()


def incoming(admin, k: int, sign: str) -> Payload:
    """The incoming payload of the end ``init(k)±``: ``h`` of its dual, what was written through
    the other end and not yet read (api.md §5)."""
    [c] = [c for c in admin.channels() if c["name"] == {"init": k}]
    return Payload.from_json(c["plus" if sign == "minus" else "minus"]["h"])


def quiet_but(admin, executor: str) -> bool:
    """Nothing executable but ``executor`` (which keeps failing), and no right held."""
    return {e["executor"] for e in admin.executable()} <= {executor} and not admin.rights()


def test_deferred_admission_survives_a_restore(start_server):
    """P-3: ``b`` declined in the first commit stays in ``h(p)`` and is read later; restored to
    the prefix before it was read, it is read again."""
    server = start_server(m0([("sp.picky", {"phase": 0, "read": []}), ("sp.idle", {})], [(1, 0, [], ["a", "b"])]))
    admin = server.admin()
    run(server, [Picky, Idle])
    assert states(admin)["gen:0"][1] == {"phase": 1, "read": ["a", "b"]}
    first, second = [c for c in commits(server, "gen:0") if c["steps"]][:2]
    assert [s.value for s in first["parsed"] if isinstance(s, Read)] == [Payload.of("a")]
    assert [s.value for s in second["parsed"] if isinstance(s, Read)] == [Payload.of("b")]
    admin.restore(first["record"])
    assert states(admin)["gen:0"][1] == {"phase": 1, "read": ["a"]}
    run(server, [Picky, Idle])
    assert states(admin)["gen:0"][1] == {"phase": 1, "read": ["a", "b"]}


def kill_in_handler(server, tmp_path: Path, programs: str, until_spied: str,
                    setup: str = "sp.Worklist.pause = 30.0"):
    """A Worker process whose handler sleeps (``setup``); killed (``SIGKILL``) while it is in the
    handler (once the spy saw ``until_spied``)."""
    script = tmp_path / "doomed.py"
    script.write_text(
        "import sys\n"
        f"sys.path.insert(0, {str(HERE.parent)!r})\n"
        "from entelia.client import EngineClient\n"
        "from entelia.worker import Worker\n"
        "from tests import standard_programs as sp\n"
        "from pathlib import Path\n"
        f"{setup}\n"
        "class Mark(sp.Spy):\n"
        "    def __call__(self, what, program, x, event, view):\n"
        "        Path(sys.argv[3]).write_text(what)\n"
        "sp.SPY.__class__ = Mark\n"
        "client = EngineClient(sys.argv[1], sys.argv[2])\n"
        f"Worker(sys.argv[1], [{programs}], client=client, lease_ms=1000, wait_ms=500, worker_id='doomed').run()\n"
    )
    mark = tmp_path / "mark"
    child = subprocess.Popen([sys.executable, str(script), server.url, server.token("worker.token"), str(mark)])
    try:
        until(lambda: mark.exists() and mark.read_text() == until_spied, 30, "the doomed Worker is in its handler")
    finally:
        child.send_signal(signal.SIGKILL)
        child.wait()


def test_atomic_intake_and_deferred_work_across_a_worker_kill(start_server, tmp_path: Path):
    """P-5: killed after the handler ran, before the commit: the occurrence is still in ``h(p)``
    and the state unchanged. P-3 deferred work: queued by a handler, done by a later transition."""
    server = start_server(m0([("sp.worklist", {"queue": [], "done": []}), ("sp.idle", {})],
                             [(1, 0, [], ["j1", "j2"]), (0, 1)]))
    admin = server.admin()
    kill_in_handler(server, tmp_path, "sp.Worklist, sp.Idle", "handle")
    assert states(admin)["gen:0"][1] == {"queue": [], "done": []}
    assert incoming(admin, 0, "minus") == Payload.of("j1", "j2")  # both still waiting
    run(server, [Worklist, Idle])
    assert states(admin)["gen:0"][1] == {"queue": [], "done": ["j1", "j2"]}
    sent = [c for c in commits(server, "gen:0") if c["steps"]]
    reads = [c for c in sent if any(isinstance(s, Read) for s in c["parsed"])]
    # Each read and its handler's state change are in one record; the work is done by
    # transitions, the second job in a later commit than the one that queued it.
    [first] = reads
    assert [type(s).__name__ for s in first["parsed"][:4]] == ["Read", "Comp", "Read", "Comp"]
    xs = expansion(Worklist(), first)
    assert (xs[0]["queue"], xs[1]["queue"], xs[-1]["done"]) == (["j1"], ["j1", "j2"], ["j1"])
    assert any(x["done"] == ["j1", "j2"] for c in sent[1:] for x in expansion(Worklist(), c))


def test_typed_spawn_on_the_server(start_server):
    SPY.calls.clear()
    server = start_server(m0([("sp.parent", {"spawned": 0})]))
    run(server, [Parent, Child])
    st = states(server.admin())
    children = [s for e, s in st.items() if e != "gen:0"]
    assert sorted(s[1]["name"] for s in children) == ["c0", "c1"]
    assert all(s == ("sp.child", {**s[1], "born": True}) for s in children)
    firsts = SPY.of("sp.child", "first")
    assert sorted(x["name"] for _, _, x, _, _ in firsts) == ["c0", "c1"]
    assert all(Child().is_initial(x) for _, _, x, _, _ in firsts)  # the first activation decodes an initial state
    for c in commits(server, "gen:0"):
        spawns = [s for s in c["parsed"] if isinstance(s, Spawn)]
        if spawns:
            assert isinstance(c["parsed"][0], Comp) and isinstance(c["parsed"][1], Spawn) and len(c["parsed"]) == 3


def test_ticker_transition_only_commits(start_server):
    server = start_server(m0([("sp.ticker", 0)]))
    run(server, [Ticker])
    assert states(server.admin())["gen:0"] == ("sp.ticker", 5)
    sent = commits(server, "gen:0")
    assert [len(c["steps"]) for c in sent] == [1] * 5 + [0]


def reached(mark: Path, calls: int) -> bool:
    """Whether the Worker's mark counts ``calls`` ticks. Read once: the Worker rewrites the file
    in place, so a second read can catch it empty."""
    text = mark.read_text() if mark.exists() else ""
    return text.isdigit() and int(text) >= calls


def test_worker_replacement_and_restore(start_server, tmp_path: Path):
    """P-7: executors moved between Workers at random (kills) continue from their committed state;
    after a restore each decoded state is the one its last kept record wrote."""
    rng = random.Random(5)
    server = start_server(m0([("sp.ticker", 0)] * 3))
    admin = server.admin()
    for round_ in range(3):
        script = tmp_path / f"w{round_}.py"
        mark = tmp_path / f"mark{round_}"
        script.write_text(
            "import sys\n"
            f"sys.path.insert(0, {str(HERE.parent)!r})\n"
            "from pathlib import Path\n"
            "from entelia.client import EngineClient\n"
            "from entelia.worker import Worker\n"
            "from tests import standard_programs as sp\n"
            "class Slow(sp.Ticker):\n"
            f"    limit, mark, pause = 40, {str(mark)!r}, 0.1\n"
            "client = EngineClient(sys.argv[1], sys.argv[2])\n"
            "Worker(sys.argv[1], [Slow], client=client, lease_ms=1000, wait_ms=500).run()\n"
        )
        child = subprocess.Popen([sys.executable, str(script), server.url, server.token("worker.token")])
        calls = rng.randint(3, 12)
        # Killed while a transition sleeps (the recorder keeps the history whatever the moment).
        try:
            until(lambda mark=mark, calls=calls: reached(mark, calls), 30, "the Worker made progress")
        finally:  # killed whatever happened: a failed wait must not leave the Worker running
            child.send_signal(signal.SIGKILL)
            child.wait()
    limit40 = type("Ticker40", (Ticker,), {"limit": 40})
    run(server, [limit40], timeout=60)
    assert {e: s for e, s in states(admin).items()} == {f"gen:{k}": ("sp.ticker", 40) for k in range(3)}
    for k in range(3):
        xs = [x for c in commits(server, f"gen:{k}") for x in expansion(Ticker(), c)]
        assert xs == list(range(1, 41)), "each tick committed once, in order, whichever Worker ran it"
    keep = admin.journal(from_=1, limit=50)["records"][29]["index"]
    admin.restore(keep)
    expected = {}
    for r in admin.journal(from_=1, limit=keep)["records"]:
        for s in r["steps"]:
            if s.get("op") == "comp":
                expected[r["actor"]] = codec.decode_typed(Payload.from_json(s["data"]))
    assert {e: s for e, s in states(admin).items() if e in expected} == expected
    run(server, [limit40], timeout=60)
    assert {e: s for e, s in states(admin).items()} == {f"gen:{k}": ("sp.ticker", 40) for k in range(3)}


@pytest.mark.parametrize("schedule", [None, "batch", "external-first", "reverse"])
def test_a_schedule_changes_the_order_never_the_meaning(start_server, schedule):
    """Custom schedules (batch, external first, reverse) on the same program: each run's
    expansion satisfies the graph and the invariant, and the final state is the same."""
    base = {None: sp.DefaultSchedule(), "batch": sp.Batch(), "external-first": sp.ExternalFirst(),
            "reverse": sp.Reverse()}[schedule]
    program = type("ScheduledDoor", (Door,), {"schedule": base})
    door = Door()
    server = start_server(m0([("sp.door", door.make_initial()), ("sp.idle", {})],
                             [(1, 0, [], ["open", "a", "b", "open"]), (0, 1)]))
    run(server, [program, Idle])
    final = states(server.admin())["gen:0"][1]
    assert (final["count"], final["ctl"]) == (4, "closed") and door.invariant(final)
    # A batch takes both opens in one handler step (the second is kept); one at a time, the
    # second open is deferred to the next commit and opens the door again.
    assert final["opened"] == (1 if schedule == "batch" else 2)
    xs = [door.make_initial()] + [x for c in commits(server, "gen:0") for x in expansion(door, c)]
    for a, b in itertools.pairwise(xs):
        assert a["ctl"] == b["ctl"] or (a["ctl"], b["ctl"]) in Door.handler_graph | Door.transition_graph
        assert door.invariant(b)


def test_a_fragment_ending_with_term_has_no_final_comp():
    """Lean ``FinalFragment``: after ``term`` nothing; the transition's state is still checked."""

    class Ender(StandardProgram):
        type = "sp.ender"

        def transition(self, view, x):
            return Transition("gone", lambda ex: ex.term())

    ender = Ender()
    c = translate(ender, view(ender, "live"), x=1, n=0)
    assert (c.kind, c.steps, c.states) == ("step", [Term()], ["live", "gone"])
    ender.invariant = lambda x: x != "gone"
    with pytest.raises(ProgramError, match="invariant"):
        translate(ender, view(ender, "live"), x=1, n=0)


def test_ender_on_the_server(start_server):
    class Ender(StandardProgram):
        type = "sp.ender"

        def transition(self, view, x):
            return Transition("gone", lambda ex: ex.term())

    server = start_server(m0([("sp.ender", "live"), ("sp.idle", {})]))
    run(server, [Ender, Idle])
    assert list(states(server.admin())) == ["gen:1"]
    [c] = commits(server, "gen:0")
    assert c["steps"] == [{"op": "term"}] and c["view"] is None


def test_an_input_is_rolled_back_with_its_record(start_server):
    """P-5: the input is marked taken by exactly the record that took it in; a restore before
    that record rolls the marking back with it (architecture.md §3.9: it is not offered again;
    the client resubmits)."""
    server = start_server(m0([("sp.inbox", {"total": 0, "words": []})], exposure={"in": 0}))
    ext, admin = server.external("in"), server.admin()
    five = ext.submit("in", b"n:5")
    run(server, [Inbox], lambda a: states(a)["gen:0"][1]["total"] == 5)
    [c] = [c for c in commits(server, "gen:0") if c["steps"]]
    status = ext.status("in", five)
    assert (status["status"], status["record"]) == ("committed", c["record"])
    admin.restore(c["record"] - 1)
    status = ext.status("in", five)
    assert (status["status"], status["record"]) == ("rolled_back", c["record"])
    assert states(admin)["gen:0"][1]["total"] == 0
    again = ext.submit("in", b"n:5")
    run(server, [Inbox], lambda a: states(a)["gen:0"][1]["total"] == 5)
    assert ext.status("in", again)["status"] == "committed"
    assert ext.status("in", five)["status"] == "rolled_back"


def test_a_transition_outside_its_graph_is_refused():
    """P-2 for transitions: ``open → jammed`` is not in ``Rt`` (nor ``Rh``)."""

    class StuckDoor(Door):
        type = "sp.door.stuck"

        def transition(self, view, x):
            return Transition({**x, "ctl": "jammed"}) if x["ctl"] == "open" else None

        def invariant(self, x):
            return True

    stuck = StuckDoor()
    x0 = stuck.make_initial()
    with pytest.raises(ProgramError, match="transition edge 'open' -> 'jammed' outside the graph"):
        translate(stuck, view(stuck, x0, {minus(E): Payload.of("open"), plus(F): Payload.zero}), x=1, n=0)


# ---- review additions: None states, copies, inputs, idle releases, kills, restores ----------------


def test_a_program_whose_states_exclude_none_refuses_a_forgotten_return():
    """``None`` is a state unless the program's ``decode`` says otherwise; one that does refuses a
    handler that forgot to return, through the boundary of every written state (P-1)."""

    class Forgetful(Collect):
        type = "sp.forgetful"

        def decode(self, v):
            return NOT_DECODED if v is None else v

        def handle(self, view, x, event):
            x.append(text(event))  # and returns nothing

    forgetful = Forgetful()
    with pytest.raises(ProgramError, match=r"decode refuses enc\(x\)"):
        forgetful.check_initial(None)
    with pytest.raises(ProgramError, match=r"decode refuses enc\(x\)"):
        translate(forgetful, view(forgetful, [], {minus(E): Payload.of("a")}), x=1, n=0)
    with pytest.raises(ProgramError, match="not one typed state"):
        translate(forgetful, view(forgetful, None), x=1, n=0)


def test_a_state_changed_in_place_is_still_checked():
    """``admit``, ``handle`` and ``transition`` get their own copy of ``x_i``: a handler that
    changes it in place cannot make the edge check compare a state with itself (P-2)."""

    class InPlace(Door):
        type = "sp.door.in-place"

        def invariant(self, x):
            return True

        def handle(self, view, x, event):
            x["ctl"] = "jammed"
            return x

    door = InPlace()
    x0 = door.make_initial()
    with pytest.raises(ProgramError, match="handler"):
        translate(door, view(door, x0, {minus(E): Payload.of("open"), plus(F): Payload.zero}), x=1, n=0)
    assert x0 == door.make_initial()

    class Meddler(Door):
        type = "sp.door.meddler"

        def admit(self, view, x, event):
            x["ctl"] = "open"  # changes its copy only
            return True

    meddler = Meddler()
    c = translate(meddler, view(meddler, meddler.make_initial(), {minus(E): Payload.of("open"), plus(F): Payload.zero}),
                  x=1, n=0)
    assert [s["ctl"] for s in c.states] == ["closed", "open", "closed"]


def test_a_schedule_cannot_change_an_input():
    """The schedule picks a pending input by its id; its value is the decoded body, not one the
    schedule makes up, and an id that is not pending is refused."""
    from entelia.program import ExternalEvent

    class Forger(DefaultSchedule):
        def __init__(self, shift=0):
            self.shift = shift

        def next_event(self, view, x, external, declined):
            return ExternalEvent(external[0].input_id + self.shift, 1000) if external else None

    program = type("ForgedInbox", (Inbox,), {"schedule": Forger(), "type": "sp.inbox.forged"})()
    c = translate(program, view(program, {"total": 0, "words": []}), x=1, n=0, inputs=[(4, b"n:5")])
    assert c.inputs == [4] and c.states[-1]["total"] == 5
    program = type("ForgedInbox", (Inbox,), {"schedule": Forger(1), "type": "sp.inbox.forged"})()
    with pytest.raises(ProgramError, match="not a pending input"):
        translate(program, view(program, {"total": 0, "words": []}), x=1, n=0, inputs=[(4, b"n:5")])


class FakeActivation:
    """Just what ``run_standard`` reads of an ``Activation``."""

    def __init__(self, program, x, inputs):
        self.view, self.ended, self.stopping = view(program, x), False, False
        self.right = type("R", (), {"x": 1, "n": 0})()
        self._inputs, self.rests, self.commits = inputs, 0, []

    def inputs(self):
        return [type("I", (), {"id": i, "body": b})() for i, b in self._inputs]

    def rest(self):
        self.rests += 1
        self.ended = True

    def commit(self, steps, inputs, encoded=None):  # ``encoded``: the steps as measured (sdk.md §6.3)
        self.commits.append((steps, inputs))
        self.ended = True


def test_a_rest_with_a_pending_input_is_refused():
    """K4: an executor never rests while an input it would take waits; a body that is not an
    input of the program does not count. Doing nothing is reported, for the release hint."""
    from entelia.program import run_standard

    class Sleepy(Inbox):
        type = "sp.inbox.sleepy"

        def admit(self, view, x, event):
            return False

        def rest(self, view, x):
            return True

    with pytest.raises(ProgramError, match="K4"):
        run_standard(Sleepy(), FakeActivation(Sleepy(), {"total": 0, "words": []}, [(1, b"n:5")]))
    act = FakeActivation(Sleepy(), {"total": 0, "words": []}, [(1, b"junk")])
    assert run_standard(Sleepy(), act) is False and act.rests == 1
    act = FakeActivation(Inbox(), {"total": 0, "words": []}, [(1, b"junk")])
    assert run_standard(Inbox(), act) is True and act.commits == [] and act.rests == 0
    act = FakeActivation(Inbox(), {"total": 0, "words": []}, [(1, b"n:2")])
    assert run_standard(Inbox(), act) is False and act.commits[0][1] == [1]


def acquires(server, executor: str) -> int:
    return sum(1 for a in server.recorder.acquires() if a["executor"] == executor)


def test_an_input_the_program_does_not_take_does_not_spin(start_server):
    """A pending body ``decode_input`` refuses keeps the executor eligible; each activation that
    does nothing releases with ``idle_retry_ms``, so it is offered at that pace, not in a loop."""
    server = start_server(m0([("sp.inbox", {"total": 0, "words": []})], exposure={"in": 0}))
    ext = server.external("in")
    junk = ext.submit("in", b"junk")
    w = Worker(server.url, [Inbox], client=server.engine(), **{**FAST, "idle_retry_ms": 500})
    t = w.start()
    try:
        time.sleep(2.5)
        assert 2 <= acquires(server, "gen:0") <= 7
        five = ext.submit("in", b"n:5")  # taken once the hint has passed
        until(lambda: states(server.admin())["gen:0"][1]["total"] == 5, 10, "the input is taken")
    finally:
        w.stop()
        t.join(15)
    assert ext.status("in", junk)["status"] == "pending"
    assert ext.status("in", five)["status"] == "committed"


def test_mixed_and_batched_intake_on_the_server(start_server):
    """Channel and external events in one commit, one at a time and in batches (P-5: the inputs
    are taken by exactly the record that reads the messages with them)."""
    server = start_server(m0([("sp.inbox", {"total": 0, "words": []}), ("sp.idle", {}),
                              ("sp.inbox.batch", {"total": 0, "words": []}), ("sp.idle", {})],
                             [(1, 0, [], ["w", "v"]), (3, 2, [], ["x", "y", "x"])],
                             exposure={"in": 0, "batch": 2}))
    ext, admin = server.external("in"), server.admin()
    one = [ext.submit("in", b"n:5"), ext.submit("in", b"n:7")]
    two = [server.external("batch").submit("batch", b"n:3")]
    run(server, [Inbox, BatchInbox, Idle],
        lambda a: states(a)["gen:0"][1]["total"] == 12 and states(a)["gen:2"][1]["total"] == 3)
    assert states(admin)["gen:0"][1] == {"total": 12, "words": ["v", "w"]}
    assert states(admin)["gen:2"][1] == {"total": 3, "words": ["x", "x", "y"]}
    [c] = [c for c in commits(server, "gen:0") if c["steps"]]
    assert c["inputs"] == one
    assert [type(s).__name__ for s in c["parsed"]] == ["Read", "Comp", "Read", "Comp", "Comp", "Comp", "Comp"]
    [b] = [c for c in commits(server, "gen:2") if c["steps"]]
    assert b["inputs"] == two
    assert [type(s).__name__ for s in b["parsed"]] == ["Read", "Comp", "Comp", "Comp"]


def test_deferred_work_survives_a_kill_between_queueing_and_working(start_server, tmp_path: Path):
    """P-3: jobs queued in ``D`` by one commit; the Worker killed in the transition that does the
    second: the queue is in the state, and the job is done exactly once by a later Worker."""
    server = start_server(m0([("sp.worklist", {"queue": [], "done": []}), ("sp.idle", {})],
                             [(1, 0, [], ["j1", "j2"]), (0, 1)]))
    admin = server.admin()
    kill_in_handler(server, tmp_path, "sp.Worklist, sp.Idle", "work", setup="sp.Worklist.work_pause = 30.0")
    assert states(admin)["gen:0"][1] == {"queue": ["j2"], "done": ["j1"]}
    assert incoming(admin, 0, "minus") == Payload.zero  # both read by the queueing commit
    assert incoming(admin, 1, "minus") == Payload.of("done:j1")
    run(server, [Worklist, Idle])
    assert states(admin)["gen:0"][1] == {"queue": [], "done": ["j1", "j2"]}
    assert incoming(admin, 1, "minus") == Payload.of("done:j1", "done:j2")


def test_deferred_admission_survives_a_kill(start_server, tmp_path: Path):
    """P-3, P-5: ``b`` declined first, then the Worker is killed in the handler that admits it:
    ``b`` still waits in ``h(p)`` and is read by a later Worker, once."""
    server = start_server(m0([("sp.picky", {"phase": 0, "read": []}), ("sp.idle", {})], [(1, 0, [], ["a", "b"])]))
    admin = server.admin()
    kill_in_handler(server, tmp_path, "sp.Picky, sp.Idle", "handle b", setup="sp.Picky.pause = 30.0")
    assert states(admin)["gen:0"][1] == {"phase": 1, "read": ["a"]}
    assert incoming(admin, 0, "minus") == Payload.of("b")
    run(server, [Picky, Idle])
    assert states(admin)["gen:0"][1] == {"phase": 1, "read": ["a", "b"]}
    assert incoming(admin, 0, "minus") == Payload.zero


def test_projection_and_invariant_across_a_restore(start_server):
    """P-6 after a restore: the state a kept record wrote satisfies the invariant, and the run
    continued from it is again a base run up to stuttering."""
    door = Door()
    server = start_server(m0([("sp.door", door.make_initial()), ("sp.idle", {})],
                             [(1, 0, [], ["open", "x", "open", "y"]), (0, 1)]))
    admin = server.admin()
    run(server, [Door, Idle])
    first = [c for c in commits(server, "gen:0") if c["steps"]][0]
    admin.restore(first["record"])
    kept = states(admin)["gen:0"][1]
    assert door.invariant(kept) and kept["opened"] == 1
    before = len(commits(server, "gen:0"))
    run(server, [Door, Idle])
    xs = [kept] + [x for c in commits(server, "gen:0")[before:] for x in expansion(door, c)]
    for a, b in itertools.pairwise(xs):
        assert a["ctl"] == b["ctl"] or (a["ctl"], b["ctl"]) in Door.handler_graph | Door.transition_graph
        assert b["opened"] in (a["opened"], a["opened"] + 1) and door.invariant(b)
    assert xs[-1] == states(admin)["gen:0"][1] and xs[-1]["count"] == 4 and xs[-1]["ctl"] == "closed"


def test_each_executor_is_checked_against_its_own_type(start_server):
    """P-1 per ``τ``: one Worker hosts a correct and a lossy program; only the lossy one's
    commits are refused, the other runs on."""
    server = start_server(m0([("sp.ledger", {"total": 0, "items": []}), ("sp.idle", {}),
                              ("sp.lossy", {"n": 0}), ("sp.idle", {})],
                             [(1, 0, [], ["2", "3"]), (3, 2, [], ["s"])]))
    admin = server.admin()
    run(server, [Ledger, Lossy, Idle], lambda a: states(a)["gen:0"][1]["total"] == 5 and quiet_but(a, "gen:2"))
    assert commits(server, "gen:2") == []
    assert incoming(admin, 1, "minus") == Payload.of("s")


def test_a_transition_state_naming_the_fragments_channels():
    """``Transition.state`` as a function of the execution: the state records the canonical name
    of a channel the fragment allocated (``alloc(x, n, i)``, K3.2); every check applies to it."""

    class Keeper(StandardProgram):
        type = "sp.keeper"

        def invariant(self, x):
            return all(isinstance(c, list) for c in x["children"])

        def transition(self, view, x):
            if x["children"]:
                return None
            ends = []

            def fragment(ex):
                ends.append(ex.spawn_typed(Child, Child().make_initial(name="k")))

            return Transition(StateAfter(lambda ex: {"children": [ends[0].to_json()["chan"]["alloc"]]}), fragment)

    keeper = Keeper()
    c = translate(keeper, view(keeper, {"children": []}), x=7, n=3, hosted={"sp.child": Child()})
    assert [type(s).__name__ for s in c.steps] == ["Comp", "Spawn", "Comp"]
    assert c.steps[1].chan == Alloc(7, 3, 2)
    assert c.states[-1] == {"children": [[7, 3, 2]]}
    assert codec.decode_typed(c.steps[-1].data) == ("sp.keeper", {"children": [[7, 3, 2]]})
    keeper.invariant = lambda x: x["children"] == []
    with pytest.raises(ProgramError, match="invariant"):
        translate(keeper, view(keeper, {"children": []}), x=7, n=3, hosted={"sp.child": Child()})


def test_a_fragment_ending_in_term_is_taken_only_by_a_first_commit():
    """``term`` needs ``n = 0``: at a later commit the ending fragment is dropped (the commit is
    intake only, or nothing and the activation releases); the next first commit takes it."""

    class Ending(StandardProgram):
        type = "sp.ending"

        def decode_input(self, body):
            return body.decode() if body == b"end" else NOT_DECODED

        def handle(self, view, x, event):
            return {"ending": True}

        def transition(self, view, x):
            return Transition({"ending": True}, lambda ex: ex.term()) if x["ending"] else None

    p = Ending()
    c = translate(p, view(p, {"ending": False}), x=1, n=2, inputs=[(9, b"end")])
    assert [type(s).__name__ for s in c.steps] == ["Comp", "Comp"] and c.inputs == [9]
    assert c.states[-1] == {"ending": True}
    c = translate(p, view(p, {"ending": True}), x=1, n=1)
    assert c.kind == "none" and c.steps == []
    c = translate(p, view(p, {"ending": True}), x=1, n=0)
    assert c.kind == "step" and c.steps == [Term()]
    c = translate(p, view(p, {"ending": False}), x=1, n=0, inputs=[(9, b"end")])
    assert [type(s).__name__ for s in c.steps] == ["Comp", "Term"]


def test_a_dropped_term_is_rolled_back_and_never_becomes_a_rest():
    """The dropped fragment leaves none of its steps; with nothing taken in, the commit is
    nothing (release), not a rest, even for a program whose rest holds (it would stay dormant)."""

    class Closing(StandardProgram):
        type = "sp.closing"

        def decode_input(self, body):
            return body.decode() if body == b"end" else NOT_DECODED

        def handle(self, view, x, event):
            return {"ending": True}

        def rest(self, view, x):
            return not view.endpoints

        def transition(self, view, x):
            if not x["ending"]:
                return None
            scratch = Payload.of("scratch")

            def fragment(ex):
                ex.comp(scratch)
                ex.term()

            return Transition({"ending": True}, fragment)

    p = Closing()
    c = translate(p, view(p, {"ending": False}), x=1, n=1, inputs=[(4, b"end")])
    assert c.kind == "step" and c.steps == [Comp(typed(p, {"ending": True}))] * 2
    assert translate(p, view(p, {"ending": True}), x=1, n=1).kind == "none"
    assert translate(p, view(p, {"ending": True}), x=1, n=0).steps == [Comp(Payload.of("scratch")), Term()]


# ---- the value space of C9 (audit D1–D4): None, the written-state boundary, inputs by id ---------


class Ident(StandardProgram):
    """The identity program on the whole codec value space: its typed input is any encoded value,
    and a handler's state is the input it takes. It never rests."""

    type = "sp.ident"

    def initial(self, **params):
        return params["x"]

    def decode_input(self, body):
        try:
            return codec.decode(body)
        except codec.EncodingError:
            return NOT_DECODED

    def handle(self, view, x, event):
        return event.value


def values(rng: random.Random, depth: int = 0):
    """A generated codec value, ``None`` and nested ``None`` included, maps in a random key order."""
    kind = rng.choice(["none", "bool", "int", "bytes", "str"] + (["list", "map"] * 2 if depth < 3 else []))
    if kind == "none":
        return None
    if kind == "bool":
        return rng.random() < 0.5
    if kind == "int":
        return rng.choice([0, -1, 1, codec.INT_MIN, codec.INT_MAX, rng.randint(-10**6, 10**6)])
    if kind == "bytes":
        return rng.randbytes(rng.randint(0, 3))
    if kind == "str":
        return rng.choice(["", "a", "b", "ab", "é", "z" * 3])
    if kind == "list":
        return [values(rng, depth + 1) for _ in range(rng.randint(0, 3))]
    keys = rng.sample(["a", "b", "c", "aa", "é", ""], rng.randint(0, 4))
    return {k: values(rng, depth + 1) for k in keys}


def test_none_and_nested_none_are_states_and_inputs():
    """D1, D2: ``None`` is a value like any other (C9.2, ``X`` and ``In`` any types): an initial
    state, a committed state translated again, a handled state and an input."""
    p = Ident()
    rng = random.Random(9)
    cases = [None, [None], {"k": None}, [{"k": [None]}]] + [values(rng) for _ in range(200)]
    for x, y in zip(cases, cases[1:] + cases[:1]):
        assert p.make_initial(x=x) == x
        c = translate(p, view(p, x), x=1, n=0, inputs=[(3, codec.encode(y))])
        assert c.kind == "step" and c.inputs == [3] and c.states == [x, y]
        assert c.steps == [Comp(typed(p, y))] * 2
    # A pending None is an input: a rest with it left is refused (K4).
    sleepy = type("SleepyIdent", (Ident,), {"type": "sp.ident.sleepy", "admit": lambda *a: False,
                                             "rest": lambda *a: True})()
    with pytest.raises(ProgramError, match="K4"):
        run_standard(sleepy, FakeActivation(sleepy, None, [(1, codec.encode(None))]))


def test_a_null_state_is_committed_and_recovered_on_the_server(start_server):
    """D1: a committed ``null`` state is decoded again by a later activation and a new Worker."""
    server = start_server(m0([("sp.ident", None)], exposure={"in": 0}))
    ext, admin = server.external("in"), server.admin()
    first = ext.submit("in", codec.encode(None))
    run(server, [Ident], lambda a: ext.status("in", first)["status"] == "committed")
    assert states(admin)["gen:0"] == ("sp.ident", None)
    second = ext.submit("in", codec.encode([None, {"k": None}]))
    run(server, [Ident], lambda a: ext.status("in", second)["status"] == "committed")
    assert states(admin)["gen:0"] == ("sp.ident", [None, {"k": None}])
    third = ext.submit("in", codec.encode(None))
    run(server, [Ident], lambda a: ext.status("in", third)["status"] == "committed")
    assert states(admin)["gen:0"] == ("sp.ident", None)


class Queue(StandardProgram):
    """The audit's D3 reproduction: ``head`` is the first key of ``q``, an invariant that depends
    on insertion order, which the codec's maps do not have."""

    type = "sp.queue"

    def invariant(self, x):
        return not x["q"] or next(iter(x["q"])) == x["head"]

    def handle(self, view, x, event):
        m = text(event)
        return {"head": m, "q": {m: 1, **x["q"]}}


def test_the_checks_run_on_the_state_as_committed():
    """D3: the handler's object satisfies the invariant, the state it encodes to does not. The
    SDK refuses it before the commit, as a later commit would refuse the committed state."""
    q = Queue()
    x0 = {"head": "x", "q": {"x": 1}}
    q.check_initial(x0)
    with pytest.raises(ProgramError, match="invariant"):
        translate(q, view(q, x0, {minus(E): Payload.of("y")}), x=1, n=0)
    committed = codec.decode_typed(typed(q, {"head": "y", "q": {"y": 1, "x": 1}}))[1]
    assert not q.invariant(committed)  # what the old SDK committed, then refused at every commit


class Tagged(dict):
    """A ``dict`` subclass a handler may return; the state as committed is a plain map."""


class Merge(StandardProgram):
    """Merges each input map into ``m`` and records, per event, what the handler saw of the state
    it was given: the first key of ``m`` (an order) and whether ``m`` is a plain map."""

    type = "sp.merge"

    def decode_input(self, body):
        return codec.decode(body)

    def handle(self, view, x, event):
        seen = [next(iter(x["m"]), ""), type(x["m"]) is dict]
        return {"m": Tagged({**event.value, **x["m"]}), "seen": [*x["seen"], seen]}


def test_one_commit_of_k_events_equals_k_commits_from_the_committed_states():
    """D3, recovery equivalence (P-7): every handler sees the state as a recovery would decode it,
    so one commit taking ``k`` events writes what ``k`` commits write, each starting from the
    decoded committed state. The inputs are maps in generated key orders."""
    p = Merge()
    rng = random.Random(3)
    for _ in range(50):
        keys = ["a", "b", "c", "d", "aa", "é"]
        k = rng.randint(1, 5)
        bodies = [codec.encode({key: rng.randint(0, 9) for key in rng.sample(keys, rng.randint(1, 4))}) for _ in range(k)]
        x0 = {"m": {}, "seen": []}
        one = translate(p, view(p, x0), x=1, n=0, inputs=list(enumerate(bodies)))
        data, written = typed(p, x0), []
        for i, body in enumerate(bodies):
            c = translate(p, View(data, {}), x=1, n=0, inputs=[(i, body)])
            assert c.inputs == [i]
            data = c.steps[-1].data
            written.append(data)
        assert [s.data for s in one.steps[:k]] == written
        assert one.steps[-1].data == written[-1]
        assert one.states[1:] == [codec.decode_typed(d)[1] for d in written]


def test_a_callable_state_is_a_state_and_state_after_is_a_function():
    """D4: ``Transition(f)`` takes ``f`` as the state, ``Transition(StateAfter(f))`` calls ``f``
    on the execution after the fragment."""

    def a(): ...  # noqa: E704

    def b(): ...  # noqa: E704

    table = {"a": a, "b": b}

    class Steps(StandardProgram):
        type = "sp.steps"
        later = False

        def encode(self, x):
            return x.__name__

        def decode(self, v):
            return table.get(v, NOT_DECODED)

        def transition(self, view, x):
            if x is not a:
                return None
            return Transition(StateAfter(lambda ex: b)) if self.later else Transition(b)

    p = Steps()
    c = translate(p, view(p, "a"), x=1, n=0)
    assert c.states == [a, b] and c.steps == [Comp(typed(p, "b"))]
    p.later = True
    assert translate(p, view(p, "a"), x=1, n=0).states == [a, b]


def test_a_nan_input_is_identified_by_its_id():
    """D4: a pending input is identified by its id, so a value unequal to itself is taken."""

    class Floats(StandardProgram):
        type = "sp.floats"

        def decode_input(self, body):
            return float(body)

        def handle(self, view, x, event):
            return x + 1

    p = Floats()
    c = translate(p, view(p, 0), x=1, n=0, inputs=[(5, b"nan"), (6, b"1.5")])
    assert c.inputs == [5, 6] and c.states == [0, 1, 2]


def test_callbacks_that_change_their_argument_change_nothing_written():
    """Review B1: ``invariant`` and ``control`` get copies; the bytes committed for every state are
    the bytes checked at the boundary, never a later re-encoding of the carried state."""

    class Memo(StandardProgram):
        type = "sp.memo"
        handler_graph = frozenset()

        def decode_input(self, body):
            return body.decode()

        def handle(self, view, x, event):
            return {"log": x["log"] + [event.value]}

        def invariant(self, x):
            x.setdefault("cache", len(x["log"]))  # memoising in place
            return True

        def control(self, x):
            x["seen"] = True
            return 0

    p = Memo()
    c = translate(p, view(p, {"log": []}), x=1, n=0, inputs=[(1, b"a"), (2, b"b")])
    assert [codec.decode_typed(s.data)[1] for s in c.steps] == [{"log": ["a"]}, {"log": ["a", "b"]}, {"log": ["a", "b"]}]
    assert c.states == [{"log": []}, {"log": ["a"]}, {"log": ["a", "b"]}]


def test_the_boundary_applies_to_transition_and_initial_states():
    """Review S2: a transition's ``x'``, a constructed initial state and a spawned one are checked
    as written (the D3 invariant of ``Queue`` holds on the object, not on the decoded state)."""
    unordered = {"head": "y", "q": {"y": 1, "x": 1}}

    class Jump(Queue):
        type = "sp.queue.jump"

        def initial(self, **params):
            return {"head": "y", "q": {"y": 1, "x": 1}}

        def transition(self, view, x):
            return Transition({"head": "y", "q": {"y": 1, **x["q"]}}) if x["head"] == "x" else None

    p = Jump()
    assert p.invariant({"head": "y", "q": {"y": 1, "x": 1}})
    with pytest.raises(ProgramError, match="invariant"):
        translate(p, view(p, {"head": "x", "q": {"x": 1}}), x=1, n=0)
    with pytest.raises(ProgramError, match="invariant"):
        p.make_initial()
    with pytest.raises(ProgramError, match="invariant"):
        Execution(view(p, {"head": "x", "q": {"x": 1}}), 1, 0).spawn_typed(p, unordered)


def test_a_spawned_state_must_encode_back_to_its_data():
    """Review S1: a raw spawn of a hosted type whose codec would not give the spawned bytes again
    (a set encoded as a sorted list) is refused; the child's first commit would refuse it."""

    class Bag(StandardProgram):
        type = "sp.bag"

        def encode(self, x):
            return sorted(x)

        def decode(self, v):
            return frozenset(v) if isinstance(v, list) else NOT_DECODED

    class Spawner(StandardProgram):
        type = "sp.bag.spawner"

        def transition(self, view, x):
            init = codec.typed("sp.bag", [2, 1])
            return None if x else Transition(1, lambda ex: (ex.comp(ex.view.data + init), ex.spawn(init)))

    p = Spawner()
    with pytest.raises(ProgramError, match="does not encode back"):
        translate(p, view(p, 0), x=1, n=0, hosted={"sp.bag": Bag()})
    with pytest.raises(ProgramError, match=r"enc\(dec\(b\)\) != b"):
        translate(Bag(), View(codec.typed("sp.bag", [2, 1]), {}), x=2, n=0)


def test_the_schedule_and_admit_cannot_change_an_input_value():
    """Review S3: the schedule, ``admit`` and ``handle`` each get their own copy of an input."""

    class Meddling(DefaultSchedule):
        def next_event(self, view, x, external, declined):
            if external:
                external[0].value.append("schedule")
            return super().next_event(view, x, external, declined)

    class Values(StandardProgram):
        type = "sp.values"
        schedule = Meddling()

        def decode_input(self, body):
            return codec.decode(body)

        def admit(self, view, x, event):
            event.value.append("admit")
            return True

        def handle(self, view, x, event):
            return event.value

    p = Values()
    assert translate(p, view(p, []), x=1, n=0, inputs=[(1, codec.encode(["real"]))]).states == [[], ["real"]]
