"""Level 2, the Standard Program Model (sdk.md §4, Core C9; verification.md §8a).

Local tests call ``translate`` on hand-built views and compare the steps with C9.3 exactly. Server
tests run sample programs (``standard_programs.py``) on a Worker against a real server with the
SDK's checks on; every transition they make is recorded and replayed on the oracle when the test
ends (``start_server(..., oracle=True)``), and every response is checked against the API document.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import sys
import time
from pathlib import Path

import pytest

from entelia import codec
from entelia.errors import ProgramError
from entelia.execution import Execution, IllegalStep
from entelia.program import (
    ChannelEvent,
    DefaultSchedule,
    StandardProgram,
    Transition,
    check_spawn,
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

from .conftest import kill_at_boundary

from . import standard_programs as sp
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
)

FAST = {"wait_ms": 500, "backoff": Backoff(0.02, 0.2), "error_retry_ms": 100, "max_error_retry_ms": 200}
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
    """This executor's commits as the Worker sent them (from the transcript), in record order;
    ``steps`` parsed."""
    events = [json.loads(line)["commit"] for line in server.transcript.path.read_text().splitlines()
              if "commit" in line]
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


@pytest.mark.parametrize("final", [0, "", []], ids=repr)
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


@pytest.mark.parametrize("final", [0, "", []], ids=repr)
def test_translation_on_the_server(start_server, final):
    """P-1: after every commit the data is one typed state of τ; the commits are C9.3's."""
    program = type("FalsyCollect", (Collect,), {"type": "sp.collect", "final": final})
    server = start_server(m0([("sp.collect", []), ("sp.idle", {})], [(1, 0, [], ["a", "b", "c"])]), oracle=True)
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
    server = start_server(m0([("sp.inbox", {"total": 0, "words": []})], exposure={"in": 0}), oracle=True)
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
    ), oracle=True)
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
    server = start_server(m0([("sp.picky", {"phase": 0, "read": []}), ("sp.idle", {})], [(1, 0, [], ["a", "b"])]),
                          oracle=True)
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
    """A Worker process whose handler sleeps (``setup``); killed while it is in the handler (once
    the spy saw ``until_spied``), with no request of its own in flight. It records its
    transitions in the server's transcript."""
    script = tmp_path / "doomed.py"
    script.write_text(
        "import sys\n"
        f"sys.path.insert(0, {str(HERE.parent)!r})\n"
        "from entelia.worker import Worker\n"
        "from tests.conftest import gated_client\n"
        "from tests import standard_programs as sp\n"
        "from pathlib import Path\n"
        f"{setup}\n"
        "class Mark(sp.Spy):\n"
        "    def __call__(self, what, program, x, event, view):\n"
        "        Path(sys.argv[3]).write_text(what)\n"
        "sp.SPY.__class__ = Mark\n"
        "client = gated_client(sys.argv[1], sys.argv[2], Path(sys.argv[4]), Path(sys.argv[5]))\n"
        f"Worker(sys.argv[1], [{programs}], client=client, lease_ms=1000, wait_ms=500, worker_id='doomed').run()\n"
    )
    mark, die = tmp_path / "mark", tmp_path / "die"
    child = subprocess.Popen([sys.executable, str(script), server.url, server.token("worker.token"), str(mark),
                              str(server.transcript.path), str(die)])
    try:
        until(lambda: mark.exists() and mark.read_text() == until_spied, 30, "the doomed Worker is in its handler")
    finally:
        kill_at_boundary(child, die)


def test_atomic_intake_and_deferred_work_across_a_worker_kill(start_server, tmp_path: Path):
    """P-5: killed after the handler ran, before the commit: the occurrence is still in ``h(p)``
    and the state unchanged. P-3 deferred work: queued by a handler, done by a later transition."""
    server = start_server(m0([("sp.worklist", {"queue": [], "done": []}), ("sp.idle", {})],
                             [(1, 0, [], ["j1", "j2"]), (0, 1)]), oracle=True)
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
    server = start_server(m0([("sp.parent", {"spawned": 0})]), oracle=True)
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
    server = start_server(m0([("sp.ticker", 0)]), oracle=True)
    run(server, [Ticker])
    assert states(server.admin())["gen:0"] == ("sp.ticker", 5)
    sent = commits(server, "gen:0")
    assert [len(c["steps"]) for c in sent] == [1] * 5 + [0]


def progress(mark: Path) -> int:
    """The count a Worker wrote last; read once, as the Worker may be rewriting it."""
    text = mark.read_text() if mark.exists() else ""
    return int(text) if text.isdigit() else -1


def test_worker_replacement_and_restore(start_server, tmp_path: Path):
    """P-7: executors moved between Workers at random (kills) continue from their committed state;
    after a restore each decoded state is the one its last kept record wrote."""
    rng = random.Random(5)
    server = start_server(m0([("sp.ticker", 0)] * 3), oracle=True)
    admin = server.admin()
    for round_ in range(3):
        script = tmp_path / f"w{round_}.py"
        mark = tmp_path / f"mark{round_}"
        script.write_text(
            "import sys\n"
            f"sys.path.insert(0, {str(HERE.parent)!r})\n"
            "from pathlib import Path\n"
            "from entelia.worker import Worker\n"
            "from tests.conftest import gated_client\n"
            "from tests import standard_programs as sp\n"
            "class Slow(sp.Ticker):\n"
            f"    limit, mark, pause = 40, {str(mark)!r}, 0.1\n"
            "client = gated_client(sys.argv[1], sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4]))\n"
            "Worker(sys.argv[1], [Slow], client=client, lease_ms=1000, wait_ms=500).run()\n"
        )
        die = tmp_path / f"die{round_}"
        child = subprocess.Popen([sys.executable, str(script), server.url, server.token("worker.token"),
                                  str(server.transcript.path), str(die)])
        calls = rng.randint(3, 12)
        # Killed between two of its requests: other activations may be committing meanwhile, so a
        # SIGKILL could lose an applied commit from the transcript.
        until(lambda mark=mark, calls=calls: progress(mark) >= calls, 30, "the Worker made progress")
        kill_at_boundary(child, die)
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
                             [(1, 0, [], ["open", "a", "b", "open"]), (0, 1)]), oracle=True)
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
    """Lean ``Fin``: after ``term`` nothing; the transition's state is still checked."""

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

    server = start_server(m0([("sp.ender", "live"), ("sp.idle", {})]), oracle=True)
    run(server, [Ender, Idle])
    assert list(states(server.admin())) == ["gen:1"]
    [c] = commits(server, "gen:0")
    assert c["steps"] == [{"op": "term"}] and c["view"] is None


def test_an_input_is_rolled_back_with_its_record(start_server):
    """P-5: the input is marked taken by exactly the record that took it in; a restore before
    that record rolls the marking back with it (architecture.md §3.9: it is not offered again;
    the client resubmits)."""
    server = start_server(m0([("sp.inbox", {"total": 0, "words": []})], exposure={"in": 0}), oracle=True)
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


def test_none_is_never_a_state():
    """``None`` means "not a state" (``state_of``): refused as an initial state, as a handler's
    or a transition's state, and when ``decode`` gives it back."""
    collect = Collect()
    with pytest.raises(ProgramError, match="None is not a state"):
        collect.check_initial(None)
    collect.final = None
    with pytest.raises(ProgramError, match="None is not a state"):
        translate(collect, view(collect, ["a", "b"], {minus(E): Payload.of("c")}), x=1, n=0)

    class Forgetful(Collect):
        type = "sp.forgetful"

        def decode(self, v):
            return None if v == ["a"] else v

    forgetful = Forgetful()
    with pytest.raises(ProgramError, match="None is not a state"):
        translate(forgetful, view(forgetful, [], {minus(E): Payload.of("a")}), x=1, n=0)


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
    """The schedule picks a pending input; its value is the decoded body, not one it makes up."""
    from entelia.program import ExternalEvent

    class Forger(DefaultSchedule):
        def next_event(self, view, x, external, declined):
            return ExternalEvent(external[0].input_id, 1000) if external and not declined else None

    program = type("ForgedInbox", (Inbox,), {"schedule": Forger(), "type": "sp.inbox.forged"})()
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

    def commit(self, steps, inputs):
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
    return sum(1 for line in server.transcript.path.read_text().splitlines()
               if "acquire" in line and json.loads(line)["acquire"]["executor"] == executor)


def test_an_input_the_program_does_not_take_does_not_spin(start_server):
    """A pending body ``decode_input`` refuses keeps the executor eligible; each activation that
    does nothing releases with ``idle_retry_ms``, so it is offered at that pace, not in a loop."""
    server = start_server(m0([("sp.inbox", {"total": 0, "words": []})], exposure={"in": 0}), oracle=True)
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
                             exposure={"in": 0, "batch": 2}), oracle=True)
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
                             [(1, 0, [], ["j1", "j2"]), (0, 1)]), oracle=True)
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
    server = start_server(m0([("sp.picky", {"phase": 0, "read": []}), ("sp.idle", {})], [(1, 0, [], ["a", "b"])]),
                          oracle=True)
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
                             [(1, 0, [], ["open", "x", "open", "y"]), (0, 1)]), oracle=True)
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
                             [(1, 0, [], ["2", "3"]), (3, 2, [], ["s"])]), oracle=True)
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

            return Transition(lambda ex: {"children": [ends[0].to_json()["chan"]["alloc"]]}, fragment)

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
            return body.decode() if body == b"end" else None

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
            return body.decode() if body == b"end" else None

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
