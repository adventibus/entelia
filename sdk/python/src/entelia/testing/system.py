"""A system of executors in one process, without a server: for the tests of programs
(docs/plans/sdk-interface.md §4.2, §5).

It applies commits as Formal's Distributed Execution Model does: an activation observes once, its
commits keep what others wrote meanwhile, and an executor that made the empty commit is executable again
only when its context differs from the one it declared. It is a test double, not an Engine: no
durability, no leases, no limits of size but the budget's.

    s = System([Agent, Tool])
    a, t = s.channel()
    s.add("agent", Agent, AgentState(tool=a), [a])
    s.add("tool", Tool, ToolState(), [t])
    s.run()
"""

from __future__ import annotations

import dataclasses
from collections.abc import Callable, Iterable
from typing import Any

from .. import codec, errors, raw
from ..budget import effective
from ..execution import check
from ..schema import to_payload
from ..wire import Alloc, Close, Comp, Dup, Endpoint, Init, Input, Payload, Read, Spawn, Term, View, Write, Xfer
from ..wire import Right


class Crash(BaseException):
    """The Worker dies here."""


@dataclasses.dataclass
class _Entity:
    data: Payload
    endpoints: set[Endpoint]
    declared: View | None = None  # the context it declared itself done on
    not_before: int = 0  # ``RetryLater``: the step of the run it may be offered at again
    rested: View | None = None  # an exposed executor that did nothing: the context it did it on


class _Act:
    """What ``raw.Activation`` wraps: one right on ``system``."""

    def __init__(self, system: System, name: str, program: Any) -> None:
        self.system, self.name = system, name
        self.budget = effective(program.budget, None, None)
        self.right = Right(name, "test", system.next_right(), 0, system.context(name), len(system.journal))
        self.ended = self.spent = False
        self.deadline_left_ms = None

    @property
    def view(self) -> View:
        return self.right.view

    def inputs(self) -> list[Input]:
        return list(self.system.inputs.get(self.name, ()))

    def output(self, key: str, body: bytes) -> None:
        """K4 egress: kept in ``system.outputs``, the first output per key."""
        self.system.outputs.setdefault(self.name, {}).setdefault(key, body)

    def commit(self, execution: Any, inputs: Iterable[int] = (), refusal: bool = False) -> None:
        if self.ended:
            raise errors.ActivationOver("the right has ended")
        steps = list(execution.steps)
        after = check(self.view, self.right.n, steps) if steps else self.view
        self.system.apply(self, steps, after, list(inputs))
        if after is None:
            self.ended = True
        else:
            self.right = dataclasses.replace(self.right, n=self.right.n + 1, view=after)
        self.system.applied(self)


class System:
    def __init__(self, programs: Iterable[type[raw.Executor]]) -> None:
        self.programs: dict[str, Any] = {p.type: p for p in programs}
        self.executors: dict[str, _Entity] = {}
        self.incoming: dict[Endpoint, Payload] = {}
        self.inputs: dict[str, list[Input]] = {}
        self.outputs: dict[str, dict[str, bytes]] = {}  # K4 egress, per executor and key
        self.journal: list[tuple[str, int, list[Any]]] = []  # (executor, right, steps)
        self.history: list[dict] = []  # with ``keep``: the snapshot after each commit, in the form of the admin API
        self.records: list[dict] = []  # the commits themselves, realized, in that form
        self.keep = False
        self.crash_at: int | None = None  # the Worker dies after this commit (1 = the first)
        self.lose_answer = False
        self.time = self._right = self._channels = 0
        self.before_commit: Callable[[str, list[Any]], None] | None = None  # others may act here

    # ---- the start --------------------------------------------------------------------------------

    def channel(self) -> tuple[Endpoint, Endpoint]:
        """A new channel of the initial state: its two endpoints."""
        e = Endpoint(Init(self._channels), "+")
        self._channels += 1
        self.incoming[e] = self.incoming[e.dual] = Payload()
        return e, e.dual

    def add(self, name: str, program: Any, state: Any = None, owns: Iterable[Endpoint] = (), **fields: Any) -> str:
        self.executors[name] = _Entity(program.initial(state, **fields), set(owns))
        return name

    def outside(self, name: str, owns: Iterable[Endpoint]) -> Outside:
        """An executor without a program, which the test plays itself."""
        self.executors[name] = _Entity(Payload(), set(owns))
        return Outside(self, name)

    def input(self, name: str, body: bytes) -> None:
        ids = self.inputs.setdefault(name, [])
        self._right += 1
        ids.append(Input(self._right, body, self.time))

    # ---- reading ------------------------------------------------------------------------------------

    def state(self, name: str) -> Any:
        type_, value = self._typed(name)
        return self.programs[type_].State.from_value(value)

    def _typed(self, name: str) -> tuple[str, Any]:
        found = codec.decode_typed(self.executors[name].data)
        assert found is not None, f"{name} has no program"
        return found

    def named(self, type_: str) -> list[str]:
        """The live executors of a type."""
        return [n for n, e in self.executors.items() if (t := codec.decode_typed(e.data)) is not None and t[0] == type_]

    def context(self, name: str) -> View:
        e = self.executors[name]
        return View(e.data, {p: self.incoming[p] for p in e.endpoints})

    def executable(self) -> list[str]:
        out = []
        for n, e in self.executors.items():
            if codec.decode_typed(e.data) is None:
                continue  # played by the test
            if e.declared is None or e.declared != self.context(n):
                out.append(n)
        return out

    def sent(self, message: Any) -> list[Any]:
        """Every message of a type ever written, in the order of the journal."""
        raws = [m for _, _, steps in self.journal for s in steps if isinstance(s, Write) for m, c in s.value.items() for _ in range(c)]
        return [x for m in raws if isinstance(x := message.from_bytes(m), message)]

    def snapshot(self) -> dict:
        """The state in the form of the Engine's ``GET /v1/admin/snapshot``."""
        owner = {p: n for n, e in self.executors.items() for p in e.endpoints}
        channels: dict[str, dict] = {}
        for p, h in self.incoming.items():
            c = p.chan
            k = f"init:{c.k}" if isinstance(c, Init) else f"alloc:{c.x}:{c.n}:{c.i}"
            channels.setdefault(k, {})[p.sign] = {"owner": owner.get(p), "h": h.to_json()}
        return {"executors": {n: {"data": e.data.to_json()} for n, e in self.executors.items()}, "channels": channels}

    def note(self, actor: str, steps: list[dict]) -> None:
        if self.keep:
            self.records.append({"index": len(self.records) + 1, "actor": actor, "steps": steps})
            self.history.append(self.snapshot())

    # ---- running ------------------------------------------------------------------------------------

    def next_right(self) -> int:
        self._right += 1
        return self._right

    def activate(self, name: str) -> None:
        """One activation, with a new instance of the program, as on another Worker."""
        e = self.executors[name]
        program = self.programs[self._typed(name)[0]]()
        commits = len(self.journal)
        idle = False
        try:
            act = _Act(self, name, program)
            program._run(act)
            idle = act.right.n == 0 and not act.ended
        except errors.RetryLater as r:
            e.not_before = self.time + max(1, r.after_ms)
        except errors.ActivationOver:
            pass
        if idle and len(self.journal) == commits:
            e.not_before, e.rested = self.time + 1_000, act.view

    def run(self, limit: int = 10_000) -> None:
        """Activates until no executor is executable, or each waits for an input nobody gives."""
        turn = 0
        for _ in range(limit):
            for n, e in self.executors.items():
                if e.rested is not None and (e.rested != self.context(n) or self.inputs.get(n)):
                    e.not_before, e.rested = 0, None  # something came: offered at once
            names = [n for n in self.executable() if not self._waits_for_input(n)]
            if not names:
                return
            now = [n for n in names if self.executors[n].not_before <= self.time]
            if not now:
                self.time = min(self.executors[n].not_before for n in names)
                continue
            turn += 1
            self.time += 1
            self.activate(now[turn % len(now)])
        raise AssertionError(f"still executable after {limit} activations: {self.executable()}")

    def _waits_for_input(self, name: str) -> bool:
        e = self.executors[name]
        if self.inputs.get(name) or e.not_before <= self.time:
            return False
        type_, value = self._typed(name)
        p = self.programs[type_]()
        return getattr(p, "accepts_input", lambda s: False)(p.State.from_value(value))

    # ---- commits ------------------------------------------------------------------------------------

    def apply(self, act: _Act, steps: list[Any], after: View | None, inputs: list[int]) -> None:
        if self.before_commit is not None:
            f, self.before_commit = self.before_commit, None
            f(act.name, steps)
        me = self.executors[act.name]
        self.journal.append((act.name, act.right.x, steps))
        if not steps:
            me.declared = act.view
            return
        owner = {p: n for n, e in self.executors.items() for p in e.endpoints}
        if self.keep and not self.history:
            self.history.append(self.snapshot())
        real = [s.to_json() for s in steps]

        def give(p: Endpoint, name: str) -> None:
            self.executors[name].endpoints.add(p)
            owner[p] = name

        for i, s in enumerate(steps, 1):
            match s:
                case Comp(data):
                    me.data = data
                case Write(p, rest, value):
                    me.data = rest
                    self.incoming[p.dual] += value
                case Read(p, _, value):
                    real[i - 1]["ep"] = p.dual.to_json()  # realized: the end it was written through
                    me.data += value
                    self.incoming[p] -= value  # arrivals since the observation stay
                case Spawn(init, chan, sign):
                    assert chan == Alloc(act.right.x, act.right.n, i), "not the canonical name"
                    real[i - 1]["child"] = f"x{chan.x}.{chan.n}.{chan.i}"
                    e = Endpoint(chan, sign)
                    self.incoming[e] = self.incoming[e.dual] = Payload()
                    self.executors[f"x{chan.x}.{chan.n}.{chan.i}"] = _Entity(init, {e.dual})
                    owner[e.dual] = f"x{chan.x}.{chan.n}.{chan.i}"
                    give(e, act.name)
                case Dup(via, chan, sign):
                    e = Endpoint(chan, sign)
                    self.incoming[e] = self.incoming[e.dual] = Payload()
                    give(e, act.name)
                    give(e.dual, owner[via.dual])
                case Xfer(p, via):
                    me.endpoints.discard(p)
                    real[i - 1]["target"] = owner[via.dual]
                    give(p, owner[via.dual])
                case Close(chan):
                    for p in (Endpoint(chan, "+"), Endpoint(chan, "-")):
                        me.endpoints.discard(p)
                        assert not self.incoming.pop(p)
                case Term():
                    del self.executors[act.name]
        me.declared = None
        self.note(act.name, real)
        if inputs:
            self.inputs[act.name] = [i for i in self.inputs[act.name] if i.id not in inputs]

    def applied(self, act: _Act) -> None:
        if self.crash_at is not None and len(self.journal) >= self.crash_at:
            self.crash_at = None
            raise Crash()


class Outside:
    """An executor the test plays: it reads and writes when the test says so."""

    def __init__(self, system: System, name: str) -> None:
        self.system, self.name = system, name

    @property
    def endpoints(self) -> set[Endpoint]:
        return self.system.executors[self.name].endpoints

    def send(self, endpoint: Endpoint, message: Any) -> None:
        assert endpoint in self.endpoints, "not its endpoint"
        self._start()
        self.system.incoming[endpoint.dual] += to_payload(message)
        self.system.note(self.name, [Write(endpoint, Payload(), to_payload(message)).to_json()])

    def _start(self) -> None:
        if self.system.keep and not self.system.history:
            self.system.history.append(self.system.snapshot())

    def give(self, endpoint: Endpoint, via: Endpoint) -> None:
        other = next(n for n, e in self.system.executors.items() if via.dual in e.endpoints)
        self.endpoints.discard(endpoint)
        self.system.executors[other].endpoints.add(endpoint)

    def read(self, message: Any, endpoint: Endpoint | None = None) -> list[Any]:
        """Takes and returns the messages of a type."""
        out = []
        for p in sorted(self.endpoints, key=Endpoint.sort_key) if endpoint is None else [endpoint]:
            for m, c in self.system.incoming[p].items():
                if isinstance(x := message.from_bytes(m), message):
                    out += [x] * c
                    self._start()
                    self.system.incoming[p] -= Payload({m: c})
                    self.system.note(self.name, [Read(p.dual, Payload(), Payload({m: c})).to_json()])
        return out


def same_view_again(system: System) -> list[str]:
    """§4.2: every executor that made the empty commit is run again on the same context, by a new
    instance. What then changes something broke the contract of a plain return."""
    broken = []
    for n, e in system.executors.items():
        if e.declared is None or codec.decode_typed(e.data) is None or e.declared != system.context(n):
            continue
        before = len(system.journal)
        e.declared = None
        system.activate(n)
        if any(steps for _, _, steps in system.journal[before:]):
            broken.append(n)
        e.declared = e.declared or system.context(n)
        del system.journal[before:]
    return broken


def crash_everywhere(build: Callable[[], System], drive: Callable[[System], None], holds: Callable[[System], None]) -> int:
    """§5: the scenario undisturbed, then once for every commit, the Worker dying right after it and
    another going on from the committed state. ``drive`` runs the system (it is called again after
    the crash, so it must only go on); ``holds`` asserts the program's contract. Returns the commits."""
    s = build()
    drive(s)
    holds(s)
    assert not (b := same_view_again(s)), f"done, but not done on the same view: {b}"
    total = len(s.journal)
    for at in range(1, total + 1):
        s = build()
        s.crash_at = at
        try:
            drive(s)
        except Crash:
            drive(s)
        try:
            holds(s)
        except AssertionError as e:
            raise AssertionError(f"after a crash at commit {at} of {total}: {e}") from e
    return total
