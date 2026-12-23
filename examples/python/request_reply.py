"""A request and its reply, with the SDK's standard level (docs/spec/sdk.md §4).

The client sends a request and enters ``REQUESTED`` in one commit: the change of its own durable state
and the message to another executor are one atomic step, applied together or not at all. While the
request is served no Python execution of the client exists; the reply is taken in by a handler in a
later activation, perhaps on another Worker. The server takes each request into its state with a
handler and answers it from its state function, so a request is answered once, from what was committed.
"""

from __future__ import annotations

from enum import Enum

from entelia import Endpoint, Message, StandardExecutor, State, codec, handle, state

CLIENT, SERVER = "ex.rr_client", "ex.rr_server"


class Request(Message, tag="request"):
    key: int
    content: str


class Result(Message, tag="result"):
    key: int
    content: str


class Phase(Enum):
    READY = "ready"
    REQUESTED = "requested"
    DONE = "done"


class ClientState(State):
    phase: Phase = Phase.READY
    service: Endpoint | None = None
    key: int = 0
    request: str = "hello"
    result: str | None = None


class Client(StandardExecutor[ClientState]):
    type = CLIENT
    control_field = "phase"

    @handle(Result)
    def answered(self, ctx, result: Result) -> None:
        if ctx.control is not Phase.REQUESTED or result.key != ctx.state.key:
            return  # not the answer awaited: read and dropped
        ctx.state.result = result.content
        ctx.enter(Phase.DONE)

    @state(Phase.READY)
    def ask(self, ctx) -> None:
        s = ctx.state
        s.key += 1
        ctx.send(s.service, Request(s.key, s.request))  # one commit: the request and the new phase
        ctx.enter(Phase.REQUESTED)

    @state(Phase.REQUESTED)
    def wait(self, ctx) -> None:
        pass  # nothing to do on this view: the client rests until the reply arrives


class Pending(State):
    """A request taken in, not answered yet: through which end it came."""
    via: Endpoint
    key: int
    content: str


class ServerState(State):
    pending: list[Pending] = []
    served: int = 0


class Server(StandardExecutor[ServerState]):
    type = SERVER

    @handle(Request)
    def take(self, ctx, request: Request) -> None:
        ctx.state.pending.append(Pending(via=ctx.via, key=request.key, content=request.content))

    @state
    def answer(self, ctx) -> None:
        s = ctx.state
        while s.pending:
            p = s.pending.pop(0)
            ctx.send(p.via, Result(p.key, p.content.upper()))
            s.served += 1
            ctx.commit()


PROGRAMS = [Client, Server]


def initial():
    from common import m0
    from entelia.wire import Init, minus

    return m0([(CLIENT, ClientState(service=minus(Init(0))).to_value()), (SERVER, ServerState().to_value())],
              [(1, 0)])  # init(0): the server owns +, the client −


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
