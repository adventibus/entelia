"""An endpoint router (``duplicate`` and ``transfer``, Level 1).

The router owns one end of a channel to a service and one to each client. A client asks for a
connection with ``connect``; in one commit the router reads it, makes a fresh channel with ``duplicate``
across its service channel (the service receives one end) and hands the other end to the client
with ``transfer``. The client and the service then talk directly, without the router: ``ping`` and
``pong``. Each connection is a channel of its own (independent of the others).
"""

from __future__ import annotations

from entelia import codec, raw
from entelia.wire import Endpoint, Init, Payload

ROUTER, SERVICE, CLIENT = "ex.router", "ex.service", "ex.client"


class Router(raw.Executor):
    type = ROUTER

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        to_service = Endpoint(Init(x["service"]), "+")
        ex = raw.Execution(activation)
        connected = x["connected"]
        for p, incoming in activation.view.endpoints.items():
            asks = incoming.count(b"connect")
            if p == to_service or not asks:
                continue
            ex.read(p, Payload([b"connect"] * asks))
            for _ in range(asks):
                end = ex.duplicate(to_service)  # the service owns the other end
                ex.transfer(end, p)  # the client receives this one
                connected += 1
        if not ex.steps:
            activation.commit(raw.Execution(activation))  # a rest
            return
        ex.compute(codec.typed(ROUTER, {**x, "connected": connected}))
        activation.commit(ex)


class Service(raw.Executor):
    type = SERVICE

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        ex = raw.Execution(activation)
        served = x["served"]
        for p, incoming in activation.view.endpoints.items():
            pings = incoming.count(b"ping")
            if not pings:
                continue
            ex.read(p, Payload([b"ping"] * pings))
            ex.compute(codec.typed(SERVICE, {"served": served + pings}) + Payload([b"pong"] * pings))
            ex.write(p, Payload([b"pong"] * pings))
            served += pings
        if not ex.steps:
            activation.commit(raw.Execution(activation))  # a rest
            return
        ex.compute(codec.typed(SERVICE, {"served": served}))
        activation.commit(ex)


class Client(raw.Executor):
    type = CLIENT

    def execute(self, activation: raw.Activation) -> None:
        _, x = codec.decode_typed(activation.view.data)
        to_router = Endpoint(Init(x["router"]), "-")
        others = [p for p in activation.view.endpoints if p != to_router]
        ex = raw.Execution(activation)
        if not x["asked"]:
            ex.compute(codec.typed(CLIENT, {**x, "asked": True}))
            ex.send(to_router, Payload.of("connect"))
        elif others and not x["pinged"]:
            ex.compute(codec.typed(CLIENT, {**x, "pinged": True}))
            ex.send(others[0], Payload.of("ping"))
        elif others and activation.view.endpoints[others[0]]:
            incoming = activation.view.endpoints[others[0]]
            ex.read(others[0], incoming)
            ex.compute(codec.typed(CLIENT, {**x, "got": x["got"] + [m.decode() for m in incoming]}))
        else:
            activation.commit(raw.Execution(activation))  # a rest
            return
        activation.commit(ex)


PROGRAMS = [Router, Service, Client]


def initial(clients: int = 2):
    from common import m0

    executors = [(ROUTER, {"service": 0, "connected": 0}), (SERVICE, {"served": 0})]
    channels = [(0, 1)]  # init(0): router +, service −
    for k in range(clients):
        executors.append((CLIENT, {"router": k + 1, "asked": False, "pinged": False, "got": []}))
        channels.append((0, k + 2))  # init(k + 1): router +, client −
    return m0(executors, channels)


if __name__ == "__main__":
    from common import main

    main(PROGRAMS, initial(), __doc__)
