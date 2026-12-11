"""The Sandbox's call discipline, on the program alone (``translate``, no server)."""

from __future__ import annotations

from entelia.program import translate
from entelia.wire import Endpoint, Init, Payload, View

from entelia_std.services import Sandbox, SandboxState

VIA, WS = Endpoint(Init(0), "+"), Endpoint(Init(1), "+")


def run(state: SandboxState, owned=(VIA, WS)) -> SandboxState:
    p = Sandbox()
    commit = translate(p, View(p.typed_state(state), {e: Payload([]) for e in owned}), x=5, n=1)
    return commit.states[-1]


def test_one_intent_per_call_when_the_call_is_read_twice():
    """SEL4 T0: the same call(κ, q) read twice while its attach was outstanding gives two attach
    replies; only the first records an intent (found by review)."""
    req = {"op": "run", "argv": ["true"], "ws": WS.to_json()}
    job = {"via": VIA.to_json(), "key": 7, "req": req, "attached": {"root": "/x"}}
    s = SandboxState(work=[dict(job), dict(job)], lent=[{"ws": WS.to_json(), "via": VIA.to_json(), "key": 7}])
    s = run(s)
    s = run(s)
    intents = [e for e in s.record if e["key"] == 7]
    assert len(intents) == 1 and intents[0]["st"] == "intent", s.record


def test_a_lent_end_is_refused_to_another_call():
    other = Endpoint(Init(2), "+")
    s = SandboxState(lent=[{"ws": WS.to_json(), "via": VIA.to_json(), "key": 7}],
                     work=[{"via": other.to_json(), "key": 1, "req": {"op": "run", "argv": ["true"], "ws": WS.to_json()}}])
    p = Sandbox()
    commit = translate(p, View(p.typed_state(s), {e: Payload([]) for e in (VIA, WS, other)}), x=5, n=1)
    sent = [st for st in commit.steps if type(st).__name__ == "Write"]
    assert any(b"workspace_in_use" in m for st in sent for m in st.value.items() for m in [m[0]]), commit.steps
    assert commit.states[-1].lent == s.lent  # still lent to the first call
