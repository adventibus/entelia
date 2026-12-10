"""End to end (docs/plans/milestone-2.md, scenario 5-a and its negative cases): a user authenticates
at the gateway, gets a Session, asks the Agent to work with a Model, a Workspace, a Sandbox, an MCP
tool with a credential reference and a question to the user, and observes the result; other users
see nothing of it; secrets never enter committed data. The server's whole history is checked on the
oracle when each test ends (the SDK's fixtures)."""

from __future__ import annotations

import json

import pytest

from deployment import PLAN, SECRET, until

ALICE, BOB, CAROL = "tok-alice", "tok-bob", "tok-carol"


@pytest.mark.parametrize("deployment", ["static", "bootstrap"], indirect=True)
def test_session_task_with_every_service(deployment):
    d = deployment
    sid = d.session(ALICE)
    status, _ = d.call("POST", f"/v1/sessions/{sid}/requests", ALICE,
                       {"key": "t1", "text": "summarize /users/alice/notes/plan.md"})
    assert status == 202

    # the Agent's question reaches Alice through her User executor's committed data
    prompts = until(lambda: d.call("GET", f"/v1/sessions/{sid}/prompts", ALICE)[1]["prompts"], what="a prompt")
    assert prompts[0]["question"].startswith("Summarize /users/alice/notes/plan.md")
    status, _ = d.call("POST", f"/v1/sessions/{sid}/prompts/0", ALICE, {"key": "r1", "answer": "yes"})
    assert status == 202

    result = d.done(ALICE, sid, "t1")
    text = result["result"]["ok"]["text"]
    assert text.startswith(PLAN.splitlines()[0]), text
    assert "lines: 3" in text and f"words: {len(PLAN.split())}" in text and "style: yes" in text, text

    # the deduplicated MCP call carried its call's idempotency key
    calls = [json.loads(r) for r in (d.dir / "mcp.log").read_text().splitlines()]
    assert len(calls) == 1 and len(calls[0]["key"]) == 64, calls

    # the non-repeatable command ran once
    runs = (d.dir / "sandbox.log").read_text().splitlines()
    assert [json.loads(r)["argv"] for r in runs] == [["wc", "-l", "plan.md"]]

    # a retry with the same key and request changes nothing; another request under it conflicts
    d.call("POST", f"/v1/sessions/{sid}/requests", ALICE, {"key": "t1", "text": "summarize /users/alice/notes/plan.md"})
    d.call("POST", f"/v1/sessions/{sid}/requests", ALICE, {"key": "t1", "text": "something else"})
    until(lambda: d.request(ALICE, sid, "t1")["status"] == "conflict", what="conflict")

    # Bob: his own session; nothing of Alice's is visible to him; his scope excludes her files
    bob = d.session(BOB)
    assert d.call("GET", f"/v1/sessions/{sid}", BOB)[0] == 404
    assert d.call("GET", f"/v1/sessions/{sid}/requests/t1", BOB)[0] == 404
    assert d.call("POST", f"/v1/sessions/{sid}/requests", BOB, {"key": "x", "text": "hi"})[0] == 404
    d.call("POST", f"/v1/sessions/{bob}/requests", BOB, {"key": "b1", "text": "summarize /users/alice/notes/plan.md"})
    out = d.done(BOB, bob, "b1")["result"]["ok"]["text"]
    assert "cannot read" in out and "out_of_scope" in out, out

    # the contract checkers (run on every history at teardown) see each session's members
    from entelia_std import checks
    final = d.history()[-1]
    members = checks.sessions(final)
    kinds = {(p, final.states[c][0]) for c, p in members.items()}
    for p in ("alice", "bob"):
        assert {(p, "std.session"), (p, "std.registry"), (p, "std.ui"), (p, "std.agent")} <= kinds, kinds

    # H_cred: no secret in the journal, the committed data, or the inbox
    snapshot = d.server.admin().snapshot() if hasattr(d.server.admin(), "snapshot") else None
    blob = json.dumps(snapshot, default=str) if snapshot is not None else ""
    for f in ("state.db", "state.db-wal"):
        p = d.server.dir / f
        if p.exists():
            blob += p.read_bytes().decode("latin-1")
    for secret in (SECRET, ALICE, BOB, (d.dir / "assertion.key").read_text()):
        assert secret not in blob, f"a secret in the store: {secret[:6]}…"


def test_unauthenticated_and_unauthorized(deployment):
    d = deployment
    assert d.call("POST", "/v1/sessions", "nobody")[0] == 401
    status, body = d.call("POST", "/v1/sessions", CAROL)  # authenticated, not allowed createSession
    assert status == 202
    sid = body["session"]
    alice = d.session(ALICE)  # a later session is created: Carol's input was taken, nothing made for it
    assert alice != sid
    assert d.call("GET", f"/v1/sessions/{sid}", CAROL)[0] == 404


def test_worker_lost_during_a_nonrepeatable_run(deployment):
    """H_NR (milestone-2.md 2-b, 5-b): every Worker is killed while the Sandbox command is under
    way. The replacement does not run it again under the same call: it answers ``uncertain``; the
    Agent asks again under a new key, which runs once; the task completes."""
    d = deployment
    hold = d.dir / "hold"
    hold.write_text("")
    sid = d.session(ALICE)
    d.call("POST", f"/v1/sessions/{sid}/requests", ALICE, {"key": "t1", "text": "summarize /users/alice/notes/plan.md"})
    log = d.dir / "sandbox.log"
    until(lambda: log.exists() and log.read_text().strip(), what="the run started")
    for name in list(d.workers):
        d.kill_worker(name)
    hold.unlink()
    d.start_worker("w3")
    d.start_worker("w4")
    d.prompted(ALICE, sid)
    d.call("POST", f"/v1/sessions/{sid}/prompts/0", ALICE, {"key": "r1", "answer": "no"})
    text = d.done(ALICE, sid, "t1")["result"]["ok"]["text"]
    assert "lines: 3" in text, text
    runs = [json.loads(r) for r in log.read_text().splitlines()]
    assert len(runs) == 2 and runs[0]["tag"] != runs[1]["tag"], runs  # a new key, never the same call twice
    agent = next(x for _, t, x, _ in d.states() if t == "std.agent")
    outs = [t["out"] for t in agent["transcript"] if t.get("tool") == "sandbox"]
    assert outs[0] == {"uncertain": None} and "ok" in outs[1], outs


def test_restore_shows_the_retained_state(deployment):
    """A restore (milestone-2.md 5-c) to before the user's answer: the gateway shows the request
    dispatched, not done, and the question open again; the files and the command's run are not
    undone. Answering again completes the task."""
    d = deployment
    sid = d.session(ALICE)
    d.call("POST", f"/v1/sessions/{sid}/requests", ALICE, {"key": "t1", "text": "summarize /users/alice/notes/plan.md"})
    before = d.prompted(ALICE, sid)["journal_length"]
    d.call("POST", f"/v1/sessions/{sid}/prompts/0", ALICE, {"key": "r1", "answer": "yes"})
    d.done(ALICE, sid, "t1")
    d.server.admin().restore(before)
    r = d.request(ALICE, sid, "t1")
    assert r["status"] == "dispatched" and r["journal_length"] >= before, r
    prompts = d.call("GET", f"/v1/sessions/{sid}/prompts", ALICE)[1]["prompts"]
    assert prompts and not prompts[0]["answered"], prompts
    assert len((d.dir / "sandbox.log").read_text().splitlines()) == 1  # not undone, not repeated
    d.call("POST", f"/v1/sessions/{sid}/prompts/0", ALICE, {"key": "r2", "answer": "after restore"})
    assert "style: after restore" in d.done(ALICE, sid, "t1")["result"]["ok"]["text"]
