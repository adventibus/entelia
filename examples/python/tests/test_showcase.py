"""The showcase graph, path by path: a revision loop that spawns new reviewers, a deadline that
goes on with what answered, a person who accepts or rejects, and a message that stops the run."""

from __future__ import annotations

import fakes
import pytest
import showcase
from support import committed, until

from entelia.testing import engine_available, runtime

pytestmark = [pytest.mark.skipif(not engine_available(), reason="build the engine first"), pytest.mark.timeout(120)]
SOURCES = ["alpha", "beta", "gamma"]  # scores (length × 10): 50, 40, 50 against a bar of 50


def board(tmp_path):
    return runtime(tmp_path, agents=showcase.AGENTS, effects=fakes.ALL)


async def test_a_revision_goes_around_again_with_new_reviewers(tmp_path):
    fakes.SCRIPT[("score", "beta", 2)] = "value:80"  # beta fails the bar in round 1, passes in round 2
    async with board(tmp_path) as rt:
        out = await rt.result(await rt.start("demo:board", {"sources": SOURCES}, run="sc1"))
        assert out["rounds"] == 2 and out["verdicts"] == [
            {"alpha": "pass", "beta": "revise", "gamma": "pass"}, {"alpha": "pass", "beta": "pass", "gamma": "pass"}]
        steps = await committed(rt.client, "sc1")
        assert ("tally", "join", "collect") in steps  # the loop
        assert [s for s in steps if s[1] == "spawn"] == [("review", "spawn", "tally")] * 2
        kids = [a for a in (await rt.client.run("sc1"))["agents"] if a["parent"] == "sc1"]
        assert len(kids) == 6 and {a["how"] for a in kids} == {"finish"}  # three reviewers per round


async def test_a_deadline_goes_on_with_what_answered(tmp_path):
    fakes.SCRIPT[("fetch", "gamma", 1)] = "gate:gamma"  # never answers in time
    async with board(tmp_path) as rt:
        run = await rt.start("demo:board", {"sources": ["alpha", "gamma"], "deadline": 1}, run="sc2")
        await until(lambda: _committed(rt, "sc2", ("review", "spawn", "tally")), timeout=30)
        fakes.open_gate("gamma")  # the late answer resolves; nobody takes it
        out = await rt.result(run)
        assert out["items"] == ["alpha"] and out["verdicts"] == [{"alpha": "pass"}]


@pytest.mark.parametrize("accept, status", [(True, "done"), (False, "failed")])
async def test_a_person_decides_when_the_rounds_run_out(tmp_path, accept, status):
    async with board(tmp_path) as rt:  # beta never reaches the bar: two rounds, then a person
        run = await rt.start("demo:board", {"sources": SOURCES, "rounds": 2}, run=f"sc3{accept}")
        row = await rt.wait(run)
        assert row["status"] == "attention"
        [task] = [t for t in await rt.tasks() if t["run"] == run]
        assert task["question"].startswith("Round 2 did not pass")
        await rt.answer(run, task["id"], accept)
        assert (await rt.client.wait(run, 60, stop_on=()))["status"] == status


async def test_a_message_stops_the_run_and_cancels_what_runs(tmp_path):
    for s in SOURCES:
        fakes.SCRIPT[("fetch", s, 1)] = f"gate:{s}"
    async with board(tmp_path) as rt:
        run = await rt.start("demo:board", {"sources": SOURCES}, run="sc4")
        await until(lambda: _committed(rt, "sc4", ("collect", "emit", "gather")))
        await rt.client.send(run, "stop")
        out = await rt.result(run)
        assert out["stopped"] is True and out["items"] == []
        assert ("gather", "cancel", "report") in await committed(rt.client, "sc4")


async def _committed(rt, run, step):
    return step in await committed(rt.client, run)
