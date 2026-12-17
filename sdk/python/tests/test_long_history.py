"""The history check at the end of a test (verification.md §8b) when the journal is too long for one
snapshot: its final state is read in parts, and the oracle checks every one."""

from __future__ import annotations

import json
import stat
import sys

import pytest

from entelia import testing
from entelia.client import AdminClient
from entelia.errors import TooLarge
from entelia.execution import Execution
from entelia.wire import Comp, Init, Payload, plus

from .conftest import ring

MB = 2**20
LEASE_MS = 600_000  # longer than the test


def test_a_short_history_is_checked_by_its_snapshot_alone(start_server, oracle_bin):
    server = start_server(ring(2))
    engine = server.engine()
    engine.commit(engine.acquire("w", lease_ms=LEASE_MS), [Comp(Payload.of("x"))])
    assert testing.check_history(server, oracle_bin) == []
    operations = testing.ORACLE_CHECKS[-1]["operations"]
    assert operations == {"Acquire": 1, "Commit": 1, "Snapshot": 1}
    server.recorder = None  # checked here


@pytest.fixture
def long_history(start_server):
    """A journal over the snapshot's 64 MiB, with a restore, a message in a channel, two rights
    held, and a restart of the server over it."""
    server = start_server(ring(3))
    engine, admin = server.engine(), server.admin()
    a = engine.acquire("w", executor="gen:0", lease_ms=LEASE_MS)
    execution = Execution(a.view, a.x, a.n)
    execution.send(plus(Init(0)), Payload.of("message"))
    a = engine.commit(a, execution.steps).right
    engine.commit(a, [Comp(Payload.of("undone"))])
    admin.restore(1)
    a = engine.acquire("w", executor="gen:0", lease_ms=LEASE_MS)
    engine.acquire("v", executor="gen:1", lease_ms=LEASE_MS)
    for k in range(70):
        a = engine.commit(a, [Comp(Payload.of(bytes([65 + k % 26]) * MB))]).right
    engine.commit(a, [Comp(Payload.of("last"))])
    server.restart()
    with pytest.raises(TooLarge):
        admin.snapshot()
    return server


def test_a_history_over_the_snapshot_limit_is_checked_whole(long_history, oracle_bin, monkeypatch, tmp_path):
    server = long_history
    read = AdminClient.journal

    # A restore while the pages are read: they are not one history. Not checked, never a pass.
    def restored_meanwhile(self, from_=1, limit=None):
        page = read(self, from_, limit)
        if from_ == 1:
            self.restore(page["journal_length"])
        return page

    monkeypatch.setattr(AdminClient, "journal", restored_meanwhile)
    [failure] = testing.check_history(server, oracle_bin, 1000)
    assert "not checked: the journal was restored" in failure
    monkeypatch.setattr(AdminClient, "journal", read)
    engine = server.engine()
    engine.acquire("w", executor="gen:0", lease_ms=LEASE_MS)  # the restore ended both rights
    engine.acquire("v", executor="gen:1", lease_ms=LEASE_MS)

    # 1000: every record is in its commit, in the answer's view and in a page, 1 MB each or more.
    assert testing.check_history(server, oracle_bin, 1000) == []
    operations = testing.ORACLE_CHECKS[-1]["operations"]
    assert operations["Journal"] >= 5 and operations["Forget"] == 1 and operations["Snapshot"] == 1
    checked = {"Journal": 5, "Forget": 1, "Snapshot": 1}

    # The same history with one part of the final state altered is rejected, for that part.
    log = server.recorder.path
    lines = log.read_bytes().splitlines(keepends=True)
    sent = {e["id"]: e["send"] for e in (json.loads(line) for line in lines if b'"send"' in line[:80]) if "send" in e}

    def last(path: str) -> int:
        """The line of the last answer to ``path``."""
        id = max(i for i, request in sent.items() if request["path"] == path)
        [at] = [k for k, line in enumerate(lines) if line.startswith(b'{"id": %d,' % id) and b'"send"' not in line[:80]]
        return at

    def verdict(path: str, alter) -> str:
        at = last(path)
        entry = json.loads(lines[at])
        before = json.dumps(entry)
        alter(entry["answer"])
        assert json.dumps(entry) != before
        with open(log, "wb") as f:
            f.writelines([*lines[:at], json.dumps(entry).encode() + b"\n", *lines[at + 1:]])
        [failure] = testing._run_oracle(server, oracle_bin, checked)
        assert "oracle: fail: " in failure, failure
        return failure

    journal, snapshot = "/v1/admin/journal", "/v1/admin/snapshot"

    def record(page):
        page["records"][1]["steps"][0]["data"][0]["msg"] = "YQ=="

    def right(s):
        s["rights"]["gen:1"]["n"] += 1

    def channel(s):
        [end] = [end for end in "+-" if s["channels"]["init:0"][end]["h"]]
        s["channels"]["init:0"][end]["h"] = []  # the message is gone

    def issued(s):
        s["issued"] += 1

    def executable(s):
        s["executable"].pop()

    def executor(s):
        s["executors"]["gen:2"]["data"] = []

    def horizon(s):
        s["horizon"] -= 1

    assert "the journal differs: record " in verdict(journal, record)
    assert ".rights" in verdict(snapshot, right)
    assert ".channels" in verdict(snapshot, channel)
    assert ".issued" in verdict(snapshot, issued)
    assert ".executable" in verdict(snapshot, executable)
    assert ".executors" in verdict(snapshot, executor)
    assert ".horizon" in verdict(snapshot, horizon)

    # An oracle that passes without having read the pages (an older one) is no pass.
    old = tmp_path / "old-oracle"
    old.write_text(f"#!{sys.executable}\nprint('{json.dumps({'verdict': 'pass', 'detail': '', 'operations': {'Snapshot': 1}, 'inferred': []})}')\n")
    old.chmod(old.stat().st_mode | stat.S_IXUSR)
    [failure] = testing._run_oracle(server, old, checked)
    assert "not checked" in failure
    server.recorder = None  # checked here
