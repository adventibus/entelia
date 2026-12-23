"""A Tally client: the External API only (api.md §4). No Worker API, no admin API, no SDK program code."""

from __future__ import annotations

import json

from entelia import codec
from entelia.client import ExternalClient


class Tally:
    def __init__(self, url: str, token: str, alias: str = "tally", **kw) -> None:
        self.alias, self.api = alias, ExternalClient(url, token, **kw)

    def add(self, key: str, counter: str, n: int) -> int:
        """Submits a request; its answer comes as the output keyed ``key``."""
        return self.api.submit(self.alias, json.dumps({"key": key, "counter": counter, "n": n}).encode())

    def answers(self) -> dict[str, dict]:
        """Every output posted so far, by key."""
        return {o["key"]: json.loads(o["output"]) for o in self.api.outputs(self.alias)}

    def totals(self) -> dict[str, int]:
        """The totals in the desk's committed data (an observation, G1)."""
        found = codec.decode_typed(self.api.data(self.alias)["data"])
        assert found is not None and found[0] == "tally.desk"
        return dict(found[1]["totals"])

    def status(self, input_id: int) -> str:
        return self.api.status(self.alias, input_id)["status"]
