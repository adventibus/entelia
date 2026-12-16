"""Level 0: one method per API operation (sdk.md §5, api.md §3–§5).

Errors become the exceptions of ``entelia.errors``, named after the API codes. A request that may
have taken effect without an answer (timeout, lost connection, ``503 outcome_unknown``, another
5xx) raises ``OutcomeUnknown``; one that certainly had no effect (no connection made,
``503 store_unavailable``) raises ``Unavailable``. Settling them is the caller's (worker.md §4).
"""

from __future__ import annotations

import json
from collections.abc import Callable, Sequence
from typing import Any

import httpx

from . import errors
from .wire import (
    JSON,
    Payload,
    CommitResult,
    Input,
    Outcome,
    Right,
    RightSummary,
    Step,
    View,
    b64,
    unb64,
)

Hook = Callable[[httpx.Response], None]


class _Http:
    def __init__(self, url: str, token: str | None, timeout: float, hooks: Sequence[Hook] = (),
                 transport: httpx.BaseTransport | None = None) -> None:
        headers = {"Authorization": f"Bearer {token}"} if token else {}

        def check(response: httpx.Response) -> None:
            response.read()
            for hook in hooks:
                hook(response)

        self._client = httpx.Client(
            base_url=url.rstrip("/"), headers=headers, timeout=timeout, event_hooks={"response": [check]},
            transport=transport,
        )
        self.timeout = timeout

    def close(self) -> None:
        self._client.close()

    def request(self, method: str, path: str, *, body: JSON = None, params: dict[str, Any] | None = None,
                timeout: float | None = None, content: bytes | None = None) -> httpx.Response:
        """``body`` is sent as JSON; ``content``, already encoded JSON, is sent as it is."""
        headers = {"Content-Type": "application/json"} if content is not None else None
        try:
            response = self._client.request(
                method, path, json=body, params=params, content=content, headers=headers,
                timeout=self.timeout if timeout is None else timeout
            )
        except httpx.ConnectError as e:
            raise errors.Unavailable(f"no connection: {e}") from None
        except httpx.TransportError as e:
            raise errors.OutcomeUnknown(f"no answer: {e}") from None
        if response.is_success:
            return response
        code, message, details = None, response.text, {}
        try:
            content = response.json()
        except ValueError:
            content = None
        if isinstance(content, dict):
            code, message = content.get("error"), content.get("message", "")
            details = {k: v for k, v in content.items() if k not in ("error", "message")}
        if not isinstance(code, str):
            code = None
        cls = errors.BY_CODE.get(code or "")
        if cls is None:
            cls = errors.OutcomeUnknown if response.status_code >= 500 else errors.EnteliaError
        raise cls(message or f"{response.status_code}", status=response.status_code, details=details)


class EngineClient:
    """The Engine API, used by Workers (api.md §3)."""

    def __init__(self, url: str, token: str | None = None, timeout: float = 60.0, *,
                 hooks: Sequence[Hook] = (), transport: httpx.BaseTransport | None = None) -> None:
        self.http = _Http(url, token, timeout, hooks, transport)

    def close(self) -> None:
        self.http.close()

    def acquire(self, worker: str, *, executor: str | None = None, lease_ms: int | None = None,
                wait_ms: int = 0, types: Sequence[str] | None = None) -> Right | None:
        """An offer (or the named ``executor``). With ``types``, only executors of those program
        types are offered (api.md §3.1): a scheduling hint, not an authorization."""
        body: dict[str, Any] = {"worker": worker}
        if types is not None:
            body["types"] = list(types)
        if executor is not None:
            body["executor"] = executor
        if lease_ms is not None:
            body["lease_ms"] = lease_ms
        if wait_ms:
            body["wait_ms"] = wait_ms
        timeout = max(self.http.timeout, wait_ms / 1000 + 10)
        response = self.http.request("POST", "/v1/engine/acquire", body=body, timeout=timeout)
        if response.status_code == 204:
            return None
        a = response.json()
        return Right(a["executor"], worker, a["right"], a["n"], View.from_json(a["view"]), a["observed_at"])

    def commit(self, right: Right, steps: Sequence[Step], inputs: Sequence[int] = ()) -> CommitResult:
        """Applies the steps under ``right`` (``[]``: the empty commit). The result carries the right
        after the commit, at ``n + 1`` with the Engine's view, or ``None`` after ``term``."""
        encoded = [json.dumps(s.to_json(), separators=(",", ":")) for s in steps]
        return self.commit_body(right, self.encode_commit(right, encoded, inputs))

    @staticmethod
    def encode_commit(right: Right, encoded_steps: Sequence[str], inputs: Sequence[int] = ()) -> bytes:
        """The commit request body, with the steps given already encoded (each one JSON text): the
        bytes a Worker measures against its budget are the bytes it sends (sdk.md §6.3)."""
        head = json.dumps({"executor": right.executor, "worker": right.worker, "right": right.x, "n": right.n},
                          separators=(",", ":"))
        tail = (',"inputs":' + json.dumps(list(inputs), separators=(",", ":"))) if inputs else ""
        return (head[:-1] + ',"steps":[' + ",".join(encoded_steps) + "]" + tail + "}").encode()

    def commit_body(self, right: Right, body: bytes) -> CommitResult:
        """Sends a commit body made by ``encode_commit`` for ``right``."""
        c = self.http.request("POST", "/v1/engine/commit", content=body).json()
        after = None
        if not c.get("ended"):
            after = Right(right.executor, right.worker, right.x, c["n"], View.from_json(c["view"]), right.observed_at)
        return CommitResult(c["record"], c["generation"], after, tuple(c["inputs_ignored"]))

    def release(self, right: Right, retry_after_ms: int | None = None, timeout: float | None = None) -> None:
        body: dict[str, Any] = {"executor": right.executor, "worker": right.worker, "right": right.x}
        if retry_after_ms is not None:
            body["retry_after_ms"] = retry_after_ms
        self.http.request("POST", "/v1/engine/release", body=body, timeout=timeout)

    def heartbeat(self, worker: str, rights: Sequence[Right], lease_ms: int,
                  timeout: float | None = None) -> list[Right]:
        """Renews the leases of ``rights``; returns those that have ended."""
        body = {"worker": worker, "lease_ms": lease_ms, "rights": [r.ref() for r in rights]}
        ended = self.http.request("POST", "/v1/engine/heartbeat", body=body, timeout=timeout).json()["ended"]
        gone = {(e["executor"], e["right"]) for e in ended}
        return [r for r in rights if (r.executor, r.x) in gone]

    def outcome(self, x: int, n: int) -> Outcome:
        return Outcome.from_json(self.http.request("GET", f"/v1/engine/commits/{x}/{n}").json())

    def rights(self, worker: str) -> list[RightSummary]:
        rights = self.http.request("GET", "/v1/engine/rights", params={"worker": worker}).json()["rights"]
        return [RightSummary.from_json(r) for r in rights]

    def pending_inputs(self, right: Right) -> list[Input]:
        params = {"executor": right.executor, "worker": right.worker, "right": right.x}
        inputs = self.http.request("GET", "/v1/engine/inputs", params=params).json()["inputs"]
        return [Input.from_json(i) for i in inputs]

    def post_output(self, right: Right, key: str, output: bytes) -> bool:
        """Posts an output of an exposed executor; ``False`` if one with this key was kept already."""
        body = {"executor": right.executor, "worker": right.worker, "right": right.x, "key": key,
                "output": b64(output)}
        return self.http.request("POST", "/v1/engine/outputs", body=body).json()["stored"]


class ExternalClient:
    """The External API of one alias (api.md §4)."""

    def __init__(self, url: str, token: str | None = None, timeout: float = 60.0, *,
                 hooks: Sequence[Hook] = (), transport: httpx.BaseTransport | None = None) -> None:
        self.http = _Http(url, token, timeout, hooks, transport)

    def close(self) -> None:
        self.http.close()

    def submit(self, alias: str, body: bytes, expected_generation: int | None = None) -> int:
        """Stores an input (api.md §4). With ``expected_generation`` it is fenced to that generation:
        at another one ``GenerationChanged`` is raised and nothing is stored, and after a restore it
        is never taken (its status becomes ``fenced``)."""
        body_: dict[str, Any] = {"input": b64(body)}
        if expected_generation is not None:
            body_["expected_generation"] = expected_generation
        return self.http.request("POST", f"/v1/external/{alias}/inputs", body=body_).json()["id"]

    def status(self, alias: str, id: int) -> dict[str, Any]:
        """``{"status": "pending"}``, ``{"status": "committed" | "rolled_back", "record", "generation"}``,
        ``{"status": "fenced", "generation"}`` or ``{"status": "beyond_retention", "horizon"}``."""
        return self.http.request("GET", f"/v1/external/{alias}/inputs/{id}").json()

    def outputs(self, alias: str, after: int = 0, limit: int | None = None) -> list[dict[str, Any]]:
        """Outputs after sequence number ``after``: ``{"seq", "key", "output": bytes, "posted_ms"}``."""
        params: dict[str, Any] = {"after": after}
        if limit is not None:
            params["limit"] = limit
        outputs = self.http.request("GET", f"/v1/external/{alias}/outputs", params=params).json()["outputs"]
        return [{**o, "output": unb64(o["output"])} for o in outputs]

    def ack(self, alias: str, through: int) -> int:
        """Acknowledges the outputs with ``seq <= through``: their bodies are deleted and they are
        listed no more (api.md §4); returns how many were newly acknowledged. Safe to repeat."""
        return self.http.request("POST", f"/v1/external/{alias}/outputs/ack", body={"through": through}).json()["deleted"]


    def data(self, alias: str) -> dict[str, Any]:
        """The alias's committed data (G1): ``{"generation", "journal_length", "data": Payload}``;
        ``Ended`` when its executor has ended, ``UnknownAlias`` when the alias is not bound."""
        body = self.http.request("GET", f"/v1/external/{alias}/data").json()
        return {**body, "data": Payload.from_json(body["data"])}


class ExposureClient:
    """The exposure credential's one operation (api.md §4)."""

    def __init__(self, url: str, token: str | None = None, timeout: float = 60.0, *,
                 hooks: Sequence[Hook] = (), transport: httpx.BaseTransport | None = None) -> None:
        self.http = _Http(url, token, timeout, hooks, transport)

    def close(self) -> None:
        self.http.close()

    def claim(self, alias: str, executor: str, worker: str, right: int) -> None:
        """Binds ``alias`` to ``executor`` under its current right ``(worker, right)``; never
        rebinds an alias bound to another executor (``AliasInUse``), never unbinds."""
        self.http.request("PUT", f"/v1/exposure/{alias}",
                          body={"executor": executor, "worker": worker, "right": right})


class AdminClient:
    """The admin plane (api.md §5)."""

    def __init__(self, url: str, token: str | None = None, timeout: float = 60.0, *,
                 hooks: Sequence[Hook] = (), transport: httpx.BaseTransport | None = None) -> None:
        self.http = _Http(url, token, timeout, hooks, transport)

    def close(self) -> None:
        self.http.close()

    def revoke(self, executor: str, right: int | None = None) -> None:
        """Ends the executor's right; with ``right``, only that one, so a repeat ends no newer right."""
        body: dict[str, Any] = {"executor": executor}
        if right is not None:
            body["right"] = right
        self.http.request("POST", "/v1/admin/revoke", body=body)

    def restore(self, prefix: int, expected_generation: int | None = None) -> tuple[int, int]:
        """Restores to the first ``prefix`` records; returns ``(generation, journal_length)``.
        With ``expected_generation`` it applies only at that generation (else ``GenerationChanged``),
        so it may be repeated after an uncertain answer; without it, never repeat blindly
        (api.md §2.1)."""
        body: dict[str, Any] = {"prefix": prefix}
        if expected_generation is not None:
            body["expected_generation"] = expected_generation
        r = self.http.request("POST", "/v1/admin/restore", body=body).json()
        return r["generation"], r["journal_length"]

    def forget(self, before: int, expected_generation: int) -> int:
        """Forgets every point below ``before`` (api.md §5): restores below it are refused from
        then on, and the history at or below it is deleted. Irreversible. ``expected_generation`` is
        the generation in which ``before`` was chosen; at another one ``GenerationChanged`` is raised
        and nothing is forgotten. Safe to repeat. Returns the horizon."""
        body = {"before": before, "expected_generation": expected_generation}
        return self.http.request("POST", "/v1/admin/forget", body=body).json()["horizon"]

    def set_exposure(self, alias: str, executor: str) -> None:
        self.http.request("PUT", f"/v1/admin/exposure/{alias}", body={"executor": executor})

    def delete_exposure(self, alias: str) -> None:
        self.http.request("DELETE", f"/v1/admin/exposure/{alias}")

    def journal(self, from_: int = 1, limit: int | None = None) -> JSON:
        params: dict[str, Any] = {"from": from_}
        if limit is not None:
            params["limit"] = limit
        return self.http.request("GET", "/v1/admin/journal", params=params).json()

    def executors(self) -> JSON:
        return self.http.request("GET", "/v1/admin/executors").json()["executors"]

    def channels(self) -> JSON:
        return self.http.request("GET", "/v1/admin/channels").json()["channels"]

    def rights(self, worker: str | None = None) -> JSON:
        params = {"worker": worker} if worker is not None else None
        return self.http.request("GET", "/v1/admin/rights", params=params).json()["rights"]

    def executable(self) -> JSON:
        return self.http.request("GET", "/v1/admin/executable").json()["executable"]

    def exposure(self) -> JSON:
        """``{"generation", "exposure": [{"alias", "executor"}…]}``, ascending by alias."""
        return self.http.request("GET", "/v1/admin/exposure").json()

    def add_worker_credential(self, name: str, token_sha256: str, classes: Sequence[str] | None = None) -> JSON:
        """Adds an enabled Worker credential (engine.md §18): ``token_sha256`` is the SHA-256 of its
        token, in hex; ``classes``, the offer classes it may acquire (every class if absent). A name
        or a token used before by any credential, enabled or disabled, raises (``409 exists``); the
        same request again answers the existing credential. Returns it."""
        body: dict[str, Any] = {"name": name, "token_sha256": token_sha256}
        if classes is not None:
            body["classes"] = list(classes)
        return self.http.request("POST", "/v1/admin/worker-credentials", body=body).json()

    def disable_worker_credential(self, name: str) -> JSON:
        """Disables a Worker credential, permanently, and revokes every right acquired under it, in
        one transaction. Safe to repeat. Returns ``{"credential", "revoked"}``."""
        return self.http.request("POST", f"/v1/admin/worker-credentials/{name}/disable").json()

    def disable_all_worker_credentials(self) -> JSON:
        """The recovery step after the store was replaced by a backup (engine.md §18): disables every
        credential and revokes their rights. Returns ``{"disabled", "revoked"}``."""
        return self.http.request("POST", "/v1/admin/worker-credentials/disable-all").json()

    def worker_credentials(self) -> JSON:
        """``{"unrestricted_token", "quiesced", "credentials": [{"name", "state", "rights", …}]}``."""
        return self.http.request("GET", "/v1/admin/worker-credentials").json()

    def snapshot(self, prefix: int | None = None) -> JSON:
        """The logical snapshot; with ``prefix``, the executors and channels after the first
        ``prefix`` records, with ``generation``, ``journal_length`` and ``prefix`` and no rights,
        ``issued`` or ``executable`` (api.md §5). Read only; a prefix beyond the journal raises
        ``BadPrefix``, one below the horizon ``BeyondRetention``."""
        params = {"prefix": prefix} if prefix is not None else None
        return self.http.request("GET", "/v1/admin/snapshot", params=params).json()
