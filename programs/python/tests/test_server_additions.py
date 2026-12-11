"""The two server additions (user-api.md §2): G1, the committed-data read on the alias credential;
G2, the exposure credential, which only binds an alias for the holder of the executor's current
right (no rebinding, no unbinding, nothing else)."""

import base64

import httpx
from tests.conftest import ring  # the SDK's M0 helper

from entelia import codec


def test_data_read_and_exposure_credential(start_server):
    server = start_server(ring(2, exposed=1, data=[codec.encode({"k": 1}), b"e1"]),
                          {"server.exposure_token_file": "exposure.token"})
    (server.dir / "aliases" / "x0").write_text("tok-x0")
    url = server.url
    data = httpx.get(f"{url}/v1/external/x0/data", headers={"Authorization": "Bearer tok-x0"})
    assert data.status_code == 200
    body = data.json()
    assert body["generation"] == 0 and body["journal_length"] == 0
    assert [base64.b64decode(m["msg"]) for m in body["data"]] == [codec.encode({"k": 1})]
    assert httpx.get(f"{url}/v1/external/x0/data").status_code == 401

    # G2: the exposure credential binds an alias only with the executor's current right, never
    # rebinds or unbinds, and opens nothing else
    exposure = {"Authorization": f"Bearer {server.token('exposure.token')}"}
    worker = {"Authorization": f"Bearer {server.token('worker.token')}"}
    got = httpx.post(f"{url}/v1/engine/acquire", headers=worker,
                     json={"worker": "w1", "executor": "gen:1", "lease_ms": 60000})
    assert got.status_code == 200, got.text
    right = got.json()["right"]

    def claim(alias, executor, worker_id, x):
        return httpx.put(f"{url}/v1/exposure/{alias}", headers=exposure,
                         json={"executor": executor, "worker": worker_id, "right": x})

    assert claim("x1", "gen:1", "w1", right + 1).status_code == 409  # not the current right
    assert claim("x1", "gen:1", "w2", right).status_code == 409  # not this Worker's right
    assert claim("x1", "gen:1", "w1", right).status_code == 204
    assert claim("x1", "gen:1", "w1", right).status_code == 204  # the same binding again
    assert claim("x0", "gen:1", "w1", right).status_code == 409  # x0 is gen:0's: no rebinding
    assert claim("x1", "gen:1", "w1", right).status_code == 204
    admin = {"Authorization": f"Bearer {server.token('admin.token')}"}
    listed = httpx.get(f"{url}/v1/admin/exposure", headers=admin).json()["exposure"]
    assert {e["alias"]: e["executor"] for e in listed} == {"x0": "gen:0", "x1": "gen:1"}
    for method, path, body in [("GET", "/v1/admin/exposure", None),
                               ("PUT", "/v1/admin/exposure/x0", {"executor": "gen:1"}),
                               ("DELETE", "/v1/admin/exposure/x1", None),
                               ("POST", "/v1/admin/revoke", {"executor": "gen:0"}),
                               ("POST", "/v1/admin/restore", {"prefix": 0}),
                               ("GET", "/v1/admin/journal", None), ("GET", "/v1/admin/snapshot", None),
                               ("GET", "/v1/admin/executors", None)]:
        assert httpx.request(method, url + path, json=body, headers=exposure).status_code == 401, path
    assert httpx.put(f"{url}/v1/exposure/x1", headers=admin,
                     json={"executor": "gen:1", "worker": "w1", "right": right}).status_code == 401


def test_no_exposure_credential_by_default(start_server):
    server = start_server(ring(1, exposed=1))
    assert not (server.dir / "exposure.token").exists()
    assert httpx.get(f"{server.url}/v1/admin/exposure", headers={"Authorization": "Bearer x"}).status_code == 401
    assert httpx.put(f"{server.url}/v1/exposure/x0", headers={"Authorization": "Bearer x"},
                     json={"executor": "gen:0", "worker": "w", "right": 0}).status_code == 401
