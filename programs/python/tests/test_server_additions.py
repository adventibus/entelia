"""The two server additions (user-api.md §2): G1, the committed-data read on the alias credential;
G2, the exposure credential, accepted on the exposure operations only."""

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

    exposure = {"Authorization": f"Bearer {server.token('exposure.token')}"}
    assert httpx.put(f"{url}/v1/admin/exposure/x1", json={"executor": "gen:1"}, headers=exposure).status_code == 204
    listed = httpx.get(f"{url}/v1/admin/exposure", headers=exposure).json()["exposure"]
    assert {e["alias"]: e["executor"] for e in listed} == {"x0": "gen:0", "x1": "gen:1"}
    for method, path, body in [("POST", "/v1/admin/revoke", {"executor": "gen:0"}),
                               ("POST", "/v1/admin/restore", {"prefix": 0}),
                               ("GET", "/v1/admin/journal", None), ("GET", "/v1/admin/snapshot", None),
                               ("GET", "/v1/admin/executors", None)]:
        assert httpx.request(method, url + path, json=body, headers=exposure).status_code == 401, path
    assert httpx.delete(f"{url}/v1/admin/exposure/x1", headers=exposure).status_code == 204
    admin = {"Authorization": f"Bearer {server.token('admin.token')}"}
    assert httpx.get(f"{url}/v1/admin/exposure", headers=admin).status_code == 200


def test_no_exposure_credential_by_default(start_server):
    server = start_server(ring(1, exposed=1))
    assert not (server.dir / "exposure.token").exists()
    assert httpx.get(f"{server.url}/v1/admin/exposure", headers={"Authorization": "Bearer x"}).status_code == 401
