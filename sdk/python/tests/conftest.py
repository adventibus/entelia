"""A real ``entelia-server`` per test (sdk.md §7), and every response checked against
``api/openapi.yaml`` (verification.md §8): its status documented for the operation, its body valid
under the documented schema."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import httpx
import jsonschema
import yaml

from entelia.testing import *  # noqa: F403 — the harness: fixtures and hooks (also for examples/ and tests/system)
from entelia.testing import HOOK_FAILURES, ORACLE_CHECKS, RESPONSE_HOOKS  # noqa: F401

REPO = Path(__file__).resolve().parents[3]


# ---- OpenAPI conformance ---------------------------------------------------------------------------


class OpenApi:
    def __init__(self) -> None:
        self.doc = yaml.safe_load((REPO / "api" / "openapi.yaml").read_text())
        self.routes = [
            (re.compile("^" + re.sub(r"\{[^}]+\}", "[^/]+", template) + "$"), template)
            for template in self.doc["paths"]
        ]
        self.validators: dict[str, jsonschema.Validator] = {}

    def resolve(self, value: Any) -> Any:
        while isinstance(value, dict) and "$ref" in value:
            node: Any = self.doc
            for part in value["$ref"].lstrip("#/").split("/"):
                node = node[part.replace("~1", "/").replace("~0", "~")]
            value = node
        return value

    def check(self, response: httpx.Response) -> None:
        request = response.request
        path = request.url.path
        templates = [t for pattern, t in self.routes if pattern.match(path)]
        assert templates, f"{path} is not in the API document"
        operation = self.doc["paths"][templates[0]].get(request.method.lower())
        assert operation, f"{request.method} {templates[0]} is not in the API document"
        documented = operation["responses"].get(str(response.status_code))
        if documented is None and response.status_code in (401, 413, 503):
            # The document's description: any request may be answered 401, 413 or 503 (an error).
            documented = {"$ref": "#/components/responses/Error"}
        assert documented, f"{request.method} {templates[0]}: status {response.status_code} is not documented ({response.text})"
        if response.is_success and request.content:
            # A request the server accepted is one the document allows.
            body = self.resolve(operation.get("requestBody", {})).get("content", {}).get("application/json", {}).get("schema")
            assert body, f"{request.method} {templates[0]}: a request body where none is documented"
            self.validate(f"{request.method} {templates[0]} request", body, json.loads(request.content))
        documented = self.resolve(documented)
        schema = documented.get("content", {}).get("application/json", {}).get("schema")
        if schema is None:
            assert not response.content, f"{request.method} {templates[0]}: a body where none is documented"
            return
        self.validate(f"{request.method} {templates[0]} {response.status_code}", schema, response.json())

    def validate(self, key: str, schema: Any, value: Any) -> None:
        if key not in self.validators:
            root = {"$schema": "https://json-schema.org/draft/2020-12/schema", "allOf": [schema],
                    "components": self.doc["components"]}
            self.validators[key] = jsonschema.Draft202012Validator(root)
        errors = [f"{e.message} at {list(e.absolute_path)}" for e in self.validators[key].iter_errors(value)]
        assert not errors, f"{key}: {value}\ndoes not match the API document: {errors}"


OPENAPI = OpenApi()
CHECKED: list[int] = [0]


NONCONFORMING = HOOK_FAILURES  # the harness fails a test with any of these at teardown


def conforms(response: httpx.Response) -> None:
    try:
        OPENAPI.check(response)
    except AssertionError as e:
        NONCONFORMING.append(f"not as the API document says: {e}")
        raise
    CHECKED[0] += 1


RESPONSE_HOOKS.append(conforms)
