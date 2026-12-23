"""Initialization without the implementation (worker-package.md §5): a type present by its metadata
only (``ENTELIA_CATALOG``) is spawned by name from its descriptor. The commit is the same one the
class-based spawn gives, step for step: the same two steps, the same ends named in the child's state
(InitLinked), the same typed initial state. A descriptor is checked against the implementation
(``verify``); a schema check alone is not initiality."""

from __future__ import annotations

import json
import textwrap

import pytest

from entelia import Endpoint, StandardExecutor, State, initialization, packages, state
from entelia.initialization import InitError
from entelia.wire import Alloc, Init, Payload, Spawn, View

from .standard_programs import first_commit

SERVICE = Endpoint(Init(9), "+")


class ChildState(State):
    parent: Endpoint | None = None
    service: Endpoint | None = None
    label: str = ""
    count: int = 0


class Child(StandardExecutor[ChildState]):
    type = "init.child"

    def check(self, before, after):
        return after.count >= 0 and (before is not None or after.count == 0 and len(after.label) <= 8)


PARAMS = {"parent": {"type": "endpoint"}, "service": {"type": "endpoint"}, "label": {"type": "string", "maxLength": 8}}


class ProvState(State):
    service: Endpoint | None = None
    by_name: bool = True
    child: Endpoint | None = None


class Prov(StandardExecutor[ProvState]):
    type = "init.prov"

    @state
    def provision(self, ctx):
        if ctx.state.child is not None:
            return
        if ctx.state.by_name:  # the child's code is not needed: its descriptor
            ctx.state.child = ctx.spawn("init.child", lambda mine: {"parent": mine.to_json(), "label": "x"})
        else:
            ctx.state.child = ctx.spawn(Child, lambda mine: ChildState(parent=mine, label="x"))
        ctx.transfer(ctx.duplicate(ctx.state.service), ctx.state.child)


@pytest.fixture
def catalog(tmp_path, monkeypatch):
    """``init/child`` present by its metadata only: a manifest and a descriptor, no code anywhere."""
    root = tmp_path / "init-child"
    (root / "init").mkdir(parents=True)
    (root / "entelia.yaml").write_text(textwrap.dedent("""\
        apiVersion: entelia.adventibus.com/v1
        kind: WorkerPackage
        metadata: {name: test/init-child, version: 0.1.0}
        compatibility: {api: v1, sdk: ">=0.1"}
        programs:
          - {type: init.child, entrypoint: "init_child:Child", init: init/init.child.json, provides: [child/v1]}
          - {type: init.bare, entrypoint: "init_child:Bare"}
        runtime: {language: python}
        """))
    (root / "init" / "init.child.json").write_text(initialization.dumps(initialization.describe(Child, PARAMS)))
    monkeypatch.setenv(packages.CATALOG, str(root))
    monkeypatch.setattr(packages, "_classes", {})
    return root


def test_a_type_known_by_its_metadata_only_is_spawned_from_its_descriptor(catalog):
    assert not packages.installed()["test/init-child"].code
    with pytest.raises(packages.PackageError, match="only the metadata"):
        packages.program("init.child")
    named, classed = (first_commit(Prov, View(Prov.initial(service=SERVICE, by_name=b), {SERVICE: Payload.zero}), 3)[0]
                      for b in (True, False))
    assert [type(s) for s in named] == [type(s) for s in classed]
    spawn, = (s for s in named if isinstance(s, Spawn))
    assert spawn in classed  # the same typed state
    assert spawn.init == Child.initial(parent=Endpoint(Alloc(3, 0, 2), "-"), label="x")  # its end, allocated in that commit


def test_parameters_are_checked_and_only_parameters_are_given(catalog):
    good = {"parent": SERVICE.to_json(), "label": "ok"}
    assert packages.initial_payload("init.child", good) == initialization.programmatic(Child, good)
    for bad, why in [({"label": "far too long"}, "longer than 8"), ({"label": 3}, "not string"),
                     ({"parent": {"chan": "x"}}, "not endpoint"), ({"count": 5}, "not initialization parameters")]:
        with pytest.raises(InitError, match=why):
            packages.initial_payload("init.child", bad)
    with pytest.raises(InitError, match="only the metadata"):  # no descriptor and no code here
        packages.initial_payload("init.bare", {})
    assert packages.unmet(["init.child"]) == {} and packages.unknown(["init.child", "init.z"]) == ["init.z"]


def test_a_descriptor_is_verified_against_the_implementation(catalog):
    d = json.loads((catalog / "init" / "init.child.json").read_text())
    initialization.verify(Child, d, [{"label": "eight888"}, {"parent": SERVICE.to_json()}])
    loose = {**d, "params": {**d["params"], "label": {"type": "string"}}}  # schema-valid, not initial
    with pytest.raises(Exception, match="not an initial state"):
        initialization.verify(Child, loose, [{"label": "nine99999"}])
    started = {**d, "state": {**d["state"], "count": 1}}
    with pytest.raises(Exception, match="not the program's initial state"):
        initialization.verify(Child, started, [])


def test_state_schemas_follow_the_codec():
    s = ChildState.field_schemas()
    assert s["parent"] == {"anyOf": [{"type": "endpoint"}, {"type": "null"}]}
    assert s["label"] == {"type": "string"} and s["count"] == {"type": "integer"}
    initialization.check({"type": "object", "additionalProperties": {"type": "endpoint"}}, {"a": SERVICE.to_json()})
    with pytest.raises(InitError):
        initialization.check({"type": "array", "items": {"type": "integer"}}, [1, "2"])


# ---- one fail-closed schema checker (worker-package.md §5) -------------------------------------


def test_unsupported_schema_keywords_are_refused_at_any_depth():
    for schema in [{"type": "string", "format": "uri"},
                   {"type": "object", "properties": {"a": {"type": "integer", "multipleOf": 2}}},
                   {"oneOf": [{"type": "string"}, {"if": {"type": "string"}}]},
                   {"type": "array", "items": {"exclusiveMinimum": 0}}]:
        with pytest.raises(InitError, match="unsupported schema keywords"):
            initialization.check_schema(schema)
        with pytest.raises(InitError, match="unsupported schema keywords"):  # checking never ignores it
            initialization.check(schema, "x")
    with pytest.raises(InitError, match="unknown type"):
        initialization.check_schema({"type": "number"})


def test_bounds_patterns_and_alternatives_are_enforced():
    check = initialization.check
    budget = {"type": "integer", "minimum": 1000, "maximum": 200000}
    check(budget, 1000)
    for bad in (5, 200001):
        with pytest.raises(InitError):
            check(budget, bad)
    with pytest.raises(InitError, match="fewer than 1 items"):
        check({"type": "array", "minItems": 1, "maxItems": 2}, [])
    with pytest.raises(InitError, match="more than 2 items"):
        check({"type": "array", "minItems": 1, "maxItems": 2}, [1, 2, 3])
    with pytest.raises(InitError, match="does not match"):
        check({"type": "string", "pattern": "^https://"}, "http://inner")
    with pytest.raises(InitError, match="exactly one"):  # both alternatives match
        check({"oneOf": [{"type": "string"}, {"type": "string", "maxLength": 9}]}, "short")


def test_a_rule_across_fields_refuses_a_disallowed_combination(catalog):
    path = catalog / "init" / "init.child.json"
    d = json.loads(path.read_text())
    d["params"]["count"] = {"type": "integer", "minimum": 0, "maximum": 0}
    d["all"] = {"oneOf": [  # a service-less child takes only the label "local"
        {"properties": {"service": {"type": "null"}, "label": {"const": "local"}}},
        {"properties": {"service": {"type": "endpoint"}}}]}
    path.write_text(initialization.dumps(d))
    packages.initial_payload("init.child", {"label": "local"})
    packages.initial_payload("init.child", {"service": SERVICE.to_json(), "label": "other"})
    with pytest.raises(InitError, match="parameters: does not match exactly one"):
        packages.initial_payload("init.child", {"label": "other"})
    d["all"] = {"type": "object", "dependentRequired": {}}
    path.write_text(initialization.dumps(d))
    with pytest.raises(packages.PackageError, match="unsupported schema keywords"):  # refused when read
        packages.descriptor("init.child")


# ---- constructors (programmatic initialization) -------------------------------------------------


class TargetState(State):
    target: str
    model: str


class Target(StandardExecutor[TargetState]):
    """No default state: a target and a model are required."""
    type = "init.target"

    def check(self, before, after):
        return after.target in ("local", "cloud")


def test_a_program_without_a_default_state_is_made_from_its_parameters():
    payload = initialization.programmatic(Target, {"target": "local", "model": "qwen"})
    assert payload == Target.initial(target="local", model="qwen")
    with pytest.raises(InitError, match="not an initial state"):
        initialization.programmatic(Target, {"target": "elsewhere", "model": "qwen"})
    with pytest.raises(InitError):
        initialization.programmatic(Target, {"target": "local"})  # a required input is missing


def test_a_nondeterministic_constructor_is_refused():
    import itertools
    counter = itertools.count()

    class Drifting(Target):
        type = "init.drifting"

        @classmethod
        def initial(cls, state=None, **params):
            return super().initial(TargetState(target="local", model=str(next(counter))))

    with pytest.raises(InitError, match="not deterministic"):
        initialization.programmatic(Drifting, {"target": "local", "model": "m"})


def test_typed_parameters_are_decoded_for_the_constructor():
    payload = initialization.programmatic(Child, {"parent": SERVICE.to_json(), "label": "ok"})
    assert payload == Child.initial(parent=SERVICE, label="ok")


def test_a_standard_executor_is_described_and_made_from_its_fields():
    class SeatState(State):
        held_by: Endpoint | None = None
        label: str = ""
        taken: int = 0

    class Seat(StandardExecutor[SeatState]):
        type = "init.seat"

        def check(self, before, after):
            return before is not None or after.taken == 0

    d = initialization.describe(Seat, {k: v for k, v in SeatState.field_schemas().items() if k != "taken"})
    initialization.verify(Seat, d, [{"label": "a"}, {"held_by": SERVICE.to_json()}])
    assert initialization.programmatic(Seat, {"held_by": SERVICE.to_json()}) == Seat.initial(held_by=SERVICE)
    for bad in ({"taken": 1}, {"label": 3}, {"colour": "red"}):
        with pytest.raises(InitError):
            initialization.programmatic(Seat, bad)


# ---- metadata compatibility is not execution compatibility --------------------------------------


def test_metadata_of_another_sdk_version_is_readable_where_its_code_is_not_run(catalog):
    manifest = catalog / "entelia.yaml"
    manifest.write_text(manifest.read_text().replace('sdk: ">=0.1"', 'sdk: ">=99"'))
    p = packages.installed()["test/init-child"]  # metadata only: the format binds, the SDK does not
    assert not p.code
    packages.initial_payload("init.child", {"label": "ok"})
    m = packages._read(manifest)
    with pytest.raises(packages.PackageError, match="needs SDK"):  # a Worker running its code is bound
        packages._package(m, "init_child", catalog, code=True)
