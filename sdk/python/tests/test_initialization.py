"""Initialization without the implementation (worker-package.md §5): a type present by its metadata
only (``ENTELIA_CATALOG``) is spawned by name from its descriptor. The commit is the same one the
class-based spawn gives, step for step: the same two steps, the same ends named in the child's state
(InitLinked), the same typed initial state. A descriptor is checked against the implementation
(``verify``); a schema check alone is not initiality."""

from __future__ import annotations

import json
import textwrap

import pytest

from entelia import Endpoint, Program, State, initial, initialization, invariant, packages, transition
from entelia.initialization import InitError
from entelia.program import translate
from entelia.wire import Alloc, Init, Payload, View

SERVICE = Endpoint(Init(9), "+")


class ChildState(State):
    parent: Endpoint | None = None
    service: Endpoint | None = None
    label: str = ""
    count: int = 0


class Child(Program[ChildState]):
    type = "init.child"

    @initial
    def fresh(self, s):
        return s.count == 0 and len(s.label) <= 8

    @invariant
    def nonnegative(self, s):
        return s.count >= 0


PARAMS = {"parent": {"type": "endpoint"}, "service": {"type": "endpoint"}, "label": {"type": "string", "maxLength": 8}}


class ProvState(State):
    service: Endpoint | None = None
    want: int = 0
    by_name: bool = True


class Prov(Program[ProvState]):
    type = "init.prov"

    @transition(when=lambda g: g.state.want > 0)
    def provision(self, tx):
        if tx.state.by_name:  # the child's code is not needed: its descriptor
            child, (link,) = tx.spawn("init.child", lambda ends: {
                "parent": ends.spawn.to_json(), "service": ends.links[0].to_json(), "label": "x"}, links=1)
        else:
            child, (link,) = tx.spawn(Child, lambda ends: ChildState(parent=ends.spawn, service=ends.links[0],
                                                                     label="x"), links=1)
        tx.xfer(tx.dup(tx.state.service), child)
        tx.state.want -= 1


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
    view = lambda p, x: View(p.typed_state(x), {SERVICE: Payload.zero})  # noqa: E731
    named = translate(Prov(), view(Prov(), ProvState(service=SERVICE, want=1)), x=3, n=1)
    classed = translate(Prov(), view(Prov(), ProvState(service=SERVICE, want=1, by_name=False)), x=3, n=1,
                        hosted={"init.child": Child()})
    assert [type(s).__name__ for s in named.steps] == [type(s).__name__ for s in classed.steps]
    spawn = next(s for s in named.steps if type(s).__name__ == "Spawn")
    assert spawn == next(s for s in classed.steps if type(s).__name__ == "Spawn")  # the same typed state
    assert Child().state_of(spawn.init) == ChildState(  # InitLinked: the ends allocated in that commit
        parent=Endpoint(Alloc(3, 1, 2), "-"), service=Endpoint(Alloc(3, 1, 3), "-"), label="x")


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
    label: str = ""


class Target(Program[TargetState]):
    """No default state: a target and a model are required; the label is derived."""
    type = "init.target"

    def initial(self, **params):
        if params.get("target") not in ("local", "cloud"):
            raise InitError("target is local or cloud")
        return TargetState(target=params["target"], model=params["model"],
                           label=f"{params['target']}/{params['model']}")


def test_a_program_without_a_default_state_is_made_by_its_constructor():
    payload = initialization.programmatic(Target, {"target": "local", "model": "qwen"})
    assert Target().state_of(payload) == TargetState(target="local", model="qwen", label="local/qwen")
    with pytest.raises(InitError, match="local or cloud"):
        initialization.programmatic(Target, {"target": "elsewhere", "model": "qwen"})
    with pytest.raises(InitError):
        initialization.programmatic(Target, {"target": "local"})  # a required input is missing


def test_a_nondeterministic_constructor_is_refused():
    import itertools
    counter = itertools.count()

    class Drifting(Target):
        type = "init.drifting"

        def initial(self, **params):
            return TargetState(target="local", model="m", label=str(next(counter)))

    with pytest.raises(InitError, match="not deterministic"):
        initialization.programmatic(Drifting, {})


def test_typed_parameters_are_decoded_for_the_constructor():
    payload = initialization.programmatic(Child, {"parent": SERVICE.to_json(), "label": "ok"})
    assert Child().state_of(payload).parent == SERVICE


def test_a_standard_executor_is_described_and_made_from_its_fields():
    from entelia.standard import State, StandardExecutor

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
