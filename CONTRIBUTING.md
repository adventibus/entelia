# Contributing

## Branches

The same in two repositories adventibus/entelia and adventibus/entelia-app:

| Branch | What |
|---|---|
| `main` | release history only: **one commit per release**, each tagged `vX.Y.Z`. Nothing else is merged or pushed to it. |
| `develop` | the working branch: where changes land and CI runs. |
| `feature/<name>`, `fix/<name>`, `docs/<name>`, `chore/<name>` | one change, short-lived, merged into `develop` by a pull request. |
| `release/X.Y` | only when an older line needs a patch: cut from its last tag, patched, tagged `vX.Y.Z+1`. |

Keep `main` clean: never open a pull request from a working branch to `main`.

## Releasing

1. On `develop` (by a pull request): set X.Y.Z everywhere (`Cargo.toml` workspace, `sdk/python/pyproject.toml`,
   `sdk/python/entelia/__init__.py`, `sdk/typescript/package.json`, `deploy/helm/entelia/Chart.yaml`)
   and write `docs/releases/X.Y.Z.md`.
2. When the maintainer asks for the release: squash `develop` into one commit on `main` and tag it
   `vX.Y.Z`: the release workflow checks that the versions agree, builds
   the engine binaries, images, Python packages, chart and Compose bundle, and publishes the
   GitHub release.

## Checks

CI (`.github/workflows/ci.yml`) is light: the Rust workspace compiles, Python has no syntax errors
or undefined names and its package builds, TypeScript type-checks. Run the test suites locally
before a pull request:

```bash
cargo test --workspace
.venv/bin/python -m pytest -q tests sdk/python/tests examples
(cd sdk/typescript && npm test)
```
