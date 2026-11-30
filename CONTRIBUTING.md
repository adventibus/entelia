# Contributing

## Branches

The repository follows GitHub Flow, the same in adventibus/entelia and adventibus/entelia-app:

| Branch | What |
|---|---|
| `main` | the default branch: always builds and is releasable; every release is a tag `vX.Y.Z` on it |
| `feature/<name>`, `fix/<name>`, `docs/<name>`, `chore/<name>` | one change, short-lived, merged into `main` by a pull request |
| `release/X.Y` | only when an older line needs a patch: cut from its last tag, patched, tagged `vX.Y.Z+1` |

`main` takes no direct pushes; changes go through pull requests that pass CI.

## Releasing

1. In a pull request to `main`: set X.Y.Z everywhere (`Cargo.toml` workspace, `sdk/python/pyproject.toml`,
   `sdk/python/entelia/__init__.py`, `sdk/typescript/package.json`, `deploy/helm/entelia/Chart.yaml`)
   and write `docs/releases/X.Y.Z.md`.
2. After it is merged, tag `vX.Y.Z` on `main`: the release workflow checks that the versions agree, builds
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
