# Stability and versions

entelia is at 0.0.x: interfaces may change between releases, and the release notes say what
changed.

- **Protocol.** Workers and the engine agree on the worker protocol version at hello (`"1"`).
- **Management API.** `api_version` `"1"`, in `/api/capabilities`; an app checks it.
- **Canonical JSON.** RFC 8785 (JCS), the same bytes in the engine and every SDK; a definition's
  digest depends on it.
- **Definitions.** An agent or effect version is immutable. A changed declaration under the same
  version is refused, so give it a new version.
- **Packages.** One Python package, `entelia`, with extras for the standard extensions. Releases
  0.0.x are GitHub releases only (wheels and engine binaries), and PyPI carries the package from
  0.1.x. Images go to GHCR (`ghcr.io/adventibus/entelia-engine`, `ghcr.io/adventibus/entelia`), and the
  Helm chart to `oci://ghcr.io/adventibus/charts/entelia`.
