# entelia — Python SDK

The Python SDK of Entelia (`docs/spec/sdk.md`): wire values (`entelia.wire`), the program data
codec (`entelia.codec`), API clients (`entelia.client`), local executions with local legality
(`entelia.execution`), the Standard Program Model (`entelia.program`, Core C9) and the Worker
runtime (`entelia.worker`).

Everything the SDK does can be done with the HTTP API alone; the Engine checks everything again.

## Tests

The tests run against a real `entelia-server` (built from this repository with
`cargo build -p entelia-server`, or named by `ENTELIA_SERVER_BIN`):

```sh
uv venv && uv pip install -e ".[test]"
.venv/bin/pytest
```
