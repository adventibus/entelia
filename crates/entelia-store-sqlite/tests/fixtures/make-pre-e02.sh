#!/usr/bin/env bash
# Writes a store with the pre-E-02 server: checkpoints every 10 records, a restore, a forget.
set -euo pipefail
B=$1; D=$2; E=$3; PY=$4
export PYTHONPATH=$E/sdk/python/src
rm -rf "$D"; mkdir -p "$D"; cd "$D"
printf '[server]\nlisten = "127.0.0.1:17431"\n[checkpoint]\ninterval_records = 10\n' > entelia.toml
"$PY" "$E/examples/python/counter.py" --write-m0 m0.json
"$B" init --config entelia.toml --initial m0.json
URL=http://127.0.0.1:17431
start_serve() { "$B" serve --config entelia.toml >> serve.log 2>&1 & SERVE=$!; for i in $(seq 100); do curl -sf -o /dev/null "$URL/v1/admin/executable" -H "Authorization: Bearer $(cat admin.token 2>/dev/null)" && return; sleep 0.1; done; echo "server did not start"; exit 1; }
snap() { curl -sf "$URL/v1/admin/snapshot" -H "Authorization: Bearer $(cat admin.token)"; }
field() { snap | python3 -c "import json,sys;d=json.load(sys.stdin);print(d['$1'] if '$1' in d else len(d['journal']))"; }
run_until() { "$PY" "$E/examples/python/counter.py" --engine $URL --token-file worker.token > worker.log 2>&1 & W=$!; for i in $(seq 300); do [ "$(field journal_length)" = "$1" ] && break; sleep 0.1; done; kill $W; wait $W 2>/dev/null || true; }
start_serve
run_until 33
echo "first run: $(field journal_length) records, generation $(field generation)"
G=$(field generation)
curl -sf -X POST "$URL/v1/admin/restore" -H "Authorization: Bearer $(cat admin.token)" -H 'Content-Type: application/json' -d "{\"prefix\": 20, \"expected_generation\": $G}"; echo
run_until 33
G=$(field generation)
echo "after restore and rerun: $(field journal_length) records, generation $G"
kill $SERVE; wait $SERVE 2>/dev/null || true
"$B" forget 12 "$G" --config entelia.toml
"$B" verify --config entelia.toml
