#!/usr/bin/env bash
# Writes a store with the server of `develop` before E-10 (schema 7): the counter example, its limit
# raised to 1 000 000, run for about a second (some records, no counter ended), every right revoked, then
# one right acquired by the global Worker token and left held (leased, 600 s).
set -euo pipefail
B=$1; D=$2; E=$3; PY=$4
export PYTHONPATH=$E/sdk/python/src
rm -rf "$D"; mkdir -p "$D"; cd "$D"
printf '[server]\nlisten = "127.0.0.1:17432"\n' > entelia.toml
"$PY" "$E/examples/python/counter.py" --write-m0 m0.json
"$PY" -c "import base64,json;m=json.load(open('m0.json'));[d.update(msg=base64.b64encode(base64.b64decode(d['msg']).replace(b'elimit\\x0a',b'elimit\\x1a\\x00\\x0f\\x42\\x40')).decode()) for e in m['executors'] for d in e['data']];json.dump(m,open('m0.json','w'))"
"$B" init --config entelia.toml --initial m0.json
URL=http://127.0.0.1:17432
"$B" serve --config entelia.toml >> serve.log 2>&1 & SERVE=$!
trap 'kill $SERVE 2>/dev/null || true' EXIT
for i in $(seq 100); do curl -sf -o /dev/null "$URL/v1/admin/executable" -H "Authorization: Bearer $(cat admin.token 2>/dev/null)" && break; sleep 0.1; done
length() { curl -sf "$URL/v1/admin/snapshot" -H "Authorization: Bearer $(cat admin.token)" | python3 -c "import json,sys;print(len(json.load(sys.stdin)['journal']))"; }
"$PY" "$E/examples/python/counter.py" --engine $URL --token-file worker.token --max-activations 1 > worker.log 2>&1 & W=$!
sleep 1
kill $W; wait $W 2>/dev/null || true
# the Worker's rights end; then one right is acquired and kept
for r in $(curl -sf "$URL/v1/admin/rights" -H "Authorization: Bearer $(cat admin.token)" | python3 -c "import json,sys;[print(r['executor']) for r in json.load(sys.stdin)['rights']]"); do
  curl -sf -X POST "$URL/v1/admin/revoke" -H "Authorization: Bearer $(cat admin.token)" -H 'Content-Type: application/json' -d "{\"executor\": \"$r\"}"
done
curl -s -X POST "$URL/v1/engine/acquire" -H "Authorization: Bearer $(cat worker.token)" -H 'Content-Type: application/json' -d '{"worker": "old", "executor": "gen:0", "lease_ms": 600000}' > held.json
echo "held: $(cat held.json)"
echo "records: $(length)"
kill $SERVE; wait $SERVE 2>/dev/null || true
python3 -c "import sqlite3;c=sqlite3.connect('state.db');c.execute('PRAGMA wal_checkpoint(TRUNCATE)');c.close()"
