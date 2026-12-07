#!/bin/sh
# Acceptance criterion 10 (docs/plans/milestone-1.md, docs/architecture.md §0.1): entelia-engine
# depends on no database, network, async runtime, framework or infrastructure crate. General-purpose
# libraries are allowed when justified; this check enforces the boundary, not a dependency count.
set -eu
deps=$(cargo tree -p entelia-engine -e normal --prefix none --format '{p}' | sed 1d | cut -d' ' -f1 | sort -u)

# Crate-name patterns of product categories that belong in adapter crates, never in the Engine.
forbidden='
^(rusqlite|libsqlite3-sys|sqlx.*|diesel.*|sea-orm.*|postgres.*|tokio-postgres|mysql.*|redis|sled|rocksdb|lmdb.*|heed|redb|mongodb)$
^(tokio|tokio-.*|async-std|smol|async-executor|async-io|glommio|monoio|mio)$
^(hyper|hyper-.*|h2|h3|http|http-body.*|axum.*|actix.*|warp|rocket.*|poem.*|tide|salvo.*|tower|tower-.*|tonic.*|reqwest|ureq|isahc|surf|quinn.*|rustls.*|native-tls|openssl.*)$
^(aws-.*|google-cloud-.*|gcp.*|azure_.*|azure-.*|kube.*|k8s-openapi)$
'
bad=$(printf '%s\n' "$deps" | grep -E "$(printf '%s' "$forbidden" | sed '/^$/d' | paste -sd'|')" || true)
if [ -n "$bad" ]; then
  echo "entelia-engine depends on product-specific crates (criterion 10):" >&2
  echo "$bad" >&2
  exit 1
fi
count=$(printf '%s' "$deps" | grep -c . || true)
echo "entelia-engine: $count runtime dependencies, none product-specific"
[ "$count" -eq 0 ] || printf '%s\n' "$deps"
