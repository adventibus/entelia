#!/bin/sh
# Acceptance criterion 10 (docs/plans/milestone-1.md): entelia-engine has no runtime dependency
# on a database, network stack, async runtime or framework crate. Milestone 1 keeps it at none.
set -eu
deps=$(cargo tree -p entelia-engine -e normal --prefix none --format '{p}' | sed 1d | sort -u)
if [ -n "$deps" ]; then
  echo "entelia-engine has runtime dependencies; review them against criterion 10:" >&2
  echo "$deps" >&2
  exit 1
fi
echo "entelia-engine: no runtime dependencies"
