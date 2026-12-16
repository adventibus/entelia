#!/usr/bin/env bash
# The automated performance check (directive gate G1, E-08): the four Engine configurations (1
# Worker; 4 and 16 Workers; 16 Workers through 3 Engines), five runs each, in a release build; the
# median activations per second and p95 activation latency of each, against the committed
# baseline crates/entelia-store-sqlite/examples/perf-baseline.txt. Exits non-zero on a
# regression: a median below its minimum, a median p95 more than 20 % above the baseline's, or a
# store that does not verify after its run.
#
# Usage: scripts/perf-check.sh
#   ENTELIA_PERF_BASELINE=<file>  another baseline file
#   ENTELIA_MEASURE_DIR=<dir>     where the stores are written (default: target/; a real disk,
#                                 not a tmpfs: the fsync cost is part of what is measured)
#
# Run it on an otherwise idle machine: the figures are only comparable on the same machine and
# workload, and other load lowers them.
set -euo pipefail
cd "$(dirname "$0")/.."
exec cargo run --release --locked -p entelia-store-sqlite --example measure -- check
