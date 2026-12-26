#!/usr/bin/env bash
# Build outside measurement, then compare fresh serial decoder processes.
# See docs/performance.md for stage timing, --files, --reduce and --no-stages.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build bench >&2
exec .lake/build/bin/bench "$@"
