#!/usr/bin/env bash
# OpenJPEG baseline, one thread and --threads M (default: available cores).
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -I scripts/bench-decode.py openjpeg "$@"
