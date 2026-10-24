#!/usr/bin/env bash
# tools/run_ml_safe.sh — Safe ML Runner with Guaranteed Non-blocking CLI
# Ensures ML code can be compiled and executed without hanging the CLI or entering interactive REPL.

set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PYTHON_RUNNER="${SCRIPT_DIR}/run_ml_safe.py"

if [ $# -eq 0 ]; then
    python3 "${PYTHON_RUNNER}" --check-all
else
    python3 "${PYTHON_RUNNER}" "$@"
fi
