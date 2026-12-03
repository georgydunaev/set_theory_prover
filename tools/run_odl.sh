#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  echo 'Usage: tools/run_odl.sh SOURCE.odl ENTRY' >&2
  exit 2
fi
export OBELISK_ODL_SOURCE
OBELISK_ODL_SOURCE=$(realpath -- "$1")
export OBELISK_ODL_ENTRY="$2"
cd -- "$(dirname -- "$0")/.."
exec poly -q --maxheap 1500 --use tools/run_odl.ML < /dev/null
