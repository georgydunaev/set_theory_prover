#!/usr/bin/env bash
set -euo pipefail
export OBELISK_ODL_MODE=run
case ${1:-} in
  --inspect) export OBELISK_ODL_MODE=inspect; shift ;;
  --emit-nats) export OBELISK_ODL_MODE=emit-nats; shift ;;
esac
if [[ $# != 2 ]]; then
  echo 'Usage: tools/run_odl.sh [--inspect|--emit-nats] SOURCE.odl ENTRY (OBELISK_ODL_FUEL for inspection)' >&2
  exit 2
fi
export OBELISK_ODL_SOURCE
OBELISK_ODL_SOURCE=$(realpath -- "$1")
export OBELISK_ODL_ENTRY="$2"
cd -- "$(dirname -- "$0")/.."
exec poly -q --maxheap 1500 --use tools/run_odl.ML < /dev/null
