#!/usr/bin/env bash
set -euo pipefail
export OBELISK_ODL_MODE=run
case ${1:-} in
  --interpret) export OBELISK_ODL_MODE=interpret; shift ;;
  --extract-sml) export OBELISK_ODL_MODE=extract-sml; shift ;;
  --inspect) export OBELISK_ODL_MODE=inspect; shift ;;
  --emit-nats) export OBELISK_ODL_MODE=emit-nats; shift ;;
esac
if [[ $# -lt 2 || ( $OBELISK_ODL_MODE != interpret && $# != 2 ) ]]; then
  echo 'Usage: tools/run_odl.sh [--inspect|--emit-nats|--extract-sml|--interpret] SOURCE.odl ENTRY [NAT ...] (OBELISK_ODL_FUEL for inspection)' >&2
  exit 2
fi
export OBELISK_ODL_SOURCE
OBELISK_ODL_SOURCE=$(realpath -- "$1")
export OBELISK_ODL_ENTRY="$2"
shift 2
for n in "$@"; do
  [[ $n =~ ^[0-9]+$ ]] || { echo "Expected a natural-number argument" >&2; exit 2; }
done
export OBELISK_ODL_ARGS="$*"
cd -- "$(dirname -- "$0")/.."
exec poly -q --maxheap 1500 --use tools/run_odl.ML < /dev/null
