#!/usr/bin/env bash
set -euo pipefail

mode=run
case ${1:-} in
  --check|--inspect|--emit-nats|--interpret|--extract-sml) mode=${1#--}; shift ;;
esac
if [[ $# -lt 1 ]]; then
  echo 'Usage: run_odl.sh [--check|--inspect|--emit-nats|--interpret|--extract-sml] SOURCE.odl [ENTRY [NAT ...]]' >&2
  exit 2
fi
source_path=$(realpath -- "$1")
shift
cd -- "$(dirname -- "$0")/.."
exec "${POLY_BIN:-poly}" -q --error-exit --maxheap 1500 --script tools/run_odl.ML "$mode" "$source_path" "$@" < /dev/null
