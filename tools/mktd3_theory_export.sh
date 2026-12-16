#!/usr/bin/env bash
# set_theory_prover/tools/mktd3_theory_export.sh -- PLAN 11 step 1: the MKTD3 records as theory-file text.
#
#   bash tools/mktd3_theory_export.sh           # write docs/generated/MKTD3_THEORY_EXPORT.txt
#   bash tools/mktd3_theory_export.sh --check   # exit 1 if the committed file differs from a fresh export
#
# The generator is program/mktd3/theories/export_theory_file.ML.
set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${REPO}/docs/generated/MKTD3_THEORY_EXPORT.txt"
MODE="${1:-}"
[ -z "${MODE}" ] || [ "${MODE}" = --check ] || { echo "Usage: $0 [--check]" >&2; exit 2; }

# One Poly/ML at a time (same locks as tools/check_selected.sh).
mkdir -p "${REPO}/build" || exit 1
exec 9>"${REPO}/build/kernel-gate.lock"
flock -n 9 || { echo "A kernel verification is running" >&2; exit 1; }
MEM_MAX="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
if [ -d /botworkspace/testing ] && [ "${MEM_MAX}" != max ] && [ "${MEM_MAX}" -lt 8589934592 ]; then
  exec 8>/botworkspace/testing/poly.lock
  flock -n 8 || { echo "The detached testing run is using Poly/ML; try again later" >&2; exit 1; }
fi

TMP="$(mktemp)"; LOG="$(mktemp)"
trap 'rm -f "${TMP}" "${LOG}"' EXIT
(cd "${REPO}/program" && OBELISK_THEORY_EXPORT="${TMP}" timeout 110 \
   poly -q --maxheap 1500 --use mktd3/theories/export_theory_file.ML </dev/null >"${LOG}" 2>&1)
if ! grep -q "^THEORY_EXPORT_WRITTEN" "${LOG}"; then
  tail -n 20 "${LOG}" >&2; echo "FAIL: the export did not finish" >&2; exit 1
fi
if [ "${MODE}" = --check ]; then
  if cmp -s "${TMP}" "${OUT}"; then echo "OK: ${OUT#"${REPO}/"} up to date"; exit 0; fi
  echo "FAIL: ${OUT#"${REPO}/"} differs from a fresh export; run bash tools/mktd3_theory_export.sh" >&2
  exit 1
fi
cp "${TMP}" "${OUT}" && echo "Wrote ${OUT#"${REPO}/"}"
