#!/usr/bin/env bash
# set_theory_prover/tools/mktd3_theory_export.sh -- PLAN 11 step 1: the MKTD3 records as theory-file text.
#
#   bash tools/mktd3_theory_export.sh           # write build/MKTD3_THEORY_EXPORT.txt (untracked)
#   bash tools/mktd3_theory_export.sh PATH      # write PATH
#   bash tools/mktd3_theory_export.sh --check   # exit 1 unless the export prints every record and
#                                               # reads back to the same terms (PLAN 11 step 2)
#
# The generator is program/mktd3/theories/export_theory_file.ML; --check runs
# program/mktd3/theories/check_theory_roundtrip.ML, which also reads the export back with
# theory_reader.ML and compares every block with its record.
# [WHY] The export is not committed: it changes with every MKTD3 entry and nothing reads it yet
# (#8420 reads it back from a fresh export).
set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${REPO}/build/MKTD3_THEORY_EXPORT.txt"
MODE="${1:-}"
case "${MODE}" in
  ""|--check) ;;
  -*) echo "Usage: $0 [--check | PATH]" >&2; exit 2 ;;
  *) OUT="${MODE}"; MODE="" ;;
esac

# One Poly/ML at a time (same locks as tools/check_selected.sh).
mkdir -p "${REPO}/build" || exit 1
exec 9>"${REPO}/build/pedestal-gate.lock"
flock -n 9 || { echo "A pedestal verification is running" >&2; exit 1; }
MEM_MAX="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
if [ -d /botworkspace/testing ] && [ "${MEM_MAX}" != max ] && [ "${MEM_MAX}" -lt 8589934592 ]; then
  exec 8>/botworkspace/testing/poly.lock
  flock -n 8 || { echo "The detached testing run is using Poly/ML; try again later" >&2; exit 1; }
fi

TMP="$(mktemp)"; LOG="$(mktemp)"
trap 'rm -f "${TMP}" "${LOG}"' EXIT
ML=mktd3/theories/export_theory_file.ML
[ "${MODE}" = --check ] && ML=mktd3/theories/check_theory_roundtrip.ML
(cd "${REPO}/program" && OBELISK_THEORY_EXPORT="${TMP}" timeout 110 \
   poly -q --maxheap 1500 --use "${ML}" </dev/null >"${LOG}" 2>&1)
RECORDS="$(sed -n 's/^THEORY_EXPORT_WRITTEN .* \([0-9][0-9]*\)$/\1/p' "${LOG}")"
if [ -z "${RECORDS}" ]; then
  tail -n 20 "${LOG}" >&2; echo "FAIL: the export did not finish" >&2; exit 1
fi
BLOCKS="$(grep -c '^Thm ' "${TMP}")"
PROOFS="$(grep -c '^  := ' "${TMP}")"
if [ "${BLOCKS}" != "${RECORDS}" ] || [ "${PROOFS}" != "${RECORDS}" ]; then
  echo "FAIL: ${RECORDS} records, ${BLOCKS} statements and ${PROOFS} proofs printed" >&2; exit 1
fi
if [ "${MODE}" = --check ]; then
  if ! grep -q "^ROUNDTRIP_OK ${RECORDS}\$" "${LOG}"; then
    grep '^ROUNDTRIP_' "${LOG}" | head -n 20 >&2; echo "FAIL: the export does not read back" >&2; exit 1
  fi
  echo "OK: every record printed and read back (${RECORDS})"; exit 0
fi
mkdir -p "$(dirname "${OUT}")" && cp "${TMP}" "${OUT}" && echo "Wrote ${OUT} (${RECORDS} records)"
