#!/usr/bin/env bash
# program/experiments/mktd1_closure_list.sh -- one piece of the proof that DerivesClosure holds for the list of T (GitHub #38), or, with
# CLOSURE_LIST=loeb, that the premise of Löb's theorem holds for a list (GitHub #111).
#
#   bash program/experiments/mktd1_closure_list.sh [SECONDS]     # default 180: work that long, then save the state and stop
#   bash program/experiments/mktd1_closure_list.sh assemble      # when nothing is left: the theorem from its parts
#
# Before the first call: bash tools/heap_debug.sh save. The state is in build/heap/closure/ or build/heap/loeb/, piece.0.state after the first call, then piece.1.state, ...; the
# last one holds everything, and the one before it is deleted.
# [WHY] The state depends on the Poly/ML binary and on the state of heap_debug.sh; do not save that one again while this work goes on.
# [WHY] Before a state is saved, equal parts of the proofs are merged (PolyML.shareCommonData): the proofs of 227 pieces of work had 10 GB before and 2 GB after it.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
case "${CLOSURE_LIST:-closure}" in
  closure) DIR="${REPO}/build/heap/closure"; LOAD='use "experiments/mktd1_closure_list.ML"'; STRUCTURE=ClosureListExperiment ;;
  loeb) DIR="${REPO}/build/heap/loeb"; LOAD='use "experiments/mktd1_loeb_list.ML"'; STRUCTURE=LoebListExperiment ;;
  *) echo "CLOSURE_LIST is closure or loeb" >&2; exit 2 ;;
esac
mkdir -p "${DIR}"
WHAT="${1:-180}"
HEAP="${CLOSURE_MAXHEAP:-8000}"
exec 9>"${DIR}/lock"; flock -n 9 || { echo "another piece is running" >&2; exit 1; }
cd "${REPO}/program"
N="$(ls "${DIR}" | sed -n 's/^piece\.\([0-9]*\)\.state$/\1/p' | sort -n | tail -1)"
run() {   # run STATE CODE
  # [WHY] minheap: below it Poly/ML 5.7.1 runs a pass of its collector that merges equal data, which took nine tenths of the time here.
  poly -q -H 4000 --minheap 4000 --maxheap "${HEAP}" --eval "val () = PolyML.SaveState.loadState \"$1\";" \
    --eval "val () = ($2; OS.Process.exit OS.Process.success) handle e => (print (\"failed: \" ^ exnMessage e ^ \"\\n\"); OS.Process.exit OS.Process.failure);" </dev/null
}
save() {  # the code that saves piece number $1 on top of the state of heap_debug.sh
  echo 'PolyML.shareCommonData PolyML.rootFunction; use "experiments/save_child_quickly.ML"; '"PolyML.SaveState.saveChild (\"${DIR}/piece.$1.tmp\", 1)"
}
if [ -z "${N}" ]; then
  BASE="$(ls -t "${REPO}"/build/heap/mktd1.*.state | head -1)"
  run "${BASE}" "${LOAD}; $(save 0)" | grep --line-buffered -E '^#|rror|failed' || true
  N=-1
elif [ "${WHAT}" = assemble ]; then
  run "${DIR}/piece.${N}.state" "ignore (${STRUCTURE}.assemble ())" | grep --line-buffered -E '^#|rror|failed'
  exit 0
else
  run "${DIR}/piece.${N}.state" "ignore (${STRUCTURE}.advance ${WHAT}); $(save $((N + 1)))" | grep --line-buffered -E '^#|rror|failed' || true
fi
# a state that was not written to its end never gets the name of a piece
[ -s "${DIR}/piece.$((N + 1)).tmp" ] || { echo "no new state" >&2; exit 1; }
mv "${DIR}/piece.$((N + 1)).tmp" "${DIR}/piece.$((N + 1)).state"
rm -f "${DIR}/piece.${N}.state"
echo "saved piece $((N + 1)): $(du -h "${DIR}/piece.$((N + 1)).state" | cut -f1)"
