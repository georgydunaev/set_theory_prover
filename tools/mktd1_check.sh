#!/usr/bin/env bash
# set_theory_prover/tools/mktd1_check.sh -- check your own MKTD1A proofs.
#
#   bash tools/mktd1_check.sh FILE.ML...
#
# A FILE.ML builds theorems with the pedestal API (ThmWithPrf, SeqKit) and submits each one with
#   val my_thm = DefGen.verify "my_thm" proof;
# DefGen.verify replays the proof term in the pedestal checker and fails unless the proof checker
# returns the same statement. Output: one "[mktd1] PASS name" line per verified theorem, or the
# Poly/ML error; exit 0 only if every file loaded without an error.
#
# The pedestal and the library are loaded from the heap that tools/heap_debug.sh saves (the full
# MKTD1A load, every library proof checked while saving): the first run saves it (under 1 min, once per
# change of program/), later runs take seconds. Tutorial: docs/explain/tutorials/mktd1_tutorial.tex.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
[ "$#" -ge 1 ] || { echo "Usage: $0 FILE.ML..." >&2; exit 2; }
files=()
for f in "$@"; do
  [ -f "${f}" ] || { echo "No such file: ${f}" >&2; exit 2; }
  files+=("$(cd "$(dirname "${f}")" && pwd)/$(basename "${f}")")
done
status="$(bash "${REPO}/tools/heap_debug.sh" status)"
case "${status}" in
  current:*) ;;
  *) echo "[mktd1] saving the pedestal heap once (about 6 minutes)..." >&2
     bash "${REPO}/tools/heap_debug.sh" save >&2
     status="$(bash "${REPO}/tools/heap_debug.sh" status)" ;;
esac
state="${status#current: }"
uses=""
for f in "${files[@]}"; do uses="${uses} PolyML.use \"${f}\";"; done
log="$(mktemp)"
trap 'rm -f "${log}"' EXIT
# [WHY] One Poly/ML at a time in the 4 GiB container (same locks as tools/heap_debug.sh).
exec 9>"${REPO}/build/pedestal-gate.lock"
flock -w 1800 9 || { echo "pedestal-gate.lock busy" >&2; exit 1; }
if [ -d /botworkspace/testing ]; then
  exec 8>/botworkspace/testing/poly.lock
  flock -w 1800 8 || { echo "testing/poly.lock busy (detached run)" >&2; exit 1; }
fi
set +e
(cd "${REPO}/program" && timeout "${MKTD1A_CHECK_TIMEOUT:-600}" poly -q --maxheap 3300 </dev/null --eval '
  val () = PolyML.SaveState.loadState "'"${state}"'";' --eval '
  val mktd1_before = List.length (DefGen.lemmas ());' --eval '
  val () = ('"${uses}"' List.app (fn (n, _) => print ("[mktd1] PASS " ^ n ^ "\n"))
             (List.drop (DefGen.lemmas (), mktd1_before));
           OS.Process.exit OS.Process.success)
    handle e => (print ("[mktd1] FAIL: " ^ exnMessage e ^ "\n"); OS.Process.exit OS.Process.failure);') \
  > "${log}" 2>&1
rc=$?
set -e
grep '^\[mktd1\]' "${log}" || true
if [ "${rc}" -ne 0 ] || grep -q -E '^Error-|Static Errors|^Exception-' "${log}"; then
  # Exceptions are caught and shown on the [mktd1] FAIL line above; add the compiler's messages
  # (FILE:LINE: error: ...) when the file did not compile.
  grep -E -A2 ':[0-9]+: error:' "${log}" | head -20
  exit 1
fi
exit 0
