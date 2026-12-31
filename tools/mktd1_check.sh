#!/usr/bin/env bash
# set_theory_prover/tools/mktd1_check.sh -- check your own MKTD1A proofs.
#
#   bash tools/mktd1_check.sh FILE.mktd1|FILE.ML...
#   bash tools/mktd1_check.sh --state       only load and save the library if needed, and print the file of the saved state
#                                           (tools/mktd1_session.py starts from it)
#
# A FILE.mktd1 is a proof in the language of the library (program/mktd1/theories/mktd1_reader.ML); every lemma in it may
# cite the library. `./obelisk check FILE.mktd1` calls this script and explains a refusal (tools/error_messages.py).
# A FILE.ML builds theorems with the pedestal API (ThmWithPrf, SeqKit) and submits each one with
#   val my_thm = DefGen.verify "my_thm" proof;
# DefGen.verify replays the proof term in the pedestal checker and fails unless the proof checker
# returns the same statement. Output: one "[mktd1] PASS name" line per verified theorem, or the
# error; exit 0 only if every file loaded without an error.
#
# The pedestal and the library are loaded from the heap that tools/heap_debug.sh saves (the full
# MKTD1A load, every library proof checked while saving): the first run saves it (a few minutes, once per
# change of program/), later runs take seconds. Tutorial: docs/explain/tutorials/mktd1_tutorial.tex.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
[ "$#" -ge 1 ] || { echo "Usage: $0 FILE.mktd1|FILE.ML..." >&2; exit 2; }
files=()
[ "$1" = --state ] && { only_state=1; shift; } || only_state=
for f in "$@"; do
  [ -f "${f}" ] || { echo "No such file: ${f}" >&2; exit 2; }
  files+=("$(cd "$(dirname "${f}")" && pwd)/$(basename "${f}")")
done
status="$(bash "${REPO}/tools/heap_debug.sh" status)"
case "${status}" in
  current:*) ;;
  *) echo "[mktd1] loading and checking the library of MKTD1A once; this takes a few minutes, later checks take seconds..." >&2
     mkdir -p "${REPO}/build"
     bash "${REPO}/tools/heap_debug.sh" save > "${REPO}/build/mktd1_check_save.log" 2>&1 \
       || { echo "[mktd1] the library could not be loaded; see build/mktd1_check_save.log" >&2; exit 1; }
     status="$(bash "${REPO}/tools/heap_debug.sh" status)" ;;
esac
state="${status#current: }"
[ -n "${only_state}" ] && { echo "${state}"; exit 0; }
uses=""
for f in "${files[@]}"; do
  case "${f}" in
    *[\"\\]*) echo "a file name with a quotation mark or a backslash: ${f}" >&2; exit 2 ;;
    *.mktd1) uses="${uses} ignore (Mktd1Reader.readEntries \"${f}\");" ;;
    *) uses="${uses} PolyML.use \"${f}\";" ;;
  esac
done
log="$(mktemp)"
trap 'rm -f "${log}"' EXIT
# [WHY] One Poly/ML at a time in the 4 GiB container (same locks as tools/heap_debug.sh). A caller that holds them, such as
# the gate with tests/test_error_messages.py, says so: waiting for the caller would never end.
if [ -z "${OBELISK_POLY_LOCK_HELD:-}" ]; then
  exec 9>"${REPO}/build/pedestal-gate.lock"
  flock -w 1800 9 || { echo "pedestal-gate.lock busy" >&2; exit 1; }
  if [ -d /botworkspace/testing ]; then
    exec 8>/botworkspace/testing/poly.lock
    flock -w 1800 8 || { echo "testing/poly.lock busy (detached run)" >&2; exit 1; }
  fi
fi
set +e
(cd "${REPO}/program" && timeout "${MKTD1A_CHECK_TIMEOUT:-600}" poly -q --maxheap 3300 </dev/null --eval '
  val () = PolyML.SaveState.loadState "'"${state}"'";' --eval '
  val mktd1_before = List.length (DefGen.lemmas ());' --eval '
  val () = ('"${uses}"' List.app (fn (n, th) => print ("[mktd1] PASS " ^ n ^ ": " ^ AnsiiParser.printAnsiiTruth (SeqKitBase.concl th) ^ "\n"))
             (List.drop (DefGen.lemmas (), mktd1_before));
           OS.Process.exit OS.Process.success)
    handle Mktd1Reader.Mktd1Error m =>
             (print ("[mktd1] FAIL: " ^ String.translate (fn #"\n" => "\n[mktd1] " | c => str c) (m ^ Mktd1Reader.placeText ()) ^ "\n");
              OS.Process.exit OS.Process.failure)
         | e => (print ("[mktd1] FAIL: " ^ exnMessage e ^ "\n"); OS.Process.exit OS.Process.failure);') \
  > "${log}" 2>&1
rc=$?
set -e
grep -a '^\[mktd1\]' "${log}" || true
if [ "${rc}" -ne 0 ] || grep -a -q -E '^Error-|Static Errors|^Exception-' "${log}"; then
  # Exceptions are caught and shown on the [mktd1] FAIL line above; add the compiler's messages
  # (FILE:LINE: error: ...) when the file did not compile.
  grep -a -E -A2 ':[0-9]+: error:' "${log}" | head -20
  exit 1
fi
exit 0
