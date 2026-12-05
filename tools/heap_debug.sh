#!/usr/bin/env bash
# set_theory_prover/tools/heap_debug.sh -- debug the site generators from a saved Poly/ML heap.
#
#   bash tools/heap_debug.sh save            # load html_common.ML + newchecker.ML once (~6 min),
#                                            # save build/heap/mktd1.<fingerprint>.state
#   bash tools/heap_debug.sh gen [FILE.ML..] # load the saved state, then use FILE.ML... (default:
#                                            # html_generator.ML nbg_html_generator.ML), skipping
#                                            # `use "newchecker.ML"`; output in build/heap/gen/
#   bash tools/heap_debug.sh status          # is the saved state current?
#
# Operator 2026-12-05: "You are allowed to save heap somewhere, to perform debug faster, without
# rechecking what is already checked." A debugging aid only: it never writes generated/ (output
# goes to OBELISK_GEN_DIR=build/heap/gen unless OBELISK_GEN_DIR is set) and is not a check.
# The gate (tools/verify_kernels.sh) and the detached site run still load everything from source.
#
# [WHY] The fingerprint covers every .ML file under program/ except the generator files that are
# loaded after newchecker.ML (GENERATORS below): newchecker.ML loads the kernel and library with
# PolyML.use, so the exact file list is not observable; any change outside the generators makes
# the state stale, and `gen` refuses a stale state.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
P="${REPO}/program"
H="${REPO}/build/heap"
mkdir -p "${H}"
GENERATORS='^program/(html_generator|nbg_html_generator|symbol_pages|ast_linked_printer|glossary_page|export_[a-z_]+)\.ML$'

fingerprint() {
  (cd "${REPO}" && find program -name '*.ML' -type f | LC_ALL=C sort | grep -Ev "${GENERATORS}" \
     | xargs sha256sum | sha256sum | cut -c1-16)
}
state_file() { echo "${H}/mktd1.$(fingerprint).state"; }

# [WHY] 4 GiB container: one Poly/ML at a time, the same locks as verify_kernels.sh and
# check_selected.sh (wait for them instead of failing).
take_locks() {
  exec 9>"${REPO}/build/kernel-gate.lock"
  flock -w 1800 9 || { echo "kernel-gate.lock busy" >&2; exit 1; }
  if [ -d /botworkspace/testing ]; then
    exec 8>/botworkspace/testing/poly.lock
    flock -w 1800 8 || { echo "testing/poly.lock busy (detached run)" >&2; exit 1; }
  fi
}

case "${1:-}" in
  status)
    f="$(state_file)"
    if [ -f "${f}" ]; then echo "current: ${f}"; else echo "stale or missing (want ${f})"; fi ;;
  save)
    f="$(state_file)"
    [ -f "${f}" ] && { echo "already current: ${f}"; exit 0; }
    take_locks
    rm -f "${H}"/mktd1.*.state
    (cd "${P}" && poly -q --maxheap 3300 </dev/null --eval '
      (use "html_common.ML"; use "newchecker.ML";
       PolyML.SaveState.saveState "'"${f}.tmp"'"; OS.Process.exit OS.Process.success)
      handle e => (print ("heap_debug save failed: " ^ exnMessage e ^ "\n");
                   OS.Process.exit OS.Process.failure)')
    mv "${f}.tmp" "${f}"
    echo "saved: ${f} ($(du -h "${f}" | cut -f1))" ;;
  gen)
    shift
    f="$(state_file)"
    [ -f "${f}" ] || { echo "no current state; run: bash tools/heap_debug.sh save" >&2; exit 1; }
    [ $# -gt 0 ] || set -- html_generator.ML nbg_html_generator.ML
    take_locks
    export OBELISK_GEN_DIR="${OBELISK_GEN_DIR:-${H}/gen}"
    mkdir -p "${OBELISK_GEN_DIR}"
    uses=""
    for x in "$@"; do uses="${uses} use \"${x}\";"; done
    # [WHY] The shadowing `use` makes the generators' own `use "newchecker.ML"` a no-op; the
    # kernel and library come from the saved state.
    (cd "${P}" && poly -q --maxheap 3300 </dev/null --eval '
      val () = PolyML.SaveState.loadState "'"${f}"'";' --eval '
      fun use f = if f = "newchecker.ML" then () else PolyML.use f;' --eval '
      val () = ('"${uses}"' OS.Process.exit OS.Process.success)
        handle e => (print ("heap_debug gen failed: " ^ exnMessage e ^ "\n");
                     OS.Process.exit OS.Process.failure);')
    echo "output: ${OBELISK_GEN_DIR}" ;;
  *)
    sed -n 2,9p "$0"; exit 2 ;;
esac
