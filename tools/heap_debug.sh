#!/usr/bin/env bash
# set_theory_prover/tools/heap_debug.sh -- debug the site generators from a saved Poly/ML heap.
#
#   bash tools/heap_debug.sh save            # load html_common.ML + mktd1/main/all.ML once (under 1 min on a free machine),
#                                            # save build/heap/mktd1.<fingerprint>.state
#   bash tools/heap_debug.sh gen [FILE.ML..] # load the saved state, then use FILE.ML... (default:
#                                            # MKTD1A_html_generator.ML), skipping
#                                            # `use "mktd1/main/all.ML"`; output in build/heap/gen/
#   bash tools/heap_debug.sh status          # is the saved state current?
#
# `gen` never writes generated/ (output goes to
# OBELISK_GEN_DIR=build/heap/gen unless OBELISK_GEN_DIR is set) and is not a check.
# Since 2026-12-08 the detached site run (tools/regen_site_detached.sh) also exports from a state
# saved here in its own clone, once per fingerprint: saving runs the full checked load, so every
# library proof was checked for exactly these sources. The gate (tools/verify_pedestals.sh) still
# loads everything from source.
#
# [WHY] The fingerprint covers every .ML file under program/ except the generator files that are
# loaded after mktd1/main/all.ML (GENERATORS below), the entry order files program/mktd1/library/*.txt,
# the .mktd1 files, and
# the environment variables that change the load: mktd1/main/all.ML loads the pedestal and library with
# PolyML.use, so the exact file list is not observable; any change outside the generators makes
# the state stale, and `gen` refuses a stale state.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
P="${REPO}/program"
H="${REPO}/build/heap"
mkdir -p "${H}"
GENERATORS='^program/(nbgt|base|mktd1|mktd1b|mktd2|mktd3|zfct|rocq|lean|hott|dihott|antt|hiobtt|cuagda|simplextt|isabelle|metamath|obt)/site/[A-Za-z][A-Za-z0-9_]*\.ML$'

# [WHY] 2026-12-08: the site export also loads from this heap, so everything the library load
# reads is fingerprinted: the .ML sources, the entry order files program/mktd1/library/*.txt
# (mktd1/library/entries.ML), the .mktd1 files the library chain reads (program/mktd1/theories/,
# PLAN 12), and the environment variables that change what is loaded.
# [WHY] 2026-12-14: the load itself writes these ignored files. Counted in the fingerprint, they made
# the first state saved in a fresh clone stale at once.
WRITTEN_BY_LOAD='^program/tmp/.*\.ML$'
fingerprint() {
  (cd "${REPO}" && { find program -name '*.ML' -type f; find program/mktd1/library -name '*.txt' -type f; find program/mktd1/theories -name '*.mktd1' -type f; } \
     | LC_ALL=C sort | grep -Ev "${GENERATORS}" | grep -Ev "${WRITTEN_BY_LOAD}" | xargs sha256sum
   echo "OBELISK_ALL_CONGRUENCE=${OBELISK_ALL_CONGRUENCE:-} OBELISK_CHECK_ONLY=${OBELISK_CHECK_ONLY:-} OBELISK_CHECK_UPTO=${OBELISK_CHECK_UPTO:-}") \
     | sha256sum | cut -c1-16
}
state_file() { echo "${H}/mktd1.$(fingerprint).state"; }

# [WHY] 4 GiB container: one Poly/ML at a time, the same locks as verify_pedestals.sh and
# check_selected.sh (wait for them instead of failing).
take_locks() {
  # [WHY] The detached site worker (regen_site_detached.sh) already holds testing/poly.lock and
  # runs its gate only after this; taking the locks again from its child would deadlock.
  [ -n "${OBELISK_POLY_LOCK_HELD:-}" ] && return 0
  exec 9>"${REPO}/build/pedestal-gate.lock"
  flock -w 1800 9 || { echo "pedestal-gate.lock busy" >&2; exit 1; }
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
    rm -f "${H}"/mktd1.*.state "${H}"/mktd1.*.trace
    # the files that the load opens, for tools/render_inputs.py; the options are those of tools/export_site.sh
    # [WHY] shareCommonData: 40 seconds, and the state has 0.5 GB instead of 2.4 GB
    trace=()
    if strace -f -qq --seccomp-bpf -e trace=none true 2>/dev/null; then
      trace=(strace -f -q -y -s 4096 --seccomp-bpf -e signal=none -e trace=openat,clone,?clone3,?fork,?vfork -o "${f}.trace")
    fi
    (cd "${P}" && "${trace[@]}" poly -q --maxheap 3300 </dev/null --eval '
      (use "shared/html/html_common.ML"; use "mktd1/main/all.ML";
       PolyML.shareCommonData PolyML.rootFunction;
       PolyML.SaveState.saveState "'"${f}.tmp"'"; OS.Process.exit OS.Process.success)
      handle e => (print ("heap_debug save failed: " ^ exnMessage e ^ "\n");
                   OS.Process.exit OS.Process.failure)')
    mv "${f}.tmp" "${f}"
    echo "saved: ${f} ($(du -h "${f}" | cut -f1))" ;;
  gen)
    shift
    f="$(state_file)"
    [ -f "${f}" ] || { echo "no current state; run: bash tools/heap_debug.sh save" >&2; exit 1; }
    [ $# -gt 0 ] || set -- mktd1/site/MKTD1A_html_generator.ML
    take_locks
    export OBELISK_GEN_DIR="${OBELISK_GEN_DIR:-${H}/gen}"
    mkdir -p "${OBELISK_GEN_DIR}"
    uses=""
    for x in "$@"; do uses="${uses} use \"${x}\";"; done
    # [WHY] The shadowing `use` makes the generators' own `use "mktd1/main/all.ML"` a no-op; the
    # pedestal and library come from the saved state.
    (cd "${P}" && poly -q --maxheap 3300 </dev/null --eval '
      val () = PolyML.SaveState.loadState "'"${f}"'";' --eval '
      fun use f = if f = "mktd1/main/all.ML" then () else PolyML.use f;' --eval '
      val () = ('"${uses}"' OS.Process.exit OS.Process.success)
        handle e => (print ("heap_debug gen failed: " ^ exnMessage e ^ "\n");
                     OS.Process.exit OS.Process.failure);')
    echo "output: ${OBELISK_GEN_DIR}" ;;
  *)
    sed -n 2,9p "$0"; exit 2 ;;
esac
