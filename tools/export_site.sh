#!/usr/bin/env bash
# set_theory_prover/tools/export_site.sh -- regenerate the site: one independent process per
# system renders its pages, then the pages are published, the links validated and the reports
# certified together.
#
#   bash tools/export_site.sh                 # MKTD1A loads the pedestal and library from source
#   bash tools/export_site.sh --saved-heap    # MKTD1A starts from the heap of tools/heap_debug.sh, saved first when stale
#   bash tools/export_site.sh --only "ROCQ LEAN4"   # the named systems, no certificate
#   bash tools/export_site.sh --changed       # without the systems whose inputs and published pages are as after
#                                             # their last render (tools/render_inputs.py)
#
# Output: OBELISK_GEN_DIR (default ../obeliskproofassistant.github.io/generated) for the data
# files; the pages of each system go to ZFCT/, NBGT/, MKTDS/, MKTD1A/, MKTD1B/, MKTD2/, MKTD3/, BASE/, ROCQ/, LEAN3/, LEAN4/, HoTT/, DIHoTT/, AnTT/, HiObTT/, CuAgda/, SimplexTT/, ISABELLE/, Metamath/ next to it (tools/publish_pages.py).
# Exit status: 0; 3 when some systems failed (the others are published, no certificate); 4 when all are published and the
# check of their links failed (no certificate); 1 otherwise.
#
# [WHY] One export script per system (program/<system>/site/export_<SYSTEM>.ML),
# so that each can be run and debugged alone; MKTD2 and MKTD3 load only the dependent-type pedestal,
# MKTD1A the full library, NBGT only its own small pedestal, ZFCT, MKTD1B, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath only the type checker of theory files.
# [WHY] The systems are decoupled and may run in parallel. Each process
# writes only to its own stage (OBELISK_STAGE_DIR, shared/html/html_common.ML); this script
# publishes the stages one after the other when all have finished, MKTD1A before MKTD2 and MKTD3,
# whose links to MKTD1A entries are routed with MKTD1A's published report. A failed system does not
# stop the others.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
P="${REPO}/program"
# The order of rendering. Each system is published as soon as it is rendered: those that take seconds come first.
# $OBELISK_ON_PUBLISHED, if set, is a command run with the name of each published system (regen_site_detached.sh commits it).
SYSTEMS=(ZFCT MKTD1B NBGT MKTDS ROCQ LEAN3 LEAN4 HoTT DIHoTT AnTT HiObTT CuAgda SimplexTT
  ISABELLE
  Metamath
  MKTD3 MKTD2 BASE MKTD1A)
declare -A MAXHEAP=([NBGT]=500 [MKTD1B]=500 [MKTDS]=2000 [BASE]=1500 [MKTD1A]=3300 [MKTD3]=1500 [MKTD2]=1500 [ZFCT]=500 [ROCQ]=500 [LEAN3]=500 [LEAN4]=500 [HoTT]=500 [DIHoTT]=500 [AnTT]=500 [HiObTT]=500 [CuAgda]=500 [SimplexTT]=500
  [ISABELLE]=500
  [Metamath]=500)
# [WHY] Each process has its own time limit (s); a system that hangs fails alone.
declare -A LIMIT=([NBGT]=300 [MKTD1B]=300 [MKTDS]=900 [BASE]=300 [MKTD1A]=1500 [MKTD3]=600 [MKTD2]=600 [ZFCT]=300 [ROCQ]=300 [LEAN3]=300 [LEAN4]=300 [HoTT]=300 [DIHoTT]=300 [AnTT]=300 [HiObTT]=300 [CuAgda]=300 [SimplexTT]=300
  [ISABELLE]=300
  [Metamath]=300)
SAVED_HEAP=""
ONLY=""
CHANGED=""
while [ $# -gt 0 ]; do
  case "$1" in
    --saved-heap) SAVED_HEAP=1; shift ;;
    --changed) CHANGED=1; shift ;;
    --only) ONLY="$2"; shift 2 ;;
    *) sed -n 2,15p "$0"; exit 2 ;;
  esac
done
read -ra ONLY <<< "${ONLY}"
for system in "${ONLY[@]}"; do
  [ -n "${MAXHEAP[${system}]:-}" ] || { echo "unknown system ${system}" >&2; exit 2; }
done
GEN="${OBELISK_GEN_DIR:-$(cd "${REPO}/.." && pwd)/obeliskproofassistant.github.io/generated}"
mkdir -p "${GEN}"
CERT="${GEN}/PEDESTAL_PASS.json"
STAGES="$(mktemp -d)"   # <SYSTEM>/ the pages it renders, <SYSTEM>.exit its exit status
START="$(mktemp)"
trap 'rm -rf "${START}" "${STAGES}"' EXIT

# parallel_budget: the MiB of --maxheap that may run at once; 0 = one system at a time.
# [WHY] In a container below 8 GiB only one Poly/ML may run (AGENTS.md section 2; the threshold is
# that of verify_pedestals.sh and regen_site_detached.sh). OBELISK_MEMORY_RESERVE_MB is the memory of
# another job the caller has just started (the gate); OBELISK_EXPORT_BUDGET_MB replaces the result.
parallel_budget() {
  local root=/sys/fs/cgroup limit current file free
  [ -z "${OBELISK_EXPORT_BUDGET_MB:-}" ] || { echo "${OBELISK_EXPORT_BUDGET_MB}"; return; }
  free=$(( $(awk '/^MemAvailable:/ {print $2}' /proc/meminfo) / 1024 ))
  limit="$(cat "${root}/memory.max" 2>/dev/null || echo max)"
  if [ "${limit}" != max ]; then
    [ "${limit}" -ge 8589934592 ] || { echo 0; return; }
    current="$(cat "${root}/memory.current")"
    file="$(awk '$1 == "file" {print $2}' "${root}/memory.stat")"
    limit=$(( (limit - current + file) / 1048576 ))
    [ "${limit}" -lt "${free}" ] && free="${limit}"
  fi
  echo $(( free - ${OBELISK_MEMORY_RESERVE_MB:-0} - 500 ))
}

# traced FILE COMMAND...: runs it and writes the files that it opens to FILE (tools/render_inputs.py reads it, as
# tools/step_memory.py reads the trace of the gate). Without strace, or under another strace, it runs all the same.
TRACING=""
if strace -f -qq --seccomp-bpf -e trace=none true 2>/dev/null; then TRACING=1; fi
traced() {
  local file="$1"; shift
  if [ -n "${TRACING}" ]; then
    strace -f -q -y -s 4096 --seccomp-bpf -e signal=none -e trace=openat,clone,?clone3,?fork,?vfork -o "${file}" "$@"
  else "$@"; fi
}

# render SYSTEM: run its export script into its stage; every output line names the system
render() {
  local system="$1" load=() rc=0 begun=${SECONDS} result=PASS
  : > "${STAGES}/${system}.begun"
  if [ "${system}" = MKTD1A ] && [ -n "${SAVED_HEAP}" ]; then
    # [WHY] The load of the library (every proof checked) is the same until the library changes, so it is
    # saved once. It happens here, so that only MKTD1A waits for it, and only MKTD1A fails with it.
    local heap
    heap="$(bash "${REPO}/tools/heap_debug.sh" status)"
    case "${heap}" in current:*) ;; *)
      timeout --foreground -k 10 1800 bash "${REPO}/tools/heap_debug.sh" save 2>&1 | sed -u "s/^/[${system}] /"
      heap="$(bash "${REPO}/tools/heap_debug.sh" status)" ;; esac
    heap="${heap#current: }"
    if [ ! -f "${heap}" ]; then
      echo "[${system}] the library heap is missing after its save"; echo 1 > "${STAGES}/${system}.exit"; return
    fi
    # [WHY] heap_debug.sh: the generators' own `use "mktd1/main/all.ML"` becomes a no-op
    # what the load of the library read; when it is missing, the pages are not remembered
    echo "${heap}.trace" > "${STAGES}/${system}.loaded"
    load=(--eval "val () = PolyML.SaveState.loadState \"${heap}\";"
          --eval 'fun use f = if f = "mktd1/main/all.ML" then () else PolyML.use f;')
  fi
  mkdir "${STAGES}/${system}"
  local folder="${system,,}"; [ "${system}" != MKTD1A ] || folder=mktd1   # program/mktd1/ (decision mktd1/two-outlines)
  # [WHY] --foreground: the process stays in the group that the caller's own timeout or --cancel stops
  # Stage 1 of MKTD3 (decision mktd3/two-stages): the pedestal checks the .mktd3 files, and library_to_obt.ML writes them as
  # MKTD3.obt and MKTD3.mktd3 into the stage; export_MKTD3.ML checks MKTD3.obt by its own rules and prints the pages from it.
  # Its check with a report, docs/generated/MKTD3_THEORIES_OBT.txt, is the same tool without --write.
  if [ "${system}" = MKTD3 ]; then
    (cd "${REPO}" && traced "${STAGES}/${system}.obt.trace" timeout --foreground -k 10 "${LIMIT[${system}]}" \
       python3 tools/mktd3_library_to_obt.py --theories --write "${STAGES}/${system}/MKTD3.obt") 2>&1 \
      | sed -u "s/^/[${system}] /" || rc=$?
  fi
  [ "${rc}" != 0 ] || (cd "${P}" && OBELISK_PRINT_DEPTH=0 OBELISK_STAGE_DIR="${STAGES}/${system}" traced "${STAGES}/${system}.trace" timeout --foreground -k 10 "${LIMIT[${system}]}" \
     poly -q --maxheap "${MAXHEAP[${system}]}" </dev/null "${load[@]}" \
     --eval "val () = (PolyML.print_depth 0; use \"${folder}/site/export_${system}.ML\"; OS.Process.exit OS.Process.success)
               handle e => (print (\"${folder}/site/export_${system}.ML failed: \" ^ exnMessage e ^ \"\\n\");
                            OS.Process.exit OS.Process.failure);") 2>&1 | sed -u "s/^/[${system}] /" || rc=$?
  [ "${rc}" != 124 ] || echo "[${system}] stopped at its limit of ${LIMIT[${system}]} s"
  [ "${rc}" = 0 ] || result=FAIL
  python3 "${REPO}/tools/step_memory.py" operation render "render the pages of ${system}" $(( SECONDS - begun )) "${result}" || true
  echo "${rc}" > "${STAGES}/${system}.exit"
}

# export_all SYSTEM...: every system in its own process, as many at once as the memory allows, and each
# published when it is rendered. The systems that failed go to FAILED.
FAILED=()
export_all() {
  local budget used=0 system waiting=("$@") running=() still=()
  budget="$(parallel_budget)"
  while [ ${#waiting[@]} -gt 0 ] || [ ${#running[@]} -gt 0 ]; do
    still=()
    for system in "${waiting[@]}"; do
      if [ ${#running[@]} -eq 0 ] || [ $(( used + MAXHEAP[${system}] )) -le "${budget}" ]; then
        render "${system}" &
        running+=("${system}"); used=$(( used + MAXHEAP[${system}] ))
      else
        still+=("${system}")
      fi
    done
    waiting=("${still[@]}")
    wait -n || true
    still=()
    for system in "${running[@]}"; do
      if [ -f "${STAGES}/${system}.exit" ]; then used=$(( used - MAXHEAP[${system}] )); publish "${system}"
      else still+=("${system}"); fi
    done
    running=("${still[@]}")
  done
}

# publish SYSTEM: its stage, if it was rendered
publish() {
  if [ "$(cat "${STAGES}/$1.exit")" != 0 ]; then FAILED+=("$1")
  elif ! (cd "${P}" && traced "${STAGES}/$1.publish.trace" python3 ../tools/publish_pages.py "$1" "${STAGES}/$1" "${GEN}"); then
    trap 'rm -f "${START}"' EXIT   # the stage is kept; the message above says how to retry
    FAILED+=("$1")
  else
    if [ -n "${OBELISK_ON_PUBLISHED:-}" ]; then
      ${OBELISK_ON_PUBLISHED} "$1" || echo "export_site: ${OBELISK_ON_PUBLISHED} $1 failed" >&2
    fi
    # [WHY] A system that cannot be remembered is rendered next time; its pages are published all the same.
    if [ -z "${ONLY[*]}" ]; then
      local traces=("${STAGES}/$1.trace" "${STAGES}/$1.publish.trace")
      [ "$1" != MKTD3 ] || traces+=("${STAGES}/$1.obt.trace")
      [ ! -f "${STAGES}/$1.loaded" ] || traces+=("$(cat "${STAGES}/$1.loaded")")
      python3 "${REPO}/tools/render_inputs.py" record "$1" "${GEN}" "${STAGES}/$1.begun" "${traces[@]}" || true
    fi
  fi
}

if [ ${#ONLY[@]} -gt 0 ]; then
  export_all "${ONLY[@]}"
  exit "${#FAILED[@]}"
fi

BYPASS="${OBELISK_SKIP_PEDESTAL_GATE:-}"
if [ "${BYPASS}" != 1 ]; then
  (cd "${P}" && python3 ../tools/pedestal_pass.py validate) \
    || { echo "export_site: pedestal pass is missing or stale; run bash tools/verify_pedestals.sh" >&2; exit 1; }
fi
# [WHY] An interrupted export must not retain a certificate for older outputs.
rm -f "${CERT}"
(cd "${P}" && python3 ../tools/pedestal_pass.py export-start "${START}")

# [WHY] MKTD2 and MKTD3 count the entry addresses of MKTD1A's published report among their inputs, so when MKTD1A
# moves an entry in this run, they are rendered in the next one.
if [ -n "${CHANGED}" ]; then
  WANTED=()
  for system in "${SYSTEMS[@]}"; do
    if python3 "${REPO}/tools/render_inputs.py" current "${system}" "${GEN}"; then
      echo "[${system}] unchanged since its last render: skipped"
      [ "${system}" != MKTD1A ] || python3 "${REPO}/tools/render_inputs.py" stamp "${GEN}"
    else WANTED+=("${system}"); fi
  done
  SYSTEMS=("${WANTED[@]}")
fi
export_all "${SYSTEMS[@]}"
if [ ${#FAILED[@]} -gt 0 ]; then
  echo "export_site: FAILED systems: ${FAILED[*]}; the others are published, no certificate" >&2
  exit 3
fi

# [WHY] Before the check of the links: the fingerprint says only from which sources the reports were made. Without it the
# old one stayed, and the site run called its new reports stale (tools/check_references.py) whenever a link was wrong.
(cd "${P}" && python3 ../tools/pedestal_pass.py record-reports "${START}" "${GEN}")
# Inspect the actual links after all outlines and their targets exist.
(cd "${P}" && python3 ../tools/check_notation_links.py "${GEN}") \
  || { echo "export_site: generated notation links failed validation" >&2; exit 4; }
# [WHY] Recheck after generation: a source edit during export invalidates its certificate. A
# debugging bypass never copies an earlier success stamp.
if [ "${BYPASS}" != 1 ]; then
  (cd "${P}" && python3 ../tools/pedestal_pass.py publish-reports "${CERT}") \
    || { rm -f "${CERT}"; echo "export_site: sources changed during export; no certificate" >&2; exit 1; }
fi
echo "[STP EXPORT] Site export completed (${GEN}: ${SYSTEMS[*]})."
