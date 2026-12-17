#!/usr/bin/env bash
# set_theory_prover/tools/export_site.sh -- regenerate the site: one export per system, then
# the link validation and the report certificate that covers all of them.
#
#   bash tools/export_site.sh                 # MKTD1 loads the kernel and library from source (~16 min)
#   bash tools/export_site.sh --heap STATE    # MKTD1 starts from a heap saved by tools/heap_debug.sh
#   bash tools/export_site.sh --only MKTD3    # one system, no certificate (development aid)
#
# Output: OBELISK_GEN_DIR (default ../obeliskproofassistant.github.io/generated) for the data
# files; the pages of each system go to NBGT/, BASE/, MKTD1/, MKTD2/, MKTD3/, ZFCT/ next to it (tools/publish_pages.py).
#
# [WHY] Operator 2026-12-09: one export script per system (program/mktd1/site/export_MKTD1.ML,
# export_MKTD2.ML, export_MKTD3.ML), so that each can be run and debugged alone; MKTD2 and MKTD3
# load only the dependent-type kernel (seconds), MKTD1 the full library, NBGT only its own
# small kernel, ZFCT only the checker of theory files. They run one after the
# other (4 GiB container: one Poly/ML at a time). The certificate steps that the former single
# export_theory_db.ML performed around them are here: the old certificate is removed first, the
# sources are fingerprinted before, and the reports are recorded and certified after all of them.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
P="${REPO}/program"
HEAP=""
ONLY=""
while [ $# -gt 0 ]; do
  case "$1" in
    --heap) HEAP="$2"; shift 2 ;;
    --only) ONLY="$2"; shift 2 ;;
    *) sed -n 2,11p "$0"; exit 2 ;;
  esac
done
GEN="${OBELISK_GEN_DIR:-$(cd "${REPO}/.." && pwd)/obeliskproofassistant.github.io/generated}"
mkdir -p "${GEN}"
CERT="${GEN}/KERNEL_PASS.json"

# poly_run SYSTEM MAXHEAP: run program/export_SYSTEM.ML; an uncaught exception is a failure
poly_run() {
  local system="$1" maxheap="$2" load=()
  if [ "${system}" = MKTD1 ] && [ -n "${HEAP}" ]; then
    # [WHY] heap_debug.sh: the generators' own `use "mktd1/main/newchecker.ML"` becomes a no-op
    load=(--eval "val () = PolyML.SaveState.loadState \"${HEAP}\";"
          --eval 'fun use f = if f = "mktd1/main/newchecker.ML" then () else PolyML.use f;')
  fi
  (cd "${P}" && poly -q --maxheap "${maxheap}" </dev/null "${load[@]}" \
     --eval "val () = (use \"${system,,}/site/export_${system}.ML\"; OS.Process.exit OS.Process.success)
               handle e => (print (\"${system,,}/site/export_${system}.ML failed: \" ^ exnMessage e ^ \"\\n\");
                            OS.Process.exit OS.Process.failure);")
}

if [ -n "${ONLY}" ]; then
  case "${ONLY}" in NBGT) poly_run NBGT 500 ;; BASE) poly_run BASE 1500 ;; ZFCT) poly_run ZFCT 500 ;; MKTD1) poly_run MKTD1 3300 ;; MKTD2|MKTD3) poly_run "${ONLY}" 1500 ;;
    *) echo "unknown system ${ONLY}" >&2; exit 2 ;; esac
  exit 0
fi

BYPASS="${OBELISK_SKIP_KERNEL_GATE:-}"
if [ "${BYPASS}" != 1 ]; then
  (cd "${P}" && python3 ../tools/kernel_pass.py validate) \
    || { echo "export_site: kernel pass is missing or stale; run bash tools/verify_kernels.sh" >&2; exit 1; }
fi
# [WHY] An interrupted export must not retain a certificate for older outputs.
rm -f "${CERT}"
START="$(mktemp)"
trap 'rm -f "${START}"' EXIT
(cd "${P}" && python3 ../tools/kernel_pass.py export-start "${START}")

poly_run NBGT 500
poly_run BASE 1500
poly_run MKTD1 3300
poly_run MKTD3 1500
poly_run MKTD2 1500
poly_run ZFCT 500

# Inspect the actual links after all outlines and their targets exist.
(cd "${P}" && python3 ../tools/check_notation_links.py "${GEN}") \
  || { echo "export_site: generated notation links failed validation" >&2; exit 1; }
(cd "${P}" && python3 ../tools/kernel_pass.py record-reports "${START}" "${GEN}")
# [WHY] Recheck after generation: a source edit during export invalidates its certificate. A
# debugging bypass never copies an earlier success stamp.
if [ "${BYPASS}" != 1 ]; then
  (cd "${P}" && python3 ../tools/kernel_pass.py publish-reports "${CERT}") \
    || { rm -f "${CERT}"; echo "export_site: sources changed during export; no certificate" >&2; exit 1; }
fi
echo "[STP EXPORT] Site export completed (${GEN}: NBGT, BASE, MKTD1, MKTD3, MKTD2, ZFCT)."
