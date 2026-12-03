#!/usr/bin/env bash
# set_theory_prover/tools/regen_site_detached.sh -- fire-and-forget site regeneration.
#
#   bash tools/regen_site_detached.sh [--full] [<commit>]    # returns at once
#   bash tools/regen_site_detached.sh --status               # last run's summary
#
# Operator rule (2026-12-03): nobody waits for the 10-20 minute gate + export at the end of a
# task. This script starts the whole pipeline detached and returns immediately:
#   1. waits for build/poly.lock (one large Poly/ML job at a time: 4 GiB container limit);
#   2. checks out <commit> (default HEAD) as a git worktree in build/regen/<run>/set_theory_prover,
#      next to symlinks to ../obeliskproofassistant.github.io and ../foundations, so the
#      generators' relative paths reach the real sibling repositories;
#   3. runs tools/verify_kernels.sh [--full] in the worktree (issues its KERNEL_PASS stamp);
#   4. runs program/export_theory_db.ML in the worktree;
#   5. runs tools/check_references.py and the site's link checker;
#   6. if everything passed: commits only generated/ in obeliskproofassistant.github.io and
#      foundations, and the export's own outputs in this repository (EXPORT_OUTPUTS below),
#      each as "Regenerate site from set_theory_prover <sha>", and pushes them to gitlab;
#   7. removes the worktree on success, keeps it on failure for inspection.
# [WHY] The worktree is a frozen snapshot: the main checkout can be edited while the job runs,
# which the plain in-place export forbids.
# Results: build/regen/<run>/status.txt (one line: RUNNING/PASS/FAIL ...), build/regen/<run>/log.txt,
# build/regen/LATEST (path of the newest run), build/regen/history.log (one line per run).
# Read them at the start of the next step and report failures to the operator then.

set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
WS="$(dirname "${REPO}")"
REGEN="${REPO}/build/regen"
mkdir -p "${REGEN}"

if [ "${1:-}" = "--status" ]; then
  [ -f "${REGEN}/LATEST" ] || { echo "no runs yet"; exit 0; }
  run="$(cat "${REGEN}/LATEST")"
  echo "run: ${run}"; cat "${run}/status.txt"; tail -5 "${REGEN}/history.log" 2>/dev/null
  exit 0
fi

if [ "${1:-}" != "--worker" ]; then
  MODE=fast
  [ "${1:-}" = "--full" ] && { MODE=--full; shift; }
  SHA="$(git -C "${REPO}" rev-parse --verify "${1:-HEAD}^{commit}")" || exit 2
  RUN="${REGEN}/$(date +%Y%m%d-%H%M%S)-${SHA:0:7}"
  mkdir -p "${RUN}"
  echo "QUEUED ${SHA:0:7} mode=${MODE}" > "${RUN}/status.txt"
  echo "${RUN}" > "${REGEN}/LATEST"
  setsid nohup bash "$0" --worker "${RUN}" "${SHA}" "${MODE}" > "${RUN}/log.txt" 2>&1 < /dev/null &
  echo "started pid $! for ${SHA:0:7} (${MODE}); status: bash tools/regen_site_detached.sh --status"
  exit 0
fi

RUN="$2"; SHA="$3"; MODE="$4"; SHORT="${SHA:0:7}"
# Tracked files of this repository that export_theory_db.ML rewrites.
EXPORT_OUTPUTS=(books/output.txt data/theory_database.json data/theory_db_raw.json dist/obelisk_catalog.html)
status() { echo "$*" > "${RUN}/status.txt"; echo "[$(date +%H:%M:%S)] $*"; }
finish() {
  status "$1"
  echo "$(date -Is) ${SHORT} ${MODE} $1 ${RUN}" >> "${REGEN}/history.log"
  exit "$2"
}

exec 8>"${REPO}/build/poly.lock"
status "WAITING for build/poly.lock"
flock 8
status "RUNNING ${SHORT} mode=${MODE}"

SNAP="${RUN}/set_theory_prover"
git -C "${REPO}" worktree add -q --detach "${SNAP}" "${SHA}" || finish "FAIL worktree" 1
ln -s "${WS}/obeliskproofassistant.github.io" "${RUN}/obeliskproofassistant.github.io"
ln -s "${WS}/foundations" "${RUN}/foundations"

status "RUNNING gate (${MODE})"
timeout 900 bash "${SNAP}/tools/verify_kernels.sh" "${MODE}" || finish "FAIL gate" 1

status "RUNNING export"
(cd "${SNAP}/program" && timeout 900 poly -q --maxheap 3300 --use export_theory_db.ML </dev/null) \
  || finish "FAIL export" 1

status "RUNNING checks"
CHECKS=ok
python3 "${SNAP}/tools/check_references.py" --quiet || CHECKS="references flagged"
python3 "${WS}/obeliskproofassistant.github.io/tools/check_html_links.py" || CHECKS="${CHECKS}; links flagged"
# Output the export wrote into the snapshot itself is not carried back; record it.
git -C "${SNAP}" status --porcelain > "${RUN}/snapshot_changes.txt"
[ -s "${RUN}/snapshot_changes.txt" ] && git -C "${SNAP}" diff > "${RUN}/snapshot_changes.patch"
[ "${CHECKS}" = ok ] || finish "FAIL checks: ${CHECKS} (nothing committed)" 1

status "RUNNING commit"
MSG="Regenerate site from set_theory_prover ${SHORT} ($(git -C "${REPO}" log -1 --format=%s "${SHA}"))"
COMMITTED=""
for r in obeliskproofassistant.github.io foundations; do
  d="${WS}/${r}"
  git -C "${d}" add -A -- generated || finish "FAIL add ${r}" 1
  git -C "${d}" diff --cached --quiet -- generated && continue
  git -C "${d}" -c commit.gpgsign=false commit -q -m "${MSG}" -- generated || finish "FAIL commit ${r}" 1
  bash "${WS}/scripts/hostramdisk_workspace.sh" sync "${r}" || finish "FAIL push ${r}" 1
  COMMITTED="${COMMITTED} ${r}@$(git -C "${d}" rev-parse --short HEAD)"
done

# Carry the export's outputs back into the main checkout (only those paths, committed alone).
OTHER="$(git -C "${SNAP}" status --porcelain | grep -v -F -f <(printf ' %s\n' "${EXPORT_OUTPUTS[@]}") || true)"
[ -n "${OTHER}" ] && echo "${OTHER}" > "${RUN}/snapshot_other_changes.txt"
CHANGED=()
for f in "${EXPORT_OUTPUTS[@]}"; do
  git -C "${SNAP}" diff --quiet -- "${f}" && continue
  cp "${SNAP}/${f}" "${REPO}/${f}" && CHANGED+=("${f}")
done
if [ "${#CHANGED[@]}" -gt 0 ] && ! git -C "${REPO}" diff --quiet -- "${CHANGED[@]}"; then
  git -C "${REPO}" -c commit.gpgsign=false commit -q -m "${MSG}" -- "${CHANGED[@]}" \
    || finish "FAIL commit set_theory_prover outputs" 1
  bash "${WS}/scripts/hostramdisk_workspace.sh" sync set_theory_prover || finish "FAIL push set_theory_prover" 1
  COMMITTED="${COMMITTED} set_theory_prover@$(git -C "${REPO}" rev-parse --short HEAD)"
fi

git -C "${REPO}" worktree remove --force "${SNAP}" && git -C "${REPO}" worktree prune
EXTRA=""
[ -s "${RUN}/snapshot_other_changes.txt" ] && EXTRA=" (other snapshot files changed: see snapshot_other_changes.txt)"
finish "PASS ${SHORT}:${COMMITTED:- nothing to commit}${EXTRA}" 0
