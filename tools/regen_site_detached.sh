#!/usr/bin/env bash
# set_theory_prover/tools/regen_site_detached.sh -- fire-and-forget testing and site regeneration.
#
#   bash tools/regen_site_detached.sh [--full]    # returns at once
#   bash tools/regen_site_detached.sh --status    # last run's summary
#   bash tools/regen_site_detached.sh --cancel    # stop the active run (queued runs go on)
#   bash tools/regen_site_detached.sh --wait [RUN] # block until RUN (default: newest) ends
#
# Progress: testing/progress.html (newest run; refreshes every 5 s: bars, steps, last log
# lines) and testing/runs/<run>/progress.{html,txt}, written by tools/run_progress.py every 5 s.
# Every page has a selector of all runs; testing/runs.html lists all runs with their status.
# [WHY] Operator 2026-12-05: wait with --wait, never with a hand-written polling loop (a
# `pgrep -f` loop matched itself and never ended; duplicate loops piled up after interruptions).
#
# Operator rules (2026-12-03): nobody waits for the gate + export at the end of a task, and
# development is never frozen for it. The work happens in a separate testing folder,
# /botworkspace/testing/, holding clones of set_theory_prover, foundations and
# obeliskproofassistant.github.io that follow gitlab/main (the last pushed commits).
# The worker, detached (order since 2026-12-05: publish first, test afterwards):
#   1. waits for its turn (one run at a time; see POLY_LOCK below for memory);
#   2. resets each clone to the newest gitlab/main;
#   3. runs tools/export_site.sh (program/<system>/site/export_<SYSTEM>.ML) and program/site/export_certificates_and_bundles.ML;
#   4. runs tools/check_references.py and the site's link checker (a failure blocks publishing);
#   5. commits the generated outputs (site generated/, foundations generated/) as "Regenerate
#      site from set_theory_prover <sha>" and pushes them to gitlab (rebasing over newer
#      pushes); the working repositories in /botworkspace receive them with the usual pull;
#   6. runs tools/verify_kernels.sh [--full] (with >= 8 GiB of memory: alongside steps 3-5);
#      after a PASS it publishes generated/KERNEL_PASS.json in a second commit (step 3 ran with
#      the kernel gate bypassed when no pass for HEAD existed yet)
#      and ends with "PASS" or "PUBLISHED ..., gate FAIL: <steps>" (fix at once).
# Each launch also starts tools/publish_pdfs_detached.sh (the PDF lane: model articles and the
# book, published within minutes; page testing/progress_pdf.html).
# Nothing in /botworkspace/<repo> is read or locked, so editing and committing go on meanwhile.
# Results: testing/runs/<run>/{status.txt,log.txt}, testing/runs/LATEST, testing/runs/history.log.
# Check them at the start of the next step and report failures to the operator then.

set -u
# [WHY] #8169: the workspace root can be overridden (OBELISK_WS) on hosts without /botworkspace.
WS="${OBELISK_WS:-/botworkspace}"
T="${WS}/testing"
RUNS="${T}/runs"
REPOS=(set_theory_prover foundations obeliskproofassistant.github.io)
# [WHY] Generated outputs never come from a selected (partial) check.
[ -z "${OBELISK_CHECK_ONLY:-}" ] || { echo "regen_site_detached.sh refuses to run with OBELISK_CHECK_ONLY set" >&2; exit 2; }

# [WHY] Operator 2026-12-05: a run whose worker was killed (container restart, OOM) kept
# "RUNNING ..." for hours, and the waiter ended without saying why. A run whose status is not
# final, whose worker is gone and whose status is older than 60 s (the worker starts right after
# QUEUED is written) is marked DIED, in its status, the history and its page.
sweep_dead() {
  local st run last
  for st in "${RUNS}"/*/status.txt; do
    [ -f "${st}" ] || continue
    grep -qE "^(QUEUED|WAITING|RUNNING)" "${st}" || continue
    run="$(dirname "${st}")"
    pgrep -f "worker.sh --worker ${run} " >/dev/null && continue
    [ $(( $(date +%s) - $(stat -c %Y "${st}") )) -ge 60 ] || continue
    last="$(date -r "${run}/log.txt" +%H:%M 2>/dev/null || echo "?")"
    echo "DIED (worker gone; last log ${last}; was: $(head -1 "${st}"))" > "${st}"
    echo "$(date -Is) - - DIED ${run}" >> "${RUNS}/history.log"
    # [WHY] Bounded: a slow page render must never block --status or --wait (it hung, 2026-12-16).
    timeout 20 python3 "$(dirname "$0")/run_progress.py" "${run}" >/dev/null 2>&1
  done
  timeout 20 python3 "$(dirname "$0")/run_progress.py" --index >/dev/null 2>&1
  return 0
}

# [WHY] #8169: --status creates nothing; it only marks dead runs (sweep_dead).
if [ "${1:-}" = "--status" ]; then
  [ -f "${RUNS}/LATEST" ] || { echo "no runs yet"; exit 0; }
  sweep_dead
  run="$(cat "${RUNS}/LATEST")"
  echo "run: ${run}"; cat "${run}/status.txt"
  [ -f "${run}/progress.txt" ] && echo "progress: $(cat "${run}/progress.txt")  (page: ${T}/progress.html)"
  if [ -f "${RUNS}/LATEST_PDF" ]; then
    pr="$(cat "${RUNS}/LATEST_PDF")"; echo "PDF lane: $(cat "${pr}/status.txt" 2>/dev/null)  (page: ${T}/progress_pdf.html)"
  fi
  echo "history:"; tail -5 "${RUNS}/history.log" 2>/dev/null
  exit 0
fi

# [WHY] One waiter per run, ending by itself: stops when the run's status is final or its
# worker is gone. The worker is found by "worker.sh --worker RUN", which never occurs in the
# waiter's own command line.
if [ "${1:-}" = "--wait" ]; then
  run="${2:-$(cat "${RUNS}/LATEST" 2>/dev/null)}"
  [ -d "${run}" ] || { echo "no such run: ${run}"; exit 1; }
  while grep -qE "^(QUEUED|WAITING|RUNNING)" "${run}/status.txt" 2>/dev/null \
        && pgrep -f "worker.sh --worker ${run} " >/dev/null; do
    sleep 15
  done
  sweep_dead
  echo "run: ${run}"; cat "${run}/status.txt"
  grep -E "FAIL$" "${run}/log.txt" 2>/dev/null | head -20
  grep -qE "^(PASS|SKIP)" "${run}/status.txt"
  exit $?   # "PUBLISHED ..., gate FAIL" exits 1: the gate failure is to be fixed at once
fi

if [ "${1:-}" = "--cancel" ]; then
  # Stops the active run and everything it started. [WHY] `timeout` puts its child in a new
  # process group, so killing the worker's group is not enough; every process working inside
  # the testing clones belongs to a run.
  for p in $(pgrep -f "worker.sh --worker ${RUNS}/"); do
    run="$(tr '\0' ' ' < "/proc/${p}/cmdline" | awk '{print $4}')"
    if grep -q "^RUNNING" "${run}/status.txt" 2>/dev/null; then
      kill -- "-${p}" 2>/dev/null
      echo "CANCELLED by operator or agent" > "${run}/status.txt"
      python3 "${run}/run_progress.py" "${run}" >/dev/null 2>&1
      echo "$(date -Is) - - CANCELLED ${run}" >> "${RUNS}/history.log"
      echo "cancelled ${run}"
    fi
  done
  # [WHY] Match only programs run from or on the testing clones, and never the caller's own
  # process group: a shell whose command line merely mentions these paths matched before.
  own="$(ps -o pgid= -p $$ | tr -d ' ')"
  for p in $(pgrep -x "poly|timeout|python3|bash"); do
    [ "${p}" = "$$" ] && continue
    args="$(tr '\0' ' ' < "/proc/${p}/cmdline" 2>/dev/null)" || continue
    case "${args}" in
      *"verify_kernels.sh"*|"poly -q"*|*"/poly -q"*|*"check_references.py"*|*"check_html_links.py"*) ;;
      *) continue ;;
    esac
    case "$(readlink "/proc/${p}/cwd" 2>/dev/null) ${args}" in
      "${T}"/*|*"${T}/set_theory_prover/"*|*"${T}/obeliskproofassistant.github.io/"*)
        g="$(ps -o pgid= -p "${p}" | tr -d ' ')"
        [ -n "${g}" ] && [ "${g}" != "${own}" ] && kill -- "-${g}" 2>/dev/null ;;
    esac
  done
  exit 0
fi

if [ "${1:-}" != "--worker" ]; then
  MODE=fast
  [ "${1:-}" = "--full" ] && MODE=--full
  # [WHY] #8169: a missing repository or gitlab remote is reported here, in the foreground,
  # before any worker starts.
  for r in "${REPOS[@]}"; do
    [ -d "${WS}/${r}/.git" ] || { echo "regen_site_detached: no repository ${WS}/${r}; nothing started" >&2; exit 1; }
    git -C "${WS}/${r}" remote get-url gitlab >/dev/null 2>&1 \
      || { echo "regen_site_detached: ${WS}/${r} has no gitlab remote; nothing started" >&2; exit 1; }
  done
  mkdir -p "${RUNS}"
  RUN="${RUNS}/$(date +%Y%m%d-%H%M%S)"
  mkdir -p "${RUN}"
  # [WHY] Run a private copy: bash reads scripts while running, and the source may be edited.
  cp "$0" "${RUN}/worker.sh"
  cp "$(dirname "$0")/run_progress.py" "${RUN}/run_progress.py" 2>/dev/null
  echo "QUEUED mode=${MODE}" > "${RUN}/status.txt"
  echo "${RUN}" > "${RUNS}/LATEST"
  setsid nohup bash "${RUN}/worker.sh" --worker "${RUN}" "${MODE}" > "${RUN}/log.txt" 2>&1 < /dev/null &
  echo "started pid $! (${MODE}); status: bash tools/regen_site_detached.sh --status"
  # [WHY] Operator 2026-12-05: PDFs follow each push at once; their lane needs no Poly/ML.
  bash "$(dirname "$0")/publish_pdfs_detached.sh" | tail -1
  exit 0
fi

RUN="$2"; MODE="$3"; SHORT="?"
cd "${T}" || exit 1   # [WHY] --cancel finds this run's processes by their working directory
status() { echo "$*" > "${RUN}/status.txt"; echo "[$(date +%H:%M:%S)] $*"; }
finish() {
  status "$1"
  echo "$(date -Is) ${SHORT} ${MODE} $1 ${RUN}" >> "${RUNS}/history.log"
  [ -n "${PROGRESS_PID:-}" ] && kill "${PROGRESS_PID}" 2>/dev/null
  python3 "${RUN}/run_progress.py" "${RUN}" >/dev/null 2>&1
  exit "$2"
}
# Progress page every 5 s while this worker lives (dies with it on --cancel: same group).
PROGRESS_PID=""
if [ -f "${RUN}/run_progress.py" ]; then
  ( while kill -0 $$ 2>/dev/null; do
      python3 "${RUN}/run_progress.py" "${RUN}" >/dev/null 2>&1; sleep 5
    done ) &
  PROGRESS_PID=$!
fi
git_() { git -c commit.gpgsign=false "$@"; }

exec 7>"${T}/run.lock"
status "WAITING for the previous run"
flock 7
# [WHY] 4 GiB container: large Poly/ML jobs must not overlap. verify_kernels.sh takes the
# same lock (non-blocking) unless this worker already holds it; both skip it at >= 8 GiB.
exec 8>"${T}/poly.lock"
status "WAITING for testing/poly.lock (a foreground Poly/ML job)"
flock 8
export OBELISK_POLY_LOCK_HELD=1

status "RUNNING sync with gitlab/main"
for r in "${REPOS[@]}"; do
  d="${T}/${r}"
  if [ ! -d "${d}/.git" ]; then
    url="$(git -C "${WS}/${r}" remote get-url gitlab)" || finish "FAIL no gitlab remote for ${r}" 1
    timeout 600 git clone -q --origin gitlab "${url}" "${d}" || finish "FAIL clone ${r}" 1
    for k in user.name user.email; do
      git -C "${d}" config "${k}" "$(git -C "${WS}/${r}" config --get "${k}")"
    done
  fi
  # [WHY] Our commit carries the freshly generated outputs: when it is rebased over a
  # newer push, files marked merge=generated in .gitattributes take our version.
  git -C "${d}" config merge.generated.name "generated output: take the new version"
  git -C "${d}" config merge.generated.driver "cp %B %A"
  timeout 120 git -C "${d}" fetch -q gitlab main || finish "FAIL fetch ${r}" 1
  # [WHY] -f: a failed gate step may leave a regenerated report modified in the clone, and a
  # plain checkout then refuses (2026-12-05: "FAIL reset set_theory_prover").
  git -C "${d}" checkout -q -f -B main gitlab/main && git -C "${d}" reset -q --hard gitlab/main \
    && git -C "${d}" clean -q -fd || finish "FAIL reset ${r}" 1
done
# check_references.py also reads this sibling; it is only read, never changed here.
[ -e "${T}/georgydunaev.github.io" ] || ln -s "${WS}/georgydunaev.github.io" "${T}/georgydunaev.github.io"

S="${T}/set_theory_prover"
SHA="$(git -C "${S}" rev-parse HEAD)"; SHORT="${SHA:0:7}"
SUBJECT="$(git -C "${S}" log -1 --format=%s)"
case "${SUBJECT}" in
  "Regenerate site from set_theory_prover "*)
    # [WHY] Our own output commit: its parent was what we tested.
    SRC="$(git -C "${S}" rev-parse --short HEAD~1)" ;;
  *) SRC="${SHORT}" ;;
esac
if grep -q " ${SRC} ${MODE} PASS" "${RUNS}/history.log" 2>/dev/null \
   || { [ "${MODE}" = fast ] && grep -q " ${SRC} --full PASS" "${RUNS}/history.log" 2>/dev/null; }; then
  SHORT="${SRC}"; finish "SKIP ${SRC} already passed (${MODE})" 0
fi
SHORT="${SRC}"

# [WHY] Operator 2026-12-05: generated pages are published as fast as possible, regardless of
# the tests; the gate runs afterwards (or alongside, with >= 8 GiB) and gives the final status:
# "PASS" or "PUBLISHED ..., checks: ... / gate FAIL" (published either way; each failure is a task).
# [WHY] #8189: --full also runs the slow unit tests (step 7, about 9 min) after the full load.
# [WHY] 2026-12-05: a --full gate ran out of 30 min in step 7 (run 20261205-152531, "Terminated").
# [WHY] 2026-12-13: the fast gate ran out of 15 min in step 5j, no step had failed (run 20261213-073643).
GATE_LIMIT=1800; [ "${MODE}" = "--full" ] && GATE_LIMIT=3600
MEM_MAX="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
GATE_PID=""
if [ "${MEM_MAX}" = max ] || [ "${MEM_MAX}" -ge 8589934592 ]; then
  echo "[$(date +%H:%M:%S)] memory ${MEM_MAX}: gate runs alongside the export"
  timeout "${GATE_LIMIT}" bash "${S}/tools/verify_kernels.sh" "${MODE}" &
  GATE_PID=$!
fi
run_gate() {   # sets GATE_OK, and GATE_NOTE when the time limit stopped the gate (exit 124)
  local rc=0
  if [ -n "${GATE_PID}" ]; then wait "${GATE_PID}" || rc=$?; else
    timeout "${GATE_LIMIT}" bash "${S}/tools/verify_kernels.sh" "${MODE}" || rc=$?; fi
  GATE_OK=""; GATE_NOTE=""
  [ "${rc}" -eq 0 ] && GATE_OK=1
  [ "${rc}" -eq 124 ] && { echo; GATE_NOTE="stopped at the limit of ${GATE_LIMIT} s"; }
  return 0
}
fail_publish() {   # a failure before publishing: still report the gate when it runs alongside
  [ -n "${GATE_PID}" ] && { status "RUNNING gate (publishing failed: $1)"; run_gate; }
  finish "FAIL $1" 1
}

COMMITTED=""
commit_push() {   # <repo> <paths...>
  local d="${T}/$1"; shift
  git -C "${d}" add -A -- "$@" || return 1
  git -C "${d}" diff --cached --quiet -- "$@" && return 0
  git_ -C "${d}" commit -q -m "${MSG}" -- "$@" || return 1
  local i
  for i in 1 2 3; do
    timeout 120 git -C "${d}" push -q gitlab HEAD:main && break
    # [WHY] Someone pushed meanwhile; our commit touches only generated files.
    timeout 120 git -c commit.gpgsign=false -C "${d}" pull -q --rebase gitlab main \
      || { git -C "${d}" rebase --abort >/dev/null 2>&1; return 1; }
    [ "${i}" = 3 ] && return 1
  done
  COMMITTED="${COMMITTED} $(basename "${d}")@$(git -C "${d}" rev-parse --short HEAD)"
}
# [WHY] Operator 2026-12-09: the system pages are published at the site root (ZFCT/, NBGT/, MKTD1/,
# MKTD2/, MKTD3/, BASE/, ROCQ/, LEAN/; tools/publish_pages.py), the data files stay in generated/.
ALL_SYSTEMS="ZFCT NBGT MKTD1 MKTD2 MKTD3 BASE ROCQ LEAN"
site_trees() {   # SYSTEM...: sets SITE_TREES, the paths to commit
  SITE_TREES="generated"
  local t
  for t in "$@"; do
    if [ -e "${T}/obeliskproofassistant.github.io/${t}" ] \
       || git -C "${T}/obeliskproofassistant.github.io" ls-files --error-unmatch "${t}" >/dev/null 2>&1; then
      SITE_TREES="${SITE_TREES} ${t}"
    fi
  done
  # The pages glossary/<part>.html and decisions/<part>.html are published outside
  # the system trees; tools/publish_pages.py lists them.
  SITE_TREES="${SITE_TREES} $(python3 "${T}/set_theory_prover/tools/publish_pages.py" --shared-paths)"
}

# [WHY] Operator 2026-12-17: the outlines of ROCQ and LEAN render in a second and waited for the MKTD1
# library and the other systems. The systems that load no large library are published first, on their
# own. A failure here stops nothing: the export below renders them again with the others.
LIGHT="ZFCT NBGT ROCQ LEAN"
status "RUNNING light systems (${LIGHT}) on ${SHORT}"
if OBELISK_SKIP_KERNEL_GATE=1 timeout 300 bash "${S}/tools/export_site.sh" --only "${LIGHT}"; then
  MSG="Regenerate ${LIGHT// /, } from set_theory_prover ${SHORT} (${SUBJECT})"
  site_trees ${LIGHT}
  # shellcheck disable=SC2086
  commit_push obeliskproofassistant.github.io ${SITE_TREES} \
    && echo "[$(date +%H:%M:%S)] PUBLISHED ${LIGHT}:${COMMITTED:- nothing to commit}"
fi

# [WHY] Publish first: the exporter refuses to run without a kernel pass for HEAD, which only
# the gate produces. Without one yet, export with the gate bypassed (no KERNEL_PASS.json is
# published then) and publish the certificate after the gate passes (below).
EXPORT_ENV=""
(cd "${S}/program" && python3 ../tools/kernel_pass.py validate >/dev/null 2>&1) \
  || EXPORT_ENV="OBELISK_SKIP_KERNEL_GATE=1"
# [WHY] 2026-12-08: four exports in a row ended at the former 900 s limit and nothing was published.
EXPORT_LIMIT=1800
# [WHY] 2026-12-08: the library load (every proof checked) is the same for every commit that leaves the library unchanged. It is saved once per library
# fingerprint (tools/heap_debug.sh: program/ sources except the generators, the entry order
# files, the load-affecting environment) in the clone's ignored build/heap/, and the export
# starts from it; `use "mktd1/main/newchecker.ML"` is then a no-op, as in `heap_debug.sh gen`. A commit
# that changes only generators or the site exports in a few minutes.
HEAP_STATUS="$(bash "${S}/tools/heap_debug.sh" status)"
case "${HEAP_STATUS}" in
  current:*) echo "[$(date +%H:%M:%S)] library heap reused: ${HEAP_STATUS#current: }" ;;
  *) status "RUNNING library load and heap save on ${SHORT}"
     timeout "${EXPORT_LIMIT}" bash "${S}/tools/heap_debug.sh" save || fail_publish "library heap save"
     HEAP_STATUS="$(bash "${S}/tools/heap_debug.sh" status)" ;;
esac
HEAP_STATE="${HEAP_STATUS#current: }"
[ -f "${HEAP_STATE}" ] || fail_publish "library heap missing after save"
status "RUNNING export on ${SHORT}${EXPORT_ENV:+ (kernel pass after the gate)}"
# [WHY] Operator 2026-12-09: one export per system (program/<system>/site/export_<SYSTEM>.ML), in parallel
# when the memory allows; the certificate steps around them are in tools/export_site.sh.
# Exit 3: some systems failed and the others are published; they are committed, the failure is reported.
EXPORT_RC=0
[ -n "${GATE_PID}" ] && export OBELISK_MEMORY_RESERVE_MB=3300   # the gate running alongside
env ${EXPORT_ENV} timeout "${EXPORT_LIMIT}" bash "${S}/tools/export_site.sh" --heap "${HEAP_STATE}" || EXPORT_RC=$?
[ "${EXPORT_RC}" = 0 ] || [ "${EXPORT_RC}" = 3 ] || fail_publish "export"
(cd "${S}/program" && timeout 600 poly -q --maxheap 3300 --use site/export_certificates_and_bundles.ML </dev/null) \
  || fail_publish "bundle export"

status "RUNNING checks"
CHECKS=""
flag() { CHECKS="${CHECKS:+${CHECKS}; }$1"; }
[ "${EXPORT_RC}" = 0 ] || flag "export failed for $(sed -n 's/^export_site: FAILED systems: \([^;]*\);.*/\1/p' "${RUN}/log.txt" | tail -1)"
timeout 300 python3 "${S}/tools/check_references.py" --quiet ${EXPORT_ENV:+--just-exported} || flag "references flagged"
timeout 300 python3 "${T}/obeliskproofassistant.github.io/tools/check_html_links.py" || flag "links flagged"
OTHER="$(git -C "${S}" status --porcelain)"
[ -n "${OTHER}" ] && echo "${OTHER}" > "${RUN}/other_changes.txt"
# [WHY] Operator 2026-12-05: successful tests are not a requirement for generating, committing
# or publishing; they are a source of new tasks. The checks still run and are reported in the
# final status ("checks: ..."), but the generated files are published regardless.
FINDINGS=""
[ -z "${CHECKS}" ] || FINDINGS=", checks: ${CHECKS}"

status "RUNNING commit"
MSG="Regenerate site from set_theory_prover ${SHORT} (${SUBJECT})"
site_trees ${ALL_SYSTEMS}
# shellcheck disable=SC2086
commit_push obeliskproofassistant.github.io ${SITE_TREES} || fail_publish "commit/push site"
commit_push foundations generated || fail_publish "commit/push foundations"
commit_push set_theory_prover docs/generated || fail_publish "commit/push set_theory_prover reports"
EXTRA=""
[ -n "${OTHER}" ] && EXTRA=" (other files changed in the clone: other_changes.txt)"
echo "[$(date +%H:%M:%S)] PUBLISHED ${SHORT}:${COMMITTED:- nothing to commit}"

status "RUNNING gate (${MODE}) on ${SHORT}; published:${COMMITTED:- nothing to commit}"
run_gate
exec 8>&-
# [WHY] The certificate certifies the gate that just ran; it is a separate commit because the
# pages were published before the gate.
if [ -n "${GATE_OK}" ] && [ -n "${EXPORT_ENV}" ]; then
  KP="${T}/obeliskproofassistant.github.io/generated/KERNEL_PASS.json"
  MSG="Kernel pass certificate for set_theory_prover ${SHORT}"
  if (cd "${S}/program" && python3 ../tools/kernel_pass.py publish-reports "${KP}"); then
    commit_push obeliskproofassistant.github.io generated/KERNEL_PASS.json \
      || EXTRA="${EXTRA} (KERNEL_PASS.json not pushed)"
  else
    EXTRA="${EXTRA} (kernel pass not valid after the gate; KERNEL_PASS.json not published)"
  fi
fi
[ -n "${GATE_OK}" ] || finish "PUBLISHED ${SHORT}:${COMMITTED:- nothing to commit}${FINDINGS}, gate FAIL: $(grep -E 'FAIL$' "${RUN}/log.txt" | grep -oE '^[0-9]+[a-z]*' | tr '\n' ' ')${GATE_NOTE}" 1
[ -z "${FINDINGS}" ] || finish "PUBLISHED ${SHORT}:${COMMITTED:- nothing to commit}${FINDINGS}, gate PASS${EXTRA}" 1
finish "PASS ${SHORT}:${COMMITTED:- nothing to commit}${EXTRA}" 0
