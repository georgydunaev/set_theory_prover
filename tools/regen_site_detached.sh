#!/usr/bin/env bash
# set_theory_prover/tools/regen_site_detached.sh -- fire-and-forget testing and site regeneration.
#
#   bash tools/regen_site_detached.sh             # the systems that changed; returns at once
#   bash tools/regen_site_detached.sh --full      # the scheduled run: every page, PDF and check, and the cost page
#   bash tools/regen_site_detached.sh --status    # last run's summary
#   bash tools/regen_site_detached.sh --cancel    # stop the active run (queued runs go on)
#   bash tools/regen_site_detached.sh --wait [RUN] # block until RUN (default: newest) ends
#
# Progress: testing/progress.html (newest run; refreshes every 5 s: bars, steps, last log
# lines) and testing/runs/<run>/progress.{html,txt}, written by tools/run_progress.py every 5 s.
# Every page has a selector of all runs; testing/runs.html lists all runs with their status.
# [WHY] Wait with --wait, never with a hand-written polling loop (a
# `pgrep -f` loop matched itself and never ended; duplicate loops piled up after interruptions).
#
# Operator rules (2026-12-03): nobody waits for the gate + export at the end of a task, and
# development is never frozen for it. The work happens in a separate testing folder,
# /botworkspace/testing/, holding clones of set_theory_prover, foundations and
# obeliskproofassistant.github.io that follow gitlab/main (the last pushed commits).
# The worker, detached (order since 2026-12-05: publish first, test afterwards):
#   1. waits for its turn (one run at a time; see POLY_LOCK below for memory);
#   2. resets each clone to the newest gitlab/main;
#   3. runs tools/export_site.sh for the systems whose inputs changed (all with --full; tools/render_inputs.py;
#      program/<system>/site/export_<SYSTEM>.ML), which commits and pushes the pages
#      of each system as soon as they are rendered (publish_system), and program/site/export_certificates_and_bundles.ML;
#   4. runs tools/check_references.py, tools/check_statement_sizes.py, tests/test_generated_latex_identifiers.py (a failure is reported);
#   5. commits the remaining generated outputs (site generated/, foundations generated/) as "Regenerate
#      site from set_theory_prover <sha>" and pushes them to gitlab (on top of newer
#      pushes); the working repositories in /botworkspace receive them with the usual pull;
#   6. runs tools/verify_pedestals.sh --changed, or --full (with >= 8 GiB of memory: alongside steps 3-5);
#      after a PASS of --full it publishes generated/PEDESTAL_PASS.json in a second commit; after --full it
#      publishes the page costs/index.html (tools/cost_page.py);
#   7. waits for the PDF lane, takes the newest gitlab/main, which has the pages of both, and runs the site's link checker on it;
#      and ends with "PASS" or "PUBLISHED ..., gate FAIL: <steps>" (fix at once).
# At most one run waits. The --full run is started by a schedule in the cloud (tools/full_run_cloud.sh).
# Each launch also starts tools/publish_pdfs_detached.sh (the PDF lane: model articles and the
# book, published within minutes; page testing/progress_pdf.html), and so does step 5, for the PDFs of the outlines.
# Nothing in /botworkspace/<repo> is read or locked, so editing and committing go on meanwhile.
# Results: testing/runs/<run>/{status.txt,log.txt,gate.log}, testing/runs/LATEST, testing/runs/history.log.
# Check them at the start of the next step and report failures to the operator then.

set -u
# [WHY] The copy that a worker runs (worker.sh) and the programs that it starts get the folder from here.
export OBELISK_WS="${OBELISK_WS:-$(python3 "$(dirname "$0")/workspace_paths.py")}"
WS="${OBELISK_WS}"
T="${WS}/testing"
RUNS="${T}/runs"
REPOS=(set_theory_prover foundations obeliskproofassistant.github.io)
# [WHY] Generated outputs never come from a selected (partial) check.
[ -z "${OBELISK_CHECK_ONLY:-}" ] || { echo "regen_site_detached.sh refuses to run with OBELISK_CHECK_ONLY set" >&2; exit 2; }

# [WHY] A run whose worker was stopped (container restart, OOM) kept
# "RUNNING ..." for hours, and the waiter ended without saying why. A run whose status is not
# final, whose worker is gone and whose status is older than 60 s (the worker starts right after
# QUEUED is written) is marked DIED, in its status, the history and its page.
sweep_dead() {
  local st run last
  for st in "${RUNS}"/*/status.txt; do
    [ -f "${st}" ] || continue
    grep -qE "^(QUEUED|WAITING|RUNNING)" "${st}" || continue
    run="$(dirname "${st}")"
    # [WHY] "( |$)": pgrep drops the empty last argument of a PDF run, so a space alone took a live run for a dead one.
    pgrep -f "worker.sh --worker ${run}( |\$)" >/dev/null && continue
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
  [ -f "${RUNS}/LATEST" ] || { echo "no runs yet in ${RUNS} (OBELISK_WS names another folder that holds testing/)"; exit 0; }
  sweep_dead
  run="$(cat "${RUNS}/LATEST")"
  echo "run: ${run}"; cat "${run}/status.txt"
  [ -f "${run}/progress.txt" ] && echo "progress: $(cat "${run}/progress.txt")  (page: ${T}/progress.html)"
  if [ -f "${RUNS}/LATEST_PDF" ]; then
    pr="$(cat "${RUNS}/LATEST_PDF")"; echo "PDF lane: $(cat "${pr}/status.txt" 2>/dev/null)  (page: ${T}/progress_pdf.html)"
  fi
  grep -h "^not run: " "${run}/gate.log" 2>/dev/null   # tests that skipped themselves
  echo "history:"; tail -5 "${RUNS}/history.log" 2>/dev/null
  exit 0
fi

# [WHY] One waiter per run, ending by itself: stops when the run's status is final or its
# worker is gone. The worker is found by "worker.sh --worker RUN", which never occurs in the
# waiter's own command line.
if [ "${1:-}" = "--wait" ]; then
  run="${2:-$(cat "${RUNS}/LATEST" 2>/dev/null)}"
  [ -d "${run}" ] || { echo "no such run: ${run:-none} in ${RUNS} (OBELISK_WS names another folder that holds testing/)"; exit 1; }
  while grep -qE "^(QUEUED|WAITING|RUNNING)" "${run}/status.txt" 2>/dev/null \
        && pgrep -f "worker.sh --worker ${run}( |\$)" >/dev/null; do
    sleep 15
  done
  sweep_dead
  echo "run: ${run}"; cat "${run}/status.txt"
  grep -hE "FAIL$" "${run}/log.txt" "${run}/gate.log" 2>/dev/null | head -20
  grep -h "^not run: " "${run}/gate.log" 2>/dev/null   # tests that skipped themselves
  grep -qE "^(PASS|SKIP)" "${run}/status.txt"
  exit $?   # "PUBLISHED ..., gate FAIL" exits 1: the gate failure is to be fixed at once
fi

if [ "${1:-}" = "--cancel" ]; then
  # Stops the active run and everything it started. [WHY] `timeout` puts its child in a new
  # process group, so stopping the worker's group is not enough; every process working inside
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
      *"verify_pedestals.sh"*|"poly -q"*|*"/poly -q"*|*"check_references.py"*|*"check_html_links.py"*) ;;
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
  # [WHY] (operator, 2026-12-28) A waiting run takes the newest commit when its turn comes, so a second one would find
  # nothing new. The full run is not dropped for a smaller one that waits.
  sweep_dead
  for st in $(grep -lE "^(QUEUED|WAITING)" "${RUNS}"/*[0-9]/status.txt 2>/dev/null); do
    [ "${MODE}" = "--full" ] && ! grep -q -- "(--full)" "$(dirname "${st}")/mode.txt" 2>/dev/null && continue
    echo "a run waits already and will take this commit: $(dirname "${st}")"
    bash "$(dirname "$0")/publish_pdfs_detached.sh" | tail -1
    exit 0
  done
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
  echo "(${MODE})" > "${RUN}/mode.txt"
  echo "QUEUED mode=${MODE}" > "${RUN}/status.txt"
  echo "${RUN}" > "${RUNS}/LATEST"
  setsid nohup bash "${RUN}/worker.sh" --worker "${RUN}" "${MODE}" > "${RUN}/log.txt" 2>&1 < /dev/null &
  echo "started pid $! (${MODE}); status: bash tools/regen_site_detached.sh --status"
  # [WHY] PDFs follow each push at once; their lane needs no Poly/ML.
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
# [WHY] gc.auto=0: a garbage collection in the background would keep the locks that it inherits.
git_() { git -c commit.gpgsign=false -c gc.auto=0 "$@"; }

reset_to_main() {   # <clone>: as gitlab/main, without anything of its own
  # [WHY] -f: a failed gate step may leave a regenerated report modified in the clone, and a
  # plain checkout then refuses (2026-12-05: "FAIL reset set_theory_prover").
  git -C "$1" checkout -q -f -B main gitlab/main && git -C "$1" reset -q --hard gitlab/main \
    && git -C "$1" clean -q -fd && git -C "$1" update-ref refs/site-run/published HEAD
}

exec 7>"${T}/run.lock"
status "WAITING for the previous run"
flock 7
# [WHY] 4 GiB container: large Poly/ML jobs must not overlap. verify_pedestals.sh takes the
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
  timeout 120 git -C "${d}" fetch -q gitlab main || finish "FAIL fetch ${r}" 1
  reset_to_main "${d}" || finish "FAIL reset ${r}" 1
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

# [WHY] Generated pages are published as fast as possible, regardless of
# the tests; the gate runs afterwards (or alongside, with >= 8 GiB) and gives the final status:
# "PASS" or "PUBLISHED ..., checks: ... / gate FAIL" (published either way; each failure is a task).
# [WHY] #8189: --full also runs the slow unit tests (step 7, about 9 min) after the full load.
# [WHY] 2026-12-05: a --full gate ran out of 30 min in step 7 (run 20261205-152531, "Terminated").
# [WHY] 2026-12-13: the fast gate ran out of 15 min in step 5j, no step had failed (run 20261213-073643).
GATE_LIMIT=1800; [ "${MODE}" = "--full" ] && GATE_LIMIT=7200
GATE_MODE=--changed; FULL=""
[ "${MODE}" = "--full" ] && { GATE_MODE=--full; FULL=1; }   # FULL: else the gate asks for a reason
MEM_MAX="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
GATE_PID=""
if [ "${MEM_MAX}" = max ] || [ "${MEM_MAX}" -ge 8589934592 ]; then
  echo "[$(date +%H:%M:%S)] memory ${MEM_MAX}: gate runs alongside the export"
  OBELISK_FULL_RUN="${FULL}" timeout "${GATE_LIMIT}" bash "${S}/tools/verify_pedestals.sh" "${GATE_MODE}" > "${RUN}/gate.log" 2>&1 &
  GATE_PID=$!
fi
run_gate() {   # sets GATE_OK, or GATE_NOTE: the failed steps or the reason, and whether the time limit stopped it
  local rc=0
  if [ -n "${GATE_PID}" ]; then wait "${GATE_PID}" || rc=$?; else
    OBELISK_FULL_RUN="${FULL}" timeout "${GATE_LIMIT}" bash "${S}/tools/verify_pedestals.sh" "${GATE_MODE}" > "${RUN}/gate.log" 2>&1 || rc=$?; fi
  GATE_OK=""; GATE_NOTE=""
  [ "${rc}" -eq 0 ] && GATE_OK=1
  [ "${rc}" -eq 0 ] || GATE_NOTE="$(python3 "${RUN}/run_progress.py" --gate-failure "${RUN}")"
  [ "${rc}" -eq 124 ] && GATE_NOTE="stopped at the limit of ${GATE_LIMIT} s; ${GATE_NOTE}"
  return 0
}
fail_publish() {   # a failure before publishing: still report the gate when it runs alongside
  [ -n "${GATE_PID}" ] && { status "RUNNING gate (publishing failed: $1)"; run_gate; }
  finish "FAIL $1" 1
}

# [WHY] Others push to main while a run publishes: the PDF lane, and agents. `git pull --rebase` refuses then, because a
# clone is rarely clean during the export, and it would change files that a render writes or the gate reads. So a clone
# keeps its own line of commits, and what is pushed is made from them without the working tree and the index of the clone
# (complete run of 2026-12-31: MKTD1A and MKTDS came out only at the end). refs/site-run/published is the last commit of
# that line whose changes are on gitlab/main.
on_main() {   # <clone>: prints the commit to push: gitlab/main with the commits that are not yet published on top
  local d="$1" tip commit tree folder change path
  tip="$(git -C "${d}" rev-parse gitlab/main)" || return 1
  folder="$(mktemp -d)" || return 1
  for commit in $(git -C "${d}" rev-list --reverse refs/site-run/published..HEAD); do
    if [ "$(git -C "${d}" rev-parse "${commit}^")" = "${tip}" ]; then tip="${commit}"; continue; fi
    # The changed files are generated ones, so the new version counts (as the merge driver "generated" says).
    rm -f "${folder}/index"
    git -C "${d}" diff-tree -r -z --no-renames "${commit}^" "${commit}" > "${folder}/changes" \
      && while IFS= read -r -d '' change && IFS= read -r -d '' path; do
           change=(${change})   # :mode mode blob blob letter; the old ones come first
           printf '%s %s\t%s\0' "${change[1]}" "${change[3]}" "${path}"
         done < "${folder}/changes" > "${folder}/entries" \
      && GIT_INDEX_FILE="${folder}/index" git -C "${d}" read-tree "${tip}" \
      && GIT_INDEX_FILE="${folder}/index" git -C "${d}" update-index -z --replace --index-info < "${folder}/entries" \
      && tree="$(GIT_INDEX_FILE="${folder}/index" git -C "${d}" write-tree)" \
      || { rm -rf "${folder}"; return 1; }
    [ "${tree}" != "$(git -C "${d}" rev-parse "${tip}^{tree}")" ] || continue
    tip="$(git -C "${d}" log -1 --format=%B "${commit}" | git_ -C "${d}" commit-tree "${tree}" -p "${tip}" -F -)" \
      || { rm -rf "${folder}"; return 1; }
  done
  rm -rf "${folder}"
  echo "${tip}"
}
push_commits() {   # <clone>: pushes every commit that is not yet published, also one whose push failed before
  local d="$1" tip i
  [ -n "$(git -C "${d}" rev-list -n 1 refs/site-run/published..HEAD)" ] || return 0
  for i in 1 2 3 4 5; do
    tip="$(on_main "${d}")" || return 1
    if timeout 120 git -C "${d}" -c advice.pushUpdateRejected=false push -q gitlab "${tip}:refs/heads/main"; then
      git -C "${d}" update-ref refs/site-run/published HEAD
      echo "$(basename "${d}")@$(git -C "${d}" rev-parse --short "${tip}")" >> "${RUN}/committed.txt"
      return 0
    fi
    echo "push ${i} of $(basename "${d}") did not succeed; trying again on the newest main"
    timeout 120 git -c gc.auto=0 -C "${d}" fetch -q gitlab main || return 1   # the next commit takes this one along
  done
  return 1
}
commit_push() {   # <repo> <paths...>
  local d="${T}/$1" lock="${T}/publish-$1.lock"; shift
  # [WHY] The index of the clone is one for all systems, so they publish one after the other.
  (
    flock 9
    git -C "${d}" add -A -- "$@" || exit 1
    git -C "${d}" diff --cached --quiet -- "$@" || git_ -C "${d}" commit -q -m "${MSG}" -- "$@" || exit 1
    push_commits "${d}"
  ) 9> "${lock}"
}
committed() {   # what this run has pushed so far: the last commit of each repository
  [ -s "${RUN}/committed.txt" ] || { printf ' nothing to commit'; return; }
  awk -F@ '{ if (!($1 in last)) order[++n] = $1; last[$1] = $0 } END { for (i = 1; i <= n; i++) printf " %s", last[order[i]] }' \
    "${RUN}/committed.txt"
}
# [WHY] The system pages are published at the site root (ZFCT/, NBGT/, MKTDS/, MKTD1A/,
# MKTD2/, MKTD3/, BASE/, ROCQ/, LEAN3/, LEAN4/, HoTT/, DIHoTT/, AnTT/, HiObTT/, CuAgda/, SimplexTT/, ISABELLE/, Metamath/; tools/publish_pages.py), the data files stay in generated/.
ALL_SYSTEMS="ZFCT NBGT MKTDS MKTD1A MKTD1B MKTD2 MKTD3 BASE ROCQ LEAN3 LEAN4 HoTT DIHoTT AnTT HiObTT CuAgda SimplexTT ISABELLE Metamath"
site_trees() {   # SYSTEM...: sets SITE_TREES, the paths to commit
  # [WHY] (operator, 2026-12-28) The certificate names the last commit that passed the full run until the next one
  # passes; an export without a pass removes the file.
  git -C "${T}/obeliskproofassistant.github.io" checkout -q HEAD -- generated/PEDESTAL_PASS.json 2>/dev/null || true
  SITE_TREES="generated"
  local t
  # The pages glossary/<part>.html and decisions/<part>.html are published outside
  # the system trees; tools/publish_pages.py lists them.
  # [WHY] git add refuses all paths when one does not exist: the glossary page of a new system is written by MKTD1A,
  # the last to be rendered, and until then no system was published.
  # [WHY] MKTD1A and MKTD2 write symbol pages of MKTD3 too (tools/publish_pages.py).
  # shellcheck disable=SC2046
  for t in "$@" MKTD3/symbols $(python3 "${T}/set_theory_prover/tools/publish_pages.py" --shared-paths); do
    if [ -e "${T}/obeliskproofassistant.github.io/${t}" ] \
       || git -C "${T}/obeliskproofassistant.github.io" ls-files --error-unmatch "${t}" >/dev/null 2>&1; then
      SITE_TREES="${SITE_TREES} ${t}"
    fi
  done
}

# [WHY] Each system is committed and pushed as soon as it is rendered (operator, 2026-12-17): nothing waits for the
# others, and a failure or a cancelled run loses only what was not yet rendered. export_site.sh runs this.
publish_system() {   # SYSTEM
  MSG="Regenerate $1 from set_theory_prover ${SHORT} (${SUBJECT})"
  site_trees "$1"
  # shellcheck disable=SC2086
  commit_push obeliskproofassistant.github.io ${SITE_TREES} || return 1
  echo "[$(date +%H:%M:%S)] PUBLISHED $1"
}
export -f publish_system site_trees commit_push push_commits on_main git_
export T RUN SHORT SUBJECT OBELISK_ON_PUBLISHED=publish_system

# [WHY] Publish first: the exporter refuses to run without a pedestal pass for HEAD, which only
# the gate produces. Without one yet, export with the gate bypassed (no PEDESTAL_PASS.json is
# published then) and publish the certificate after the gate passes (below).
# [WHY] A gate running alongside deletes the previous pass when it starts (pedestal_pass.py begin), so
# a pass that is valid here can be gone when the exporter reads it: then the pass is never used.
EXPORT_ENV=""
if [ -n "${GATE_PID}" ] || ! (cd "${S}/program" && python3 ../tools/pedestal_pass.py validate >/dev/null 2>&1); then
  EXPORT_ENV="OBELISK_SKIP_PEDESTAL_GATE=1"
fi
EXPORT_LIMIT=3600; [ "${MODE}" = "--full" ] && EXPORT_LIMIT=7200
status "RUNNING export on ${SHORT}${EXPORT_ENV:+ (pedestal pass after the gate)}"
# [WHY] One export per system (program/<system>/site/export_<SYSTEM>.ML), in parallel
# when the memory allows; the certificate steps around them are in tools/export_site.sh.
# Exit 3: some systems failed and the others are published; they are committed, the failure is reported.
# Exit 4: all systems are published and the check of their links failed; reported like the other checks below.
EXPORT_RC=0
# [WHY] (operator, 2026-12-21) most commits change the pages of one or two systems, so the others are not rendered
# again (tools/render_inputs.py); --full renders all of them.
CHANGED_ONLY=--changed; [ "${MODE}" = "--full" ] && CHANGED_ONLY=
# The gate running alongside: its largest Poly/ML has 3300 MB, and in the cloud it runs three tests of 2000 MB at a time.
[ -n "${GATE_PID}" ] && export OBELISK_MEMORY_RESERVE_MB="$([ "${CLAUDE_CODE_REMOTE:-}" = true ] && echo 6000 || echo 3300)"
env ${EXPORT_ENV} timeout "${EXPORT_LIMIT}" bash "${S}/tools/export_site.sh" --saved-heap ${CHANGED_ONLY} || EXPORT_RC=$?
[[ "${EXPORT_RC}" =~ ^[034]$ ]] || fail_publish "export"
(cd "${S}/program" && timeout 600 poly -q --maxheap 3300 --use site/export_certificates_and_bundles.ML </dev/null) \
  || fail_publish "bundle export"

status "RUNNING checks"
CHECKS=""
flag() { CHECKS="${CHECKS:+${CHECKS}; }$1"; }
[ "${EXPORT_RC}" != 4 ] || flag "notation-links flagged"
[ "${EXPORT_RC}" != 3 ] || flag "export failed for $(sed -n 's/^export_site: FAILED systems: \([^;]*\);.*/\1/p' "${RUN}/log.txt" | tail -1)"
# [WHY] A check stopped by its time limit (status 124) has found nothing, and says so (#8521).
check() {  # check <name> <command...>
  local name="$1" rc=0; shift
  timeout 900 "$@" || rc=$?
  case "${rc}" in 0) ;; 124) flag "${name}: stopped after 900 s, not checked" ;; *) flag "${name} flagged" ;; esac
}
# [WHY] (2026-12-31) The outlines of the libraries link rows of MKTD3 and MKTDS, and the PDF lane makes them again after the pages of
# these systems are published. Checked before that, 25384 links were broken that were whole minutes later. So this is the last step of a
# run, on what both have published: nothing is left out, and what is broken then is broken on the site.
LANE_LIMIT=10800
lane_runs() {   # the runs of the PDF lane that have not ended
  local st run
  for st in $(grep -lE "^(QUEUED|WAITING|RUNNING)" "${RUNS}"/*-pdf/status.txt 2>/dev/null); do
    run="$(dirname "${st}")"
    # as in sweep_dead: a worker needs a moment to start
    if pgrep -f "worker.sh --worker ${run}( |\$)" >/dev/null || [ $(( $(date +%s) - $(stat -c %Y "${st}") )) -lt 60 ]; then
      echo "${run}"
    fi
  done
}
check_links() {
  local site="${T}/obeliskproofassistant.github.io" lanes run end=$((SECONDS + LANE_LIMIT))
  status "RUNNING links: waiting for the PDF lane, whose pages are checked too"
  lanes="$(lane_runs)"
  while [ -n "${lanes}" ]; do
    [ "${SECONDS}" -lt "${end}" ] || { flag "links: the PDF lane did not end in ${LANE_LIMIT} s, its last pages are not checked"; break; }
    sleep 2
    # those that ran when the wait began: a later one belongs to a later site run, which checks its pages
    lanes="$(comm -12 <(sort <<< "${lanes}") <(lane_runs | sort))"
  done
  timeout 120 git -C "${site}" fetch -q gitlab main && reset_to_main "${site}" \
    || { flag "links: the published site could not be fetched, not checked"; return; }
  status "RUNNING links of the published site ($(git -C "${site}" rev-parse --short HEAD))"
  check links python3 "${site}/tools/check_html_links.py"
  [ -z "${FULL}" ] || check_site_tests "${site}"
}
# [WHY] (2026-12-31) No run executed the tests of the website, and five of its files had become old unnoticed. They take 10
# minutes one after the other, so three run at a time. A message can have 100 KB, so the log keeps the beginning of a line.
check_site_tests() {   # SITE
  local folder="${RUN}/site-tests" t
  mkdir -p "${folder}"
  status "RUNNING tests of the website"
  printf '%s\n' "$1"/tests/test_*.py | xargs -P 3 -I '{}' bash -c 't="$(basename "$1" .py)"
    timeout 900 python3 -B -m unittest discover -v -s "$(dirname "$1")" -p "${t}.py" > "$2/${t}.log" 2>&1 && touch "$2/${t}.ok"' _ '{}' "${folder}"
  for t in "$1"/tests/test_*.py; do
    t="$(basename "${t}" .py)"
    [ -f "${folder}/${t}.ok" ] || { flag "website ${t} flagged"; tail -20 "${folder}/${t}.log" | cut -c1-500; }
  done
  python3 "${S}/tools/skipped_tests.py" "${folder}"/*.log | cut -c1-500
}
check references python3 "${S}/tools/check_references.py" --quiet
check statement-sizes python3 "${S}/tools/check_statement_sizes.py" "${T}/obeliskproofassistant.github.io/generated"
# [WHY] It reads the statements that the export has just written to foundations; in the gate, which runs beside the
# export, it read those of the previous commit (#8529).
check latex-identifiers python3 -B -m unittest discover -s "${S}/tests" -p test_generated_latex_identifiers.py
# The pictures of the outlines in the book. If one cannot be taken, the book keeps its last picture.
check book-pictures python3 "${S}/tools/book_pictures.py" "${T}/obeliskproofassistant.github.io" "${T}/foundations/generated/pictures"
OTHER="$(git -C "${S}" status --porcelain)"
[ -n "${OTHER}" ] && echo "${OTHER}" > "${RUN}/other_changes.txt"
# [WHY] Successful tests are not a requirement for generating, committing
# or publishing; they are a source of new tasks. The checks still run and are reported in the
# final status ("checks: ..."), but the generated files are published regardless.

status "RUNNING commit"
MSG="Regenerate site from set_theory_prover ${SHORT} (${SUBJECT})"
site_trees ${ALL_SYSTEMS}
# shellcheck disable=SC2086
commit_push obeliskproofassistant.github.io ${SITE_TREES} || fail_publish "commit/push site"
commit_push foundations generated || fail_publish "commit/push foundations"
commit_push set_theory_prover docs/generated || fail_publish "commit/push set_theory_prover reports"
EXTRA=""
[ -n "${OTHER}" ] && EXTRA=" (other files changed in the clone: other_changes.txt)"
echo "[$(date +%H:%M:%S)] PUBLISHED ${SHORT}:$(committed)"
# [WHY] The PDF of an outline is made from the published page, so the PDF lane starts again now: the lane started
# at launch ran before the page was there. Without fd 7 and 8 it does not keep the locks of this run.
# shellcheck disable=SC2086
bash "${T}/set_theory_prover/tools/publish_pdfs_detached.sh" ${FULL:+--outlines} 7>&- 8>&- | tail -1

status "RUNNING gate (${GATE_MODE}) on ${SHORT}; published:$(committed)"
run_gate
exec 8>&-
NOT_RUN="$(grep -c "^not run: " "${RUN}/gate.log")"
[ "${NOT_RUN}" = 0 ] || EXTRA="${EXTRA} (${NOT_RUN} tests did not run: gate.log)"
# [WHY] (operator, 2026-12-19) the large texts (texts/) are outside the gate and checked completely
# at the full run every two weeks and at a site run more than 6 days after the last check, detached: they neither delay nor fail this run.
[ ! -d "${S}/texts" ] || python3 "${S}/tools/check_texts.py" --detach --if-older 6
# the reports of docs/generated/: at the same runs, detached as well (#8571)
python3 "${S}/tools/write_reports.py" --detach --if-older 6
# [WHY] The certificate certifies the gate that just ran; it is a separate commit because the
# pages were published before the gate.
if [ -n "${GATE_OK}" ] && [ -n "${FULL}" ] && [ "${EXPORT_RC}" != 0 ]; then
  EXTRA="${EXTRA} (the export was flagged; PEDESTAL_PASS.json not published)"
elif [ -n "${GATE_OK}" ] && [ -n "${FULL}" ] && [ -n "${EXPORT_ENV}" ]; then
  KP="${T}/obeliskproofassistant.github.io/generated/PEDESTAL_PASS.json"
  MSG="Pedestal pass certificate for set_theory_prover ${SHORT}"
  if (cd "${S}/program" && python3 ../tools/pedestal_pass.py publish-reports "${KP}"); then
    commit_push obeliskproofassistant.github.io generated/PEDESTAL_PASS.json \
      || EXTRA="${EXTRA} (PEDESTAL_PASS.json not pushed)"
  else
    EXTRA="${EXTRA} (pedestal pass not valid after the gate; PEDESTAL_PASS.json not published)"
  fi
fi
if [ -n "${FULL}" ]; then
  MSG="Costs of the development (set_theory_prover ${SHORT})"
  python3 "${S}/tools/cost_page.py" "${T}/obeliskproofassistant.github.io" \
    && commit_push obeliskproofassistant.github.io costs || EXTRA="${EXTRA} (cost page not published)"
fi
check_links
FINDINGS=""
[ -z "${CHECKS}" ] || FINDINGS=", checks: ${CHECKS}"
[ -n "${GATE_OK}" ] || finish "PUBLISHED ${SHORT}:$(committed)${FINDINGS}, gate FAIL: ${GATE_NOTE}" 1
[ -z "${FINDINGS}" ] || finish "PUBLISHED ${SHORT}:$(committed)${FINDINGS}, gate PASS${EXTRA}" 1
finish "PASS ${SHORT}:$(committed)${EXTRA}" 0
