#!/usr/bin/env bash
# set_theory_prover/tools/full_run_cloud.sh -- the scheduled full site run on a cloud machine, every two weeks.
#
#   bash tools/full_run_cloud.sh           # start it, or say that it is not due (exit status 4); takes a few minutes
#   bash tools/full_run_cloud.sh --wait    # wait for it, at most 9 minutes: 0 finished, 3 still running, 1 failed
#   bash tools/full_run_cloud.sh --now     # start it also when it is not due: only when the operator asks
#
# The run is tools/regen_site_detached.sh --full: it renders and checks everything and pushes the generated files to the
# main branches. This script prepares for it what the operator's container has: the programs, and a remote "gitlab" in the
# three repositories, which here is GitHub. The schedule itself is a scheduled task of the cloud project, on Sundays.
#
# [WHY] (operator, 2026-12-28) Every two weeks. A schedule cannot say that, so the task starts every Sunday and this
# script stops in the other weeks. A run that failed leaves no DONE, so the next Sunday repeats it.
# [WHY] --wait returns after 9 minutes because a command in a cloud session may run for 10. The machine stops soon after
# the session has ended its turn, so the session waits until the run has finished.
set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
export OBELISK_WS="$(dirname "${REPO}")"
RUNS="${OBELISK_WS}/testing/runs"
SHARED=/mnt/project-files
[ -w "${SHARED}/" ] || SHARED="${REPO}/build"
DONE="${SHARED}/full-run-done"   # touched when a run has published
WORKERS="worker.sh --worker|check_texts.py|write_reports.py"

case "${1:-}" in
  ""|--now) ;;
  --wait)
    for _ in $(seq 53); do pgrep -f "${WORKERS}" >/dev/null || break; sleep 10; done
    if pgrep -f "${WORKERS}" >/dev/null; then echo "still running: $(cat "$(cat "${RUNS}/LATEST")/status.txt")"; exit 3; fi
    bash "${REPO}/tools/regen_site_detached.sh" --status
    head -5 "${OBELISK_WS}"/testing/texts/status.txt "${OBELISK_WS}"/testing/reports/status.txt 2>/dev/null
    grep -qE "^(PASS|PUBLISHED)" "$(cat "${RUNS}/LATEST")/status.txt" || exit 1
    date -Is > "${DONE}"
    exit 0 ;;
  *) sed -n 4,6p "$0" >&2; exit 2 ;;
esac

# 13 days: the same hour two weeks later is not always 14 full days later.
if [ "${1:-}" != --now ] && [ -n "$(find "${DONE}" -mtime -13 2>/dev/null)" ]; then
  echo "not due: the last full run was on $(cat "${DONE}")"; exit 4
fi

# coq: tests/test_base_rocq.py checks the theorems of BASE in Rocq.
PACKAGES=(polyml libpolyml-dev strace gcc coq biber lmodern texlive-latex-extra texlive-fonts-recommended texlive-fonts-extra
          texlive-science texlive-bibtex-extra texlive-plain-generic)
if ! dpkg -s "${PACKAGES[@]}" >/dev/null 2>&1; then
  export DEBIAN_FRONTEND=noninteractive
  { apt-get update -qq && apt-get install -y -qq --no-install-recommends "${PACKAGES[@]}"; } > /tmp/full_run_packages.log 2>&1 \
    || { echo "the programs could not be installed:"; tail -5 /tmp/full_run_packages.log; exit 1; }
fi
# [WHY] The machine has Playwright for Node and its browser; only the Python package of the same version finds that browser.
python3 -c "import reportlab, playwright" 2>/dev/null \
  || pip install -q reportlab "playwright==$(node -p "require('playwright/package.json').version")" >> /tmp/full_run_packages.log 2>&1 \
  || { echo "the Python packages could not be installed:"; tail -5 /tmp/full_run_packages.log; exit 1; }
# No package has CakeML. Without it the run goes on: the gate names the tests that did not run, and --wait prints their names.
bash "${REPO}/tools/install_cakeml.sh" >> /tmp/full_run_packages.log 2>&1 || echo "CakeML was not installed: see /tmp/full_run_packages.log"
for r in set_theory_prover foundations obeliskproofassistant.github.io; do
  url="$(git -C "${OBELISK_WS}/${r}" remote get-url origin)" || { echo "no repository ${OBELISK_WS}/${r}"; exit 1; }
  git -C "${OBELISK_WS}/${r}" remote get-url gitlab >/dev/null 2>&1 || git -C "${OBELISK_WS}/${r}" remote add gitlab "${url}"
done
bash "${REPO}/tools/regen_site_detached.sh" --full
