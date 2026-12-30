#!/usr/bin/env bash
# set_theory_prover/tools/push_branches_detached.sh -- pushes the local branches of the repositories in the
# background, about every half an hour, so that committed work survives the end of a container.
#
#   bash tools/push_branches_detached.sh             # start (returns at once; a second start changes nothing)
#   bash tools/push_branches_detached.sh DIR...      # start for these repositories only
#   bash tools/push_branches_detached.sh --status    # is it running, and the end of its log
#   bash tools/push_branches_detached.sh --stop
#   bash tools/push_branches_detached.sh --dry-run [DIR...]   # say what would be pushed now, push nothing
#
# Without DIR: this repository and the git repositories next to it.
# Times, all random: the first round after 1 to 5 minutes, a new round 25 to 35 minutes after the start of the last one,
# and 2 to 3 minutes between two pushes, over all repositories together. The order in a round is random too.
#
# Pushed: every local branch with commits that its namesake on `origin` lacks.
# Never pushed: main, master and the default branch of the remote; a branch that was deleted on the remote (merged work
# would come back); a branch without commits of its own; a branch whose remote has commits that it lacks (reported in
# the log, never forced). Uncommitted changes are not pushed: commit first.
#
# It runs as long as the machine does. A cloud container stops its processes soon after a session's turn ends, so start
# it again in each turn that commits; that costs nothing if it still runs.
set -u
STATE="${OBELISK_PUSH_STATE:-${XDG_STATE_HOME:-${HOME}/.local/state}/obelisk-push}"
LOG="${STATE}/log.txt"; PID_FILE="${STATE}/pid"; LAST="${STATE}/last_push"; LOCK="${STATE}/lock"
# Seconds, "least most"; the variables are for trials of this script.
FIRST="${OBELISK_PUSH_FIRST:-60 300}"
ROUND="${OBELISK_PUSH_ROUND:-1500 2100}"
GAP="${OBELISK_PUSH_GAP:-120 180}"
export GIT_TERMINAL_PROMPT=0

say() { echo "[$(date '+%F %T')] $*"; }
between() { shuf -n 1 -i "$1-$2"; }                 # a random number from $1 to $2
running() { ! flock -n "${LOCK}" true; }            # the worker holds the lock as long as it lives

# The repositories, each once: worktrees of one repository share their branches.
repositories() {
  local d common seen=" "
  if [ $# -eq 0 ]; then
    local here; here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
    set -- "${here}" "${here%/*}"/*/
  fi
  for d in "$@"; do
    [ -e "${d}/.git" ] && git -C "${d}" remote get-url origin >/dev/null 2>&1 || continue
    common="$(cd "${d}" && cd "$(git rev-parse --git-common-dir)" && pwd -P)" || continue
    case "${seen}" in *" ${common} "*) continue ;; esac
    seen="${seen}${common} "
    (cd "${d}" && pwd)
  done
}

# Prints "ok" if the branch is to be pushed, nothing if there is nothing to do, else what is wrong.
verdict() {
  local repo="$1" branch="$2" here line there default
  here="$(git -C "${repo}" rev-parse -q --verify "refs/heads/${branch}")" || return 0
  line="$(timeout 120 git -C "${repo}" ls-remote --symref origin HEAD "refs/heads/${branch}" 2>&1)" \
    || { echo "the remote does not answer: $(tail -n 1 <<<"${line}")"; return 0; }
  default="$(sed -n 's|^ref: refs/heads/\(.*\)\tHEAD$|\1|p' <<<"${line}")"
  case "${branch}" in main|master|"${default}") return 0 ;; esac
  there="$(awk -v r="refs/heads/${branch}" '$2 == r {print $1}' <<<"${line}")"
  if [ -n "${there}" ]; then
    [ "${here}" = "${there}" ] && return 0
    git -C "${repo}" merge-base --is-ancestor "${there}" "${here}" 2>/dev/null && { echo ok; return 0; }
    git -C "${repo}" merge-base --is-ancestor "${here}" "${there}" 2>/dev/null && return 0
    echo "the remote has commits that this branch lacks; fetch and merge them"; return 0
  fi
  # Not on the remote. A tracking ref or an upstream says that it was there, so it was deleted.
  git -C "${repo}" rev-parse -q --verify "refs/remotes/origin/${branch}" >/dev/null && return 0
  [ "$(git -C "${repo}" for-each-ref --format='%(upstream:track)' "refs/heads/${branch}")" = "[gone]" ] && return 0
  [ "$(git -C "${repo}" rev-list -n 1 "refs/heads/${branch}" --not --remotes=origin | wc -l)" -gt 0 ] && echo ok
  return 0
}

wait_for_gap() {
  local last=0 left
  [ -s "${LAST}" ] && last="$(cat "${LAST}")"
  # shellcheck disable=SC2086
  left=$(( last + $(between ${GAP}) - $(date +%s) ))
  if [ "${left}" -gt 0 ]; then sleep "${left}"; fi
}

round() {
  local dry="$1" repo branch answer out; shift
  while IFS=$'\t' read -r repo branch; do
    answer="$(verdict "${repo}" "${branch}")"
    [ -n "${answer}" ] || continue
    if [ "${answer}" != ok ]; then say "NOT PUSHED ${repo##*/} ${branch}: ${answer}"; continue; fi
    if [ -n "${dry}" ]; then say "would push ${repo##*/} ${branch}"; continue; fi
    wait_for_gap
    if out="$(timeout 600 git -C "${repo}" push origin "refs/heads/${branch}:refs/heads/${branch}" 2>&1)"; then
      say "pushed ${repo##*/} ${branch} $(git -C "${repo}" rev-parse --short "refs/heads/${branch}")"
    else
      say "FAILED ${repo##*/} ${branch}: $(tail -n 3 <<<"${out}" | tr '\n' ' ')"
    fi
    date +%s > "${LAST}"
  done < <(for repo in "$@"; do
             git -C "${repo}" for-each-ref --format="${repo}%09%(refname:strip=2)" refs/heads
           done | shuf)
}

worker() {
  local next left
  exec 9>"${LOCK}"
  flock -n 9 || exit 0
  echo $$ > "${PID_FILE}"
  say "started for: $*"
  # shellcheck disable=SC2086
  sleep "$(between ${FIRST})"
  while :; do
    # shellcheck disable=SC2086
    next=$(( $(date +%s) + $(between ${ROUND}) ))
    round "" "$@"
    left=$(( next - $(date +%s) ))
    if [ "${left}" -gt 0 ]; then sleep "${left}"; fi
  done
}

main() {
  local mode=start repos
  case "${1:-}" in
    --worker) shift; worker "$@"; exit ;;
    --status|--stop|--dry-run) mode="${1#--}"; shift ;;
    -*) echo "usage: push_branches_detached.sh [--status | --stop | --dry-run] [DIR...]" >&2; exit 2 ;;
  esac
  mkdir -p "${STATE}" || exit 1
  case "${mode}" in
    status)
      if running; then echo "running (process $(cat "${PID_FILE}")), log ${LOG}"; else echo "not running"; fi
      tail -n 15 "${LOG}" 2>/dev/null; exit 0 ;;
    stop)
      # The worker leads its own process group, so its sleep ends with it.
      if running; then kill -- "-$(cat "${PID_FILE}")" && echo "stopped"; else echo "not running"; fi
      exit ;;
  esac
  mapfile -t repos < <(repositories "$@")
  [ "${#repos[@]}" -gt 0 ] || { echo "push_branches_detached: no git repository with a remote origin" >&2; exit 1; }
  if [ "${mode}" = dry-run ]; then round dry "${repos[@]}"; exit 0; fi
  if running; then echo "runs already (process $(cat "${PID_FILE}"))"; exit 0; fi
  setsid nohup bash "${BASH_SOURCE[0]}" --worker "${repos[@]}" >> "${LOG}" 2>&1 < /dev/null &
  echo "started for: ${repos[*]##*/}; log ${LOG}"
}

main "$@"; exit
