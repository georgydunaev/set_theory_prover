#!/usr/bin/env bash
#
# run_afterwards.sh — to be run by the project owner when convenient.
#
# What it does (read-only unless GitLab is reachable):
#   1) Confirms we are on branch bot0001 (the worker's branch; main is
#      NEVER touched).
#   2) Checks whether the local GitLab (http://host.docker.internal:8929)
#      is reachable via /app/gitlab-cli status.
#   3) IF reachable: redirects a push remote to GitLab and pushes ONLY the
#      bot0001 branch (no force, no main). Also offers to create the
#      set_theory_prover project via gitlab-cli if it does not exist yet.
#   4) IF unreachable: reports that GitLab is still down and lists what is
#      committed on bot0001 so you can push manually later.
#
# Safety rules (never violated by this script):
#   - Never force-push (--force / --force-with-lease).
#   - Never touch or push the `main` branch.
#   - Never overwrite anything on GitLab that already exists.
#   - Nothing is pushed unless GitLab answers HTTP 200 on /health.
#
# Environment:
#   GITLAB_URL   base URL of local GitLab (default http://host.docker.internal:8929)
#   GITLAB_TOKEN personal access token for GitLab API/push
#                (default glpat-aibotssecrettoken123 from GITLAB.md)
#
set -u

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
GITLAB_URL="${GITLAB_URL:-http://host.docker.internal:8929}"
GITLAB_TOKEN="${GITLAB_TOKEN:-glpat-aibotssecrettoken123}"
GITLAB_REMOTE="${GITLAB_REMOTE:-gitlab}"
BRANCH="bot0001"
PROJECT_PATH="bot0001/personal"

cd "$REPO_DIR" || { echo "ERROR: cannot cd to $REPO_DIR"; exit 1; }

echo "================================================================"
echo " run_afterwards.sh  (repo: $REPO_DIR)"
echo "================================================================"
echo "Current branch: $(git branch --show-current)"
echo "GitLab URL:     $GITLAB_URL"
echo

# 1) Sanity: we must be on bot0001.
if [ "$(git branch --show-current)" != "$BRANCH" ]; then
    echo "WARNING: not on branch '$BRANCH' (currently '$(git branch --show-current)')."
    echo "         Switch to '$BRANCH' before pushing. Aborting push step."
    PUSHABLE=0
else
    PUSHABLE=1
fi

# 2) Is GitLab reachable?
echo "--- GitLab connectivity check ---"
if GITLAB_URL="$GITLAB_URL" GITLAB_TOKEN="$GITLAB_TOKEN" /app/gitlab-cli status >/dev/null 2>&1; then
    echo "[OK] GitLab is reachable."
    GITLAB_UP=1
else
    echo "[INFO] GitLab is NOT reachable at $GITLAB_URL."
    GITLAB_UP=0
fi

# 3) If reachable: setup remote + create project + push bot0001 only.
if [ "$GITLAB_UP" = "1" ] && [ "$PUSHABLE" = "1" ]; then
    echo "--- Setting up GitLab remote '$GITLAB_REMOTE' ---"
    export GITLAB_URL GITLAB_TOKEN
    if /app/git-local-gitlab.sh setup --url "$GITLAB_URL" --remote "$GITLAB_REMOTE" --path "$PROJECT_PATH"; then
        echo "--- Creating project '$PROJECT_PATH' on GitLab (if missing) ---"
        /app/gitlab-cli project create "$PROJECT_PATH" --namespace bot0001 2>/dev/null || \
            echo "    (project may already exist — that is fine)"
        echo "--- Pushing branch '$BRANCH' to GitLab remote '$GITLAB_REMOTE' ---"
        /app/git-local-gitlab.sh push "$BRANCH" --remote "$GITLAB_REMOTE"
        echo "--- Done. Branch '$BRANCH' is on GitLab. main was NOT touched. ---"
    else
        echo "    remote setup skipped; nothing pushed."
    fi
elif [ "$GITLAB_UP" = "0" ]; then
    echo "--- GitLab still down. Nothing pushed. ---"
    echo "    Re-run this script later; or push manually when GitLab is back:"
    echo "      cd $REPO_DIR"
    echo "      git checkout $BRANCH"
    echo "      export GITLAB_TOKEN=..."
    echo "      /app/git-local-gitlab.sh setup --url $GITLAB_URL --remote $GITLAB_REMOTE --path $PROJECT_PATH"
    echo "      /app/git-local-gitlab.sh push $BRANCH --remote $GITLAB_REMOTE"
fi

# 4) Summary of what is sitting on bot0001 waiting to be shipped.
echo
echo "--- Commits on $BRANCH not yet on main ---"
git log --oneline main..HEAD 2>/dev/null || echo "    (none or main not present locally)"
echo
echo "--- New ticket/bug files added this session ---"
ls -1 settickets/ uncertain_bugs/ 2>/dev/null || echo "    (none found)"
echo
echo "run_afterwards.sh finished."
