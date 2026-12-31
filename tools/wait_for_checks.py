#!/usr/bin/env python3
"""Waits for the checks of a pull request on GitHub and says how they ended: before a merge.

    python3 tools/wait_for_checks.py NUMBER [--minutes 9]    # exit 0: passed; 1: failed; 2: no result

It does not merge. Half of the runs take less than 75 seconds, nine of ten less than about three minutes. A check that takes
longer than --minutes (changes of a pedestal can) ends with 2; ask again later.

[WHY] Of the first 247 merges since the check exists, 170 did not wait for it, and 11 of those merged a failure into `main`
(#340 to #535, December 2026), which other branches then took over. A pull request that conflicts with `main` gets no run: merge
`main` into the branch first.
"""
import argparse
import json
import subprocess
import sys
import time

REPOSITORY = "georgydunaev/set_theory_prover"
CHECK = "changed.yml"
APPEARS = 60    # seconds after which a run that GitHub has not started is not expected any more


def ask(path):
    return json.loads(subprocess.run(["gh", "api", f"repos/{REPOSITORY}/{path}"], capture_output=True, text=True, check=True).stdout)


def verdict(runs):
    """(exit status or None while it runs, what to say) for the runs of one commit, the newest first"""
    if not runs:
        return None, "no run yet"
    run = runs[0]
    if run["status"] != "completed":
        return None, run["status"]
    if run["conclusion"] == "success":
        return 0, "passed"
    return (1 if run["conclusion"] == "failure" else 2), f"{run['conclusion']}: {run['html_url']}"


def failed_lines(run):
    """The names of the failed checks, from the log."""
    jobs = ask(f"actions/runs/{run['id']}/jobs")["jobs"]
    log = subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/jobs/{jobs[0]['id']}/logs"], capture_output=True, text=True, check=False).stdout
    return [line.split(" ", 1)[-1] for line in log.splitlines() if " FAIL " in line]


def main():
    parser = argparse.ArgumentParser(description="Wait for the checks of a pull request.")
    parser.add_argument("number", type=int)
    parser.add_argument("--minutes", type=float, default=9)
    args = parser.parse_args()
    begun = time.monotonic()
    while True:
        # [WHY] Asked again each time: a push in the meantime makes another commit the one that would be merged.
        pull = ask(f"pulls/{args.number}")
        runs = ask(f"actions/workflows/{CHECK}/runs?head_sha={pull['head']['sha']}")["workflow_runs"]
        status, words = verdict(runs)
        waited = time.monotonic() - begun
        if status is None and not runs and waited > APPEARS:
            status, words = 2, "GitHub started no check" + (": the branch conflicts with main, merge main into it" if pull["mergeable"] is False else "")
        if status is None and waited > args.minutes * 60:
            status, words = 2, f"not finished after {args.minutes:g} minutes"
        if status is not None:
            print(f"#{args.number} at {pull['head']['sha'][:8]}: {words}")
            if status == 1:
                print("\n".join(failed_lines(runs[0])))
            return status
        time.sleep(10)


if __name__ == "__main__":
    sys.exit(main())
