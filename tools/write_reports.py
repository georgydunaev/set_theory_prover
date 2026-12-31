#!/usr/bin/env python3
"""Write the reports of docs/generated/ (#8571).

  python3 tools/write_reports.py                          # in this checkout
  python3 tools/write_reports.py --detach [--if-older DAYS]
      # on gitlab/main, in the background, and push the changed reports; with DAYS only if the last run
      # began longer ago. tools/regen_site_detached.sh starts it so after its gate.

Detached results: testing/reports/{status.txt,log.txt}.

[WHY] A report that is written only when somebody remembers its command describes an old library, and those that
the pedestal gate writes come after the commit of the site run. The detached
run works in its own worktree, because the clone of the site run may be reset meanwhile; it runs at low priority
and holds testing/poly.lock for one command only. A command that fails leaves its report as it was, and the
status names it.
"""
import argparse
import contextlib
import fcntl
import os
import subprocess
import sys
import time
from workspace_paths import run_workspace

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TESTING = os.path.join(run_workspace(), "testing")
LANE = os.path.join(TESTING, "reports")
SECONDS = 1800
# in this order: the repetitions of the theory file read what --theories writes
COMMANDS = [["python3", "tools/mktd3_library_to_obt.py", "--theories"],
            ["python3", "tools/mktd3_library_to_obt.py"],
            ["python3", "tools/mktd3_library_to_obt.py", "--nbg"],
            ["python3", "tools/repetitions.py"],
            ["python3", "tools/repetitions.py", "--nbg"],
            ["python3", "tools/repetitions.py", "--sources"],
            ["python3", "tools/repetitions.py", "--mktd1"],
            ["poly", "-q", "--error-exit", "--maxheap", "1500", "--use", "tools/mktd2_strict_report.ML"],
            ["poly", "-q", "--error-exit", "--maxheap", "1500", "--use", "tools/mktd3_axiom_footprint.ML"],
            ["python3", "tools/unused_names.py", "--mktd1a"],
            ["python3", "tools/evidence_register.py"],
            ["python3", "tools/mktd1_source_sizes.py"],
            ["python3", "tools/program_inventory.py"]]


@contextlib.contextmanager
def lock(path):
    with open(path, "a", encoding="utf-8") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def write(repo, lane):
    """Run every command in repo; the commands that failed."""
    failed = []
    environment = {**os.environ, "OBELISK_POLY_LOCK_HELD": "1"} if lane else None
    for command in COMMANDS:
        shown = " ".join(command)
        with lock(os.path.join(TESTING, "poly.lock")) if lane else contextlib.nullcontext():
            start = time.monotonic()
            try:
                result = subprocess.run(command, cwd=repo, env=environment, stdin=subprocess.DEVNULL, capture_output=True,
                                        text=True, timeout=SECONDS, check=False)
                problem = "" if result.returncode == 0 else (result.stdout + result.stderr)[-1500:]
            except subprocess.TimeoutExpired:
                problem = f"stopped after {SECONDS} s"
        print(f"{'FAIL' if problem else 'done'} {shown}; {time.monotonic() - start:.0f} s", flush=True)
        if problem:
            print(problem, flush=True)
            if lane:
                git(repo, "checkout", "-q", "--", "docs/generated")
            failed.append(shown)
        elif lane:
            git(repo, "add", "-A", "--", "docs/generated")     # what a later command that fails cannot undo
    return failed


def git(repo, *arguments):
    return subprocess.run(["git", "-c", "commit.gpgsign=false", "-C", repo, *arguments], capture_output=True, text=True,
                          check=True, timeout=300).stdout.strip()


def status(line):
    with open(os.path.join(LANE, "status.txt"), "w", encoding="utf-8") as f:
        f.write(line + "\n")


def push(tree, base):
    """Commit and push the changed reports: what became of them."""
    if not git(tree, "diff", "--cached", "--name-only"):
        return "no report changed"
    git(tree, "commit", "-q", "-m", f"Generated reports of {base} (tools/write_reports.py)")
    for attempt in range(3):
        try:
            git(tree, "push", "-q", "gitlab", "HEAD:main")
            return f"pushed {git(tree, 'rev-parse', '--short', 'HEAD')}"
        except subprocess.CalledProcessError:
            if attempt == 2:
                raise
            # [WHY] theirs: in a rebase that is our commit. A report that somebody pushed meanwhile is replaced, not merged.
            git(tree, "pull", "-q", "--rebase", "-X", "theirs", "gitlab", "main")
            if git(tree, "rev-parse", "HEAD") == git(tree, "rev-parse", "gitlab/main"):
                return "the site run has pushed the same reports"
    return ""


def worker():
    os.nice(19)
    with lock(os.path.join(LANE, "lock")):
        with open(os.path.join(LANE, "started"), "w", encoding="utf-8"):
            pass
        tree = os.path.join(LANE, "set_theory_prover")
        try:
            git(REPO, "fetch", "-q", "gitlab", "main")
            if os.path.exists(tree):
                git(REPO, "worktree", "remove", "--force", tree)
            git(REPO, "worktree", "add", "-q", "--detach", tree, "gitlab/main")
            base = git(tree, "rev-parse", "--short=8", "HEAD")
            status(f"RUNNING {base}")
            failed = write(tree, True)
            done = push(tree, base)
            git(REPO, "worktree", "remove", "--force", tree)
        except subprocess.CalledProcessError as e:
            print(e, e.stderr, flush=True)
            status(f"FAIL {' '.join(e.cmd[5:])}: see log.txt")
            return
        status(f"{'FAIL' if failed else 'PASS'} {base}: {done}{'; failed: ' + ', '.join(failed) if failed else ''}")


def detach(days):
    started = os.path.join(LANE, "started")
    if days is not None and os.path.exists(started) and time.time() - os.path.getmtime(started) < days * 86400:
        print(f"reports: the last run began less than {days} days ago")
        return
    os.makedirs(LANE, exist_ok=True)
    with open(os.path.join(LANE, "log.txt"), "w", encoding="utf-8") as log:
        subprocess.Popen([sys.executable, os.path.abspath(__file__), "--worker"], stdin=subprocess.DEVNULL,
                         stdout=log, stderr=log, start_new_session=True, cwd=REPO)
    print(f"reports: started; {LANE}/status.txt")


def main():
    parser = argparse.ArgumentParser(description="Write the reports of docs/generated/.")
    parser.add_argument("--detach", action="store_true")
    parser.add_argument("--if-older", type=float, metavar="DAYS")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        return worker()
    if args.detach:
        return detach(args.if_older)
    return 1 if write(REPO, False) else 0


if __name__ == "__main__":
    sys.exit(main())
