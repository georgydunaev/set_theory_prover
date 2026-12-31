#!/usr/bin/env python3
"""The formalised texts (texts/<TEXT>/*.obt): checked here, by neither the pedestal gate nor the site generation.

  python3 tools/check_texts.py [TEXT ...]        # the files that changed, or that use a changed file
  python3 tools/check_texts.py FILE.obt ...      # these files, with those they use
  python3 tools/check_texts.py --all             # every file, whatever was checked before
  python3 tools/check_texts.py --detach [--if-older DAYS]
      # --all on the committed state, in the background; with DAYS only if the last complete
      # check began longer ago. tools/regen_site_detached.sh starts it so after its gate.

Detached results: testing/texts/{status.txt,report.txt,log.txt}.

[WHY] (operator, 2026-12-19) Large texts must not slow down work on the infrastructure: they are checked
completely with the full run every two weeks (operator, 2026-12-28), not at every build. The files are checked one after another in one process, and the file at
which it stops gets a process of its own. The limits hold for each process. The detached check runs at low priority and
holds testing/poly.lock for one process only, so a site run waits for SECONDS at most. A check by hand takes no lock, as
./obelisk compile takes none: it would wait for a whole site run. A file
over the limits is reported and not tried again: split it, or find what computes too long.
"""
import argparse
import contextlib
import fcntl
import os
import shutil
import subprocess
import sys
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import theory_files, theory_names  # noqa: E402
from tools.theory_check import check_together, obt_verdicts, unchecked  # noqa: E402
from tools.workspace_paths import run_workspace  # noqa: E402

SECONDS, HEAP_MB = 300, 1500
os.environ["OBELISK_WS"] = run_workspace()    # the detached check runs in a snapshot, which has no clones beside it
TESTING = os.path.join(os.environ["OBELISK_WS"], "testing")
LANE = os.path.join(TESTING, "texts")


@contextlib.contextmanager
def lock(path):
    with open(path, "a", encoding="utf-8") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def text_files(texts):
    root = os.path.join(REPO, "texts")
    names = texts or sorted(d for d in os.listdir(root) if os.path.isdir(os.path.join(root, d)))
    for name in names:
        if name.endswith(".obt"):
            yield os.path.join(REPO, name)
            continue
        folder = os.path.join(root, name)
        if not os.path.isdir(folder):
            sys.exit(f"check_texts: no such text: {name}")
        for directory, below, files in os.walk(folder):
            below.sort()
            yield from (os.path.join(directory, f) for f in sorted(files) if f.endswith(".obt"))


def check(texts, fresh, lane):
    """(the lines of the report, the number of files that failed)"""
    files, paths, rows, failures = theory_files.Files(stored=not fresh), list(text_files(texts)), [], 0

    def turn():
        return lock(os.path.join(TESTING, "poly.lock")) if lane else contextlib.nullcontext()
    together = {}
    for path in paths:
        with contextlib.suppress(theory_files.UseError):    # reported below
            together.update(dict.fromkeys(unchecked(files, path, fresh)))
    together = list(together)
    while len(together) > 1:
        with turn():
            together = check_together(files, together, SECONDS, HEAP_MB, stored=not fresh)
    for path in paths:
        shown = os.path.relpath(path, REPO)
        with turn():
            blocks = obt_verdicts(path, timeout=SECONDS, heap=HEAP_MB, fresh=fresh, files=files, recheck=False)
        if blocks is None:
            problems = [f"the check did not end within {SECONDS} s and {HEAP_MB} MB"]
        else:
            problems = [f"{b['block']}: {b['problem']}" for b in blocks if b["problem"]]
        proved = [b["block"] for b in blocks or [] if b["kind"] == "theorem" and not b["problem"]]
        axioms = [b["block"] for b in blocks or [] if b["kind"] == "rule" and b["part"] == "Axiom" and not b["problem"]]
        real = os.path.realpath(path)
        constants = theory_files.assumed_constants(files.texts[real]) if blocks and not problems else []
        spent = f"{files.seconds[real]:.1f} s" if real in files.checked else "not changed"
        rows.append(f"{'FAIL' if problems else 'PASS'} {shown}: {len(proved)} theorems, "
                    f"{len(axioms)} axioms{' (' + ', '.join(axioms) + ')' if axioms else ''}"
                    f"{', assumed constants: ' + ', '.join(constants) if constants else ''}; {spent}")
        rows += [f"     {p}" for p in problems]
        failures += bool(problems)
        print(rows[-1 - len(problems)], flush=True)
        for p in problems:
            print(f"     {p}", flush=True)
    return rows, failures


def detach(days):
    started = os.path.join(LANE, "complete_check_started")
    if days is not None and os.path.exists(started) and time.time() - os.path.getmtime(started) < days * 86400:
        print(f"texts: the last complete check began less than {days} days ago")
        return
    os.makedirs(LANE, exist_ok=True)
    with open(os.path.join(LANE, "log.txt"), "w", encoding="utf-8") as log:
        subprocess.Popen([sys.executable, os.path.abspath(__file__), "--worker"], stdin=subprocess.DEVNULL,
                         stdout=log, stderr=log, start_new_session=True, cwd=REPO)
    print(f"texts: complete check started; {LANE}/status.txt")


def status(line):
    with open(os.path.join(LANE, "status.txt"), "w", encoding="utf-8") as f:
        f.write(line + "\n")


def worker():
    """Check a snapshot of HEAD: the checkout may change or be reset meanwhile."""
    os.nice(19)
    with lock(os.path.join(LANE, "lock")):
        with open(os.path.join(LANE, "complete_check_started"), "w", encoding="utf-8"):
            pass
        snapshot = os.path.join(LANE, "snapshot")
        shutil.rmtree(snapshot, ignore_errors=True)
        os.makedirs(snapshot)
        commit = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
        archive = subprocess.run(["git", "-C", REPO, "archive", commit, "tools", "program", "texts"],
                                 capture_output=True, check=True).stdout
        subprocess.run(["tar", "-x", "-C", snapshot], input=archive, check=True)
        status(f"RUNNING {commit[:8]}")
        result = subprocess.run([sys.executable, "-B", os.path.join(snapshot, "tools", "check_texts.py"), "--all", "--lane"],
                                capture_output=True, text=True, check=False)
        with open(os.path.join(LANE, "report.txt"), "w", encoding="utf-8") as f:
            f.write(f"GENERATED by tools/check_texts.py --detach at commit {commit}\n{result.stdout}")
        print(result.stderr)
        last = (result.stdout.strip().splitlines() or ["no output"])[-1]
        status(f"{'PASS' if result.returncode == 0 else 'FAIL'} {commit[:8]}: {last}")
        shutil.rmtree(snapshot)


def main():
    parser = argparse.ArgumentParser(description="Check the formalised texts.")
    parser.add_argument("texts", nargs="*", metavar="TEXT")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--detach", action="store_true")
    parser.add_argument("--if-older", type=float, metavar="DAYS")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--lane", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        return worker()
    if args.detach:
        return detach(args.if_older)
    rows, failures = check(args.texts, args.all, args.lane)
    # [WHY] Only for files given by name: hundreds of names occur in two texts that nobody wants to use together.
    errors, notes = theory_names.report([os.path.join(REPO, t) for t in args.texts if t.endswith(".obt")])
    print("".join(f"FAIL {e}\n" for e in errors) + "".join(f"note: {n}\n" for n in notes), end="")
    failures += len(errors)
    print(f"{sum(not r.startswith(' ') for r in rows)} files, {failures} failed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
