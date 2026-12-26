#!/usr/bin/env python3
"""The slow steps of tools/verify_pedestals.sh run again only when a file they read has changed.

    step_memory.py current STEP                  exit 0 when every file of the last PASS is as it was
    step_memory.py record  STEP READS [PATH...]  after a PASS: the files of the list READS that lie in the repository
                                                 (program/site/record_reads.ML writes it) and the tracked files of
                                                 each PATH, with their content; the gate script itself is always one
    step_memory.py forget  STEP                  before a run, so a FAIL is never remembered as a PASS

The memory is build/gate-steps/<STEP>.json; without it the step runs. `verify_pedestals.sh --full` runs every step.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

REPO = Path(__file__).resolve().parents[1]
ALWAYS = ("tools/verify_pedestals.sh", "tools/step_memory.py")


def content(name):
    path = REPO / name
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else "missing"


def tracked(paths):
    # with the untracked files that git does not ignore: a new file counts before it is committed
    names = subprocess.check_output(["git", "-C", str(REPO), "ls-files", "-z", "--cached", "--others",
                                     "--exclude-standard", "--", *paths])
    return [n for n in names.decode().split("\0") if n]


def main():
    command, step, *args = sys.argv[1:]
    memory = REPO / "build/gate-steps" / f"{step}.json"
    if command == "current":
        try:
            known = json.loads(memory.read_text())
        except (OSError, ValueError):
            return 1
        names = set(known["files"]) | set(tracked(known["paths"]) if known["paths"] else [])
        return 0 if {n: content(n) for n in names} == known["files"] else 1
    if command == "forget":
        memory.unlink(missing_ok=True)
        return 0
    if command == "record":
        reads, *paths = args
        lines = Path(reads).read_text().splitlines() if Path(reads).is_file() else []
        inside = [Path(p).resolve() for p in lines if not p.startswith("SYSTEM ")]
        names = {str(p.relative_to(REPO)) for p in inside if p.is_relative_to(REPO)}
        names |= set(tracked(paths)) if paths else set()
        if not names:
            print(f"step_memory: {step} recorded no file, so it runs every time", file=sys.stderr)
            return 1
        memory.parent.mkdir(parents=True, exist_ok=True)
        files = {n: content(n) for n in sorted(names | set(ALWAYS))}
        memory.write_text(json.dumps({"files": files, "paths": paths}, indent=1) + "\n")
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
