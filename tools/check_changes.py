#!/usr/bin/env python3
"""./obelisk check, without a file: the checks that the changes since main need. It chooses, and calls the tools that exist.

    ./obelisk check [--list] [--base COMMIT]      # --list only says what would run

The changes are those since this branch left COMMIT (origin/main), committed or not.

- always: tools/changed_checks.py
- a changed prover or library: also tools/verify_pedestals.sh --changed, if the gate has a memory on this machine
  (tools/step_memory.py); without one it would run everything, so then the tests of the changed parts:
  tools/libraries.py for the libraries of MKTD1A and MKTDS, and tests/sml_slices/ and tests of the prover

Exit status: 0 all passed, 1 a check failed, 2 nothing ran, 3 all that ran passed, but something was not checked. It says what.

[WHY] The rule for a prover or library was agreed between the two projects on 2026-12-30 (issue #291). It is applied here,
so that nobody has to know it. The tools stay separate (operator, 2026-12-30).
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools import changed_checks, step_memory, theory_files  # noqa: E402

SOURCES = {".ML", ".mktd1", ".mktd2", ".mktd3", ".mktds", ".nbgt", ".base"}
# folder of program/ -> the parts of a test's text that say that it loads this prover
PROVERS = {"mktd1": "mktd1/", "mktd2": "mktd[23]/", "mktd3": "mktd3/", "bridge": "bridge/", "mktds": None, "nbgt": None, "base": None,
           "obt": None, "shared": "shared/libs/|mktd[13]/"}
TESTS = {"mktds": ["test_mktds_pedestal"], "shared": ["test_mktds_pedestal", "test_nbgt_pedestal", "test_base_pedestal"]}
# [WHY] These folders of a prover make pages or programs; their own tests are in tools/changed_checks.py or the gate.
NO_PROVER = ("site", "examples", "checkers", "categories", "programs", "html")
PYTHON = [sys.executable, "-B"]


def git(*arguments):
    return subprocess.run(["git", *arguments], cwd=REPO, capture_output=True, text=True)


def provers(files):
    """The changed provers, by their folder of program/. A deleted file counts too."""
    found = []
    for name in files:
        parts = Path(name).parts
        if len(parts) > 2 and parts[0] == "program" and parts[1] in PROVERS and Path(name).suffix in SOURCES and parts[2] not in NO_PROVER:
            found.append(parts[1])
    return sorted(set(found))


def gate_remembers():
    return any(step_memory.memory().glob("*.json"))


def slices(changed):
    """The files of tests/sml_slices/ that load a changed prover, and those that only the gate can start."""
    wanted = [PROVERS[p] for p in changed if PROVERS[p]]
    mine, gate_only = [], []
    for path in sorted((REPO / "tests/sml_slices").glob("*.ML")) if wanted else []:
        text = path.read_text(encoding="utf-8")
        if not re.search(r'"[^"\n]*(?:mktd1|mktd3)/', text):    # it loads no prover itself
            gate_only += [f"tests/sml_slices/{path.name}"] if {"mktd1", "shared"} & set(changed) else []    # all of MKTD1A
        elif re.search("|".join(wanted), text):
            mine.append(path)
    return mine, gate_only


def run_slice(path):
    """As run_slice of tools/verify_pedestals.sh: a slice prints how many of its tests passed."""
    status, output = changed_checks.run(["poly", "-q", "--maxheap", "2000", "--use", str(path.relative_to(REPO))], 300)
    name = "_".join(path.stem.split("_")[:2])
    counts = re.search(rf"^{name}: (\d+)/(\d+) passed", output, re.MULTILINE)
    good = status == 0 and (counts and counts[1] == counts[2] or re.search(rf"^{name}: OK", output, re.MULTILINE))
    print(f"{'PASS' if good else 'FAIL'}  {path.stem}", flush=True)
    if not good:
        print("\n".join(f"      {line}" for line in output.splitlines()[-15:]))
    return bool(good)


class FilesOf(theory_files.Files):
    """Theory files as they were at a commit."""

    def __init__(self, commit):
        super().__init__()
        self.commit = commit

    def read(self, path):
        shown = git("show", f"{self.commit}:{os.path.relpath(path, REPO)}")
        if shown.returncode:
            raise OSError(2, f"not in {self.commit}")
        return shown.stdout


def seen_change(path, now, before):
    """Whether a file that uses the theory file `path` sees a change in it: more than a proof or a comment.
    [WHY] Its signs are compared too, because the file that opens a notation writes them out. A file that cannot be read counts as changed."""
    def seen(files):
        return files.closure(path), files.seen_by_users(path), files.plain_notations(path)
    try:
        return seen(now) != seen(before)
    except theory_files.UseError:
        return True


def users(files, base="HEAD"):
    """The theory files of texts/ that must be checked again because they use a changed one, directly or not, and have not changed themselves.
    A file in which only proofs and comments are new since the commit `base` makes none be checked again."""
    changed = {str(REPO / f) for f in files if f.endswith(".obt")}
    now, before, uses = theory_files.Files(), FilesOf(base), {}
    seen = {path for path in changed if seen_change(path, now, before)}
    # [WHY] theory_files.Files.closure would also write out the local notation of every file, which takes minutes.
    for path in (REPO / "texts").rglob("*.obt") if changed else []:
        try:
            named, _ = theory_files.split(path.read_text(encoding="utf-8"), str(path))
        except theory_files.UseError:    # its own check says so
            continue
        uses[str(path)] = {os.path.normpath(path.parent / name) for name in named}
    found, size = set(seen), 0
    while len(found) > size:
        size = len(found)
        found |= {path for path, used in uses.items() if used & found}
    return sorted(found - changed)


def main(arguments=None):
    parser = argparse.ArgumentParser(prog="obelisk check", description="Run the checks that the changes since main need.")
    parser.add_argument("--list", action="store_true", help="only say what would run")
    parser.add_argument("--base", default="origin/main", help="the commit or branch to compare with (origin/main)")
    args = parser.parse_args(arguments)
    base = git("merge-base", args.base, "HEAD").stdout.strip()
    if not base:
        print(f"There is no common commit with {args.base}. Run git fetch origin main, or name another with --base.", file=sys.stderr)
        return 2
    files = [f for f in git("diff", "--name-only", "-z", base).stdout.split("\0") if f]
    unseen = [f for f in git("ls-files", "-z", "--others", "--exclude-standard").stdout.split("\0") if f]
    if not files:
        print(f"Nothing has changed since {args.base}." + "".join(f"\n  git does not know {f}" for f in unseen))
        return 3 if unseen else 0
    if not args.list and not shutil.which("poly"):
        print("The checks did not run: Poly/ML is missing (apt-get install -y polyml libpolyml-dev strace).", file=sys.stderr)
        return 2

    present = [f for f in files if (REPO / f).is_file()]
    texts = {p.stem: p.read_text(encoding="utf-8") for p in (REPO / "tests").glob("test_*.py")}
    left = changed_checks.choose(present, texts)[2]
    missing = [f"{f}: git does not know it (git add)" for f in unseen]
    changed, commands, mine = provers(files), [], []
    commands.append([*PYTHON, "tools/changed_checks.py", base])
    if changed and gate_remembers() and shutil.which("strace"):
        commands.append(["bash", "tools/verify_pedestals.sh", "--changed"])
        left = []
    elif changed:
        commands += [[*PYTHON, "tools/libraries.py", "check", system] for system in ("mktd1", "mktds") if {system, "shared"} & set(changed)]
        commands += [[*PYTHON, "-m", "unittest", "discover", "-s", "tests", "-p", f"{t}.py"] for t in dict.fromkeys(t for p in changed for t in TESTS.get(p, []))]
        mine, gate_only = slices(changed)
        missing += ["the steps of the gate, which has no memory on this machine: bash tools/verify_pedestals.sh --changed", *gate_only]
    covered = [f"program/{p}/" for p in changed]
    missing += [f"{f}: only the gate checks it" for f in left if not f.startswith(tuple(covered))]
    using = users(present, base)
    if using:
        missing.append(f"{len(using)} theory files that use the changed ones: python3 tools/check_texts.py FILE...")

    print(f"{len(files)} files changed since {args.base}; provers and libraries among them: {', '.join(changed) or 'none'}")
    print("\n".join(["Checks:"] + [f"  {' '.join(c).replace(sys.executable + ' -B', 'python3')}" for c in commands] + [f"  {p.stem}" for p in mine]), flush=True)
    failed = []
    if not args.list:
        for command in commands:
            print(flush=True)
            if subprocess.run(command, cwd=REPO).returncode:
                failed.append(" ".join(command[2:] if command[0] == sys.executable else command))
        failed += [p.stem for p in mine if not run_slice(p)]
        print("\nFAILED: " + ", ".join(failed) if failed else "\nEverything that ran passed.")
    if missing:
        print("Not checked:" + "".join(f"\n  {m}" for m in missing))
    return 0 if args.list else 1 if failed else 3 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
