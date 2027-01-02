#!/usr/bin/env python3
"""The smallest checks that fit the files changed since a commit: GitHub runs them for every pull request
(.github/workflows/changed.yml).

    python3 tools/changed_checks.py BASE [--list]     # --list only names the checks

- always: the checks of the source text that take seconds (QUICK)
- a changed theory file (texts/, program/): that file, with those it uses, and its documented syntax. Files that use it are not checked:
  tools/check_texts.py does that
- a changed test: that test
- a changed file of tools/, of program/obt/ or of a small pedestal: the quick tests that name it, and those of BY_FOLDER

What needs the gate, such as a change of the pedestal or library of MKTD1A, MKTD3 or MKTDS, is named at the end, as is
what did not end in the time. It does not count as a failure, and it is no pass.

[WHY] This does not replace the gate. The gate knows from its memory what a change can affect, a new machine has no such
memory and would run everything; complete runs belong to the full run every two weeks (operator, 2026-12-28).
"""
import argparse
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[1]
MINUTES = 25    # no check starts later, and none runs longer

QUICK = ["test_unicode_in_source", "test_prose_quotation", "test_html_in_source", "test_one_kind_marker",
         "test_mktd_axiom_table", "test_shared_names", "test_primitive_symbols", "test_program_layout", "test_type_sections",
         "test_pedestals_decoupled", "test_library_chapters", "test_how_i_know"]
QUICK_TOOLS = [["check_gate_coverage.py"], ["check_document_paths.py"], ["check_symbol_ctors.py"],
               ["evidence_register.py", "--check"], ["program_inventory.py", "--check"]]
BY_FOLDER = {
    "program/obt/": ["test_obt_type_checker_verdicts", "test_obt_warnings", "test_obt_termination", "test_obt_extract", "test_obt_extract_typed",
                     "test_obt_labels", "test_theory_files", "test_admissible", "test_open_references"],
    "program/base/": ["test_base_pedestal", "test_base_reader", "test_open_references"],
    "program/nbgt/": ["test_nbgt_pedestal", "test_nbgt_reader", "test_open_references"],
}
GATE = ("program/", "tests/sml_slices/", "tests/")    # not covered above: only the gate checks it
# [WHY] It loads the whole pedestal of MKTDS, 5 to 8 minutes: the gate does that where its memory asks for it.
LONG = {"test_mktds_pedestal"}


def changed(base):
    """The files that differ from the commit, without the deleted ones."""
    listed = subprocess.run(["git", "diff", "--name-only", "-z", "--diff-filter=d", base], cwd=REPO, capture_output=True,
                            check=True).stdout
    return sorted(os.fsdecode(name) for name in listed.split(b"\0") if name)


def conflict_markers(files):
    """The places where a marker of an unfinished merge was committed."""
    found = []
    for name in files:
        path = REPO / name
        if path.is_file() and not path.is_symlink():
            for number, line in enumerate(path.read_bytes().split(b"\n"), 1):
                if re.match(rb"(<<<<<<<|>>>>>>>|\|\|\|\|\|\|\|) ", line):    # ======= also underlines titles
                    found.append(f"{name}:{number}")
    return found


def gate_tests():
    """The tests that the gate counts as fast."""
    group, = re.findall(r'^FAST_TESTS="([^"]*)"', (REPO / "tools/verify_pedestals.sh").read_text(encoding="utf-8"), re.MULTILINE)
    return [t for t in group.split() if t not in LONG]


def choose(files, texts):
    """(the theory files, the tests, the files left to the gate) for the changed files; texts: test -> its source."""
    theories, tests, left = [], [], []
    for name in files:
        path = Path(name)
        found = []
        if path.suffix == ".obt":
            theories.append(name)
            if name.startswith("program/obt/std/"):
                tests.append("test_obt")    # what every file of the standard library has to satisfy
            continue
        if path.parent == Path("tests") and path.stem in texts and path.stem not in LONG:
            found = [path.stem]
        elif path.suffix in (".py", ".sh") and path.parts[0] == "tools" or name.startswith("program/obt/"):
            found = [t for t, text in texts.items() if t in FAST and re.search(rf"\b{re.escape(path.stem)}\b", text)]
        for folder, named in BY_FOLDER.items():
            if name.startswith(folder) and path.suffix in (".ML", ".base", ".nbgt"):
                found = found + named
        if not found and name.startswith(GATE) and path.suffix in (".ML", ".py", ".mktds", ".mktd1", ".mktd3", ".nbgt", ".base", ".peg"):
            left.append(name)
        tests += found
    return theories, [t for t in dict.fromkeys(tests) if t not in QUICK], left


FAST = set(gate_tests())


def run(command, seconds):
    """(exit status, output); None for the status if it did not end in the time."""
    # [WHY] No input: poly --use FILE reads commands from it when the file has ended, and would wait.
    with subprocess.Popen(command, cwd=REPO, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
                          start_new_session=True) as process:
        try:
            output, _ = process.communicate(timeout=seconds)
            return process.returncode, output
        except subprocess.TimeoutExpired:
            # [WHY] Poly/ML, started by the check, would live on and keep the pipe open.
            os.killpg(process.pid, signal.SIGKILL)
            return None, process.communicate()[0]


def main():
    parser = argparse.ArgumentParser(description="Run the smallest checks that fit the changed files.")
    parser.add_argument("base")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    texts = {p.stem: p.read_text(encoding="utf-8") for p in sorted((REPO / "tests").glob("test_*.py"))}
    files = changed(args.base)
    theories, tests, left = choose(files, texts)

    python = [sys.executable, "-B"]
    checks = [(f"tools/{t[0]}", [*python, f"tools/{t[0]}", *t[1:]]) for t in QUICK_TOOLS]
    if not (REPO.parent / "foundations/.git").exists():    # it reads the repositories beside this one
        checks = [c for c in checks if c[0] != "tools/check_document_paths.py"]
        left.append("the paths named in the documents (tools/check_document_paths.py needs the other repositories)")
    # [WHY] It reads generated/ of the website. Without that it failed for every pull request that chose it.
    if not (REPO.parent / "obeliskproofassistant.github.io/generated").exists():
        if "test_cakeml_compatibility" in tests:
            tests.remove("test_cakeml_compatibility")
            left.append("tests/test_cakeml_compatibility.py, which needs the website beside this repository")
    # [WHY] One command for all theory files: it checks what they share once.
    if theories:
        checks.append((f"{len(theories)} theory files", [*python, "tools/check_texts.py", *theories]))
        # [WHY] The type checker also accepts forms that the documented syntax does not have.
        checks.append(("the syntax of the theory files", [*python, "tools/peg.py", "docs/reference/syntaxes/grammars/obt.peg", *theories]))
    checks += [(t, [*python, "-m", "unittest", "discover", "-s", "tests", "-p", f"{t}.py"]) for t in QUICK + tests]
    if args.list:
        print("\n".join([name for name, _ in checks] + [f"  {t}" for t in theories] + [f"left to the gate: {n}" for n in left]))
        return 0

    end, failed = time.monotonic() + MINUTES * 60, []
    if markers := conflict_markers(files):
        failed.append("no markers of an unfinished merge")
        print("FAIL  markers of an unfinished merge: " + ", ".join(markers), flush=True)
    for name, command in checks:
        start = time.monotonic()
        status, output = run(command, max(1, end - start))
        if status is None:
            left.append(f"{name}: not finished in the time")
            print(f"----  {name}: not finished", flush=True)
            if "FAIL " not in output:    # a file that was refused before the time was over is a failure
                continue
        good = status == 0
        print(f"{'PASS' if good else 'FAIL'}  {name}: {time.monotonic() - start:.0f} s", flush=True)
        if not good:
            failed.append(name)
        if not good or command[2] == "tools/check_texts.py":
            print("\n".join(f"      {line}" for line in output.splitlines()[-60:]), flush=True)
    summary = [f"{len(checks) + 1} checks, {len(failed)} failed" + "".join(f"\n- FAIL {f}" for f in failed)]
    if left:
        summary.append("Not checked here (tools/verify_pedestals.sh --changed):" + "".join(f"\n- {n}" for n in left))
    print("\n" + "\n\n".join(summary))
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write("\n\n".join(summary) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
