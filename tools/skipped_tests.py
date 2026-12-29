#!/usr/bin/env python3
"""List the tests that skipped themselves, with their reasons.

    skipped_tests.py LOG...      LOG: the output of python3 -m unittest -v

A test skips itself when it lacks a program, and unittest then ends with status 0. One line for each such test:
    not run: test_base_rocq: test_export (test_base_rocq.TestBaseRocq.test_export): Rocq is not installed
Logs of other programs have no line that says how many tests were skipped, and give nothing.
"""
import ast
from pathlib import Path
import re
import sys

NAME = re.compile(r"^ *(\w+ \([\w.]+\))")
REASON = re.compile(r"""\bskipped ('.*'|".*")$""")
TOTAL = re.compile(r"^(?:OK|NO TESTS RAN|FAILED) \(.*\bskipped=(\d+)", re.M)


def skipped(text):
    """["test: reason"]. [WHY] The reason can stand below the name: the first line of a docstring, or what the test
    printed, comes between. The total that unittest prints shows if a reason was not found."""
    total = TOTAL.findall(text)
    if not total:
        return []
    found, name = [], "a test"
    for line in text.splitlines():
        named, reason = NAME.match(line), REASON.search(line)
        name = named.group(1) if named else name
        if reason:
            found.append(f"{name}: {ast.literal_eval(reason.group(1))}")
    missing = sum(map(int, total)) - len(found)
    if missing:
        found.append(f"the log gives {len(found)} reasons for {len(found) + missing} skipped tests")
    return found


def main():
    for log in sorted(map(Path, sys.argv[1:])):
        for line in skipped(log.read_text(encoding="utf-8", errors="replace")):
            print(f"not run: {log.stem}: {line}")


if __name__ == "__main__":
    main()
