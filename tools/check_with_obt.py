#!/usr/bin/env python3
"""The verdicts of the self-hosted type checker (program/obt/obt_type_checker.obt) on theory files that use others, compared with
those of the Standard ML one.

  ./obelisk compile program/obt/programs/check_after.obt -o PROGRAM
  python3 tools/check_with_obt.py PROGRAM FILE.obt ...

The program gets the used files without their proofs and without the theorems that the file does not need, the byte 28 and the file. What it does not do and what is outside of the
self-hosted part: following `use` lines and writing out notation (tools/theory_files.py), and completing the arguments that proofs
leave out (program/obt/obt_fill.ML). A mistake there can make it refuse a proof or check another statement than the reader sees; the
Standard ML checker depends on the first two in the same way."""
import argparse
import os
import subprocess
import sys
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import theory_arguments, theory_files  # noqa: E402
from tools.theory_check import obt_verdicts  # noqa: E402

SEPARATOR = "\x1c"


def lines(verdicts):
    """The verdicts as program/obt/programs/verdict_lines.obt writes them."""
    return [f"{v['block']}|{v['part']}|{v['kind']}|{v['problem'] or '-'}" for v in verdicts]


def given(files, path):
    """What the program reads for the file."""
    own = files.closure(os.path.abspath(path))[-1]
    return "\n".join(files.given(own)) + SEPARATOR + theory_arguments.completed(files, own)[0]


def printed(program, text, timeout=110):
    result = subprocess.run([program], input=text.encode(), capture_output=True, timeout=timeout, check=True)
    return result.stdout.decode().splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("program")
    parser.add_argument("files", nargs="+")
    options = parser.parse_args()
    files, different = theory_files.Files(), 0
    for path in options.files:
        text = given(files, path)
        start = time.time()
        try:
            ours = printed(os.path.abspath(options.program), text)
        except subprocess.TimeoutExpired:
            ours = ["no answer in 110 s"]
        seconds, expected = time.time() - start, lines(obt_verdicts(path))
        different += ours != expected
        print(f"{'same' if ours == expected else 'DIFFERENT'} {path}: {len(expected)} verdicts, {len(text) // 1000} KB, {seconds:.1f} s", flush=True)
        for mine, theirs in [(a, b) for a, b in zip(ours + [""] * len(expected), expected) if a != b][:3]:
            print(f"  self-hosted: {mine[:300]}\n  SML:         {theirs[:300]}")
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())
