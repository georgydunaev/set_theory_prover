#!/usr/bin/env python3
"""Check all theorems of BASE with the proof checker that is written as a theory file. Takes about a minute.

    python3 tools/check_base_in_obt.py [DIR]      DIR keeps the checker, the proofs and the theorems

What is checked and what has to be trusted: program/obt/checkers/base_checker.obt.dev.md."""
import os
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_base_in_rocq import ROOT, run_with_proofs  # noqa: E402

CHECKER = os.path.join(ROOT, "program", "obt", "checkers", "base_checker.obt")
# [WHY] base_deduction.ML a second time: see base_proof_words.ML
WORDS = ["obt/checkers/proof_words.ML", "base/base_deduction.ML", "base/base_proof_words.ML"]


def compile_checker(folder):
    """The path of the executable that `obelisk compile` makes of the checker."""
    program = os.path.join(os.path.abspath(folder), "base_checker")
    r = subprocess.run([os.path.join(ROOT, "obelisk"), "compile", CHECKER, "-o", program],
                       capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])
    return program


def export(folder, code=""):
    """Write proofs.txt, the proofs, and theorems.txt, what the checker has to print for them; then run the SML code."""
    run_with_proofs('val _ = BaseProofWords.export "%s" (List.concat (List.map #theorems (BaseRocqFiles.all ())));\n'
                    % os.path.abspath(folder) + code, WORDS)


def check(program, proofs):
    """What the checker prints for the text of the proofs."""
    r = subprocess.run([program], input=proofs, capture_output=True, text=True, timeout=300)
    return r.stdout if r.returncode == 0 else r.stdout + "error: " + r.stderr


def main():
    folder = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="base_obt_")
    os.makedirs(folder, exist_ok=True)
    try:
        program = compile_checker(folder)
        export(folder)
        with open(os.path.join(folder, "proofs.txt")) as f, open(os.path.join(folder, "theorems.txt")) as g:
            printed, expected = check(program, f.read()), g.read()
        if printed == expected:
            print("accepted, %d axioms and theorems" % (len(expected.splitlines()) - 1))
            return 0
        lines = zip(printed.splitlines() + ["(nothing)"], expected.splitlines())
        print("\n".join("printed:  %s\nexpected: %s" % (a[:500], b[:500]) for a, b in [next(p for p in lines if p[0] != p[1])]))
        print("REJECTED")
        return 1
    finally:
        if len(sys.argv) < 2:
            shutil.rmtree(folder)


if __name__ == "__main__":
    sys.exit(main())
