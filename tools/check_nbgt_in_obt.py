#!/usr/bin/env python3
"""Check all theorems of NBGT with the proof checker that is written as a theory file. Takes about 10 seconds.

    python3 tools/check_nbgt_in_obt.py [DIR]      DIR keeps the checker, the proofs and the theorems

What is checked and what has to be trusted: program/obt/checkers/nbgt_checker.obt.dev.md."""
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import obt_checkers  # noqa: E402

NAME = "nbgt_checker"
FILES = ["shared/libs/000_use_all_libs.ML", "shared/libs/display_name.ML", "shared/libs/marked_names.ML", "nbgt/nbgt_pedestal.ML",
         "nbgt/nbgt_deduction.ML", "nbgt/nbgt_print.ML", "nbgt/nbgt_reader.ML", "nbgt/nbgt_theorems.ML", "obt/checkers/proof_words.ML", "nbgt/nbgt_proof_words.ML"]


def export(folder, code=""):
    """Write proofs.txt, the axioms and proofs, and theorems.txt, what the checker has to print for them; then run the SML code."""
    code = "".join('val _ = PolyML.use "%s";\n' % f for f in FILES) + 'val _ = NBGTProofWords.export "%s";\n' % os.path.abspath(folder) + code
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1000"], input=code,
                       cwd=os.path.join(obt_checkers.ROOT, "program"), capture_output=True, text=True, timeout=200)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])


if __name__ == "__main__":
    sys.exit(obt_checkers.main(NAME, export))
