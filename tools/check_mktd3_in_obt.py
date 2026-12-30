#!/usr/bin/env python3
"""Check all definitions and theorems of MKTD3 with the proof checker that is written as a theory file. Takes about 20 seconds.

    python3 tools/check_mktd3_in_obt.py [DIR]      DIR keeps the checker, the proofs and the theorems

What is checked and what has to be trusted: program/obt/checkers/mktd3_checker.obt.dev.md."""
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import obt_checkers  # noqa: E402

NAME = "mktd3_checker"
PEDESTAL = ["shared/libs/unicodedefs.ML", "shared/libs/system_names.ML", "shared/libs/check_selection.ML",
            *("mktd3/pedestal/dependent_%s.ML" % part for part in ("syntax", "substitution", "reduction", "definitions", "eval", "typechecker"))]


def run_with_library(code):
    """Run SML code after MKTD3 with its library. [WHY] No record is checked here: the checker of the theory file does it."""
    files = ["mktd3/library/verified_theorems.ML", "obt/checkers/proof_words.ML", "mktd3/mktd3_proof_words.ML"]
    code = "".join('val _ = PolyML.use "%s";\n' % f for f in PEDESTAL) + "val _ = mktd3CheckSelection := SOME (fn _ => false);\n" + \
        "".join('val _ = PolyML.use "%s";\n' % f for f in files) + code
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3000"], input=code,
                       cwd=os.path.join(obt_checkers.ROOT, "program"), capture_output=True, text=True, timeout=400)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])


def export(folder, code=""):
    """Write proofs.txt, the definitions, axioms and proofs, and theorems.txt, what the checker has to print; then run the SML code."""
    run_with_library('val _ = Mktd3ProofWords.export "%s" (Mktd3ProofWords.library ());\n' % os.path.abspath(folder) + code)


if __name__ == "__main__":
    sys.exit(obt_checkers.main(NAME, export))
