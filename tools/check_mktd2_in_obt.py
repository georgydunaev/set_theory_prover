#!/usr/bin/env python3
"""Check all definitions and theorems of MKTD2 with the proof checker that is written as a theory file, strict rules included.

    python3 tools/check_mktd2_in_obt.py [DIR]      DIR keeps the checker, the proofs and the theorems

What is checked and what has to be trusted: program/obt/checkers/mktd2_checker.obt.dev.md."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_mktd3_in_obt as mktd3  # noqa: E402
import obt_checkers  # noqa: E402

NAME = "mktd2_checker"


def export(folder, code=""):
    """Write proofs.txt, the definitions, axioms and proofs of MKTD2, and theorems.txt, what the checker has to print; then run the SML code."""
    mktd3.run_with_library('val _ = PolyML.use "mktd2/mktd2_classification.ML";\nval _ = PolyML.use "mktd2/mktd2_proof_words.ML";\n'
                           'val _ = Mktd3ProofWords.export "%s" (Mktd2ProofWords.library ());\n' % os.path.abspath(folder) + code)


if __name__ == "__main__":
    sys.exit(obt_checkers.main(NAME, export))
