#!/usr/bin/env python3
"""Check all theorems of BASE with the proof checker that is written as a theory file. Takes about a minute.

    python3 tools/check_base_in_obt.py [DIR]      DIR keeps the checker, the proofs and the theorems

What is checked and what has to be trusted: program/obt/checkers/base_checker.obt.dev.md."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import obt_checkers  # noqa: E402
from check_base_in_rocq import run_with_proofs  # noqa: E402

NAME = "base_checker"
# [WHY] base_deduction.ML a second time: see base_proof_words.ML
WORDS = ["obt/checkers/proof_words.ML", "base/base_deduction.ML", "base/base_proof_words.ML"]


def export(folder, code=""):
    """Write proofs.txt, the proofs, and theorems.txt, what the checker has to print for them; then run the SML code."""
    run_with_proofs('val _ = BaseProofWords.export "%s" (List.concat (List.map #theorems (BaseRocqFiles.all ())));\n'
                    % os.path.abspath(folder) + code, WORDS)


if __name__ == "__main__":
    sys.exit(obt_checkers.main(NAME, export))
