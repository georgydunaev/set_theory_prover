#!/usr/bin/env python3
r"""
set_theory_prover/tests/test_ordinal_theorems.py
Automated Verification Suite for the 12 Core Theorems on Ordinals in Poly/ML.

Verifies:
- O1: Trans(EmptySet)
- O2: Ord(EmptySet)
- O3: Trans(a) -> Trans(a^+)
- O4: Ord(a) -> Ord(a^+)
- O5: Ord(a) -> b in a -> Ord(b)
- O6: Ord(a) -> ~ (a in a) (Irreflexivity from Regularity)
- O7: a in b -> ~ (b in a) (Asymmetry from Regularity)
- O8: Ord(a) /\ Ord(b) -> Ord(a cap b)
- O9: a ssub b -> a in b
- O10: a in b \/ a = b \/ b in a (Trichotomy)
- O11: Trans(On) /\ forall a in On. Ord(a)
- O12: ~ isSet(On) /\ isProper(On) (Burali-Forti)

Mathematical Proofs: formal/ORDINAL_THEOREMS_PROOFS.md
Typed Proof Programs: program/ordinal_theorems.ML
"""

import os
import sys
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")

class TestOrdinalTheorems(unittest.TestCase):

    def test_all_12_ordinal_theorems_verified_in_polyml(self):
        """Runs Poly/ML type-checker on program/ordinal_theorems.ML and verifies 12/12 pass."""
        sml_code = (
            'use "dependent_syntax.ML"; '
            'use "dependent_eval.ML"; '
            'use "dependent_typechecker.ML"; '
            'use "verified_theorems.ML"; '
            'use "ordinal_theorems.ML"; '
            'val (p, t, fails) = OrdinalTheorems.runVerification (); '
            'if List.null fails andalso p = 12 then OS.Process.exit OS.Process.success '
            'else OS.Process.exit OS.Process.failure;'
        )

        proc = subprocess.run(
            ["poly", "--eval", sml_code],
            cwd=PROGRAM_DIR,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=15
        )

        self.assertEqual(
            proc.returncode, 0,
            f"Ordinal theorems verification failed with exit code {proc.returncode}:\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

if __name__ == "__main__":
    unittest.main()
