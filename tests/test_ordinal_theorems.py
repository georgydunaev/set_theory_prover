#!/usr/bin/env python3
r"""
set_theory_prover/tests/test_ordinal_theorems.py
Automated Verification Suite for the 12 Core Theorems on Ordinals in Poly/ML,
plus the independent founded element-linearity lemma (lem_ord_elem_linearity)
and separate set-ordinal and proper-class (On) instances of O9.

Verifies:
- O1: Trans(EmptySet)
- O2: Ord(EmptySet)
- O3: Trans(a) -> Trans(a^+)
- O4: isSet(a) /\ Ord(a) -> Ord(a^+)
- O5: Ord(a) -> b in a -> Ord(b)
- O6: isSet(a) -> ~ (a in a) (Irreflexivity from Regularity axm_regularity)
- O7: a in b -> ~ (b in a) (Asymmetry from Regularity axm_regularity)
- O8: Ord(a) /\ Ord(b) -> Ord(a cap b)
- L1 (lem_ord_elem_linearity): Independent founded comparability of set ordinals
- O9: Ord(a) /\ Ord(b) /\ (a ssub b) -> a in b (acyclic: proved from O5 + L1)
- O9a (thm_o9_set_instance): Set-ordinal instance of O9
- O9b (thm_o9_proper_on_instance): Proper ordinal-class (On) instance of O9
- O10: isSet(a) /\ isSet(b) /\ Ord(a) /\ Ord(b) -> (a in b \/ a = b \/ b in a)
       (acyclic: proved from O8 + O9 + O6)
- O11: Ord(On)
- O12: Proper(On) (Burali-Forti)

Mathematical Proofs: formal/ORDINAL_THEOREMS_PROOFS.md
Typed Proof Programs: program/mktd3/library/ordinal_theorems.ML
"""

import os
import sys
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestOrdinalTheorems(unittest.TestCase):

    def test_all_12_ordinal_theorems_verified_in_polyml(self):
        """Runs Poly/ML type-checker on program/mktd3/library/ordinal_theorems.ML and verifies 12/12 pass."""
        sml_code = (
            'use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/kernel/dependent_syntax.ML"; '
            'use "mktd3/kernel/dependent_eval.ML"; '
            'use "mktd3/kernel/dependent_typechecker.ML"; '
            'use "mktd3/library/verified_theorems.ML"; '
            'use "mktd3/library/ordinal_theorems.ML"; '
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
            timeout=100
        )

        self.assertEqual(
            proc.returncode, 0,
            f"Ordinal theorems verification failed with exit code {proc.returncode}:\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

    def test_acyclic_O9_O10_and_separate_set_and_proper_on_instances(self):
        """Verifies lem_ord_elem_linearity, thm_o9_set_instance, and thm_o9_proper_on_instance separately."""
        sml_code = (
            'use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/kernel/dependent_syntax.ML"; '
            'use "mktd3/kernel/dependent_eval.ML"; '
            'use "mktd3/kernel/dependent_typechecker.ML"; '
            'use "mktd3/library/verified_theorems.ML"; '
            'use "mktd3/library/ordinal_theorems.ML"; '
            'val _ = DependentTypeChecker.check (OrdinalTheorems.contextOf OrdinalTheorems.lem_ord_elem_linearity) '
            '(#proofProgram OrdinalTheorems.lem_ord_elem_linearity) '
            '(#statement OrdinalTheorems.lem_ord_elem_linearity); '
            'val _ = DependentTypeChecker.check (OrdinalTheorems.contextOf OrdinalTheorems.thm_O9_set_instance) '
            '(#proofProgram OrdinalTheorems.thm_O9_set_instance) '
            '(#statement OrdinalTheorems.thm_O9_set_instance); '
            'val _ = DependentTypeChecker.check (OrdinalTheorems.contextOf OrdinalTheorems.thm_O9_proper_on_instance) '
            '(#proofProgram OrdinalTheorems.thm_O9_proper_on_instance) '
            '(#statement OrdinalTheorems.thm_O9_proper_on_instance); '
            'OS.Process.exit OS.Process.success;'
        )

        proc = subprocess.run(
            ["poly", "--eval", sml_code],
            cwd=PROGRAM_DIR,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100
        )

        self.assertEqual(
            proc.returncode, 0,
            f"Separate set/proper-On ordinal instance verification failed:\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )


if __name__ == "__main__":
    unittest.main()
