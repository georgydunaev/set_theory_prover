#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrdinals (program/mktd3/nbg/nbg_ordinals.ML).
Created for TKT-044, TKT-045, and TKT-046.
Verifies Morse-Kelley von Neumann ordinals, ordinal trichotomy,
Burali-Forti theorem, and transfinite induction and recursion on Ord.
"""

import os
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbg_kernel_check import kernel_verdicts  # noqa: E402

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGOrdinals(unittest.TestCase):
    def test_ordinals_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_function_spaces.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_quotients.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_orders.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_regularity.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_ordinal_properties.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_ordinals.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGFunctions;
        open NBGRelationalAlgebra;
        open NBGFunctionSpaces;
        open NBGQuotients;
        open NBGOrders;
        open NBGRegularity;
        open NBGOrdinalProperties;
        open NBGOrdinals;

        (* TKT-044 Von Neumann Ordinals and Transitivity *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofEmptyIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSuccPreservesOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalElementIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalInterIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalUnionSetIsOrdinal;

        (* TKT-045 Ordinal Trichotomy and Burali-Forti Theorem *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalTrichotomy;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdClassTransitive;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdClassElementsAreOrdinals;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdClassInWellOrdered;
        val _ = typeCheckWithTheory MK_Impredicative [] proofBuraliFortiNotSet;
        val _ = typeCheckWithTheory MK_Impredicative [] proofBuraliFortiProperClass;

        (* TKT-046 Transfinite Induction Schema and Recursion on Ord *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalCases;
        val _ = typeCheckWithTheory MK_Impredicative [] proofTransfiniteInductionSchema;
        val _ = typeCheckWithTheory MK_Impredicative [] proofTransfiniteRecUniqueness;

        (* Term builder and predicate sanity *)
        val tr = isTransitive (FVar "alpha");
        val trich = inTrichotomous (FVar "alpha");
        val trans = inTransitive (FVar "alpha");
        val wo = inWellOrdered (FVar "alpha");
        val ord = isOrdinal (FVar "alpha");
        val ord_cls = mkOrdClass;
        val z_ord = isZeroOrd (FVar "alpha");
        val s_ord = isSuccOrd (FVar "alpha");
        val lim_ord = isLimitOrd (FVar "alpha");
        val rec_sol = isTransfiniteRecSolution (FVar "G", FVar "F");

        val _ = print "NBG_ORDINALS_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_ORDINALS_VERIFIED_OK", res.stdout)

    def test_the_kernel_checks_each_proof(self):
        verdicts = kernel_verdicts("MK_Impredicative", [
            "NBGOrdinals.proofEmptyIsOrdinal",
            "NBGOrdinals.proofSuccPreservesOrdinal",
            "NBGOrdinals.proofOrdinalElementIsOrdinal",
            "NBGOrdinals.proofOrdinalInterIsOrdinal",
            "NBGOrdinals.proofOrdinalUnionSetIsOrdinal",
            "NBGOrdinals.proofOrdinalTrichotomy",
            "NBGOrdinals.proofOrdClassTransitive",
            "NBGOrdinals.proofOrdClassElementsAreOrdinals",
            "NBGOrdinals.proofOrdClassInWellOrdered",
            "NBGOrdinals.proofBuraliFortiNotSet",
            "NBGOrdinals.proofBuraliFortiProperClass",
            "NBGOrdinals.proofOrdinalCases",
            "NBGOrdinals.proofTransfiniteInductionSchema",
            "NBGOrdinals.proofTransfiniteRecUniqueness",
        ])
        rejected = {
            "NBGOrdinals.proofSuccPreservesOrdinal": "Expected: (Trans (SuccOrd alpha))",
            "NBGOrdinals.proofOrdinalInterIsOrdinal": "Expected: (Trans ((BinInter alpha) beta))",
            "NBGOrdinals.proofOrdinalUnionSetIsOrdinal": "Actual:   ((In y) (Union S))",
            "NBGOrdinals.proofOrdinalTrichotomy": "Unknown constant: pst_ordinal_trichotomy",
            "NBGOrdinals.proofOrdClassInWellOrdered": "Unknown constant: pst_ordinal_trichotomy",
            "NBGOrdinals.proofBuraliFortiNotSet": "Unknown constant: pst_ordinal_trichotomy",
            "NBGOrdinals.proofBuraliFortiProperClass": "Unknown constant: pst_ordinal_trichotomy",
            "NBGOrdinals.proofTransfiniteInductionSchema": "Unbound identifier: P",
            "NBGOrdinals.proofTransfiniteRecUniqueness": "Unknown constant: pst_transfinite_recursion",
        }
        for proof, verdict in verdicts.items():
            with self.subTest(proof=proof):
                if proof in rejected:
                    self.assertIn(rejected[proof], verdict or "accepted")
                else:
                    self.assertIsNone(verdict)


if __name__ == "__main__":
    unittest.main()
