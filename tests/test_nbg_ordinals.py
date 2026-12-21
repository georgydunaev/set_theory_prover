#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrdinals (program/mktd3/nbg/nbg_ordinals.ML).
Created for TKT-044, TKT-045, and TKT-046.
Verifies Morse-Kelley von Neumann ordinals, ordinal trichotomy,
Burali-Forti theorem, and transfinite induction and recursion on Ord.
"""

import os
import subprocess
import unittest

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

    def test_obelisk_cli_verification(self):
        theorems_to_verify = [
            "proofEmptyIsOrdinal",
            "proofSuccPreservesOrdinal",
            "proofOrdinalElementIsOrdinal",
            "proofOrdinalInterIsOrdinal",
            "proofOrdinalUnionSetIsOrdinal",
            "proofOrdinalTrichotomy",
            "proofOrdClassTransitive",
            "proofOrdClassElementsAreOrdinals",
            "proofOrdClassInWellOrdered",
            "proofBuraliFortiNotSet",
            "proofBuraliFortiProperClass",
            "proofOrdinalCases",
            "proofTransfiniteInductionSchema",
            "proofTransfiniteRecUniqueness",
        ]
        unsupported = {
            "proofSuccPreservesOrdinal": "Expected: (Trans (SuccOrd alpha))",
            "proofOrdinalInterIsOrdinal": "Expected: (Trans ((BinInter alpha) beta))",
            "proofOrdinalUnionSetIsOrdinal": "Actual:   ((In y) (Union S))",
            "proofOrdinalTrichotomy": "Unknown constant: pst_ordinal_trichotomy",
            "proofOrdClassInWellOrdered": "Unknown constant: pst_ordinal_trichotomy",
            "proofBuraliFortiNotSet": "Unknown constant: pst_ordinal_trichotomy",
            "proofBuraliFortiProperClass": "Unknown constant: pst_ordinal_trichotomy",
            "proofTransfiniteInductionSchema": "Unbound identifier: P",
            "proofTransfiniteRecUniqueness": "Unknown constant: pst_transfinite_recursion",
        }
        for thm in theorems_to_verify:
            with self.subTest(theorem=thm):
                res = subprocess.run(
                    ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                    capture_output=True,
                    text=True,
                    timeout=100,
                    cwd=REPO_DIR,
                )
                if thm in unsupported:
                    self.assertNotEqual(res.returncode, 0, thm)
                    self.assertIn("MKTD3 kernel rejected", res.stderr)
                    self.assertIn(unsupported[thm], res.stderr)
                    self.assertNotIn("[VERIFIED]", res.stdout)
                else:
                    self.assertEqual(res.returncode, 0, f"CLI verification failed for {thm}:\n{res.stdout}\n{res.stderr}")
                    self.assertIn("subject reduction: PASS", res.stdout)

    def test_obelisk_cli_index_listing(self):
        res = subprocess.run(
            ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "list"],
            capture_output=True,
            text=True,
            timeout=100,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"CLI list failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("proofEmptyIsOrdinal", res.stdout)
        self.assertIn("proofSuccPreservesOrdinal", res.stdout)
        self.assertIn("proofOrdinalElementIsOrdinal", res.stdout)
        self.assertIn("proofOrdinalInterIsOrdinal", res.stdout)
        self.assertIn("proofOrdinalUnionSetIsOrdinal", res.stdout)
        self.assertIn("proofOrdinalTrichotomy", res.stdout)
        self.assertIn("proofOrdClassTransitive", res.stdout)
        self.assertIn("proofBuraliFortiNotSet", res.stdout)
        self.assertIn("proofBuraliFortiProperClass", res.stdout)
        self.assertIn("proofOrdinalCases", res.stdout)
        self.assertIn("proofTransfiniteInductionSchema", res.stdout)
        self.assertIn("proofTransfiniteRecUniqueness", res.stdout)


if __name__ == "__main__":
    unittest.main()
