#!/usr/bin/env python3
"""
Unit test suite verifying NBGRelationalAlgebra (program/mktd3/nbg/nbg_relational_algebra.ML)
Created for TKT-027 and TKT-028.
Verifies Morse-Kelley class relational algebra, Dunaev tagged pairs,
relational inverse, restriction, image, composition, and mechanization of
theorems connecting single-valuedness, injectivity, and relational inversion.
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGRelationalAlgebra(unittest.TestCase):
    def test_relational_algebra_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_relational_algebra.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGFunctions;
        open NBGRelationalAlgebra;

        (* TKT-027 Core Relational Algebra Theorems under MK_Impredicative *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConversePairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictPairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictDomain;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictSubclass;
        val _ = typeCheckWithTheory MK_Impredicative [] proofImageIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofImageElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofImageMonotone;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPairElim;

        (* TKT-028 Inversion, Single-Valuedness & Injectivity Theorems under MK_Impredicative *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseInvolutiveElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseInvolutiveIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseInvolutiveIff;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInjectiveToSingleValuedInv;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSingleValuedInvRelToInjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSingleValuedInvIffInjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompConversePairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompConverseIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompConverseFromInverses;

        (* Term builder sanity *)
        val pair = mkDOPair (FVar "x", FVar "y");
        val rst = mkRelRestrict (FVar "R", FVar "A");
        val img = mkRelImage (FVar "R", FVar "A");
        val inv = mkConverseRel (FVar "R");
        val cmp = mkRelComp (FVar "S", FVar "R");

        val _ = print "NBG_RELATIONAL_ALGEBRA_VERIFIED_OK\\n";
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
        self.assertIn("NBG_RELATIONAL_ALGEBRA_VERIFIED_OK", res.stdout)

    def test_obelisk_cli_verification(self):
        theorems_to_verify = [
            "proofConverseIntro",
            "proofConversePairElim",
            "proofRestrictPairIntro",
            "proofRestrictPairElim",
            "proofRestrictDomain",
            "proofImageIntro",
            "proofImageElim",
            "proofCompPairIntro",
            "proofCompPairElim",
            "proofConverseInvolutiveElim",
            "proofInjectiveToSingleValuedInv",
            "proofCompConverseFromInverses",
        ]
        for thm in theorems_to_verify:
            res = subprocess.run(
                ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                capture_output=True,
                text=True,
                timeout=100,
                cwd=REPO_DIR,
            )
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
        self.assertIn("proofConverseIntro", res.stdout)
        self.assertIn("proofInjectiveToSingleValuedInv", res.stdout)
        self.assertIn("proofCompConverseFromInverses", res.stdout)


if __name__ == "__main__":
    unittest.main()
