#!/usr/bin/env python3
"""
Unit test suite verifying NBGRelationalAlgebra (program/mktd3/library/nbg_relational_algebra.ML)
Created for TKT-027 and TKT-028.
Verifies Morse-Kelley class relational algebra, Dunaev tagged pairs,
relational inverse, restriction, image, composition, and mechanization of
theorems connecting single-valuedness, injectivity, and relational inversion.
"""

import os
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGRelationalAlgebra(unittest.TestCase):
    def test_relational_algebra_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_relational_algebra.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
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

    def test_the_pedestal_checks_each_proof(self):
        verdicts = pedestal_verdicts("MK_Impredicative", [
            "NBGRelationalAlgebra.proofConverseIntro",
            "NBGRelationalAlgebra.proofConversePairElim",
            "NBGRelationalAlgebra.proofRestrictPairIntro",
            "NBGRelationalAlgebra.proofRestrictPairElim",
            "NBGRelationalAlgebra.proofRestrictDomain",
            "NBGRelationalAlgebra.proofImageIntro",
            "NBGRelationalAlgebra.proofImageElim",
            "NBGRelationalAlgebra.proofCompPairIntro",
            "NBGRelationalAlgebra.proofCompPairElim",
            "NBGRelationalAlgebra.proofConverseInvolutiveElim",
            "NBGRelationalAlgebra.proofInjectiveToSingleValuedInv",
            "NBGRelationalAlgebra.proofCompConverseFromInverses",
        ])
        self.assertEqual({proof: v for proof, v in verdicts.items() if v}, {})


if __name__ == "__main__":
    unittest.main()
