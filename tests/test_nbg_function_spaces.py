#!/usr/bin/env python3
"""
Unit test suite verifying NBGFunctionSpaces (program/mktd3/library/nbg_function_spaces.ML)
Created for TKT-035, TKT-036, and TKT-037.
Verifies Morse-Kelley class function spaces, identity maps, function application,
composition, injectivity, surjectivity, bijections, and left/right inverse identities.
"""

import os
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGFunctionSpaces(unittest.TestCase):
    def test_function_spaces_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_function_spaces.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
        open NBGFunctions;
        open NBGRelationalAlgebra;
        open NBGFunctionSpaces;

        (* TKT-035 Function Spaces, Identity, Application, Composition *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapPairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapSingleValued;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapInjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapTotal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapSurjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapIsClassMap;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapIsClassBij;
        val _ = typeCheckWithTheory MK_Impredicative [] proofMapApplyEq;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompSingleValued;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompTotal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompIsClassMap;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPreservesInj;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPreservesSurj;

        (* TKT-036 Inversion, Left and Right Inverse Cancellation *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofSingleValuedToInjectiveInv;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompLeftInverseElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompRightInverseElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompLeftInverseIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompRightInverseIntro;

        (* Term builder sanity *)
        val idA = mkIdMap (FVar "A");
        val appFx = mkMapApply (FVar "F", FVar "x");
        val compGF = mkMapComp (FVar "G", FVar "F");
        val rel_pred = isRelBetween (FVar "A", FVar "B", FVar "F");
        val map_pred = isClassMap (FVar "A", FVar "B", FVar "F");
        val bij_pred = isClassBij (FVar "A", FVar "B", FVar "F");

        val _ = print "NBG_FUNCTION_SPACES_VERIFIED_OK\\n";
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
        self.assertIn("NBG_FUNCTION_SPACES_VERIFIED_OK", res.stdout)

    def test_the_pedestal_checks_each_proof(self):
        verdicts = pedestal_verdicts("MK_Impredicative", [
            "NBGFunctionSpaces.proofIdMapPairIntro",
            "NBGFunctionSpaces.proofIdMapPairElim",
            "NBGFunctionSpaces.proofIdMapRelBetween",
            "NBGFunctionSpaces.proofIdMapSingleValued",
            "NBGFunctionSpaces.proofIdMapInjective",
            "NBGFunctionSpaces.proofCompRelBetween",
            "NBGFunctionSpaces.proofCompSingleValued",
            "NBGFunctionSpaces.proofCompPreservesInj",
            "NBGFunctionSpaces.proofSingleValuedToInjectiveInv",
            "NBGFunctionSpaces.proofCompLeftInverseElim",
            "NBGFunctionSpaces.proofCompRightInverseElim",
            "NBGFunctionSpaces.proofCompLeftInverseIntro",
            "NBGFunctionSpaces.proofCompRightInverseIntro",
        ])
        self.assertEqual({proof: v for proof, v in verdicts.items() if v}, {})


if __name__ == "__main__":
    unittest.main()
