#!/usr/bin/env python3
"""
Unit test suite verifying NBGFunctions (program/mktd3/nbg/nbg_functions.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-627).
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGFunctions(unittest.TestCase):
    def test_nbg_functions_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_functions.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGFunctions;

        val _ = typeCheck [] proofSharedRightEndpointEq;
        val _ = typeCheck [] proofSharedLeftEndpointEq;
        val _ = typeCheck [] proofSubclassTrans;
        val _ = typeCheck [] proofSingleValuedComp;
        val _ = typeCheck [] proofInjectiveComp;
        val _ = typeCheck [] proofBijectiveElimSV;
        val _ = typeCheck [] proofBijectiveElimInj;
        val _ = typeCheck [] proofBijectiveElimSurj;
        val _ = typeCheckWithTheory MK_Impredicative initialNBGContext proofCartesianProdIntro;
        val _ = typeCheckWithTheory MK_Impredicative initialNBGContext proofCartesianProdElimLeft;
        val _ = typeCheckWithTheory MK_Impredicative initialNBGContext proofCartesianProdElimRight;
        val _ = typeCheckWithTheory MK_Impredicative initialNBGContext proofInverseInvolutive;
        val _ = typeCheckWithTheory MK_Impredicative initialNBGContext proofBijectiveInverse;

        val sv = isSingleValued (FVar "f");
        val inj = isInjectiveRel (FVar "f");
        val surj = isSurjectiveRel (FVar "f", FVar "b");
        val bij = isBijectiveRel (FVar "f", FVar "b");
        val prodAB = cartesianProd (FVar "A", FVar "B");
        val invR = relationalInverse (FVar "R");
        val domR = relDomain (FVar "R");
        val _ = print "NBG_FUNCTIONS_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_FUNCTIONS_VERIFIED_OK", res.stdout)

    def test_cognitive_synthesis_theorems_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_surface_compiler.ML')}";
        open NBGCompiler;
        open NBGSurfaceCompiler;

        val res = compileSurfaceFile "{os.path.join(REPO_DIR, 'examples', 'cognitive_synthesis_theorems.mktd3')}";
        val _ = case res of
                  SurfaceCompileSuccess r =>
                    if List.length (#verifiedTheorems r) >= 96 then
                      print "COGNITIVE_SYNTHESIS_12_THEOREMS_VERIFIED_OK\\n"
                    else
                      OS.Process.exit OS.Process.failure
                | SurfaceCompileFailure _ => OS.Process.exit OS.Process.failure;
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("COGNITIVE_SYNTHESIS_12_THEOREMS_VERIFIED_OK", res.stdout)


if __name__ == "__main__":
    unittest.main()
