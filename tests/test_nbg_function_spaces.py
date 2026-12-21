#!/usr/bin/env python3
"""
Unit test suite verifying NBGFunctionSpaces (program/mktd3/nbg/nbg_function_spaces.ML)
Created for TKT-035, TKT-036, and TKT-037.
Verifies Morse-Kelley class function spaces, identity maps, function application,
composition, injectivity, surjectivity, bijections, and left/right inverse identities.
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGFunctionSpaces(unittest.TestCase):
    def test_function_spaces_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_function_spaces.ML')}";
        open NBGCompiler;
        open NBGTactics;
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

    def test_obelisk_cli_verification(self):
        theorems_to_verify = [
            "proofIdMapPairIntro",
            "proofIdMapPairElim",
            "proofIdMapRelBetween",
            "proofIdMapSingleValued",
            "proofIdMapInjective",
            "proofCompRelBetween",
            "proofCompSingleValued",
            "proofCompPreservesInj",
            "proofSingleValuedToInjectiveInv",
            "proofCompLeftInverseElim",
            "proofCompRightInverseElim",
            "proofCompLeftInverseIntro",
            "proofCompRightInverseIntro",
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
        self.assertIn("proofIdMapSingleValued", res.stdout)
        self.assertIn("proofCompSingleValued", res.stdout)
        self.assertIn("proofCompLeftInverseElim", res.stdout)
        self.assertIn("proofCompRightInverseElim", res.stdout)


if __name__ == "__main__":
    unittest.main()
