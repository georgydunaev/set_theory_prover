#!/usr/bin/env python3
"""
Unit test suite verifying NBGFunctions (program/nbg_functions.ML)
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
        use "{os.path.join(PROGRAM_DIR, 'nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_functions.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGFunctions;

        val _ = typeCheck [] proofSharedRightEndpointEq;
        val _ = typeCheck [] proofSharedLeftEndpointEq;
        val _ = typeCheck [] proofSubclassTrans;

        val sv = isSingleValued (FVar "f");
        val inj = isInjectiveRel (FVar "f");
        val _ = print "NBG_FUNCTIONS_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=15,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_FUNCTIONS_VERIFIED_OK", res.stdout)


if __name__ == "__main__":
    unittest.main()
