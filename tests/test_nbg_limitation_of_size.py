#!/usr/bin/env python3
"""
Unit test suite verifying NBGLimitationOfSize (program/mktd3/library/nbg_limitation_of_size.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-637).
"""

import os
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGLimitationOfSize(unittest.TestCase):
    def test_nbg_limitation_of_size_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_limitation_of_size.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
        open NBGLimitationOfSize;

        val _ = typeCheck [] proofRussellInjectsUniv;
        val _ = typeCheck [] proofUnivInjectionImpliesNotSet;

        val _ = print "NBG_LIMITATION_OF_SIZE_VERIFIED_OK\\n";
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
        self.assertIn("NBG_LIMITATION_OF_SIZE_VERIFIED_OK", res.stdout)

    def test_the_pedestal_checks_each_proof(self):
        for proof, verdict in pedestal_verdicts("MK_Impredicative", ["NBGLimitationOfSize.proofRussellInjectsUniv", "NBGLimitationOfSize.proofUnivInjectionImpliesNotSet"]).items():
            with self.subTest(proof=proof):
                self.assertIsNone(verdict)


if __name__ == "__main__":
    unittest.main()
