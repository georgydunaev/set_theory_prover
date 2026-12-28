#!/usr/bin/env python3
"""
Unit test suite verifying NBGRegularity (program/mktd3/library/nbg_regularity.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-629).
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGRegularity(unittest.TestCase):
    def test_nbg_regularity_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_regularity.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
        open NBGRegularity;

        val origTy = typeCheck [] proofNoSelfMembership;
        val normPrf = normalizeExpr proofNoSelfMembership;
        val normTy = typeCheck [] normPrf;
        val _ = if convType (origTy, normTy) then ()
                else OS.Process.exit OS.Process.failure;

        val origTy2 = typeCheck [] proofNoTwoCycle;
        val normPrf2 = normalizeExpr proofNoTwoCycle;
        val normTy2 = typeCheck [] normPrf2;
        val _ = if convType (origTy2, normTy2) then ()
                else OS.Process.exit OS.Process.failure;

        val origTy3 = typeCheck [] proofUniversalClassNotSet;
        val normPrf3 = normalizeExpr proofUniversalClassNotSet;
        val normTy3 = typeCheck [] normPrf3;
        val _ = if convType (origTy3, normTy3) then ()
                else OS.Process.exit OS.Process.failure;

        val _ = print "NBG_REGULARITY_VERIFIED_OK\\n";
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
        self.assertIn("NBG_REGULARITY_VERIFIED_OK", res.stdout)


if __name__ == "__main__":
    unittest.main()
