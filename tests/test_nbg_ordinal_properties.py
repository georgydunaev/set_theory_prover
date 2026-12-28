#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrdinalProperties (program/mktd3/library/nbg_ordinal_properties.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-638).
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGOrdinalProperties(unittest.TestCase):
    def test_nbg_ordinal_properties_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_ordinal_properties.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
        open NBGOrdinalProperties;

        val _ = typeCheck [] proofEmptyIsTransitive;
        val _ = typeCheck [] proofOmegaIsSet;
        val _ = typeCheck [] proofZeroInOmega;
        val _ = typeCheck [] proofOmegaSuccClosed;

        val origTy = typeCheck [] proofSuccPreservesTrans;
        val normPrf = normalizeExpr proofSuccPreservesTrans;
        val normTy = typeCheck [] normPrf;
        val _ = if convType (origTy, normTy) then ()
                else OS.Process.exit OS.Process.failure;

        val _ = print "NBG_ORDINAL_PROPERTIES_VERIFIED_OK\\n";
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
        self.assertIn("NBG_ORDINAL_PROPERTIES_VERIFIED_OK", res.stdout)


if __name__ == "__main__":
    unittest.main()
