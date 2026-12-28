#!/usr/bin/env python3
"""
Unit test suite verifying NBGQuatExt (program/mktd3/library/nbg_quat_ext.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-630).
"""

import os
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGQuatExt(unittest.TestCase):
    def test_nbg_quat_ext_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_quat_stage3.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_quat_ext.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
        open NBGQuatStage3;
        open NBGQuatExt;

        (* 1. Test instantiation in Fau (level 1) *)
        val (prfRefl, tyRefl) = instantiateEqReflSchema Fau (FVar "x");
        val _ = typeCheck [] prfRefl;

        val (prfSym, tySym) = instantiateEqSymSchema Fau (FVar "x") (FVar "y");
        val _ = typeCheck [] prfSym;

        val (prfSyl, tySyl) = instantiateSyllogismSchema Fau (TSet (FVar "A")) (TSet (FVar "B")) (TSet (FVar "C"));
        val _ = typeCheck [] prfSyl;

        (* 2. Test that calling in Tau raises StratificationError *)
        val tauRejected =
          (instantiateEqReflSchema Tau (FVar "x"); false)
          handle StratificationError _ => true;
        val _ = if tauRejected then () else OS.Process.exit OS.Process.failure;

        val _ = print "NBG_QUAT_EXT_VERIFIED_OK\\n";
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
        self.assertIn("NBG_QUAT_EXT_VERIFIED_OK", res.stdout)

    def test_the_pedestal_checks_an_instance_of_a_quoted_schema(self):
        instance = 'ETLam ("A", ClassSort, #1 (NBGQuatStage3.instantiateSeparationRussellProof NBGQuatStage3.Fau (FVar "A")))'
        self.assertEqual(pedestal_verdicts("StageIII_MetaQuotation", [instance]), {instance: None})


if __name__ == "__main__":
    unittest.main()
