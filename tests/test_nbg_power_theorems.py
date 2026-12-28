#!/usr/bin/env python3
"""
Unit test suite verifying NBGPowerTheorems (program/mktd3/library/nbg_power_theorems.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-628).
"""

import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, REPO_DIR)
from tests.nbg_pedestal_check import pedestal_verdicts  # noqa: E402
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGPowerTheorems(unittest.TestCase):
    def test_nbg_power_theorems_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_power_theorems.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
        open NBGPowerTheorems;

        val _ = typeCheck [] proofSubRefl;
        val _ = typeCheck [] proofSingletonElimEq;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSelfInPower;
        val _ = typeCheckWithTheory MK_Impredicative [] proofPowerElimSub;

        val _ = print "NBG_POWER_THEOREMS_VERIFIED_OK\\n";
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
        self.assertIn("NBG_POWER_THEOREMS_VERIFIED_OK", res.stdout)

    def test_the_pedestal_accepts_each_proof(self):
        verdicts = pedestal_verdicts("MK_Impredicative", [
            "NBGPowerTheorems.proofSubRefl",
            "NBGPowerTheorems.proofSingletonElimEq",
            "NBGPowerTheorems.proofSelfInPower",
            "NBGPowerTheorems.proofPowerElimSub",
            "NBGPowerTheorems.proofPowerIntroSub",
            "NBGPowerTheorems.proofEmptyInPower",
        ])
        self.assertEqual({proof: v for proof, v in verdicts.items() if v}, {})


if __name__ == "__main__":
    unittest.main()
