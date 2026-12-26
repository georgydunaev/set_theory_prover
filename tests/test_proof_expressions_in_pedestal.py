#!/usr/bin/env python3
"""The MKTD3 pedestal accepts every proof expression of the SML files (#8522).

A proof expression that only the type inference accepts would rest on a statement that nobody has proved.
"""
import os
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path[:0] = [REPO_DIR, os.path.dirname(os.path.abspath(__file__))]
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402
from tools import polyml  # noqa: E402


class TestProofExpressionsInPedestal(unittest.TestCase):
    def test_every_proof_is_accepted(self):
        proofs = [f"{structure}.{value}" for _, structure, value in polyml.proof_expression_proofs()]
        self.assertTrue(proofs)
        refused = {p: verdict for p, verdict in pedestal_verdicts("MK_Impredicative", proofs).items() if verdict}
        self.assertEqual(refused, {})


if __name__ == "__main__":
    unittest.main()
