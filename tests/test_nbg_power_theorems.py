#!/usr/bin/env python3
"""
Unit test suite verifying NBGPowerTheorems (program/mktd3/library/nbg_power_theorems.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-628).
"""


import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402


class TestNBGPowerTheorems(unittest.TestCase):
    def test_nbg_power_theorems_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_power_theorems.ML"], """
        open NBGPowerTheorems;

        val _ = typeCheck [] proofSubRefl;
        val _ = typeCheck [] proofSingletonElimEq;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSelfInPower;
        val _ = typeCheckWithTheory MK_Impredicative [] proofPowerElimSub;
        """)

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
