#!/usr/bin/env python3
"""
Unit test suite verifying NBGFunctions (program/mktd3/library/nbg_functions.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-627).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGFunctions(unittest.TestCase):
    def test_nbg_functions_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_functions.ML"], """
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
        """)


if __name__ == "__main__":
    unittest.main()
