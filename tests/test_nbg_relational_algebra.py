#!/usr/bin/env python3
"""
Unit test suite verifying NBGRelationalAlgebra (program/mktd3/library/nbg_relational_algebra.ML)
Created for TKT-027 and TKT-028.
Verifies Morse-Kelley class relational algebra, Dunaev tagged pairs,
relational inverse, restriction, image, composition, and mechanization of
theorems connecting single-valuedness, injectivity, and relational inversion.
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGRelationalAlgebra(unittest.TestCase):
    def test_relational_algebra_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_functions.ML", "mktd3/library/nbg_relational_algebra.ML"], """
        open NBGFunctions;
        open NBGRelationalAlgebra;

        (* TKT-027 Core Relational Algebra Theorems under MK_Impredicative *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConversePairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictPairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictDomain;
        val _ = typeCheckWithTheory MK_Impredicative [] proofRestrictSubclass;
        val _ = typeCheckWithTheory MK_Impredicative [] proofImageIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofImageElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofImageMonotone;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPairElim;

        (* TKT-028 Inversion, Single-Valuedness & Injectivity Theorems under MK_Impredicative *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseInvolutiveElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseInvolutiveIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseInvolutiveIff;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInjectiveToSingleValuedInv;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSingleValuedInvRelToInjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSingleValuedInvIffInjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompConversePairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompConverseIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompConverseFromInverses;

        (* Term builder sanity *)
        val pair = mkDOPair (FVar "x", FVar "y");
        val rst = mkRelRestrict (FVar "R", FVar "A");
        val img = mkRelImage (FVar "R", FVar "A");
        val inv = mkConverseRel (FVar "R");
        val cmp = mkRelComp (FVar "S", FVar "R");
        """)


if __name__ == "__main__":
    unittest.main()
