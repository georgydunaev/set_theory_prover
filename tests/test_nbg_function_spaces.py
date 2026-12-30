#!/usr/bin/env python3
"""
Unit test suite verifying NBGFunctionSpaces (program/mktd3/library/nbg_function_spaces.ML)
Created for TKT-035, TKT-036, and TKT-037.
Verifies Morse-Kelley class function spaces, identity maps, function application,
composition, injectivity, surjectivity, bijections, and left/right inverse identities.
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGFunctionSpaces(unittest.TestCase):
    def test_function_spaces_in_polyml(self):
        nbg_library.run(self, [
            "mktd3/library/nbg_functions.ML",
            "mktd3/library/nbg_relational_algebra.ML",
            "mktd3/library/nbg_function_spaces.ML"], """
        open NBGFunctions;
        open NBGRelationalAlgebra;
        open NBGFunctionSpaces;

        (* TKT-035 Function Spaces, Identity, Application, Composition *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapPairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapSingleValued;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapInjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapTotal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapSurjective;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapIsClassMap;
        val _ = typeCheckWithTheory MK_Impredicative [] proofIdMapIsClassBij;
        val _ = typeCheckWithTheory MK_Impredicative [] proofMapApplyEq;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompSingleValued;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompTotal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompIsClassMap;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPreservesInj;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompPreservesSurj;

        (* TKT-036 Inversion, Left and Right Inverse Cancellation *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofSingleValuedToInjectiveInv;
        val _ = typeCheckWithTheory MK_Impredicative [] proofConverseRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompLeftInverseElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompRightInverseElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompLeftInverseIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCompRightInverseIntro;

        (* Term builder sanity *)
        val idA = mkIdMap (FVar "A");
        val appFx = mkMapApply (FVar "F", FVar "x");
        val compGF = mkMapComp (FVar "G", FVar "F");
        val rel_pred = isRelBetween (FVar "A", FVar "B", FVar "F");
        val map_pred = isClassMap (FVar "A", FVar "B", FVar "F");
        val bij_pred = isClassBij (FVar "A", FVar "B", FVar "F");
        """)


if __name__ == "__main__":
    unittest.main()
