#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrdinals (program/mktd3/library/nbg_ordinals.ML).
Created for TKT-044, TKT-045, and TKT-046.
Verifies Morse-Kelley von Neumann ordinals, ordinal trichotomy,
Burali-Forti theorem, and transfinite induction and recursion on Ord.
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGOrdinals(unittest.TestCase):
    def test_ordinals_in_polyml(self):
        nbg_library.run(self, [
            "mktd3/library/nbg_functions.ML",
            "mktd3/library/nbg_relational_algebra.ML",
            "mktd3/library/nbg_function_spaces.ML",
            "mktd3/library/nbg_quotients.ML",
            "mktd3/library/nbg_orders.ML",
            "mktd3/library/nbg_regularity.ML",
            "mktd3/library/nbg_ordinal_properties.ML",
            "mktd3/library/nbg_ordinals.ML"], """
        open NBGFunctions;
        open NBGRelationalAlgebra;
        open NBGFunctionSpaces;
        open NBGQuotients;
        open NBGOrders;
        open NBGRegularity;
        open NBGOrdinalProperties;
        open NBGOrdinals;

        (* TKT-044 Von Neumann Ordinals and Transitivity *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofEmptyIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSuccPreservesOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalElementIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalInterIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalUnionSetIsOrdinal;

        (* TKT-045 Ordinal Trichotomy and Burali-Forti Theorem *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalTrichotomy;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdClassTransitive;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdClassElementsAreOrdinals;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdClassInWellOrdered;
        val _ = typeCheckWithTheory MK_Impredicative [] proofBuraliFortiNotSet;
        val _ = typeCheckWithTheory MK_Impredicative [] proofBuraliFortiProperClass;

        (* TKT-046 Transfinite Induction Schema and Recursion on Ord *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdinalCases;
        val _ = typeCheckWithTheory MK_Impredicative [] proofTransfiniteInductionSchema;

        (* Term builder and predicate sanity *)
        val tr = isTransitive (FVar "alpha");
        val trich = inTrichotomous (FVar "alpha");
        val trans = inTransitive (FVar "alpha");
        val wo = inWellOrdered (FVar "alpha");
        val ord = isOrdinal (FVar "alpha");
        val ord_cls = mkOrdClass;
        val z_ord = isZeroOrd (FVar "alpha");
        val s_ord = isSuccOrd (FVar "alpha");
        val lim_ord = isLimitOrd (FVar "alpha");
        val rec_sol = isTransfiniteRecSolution (FVar "G", FVar "F");
        """)


if __name__ == "__main__":
    unittest.main()
