#!/usr/bin/env python3
"""
Unit test suite verifying NBGQuotients (program/mktd3/library/nbg_quotients.ML).
Created for TKT-038, TKT-039, and TKT-040.
Verifies Morse-Kelley class equivalence relations, equivalence classes [x]_R,
canonical quotient class A/R, canonical projection pi_R : A -> A/R,
disjointness or equality of equivalence classes, and the Fundamental Homomorphism
Theorem for class maps over quotients with Dunaev Tagged Ordered Pairs.
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGQuotients(unittest.TestCase):
    def test_quotients_in_polyml(self):
        nbg_library.run(self, [
            "mktd3/library/nbg_functions.ML",
            "mktd3/library/nbg_relational_algebra.ML",
            "mktd3/library/nbg_function_spaces.ML",
            "mktd3/library/nbg_quotients.ML"], """
        open NBGFunctions;
        open NBGRelationalAlgebra;
        open NBGFunctionSpaces;
        open NBGQuotients;

        (* TKT-038 Equivalence Relations and Equivalence Classes *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivRelEndpoints;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivRefl;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivSym;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivTrans;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivClassMemberIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivClassMemberElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivClassSelfMember;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivClassSubset;

        (* TKT-039 Canonical Quotient, Projection & Class Equality *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivToClassSub;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivToClassEq;
        val _ = typeCheckWithTheory MK_Impredicative [] proofClassEqToEquiv;
        val _ = typeCheckWithTheory MK_Impredicative [] proofDisjointOrEqualWitness;
        val _ = typeCheckWithTheory MK_Impredicative [] proofEquivClassInPower;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCanonProjPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCanonProjPairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCanonProjSingleValued;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCanonProjTotal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCanonProjRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCanonProjIsClassMap;
        val _ = typeCheckWithTheory MK_Impredicative [] proofCanonProjIsClassSurj;

        (* TKT-040 Fundamental Homomorphism Theorem for Quotients *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapPairIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapPairElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapSingleValued;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapTotal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapIsClassMap;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapFactorizationIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInducedMapFactorizationElim;

        (* Term builder sanity *)
        val eq_rel = isEquivRelOn (FVar "A", FVar "R");
        val eq_cls = mkEquivClass (FVar "A", FVar "R", FVar "x");
        val quot_cls = mkQuotientClass (FVar "A", FVar "R");
        val canon_proj = mkCanonProj (FVar "A", FVar "R");
        val resp_rel = respectsEquivRel (FVar "A", FVar "R", FVar "F");
        val ind_map = mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F");
        """)


if __name__ == "__main__":
    unittest.main()
