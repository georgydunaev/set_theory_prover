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
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGQuotients(unittest.TestCase):
    def test_quotients_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_function_spaces.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/library/nbg_quotients.ML')}";
        open ProofExpressions;
        open ProofExpressionTactics;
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

        val _ = print "NBG_QUOTIENTS_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_QUOTIENTS_VERIFIED_OK", res.stdout)

    def test_the_pedestal_checks_each_proof(self):
        verdicts = pedestal_verdicts("MK_Impredicative", [
            "NBGQuotients.proofEquivRelEndpoints",
            "NBGQuotients.proofEquivRefl",
            "NBGQuotients.proofEquivSym",
            "NBGQuotients.proofEquivTrans",
            "NBGQuotients.proofEquivClassMemberIntro",
            "NBGQuotients.proofEquivClassMemberElim",
            "NBGQuotients.proofEquivClassSelfMember",
            "NBGQuotients.proofEquivToClassEq",
            "NBGQuotients.proofClassEqToEquiv",
            "NBGQuotients.proofDisjointOrEqualWitness",
            "NBGQuotients.proofCanonProjPairIntro",
            "NBGQuotients.proofCanonProjPairElim",
            "NBGQuotients.proofCanonProjSingleValued",
            "NBGQuotients.proofCanonProjIsClassMap",
            "NBGQuotients.proofCanonProjIsClassSurj",
            "NBGQuotients.proofInducedMapPairIntro",
            "NBGQuotients.proofInducedMapPairElim",
            "NBGQuotients.proofInducedMapSingleValued",
            "NBGQuotients.proofInducedMapTotal",
            "NBGQuotients.proofInducedMapIsClassMap",
            "NBGQuotients.proofInducedMapFactorizationIntro",
            "NBGQuotients.proofInducedMapFactorizationElim",
        ])
        # [WHY] #8189: the three class-map proofs, once rejected with a type mismatch, have explicit sethood hypotheses.
        self.assertEqual({proof: v for proof, v in verdicts.items() if v}, {})


if __name__ == "__main__":
    unittest.main()
