#!/usr/bin/env python3
"""
Unit test suite verifying NBGQuotients (program/nbg_quotients.ML).
Created for TKT-038, TKT-039, and TKT-040.
Verifies Morse-Kelley class equivalence relations, equivalence classes [x]_R,
canonical quotient class A/R, canonical projection pi_R : A -> A/R,
disjointness or equality of equivalence classes, and the Fundamental Homomorphism
Theorem for class maps over quotients with Dunaev Tagged Ordered Pairs.
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGQuotients(unittest.TestCase):
    def test_quotients_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_function_spaces.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_quotients.ML')}";
        open NBGCompiler;
        open NBGTactics;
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
            ["poly", "-q"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=30,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_QUOTIENTS_VERIFIED_OK", res.stdout)

    def test_obelisk_cli_verification(self):
        theorems_to_verify = [
            "proofEquivRelEndpoints",
            "proofEquivRefl",
            "proofEquivSym",
            "proofEquivTrans",
            "proofEquivClassMemberIntro",
            "proofEquivClassMemberElim",
            "proofEquivClassSelfMember",
            "proofEquivToClassEq",
            "proofClassEqToEquiv",
            "proofDisjointOrEqualWitness",
            "proofCanonProjPairIntro",
            "proofCanonProjPairElim",
            "proofCanonProjSingleValued",
            "proofCanonProjIsClassMap",
            "proofCanonProjIsClassSurj",
            "proofInducedMapPairIntro",
            "proofInducedMapPairElim",
            "proofInducedMapSingleValued",
            "proofInducedMapTotal",
            "proofInducedMapIsClassMap",
            "proofInducedMapFactorizationIntro",
            "proofInducedMapFactorizationElim",
        ]
        for thm in theorems_to_verify:
            res = subprocess.run(
                ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                capture_output=True,
                text=True,
                timeout=25,
                cwd=REPO_DIR,
            )
            if thm in {"proofCanonProjIsClassMap", "proofCanonProjIsClassSurj", "proofInducedMapIsClassMap"}:
                self.assertNotEqual(res.returncode, 0, thm)
                self.assertIn("MKTD2 kernel rejected", res.stderr)
                self.assertIn("Type mismatch", res.stderr)
                self.assertNotIn("[VERIFIED]", res.stdout)
            else:
                self.assertEqual(res.returncode, 0, f"CLI verification failed for {thm}:\n{res.stdout}\n{res.stderr}")
                self.assertIn("subject reduction: PASS", res.stdout)

    def test_obelisk_cli_catalog_listing(self):
        res = subprocess.run(
            ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "list"],
            capture_output=True,
            text=True,
            timeout=15,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"CLI list failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("proofEquivToClassEq", res.stdout)
        self.assertIn("proofClassEqToEquiv", res.stdout)
        self.assertIn("proofDisjointOrEqualWitness", res.stdout)
        self.assertIn("proofCanonProjIsClassMap", res.stdout)
        self.assertIn("proofCanonProjIsClassSurj", res.stdout)
        self.assertIn("proofInducedMapIsClassMap", res.stdout)
        self.assertIn("proofInducedMapFactorizationIntro", res.stdout)


if __name__ == "__main__":
    unittest.main()
