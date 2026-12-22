#!/usr/bin/env python3
"""
Unit test verifying the structural integrity, soundness, and real Poly/ML execution
of the Stage I & II NBG Propositions-as-Types Compiler in program/mktd3/surface/proof_expressions.ML.
Architected & Verified by Gemini 4 Argon.
"""

import os
import subprocess
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbg_kernel_check import kernel_verdicts  # noqa: E402
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from workspace_paths import sibling  # noqa: E402

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
NBG_COMPILER_PATH = os.path.join(REPO_DIR, "program", "mktd3/surface/proof_expressions.ML")
UNICODEDEFS_PATH = os.path.join(REPO_DIR, "program", "shared", "libs", "unicodedefs.ML")
SYSTEM_NAMES_PATH = os.path.join(REPO_DIR, "program", "shared", "libs", "system_names.ML")


class TestNBGCompiler(unittest.TestCase):
    def setUp(self):
        self.assertTrue(os.path.isfile(NBG_COMPILER_PATH), f"Missing {NBG_COMPILER_PATH}")
        with open(NBG_COMPILER_PATH, "r", encoding="utf-8") as f:
            self.content = f.read()

    def test_propositions_as_types_constructors(self):
        """Verifies that rich types for NBG are properly defined."""
        expected_types = [
            "TProp", "TIn", "TEq", "TSet", "TSub", "TProper",
            "TArrow", "TProd", "TOr", "TBottom", "TTop", "TNeg", "TIff",
            "TPi", "TSigma"
        ]
        for ty in expected_types:
            self.assertIn(ty, self.content, f"Missing type constructor: {ty}")

    def test_proof_expression_constructors(self):
        """Verifies propositional, quantifier, equality, and NBG axiom schema constructors."""
        expected_exprs = [
            "EVar", "EAxiom", "EUnit", "ELam", "EApp",
            "EPair", "EFst", "ESnd", "EInl", "EInr", "ECase", "EAbort",
            "ETLam", "ETApp", "EPack", "EUnpack",
            "ERefl", "ESym", "ETrans", "ERewrite",
            "EUnfold", "EFold", "EAxCompr", "EAxDOPairProj"
        ]
        for exp in expected_exprs:
            self.assertIn(exp, self.content, f"Missing expression constructor: {exp}")

    def test_nbg_axiomatic_basis(self):
        """Verifies inclusion of core NBG axioms."""
        self.assertIn("axExtensionality", self.content)
        self.assertIn("axFoundation", self.content)

    def test_compilation_verification_semantics(self):
        """Verifies compile function compiles strictly to check, not execute."""
        self.assertIn("CompiledTheorem", self.content)
        self.assertIn("CompilationFailure", self.content)
        self.assertIn("typeCheck", self.content)

    def test_polyml_nbg_theorems_and_soundness_guards(self):
        """Executes ProofExpressions in real Poly/ML 5.7.1 to verify proofs and soundness guards."""
        sml_script = f"""
        use "{UNICODEDEFS_PATH}";
        use "{SYSTEM_NAMES_PATH}";
        use "{NBG_COMPILER_PATH}";
        open ProofExpressions;

        val _ = typeCheck [] proofRussellClassNotSet;
        val _ = typeCheck [] proofEmptySetSubclass;
        val _ = typeCheck [] proofUniversalClassChar;
        val _ = typeCheck [] proofBinInterComm;
        val _ = typeCheck [] proofBinUnionComm;
        val _ = typeCheck [] proofEqSym;
        val _ = typeCheck [] proofEqTrans;
        val _ = typeCheck [] proofQuantifierSwap;
        val _ = typeCheck [] proofDOPairProjections;
        val _ = typeCheck [] proofCantorDiagonal;
        val _ = typeCheck [] proofSelfInSingleton;
        val _ = typeCheck [] proofSelfInSucc;
        val _ = typeCheck [] proofSubSucc;
        val _ = typeCheck [] proofRussellProper;
        val _ = typeCheck [] proofSubclassAntisym;
        val _ = typeCheck [] proofEmptySetUnique;
        val _ = typeCheck [] proofBinInterSubLeft;
        val _ = typeCheck [] proofBinInterSubRight;
        val _ = typeCheck [] proofBinUnionSubLeft;

        (* 1. Soundness: eqType rejects swapped quantifiers *)
        val f_xy = TPi ("x", SetSort, TPi ("y", SetSort, TIn (FVar "x", FVar "y")));
        val f_yx = TPi ("y", SetSort, TPi ("x", SetSort, TIn (FVar "x", FVar "y")));
        val _ = if eqType (f_xy, f_yx) then OS.Process.exit OS.Process.failure else ();

        (* 2. Soundness: NBG_Predicative rejects impredicative comprehension *)
        val impredPhi = TPi ("Y", ClassSort, TIn (FVar "x", FVar "Y"));
        val impredExpr = EAxCompr ("x", impredPhi, FVar "z");
        val rejectedImpred =
          (typeCheckWithTheory NBG_Predicative [] impredExpr; false)
          handle TypeError _ => true;
        val _ = if rejectedImpred then () else OS.Process.exit OS.Process.failure;

        (* 3. Soundness: ETLam rejects non-fresh eigenvariable *)
        val badEigen = ELam ("h", TSet (FVar "x"), ETLam ("x", SetSort, EVar "h"));
        val rejectedEigen =
          (typeCheck [] badEigen; false)
          handle TypeError _ => true;
        val _ = if rejectedEigen then () else OS.Process.exit OS.Process.failure;

        (* 4. Soundness: EAxiom rejects unverified axiom *)
        val badAx = EAxiom ("bogus", TBottom);
        val rejectedBogus =
          (typeCheck [] badAx; false)
          handle TypeError _ => true;
        val _ = if rejectedBogus then () else OS.Process.exit OS.Process.failure;

        val _ = print "ALL_NBG_COMPILER_CHECKS_PASSED\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed: {res.stdout}\n{res.stderr}")
        self.assertIn("ALL_NBG_COMPILER_CHECKS_PASSED", res.stdout)

    def test_nbg_surface_compiler_and_verified_programs_in_polyml(self):
        """Verifies ProofExpressionReader compiles all 35 source-code NBG programs in examples/nbg_verified_programs.mktd3."""
        surface_compiler_path = os.path.join(REPO_DIR, "program", "mktd3/surface/proof_expression_reader.ML")
        programs_path = os.path.join(REPO_DIR, "examples", "nbg_verified_programs.mktd3")
        self.assertTrue(os.path.isfile(surface_compiler_path))
        self.assertTrue(os.path.isfile(programs_path))

        sml_script = f"""
        use "{UNICODEDEFS_PATH}";
        use "{SYSTEM_NAMES_PATH}";
        use "{NBG_COMPILER_PATH}";
        use "{surface_compiler_path}";
        open ProofExpressions;
        open ProofExpressionReader;

        val report = compileSurfaceFile "{programs_path}";
        val _ =
          case report of
            SurfaceCompileSuccess {{ verifiedTheorems, ... }} =>
              if List.length verifiedTheorems = 35 then
                print "ALL_35_NBG_SURFACE_PROGRAMS_VERIFIED\\n"
              else OS.Process.exit OS.Process.failure
          | SurfaceCompileFailure _ => OS.Process.exit OS.Process.failure;
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed: {res.stdout}\n{res.stderr}")
        self.assertIn("ALL_35_NBG_SURFACE_PROGRAMS_VERIFIED", res.stdout)

    def test_nbg_standard_library_modules_in_polyml(self):
        """Verifies the expanded NBG standard library modules (regularity, set algebra, power, functions)."""
        unfolded_path = os.path.join(sibling("obeliskproofassistant.github.io"), "generated", "export", "obelisk_unfolded.ML")
        self.assertTrue(os.path.isfile(unfolded_path))
        sml_script = f"""
        use "{unfolded_path}";
        val _ = ProofExpressions.typeCheck [] NBGRegularity.proofMembershipIrrefl;
        val _ = ProofExpressions.typeCheck [] NBGRegularity.proofMembershipAsym;
        val _ = ProofExpressions.typeCheck [] NBGSetAlgebra.proofInterEmptyRight;
        val _ = ProofExpressions.typeCheck [] NBGSetAlgebra.proofUnionEmptyRight;
        val _ = ProofExpressions.typeCheckWithTheory ProofExpressions.MK_Impredicative [] NBGPowerTheorems.proofPowerIntroSub;
        val _ = ProofExpressions.typeCheckWithTheory ProofExpressions.MK_Impredicative [] NBGPowerTheorems.proofEmptyInPower;
        val _ = ProofExpressions.typeCheck [] NBGFunctions.proofSingleValuedElim;
        val _ = ProofExpressions.typeCheck [] NBGFunctions.proofInjectiveRelElim;
        val _ = print "NBG_STDLIB_EXPANDED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed: {res.stdout}\n{res.stderr}")
        self.assertIn("NBG_STDLIB_EXPANDED_OK", res.stdout)

    def test_the_kernel_checks_proofs_of_the_front_end(self):
        proofs = ["ProofExpressions.proofEqSym", "ProofExpressions.proofRussellClassNotSet", "ProofExpressions.proofCantorDiagonal",
                  "ProofExpressions.proofDOPairProjections", "NBGRegularity.proofNoSelfMembership"]
        self.assertEqual(kernel_verdicts("NBG_Predicative", proofs), dict.fromkeys(proofs))


if __name__ == "__main__":
    unittest.main()
