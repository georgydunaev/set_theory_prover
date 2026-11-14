#!/usr/bin/env python3
"""
tests/test_hol_definitions.py — Verification Suite for:
  1. Item 11: Typing colon ':' notation (A:Prop), (x:Class), (p:Bool) across both variants.
  2. Item 12: thm_A03 eta-equivalence:
       (λ(A:Prop). (λ(B:Prop). (λ(p:(A ∧ B)). fst(p)))) ≡ (λ(A:Prop). (λ(B:Prop). fst))
  3. Item 13: Opaque structure `HOLDefinitions :> HOL_DEFINITIONS` (`program/hol_definitions.ML`)
     with 8 conservative definitions not hardcoded in the core AST.
  4. Item 14: `TpSymbol` pretty-printing (`Truth_Expre_dStr`) and simultaneous substitution
     (`Truth_Expre_simSubst`) in `program/newchecker.ML`.
"""

import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
from run_ml_safe import get_poly_bin  # noqa: E402


class TestHOLDefinitionsAndEta(unittest.TestCase):

    def test_hol_definitions_opaque_structure_and_8_definitions(self):
        """HOLDefinitions :> HOL_DEFINITIONS must pass all self-tests and unfold 8 definitions."""
        poly_bin = get_poly_bin()
        if not poly_bin:
            self.skipTest("Poly/ML binary not available")

        sml_script = """
        use "hol_definitions.ML";
        val _ = if HOLDefinitions.runSelfTests () then print "SELFTESTS_OK\\n" else print "SELFTESTS_FAIL\\n";
        val _ = print ("DEF_COUNT=" ^ Int.toString (HOLDefinitions.def_count HOLDefinitions.standard_store) ^ "\\n");
        val _ = List.app (fn d => print ("DEF:" ^ HOLDefinitions.def_name d ^ ":" ^ HOLDefinitions.def_to_string d ^ "\\n"))
                         HOLDefinitions.standard_definitions;
        OS.Process.exit(OS.Process.success);
        """
        proc = subprocess.run(
            [poly_bin, "-q"],
            input=sml_script,
            cwd=PROGRAM_DIR,
            text=True,
            capture_output=True,
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, f"Poly/ML failed: {proc.stderr}")
        self.assertIn("SELFTESTS_OK", proc.stdout)
        self.assertIn("DEF_COUNT=11", proc.stdout)
        for expected_name in ["set", "proper", "V", "Tr", "Ord", "Singleton", "Ind", "ω"]:
            self.assertIn(f"DEF:{expected_name}:", proc.stdout)
        # Check typing notation uses (x:Class), never (x ∈ Class)
        self.assertIn("(x:Class)", proc.stdout)
        self.assertNotIn("∈ Class", proc.stdout)

    def test_thm_A03_eta_equivalence_in_dependent_typechecker(self):
        """(λ(A:Prop). (λ(B:Prop). (λ(p:(A ∧ B)). fst(p)))) and (λ(A:Prop). (λ(B:Prop). fst)) must both type-check and be definitionally equal."""
        poly_bin = get_poly_bin()
        if not poly_bin:
            self.skipTest("Poly/ML binary not available")

        sml_script = """
        use "dependent_syntax.ML";
        use "dependent_eval.ML";
        use "dependent_typechecker.ML";
        use "verified_theorems.ML";
        val r1 = VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03;
        val r2 = VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta;
        val r3 = VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta_equiv;
        val is_conv = DependentEval.conv []
          VerifiedTheorems.thm_03_A03_expanded_prog
          VerifiedTheorems.thm_03_A03_eta_prog;
        val _ = case (r1, r2, r3, is_conv) of
            (VerifiedTheorems.Verified _, VerifiedTheorems.Verified _, VerifiedTheorems.Verified _, true) =>
              print "THM_A03_ETA_OK\\n"
          | _ => print "THM_A03_ETA_FAIL\\n";
        OS.Process.exit(OS.Process.success);
        """
        proc = subprocess.run(
            [poly_bin, "-q"],
            input=sml_script,
            cwd=PROGRAM_DIR,
            text=True,
            capture_output=True,
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, f"Poly/ML failed: {proc.stderr}")
        self.assertIn("THM_A03_ETA_OK", proc.stdout)

    def test_hol_universe_definitions_and_kernel_definitions_opaque_store(self):
        """Both HOLUniverseDefinitions (hol_universe_definitions.ML) and KernelDefinitions (newchecker.ML + types/universe_definitions.ML) safely register all universe-related definitions and reject ill-formed definitions."""
        poly_bin = get_poly_bin()
        if not poly_bin:
            self.skipTest("Poly/ML binary not available")

        sml_script = """
        use "hol_definitions.ML";
        val _ = if HOLUniverseDefinitions.runUniverseSelfTests () then print "HOL_UNIV_OK\\n" else print "HOL_UNIV_FAIL\\n";
        val _ = print ("UNIV_STORE_COUNT=" ^ Int.toString (HOLDefinitions.def_count HOLUniverseDefinitions.universe_store) ^ "\\n");
        PolyML.use "newchecker.ML";
        val reg_names = KernelDefinitions.list_registered_names ();
        val _ = print ("KERNEL_DEF_COUNT=" ^ Int.toString (List.length reg_names) ^ "\\n");
        val _ = List.app (fn nm => print ("KDEF:" ^ nm ^ "\\n")) reg_names;

        (* Verify rejection of non-conservative definitions in KernelDefinitions *)
        open GlobVar;
        val rejects_unbound =
          (let
             val _ = KernelDefinitions.new_pred_definition {
               name = "BadUnboundRHS",
               params = [LVariable_id vA],
               extra_bound = [],
               lhs = fn [A] => EInject (HP (TpTrans A)) | _ => Top,
               rhs = fn [A] => (fn _ => EInject (HP (TpIn (EVar vB, A)))) | _ => (fn _ => Top)
             }
           in false end)
          handle KernelDefinitions.KernelDefinitionError _ => true;

        val rejects_circular =
          (let
             val _ = KernelDefinitions.new_pred_definition {
               name = "BadCircularRHS",
               params = [LVariable_id vA],
               extra_bound = [],
               lhs = fn [A] => EInject (HP (TpTrans A)) | _ => Top,
               rhs = fn [A] => (fn _ => EInject (HP (TpTrans A))) | _ => (fn _ => Top)
             }
           in false end)
          handle KernelDefinitions.KernelDefinitionError _ => true;

        val rejects_missing_lhs_param =
          (let
             val _ = KernelDefinitions.new_pred_definition {
               name = "BadMissingLHSParam",
               params = [LVariable_id vA, LVariable_id vB],
               extra_bound = [],
               lhs = fn [A, _] => EInject (HP (TpTrans A)) | _ => Top,
               rhs = fn [A, _] => (fn _ => EInject (HP (TpSet A))) | _ => (fn _ => Top)
             }
           in false end)
          handle KernelDefinitions.KernelDefinitionError _ => true;

        val _ = if rejects_unbound andalso rejects_circular andalso rejects_missing_lhs_param
                then print "KERNEL_REJECTIONS_OK\\n"
                else print "KERNEL_REJECTIONS_FAIL\\n";
        OS.Process.exit(OS.Process.success);
        """
        proc = subprocess.run(
            [poly_bin, "-q"],
            input=sml_script,
            cwd=PROGRAM_DIR,
            text=True,
            capture_output=True,
            timeout=45,
        )
        self.assertEqual(proc.returncode, 0, f"Poly/ML failed: {proc.stderr}")
        self.assertIn("HOL_UNIV_OK", proc.stdout)
        self.assertIn("UNIV_STORE_COUNT=19", proc.stdout)
        self.assertIn("KERNEL_DEF_COUNT=60", proc.stdout)
        self.assertIn("KERNEL_REJECTIONS_OK", proc.stdout)
        for expected_kdef in [
            "DefUniversalClass",
            "DefSubclass",
            "DefTransitiveClass",
            "DefPowerClass",
            "DefCardLess",
            "DefHereditaryClass",
            "DefPowerfulClass",
            "DefPairfulClass",
            "DefTightClass",
            "DefUnorderedPair",
            "DefNaturalNumberModels",
            "DefInductiveClass",
            "DefOmega",
            "DefGrothendieckUniverse",
            "DefSemiSingleton",
            "DefSemiSingletonSubclass",
            "DefIsSet",
            "DefIsProperClass",
            "DefEmptySet",
            "DefOrdinalClass",
            "DefClassOfOrdinals",
            "DefUnaryUnion",
            "DefUnaryIntersection",
            "DefBigDomain",
            "DefClassConditional",
            "DefSimpleConditional",
            "DefDependentConditional",
            "DefValueAtArg",
            "DefRelationalImage",
            "DefIsSetValued",
            "DefHasConcentratedValues",
            "DefFlatValues",
            "DefInjectiveFunction",
            "DefSetFunction",
            "DefSigmaModel",
            "DefPiPredicateModel",
            "DefCardLessEq",
            "DefCardinality",
            "DefSingletonSet",
            "DefClassLists",
            "DefKuratowskiPair",
            "DefBinaryIntersection",
            "DefIsCardinal",
            "DefDunaevOrderedPair",
            "DefMetaInstantiation",
            "DefMetaGeneralisation",
            "DefMetaConecessitation",
            "DefAtMostOneBinder",
            "DefExistsUniqueBinder",
            "DefClassEq",
            "DefSingleton",
            "DefBinaryUnion",
            "DefBinaryInter",
            "DefIsSingleton",
            "DefFlat",
            "DefFamily",
            "DefClassFunction",
            "DefInjective",
            "DefFunction",
            "DefSetValued",
        ]:
            self.assertIn(f"KDEF:{expected_kdef}", proc.stdout)


if __name__ == "__main__":
    unittest.main()
