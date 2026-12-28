#!/usr/bin/env python3
"""
tests/test_hol_definitions.py — Verification Suite for:
  1. Item 11: Typing colon ':' notation (A:Prop), (x:Class), (p:Bool) across both variants.
  2. Item 12: thm_a03 eta-equivalence:
       (λ(A:Prop). (λ(B:Prop). (λ(p:(A ∧ B)). fst(p)))) ≡ (λ(A:Prop). (λ(B:Prop). fst))
  3. Item 13: Opaque structure `HOLDefinitions :> HOL_DEFINITIONS` (`program/experiments/hol_definitions.ML`)
     with 8 conservative definitions not hardcoded in the core AST.
  4. Item 14: `TpSymbol` pretty-printing (`Truth_Expre_dStr`) and simultaneous substitution
     (`Truth_Expre_simSubst`) in `program/mktd1/main/all.ML`.
"""

import os
import re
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
        use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "experiments/hol_definitions.ML";
        val _ = if HOLDefinitions.runSelfTests () then print "SELFTESTS_OK\\n" else print "SELFTESTS_FAIL\\n";
        val _ = print ("DEF_COUNT=" ^ Int.toString (HOLDefinitions.def_count HOLDefinitions.standard_store) ^ "\\n");
        val _ = List.app (fn d => print ("DEF:" ^ HOLDefinitions.def_name d ^ ":" ^ HOLDefinitions.def_to_string d ^ "\\n"))
                         HOLDefinitions.standard_definitions;
        OS.Process.exit(OS.Process.success);
        """
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit"],
            input=sml_script,
            cwd=PROGRAM_DIR,
            text=True,
            capture_output=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0, f"Poly/ML failed: {proc.stderr}")
        self.assertIn("SELFTESTS_OK", proc.stdout)
        self.assertIn("DEF_COUNT=11", proc.stdout)
        for expected_name in ["isSet", "isProper", "V", "isTransClass", "isOrdClass", "Singleton", "isIndClass", "ω"]:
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
        use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/pedestal/dependent_syntax.ML";
        use "mktd3/pedestal/dependent_substitution.ML";
        use "mktd3/pedestal/dependent_reduction.ML";
        use "mktd3/pedestal/dependent_definitions.ML";
        use "mktd3/pedestal/dependent_eval.ML";
        use "mktd3/pedestal/dependent_typechecker.ML";
        use "mktd3/library/verified_theorems.ML";
        open VerifiedTheorems;
        val expanded = Lam ("A", TProp, Lam ("B", TProp, Lam ("p", And (Var "A") (Var "B"), Fst (Var "p"))));
        val short = Lam ("A", TProp, Lam ("B", TProp, Const "fst"));
        val second = Lam ("A", TProp, Lam ("B", TProp, Const "snd"));
        val statement = Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "A")));
        fun holds (st, pr) =
          case verifyTheorem { id = 3, name = "eta", statement = st, proofProgram = pr } of Verified _ => true | _ => false;
        val ok = holds (statement, expanded) andalso holds (statement, short) andalso not (holds (statement, second))
                 andalso holds (Id (statement, expanded, short), Refl expanded)
                 andalso DependentEval.conv [] expanded short andalso not (DependentEval.conv [] expanded second);
        val _ = print (if ok then "THM_A03_ETA_OK\\n" else "THM_A03_ETA_FAIL\\n");
        OS.Process.exit(OS.Process.success);
        """
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit"],
            input=sml_script,
            cwd=PROGRAM_DIR,
            text=True,
            capture_output=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0, f"Poly/ML failed: {proc.stderr}")
        self.assertIn("THM_A03_ETA_OK", proc.stdout)

    def test_hol_universe_definitions_and_pedestal_definitions_opaque_store(self):
        """Both HOLUniverseDefinitions (hol_universe_definitions.ML) and PedestalDefinitions (mktd1/main/all.ML + mktd1/library/universe_definitions.ML) safely register all universe-related definitions and reject ill-formed definitions."""
        poly_bin = get_poly_bin()
        if not poly_bin:
            self.skipTest("Poly/ML binary not available")

        sml_script = """
        use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "experiments/hol_definitions.ML";
        val _ = if HOLUniverseDefinitions.runUniverseSelfTests () then print "HOL_UNIV_OK\\n" else print "HOL_UNIV_FAIL\\n";
        val _ = print ("UNIV_STORE_COUNT=" ^ Int.toString (HOLDefinitions.def_count HOLUniverseDefinitions.universe_store) ^ "\\n");
        PolyML.use "mktd1/main/all.ML";
        val reg_names = PedestalDefinitions.list_registered_names ();
        val _ = print ("PEDESTAL_DEF_COUNT=" ^ Int.toString (List.length reg_names) ^ "\\n");
        val _ = List.app (fn nm => print ("KDEF:" ^ nm ^ "\\n")) reg_names;

        (* Verify rejection of non-conservative definitions in PedestalDefinitions *)
        open GlobVar;
        val rejects_unbound =
          (let
             val _ = PedestalDefinitions.new_pred_definition {
               name = "BadUnboundRHS",
               params = [vA],
               extra_bound = [],
               lhs = fn [A] => EInject (HP (TpSymbol ("BadUnbound", false, [EInject (HLO (VClass A))]))) | _ => Top,
               rhs = fn [A] => (fn _ => EInject (HP (TpIn (EVar vB, A)))) | _ => (fn _ => Top)
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError m => String.isSubstring "RHS contains free variable" m;

        val rejects_circular =
          (let
             val _ = PedestalDefinitions.new_pred_definition {
               name = "BadCircularRHS",
               params = [vA],
               extra_bound = [],
               lhs = fn [A] => EInject (HP (TpSymbol ("BadCircular", false, [EInject (HLO (VClass A))]))) | _ => Top,
               rhs = fn [A] => (fn _ => EInject (HP (TpSymbol ("BadCircular", false, [EInject (HLO (VClass A))])))) | _ => (fn _ => Top)
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError m => String.isSubstring "BadCircular', which has no definition yet" m;

        val rejects_missing_lhs_param =
          (let
             val _ = PedestalDefinitions.new_pred_definition {
               name = "BadMissingLHSParam",
               params = [vA, vB],
               extra_bound = [],
               lhs = fn [A, _] => EInject (HP (TpSymbol ("BadMissing", false, [EInject (HLO (VClass A))]))) | _ => Top,
               rhs = fn [A, _] => (fn _ => Set A) | _ => (fn _ => Top)
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError m => String.isSubstring "not occurring free on LHS" m;

        val rejects_russell_comprehension =
          (let
             val _ = PedestalDefinitions.new_pred_definition {
               name = "BadRussellPred",
               params = [vx],
               extra_bound = [vy],
               lhs = fn [x] => EInject (HP (TpSymbol ("RussellPred", false, [EInject (HLO (VClass x))]))) | _ => Top,
               rhs = fn [x] => (fn [vy_var] =>
                 EInject (HP (TpNeg (EInject (HP (TpIn (
                   x,
                   EInject (HC (CpKappa (Fm_TyBound_id (TyBound_id (
                     TyVariable_id (vy_var, TClass),
                     EInject (HP (TpSymbol ("RussellPred", false, [EInject (HLO (VClass (EVar vy_var)))])))
                   )))))
                 ))))))) | _ => (fn _ => Top)
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError _ => true;

        val rejects_circular_class_in_tpsymbol =
          (let
             val bad_c = EInject (HC (CpSymbol ("BadCircClass", false, [])))
             val _ = PedestalDefinitions.new_class_definition {
               name = "BadCircClassDef",
               params = [],
               extra_bound = [vx],
               lhs = fn _ => bad_c,
               rhs = fn _ => (fn [vx_var] =>
                 EInject (HC (CpKappa (Fm_TyBound_id (TyBound_id (
                   TyVariable_id (vx_var, TClass),
                   EInject (HP (TpSymbol ("SomePred", false, [EInject (HLO (VClass bad_c))])))
                 ))))))
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError _ => true;

        val rejects_bare_var_class_lhs =
          (let
             val _ = PedestalDefinitions.new_class_definition {
               name = "BadBareVarLHS",
               params = [vx],
               extra_bound = [],
               lhs = fn [x] => x | _ => eEmptySet,
               rhs = fn _ => (fn _ => eEmptySet)
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError _ => true;

        val rejects_connective_pred_lhs =
          (let
             val _ = PedestalDefinitions.new_pred_definition {
               name = "BadConnectiveLHS",
               params = [vx],
               extra_bound = [],
               lhs = fn [x] => Impl (Set x) (Set x) | _ => Top,
               rhs = fn _ => (fn _ => Bot)
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError _ => true;

        val rejects_duplicate_symbol =
          (let
             val _ = PedestalDefinitions.new_pred_definition {
               name = "BadDuplicateLimitOrd",
               params = [vA],
               extra_bound = [],
               lhs = fn [A] => EInject (HP (TpSymbol ("isLimitOrd", false, [EInject (HLO (VClass A))]))) | _ => Top,
               rhs = fn [A] => (fn _ => Set A) | _ => (fn _ => Top)
             }
           in false end)
          handle PedestalDefinitions.PedestalDefinitionError _ => true;

        val _ = if rejects_unbound andalso rejects_circular andalso rejects_missing_lhs_param
                   andalso rejects_russell_comprehension andalso rejects_circular_class_in_tpsymbol
                   andalso rejects_bare_var_class_lhs andalso rejects_connective_pred_lhs
                   andalso rejects_duplicate_symbol
                then print "PEDESTAL_REJECTIONS_OK\\n"
                else print "PEDESTAL_REJECTIONS_FAIL\\n";
        val _ = print ("STEP0_STEP1_THM_COUNT=" ^ Int.toString (List.length all_universe_v_kappa_step0_step1_theorems) ^ "\\n");
        val _ = print ("ALL_UNIVERSE_V_KAPPA_THM_COUNT=" ^ Int.toString (List.length all_universe_v_kappa_theorems) ^ "\\n");
        OS.Process.exit(OS.Process.success);
        """
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit"],
            input=sml_script,
            cwd=PROGRAM_DIR,
            text=True,
            capture_output=True,
            # This integration case loads the entire MKTD1A proof library.
            timeout=900,
        )
        self.assertEqual(proc.returncode, 0, f"Poly/ML failed: {proc.stderr}")
        self.assertIn("HOL_UNIV_OK", proc.stdout)
        self.assertIn("UNIV_STORE_COUNT=21", proc.stdout)
        # [WHY] No fixed count: the pedestal-predefined symbols (TKT-8105) changed it; counts live in
        # the generated reports (AGENTS.md section 1).
        self.assertRegex(proc.stdout, r"PEDESTAL_DEF_COUNT=[1-9][0-9]*")
        self.assertIn("PEDESTAL_REJECTIONS_OK", proc.stdout)
        # [WHY] #8189: no fixed count (theorems were added; counts live in the generated reports).
        # Theorems are never deleted, so 45 is a floor, and the two lists must stay equal.
        m01 = re.search(r"STEP0_STEP1_THM_COUNT=(\d+)", proc.stdout)
        mall = re.search(r"ALL_UNIVERSE_V_KAPPA_THM_COUNT=(\d+)", proc.stdout)
        self.assertIsNotNone(m01)
        self.assertIsNotNone(mall)
        self.assertGreaterEqual(int(m01.group(1)), 45)
        self.assertEqual(int(m01.group(1)), int(mall.group(1)))
        for expected_kdef in [
            "def_universal_class",
            "def_subclass",
            "def_transitive_class",
            "def_power_class",
            "def_card_less",
            "def_hereditary_class",
            "def_powerful_class",
            "def_pairful_class",
            "def_tight_class",
            "def_unordered_pair",
            "def_natural_number_models",
            "def_inductive_class",
            "def_omega",
            "def_class_preuniverse",
            "def_class_universe",
            "def_universe",
            "def_semi_singleton",
            "def_semi_singleton_subclass",
            "def_is_set",
            "def_is_proper_class",
            "def_empty_set",
            "def_ordinal_class",
            "def_class_of_ordinals",
            "def_unary_union",
            "def_unary_intersection",
            "def_big_domain",
            "def_class_conditional",
            "def_value_at_arg",
            "def_relational_image",
            "def_set_valued_domain",
            "def_set_valued_range",
            "def_is_set_valued",
            "def_has_concentrated_values",
            "def_flat_values",
            "def_set_function",
            "def_card_less_eq",
            "def_cardinality",
            "def_singleton_set",
            "def_class_lists",
            "def_kuratowski_pair",
            "def_binary_intersection",
            "def_is_cardinal",
            "def_dunaev_ordered_pair",
            "axm_meta_instantiation",
            "axm_meta_generalisation",
            "axm_meta_conecessitation",
            "def_class_eq",
            "def_singleton",
            "def_binary_union",
            "def_binary_inter",
            "def_is_singleton",
            "def_flat",
            "def_family",
            "def_class_function",
            "def_injective",
            "def_function",
            "def_set_valued",
            "def_limit_ordinal",
            "def_nonempty_limit_ordinal_class",
            "def_indexed_union_closed",
            "def_von_neumann_stage_laws",
            "def_von_neumann_stage_graph",
            "def_set_rank_laws",
            "def_set_rank_graph",
        ]:
            self.assertIn(f"KDEF:{expected_kdef}", proc.stdout)
        # These are derived theorems, not axioms introduced as definitions.
        self.assertNotIn("KDEF:thm_sigma_model", proc.stdout)
        self.assertNotIn("KDEF:thm_pi_predicate_model", proc.stdout)
        # The definitions of these two binders are instances of the rule BinderDef, not postulates (#8562).
        self.assertNotIn("KDEF:def_at_most_one_binder", proc.stdout)
        self.assertNotIn("KDEF:def_exists_unique_binder", proc.stdout)
        # #8183: the conditionals over types (thm_simple_conditional_*, thm_dependent_conditional_*) are theorems derived from IfDef, not pedestal definitions
        for name in ("thm_simple_conditional_true", "thm_simple_conditional_false",
                     "thm_dependent_conditional_true", "thm_dependent_conditional_false"):
            self.assertNotIn("KDEF:" + name, proc.stdout)


if __name__ == "__main__":
    unittest.main()
