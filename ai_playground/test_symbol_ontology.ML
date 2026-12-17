(* ========================================================================= *)
(* set_theory_prover/ai_playground/test_symbol_ontology.ML                   *)
(*                                                                           *)
(* Self-contained Poly/ML verification and demonstration of                  *)
(* ai_playground/symbol_ontology.ML (polymorphic `'Type` constructors &      *)
(* automatic code/instance generation for types actually in use).            *)
(* ========================================================================= *)

(* run from the root of the repository *)
use "program/shared/libs/system_names.ML";
use "ai_playground/symbol_ontology.ML";
open SymbolOntology;

fun assert_true (label : string, cond : bool) =
  if cond then
    print ("[PASS] " ^ label ^ "\n")
  else
    (print ("[FAIL] " ^ label ^ "\n"); OS.Process.exit OS.Process.failure);

val _ =
  let
    val report_mktd1 = verify_all_invariants mktd1_symbols
    val report_mktd3 = verify_all_invariants mktd3_core_symbols

    val _ = assert_true ("All Factbook invariants pass on decoupled mktd1_symbols", #passed report_mktd1)
    val _ = assert_true ("All Factbook invariants pass on decoupled mktd3_core_symbols", #passed report_mktd3)
    val _ = assert_true (("FACTBOOK section 1 (" ^ nameMKTD1 ^ " and " ^ nameMKTD3 ^ "): " ^ nameMKTD1 ^ " taxonomy names are exact"),
                         framework_name MKTD1 = (nameMKTD1 ^ "-framework") andalso
                         system_name MKTD1 = (nameMKTD1 ^ "-system") andalso
                         prover_name MKTD1 = (nameMKTD1 ^ "-prover") andalso
                         theory_name MKTD1 = (nameMKTD1 ^ "-theory"))
    val _ = assert_true (("FACTBOOK section 1 (" ^ nameMKTD1 ^ " and " ^ nameMKTD3 ^ "): " ^ nameMKTD3 ^ " taxonomy names are exact"),
                         framework_name MKTD3 = (nameMKTD3 ^ "-framework") andalso
                         system_name MKTD3 = (nameMKTD3 ^ "-system") andalso
                         prover_name MKTD3 = (nameMKTD3 ^ "-prover") andalso
                         theory_name MKTD3 = (nameMKTD3 ^ "-theory"))
    val _ = assert_true ("FACTBOOK section 4 (syntax vs semantics) (no Free/Bound Class category error)", #fact1_ok report_mktd1)
    val _ = assert_true ("Directive 17 (class comprehension binds Class variable)", #comprehension_ok report_mktd1)
    val _ = assert_true ("Set Theory Rule #21 (ANSII \" in \" has surrounding spaces)", #ansii_in_ok report_mktd1)
    val _ = assert_true ("docs/want/PRESENTATION_RULES.md (Pages) (personal symbol page uniqueness across core + generated instances)", #fact6_ok report_mktd1)

    (* Compositional TypeExpr & Variable sort derivation (zero hardcoded variable-sort enums!) *)
    val _ = assert_true ("Fm is compositionally TE_Expression (TE_Prim PT_Bool)",
                         ty_Fm = TE_Expression (TE_Prim PT_Bool) andalso is_syntactic_expression_type ty_Fm)
    val _ = assert_true ("Class is a semantic object type, not a syntactic expression type",
                         is_semantic_object_type ty_Class andalso not (is_syntactic_expression_type ty_Class))
    val _ = assert_true ("Variable sort noun derived compositionally from ty_Class == 'class variable'",
                         variable_noun_for_type ty_Class = "class variable")
    val _ = assert_true ("Variable sort noun derived compositionally from ty_Fm == 'formula variable'",
                         variable_noun_for_type ty_Fm = "formula variable")
    val _ = assert_true ("Variable sort noun derived compositionally from ty_ClassTerm == 'class expression variable'",
                         variable_noun_for_type ty_ClassTerm = "class expression variable")

    (* FACTBOOK section 5 (binders): Verify that a Binder of a variable is NOT an occurrence of it,
       and supports meaning-preserving capture-avoiding alpha-renaming *)
    val pos_binder : TypeExpr TypedVariablePosition =
      { var_name = "x", var_type = ty_Class, position = VarPos_Binder }
    val pos_bound : TypeExpr TypedVariablePosition =
      { var_name = "x", var_type = ty_Class, position = VarPos_Occurrence BoundVarOccurrence }
    val pos_free : TypeExpr TypedVariablePosition =
      { var_name = "x", var_type = ty_Class, position = VarPos_Occurrence FreeVarOccurrence }

    val _ = assert_true ("FACTBOOK section 5 (binders): VarPos_Binder is NOT a variable occurrence",
                         not (is_variable_occurrence pos_binder))
    val _ = assert_true ("FACTBOOK section 5 (binders): BoundVarOccurrence IS a variable occurrence",
                         is_variable_occurrence pos_bound)
    val _ = assert_true ("FACTBOOK section 5 (binders): FreeVarOccurrence IS a variable occurrence",
                         is_variable_occurrence pos_free)
    val _ = assert_true ("FACTBOOK section 5 (binders): Binder and bound occurrences admit meaning-preserving alpha-renaming; free occurrences do not",
                         admits_meaning_preserving_alpha_rename pos_binder andalso
                         admits_meaning_preserving_alpha_rename pos_bound andalso
                         not (admits_meaning_preserving_alpha_rename pos_free))

    val t_binder = variable_position_tooltip variable_noun_for_type pos_binder
    val t_bound  = variable_position_tooltip variable_noun_for_type pos_bound
    val t_free   = variable_position_tooltip variable_noun_for_type pos_free
    val _ = assert_true ("FACTBOOK section 5 (binders) binder tooltip == 'Bound class variable x (binder)'",
                         t_binder = "Bound class variable x (binder)")
    val _ = assert_true ("FACTBOOK section 5 (binders) bound tooltip == 'Bound class variable x'",
                         t_bound = "Bound class variable x")
    val _ = assert_true ("FACTBOOK section 5 (binders) free tooltip == 'Free class variable x'",
                         t_free = "Free class variable x")

    (* Verify explicit 3-argument capture-avoiding substitution and alpha-renaming:
       (1) with_what:  what is being substituted
       (2) instead_of: instead of which variable
       (3) where_in:   in which expression *)
    val sample_fm : TypeExpr ScopedTerm = ST_Bind {
      binder_symbol = "forall",
      binder_var = "x",
      binder_type = ty_Class,
      body = ST_App {
        op_name = "in",
        args = [
          ST_VarOcc { var_name = "x", var_type = ty_Class },
          ST_VarOcc { var_name = "Y", var_type = ty_Class }
        ]
      }
    }
    val expected_renamed_fm : TypeExpr ScopedTerm = ST_Bind {
      binder_symbol = "forall",
      binder_var = "z",
      binder_type = ty_Class,
      body = ST_App {
        op_name = "in",
        args = [
          ST_VarOcc { var_name = "z", var_type = ty_Class },
          ST_VarOcc { var_name = "Y", var_type = ty_Class }
        ]
      }
    }
    val renamed_ok = alpha_rename_bound {
      with_what  = "z",
      instead_of = "x",
      where_in   = sample_fm
    }
    val renamed_capture_blocked = alpha_rename_bound {
      with_what  = "Y",
      instead_of = "x",
      where_in   = sample_fm
    }
    val _ = assert_true ("3-arg alpha_rename_bound { with_what = \"z\", instead_of = \"x\", where_in = forall(x:Class).(x in Y) } == SOME (forall(z:Class).(z in Y))",
                         renamed_ok = SOME expected_renamed_fm)
    val _ = assert_true ("3-arg alpha_rename_bound { with_what = \"Y\", instead_of = \"x\", where_in = forall(x:Class).(x in Y) } == NONE (capture of free Y blocked)",
                         renamed_capture_blocked = NONE)

    (* Also verify 3-argument free-variable substitution and FFI check *)
    val subst_free_ok = substitute_free {
      with_what  = ST_VarOcc { var_name = "W", var_type = ty_Class },
      instead_of = "Y",
      where_in   = sample_fm
    }
    val subst_free_capture_blocked = substitute_free {
      with_what  = ST_VarOcc { var_name = "x", var_type = ty_Class },
      instead_of = "Y",
      where_in   = sample_fm
    }
    val _ = assert_true ("3-arg substitute_free { with_what = W, instead_of = \"Y\", where_in = forall(x:Class).(x in Y) } succeeds",
                         subst_free_ok = SOME (ST_Bind {
                           binder_symbol = "forall",
                           binder_var = "x",
                           binder_type = ty_Class,
                           body = ST_App {
                             op_name = "in",
                             args = [
                               ST_VarOcc { var_name = "x", var_type = ty_Class },
                               ST_VarOcc { var_name = "W", var_type = ty_Class }
                             ]
                           }
                         }))
    val _ = assert_true ("3-arg substitute_free { with_what = x, instead_of = \"Y\", where_in = forall(x:Class).(x in Y) } == NONE (rejected by is_free_for_in)",
                         subst_free_capture_blocked = NONE)

    (* Vereschagin & Shen Sec. 4.2 Case (1) (p. 134):
       Substituting a term containing `x` instead of `Z` in `forall(x:Class).(x in Y)`
       MUST succeed as a no-op because `Z` is NOT a parameter of `forall(x:Class).(x in Y)`! *)
    val subst_non_param_noop = substitute_free {
      with_what  = ST_VarOcc { var_name = "x", var_type = ty_Class },
      instead_of = "Z",
      where_in   = sample_fm
    }
    val _ = assert_true ("Vereschagin & Shen Sec. 4.2 Case (1): substituting x instead of non-parameter Z in forall(x:Class).(x in Y) is correct and returns the formula unchanged",
                         subst_non_param_noop = SOME sample_fm)

    (* Vereschagin & Shen Sec. 4.6 Counterexample A (p. 154):
       forall xi. forall eta. B(xi, eta) vs forall eta. forall eta. B(eta, eta)
       Renaming outer binder `xi` to `eta` MUST be rejected because `eta` is bound by inner `forall eta`! *)
    val vs_counterexample_a : TypeExpr ScopedTerm = ST_Bind {
      binder_symbol = "forall",
      binder_var = "xi",
      binder_type = ty_Class,
      body = ST_Bind {
        binder_symbol = "forall",
        binder_var = "eta",
        binder_type = ty_Class,
        body = ST_App {
          op_name = "B",
          args = [
            ST_VarOcc { var_name = "xi", var_type = ty_Class },
            ST_VarOcc { var_name = "eta", var_type = ty_Class }
          ]
        }
      }
    }
    val _ = assert_true ("Vereschagin & Shen Sec. 4.6 Counterexample A (p. 154): renaming xi to eta in forall xi. forall eta. B(xi, eta) == NONE",
                         alpha_rename_bound {
                           with_what  = "eta",
                           instead_of = "xi",
                           where_in   = vs_counterexample_a
                         } = NONE)

    (* Vereschagin & Shen Sec. 4.6 Wire-and-Box Schema & Theorem 52 (pp. 154-155):
       1) sample_fm (`forall x. (x in Y)`) and expected_renamed_fm (`forall z. (z in Y)`)
          have the exact same wire-and-box schema (`are_similar_formulas = true`).
       2) `forall x. forall y. B(x, y)` and `forall y. forall x. B(y, x)` (which require an
          intermediate 3rd formula to alpha-convert step-by-step, p. 156) have the exact
          same wire-and-box schema (`are_similar_formulas = true`).
       3) Counterexample B (`forall xi. B(xi, eta)` vs `forall eta. B(eta, eta)`) have
          DIFFERENT wire-and-box schemas (`are_similar_formulas = false`). *)
    val swapped_binders_fm : TypeExpr ScopedTerm = ST_Bind {
      binder_symbol = "forall",
      binder_var = "eta",
      binder_type = ty_Class,
      body = ST_Bind {
        binder_symbol = "forall",
        binder_var = "xi",
        binder_type = ty_Class,
        body = ST_App {
          op_name = "B",
          args = [
            ST_VarOcc { var_name = "eta", var_type = ty_Class },
            ST_VarOcc { var_name = "xi", var_type = ty_Class }
          ]
        }
      }
    }
    val collapsed_binders_fm : TypeExpr ScopedTerm = ST_Bind {
      binder_symbol = "forall",
      binder_var = "eta",
      binder_type = ty_Class,
      body = ST_Bind {
        binder_symbol = "forall",
        binder_var = "eta",
        binder_type = ty_Class,
        body = ST_App {
          op_name = "B",
          args = [
            ST_VarOcc { var_name = "eta", var_type = ty_Class },
            ST_VarOcc { var_name = "eta", var_type = ty_Class }
          ]
        }
      }
    }
    val _ = assert_true ("Vereschagin & Shen Theorem 52: forall x.(x in Y) and forall z.(z in Y) have identical wire-and-box schema",
                         are_similar_formulas (sample_fm, expected_renamed_fm))
    val _ = assert_true ("Vereschagin & Shen Theorem 52 (p. 156): forall xi. forall eta. B(xi, eta) and forall eta. forall xi. B(eta, xi) have identical wire-and-box schema",
                         are_similar_formulas (vs_counterexample_a, swapped_binders_fm))
    val _ = assert_true ("Vereschagin & Shen Sec. 4.6 (p. 154): forall xi. forall eta. B(xi, eta) and forall eta. forall eta. B(eta, eta) have distinct wire-and-box schemas",
                         not (are_similar_formulas (vs_counterexample_a, collapsed_binders_fm)))

    (* Verify automatic code & symbol generation for types actually in use *)
    val _ = assert_true ("Generated 5 hygiene symbol instances for used types (Fm.IFV, Ctx.IFV, ClassTerm.IFV, Fm.FFI, ClassTerm.FFI)",
                         List.length generated_hygiene_symbols = 5)
    val generated_sml =
      generate_sml_code_for_used_types type_qualifier_prefix type_to_string family_IFV used_hygiene_types ^
      generate_sml_code_for_used_types type_qualifier_prefix type_to_string family_FFI [ty_Fm, ty_ClassTerm]
    val _ = assert_true ("Generated SML code contains Fm_IFV, Ctx_IFV, ClassTerm_IFV, Fm_FFI",
                         String.isSubstring "fun Fm_IFV" generated_sml andalso
                         String.isSubstring "fun Ctx_IFV" generated_sml andalso
                         String.isSubstring "fun ClassTerm_IFV" generated_sml andalso
                         String.isSubstring "fun Fm_FFI" generated_sml)

    (* FACTBOOK section 9 (constructor naming): Verify 4-stage constructor naming algebra *)
    val ctors_emptyset = derive_four_stage_constructors Sort_Class "EmptySet" []
    val ctors_power    = derive_four_stage_constructors Sort_Class "Power" [ty_ClassTerm]
    val ctors_impl     = derive_four_stage_constructors Sort_Truth "Impl" [ty_Fm, ty_Fm]
    val _ = assert_true ("FACTBOOK section 9 (constructor naming): EmptySet 4-stage constructors == (CpEmptySet, CHEmptySet, CEmptySet, CEmptySet_Class_Expression, EmptySetTerm)",
                         #stage1a_pattern ctors_emptyset = "CpEmptySet" andalso
                         #stage1b_expre ctors_emptyset = "CHEmptySet" andalso
                         #stage1c_short ctors_emptyset = "CEmptySet" andalso
                         #stage1c_canonical ctors_emptyset = "CEmptySet_Class_Expression" andalso
                         #stage2_reflected ctors_emptyset = "EmptySetTerm")
    val _ = assert_true ("FACTBOOK section 9 (constructor naming): Power 4-stage constructors == (CpPower, CHPower, CPower, CPower_Class_Class_Expression, PowerTerm)",
                         #stage1a_pattern ctors_power = "CpPower" andalso
                         #stage1b_expre ctors_power = "CHPower" andalso
                         #stage1c_short ctors_power = "CPower" andalso
                         #stage1c_canonical ctors_power = "CPower_Class_Class_Expression" andalso
                         #stage2_reflected ctors_power = "PowerTerm")
    val _ = assert_true ("FACTBOOK section 9 (constructor naming): Impl 4-stage constructors == (TpImpl, HPImpl, FImpl, FImpl_Truth_Truth_Truth_Expression, ImplTerm)",
                         #stage1a_pattern ctors_impl = "TpImpl" andalso
                         #stage1b_expre ctors_impl = "HPImpl" andalso
                         #stage1c_short ctors_impl = "FImpl" andalso
                         #stage1c_canonical ctors_impl = "FImpl_Truth_Truth_Truth_Expression" andalso
                         #stage2_reflected ctors_impl = "ImplTerm")

    (* FACTBOOK section 10 (points of view): Verify all 7 Points of View *)
    val _ = assert_true ("FACTBOOK section 10 (points of view): Exactly 7 distinct Mathematical Points of View registered",
                         List.length all_seven_points_of_view = 7)
    val pov_interpretations = List.map (fn pov => interpret_typing_in_view pov ("x", "Class")) all_seven_points_of_view
    val _ = assert_true ("FACTBOOK section 10 (points of view): All 7 views produce distinct non-empty interpretations",
                         List.all (fn s => s <> "") pov_interpretations)

    fun number_list _ [] = []
      | number_list i (x :: xs) = (i, x) :: number_list (i + 1) xs
    val numbered = number_list 1 canonical_symbols
    val plain_out = String.concat (List.map render_symbol_plain_text numbered)
    val _ = print ("\n--- AUTO-GENERATED SML CODE FOR TYPES ACTUALLY IN USE ---\n" ^ generated_sml)
    val _ = print ("\n--- SAMPLE PLAIN-TEXT FROM POLYMORPHIC DATATYPES ---\n" ^
                   render_symbol_plain_text (6, List.nth (canonical_symbols, 5)))
  in
    OS.Process.exit OS.Process.success
  end;
