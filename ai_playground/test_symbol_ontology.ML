(* ========================================================================= *)
(* set_theory_prover/ai_playground/test_symbol_ontology.ML                   *)
(*                                                                           *)
(* Self-contained Poly/ML verification and demonstration of                  *)
(* ai_playground/symbol_ontology.ML (polymorphic `'Type` constructors &      *)
(* automatic code/instance generation for types actually in use).            *)
(* ========================================================================= *)

use "/hostramdisk/set_theory_prover/ai_playground/symbol_ontology.ML";
open SymbolOntology;

fun assert_true (label : string, cond : bool) =
  if cond then
    print ("[PASS] " ^ label ^ "\n")
  else
    (print ("[FAIL] " ^ label ^ "\n"); OS.Process.exit OS.Process.failure);

val _ =
  let
    val report_mktd1 = verify_all_invariants mktd1_symbols
    val report_mktd2 = verify_all_invariants mktd2_core_symbols

    val _ = assert_true ("All Factbook invariants pass on decoupled mktd1_symbols", #passed report_mktd1)
    val _ = assert_true ("All Factbook invariants pass on decoupled mktd2_core_symbols", #passed report_mktd2)
    val _ = assert_true ("Fact 14: MKTD1 taxonomy names are exact",
                         framework_name MKTD1 = "MKTD1-framework" andalso
                         system_name MKTD1 = "MKTD1-system" andalso
                         prover_name MKTD1 = "MKTD1-prover" andalso
                         theory_name MKTD1 = "MKTD1-theory")
    val _ = assert_true ("Fact 14: MKTD2 taxonomy names are exact",
                         framework_name MKTD2 = "MKTD2-framework" andalso
                         system_name MKTD2 = "MKTD2-system" andalso
                         prover_name MKTD2 = "MKTD2-prover" andalso
                         theory_name MKTD2 = "MKTD2-theory")
    val _ = assert_true ("Fact 1 (no Free/Bound Class category error)", #fact1_ok report_mktd1)
    val _ = assert_true ("Directive 17 (class comprehension binds Class variable)", #comprehension_ok report_mktd1)
    val _ = assert_true ("Set Theory Rule #21 (ANSII \" in \" has surrounding spaces)", #ansii_in_ok report_mktd1)
    val _ = assert_true ("Fact 6 (personal symbol page uniqueness across core + generated instances)", #fact6_ok report_mktd1)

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

    (* Fact 3: Verify that a Binder of a variable is NOT an occurrence of it,
       and supports meaning-preserving capture-avoiding alpha-renaming *)
    val pos_binder : TypeExpr TypedVariablePosition =
      { var_name = "x", var_type = ty_Class, position = VarPos_Binder }
    val pos_bound : TypeExpr TypedVariablePosition =
      { var_name = "x", var_type = ty_Class, position = VarPos_Occurrence BoundVarOccurrence }
    val pos_free : TypeExpr TypedVariablePosition =
      { var_name = "x", var_type = ty_Class, position = VarPos_Occurrence FreeVarOccurrence }

    val _ = assert_true ("Fact 3: VarPos_Binder is NOT a variable occurrence",
                         not (is_variable_occurrence pos_binder))
    val _ = assert_true ("Fact 3: BoundVarOccurrence IS a variable occurrence",
                         is_variable_occurrence pos_bound)
    val _ = assert_true ("Fact 3: FreeVarOccurrence IS a variable occurrence",
                         is_variable_occurrence pos_free)
    val _ = assert_true ("Fact 3: Binder and bound occurrences admit meaning-preserving alpha-renaming; free occurrences do not",
                         admits_meaning_preserving_alpha_rename pos_binder andalso
                         admits_meaning_preserving_alpha_rename pos_bound andalso
                         not (admits_meaning_preserving_alpha_rename pos_free))

    val t_binder = variable_position_tooltip variable_noun_for_type pos_binder
    val t_bound  = variable_position_tooltip variable_noun_for_type pos_bound
    val t_free   = variable_position_tooltip variable_noun_for_type pos_free
    val _ = assert_true ("Fact 3 binder tooltip == 'Bound class variable x (binder)'",
                         t_binder = "Bound class variable x (binder)")
    val _ = assert_true ("Fact 3 bound tooltip == 'Bound class variable x'",
                         t_bound = "Bound class variable x")
    val _ = assert_true ("Fact 3 free tooltip == 'Free class variable x'",
                         t_free = "Free class variable x")

    (* Verify capture-avoiding alpha-renaming on polymorphic 'Type ScopedTerm *)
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
    val renamed_ok = alpha_rename_scoped_binder ("z", sample_fm)
    val renamed_capture_blocked = alpha_rename_scoped_binder ("Y", sample_fm)
    val _ = assert_true ("Alpha-renaming forall(x:Class).(x in Y) to fresh z succeeds",
                         Option.isSome renamed_ok)
    val _ = assert_true ("Alpha-renaming forall(x:Class).(x in Y) to free Y is blocked to prevent capture",
                          not (Option.isSome renamed_capture_blocked))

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
