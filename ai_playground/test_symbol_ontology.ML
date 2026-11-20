(* ========================================================================= *)
(* set_theory_prover/ai_playground/test_symbol_ontology.ML                   *)
(*                                                                           *)
(* Self-contained Poly/ML verification and demonstration of                  *)
(* ai_playground/symbol_ontology.ML.                                         *)
(* Run via:                                                                  *)
(*   poly -q --use /hostramdisk/set_theory_prover/ai_playground/test_symbol_ontology.ML </dev/null *)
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
    val report = verify_all_invariants canonical_symbols

    val _ = assert_true ("All Factbook invariants pass on canonical_symbols", #passed report)
    val _ = assert_true ("Fact 1 (no Free/Bound Class category error)", #fact1_ok report)
    val _ = assert_true ("Directive 17 (class comprehension binds Class variable)", #comprehension_ok report)
    val _ = assert_true ("Set Theory Rule #21 (ANSII \" in \" has surrounding spaces)", #ansii_in_ok report)
    val _ = assert_true ("Fact 6 (personal symbol page uniqueness with Dual/Alphabet exceptions)", #fact6_ok report)
    val _ = assert_true ("Fact 8 (hygiene operators are type-qualified at Metalevel 1)", #fact8_ok report)

    (* Fact 3: Verify Binder vs Bound vs Free tooltips *)
    val t_binder = variable_occurrence_tooltip (BinderOccurrence, VarSort_Class, "x")
    val t_bound  = variable_occurrence_tooltip (BoundUsageOccurrence, VarSort_Class, "x")
    val t_free   = variable_occurrence_tooltip (FreeOccurrence, VarSort_Class, "x")
    val _ = assert_true ("Fact 3 binder tooltip == 'Bound class variable x (binder)'",
                         t_binder = "Bound class variable x (binder)")
    val _ = assert_true ("Fact 3 bound tooltip == 'Bound class variable x'",
                         t_bound = "Bound class variable x")
    val _ = assert_true ("Fact 3 free tooltip == 'Free class variable x'",
                         t_free = "Free class variable x")
    val _ = assert_true ("Fact 3 binder color == bound color (ansi-light-yellow)",
                         variable_occurrence_color_class BinderOccurrence =
                         variable_occurrence_color_class BoundUsageOccurrence)

    (* Fact 4: Verify Metalevel 0 vs 1 yellow badges *)
    val b0 = metalevel_badge_html Metalevel0_ObjectFormula
    val b1 = metalevel_badge_html Metalevel1_SideCondition
    val _ = assert_true ("Fact 4 metalevel 0 badge contains >0<", String.isSubstring ">0<" b0)
    val _ = assert_true ("Fact 4 metalevel 1 badge contains >1<", String.isSubstring ">1<" b1)

    (* Generate Plain-Text, Markdown, HTML, and JSON directly from the algebraic datatypes *)
    fun number_list _ [] = []
      | number_list i (x :: xs) = (i, x) :: number_list (i + 1) xs
    val numbered = number_list 1 canonical_symbols
    val plain_out = String.concat (List.map render_symbol_plain_text numbered)
    val md_out    = String.concat (List.map render_symbol_markdown numbered)
    val html_out  = String.concat (List.map render_symbol_html_row numbered)
    val json_out  = "[\n" ^ String.concatWith ",\n" (List.map render_symbol_json numbered) ^ "\n]\n"

    val _ = assert_true ("Generated plain-text output is non-empty", String.size plain_out > 500)
    val _ = assert_true ("Generated Markdown output is non-empty", String.size md_out > 500)
    val _ = assert_true ("Generated HTML rows output is non-empty", String.size html_out > 500)
    val _ = assert_true ("Generated JSON output is non-empty", String.size json_out > 500)
    val _ = print ("\n--- SAMPLE PLAIN-TEXT GENERATED FROM DATATYPE (Entry 1 & 3) ---\n" ^
                   render_symbol_plain_text (1, List.nth (canonical_symbols, 0)) ^
                   render_symbol_plain_text (3, List.nth (canonical_symbols, 2)))
  in
    OS.Process.exit OS.Process.success
  end;
