(* program/base/site/BASE_html_generator.ML: the pages and data files of BASE, in the layout of
   shared/html/minimal_system_pages.ML (shared with NBGT). Everything is printed from program/base/; each
   rule is shown by running it, each theorem is a value of the pedestal's abstract type.
   Design of BASE: program/base/base_pedestal.ML.dev.md.
   Run through base/site/export_BASE.ML: bash tools/export_site.sh --only BASE *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "shared/html/class_abbreviations.ML";
use "base/base_pedestal.ML";
use "base/base_axioms_used.ML";
use "base/base_deduction.ML";
use "base/base_theorems.ML";
use "base/base_print.ML";
use "base/base_trees.ML";
use "base/base_prover.ML";
use "base/class_prover.ML";
use "base/base_library.ML";
use "base/base_syntax.ML";
use "base/base_reader.ML";
use "base/base_pairs.ML";
use "base/base_inference.ML";
use "base/base_files.ML";

local
  open BaseLanguage MinimalSystemPages
  val (a, b, x) = (v "a", v "b", v "x")
  fun imp a b = "(" ^ a ^ " " ^ s_impl ^ " " ^ b ^ ")"

  val logic_meaning =
    [("weakening", "every true formula follows from any formula"),
     ("frege", "an implication distributes over a common premise"),
     ("double_negation", "classical logic: a formula that is not false is true"),
     ("instantiation", "what holds for all classes holds for the class y; a rule puts any term for y"),
     ("quantified_implication", "the premise moves out of the quantifier; P has no argument, so it cannot contain x"),
     ("refl", "equality is reflexive"),
     ("leibniz", "equal classes satisfy the same formulas")]
  val axiom_meaning =
    [("extensionality", "classes with the same elements are equal"),
     ("comprehension_elim", "every element x of {y | F(y)} satisfies F(x); F may quantify over all classes"),
     ("comprehension_intro", "every set x with F(x) is an element of {y | F(y)}; F may quantify over all classes"),
     ("set_exists", "some set exists; with tarski it gives the empty set and an infinite set"),
     ("replacement", "the image of a set under a single-valued class is a set"),
     ("union_set", "the union of a set is a set"),
     ("regularity", "every nonempty class has an element disjoint from it"),
     ("global_choice", "the choice term picks an element of every nonempty set"),
     ("tarski", "every set is an element of a set that is a universe")]
  fun meaning table name =
    case List.find (fn (n, _) => n = name) table of
      SOME (_, m) => m | NONE => raise Fail ("BASE generator: no meaning of " ^ name)

  val inference_rules =
    let
      open BasePedestal
      val refl = axiom "refl"
      val premise = inst_meta "P" [] (eq x x) (axiom "weakening")
    in
      [("mp", "modus ponens", "from p and " ^ imp "p" "q" ^ " infer q", [premise, refl], mp premise refl),
       ("gen", "generalisation; a theorem has no hypotheses, so every variable may be generalised",
        "from p infer " ^ g_for_all ^ "x. p, for every variable x", [refl], gen "x" refl),
       ("inst_term", "each theorem holds for every value of its free names",
        "from p infer p[t/x], for every term t; t may have free variables. No variable of t is captured: " ^
        "the bound variables of p are renamed where necessary, so the condition that t is free for x in p is not needed",
        [refl], inst_term "x" (upair a b) refl),
       ("inst_meta", "each theorem holds for every formula in place of a metavariable",
        "from p infer p with q[t1/x1, ..., tn/xn] in place of each F(t1, ..., tn), q a well-formed formula, " ^
        "x1, ..., xn distinct, F with n arguments wherever it occurs in p",
        [axiom "comprehension_elim"], BasePedestal.inst_meta "F" ["x"] (neg (mem x x)) (axiom "comprehension_elim"))]
    end

  val primitives =
    [("falsity", BasePrint.formula Bot, "falsity"),
     ("membership", BasePrint.formula (mem a b), "membership, the only predicate"),
     ("equality", BasePrint.formula (eq a b), "equality"),
     ("implication", BasePrint.formula (Imp (mP, mQ)), "implication"),
     ("forall", BasePrint.formula (all "x" (mF x)), "for all classes"),
     ("class_term", BasePrint.show_term (class "x" (mF x)), "the class of the sets x with F(x)"),
     ("choice", BasePrint.show_term (choice a), "global choice: an element of a, for every nonempty set a")]

  val symbol_records = records_of 2 (List.map (fn (name, form, meaning) => fn num =>
    {kind = "Symb", folder = "symbols", badge = ("badge-def", "Primitive"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Form", formula_cell form)], text = form}) primitives)
  (* the library and the model of inference add their own abbreviations to those of the pedestal;
     the names of single axiom schemes are used in definitions only *)
  fun terms_with new = term_abbreviations @ new
  fun preds_with new = abbreviations @ new
  val library_theorem = BasePrint.theorem_with (terms_with (!BaseLibrary.new_terms)) (preds_with (!BaseLibrary.new_preds))
  val inference_theorem =
    BasePrint.theorem_with (terms_with BaseInference.term_definitions) (preds_with BaseInference.definitions)
  fun definition_entries new_terms new_preds =
    let
      val (terms, preds) = (terms_with new_terms, preds_with new_preds)
      fun new known kind abbrs sides = List.map (definition kind)
        (ListPair.zip (abbrs, List.drop (sides, List.length known)))
    in new term_abbreviations "term" (List.map #name new_terms) (BasePrint.term_definitions_of terms preds) @
       new abbreviations "formula" (List.map #name new_preds) (BasePrint.definitions_of terms preds) end
  val definition_records = records_of 3
    (List.map (definition "term")
       (ListPair.zip (List.map #name term_abbreviations, BasePrint.term_definitions_of term_abbreviations abbreviations)) @
     List.map (definition "formula")
       (ListPair.zip (List.map #name abbreviations, BasePrint.definitions_of term_abbreviations abbreviations)))
  (* the definitions of the library by name: a definition and the theorems about it stand in one section *)
  val library_definitions = ListPair.zip (List.map #name (!BaseLibrary.new_terms) @ List.map #name (!BaseLibrary.new_preds),
                                          definition_entries (!BaseLibrary.new_terms) (!BaseLibrary.new_preds))
  fun defined_as g = #2 (valOf (List.find (fn (h, _) => h = g) library_definitions))
  fun axiom_records folder badge table (name, p) num =
    {kind = "Axm", folder = folder, badge = ("badge-axiom", badge), num = num, name = name,
     fields = [("Meaning", html_escape (meaning table name)), ("Statement", formula_cell (BasePrint.formula p))],
     text = BasePrint.formula p}
  val logic_records = records_of 4 (List.map (axiom_records "logic" "Axiom of logic" logic_meaning) logic_axioms)
  val theory_records = records_of 5 (List.map
    (axiom_records "axioms" "Axiom of MK with Tarski's axiom" axiom_meaning) axioms)
  val rule_records = records_of 1 (List.map (fn (name, meaning, schema, premises, result) => fn num =>
    {kind = "Rul", folder = "rules", badge = ("badge-def", "Inference rule"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Rule", formula_cell schema),
               ("Example premises", String.concatWith htBr (List.map (formula_cell o BasePrint.theorem) premises)),
               ("Example result", formula_cell (BasePrint.theorem result)),
               ("Checked", "The example was computed by the pedestal function " ^ shown ("BasePedestal." ^ name) ^
                           " when this page was generated.")],
     text = schema}) inference_rules)
  fun theorem_entries (file, show, theorems) = List.map (fn (name, th) => fn num =>
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Statement", formula_cell (show th)),
               ("Pedestal check", "A value of the abstract type " ^ shown "BasePedestal.thm" ^
                                ", built only by the pedestal's axioms and rules when this page was generated."),
               axioms_used (List.filter (fn n => List.exists (fn (m, _) => m = n) axioms) (BasePedestal.axioms_used th)),
               ("Proof", shown ("program/base/" ^ file))],
     text = show th}) theorems
  val theorem_sections = parts_of_section 6
    (List.map (fn {file, title, defined, theorems} => (title, List.map defined_as defined @ theorem_entries (file, library_theorem, theorems)))
       BaseFiles.written @
     [("A coded first-order logic",
       definition_entries BaseInference.term_definitions (BaseInference.scheme_definitions @ BaseInference.definitions) @
       theorem_entries (#1 BaseFiles.computed, inference_theorem, #2 BaseFiles.computed))])
  val comments =
    List.concat (List.map (fn {file, ...} => comments_of ["theorem", "define", "predicate"] ("base/" ^ file)) BaseFiles.written) @
    List.map (fn (n, m) => (n, [as_sentence m]))
      (ClassAbbreviations.meanings @ logic_meaning @ axiom_meaning @ List.map (fn (n, m, _, _, _) => (n, m)) inference_rules @ List.map (fn (n, _, m) => (n, m)) primitives)
  (* [WHY] The coded logic has an abbreviation with the name of a primitive, forall, and a comment is found by the name. *)
  fun remarks name =
    if List.exists (fn {name = n, ...} => n = name) BaseInference.term_definitions then [] else
    case List.find (fn (n, _) => n = name) comments of SOME (_, said) => said | NONE => []

  val about =
    htP (nameBASE ^ " is a minimal proof checker for Morse-Kelley class theory with global choice and the axiom of " ^
         "Tarski, the core that " ^ nameMKTD1A ^ ", " ^ nameMKTD2 ^ " and " ^ nameMKTD3 ^ " extend. It has " ^ Int.toString (List.length logic_axioms) ^
         " axioms of logic, " ^ Int.toString (List.length axioms) ^ " axioms of the theory, " ^
         Int.toString (List.length inference_rules) ^ " inference rules and no axiom schema: each axiom is a single " ^
         "formula, and where a schema would vary over formulas it has a " ^
         htAA [htAttr "href" "glossary/base.html#metavariable"] "metavariable" ^ ", for which " ^
         "a rule puts any formula: P, Q and R stand for formulas, F(a) for a formula about a. They are letters " ^
         "of the axioms, not symbols of the language. So class comprehension, over all formulas, is two axioms.") ^
    htP ("The terms are variables, class terms, and the global choice term. All other notions are abbreviations " ^
         "that expand to these, so a definition adds no principle. There is no antiquotation. It shares no code " ^
         "with the pedestals of the other systems.") ^
    htP ("No axiom is a conjunction: several short axioms are stated in place of a long one. The axiom set_exists " ^
         "gives a first set; that the empty class is a set and that omega is a set are theorems.") ^
    htP ("Pedestal: " ^ shown "program/base/base_pedestal.ML" ^ ".")
  (* where the signs lead (shared/html/sign_links.ML) *)
  val signs =
    let val {signs, quantifiers, exists} = SignLinks.class_signs {connective = SignLinks.abbreviated, forall_in = "", forall_sets = "", exists_in = ""}
    in SignLinks.link
         {signs = signs, quantifiers = quantifiers, exists = exists,
          names = fn "V" => SOME "universal_class" | w => SOME w,
          constants = ["V", "falsum"], brackets = {class = "class_term", pair = "upair", single = "singleton", image = "image"}}
    end
in
  val _ = publish_with (with_sections signs BaseTheorems.discouraged 6 remarks)
    {system = nameBASE, generator = "set_theory_prover/program/base/site/BASE_html_generator.ML",
     source = "program/base/", source_text = NONE,
     subtitle = "Morse-Kelley class theory with the axiom of Tarski", about = about,
     articles = ["syntax", "rules", "model"], citations = [],   (* the pedestal keeps no proofs *)
     sections = [("Inference rules", rule_records), ("Language", symbol_records), ("Abbreviations", definition_records),
                 ("Axioms of logic", logic_records), ("Axioms of MK with Tarski's axiom", theory_records),
                 ("Theorems", [])] @ theorem_sections}
end;
