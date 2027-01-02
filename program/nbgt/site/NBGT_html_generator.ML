(* program/nbgt/site/NBGT_html_generator.ML: the pages and data files of NBGT, in the layout of the MKTD
   systems (MKTD2_html_generator.ML): index, outline (.html and .txt), entries, one page per
   primitive, abbreviation, rule, axiom and theorem, and NBGT_library.json. Everything is printed
   from program/nbgt/; each axiom schema and rule is shown by running it, each theorem is a value of the pedestal's
   abstract type. Needs no MKTD pedestal. Published by tools/publish_pages.py (owner NBGT): the
   record pages are written at their published addresses NBGT/<kind>/<name>.html.
   Design of NBGT: program/nbgt/nbgt_pedestal.ML.dev.md.
   Run through nbgt/site/export_NBGT.ML: bash tools/export_site.sh --only NBGT *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "shared/html/class_abbreviations.ML";
use "nbgt/nbgt_pedestal.ML";
use "nbgt/nbgt_deduction.ML";
use "nbgt/nbgt_print.ML";
use "nbgt/nbgt_reader.ML";
use "nbgt/nbgt_theorems.ML";

local
  open NBGTLanguage MinimalSystemPages
  val generator = "set_theory_prover/program/nbgt/site/NBGT_html_generator.ML"

  (* the axioms of logic and the two rules: a schema in letters, and an instance computed by the
     pedestal. p, q, r stand for formulas; x for a variable; s, t for terms. *)
  val (a, b, c, x) = (v "a", v "b", v "c", v "x")
  val (p, q, r) = (mem a b, mem b c, mem a c)
  fun imp a b = "(" ^ a ^ " " ^ s_impl ^ " " ^ b ^ ")"
  fun forall x a = g_for_all ^ x ^ ". " ^ a
  val logic_axioms =
    let open NBGTPedestal in
      [("weakening", "every true formula follows from any formula", imp "p" (imp "q" "p"), weakening p q),
       ("frege", "an implication distributes over a common premise",
        imp (imp "p" (imp "q" "r")) (imp (imp "p" "q") (imp "p" "r")), frege p q r),
       ("double_negation", "classical logic: a formula that is not false is true",
        imp (imp (imp "p" s_bot) s_bot) "p", double_negation p),
       ("instantiation", "what holds for all classes holds for the class named by any term t",
        imp ("(" ^ forall "x" "p" ^ ")") "p[t/x]", instantiation "x" (mem x b) (upair a c)),
       ("quantified_implication", "the premise moves out of the quantifier, if x is not free in it",
        imp (forall "x" (imp "p" "q")) (imp "p" (forall "x" "q")) ^ ", x not free in p",
        quantified_implication "x" r (mem x b)),
       ("refl", "equality is reflexive", "t = t", refl (inter a b)),
       ("leibniz", "equal classes satisfy the same formulas",
        imp "s = t" (imp "p[s/x]" "p[t/x]"), leibniz "x" (mem x c) a (compl b))]
    end
  val inference_rules =
    let
      open NBGTPedestal
      val ab_c = refl a
      val premise = weakening (concl ab_c) q
    in
      [("mp", "modus ponens", "from p and " ^ imp "p" "q" ^ " infer q", [premise, ab_c], mp premise ab_c),
       ("gen", "generalisation; a theorem has no hypotheses, so every variable may be generalised",
        "from p infer " ^ forall "x" "p" ^ ", for every variable x", [ab_c], gen "a" ab_c)]
    end

  val primitives =
    [("falsity", Bot, "falsity"), ("membership", mem a b, "membership, the only predicate"),
     ("equality", eq a b, "equality"), ("implication", Imp (p, q), "implication"),
     ("forall", all "x" (mem x a), "for all classes")]
  (* what each function symbol names; its axioms say it exactly *)
  fun symbol_meaning g =
    case g of
      "upair" => "unordered pair: the sets among a and b"
    | "mem_rel" => "the membership relation: the pairs of sets (x, y) with x in y"
    | "inter" => "intersection"
    | "compl" => "complement: the sets that are not in a"
    | "dom" => "domain of a relation"
    | "cross_v" => "the product of a with the universal class"
    | "circ" => "circular permutation of the triples in a"
    | "transp" => "transposition of the last two components of the triples in a"
    | "image" => "the image of the class b under the relation a"
    | "union" => "the union of the members of a"
    | "power" => "the class of the subsets of a"
    | "omega" => "the set of natural numbers: the least inductive class"
    | "choice" => "global choice: a member of a, for every nonempty set a"
    | "universe" => "the least set universe that contains the set a (Tarski)"
    | _ => raise Fail ("symbol_meaning: " ^ g)

  val symbol_records = records_of 2 (List.map (fn (name, f, meaning) => fn num =>
    {kind = "Symb", folder = "symbols", badge = ("badge-def", "Primitive formula"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Form", formula_cell (NBGTPrint.formula f))],
     text = NBGTPrint.formula f}) primitives @
    List.map (fn (g, n) => fn num =>
      let val form = NBGTPrint.show_term (App (g, List.take ([a, b], n))) in
        {kind = "Symb", folder = "symbols", badge = ("badge-def", "Function symbol"), num = num, name = g,
         fields = [("Meaning", html_escape (symbol_meaning g)), ("Arity", Int.toString n),
                   ("Form", formula_cell form)],
         text = form}
      end) functions)
  val definition_records = records_of 3
    (List.map (definition "term") (ListPair.zip (List.map #name term_abbreviations, NBGTPrint.term_definitions)) @
     List.map (definition "formula") (ListPair.zip (List.map #name abbreviations, NBGTPrint.definitions)))
  fun checked_by name = ("Checked", "The example was computed by the pedestal function " ^
                                    shown ("NBGTPedestal." ^ name) ^ " when this page was generated.")
  val logic_records = records_of 4 (List.map (fn (name, meaning, schema, instance) => fn num =>
    {kind = "Axm", folder = "logic", badge = ("badge-axiom", "Axiom schema of logic"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Schema", formula_cell schema),
               ("Example instance", formula_cell (NBGTPrint.theorem instance)), checked_by name],
     text = schema}) logic_axioms)
  val axiom_records = records_of 5 (List.map (fn (name, a) => fn num =>
    {kind = "Axm", folder = "axioms", badge = ("badge-axiom", "Axiom of NBG with Tarski's axiom"), num = num,
     name = name, fields = [("Statement", formula_cell (NBGTPrint.formula a))],
     text = NBGTPrint.formula a}) axioms)
  val rule_records = records_of 1 (List.map (fn (name, meaning, schema, premises, result) => fn num =>
    {kind = "Rul", folder = "rules", badge = ("badge-def", "Inference rule"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Rule", formula_cell schema),
               ("Example premises", String.concatWith htBr (List.map (formula_cell o NBGTPrint.theorem) premises)),
               ("Example result", formula_cell (NBGTPrint.theorem result)), checked_by name],
     text = schema}) inference_rules)
  (* in the order of the pages *)
  fun theory_axioms_of name =
    let val used = NBGTProof.axioms_of (#2 (valOf (List.find (fn (n, _) => n = name) NBGTTheorems.proofs)))
    in List.filter (fn a => List.exists (fn u => u = a) used) (List.map #1 axioms) end
  fun theorem_entry (name, th) num =
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Statement", formula_cell (NBGTPrint.theorem th)),
               ("Pedestal check", "A value of the abstract type " ^ shown "NBGTPedestal.thm" ^
                                ", built only by modus ponens and generalisation from the axioms when this page was generated."),
               axioms_used (theory_axioms_of name),
               ("Proof", shown "program/nbgt/theorems.nbgt")],
     text = NBGTPrint.theorem th}
  fun theorem_named n = (n, #2 (valOf (List.find (fn (m, _) => m = n) NBGTTheorems.theorems)))
  val theory_file = "nbgt/theorems.nbgt"
  val theorem_sections = parts_of_section 6
    (List.map (fn (title, names) => (title, List.map (theorem_entry o theorem_named) names)) (titled_parts ["theorem"] theory_file))
  val comments =
    comments_of ["theorem"] theory_file @
    List.map (fn (n, m) => (n, [as_sentence m]))
      (List.map (fn (g, _) => (g, symbol_meaning g)) functions @ ClassAbbreviations.meanings @ List.map (fn (n, _, m) => (n, m)) primitives @
       List.map (fn (n, m, _, _) => (n, m)) logic_axioms @ List.map (fn (n, m, _, _, _) => (n, m)) inference_rules)
  fun remarks name = case List.find (fn (n, _) => n = name) comments of SOME (_, said) => said | NONE => []
  val sections =
    [("Inference rules", rule_records), ("Language", symbol_records), ("Abbreviations", definition_records),
     ("Axioms of logic", logic_records), ("Axioms of NBG with Tarski's axiom", axiom_records),
     ("Theorems", [])] @ theorem_sections

  val about =
    htP (nameNBGT ^ " is a minimal proof checker for von Neumann-Bernays-G&ouml;del class theory " ^
         "in its finite axiomatisation, with the axiom of Tarski. It is a small system: " ^
         "classical first-order logic with equality over one sort, classes, in Hilbert style: seven axiom " ^
         "schemas of logic and two inference rules, modus ponens and generalisation; the only predicate is membership " ^
         "and the terms are variables and applications of " ^ Int.toString (List.length functions) ^
         " function symbols (unordered pair, intersection, complement, global choice, universe, ...), " ^
         "each specified by axioms about its terms, so no axiom says that some class exists. It shares no code with " ^
         String.concatWith ", " (List.filter (fn s => s <> nameNBGT) all_systems) ^ ".") ^
    htP ("It is predicative: there is no axiom schema, and class existence follows only from the finitely many " ^
         "axioms, so it does not have the full class comprehension of Morse-Kelley. No equivalence with the " ^
         "other systems is claimed.") ^
    htP ("Axioms: the finite axiomatisation of G&ouml;del and Bernays as presented in " ^
         htAA [htAttr "href" "https://en.wikipedia.org/wiki/Von_Neumann%E2%80%93Bernays%E2%80%93G%C3%B6del_set_theory"]
           "Wikipedia" ^ ", with Kuratowski pairs, global choice and the axiom of Tarski. Pedestal: " ^
         shown "program/nbgt/nbgt_pedestal.ML" ^ ".")
  (* [WHY] Every recorded Hilbert proof DAG in NBGT.nbgt is replayed through NBGTPedestal before
     publication (#8482, decision mktd3/outline-downloads), so the steps match the checked theorem. *)
  val () = List.app (fn (name, pr) =>
    if NBGTPedestal.concl (NBGTProof.replay pr) = NBGTProof.concl pr then ()
    else raise Fail ("NBGT.nbgt: proof replay mismatch for " ^ name)) NBGTTheorems.proofs
  val nbgt_source = NBGTPrint.source_file NBGTTheorems.proofs
  (* where the signs lead (shared/html/sign_links.ML) *)
  val signs =
    let val {signs, quantifiers, exists} = SignLinks.class_signs {connective = SignLinks.abbreviated, forall_in = "", forall_sets = "", exists_in = ""}
    in SignLinks.link
         {signs = signs @ [(s_bin_inter, "n+", MarkedSigns.Entry "inter", "intersection"), (s_complement, "compl ", MarkedSigns.Entry "compl", "complement"),
                          (s_times, "*", MarkedSigns.Entry "cross_v", "product with the universal class")], quantifiers = quantifiers, exists = exists,
          names = fn "E" => SOME "mem_rel" | "V" => SOME "universal_class" | "U" => SOME "universe" | w => SOME w,
          constants = ["E", "V"], brackets = {class = "", pair = "upair", single = "singleton", image = "image"}}
    end
in
  val _ = publish_with (with_sections signs NBGTTheorems.discouraged 6 remarks) {system = nameNBGT, generator = generator, source = "program/nbgt/",
                   source_text = SOME nbgt_source,
                   subtitle = "NBG class theory with the axiom of Tarski", about = about,
                   articles = ["syntax", "rules", "model"],
                   citations = List.map (fn (name, pr) => (name, NBGTProof.axioms_of pr)) NBGTTheorems.proofs, sections = sections}
end;
