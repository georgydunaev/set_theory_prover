(* program/mktds/site/MKTDS_html_generator.ML: the pages and data files of MKTDS, in the layout of the other small systems
   (shared/html/minimal_system_pages.ML). Everything is printed from program/mktds/: definitions and axioms are the
   values of the kernel, each theorem and theorem scheme is a value of its abstract type.
   Run through mktds/site/export_MKTDS.ML: bash tools/export_site.sh --only MKTDS *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "mktds/mktds_all.ML";

local
  open MKTDSLanguage MinimalSystemPages
  structure P = MKTDSPrint
  val generator = "set_theory_prover/program/mktds/site/MKTDS_html_generator.ML"
  val (x, y) = (MV "x", MV "y")
  val (formula_p, formula_q) = (Meta ("P", Form), Meta ("Q", Form))
  val (s, t) = (Meta ("S", Term), Meta ("T", Term))
  fun conditions cs = if null cs then [] else [("Side conditions", String.concatWith htBr (List.map html_escape (P.phrases cs)))]
  fun scheme_kind kind is_scheme = if is_scheme then kind ^ "Sch" else kind

  val (h, thus) = ("H", " " ^ s_derives ^ " ")
  fun judgement hs p = h ^ (if hs = "" then "" else ", " ^ hs) ^ thus ^ p
  val (p, q) = (P.scope formula_p, P.scope formula_q)
  val all_p = P.scope (all x formula_p)
  val rules =
    [("assume", "a formula follows from itself", p ^ thus ^ p),
     ("impI", "an assumption becomes a premise", "from " ^ judgement p q ^ " infer " ^ judgement "" (P.scope (imp formula_p formula_q))),
     ("impE", "modus ponens; the assumptions of both theorems are kept",
      "from " ^ judgement "" (P.scope (imp formula_p formula_q)) ^ " and " ^ judgement "" p ^ " infer " ^ judgement "" q),
     ("allI", "generalisation", "from " ^ judgement "" p ^ " infer " ^ judgement "" all_p ^ ", if x is not free in H"),
     ("allE", "what holds for all classes holds for the class T",
      "from " ^ judgement "" all_p ^ " infer " ^ judgement "" (P.scope (Sub (formula_p, t, x))) ^ ", if T is free for x in P"),
     ("definition", "the sentence that defines a function or predicate symbol is a theorem; its bound variables may be named freely",
      s_derives ^ " the definition of a function or predicate symbol"),
     ("unfold_scheme", "a connective or quantifier implies its definition",
      "D" ^ thus ^ "the right side of the definition scheme of D, if its side conditions hold"),
     ("fold_scheme", "the definition of a connective or quantifier implies it",
      "the right side of the definition scheme of D" ^ thus ^ "D, under the same side conditions"),
     ("instantiate", "an instance of a theorem scheme: variables, class terms and formulas are put for its metavariables",
      "from a theorem scheme infer its instance; the side conditions of the instance stay open, also those that hold"),
     ("discharge", "a side condition that is proved is removed",
      "from a theorem with the open side condition C, and the theorem that says that C holds, infer the theorem without C")]
  val rule_records = records_of 1 (List.map (fn (name, meaning, text) => fn num =>
    {kind = "Rul", folder = "rules", badge = ("badge-def", "Inference rule"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Rule", formula_cell text), ("Kernel function", shown ("MKTDSKernel." ^ name))],
     text = text}) rules)
  val condition_records = records_of 2 (List.map (fn (name, meaning, c, formula) => fn num =>
    {kind = "Symb", folder = "conditions", badge = ("badge-def", "Side condition"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Form", formula_cell (P.condition c)),
               ("As a formula", html_escape formula)],
     text = P.condition c})
    [("Distinct", "two variables of a scheme stand for different names", Distinct (x, y),
      "The codes of the two names are not equal."),
     ("NotFree", "a variable does not occur free in a term or formula", NotFree (x, formula_p),
      "NotFreeIn, defined in the theory, of the codes of the variable and of the expression."),
     ("FreeFor", "no variable of the term gets bound when the term is put for x", FreeFor (t, x, formula_p),
      "FreeForIn, defined in the theory, of the codes of the term, of the variable and of the expression.")])
  fun def_name name = "def_" ^ name
  (* the languages of terms and of formulas: the primitive symbols, then the defined ones *)
  fun language sec sort primitive =
    let
      fun symbol (name, e, classification, about) = fn num =>
        let val form = P.scope e in
          {kind = "Symb", folder = "symbols", badge = ("badge-def", classification), num = num, name = name,
           fields = about @ [("Form", formula_cell form)], text = form}
        end
      fun defined ({name, vars, args, ...} : definition) =
        symbol (name, Node (name, List.map MV vars, List.map Meta args), "Defined symbol",
                [("Defined by", htAA [htAttr "href" ("../definitions/" ^ def_name name ^ ".html")] (shown (def_name name)))])
    in
      records_of sec
        (List.map (fn (name, e, meaning) => symbol (name, e, "Primitive symbol", [("Meaning", html_escape meaning)])) primitive @
         List.map defined (List.filter (fn d => #result d = sort) (MKTDSKernel.definitions ())))
    end
  val term_records = language 3 Term
    [("class_term", class x formula_p, "the class of the sets x that satisfy P"),
     ("choice", choice t, "global choice: an element of T, for every nonempty set T")]
  val formula_records = language 4 Form
    [("falsity", bot (), "falsity"), ("membership", mem s t, "membership"),
     ("equality", eq s t, "equality"), ("implication", imp formula_p formula_q, "implication"),
     ("forall", all x formula_p, "for all classes")]
  (* a sentence for a function or predicate symbol, a scheme for a connective or quantifier *)
  val definition_records = records_of 5 (List.map (fn d : definition => fn num =>
    let
      val scheme = is_scheme d
      val (fields, text) =
        if scheme then
          let val (left, right) = P.scheme_sides d val cs = MKTDSKernel.scheme_conditions d
          in ([("Defined symbol", formula_cell left), ("Stands for", formula_cell right)] @ conditions cs,
              P.under cs (left ^ " := " ^ right)) end
        else
          let val sentence = P.scope (MKTDSKernel.concl (MKTDSKernel.definition (#name d) (P.bound_names d)))
          in ([("Statement", formula_cell sentence)], sentence) end
    in {kind = scheme_kind "Def" scheme, folder = "definitions",
        badge = ("badge-def", if scheme then "Definition scheme" else "Definition"), num = num, name = def_name (#name d),
        fields = fields, text = text} end) (MKTDSKernel.definitions ()))
  fun meaning name =
    case name of
      "double_negation" => "classical logic: a formula that is not false is true"
    | "refl" => "equality is reflexive"
    | "leibniz" => "equal classes satisfy the same formulas"
    | "comprehension_elim" => "every element of {x | P} satisfies P; P may quantify over all classes"
    | "comprehension_intro" => "every set that satisfies P is an element of {x | P}; P may quantify over all classes"
    | "extensionality" => "classes with the same elements are equal"
    | "set_exists" => "some set exists; with tarski it gives the empty set and an infinite set"
    | "replacement" => "the image of a set under a single-valued class is a set"
    | "union" => "the union of a set is a set"
    | "regularity" => "a nonempty class has an element disjoint from it"
    | "global_choice" => "the choice term picks an element of every nonempty set"
    | "tarski" => "every set is an element of a set that is a universe"
    | _ => raise Fail ("MKTDS generator: no meaning of " ^ name)
  val axiom_records = records_of 6 (List.map (fn (name, cs, p) => fn num =>
    let val scheme = not (null (metas p)) in
      {kind = scheme_kind "Axm" scheme, folder = "axioms",
       badge = ("badge-axiom", if scheme then "Axiom scheme" else "Axiom"), num = num, name = name,
       fields = [("Meaning", html_escape (meaning name)), ("Statement", formula_cell (P.scope p))] @ conditions cs,
       text = P.under cs (P.scope p)}
    end) MKTDSKernel.axioms)
  val checked = ("Kernel check", "A value of the abstract type " ^ shown "MKTDSKernel.thm" ^ ", made when this page was generated.")
  val proof = ("Proof", shown "program/mktds/mktds_theorems.ML")
  val scheme_records = records_of 7 (List.map (fn {name, meaning, theorem} : MKTDSTheorems.scheme => fn num =>
    {kind = "ThmSch", folder = "theorem_schemes", badge = ("badge-theorem", "Theorem scheme"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Statement", formula_cell (P.scope (MKTDSKernel.concl theorem)))] @
              conditions (MKTDSKernel.conds theorem) @ [checked, proof],
     text = P.theorem theorem}) MKTDSTheorems.schemes)
  fun used (name, cs) =
    htP (htAA [htAttr "href" ("../theorem_schemes/" ^ name ^ ".html")] (shown name) ^
         (if null cs then "" else ", side conditions proved:")) ^
    (if null cs then "" else htUl (String.concat (List.map (htLi o html_escape) (P.phrases cs))))
  val theorem_records = records_of 8 (List.map (fn {name, meaning, uses, theorem} : MKTDSTheorems.entry => fn num =>
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Statement", formula_cell (P.theorem theorem))] @
              (if null uses then [] else [("Theorem schemes used", String.concat (List.map used uses))]) @ [checked, proof],
     text = P.theorem theorem}) MKTDSTheorems.entries)

  val about =
    htP (nameMKTDS ^ " is Morse-Kelley class theory with global choice and the axiom of Tarski, written with schemes: axioms " ^
         "and theorems may contain metavariables for variables, class terms and formulas. The S stands for schematic. " ^
         "It has no quotation and no antiquotation.") ^
    htP ("The languages of terms and formulas contain the usual constants, function and predicate symbols, connectives and quantifiers. " ^
         "One sentence defines each constant, function symbol and predicate symbol. Only the definition of a connective or quantifier is a " ^
         "scheme, because its arguments are formulas. In the outline Sch marks a scheme: DefSch, AxmSch, ThmSch.") ^
    htP ("A " ^ htEm "theorem scheme" ^ " says that each of its instances is a theorem, if the side conditions of the instance hold. " ^
         "A " ^ htEm "theorem" ^ " has no metavariables. A proof of a theorem may use a theorem scheme; it counts when each side condition of " ^
         "the instance is proved. The kernel turns a side condition into a formula of the same theory, about codes of variables, terms and formulas, " ^
         "and a theorem with this formula removes it. In a step by a rule or an axiom the kernel decides the condition itself.") ^
    htP ("Bound variables have names, as on paper. Kernel: " ^ shown "program/mktds/mktds_kernel.ML" ^ ".")
in
  val _ = publish {system = nameMKTDS, generator = generator, source = "program/mktds/", source_text = NONE,
                   subtitle = "Morse-Kelley class theory with schemes, without quotation", about = about, articles = [],
                   sections = [("Inference rules", rule_records), ("Side conditions", condition_records),
                               ("Language of terms", term_records), ("Language of formulas", formula_records), ("Definitions", definition_records),
                               ("Axioms", axiom_records), ("Theorem schemes", scheme_records), ("Theorems", theorem_records)]}
end;
