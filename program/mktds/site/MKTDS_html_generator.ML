(* program/mktds/site/MKTDS_html_generator.ML: the pages and data files of MKTDS, in the layout of the other small systems
   (shared/html/minimal_system_pages.ML). Everything is printed from program/mktds/: definitions and axioms are the
   values of the pedestal, each theorem and theorem scheme is a value of its abstract type.
   Run through mktds/site/export_MKTDS.ML: bash tools/export_site.sh --only MKTDS *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "mktds/site/mktds_signs.ML";
(* [WHY] loaded as libraries, so that mktds_all.ML does not load the pedestal again without the record *)
val use = Libraries.load;
use "mktds/mktds_pedestal.ML";
use "mktds/mktds_axioms_used.ML";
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
  val (p, q) = (P.operand formula_p, P.operand formula_q)
  val all_p = P.operand (all x formula_p)
  fun derives e = judgement "" (P.operand e)
  (* [WHY] (operator, 2026-12-26) a sequent inside a rule stands in parentheses, as in the outline of MKTD1A *)
  fun inside judgement = "(" ^ judgement ^ ")"
  fun rule premises conclusion = "from " ^ String.concatWith " and " (List.map inside premises) ^ " infer " ^ inside conclusion
  val (falsity, r) = (P.operand (bot ()), "R")
  val a = Meta ("A", Term)
  fun sy s es = Node (s, [], es)
  fun bi s es = Node (s, [x], es)
  fun neg p = sy "Not" [p]
  fun conj p q = sy "And" [p, q]
  fun disj p q = sy "Or" [p, q]
  fun iff p q = sy "Iff" [p, q]
  fun ex x p = Node ("Ex", [x], [p])
  fun set t = sy "isSet" [t]
  val one = bi "ExUnique" [formula_p]
  val (all_set, all_in, ex_in) = (bi "AllSet" [formula_p], bi "AllIn" [a, formula_p], bi "ExIn" [a, formula_p])
  val at_t = Sub (formula_p, t, x)
  val free = ", if T is free for x in P"
  fun fresh places = ", if x is not free in " ^ places
  (* the members of a list of any length: P1, ..., Pn, with the signs of MKTD1A *)
  fun at i = "P" ^ (case i of "1" => s_sub_1 | "k" => g_latin_subscript_small_k | _ => g_latin_subscript_small_n)
  fun each f = f "1" ^ ", ..., " ^ f "n"
  val ps = each at
  fun ands ps = s_conj ^ "[" ^ ps ^ "]"
  fun ors ps = s_disj ^ "[" ^ ps ^ "]"
  val a_member = ", if 1 " ^ g_less_than_or_equal_to ^ " k " ^ g_less_than_or_equal_to ^ " n"
  (* the connective or quantifier to which the rule belongs, or ""; name; explanation; rule *)
  val rules =
    [("", "assume", "a formula follows from itself", p ^ thus ^ p),
     ("implication", "impI", "an assumption becomes a premise", rule [judgement p q] (judgement "" (P.operand (imp formula_p formula_q)))),
     ("implication", "impE", "modus ponens; the assumptions of both theorems are kept",
      rule [judgement "" (P.operand (imp formula_p formula_q)), judgement "" p] (judgement "" q)),
     ("forall", "allI", "generalisation", rule [judgement "" p] (judgement "" all_p) ^ ", if x is not free in H"),
     ("forall", "allE", "what holds for all classes holds for the class T",
      rule [judgement "" all_p] (judgement "" (P.operand (Sub (formula_p, t, x)))) ^ ", if T is free for x in P"),
     ("negation", "notI", "if falsity follows from an assumption, the negation of the assumption is proved", rule [judgement p falsity] (derives (neg formula_p))),
     ("negation", "notE", "a formula and its negation give falsity", rule [derives (neg formula_p), derives formula_p] (derives (bot ()))),
     ("conjunction", "andI", "a conjunction is proved by its members; the conjunction of no formulas is proved without premises",
      "from " ^ each (fn i => inside (judgement "" (at i))) ^ " infer " ^ inside (judgement "" (ands ps))),
     ("conjunction", "andE", "a member of a conjunction", rule [judgement "" (ands ps)] (judgement "" (at "k")) ^ a_member),
     ("disjunction", "orI", "a disjunction is proved by one of its members", rule [judgement "" (at "k")] (judgement "" (ors ps)) ^ a_member),
     ("disjunction", "orE", "proof by cases, one for each member; from the disjunction of no formulas every formula follows",
      "from " ^ inside (judgement "" (ors ps)) ^ " and " ^ each (fn i => inside (judgement (at i) r)) ^ " infer " ^ inside (judgement "" r)),
     ("equivalence", "iffI", "an equivalence is proved by two implications",
      rule [derives (imp formula_p formula_q), derives (imp formula_q formula_p)] (derives (iff formula_p formula_q))),
     ("equivalence", "iffE1", "the first implication of an equivalence", rule [derives (iff formula_p formula_q)] (derives (imp formula_p formula_q))),
     ("equivalence", "iffE2", "the second implication of an equivalence", rule [derives (iff formula_p formula_q)] (derives (imp formula_q formula_p))),
     ("exists", "exI", "an instance proves existence", rule [derives at_t] (derives (ex x formula_p)) ^ free),
     ("exists", "exE", "what follows from an arbitrary instance follows from existence",
      rule [derives (ex x formula_p), judgement p q] (judgement "" q) ^ fresh "H and Q"),
     ("exists_unique", "exUniqueI", "unique existence: an instance, and every instance is equal to it",
      rule [derives at_t, judgement p (P.operand (eq (Var x) t))] (derives one) ^ free ^ ", and x is not free in H and T"),
     ("exists_unique", "exUniqueE1", "from unique existence to existence", rule [derives one] (derives (ex x formula_p))),
     ("exists_unique", "exUniqueE2", "two instances are equal", rule [derives one, derives (Sub (formula_p, s, x)), derives at_t] (derives (eq s t)) ^
      ", if S and T are free for x in P"),
     ("forall_sets", "allSetI", "generalisation over sets", rule [judgement (P.operand (set (Var x))) p] (derives all_set) ^ fresh "H"),
     ("forall_sets", "allSetE", "what holds for all sets holds for the set T", rule [derives all_set, derives (set t)] (derives at_t) ^ free),
     ("forall_in", "allInI", "generalisation over the elements of a class", rule [judgement (P.operand (mem (Var x) a)) p] (derives all_in) ^ fresh "H and A"),
     ("forall_in", "allInE", "what holds for all elements of A holds for its element T",
      rule [derives all_in, derives (mem t a)] (derives at_t) ^ free ^ ", and x is not free in A"),
     ("exists_in", "exInI", "an instance in A proves existence in A",
      rule [derives (mem t a), derives at_t] (derives ex_in) ^ free ^ ", and x is not free in A"),
     ("exists_in", "exInE", "what follows from an arbitrary instance in A follows from existence in A",
      rule [derives ex_in, judgement (P.operand (mem (Var x) a) ^ ", " ^ p) q] (judgement "" q) ^ fresh "H, A and Q"),
     ("", "definition", "the sentence that defines a symbol is a theorem; its bound variables may be named freely",
      s_derives ^ " the definition of a constant, function symbol or predicate symbol"),
     ("", "instantiate", "an instance of a theorem scheme: variables, class terms and formulas are put for its metavariables",
      "from a theorem scheme infer its instance; the side conditions of the instance stay open, also those that hold"),
     ("", "discharge", "a side condition that is proved is removed",
      "from a theorem with the open side condition C, and the theorem that says that C holds, infer the theorem without C")]
  (* The rules of a connective stand under it and have no pages of their own (decision systems/type-declarations). *)
  fun rules_of owner = List.filter (fn (own, _, _, _) => own = owner) rules
  val statement_signs = MKTDSSigns.link {names = SOME, constants = []}
  fun parts_of name = List.concat (List.map (fn (_, rule, meaning, text) => [RemarkPart (statement_signs meaning), RulePart (rule, text)]) (rules_of name))
  val rule_records = records_of 5 (List.map (fn (_, name, meaning, text) => fn num =>
    {kind = "Rul", folder = "rules", badge = ("badge-def", "Inference rule"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Rule", formula_cell text), ("Pedestal function", shown ("MKTDSPedestal." ^ name))],
     text = text}) (rules_of ""))
  val conditions_given =
    [("Distinct", "two variables of a scheme stand for different names", Distinct (x, y),
      "The codes of the two names are not equal."),
     ("NotFree", "a variable does not occur free in a term or formula", NotFree (x, formula_p),
      "NotFreeIn, defined in the theory, of the codes of the variable and of the expression."),
     ("FreeFor", "no variable of the term gets bound when the term is put for x", FreeFor (t, x, formula_p),
      "FreeForIn, defined in the theory, of the codes of the term, of the variable and of the expression.")]
  val condition_records = records_of 1 (List.map (fn (name, meaning, c, formula) => fn num =>
    {kind = "Symb", folder = "conditions", badge = ("badge-def", "Side condition"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Form", formula_cell (P.condition c)),
               ("As a formula", html_escape formula)],
     text = P.condition c})
    conditions_given)
  fun def_name name = "def_" ^ name
  (* The languages of terms and of formulas: the primitive symbols, then the defined ones. restricted: primitive symbols whose rules use the
     defined symbol needed, which stands before them. *)
  fun language sec sort primitive (needed, restricted) =
    let
      fun symbol (name, e, classification, about) = fn num =>
        let val form = P.scope e in
          {kind = "Symb", folder = "symbols", badge = ("badge-def", classification), num = num, name = name,
           fields = about @ [("Form", formula_cell form)], text = form}
        end
      fun defined ({name, args, ...} : definition) =
        symbol (name, Node (name, [], List.map (fn a => Meta (a, Term)) args), "Defined symbol",
                [("Defined by", htAA [htAttr "href" ("../definitions/" ^ def_name name ^ ".html")] (shown (def_name name)))])
      fun given (name, e, meaning) =
        symbol (name, e, "Primitive symbol", ("Meaning", html_escape meaning) ::
          (case rules_of name of [] => [] | own =>
             [("Pedestal functions", String.concatWith ", " (List.map (fn (_, rule, _, _) => shown ("MKTDSPedestal." ^ rule)) own))]))
      val (first, others) = List.partition (fn d => #name d = needed) (List.filter (fn d => #result d = sort) MKTDSProofCodes.system_definitions)
    in records_of sec (List.map given primitive @ List.map defined first @ List.map given restricted @ List.map defined others) end
  val term_primitives =
    [("class_term", class x formula_p, "the class of the sets x that satisfy P"),
     ("choice", choice t, "global choice: an element of T, for every nonempty set T")]
  val term_records = language 2 Term term_primitives ("", [])
  val formula_primitives_first =
    [("membership", mem s t, "membership"), ("equality", eq s t, "equality"), ("falsity", bot (), "falsity"),
     ("negation", neg formula_p, "not P"), ("conjunction", conj formula_p formula_q, "P and Q; a conjunction has any finite number of members, and " ^ s_conj ^ "[] holds"),
     ("disjunction", disj formula_p formula_q, "P or Q; a disjunction has any finite number of members, and " ^ s_disj ^ "[] does not hold"), ("implication", imp formula_p formula_q, "implication"),
     ("equivalence", iff formula_p formula_q, "P if and only if Q"),
     ("forall", all x formula_p, "for all classes"), ("exists", ex x formula_p, "for some class"),
     ("exists_unique", one, "for exactly one class")]
  val formula_primitives_over_sets =
    [("forall_sets", all_set, "for all sets"),
     ("forall_in", all_in, "for all elements of A; x is not free in A"),
     ("exists_in", ex_in, "for some element of A; x is not free in A")]
  val formula_primitives = formula_primitives_first @ formula_primitives_over_sets
  val formula_records = language 3 Form formula_primitives_first ("isSet", formula_primitives_over_sets)
  val () =
    let
      val names = List.map (fn (_, name, _, _) => name) rules
      val symbols = List.map #name formula_records
      fun member xs x = List.exists (fn y => y = x) xs
      fun twice [] = [] | twice (x :: xs) = if member xs x then x :: twice xs else twice xs
    in case (List.filter (not o member ("" :: symbols)) (List.map #1 rules), twice names) of
           ([], []) => ()
         | (unknown, double) => raise Fail ("MKTDS generator: rules of unknown symbols: " ^ String.concatWith ", " unknown ^
                                            "; rules given twice: " ^ String.concatWith ", " double)
    end
  val definition_records = records_of 4 (List.map (fn d : definition => fn num =>
    let val sentence = P.scope (MKTDSPedestal.concl (MKTDSPedestal.definition (#name d) (P.bound_names d)))
    in {kind = "Def", folder = "definitions", badge = ("badge-def", "Definition"), num = num, name = def_name (#name d),
        fields = [("Statement", formula_cell sentence)], text = sentence} end) MKTDSProofCodes.system_definitions)
  (* what a definition says *)
  fun definition_meaning name =
    case name of
      "isSet" => "a set is a class that is an element of some class"
    | "Subclass" => "every element of A is an element of B"
    | "empty_class" => "the class without elements"
    | "upair" => "the unordered pair: its elements are the sets among A and B"
    | "singleton" => "the class whose only element is the set A"
    | "pair" => "the ordered pair of Kuratowski"
    | "union" => "the elements of the elements of A"
    | "power" => "the sets that are subclasses of A"
    | "image" => "the sets to which F sends an element of A; F is a class of ordered pairs"
    | "successor" => "the elements of A, and the set A itself"
    | "isSingleValued" => "F sends each set to at most one set"
    | "isIndClass" => "an inductive class: it has the empty class as an element, and with each x the successor of x"
    | "omega" => "the natural numbers: the sets that are elements of every inductive class"
    | "isOneToOne" => "F sends no two different sets to the same set"
    | "Injects" => "some single-valued and one-to-one class sends every element of A to an element of B"
    | "isTransClass" => "a transitive class: the elements of its elements are its elements"
    | "isHereditary" => "every subclass of an element of U is an element of U"
    | "isPowerful" => "U has with each x the power class of x"
    | "isPairful" => "U has with x and y the unordered pair of x and y"
    | "isTight" => "a subclass of U is an element of U exactly if it is smaller than U: U has no injection into it"
    | "isClassUniverse" => "a universe: the closure conditions together, with the natural numbers as an element"
    | "bit0" => "the list A of bits with the bit 0 in front; the empty class is the empty list"
    | "bit1" => "the list A of bits with the bit 1 in front"
    | "code_var" => "the code of the variable whose name has the code A"
    | "code_const" => "the code of the constant or sign whose name has the code A"
    | "code_app" => "the code of the expression with the code A applied to the one with the code B"
    | "code_bind" => "the code of an expression that binds the variable A in the expression with the code B"
    | "NotFreeIn" => "the variable X does not occur free in the expression with the code C: C is in each class that is closed under making such expressions"
    | "FreeForIn" => "no variable of T gets bound when T is put for X in C: C is in each class that is closed under making such expressions"
    | _ => raise Fail ("MKTDS generator: no meaning of the definition of " ^ name)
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
    | "union_set" => "the union of a set is a set"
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
    end) MKTDSPedestal.axioms)
  val checked = ("Pedestal check", "A value of the abstract type " ^ shown "MKTDSPedestal.thm" ^ ", made when this page was generated.")
  (* A declaration of library.mktds with the colours of a theory file (css/obelisk_pages.css). In a step, name = rule arguments, the rule and
     what it cites are links; the page is in a folder beside those of the other entries. *)
  fun source_html source =
    let
      fun member xs x = List.exists (fn y => y = x) xs
      fun span kind = htSpanA [htAttr "class" kind] o html_escape
      fun link folder name shown = htSpanA [htAttr "class" "type"] (htAA [htAttr "href" ("../" ^ folder ^ "/" ^ name ^ ".html")] (html_escape shown))
      fun until_space s = let val (a, b) = Substring.splitl (fn c => Char.isAlphaNum c orelse c = #"_") (Substring.full s) in (Substring.string a, Substring.string b) end
      fun cited folder prefix rest =      (* rest: a space, the name and its arguments *)
        let val (name, more) = until_space (String.extract (rest, 1, NONE)) in " " ^ link folder (prefix ^ name) name ^ html_escape more end
      fun step text =
        case until_space text of
            ("scheme", rest) => span "keyword" "scheme" ^ cited "theorem_schemes" "" rest
          | ("theorem", rest) => span "keyword" "theorem" ^ cited "theorems" "" rest
          | ("axiom", rest) => span "keyword" "axiom" ^ cited "axioms" "" rest
          | ("definition", rest) => span "keyword" "definition" ^ cited "definitions" "def_" rest
          | (rule, rest) =>
              (case List.find (fn (_, name, _, _) => name = rule) rules of
                   SOME ("", _, _, _) => link "rules" rule rule ^ html_escape rest
                 | SOME (owner, _, _, _) => htSpanA [htAttr "class" "type"] (htAA [htAttr "href" ("../symbols/" ^ owner ^ ".html#" ^ rule)] rule) ^ html_escape rest
                 | NONE => html_escape text)
      fun line text =
        let
          val (indent, body) = Substring.splitl Char.isSpace (Substring.full text)
          val (first, rest) = until_space (Substring.string body)
          val shown =
            if member ["scheme", "theorem"] first andalso rest <> "" then
              let val (name, more) = until_space (String.extract (rest, 1, NONE)) in span "keyword" first ^ " " ^ span "name" name ^ html_escape more end
            else if member ["proof", "qed", "if", "discouraged"] first then span "keyword" first ^ html_escape rest
            else if String.isPrefix " = " rest then html_escape first ^ " = " ^ step (String.extract (rest, 3, NONE))
            else html_escape (Substring.string body)
        in Substring.string indent ^ shown end
    in String.concatWith "\n" (List.map line (String.fields (fn c => c = #"\n") source)) end
  (* the declaration in the source file, with its proof in steps; else the proof is in Standard ML *)
  fun proof (SOME source) = ("Proof", htPreA [htAttr "id" proof_id, htAttr "class" "obt"] (source_html source))
    | proof NONE = ("Proof", shown "program/mktds/")
  fun used_axioms th = axioms_used (MKTDSPedestal.axioms_used th)
  val scheme_records = records_of 7 (List.map (fn {name, meaning, theorem, source} : MKTDSTheorems.scheme => fn num =>
    {kind = "ThmSch", folder = "theorem_schemes", badge = ("badge-theorem", "Theorem scheme"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Statement", formula_cell (P.scope (MKTDSPedestal.concl theorem)))] @
              conditions (MKTDSPedestal.conds theorem) @ [checked, used_axioms theorem, proof source],
     text = P.theorem theorem}) MKTDSTheorems.schemes)
  fun used (name, cs) =
    htP (htAA [htAttr "href" ("../theorem_schemes/" ^ name ^ ".html")] (shown name) ^
         (if null cs then "" else ", side conditions proved:")) ^
    (if null cs then "" else htUl (String.concat (List.map (htLi o html_escape) (P.phrases cs))))
  val theorem_records = records_of 8 (List.map (fn {name, meaning, uses, theorem, source} : MKTDSTheorems.entry => fn num =>
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Statement", formula_cell (P.theorem theorem))] @
              (if null uses then [] else [("Theorem schemes used", String.concat (List.map used uses))]) @ [checked, used_axioms theorem, proof source],
     text = P.theorem theorem}) MKTDSTheorems.system_entries)

  (* [WHY] A label must name an entry of the pages; the examples of the library are not on them (decision mktds/library). *)
  val labels = List.filter (fn (name, _) => List.exists (fn e : MKTDSTheorems.entry => #name e = name) MKTDSTheorems.system_entries
                                            orelse List.exists (fn e : MKTDSTheorems.scheme => #name e = name) MKTDSTheorems.schemes)
                           (!MKTDSTheorems.labels)

  val about =
    htP (nameMKTDS ^ " is Morse-Kelley class theory with global choice and the axiom of Tarski, written with schemes: axioms " ^
         "and theorems may contain metavariables for variables, class terms and formulas. The S stands for schematic. " ^
         "It has no quotation and no antiquotation.") ^
    htP ("The languages of terms and formulas contain the usual constants, function and predicate symbols, connectives and quantifiers. " ^
         "Rules of inference give the meaning of the connectives and quantifiers, and one sentence defines each other symbol that is not " ^
         "primitive. In the outline the rules of a connective or quantifier stand under it, and Sch marks a scheme: AxmSch, ThmSch.") ^
    htP ("A " ^ htEm "theorem scheme" ^ " says that each of its instances is a theorem, if the side conditions of the instance hold. " ^
         "A " ^ htEm "theorem" ^ " has no metavariables. A proof of a theorem may use a theorem scheme; it counts when each side condition of " ^
         "the instance is proved. The pedestal turns a side condition into a formula of the same theory, about codes of variables, terms and formulas, " ^
         "and a theorem with this formula removes it. In a step by a rule or an axiom the pedestal decides the condition itself.") ^
    htP ("The formalisation of selector proofs, after S. Artemov, with coded Peano arithmetic, is a library over " ^ nameMKTDS ^ " with an outline of its own: " ^
         htAA [htAttr "href" "../SelectorProofs/outline.html"] "Selector proofs" ^ ".") ^
    htP ("Bound variables have names, as on paper. Pedestal: " ^ shown "program/mktds/mktds_pedestal.ML" ^ ".")
  (* The comments of the rows: what an entry says; a defined symbol leads to its definition. The signs in them are links too. *)
  val said = List.map (fn (name, text, _, _) => (name, text)) conditions_given @ List.map (fn (name, _, text) => (name, text)) (term_primitives @ formula_primitives) @
             List.map (fn (_, name, text, _) => (name, text)) (rules_of "") @ List.map (fn (name, _, _) => (name, meaning name)) MKTDSPedestal.axioms @
             List.map (fn {name, meaning, ...} : MKTDSTheorems.scheme => (name, meaning)) MKTDSTheorems.schemes @
             List.map (fn {name, meaning, ...} : MKTDSTheorems.entry => (name, meaning)) MKTDSTheorems.system_entries @
             List.map (fn {name, ...} : definition => (def_name name, definition_meaning name)) MKTDSProofCodes.system_definitions
  fun remarks name =
    if List.exists (fn d : definition => #name d = name) MKTDSProofCodes.system_definitions
    then ["defined by " ^ MarkedSigns.sign {unicode = def_name name, ascii = def_name name, meaning = MarkedSigns.Entry (def_name name), title = ""}]
    else case List.find (fn (n, _) => n = name) said of SOME (_, text) => if text = name then [] else [statement_signs text] | NONE => []
  val extras : extras =
    let val {labels, levels, theory_file, below, json, also_in, entry_of, entries, signs, parts, ...} = with_signs statement_signs labels parts_of
    in {labels = labels, levels = levels, theory_file = theory_file, below = below, json = json, also_in = also_in, entry_of = entry_of,
        entries = entries, signs = signs, parts = parts, remarks = remarks} end
in
  val _ = publish_with extras {system = nameMKTDS, generator = generator, source = "program/mktds/", source_text = SOME MKTDSTheorems.library_source,
                   subtitle = "Morse-Kelley class theory with schemes, without quotation", about = about, articles = ["syntax", "rules", "model"],
                   citations = List.map (fn {name, uses, ...} : MKTDSTheorems.entry => (name, List.map #1 uses)) MKTDSTheorems.system_entries,
                   sections = [("Side conditions", condition_records),
                               ("Language of terms", term_records), ("Language of formulas", formula_records), ("Definitions", definition_records),
                               ("Other inference rules", rule_records), ("Axioms", axiom_records), ("Theorem schemes", scheme_records), ("Theorems", theorem_records)]}
end;
