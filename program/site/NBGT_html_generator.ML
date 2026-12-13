(* program/site/NBGT_html_generator.ML: the pages and data files of NBGT, in the layout of the MKTD
   systems (MKTD2_html_generator.ML): index, outline (.html and .txt), entries, one page per
   primitive, abbreviation, rule, axiom and theorem, and NBGT_library.json. Everything is printed
   from program/nbgt/; each axiom schema and rule is shown by running it, each theorem is a value of the kernel's
   abstract type. Needs no MKTD kernel. Published by tools/publish_pages.py (owner NBGT): the
   record pages are written at their published addresses NBGT/<kind>/<name>.html.
   FROZEN with NBGT: see program/nbgt/nbgt_kernel.ML.dev.md (presentation may change).
   Run through site/export_NBGT.ML: bash tools/export_site.sh --only NBGT *)

use "libs/000_use_all_libs.ML";
use "site/html_common.ML";
use "nbgt/nbgt_kernel.ML";
use "nbgt/nbgt_theorems.ML";
use "nbgt/nbgt_print.ML";

local
  open NBGTLanguage
  val generator = "set_theory_prover/program/site/NBGT_html_generator.ML"
  val source_url = "https://github.com/georgydunaev/set_theory_prover/blob/main/program/nbgt/"
  val page_of = system_file nameNBGT
  val (index_page, outline_stem, entries, library) =
    (system_index_page nameNBGT, page_of "outline", page_of "entries.html", page_of "library.json")
  fun pad n s = if String.size s >= n then s ^ " " else StringCvt.padRight #" " n s
  val shown = htCode o html_escape

  (* one record: kind label (outline column), folder, badge, number, name, fields (label, html),
     statement in plain text *)
  type record = {kind : string, folder : string, badge : string * string, num : string,
                 name : string, fields : (string * string) list, text : string}
  fun record_href (r : record) = nameNBGT ^ "/" ^ #folder r ^ "/" ^ #name r ^ ".html"
  fun formula_cell text = htDivA (htClass "formula-unicode") (html_escape text)

  (* the axioms of logic and the two rules: a schema in letters, and an instance computed by the
     kernel. p, q, r stand for formulas; x for a variable; s, t for terms. *)
  val (a, b, c, x) = (v "a", v "b", v "c", v "x")
  val (p, q, r) = (mem a b, mem b c, mem a c)
  fun imp a b = "(" ^ a ^ " " ^ s_impl ^ " " ^ b ^ ")"
  fun forall x a = g_for_all ^ x ^ ". " ^ a
  val logic_axioms =
    let open NBGTKernel in
      [("weakening", "a true formula follows from any formula", imp "p" (imp "q" "p"), weakening p q),
       ("frege", "an implication distributes over a common premise",
        imp (imp "p" (imp "q" "r")) (imp (imp "p" "q") (imp "p" "r")), frege p q r),
       ("double_negation", "classical logic: a formula that is not false is true",
        imp (imp (imp "p" s_bot) s_bot) "p", double_negation p),
       ("instantiation", "what holds for all classes holds for the class named by any term t",
        imp ("(" ^ forall "x" "p" ^ ")") "p[t/x]", instantiation "x" (mem x b) (upair a c)),
       ("quantified_implication", "a premise without x moves out of the quantifier",
        imp (forall "x" (imp "p" "q")) (imp "p" (forall "x" "q")) ^ ", x not free in p",
        quantified_implication "x" r (mem x b)),
       ("refl", "equality is reflexive", "t = t", refl (inter a b)),
       ("leibniz", "equal classes satisfy the same formulas",
        imp "s = t" (imp "p[s/x]" "p[t/x]"), leibniz "x" (mem x c) a (compl b))]
    end
  val inference_rules =
    let
      open NBGTKernel
      val ab_c = refl a
      val premise = weakening (concl ab_c) q
    in
      [("mp", "modus ponens", "from p and " ^ imp "p" "q" ^ " infer q", [premise, ab_c], mp premise ab_c),
       ("gen", "generalisation; a theorem has no hypotheses, so every variable may be generalised",
        "from p infer " ^ forall "x" "p", [ab_c], gen "a" ab_c)]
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

  fun numbered sec = ListPair.map (fn (i, f) => f (Int.toString sec ^ "." ^ Int.toString i))
  fun upto n = List.tabulate (n, fn i => i + 1)
  fun records_of sec xs = numbered sec (upto (List.length xs), xs)

  val symbol_records = records_of 1 (List.map (fn (name, f, meaning) => fn num =>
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
  fun definition kind (name, (left, right)) num =
    {kind = "Def", folder = "definitions", badge = ("badge-def", "Abbreviation"), num = num, name = name,
     fields = [("Abbreviation", formula_cell left), ("Stands for", formula_cell right),
               ("Status", "An SML value that expands to a " ^ kind ^ "; it is not a symbol of the language.")],
     text = left ^ " := " ^ right}
  val definition_records = records_of 2
    (List.map (definition "term") (ListPair.zip (List.map #name term_abbreviations, NBGTPrint.term_definitions)) @
     List.map (definition "formula") (ListPair.zip (List.map #name abbreviations, NBGTPrint.definitions)))
  fun checked_by name = ("Checked", "The example was computed by the kernel function " ^
                                    shown ("NBGTKernel." ^ name) ^ " when this page was generated.")
  val logic_records = records_of 3 (List.map (fn (name, meaning, schema, instance) => fn num =>
    {kind = "Axm", folder = "logic", badge = ("badge-axiom", "Axiom schema of logic"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Schema", formula_cell schema),
               ("Example instance", formula_cell (NBGTPrint.theorem instance)), checked_by name],
     text = schema}) logic_axioms)
  val axiom_records = records_of 4 (List.map (fn (name, a) => fn num =>
    {kind = "Axm", folder = "axioms", badge = ("badge-axiom", "Axiom of NBG with Tarski's axiom"), num = num,
     name = name, fields = [("Statement", formula_cell (NBGTPrint.formula a))],
     text = NBGTPrint.formula a}) axioms)
  val rule_records = records_of 5 (List.map (fn (name, meaning, schema, premises, result) => fn num =>
    {kind = "Rul", folder = "rules", badge = ("badge-def", "Inference rule"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Rule", formula_cell schema),
               ("Example premises", String.concatWith htBr (List.map (formula_cell o NBGTPrint.theorem) premises)),
               ("Example result", formula_cell (NBGTPrint.theorem result)), checked_by name],
     text = schema}) inference_rules)
  val theorem_records = records_of 6 (List.map (fn (name, th) => fn num =>
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Statement", formula_cell (NBGTPrint.theorem th)),
               ("Kernel check", "A value of the abstract type " ^ shown "NBGTKernel.thm" ^
                                ", built only by modus ponens and generalisation from the axioms when this page was generated."),
               ("Proof", htAA [htAttr "href" (source_url ^ "nbgt_theorems.ML")] (shown "program/nbgt/nbgt_theorems.ML"))],
     text = NBGTPrint.theorem th}) NBGTTheorems.theorems)
  val sections =
    [("Language", symbol_records), ("Abbreviations", definition_records), ("Axioms of logic", logic_records),
     ("Axioms of NBG with Tarski's axiom", axiom_records), ("Inference rules", rule_records),
     ("Theorems", theorem_records)]
  val all_records = List.concat (List.map #2 sections)

  (* the page chrome of the MKTD pages (dependent_html_common.ML: make_page), without the formula
     display controls: NBGT has one notation. [root] leads from the page to the stage root. *)
  fun page root (title, subtitle, body) =
    let
      val nav = (root ^ "../index.html", "Obelisk Portal") ::
                List.map (fn (h, l) => (root ^ h, l))
                  ([(outline_stem ^ ".html", nameNBGT ^ " Outline"), (entries, nameNBGT ^ " entries"),
                    (index_page, nameNBGT ^ " index"), (library, nameNBGT ^ " JSON")] @ other_systems_nav nameNBGT)
      fun link (href, label) =
        htAA [htAttr "class" (if label = "Obelisk Portal" then "nav-link obelisk-portal-link" else "nav-link"),
              htAttr "href" href] label
    in
      htComment (" AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND. Generator: " ^ generator ^ " ") ^ "\n" ^
      htDoctype ^ "\n" ^
      htHtmlA [htAttr "lang" "en"]
        (htHead (htMetaA [htAttr "charset" "UTF-8"] ^
                 htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^
                 htTitle (nameNBGT ^ " " ^ title) ^ pages_css_link root) ^ "\n" ^
         htBodyA [htAttr "class" "mode-unicode hide-ansii"]
           (htHeader (htDivA (htClass "header-inner")
              (htDivA (htClass "page-provenance")
                 ("Generated by " ^ htCode generator ^ " from " ^ htCode "program/nbgt/" ^ ". " ^ htBr ^
                  build_stamp_html root ^ " &bull; " ^ htAA [htAttr "href" (root ^ "glossary.html")] "Glossary") ^ "\n" ^
               htNavA (htClass "nav-bar") (String.concatWith "\n" (List.map link nav)) ^ "\n" ^
               htH1 title ^ "\n" ^
               htPA (htClass "subtitle") (nameNBGT ^ " &middot; " ^ subtitle))) ^ "\n" ^
            htMain body)) ^ "\n"
    end

  fun section_block id title desc body =
    htSectionA [htAttr "class" "entries-section", htAttr "id" id]
      (htDivA (htClass "section-header") (htH2 title ^ htPA (htClass "section-desc") desc) ^ "\n" ^ body) ^ "\n"
  fun record_table root (rc : record) =
    let
      fun field (label, value) = htTr (htThA (htClass "field-name") label ^ htTdA (htClass "field-value") value)
      val inner =
        htTableA (htClass "internal-entity-table") (htTbody (String.concatWith "\n" (List.map field
          ([("Num", htAA [htAttr "href" (root ^ outline_stem ^ ".html#" ^ #name rc), htAttr "class" "num-anchor"] (#num rc)),
            ("Identifier", shown (#name rc)),
            ("Classification", htSpanA (htClass ("badge " ^ #1 (#badge rc))) (#2 (#badge rc)))] @ #fields rc))))
    in
      htDivA (htClass "table-container")
        (htTableA (htClass "section-external-table")
          (htThead (htTr (htThA (htClass "col-entity") "Record details")) ^
           htTbody (htTrA [htAttr "id" (#name rc), htAttr "class" "external-row"]
                      (htTdA (htClass "external-entity") inner))))
    end
  fun write_record stage (rc : record) =
    write_file (stage ^ "/" ^ record_href rc)
      (page "../../" (#name rc, #2 (#badge rc),
         section_block "record" "Details" "" (record_table "../../" rc)))

  (* the outline: one section per kind, the rows in the layout of the MKTD outlines *)
  fun row (rc : record) : outline_row =
    {name = #name rc, kind = #kind rc,
     html = htSpanA (htClass "ol-num") (pad 9 (#num rc)) ^
            htSpanA (htClass ("ol-kind ol-" ^ #kind rc)) (pad 4 (#kind rc)) ^
            htAA [htAttr "class" "ol-name", htAttr "href" (record_href rc)] (html_escape (#name rc)) ^ "\n" ^
            "           " ^ html_escape (#text rc) ^ "\n",
     text = pad 9 (#num rc) ^ pad 4 (#kind rc) ^ #name rc ^ "\n           " ^ #text rc ^ "\n"}
  val tree = List.map (fn (title, rs) =>
    OlSection {title = title, expanded = true, namespace = NONE,
               children = List.map (fn rc => OlItem (row rc, [])) rs}) sections

  val about =
    htP (nameNBGT ^ " is a minimal proof checker for von Neumann-Bernays-G&ouml;del class theory " ^
         "in its finite axiomatisation, with the axiom of Tarski. It is the simplest of the four systems: " ^
         "classical first-order logic with equality over one sort, classes, in Hilbert style: seven axiom " ^
         "schemas of logic and two inference rules, modus ponens and generalisation; the only predicate is membership " ^
         "and the terms are variables and applications of " ^ Int.toString (List.length functions) ^
         " function symbols (unordered pair, intersection, complement, global choice, universe, ...), " ^
         "each specified by axioms about its terms, so no axiom says that some class exists. It shares no code with " ^
         String.concatWith ", " (List.filter (fn s => s <> nameNBGT) all_systems) ^ ".") ^
    htP ("It is predicative: there is no axiom schema, and class existence follows only from the finitely many " ^
         "axioms, so it does not have the full class comprehension of Morse-Kelley. No equivalence with the " ^
         "other systems is claimed. " ^ nameNBGT ^ " is " ^ htStrong "frozen" ^
         ": it is not developed further unless the operator lifts the veto.") ^
    htP ("Axioms: the finite axiomatisation of G&ouml;del and Bernays as presented in " ^
         htAA [htAttr "href" "https://en.wikipedia.org/wiki/Von_Neumann%E2%80%93Bernays%E2%80%93G%C3%B6del_set_theory"]
           "Wikipedia" ^ ", with Kuratowski pairs, global choice and the axiom of Tarski. Kernel: " ^
         htAA [htAttr "href" (source_url ^ "nbgt_kernel.ML")] (shown "program/nbgt/nbgt_kernel.ML") ^ ".")
  val links =
    [(outline_stem ^ ".html", nameNBGT ^ " outline"), (entries, nameNBGT ^ " entries"),
     (library, nameNBGT ^ " records (JSON)"), (outline_stem ^ ".txt", nameNBGT ^ " outline (plain text)"),
     ("../syntaxes/nbgt_syntax.pdf", nameNBGT ^ " syntax (PDF)"),
     ("../rules/nbgt_rules.pdf", nameNBGT ^ " rules (PDF)"),
     ("../models/nbgt_model.pdf", nameNBGT ^ " model (PDF)")]
  val index_html =
    page "" ("Index", "NBG class theory with the axiom of Tarski",
      section_block "about" "About" "" (about ^
        htUl (String.concat (List.map (fn (h, l) => htLi (htAA [htAttr "href" h] l)) links))))
  val entries_html =
    page "" ("Entries", Int.toString (List.length all_records) ^ " records: primitives, abbreviations, rules, axioms and theorems",
      htUlA [htAttr "class" "entry-index"] (String.concat (List.map (fn rc =>
        htLi (htCode (#num rc) ^ " " ^ htSpan (#kind rc) ^ " " ^
              htAA [htAttr "href" (record_href rc)] (shown (#name rc)))) all_records)))
  val outline_text =
    nameNBGT ^ " Outline\n\n" ^
    "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
    "# Source: set_theory_prover/program/nbgt/\n" ^
    "# Generator: " ^ generator ^ "\n" ^
    "# Columns: number, kind (Symb Def Rul Axm Thm), name; statement.\n" ^
    outline_tree_text tree
  fun json_record (rc : record) =
    "    {\"num\": \"" ^ #num rc ^ "\", \"kind\": \"" ^ #kind rc ^ "\", \"name\": \"" ^ json_escape (#name rc) ^
    "\", \"statement\": \"" ^ json_escape (#text rc) ^ "\"}"
  val library_json =
    "{\n" ^
    "  \"_provenance\": \"AUTO-GENERATED by " ^ generator ^ " from program/nbgt/. DO NOT EDIT BY AI OR HAND.\",\n" ^
    "  \"system\": \"" ^ nameNBGT ^ "\",\n" ^
    "  \"total_count\": " ^ Int.toString (List.length all_records) ^ ",\n" ^
    "  \"records\": [\n" ^ String.concatWith ",\n" (List.map json_record all_records) ^ "\n  ]\n}\n"
  val stage = page_export_stage ()
  fun write rel text = write_file (stage ^ "/" ^ rel) text
  fun mkdir d = OS.FileSys.mkDir d handle OS.SysErr _ => ()
in
  val _ = mkdir (stage ^ "/" ^ nameNBGT)
  val _ = List.app (fn (_, rs) => mkdir (stage ^ "/" ^ nameNBGT ^ "/" ^ #folder (hd rs))) sections
  val _ = List.app (write_record stage) all_records
  val _ = write index_page index_html
  val _ = write entries entries_html
  val _ = write library library_json
  val _ = write (outline_stem ^ ".txt") outline_text
  val _ = write (outline_stem ^ ".html")
            (outline_document (nameNBGT, outline_stem ^ ".txt", outline_tree_html tree))
  val _ = print ("Successfully generated the " ^ nameNBGT ^ " pages (" ^ Int.toString (List.length all_records) ^ " records)\n")
  val _ = publish_pages nameNBGT stage
end;
