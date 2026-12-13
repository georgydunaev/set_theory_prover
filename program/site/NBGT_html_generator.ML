(* program/site/NBGT_html_generator.ML: the pages and data files of NBGT, in the layout of the MKTD
   systems (MKTD2_html_generator.ML): index, outline (.html and .txt), entries, one page per
   primitive, abbreviation, rule, axiom and theorem, and NBGT_library.json. Everything is printed
   from program/nbgt/; each rule is shown by running it, each theorem is a value of the kernel's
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

  (* the rules, each applied to small premises *)
  val (p, q, r) = (mem "a" "b", mem "b" "c", mem "a" "c")
  val from = NBGTKernel.assume
  val contradiction = NBGTKernel.impE (from (neg p)) (from p)
  val rules =
    let open NBGTKernel in
      [("assume", "a formula follows from itself", [], assume p),
       ("impI", "discharge a hypothesis", [from p], impI p (from p)),
       ("impE", "modus ponens", [from (Imp (p, q)), from p], impE (from (Imp (p, q))) (from p)),
       ("raa", "classical contradiction: discharge the negation of the new conclusion",
        [contradiction], raa p contradiction),
       ("allI", "generalise a variable that is not free in a hypothesis", [refl "a"], allI "a" (refl "a")),
       ("allE", "put a variable in place of the bound one",
        [from (all "x" (mem "x" "b"))], allE "c" (from (all "x" (mem "x" "b")))),
       ("refl", "reflexivity of equality", [], refl "a"),
       ("subst", "replace a variable by an equal one",
        [from (eq "a" "b"), from r], subst "x" (mem "x" "c") (from (eq "a" "b")) (from r)),
       ("axiom", "a member of the list of axioms, by name", [], axiom "extensionality")]
    end

  val primitives =
    [("falsity", Bot, "falsity"), ("membership", mem "a" "b", "membership, the only predicate"),
     ("equality", eq "a" "b", "equality"), ("implication", Imp (p, q), "implication"),
     ("forall", all "x" (mem "x" "a"), "for all classes")]

  fun numbered sec = ListPair.map (fn (i, f) => f (Int.toString sec ^ "." ^ Int.toString i))
  fun upto n = List.tabulate (n, fn i => i + 1)
  fun records_of sec xs = numbered sec (upto (List.length xs), xs)

  val symbol_records = records_of 1 (List.map (fn (name, f, meaning) => fn num =>
    {kind = "Symb", folder = "symbols", badge = ("badge-def", "Primitive formula"), num = num, name = name,
     fields = [("Meaning", html_escape meaning), ("Form", formula_cell (NBGTPrint.formula f))],
     text = NBGTPrint.formula f}) primitives)
  val definition_records = records_of 2 (List.map (fn (left, right) => fn num =>
    let val name = hd (String.tokens (fn c => c = #"(") left) in
      {kind = "Def", folder = "definitions", badge = ("badge-def", "Abbreviation"), num = num, name = name,
       fields = [("Abbreviation", formula_cell left), ("Stands for", formula_cell right),
                 ("Status", "An SML value that expands to a formula; it is not a symbol of the language.")],
       text = left ^ " := " ^ right}
    end) NBGTPrint.definitions)
  val rule_records = records_of 3 (List.map (fn (name, meaning, premises, result) => fn num =>
    {kind = "Rul", folder = "rules", badge = ("badge-def", "Kernel rule"), num = num, name = name,
     fields = [("Meaning", html_escape meaning),
               ("Example premises", if List.null premises then "none"
                                    else String.concatWith htBr (List.map (formula_cell o NBGTPrint.theorem) premises)),
               ("Example result", formula_cell (NBGTPrint.theorem result)),
               ("Checked", "The example was computed by the kernel function " ^ shown ("NBGTKernel." ^ name) ^
                           " when this page was generated.")],
     text = meaning}) rules)
  val axiom_records = records_of 4 (List.map (fn (name, a) => fn num =>
    {kind = "Axm", folder = "axioms", badge = ("badge-axiom", "Axiom of NBG with Tarski's axiom"), num = num,
     name = name, fields = [("Statement", formula_cell (NBGTPrint.formula a))],
     text = NBGTPrint.formula a}) axioms)
  val theorem_records = records_of 5 (List.map (fn (name, th) => fn num =>
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Statement", formula_cell (NBGTPrint.theorem th)),
               ("Kernel check", "A value of the abstract type " ^ shown "NBGTKernel.thm" ^
                                ", built only by the kernel rules when this page was generated."),
               ("Proof", htAA [htAttr "href" (source_url ^ "nbgt_theorems.ML")] (shown "program/nbgt/nbgt_theorems.ML"))],
     text = NBGTPrint.theorem th}) NBGTTheorems.theorems)
  val sections =
    [("Language", symbol_records), ("Abbreviations", definition_records), ("Rules", rule_records),
     ("Axioms", axiom_records), ("Theorems", theorem_records)]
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
         "classical first-order logic with equality over one sort, classes; the only predicate is membership " ^
         "and the only terms are variables. It shares no code with " ^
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
