(**
  program/mktd1/site/mktd1_entry_rows.ML
  One index entry as an HTML table, and the sections made of such tables.
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.
**)

(* The markup of the glossary (docs/reference/glossary.txt) in the comments of the outline and in the texts of the entry
   pages. A bare [[id]] is an entry of the MKTD1A glossary; an unknown target stops the export.
   [WHY] A comment that would repeat what stands elsewhere links to it instead (docs/want/PRESENTATION_RULES.md, "Comments"). *)
structure LinkedComment =
struct
  val sources = GlossaryPage.load_sources "../docs"

  (* [WHY] A congruence lemma that is built on demand (library/def_generators_apply.ML) may not be loaded, and then has no page. *)
  fun has_page name = List.exists (fn (n, _) => n = name) entry_registry orelse List.exists (fn (n, _) => n = name) (DefGen.lemmas ())

  (* The logical address of an entry or lemma, which is also that of its name in the outline: outline_prepare turns it
     into the address of the row there. root: from the page to the top of the generated pages. *)
  fun address root name =
    root ^ (if List.exists (fn (n, _) => n = name) entry_registry then entry_proof_page name else lemma_statement_page name)

  fun read root (link, text) =
    GlossaryPage.read_markup
      {sources = sources, kind = "glossary", part = "mktd1", link = link, text = text,
       addresses = {part_page = fn (kind, part) => root ^ kind ^ "/" ^ part ^ ".html",
                    index_entry = fn name => if has_page name then SOME (address root name) else NONE,
                    site_root = root ^ "../"}}

  fun html root = read root (GlossaryPage.html_link, GlossaryPage.esc)
  (* the text without links, for the text file of the outline *)
  val plain = read "" (#2, fn s => s)

  (* A comment in the outline, as outline_comment_html and outline_comment_text (html_common.ML) write one without links.
     where_ names the comment in the message about an unknown target. *)
  fun outline_html where_ s = outline_comment_span (html "" where_ s)
  fun outline_text where_ s = outline_comment_text (plain where_ s)

  (* own: the entry on whose page the html stands, which needs no link to itself *)
  fun link_names root own =
    GlossaryPage.link_names (fn w => if w <> own andalso has_page w then SOME (address root w) else NONE)
end;

(* "In plain words" row of an entry page, from docs/reference/plain_words.txt (same format as the glossary:
   "@ EntryName", then one sentence, which may have links).  [WHY] a reader who does not read the formal
   notation gets one plain sentence; the formula stays the exact statement.  An unknown name and a missing
   sentence stop the export, so the file cannot drift from the registry. *)
val plain_words_table : (string * string) list =
  let
    val entries = List.map (fn (n, _) => n) entry_registry
    (* the definitions that the outline shows although they are no index entries; their page is a symbol reference *)
    val definitions = List.mapPartial
      (fn OlsEntry n => if String.isPrefix "def_" n andalso not (List.exists (fn m => m = n) entries) then SOME n else NONE
        | _ => NONE) (read_outline_spec "mktd1/outline.txt")
  in
    GlossaryPage.complete_rows "docs/reference/plain_words.txt" (entries @ definitions)
      (GlossaryPage.parse (GlossaryPage.read_lines "../docs/reference/plain_words.txt"))
  end;

(* from a page to the top of the generated pages *)
fun page_root base_href = if String.isPrefix "../" base_href then "../" else "";

(* the sentence alone, for theory_db.json, which the search of the website reads; "" without one *)
fun plain_words ename = case List.find (fn (n, _) => n = ename) plain_words_table of NONE => "" | SOME (_, t) => t;

fun plain_words_row base_href (ename : string) : string =
  case List.find (fn (n, _) => n = ename) plain_words_table of
      NONE => ""
    | SOME (_, t) =>
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("In plain words") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (LinkedComment.html (page_root base_href) ("plain_words.txt, " ^ ename) t ^
                 (if ename = "rul_in_t" then
                    let val root = if String.isPrefix "../" base_href then "../" else ""
                        fun term (id, label) = htAA [htAttr "href" (root ^ "glossary.html#" ^ id)] label
                    in " Glossary: " ^ String.concatWith ", " (List.map term
                      [("inference-rule", "inference rule"), ("side-condition", "side condition"),
                       ("postulate", "unchecked postulate")]) ^ "." end
                  else "")) ^ "\n            ") ^ "\n";

fun alias_page name = "alias_" ^ name ^ ".html";

(* Explanatory copy is authored here; the examples below use actual pedestal values. *)
val in_context_rule = {constructor = "PInCtx_prf", page = "rule_PInCtx_prf.html",
  title = "Using a proof under additional assumptions",
  description = "From a proof of a statement the rule InCtx makes a proof of the statement whose context is the first context concatenated with a second one. The theory and the conclusion of the statement stay the same."};

(* the page of a constructor of the pedestal's proof type; the name of its rule: Cut for PCut_prf *)
fun rule_page constructor =
  "rule_" ^ constructor ^ ".html";
fun rule_constructor stem = "P" ^ stem ^ "_prf";
fun rule_stem constructor = String.substring (constructor, 1, String.size constructor - String.size "P_prf");

fun in_context_link () = htAA [htAttr "href" (#page in_context_rule)]
                              (#constructor in_context_rule);

fun proof_summary_html summary =
  str_replace (#constructor in_context_rule) (in_context_link ()) (html_escape summary);

fun render_proof_term_row base_href ename =
  let
    val prf_code =
      (* [WHY] no hand-written proof trees: every row shows Thm.prf_tree_summary of the real
         witness (two hand-typed trees for thm_empty_set_is_subclass and thm_universal_class_is_class_universe differed from the pedestal proofs). *)
        case lookup_thm_pedestal_witness ename of
            SOME th => Thm.prf_tree_summary 4 (Thm.prf th)
          | NONE => lookup_prf_constructor ename
    (* [WHY] the node count is its own row (Pedestal Prf Nodes); not repeated in the proof term *)
    val prf_code =
      String.concatWith "\n"
        (List.filter (fn l => not (String.isPrefix "(* Total pedestal Prf nodes" l))
          (String.fields (fn c => c = #"\n") prf_code))
    (* [WHY] the link to the step-by-step derivation is its own row, named like the row of a
       library lemma page, not a paragraph inside the proof term cell *)
    val derivation_row =
      case Derivations.find ename of
          NONE => ""
        | SOME result => "            " ^ htTr (htThA [htAttr "class" "field-name"] "Derivation" ^
          htTdA [htAttr "class" "field-value proof-cell"]
            (htAA [htAttr "href" ("../" ^ Derivations.address result)] "Every pedestal inference step")) ^ "\n"
  in
    "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Term") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htPreA [htAttr "class" "proof-term", htAttr "style" "margin:0; font-family:monospace; font-size:0.86rem; background:#0f172a; padding:0.5rem 0.75rem; border-radius:4px; color:#e2e8f0; overflow-x:auto;"] (htCode (proof_summary_html prf_code))) ^ "\n            ") ^ "\n" ^
    derivation_row
  end;

(* The row "Verification" stands only where the status is not the usual one of a checked entry: the glossary says once
   what a page without the row means (@ mktd1/status, @ mktd1/entry-page). Every other status is shown, so a postulate
   or an entry without a linked proof cannot be taken for a proved one. *)
val usual_statuses = ["Verified", "Definitional (Pedestal AST)"];
fun verification_row base_href proof_status =
  if List.exists (fn s => s = proof_status) usual_statuses then "" else
    let val glossary = (if String.isPrefix "../" base_href then "../" else "") ^ "glossary.html#status"
    in "            " ^ htTr (htThA [htAttr "class" "field-name"] "Verification" ^
         htTdA [htAttr "class" "field-value proof-cell"]
           (ansi_to_html proof_status ^ ". " ^ htAA [htAttr "href" glossary] "What the statuses mean" ^ ".")) ^ "\n"
    end;

(* The label "usage discouraged" of an entry (shared/libs/discouraged_usage.ML), and on the page of an entry to use instead the
   links back. *)
fun question_row system name =
  "            " ^ htTr (htThA [htAttr "class" "field-name"] EntryQuestion.label ^
                         htTdA [htAttr "class" "field-value"] (EntryQuestion.cell system name)) ^ "\n";
fun discouraged_row base_href (ename : string) : string =
  let
    val root = page_root base_href
    (* a lemma that is the proof of an entry has no page of its own: the link leads to the entry *)
    fun link name =
      let val shown = htCode (html_escape name)
          val page = Option.getOpt (HashArray.sub (Mktd1UsedBy.shown_name, name), name)
      in if LinkedComment.has_page name then htAA [htAttr "href" (root ^ entry_proof_page page)] shown else shown end
    fun links names = String.concatWith ", " (List.map link names)
    fun named what names = if null names then "" else ". " ^ what ^ ": " ^ links names
    fun row label value =
      "            " ^ htTr (htThA [htAttr "class" "field-name"] label ^ htTdA [htAttr "class" "field-value"] value) ^ "\n"
    val own =
      case DiscouragedUsage.advice ename of
          NONE => ""
        | SOME {reason, use, allowed} =>
            row "Usage discouraged"
              (htAA [htAttr "href" (root ^ "glossary/math.html#discouraged-usage")] (DiscouragedUsage.reasonName reason) ^
               named "Use instead" use ^ named "Uses that are allowed" allowed ^ ".")
    val better = List.mapPartial (fn (name, {use, ...} : DiscouragedUsage.Advice) =>
                   if DiscouragedUsage.member use ename then SOME name else NONE) (DiscouragedUsage.labels ())
  in
    own ^ (if null better then "" else row "To be used instead of" (links better ^ "."))
  end;

fun transfer_condition_html base_href =
  let val root = if String.isPrefix "../" base_href then "../" else ""
  in transfer_condition (fn (name, label) =>
       htAA [htAttr "href" (root ^ entry_proof_page name)] (html_escape label))
  end;

val formula_instance = ref 0;

(* Use the same typed key in the printer and the reference generator. *)
fun symbol_kind_name kind =
  case kind of PrintOccurrence.Predicate => "Predicate"
    | PrintOccurrence.Operator => "Function"
    | PrintOccurrence.FormulaBinder => "Formula binder"
    | PrintOccurrence.ClassBinder => "Class binder";

fun symbol_category (PrintOccurrence.Operator,_,0) = "Constant"
  | symbol_category (kind,_,_) = symbol_kind_name kind;

val symbol_definitions = let
  open PedestalDefinitions
  fun ordinary name =
    if is_alias name then NONE
    else Option.map (fn key => (key,name)) (def_named_head (lookup_cert name))
  fun binder name = ((if binder_is_class name then PrintOccurrence.ClassBinder
                      else PrintOccurrence.FormulaBinder, binder_symbol name, 1),name)
in List.mapPartial ordinary (list_registered_names ()) @ map binder (list_binder_names ()) end;

val primitive_symbol_pages = let open PrintOccurrence in
  [(Predicate,"Eq",2,"eq-pred"),(Predicate,"CardLess",2,"card-lt-pred"),
   (Predicate,"Subclass",2,"sub-pred"),(Predicate,"CardLessEq",2,"card-leq-pred"),
   (Operator,"EmptySet",0,"emptyset-const"),(Operator,"Sets",0,"universal-class-const"),
   (Operator,"ON",0,"on-const"),(Operator,"omega",0,"omega-const"),
   (Operator,"Power",1,"power-op"),(Operator,"Dom",1,"dom-op"),
   (Operator,"dom",1,"set-valued-domain-op"),(Operator,"ran",1,"set-valued-range-op"),
   (Operator,"Singleton",1,"singleton-op"),(Operator,"Image",2,"image-op"),
   (Operator,"UPair",2,"upair-op"),(Operator,"DOPair",2,"opair-op"),
   (Operator,"ValOf",2,"valof-op"),(Operator,"BinInter",2,"bininter-op"),
   (Operator,"BinUnion",2,"binunion-op"),(Operator,"Inter",1,"biginter-op"),
   (Operator,"Union",1,"bigunion-op"),(Operator,"Cardinality",1,"card-op"),
   (FormulaBinder,"AtMostOne",1,"uniq-binder"),(FormulaBinder,"ExistsUnique",1,"exists-uniq-binder"),
   (ClassBinder,"Description",1,"iota-binder")]
end;

fun registered_reference name =
  if String.isPrefix "def_" name andalso List.all (fn c => Char.isAlphaNum c orelse c = #"_") (String.explode name)
     orelse List.exists (fn (id,_) => id=name) entry_registry
  then entry_proof_page name
  else entry_proof_page ("definition-" ^ String.concatWith "-" (map (Int.toString o Char.ord) (String.explode name)));

val observed_symbols = ref ([] : (PrintOccurrence.symbol * string) list);
fun reference_page (key as (kind,s,n)) =
  case List.find (fn (k,a,b,_) => (k,a,b) = key) primitive_symbol_pages of
      SOME (_,_,_,slug) => "symbols/" ^ slug ^ ".html"
    | NONE => (case List.find (fn (registered,_) => registered = key) symbol_definitions of
          SOME (_,name) => registered_reference name
        | NONE => (case lookup_word_symbol s of SOME (href,_,_) => href
            | NONE =>
                let val file = "symbol_" ^ string_to_slug (symbol_kind_name kind) ^ "_" ^
                      Int.toString n ^ "_" ^ String.concatWith "-" (map (Int.toString o Char.ord) (String.explode s))
                    val page = entry_proof_page file
                    val _ = if List.exists (fn (k,_) => k=key) (!observed_symbols) then ()
                            else observed_symbols := (key,page) :: !observed_symbols
                in page end));

(* One captured text as HTML, with the ASCII forms of its signs if with_ascii. Bound variables link to their binders; a named
   symbol links to its page. *)
fun render_with with_ascii base name captured =
  let val prefix = "binding-" ^ Int.toString (!formula_instance) ^ "-"
      val _ = formula_instance := !formula_instance + 1
      fun occurrence role other label =
        let fun link href = htAA ([htAttr "href" href, htAttr "class" "sym-link"] @ other) label in
        case role of
            PrintOccurrence.Free => if null other then label else htSpanA other label
          | PrintOccurrence.Declaration id => htSpanA (htAttr "id" (prefix ^ Int.toString id) :: other) label
          | PrintOccurrence.Bound id => link ("#" ^ prefix ^ Int.toString id)
          | PrintOccurrence.Named key => link (resolve_sym_href base (reference_page key))
        end
      (* in the two rules of abstraction X is the type of the bound variable *)
      fun titled (m as (TreePrinter.Letter "variable", "X")) =
            if name = "rul_forall_abstraction" orelse name = "rul_exists_abstraction"
            then (TreePrinter.Sign ("symbols/variables.html", "X specifies the type over which x ranges", ""), "X") else m
        | titled m = m
      val (body, items) = captured
  in TreePrinter.html with_ascii base occurrence (body, Vector.map titled items) end;
val render_captured = render_with false;
(* Both forms for one page: the links stand on it once, in the Unicode form (decision mktd3/formula-signs). *)
fun both_forms base name captured =
  let val id = "signs-" ^ Int.toString (!formula_instance)
  in {unicode = htSpanA [htAttr "id" id] (render_with true base name captured),
      ascii = htSpanA [htAttr "data-signs" id] (TreePrinter.ascii captured)} end;

fun texts_of name =
  case List.find (fn (key, _) => key = name) (!entry_occurrences) of
      SOME (_, texts) => texts
    | NONE => raise Fail ("no printed statement of the name " ^ name);
fun render_formula base name = render_captured base name (#formula (texts_of name));

val outline_positions = HashArray.hash 512 : string HashArray.hash;
fun outline_position name = valOf (HashArray.sub (outline_positions, name));

fun render_entry_row base_href ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val clean_num = clean_plain_text num
    val ename = lookup_entry_name clean_num
    val texts = texts_of ename
    val both = both_forms base_href ename
    val displayNum = outline_position ename
    val judg_str = lookup_judgements clean_num
    val clean_title = html_escape (clean_plain_text title)
    val ml_label = title_to_ml_label title
    val clean_status = html_escape (clean_plain_text status)
    val b_class = badge_class status
    val {unicode = html_formula, ascii = ansii_formula} = both (#formula texts)
    val clean_ast = lookup_typed_ast clean_num
    val {unicode = html_ast, ascii = ansii_ast} = both (#schema texts)
    val clean_judg = clean_plain_text judg_str
    val {unicode = html_judg, ascii = ansii_judg} = both (#judgements texts)
    val clean_side = clean_plain_text side_cond
    val {unicode = html_side, ascii = ansii_side} = both (#side texts)
    val clean_comment = clean_plain_text comment_str
    val html_comment = ansi_to_html comment_str
    val rel_root = if String.isPrefix "../" base_href then "../" else ""
    val name_href = base_href ^ "#" ^ ename
    (* [WHY] the badge is the metalevel of what the row shows (FACTBOOK section 6, values at 0):
       a formula and the formula with sorts are expressions (1); a side condition is a reflective formula (1);
       judgements speak about expressions (2). Until 2026-11-28 the rows were numbered 0 and 1. *)
    val badge0 = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a formula"] "1")
    (* css/formula_display.css of the site finds the rows that the button Show sorts hides by this title *)
    val badge0_schema = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: the formula with the sort of each written symbol"] "1")
    val badge1_judg = (htSpanA [htAttr "class" "metalevel-badge lvl-2", htAttr "title" "Metalevel 2: judgements about the expressions of the formula"] "2")
    val badge1_side = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a side condition, a reflective formula"] "1")
    val schema_rows =
      if clean_ast = "" orelse clean_ast = clean_plain_text formula then ""   (* no symbol to annotate: the formula again *)
      else
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula with Sorts (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0_schema ^ html_ast) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula with Sorts (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0_schema ^ ansii_ast) ^ "\n              ") ^ "\n            ") ^ "\n"
    val judg_row =
      if clean_judg = "" then ""
      else
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode judgements"] (badge1_judg ^ html_judg) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii judgements"] (badge1_judg ^ ansii_judg) ^ "\n              ") ^ "\n            ") ^ "\n"
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
    val side_row =
      if clean_side = "" orelse hide_side then ""
      else if ename = "rul_in_t" then
        htTr (htThA [htAttr "class" "field-name"] "Side Condition" ^
              htTdA [htAttr "class" "field-value side-cond"] (transfer_condition_html base_href))
      else
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode side-cond"] (badge1_side ^ html_side) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii side-cond"] (badge1_side ^ ansii_side) ^ "\n              ") ^ "\n            ") ^ "\n"
    val comment_row =
      if clean_comment = "" then ""
      else
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Pedestal Note") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (LinkedComment.link_names (page_root base_href) ename html_comment) ^ "\n            ") ^ "\n"
    (* [WHY] Row order (2026-12-09, 2026-12-30): title and sentence, the statement (formula, judgements, side condition), what kind
       of entry it is (number, class, systems, label "usage discouraged"), the formula with sorts, then the proof (proof term, derivation, proof in the model, pedestal note), then what
       the proof uses, then where it is and how it was checked. *)
    val proof_term_row = render_proof_term_row base_href ename
    val axioms_used_row = render_axioms_used_html_row base_href ename ^ Mktd1UsedBy.row rel_root ename
    val in_systems_row =
      case systems_cell rel_root (same_statement nameMKTD1A ename) of
          NONE => ""
        | SOME cell => "            " ^ htTr (htThA [htAttr "class" "field-name"] in_systems_label ^
                                              htTdA [htAttr "class" "field-value"] cell) ^ "\n"
    val src_line = lookup_entry_source_line ename
    val src_line_str = Int.toString src_line
    val source_row =
      "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Source Line") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htCode ("program/mktd1/library/entries.ML:" ^ src_line_str)) ^ "\n            ") ^ "\n"
  in
    "      " ^ htTrA [htAttr "id" ename, htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Title" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (clean_title ^ " " ^ htAA [htAttr "href" name_href, htAttr "class" "sym-link", htAttr "style" "font-size:0.78rem; margin-left:0.5rem;"] (htCode ("#" ^ ename))) ^ "\n            ") ^ "\n" ^ plain_words_row base_href ename ^ "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ html_formula) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ ansii_formula) ^ "\n              ") ^ "\n            ") ^ "\n" ^ judg_row ^ side_row ^ "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htSpanA [htAttr "id" ml_label] "" ^ htAA [htAttr "href" name_href, htAttr "class" "num-anchor", htAttr "title" ename] displayNum) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" ("badge " ^ b_class)] clean_status) ^ "\n            ") ^ "\n" ^ in_systems_row ^ discouraged_row base_href ename ^ schema_rows ^ proof_term_row ^ comment_row ^ axioms_used_row ^ source_row ^ verification_row base_href proof_status ^ question_row "MKTD1A" ename ^ "            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
  end;

fun render_sections grouped =
  let
    fun render_one (sec_id, sec_title, sec_desc, rows) =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sec_id] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 sec_title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] sec_desc ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] "Entry" ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    String.concat (List.map render_one grouped)
  end;

(* Names only, grouped by section: the body of every index page (all entries, theorems and rules,
   dependent types, metatheory, proofs/index.html).
   [WHY] #8086, #8217: the table of an entry is written once, on the page of the entry; a page never
   holds the tables of several entries. *)
fun render_entry_index rel_root entries =
  let
    fun index_item (((num, title, status, _, _, _), _)) =
      let
        val clean_num = clean_plain_text num
        val ename = lookup_entry_name clean_num
        val clean_status = clean_plain_text status
      in
        (section_info clean_num,
         "      " ^ htLiA [htAttr "id" ename, htAttr "class" "index-item"]
           (htSpanA [htAttr "class" ("badge " ^ badge_class clean_status)] (html_escape clean_status) ^ " " ^
            htCode clean_num ^ " " ^ htAA [htAttr "href" (rel_root ^ entry_proof_page ename)] (htCode ename) ^ " " ^
            html_escape (clean_plain_text title)) ^ "\n")
      end
    (* sections in first-appearance order; items of a section in entry order *)
    fun add_item (sid, stitle) item [] = [(sid, stitle, [item])]
      | add_item (sid, stitle) item ((id, t, items) :: rest) =
          if id = sid then (id, t, item :: items) :: rest
          else (id, t, items) :: add_item (sid, stitle) item rest
    val sections =
      List.foldl (fn (e, acc) =>
        let val ((sid, stitle, _), item) = index_item e in add_item (sid, stitle) item acc end) [] entries
  in
    String.concat (List.map (fn (sid, stitle, items) =>
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sid]
        ("\n    " ^ htH2 stitle ^
         "\n    " ^ htUlA [htAttr "class" "entry-index"] ("\n" ^ String.concat (List.rev items) ^ "    ") ^ "\n  ") ^ "\n")
      sections)
  end;
