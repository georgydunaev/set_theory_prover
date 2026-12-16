(**
  program/mktd1/site/mktd1_index_formats.ML
  Page header and footer; the whole index as Markdown and JSON (theory_db.json).
  Loaded by MKTD1_html_generator.ML, after the files it loads before this one.
**)

fun make_html_head (page_title: string, rel_root: string) =
htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/mktd1/main/newchecker.ML,\n                   set_theory_prover/program/mktd1/kernel/typetheory.ML,\n                   set_theory_prover/program/mktd1/library/foundations.ML,\n                   set_theory_prover/program/mktd1/library/entries.ML\n     Generator:    set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use MKTD1_html_generator.ML\n" ^ htCommentClose ^ "\n" ^ htDoctype ^ "\n" ^ htHtmlOpenA [htAttr "lang" "en"] ^ "\n" ^ htHead ("\n  " ^ htMetaA [htAttr "charset" "UTF-8"] ^ "\n  " ^ htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^ "\n  " ^ htTitle page_title ^ "\n  " ^ htScript ("\n    window.MathJax = {\n      tex: {\n        inlineMath: [['\\\\(', '\\\\)']],\n        displayMath: [['\\\\[', '\\\\]']],\n        packages: {'[+]': ['ams', 'color', 'noerrors', 'noundefined']}\n      },\n      startup: { typeset: true }\n    };\n  ") ^ "\n  " ^ htScriptA [htAttr "id" "MathJax-script", htFlag "async", htAttr "src" "https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"] "" ^ "\n  " ^ pages_css_link rel_root ^ "\n  " ^ formula_display_assets rel_root ^ "\n  " ^ htScriptA [htAttr "src" (rel_root ^ "../js/proof_tree_collapse.js"), htFlag "defer"] "" ^ "\n") ^ "\n" ^ htBodyOpenA [htAttr "class" "mode-unicode hide-ansii"] ^ "\n";

(* [WHY] what produced this page; shown at the top (html_common.ML, page_provenance_html) *)
fun provenance_html (rel_root: string) =
  page_provenance_html {generator = "set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML",
                        sources_html = htCode "mktd1/main/newchecker.ML" ^ " and " ^ htCode "mktd1/library/entries.ML",
                        rel_root = rel_root, changelog = true};

fun make_header_content (page_title: string, subtitle_html: string, rel_root: string, show_toc: bool) =
"  " ^ htHeader ("\n    " ^ htDivA [htAttr "class" "header-inner"] ("\n      " ^ provenance_html rel_root ^ "\n      " ^ htNavA [htAttr "class" "nav-bar"] ("\n        " ^ htAA [htAttr "class" "nav-link obelisk-portal-link", htAttr "href" (rel_root ^ "../index.html")] ("Obelisk Portal") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ entries_page)] ("All Entries (" ^ full_range_html ^ ")") ^ "\n        " ^ String.concat (map (fn (href, label) => htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ href)] label ^ "\n        ") (other_systems_nav nameMKTD1)) ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "proofs.html")] ("Theorems &amp; Rules") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "symbols.html")] ("Symbol &amp; Type Index") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "dependent_types.html")] ("Dependent Types") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "metatheory.html")] "Metatheory" ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "theory_db.json")] ("JSON DB") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "../repl.html")] ("Interactive REPL") ^ "\n      ") ^ "\n      " ^ htH1 page_title ^ "\n      " ^ htPA [htAttr "class" "subtitle"] subtitle_html ^ "\n      " ^ htDivA [htAttr "class" "controls-bar"] ("\n        " ^ htDivA [htAttr "class" "control-group"] ("\n          " ^ htSpanA [htAttr "class" "control-label"] ("Formula Display:") ^ "\n          " ^ formula_toggle_button ("latex", "Hide LaTeX", false) ^ "\n          " ^ formula_toggle_button ("unicode", "Hide Unicode", false) ^ "\n          " ^ formula_toggle_button ("ansii", "Hide ASCII", true) ^ "\n          " ^ formula_toggle_button ("schemata", "Hide Schemata of Types", false) ^ "\n        ") ^ "\n        " ^ htDivA [htAttr "class" "control-group"] ("\n          " ^ htSpanA [htAttr "class" "control-label"] ("Proof Trees:") ^ "\n          " ^ htButtonA [htAttr "class" "toggle-btn", htAttr "onclick" "if(window.ProofTreeCollapse)ProofTreeCollapse.expandAll()"] ("Expand All") ^ "\n          " ^ htButtonA [htAttr "class" "toggle-btn", htAttr "onclick" "if(window.ProofTreeCollapse)ProofTreeCollapse.collapseAll()"] ("Collapse All") ^ "\n        ") ^ "\n      ") ^ "\n" ^ (if show_toc then
"      " ^ htNavA [htAttr "class" "toc-nav"] ("\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-1")] ("1. Propositional Logic (" ^ sec1_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-2")] ("2. Predicate Logic (" ^ sec2_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-3")] ("3. Set/Class Foundations (" ^ sec3_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-4")] ("4. Metalogical Laws (" ^ sec4_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-5")] ("5. Incompleteness Statements (" ^ sec5_range_html ^ ")") ^ "\n      ") ^ "\n"
else "") ^ "    ") ^ "\n  ") ^ "\n";

fun make_html_header (page_title: string, subtitle_html: string, rel_root: string, show_toc: bool) =
  make_html_head (page_title, rel_root) ^ make_header_content (page_title, subtitle_html, rel_root, show_toc) ^ "  " ^ htMainOpen ^ "\n";

(* [WHY] one title and subtitle for every edition of the list of entries (they were typed out
   four times, and still named the former single file mktd1/main/newchecker.ML) *)
val entries_title_html = ("Obelisk &mdash; All Entries of " ^ nameMKTD1);
val entries_title_plain = ("Obelisk " ^ g_em_dash ^ (" All Entries of " ^ nameMKTD1));
val entries_subtitle_html =
  (("Every definition, axiom, inference rule and theorem of " ^ nameMKTD1 ^ ", generated by ") ^ htCode "mktd1/site/MKTD1_html_generator.ML" ^ " from the kernel (" ^ htCode "program/mktd1/kernel/" ^ ") and its library (" ^ htCode "program/mktd1/library/" ^ "). Each symbol in a formula links to its symbol page; the status of an entry says what the kernel has checked.");

val html_header = make_html_header (
  entries_title_html,
  entries_subtitle_html,
  "",
  true
);

val entries_header_html =
  make_html_head (
    entries_title_html ^ " [Top Header]",
    ""
  ) ^ make_header_content (
    entries_title_html,
    entries_subtitle_html,
    "",
    true
  ) ^ htBodyClose ^ "\n" ^ htHtmlClose ^ "\n";



val html_footer =
"  " ^ htMainClose ^ "\n" ^ htBodyClose ^ "\n" ^ htHtmlClose ^ "\n";

val html_footer_sub = html_footer;

fun render_plain_text_entry ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    val axms_plain = format_axioms_used_plain ename
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
  in
    "[" ^ c_num ^ " / " ^ ename ^ "] " ^ c_title ^ " (" ^ c_status ^ ")\n" ^
    "  Name:            " ^ ename ^ "\n" ^
    "  Formula [0]:     " ^ c_formula ^ "\n" ^
    "  Proof Term:      " ^ lookup_prf_constructor ename ^ "\n" ^
    (case axms_plain of
         NONE => ""
       | SOME (a, d, n) =>
           "  Axioms Used:     " ^ a ^ "\n" ^
           "  Definitions Used: " ^ d ^ "\n" ^
           "  Kernel Prf Nodes: " ^ n ^ "\n") ^
    "  Schema of Types: " ^ c_ast ^ "\n" ^
    (if c_judg = "" then "" else "  Judgements [1]:  " ^ c_judg ^ "\n") ^
    (if c_side = "" orelse hide_side then "" else (if ename = "rul_in_t" then "  Side condition:  " else "  Side Cond [1]:   ") ^ c_side ^ "\n") ^
    (if c_comment = "" then "" else "  Kernel Note:     " ^ c_comment ^ "\n") ^
    "  Verification:    " ^ c_proof ^ "\n\n"
  end;

fun render_markdown_entry ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    val axms_plain = format_axioms_used_plain ename
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
  in
    "### " ^ c_num ^ " `" ^ ename ^ ("` " ^ g_em_dash ^ " ") ^ c_title ^ " (" ^ c_status ^ ")\n\n" ^
    "- **Identifier:** `" ^ ename ^ "` (entry `" ^ c_num ^ "`, kind: `" ^ c_status ^ "`, status: `" ^ c_proof ^ "`)\n" ^
    "- **Formula (Unicode):** `" ^ c_formula ^ "`\n" ^
    "- **Schema of Types (Unicode):** `" ^ c_ast ^ "`\n" ^
    "- **Proof Term:** `" ^ lookup_prf_constructor ename ^ "`\n" ^
    (case axms_plain of
         NONE => ""
       | SOME (a, d, n) =>
           "- **Axioms Used:** `" ^ a ^ "`\n" ^
           "- **Definitions Used:** `" ^ d ^ "`\n" ^
           "- **Kernel Prf Nodes:** `" ^ n ^ "`\n") ^
    (if c_judg = "" then "" else "- **Judgements:** `" ^ c_judg ^ "`\n") ^
    (if c_side = "" orelse hide_side then "" else "- **Side Condition:** `" ^ c_side ^ "`\n") ^
    (if c_comment = "" then "" else "- **Kernel Note:** " ^ c_comment ^ "\n") ^
    "- **Standalone Certificate:** [proofs/" ^ ename ^ ".html](proofs/" ^ ename ^ ".html)\n\n"
  end;

fun render_markdown_index (doc_title: string, doc_subtitle: string, entries) =
  let
    fun filter_sec prefix =
      List.filter (fn ((num, _, _, _, _, _), _) => String.isPrefix prefix (clean_plain_text num)) entries
    fun render_sec_md (sec_id, prefix, range_str) =
      let
        val sec_entries = filter_sec prefix
      in
        if List.null sec_entries then ""
        else
          let
            val (_, sec_title, sec_desc) = section_info (prefix ^ "01")
            val clean_sec_title = str_replace "&ndash;" "-" (str_replace "&mdash;" "--" (str_replace "&amp;" "&" sec_title))
            val clean_sec_desc = str_replace "&ndash;" "-" (str_replace "&mdash;" "--" (str_replace "&amp;" "&" sec_desc))
          in
            "## " ^ clean_sec_title ^ " (" ^ range_str ^ ")\n\n" ^
            clean_sec_desc ^ "\n\n" ^
            String.concat (List.map render_markdown_entry sec_entries)
          end
      end
  in
    htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/mktd1/main/newchecker.ML,\n                   set_theory_prover/program/mktd1/kernel/typetheory.ML,\n                   set_theory_prover/program/mktd1/library/foundations.ML,\n                   set_theory_prover/program/mktd1/library/entries.ML\n     Generator:    set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use export_MKTD1.ML\n" ^ htCommentClose ^ "\n\n# " ^ doc_title ^ "\n\n" ^ doc_subtitle ^ ("\n\n- **Machine-Readable JSON Database:** [theory_db.json](theory_db.json)\n- **" ^ nameMKTD3 ^ "-system Formulas-as-Types Markdown:** [" ^ mktd3_library_stem ^ ".md](" ^ mktd3_library_stem ^ ".md)\n- **" ^ nameMKTD3 ^ "-system JSON Database:** [" ^ mktd3_library_stem ^ ".json](" ^ mktd3_library_stem ^ ".json)\n- **Plain-Text Specification:** [") ^ entries_stem ^ ".txt](" ^ entries_stem ^ ".txt)\n\n" ^ render_sec_md ("sec-1", "1.", sec1_range_plain) ^ render_sec_md ("sec-2", "2.", sec2_range_plain) ^ render_sec_md ("sec-3", "3.", sec3_range_plain) ^ render_sec_md ("sec-4", "4.", sec4_range_plain) ^ render_sec_md ("sec-5", "5.", sec5_range_plain)
  end;

fun entry_to_json (((num, title, status, formula, side_cond, comment_str), proof_status), idx) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    fun linked_json markup = json_escape (scoped_symbol_links InMKTD1 false markup)
    val html_formula = render_occurrences UnicodeView "" ename false formula
    val latex_formula = render_occurrences LatexView "" ename false formula
    val html_judg = linkify_unicode_html (ansi_to_html judg_str)
    val latex_judg = to_latex_linked judg_str
    val html_side = if ename = "rul_in_t" then transfer_condition_html "" else linkify_unicode_html (ansi_to_html side_cond)
    val latex_side = if ename = "rul_in_t" then
      "\\text{" ^ transfer_condition (fn (name, label) =>
        "\\href{" ^ entry_proof_page name ^ "}{" ^ label ^ "}") ^ "}"
      else to_latex_linked side_cond
    val (axms_used_list, defs_used_list) = lookup_thm_axioms_and_defs_used ename
    val axms_json =
      "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") axms_used_list) ^ "]"
    val defs_json =
      "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") defs_used_list) ^ "]"
    (* null when the entry has no kernel proof: then nothing is known *)
    val principles_json =
      case lookup_principles_used ename of
          NONE => "null"
        | SOME es => "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") es) ^ "]"
  in
    "    {\n" ^
    "      \"index\": " ^ Int.toString idx ^ ",\n" ^
    "      \"name\": \"" ^ json_escape ename ^ "\",\n" ^
    "      \"id\": \"" ^ json_escape ename ^ "\",\n" ^
    "      \"legacy_id\": \"item-" ^ json_escape c_num ^ "\",\n" ^
    (* [WHY] Names used until a rename (mktd1/library/entries.ML, former_entry_names), so that readers of
       the report (tools/check_references.py) resolve old references in the book and the site. *)
    "      \"former_names\": [" ^
      String.concatWith ", " (List.map (fn (old, _) => "\"" ^ json_escape old ^ "\"")
                                (List.filter (fn (_, n) => n = ename) former_entry_names)) ^ "],\n" ^
    "      \"num\": \"" ^ json_escape c_num ^ "\",\n" ^
    "      \"title\": \"" ^ json_escape c_title ^ "\",\n" ^
    "      \"kind\": \"" ^ json_escape c_status ^ "\",\n" ^
    "      \"status\": \"" ^ json_escape c_proof ^ "\",\n" ^
    "      \"formula_unicode\": \"" ^ json_escape c_formula ^ "\",\n" ^
    "      \"prf_constructor\": \"" ^ json_escape (lookup_prf_constructor ename) ^ "\",\n" ^
    "      \"axioms_used\": " ^ axms_json ^ ",\n" ^
    "      \"defs_used\": " ^ defs_json ^ ",\n" ^
    "      \"principles_used\": " ^ principles_json ^ ",\n" ^
    "      \"schema_of_types_unicode\": \"" ^ json_escape c_ast ^ "\",\n" ^
    "      \"kernel_ast_unicode\": \"" ^ json_escape c_ast ^ "\",\n" ^
    "      \"formula_unicode_html\": \"" ^ linked_json html_formula ^ "\",\n" ^
    "      \"formula_latex_linked\": \"" ^ linked_json latex_formula ^ "\",\n" ^
    "      \"judgements_unicode\": \"" ^ json_escape c_judg ^ "\",\n" ^
    "      \"judgements_unicode_html\": \"" ^ linked_json html_judg ^ "\",\n" ^
    "      \"judgements_latex_linked\": \"" ^ linked_json latex_judg ^ "\",\n" ^
    "      \"side_condition_unicode\": \"" ^ json_escape c_side ^ "\",\n" ^
    "      \"side_condition_unicode_html\": \"" ^ linked_json html_side ^ "\",\n" ^
    "      \"side_condition_latex_linked\": \"" ^ linked_json latex_side ^ "\",\n" ^
    "      \"comment\": \"" ^ json_escape c_comment ^ "\",\n" ^
    "      \"verification\": \"" ^ json_escape c_proof ^ "\"\n" ^
    "    }"
  end;

fun render_json_db entries =
  let
    fun number_list [] _ = []
      | number_list (x :: xs) i = (x, i) :: number_list xs (i + 1)
    val numbered = number_list entries 1
    val items = List.map entry_to_json numbered
    fun filter_sec prefix =
      List.filter (fn (((num, _, _, _, _, _), _), _) => String.isPrefix prefix (clean_plain_text num)) numbered
    fun render_sec_json (sec_id, prefix, range_str) =
      let
        val (_, sec_title, sec_desc) = section_info (prefix ^ "01")
        val sec_items = List.map entry_to_json (filter_sec prefix)
      in
        "    {\n" ^
        "      \"id\": \"" ^ json_escape sec_id ^ "\",\n" ^
        "      \"title\": \"" ^ json_escape (str_replace "&ndash;" "-" sec_title) ^ "\",\n" ^
        "      \"range\": \"" ^ json_escape range_str ^ "\",\n" ^
        "      \"description\": \"" ^ json_escape (str_replace "&ndash;" "-" sec_desc) ^ "\",\n" ^
        "      \"entries\": [\n" ^
        String.concatWith ",\n" sec_items ^ "\n" ^
        "      ]\n" ^
        "    }"
      end
    val sections_json = [
      render_sec_json ("sec-1", "1.", sec1_range_plain),
      render_sec_json ("sec-2", "2.", sec2_range_plain),
      render_sec_json ("sec-3", "3.", sec3_range_plain),
      render_sec_json ("sec-4", "4.", sec4_range_plain),
      render_sec_json ("sec-5", "5.", sec5_range_plain)
    ]
  in
    "{\n" ^
    "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML from mktd1/main/newchecker.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
    "  \"generator\": \"set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML\",\n" ^
    "  \"source\": \"set_theory_prover/program/mktd1/main/newchecker.ML\",\n" ^
    "  \"regeneration_command\": \"cd /botworkspace/set_theory_prover/program && poly -q --use export_MKTD1.ML\",\n" ^
    "  \"entry_count\": " ^ Int.toString (List.length entries) ^ ",\n" ^
    "  \"sections\": [\n" ^
    String.concatWith ",\n" sections_json ^ "\n" ^
    "  ],\n" ^
    "  \"entries\": [\n" ^
    String.concatWith ",\n" items ^ "\n" ^
    "  ]\n" ^
    "}\n"
  end;
