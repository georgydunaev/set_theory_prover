(**
  set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML
  Direct SML HTML, Unicode & JSON Entity Database Generator for Obelisk.

  IMPORTANT POLICY (CAPSLOCK RULE):
    - LaTeX and Unicode formula texts MUST NEVER be changed by AI processes directly!
    - Everything inside `obeliskproofassistant.github.io/generated/` is produced
      exclusively by running `.ML` scripts in `set_theory_prover`.
    - All symbols and types inside both Unicode and LaTeX formulas (`valOf`,
      `Model`, `Class`, `Set`, `Dom`, `Ord`, `On`, `Ind`, `Card`, `FV`, `Enc`,
      `FFI`, `eval`, `\in`, `\subseteq`, `\forall`, `\exists`, `\Sigma`, `\Pi`,
      `\mathcal{P}`, `\mathcal{T}`, `\mathcal{F}`, `\mathcal{Q}`, `\mathcal{W}`,
      `\vdash`, etc.) are made clickable ALGORITHMICALLY in this `.ML` file.
    - Tables are organized as "a table inside of a table":
      * External section table: 2 columns (`num` of the entity | vertical entity table).
      * Internal entity table: organized vertically (Column 1 = field name, Column 2 = field value).
    - Unicode formula view is the default across all generated pages.
**)

use "mktd1/main/newchecker.ML";
use "shared/html/html_common.ML";
use "shared/html/formula_names.ML";
val generated_out_dir = page_export_stage ();
use "mktd1/site/glossary_page.ML";
use "mktd1/site/mktd1_symbol_words.ML";
use "mktd1/site/mktd1_linked_text.ML";
use "mktd1/site/mktd1_entry_data.ML";
use "mktd1/site/mktd1_entry_rows.ML";
use "mktd1/site/mktd1_index_formats.ML";
use "mktd1/site/mktd1_symbol_index.ML";
use "mktd1/site/mktd1_outline.ML";

(* [WHY] 2026-12-17: the rendering printed nothing for 17 minutes and looked hung. Each stage prints
   how long it took. *)
val stage_timer = ref (Timer.startRealTimer ());
fun stage_done what =
  (print ("[STP EXPORT] " ^ nameMKTD1 ^ " " ^ what ^ ": " ^
          Time.fmt 1 (Timer.checkRealTimer (!stage_timer)) ^ " s\n");
   TextIO.flushOut TextIO.stdOut; stage_timer := Timer.startRealTimer ());

(* Render ML-Generated Directory Index Page (generated/index.html) *)
fun render_generated_index_page () =
  let
    val files = [
      ("01", entries_page, "All Entries (" ^ full_range_plain ^ ")", "HTML Index", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "All " ^ total_entry_count_str ^ (" " ^ nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory) kernel axioms, inference rules, definitions, and theorems by name; the section pages show the formulas.")),
      ("01b", outline_mktd1_stem ^ ".html", (nameMKTD1 ^ " Outline"), "HTML Index", "MKTD1_html_generator.ML from entries.ML and the library lemmas", "One line per index entry and checked library lemma: number, kind, name, statement, side condition (plain text: " ^ outline_mktd1_stem ^ ".txt)."),
      ("01c", outline_mktd3_stem ^ ".html", (nameMKTD3 ^ " Outline"), "HTML Index", "MKTD3_html_generator.ML from verified_theorems.ML", ("One line per " ^ nameMKTD3 ^ " record and context postulate: number, kind, name, statement (plain text: ") ^ outline_mktd3_stem ^ ".txt)."),
      ("01d", outline_mktd2_stem ^ ".html", (nameMKTD2 ^ " Outline"), "HTML Index", "MKTD2_html_generator.ML from verified_theorems.ML and mktd2_classification.ML", ("One line per " ^ nameMKTD2 ^ " record: the " ^ nameMKTD3 ^ " records that pass the strict check (plain text: ") ^ outline_mktd2_stem ^ ".txt)."),
      ("01a", entries_header_page, "Decoupled Entity Database Top Navigation & Header Component", "HTML Component", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Top header component of the list of all entries (title, subtitle, quick navigation, formula display controls, and TOC)."),
      ("04", mktd3_library_stem ^ ".html", (nameMKTD3 ^ "-system Library Index (" ^ nameMKTD3 ^ "-theory)"), "HTML Index", "MKTD3_html_generator.ML from verified_theorems.ML", ("Complete " ^ nameMKTD3 ^ "-system lambda-term library with proof term sizes and clickable formulas.")),
      ("05", "proofs.html", "Theorems & Inference Rules Gallery", "HTML Index", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Index of all theorems and primitive/derived inference rules by name; each entry shows its own status (Verified, or Postulated / Depends on Unchecked)."),
      ("06", "dependent_types.html", "Dependent Types, Families, Sigma/Pi & Universes", "HTML Index", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Dependent types, families, Sigma/Pi, cardinals, and Grothendieck-Tarski universes ordered via mktd1/library/order_dependent_types.txt."),
      ("07", "metatheory.html", "Metatheory, Explicit Substitution & Incompleteness", "HTML Index", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Reflection, explicit substitution, and incompleteness entries ordered via mktd1/library/order_metatheory.txt (" ^ sec4_range_plain ^ " and " ^ sec5_range_plain ^ ")."),
      ("08", "symbols.html", "Algorithmic Symbol, Operator & Type Registry", "HTML Index", "mktd1/site/MKTD1_html_generator.ML", "Complete registry of hyperlinked symbols, operators, connectives, predicates, and kernel types."),
      ("09", "symbols/index.html", "Symbol Pages (Quotation, Antiquotation, Encoding, Embedding, Interpretation, Types & Binders)", "HTML Directory", "mktd1/site/MKTD1_html_generator.ML", personal_sym_count_str ^ (" standalone reference pages under generated/symbols/<slug>.html explaining the mathematical semantics of quotation/antiquotation, Enc/Dec, Emb, mu_A, Class, binders, and dependent conditionals in " ^ nameMKTD1 ^ "-system and " ^ nameMKTD3 ^ "-system.")),
      ("10", "proofs/index.html", "Individual Entity & Certificate Pages (" ^ full_range_plain ^ ")", "HTML Directory", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Index of " ^ total_entry_count_str ^ " standalone entity pages under generated/proofs/<Name>.html."),
      ("11", "sections/sec-1.html", "Section 1: Propositional Logic (" ^ sec1_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Standalone Section 1 index page."),
      ("12", "sections/sec-2.html", "Section 2: Predicate Logic (" ^ sec2_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Standalone Section 2 index page."),
      ("13", "sections/sec-3.html", "Section 3: Set/Class Foundations (" ^ sec3_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Standalone Section 3 index page."),
      ("14", "sections/sec-4.html", "Section 4: Metalogical Laws (" ^ sec4_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Standalone Section 4 index page."),
      ("15", "sections/sec-5.html", "Section 5: Incompleteness Statements (" ^ sec5_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Standalone Section 5 index page."),
      ("16", "theory_db.json", (nameMKTD1 ^ "-system Machine-Readable Entity Database"), "JSON Export", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", total_entry_count_str ^ (" " ^ nameMKTD1 ^ "-theory kernel entries with Unicode, SML Kernel AST, HTML-linked Unicode, and hyperlinked LaTeX fields.")),
      ("17", mktd3_library_stem ^ ".json", (nameMKTD3 ^ "-system Machine-Readable Library"), "JSON Export", "MKTD3_html_generator.ML from verified_theorems.ML", ("Type-checked " ^ nameMKTD3 ^ "-theory records in structured JSON format, including current counts and assumptions.")),
      ("18", (entries_stem ^ ".md"), "Markdown Kernel Entity Database", "Markdown", "MKTD1_html_generator.ML from mktd1/main/newchecker.ML", "Markdown edition of all " ^ total_entry_count_str ^ " entries (" ^ full_range_plain ^ ")."),
      ("19", "changelog.html", "Kernel Entity Database & Presentation Changelog", "HTML Document", "mktd1/site/MKTD1_html_generator.ML", "Documented changelog of additions (Dunaev pairs, Dunaev class-lists, Incompleteness, Metatheory), renumberings, and presentation pipeline revisions."),
      ("20", "glossary.html", "Glossary", "HTML Glossary", "glossary_page.ML from docs/reference/glossary.txt", "What the words used on the site mean, in plain language."),
      ("21", "certificates/recursion_theorem_zf.cert.json", "Peano Arithmetic and Induction Check Report", "JSON Certificate", "export_certificates_and_bundles.ML from peano_inductive_recursion.ML", "Checked arithmetic and induction proof programs with their explicit helper assumptions; not a general ZF recursion proof."),
      ("22", "export/ObeliskTheorems.lean", "Lean 4 Mechanized Set/Class Theorem Export Bundle", "Lean 4 Source", "export_certificates_and_bundles.ML from nbg_compiler.ML & verified_theorems.ML", ("Lean 4 export bundle (namespace Obelisk.Export) of core verified " ^ nameMKTD3 ^ "-theory theorems (Russell non-sethood, Cantor diagonal, Schroeder-Bernstein, set algebra).")),
      ("23", "export/obelisk_unfolded.ML", "Monolithic Unfolded Obelisk SML'97 / PolyML / CakeML Bundle", "Standard ML Source", "export_certificates_and_bundles.ML from program/*.ML", "Self-contained monolithic SML'97 compilation unit inlining dependency-ordered kernel, compiler, and proof modules without PolyML.use pragmas."),
      ("24", "README.md", "Strictly ML-Generated Artifacts Directory Documentation", "Markdown Document", "export_certificates_and_bundles.ML", "Provenance, regeneration commands, and architectural documentation for obeliskproofassistant.github.io/generated/.")
    ]
    fun render_row (idx, rel, title, kind, gen, desc) =
      "      " ^ htTrA [htAttr "id" ("gen-" ^ idx), htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" rel, htAttr "class" "num-anchor"] idx) ^ "\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Artifact" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (htAA [htAttr "href" rel, htAttr "class" "sym-link"] (htCode ("generated/" ^ html_escape rel) ^ " &mdash; " ^ html_escape title)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Format" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" "badge badge-def"] (html_escape kind)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("ML Provenance") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htCode (html_escape gen)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Description" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (html_escape desc) ^ "\n            ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
    val hdr = make_html_header (
      ("Obelisk Proof Assistant &mdash; Strictly ML-Generated Artifacts Directory (" ^ htCode "generated/" ^ ")"),
      ("Every file in " ^ htCode "obeliskproofassistant.github.io/generated/" ^ " is emitted exclusively by Standard ML scripts in " ^ htCode "set_theory_prover/program/" ^ "."),
      "",
      false
    )
    val body =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "generated-index"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("ML-Generated Output Registry (" ^ Int.toString (List.length files) ^ " Primary Artifacts + " ^ total_entry_count_str ^ " Standalone Entry Pages + " ^ personal_sym_count_str ^ " Symbol Pages)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("AI processes are strictly forbidden to edit any file inside " ^ htCode "generated/" ^ " directly; all outputs are produced by running " ^ htCode ("bash tools/export_site.sh --only MKTD1") ^ ", " ^ htCode ("bash tools/export_site.sh --only MKTD3") ^ ", and " ^ htCode ("poly -q --use site/export_certificates_and_bundles.ML") ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "ID" ^ "\n            " ^ htThA [htAttr "class" "col-entity"] ("Generated Artifact Record (Vertical Field Table)") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat (List.map render_row files) ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer
  end;

val _ =
  let
    val _ = (OS.FileSys.mkDir generated_out_dir handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/sections") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/proofs") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/data") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/glossary") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/decisions") handle _ => ())
    val _ = generate_all_personal_symbol_pages ()
    val _ = stage_done "symbol pages"
    val _ = write_both (system_index_page nameMKTD1) (make_html_header (nameMKTD1, "Reference index", "", false) ^
      htUl (String.concat (map (fn (href, label) => htLi (htAA [htAttr "href" href] label))
        [(outline_mktd1_stem ^ ".html", "Outline"), (entries_page, "Index entries"),
         ("symbols/index.html", "Symbol index"), ("proofs/defined_symbols.html", "Registered definitions"),
         ("proofs/constructors.html", "Proof constructors"),
         ("../syntaxes/mktd1_syntax.pdf", nameMKTD1 ^ " syntax (PDF)"),
         ("../rules/mktd1_rules.pdf", nameMKTD1 ^ " rules (PDF)"),
         ("../models/mktd1_model.pdf", nameMKTD1 ^ " model (PDF)")])) ^ html_footer)

    (* 0. Directory Index (generated/index.html), Build Metadata (generated/BUILD.json, #8086) & LaTeX Statements (#8088) *)
    val _ = write_both "index.html" (render_generated_index_page ())
    val build_info = git_head_info ()
    val (build_hash, build_datetime_iso, build_datetime_display, build_date_ymd) = format_git_build_info build_info
    val kernel_url = "https://github.com/georgydunaev/set_theory_prover/blob/" ^ #1 build_info ^ "/program/"
    val build_json =
      "{\n" ^
      "  \"commit\": \"" ^ json_escape build_hash ^ "\",\n" ^
      "  \"datetime_iso\": \"" ^ json_escape build_datetime_iso ^ "\",\n" ^
      "  \"datetime_display\": \"" ^ json_escape build_datetime_display ^ "\",\n" ^
      "  \"date_ymd\": \"" ^ json_escape build_date_ymd ^ "\",\n" ^
      "  \"kernel_sources\": {\n" ^
      "    \"05_rules.ML\": \"" ^ kernel_url ^ "mktd1/kernel/05_rules.ML\",\n" ^
      "    \"07_theorems.ML\": \"" ^ kernel_url ^ "mktd1/kernel/07_theorems.ML\",\n" ^
      "    \"typetheory.ML\": \"" ^ kernel_url ^ "mktd1/kernel/typetheory.ML\"\n" ^
      "  },\n" ^
      "  \"mktd1_entries\": " ^ total_entry_count_str ^ ",\n" ^
      "  \"personal_symbol_pages\": " ^ personal_sym_count_str ^ "\n" ^
      "}\n"
    val _ = write_both "BUILD.json" build_json
    val _ = AstLinkedPrinter.verify_ast_printer_consistency all_kernel_entries_and_asts
    val _ = print ("[STP EXPORT] LaTeX statement files: " ^
                   Int.toString (AstLinkedPrinter.emit_latex_statement_files all_kernel_entries_and_asts) ^ "\n")

    (* 1. List of all entries (entries_page, .md, .txt), JSON (theory_db.json) *)
    val full_html = html_header ^ render_entry_index "" all_kernel_entries ^ html_footer
    val full_md = render_markdown_index (
      entries_title_plain,
      ("Every definition, axiom, inference rule and theorem of " ^ nameMKTD1 ^ ", generated by `MKTD1_html_generator.ML` from the kernel (`program/mktd1/kernel/`) and its library (`program/mktd1/library/`), without the HTML page layout."),
      all_kernel_entries
    )
    val full_json = render_json_db all_kernel_entries
    val _ = write_both entries_page full_html
    (* [WHY] #8218: one text mirror per document, Markdown (llms.txt links it); the plain-text
       copies (.txt) of the entries, proofs, dependent_types, metatheory and symbols are retired. *)
    val _ = write_both (entries_stem ^ ".md") full_md
    val _ = write_both entries_header_page entries_header_html
    val _ = write_both "theory_db.json" full_json
    val _ = stage_done "entries and JSON"
    val _ = write_outline ()
    val _ = stage_done "outline, derivations and lemmas"
    val _ = List.app remove_generated retired_outputs
    val _ =
      let
        val notation_src =
          (let
             val ins = TextIO.openIn "../NOTATION.txt"
             val s = TextIO.inputAll ins
             val _ = TextIO.closeIn ins
           in s end) handle _ => ""
        val notation_hdr =
          "# AUTO-GENERATED MIRROR OF set_theory_prover/NOTATION.txt -- DO NOT EDIT DIRECTLY.\n" ^
          "# Source: set_theory_prover/NOTATION.txt\n" ^
          "# Generator: set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML\n" ^
          "# Regenerate: cd /botworkspace/set_theory_prover && bash tools/export_site.sh --only MKTD1\n\n"
      in
        if notation_src <> "" then write_both "notation.txt" (notation_hdr ^ notation_src) else ()
      end

    (* 3. Theorems & Inference Rules Gallery (generated/proofs.html) *)
    val theorems_and_rules = List.filter (fn ((_, _, st, _, _, _), _) =>
      st = "Theorem" orelse st = "Inference Rule") all_kernel_entries
    val proofs_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Theorems &amp; Inference Rules Gallery",
      "Generated directly from " ^ htCode "set_theory_prover/program/mktd1/main/newchecker.ML" ^ " via " ^ htCode "mktd1/site/MKTD1_html_generator.ML" ^ " (" ^ Int.toString (List.length theorems_and_rules) ^ " theorems and inference rules; the Verification line of each entry says whether it is kernel-checked or rests on an unchecked postulate).",
      "",
      false
    )
    val _ = write_both "proofs.html" (proofs_hdr ^ render_entry_index "" theorems_and_rules ^ html_footer)
    val _ = write_both "proofs.md" (render_markdown_index (
      ("Obelisk Proof Assistant " ^ g_em_dash ^ (" Theorems & Inference Rules Gallery (" ^ nameMKTD1 ^ "-system)")),
      "Agent-friendly Markdown edition of all " ^ Int.toString (List.length theorems_and_rules) ^ (" kernel theorems and inference rules in `" ^ nameMKTD1 ^ "-system`."),
      theorems_and_rules
    ))

    (* 4. Dependent Types & Families Index (generated/dependent_types.html) *)
    val dep_order_names = read_entry_order_file "order_dependent_types.txt"
    fun is_dep_entry ((num, _, _, _, _, _), _) =
      let val ename = lookup_entry_name (clean_plain_text num)
      in
        List.exists (fn w => w = ename) dep_order_names
      end
    val dep_entries = List.filter is_dep_entry all_kernel_entries
    val dep_hdr = make_html_header (
      ("Obelisk Proof Assistant &mdash; Dependent Types, Families, " ^ g_greek_cap_sigma ^ "/" ^ g_greek_cap_pi ^ " &amp; Universes"),
      ("Directly generated from " ^ htCode "mktd1/main/newchecker.ML" ^ " via " ^ htCode "mktd1/library/order_dependent_types.txt" ^ "."),
      "",
      false
    )
    val _ = write_both "dependent_types.html" (dep_hdr ^ render_entry_index "" dep_entries ^ html_footer)
    val _ = write_both "dependent_types.md" (render_markdown_index (
      ("Obelisk Proof Assistant " ^ g_em_dash ^ " Dependent Types, Families, " ^ g_greek_cap_sigma ^ "/" ^ g_greek_cap_pi ^ " & Universes"),
      "Directly generated from `mktd1/main/newchecker.ML` via `mktd1/library/order_dependent_types.txt`.",
      dep_entries
    ))

    (* 5. Metatheory, Reflection & Incompleteness Index (generated/metatheory.html) *)
    val meta_order_names = read_entry_order_file "order_metatheory.txt"
    fun is_meta_entry ((num, _, _, _, _, _), _) =
      let val ename = lookup_entry_name (clean_plain_text num)
      in
        List.exists (fn w => w = ename) meta_order_names
      end
    val meta_entries = List.filter is_meta_entry all_kernel_entries
    val meta_grouped = group_by_section_base entries_page meta_entries
    val meta_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Metatheory, Explicit Substitution &amp; Incompleteness",
      "Directly generated from " ^ htCode "mktd1/main/newchecker.ML" ^ " via " ^ htCode "mktd1/library/order_metatheory.txt" ^ " (" ^ sec4_range_html ^ " and " ^ sec5_range_html ^ ").",
      "",
      false
    )
    val _ = write_both "metatheory.html" (meta_hdr ^ render_sections meta_grouped ^ html_footer)
    val _ = write_both "metatheory.md" (render_markdown_index (
      ("Obelisk Proof Assistant " ^ g_em_dash ^ " Metatheory, Explicit Substitution & Incompleteness"),
      "Directly generated from `mktd1/main/newchecker.ML` via `mktd1/library/order_metatheory.txt`.",
      meta_entries
    ))

    (* 6. Algorithmic Symbol & Type Index (generated/symbols.html, symbols.md) *)
    val _ = write_both "symbols.html" (render_symbols_page ())
    val _ = write_both "symbols.md" (render_symbols_markdown ())
    val _ = stage_done "indexes"

    (* 6a. Changelog; glossary and design decisions (glossary/<part>.html, decisions/<part>.html) *)
    val _ = write_both "changelog.html" (render_changelog_page ())
    val _ = List.app (fn (path, html) => write_both path html) (render_glossary_pages ())
    val _ = stage_done "glossary and decisions"

    (* 7. Individual Section Pages (generated/sections/sec-1.html .. sec-5.html) *)
    val grouped_for_subpages = group_by_section_base ("../" ^ entries_page) all_kernel_entries
    val _ = List.app (fn (sec_id, sec_title, sec_desc, rows) =>
      let
        val sec_hdr = make_html_header (
          "Obelisk Entity Database &mdash; " ^ sec_title,
          sec_desc ^ " (Generated directly from " ^ htCode "mktd1/main/newchecker.ML" ^ " via " ^ htCode "mktd1/site/MKTD1_html_generator.ML" ^ ").",
          "../",
          true
        )
        val sec_body = render_sections [(sec_id, sec_title, sec_desc, rows)]
      in
        write_both (section_page sec_id) (sec_hdr ^ sec_body ^ html_footer_sub)
      end) grouped_for_subpages
    val _ = stage_done "section pages"

    (* 8. Individual Standalone Entry Pages (generated/proofs/<ename>.html & generated/proofs/index.html) *)
    val proofs_idx_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Standalone Entity &amp; Certificate Pages (" ^ full_range_html ^ ")",
      "All " ^ total_entry_count_str ^ " kernel entries generated directly from " ^ htCode "set_theory_prover/program/mktd1/main/newchecker.ML" ^ ". " ^
        htAA [htAttr "href" "aliases.html"] "Proof aliases" ^ " are the derived rules shown as one step in derivations.",
      "../",
      true
    )
    val proofs_idx_body = htP (htAA [htAttr "href" "defined_symbols.html"] "Defined symbols") ^
                          render_entry_index "../" all_kernel_entries
    val _ = write_both "proofs/index.html" (proofs_idx_hdr ^ proofs_idx_body ^ html_footer_sub)

    val () = check_shared_theorems nameMKTD1 (fn n => List.exists (fn ((num, _, _, _, _, _), _) =>
               lookup_entry_name (clean_plain_text num) = n) all_kernel_entries)
    val _ = List.app (fn e =>
      let
        val ((num, title, status, _, _, _), _) = e
        val clean_num = clean_plain_text num
        val ename = lookup_entry_name clean_num
        val clean_title = html_escape (clean_plain_text title)
        val clean_status = html_escape (clean_plain_text status)
        val (sec_id, sec_title, _) = section_info clean_num
        val row_html = render_entry_row_ctx true ("../" ^ entries_page) e
        val item_hdr = make_html_header (
          outline_position ename ^ " " ^ clean_title,
          clean_status ^ " " ^ htCode ename ^ " in section " ^ sec_title ^ " &mdash; " ^ htAA [htAttr "href" (("../" ^ entries_page ^ "#") ^ ename), htAttr "style" "color: #38bdf8;"] ("see it in its section"),
          "../",
          false
        )
        (* [WHY] the description of the whole section read as if it described this entry *)
        val item_body = render_sections [(sec_id, "Details", "", [row_html])]
        val page_html = if String.isPrefix "Theorem" clean_status then
          theorem_page (outline_position ename, clean_title, ename, row_html)
          else item_hdr ^ item_body ^ html_footer_sub
      in
        write_both (entry_proof_page ename) page_html
      end) all_kernel_entries
    val _ = stage_done "entry pages"
    val _ = write_symbol_references ()
    val _ = stage_done "symbol references"
    (* Constructor notes and links also appear on symbol and section pages.
       Render them after all MKTD1 HTML is written. *)
    val quoted_dir = "'" ^ String.translate
      (fn #"'" => "'\"'\"'" | c => String.str c) generated_out_dir ^ "'"
    val _ = if OS.Process.isSuccess (OS.Process.system
      ("python3 ../tools/render_proof_constructors.py " ^ quoted_dir)) then ()
      else raise Fail ("Could not render the " ^ nameMKTD1 ^ " proof constructors")
    val _ = stage_done "proof constructors"

    val _ = print ("Successfully generated " ^ total_entry_count_str ^ " verified kernel entries (build-time AST consistency check passed) in generated/\n")
  in
    ()
  end;

val _ = publish_pages nameMKTD1 generated_out_dir;
