(**
  program/mktd1/site/mktd1_symbol_index.ML
  Writing pages; pages of registered symbols, symbol index, glossary and
  decisions pages.
  Loaded by MKTD1_html_generator.ML, after the files it loads before this one.
**)

fun lemma_statement_page name = "theorems/" ^ name ^ ".html";

fun write_both rel_path content =
  let
    val scoped = String.isSuffix ".html" rel_path andalso
      (String.isPrefix "proofs/" rel_path orelse String.isPrefix "theorems/" rel_path orelse
       List.exists (fn name => name = rel_path)
         [entries_page, entries_header_page, "proofs.html", "dependent_types.html",
          "metatheory.html", outline_mktd1_stem ^ ".html"])
    val _ = write_file (generated_out_dir ^ "/" ^ rel_path)
      (if scoped then
         let val marker = htOpenA "p" (htClass "subtitle")
             val (head, rest) = Substring.position marker (Substring.full content)
             val labelled = if Substring.isEmpty rest then content else
               Substring.string head ^ marker ^ (nameMKTD1 ^ " &middot; ") ^
               Substring.string (Substring.triml (size marker) rest)
         in theory_html InMKTD1 false labelled end
       else content)
  in
    ()
  end;

(* Standalone references for registered symbols outside the numbered index. *)
fun write_symbol_references () =
  let
    fun list_block items =
      htUl ("\n" ^ String.concatWith "\n" items ^ "\n")

    fun page key path status formula =
      let
        val (kind,s,n) = key
        fun uses name =
          case List.find (fn (id,_) => id=name) (!entry_occurrences) of
              SOME (_,(_,items)) =>
                Vector.exists (fn (PrintOccurrence.Named k,_) => k=key | _ => false) items
            | NONE => false
        val entries = List.filter (uses o #1) entry_registry
        fun entry_item (name,_) =
          htLi (htAA [htAttr "href" (name ^ ".html")] (html_escape name))

        val back = htAA [htAttr "href" "defined_symbols.html"] "Defined symbols"
        val header = make_html_header (html_escape s,back,"../",false)
        val summary = htP (symbol_category key ^ " of arity " ^ Int.toString n ^ ". " ^ status)
        val explanation =
          if s = "PureGraph" andalso kind = PrintOccurrence.Predicate then
            [htP ("Every member of the graph is an ordered pair of sets. " ^
                  "For example, the empty graph satisfies PureGraph because it has no members. " ^
                  "So does a graph whose only member is the ordered pair (a, b), " ^
                  "whenever a and b are sets.")]
          else []
        val definition =
          case formula of
              NONE => []
            | SOME fm =>
                let
                  val marked = capture_occurrences (fn () =>
                    (with_show_types false (fn () => Truth.Expression.dStr dStr_init fm), ""))
                  val _ = entry_occurrences := (path,marked) :: !entry_occurrences
                in
                  [htH2 "Defining formula",
                   htPre (render_occurrences UnicodeView ("../" ^ entries_page) path false "")]
                end
        val index =
          if null entries then []
          else [htH2 "Index uses", list_block (map entry_item entries)]
        val body = String.concatWith "\n" ([summary] @ explanation @ definition @ index)
      in
        write_both path (header ^ body ^ "\n" ^ html_footer_sub)
      end
    fun registered (key,name) =
      let val path = registered_reference name
      in
        if List.exists (fn (id,_) => id=name) entry_registry then ()
        else if KernelDefinitions.is_binder_definition name then
          page key path "Registered binder definition."
            (SOME (KernelDefinitions.binder_canonical_formula name))
        else
          let
            val cert = KernelDefinitions.lookup_cert name
            val status =
              case KernelDefinitions.def_unchecked_assumption cert of
                  NONE => "Checked definition."
                | SOME dep => "Assumes " ^ html_escape dep ^ "."
          in page key path status (SOME (KernelDefinitions.def_formula cert)) end
      end
    val _ = List.app registered symbol_definitions
    val _ = List.app (fn (key,path) =>
      page key path "This symbol has no registered defining formula." NONE) (!observed_symbols)

    fun item (key as (_,s,_),name) =
      htLi (htAA [htAttr "href" ("../" ^ registered_reference name)] (html_escape s) ^
            " (" ^ symbol_category key ^ ")")
    val header = make_html_header
      ("Defined symbols", ("Definitions and binders registered in " ^ nameMKTD1 ^ "."), "../", false)
    val directory = list_block (map item symbol_definitions)
  in
    write_both "proofs/defined_symbols.html" (header ^ directory ^ "\n" ^ html_footer_sub)
  end;

use "mktd1/site/symbol_pages.ML";
use "mktd1/site/ast_linked_printer.ML";

val personal_sym_count_str = Int.toString (List.length personal_symbol_pages);

val registry_tokens =
  List.map (fn item => (item, "Operator / Connective / Constant")) utf8_operators @
  List.map (fn item => (item, "Type / Predicate / Function / Variable")) word_symbols;

(* Render Pure-Text & Markdown Symbol Mirrors (generated/symbols.txt & generated/symbols.md) *)
fun render_symbols_plain_text () =
  let
    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest
    val tagged_all =
      registry_tokens
    fun render_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym)
        val def_txt = clean_plain_text (symbol_formal_or_natural_def (sym, href, desc))
      in
        "[" ^ Int.toString idx ^ "] " ^ sym ^ "  (ASCII: " ^ sym_ansii ^ " | LaTeX: " ^ ltx ^ ")\n" ^
        "  Category: " ^ cat_label ^ "\n" ^
        "  Target:   " ^ href ^ " -- " ^ desc ^ "\n" ^
        "  Meaning:  " ^ def_txt ^ "\n\n"
      end
    val hdr =
      "===============================================================================\n" ^
      "AUTO-GENERATED BY set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML\n" ^
      "SOURCE: set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML & program/mktd1/site/symbol_pages.ML\n" ^
      "REGENERATE: cd /botworkspace/set_theory_prover && bash tools/export_site.sh --only MKTD1\n" ^
      "OBELISK PROOF ASSISTANT -- ALGORITHMIC SYMBOL, TYPE & VARIABLE REGISTRY (" ^
      Int.toString (List.length tagged_all) ^ " TOKENS, " ^ personal_sym_count_str ^ " SYMBOL PAGES)\n" ^
      "===============================================================================\n\n"
  in
    hdr ^ String.concat (List.map render_row (number_tagged 1 tagged_all))
  end;

fun render_symbols_markdown () =
  let
    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest
    val tagged_all =
      registry_tokens
    fun render_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym)
        val def_txt = clean_plain_text (symbol_formal_or_natural_def (sym, href, desc))
      in
        "### " ^ Int.toString idx ^ ". `" ^ sym ^ "` (" ^ desc ^ ")\n" ^
        "- **ASCII**: `" ^ sym_ansii ^ "`\n" ^
        "- **LaTeX**: `" ^ ltx ^ "`\n" ^
        "- **Category**: " ^ cat_label ^ "\n" ^
        "- **Reference Page**: `" ^ href ^ "`\n" ^
        "- **Definition**: " ^ def_txt ^ "\n\n"
      end
    val hdr =
      htCommentOpen ^ " AUTO-GENERATED BY set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML " ^ htCommentClose ^ "\n" ^ ("# Obelisk Proof Assistant " ^ g_em_dash ^ " Algorithmic Symbol, Type & Variable Registry\n\n") ^ "Lightweight Markdown mirror of `generated/symbols.html` (" ^ Int.toString (List.length tagged_all) ^ " registered tokens and " ^ personal_sym_count_str ^ " symbol reference pages).\n\n"
  in
    hdr ^ String.concat (List.map render_row (number_tagged 1 tagged_all))
  end;

(* Render ML-Generated Changelog Page (generated/changelog.html) *)
fun render_changelog_page () =
  let
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Changelog &amp; Revision History",
      ("Formal audit trail of added, renumbered, and refined kernel entities, proof compilers, and presentation pipelines in " ^ nameMKTD1 ^ " and " ^ nameMKTD3 ^ "."),
      "",
      false
    )
    (* id, version, the changes: (subject, text) *)
    fun release (id, version, changes) =
      htH2A [htAttr "id" id] version ^
      htUl (String.concat (List.map (fn (subject, text) => htLi (htStrong subject ^ ": " ^ text)) changes)) ^ "\n"
    val body = htSectionA [htAttr "class" "entries-section", htAttr "id" "changelog"] (String.concat (List.map release [
      ("rel-1-5-0", (htStrong "v1.5.0" ^ " &middot; " ^ build_stamp_html ""),
       [("Gentzen Inference Bar &amp; Term Sort", ("Rendered primitive and derived inference rules (rul_modus_ponens, rul_forall_abstraction&ndash;rul_generalisation) with a true horizontal Gentzen inference line across LaTeX (" ^ htCode "\\dfrac" ^ "), HTML Unicode, and ASCII, and standardized the polymorphic term-expression sort name to " ^ htCode "Term" ^ " (" ^ htCode "Term.Expression" ^ ").")),
        ("Index Audit (axm_prop_weakening&ndash;thm_second_incompleteness) &amp; Dynamic Build Timestamps", ("Aligned brace nesting in def_class_lists " ^ htCode "def_class_lists" ^ " with def_dunaev_ordered_pair&ndash;thm_dunaev_second_projection " ^ htCode "def_dunaev_ordered_pair" ^ ", corrected def_is_cardinal " ^ htCode "def_is_cardinal" ^ " to Definition and axm_meta_generalisation antiquotation " ^ htCode "&LeftDoubleBracket;A&RightDoubleBracket;" ^ ", grounded " ^ htCode ("&empty; set") ^ " explicitly in axm_omega_is_set " ^ htCode "axm_omega_is_set" ^ " and axm_heredity " ^ htCode "axm_heredity" ^ ", and enabled automatic UTC build timestamps and Git commit hash generation."))]),
      ("rel-1-4-0", (htStrong ("v1.4.0 &mdash; 2026-11-20")),
       [("Transfinite Recursion &amp; Von Neumann Hierarchy", ("Conditional transfinite-recursion and hierarchy results on " ^ htCode "On" ^ " and the Von Neumann Cumulative Hierarchy " ^ htCode "V_&alpha;" ^ " in " ^ htCode (nameMKTD1 ^ "-system") ^ " (entries def_domain_restriction&ndash;thm_von_neumann_hierarchy_by_transfinite_recursion: " ^ htCode "def_domain_restriction" ^ ", " ^ htCode "def_transfinite_approximation" ^ ", " ^ htCode "def_transfinite_recursion_graph" ^ ", " ^ htCode "def_von_neumann_step_generator" ^ ", " ^ htCode "thm_transfinite_approx_coherence" ^ ", " ^ htCode "thm_transfinite_recursion_equation" ^ ", " ^ htCode "thm_transfinite_recursion_uniqueness" ^ ", " ^ htCode "thm_von_neumann_hierarchy_by_transfinite_recursion" ^ ") and " ^ htCode (nameMKTD3 ^ "-system") ^ " (" ^ htCode "thm_domain_restriction_elem_iff" ^ "&ndash;" ^ htCode "thm_von_neumann_hierarchy_by_transfinite_recursion_step" ^ ("). Entries thm_approx_coherence_on_overlap and thm_recursion_graph_unique derive approximation coherence and uniqueness for class functions with domain On. " ^ nameMKTD3 ^ " proves restriction membership in thm_domain_restriction_elem_iff. The coherence and uniqueness step theorems assume restriction equality and local recursion equations. The equation step transfers a local equation under value and restriction agreement. The hierarchy step composes two assumed equalities. These results do not construct a global recursion witness. Existence and discharge of the remaining premises are open formalization obligations; see the exact statements on the generated theorem pages."))),
        ("Reduced Variable Substitution &amp; Dependent Bridges", ("Defined the class conditional " ^ htCode ("SubstVar(t, x, v)") ^ " = IF v = x THEN t ELSE v FI (intended as atomic substitution on codes of variables; the link through Enc is not formalised) inside " ^ htCode (nameMKTD1 ^ "-theory") ^ " (entries def_reduced_var_subst " ^ htCode "def_reduced_var_subst" ^ " and thm_reduced_var_subst_laws " ^ htCode "thm_reduced_var_subst_laws" ^ ") and " ^ htCode (nameMKTD3 ^ "-theory") ^ " (" ^ htCode "thm_reduced_var_subst_hit_and_miss" ^ ", " ^ htCode "thm_reduced_var_subst_diagonal_eval" ^ ", " ^ htCode "thm_reduced_var_subst_idempotent_self" ^ "), dependent &Sigma;/&Pi; family bridges (" ^ htCode "thm_sigma_family_model_dependent_pair_bridge" ^ "&ndash;" ^ htCode "thm_pi_family_model_dependent_product_bridge" ^ "), and unary vs. binary intersection inclusion (" ^ htCode "thm_unary_inter_subset_bin_inter" ^ ").")),
        ("Complete Section 3 Theorem Verification &amp; Axioms Used Audit", ("Replaced all Section 3 theorem AST placeholders with machine-checked " ^ htCode "Thm" ^ " witnesses (thm_intensionality, thm_ordinals_is_ordinal, thm_family_evaluation, thm_universal_class_inductive&ndash;thm_universal_class_not_cardinal, thm_transitive_class_induction, thm_dunaev_first_projection&ndash;thm_dunaev_second_projection, plus " ^ htCode "thm_intensionality_via_singleton_witness" ^ "&ndash;" ^ htCode "thm_burali_forti_ordinal_proper_class_step" ^ "), standardized theorem status to " ^ htCode "Verified" ^ ", and added automatic " ^ htStrong ("Axioms Used") ^ ", " ^ htStrong ("Definitions Used") ^ ", and " ^ htStrong ("Kernel Prf Nodes") ^ " rows to every theorem."))]),
      ("rel-1-3-0", (htStrong ("v1.3.0 &mdash; 2026-11-08")),
       [("Soundness Resolution (Ticket T1)", ("Resolved Tarski/L&ouml;b risk by retaining soundness axiom exclusively for the non-r.e. theory of the intended model &Fscr; (" ^ htCode "rul_soundness_of_full_theory" ^ "). Omitted base theory &Tscr; soundness to prevent contradiction with G&ouml;del's 2nd Incompleteness and L&ouml;b's Theorem. Documented metatheoretic status (+1 metalogic) and evaluation sublanguage Fm" ^ htSub "0" ^ ".")),
        ("Completeness Decoupling (Ticket T2)", ("Decoupled entry stm_negation_completeness_of_full_theory into two distinct axiomatic entries: Semantic Completeness of &Fscr; (" ^ htCode "stm_semantic_completeness_of_full_theory" ^ ", eval(&phi;) &rarr; &Fscr; &vdash; &phi;) and Negation-Completeness of &Fscr; (" ^ htCode "stm_negation_completeness_of_full_theory" ^ ", &not;(&Fscr; &vdash; &not;&phi;) &rarr; &Fscr; &vdash; &phi;). Corrected classifications from Definition to Axiom and updated verification tags to Postulated (Kernel Axiom)."))]),
      ("rel-1-2-0", (htStrong ("v1.2.0 &mdash; 2026-11-08") ^ " (Build " ^ htCode "918ea9f" ^ ")"),
       [("Build Provenance", ("Every generated page footer displays build hash, date, generator provenance, and direct links to source lines and changelog (Ticket W6).")),
        ("Source Line Links", ("Every kernel entity links directly to its definition line in " ^ htCode "set_theory_prover/program/mktd1/library/entries.ML" ^ " (Ticket W6).")),
        ("Proof Walkthroughs", ("Detailed constructor typing rules (ELam, EFn, ECompr, EFst, EApp, ESnd) and derived types, plus worked non-absurdity example " ^ htCode "thm_inter_subset_left" ^ " (Ticket T7).")),
        ("Notation Disambiguation", ("Disambiguated " ^ htCode ("&LeftDoubleBracket; &RightDoubleBracket;") ^ " (antiquotation vs model evaluation), " ^ htCode ("[ ]") ^ " (relational image vs Dunaev class-lists vs premise lists), and " ^ htCode "Set(X)" ^ " vs " ^ htCode "isSet(X)" ^ ". Defined Contexts &Delta; vs &Gamma; at first use (Ticket T6)."))]),
      ("rel-1-1-0", (htStrong ("v1.1.0 &mdash; 2026-10-24")),
       [("Added Entities", ("Added Dunaev Tagged Ordered Pairs (" ^ htCode "def_dunaev_ordered_pair" ^ ", " ^ htCode "thm_dunaev_first_projection" ^ ", " ^ htCode "thm_dunaev_second_projection" ^ ") and Dunaev Class-Lists (" ^ htCode "def_class_lists" ^ " def_class_lists).")),
        ("Renumbered Entities", ("Appended Dunaev pair definitions after Tarski-Grothendieck Universes (thm_ordinals_cardinal) as def_dunaev_ordered_pair&ndash;thm_dunaev_second_projection; Metalogical Laws shifted to Section 4 (axm_meta_instantiation&ndash;axm_meta_conecessitation) and Incompleteness to Section 5 (thm_loeb&ndash;thm_second_incompleteness).")),
        (((nameMKTD3 ^ "-system Library")), ("Published 100 mechanically type-checked lambda-term records (77 Derived Theorems + 16 Definitions + 7 Axioms) in " ^ htCode (mktd3_library_stem ^ ".html") ^ "."))]),
      ("rel-1-0-0", (htStrong ("v1.0.0 &mdash; 2026-09-15")),
       [("Initial Release", ("Complete formalization of Morse-Kelley class theory with Tarski-Grothendieck universes across Sections 1&ndash;5 (106 verified kernel records)."))])])) ^ "\n"
  in
    hdr ^ body ^ html_footer
  end;

(* The glossary and the design decisions, one page for each part: (path, html).
   [WHY] one source for what words mean; links to index entries are checked against entry_registry. *)
fun render_glossary_pages () = GlossaryPage.render "../docs" (List.map (fn (n, _) => n) entry_registry);
