(**
  program/mktd1/site/mktd1_entry_rows.ML
  One index entry as an HTML table, and the sections made of such tables.
  Loaded by MKTD1_html_generator.ML, after the files it loads before this one.
**)

(* "In plain words" row of an entry page, from docs/reference/plain_words.txt (same format as the glossary:
   "@ EntryName", then one sentence).  [WHY] a reader who does not read the formal
   notation gets one plain sentence; the formula stays the exact statement.  Unknown entry names
   stop the export, so the file cannot drift from the registry. *)
val plain_words_table : (string * string) list =
  let
    val names = List.map (fn (n, _) => n) entry_registry
    val es = GlossaryPage.parse (GlossaryPage.read_lines "../docs/reference/plain_words.txt")
  in
    List.map (fn {id, paras, ...} =>
      if List.exists (fn n => n = id) names then (id, String.concatWith " " paras)
      else raise Fail ("docs/reference/plain_words.txt: unknown entry " ^ id)) es
  end;

fun plain_words_row base_href (ename : string) : string =
  case List.find (fn (n, _) => n = ename) plain_words_table of
      NONE => ""
    | SOME (_, t) =>
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("In plain words") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (GlossaryPage.esc t ^
                 (if ename = "rul_in_t" then
                    let val root = if String.isPrefix "../" base_href then "../" else ""
                        fun term (id, label) = htAA [htAttr "href" (root ^ "glossary.html#" ^ id)] label
                    in " Glossary: " ^ String.concatWith ", " (List.map term
                      [("inference-rule", "inference rule"), ("side-condition", "side condition"),
                       ("postulate", "unchecked postulate")]) ^ "." end
                  else "")) ^ "\n            ") ^ "\n";

fun derivation_page name = name ^ "_derivation.html";
fun alias_page name = "alias_" ^ name ^ ".html";

fun model_proof ename =
  let
    val erasure =
      ("Work in the admissible fragment R of the " ^ nameMKTD1 ^ " model. In a base-theory derivation, ") ^
      "replace each assertion of T-provability by truth. Induction on the derivation preserves " ^
      "derivability: the object-level axiom instances are unchanged, the propositional rules " ^
      "commute with replacement, and substitution in each admissible quantifier rule commutes " ^
      "with replacing the entire assertion by a closed constant. Erasure introduces no free " ^
      "variables. The rules Omnis and Credo and the unchecked reflective postulates are excluded " ^
      "from base-theory derivations. "
    val argument =
      case ename of
        "thm_loeb" => SOME (erasure ^
          "Fix any formula p in the range of the formula quantifier under R. It is object-level, " ^
          "so erasure fixes p. If T proves that provability of p implies p, erasing that " ^
          "derivation gives a T-proof of truth implying p. Apply modus ponens to the proof of " ^
          "truth to obtain a T-proof of p. This establishes the implication for every such p. " ^
          "The full theory F contains it by its definition as the theory of the intended model.")
      | "thm_second_incompleteness" => SOME (erasure ^
          "If T proved the negation of its own provability of falsity, erasing that derivation " ^
          "would give a T-proof of the negation of truth. T also proves truth, so negation " ^
          "elimination would give a T-proof of falsity. Taking the contrapositive gives the " ^
          "displayed implication. It belongs to F by the definition of F.")
      | "stm_semantic_completeness_of_full_theory" => SOME (
          "Fix an admissible sentence whose evaluation in M is true. F is the theory of M, " ^
          "so that sentence belongs to F and follows with empty context. With free parameters " ^
          "the same argument uses validity under the assignments of the stated semantics.")
      | "stm_negation_completeness_of_full_theory" => SOME (
          "Fix a sentence of the intended classical model. If the sentence were false, its " ^
          "negation would be true and would belong to F by the definition of F. Therefore, " ^
          "if its negation does not belong to F, the sentence is true and belongs to F. " ^
          "This conclusion requires sentences. For an open formula such as x = empty set, different assignments can give opposite truth values, so neither the formula nor its negation need be valid under all assignments.")
      | "stm_base_subtheory_of_full" => SOME (
          "Take a base-theory derivation from the given context. Under each admissible " ^
          "assignment satisfying the context, its axioms hold in the intended model and " ^
          "each inference preserves validity. Induction on that derivation gives the conclusion " ^
          "under every such assignment, which is exactly consequence in F.")
      | _ => NONE
  in
    case argument of NONE => ""
    | SOME proof => htTr (htThA [htAttr "class" "field-name"] "Proof in the intended model" ^
        htTdA [htAttr "class" "field-value"] (htP proof ^
          htAA [htAttr "href" "../../models/mktd1_model.pdf"] (nameMKTD1 ^ " model and its admissibility conditions")))
  end;

(* Explanatory copy is authored here; the examples below use actual kernel values. *)
val in_context_rule = {constructor = "PInCtx_prf", page = "rule_in_context.html",
  title = "Using a proof under additional assumptions",
  description = "A proof obtained under one list of assumptions can be reused after more assumptions become available. InCtx appends the new assumptions in order. The theory and the conclusion stay the same."};

fun in_context_link () = htAA [htAttr "href" (#page in_context_rule)]
                              (#constructor in_context_rule);

fun proof_summary_html summary =
  str_replace (#constructor in_context_rule) (in_context_link ()) (html_escape summary);

fun render_proof_term_row base_href ename =
  let
    val prf_code =
      (* [WHY] no hand-written proof trees: every row shows Thm.prf_tree_summary of the real
         witness (two hand-typed trees for thm_empty_set_is_subclass and thm_universal_class_is_class_universe differed from the kernel proofs). *)
      (* [WHY] thm_loeb and thm_second_incompleteness rest on unchecked postulates; the row says which. Their informal
         toy outline was retired on 2026-12-04:
         no kernel checks it, so it is not shown as part of a proof. *)
      let
        val premise_note =
          if ename = "thm_loeb" then
            ("(* " ^ nameMKTD1 ^ " kernel proof: Incompleteness" ^ nameMKTD1 ^ "Kernel.thm_5_01_loeb, which rests on the unchecked postulate thm_loeb: *)\n")
          else if ename = "thm_second_incompleteness" then
            ("(* " ^ nameMKTD1 ^ " kernel proof: Incompleteness" ^ nameMKTD1 ^ "Kernel.thm_5_02_second_incompleteness, which rests on the unchecked postulates thm_second_incompleteness and thm_loeb: *)\n")
          else ""
      in
        case lookup_thm_kernel_witness ename of
            SOME th => premise_note ^ Thm.prf_tree_summary 4 (Thm.prf th)
          | NONE => lookup_prf_constructor ename
      end
    (* [WHY] the node count is its own row (Kernel Prf Nodes); not repeated in the proof term *)
    val prf_code =
      String.concatWith "\n"
        (List.filter (fn l => not (String.isPrefix "(* Total kernel Prf nodes" l))
          (String.fields (fn c => c = #"\n") prf_code))
    (* [WHY] the link to the step-by-step derivation is its own row, named like the row of a
       library lemma page, not a paragraph inside the proof term cell *)
    val derivation_row =
      if String.isPrefix "thm_" ename andalso Option.isSome (EntryProofs.witness ename) then
        "            " ^ htTr (htThA [htAttr "class" "field-name"] "Derivation" ^
          htTdA [htAttr "class" "field-value proof-cell"]
            (htAA [htAttr "href" (derivation_page ename)] "Every kernel inference step")) ^ "\n"
      else ""
  in
    "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Term") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htPreA [htAttr "class" "proof-term", htAttr "style" "margin:0; font-family:monospace; font-size:0.86rem; background:#0f172a; padding:0.5rem 0.75rem; border-radius:4px; color:#e2e8f0; overflow-x:auto;"] (htCode (proof_summary_html prf_code))) ^ "\n            ") ^ "\n" ^
    derivation_row ^ model_proof ename
  end;

val sInferBarSep = (" " ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ " ");

fun split_infer_bar (s: string) : (string * string) option =
  let
    val sep_len = String.size sInferBarSep
    val s_len = String.size s
    fun find_idx i =
      if i + sep_len > s_len then NONE
      else if String.substring(s, i, sep_len) = sInferBarSep then SOME i
      else find_idx (i + 1)
  in
    case find_idx 0 of
        NONE => NONE
      | SOME idx =>
          let
            val left0 = String.substring(s, 0, idx)
            val right0 = String.extract(s, idx + sep_len, NONE)
            val left1 =
              if String.size left0 > 0 andalso String.sub(left0, 0) = #"(" then
                String.extract(left0, 1, NONE)
              else left0
            val right1 =
              if String.size right0 > 0 andalso String.sub(right0, String.size right0 - 1) = #")" then
                String.substring(right0, 0, String.size right0 - 1)
              else right0
          in
            SOME (left1, right1)
          end
  end;

fun format_unicode_html_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => linkify_unicode_html_base base_href (ansi_to_html raw_s)
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_html =
            if prem_trimmed = "" then "&nbsp;"
            else linkify_unicode_html_base base_href (ansi_to_html prem_raw)
          val concl_html = linkify_unicode_html_base base_href (ansi_to_html concl_raw)
        in
          htSpanA [htAttr "class" "infer-frac", htAttr "title" "Gentzen horizontal inference rule: premises above the line, conclusion below the line"] (htSpanA [htAttr "class" "infer-num"] prem_html ^ htSpanA [htAttr "class" "infer-bar", htAttr "role" "separator", htAttr "aria-label" "inference line"] "" ^ htSpanA [htAttr "class" "infer-den"] concl_html)
        end;

fun format_ansii_html_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => linkify_ansii_html_base base_href (ansi_to_html raw_s)
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_html =
            if prem_trimmed = "" then "&nbsp;"
            else linkify_ansii_html_base base_href (ansi_to_html prem_raw)
          val concl_html = linkify_ansii_html_base base_href (ansi_to_html concl_raw)
        in
          htSpanA [htAttr "class" "infer-frac", htAttr "title" "Gentzen horizontal inference rule: premises above the line, conclusion below the line"] (htSpanA [htAttr "class" "infer-num"] prem_html ^ htSpanA [htAttr "class" "infer-bar", htAttr "role" "separator", htAttr "aria-label" "inference line"] "" ^ htSpanA [htAttr "class" "infer-den"] concl_html)
        end;

fun format_latex_linked_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => to_latex_linked_base base_href raw_s
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_ltx =
            if prem_trimmed = "" then "\\quad"
            else str_replace ",~" " \\quad " (to_latex_linked_base base_href prem_raw)
          val concl_ltx = to_latex_linked_base base_href concl_raw
        in
          "\\dfrac{" ^ prem_ltx ^ "}{" ^ concl_ltx ^ "}"
        end;

val format_unicode_html = format_unicode_html_base "";
val format_latex_linked = format_latex_linked_base "";

(* [WHY] #8128: the bare word "Verified" said neither how, where nor in which theory. The cell now
   states the system, the checker, the file whose load runs the check and the commit; the rows
   above it list the axioms and definitions used. The status string itself (EntryProofs.status,
   theory_db.json) is unchanged. *)
val factbook_tcb_url =
  "https://github.com/georgydunaev/set_theory_prover/blob/main/FACTBOOK.md#13-trusted-computing-base";

fun verification_cell (base_href: string) (proof_status: string) : string =
  if String.isPrefix "Verified" proof_status then
    let
      val rest = String.extract (proof_status, String.size "Verified", NONE)
      (* rows on proofs/ and sections/ get base_href ("../" ^ entries_page), rows of metatheory.html entries_page *)
      val glossary = (if String.isPrefix "../" base_href then "../" else "") ^ "glossary.html#status"
    in
      ("Kernel-checked in " ^ nameMKTD1 ^ ": the proof term is a kernel ") ^ htCode "Thm" ^ " (" ^
      htCode "program/mktd1/kernel/07_theorems.ML" ^ "), and " ^ htCode "EntryProofs.check_all" ^
      " re-derives exactly this statement from it with " ^ htCode "Thm.derive" ^ " when " ^
      htCode "program/mktd1/library/entry_proofs.ML" ^ " loads (gate " ^ htCode "tools/verify_kernels.sh" ^
      "). Axioms, definitions and extensions used: rows above" ^
      (if rest = "" then "" else "; " ^ ansi_to_html rest) ^ ". " ^
      htAA [htAttr "href" glossary] "What the statuses mean" ^ "; " ^
      htAA [htAttr "href" factbook_tcb_url] "what the kernel trusts" ^ "."
    end
  else ansi_to_html proof_status;

fun entry_proof_page name = "proofs/" ^ name ^ ".html";

fun transfer_condition_html base_href =
  let val root = if String.isPrefix "../" base_href then "../" else ""
  in transfer_condition (fn (name, label) =>
       htAA [htAttr "href" (root ^ entry_proof_page name)] (html_escape label))
  end;

datatype occurrence_format = UnicodeView | AsciiView | LatexView;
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
  open KernelDefinitions
  fun ordinary name =
    if is_alias name then NONE
    else Option.map (fn key => (key,name)) (def_named_head (lookup_cert name))
  fun binder name = ((if binder_is_class name then PrintOccurrence.ClassBinder
                      else PrintOccurrence.FormulaBinder, binder_symbol name, 1),name)
in List.mapPartial ordinary (list_registered_names ()) @ map binder (list_binder_names ()) end;

val primitive_symbol_pages = let open PrintOccurrence in
  [(Predicate,"Eq",2,"eq-pred"),(Predicate,"Less",2,"card-lt-pred"),
   (Predicate,"Sub",2,"sub-pred"),(Predicate,"LessEq",2,"card-leq-pred"),
   (Operator,"EmptySet",0,"emptyset-const"),(Operator,"Sets",0,"universal-class-const"),
   (Operator,"On",0,"on-const"),(Operator,"Omega",0,"omega-const"),
   (Operator,"Power",1,"power-op"),(Operator,"Dom",1,"dom-op"),
   (Operator,"Singleton",1,"singleton-op"),(Operator,"Image",2,"image-op"),
   (Operator,"UPair",2,"upair-op"),(Operator,"OPair",2,"opair-op"),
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

fun render_occurrences view base name schema fallback =
  let val format = case view of UnicodeView => format_unicode_html_base
                     | AsciiView => format_ansii_html_base | LatexView => format_latex_linked_base
      val prefix = "binding-" ^ Int.toString (!formula_instance) ^ "-"
      val _ = formula_instance := !formula_instance + 1
      fun latex text =
        if text = "{" then "\\{" else if text = "}" then "\\}"
        else if text = "pr(" then "\\mathrm{pr}(" else if text = "Dom(" then "\\mathrm{Dom}(" else if text = s_exis ^ "!" then "\\exists!"
        else if text = s_at_most_one_counting then "\\exists_{\\leq 1}"
        else if text = g_math_script_cap_p ^ "(" then "\\mathcal{P}(" else if text = "V" then "V"
        else case lookup_word_symbol text of SOME (_,_,tex) => tex
          | NONE => (case List.find (fn (glyph,_,_,_) => glyph = text) utf8_operators of
                       SOME (_,_,_,tex) => tex | NONE => str_replace "_" "\\_" text)
      val linked = ref ([] : PrintOccurrence.symbol list)
      fun token (role,text) =
        let val label = case view of LatexView => latex text
                          | AsciiView => html_escape (unicode_str_to_ansii text)
                          | UnicodeView => html_escape text
            fun link href = case view of
                LatexView => "\\href{" ^ href ^ "}{" ^ label ^ "}"
              | _ => htAA [htAttr "href" href, htAttr "class" "sym-link"] label
        in case role of
            PrintOccurrence.Free =>
              if text = "X" then
                let val href = resolve_sym_href base "symbols/variables.html"
                    val tip = if name = "rul_forall_abstraction" orelse name = "rul_exists_abstraction"
                              then "X specifies the type over which x ranges" else "Free variable X"
                in case view of LatexView => link href
                    | _ => htAA [htAttr "href" href, htAttr "class" "sym-link", htAttr "title" tip] label
                end
              else label
          | PrintOccurrence.Declaration id =>
              let val anchor = prefix ^ Int.toString id
              in case view of LatexView => "\\cssId{" ^ anchor ^ "}{" ^ label ^ "}"
                  | _ => htSpanA [htAttr "id" anchor] label end
          | PrintOccurrence.Bound id => link ("#" ^ prefix ^ Int.toString id)
          | PrintOccurrence.Named key =>
              (linked := key :: !linked; link (resolve_sym_href base (reference_page key)))
        end
  in case List.find (fn (key,_) => key = name) (!entry_occurrences) of
      NONE => format base fallback
    | SOME (_,((formula,typed),items)) =>
        let val raw = if schema then typed else formula
            val expected = ref []
            fun collect (PrintOccurrence.Named k,_) = (expected := k :: !expected; "")
              | collect _ = ""
            val _ = OccurrenceText.expand items collect raw
            val rendered = OccurrenceText.expand items token (format base raw)
            val label = case view of UnicodeView => "Unicode" | AsciiView => "ASCII" | LatexView => "LaTeX"
        in if !linked = !expected then rendered else
             raise Fail ("Symbol links lost in " ^ name ^ " (" ^ label ^ "): " ^
               String.concatWith ", " (map (fn (_,symbol,_) => symbol) (!expected))) end
  end;

val outline_positions = HashArray.hash 512 : string HashArray.hash;
fun outline_position name = valOf (HashArray.sub (outline_positions, name));

fun render_entry_row base_href ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val clean_num = clean_plain_text num
    val ename = lookup_entry_name clean_num
    val displayNum = outline_position ename
    val prf_ctor = lookup_prf_constructor ename
    val judg_str = lookup_judgements clean_num
    val clean_title = html_escape (clean_plain_text title)
    val ml_label = title_to_ml_label title
    val clean_status = html_escape (clean_plain_text status)
    val b_class = badge_class status
    val html_formula = render_occurrences UnicodeView base_href ename false formula
    val latex_formula = render_occurrences LatexView base_href ename false formula
    val ansii_formula = render_occurrences AsciiView base_href ename false formula
    val raw_ast = lookup_typed_ast_raw clean_num
    val clean_ast = clean_plain_text raw_ast
    val html_ast = render_occurrences UnicodeView base_href ename true raw_ast
    val latex_ast = render_occurrences LatexView base_href ename true raw_ast
    val ansii_ast = render_occurrences AsciiView base_href ename true raw_ast
    val clean_judg = clean_plain_text judg_str
    val html_judg = linkify_unicode_html_base base_href (ansi_to_html judg_str)
    val latex_judg = to_latex_linked_base base_href judg_str
    val ansii_judg = linkify_ansii_html_base base_href (ansi_to_html judg_str)
    val clean_side = clean_plain_text side_cond
    val html_side = linkify_unicode_html_base base_href (ansi_to_html side_cond)
    val latex_side = to_latex_linked_base base_href side_cond
    val ansii_side = linkify_ansii_html_base base_href (ansi_to_html side_cond)
    val clean_comment = clean_plain_text comment_str
    val html_comment = ansi_to_html comment_str
    val rel_root = if String.isPrefix "../" base_href then "../" else ""
    val name_href = base_href ^ "#" ^ ename
    (* [WHY] the badge is the metalevel of what the row shows (FACTBOOK section 6, values at 0):
       a formula and its schema are expressions (1); a side condition is a reflective formula (1);
       judgements speak about expressions (2). Until 2026-11-28 the rows were numbered 0 and 1. *)
    val badge0 = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a formula"] "1")
    val badge0_schema = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: the formula with the sort of each written symbol"] "1")
    val badge1_judg = (htSpanA [htAttr "class" "metalevel-badge lvl-2", htAttr "title" "Metalevel 2: judgements about the expressions of the formula"] "2")
    val badge1_side = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a side condition, a reflective formula"] "1")
    val schema_rows =
      if clean_ast = "" then ""
      else
        "            " ^ htTrA [htAttr "class" "row-schema row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Schema of Types (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0_schema ^ html_ast) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-schema row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Schema of Types (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0_schema ^ "\\(" ^ latex_ast ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-schema row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Schema of Types (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0_schema ^ ansii_ast) ^ "\n              ") ^ "\n            ") ^ "\n"
    val judg_row =
      if clean_judg = "" then ""
      else
        "            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode judgements"] (badge1_judg ^ html_judg) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-latex judgements"] (badge1_judg ^ "\\(" ^ latex_judg ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii judgements"] (badge1_judg ^ ansii_judg) ^ "\n              ") ^ "\n            ") ^ "\n"
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
    val side_row =
      if clean_side = "" orelse hide_side then ""
      else if ename = "rul_in_t" then
        htTr (htThA [htAttr "class" "field-name"] "Side Condition" ^
              htTdA [htAttr "class" "field-value side-cond"] (transfer_condition_html base_href))
      else
        "            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode side-cond"] (badge1_side ^ html_side) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-latex side-cond"] (badge1_side ^ "\\(" ^ latex_side ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii side-cond"] (badge1_side ^ ansii_side) ^ "\n              ") ^ "\n            ") ^ "\n"
    val comment_row =
      if clean_comment = "" then ""
      else
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Kernel Note") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] html_comment ^ "\n            ") ^ "\n"
    (* [WHY] Row order (2026-12-09): the statement (formula, judgements, side condition, schema of
       types), then the proof (proof term, derivation, proof in the model, kernel note), then what
       the proof uses, then where it is and how it was checked. *)
    val proof_term_row = render_proof_term_row base_href ename
    val axioms_used_row = render_axioms_used_html_row base_href ename
    val in_systems_row =
      case systems_cell rel_root (same_statement nameMKTD1 ename) of
          NONE => ""
        | SOME cell => "            " ^ htTr (htThA [htAttr "class" "field-name"] in_systems_label ^
                                              htTdA [htAttr "class" "field-value"] cell) ^ "\n"
    val src_line = lookup_entry_source_line ename
    val src_line_str = Int.toString src_line
    val src_url = "https://github.com/georgydunaev/set_theory_prover/blob/main/program/mktd1/library/entries.ML#L" ^ src_line_str
    val source_row =
      "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Source Line") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htAA [htAttr "href" src_url, htAttr "class" "sym-link", htAttr "target" "_blank", htAttr "title" ("View definition in set_theory_prover/program/mktd1/library/entries.ML at line " ^ src_line_str)] (htCode ("entries.ML:L" ^ src_line_str))) ^ "\n            ") ^ "\n"
  in
    "      " ^ htTrA [htAttr "id" ename, htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htSpanA [htAttr "id" ml_label] "" ^ htAA [htAttr "href" name_href, htAttr "class" "num-anchor", htAttr "title" ename] displayNum) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Title" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (clean_title ^ " " ^ htAA [htAttr "href" name_href, htAttr "class" "sym-link", htAttr "style" "font-size:0.78rem; margin-left:0.5rem;"] (htCode ("#" ^ ename))) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" ("badge " ^ b_class)] clean_status) ^ "\n            ") ^ "\n" ^ in_systems_row ^ plain_words_row base_href ename ^ "            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ html_formula) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0 ^ "\\(" ^ latex_formula ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ ansii_formula) ^ "\n              ") ^ "\n            ") ^ "\n" ^ judg_row ^ side_row ^ schema_rows ^ proof_term_row ^ comment_row ^ axioms_used_row ^ source_row ^ "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Verification" ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (verification_cell base_href proof_status) ^ "\n            ") ^ "\n" ^ "            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
  end;

(* A row of a section page: what the entry states, with its side condition, and a link to its page.
   [WHY] #8434: the formula in the other notations, the schema and what the proof uses are on that page only;
   js/formula_display.js opens them in the row. *)
fun render_entry_short base_href ((num, title, status, formula, side_cond, _), _) =
  let
    val clean_num = clean_plain_text num
    val ename = lookup_entry_name clean_num
    val name_href = base_href ^ "#" ^ ename
    val rel_root = if String.isPrefix "../" base_href then "../" else ""
    val side =
      if clean_plain_text side_cond = "" orelse (!doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond) then []
      else [("Side condition", if ename = "rul_in_t" then transfer_condition_html base_href
                               else linkify_unicode_html_base base_href (ansi_to_html side_cond))]
  in
    record_short_row ename
      ([("Num", htSpanA [htAttr "id" (title_to_ml_label title)] "" ^
                htAA [htAttr "href" name_href, htAttr "class" "num-anchor", htAttr "title" ename] clean_num),
        ("Title", html_escape (clean_plain_text title) ^ " " ^ htCode ename),
        ("Classification", htSpanA [htAttr "class" ("badge " ^ badge_class status)] (html_escape (clean_plain_text status))),
        ("Formula", render_occurrences UnicodeView base_href ename false formula)] @ side)
      (rel_root ^ entry_proof_page ename)
  end;

fun group_by_section_base base_href entries =
  let
    fun add_to_sec sec_id sec_title sec_desc row [] =
          [(sec_id, sec_title, sec_desc, [row])]
      | add_to_sec sec_id sec_title sec_desc row ((id, t, d, rows) :: rest) =
          if id = sec_id then (id, t, d, rows @ [row]) :: rest
          else (id, t, d, rows) :: add_to_sec sec_id sec_title sec_desc row rest

    fun loop [] acc = acc
      | loop (e :: es) acc =
          let
            val ((num, _, _, _, _, _), _) = e
            val clean_num = clean_plain_text num
            val (sec_id, sec_title, sec_desc) = section_info clean_num
            val row_html = render_entry_short base_href e
          in
            loop es (add_to_sec sec_id sec_title sec_desc row_html acc)
          end
  in
    loop entries []
  end;

fun render_sections grouped =
  let
    fun render_one (sec_id, sec_title, sec_desc, rows) =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sec_id] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 sec_title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] sec_desc ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] "Entry" ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    String.concat (List.map render_one grouped)
  end;

(* Names only, grouped by section: the body of every index page (all entries, theorems and rules,
   dependent types, proofs/index.html).
   [WHY] #8086, #8217: the rows with formulas are written once, on sections/<section>.html and on
   each entry's own page; an index links to them. Until 2026-12-12 three of the indexes repeated
   the rows (7 MB, 3 MB and 2 MB). *)
fun section_page sid = "sections/" ^ sid ^ ".html";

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
        ("\n    " ^ htH2 (stitle ^ " " ^ htAA [htAttr "href" (rel_root ^ section_page sid)] "(with formulas)") ^
         "\n    " ^ htUlA [htAttr "class" "entry-index"] ("\n" ^ String.concat (List.rev items) ^ "    ") ^ "\n  ") ^ "\n")
      sections)
  end;
