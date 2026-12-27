(**
  program/mktd1/site/mktd1_entry_data.ML
  The index entries as data: numbers, statuses, rendered statements, pedestal witnesses, axioms and
  definitions used.
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.
**)

(* Generate deterministic ML label slug from entry title/number *)
fun string_to_slug raw =
  let
    val s = clean_plain_text raw
    val chars = String.explode s
    fun step ([], acc, _) = String.implode (List.rev acc)
      | step (c :: cs, acc, prev_dash) =
          if Char.isAlphaNum c then
            step (cs, Char.toLower c :: acc, false)
          else if prev_dash orelse List.null acc then
            step (cs, acc, true)
          else
            step (cs, #"-" :: acc, true)
    val slug0 = step (chars, [], true)
    val n = String.size slug0
  in
    if n > 0 andalso String.sub(slug0, n - 1) = #"-" then
      String.substring(slug0, 0, n - 1)
    else slug0
  end;

fun title_to_ml_label title =
  "label-" ^ string_to_slug title;

fun badge_class status =
  let
    val clean = clean_plain_text status
  in
    if String.isSubstring "Theorem" clean then "badge-theorem"
    else if String.isSubstring "Rule" clean then "badge-rule"
    else if String.isSubstring "Definition" clean then "badge-def"
    else if String.isSubstring "Statement" clean then "badge-stmt"
    else "badge-axiom"
  end;

fun pad2 (n: int) : string =
  if n < 10 then "0" ^ Int.toString n else Int.toString n;

val sec1_count = List.length (allPropEntriesU ());
val sec2_count = List.length (allPredEntriesU ());
val sec3_count = List.length (allClassEntriesU ());
val sec4_count = List.length (allMetaEntriesU ());
val sec5_count = List.length (allIncompletenessEntriesU ());
val total_entry_count = sec1_count + sec2_count + sec3_count + sec4_count + sec5_count;
val total_entry_count_str = Int.toString total_entry_count;

fun sec_first_num (s: int) : string = Int.toString s ^ "." ^ pad2 1;
fun sec_last_num (s: int, c: int) : string = Int.toString s ^ "." ^ pad2 c;

val sec1_range_plain = sec_first_num 1 ^ "-" ^ sec_last_num (1, sec1_count);
val sec2_range_plain = sec_first_num 2 ^ "-" ^ sec_last_num (2, sec2_count);
val sec3_range_plain = sec_first_num 3 ^ "-" ^ sec_last_num (3, sec3_count);
val sec4_range_plain = sec_first_num 4 ^ "-" ^ sec_last_num (4, sec4_count);
val sec5_range_plain = sec_first_num 5 ^ "-" ^ sec_last_num (5, sec5_count);
val full_range_plain = sec_first_num 1 ^ "-" ^ sec_last_num (5, sec5_count);

val sec1_range_html = sec_first_num 1 ^ "&ndash;" ^ sec_last_num (1, sec1_count);
val sec2_range_html = sec_first_num 2 ^ "&ndash;" ^ sec_last_num (2, sec2_count);
val sec3_range_html = sec_first_num 3 ^ "&ndash;" ^ sec_last_num (3, sec3_count);
val sec4_range_html = sec_first_num 4 ^ "&ndash;" ^ sec_last_num (4, sec4_count);
val sec5_range_html = sec_first_num 5 ^ "&ndash;" ^ sec_last_num (5, sec5_count);
val full_range_html = sec_first_num 1 ^ "&ndash;" ^ sec_last_num (5, sec5_count);

(* Binder certificates take a formula body as a schematic argument. The indexed
   presentation has the suffix _binder; the certificate uses its shorter name. *)
fun definition_schema_entry name =
  (String.isSuffix "_binder" name andalso PedestalDefinitions.is_binder_definition
    (String.substring (name, 0, size name - size "_binder"))) orelse
  (PedestalDefinitions.is_registered name andalso Option.isSome
    (PedestalDefinitions.def_unchecked_assumption (PedestalDefinitions.lookup_cert name)));

fun sort_to_status name (s: Entry_Sort) : string =
  case s of
      YAxm => "Axiom"
    | YDef => if definition_schema_entry name then "Definition Schema" else "Definition"
    | YThm => "Theorem"
    | YRul => "Inference Rule"
    | YEmp => "Statement";

(* [WHY] "Verified" is earned, not assigned by entry sort: an entry is Verified only when its linked
   pedestal witness proves exactly the entry formula, (F, [] |- formula). Until 2026-11-25 every YThm
   entry was labelled Verified unconditionally. *)
(* [WHY] The proof terms come from mktd1/library/entry_proofs.ML, where each one is a typed Thm value
   checked against its entry when the library loads; this file only prints them. *)
datatype witness_check = WitnessProves | WitnessDiffers | NoWitness;

val raw_pedestal_witness = EntryProofs.raw_witness;
val entry_formula = EntryProofs.entry_formula;

fun check_witness (ename: string) : witness_check =
  case EntryProofs.check_witness ename of
      EntryProofs.WitnessProves => WitnessProves
    | EntryProofs.WitnessStatesOther => WitnessDiffers
    | EntryProofs.NoWitness => NoWitness;

(* Only a witness that proves the displayed statement is shown as its proof (proof term, axioms and
   definitions used, node count). *)
val lookup_thm_pedestal_witness = EntryProofs.witness;

(* The status of an entry: one rule for all entries, in mktd1/library/entry_proofs.ML. *)
fun sort_to_proof_for_entry (ename: string, _: string, _: Entry_Sort) : string =
  EntryProofs.status ename;

fun with_show_types (flag: bool) (f: unit -> string) : string =
  let
    val prev = !show_types
    val _ = show_types := flag
    val res = (f ()) handle _ => ""
    val _ = show_types := prev
  in
    res
  end;

(* Typing colons (p:Bool), (A:Type), (C:Class) must always be rendered as ':' and never replaced by membership *)
fun wrap_binder_colons s = s;

(* If a side condition is trivial (true / \Top / top / T), it is a direct equivalent
   of an absent side condition, so it may not be displayed in ASCII or Unicode. *)
val doNotDisplayTrivialSideConditions = ref true;

fun is_trivial_side_condition (sc: string) : bool =
  let
    val s = String.concat (String.tokens (fn c => c = #" " orelse c = #"\t" orelse c = #"\n" orelse c = #"\r") (clean_plain_text sc))
  in
    s = "" orelse s = g_down_tack orelse s = "true" orelse s = "True" orelse s = "TRUE"
    orelse s = "Top" orelse s = "top" orelse s = "TOP" orelse s = "T"
    orelse s = "\\top" orelse s = "\\Top"
  end;

(* Algorithmically separate Typing Judgements [(x:Name), (phi:Fm)] from Propositional Side Conditions *)
fun extract_rule_judgements_and_side (rname: string, scl: SideCond list) : (string * string) =
  let
    fun add_uniq x acc =
      let val cx = clean_plain_text x
      in
        if cx = "" orelse List.exists (fn y => clean_plain_text y = cx) acc then acc
        else acc @ [x]
      end
    fun step (sc, (jacc, pacc)) =
      case sc of
          varIsOf tupl2 =>
            (add_uniq (varIsOf_fu tupl2) jacc, pacc)
        | termIsOf tupl2 =>
            (add_uniq (termIsOf_fu tupl2) jacc, pacc)
        | FFI (evt, evX, evx, evphi) =>
            let
              val str_t   = Class.Expression.Expression.dStr dStr_init evt
              val str_X   = Huge.Col.Expression.dStr dStr_init evX
              val str_x   = Variable.Expression.dStr dStr_init evx
              val str_phi = Truth.Expression.Expression.dStr dStr_init evphi
              val js = [
                termIsOfstr (str_t, str_X ^ ".Expression"),
                termIsOfstr (str_X, "Type"),
                varIsOfstr (str_x, "Variable"),
                termIsOfstr (str_phi, "Fm")
              ]
              val jacc' = List.foldl (fn (j, a) => add_uniq j a) jacc js
            in
              (jacc', pacc @ [FFI_fu (evt, evX, evx, evphi)])
            end
        | NFV (evX, evx, evbeta) =>
            let
              val str_X     = Huge.Col.Expression.dStr dStr_init evX
              val str_x     = Variable.Expression.dStr dStr_init evx
              val str_alpha = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
              val str_beta  = Truth.Expression.Expression.dStr dStr_init evbeta
              val js = [
                termIsOfstr (str_X, "Type"),
                varIsOfstr (str_x, "Variable"),
                termIsOfstr (str_alpha, "Fm"),
                termIsOfstr (str_beta, "Fm")
              ]
              val jacc' = List.foldl (fn (j, a) => add_uniq j a) jacc js
            in
              (jacc', pacc @ [NFV_fu (evX, evx, evbeta)])
            end
        | CondFm _ => (jacc, pacc @ [SideCond_dStr sc])
        | TransferableProof => (jacc, pacc @ [SideCond_dStr sc])
    val (j_from_scl, p_from_scl) = List.foldl step ([], []) scl
    val j_final =
      if not (List.null j_from_scl) then j_from_scl
      else if rname = "MP" then
        let
          val str_a = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
          val str_b = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.vbeta)
        in
          [termIsOfstr (str_a, "Fm"), termIsOfstr (str_b, "Fm")]
        end
      else if rname = "Gen" then
        let
          val str_x = Variable.Expression.dStr dStr_init (EVar GlobVar.vx)
          val str_X = Huge.Col.Expression.dStr dStr_init (EVar GlobVar.vX)
          val str_a = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
        in
          [varIsOfstr (str_x, "Variable"), termIsOfstr (str_X, "Type"), termIsOfstr (str_a, "Fm")]
        end
      else []
    val judgements_str =
      if List.null j_final then ""
      else "[" ^ String.concatWith ", " j_final ^ "]"
    val prop_side_str =
      if List.null p_from_scl then g_down_tack
      else String.concatWith (" " ^ g_logical_and ^ " ") p_from_scl
  in
    (judgements_str, prop_side_str)
  end;

fun extract_fm_free_judgements (raw_fm: string) : string =
  let
    val c_fm = clean_plain_text raw_fm
    val candidates = [
      (g_math_bold_small_alpha, ("(" ^ g_math_bold_small_alpha ^ ":"), ("(" ^ g_math_bold_small_alpha ^ ":Fm)")),
      (g_math_bold_small_beta, ("(" ^ g_math_bold_small_beta ^ ":"), ("(" ^ g_math_bold_small_beta ^ ":Fm)")),
      (g_math_bold_small_gamma, ("(" ^ g_math_bold_small_gamma ^ ":"), ("(" ^ g_math_bold_small_gamma ^ ":Fm)")),
      (g_math_bold_small_phi, ("(" ^ g_math_bold_small_phi ^ ":"), ("(" ^ g_math_bold_small_phi ^ ":Fm)")),
      (g_math_bold_small_psi, ("(" ^ g_math_bold_small_psi ^ ":"), ("(" ^ g_math_bold_small_psi ^ ":Fm)")),
      ((g_left_white_curly_bracket ^ "x" ^ g_right_white_curly_bracket), "(x:", "(x:Name)"),
      ((g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket), "(v:", "(v:Name)")
    ]
    val found =
      List.foldl (fn ((tok, bnd, jstr), acc) =>
        if String.isSubstring tok c_fm andalso not (String.isSubstring bnd c_fm) then
          acc @ [jstr]
        else acc
      ) [] candidates
  in
    if List.null found then ""
    else "[" ^ String.concatWith ", " found ^ "]"
  end;

(* Single formula-retrieving function from the SML pedestal AST (foundations.ML / entries.ML).
   Retrieves the display formula (show_types=false), the typing judgements list, the propositional side condition,
   and the explicit typed SML Pedestal AST (show_types=true) from the exact same pedestal term so they can never diverge. *)
fun extract_formula_judgements_side_and_ast (title: string, d: Entry_Data) : (string * string * string * string) =
  case d of
      DFm fm_fn =>
        let
          val fm_term = fm_fn ()
          val raw = with_show_types false (fn () => (Truth.Expression.dStr dStr_init fm_term) handle _ => "")
          val raw_ast = with_show_types true (fn () => (Truth.Expression.dStr dStr_init fm_term) handle _ => "")
          val j_raw = extract_fm_free_judgements raw
        in
          (wrap_binder_colons raw, j_raw, "", wrap_binder_colons raw_ast)
        end
    | DRul rul_fn =>
        let
          val (rname, scl, fml, concl) = (rul_fn ()) handle _ => ("rule", [], [], A01_axm_fm ())
          fun render_rul_math () =
            let
              val concl_raw = (Truth.Expression.dStr dStr_init concl) handle _ => ""
              val fml_str = String.concatWith ", " (List.map (fn fm => (Truth.Expression.dStr dStr_init fm) handle _ => "") fml)
              val premise_part = if fml_str = "" then "" else fml_str ^ (" " ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ " ")
            in
              if fml_str = "" then concl_raw else "(" ^ premise_part ^ concl_raw ^ ")"
            end
          val math_raw = with_show_types false render_rul_math
          val math_ast = with_show_types true render_rul_math
          val judg_raw = with_show_types false (fn () => #1 (extract_rule_judgements_and_side (rname, scl)))
          val scl_raw  = with_show_types false (fn () => #2 (extract_rule_judgements_and_side (rname, scl)))
        in
          (wrap_binder_colons math_raw, wrap_binder_colons judg_raw, wrap_binder_colons scl_raw, wrap_binder_colons math_ast)
        end
    | DShow _ =>
        let
          fun yel v = (g_esc ^ "[0;93m") ^ v ^ (g_esc ^ "[0m")
          fun red v = (g_esc ^ "[0;91m") ^ v ^ (g_esc ^ "[0m")
        in
          if String.isSubstring "simple_if" title then
            let
              val te = s_lw_square ^ s_te ^ s_rw_square
              val s_ast = s_fora ^ "(" ^ s_te ^ ":Type), ((simple_if(" ^ te ^ "):Bool" ^ s_func_arrow ^ "(" ^ te ^ s_func_arrow ^ "(" ^ te ^ s_func_arrow ^ te ^ ")))" ^ s_and ^ s_fora ^ "(" ^ st1 ^ ":" ^ te ^ ")" ^ s_fora ^ "(" ^ st2 ^ ":" ^ te ^ ")((simple_if(" ^ te ^ ",true," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ s_and ^ "(simple_if(" ^ te ^ ",false," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ ")))"
              val yTe = yel s_te
              val yt1 = yel st1
              val yt2 = yel st2
              val yte = s_lw_square ^ yTe ^ s_rw_square
              val s_col = s_fora ^ "(" ^ yTe ^ ":Type), ((simple_if(" ^ yte ^ "):Bool" ^ s_func_arrow ^ "(" ^ yte ^ s_func_arrow ^ "(" ^ yte ^ s_func_arrow ^ yte ^ ")))" ^ s_and ^ s_fora ^ "(" ^ yt1 ^ ":" ^ yte ^ ")" ^ s_fora ^ "(" ^ yt2 ^ ":" ^ yte ^ ")((simple_if(" ^ yte ^ ",true," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt1 ^ ")" ^ s_and ^ "(simple_if(" ^ yte ^ ",false," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt2 ^ ")))"
            in
              (wrap_binder_colons s_col, "", "", wrap_binder_colons s_ast)
            end
          else if String.isSubstring "if_dep" title orelse String.isSubstring s_if_dep title orelse String.isSubstring "dependent conditional" title then
            let
              val te_t = s_lw_square ^ s_te ^ "(true)" ^ s_rw_square
              val te_f = s_lw_square ^ s_te ^ "(false)" ^ s_rw_square
              val te_b = s_lw_square ^ s_te ^ "(b)" ^ s_rw_square
              val s_ast = s_fora ^ "(" ^ s_te ^ ":Bool" ^ s_func_arrow ^ "Type), ((" ^ s_if_dep ^ (":" ^ g_greek_cap_pi ^ "(b:Bool),(") ^ te_t ^ s_func_arrow ^ "(" ^ te_f ^ s_func_arrow ^ te_b ^ ")))" ^ s_and ^ s_fora ^ "(b:Bool)" ^ s_fora ^ "(" ^ st1 ^ ":" ^ te_t ^ ")" ^ s_fora ^ "(" ^ st2 ^ ":" ^ te_f ^ ")((" ^ s_if_dep ^ "(b," ^ st1 ^ "," ^ st2 ^ "):" ^ te_b ^ ")" ^ s_and ^ "((" ^ s_if_dep ^ "(true," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ s_and ^ "(" ^ s_if_dep ^ "(false," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ "))))"
              val yTe = yel s_te
              val yb  = yel "b"
              val yt1 = yel st1
              val yt2 = yel st2
              val yte_t = s_lw_square ^ yTe ^ "(true)" ^ s_rw_square
              val yte_f = s_lw_square ^ yTe ^ "(false)" ^ s_rw_square
              val yte_b = s_lw_square ^ yTe ^ "(" ^ yb ^ ")" ^ s_rw_square
              val s_col = s_fora ^ "(" ^ yTe ^ ":Bool" ^ s_func_arrow ^ "Type), ((" ^ s_if_dep ^ (":" ^ g_greek_cap_pi ^ "(") ^ yb ^ ":Bool),(" ^ yte_t ^ s_func_arrow ^ "(" ^ yte_f ^ s_func_arrow ^ yte_b ^ ")))" ^ s_and ^ s_fora ^ "(" ^ yb ^ ":Bool)" ^ s_fora ^ "(" ^ yt1 ^ ":" ^ yte_t ^ ")" ^ s_fora ^ "(" ^ yt2 ^ ":" ^ yte_f ^ ")((" ^ s_if_dep ^ "(" ^ yb ^ "," ^ yt1 ^ "," ^ yt2 ^ "):" ^ yte_b ^ ")" ^ s_and ^ "((" ^ s_if_dep ^ "(true," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt1 ^ ")" ^ s_and ^ "(" ^ s_if_dep ^ "(false," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt2 ^ "))))"
            in
              (wrap_binder_colons s_col, "", "", wrap_binder_colons s_ast)
            end
          else
            ("(Evaluated Pedestal Rule Definition)", "", "", "(Evaluated Pedestal Rule Definition)")
        end
    | DEmp => ("(Axiomatic Foundation)", "", "", "(Axiomatic Foundation)");

fun extract_formula_side_and_ast (title: string, d: Entry_Data) : (string * string * string) =
  let val (fm, _, sc, ast) = extract_formula_judgements_side_and_ast (title, d)
  in (fm, sc, ast) end;

fun extract_formula_and_side (title: string, d: Entry_Data) : (string * string) =
  let val (fm, sc, _) = extract_formula_side_and_ast (title, d)
  in (fm, sc) end;

fun extract_comment_str (title: string, opt_c: string option) : string =
  let
    val base_c =
      case opt_c of
          SOME c => c
        | NONE => ""
    val cmd_note =
      if title = "binary union" orelse title = "Binary union" then
        ("Special Def.: (x " ^ g_union ^ " y) = " ^ g_n_ary_union ^ "{x,y} (set-restricted); General Def.: (A " ^ g_union ^ " B) = {z | (z " ^ g_element_of ^ " A) " ^ g_logical_or ^ " (z " ^ g_element_of ^ " B)} (general class definition).")
      else if title = "smallest inductive ordinal" orelse String.isSubstring "called omega" title then
        ("Special Def.: " ^ g_greek_small_omega ^ " = " ^ g_n_ary_intersection ^ "{q | isIndClass(q)} (set-restricted intersection over inductive sets, equivalent to the general form once an inductive set exists by axm_omega_is_set); General Def.: " ^ g_for_all ^ "(x:Class), (x " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ") " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(Q:Class), isIndClass(Q) " ^ g_long_rightwards_arrow ^ " (x " ^ g_element_of ^ " Q)).")
      else ""
  in
    if base_c <> "" andalso cmd_note <> "" then base_c ^ " | " ^ cmd_note
    else if base_c <> "" then base_c
    else cmd_note
  end;

val entry_occurrences = ref ([] : (string * ((string * string) *
    (PrintOccurrence.role * string) vector)) list);

fun capture_occurrences print =
  OccurrenceText.capture (fn emit =>
    let val saved = !PrintOccurrence.writer
        val _ = PrintOccurrence.writer := SOME (fn role => fn text => emit (role,text))
    in (print () before PrintOccurrence.writer := saved)
       handle e => (PrintOccurrence.writer := saved; raise e) end);

fun capture_entry title data = capture_occurrences (fn () =>
  let val (formula, _, _, schema) = extract_formula_judgements_side_and_ast (title,data)
  in (formula,schema) end);

fun build_section_entries_with_ast (sec_num: int, named_fns: (string * (unit -> Entry)) list) =
  let
    fun loop _ [] = []
      | loop idx ((ename, ef) :: rest) =
          let
            val e = ef ()
            val num_str = Int.toString sec_num ^ "." ^ pad2 idx
            val title = #field_title e
            val clean_t = clean_plain_text title
            val yty = #field_yty e
            val status = sort_to_status ename yty
            val proof_st = sort_to_proof_for_entry (ename, title, yty)
            val (fm_str, judg_str, sc_rul, ast_str) = extract_formula_judgements_side_and_ast (clean_t, #field_data e)
            val _ = entry_occurrences := (ename, capture_entry clean_t (#field_data e)) :: !entry_occurrences
            val sc_extra = List.map (fn sc => with_show_types false (fn () => SideCond_dStr sc))
                                    (entry_side_conditions ename)
            val sc_str = String.concatWith (" " ^ g_logical_and ^ " ")
                           ((if is_trivial_side_condition sc_rul then [] else [sc_rul]) @ sc_extra)
            val comment_str = extract_comment_str (clean_t, #field_opt_comment e)
          in
            (((num_str, title, status, fm_str, sc_str, comment_str), proof_st), (num_str, ename, judg_str, clean_plain_text ast_str, ast_str))
            :: loop (idx + 1) rest
          end
  in
    loop 1 named_fns
  end;

val all_pedestal_entries_and_asts =
  build_section_entries_with_ast (1, allPropNamedEntriesU ()) @
  build_section_entries_with_ast (2, allPredNamedEntriesU ()) @
  build_section_entries_with_ast (3, allClassNamedEntriesU ()) @
  build_section_entries_with_ast (4, allMetaNamedEntriesU ()) @
  build_section_entries_with_ast (5, allIncompletenessNamedEntriesU ());

val all_pedestal_entries = List.map #1 all_pedestal_entries_and_asts;
val all_pedestal_meta = List.map #2 all_pedestal_entries_and_asts;

fun lookup_typed_ast (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, _, v, _) :: rest) = if k = num_key then v else find rest
  in
    find all_pedestal_meta
  end;

fun lookup_typed_ast_raw (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, _, _, raw_v) :: rest) = if k = num_key then raw_v else find rest
  in
    find all_pedestal_meta
  end;

fun lookup_entry_name (num_key: string) : string =
  let
    fun find [] = "Entry"
      | find ((k, ename, _, _, _) :: rest) = if k = num_key then ename else find rest
  in
    find all_pedestal_meta
  end;

fun lookup_judgements (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, judg, _, _) :: rest) = if k = num_key then judg else find rest
  in
    find all_pedestal_meta
  end;

fun lookup_num_by_entry_name (ename_target: string) : string =
  let
    fun find [] = raise Fail ("Build-time error: unknown entry name '" ^ ename_target ^ "'")
      | find ((k, ename, _, _, _) :: rest) = if ename = ename_target then k else find rest
  in
    find all_pedestal_meta
  end;

fun entry_num (ename: string) : string =
  lookup_num_by_entry_name ename;

fun entry_title (ename: string) : string =
  let
    val target_num = entry_num ename
    fun find [] = ename
      | find (((n, t, _, _, _, _), _) :: rest) =
          if clean_plain_text n = target_num then clean_plain_text t else find rest
  in
    find all_pedestal_entries
  end;

fun entry_status (ename: string) : string =
  let
    val target_num = entry_num ename
    fun find [] = "Entry"
      | find (((n, _, st, _, _, _), _) :: rest) =
          if clean_plain_text n = target_num then clean_plain_text st else find rest
  in
    find all_pedestal_entries
  end;

fun ref_entry (ename: string) : string =
  ename;

fun rel_entry (ename: string) : string * string =
  (("../" ^ entries_page ^ "#") ^ ename,
   entry_status ename ^ " " ^ ename ^ ": " ^ entry_title ename);

fun tbl_entry (ename: string, note: string) : string * string =
  ((entries_page ^ "#") ^ ename,
   ename ^ " (" ^ note ^ ")");

val dynamic_entries_lines : (int * string) list =
  let
    fun read_lines path =
      let
        val ins = TextIO.openIn path
        fun loop idx acc =
          case TextIO.inputLine ins of
              NONE => (TextIO.closeIn ins; List.rev acc)
            | SOME s => loop (idx + 1) ((idx, s) :: acc)
      in
        loop 1 []
      end handle _ => []
    val l1 = read_lines "mktd1/library/entries.ML"
  in
    if not (List.null l1) then l1 else read_lines "program/mktd1/library/entries.ML"
  end;

fun lookup_entry_source_line (ename: string) : int =
  let
    val needle = "(\"" ^ ename ^ "\","
    fun extract_fn_name s =
      let
        val tokens = String.tokens (fn c => not (Char.isAlphaNum c orelse c = #"_")) s
      in
        case tokens of
            _ :: fn_nm :: _ => SOME fn_nm
          | _ => NONE
      end
    val registry = List.find (fn (_, s) => String.isSubstring needle s) dynamic_entries_lines
    val opt_fn =
      case registry of
          SOME (_, s) => extract_fn_name s
        | NONE => NONE
    (* [WHY] A constructor shared by several entries (checked_class_law) or a value alias names no
       particular entry; the row then points at the entry's own registration line. *)
    fun shared fn_nm =
      List.length (List.filter (fn (_, s) =>
        String.isPrefix "  (\"" s andalso extract_fn_name s = SOME fn_nm) dynamic_entries_lines) > 1
    fun find_def fn_nm =
      let
        val p1 = "fun " ^ fn_nm ^ " "
        val p2 = "fun " ^ fn_nm ^ "("
        val p3 = "val " ^ fn_nm ^ " "
      in
        case List.find (fn (_, s) =>
               String.isPrefix p1 s orelse String.isPrefix p2 s orelse String.isPrefix p3 s)
             dynamic_entries_lines of
            SOME (ln, _) => SOME ln
          | NONE => NONE
      end
    val registry_line = case registry of SOME (ln, _) => ln | NONE => 1
    fun is_fun_line ln =
      List.exists (fn (l, s) => l = ln andalso String.isPrefix "fun " s) dynamic_entries_lines
  in
    case opt_fn of
        SOME fn_nm =>
          if shared fn_nm then registry_line
          else (case find_def fn_nm of
                    SOME ln => if is_fun_line ln then ln else registry_line
                  | NONE => registry_line)
      | NONE => registry_line
  end;

(* Strip redcover [term@Type] annotations from the typed SML Pedestal AST to verify build-time 1-to-1
   equivalence with the rendered formula. *)
fun strip_redcover_sq (s: string) : string =
  let
    fun split_at_char target [] acc = (String.implode (List.rev acc), NONE)
      | split_at_char target (c :: cs) acc =
          if c = target then (String.implode (List.rev acc), SOME (String.implode cs))
          else split_at_char target cs (c :: acc)

    fun parse_chars [] acc = (String.concat (List.rev acc), [])
      | parse_chars (#"]" :: rest) acc = (String.concat (List.rev acc), #"]" :: rest)
      | parse_chars (#"[" :: rest) acc =
          let
            val (inside, after_inside) = parse_chars rest []
            val rest' =
              case after_inside of
                  #"]" :: r => r
                | r => r
            val (before_at, opt_after_at) = split_at_char #"@" (String.explode inside) []
            val piece =
              case opt_after_at of
                  SOME _ => before_at
                | NONE => "[" ^ inside ^ "]"
          in
            parse_chars rest' (piece :: acc)
          end
      | parse_chars (c :: rest) acc =
          parse_chars rest (String.str c :: acc)

    val (res, _) = parse_chars (String.explode s) []
  in
    res
  end;

(* [WHY] A name has at most one kind marker among its underscore-separated parts. *)
fun one_kind_marker s =
  let val markers = ["axm", "ax", "def", "thm", "lem", "rul", "stm", "pst"]
      val parts = String.tokens (fn c => c = #"_") s
  in List.length (List.filter (fn w => List.exists (fn m => m = w) markers) parts) <= 1 end

(* Build-time consistency check across all pedestal entries:
   Verifies that for every entry in all_pedestal_entries:
   1. Its name is lowercase snake_case with at most one kind marker (one_kind_marker).
   2. The rendered formula and the explicit typed SML Pedestal AST derive from the exact same pedestal term.
   3. rul_exists_abstraction has conclusion ((exists(x:X)alpha)->beta). *)
fun verify_pedestal_entries_consistency () =
  let
    (* [WHY] Lowercase snake_case (until then plain English letters in
       KindCamelCase): lowercase ASCII letters and digits in words joined by single underscores,
       starting with a letter; the kind prefix itself is checked by EntryProofs.check_all. *)
    fun is_snake_case_name s =
      let val cs = String.explode s
          fun ok c = (Char.isLower c andalso Char.isAscii c) orelse Char.isDigit c orelse c = #"_"
      in
        String.size s > 0 andalso Char.isLower (hd cs) andalso List.all ok cs
        andalso not (String.isSuffix "_" s) andalso not (String.isSubstring "__" s)
        andalso one_kind_marker s
      end
    fun check_one (((num, title, _, formula, _, _), _), (_, ename, _, c_ast, _)) =
      let
        val c_num = clean_plain_text num
        val c_title = clean_plain_text title
        val c_formula = clean_plain_text formula
        val stripped_ast = strip_redcover_sq c_ast
        val e1 =
          if not (is_snake_case_name ename) then
            ["Entry name must be lowercase snake_case: " ^ ename]
          else if c_formula = "" orelse c_ast = "" then
            ["Empty formula or AST in entry " ^ ename ^ " (" ^ c_title ^ ")"]
          else if stripped_ast <> c_formula then
            ["Build-time consistency check failed for entry " ^ ename ^ " (" ^ c_title ^ "): formula=" ^ c_formula ^ " vs stripped_ast=" ^ stripped_ast]
          else []
        val e2 =
          if ename = "rul_exists_abstraction" andalso not (String.isSubstring ("(" ^ g_there_exists ^ "(" ^ g_left_white_curly_bracket ^ "x" ^ g_right_white_curly_bracket ^ ":" ^ g_math_left_white_square_bracket ^ "X" ^ g_math_right_white_square_bracket ^ ")" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ ")" ^ g_long_rightwards_arrow ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket) c_formula) then
            ["rul_exists_abstraction conclusion mismatch: " ^ c_formula]
          else []
      in
        e1 @ e2
      end
    (* [WHY] Speed-up plan step 6: every failing entry is reported in one
       run, not only the first; the check is as strict as before. *)
    val errors = List.concat (List.map check_one all_pedestal_entries_and_asts)
  in
    if List.null errors then ()
    else raise Fail ("verify_pedestal_entries_consistency: " ^ Int.toString (List.length errors) ^
                     " failure(s):\n  " ^ String.concatWith "\n  " errors)
  end;

val _ = verify_pedestal_entries_consistency ();

fun section_info num_str =
  if String.isPrefix "1." num_str then
    ("sec-1", "1. Propositional Logic (" ^ sec1_range_html ^ ")", "Classical propositional calculus axioms (A01&ndash;A13), each one closed statement over formulas, and Modus Ponens.")
  else if String.isPrefix "2." num_str then
    ("sec-2", "2. Predicate Logic (" ^ sec2_range_html ^ ")", ("Quantifier instantiation, uniqueness quantifiers, variable-binding abstraction rules, and non-empty discourse domain over Classes in " ^ nameMKTD1A ^ "-theory."))
  else if String.isPrefix "3." num_str then
    ("sec-3", "3. Set/Class-Theoretic Foundations (" ^ sec3_range_html ^ ")", ("Impredicative Morse-Kelley (" ^ nameMKTD1A ^ "-theory) class comprehension, sethood, ordinals, Dunaev pairs, cardinals, universes, and reflection."))
  else if String.isPrefix "4." num_str then
    ("sec-4", "4. Metalogical Laws (" ^ sec4_range_html ^ ")", "Explicit substitution, context encoding, co-necessitation, and reflected comprehension.")
  else
    ("sec-5", "5. Incompleteness-Related Statements (" ^ sec5_range_html ^ ")", ("Formalized L" ^ g_latin_small_o_with_diaeresis ^ "b's theorem and G" ^ g_latin_small_o_with_diaeresis ^ "del's second incompleteness theorem."));

(* [WHY] No hand-written proof strings: until 2026-11-28 a string table here showed formula
   constructors such as "TpProper (X)" (def_is_proper_class) as proof terms. *)
fun lookup_prf_constructor (ename: string) : string = EntryProofs.summary ename;

(* [WHY] #8212: the export renders every entry several times (index page, proof page, Markdown,
   text, JSON), and each rendering walked the whole derivation tree again. The large recursion
   proofs (thm_successor_recursion_approximation-thm_ordinal_recursion_approximation) cost seconds per walk, which pushed the export past its 900 s limit on
   2026-12-08. The walks are pure functions of the proof, so each runs once per entry. *)
local
  val proof_walk_cache : (string * (string list * string list * int * string list)) list ref = ref []
in
  fun proof_walks (ename: string) (th: Thm) : string list * string list * int * string list =
    case List.find (fn (n, _) => n = ename) (!proof_walk_cache) of
        SOME (_, r) => r
      | NONE =>
          let
            val p = Thm.prf th
            val r = (Thm.axioms_used p, Thm.defs_used p, Thm.prf_node_count p, Thm.principles_used p)
          in
            proof_walk_cache := (ename, r) :: !proof_walk_cache; r
          end
end;

(* [WHY] An unchecked postulate enters a proof as a pedestal definition named after itself; listing
   it under "Definitions Used" hid that the proof rests on it (thm_second_incompleteness showed
   thm_loeb there). The certificate, not the name, says whether a definition is a postulate. *)
fun is_unchecked_postulate (nm: string) : bool =
  PedestalDefinitions.is_registered nm andalso
  Option.isSome (PedestalDefinitions.def_unchecked_assumption (PedestalDefinitions.lookup_cert nm));

fun lookup_thm_axioms_and_defs_used (ename: string) : (string list * string list) =
  case lookup_thm_pedestal_witness ename of
      SOME th => let val (a, d, _, _) = proof_walks ename th in (a, d) end
    | NONE => ([], []);

(* [WHY] Axioms, definitions and proof size are separate facts about a proof, so they are
   separate rows/lines, not one "Axioms Used" cell. *)
fun format_axioms_used_plain (ename: string) : (string * string * string) option =
  case lookup_thm_pedestal_witness ename of
      NONE => NONE
    | SOME th =>
        let
          val (axms, used_defs) = lookup_thm_axioms_and_defs_used ename
          val postulates = List.filter is_unchecked_postulate used_defs
          val defs = List.filter (not o is_unchecked_postulate) used_defs
          val nodes = #3 (proof_walks ename th)
          fun mark nm = if nm = ename then nm ^ " (this entry)" else nm
          val axm_str =
            if List.null axms then "(none)"
            else String.concatWith ", " (List.map mark axms)
          val def_str =
            if List.null defs then "(none)" else String.concatWith ", " (List.map mark defs)
          val def_str =
            if List.null postulates then def_str
            else def_str ^ "; unchecked postulates: " ^ String.concatWith ", " (List.map mark postulates)
          val expanded = Thm.prf_expanded_node_count (Thm.prf th)
          val node_str = Int.toString nodes ^
            (if expanded = LargeInt.fromInt nodes then "" else " (expanded: " ^ LargeInt.toString expanded ^ ")")
        in
          SOME (axm_str, def_str, node_str)
        end;

(* [WHY] The new principles beyond MK that a proof uses (class epsilon, reflection, unchecked
   postulates); definitions and let/substitution are core.  Computed by the
   pedestal (Thm.principles_used); the names are the items of docs/reference/extensions.txt.  An ordinary
   theorem uses none, and then its page shows no row. *)
fun principles_used_row row ename th : string =
  case #4 (proof_walks ename th) of
      [] => ""
    | es => row "Principles Beyond MK Used" (String.concatWith ", " (List.map (fn e => htCode (html_escape e)) es));

fun lookup_principles_used (ename: string) : string list option =
  case lookup_thm_pedestal_witness ename of
      SOME th => SOME (#4 (proof_walks ename th))
    | NONE => NONE;

fun render_axioms_used_html_row (base_href: string) (ename: string) : string =
  case lookup_thm_pedestal_witness ename of
      NONE => ""
    | SOME th =>
        let
          val (axms, used_defs) = lookup_thm_axioms_and_defs_used ename
          val postulates = List.filter is_unchecked_postulate used_defs
          val defs = List.filter (not o is_unchecked_postulate) used_defs
          val nodes = #3 (proof_walks ename th)
          fun link_item nm =
            let
              val has_entry =
                (let val _ = lookup_num_by_entry_name nm in true end) handle _ => false
            in
              (* [WHY] an axiom is proved by itself, a definition by its own defining rule:
                 the list then names the entry itself, marked as such *)
              if has_entry then
                htAA [htAttr "href" (base_href ^ "#" ^ nm), htAttr "class" "sym-link", htAttr "title" (html_escape (ref_entry nm))] (htCode (html_escape nm)) ^ (if nm = ename then " (this entry)" else "")
              else htCode (html_escape nm)
            end
          val axm_html =
            if List.null axms then (htCode "(none)")
            else String.concatWith ", " (List.map link_item axms)
          val def_html = String.concatWith ", " (List.map link_item defs)
          fun row label cell =
            "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] label ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] cell ^ "\n            ") ^ "\n"
          (* an axiom and a definition are proved by themselves in one step: there is nothing to list *)
          val uses_only_itself = nodes = 1 andalso List.all (fn nm => nm = ename) (axms @ used_defs)
        in
          if uses_only_itself then "" else
          row "Axioms Used" axm_html ^
          (if List.null defs then "" else row "Definitions Used" def_html) ^
          (if List.null postulates then ""
           else row "Unchecked Postulates Used" (String.concatWith ", " (List.map link_item postulates))) ^
          principles_used_row row ename th ^
          row "Pedestal Prf Nodes" (htCode (Int.toString nodes)) ^
          (* #8225: a citation of a named theorem counts 1 above; here it counts its own proof *)
          (let val expanded = Thm.prf_expanded_node_count (Thm.prf th)
           in if expanded = LargeInt.fromInt nodes then ""
              else row "Expanded Prf Nodes" (htCode (LargeInt.toString expanded) ^ " (named theorems cited by name unfolded)")
           end)
        end;
