(* ========================================================================= *)
(* program/types/ast_formatter.ML                                            *)
(*                                                                           *)
(* Pure Standard ML AST to Unicode & LaTeX Formatter                         *)
(* Replaces tools/sml_ast_to_unicode_latex.py with a native, verified        *)
(* SML\03997 implementation adhering to CakeML & Poly/ML dual compatibility.   *)
(*                                                                           *)
(* USER DIRECTIVE #17 MANDATE:                                               *)
(*   All formula presentations, Unicode symbols, and LaTeX transforms must   *)
(*   be emitted natively from Standard ML.                                   *)
(*                                                                           *)
(* DUAL CAKEML & POLY/ML COMPATIBILITY MANDATE (USER DIRECTIVE #16):          *)
(*   - Pure Standard ML (\03997 core).                                         *)
(*   - ZERO raw non-ASCII UTF-8 bytes in SML string literals.                 *)
(*   - All non-ASCII characters strictly escaped using \ddd decimal escapes. *)
(*   - No compiler-specific pragmas in library modules.                      *)
(*   - Zero emojis anywhere.                                                 *)
(* ========================================================================= *)

signature AST_FORMATTER =
sig
  (* Algebraic Datatypes for Kernel / Surface AST *)
  datatype ast_type =
      TyBase of string
    | TyArrow of ast_type * ast_type
    | TyProd of ast_type * ast_type
    | TyValuation of string
    | TyCustom of string

  datatype ast_term =
      TmVar of string
    | TmConst of string
    | TmApp of string * ast_term list
    | TmPair of ast_term * ast_term
    | TmComp of string * ast_fm
    | TmEmpty
    | TmUniv
    | TmIfDep of ast_term * ast_term * ast_term * ast_term
    | TmEval of ast_fm
    | TmCustom of string

  and ast_fm =
      FmTop
    | FmBot
    | FmAtom of string
    | FmIn of ast_term * ast_term
    | FmNotIn of ast_term * ast_term
    | FmSub of ast_term * ast_term
    | FmEq of ast_term * ast_term
    | FmNot of ast_fm
    | FmAnd of ast_fm * ast_fm
    | FmOr of ast_fm * ast_fm
    | FmImp of ast_fm * ast_fm
    | FmIff of ast_fm * ast_fm
    | FmForall of string * ast_type * ast_fm
    | FmExists of string * ast_type * ast_fm
    | FmExistsUnique of string * ast_type * ast_fm
    | FmUnique of string * ast_type * ast_fm
    | FmTurnstile of string list * ast_fm
    | FmCustom of string

  datatype typing_judgment =
      TypingJudg of string * ast_type

  datatype side_condition =
      SideFFI of string * string * string
    | SideNFV of string * string
    | SideFresh of string * string
    | SideIsFreeFor of string * string * string
    | SideFV of string * string
    | SideCustom of string

  (* Datatype Printers *)
  val fmt_type_unicode : ast_type -> string
  val fmt_type_latex   : ast_type -> string
  val fmt_term_unicode : ast_term -> string
  val fmt_term_latex   : ast_term -> string
  val fmt_fm_unicode   : ast_fm -> string
  val fmt_fm_latex     : ast_fm -> string
  val fmt_typing_judgments_unicode : typing_judgment list -> string
  val fmt_typing_judgments_latex   : typing_judgment list -> string
  val fmt_side_condition_unicode   : side_condition -> string
  val fmt_side_condition_latex     : side_condition -> string

  (* Pure String Translators & Normalizers *)
  val normalize_sml_unicode : string -> string
  val sml_term_to_latex : string -> string
  val var_to_latex : string -> string
  val type_to_latex : string -> string
  val parenthesize_typing_list_text : (string * string) list -> string
  val parenthesize_typing_list_latex : (string * string) list -> string
  val extract_typing_judgments_from_sml_typed : string -> (string * string) list
  val parse_typing_declaration_string : string -> (string * string) list
  val is_genuine_side_condition : string -> bool

  val run_tests : unit -> bool
end;

structure ASTFormatter :> AST_FORMATTER =
struct

  datatype ast_type =
      TyBase of string
    | TyArrow of ast_type * ast_type
    | TyProd of ast_type * ast_type
    | TyValuation of string
    | TyCustom of string

  datatype ast_term =
      TmVar of string
    | TmConst of string
    | TmApp of string * ast_term list
    | TmPair of ast_term * ast_term
    | TmComp of string * ast_fm
    | TmEmpty
    | TmUniv
    | TmIfDep of ast_term * ast_term * ast_term * ast_term
    | TmEval of ast_fm
    | TmCustom of string

  and ast_fm =
      FmTop
    | FmBot
    | FmAtom of string
    | FmIn of ast_term * ast_term
    | FmNotIn of ast_term * ast_term
    | FmSub of ast_term * ast_term
    | FmEq of ast_term * ast_term
    | FmNot of ast_fm
    | FmAnd of ast_fm * ast_fm
    | FmOr of ast_fm * ast_fm
    | FmImp of ast_fm * ast_fm
    | FmIff of ast_fm * ast_fm
    | FmForall of string * ast_type * ast_fm
    | FmExists of string * ast_type * ast_fm
    | FmExistsUnique of string * ast_type * ast_fm
    | FmUnique of string * ast_type * ast_fm
    | FmTurnstile of string list * ast_fm
    | FmCustom of string

  datatype typing_judgment =
      TypingJudg of string * ast_type

  datatype side_condition =
      SideFFI of string * string * string
    | SideNFV of string * string
    | SideFresh of string * string
    | SideIsFreeFor of string * string * string
    | SideFV of string * string
    | SideCustom of string

  (* Unicode string constants via ASCII decimal escapes *)
  val u_alpha = g_greek_small_alpha
  val u_beta  = g_greek_small_beta
  val u_gamma = g_greek_small_gamma
  val u_phi   = g_greek_small_phi
  val u_psi   = g_greek_small_psi
  val u_chi   = g_greek_small_chi
  val u_sigma = g_greek_small_sigma
  val u_rho   = g_greek_small_rho
  val u_omega = g_greek_small_omega
  val u_Gamma = g_greek_cap_gamma
  val u_Pi    = g_greek_cap_pi
  val u_Sigma = g_greek_cap_sigma

  val u_sub1  = g_subscript_one
  val u_sub2  = g_subscript_two

  val u_iff   = g_long_left_right_arrow
  val u_arrow = g_rightwards_arrow
  val u_and   = g_logical_and
  val u_or    = g_logical_or
  val u_not   = g_not_sign
  val u_bot   = g_up_tack
  val u_top   = g_down_tack
  val u_all   = g_for_all
  val u_ex    = g_there_exists
  val u_in    = g_element_of
  val u_notin = g_not_an_element_of
  val u_sub   = g_subset_of_or_equal_to
  val u_prec  = g_precedes
  val u_preceq= g_precedes_or_equal_to
  val u_cup   = g_union
  val u_cap   = g_intersection
  val u_bigcup= g_n_ary_union
  val u_bigcap= g_n_ary_intersection
  val u_empty = g_empty_set
  val u_pow   = g_math_script_cap_p
  val u_vdash = g_right_tack
  val u_neq   = g_not_equal_to

  val u_lwsquare = g_math_left_white_square_bracket
  val u_rwsquare = g_math_right_white_square_bracket
  val u_lwcurly  = g_left_white_curly_bracket
  val u_rwcurly  = g_right_white_curly_bracket
  val u_langle   = g_single_left_pointing_angle_quotation_mark
  val u_rangle   = g_single_right_pointing_angle_quotation_mark

  (* Portable String Helpers *)
  fun is_space c =
    c = #" " orelse c = #"\t" orelse c = #"\n" orelse c = #"\r"

  fun is_word_char c =
    (c >= #"a" andalso c <= #"z") orelse
    (c >= #"A" andalso c <= #"Z") orelse
    (c >= #"0" andalso c <= #"9") orelse
    c = #"_" orelse c = #"."

  fun str_replace target replacement s =
    let
      val tlen = String.size target
      val slen = String.size s
      fun loop i acc =
        if i > slen - tlen then
          String.concat (List.rev (String.substring(s, i, slen - i) :: acc))
        else if String.substring(s, i, tlen) = target then
          loop (i + tlen) (replacement :: acc)
        else
          loop (i + 1) (String.str (String.sub(s, i)) :: acc)
    in
      if tlen = 0 then s else loop 0 []
    end

  fun trim_ws s =
    let
      val slen = String.size s
      fun find_start i =
        if i >= slen then slen
        else if is_space (String.sub(s, i)) then find_start (i + 1)
        else i
      fun find_end i =
        if i < 0 then 0
        else if is_space (String.sub(s, i)) then find_end (i - 1)
        else i + 1
      val start_idx = find_start 0
      val end_idx = find_end (slen - 1)
    in
      if start_idx >= end_idx then ""
      else String.substring(s, start_idx, end_idx - start_idx)
    end

  fun collapse_spaces s =
    let
      val slen = String.size s
      fun loop i in_ws acc =
        if i >= slen then
          String.implode (List.rev acc)
        else
          let
            val c = String.sub(s, i)
          in
            if is_space c then
              if in_ws then loop (i + 1) true acc
              else loop (i + 1) true (#" " :: acc)
            else
              loop (i + 1) false (c :: acc)
          end
    in
      loop 0 false []
    end

  fun clean_whitespace s =
    trim_ws (collapse_spaces s)

  (* Unicode Normalization: transforms mathematical bold/italic to standard Unicode *)
  val unicode_norm_map = [
    (g_math_bold_small_alpha, u_alpha), (* bold alpha *)
    (g_math_bold_small_beta, u_beta),  (* bold beta  *)
    (g_math_bold_small_gamma, u_gamma), (* bold gamma *)
    (g_math_bold_small_phi, u_phi),   (* bold phi   *)
    (g_math_bold_small_psi, u_psi),   (* bold psi   *)
    (g_math_bold_small_chi, u_chi),   (* bold chi   *)
    (g_math_bold_small_sigma, u_sigma), (* bold sigma *)
    (g_math_bold_small_final_sigma, u_sigma), (* bold sigma alt *)
    (g_math_sans_serif_italic_cap_w, "W"),     (* italic W   *)
    (g_math_sans_serif_italic_cap_q, "Q"),     (* italic Q   *)
    (g_math_sans_serif_italic_cap_e, "Q"),     (* italic E/Q *)
    (g_math_sans_serif_italic_cap_t, "T"),     (* italic T   *)
    (g_math_sans_serif_italic_cap_f, "F"),     (* italic F   *)
    (g_n_ary_product,     u_Pi),    (* product to Pi *)
    (g_white_left_pointing_triangle,     ""),      (* left triangle *)
    (g_white_right_pointing_triangle,     "")       (* right triangle *)
  ]

  fun normalize_sml_unicode raw =
    if raw = "" then ""
    else
      let
        fun apply_repls [] s = s
          | apply_repls ((k, v) :: rest) s =
              apply_repls rest (str_replace k v s)
        val s1 = apply_repls unicode_norm_map raw
      in
        clean_whitespace s1
      end

  (* Variable to LaTeX *)
  fun var_to_latex v =
    let
      val s = trim_ws v
    in
      if s = u_alpha then "\\alpha"
      else if s = u_beta  then "\\beta"
      else if s = u_gamma then "\\gamma"
      else if s = u_phi   then "\\phi"
      else if s = u_psi   then "\\psi"
      else if s = u_chi   then "\\chi"
      else if s = u_omega then "\\omega"
      else if s = u_Gamma then "\\Gamma"
      else if s = "W" then "\\mathcal{W}"
      else if s = "Q" then "\\mathcal{Q}"
      else if s = "T" then "\\mathcal{T}"
      else if s = "F" then "\\mathcal{F}"
      else if s = "V" then "\\mathrm{V}"
      else if s = ("t" ^ u_sub1) orelse s = "t1" then "t_1"
      else if s = ("t" ^ u_sub2) orelse s = "t2" then "t_2"
      else if String.size s >= 2 andalso String.substring(s, 0, 2) = "v_" then
        "\\mathbf{v}_{" ^ String.substring(s, 2, String.size s - 2) ^ "}"
      else s
    end

  (* Type to LaTeX *)
  fun type_to_latex t =
    let
      val s = trim_ws t
      val slen = String.size s
    in
      if slen >= String.size u_lwsquare + String.size u_rwsquare andalso
         String.substring(s, 0, String.size u_lwsquare) = u_lwsquare andalso
         String.substring(s, slen - String.size u_rwsquare, String.size u_rwsquare) = u_rwsquare then
        let
          val inner_len = slen - (String.size u_lwsquare + String.size u_rwsquare)
          val inner = trim_ws (String.substring(s, String.size u_lwsquare, inner_len))
          val inner_norm = str_replace "false" "\\mathrm{false}"
                            (str_replace "true" "\\mathrm{true}" inner)
        in
          "[\\![ " ^ inner_norm ^ " ]\\!]"
        end
      else
        let
          val arrow_pat = u_arrow
          val arrow_len = String.size arrow_pat
          fun find_arrow i =
            if i + arrow_len > slen then NONE
            else if String.substring(s, i, arrow_len) = arrow_pat then SOME i
            else find_arrow (i + 1)
        in
          case find_arrow 0 of
            SOME idx =>
              let
                val p1 = trim_ws (String.substring(s, 0, idx))
                val p2 = trim_ws (String.substring(s, idx + arrow_len, slen - (idx + arrow_len)))
              in
                "(" ^ type_to_latex p1 ^ " \\to " ^ type_to_latex p2 ^ ")"
              end
          | NONE =>
              let
                val esc = str_replace "_" "\\_" s
              in
                "\\mathsf{" ^ esc ^ "}"
              end
        end
    end

  (* Parenthesize Typing Judgments (Text / Unicode) *)
  fun parenthesize_typing_list_text pairs =
    case pairs of
      [] => ""
    | [(v, t)] => "(" ^ v ^ " : " ^ t ^ ")"
    | _ =>
        let
          val judgs = List.map (fn (v, t) => "(" ^ v ^ " : " ^ t ^ ")") pairs
          fun right_fold [] = ""
            | right_fold [x] = x
            | right_fold (x :: xs) = "(" ^ x ^ " " ^ u_and ^ " " ^ right_fold xs ^ ")"
        in
          right_fold judgs
        end

  (* Parenthesize Typing Judgments (LaTeX) *)
  fun parenthesize_typing_list_latex pairs =
    case pairs of
      [] => ""
    | [(v, t)] => "(" ^ var_to_latex v ^ " : " ^ type_to_latex t ^ ")"
    | _ =>
        let
          val judgs = List.map (fn (v, t) => "(" ^ var_to_latex v ^ " : " ^ type_to_latex t ^ ")") pairs
          fun right_fold [] = ""
            | right_fold [x] = x
            | right_fold (x :: xs) = "(" ^ x ^ " \\land " ^ right_fold xs ^ ")"
        in
          right_fold judgs
        end

  (* Word Replacement Engine for LaTeX Terms *)
  val latex_type_words = [
    "Class.Expression",
    "Type.Expression",
    "Fm.Expression",
    "Ctx.Expression",
    "Type_Expression",
    "Class",
    "Type",
    "Bool",
    "Fm",
    "Ctx",
    "Variable",
    "Name",
    "Theory",
    "Stmt",
    "Prf",
    "Prop",
    "Set"
  ]

  val latex_math_words = [
    "isSet",
    "isProper",
    "Ind",
    "Tr",
    "Ord",
    "On",
    "Card",
    "Dom",
    "Rng",
    "Hereditary",
    "Powerful",
    "Pairful",
    "Tight",
    "Enc",
    "Dec",
    "Emb",
    "FFI",
    "NFV",
    "Fresh",
    "eval",
    "simple_if",
    "semi_singleton",
    "sss",
    "Model"
  ]

  val latex_symbol_map = [
    (u_iff, " \\longleftrightarrow "),
    ((g_leftwards_arrow ^ g_rightwards_arrow), " \\longleftrightarrow "), (* left-right arrow pair *)
    (g_left_right_arrow, " \\longleftrightarrow "), (* short left-right arrow *)
    (u_arrow, " \\to "),
    ((g_em_dash ^ g_rightwards_arrow), " \\to "), (* em-dash right arrow *)
    (g_long_rightwards_arrow, " \\longrightarrow "), (* implication on formulas *)
    (u_and, " \\land "),
    (u_or, " \\lor "),
    (u_not, "\\neg "),
    (u_bot, "\\bot"),
    (u_top, "\\top"),
    ((g_there_exists ^ "!"), "\\exists! "),
    (u_all, "\\forall "),
    (u_ex, "\\exists "),
    (u_in, " \\in "),
    (u_notin, " \\notin "),
    (u_sub, " \\subseteq "),
    (u_preceq, " \\preceq "),
    (u_prec, " \\prec "),
    (u_cup, " \\cup "),
    (u_cap, " \\cap "),
    (u_bigcup, "\\bigcup "),
    (u_bigcap, "\\bigcap "),
    (u_empty, "\\emptyset"),
    (u_pow, "\\mathcal{P}"),
    (u_vdash, " \\vdash "),
    ("|-", " \\vdash "),
    (u_lwsquare, "[\\![ "),
    (u_rwsquare, " ]\\!]"),
    (u_lwcurly, "\\lbrace\\!\\!\\lvert "),
    (u_rwcurly, " \\rvert\\!\\!\\rbrace"),
    (u_langle, "\\langle "),
    (u_rangle, " \\rangle"),
    (u_neq, " \\ne "),
    (u_Pi, "\\Pi "),
    (u_Sigma, "\\Sigma "),
    (g_greek_cap_lamda, "\\Lambda "),
    (u_alpha, "\\alpha"),
    (u_beta, "\\beta"),
    (u_gamma, "\\gamma"),
    (u_phi, "\\phi"),
    (u_psi, "\\psi"),
    (u_chi, "\\chi"),
    (u_omega, "\\omega"),
    (u_Gamma, "\\Gamma"),
    (u_sub1, "_1"),
    (u_sub2, "_2")
  ]

  fun has_word_match s i word =
    let
      val wlen = String.size word
      val slen = String.size s
    in
      if i + wlen > slen then false
      else if String.substring(s, i, wlen) <> word then false
      else
        let
          val prev_ok = if i = 0 then true else not (is_word_char (String.sub(s, i - 1)))
          val next_ok = if i + wlen = slen then true else not (is_word_char (String.sub(s, i + wlen)))
        in
          prev_ok andalso next_ok
        end
    end

  fun find_word_in_list s i [] = NONE
    | find_word_in_list s i (w :: ws) =
        if has_word_match s i w then SOME w
        else find_word_in_list s i ws

  fun match_prefix_in_list s i [] = NONE
    | match_prefix_in_list s i ((pat, repl) :: rest) =
        let
          val plen = String.size pat
          val slen = String.size s
        in
          if i + plen <= slen andalso String.substring(s, i, plen) = pat then
            SOME (plen, repl)
          else
            match_prefix_in_list s i rest
        end

  fun sml_term_to_latex raw_u =
    if raw_u = "" then ""
    else
      let
        val norm = normalize_sml_unicode raw_u
        val slen = String.size norm
        fun loop i acc =
          if i >= slen then
            clean_whitespace (String.concat (List.rev acc))
          else
            let
              val c = String.sub(norm, i)
            in
              (* Theory variables followed by comma: W, Q, T, F *)
              if (c = #"W" orelse c = #"Q" orelse c = #"T" orelse c = #"F") andalso
                 (i = 0 orelse not (is_word_char (String.sub(norm, i - 1)))) then
                let
                  val var_char = String.str c
                  fun skip_sp j =
                    if j < slen andalso is_space (String.sub(norm, j)) then skip_sp (j + 1)
                    else j
                  val next_j = skip_sp (i + 1)
                in
                  if next_j < slen andalso String.sub(norm, next_j) = #"," then
                    loop (next_j + 1) ((",") :: ("\\mathcal{" ^ var_char ^ "}") :: acc)
                  else
                    process_other i acc
                end
              else
                process_other i acc
            end
        and process_other i acc =
          let
            val c = String.sub(norm, i)
          in
            (* Set braces escape *)
            if c = #"{" then loop (i + 1) ("\\{" :: acc)
            else if c = #"}" then loop (i + 1) ("\\}" :: acc)
            else if c = #"|" then loop (i + 1) (" \\mid " :: acc)
            
            else if has_word_match norm i "if_dep" then
              loop (i + 6) ("\\mathrm{if}_{\\mathrm{dep}}" :: acc)
            (* Isolated V *)
            else if c = #"V" andalso
                    (i = 0 orelse not (is_word_char (String.sub(norm, i - 1)))) andalso
                    (i + 1 = slen orelse not (is_word_char (String.sub(norm, i + 1)))) then
              loop (i + 1) ("\\mathrm{V}" :: acc)
            (* Type expressions *)
            else
              case find_word_in_list norm i latex_type_words of
                SOME w =>
                  let
                    val w_esc = str_replace "_" "\\_" w
                    val rep = "\\mathsf{" ^ w_esc ^ "}"
                  in
                    loop (i + String.size w) (rep :: acc)
                  end
              | NONE =>
                  case find_word_in_list norm i latex_math_words of
                    SOME w =>
                      let
                        val w_esc = str_replace "_" "\\_" w
                        val rep = "\\mathrm{" ^ w_esc ^ "}"
                      in
                        loop (i + String.size w) (rep :: acc)
                      end
                  | NONE =>
                      case match_prefix_in_list norm i latex_symbol_map of
                        SOME (plen, repl) => loop (i + plen) (repl :: acc)
                      | NONE => loop (i + 1) (String.str c :: acc)
          end
      in
        loop 0 []
      end

  (* Extract Typing Judgments from sml_math_typed "[var@Type]" *)
  fun extract_typing_judgments_from_sml_typed sml_typed =
    if sml_typed = "" then []
    else
      let
        val norm = normalize_sml_unicode sml_typed
        val slen = String.size norm
        fun scan i seen acc =
          if i >= slen then List.rev acc
          else if String.sub(norm, i) = #"[" then
            let
              fun find_at j =
                if j >= slen orelse String.sub(norm, j) = #"]" then NONE
                else if String.sub(norm, j) = #"@" then SOME j
                else find_at (j + 1)
            in
              case find_at (i + 1) of
                NONE => scan (i + 1) seen acc
              | SOME at_idx =>
                  let
                    fun find_close j =
                      if j >= slen then NONE
                      else if String.sub(norm, j) = #"]" then SOME j
                      else find_close (j + 1)
                  in
                    case find_close (at_idx + 1) of
                      NONE => scan (i + 1) seen acc
                    | SOME close_idx =>
                        let
                          val var_name = trim_ws (String.substring(norm, i + 1, at_idx - (i + 1)))
                          val raw_ty   = trim_ws (String.substring(norm, at_idx + 1, close_idx - (at_idx + 1)))
                          val clean_ty =
                            if raw_ty = "Fm.Expression" then "Bool"
                            else if raw_ty = "Class.Expression" then "Class"
                            else raw_ty
                          val key = var_name ^ "@" ^ clean_ty
                        in
                          if raw_ty = "Type" orelse raw_ty = "Term.Expression" orelse raw_ty = "LCEWIP" orelse List.exists (fn s => s = key) seen then
                            scan (close_idx + 1) seen acc
                          else
                            scan (close_idx + 1) (key :: seen) ((var_name, clean_ty) :: acc)
                        end
                  end
            end
          else
            scan (i + 1) seen acc
      in
        scan 0 [] []
      end

  (* Parse human-written typing declaration string *)
  fun parse_typing_declaration_string decl_str =
    let
      val s = trim_ws decl_str
      val slen = String.size s
    in
      if s = "" then []
      else
        let
          fun split_top cur i depth acc =
            if i >= slen then
              List.rev (trim_ws (String.substring(s, cur, slen - cur)) :: acc)
            else
              let
                val c = String.sub(s, i)
                val new_depth =
                  if c = #"(" orelse c = #"[" then depth + 1
                  else if c = #")" orelse c = #"]" then (if depth > 0 then depth - 1 else 0)
                  else depth
              in
                if c = #"," andalso depth = 0 then
                  split_top (i + 1) (i + 1) 0 (trim_ws (String.substring(s, cur, i - cur)) :: acc)
                else
                  split_top cur (i + 1) new_depth acc
              end
          val tokens = split_top 0 0 0 []
          fun process_tokens [] pending acc = List.rev acc
            | process_tokens (tok :: ts) pending acc =
                let
                  val clean_tok =
                    if String.size tok >= 2 andalso String.sub(tok, 0) = #"(" andalso
                       String.sub(tok, String.size tok - 1) = #")" andalso
                       String.isSubstring ":" tok then
                      trim_ws (String.substring(tok, 1, String.size tok - 2))
                    else tok
                in
                  case String.fields (fn c => c = #":") clean_tok of
                    [lhs, rhs] =>
                      let
                        val cur_var = trim_ws lhs
                        val ty = trim_ws rhs
                        val all_vars = List.rev (cur_var :: pending)
                        val new_pairs = List.map (fn v => (v, ty)) all_vars
                      in
                        process_tokens ts [] (List.rev new_pairs @ acc)
                      end
                  | _ =>
                      if clean_tok <> "" then
                        process_tokens ts (clean_tok :: pending) acc
                      else
                        process_tokens ts pending acc
                end
        in
          process_tokens tokens [] []
        end
    end

  (* Side condition classifier *)
  fun is_genuine_side_condition s =
    let
      val slen = String.size s
      fun check word =
        let
          val wlen = String.size word
          fun loop i =
            if i + wlen > slen then false
            else if has_word_match s i word then true
            else loop (i + 1)
        in
          loop 0
        end
    in
      check "FFI" orelse check "NFV" orelse check "Fresh" orelse
      check "isFreeFor" orelse check "FV"
    end

  (* Datatype AST Printers *)
  fun fmt_type_unicode ty =
    case ty of
      TyBase s => s
    | TyArrow (t1, t2) => "(" ^ fmt_type_unicode t1 ^ " " ^ u_arrow ^ " " ^ fmt_type_unicode t2 ^ ")"
    | TyProd (t1, t2) => "(" ^ fmt_type_unicode t1 ^ (" " ^ g_multiplication_sign ^ " ") ^ fmt_type_unicode t2 ^ ")"
    | TyValuation s => u_lwsquare ^ s ^ u_rwsquare
    | TyCustom s => s

  fun fmt_type_latex ty =
    case ty of
      TyBase s => type_to_latex s
    | TyArrow (t1, t2) => "(" ^ fmt_type_latex t1 ^ " \\to " ^ fmt_type_latex t2 ^ ")"
    | TyProd (t1, t2) => "(" ^ fmt_type_latex t1 ^ " \\times " ^ fmt_type_latex t2 ^ ")"
    | TyValuation s => "[\\![ " ^ s ^ " ]\\!]"
    | TyCustom s => type_to_latex s

  fun fmt_term_unicode tm =
    case tm of
      TmVar v => v
    | TmConst c => c
    | TmApp (f, args) => f ^ "(" ^ String.concatWith ", " (List.map fmt_term_unicode args) ^ ")"
    | TmPair (t1, t2) => "{" ^ fmt_term_unicode t1 ^ ", " ^ fmt_term_unicode t2 ^ "}"
    | TmComp (v, fm) => "{" ^ v ^ " | " ^ fmt_fm_unicode fm ^ "}"
    | TmEmpty => u_empty
    | TmUniv => "V"
    | TmIfDep (b, t1, t2, ty) => "if_dep(" ^ fmt_term_unicode b ^ ", " ^ fmt_term_unicode t1 ^ ", " ^ fmt_term_unicode t2 ^ ")"
    | TmEval fm => "eval(" ^ fmt_fm_unicode fm ^ ")"
    | TmCustom s => s

  and fmt_term_latex tm =
    case tm of
      TmVar v => var_to_latex v
    | TmConst c => "\\mathrm{" ^ c ^ "}"
    | TmApp (f, args) => "\\mathrm{" ^ f ^ "}(" ^ String.concatWith ", " (List.map fmt_term_latex args) ^ ")"
    | TmPair (t1, t2) => "\\{" ^ fmt_term_latex t1 ^ ", " ^ fmt_term_latex t2 ^ "\\}"
    | TmComp (v, fm) => "\\{" ^ var_to_latex v ^ " \\mid " ^ fmt_fm_latex fm ^ "\\}"
    | TmEmpty => "\\emptyset"
    | TmUniv => "\\mathrm{V}"
    | TmIfDep (b, t1, t2, ty) => "\\mathrm{if}_{\\mathrm{dep}}(" ^ fmt_term_latex b ^ ", " ^ fmt_term_latex t1 ^ ", " ^ fmt_term_latex t2 ^ ")"
    | TmEval fm => "\\mathrm{eval}(" ^ fmt_fm_latex fm ^ ")"
    | TmCustom s => sml_term_to_latex s

  and fmt_fm_unicode fm =
    case fm of
      FmTop => u_top
    | FmBot => u_bot
    | FmAtom a => a
    | FmIn (t1, t2) => "(" ^ fmt_term_unicode t1 ^ " " ^ u_in ^ " " ^ fmt_term_unicode t2 ^ ")"
    | FmNotIn (t1, t2) => "(" ^ fmt_term_unicode t1 ^ " " ^ u_notin ^ " " ^ fmt_term_unicode t2 ^ ")"
    | FmSub (t1, t2) => "(" ^ fmt_term_unicode t1 ^ " " ^ u_sub ^ " " ^ fmt_term_unicode t2 ^ ")"
    | FmEq (t1, t2) => "(" ^ fmt_term_unicode t1 ^ " = " ^ fmt_term_unicode t2 ^ ")"
    | FmNot f => "(" ^ u_not ^ fmt_fm_unicode f ^ ")"
    | FmAnd (f1, f2) => "(" ^ fmt_fm_unicode f1 ^ " " ^ u_and ^ " " ^ fmt_fm_unicode f2 ^ ")"
    | FmOr (f1, f2) => "(" ^ fmt_fm_unicode f1 ^ " " ^ u_or ^ " " ^ fmt_fm_unicode f2 ^ ")"
    | FmImp (f1, f2) => "(" ^ fmt_fm_unicode f1 ^ " " ^ u_arrow ^ " " ^ fmt_fm_unicode f2 ^ ")"
    | FmIff (f1, f2) => "(" ^ fmt_fm_unicode f1 ^ " " ^ u_iff ^ " " ^ fmt_fm_unicode f2 ^ ")"
    | FmForall (v, ty, f) => "(" ^ u_all ^ "(" ^ v ^ ":" ^ fmt_type_unicode ty ^ ")" ^ fmt_fm_unicode f ^ ")"
    | FmExists (v, ty, f) => "(" ^ u_ex ^ "(" ^ v ^ ":" ^ fmt_type_unicode ty ^ ")" ^ fmt_fm_unicode f ^ ")"
    | FmExistsUnique (v, ty, f) => "(" ^ u_ex ^ "!(" ^ v ^ ":" ^ fmt_type_unicode ty ^ ")" ^ fmt_fm_unicode f ^ ")"
    | FmUnique (v, ty, f) => "!(" ^ v ^ ":" ^ fmt_type_unicode ty ^ ")" ^ fmt_fm_unicode f
    | FmTurnstile (ctx, f) => "(" ^ String.concatWith ", " ctx ^ " " ^ u_vdash ^ " " ^ fmt_fm_unicode f ^ ")"
    | FmCustom s => s

  and fmt_fm_latex fm =
    case fm of
      FmTop => "\\top"
    | FmBot => "\\bot"
    | FmAtom a => a
    | FmIn (t1, t2) => "(" ^ fmt_term_latex t1 ^ " \\in " ^ fmt_term_latex t2 ^ ")"
    | FmNotIn (t1, t2) => "(" ^ fmt_term_latex t1 ^ " \\notin " ^ fmt_term_latex t2 ^ ")"
    | FmSub (t1, t2) => "(" ^ fmt_term_latex t1 ^ " \\subseteq " ^ fmt_term_latex t2 ^ ")"
    | FmEq (t1, t2) => "(" ^ fmt_term_latex t1 ^ " = " ^ fmt_term_latex t2 ^ ")"
    | FmNot f => "(\\neg " ^ fmt_fm_latex f ^ ")"
    | FmAnd (f1, f2) => "(" ^ fmt_fm_latex f1 ^ " \\land " ^ fmt_fm_latex f2 ^ ")"
    | FmOr (f1, f2) => "(" ^ fmt_fm_latex f1 ^ " \\lor " ^ fmt_fm_latex f2 ^ ")"
    | FmImp (f1, f2) => "(" ^ fmt_fm_latex f1 ^ " \\to " ^ fmt_fm_latex f2 ^ ")"
    | FmIff (f1, f2) => "(" ^ fmt_fm_latex f1 ^ " \\longleftrightarrow " ^ fmt_fm_latex f2 ^ ")"
    | FmForall (v, ty, f) => "(\\forall (" ^ var_to_latex v ^ ":" ^ fmt_type_latex ty ^ ")" ^ fmt_fm_latex f ^ ")"
    | FmExists (v, ty, f) => "(\\exists (" ^ var_to_latex v ^ ":" ^ fmt_type_latex ty ^ ")" ^ fmt_fm_latex f ^ ")"
    | FmExistsUnique (v, ty, f) => "(\\exists! (" ^ var_to_latex v ^ ":" ^ fmt_type_latex ty ^ ")" ^ fmt_fm_latex f ^ ")"
    | FmUnique (v, ty, f) => "! (" ^ var_to_latex v ^ ":" ^ fmt_type_latex ty ^ ")" ^ fmt_fm_latex f
    | FmTurnstile (ctx, f) => "(" ^ String.concatWith ", " (List.map var_to_latex ctx) ^ " \\vdash " ^ fmt_fm_latex f ^ ")"
    | FmCustom s => sml_term_to_latex s

  fun fmt_typing_judgments_unicode judgs =
    let
      val pairs = List.map (fn (TypingJudg (v, ty)) => (v, fmt_type_unicode ty)) judgs
    in
      parenthesize_typing_list_text pairs
    end

  fun fmt_typing_judgments_latex judgs =
    let
      val judgs_ltx = List.map (fn (TypingJudg (v, ty)) => "(" ^ var_to_latex v ^ " : " ^ fmt_type_latex ty ^ ")") judgs
      fun right_fold [] = ""
        | right_fold [x] = x
        | right_fold (x :: xs) = "(" ^ x ^ " \\land " ^ right_fold xs ^ ")"
    in
      right_fold judgs_ltx
    end

  (* [WHY] Hygiene side conditions use the FACTBOOK section 6 forms: Fm.FFI(t, x, phi) with
     the order (what, instead of what, where), and "x occurs free in phi" as Fm.IFV(x, phi),
     never as Enc(x) in FV(phi). The variable is a plain Variable argument (no quotation
     brackets), and phi is a formula (Fm), not a Bool. *)
  fun fmt_side_condition_unicode sc =
    case sc of
      SideFFI (k, x, phi) => "Fm.FFI(" ^ k ^ ", " ^ x ^ ", " ^ phi ^ ")"
    | SideNFV (v, tm) => u_not ^ "Fm.IFV(" ^ v ^ ", " ^ tm ^ ")"
    | SideFresh (v, ctx) => "Fresh(" ^ v ^ ", " ^ ctx ^ ")"
    | SideIsFreeFor (t, x, phi) => "Fm.FFI(" ^ t ^ ", " ^ x ^ ", " ^ phi ^ ")"
    | SideFV (v, phi) => "Fm.IFV(" ^ v ^ ", " ^ phi ^ ")"
    | SideCustom s => s

  fun fmt_side_condition_latex sc =
    case sc of
      SideFFI (k, x, phi) => "\\mathrm{Fm.FFI}(" ^ sml_term_to_latex k ^ ", " ^ var_to_latex x ^ ", " ^ sml_term_to_latex phi ^ ")"
    | SideNFV (v, tm) => "\\neg \\mathrm{Fm.IFV}(" ^ var_to_latex v ^ ", " ^ sml_term_to_latex tm ^ ")"
    | SideFresh (v, ctx) => "\\mathrm{Fresh}(" ^ var_to_latex v ^ ", " ^ sml_term_to_latex ctx ^ ")"
    | SideIsFreeFor (t, x, phi) => "\\mathrm{Fm.FFI}(" ^ sml_term_to_latex t ^ ", " ^ var_to_latex x ^ ", " ^ sml_term_to_latex phi ^ ")"
    | SideFV (v, phi) => "\\mathrm{Fm.IFV}(" ^ var_to_latex v ^ ", " ^ sml_term_to_latex phi ^ ")"
    | SideCustom s => sml_term_to_latex s

  (* Self-Test Suite *)
  fun run_tests () =
    let
      val raw1 = "(" ^ u_lwsquare ^ g_math_bold_small_alpha ^ u_rwsquare ^ u_arrow ^ "(" ^ u_lwsquare ^ g_math_bold_small_beta ^ u_rwsquare ^ u_arrow ^ u_lwsquare ^ g_math_bold_small_alpha ^ u_rwsquare ^ "))"
      val norm1 = normalize_sml_unicode raw1
      val ltx1 = sml_term_to_latex norm1
      val pass1 = (norm1 = ("(" ^ u_lwsquare ^ u_alpha ^ u_rwsquare ^ u_arrow ^ "(" ^ u_lwsquare ^ u_beta ^ u_rwsquare ^ u_arrow ^ u_lwsquare ^ u_alpha ^ u_rwsquare ^ "))"))
      val pass1_ltx = (ltx1 = "([\\![ \\alpha ]\\!] \\to ([\\![ \\beta ]\\!] \\to [\\![ \\alpha ]\\!]))")

      val typed1 = "(" ^ u_lwsquare ^ "[" ^ g_math_bold_small_alpha ^ "@Fm.Expression]" ^ u_rwsquare ^ u_arrow ^ u_lwsquare ^ "[" ^ g_math_bold_small_beta ^ "@Fm.Expression]" ^ u_rwsquare ^ ")"
      val judgs1 = extract_typing_judgments_from_sml_typed typed1
      val pass2 = (judgs1 = [(u_alpha, "Bool"), (u_beta, "Bool")])

      val side_ok1 = is_genuine_side_condition "FFI(k, x, phi)"
      val side_ok2 = not (is_genuine_side_condition "x : Class")

      val all_pass = pass1 andalso pass1_ltx andalso pass2 andalso side_ok1 andalso side_ok2
    in
      all_pass
    end

end;
