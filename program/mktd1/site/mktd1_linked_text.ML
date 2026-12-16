(**
  program/mktd1/site/mktd1_linked_text.ML
  Printed formulas as linked HTML: Unicode, ASCII and LaTeX views.
  Loaded by MKTD1_html_generator.ML, after the files it loads before this one.
**)

fun ansi_to_html s =
  let
    val len = String.size s
    fun close_all 0 acc = acc
      | close_all n acc = close_all (n - 1) (htSpanClose :: acc)

    fun match_prefix pref i =
      let
        val plen = String.size pref
      in
        i + plen <= len andalso String.substring(s, i, plen) = pref
      end

    val codes = [
      ((g_esc ^ "[1;30m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[1;31m"), (htSpanOpenA [htAttr "class" "ansi-bold-red"])),
      ((g_esc ^ "[1;32m"), (htSpanOpenA [htAttr "class" "ansi-bold-green"])),
      ((g_esc ^ "[1;33m"), (htSpanOpenA [htAttr "class" "ansi-bold-yellow"])),
      ((g_esc ^ "[1;34m"), (htSpanOpenA [htAttr "class" "ansi-bold-blue"])),
      ((g_esc ^ "[1;35m"), (htSpanOpenA [htAttr "class" "ansi-bold-magenta"])),
      ((g_esc ^ "[1;36m"), (htSpanOpenA [htAttr "class" "ansi-bold-cyan"])),
      ((g_esc ^ "[1;37m"), (htSpanOpenA [htAttr "class" "ansi-bold-white"])),
      ((g_esc ^ "[0;30m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[0;31m"), (htSpanOpenA [htAttr "class" "ansi-light-red"])),
      ((g_esc ^ "[0;32m"), (htSpanOpenA [htAttr "class" "ansi-light-green"])),
      ((g_esc ^ "[0;33m"), (htSpanOpenA [htAttr "class" "ansi-yellow"])),
      ((g_esc ^ "[0;34m"), (htSpanOpenA [htAttr "class" "ansi-light-blue"])),
      ((g_esc ^ "[0;35m"), (htSpanOpenA [htAttr "class" "ansi-light-magenta"])),
      ((g_esc ^ "[0;36m"), (htSpanOpenA [htAttr "class" "ansi-cyan"])),
      ((g_esc ^ "[0;37m"), (htSpanOpenA [htAttr "class" "ansi-white"])),
      ((g_esc ^ "[0;90m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[0;91m"), (htSpanOpenA [htAttr "class" "ansi-light-red"])),
      ((g_esc ^ "[0;92m"), (htSpanOpenA [htAttr "class" "ansi-light-green"])),
      ((g_esc ^ "[0;93m"), (htSpanOpenA [htAttr "class" "ansi-light-yellow"])),
      ((g_esc ^ "[0;94m"), (htSpanOpenA [htAttr "class" "ansi-light-blue"])),
      ((g_esc ^ "[0;95m"), (htSpanOpenA [htAttr "class" "ansi-light-magenta"])),
      ((g_esc ^ "[0;96m"), (htSpanOpenA [htAttr "class" "ansi-light-cyan"])),
      ((g_esc ^ "[0;97m"), (htSpanOpenA [htAttr "class" "ansi-white"])),
      ((g_esc ^ "[1;90m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[1;91m"), (htSpanOpenA [htAttr "class" "ansi-bold-red"])),
      ((g_esc ^ "[1;92m"), (htSpanOpenA [htAttr "class" "ansi-bold-green"])),
      ((g_esc ^ "[1;93m"), (htSpanOpenA [htAttr "class" "ansi-bold-yellow"])),
      ((g_esc ^ "[1;94m"), (htSpanOpenA [htAttr "class" "ansi-bold-blue"])),
      ((g_esc ^ "[1;95m"), (htSpanOpenA [htAttr "class" "ansi-bold-magenta"])),
      ((g_esc ^ "[1;96m"), (htSpanOpenA [htAttr "class" "ansi-bold-cyan"])),
      ((g_esc ^ "[1;97m"), (htSpanOpenA [htAttr "class" "ansi-bold-white"])),
      ((g_esc ^ "[44m"),   (htSpanOpenA [htAttr "class" "ansi-bg-blue"]))
    ]

    fun find_code i [] = NONE
      | find_code i ((code, tag) :: rest) =
          if match_prefix code i then SOME (String.size code, tag)
          else find_code i rest

    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)

    fun loop i open_spans acc =
      if i >= len then
        String.concat (List.rev (close_all open_spans acc))
      else if match_prefix (g_esc ^ "[0m") i then
        loop (i + 4) 0 (close_all open_spans acc)
      else if String.sub(s, i) = c_esc then
        case find_code i codes of
            SOME (clen, tag) => loop (i + clen) (open_spans + 1) (tag :: acc)
          | NONE => loop (skip_esc (i + 1)) open_spans acc
      else if String.sub(s, i) = #"\r" then
        loop (i + 1) open_spans acc
      else
        let
          val c = String.sub(s, i)
          val escaped =
            case c of
                #"&" => "&amp;"
              | #"<" => "&lt;"
              | #">" => "&gt;"
              | _ => String.str c
        in
          loop (i + 1) open_spans (escaped :: acc)
        end
  in
    loop 0 0 []
  end;

(* ========================================================================= *)
(* Canonical Algorithmic Symbol & Type Link Registry                         *)
(* Maps every identifier, predicate, function, constant, type, and operator  *)
(* to its canonical definition/axiom entry anchor and LaTeX macro.           *)
(* ========================================================================= *)

fun resolve_sym_href base_href href =
  if String.isPrefix "#" href then base_href ^ href
  else
    let val rel_root = if String.isPrefix "../" base_href then "../" else ""
    in rel_root ^ href end;

fun match_hyphenated _ _ [] = NONE
  | match_hyphenated s i (hw :: rest) =
      let
        val hlen = String.size hw
        val slen = String.size s
        val after_ok =
          if i + hlen >= slen then true
          else
            let val c = String.sub(s, i + hlen)
            in not (Char.isAlphaNum c orelse c = #"_") end
      in
        if i + hlen <= slen andalso String.substring(s, i, hlen) = hw andalso after_ok then
          SOME (hlen, hw)
        else
          match_hyphenated s i rest
      end;

datatype square_kind =
    SquareStoredType
  | SquareSubst
  | SquareList
  | SquareImage
  | SquareDelim;

fun scan_square_kind s j len depth has_at has_slash has_comma is_image =
  if j >= len then
    if has_at then SquareStoredType
    else if has_slash then SquareSubst
    else if has_comma then SquareList
    else if is_image then SquareImage
    else SquareDelim
  else
    let val c = String.sub(s, j)
    in
      if c = #"<" then
        let
          fun skip_tag k =
            if k >= len then len
            else if String.sub(s, k) = #">" then k + 1
            else skip_tag (k + 1)
        in
          scan_square_kind s (skip_tag (j + 1)) len depth has_at has_slash has_comma is_image
        end
      else if c = c_esc then
        let
          fun skip_ansi k =
            if k >= len then len
            else if String.sub(s, k) = #"m" then k + 1
            else skip_ansi (k + 1)
        in
          scan_square_kind s (skip_ansi (j + 1)) len depth has_at has_slash has_comma is_image
        end
      else if c = #"[" then
        scan_square_kind s (j + 1) len (depth + 1) has_at has_slash has_comma is_image
      else if c = #"]" then
        if depth = 0 then
          if has_at then SquareStoredType
          else if has_slash then SquareSubst
          else if has_comma then SquareList
          else if is_image then SquareImage
          else SquareDelim
        else
          scan_square_kind s (j + 1) len (depth - 1) has_at has_slash has_comma is_image
      else if c = #"@" andalso depth = 0 then
        scan_square_kind s (j + 1) len depth true has_slash has_comma is_image
      else if c = #"/" andalso depth = 0 then
        scan_square_kind s (j + 1) len depth has_at true has_comma is_image
      else if (c = #"," orelse c = #";") andalso depth = 0 then
        scan_square_kind s (j + 1) len depth has_at has_slash true is_image
      else
        scan_square_kind s (j + 1) len depth has_at has_slash has_comma is_image
    end;

fun check_is_image s i =
  let
    fun skip_rev_ws_and_tags k =
      if k < 0 then NONE
      else
        let val ch = String.sub(s, k)
        in
          if ch = #">" then
            let
              fun skip_rev_tag m =
                if m < 0 then NONE
                else if String.sub(s, m) = #"<" then skip_rev_ws_and_tags (m - 1)
                else skip_rev_tag (m - 1)
            in
              skip_rev_tag (k - 1)
            end
          else if ch = #"m" then
            let
              fun check_ansi m =
                if m < 0 then NONE
                else
                  let val c = String.sub(s, m)
                  in
                    if c = #"[" andalso m > 0 andalso String.sub(s, m - 1) = c_esc then
                      SOME (m - 1)
                    else if Char.isDigit c orelse c = #";" then
                      check_ansi (m - 1)
                    else
                      NONE
                  end
            in
              case check_ansi (k - 1) of
                  SOME esc_idx => skip_rev_ws_and_tags (esc_idx - 1)
                | NONE => SOME ch
            end
          else if ch = #" " orelse ch = #"\t" orelse ch = #"\n" orelse ch = #"\r" then
            skip_rev_ws_and_tags (k - 1)
          else
            SOME ch
        end
  in
    case skip_rev_ws_and_tags (i - 1) of
        SOME ch => (Char.isAlphaNum ch orelse ch = #")")
      | NONE => false
  end;

fun square_kind_meta SquareStoredType =
      ("symbols/stored-type-brackets.html",
       "Left stored-type annotation bracket [ ... @ ... ] (TyVariable / Stored AST Type)",
       "[",
       "Right stored-type annotation bracket [ ... @ ... ] (TyVariable / Stored AST Type)",
       "]")
  (* [WHY] 2026-12-09 (operator: punctuation pages were "ridiculous"): a bracket links to the
     construct it belongs to (substitution, relational image, stored type); the brackets of a
     list carry no meaning of their own and are plain text (empty href). *)
  | square_kind_meta SquareSubst =
      ("symbols/implicit-substitution.html",
       "Left substitution bracket [t/x]",
       "[",
       "Right substitution bracket [t/x]",
       "]")
  | square_kind_meta SquareList =
      ("",
       "Left context / judgment list bracket [",
       "[",
       "Right context / judgment list bracket ]",
       "]")
  | square_kind_meta SquareImage =
      ("symbols/image-op.html",
       ("Left relational image bracket f[A] (" ^ nameMKTD1 ^ " head: CpSymbol \"Image\")"),
       "[",
       ("Right relational image bracket f[A] (" ^ nameMKTD1 ^ " head: CpSymbol \"Image\")"),
       "]")
  | square_kind_meta SquareDelim =
      ("",
       "Left square bracket [",
       "[",
       "Right square bracket ]",
       "]");

(* Uses shared strip_html_tags from html_common.ML (HtmlCommon.strip_html_tags) *)

fun infer_variable_sort (plain: string) (w: string) : string =
  if String.isSubstring ("(" ^ w ^ ":Ctx") plain then "context variable"
  else if String.isSubstring ("(" ^ w ^ ":Class)") plain then "class variable"
  else if w = g_math_bold_small_alpha orelse w = g_math_bold_small_beta orelse w = g_math_bold_small_gamma orelse
     w = g_math_bold_small_phi orelse w = g_math_bold_small_psi orelse w = g_math_bold_small_chi orelse
     String.isSubstring ("(" ^ w ^ ":Fm)") plain then
    "formula variable"
  else if String.isSubstring ("(" ^ w ^ ":Name)") plain orelse
          String.isSubstring ("(" ^ w ^ ":Variable)") plain orelse
          String.isSubstring (g_left_white_curly_bracket ^ w ^ g_right_white_curly_bracket) plain orelse
          String.isSubstring ("IFV(" ^ w ^ ",") plain orelse
          String.isSubstring ("," ^ w ^ ",") plain orelse
          String.isSubstring ("," ^ w ^ ",(") plain then
    "variable-name variable"
  else if String.isSubstring ("(" ^ w ^ ":Class.Expression)") plain orelse w = "k" then
    "class expression variable"
  else if String.isSubstring ("(" ^ w ^ ":Type)") plain orelse
          String.isSubstring ("NFV(" ^ w ^ ",") plain orelse
          String.isSubstring (":" ^ w ^ ".Expression)") plain orelse
          String.isSubstring ((":" ^ g_math_left_white_square_bracket) ^ w ^ (g_math_right_white_square_bracket ^ ")")) plain then
    "type variable"
  else if w = s_te orelse w = "T_e" orelse String.isSubstring ("(" ^ w ^ (":Bool" ^ g_rightwards_arrow ^ "Type)")) plain then
    "type-family variable"
  else if w = st1 orelse w = st2 orelse w = "t1" orelse w = "t2" then
    "branch term variable"
  else if w = "t" orelse String.isSubstring ("(" ^ w ^ ":eval(") plain then
    "term expression variable"
  else if w = g_math_script_cap_w orelse String.isSubstring ("(" ^ w ^ ":Theory)") plain then
    "theory variable"
  else if String.isSubstring ("(" ^ w ^ ":Bool)") plain then
    "boolean variable"
  else
    "class variable";

fun is_binder_operator_pat (pat: string) : bool =
  pat = g_for_all orelse pat = g_there_exists orelse pat = (g_there_exists ^ "!") orelse pat = "!" orelse
  pat = g_greek_cap_sigma orelse pat = g_greek_cap_pi orelse pat = g_greek_small_lamda orelse
  pat = g_greek_small_iota orelse pat = g_greek_small_tau orelse pat = g_greek_small_epsilon orelse pat = g_greek_small_kappa orelse
  pat = "forall" orelse pat = "exists" orelse pat = "exists!" orelse
  pat = "Sigma" orelse pat = "Pi" orelse pat = "fn" orelse pat = "lambda" orelse
  pat = "iota" orelse pat = "tau" orelse pat = "eps" orelse pat = "epsilon" orelse pat = "kappa";

fun is_variable_href (href: string) : bool =
  href = "symbols/variables.html" orelse
  href = "symbols/formula-metavariables.html";

fun compute_var_tooltip (plain: string) (span_stack: string list) (in_binder_head: bool) (w: string) : string =
  let
    val vsort = infer_variable_sort plain w
    val is_bound_color =
      List.exists (fn cls => String.isSubstring "ansi-light-yellow" cls orelse String.isSubstring "ansi-yellow" cls) span_stack
    val is_bound = is_bound_color orelse in_binder_head
    val prefix = if is_bound then "Bound " else "Free "
    val suffix = if in_binder_head then " (binder)" else ""
  in
    prefix ^ vsort ^ " " ^ w ^ suffix
  end;

(* Algorithmically linkify all symbols and types inside ANSI-HTML formula strings *)
fun linkify_unicode_html_base base_href s =
  let
    val len = String.size s
    val plain = strip_html_tags s
    fun find_char ch j =
      if j >= len then len
      else if String.sub(s, j) = ch then j + 1
      else find_char ch (j + 1)

    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end

    (* [WHY] an empty href is punctuation that belongs to no symbol: plain text (2026-12-09) *)
    fun wrap_link "" _ txt = txt
      | wrap_link href title txt =
      htAA [htAttr "href" (resolve_sym_href base_href href), htAttr "class" "sym-link", htAttr "title" (str_replace ">" "&gt;" (str_replace "\"" "&quot;" title))] txt

    fun update_span_stack tag stack =
      if String.isPrefix "<span" tag then
        tag :: stack
      else if String.isPrefix "</span" tag then
        (case stack of _ :: r => r | [] => [])
      else stack

    fun loop i bstack sstack span_stack in_binder_head acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let
              val next_i = find_char #">" (i + 1)
              val tag = String.substring(s, i, next_i - i)
              val span_stack' = update_span_stack tag span_stack
            in
              loop next_i bstack sstack span_stack' in_binder_head (tag :: acc)
            end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i bstack sstack span_stack in_binder_head (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, title, _, _, _) = brace_kind_meta bkind
              val is_compr = (case bkind of BraceComprehension => true | _ => false)
            in
              loop (i + 1) (bkind :: bstack) sstack span_stack is_compr (wrap_link href title "{" :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack span_stack false (wrap_link href title "}" :: acc)
            end
          else if c = #"|" then
            let
              val (href, title) =
                case bstack of
                    BraceComprehension :: _ =>
                      ("symbols/class-comprehension.html",
                       ("Class comprehension separator | in { x | " ^ g_greek_kai_symbol ^ " } (AST constructor: CpKappa, binder)"))
                  | _ =>
                      ("symbols/card-op.html",
                       "Cardinality / equinumerosity |C| (AST constructor: CpSymbol Cardinality, functional symbol)")
            in
              loop (i + 1) bstack sstack span_stack false (wrap_link href title "|" :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/empty-list-const.html" "Empty hypothesis context []" "[]" :: acc)
          else if c = #"[" then
            let
              val in_blue = List.exists (fn tag => String.isSubstring "blue" tag) span_stack
              val is_img = check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, open_title, _, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) span_stack false (wrap_link href open_title "[" :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, close_title, _) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack span_stack false (wrap_link href close_title "]" :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, title, _) =>
                         let
                           val final_title =
                             if is_variable_href href then
                               compute_var_tooltip plain span_stack in_binder_head hw
                             else title
                         in
                           loop (i + hlen) bstack sstack span_stack false (wrap_link href final_title hw :: acc)
                         end
                     | NONE => loop (i + hlen) bstack sstack span_stack false (hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                    val next_binder_head = (word = "let")
                  in
                    case lookup_word_symbol word of
                        SOME (href, title, _) =>
                          let
                            val final_title =
                              if is_variable_href href then
                                compute_var_tooltip plain span_stack in_binder_head word
                              else title
                          in
                            loop next_i bstack sstack span_stack next_binder_head (wrap_link href final_title word :: acc)
                          end
                      | NONE => loop next_i bstack sstack span_stack next_binder_head (word :: acc)
                  end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  let
                    val final_title =
                      if is_variable_href href then
                        compute_var_tooltip plain span_stack in_binder_head pat
                      else title
                    val next_binder_head =
                      if is_binder_operator_pat pat then true
                      else if pat = "(" andalso in_binder_head then true
                      else false
                  in
                    loop (i + plen) bstack sstack span_stack next_binder_head (wrap_link href final_title pat :: acc)
                  end
              | NONE =>
                  let
                    val keep_binder = (c = #" ") andalso in_binder_head
                  in
                    loop (i + 1) bstack sstack span_stack keep_binder (String.str c :: acc)
                  end
        end
  in
    loop 0 [] [] [] false []
  end;

val linkify_unicode_html = linkify_unicode_html_base "";

fun is_ansii_binary_infix_op pat =
  pat = g_logical_and (* /\ *)
  orelse pat = g_logical_or (* \/ *)
  orelse pat = (g_em_dash ^ g_rightwards_arrow) (* --> *)
  orelse pat = ("-" ^ g_rightwards_arrow) (* --> *)
  orelse pat = g_long_rightwards_arrow (* --> *)
  orelse pat = g_rightwards_double_arrow (* --> *)
  orelse pat = g_leftwards_double_arrow (* <-- *)
  orelse pat = g_long_leftwards_double_arrow (* <-- *)
  orelse pat = (g_em_dash ^ g_leftwards_arrow_from_bar) (* <-- *)
  orelse pat = (g_leftwards_arrow_from_bar ^ "-") (* <-- *)
  orelse pat = (g_leftwards_arrow ^ g_rightwards_arrow) (* <--> *)
  orelse pat = g_long_left_right_arrow (* <--> *)
  orelse pat = g_left_right_double_arrow (* <--> *)
  orelse pat = g_left_right_arrow (* <-> *)
  orelse pat = g_rightwards_arrow (* -> *)
  orelse pat = g_leftwards_arrow_from_bar (* <- *)
  orelse pat = g_multiplication_sign (* * *)
  orelse pat = g_subset_of_or_equal_to (* c= *)
  orelse pat = g_identical_to (* === *)
  orelse pat = g_not_equal_to (* != *)
  orelse pat = g_precedes_above_single_line_equals_sign (* =<= *)
  orelse pat = g_precedes (* <= *)
  orelse pat = g_union (* u+ *)
  orelse pat = g_intersection (* n+ *)
  orelse pat = g_proportion (* :: *)
  orelse pat = g_long_rightwards_double_arrow_from_bar (* ==> *)
  orelse pat = g_rightwards_arrow_from_bar (* |-> *)
  orelse pat = g_ring_operator; 

fun unicode_op_to_ansii pat =
  if pat = s_code then "^code"
  else if pat = g_proportion then " :: "
  else if pat = g_long_rightwards_double_arrow_from_bar then " ==> "
  else if pat = g_rightwards_arrow_from_bar then " |-> "
  else if pat = g_ring_operator then " o "
  else if pat = (g_greek_small_mu ^ "_Variable") then "mu_Variable"
  else if pat = (g_greek_small_mu ^ "_Nat") then "mu_Nat"
  else if pat = (g_greek_small_mu ^ "_A") then "mu_A"
  else if pat = (g_greek_small_mu ^ "_" ^ g_greek_small_rho) then "mu_rho"
  else if pat = (g_there_exists ^ "!") then "exists!"
  else if pat = g_math_sans_serif_italic_cap_t orelse pat = g_math_sans_serif_italic_small_j orelse pat = g_math_script_cap_t then "Tau"
  else if pat = g_math_sans_serif_italic_cap_f orelse pat = g_script_cap_f then "Fau"
  else if pat = g_math_sans_serif_italic_cap_w orelse pat = g_math_script_cap_w then "W"
  else if pat = g_math_script_cap_v then "V"
  else if pat = g_math_script_cap_p then "Power"
  else if pat = g_math_bold_small_alpha then "alpha"
  else if pat = g_math_bold_small_beta then "beta"
  else if pat = g_math_bold_small_gamma then "gamma"
  else if pat = g_math_bold_small_delta then "delta"
  else if pat = g_math_bold_small_phi then "phi"
  else if pat = g_math_bold_small_psi then "psi"
  else if pat = g_math_bold_small_chi then "chi"
  else if pat = g_math_left_white_square_bracket then "[| "
  else if pat = g_math_right_white_square_bracket then " |]"
  else if pat = g_left_white_curly_bracket then "{| "
  else if pat = g_right_white_curly_bracket then " |}"
  else if pat = g_z_notation_left_image_bracket then "(|| "
  else if pat = g_z_notation_right_image_bracket then " ||)"
  else if pat = g_math_left_double_angle_bracket then "<< "
  else if pat = g_math_right_double_angle_bracket then " >>"
  else if pat = g_single_left_pointing_angle_quotation_mark then "<| "
  else if pat = g_single_right_pointing_angle_quotation_mark then " |>"
  else if pat = g_math_left_angle_bracket then "<"
  else if pat = g_math_right_angle_bracket then ">"
  else if pat = g_rightwards_arrow_with_hook then "Emb"
  else if pat = g_math_double_struck_digit_one then "Unit"
  else if pat = g_math_double_struck_digit_zero then "Void"
  else if pat = (g_leftwards_arrow ^ g_rightwards_arrow) orelse pat = g_long_left_right_arrow orelse pat = g_left_right_double_arrow then " <--> "
  else if pat = (g_em_dash ^ g_rightwards_arrow) orelse pat = ("-" ^ g_rightwards_arrow) orelse pat = g_long_rightwards_arrow orelse pat = g_rightwards_double_arrow then " --> "
  else if pat = g_leftwards_double_arrow orelse pat = g_long_leftwards_double_arrow orelse pat = (g_em_dash ^ g_leftwards_arrow_from_bar) orelse pat = (g_leftwards_arrow_from_bar ^ "-") then " <-- "
  else if pat = g_left_right_arrow then " <-> "
  else if pat = g_rightwards_arrow then " -> "
  else if pat = g_leftwards_arrow_from_bar then " <- "
  else if pat = g_multiplication_sign then " * "
  else if pat = g_logical_and then " /\\ "
  else if pat = g_logical_or then " \\/ "
  else if pat = g_up_tack then "F"
  else if pat = g_down_tack then "T"
  else if pat = g_for_all then "forall"
  else if pat = g_there_exists then "exists"
  else if pat = g_element_of then " in "
  else if pat = g_not_an_element_of then " notin "
  else if pat = g_subset_of_or_equal_to then " c= "
  else if pat = g_empty_set then "EmptySet"
  else if pat = g_n_ary_union then "Union"
  else if pat = g_n_ary_intersection then "Inter"
  else if pat = g_union then " u+ "
  else if pat = g_intersection then " n+ "
  else if pat = g_right_tack orelse pat = g_assertion then "|-"
  else if pat = (g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal) then " --- "
  else if pat = g_precedes_above_single_line_equals_sign then " =<= "
  else if pat = g_precedes then " <= "
  else if pat = g_identical_to then " === "
  else if pat = g_not_equal_to then " != "
  else if pat = g_greek_cap_gamma then "Gamma"
  else if pat = g_greek_cap_sigma then "Sigma"
  else if pat = g_greek_cap_pi then "Pi"
  else if pat = g_greek_small_lamda then "fn"
  else if pat = g_greek_small_iota then "iota"
  else if pat = g_greek_small_tau then "tau"
  else if pat = g_greek_small_epsilon then "eps"
  else if pat = g_greek_small_kappa then "kappa"
  else if pat = g_greek_small_omega then "omega"
  else if pat = g_greek_small_rho then "rho"
  else if pat = g_not_sign then "~"
  else pat;

fun word_to_ansii w =
  if w = s_if_dep then "if_dep"
  else if w = s_te then "T_e"
  else if w = st1 then "t_1"
  else if w = st2 then "t_2"
  else if w = s_i_sigma_1 then "ISigma_1"
  else if w = s_sigma_1 then "Sigma_1"
  else w;

val ansii_replacements : (string * string) list = [
  (s_if_dep, "if_dep"),
  (s_te, "T_e"),
  (st1, "t_1"),
  (st2, "t_2"),
  (s_code, "^code"),
  (s_i_sigma_1, "ISigma_1"),
  (s_sigma_1, "Sigma_1"),
  ((g_greek_small_mu ^ "_Variable"), "mu_Variable"),
  ((g_greek_small_mu ^ "_Nat"), "mu_Nat"),
  ((g_greek_small_mu ^ "_A"), "mu_A"),
  ((g_greek_small_mu ^ "_" ^ g_greek_small_rho), "mu_rho"),
  ((g_greek_small_mu ^ "^val_" ^ g_greek_small_rho), "mu_val_rho"),
  (("Val_" ^ g_greek_small_rho), "Val_rho"),
  ((g_there_exists ^ "! "), "exists!"),
  ((g_there_exists ^ "!"), "exists!"),
  (g_proportion, " :: "),
  (g_long_rightwards_double_arrow_from_bar, " ==> "),
  (g_rightwards_arrow_from_bar, " |-> "),
  (g_ring_operator, " o "),
  ((g_em_dash ^ g_rightwards_arrow), " --> "),
  (("-" ^ g_rightwards_arrow), " --> "),
  (g_long_rightwards_arrow, " --> "),
  (g_rightwards_double_arrow, " --> "),
  (g_leftwards_double_arrow, " <-- "),
  (g_long_leftwards_double_arrow, " <-- "),
  ((g_em_dash ^ g_leftwards_arrow_from_bar), " <-- "),
  ((g_leftwards_arrow_from_bar ^ "-"), " <-- "),
  ((g_leftwards_arrow ^ g_rightwards_arrow), " <--> "),
  (g_long_left_right_arrow, " <--> "),
  (g_left_right_double_arrow, " <--> "),
  (g_left_right_arrow, " <-> "),
  (g_rightwards_arrow, " -> "),
  (g_leftwards_arrow_from_bar, " <- "),
  (g_rightwards_arrow_with_hook, "Emb"),
  (g_math_double_struck_digit_one, "Unit"),
  (g_math_double_struck_digit_zero, "Void"),
  (g_math_sans_serif_italic_cap_t, "Tau"),
  (g_math_sans_serif_italic_cap_t, "Tau"),
  (g_math_script_cap_t, "Tau"),
  (g_math_sans_serif_italic_cap_f, "Fau"),
  (g_script_cap_f, "Fau"),
  (g_math_sans_serif_italic_cap_w, "W"),
  (g_math_script_cap_w, "W"),
  (g_math_script_cap_v, "V"),
  (g_math_script_cap_p, "Power"),
  (g_math_bold_small_alpha, "alpha"),
  (g_math_bold_small_beta, "beta"),
  (g_math_bold_small_gamma, "gamma"),
  (g_math_bold_small_delta, "delta"),
  (g_math_bold_small_phi, "phi"),
  (g_math_bold_small_psi, "psi"),
  (g_math_bold_small_chi, "chi"),
  (g_math_left_white_square_bracket, "[| "),
  (g_math_right_white_square_bracket, " |]"),
  (g_left_white_curly_bracket, "{| "),
  (g_right_white_curly_bracket, " |}"),
  (g_z_notation_left_image_bracket, "(|| "),
  (g_z_notation_right_image_bracket, " ||)"),
  (g_math_left_double_angle_bracket, "<< "),
  (g_math_right_double_angle_bracket, " >>"),
  (g_single_left_pointing_angle_quotation_mark, "<| "),
  (g_single_right_pointing_angle_quotation_mark, " |>"),
  (g_math_left_angle_bracket, "<"),
  (g_math_right_angle_bracket, ">"),
  (g_multiplication_sign, " * "),
  (g_logical_and, " /\\ "),
  (g_logical_or, " \\/ "),
  (g_up_tack, "F"),
  (g_down_tack, "T"),
  ((g_for_all ^ " "), "forall"),
  (g_for_all, "forall"),
  ((g_there_exists ^ " "), "exists"),
  (g_there_exists, "exists"),
  ((" " ^ g_element_of ^ " "), " in "),
  ((" " ^ g_element_of), " in "),
  ((g_element_of ^ " "), " in "),
  (g_element_of, " in "),
  ((" " ^ g_not_an_element_of ^ " "), " notin "),
  ((" " ^ g_not_an_element_of), " notin "),
  ((g_not_an_element_of ^ " "), " notin "),
  (g_not_an_element_of, " notin "),
  (g_subset_of_or_equal_to, " c= "),
  (g_empty_set, "EmptySet"),
  (g_n_ary_union, "Union"),
  (g_n_ary_intersection, "Inter"),
  (g_union, " u+ "),
  (g_intersection, " n+ "),
  (g_right_tack, "|-"),
  (g_assertion, "|-"),
  ((" " ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ " "), " --- "),
  ((g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal), "---"),
  (g_precedes_above_single_line_equals_sign, " =<= "),
  (g_precedes, " < "),
  (g_identical_to, " === "),
  (g_not_equal_to, " != "),
  (g_greek_cap_gamma, "Gamma"),
  ((g_greek_cap_sigma ^ " "), "Sigma"),
  (g_greek_cap_sigma, "Sigma"),
  ((g_greek_cap_pi ^ " "), "Pi"),
  (g_greek_cap_pi, "Pi"),
  ((g_greek_small_lamda ^ " "), "fn"),
  (g_greek_small_lamda, "fn"),
  ((g_greek_small_iota ^ " "), "iota"),
  (g_greek_small_iota, "iota"),
  ((g_greek_small_tau ^ " "), "tau"),
  (g_greek_small_tau, "tau"),
  ((g_greek_small_epsilon ^ " "), "eps"),
  (g_greek_small_epsilon, "eps"),
  ((g_greek_small_kappa ^ " "), "kappa"),
  (g_greek_small_kappa, "kappa"),
  (g_greek_small_omega, "omega"),
  (g_greek_small_rho, "rho"),
  (g_not_sign, "~")
];

fun collapse_double_spaces s =
  if String.isSubstring "  " s then
    collapse_double_spaces (str_replace "  " " " s)
  else s;

fun unicode_str_to_ansii s =
  let
    val replaced = List.foldl (fn ((pat, rep), acc) => str_replace pat rep acc) s ansii_replacements
  in
    collapse_double_spaces replaced
  end;

(* Algorithmically linkify all symbols and types inside ANSI-HTML formula strings as ASCII tokens *)
fun linkify_ansii_html_base base_href s =
  let
    val len = String.size s
    val plain = strip_html_tags s
    fun find_char ch j =
      if j >= len then len
      else if String.sub(s, j) = ch then j + 1
      else find_char ch (j + 1)

    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end

    fun wrap_link "" _ txt = html_escape txt
      | wrap_link href title txt =
      htAA [htAttr "href" (resolve_sym_href base_href href), htAttr "class" "sym-link", htAttr "title" (str_replace ">" "&gt;" (str_replace "\"" "&quot;" title))] (html_escape txt)

    fun update_span_stack tag stack =
      if String.isPrefix "<span" tag then
        tag :: stack
      else if String.isPrefix "</span" tag then
        (case stack of _ :: r => r | [] => [])
      else stack

    fun loop i bstack sstack span_stack in_binder_head acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let
              val next_i = find_char #">" (i + 1)
              val tag = String.substring(s, i, next_i - i)
              val span_stack' = update_span_stack tag span_stack
            in
              loop next_i bstack sstack span_stack' in_binder_head (tag :: acc)
            end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i bstack sstack span_stack in_binder_head (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, title, _, _, _) = brace_kind_meta bkind
              val is_compr = (case bkind of BraceComprehension => true | _ => false)
            in
              loop (i + 1) (bkind :: bstack) sstack span_stack is_compr (wrap_link href title "{" :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack span_stack false (wrap_link href title "}" :: acc)
            end
          else if c = #"|" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/antiquotation.html" "Right antiquotation bracket (Constructor: EAnti)" " |]" :: acc)
          else if c = #"|" then
            let
              val (href, title) =
                case bstack of
                    BraceComprehension :: _ =>
                      ("symbols/class-comprehension.html",
                       "Class comprehension separator | in { x | phi } (AST constructor: CpKappa, binder)")
                  | _ =>
                      ("symbols/card-op.html",
                       "Cardinality / equinumerosity |C| (AST constructor: CpSymbol Cardinality, functional symbol)")
            in
              loop (i + 1) bstack sstack span_stack false (wrap_link href title "|" :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"|" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/antiquotation.html" "Left antiquotation bracket (Constructor: EAnti)" "[| " :: acc)
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/empty-list-const.html" "Empty hypothesis context []" "[]" :: acc)
          else if c = #"[" then
            let
              val in_blue = List.exists (fn tag => String.isSubstring "blue" tag) span_stack
              val is_img = check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, open_title, _, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) span_stack false (wrap_link href open_title "[" :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, close_title, _) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack span_stack false (wrap_link href close_title "]" :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, title, _) =>
                         let
                           val final_title =
                             if is_variable_href href then
                               compute_var_tooltip plain span_stack in_binder_head hw
                             else title
                         in
                           loop (i + hlen) bstack sstack span_stack false (wrap_link href final_title (word_to_ansii hw) :: acc)
                         end
                     | NONE => loop (i + hlen) bstack sstack span_stack false (html_escape (word_to_ansii hw) :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                    val next_binder_head = (word = "let")
                    fun skip_sp j =
                      if j < len andalso String.sub(s, j) = #" " then skip_sp (j + 1)
                      else j
                    val next_i' =
                      if is_binder_operator_pat word then skip_sp next_i
                      else next_i
                  in
                    case lookup_word_symbol word of
                        SOME (href, title, _) =>
                          let
                            val final_title =
                              if is_variable_href href then
                                compute_var_tooltip plain span_stack in_binder_head word
                              else title
                          in
                            loop next_i' bstack sstack span_stack next_binder_head (wrap_link href final_title (word_to_ansii word) :: acc)
                          end
                      | NONE => loop next_i' bstack sstack span_stack next_binder_head (html_escape (word_to_ansii word) :: acc)
                  end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  let
                    val final_title =
                      if is_variable_href href then
                        compute_var_tooltip plain span_stack in_binder_head pat
                      else title
                    val next_binder_head =
                      if is_binder_operator_pat pat then true
                      else if pat = "(" andalso in_binder_head then true
                      else false
                    fun skip_sp j =
                      if j < len andalso String.sub(s, j) = #" " then skip_sp (j + 1)
                      else j
                    val (rep_txt, next_i) =
                      if pat = g_element_of orelse pat = g_not_an_element_of then
                        let
                          val op_word = if pat = g_element_of then "in" else "notin"
                          val skip_next = (i + plen < len andalso String.sub(s, i + plen) = #" ")
                          val next_idx = if skip_next then i + plen + 1 else i + plen
                        in
                          (" " ^ op_word ^ " ", next_idx)
                        end
                      else if is_ansii_binary_infix_op pat then
                        let
                          val op_word = trim_spaces (unicode_op_to_ansii pat)
                          val skip_next = (i + plen < len andalso String.sub(s, i + plen) = #" ")
                          val next_idx = if skip_next then i + plen + 1 else i + plen
                        in
                          (" " ^ op_word ^ " ", next_idx)
                        end
                      else if is_binder_operator_pat pat then
                        let
                          val next_idx = skip_sp (i + plen)
                        in
                          (unicode_op_to_ansii pat, next_idx)
                        end
                      else
                        (unicode_op_to_ansii pat, i + plen)
                    val acc' =
                      if pat = g_element_of orelse pat = g_not_an_element_of orelse is_ansii_binary_infix_op pat then
                        case acc of
                            " " :: rest => rest
                          | _ => acc
                      else acc
                  in
                    loop next_i bstack sstack span_stack next_binder_head (wrap_link href final_title rep_txt :: acc')
                  end
              | NONE =>
                  let
                    val keep_binder = (c = #" ") andalso in_binder_head
                  in
                    loop (i + 1) bstack sstack span_stack keep_binder (String.str c :: acc)
                  end
        end
  in
    loop 0 [] [] [] false []
  end;

val linkify_ansii_html = linkify_ansii_html_base "";

(* Algorithmically convert plain formula string into MathJax LaTeX with \href links *)
val utf8_non_link_latex : (string * string) list = [];

fun match_non_link_latex _ _ [] = NONE
  | match_non_link_latex s i ((pat, ltx) :: rest) =
      let
        val plen = String.size pat
        val slen = String.size s
      in
        if i + plen <= slen andalso String.substring(s, i, plen) = pat then
          SOME (plen, ltx)
        else
          match_non_link_latex s i rest
      end;

fun to_latex_linked_base base_href raw_s =
  let
    val s = raw_s
    val len = String.size s
    fun match_prefix pref i =
      let val plen = String.size pref
      in i + plen <= len andalso String.substring(s, i, plen) = pref end
    val latex_color_codes = [
      ((g_esc ^ "[1;30m"), "#94a3b8"),
      ((g_esc ^ "[1;31m"), "#f87171"),
      ((g_esc ^ "[1;32m"), "#4ade80"),
      ((g_esc ^ "[1;33m"), "#fbbf24"),
      ((g_esc ^ "[1;34m"), "#60a5fa"),
      ((g_esc ^ "[1;35m"), "#e879f9"),
      ((g_esc ^ "[1;36m"), "#22d3ee"),
      ((g_esc ^ "[1;37m"), "#ffffff"),
      ((g_esc ^ "[0;30m"), "#94a3b8"),
      ((g_esc ^ "[0;31m"), "#fca5a5"),
      ((g_esc ^ "[0;32m"), "#86efac"),
      ((g_esc ^ "[0;33m"), "#fde047"),
      ((g_esc ^ "[0;34m"), "#93c5fd"),
      ((g_esc ^ "[0;35m"), "#f0abfc"),
      ((g_esc ^ "[0;36m"), "#67e8f9"),
      ((g_esc ^ "[0;37m"), "#f8fafc"),
      ((g_esc ^ "[0;90m"), "#94a3b8"),
      ((g_esc ^ "[0;91m"), "#fca5a5"),
      ((g_esc ^ "[0;92m"), "#86efac"),
      ((g_esc ^ "[0;93m"), "#fef08a"),
      ((g_esc ^ "[0;94m"), "#93c5fd"),
      ((g_esc ^ "[0;95m"), "#f0abfc"),
      ((g_esc ^ "[0;96m"), "#a5f3fc"),
      ((g_esc ^ "[0;97m"), "#f8fafc"),
      ((g_esc ^ "[1;90m"), "#94a3b8"),
      ((g_esc ^ "[1;91m"), "#f87171"),
      ((g_esc ^ "[1;92m"), "#4ade80"),
      ((g_esc ^ "[1;93m"), "#fbbf24"),
      ((g_esc ^ "[1;94m"), "#60a5fa"),
      ((g_esc ^ "[1;95m"), "#e879f9"),
      ((g_esc ^ "[1;96m"), "#22d3ee"),
      ((g_esc ^ "[1;97m"), "#ffffff")
    ]
    fun find_color_code i [] = NONE
      | find_color_code i ((code, hex) :: rest) =
          if match_prefix code i then SOME (String.size code, hex)
          else find_color_code i rest
    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)
    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end
    fun wrap_href _ "" ltx = ltx
      | wrap_href _ href ltx =
      let val url = resolve_sym_href base_href href
      in
        "\\href{" ^ url ^ "}{" ^ ltx ^ "} "
      end
    fun wrap_plain _ ltx = ltx
    fun loop i bstack sstack cur_color acc =
      if i >= len then String.concat (List.rev acc)
      else if match_prefix (g_esc ^ "[0m") i then
        loop (i + 4) bstack sstack NONE acc
      else if String.sub(s, i) = c_esc then
        (case find_color_code i latex_color_codes of
             SOME (clen, hex) => loop (i + clen) bstack sstack (SOME hex) acc
           | NONE => loop (skip_esc (i + 1)) bstack sstack cur_color acc)
      else if String.sub(s, i) = #"\r" then
        loop (i + 1) bstack sstack cur_color acc
      else
        let val c = String.sub(s, i)
        in
          if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, _, open_ltx, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) (bkind :: bstack) sstack cur_color (wrap_href cur_color href open_ltx :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, _, _, _, close_ltx) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack cur_color (wrap_href cur_color href close_ltx :: acc)
            end
          else if c = #"|" then
            let
              val (href, bar_ltx) =
                case bstack of
                    BraceComprehension :: _ => ("symbols/class-comprehension.html", " \\mid ")
                  | _ => ("symbols/card-op.html", " \\mid ")
            in
              loop (i + 1) bstack sstack cur_color (wrap_href cur_color href bar_ltx :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack cur_color (wrap_href cur_color "symbols/empty-list-const.html" "[\\,]" :: acc)
          else if c = #"[" then
            let
              val in_blue = case cur_color of SOME "#60a5fa" => true | SOME "#93c5fd" => true | _ => false
              val is_img = if in_blue then false else check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, _, open_ltx, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) cur_color (wrap_href cur_color href open_ltx :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, _, close_ltx) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack cur_color (wrap_href cur_color href close_ltx :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, _, ltx) => loop (i + hlen) bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                     | NONE => loop (i + hlen) bstack sstack cur_color (wrap_plain cur_color hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                  in
                    case lookup_word_symbol word of
                        SOME (href, _, ltx) => loop next_i bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                      | NONE =>
                          let val escaped_word = str_replace "_" "\\_" word
                          in loop next_i bstack sstack cur_color (wrap_plain cur_color escaped_word :: acc) end
                  end
          else
            case match_non_link_latex s i utf8_non_link_latex of
                SOME (plen, ltx) => loop (i + plen) bstack sstack cur_color (wrap_plain cur_color ltx :: acc)
              | NONE =>
                  case match_prefix_list s i utf8_operators of
                      SOME (plen, _, href, _, ltx) =>
                        loop (i + plen) bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                    | NONE =>
                        let
                          val ltx_char =
                            case c of
                                #"{" => wrap_plain cur_color "\\{"
                              | #"}" => wrap_plain cur_color "\\}"
                              | #"_" => wrap_plain cur_color "\\_"
                              | #"|" => wrap_plain cur_color " \\mid "
                              | #"&" => wrap_plain cur_color "\\&"
                              | #"%" => wrap_plain cur_color "\\%"
                              | #"#" => wrap_plain cur_color "\\#"
                              | #" " => "~"
                              | #"\n" => "\n"
                              | #"\t" => "\t"
                              | _    => wrap_plain cur_color (String.str c)
                        in
                          loop (i + 1) bstack sstack cur_color (ltx_char :: acc)
                        end
        end
  in
    loop 0 [] [] NONE []
  end;

val to_latex_linked = to_latex_linked_base "";
