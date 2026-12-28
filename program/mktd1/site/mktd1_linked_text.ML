(**
  program/mktd1/site/mktd1_linked_text.ML
  Coloured terminal text as HTML, the address of a symbol page, and the ASCII form of a sign. The links in formulas and in
  formation rules come from the syntax trees (mktd1_tree_printer.ML).
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.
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

fun resolve_sym_href base_href href =
  if String.isPrefix "#" href then base_href ^ href
  else
    let val rel_root = if String.isPrefix "../" base_href then "../" else ""
    in rel_root ^ href end;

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
  else if pat = g_math_double_struck_digit_one then "True"
  else if pat = g_math_double_struck_digit_zero then "False"
  else if pat = (g_leftwards_arrow ^ g_rightwards_arrow) orelse pat = g_long_left_right_arrow orelse pat = g_left_right_double_arrow then " <--> "
  else if pat = (g_em_dash ^ g_rightwards_arrow) orelse pat = ("-" ^ g_rightwards_arrow) orelse pat = g_long_rightwards_arrow orelse pat = g_rightwards_double_arrow then " --> "
  else if pat = g_leftwards_double_arrow orelse pat = g_long_leftwards_double_arrow orelse pat = (g_em_dash ^ g_leftwards_arrow_from_bar) orelse pat = (g_leftwards_arrow_from_bar ^ "-") then " <-- "
  else if pat = g_left_right_arrow then " <-> "
  else if pat = g_rightwards_arrow then " -> "
  else if pat = g_leftwards_arrow_from_bar then " <- "
  else if pat = g_multiplication_sign then " * "
  else if pat = g_logical_and then " /\\ "
  else if pat = g_logical_or then " \\/ "
  else if pat = g_n_ary_logical_and then "/\\"
  else if pat = g_n_ary_logical_or then "\\/"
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
  (g_math_double_struck_digit_one, "True"),
  (g_math_double_struck_digit_zero, "False"),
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
  (g_n_ary_logical_and, "/\\"),
  (g_n_ary_logical_or, "\\/"),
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
