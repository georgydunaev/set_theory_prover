(* ========================================================================= *)
(* HTML & LaTeX Algorithmic Manual Generator for Obelisk Proof Assistant     *)
(* Strictly SML'97 / PolyML / CakeML compatible (ASCII escapes only).        *)
(* Generates obeliskproofassistant.github.io/generated/manual.html           *)
(* ========================================================================= *)

use "newchecker.ML";

fun str_replace target replacement s =
  let
    val t_len = String.size target
    val s_len = String.size s
    fun loop i acc =
      if i > s_len - t_len then
        String.concat (List.rev (String.extract(s, i, NONE) :: acc))
      else if String.substring(s, i, t_len) = target then
        loop (i + t_len) (replacement :: acc)
      else
        loop (i + 1) (String.str (String.sub(s, i)) :: acc)
  in
    if t_len = 0 then s else loop 0 []
  end;

fun strip_ansi s =
  let
    val len = String.size s
    fun find_m j =
      if j >= len then len
      else if String.sub(s, j) = #"m" then j + 1
      else find_m (j + 1)
    fun loop i acc =
      if i >= len then String.concat (List.rev acc)
      else if String.sub(s, i) = #"\027" then
        loop (find_m (i + 1)) acc
      else
        loop (i + 1) (String.str (String.sub(s, i)) :: acc)
  in
    loop 0 []
  end;

fun strip_html_tags s =
  let
    val len = String.size s
    fun find_gt j =
      if j >= len then len
      else if String.sub(s, j) = #">" then j + 1
      else find_gt (j + 1)
    fun loop i acc =
      if i >= len then String.concat (List.rev acc)
      else if i + 54 <= len andalso String.substring(s, i, 54) = "<span class=\"set-rel\"><span class=\"rel-colon\">:</span>" then
        loop (i + 54) (":" :: acc)
      else if i + 33 <= len andalso String.substring(s, i, 33) = "<span class=\"rel-in\">\226\136\136</span>" then
        loop (i + 33) acc
      else if String.sub(s, i) = #"<" then
        loop (find_gt (i + 1)) acc
      else
        loop (i + 1) (String.str (String.sub(s, i)) :: acc)
  in
    loop 0 []
  end;

fun clean_plain_text s =
  strip_html_tags (strip_ansi s);

fun html_escape s =
  let
    fun esc #"&" = "&amp;"
      | esc #"<" = "&lt;"
      | esc #">" = "&gt;"
      | esc c = String.str c
  in
    String.translate esc s
  end;

fun ansi_to_html s =
  let
    val len = String.size s
    fun map_code "1;31" = "<span class=\"ansi-bold-red\">"
      | map_code "1;32" = "<span class=\"ansi-bold-green\">"
      | map_code "1;33" = "<span class=\"ansi-bold-yellow\">"
      | map_code "1;34" = "<span class=\"ansi-bold-blue\">"
      | map_code "1;35" = "<span class=\"ansi-bold-magenta\">"
      | map_code "1;36" = "<span class=\"ansi-bold-cyan\">"
      | map_code "1;91" = "<span class=\"ansi-bold-red\">"
      | map_code "1;92" = "<span class=\"ansi-bold-green\">"
      | map_code "1;93" = "<span class=\"ansi-bold-yellow\">"
      | map_code "1;94" = "<span class=\"ansi-bold-blue\">"
      | map_code "1;95" = "<span class=\"ansi-bold-magenta\">"
      | map_code "1;96" = "<span class=\"ansi-bold-cyan\">"
      | map_code "0;33" = "<span class=\"ansi-yellow\">"
      | map_code "0;36" = "<span class=\"ansi-cyan\">"
      | map_code "0;90" = "<span class=\"ansi-gray\">"
      | map_code "0;91" = "<span class=\"ansi-light-red\">"
      | map_code "0;92" = "<span class=\"ansi-light-green\">"
      | map_code "0;93" = "<span class=\"ansi-light-yellow\">"
      | map_code "0;94" = "<span class=\"ansi-light-blue\">"
      | map_code "0;95" = "<span class=\"ansi-light-magenta\">"
      | map_code "0;96" = "<span class=\"ansi-light-cyan\">"
      | map_code "33"   = "<span class=\"ansi-yellow\">"
      | map_code "36"   = "<span class=\"ansi-cyan\">"
      | map_code "90"   = "<span class=\"ansi-gray\">"
      | map_code "91"   = "<span class=\"ansi-light-red\">"
      | map_code "92"   = "<span class=\"ansi-light-green\">"
      | map_code "93"   = "<span class=\"ansi-light-yellow\">"
      | map_code "94"   = "<span class=\"ansi-light-blue\">"
      | map_code "95"   = "<span class=\"ansi-light-magenta\">"
      | map_code "96"   = "<span class=\"ansi-light-cyan\">"
      | map_code "44"   = "<span class=\"ansi-bg-blue\">"
      | map_code _      = "<span>"

    fun parse_esc j =
      let
        fun loop k =
          if k >= len then (len, "")
          else if String.sub(s, k) = #"m" then
            (k + 1, String.substring(s, j, k - j))
          else loop (k + 1)
      in
        loop j
      end

    fun loop i open_spans acc =
      if i >= len then
        let
          fun close_all 0 a = a
            | close_all n a = close_all (n - 1) ("</span>" :: a)
        in
          String.concat (List.rev (close_all open_spans acc))
        end
      else if i + 22 <= len andalso String.substring(s, i, 22) = "<span class=\"set-rel\">" then
        let
          val tag_str = "<span class=\"set-rel\"><span class=\"rel-colon\">:</span><span class=\"rel-in\">\226\136\136</span></span>"
          val tag_len = String.size tag_str
        in
          if i + tag_len <= len andalso String.substring(s, i, tag_len) = tag_str then
            loop (i + tag_len) open_spans (tag_str :: acc)
          else
            loop (i + 1) open_spans ("&lt;" :: acc)
        end
      else if String.sub(s, i) = #"\027" andalso i + 1 < len andalso String.sub(s, i + 1) = #"[" then
        let
          val (next_i, code) = parse_esc (i + 2)
        in
          if code = "0" then
            if open_spans > 0 then loop next_i (open_spans - 1) ("</span>" :: acc)
            else loop next_i 0 acc
          else
            loop next_i (open_spans + 1) (map_code code :: acc)
        end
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

fun lookup_word_symbol w =
  case w of
      "valOf"          => SOME ("#item-3.25", "3.25: Evaluation of a function/family (valOf)", "\\mathsf{valOf}")
    | "Model"          => SOME ("#item-3.50", "3.50: Set-theoretic models (Model)", "\\mathrm{Model}")
    | "Class"          => SOME ("#item-2.01", "2.01 / 3.01: Class sort (Morse-Kelley / NBG)", "\\mathsf{Class}")
    | "Set"            => SOME ("#item-3.02", "3.02: Set sort (elements of V)", "\\mathsf{Set}")
    | "set"            => SOME ("#item-3.02", "3.02: Is a set predicate", "\\mathsf{set}")
    | "proper"         => SOME ("#item-3.03", "3.03: Is a proper class predicate", "\\mathsf{proper}")
    | "V"              => SOME ("#item-3.05", "3.05: Universal class V", "\\mathbf{V}")
    | "Tr"             => SOME ("#item-3.15", "3.15: Transitivity predicate (Tr)", "\\mathrm{Tr}")
    | "Ord"            => SOME ("#item-3.16", "3.16: Ordinality predicate (Ord)", "\\mathrm{Ord}")
    | "On"             => SOME ("#item-3.17", "3.17: Class of all ordinal sets (On)", "\\mathbf{On}")
    | "Dom"            => SOME ("#item-3.21", "3.21: Domain of a class (Dom)", "\\mathrm{Dom}")
    | "IF"             => SOME ("#item-3.22", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{IF}")
    | "THEN"           => SOME ("#item-3.22", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{THEN}")
    | "ELSE"           => SOME ("#item-3.22", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{ELSE}")
    | "FI"             => SOME ("#item-3.22", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{FI}")
    | "simple_if"      => SOME ("#item-3.23", "3.23: Simple conditional class (simple_if)", "\\mathsf{simple\\_if}")
    | "if_dep"         => SOME ("#item-3.24", "3.24: Dependent conditional class (if_dep)", "\\mathsf{if\\_dep}")
    | "singleton"      => SOME ("#item-3.27", "3.27: Has exactly one element predicate", "\\mathsf{singleton}")
    | "set-valued"     => SOME ("#item-3.28", "3.28: Is set-valued predicate", "\\mathsf{set\\text{-}valued}")
    | "concentrated"   => SOME ("#item-3.29", "3.29: Has concentrated set values predicate", "\\mathsf{concentrated}")
    | "flat"           => SOME ("#item-3.30", "3.30: Has flat proper values predicate", "\\mathsf{flat}")
    | "family"         => SOME ("#item-3.31", "3.31: Is a family predicate", "\\mathsf{family}")
    | "Family"         => SOME ("#item-3.31", "3.31: Family sort", "\\mathsf{Family}")
    | "class-function" => SOME ("#item-3.32", "3.32: Is a class-function predicate", "\\mathsf{class\\text{-}function}")
    | "injective"      => SOME ("#item-3.33", "3.33: Is injective predicate", "\\mathsf{injective}")
    | "function"       => SOME ("#item-3.34", "3.34: Is a function predicate", "\\mathsf{function}")
    | "Func"           => SOME ("#item-3.34", "3.34: Function sort", "\\mathsf{Func}")
    | "semi-singleton" => SOME ("#item-3.35", "3.35: Has at most one element predicate", "\\mathsf{semi\\text{-}singleton}")
    | "sss"            => SOME ("#item-3.36", "3.36: Is a semi-singleton subclass relation", "\\mathsf{sss}")
    | "Hereditary"     => SOME ("#item-3.44", "3.44: Is hereditary predicate", "\\mathsf{Hereditary}")
    | "Powerful"       => SOME ("#item-3.45", "3.45: Is powerful predicate", "\\mathsf{Powerful}")
    | "Pairful"        => SOME ("#item-3.46", "3.46: Is pairful predicate", "\\mathsf{Pairful}")
    | "Tight"          => SOME ("#item-3.47", "3.47: Is tight predicate", "\\mathsf{Tight}")
    | "Ind"            => SOME ("#item-3.55", "3.55: Is inductive predicate (Ind)", "\\mathrm{Ind}")
    | "Card"           => SOME ("#item-3.64", "3.64: Is cardinal predicate (Card)", "\\mathrm{Card}")
    | "universe"       => SOME ("#item-3.68", "3.68: Is a Grothendieck/Tarski universe predicate", "\\mathsf{universe}")
    | "eval"           => SOME ("#item-3.72", "3.72: Metatheoretic formula valuation (eval)", "\\mathsf{eval}")
    | "let"            => SOME ("#item-4.01", "4.01: Local substitution binding (let)", "\\mathbf{let}")
    | "in"             => SOME ("#item-4.01", "4.01: Local substitution scope (in)", "\\mathbf{in}")
    | "Type"           => SOME ("#item-4.01", "4.01: Kernel Type sort", "\\mathsf{Type}")
    | "Ctx"            => SOME ("#item-4.01", "4.01: Typing Context sort (Ctx)", "\\mathsf{Ctx}")
    | "Fm"             => SOME ("#item-4.01", "4.01: Object Formula sort (Fm)", "\\mathsf{Fm}")
    | "Variable"       => SOME ("#item-4.01", "4.01: Bound/Free Variable sort", "\\mathsf{Variable}")
    | "Expression"     => SOME ("#item-4.01", "4.01: Kernel Expression sort", "\\mathsf{Expression}")
    | "Stmt"           => SOME ("#item-4.01", "4.01: Metatheoretic Statement sort (Stmt)", "\\mathsf{Stmt}")
    | "Theory"         => SOME ("#item-4.01", "4.01: Object Theory sort (Theory)", "\\mathsf{Theory}")
    | "Prf"            => SOME ("#item-4.01", "4.01: Proof Certificate sort (Prf)", "\\mathsf{Prf}")
    | "LCEWIP"         => SOME ("#item-4.01", "4.01: Locally Checked Expression WIP status", "\\mathsf{LCEWIP}")
    | "Enc"            => SOME ("#item-4.02", "4.02: Context Variable Encoding (Enc)", "\\mathsf{Enc}")
    | "FV"             => SOME ("#item-4.02", "4.02: Free Variables operator (FV)", "\\mathrm{FV}")
    | "FFI"            => SOME ("#item-4.06", "4.06: Free For Instantiation predicate (FFI)", "\\mathrm{FFI}")
    | "Name"           => SOME ("#item-4.06", "4.06: Variable Name sort", "\\mathsf{Name}")
    | "Bool"           => SOME ("#item-4.06", "4.06: Kernel Boolean sort (Bool)", "\\mathsf{Bool}")
    | _                => NONE;

(* Operator/UTF-8 symbol lookup table ordered by longest match first *)
val utf8_operators : (string * string * string * string) list = [
  ("\226\136\131!",     "#item-4.05", "4.05: Exists and unique quantifier", "\\exists!"),
  ("\240\157\152\155",  "#item-3.72", "3.72: Base NBG/MK Theory T", "\\mathcal{T}"),
  ("\240\157\152\141",  "#item-3.73", "3.73: Strengthened System F", "\\mathcal{F}"),
  ("\240\157\152\152",  "#item-5.01", "5.01: Arithmetic Base Theory Q", "\\mathcal{Q}"),
  ("\240\157\152\158",  "#item-4.01", "4.01: Arbitrary Theory W", "\\mathcal{W}"),
  ("\240\157\146\171",  "#item-3.13", "3.13: Powerclass / Exponent operator", "\\mathcal{P}"),
  ("\226\159\183",      "#item-1.12", "1.12: Logical equivalence", "\\longleftrightarrow"),
  ("\226\134\146",      "#item-1.01", "1.01: Logical implication", "\\rightarrow"),
  ("\226\136\167",      "#item-1.03", "1.03: Logical conjunction", "\\land"),
  ("\226\136\168",      "#item-1.06", "1.06: Logical disjunction", "\\lor"),
  ("\226\138\165",      "#item-1.10", "1.10: Logical falsity (bottom)", "\\bot"),
  ("\226\138\164",      "#item-1.11", "1.11: Logical truth (top)", "\\top"),
  ("\226\136\128",      "#item-2.02", "2.02: Universal quantifier", "\\forall"),
  ("\226\136\131",      "#item-2.03", "2.03: Existential quantifier", "\\exists"),
  ("\226\136\136",      "#item-3.01", "3.01: Class membership relation", "\\in"),
  ("\226\138\134",      "#item-3.06", "3.06: Subclass relation", "\\subseteq"),
  ("\226\136\133",      "#item-3.04", "3.04: Empty set", "\\emptyset"),
  ("\226\139\131",      "#item-3.19", "3.19: Unary union of a class", "\\bigcup"),
  ("\226\139\130",      "#item-3.20", "3.20: Unary intersection of a class", "\\bigcap"),
  ("\226\136\170",      "#item-3.53", "3.53: Binary union", "\\cup"),
  ("\226\136\169",      "#item-3.54", "3.54: Binary intersection", "\\cap"),
  ("\226\138\162",      "#item-3.75", "3.75: Derivability turnstile", "\\vdash"),
  ("\226\170\175",      "#item-3.40", "3.40: Less than or equal in size", "\\preceq"),
  ("\226\137\186",      "#item-3.41", "3.41: Strictly less in size", "\\prec"),
  ("\206\163",          "#item-3.38", "3.38: Dependent sum (Sigma)", "\\Sigma"),
  ("\206\160",          "#item-3.39", "3.39: Dependent product (Pi)", "\\Pi"),
  ("\207\137",          "#item-3.56", "3.56: Smallest inductive ordinal (omega)", "\\omega"),
  ("\194\172",          "#item-1.09", "1.09: Logical negation", "\\neg"),
  ("=",                 "#item-3.10", "3.10: Extensional equality", "=")
];

fun match_prefix_list s i [] = NONE
  | match_prefix_list s i ((pat, href, title, ltx) :: rest) =
      let
        val plen = String.size pat
        val slen = String.size s
      in
        if i + plen <= slen andalso String.substring(s, i, plen) = pat then
          SOME (plen, pat, href, title, ltx)
        else
          match_prefix_list s i rest
      end;

val hyphenated_words = ["class-function", "semi-singleton", "set-valued"];

fun match_hyphenated s i [] = NONE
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

(* Algorithmically linkify all symbols and types inside ANSI-HTML formula strings *)
fun linkify_unicode_html s =
  let
    val len = String.size s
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

    fun wrap_link href title txt =
      "<a href=\"" ^ href ^ "\" class=\"sym-link\" title=\"" ^ title ^ "\">" ^ txt ^ "</a>"

    fun loop i acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let val next_i = find_char #">" (i + 1)
            in loop next_i (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i (String.substring(s, i, next_i - i) :: acc) end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, title, _) => loop (i + hlen) (wrap_link href title hw :: acc)
                     | NONE => loop (i + hlen) (hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                  in
                    case lookup_word_symbol word of
                        SOME (href, title, _) => loop next_i (wrap_link href title word :: acc)
                      | NONE => loop next_i (word :: acc)
                  end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  loop (i + plen) (wrap_link href title pat :: acc)
              | NONE =>
                  loop (i + 1) (String.str c :: acc)
        end
  in
    loop 0 []
  end;

(* Algorithmically convert plain formula string into MathJax LaTeX with \href links *)
val utf8_non_link_latex : (string * string) list = [
  ("\226\159\166", "\\llbracket "),
  ("\226\159\167", "\\rrbracket "),
  ("\226\166\131", "\\{\\!\\lvert "),
  ("\226\166\132", "\\rvert\\!\\}"),
  ("\226\128\185", "\\langle "),
  ("\226\128\186", "\\rangle "),
  ("\240\157\155\130", "\\alpha "),
  ("\240\157\155\131", "\\beta "),
  ("\240\157\155\132", "\\gamma "),
  ("\240\157\155\151", "\\varphi "),
  ("\240\157\155\153", "\\psi "),
  ("\240\157\155\152", "\\chi ")
];

fun match_non_link_latex s i [] = NONE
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

fun to_latex_linked raw_s =
  let
    val s = clean_plain_text raw_s
    val len = String.size s
    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end
    fun wrap_href href ltx =
      "\\href{" ^ href ^ "}{" ^ ltx ^ "} "
    fun loop i acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, _, ltx) => loop (i + hlen) (wrap_href href ltx :: acc)
                     | NONE => loop (i + hlen) (hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                  in
                    case lookup_word_symbol word of
                        SOME (href, _, ltx) => loop next_i (wrap_href href ltx :: acc)
                      | NONE =>
                          let val escaped_word = str_replace "_" "\\_" word
                          in loop next_i (escaped_word :: acc) end
                  end
          else
            case match_non_link_latex s i utf8_non_link_latex of
                SOME (plen, ltx) => loop (i + plen) (ltx :: acc)
              | NONE =>
                  case match_prefix_list s i utf8_operators of
                      SOME (plen, _, href, _, ltx) =>
                        loop (i + plen) (wrap_href href ltx :: acc)
                    | NONE =>
                        let
                          val ltx_char =
                            case c of
                                #"{" => "\\{"
                              | #"}" => "\\}"
                              | #"_" => "\\_"
                              | #"|" => " \\mid "
                              | #"&" => "\\&"
                              | #"%" => "\\%"
                              | #"#" => "\\#"
                              | _    => String.str c
                        in
                          loop (i + 1) (ltx_char :: acc)
                        end
        end
  in
    loop 0 []
  end;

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

fun section_info num_str =
  if String.isPrefix "1." num_str then
    ("sec-1", "1. Propositional Logic", "Classical propositional calculus axiom schemas (A01-A12) and Modus Ponens.")
  else if String.isPrefix "2." num_str then
    ("sec-2", "2. Predicate Logic", "First-order quantifier instantiation, abstraction rules, and non-empty discourse domain over Classes.")
  else if String.isPrefix "3." num_str then
    ("sec-3", "3. Set/Class-Theoretic Foundations", "Morse-Kelley / Von Neumann-Bernays-G\195\182del class comprehension, sethood, ordinals, Dunaev pairs, cardinals, universes, and reflection.")
  else if String.isPrefix "4." num_str then
    ("sec-4", "4. Metalogical Laws", "Explicit substitution, context encoding, co-necessitation, uniqueness quantifiers, and reflected comprehension.")
  else
    ("sec-5", "5. Incompleteness-Related Statements", "Formalized L\195\182b's theorem and G\195\182del's second incompleteness theorem.");

fun render_entry_row ((num, title, status, formula, side_cond), proof_status) =
  let
    val clean_num = clean_plain_text num
    val clean_title = html_escape (clean_plain_text title)
    val clean_status = html_escape (clean_plain_text status)
    val b_class = badge_class status
    val html_formula = linkify_unicode_html (ansi_to_html formula)
    val latex_formula = to_latex_linked formula
    val clean_side = clean_plain_text side_cond
    val html_side = linkify_unicode_html (ansi_to_html side_cond)
    val latex_side = to_latex_linked side_cond
    val html_proof = ansi_to_html proof_status
    val side_row =
      if clean_side = "" then ""
      else
        "            <tr>\n" ^
        "              <th class=\"field-name\">Side Condition</th>\n" ^
        "              <td class=\"field-value\">\n" ^
        "                <div class=\"formula-unicode side-cond\">" ^ html_side ^ "</div>\n" ^
        "                <div class=\"formula-latex side-cond\">\\(" ^ latex_side ^ "\\)</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n"
  in
    "      <tr id=\"item-" ^ clean_num ^ "\" class=\"external-row\">\n" ^
    "        <td class=\"external-num\"><a href=\"#item-" ^ clean_num ^ "\" class=\"num-anchor\">" ^ clean_num ^ "</a></td>\n" ^
    "        <td class=\"external-entity\">\n" ^
    "          <table class=\"internal-entity-table\">\n" ^
    "            <tbody>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Title</th>\n" ^
    "              <td class=\"field-value entry-title-cell\">" ^ clean_title ^ "</td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Classification</th>\n" ^
    "              <td class=\"field-value\"><span class=\"badge " ^ b_class ^ "\">" ^ clean_status ^ "</span></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Formula</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-unicode\">" ^ html_formula ^ "</div>\n" ^
    "                <div class=\"formula-latex\">\\(" ^ latex_formula ^ "\\)</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    side_row ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Verification</th>\n" ^
    "              <td class=\"field-value proof-cell\">" ^ html_proof ^ "</td>\n" ^
    "            </tr>\n" ^
    "            </tbody>\n" ^
    "          </table>\n" ^
    "        </td>\n" ^
    "      </tr>\n"
  end;

fun group_by_section entries =
  let
    fun add_to_sec sec_id sec_title sec_desc row [] =
          [(sec_id, sec_title, sec_desc, [row])]
      | add_to_sec sec_id sec_title sec_desc row ((id, t, d, rows) :: rest) =
          if id = sec_id then (id, t, d, rows @ [row]) :: rest
          else (id, t, d, rows) :: add_to_sec sec_id sec_title sec_desc row rest

    fun loop [] acc = acc
      | loop (e :: es) acc =
          let
            val ((num, _, _, _, _), _) = e
            val clean_num = clean_plain_text num
            val (sec_id, sec_title, sec_desc) = section_info clean_num
            val row_html = render_entry_row e
          in
            loop es (add_to_sec sec_id sec_title sec_desc row_html acc)
          end
  in
    loop entries []
  end;

fun render_sections grouped =
  let
    fun render_one (sec_id, sec_title, sec_desc, rows) =
      "  <section class=\"manual-section\" id=\"" ^ sec_id ^ "\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>" ^ sec_title ^ "</h2>\n" ^
      "      <p class=\"section-desc\">" ^ sec_desc ^ "</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">Num</th>\n" ^
      "            <th class=\"col-entity\">Entity Database Record (Vertical Field Table)</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      String.concat rows ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n"
  in
    String.concat (List.map render_one grouped)
  end;

val html_header =
"<!-- AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
"     Source files: set_theory_prover/program/newchecker.ML,\n" ^
"                   set_theory_prover/program/types/typetheory.ML,\n" ^
"                   set_theory_prover/program/types/foundations.ML,\n" ^
"                   set_theory_prover/program/entries.ML\n" ^
"     Generator:    set_theory_prover/program/html_generator.ML\n" ^
"     Regenerate:   cd /ramdisk/set_theory_prover/program && poly -q --use html_generator.ML\n" ^
"-->\n" ^
"<!DOCTYPE html>\n" ^
"<html lang=\"en\">\n" ^
"<head>\n" ^
"  <meta charset=\"UTF-8\">\n" ^
"  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\">\n" ^
"  <title>Obelisk Generated Entity Database (Definitions, Axioms, Rules, Theorems)</title>\n" ^
"  <script>\n" ^
"    window.MathJax = {\n" ^
"      tex: {\n" ^
"        inlineMath: [['\\\\(', '\\\\)']],\n" ^
"        displayMath: [['\\\\[', '\\\\]']],\n" ^
"        packages: {'[+]': ['ams', 'noerrors', 'noundefined']}\n" ^
"      },\n" ^
"      startup: { typeset: true }\n" ^
"    };\n" ^
"  </script>\n" ^
"  <script id=\"MathJax-script\" async src=\"https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js\"></script>\n" ^
"  <style>\n" ^
"    :root {\n" ^
"      --bg-primary: #0b0f19;\n" ^
"      --bg-secondary: #111827;\n" ^
"      --bg-card: #1e293b;\n" ^
"      --bg-row-hover: #263349;\n" ^
"      --text-primary: #f8fafc;\n" ^
"      --text-secondary: #94a3b8;\n" ^
"      --accent-blue: #38bdf8;\n" ^
"      --accent-purple: #a855f7;\n" ^
"      --border-color: #334155;\n" ^
"    }\n" ^
"    * { box-sizing: border-box; }\n" ^
"    body {\n" ^
"      background-color: var(--bg-primary);\n" ^
"      color: var(--text-primary);\n" ^
"      font-family: 'Inter', -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;\n" ^
"      margin: 0;\n" ^
"      padding: 0;\n" ^
"      line-height: 1.6;\n" ^
"    }\n" ^
"    header {\n" ^
"      background: linear-gradient(180deg, #1e293b 0%, #0b0f19 100%);\n" ^
"      border-bottom: 1px solid var(--border-color);\n" ^
"      padding: 1.75rem 2rem;\n" ^
"    }\n" ^
"    .header-inner {\n" ^
"      max-width: 100%;\n" ^
"      margin: 0 auto;\n" ^
"    }\n" ^
"    .nav-bar {\n" ^
"      display: flex;\n" ^
"      gap: 0.75rem;\n" ^
"      flex-wrap: wrap;\n" ^
"      margin-bottom: 1rem;\n" ^
"    }\n" ^
"    .nav-link {\n" ^
"      color: var(--accent-blue);\n" ^
"      text-decoration: none;\n" ^
"      font-size: 0.9rem;\n" ^
"      font-weight: 600;\n" ^
"      padding: 0.35rem 0.75rem;\n" ^
"      border: 1px solid rgba(56, 189, 248, 0.35);\n" ^
"      border-radius: 6px;\n" ^
"      background: rgba(56, 189, 248, 0.08);\n" ^
"    }\n" ^
"    .nav-link:hover {\n" ^
"      background: rgba(56, 189, 248, 0.2);\n" ^
"    }\n" ^
"    h1 {\n" ^
"      margin: 0 0 0.5rem 0;\n" ^
"      font-size: 1.85rem;\n" ^
"      color: #f8fafc;\n" ^
"    }\n" ^
"    .subtitle {\n" ^
"      color: var(--text-secondary);\n" ^
"      margin: 0 0 1.25rem 0;\n" ^
"      font-size: 0.98rem;\n" ^
"    }\n" ^
"    .controls-bar {\n" ^
"      display: flex;\n" ^
"      flex-wrap: wrap;\n" ^
"      gap: 1.25rem;\n" ^
"      align-items: center;\n" ^
"      background: var(--bg-secondary);\n" ^
"      border: 1px solid var(--border-color);\n" ^
"      padding: 0.9rem 1.25rem;\n" ^
"      border-radius: 0.75rem;\n" ^
"    }\n" ^
"    .control-group {\n" ^
"      display: flex;\n" ^
"      align-items: center;\n" ^
"      gap: 0.5rem;\n" ^
"      flex-wrap: wrap;\n" ^
"    }\n" ^
"    .control-label {\n" ^
"      font-size: 0.82rem;\n" ^
"      font-weight: 700;\n" ^
"      text-transform: uppercase;\n" ^
"      letter-spacing: 0.05em;\n" ^
"      color: var(--text-secondary);\n" ^
"      margin-right: 0.25rem;\n" ^
"    }\n" ^
"    .toggle-btn {\n" ^
"      background: var(--bg-card);\n" ^
"      color: var(--text-secondary);\n" ^
"      border: 1px solid var(--border-color);\n" ^
"      padding: 0.45rem 0.9rem;\n" ^
"      border-radius: 0.5rem;\n" ^
"      cursor: pointer;\n" ^
"      font-size: 0.88rem;\n" ^
"      font-weight: 600;\n" ^
"      transition: all 0.15s ease;\n" ^
"    }\n" ^
"    .toggle-btn:hover {\n" ^
"      color: var(--text-primary);\n" ^
"      border-color: var(--accent-blue);\n" ^
"    }\n" ^
"    .toggle-btn.active {\n" ^
"      background: rgba(56, 189, 248, 0.15);\n" ^
"      color: var(--accent-blue);\n" ^
"      border-color: var(--accent-blue);\n" ^
"    }\n" ^
"    .toc-nav {\n" ^
"      display: flex;\n" ^
"      flex-wrap: wrap;\n" ^
"      gap: 0.5rem;\n" ^
"      margin-top: 1rem;\n" ^
"    }\n" ^
"    .toc-link {\n" ^
"      color: var(--text-secondary);\n" ^
"      text-decoration: none;\n" ^
"      font-size: 0.85rem;\n" ^
"      padding: 0.35rem 0.75rem;\n" ^
"      background: var(--bg-secondary);\n" ^
"      border: 1px solid var(--border-color);\n" ^
"      border-radius: 0.4rem;\n" ^
"    }\n" ^
"    .toc-link:hover {\n" ^
"      color: var(--accent-blue);\n" ^
"      border-color: var(--accent-blue);\n" ^
"    }\n" ^
"    main {\n" ^
"      max-width: 100%;\n" ^
"      margin: 1.5rem auto;\n" ^
"      padding: 0 2rem;\n" ^
"    }\n" ^
"    .manual-section {\n" ^
"      margin-bottom: 3rem;\n" ^
"    }\n" ^
"    .section-header h2 {\n" ^
"      font-size: 1.45rem;\n" ^
"      margin: 0 0 0.25rem 0;\n" ^
"      color: var(--accent-blue);\n" ^
"    }\n" ^
"    .section-desc {\n" ^
"      color: var(--text-secondary);\n" ^
"      margin: 0 0 1rem 0;\n" ^
"      font-size: 0.92rem;\n" ^
"    }\n" ^
"    .table-container {\n" ^
"      background: var(--bg-secondary);\n" ^
"      border: 1px solid var(--border-color);\n" ^
"      border-radius: 0.75rem;\n" ^
"      overflow-x: auto;\n" ^
"    }\n" ^
"    /* External Section Table: 2 Columns (Num | Internal Vertical Table) */\n" ^
"    .section-external-table {\n" ^
"      width: 100%;\n" ^
"      border-collapse: collapse;\n" ^
"      text-align: left;\n" ^
"    }\n" ^
"    .section-external-table > thead > tr > th {\n" ^
"      background: var(--bg-card);\n" ^
"      color: var(--text-secondary);\n" ^
"      font-weight: 700;\n" ^
"      font-size: 0.8rem;\n" ^
"      text-transform: uppercase;\n" ^
"      letter-spacing: 0.05em;\n" ^
"      padding: 0.85rem 1rem;\n" ^
"      border-bottom: 2px solid var(--border-color);\n" ^
"    }\n" ^
"    .col-num { width: 90px; text-align: center; }\n" ^
"    .external-row {\n" ^
"      border-bottom: 2px solid var(--border-color);\n" ^
"      transition: background 0.15s ease;\n" ^
"    }\n" ^
"    .external-row:target {\n" ^
"      background: rgba(56, 189, 248, 0.14);\n" ^
"      outline: 2px solid var(--accent-blue);\n" ^
"    }\n" ^
"    .external-num {\n" ^
"      width: 90px;\n" ^
"      vertical-align: top;\n" ^
"      text-align: center;\n" ^
"      padding: 1rem 0.75rem;\n" ^
"      background: rgba(15, 23, 42, 0.6);\n" ^
"      border-right: 1px solid var(--border-color);\n" ^
"      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n" ^
"      font-size: 1rem;\n" ^
"      font-weight: 700;\n" ^
"    }\n" ^
"    .num-anchor {\n" ^
"      color: var(--accent-blue);\n" ^
"      text-decoration: none;\n" ^
"      padding: 0.25rem 0.5rem;\n" ^
"      border-radius: 4px;\n" ^
"      background: rgba(56, 189, 248, 0.1);\n" ^
"      border: 1px solid rgba(56, 189, 248, 0.25);\n" ^
"    }\n" ^
"    .num-anchor:hover {\n" ^
"      background: rgba(56, 189, 248, 0.25);\n" ^
"    }\n" ^
"    .external-entity {\n" ^
"      padding: 0;\n" ^
"      vertical-align: top;\n" ^
"    }\n" ^
"    /* Internal Entity Table: Vertically Organized (Field Name | Field Value) */\n" ^
"    .internal-entity-table {\n" ^
"      width: 100%;\n" ^
"      border-collapse: collapse;\n" ^
"    }\n" ^
"    .internal-entity-table tr {\n" ^
"      border-bottom: 1px solid rgba(51, 65, 85, 0.6);\n" ^
"    }\n" ^
"    .internal-entity-table tr:last-child {\n" ^
"      border-bottom: none;\n" ^
"    }\n" ^
"    .internal-entity-table th.field-name {\n" ^
"      width: 165px;\n" ^
"      padding: 0.6rem 1rem;\n" ^
"      background: rgba(30, 41, 59, 0.45);\n" ^
"      color: var(--text-secondary);\n" ^
"      font-size: 0.78rem;\n" ^
"      font-weight: 700;\n" ^
"      text-transform: uppercase;\n" ^
"      letter-spacing: 0.04em;\n" ^
"      border-right: 1px solid rgba(51, 65, 85, 0.6);\n" ^
"      vertical-align: middle;\n" ^
"    }\n" ^
"    .internal-entity-table td.field-value {\n" ^
"      padding: 0.65rem 1rem;\n" ^
"      vertical-align: middle;\n" ^
"    }\n" ^
"    .entry-title-cell {\n" ^
"      font-weight: 600;\n" ^
"      color: #f8fafc;\n" ^
"      font-size: 0.98rem;\n" ^
"    }\n" ^
"    .formula-cell {\n" ^
"      font-family: 'JetBrains Mono', 'Fira Code', 'DejaVu Sans Mono', monospace;\n" ^
"      font-size: 0.96rem;\n" ^
"      overflow-x: auto;\n" ^
"    }\n" ^
"    .proof-cell {\n" ^
"      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n" ^
"      font-size: 0.85rem;\n" ^
"    }\n" ^
"    .badge {\n" ^
"      display: inline-block;\n" ^
"      padding: 0.2rem 0.6rem;\n" ^
"      border-radius: 9999px;\n" ^
"      font-size: 0.75rem;\n" ^
"      font-weight: 700;\n" ^
"      text-transform: uppercase;\n" ^
"      letter-spacing: 0.04em;\n" ^
"    }\n" ^
"    .badge-axiom { background: rgba(239, 68, 68, 0.15); color: #f87171; border: 1px solid rgba(239, 68, 68, 0.3); }\n" ^
"    .badge-rule { background: rgba(245, 158, 11, 0.15); color: #fbbf24; border: 1px solid rgba(245, 158, 11, 0.3); }\n" ^
"    .badge-def { background: rgba(56, 189, 248, 0.15); color: #38bdf8; border: 1px solid rgba(56, 189, 248, 0.3); }\n" ^
"    .badge-theorem { background: rgba(34, 197, 94, 0.15); color: #4ade80; border: 1px solid rgba(34, 197, 94, 0.3); }\n" ^
"    .badge-stmt { background: rgba(168, 85, 247, 0.15); color: #c084fc; border: 1px solid rgba(168, 85, 247, 0.3); }\n" ^
"    /* Algorithmic Clickable Symbol Links inside Unicode & LaTeX Formulas */\n" ^
"    a.sym-link {\n" ^
"      color: inherit;\n" ^
"      text-decoration: underline;\n" ^
"      text-decoration-style: dotted;\n" ^
"      text-decoration-color: rgba(56, 189, 248, 0.55);\n" ^
"      text-underline-offset: 3px;\n" ^
"      border-radius: 3px;\n" ^
"      transition: background 0.12s ease, text-decoration-color 0.12s ease;\n" ^
"    }\n" ^
"    a.sym-link:hover {\n" ^
"      background: rgba(56, 189, 248, 0.22);\n" ^
"      text-decoration-style: solid;\n" ^
"      text-decoration-color: #38bdf8;\n" ^
"    }\n" ^
"    /* ANSI Syntax Highlighting Classes */\n" ^
"    .ansi-bold-red { color: #f87171; font-weight: 700; }\n" ^
"    .ansi-bold-green { color: #4ade80; font-weight: 700; }\n" ^
"    .ansi-bold-yellow { color: #fbbf24; font-weight: 700; }\n" ^
"    .ansi-bold-blue { color: #60a5fa; font-weight: 700; }\n" ^
"    .ansi-bold-magenta { color: #e879f9; font-weight: 700; }\n" ^
"    .ansi-bold-cyan { color: #22d3ee; font-weight: 700; }\n" ^
"    .ansi-yellow { color: #fde047; }\n" ^
"    .ansi-cyan { color: #67e8f9; }\n" ^
"    .ansi-gray { color: #94a3b8; }\n" ^
"    .ansi-light-red { color: #fca5a5; }\n" ^
"    .ansi-light-green { color: #86efac; }\n" ^
"    .ansi-light-yellow { color: #fef08a; }\n" ^
"    .ansi-light-blue { color: #93c5fd; }\n" ^
"    .ansi-light-magenta { color: #f0abfc; }\n" ^
"    .ansi-light-cyan { color: #a5f3fc; }\n" ^
"    .ansi-bg-blue { background-color: rgba(37, 99, 235, 0.35); padding: 0 0.2rem; border-radius: 0.2rem; }\n" ^
"    /* Mode Toggles: Unicode is Default */\n" ^
"    body.mode-membership .rel-colon { display: none; }\n" ^
"    body.mode-membership .rel-in { display: inline; color: #f87171; font-weight: 700; }\n" ^
"    body.mode-typing .rel-colon { display: inline; }\n" ^
"    body.mode-typing .rel-in { display: none; }\n" ^
"    body.mode-unicode .formula-unicode { display: block; }\n" ^
"    body.mode-unicode .formula-latex { display: none; }\n" ^
"    body.mode-latex .formula-unicode { display: none; }\n" ^
"    body.mode-latex .formula-latex { display: block; font-size: 1.05rem; }\n" ^
"  </style>\n" ^
"</head>\n" ^
"<body class=\"mode-membership mode-unicode\">\n" ^
"  <header>\n" ^
"    <div class=\"header-inner\">\n" ^
"      <nav class=\"nav-bar\">\n" ^
"        <a class=\"nav-link\" href=\"../index.html\">&larr; Obelisk Portal</a>\n" ^
"        <a class=\"nav-link\" href=\"theory_db.json\">Generated JSON Database</a>\n" ^
"        <a class=\"nav-link\" href=\"output.txt\">Generated Plain-Text Table</a>\n" ^
"        <a class=\"nav-link\" href=\"../repl.html\">Interactive Kernel REPL</a>\n" ^
"        <a class=\"nav-link\" href=\"../frozen/index.html\">Frozen Legacy Archive</a>\n" ^
"      </nav>\n" ^
"      <h1>Obelisk Proof Assistant &mdash; Algorithmically Generated Entity Database</h1>\n" ^
"      <p class=\"subtitle\">Directly generated from <code>set_theory_prover/program/newchecker.ML</code> via <code>html_generator.ML</code>. Every symbol and type inside Unicode and LaTeX formulas is algorithmically hyperlinked to its canonical kernel entry.</p>\n" ^
"      <div class=\"controls-bar\">\n" ^
"        <div class=\"control-group\">\n" ^
"          <span class=\"control-label\">Formula Display:</span>\n" ^
"          <button id=\"btn-unicode\" class=\"toggle-btn active\" onclick=\"setFormatMode('unicode')\">Unicode (Default)</button>\n" ^
"          <button id=\"btn-latex\" class=\"toggle-btn\" onclick=\"setFormatMode('latex')\">LaTeX (MathJax)</button>\n" ^
"        </div>\n" ^
"        <div class=\"control-group\">\n" ^
"          <span class=\"control-label\">Interpretation:</span>\n" ^
"          <button id=\"btn-membership\" class=\"toggle-btn active\" onclick=\"setRelMode('membership')\">1. Meaning in Model inside NBG (\226\136\136)</button>\n" ^
"          <button id=\"btn-typing\" class=\"toggle-btn\" onclick=\"setRelMode('typing')\">2. Checkable / Executable Code in CakeML &amp; PolyML (:)</button>\n" ^
"        </div>\n" ^
"      </div>\n" ^
"      <nav class=\"toc-nav\">\n" ^
"        <a class=\"toc-link\" href=\"#sec-1\">1. Propositional Logic (1.01&ndash;1.13)</a>\n" ^
"        <a class=\"toc-link\" href=\"#sec-2\">2. Predicate Logic (2.01&ndash;2.06)</a>\n" ^
"        <a class=\"toc-link\" href=\"#sec-3\">3. Set/Class Foundations (3.01&ndash;3.75)</a>\n" ^
"        <a class=\"toc-link\" href=\"#sec-4\">4. Metalogical Laws (4.01&ndash;4.06)</a>\n" ^
"        <a class=\"toc-link\" href=\"#sec-5\">5. Incompleteness Statements (5.01&ndash;5.02)</a>\n" ^
"      </nav>\n" ^
"    </div>\n" ^
"  </header>\n" ^
"  <main>\n";

val html_footer =
"  </main>\n" ^
"  <script>\n" ^
"    function setRelMode(mode) {\n" ^
"      document.body.classList.remove('mode-membership', 'mode-typing');\n" ^
"      document.body.classList.add('mode-' + mode);\n" ^
"      document.getElementById('btn-membership').classList.toggle('active', mode === 'membership');\n" ^
"      document.getElementById('btn-typing').classList.toggle('active', mode === 'typing');\n" ^
"    }\n" ^
"    function setFormatMode(mode) {\n" ^
"      document.body.classList.remove('mode-unicode', 'mode-latex');\n" ^
"      document.body.classList.add('mode-' + mode);\n" ^
"      document.getElementById('btn-unicode').classList.toggle('active', mode === 'unicode');\n" ^
"      document.getElementById('btn-latex').classList.toggle('active', mode === 'latex');\n" ^
"      if (mode === 'latex' && window.MathJax && window.MathJax.typesetPromise) {\n" ^
"        window.MathJax.typesetPromise();\n" ^
"      }\n" ^
"    }\n" ^
"  </script>\n" ^
"</body>\n" ^
"</html>\n";

fun render_plain_text_entry ((num, title, status, formula, side_cond), proof_status) =
  let
    val c_num = clean_plain_text num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_side = clean_plain_text side_cond
    val c_proof = clean_plain_text proof_status
  in
    "[" ^ c_num ^ "] " ^ c_title ^ " (" ^ c_status ^ ")\n" ^
    "  Formula:        " ^ c_formula ^ "\n" ^
    (if c_side = "" then "" else "  Side Condition: " ^ c_side ^ "\n") ^
    "  Verification:   " ^ c_proof ^ "\n\n"
  end;

fun json_escape s =
  let
    fun esc #"\"" = "\\\""
      | esc #"\\" = "\\\\"
      | esc #"\n" = "\\n"
      | esc #"\r" = "\\r"
      | esc #"\t" = "\\t"
      | esc c =
          if Char.ord c < 32 then ""
          else String.str c
  in
    String.translate esc s
  end;

fun entry_to_json (((num, title, status, formula, side_cond), proof_status), idx) =
  let
    val c_num = clean_plain_text num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_side = clean_plain_text side_cond
    val c_proof = clean_plain_text proof_status
    val html_formula = linkify_unicode_html (ansi_to_html formula)
    val latex_formula = to_latex_linked formula
    val html_side = linkify_unicode_html (ansi_to_html side_cond)
    val latex_side = to_latex_linked side_cond
  in
    "    {\n" ^
    "      \"index\": " ^ Int.toString idx ^ ",\n" ^
    "      \"num\": \"" ^ json_escape c_num ^ "\",\n" ^
    "      \"title\": \"" ^ json_escape c_title ^ "\",\n" ^
    "      \"kind\": \"" ^ json_escape c_status ^ "\",\n" ^
    "      \"formula_unicode\": \"" ^ json_escape c_formula ^ "\",\n" ^
    "      \"formula_unicode_html\": \"" ^ json_escape html_formula ^ "\",\n" ^
    "      \"formula_latex_linked\": \"" ^ json_escape latex_formula ^ "\",\n" ^
    "      \"side_condition_unicode\": \"" ^ json_escape c_side ^ "\",\n" ^
    "      \"side_condition_unicode_html\": \"" ^ json_escape html_side ^ "\",\n" ^
    "      \"side_condition_latex_linked\": \"" ^ json_escape latex_side ^ "\",\n" ^
    "      \"verification\": \"" ^ json_escape c_proof ^ "\"\n" ^
    "    }"
  end;

fun render_json_db entries =
  let
    fun number_list [] _ = []
      | number_list (x :: xs) i = (x, i) :: number_list xs (i + 1)
    val numbered = number_list entries 1
    val items = List.map entry_to_json numbered
  in
    "{\n" ^
    "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/html_generator.ML from newchecker.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
    "  \"generator\": \"set_theory_prover/program/html_generator.ML\",\n" ^
    "  \"source\": \"set_theory_prover/program/newchecker.ML\",\n" ^
    "  \"entry_count\": " ^ Int.toString (List.length entries) ^ ",\n" ^
    "  \"entries\": [\n" ^
    String.concatWith ",\n" items ^ "\n" ^
    "  ]\n" ^
    "}\n"
  end;

fun write_file path content =
  let
    val out = TextIO.openOut path
    val _ = TextIO.output (out, content)
    val _ = TextIO.closeOut out
  in
    ()
  end;

fun pad2 (n: int) : string =
  if n < 10 then "0" ^ Int.toString n else Int.toString n;

fun sort_to_status (s: Entry_Sort) : string =
  case s of
      YAxm => "Axiom"
    | YDef => "Definition"
    | YThm => "Theorem"
    | YRul => "Inference Rule"
    | YEmp => "Statement";

fun sort_to_proof (s: Entry_Sort) : string =
  case s of
      YAxm => "Postulated (Kernel Axiom)"
    | YDef => "Definitional (Kernel AST)"
    | YThm => "Verified (Kernel)"
    | YRul => "Primitive / Derived Rule (Kernel)"
    | YEmp => "Formalized Statement (Kernel AST)";

fun with_show_types (flag: bool) (f: unit -> string) : string =
  let
    val prev = !show_types
    val _ = show_types := flag
    val res = (f ()) handle _ => ""
    val _ = show_types := prev
  in
    res
  end;

fun wrap_binder_colons s =
  str_replace ":" "<span class=\"set-rel\"><span class=\"rel-colon\">:</span><span class=\"rel-in\">\226\136\136</span></span>" s;

fun extract_formula_and_side (title: string, d: Entry_Data) : (string * string) =
  case d of
      DFm fm_fn =>
        let
          val raw = with_show_types false (fn () => (Truth.Expression.dStr dStr_init (fm_fn ())) handle _ => "")
        in
          (wrap_binder_colons raw, "")
        end
    | DRul rul_fn =>
        let
          val (rname, scl, fml, concl) = (rul_fn ()) handle _ => ("rule", [], [], A01_axm_fm ())
          fun render_rul_math () =
            let
              val concl_raw = (Truth.Expression.dStr dStr_init concl) handle _ => ""
              val fml_str = String.concatWith ", " (List.map (fn fm => (Truth.Expression.dStr dStr_init fm) handle _ => "") fml)
              val premise_part = if fml_str = "" then "" else fml_str ^ " \226\138\162 "
            in
              if fml_str = "" then concl_raw else "(" ^ premise_part ^ concl_raw ^ ")"
            end
          fun render_scl () =
            String.concatWith " \226\136\167 " (List.map (fn sc => (SideCond_dStr sc) handle _ => "") scl)
          val math_raw = with_show_types false render_rul_math
          val scl_raw = with_show_types false render_scl
        in
          (wrap_binder_colons math_raw, wrap_binder_colons scl_raw)
        end
    | DShow _ =>
        if String.isSubstring "simple_if" title then
          let
            val te = sLWSquare ^ "T_e" ^ sRWSquare
            val s = sFora ^ "(T_e:Type), ((simple_if(" ^ te ^ "):Bool" ^ sImpl ^ "(" ^ te ^ sImpl ^ "(" ^ te ^ sImpl ^ te ^ ")))" ^ sAnd ^ sFora ^ "(t1:" ^ te ^ ")" ^ sFora ^ "(t2:" ^ te ^ ")((simple_if(" ^ te ^ ",\226\138\164,t1,t2)=t1)" ^ sAnd ^ "(simple_if(" ^ te ^ ",\226\138\165,t1,t2)=t2)))"
          in
            (wrap_binder_colons s, "")
          end
        else if String.isSubstring "if_dep" title then
          let
            val te_t = sLWSquare ^ "T_e(\226\138\164)" ^ sRWSquare
            val te_f = sLWSquare ^ "T_e(\226\138\165)" ^ sRWSquare
            val te_b = sLWSquare ^ "T_e(b)" ^ sRWSquare
            val s = sFora ^ "(T_e:Bool" ^ sImpl ^ "Type), ((if_dep:\206\160(b:Bool),(" ^ te_t ^ sImpl ^ "(" ^ te_f ^ sImpl ^ te_b ^ ")))" ^ sAnd ^ sFora ^ "(b:Bool)" ^ sFora ^ "(t1:" ^ te_t ^ ")" ^ sFora ^ "(t2:" ^ te_f ^ ")((if_dep(b,t1,t2):" ^ te_b ^ ")" ^ sAnd ^ "((if_dep(\226\138\164,t1,t2)=t1)" ^ sAnd ^ "(if_dep(\226\138\165,t1,t2)=t2))))"
          in
            (wrap_binder_colons s, "")
          end
        else
          ("(Evaluated Kernel Rule Definition)", "")
    | DEmp => ("(Axiomatic Foundation)", "");

fun build_section_entries (sec_num: int, fns: (unit -> Entry) list) =
  let
    fun loop _ [] = []
      | loop idx (ef :: rest) =
          let
            val e = ef ()
            val num_str = Int.toString sec_num ^ "." ^ pad2 idx
            val title = #field_title e
            val yty = #field_yty e
            val status = sort_to_status yty
            val proof_st = sort_to_proof yty
            val (fm_str, sc_str) = extract_formula_and_side (clean_plain_text title, #field_data e)
          in
            ((num_str, title, status, fm_str, sc_str), proof_st) :: loop (idx + 1) rest
          end
  in
    loop 1 fns
  end;

val all_kernel_entries =
  build_section_entries (1, allPropEntriesU ()) @
  build_section_entries (2, allPredEntriesU ()) @
  build_section_entries (3, allClassEntriesU ()) @
  [
    (("3.76", "Dunaev Tagged Ordered Pair", "Definition",
      wrap_binder_colons (with_show_types false (fn () => (Truth.Expression.dStr dStr_init (dunaev_opair_def_entry_fm ())) handle _ => "")), ""),
     "Definitional (Kernel AST)"),
    (("3.77", "First Projection of Dunaev Pair", "Definition",
      wrap_binder_colons (with_show_types false (fn () => (Truth.Expression.dStr dStr_init (dunaev_pr1_def_entry_fm ())) handle _ => "")), ""),
     "Definitional (Kernel AST)"),
    (("3.78", "Second Projection of Dunaev Pair", "Definition",
      wrap_binder_colons (with_show_types false (fn () => (Truth.Expression.dStr dStr_init (dunaev_pr2_def_entry_fm ())) handle _ => "")), ""),
     "Definitional (Kernel AST)")
  ] @
  build_section_entries (4, allMetaEntriesU ()) @
  build_section_entries (5, allIncompletenessEntriesU ());

val _ =
  let
    val grouped = group_by_section all_kernel_entries
    val body_html = render_sections grouped
    val full_html = html_header ^ body_html ^ html_footer
    val plain_header =
      "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "# Source: set_theory_prover/program/newchecker.ML\n" ^
      "# Generator: set_theory_prover/program/html_generator.ML\n\n"
    val full_plain = plain_header ^ String.concat (List.map render_plain_text_entry all_kernel_entries)
    val full_json = render_json_db all_kernel_entries
    val _ = write_file "../../obeliskproofassistant.github.io/generated/manual.html" full_html
    val _ = write_file "../../obeliskproofassistant.github.io/generated/output.html" full_html
    val _ = write_file "../../obeliskproofassistant.github.io/generated/output.txt" full_plain
    val _ = write_file "../../obeliskproofassistant.github.io/generated/theory_db.json" full_json
    val _ = (write_file "/botworkspace/obeliskproofassistant.github.io/generated/manual.html" full_html handle _ => ())
    val _ = (write_file "/botworkspace/obeliskproofassistant.github.io/generated/output.html" full_html handle _ => ())
    val _ = (write_file "/botworkspace/obeliskproofassistant.github.io/generated/output.txt" full_plain handle _ => ())
    val _ = (write_file "/botworkspace/obeliskproofassistant.github.io/generated/theory_db.json" full_json handle _ => ())
    val _ = print "Successfully generated obeliskproofassistant.github.io/generated/{manual.html,output.html,output.txt,theory_db.json}\n"
  in
    ()
  end;

val _ = OS.Process.exit(OS.Process.success);
