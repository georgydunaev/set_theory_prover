(**
  set_theory_prover/program/nbg_html_generator.ML
  Direct SML HTML, Unicode & JSON Generator for Obelisk MKTD3-system:
  MKTD3-framework Formulas-as-Types Library (`verified_theorems.ML`).

  IMPORTANT POLICY (CAPSLOCK RULE):
    - LaTeX and Unicode formula texts MUST NEVER be changed by AI processes directly!
    - Everything inside `obeliskproofassistant.github.io/generated/` is produced
      exclusively by running `.ML` scripts in `set_theory_prover`.
    - All symbols and types inside both Unicode and LaTeX formulas are made
      clickable ALGORITHMICALLY in this `.ML` file, linking directly to their
      canonical definitions/axioms in the list of all MKTD1 entries (html_common.ML: entries_page).
    - Tables are organized as "a table inside of a table":
      * External section table: 2 columns (`num` of the entity | vertical entity table).
      * Internal entity table: organized vertically (Column 1 = field name, Column 2 = field value).
    - Unicode formula view is the default across all generated pages.
**)

use "libs/unicodedefs.ML"; use "libs/system_names.ML"; use "dependent_syntax.ML";
use "dependent_eval.ML";
use "dependent_typechecker.ML";
use "verified_theorems.ML";
use "html_common.ML";
use "mktd2_classification.ML";
use "mktd3_symbol_references.ML";
val generated_out_dir = page_export_stage ();

structure References = MKTD3References;
val index = References.index;
val declaration_page = References.declarationPage;

(* [WHY] #8097: NBG-only entries first, then the shared table (html_common.ML).
   "in" is membership in .nbg sources, but "let ... in" on the MKTD1 pages, so it is overridden here. *)
val nbg_extra_word_symbols : (string * string * string * string) list = [
  ("in", declaration_page "In", "Class membership relation / let scope (in)", "\\in"),
  ("ValOf", declaration_page "ValOf", "Evaluation of a function/family (ValOf, AST constructor: CpSymbol ValOf)", "\\mathsf{ValOf}"),
  ("Image", declaration_page "Image", "Relational image f[A] (Image, AST constructor: CpSymbol Image)", "\\mathsf{Image}"),
  ("IsSet", declaration_page "Set", "Sethood predicate IsSet(x)", "\\mathsf{IsSet}"),
  ("IsProper", declaration_page "Proper", "Proper class predicate IsProper", "\\mathsf{IsProper}"),
  ("UnivV", declaration_page "V", "Universal class V", "\\mathbf{V}"),
  ("EmptySet", declaration_page "EmptySet", "Empty set / class", "\\emptyset"),
  ("UPair", declaration_page "UPair", "Unordered pair {x, y}", "\\mathsf{UPair}"),
  ("Singleton", declaration_page "Singleton", "Singleton class {x}", "\\mathsf{Singleton}"),
  ("Subset", declaration_page "Subset", "Subclass relation", "\\subseteq"),
  ("BinUnion", declaration_page "BinUnion", "Binary union of classes", "\\cup"),
  ("BinInter", declaration_page "BinInter", "Binary intersection of classes", "\\cap"),
  ("UnaryUnion", declaration_page "Union", "Unary union of a class", "\\bigcup"),
  ("UnaryInter", declaration_page "Inter", "Unary intersection of a class", "\\bigcap"),
  ("DOPair", declaration_page "DOPair", "Dunaev ordered pair / class-list cons", "\\mathsf{DOPair}"),
  ("DunaevPr1", declaration_page "DunaevPr1", "First projection of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("DunaevPr2", declaration_page "DunaevPr2", "Second projection of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("Omega", declaration_page "omega", "Smallest successor-inductive ordinal (omega, AST constructor: CpSymbol Omega)", "\\omega"),
  ("fst", "symbols/fst-op.html", "First projection of Sigma pair (fst)", "\\mathsf{fst}"),
  ("snd", "symbols/snd-op.html", "Second projection of Sigma pair (snd)", "\\mathsf{snd}"),
  ("transport", "symbols/eq-pred.html", "Equality transport into propositions", "\\mathsf{transport}"),
  ("refl", "symbols/eq-pred.html", "Reflexivity witness of identity type (refl)", "\\mathsf{refl}"),
  ("choice", declaration_page "choice", ("choice in the " ^ nameMKTD3 ^ " context"), "\\mathsf{choice}"),
  ("SuccOrd", declaration_page "SuccOrd", ("SuccOrd in the " ^ nameMKTD3 ^ " context"), "\\mathsf{SuccOrd}"),
  ("succ", declaration_page "omega", "Peano successor operator (succ)", "\\mathsf{succ}"),
  ("nat_rec", declaration_page "omega", "Peano natural number recursor (nat_rec)", "\\mathsf{nat\\_rec}"),
  ("CardOf", declaration_page "CardOf", "Cardinality assignment operator (CardOf, AST constructor: CpSymbol Cardinality)", "\\mathsf{CardOf}"),
  ("SymDiff", declaration_page "BinUnion", "Symmetric difference operator A \\triangle B (SymDiff)", "\\mathrm{SymDiff}"),
  ("IdMor", declaration_page "IdMor", ("IdMor in the " ^ nameMKTD3 ^ " context"), "\\mathrm{IdMor}"),
  ("ClassUniverse", declaration_page "ClassUniverse", "Grothendieck/Tarski class-universe predicate", "\\mathsf{ClassUniverse}"),
  ("Universe", declaration_page "Universe", "Grothendieck/Tarski universe predicate", "\\mathsf{Universe}"),
  ("True", declaration_page "True", ("True in the " ^ nameMKTD3 ^ " context"), "\\top"),
  ("False", declaration_page "False", ("False in the " ^ nameMKTD3 ^ " context"), "\\bot"),
  ("Nat", declaration_page "Nat", ("Nat in the " ^ nameMKTD3 ^ " context"), "\\mathsf{Nat}"),
  (nameMKTD1, "symbols/theory-sort.html", ("Default " ^ nameMKTD1 ^ "-theory: Morse-Kelley + Tarski + Dunaev (" ^ nameMKTD1 ^ ")"), ("\\mathsf{" ^ nameMKTD1 ^ "}")),
  (nameMKTD3, "symbols/theory-sort.html", ("Default " ^ nameMKTD3 ^ "-theory: Morse-Kelley + Tarski + Dunaev (" ^ nameMKTD3 ^ ")"), ("\\mathsf{" ^ nameMKTD3 ^ "}")),
  ("Pi", "symbols/pi-binder.html", "Dependent Product Binder (Pi)", "\\Pi"),
  ("Sigma", "symbols/sigma-binder.html", "Dependent Sum Binder (Sigma)", "\\Sigma"),
  ("fun", "symbols/lambda-binder.html", "Lambda Abstraction Binder (fun / lambda)", "\\lambda"),
  ("Power", declaration_page "Power", "Powerclass / Exponent operator (Power)", "\\mathcal{P}"),
  ("Union", declaration_page "Union", "Unary union of a class (Union)", "\\bigcup"),
  ("Inter", declaration_page "Inter", "Unary intersection of a class (Inter)", "\\bigcap"),
  ("omega", declaration_page "omega", "Smallest successor-inductive ordinal (omega)", "\\omega"),
  ("E", "symbols/variables.html", "Bound class variable E", "E"),
  ("P", "symbols/variables.html", "Bound predicate / family variable P", "P"),
  ("S", "symbols/variables.html", "Bound class variable S", "S"),
  ("T", "symbols/variables.html", "Bound class variable or type-family variable T", "T"),
  ("r", "symbols/variables.html", "Bound class variable r", "r")
];
fun belongs_to_mktd3 (_, href, _, _) =
  case List.find (fn (slug,_,_) => href = "symbols/" ^ slug) symbol_roles of
      SOME (_,_,InMKTD1) => false
    | _ => true;
val word_symbols = List.filter belongs_to_mktd3 (nbg_extra_word_symbols @ shared_word_symbols);

fun lookup_word_symbol w =
  let
    fun find [] = NONE
      | find ((sym, href, title, ltx) :: rest) =
          if sym = w then SOME (href, title, ltx)
          else find rest
  in
    find word_symbols
  end;

(* [WHY] #8097: the ASCII operators of the .nbg surface syntax, then the shared table
   (html_common.ML).  ASCII and UTF-8 patterns never start with the same byte, so the order
   between the two groups does not matter for prefix matching. *)
val nbg_extra_utf8_operators : (string * string * string * string) list = [
  (g_math_double_struck_digit_zero, declaration_page "False", "False", "\\mathbb{0}"),
  (g_math_double_struck_digit_one, declaration_page "True", "True", "\\mathbb{1}"),
  (g_for_all, "symbols/pi-binder.html", "Dependent product", "\\forall"),
  (g_there_exists, "symbols/sigma-binder.html", "Dependent sum", "\\exists"),
  ("===", "symbols/definitional-eq.html", "Definitional / Eta Equivalence (===)", "\\equiv"),
  ("->", "symbols/func-arrow.html", (nameMKTD3 ^ "-theory Function Space Operator"), "\\rightarrow"),
  ("<->", "symbols/type-iff.html", (nameMKTD3 ^ "-theory Type Equivalence"), "\\leftrightarrow"),
  ("c=", declaration_page "Subset", "Subclass relation (c=)", "\\subseteq"),
  ("u+", declaration_page "BinUnion", "Binary union (u+)", "\\cup"),
  ("n*", declaration_page "BinInter", "Binary intersection (n*)", "\\cap"),
  ("*", "symbols/prod-type.html", (nameMKTD3 ^ "-theory Non-Dependent Product Type (*)"), "\\times"),
  ("[", declaration_page "DOPair", "Pair [A, B]", "["),
  ("]", declaration_page "DOPair", "Pair [A, B]", "]")
];
val utf8_operators = List.filter belongs_to_mktd3 (nbg_extra_utf8_operators @ shared_utf8_operators);

val hyphenated_words = [
  "concentrated set values",
  "flat proper values",
  "ClassTerm.FFI", "Fm.FFI",
  "ClassTerm.IFV", "Ctx.IFV", "Fm.IFV",
  "ClassTerm.FV", "Ctx.FV", "Fm.FV",
  sIfDep,
  sTe,
  st1,
  st2,
  "semi-singleton",
  "class-universe", "class-function",
  "set-valued"
];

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
          SOME (i + hlen, hw)
        else
          match_hyphenated s i rest
      end;

fun resolve_sym_href base_href href =
  if String.isPrefix "symbols/" href orelse String.isPrefix "mktd3_" href then
    if String.isPrefix "../" base_href then "../" ^ href
    else href
  else
    base_href ^ href;

(* Shared match_prefix_list, brace_kind, scan_brace_kind, and brace_kind_meta
   are provided by html_common.ML. *)

fun linkify_unicode_html_base base_href s =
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
      htAA [htAttr "href" (resolve_sym_href base_href href), htAttr "class" "sym-link", htAttr "title" title] txt
    fun loop i bstack acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let val next_i = find_char #">" (i + 1)
            in loop next_i bstack (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i bstack (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) (bkind :: bstack) (wrap_link href title "{" :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack (wrap_link href title "}" :: acc)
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
              loop (i + 1) bstack (wrap_link href title "|" :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            let
              val (next_i, word) =
                case match_hyphenated s i hyphenated_words of
                    SOME (ni, hw) => (ni, hw)
                  | NONE =>
                      let val ni = read_ident (i + 1)
                      in (ni, String.substring(s, i, ni - i)) end
            in
              case lookup_word_symbol word of
                  SOME (href, title, _) => loop next_i bstack (wrap_link href title word :: acc)
                | NONE => loop next_i bstack (word :: acc)
            end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  loop (i + plen) bstack (wrap_link href title pat :: acc)
              | NONE =>
                  loop (i + 1) bstack (String.str c :: acc)
        end
  in
    loop 0 [] []
  end;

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

fun to_latex_linked_base base_href s =
  let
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
      "\\href{" ^ resolve_sym_href base_href href ^ "}{" ^ ltx ^ "} "
    fun loop i bstack acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, _, open_ltx, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) (bkind :: bstack) (wrap_href href open_ltx :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, _, _, _, close_ltx) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack (wrap_href href close_ltx :: acc)
            end
          else if c = #"|" then
            let
              val (href, bar_ltx) =
                case bstack of
                    BraceComprehension :: _ => ("symbols/class-comprehension.html", " \\mid ")
                  | _ => ("symbols/card-op.html", " \\mid ")
            in
              loop (i + 1) bstack (wrap_href href bar_ltx :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            let
              val (next_i, word) =
                case match_hyphenated s i hyphenated_words of
                    SOME (ni, hw) => (ni, hw)
                  | NONE =>
                      let val ni = read_ident (i + 1)
                      in (ni, String.substring(s, i, ni - i)) end
            in
              case lookup_word_symbol word of
                  SOME (href, _, ltx) => loop next_i bstack (wrap_href href ltx :: acc)
                | NONE =>
                    let val escaped_word = str_replace "_" "\\_" word
                    in loop next_i bstack (escaped_word :: acc) end
            end
          else
            case match_non_link_latex s i utf8_non_link_latex of
                SOME (plen, ltx) => loop (i + plen) bstack (ltx :: acc)
              | NONE =>
                  case match_prefix_list s i utf8_operators of
                      SOME (plen, _, href, _, ltx) =>
                        loop (i + plen) bstack (wrap_href href ltx :: acc)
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
                              | #" " => "~"
                              | _    => String.str c
                        in
                          loop (i + 1) bstack (ltx_char :: acc)
                        end
        end
  in
    loop 0 [] []
  end;

datatype term_role = TermLink of string | TermDecl of string | TermUse of string | TermFree;
val term_writer : ((term_role * string) -> string) option ref = ref NONE;
val term_bindings : (string * string) list ref = ref [];
val term_serial = ref 0;
fun term_token role text =
  case !term_writer of NONE => text | SOME emit => emit (role,text);
fun term_variable x =
  case List.find (fn (name,_) => name = x) (!term_bindings) of
    SOME (_,id) => term_token (TermUse id) x | NONE => term_token TermFree x;
fun term_binder x prefix annotation body =
  let val id = "term-binding-" ^ Int.toString (!term_serial)
      val _ = term_serial := !term_serial + 1
      val head = prefix ^ term_token (TermDecl id) x ^ annotation
      val outer = !term_bindings
      val _ = term_bindings := (x,id) :: outer
  in (head ^ body () before term_bindings := outer)
     handle e => (term_bindings := outer; raise e) end;
val application_delimiter = term_token (TermLink "symbols/mktd3-application.html");
fun term_constant name spelling =
  case References.lookup name of
      SOME decl => term_token (TermLink (#href decl)) spelling
    | NONE => term_token TermFree spelling;
fun named_application name spelling arg =
  term_constant name spelling ^ application_delimiter "(" ^ arg ^ application_delimiter ")";


fun linked_term latex print =
  let val (raw,items) = OccurrenceText.capture (fn emit =>
        (term_writer := SOME emit;
         (print () before term_writer := NONE) handle e => (term_writer := NONE; raise e)))
      val layout = if latex then to_latex_linked_base entries_page raw
                   else linkify_unicode_html_base entries_page (html_escape raw)
      fun token (role,text) =
        let val label = if latex then str_replace "_" "\\_" text else html_escape text
            fun link url = if latex then "\\href{" ^ url ^ "}{" ^ label ^ "}"
                           else htAA [htAttr "href" url, htAttr "class" "sym-link"] label
        in case role of TermFree => label | TermUse id => link ("#" ^ id)
            | TermDecl id => if latex then "\\cssId{" ^ id ^ "}{" ^ label ^ "}"
                             else htSpanA [htAttr "id" id] label
            | TermLink url => link url end
  in OccurrenceText.expand items token layout end;

(* Pretty-print DependentSyntax.Term into mathematical Unicode notation *)
local
  open DependentSyntax
in
  fun is_quantified (Pi (x, _, _)) = (x <> "_")
    | is_quantified (Sigma (x, _, _)) = (x <> "_")
    | is_quantified _ = false

  fun term_to_unicode (t: Term) : string =
    case t of
        Universe i => largeTypeWord ^ "_" ^ Int.toString i
      | SmallUniverse i => smallTypeWord ^ "_" ^ Int.toString i
      | TProp => "Prop"
      | TSet => term_constant "SetSort" "Set"
      | TClass => "Class"
      | TNat => "Nat"
      | Var x => term_variable x
      | Const "EmptySet" => g_empty_set
      | Const "omega" => g_greek_small_omega
      | Const "False" => g_math_double_struck_digit_zero
      | Const "True" => g_math_double_struck_digit_one
      | Const c => term_constant c c
      | NatLit n => Int.toString n
      | Succ n => "succ(" ^ term_to_unicode n ^ ")"
      | App (App (Const "In", x), y) =>
          "(" ^ term_to_unicode x ^ (" " ^ g_element_of ^ " ") ^ term_to_unicode y ^ ")"
      | App (App (Const "Subset", x), y) =>
          "(" ^ term_to_unicode x ^ (" " ^ g_subset_of_or_equal_to ^ " ") ^ term_to_unicode y ^ ")"
      | App (App (Const "Iff", a), b) =>
          "(" ^ paren_quant a ^ (" " ^ #unicode (#iffTy v2TypeSymbols) ^ " ") ^ paren_quant b ^ ")"
      | App (Const "Set", x) =>
          named_application "Set" "set" (term_to_unicode x)
      | App (Const "Proper", x) =>
          named_application "Proper" "proper" (term_to_unicode x)
      | App (Const "Ord", x) =>
          named_application "Ord" "Ord" (term_to_unicode x)
      | App (Const "Trans", x) =>
          named_application "Trans" "Tr" (term_to_unicode x)
      | App (Const "Ind", x) =>
          named_application "Ind" "Ind" (term_to_unicode x)
      | App (Const "Func", x) =>
          named_application "Func" "function" (term_to_unicode x)
      | Id (_, x, y) =>
          "(" ^ term_to_unicode x ^ " = " ^ term_to_unicode y ^ ")"
      | Pi ("_", a, Const "False") =>
          "(" ^ paren_quant a ^ (" " ^ g_rightwards_arrow ^ " " ^ g_math_double_struck_digit_zero ^ ")")
      | Pi ("_", a, b) =>
          "(" ^ paren_quant a ^ (" " ^ g_rightwards_arrow ^ " ") ^ term_to_unicode b ^ ")"
      | Pi (x, a, b) =>
          term_binder x ((g_greek_cap_pi ^ "(")) (":" ^ term_to_unicode a ^ "), ") (fn () => term_to_unicode b)
      | Sigma ("_", a, b) =>
          "(" ^ paren_quant a ^ (" " ^ g_multiplication_sign ^ " ") ^ paren_quant b ^ ")"
      | Sigma (x, a, b) =>
          term_binder x ((g_greek_cap_sigma ^ "(")) (":" ^ term_to_unicode a ^ "), ") (fn () => term_to_unicode b)
      | Lam (x, a, body) =>
          term_binder x (("(" ^ g_greek_small_lamda ^ "(")) (":" ^ term_to_unicode a ^ "). ") (fn () => term_to_unicode body ^ ")")
      | Pair (e1, e2) =>
          g_math_left_angle_bracket ^ term_to_unicode e1 ^ ", " ^ term_to_unicode e2 ^ g_math_right_angle_bracket
      | Fst e => "fst(" ^ term_to_unicode e ^ ")"
      | Snd e => "snd(" ^ term_to_unicode e ^ ")"
      | Transport (a, p, x, y, e, px) =>
          "transport(" ^ String.concatWith ", " (List.map term_to_unicode [a, p, x, y, e, px]) ^ ")"
      | TSum (a, b) => "Sum(" ^ String.concatWith ", " (List.map term_to_unicode [a, b]) ^ ")"
      | InL (a, b, x) => "inl(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, x]) ^ ")"
      | InR (a, b, x) => "inr(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, x]) ^ ")"
      | SumRec (a, b, p, l, r, v) => "sum_rec(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, p, l, r, v]) ^ ")"
      | TW (a, b) => "W(" ^ String.concatWith ", " (List.map term_to_unicode [a, b]) ^ ")"
      | Sup (a, b, x, s) => "sup(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, x, s]) ^ ")"
      | WRec (a, b, p, e, t) => "wrec(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, p, e, t]) ^ ")"
      | TTree a => "Tree(" ^ String.concatWith ", " (List.map term_to_unicode [a]) ^ ")"
      | Leaf (a, x) => "leaf(" ^ String.concatWith ", " (List.map term_to_unicode [a, x]) ^ ")"
      | Branch (a, l, r) => "branch(" ^ String.concatWith ", " (List.map term_to_unicode [a, l, r]) ^ ")"
      | TreeRec (a, p, l, b, t) => "tree_rec(" ^ String.concatWith ", " (List.map term_to_unicode [a, p, l, b, t]) ^ ")"
      | TList a => "List(" ^ term_to_unicode a ^ ")"
      | Nil a => "nil(" ^ term_to_unicode a ^ ")"
      | Cons (a, h, t) => "cons(" ^ String.concatWith ", " (List.map term_to_unicode [a, h, t]) ^ ")"
      | ListRec (a, p, b, st, t) => "list_rec(" ^ String.concatWith ", " (List.map term_to_unicode [a, p, b, st, t]) ^ ")"
      | Refl x => "refl(" ^ term_to_unicode x ^ ")"
      | NatRec (p, b, s, tr) =>
          "nat_rec(" ^ term_to_unicode p ^ ", " ^ term_to_unicode b ^ ", " ^ term_to_unicode s ^ ", " ^ term_to_unicode tr ^ ")"
      | Let (x, ty, e1, e2) =>
          term_binder x ("let ") (":" ^ term_to_unicode ty ^ " = " ^ term_to_unicode e1 ^ " in ") (fn () => term_to_unicode e2)
      | App (Const "Power", x) => named_application "Power" g_math_script_cap_p (term_to_unicode x)
      | App (Const "Union", x) => named_application "Union" g_n_ary_union (term_to_unicode x)
      | App (Const "Inter", x) => named_application "Inter" g_n_ary_intersection (term_to_unicode x)
      | App (Const "Singleton", x) => "{" ^ term_to_unicode x ^ "}"
      | App (Const "DunaevPr1", x) => named_application "DunaevPr1" "pr1" (term_to_unicode x)
      | App (Const "DunaevPr2", x) => named_application "DunaevPr2" "pr2" (term_to_unicode x)
      | App (Const "Card", x) => named_application "Card" "Card" (term_to_unicode x)
      | App (Const "CardOf", x) => named_application "CardOf" "CardOf" (term_to_unicode x)
      | App (Const "ClassUniverse", x) => named_application "ClassUniverse" "class-universe" (term_to_unicode x)
      | App (Const "Universe", x) => named_application "Universe" "universe" (term_to_unicode x)
      | App (Const "SuccOrd", x) => named_application "SuccOrd" "SuccOrd" (term_to_unicode x)
      | App (Const "choice", x) => named_application "choice" "choice" (term_to_unicode x)
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_unicode a ^ (" " ^ g_union ^ " ") ^ term_to_unicode b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_unicode a ^ (" " ^ g_intersection ^ " ") ^ term_to_unicode b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ "}"
      | App (App (Const c, a), b) => named_application c c (term_to_unicode a ^ ", " ^ term_to_unicode b)
      | App (Const c, x) => named_application c c (term_to_unicode x)
      | App (e1, e2) => application_delimiter "(" ^ term_to_unicode e1 ^ " " ^ term_to_unicode e2 ^ application_delimiter ")"

  and paren_quant (t: Term) : string =
    if is_quantified t then "(" ^ term_to_unicode t ^ ")"
    else term_to_unicode t

  fun term_to_ansii (t: Term) : string =
    case t of
        Universe i => largeTypeWord ^ "_" ^ Int.toString i
      | SmallUniverse i => smallTypeWord ^ "_" ^ Int.toString i
      | TProp => "Prop"
      | TSet => term_constant "SetSort" "Set"
      | TClass => "Class"
      | TNat => "Nat"
      | Var x => term_variable x
      | Const "EmptySet" => "EmptySet"
      | Const "omega" => "omega"
      | Const "False" => term_constant "False" "Void"
      | Const "True" => term_constant "True" "Unit"
      | Const c => term_constant c c
      | NatLit n => Int.toString n
      | Succ n => "succ(" ^ term_to_ansii n ^ ")"
      | App (App (Const "In", x), y) =>
          "(" ^ term_to_ansii x ^ " in " ^ term_to_ansii y ^ ")"
      | App (App (Const "Subset", x), y) =>
          "(" ^ term_to_ansii x ^ " c= " ^ term_to_ansii y ^ ")"
      | App (App (Const "Iff", a), b) =>
          "(" ^ paren_quant_ansii a ^ (" " ^ #ascii (#iffTy v2TypeSymbols) ^ " ") ^ paren_quant_ansii b ^ ")"
      | App (Const "Set", x) =>
          named_application "Set" "set" (term_to_ansii x)
      | App (Const "Proper", x) =>
          named_application "Proper" "proper" (term_to_ansii x)
      | App (Const "Ord", x) =>
          named_application "Ord" "Ord" (term_to_ansii x)
      | App (Const "Trans", x) =>
          named_application "Trans" "Tr" (term_to_ansii x)
      | App (Const "Ind", x) =>
          named_application "Ind" "Ind" (term_to_ansii x)
      | App (Const "Func", x) =>
          named_application "Func" "function" (term_to_ansii x)
      | Id (_, x, y) =>
          "(" ^ term_to_ansii x ^ " = " ^ term_to_ansii y ^ ")"
      | Pi ("_", a, Const "False") =>
          "(" ^ paren_quant_ansii a ^ " -> Void)"
      | Pi ("_", a, b) =>
          "(" ^ paren_quant_ansii a ^ " -> " ^ term_to_ansii b ^ ")"
      | Pi (x, a, b) =>
          term_binder x ("Pi(") (":" ^ term_to_ansii a ^ "), ") (fn () => term_to_ansii b)
      | Sigma ("_", a, b) =>
          "(" ^ paren_quant_ansii a ^ " * " ^ paren_quant_ansii b ^ ")"
      | Sigma (x, a, b) =>
          term_binder x ("Sigma(") (":" ^ term_to_ansii a ^ "), ") (fn () => term_to_ansii b)
      | Lam (x, a, body) =>
          term_binder x ("(fun (") (":" ^ term_to_ansii a ^ "). ") (fn () => term_to_ansii body ^ ")")
      | Pair (e1, e2) =>
          "<" ^ term_to_ansii e1 ^ ", " ^ term_to_ansii e2 ^ ">"
      | Fst e => "fst(" ^ term_to_ansii e ^ ")"
      | Snd e => "snd(" ^ term_to_ansii e ^ ")"
      | Transport (a, p, x, y, e, px) =>
          "transport(" ^ String.concatWith ", " (List.map term_to_ansii [a, p, x, y, e, px]) ^ ")"
      | TSum (a, b) => "Sum(" ^ String.concatWith ", " (List.map term_to_ansii [a, b]) ^ ")"
      | InL (a, b, x) => "inl(" ^ String.concatWith ", " (List.map term_to_ansii [a, b, x]) ^ ")"
      | InR (a, b, x) => "inr(" ^ String.concatWith ", " (List.map term_to_ansii [a, b, x]) ^ ")"
      | SumRec (a, b, p, l, r, v) => "sum_rec(" ^ String.concatWith ", " (List.map term_to_ansii [a, b, p, l, r, v]) ^ ")"
      | TW (a, b) => "W(" ^ String.concatWith ", " (List.map term_to_ansii [a, b]) ^ ")"
      | Sup (a, b, x, s) => "sup(" ^ String.concatWith ", " (List.map term_to_ansii [a, b, x, s]) ^ ")"
      | WRec (a, b, p, e, t) => "wrec(" ^ String.concatWith ", " (List.map term_to_ansii [a, b, p, e, t]) ^ ")"
      | TTree a => "Tree(" ^ String.concatWith ", " (List.map term_to_ansii [a]) ^ ")"
      | Leaf (a, x) => "leaf(" ^ String.concatWith ", " (List.map term_to_ansii [a, x]) ^ ")"
      | Branch (a, l, r) => "branch(" ^ String.concatWith ", " (List.map term_to_ansii [a, l, r]) ^ ")"
      | TreeRec (a, p, l, b, t) => "tree_rec(" ^ String.concatWith ", " (List.map term_to_ansii [a, p, l, b, t]) ^ ")"
      | TList a => "List(" ^ term_to_ansii a ^ ")"
      | Nil a => "nil(" ^ term_to_ansii a ^ ")"
      | Cons (a, h, t) => "cons(" ^ String.concatWith ", " (List.map term_to_ansii [a, h, t]) ^ ")"
      | ListRec (a, p, b, st, t) => "list_rec(" ^ String.concatWith ", " (List.map term_to_ansii [a, p, b, st, t]) ^ ")"
      | Refl x => "refl(" ^ term_to_ansii x ^ ")"
      | NatRec (p, b, s, tr) =>
          "nat_rec(" ^ term_to_ansii p ^ ", " ^ term_to_ansii b ^ ", " ^ term_to_ansii s ^ ", " ^ term_to_ansii tr ^ ")"
      | Let (x, ty, e1, e2) =>
          term_binder x ("let ") (":" ^ term_to_ansii ty ^ " = " ^ term_to_ansii e1 ^ " in ") (fn () => term_to_ansii e2)
      | App (Const "Power", x) => named_application "Power" "Power" (term_to_ansii x)
      | App (Const "Union", x) => named_application "Union" "Union" (term_to_ansii x)
      | App (Const "Inter", x) => named_application "Inter" "Inter" (term_to_ansii x)
      | App (Const "Singleton", x) => "{" ^ term_to_ansii x ^ "}"
      | App (Const "DunaevPr1", x) => named_application "DunaevPr1" "pr1" (term_to_ansii x)
      | App (Const "DunaevPr2", x) => named_application "DunaevPr2" "pr2" (term_to_ansii x)
      | App (Const "Card", x) => named_application "Card" "Card" (term_to_ansii x)
      | App (Const "CardOf", x) => named_application "CardOf" "CardOf" (term_to_ansii x)
      | App (Const "ClassUniverse", x) => named_application "ClassUniverse" "class-universe" (term_to_ansii x)
      | App (Const "Universe", x) => named_application "Universe" "universe" (term_to_ansii x)
      | App (Const "SuccOrd", x) => named_application "SuccOrd" "SuccOrd" (term_to_ansii x)
      | App (Const "choice", x) => named_application "choice" "choice" (term_to_ansii x)
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_ansii a ^ " u+ " ^ term_to_ansii b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_ansii a ^ " n* " ^ term_to_ansii b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ "}"
      | App (App (Const c, a), b) => named_application c c (term_to_ansii a ^ ", " ^ term_to_ansii b)
      | App (Const c, x) => named_application c c (term_to_ansii x)
      | App (e1, e2) => application_delimiter "(" ^ term_to_ansii e1 ^ " " ^ term_to_ansii e2 ^ application_delimiter ")"

  and paren_quant_ansii (t: Term) : string =
    if is_quantified t then "(" ^ term_to_ansii t ^ ")"
    else term_to_ansii t
end;

fun pad3 (n: int) : string =
  if n < 10 then "00" ^ Int.toString n
  else if n < 100 then "0" ^ Int.toString n
  else Int.toString n;

(* Typing colons (A:Prop), (x:Class), (p:(A /\ B)) must always be rendered as ':' and never replaced by membership *)
fun wrap_dual_colons s = s;

fun nbg_section_for_id (id: int) =
  if id <= 19 then
    ("nbg-sec-1", "1. Propositional &amp; Constructive Logic (NBG-001&ndash;NBG-019)",
     "Lambda-term proofs of propositional axiom schemas and foundational combinators.")
  else if id <= 30 then
    ("nbg-sec-2", "2. Dependent Quantification &amp; Identity Types (NBG-020&ndash;NBG-030)",
     ("Dependent product (Pi), dependent sum (Sigma), and Martin-L" ^ g_latin_small_o_with_diaeresis ^ ("f identity type theorems in " ^ nameMKTD3 ^ "-theory.")))
  else if id <= 64 then
    ("nbg-sec-3", "3. NBG/MK Set &amp; Class Foundations, Ordinals &amp; Dunaev Pairs (NBG-031&ndash;NBG-064)",
     "Sethood, proper classes, Russell's paradox, ordinals, omega, Dunaev tagged pairs, cardinals, and Tarski universes.")
  else
    ("nbg-sec-4", "4. Extended Set-Theoretic Algebra, Families &amp; Dependent Projections (NBG-065&ndash;NBG-239)",
     "Derived theorems for unions, intersections, singletons, unordered pairs, Sigma/Pi projections, and Dunaev beta-laws.");

(* [WHY] VerifiedTheorems.axiomsUsed collects every Ax*, Plan* and Def* constant of the proof
   term.  Definitions are not axioms, so Def* constants are shown in their own
   "Definitions Used" row/line (operator, 2026-11-24). *)
fun nbg_axioms_and_defs_used (th: VerifiedTheorems.TheoremRecord) : string list * string list =
  List.partition (fn c => not (String.isPrefix "Def" c)) (VerifiedTheorems.axiomsUsed th);

fun nbg_names_html (empty: string) (xs: string list) : string =
  case xs of
      [] => htSpanA [htAttr "class" "text-muted"] empty
    | _ => String.concatWith ", " (List.map (fn a => htCode (html_escape a)) xs);

fun nbg_names_plain (empty: string) (xs: string list) : string =
  case xs of [] => empty | _ => String.concatWith ", " xs;

fun render_nbg_axioms_used (th: VerifiedTheorems.TheoremRecord) =
  nbg_names_html "(none &mdash; pure &lambda;-term)" (#1 (nbg_axioms_and_defs_used th));

fun render_nbg_defs_used (th: VerifiedTheorems.TheoremRecord) =
  nbg_names_html "(none)" (#2 (nbg_axioms_and_defs_used th));

fun render_nbg_axioms_used_plain (th: VerifiedTheorems.TheoremRecord) =
  nbg_names_plain "(none -- pure lambda-term)" (#1 (nbg_axioms_and_defs_used th));

fun render_nbg_defs_used_plain (th: VerifiedTheorems.TheoremRecord) =
  nbg_names_plain "(none)" (#2 (nbg_axioms_and_defs_used th));

fun render_nbg_row (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt = #statement th
    val prog = #proofProgram th
    val pkind = VerifiedTheorems.proofKind th
    val (kind_label, b_class) =
      case pkind of
          VerifiedTheorems.Derived => (("Derived Theorem (" ^ g_greek_small_lamda ^ "-Proof)"), "badge-theorem")
        | VerifiedTheorems.Definitional => ("Conservative Definition", "badge-def")
        | VerifiedTheorems.Axiomatic => ("Irreducible MK/NBG Axiom", "badge-axiom")
    val ver_status =
      case VerifiedTheorems.verifyTheorem th of
          VerifiedTheorems.Verified _ =>
            (if id = 3 then
               case (VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta,
                     VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta_equiv) of
                   (VerifiedTheorems.Verified _, VerifiedTheorems.Verified _) =>
                     (htSpanA [htAttr "class" "ansi-bold-green"] ("Mechanically Type-Checked (DependentTypeChecker.check; both expanded &amp; " ^ g_greek_small_eta ^ "-reduced fst forms verified equal via refl)"))
                 | _ => (htSpanA [htAttr "class" "ansi-bold-red"] ("FAILED: thm_a03 eta equivalence check"))
             else
               (htSpanA [htAttr "class" "ansi-bold-green"] ("Mechanically Type-Checked (DependentTypeChecker.check)")))
        | VerifiedTheorems.VerificationFailed {error, ...} => htSpanA [htAttr "class" "ansi-bold-red"] ("FAILED: " ^ html_escape error)
    fun program print separator () =
      if id = 3 then print prog ^ separator ^ print VerifiedTheorems.thm_03_A03_eta_prog
      else print prog
    val stmt_html = linked_term false (fn () => term_to_unicode stmt)
    val stmt_latex = linked_term true (fn () => term_to_unicode stmt)
    val stmt_ansii_html = linked_term false (fn () => term_to_ansii stmt)
    val prog_html = linked_term false (program term_to_unicode (" " ^ g_identical_to ^ " "))
    val prog_latex = linked_term true (program term_to_unicode (" " ^ g_identical_to ^ " "))
    val prog_ansii_html = linked_term false (program term_to_ansii " === ")
    val raw_ast = html_escape (DependentSyntax.termToString stmt)
    val badge0 = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a proposition or type as written (an expression)"] "1")
  in
    "      " ^ htTrA [htAttr "id" ("item-" ^ num_str), htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htAA [htAttr "href" ("#item-" ^ num_str), htAttr "class" "num-anchor"] num_str) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Identifier" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (htCode (html_escape name)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" ("badge " ^ b_class)] kind_label) ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ stmt_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0 ^ "\\(" ^ stmt_latex ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ htCode stmt_ansii_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ prog_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0 ^ "\\(" ^ prog_latex ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ htCode prog_ansii_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("SML Kernel AST") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htCode raw_ast) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Verification" ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] ver_status ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Axioms Used") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (render_nbg_axioms_used th) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Definitions Used") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (render_nbg_defs_used th) ^ "\n            ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
  end;

fun group_nbg_theorems thms =
  let
    fun add_to_sec sec_id sec_title sec_desc row [] =
          [(sec_id, sec_title, sec_desc, [row])]
      | add_to_sec sec_id sec_title sec_desc row ((id, t, d, rows) :: rest) =
          if id = sec_id then (id, t, d, rows @ [row]) :: rest
          else (id, t, d, rows) :: add_to_sec sec_id sec_title sec_desc row rest
    fun loop [] acc = acc
      | loop (th :: rest) acc =
          let
            val (sec_id, sec_title, sec_desc) = nbg_section_for_id (#id th)
            val row_html = render_nbg_row th
          in
            loop rest (add_to_sec sec_id sec_title sec_desc row_html acc)
          end
  in
    loop thms []
  end;

fun render_nbg_sections grouped =
  let
    fun render_one (sec_id, sec_title, sec_desc, rows) =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sec_id] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 sec_title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] sec_desc ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] ("Record details") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    String.concat (List.map render_one grouped)
  end;

(* [WHY] #8114: the one axiom list of MKTD1 and MKTD3 on the website, generated from the tables in
   verified_theorems.ML (mktd1AxiomRules, mktdAxiomTable, eliminablePostulates,
   mktd3PostulateTable); the same data as docs/MKTD3_AXIOM_FOOTPRINT.txt. *)
fun render_axiom_table_section () =
  let
    fun row cells = "        " ^ htTr (String.concat (List.map (fn c => htTd c) cells)) ^ "\n"
    fun head cells = htThead (htTr (String.concat (List.map (fn c => htTh c) cells)))
    fun table hd rows =
      htDivA [htAttr "class" "table-container"]
        (htTableA [htAttr "class" "section-external-table"] (head hd ^ htTbody ("\n" ^ String.concat rows)))
    val t1 = table [(nameMKTD1 ^ " kernel axiom rule"), (nameMKTD3 ^ " counterpart")]
      (List.map (fn (r, c) => row [htCode r, html_escape c]) VerifiedTheorems.mktd1AxiomRules)
    val t2 = table [(nameMKTD3 ^ " postulate"), (nameMKTD1 ^ " entry"), "Relation"]
      (List.map (fn (n, m1, note) => row [htCode n, html_escape m1, html_escape note]) VerifiedTheorems.mktdAxiomTable)
    val t3 = table [(nameMKTD3 ^ " postulate"), "Kind", "Note"]
      (List.map (fn (n, _) => row [htCode n, "eliminable", "a closed proof from the other postulates, re-checked at load time"])
         VerifiedTheorems.eliminablePostulates @
       List.map (fn (n, k, note) => row [htCode n, html_escape k, html_escape note]) VerifiedTheorems.mktd3PostulateTable)
  in
    "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "axiom-table"]
      ("\n    " ^ htDivA [htAttr "class" "section-header"]
         (htH2 ("One axiom list for " ^ nameMKTD1 ^ " and " ^ nameMKTD3) ^
          htPA [htAttr "class" "section-desc"]
            (("Every primitive axiom rule of the " ^ nameMKTD1 ^ " kernel with its " ^ nameMKTD3 ^ " counterpart; the class-theory axioms postulated in " ^ nameMKTD3 ^ "; and every other " ^ nameMKTD3 ^ " postulate with its kind. A theorem of kind ") ^ htCode "theorem" ^ (" is a theorem of " ^ nameMKTD1 ^ " that " ^ nameMKTD3 ^ " assumes until it is derived there. The program refuses to load with an unclassified postulate, and the gate fails on an " ^ nameMKTD1 ^ " kernel axiom without a row."))) ^
       "\n    " ^ t1 ^ "\n    " ^ t2 ^ "\n    " ^ t3 ^ "\n  ") ^ "\n"
  end

fun thm_to_json (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt_uni = term_to_unicode (#statement th)
    val prog_uni =
      if id = 3 then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
    val axms_json =
      "[" ^ String.concatWith ", " (List.map (fn a => "\"" ^ json_escape a ^ "\"") (VerifiedTheorems.axiomsUsed th)) ^ "]"
  in
    "    {\n" ^
    "      \"id\": " ^ Int.toString id ^ ",\n" ^
    "      \"num\": \"" ^ json_escape num_str ^ "\",\n" ^
    "      \"name\": \"" ^ json_escape name ^ "\",\n" ^
    "      \"kind\": \"" ^ json_escape kind_str ^ "\",\n" ^
    "      \"checker\": \"DependentTypeChecker.check\",\n" ^
    "      \"statement_unicode\": \"" ^ json_escape stmt_uni ^ "\",\n" ^
    "      \"proof_unicode\": \"" ^ json_escape prog_uni ^ "\",\n" ^
    "      \"axioms_used\": " ^ axms_json ^ ",\n" ^
    "      \"statement_ast\": \"" ^ json_escape (DependentSyntax.termToString (#statement th)) ^ "\"\n" ^
    "    }"
  end;

fun thm_to_markdown (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt_uni = term_to_unicode (#statement th)
    val stmt_ansii = term_to_ansii (#statement th)
    val prog_uni =
      if id = 3 then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
  in
    "### " ^ num_str ^ " `" ^ name ^ "` (" ^ kind_str ^ ")\n\n" ^
    "- **Identifier:** `" ^ name ^ "` (`" ^ num_str ^ "`, kind: `" ^ kind_str ^ "`)\n" ^
    "- **Statement (Unicode):** `" ^ stmt_uni ^ "`\n" ^
    "- **Statement (ASCII):** `" ^ stmt_ansii ^ "`\n" ^
    "- **Proof Term:** `" ^ prog_uni ^ "`\n" ^
    "- **Axioms Used:** `" ^ render_nbg_axioms_used_plain th ^ "`\n" ^
    "- **Definitions Used:** `" ^ render_nbg_defs_used_plain th ^ "`\n\n"
  end;

fun thm_to_plain_text (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt_uni = term_to_unicode (#statement th)
    val prog_uni =
      if id = 3 then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
  in
    "[" ^ num_str ^ " / " ^ name ^ "] (" ^ kind_str ^ ")\n" ^
    "  Name:        " ^ name ^ "\n" ^
    "  Statement:   " ^ stmt_uni ^ "\n" ^
    "  Proof Term:  " ^ prog_uni ^ "\n" ^
    "  Axioms Used: " ^ render_nbg_axioms_used_plain th ^ "\n" ^
    "  Definitions Used: " ^ render_nbg_defs_used_plain th ^ "\n\n"
  end;


(* ---------------- MKTD3 outline (operator 2026-12-05) ----------------
   [WHY] Companion of the MKTD1 outline (html_generator.ML, outline_mktd1.html): one compact list in the
   look of the old terminal demo. Rows: every record of allTheorems (number, kind, name, statement),
   then every postulate of globalTheoremContext (P.n, kind from its classification, name, type).
   MKTD3 rules carry no side conditions; the last column names the postulate's classification. *)
fun outline2_pad (n: int) (s: string) : string =
  if String.size s >= n then s ^ " " else s ^ CharVector.tabulate (n - String.size s, fn _ => #" ");

val schemeWord = "Scheme";

(* the colour class and rank of a kind are those of its first word ("Thm Scheme": Thm) *)
fun outline2_base_kind kind = case String.tokens Char.isSpace kind of k :: _ => k | [] => kind;

fun outline2_rows () =
  let
    fun recRow (th: VerifiedTheorems.TheoremRecord) =
      let
        val kind =
          case VerifiedTheorems.proofKind th of
              VerifiedTheorems.Derived => "Thm"
            | VerifiedTheorems.Definitional => "Def"
            | VerifiedTheorems.Axiomatic => "Axm"
        (* [WHY] operator 2026-12-09: a record with type or symbol parameters is a scheme of
           MKTD2, shown as "Thm Scheme", "Axm Scheme", ... *)
        val shown = if MKTD2Classification.isScheme (#name th) then kind ^ " " ^ schemeWord else kind
      in
        ("NBG-" ^ pad3 (#id th), shown, #name th, #statement th,
         References.recordPage (#name th), if kind <> "Thm" then "" else
           case List.filter (fn n => VerifiedTheorems.postulateClass n = SOME "theorem")
                            (VerifiedTheorems.irreducibleAxiomsUsed th) of
             [] => "proof program"
           | names => "proof program assumes " ^ String.concatWith ", " names)
      end
    fun postRow (d: References.declaration) =
      let
        (* [WHY] a constant whose type is a sort declares a type (Class, Nat, True, ...): kind
           Typ, the outline's first section (operator 2026-12-08) *)
        fun isSort (DependentSyntax.Universe _) = true
          | isSort (DependentSyntax.SmallUniverse _) = true
          | isSort DependentSyntax.TProp = true
          | isSort (DependentSyntax.Pi (_, _, b)) = family b
          | isSort _ = false
        (* a type family such as ListW : LargeType_0 -> LargeType_0 is a type too (operator 2026-12-09:
           "outlines need to contain datatypes"); a predicate (codomain Prop) stays a constant *)
        and family (DependentSyntax.Universe _) = true
          | family (DependentSyntax.SmallUniverse _) = true
          | family (DependentSyntax.Pi (_, _, b)) = family b
          | family _ = false
        val kind = case #kind d of
                     References.Constant => if isSort (#statement d) then "Typ" else "Con"
                   | References.Former => "Typ"
                   | References.Postulate => "Pst" | _ => "Axm"
      in (#number d, kind, #name d, #statement d, #href d, #note d) end
  in
    map recRow (#records index) @ map postRow (#declarations index)
  end;

fun outline2_plain rows : string =
  String.concat (List.map (fn (num, kind, name, st, _, note) =>
    outline2_pad 9 num ^ outline2_pad 4 kind ^ name ^ (if note = "" then "" else "   [" ^ note ^ "]") ^ "\n" ^
    "           " ^ term_to_unicode st ^ "\n") rows);

fun outline2_html rows : string =
  String.concat (List.map (fn (num, kind, name, st, href, note) =>
    htSpanA [htAttr "class" "ol-num"] (outline2_pad 9 num) ^
    htSpanA [htAttr "class" ("ol-kind ol-" ^ outline2_base_kind kind)] (outline2_pad 4 kind) ^
    htAA [htAttr "class" "ol-name", htAttr "href" href] (html_escape name) ^
    (if note = "" then "" else "   " ^ htSpanA [htAttr "class" "ol-side"] ("[" ^ html_escape note ^ "]")) ^ "\n" ^
    "           " ^ linked_term false (fn () => term_to_unicode st) ^ "\n") rows);

fun write_both rel_path content =
  let
    val _ = write_file (generated_out_dir ^ "/" ^ rel_path)
      (if String.isSuffix ".html" rel_path then theory_html InMKTD3 false content else content)
  in
    ()
  end;



val _ =
  let
    val counts = VerifiedTheorems.countProofKinds ()
    val (verified_cnt, total_cnt) = VerifiedTheorems.countVerified ()
    val stats_summary =
      Int.toString verified_cnt ^ "/" ^ Int.toString total_cnt ^ " Mechanically Type-Checked Records (" ^
      Int.toString (#derived counts) ^ " Derived Theorems, " ^
      Int.toString (#definitional counts) ^ " Conservative Definitions, " ^
      Int.toString (#axiomatic counts) ^ " Irreducible MK/NBG Axioms)."

    val grouped = group_nbg_theorems VerifiedTheorems.allTheorems
    (* [WHY] #8086 (operator 2026-12-04): nbg_library.html lists names and links to one page per
       section (mktd3_<section>.html) that carries the full linked formulas. The section pages sit
       next to nbg_library.html because the formula links are relative to generated/. *)
    fun section_page sid = "mktd3_" ^ sid ^ ".html"
    fun index_item (th: VerifiedTheorems.TheoremRecord) =
      let
        val num_str = "NBG-" ^ pad3 (#id th)
        val (sid, _, _) = nbg_section_for_id (#id th)
      in
        (sid, "      " ^ htLiA [htAttr "id" ("item-" ^ num_str), htAttr "class" "index-item"]
                (htCode num_str ^ " " ^
                 htAA [htAttr "href" (section_page sid ^ "#item-" ^ num_str)] (htCode (html_escape (#name th))) ^ " " ^
                 html_escape (VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th))) ^ "\n")
      end
    val items = List.map index_item VerifiedTheorems.allTheorems
    val index_html = String.concat (List.map (fn (sid, stitle, sdesc, _) =>
        "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sid]
          ("\n    " ^ htH2 (stitle ^ " " ^ htAA [htAttr "href" (section_page sid)] "(with formulas)") ^
           "\n    " ^ htPA [htAttr "class" "section-desc"] sdesc ^
           "\n    " ^ htUlA [htAttr "class" "entry-index"]
             ("\n" ^ String.concat (List.map #2 (List.filter (fn (s, _) => s = sid) items)) ^ "    ") ^ "\n  ") ^ "\n")
      grouped)
    val body_html = htP ("At generation time: " ^ stats_summary) ^ render_axiom_table_section () ^ index_html

    fun make_page (title_str, sub_str, body_html) =
      htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/dependent_syntax.ML,\n                   set_theory_prover/program/dependent_eval.ML,\n                   set_theory_prover/program/dependent_typechecker.ML,\n                   set_theory_prover/program/verified_theorems.ML\n     Generator:    set_theory_prover/program/nbg_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use nbg_html_generator.ML\n" ^ htCommentClose ^ "\n" ^ htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"] ("\n" ^ htHead ("\n  " ^ htMetaA [htAttr "charset" "UTF-8"] ^ "\n  " ^ htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^ "\n  " ^ htTitle title_str ^ "\n  " ^ htScript ("\n    window.MathJax = {\n      tex: {\n        inlineMath: [['\\\\(', '\\\\)']],\n        displayMath: [['\\\\[', '\\\\]']],\n        packages: {'[+]': ['ams', 'color', 'noerrors', 'noundefined']}\n      },\n      startup: { typeset: true }\n    };\n  ") ^ "\n  " ^ htScriptA [htAttr "id" "MathJax-script", htFlag "async", htAttr "src" "https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"] "" ^ "\n  " ^ pages_css_link "" ^ "\n  " ^ formula_display_assets "" ^ "\n") ^ "\n" ^ htBodyA [htAttr "class" "mode-unicode hide-ansii"] ("\n  " ^ htHeader ("\n    " ^ htDivA [htAttr "class" "header-inner"] ("\n      " ^ page_provenance_html {generator = "set_theory_prover/program/nbg_html_generator.ML", sources_html = htCode "verified_theorems.ML", rel_root = ""} ^ "\n      " ^ htNavA [htAttr "class" "nav-bar"] ("\n        " ^ htAA [htAttr "class" "nav-link obelisk-portal-link", htAttr "href" "../index.html"] ("Obelisk Portal") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (outline_mktd2_stem ^ ".html")] (nameMKTD2 ^ " Outline") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "outline_mktd3.html"] (nameMKTD3 ^ " Outline") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "nbg_library.html"] nameMKTD3 ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "assistant2.html"] "Reference index" ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "symbols.html"] ("Symbol &amp; Type Index") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "nbg_library.json"] ("NBG JSON DB") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "../repl.html"] ("Interactive REPL") ^ "\n      ") ^ "\n      " ^ htH1 title_str ^ "\n      " ^ htPA [htAttr "class" "subtitle"] ((nameMKTD3 ^ " &middot; ") ^ sub_str) ^ "\n      " ^ htDivA [htAttr "class" "controls-bar"] ("\n        " ^ htDivA [htAttr "class" "control-group"] ("\n          " ^ htSpanA [htAttr "class" "control-label"] ("Formula Display:") ^ "\n          " ^ formula_toggle_button ("latex", "Hide LaTeX", false) ^ "\n          " ^ formula_toggle_button ("unicode", "Hide Unicode", false) ^ "\n          " ^ formula_toggle_button ("ansii", "Hide ASCII", true) ^ "\n        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htMain ("\n" ^ body_html ^ "  ") ^ "\n") ^ "\n") ^ "\n"

    val nbg_html = make_page (
      (nameMKTD3 ^ " library"),
      ("Generated directly from " ^ htCode "set_theory_prover/program/verified_theorems.ML" ^ " via " ^ htCode "nbg_html_generator.ML" ^ " for " ^ htStrong nameMKTD3 ^ ". Each record in this index is checked by " ^ htCode "DependentTypeChecker.check" ^ " (" ^ htCode "program/dependent_typechecker.ML" ^ "); " ^ htCode ".nbg" ^ " surface files and " ^ htCode "VariantBridge" ^ " proof programs are checked by " ^ htCode "NBGCompiler.typeCheck" ^ " (" ^ htCode "program/nbg_compiler.ML" ^ "). Formulas are types: implications are function spaces, quantifiers are dependent products and sums (Pi, Sigma), and proofs are lambda-terms."),
      body_html
    )
    val json_str =
      "{\n" ^
      "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/nbg_html_generator.ML from verified_theorems.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
      "  \"generator\": \"set_theory_prover/program/nbg_html_generator.ML\",\n" ^
      "  \"source\": \"set_theory_prover/program/verified_theorems.ML\",\n" ^
      "  \"checker\": \"DependentTypeChecker.check (program/dependent_typechecker.ML)\",\n" ^
      "  \"regeneration_command\": \"cd /botworkspace/set_theory_prover/program && poly -q --use export_theory_db.ML\",\n" ^
      "  \"total_count\": " ^ Int.toString total_cnt ^ ",\n" ^
      "  \"verified_count\": " ^ Int.toString verified_cnt ^ ",\n" ^
      "  \"derived_count\": " ^ Int.toString (#derived counts) ^ ",\n" ^
      "  \"definitional_count\": " ^ Int.toString (#definitional counts) ^ ",\n" ^
      "  \"axiomatic_count\": " ^ Int.toString (#axiomatic counts) ^ ",\n" ^
      "  \"theorems\": [\n" ^
      String.concatWith ",\n" (List.map thm_to_json VerifiedTheorems.allTheorems) ^ "\n" ^
      "  ]\n" ^
      "}\n"

    val _ = (OS.FileSys.mkDir generated_out_dir handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/data") handle _ => ())
    val md_str =
      htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/dependent_syntax.ML,\n                   set_theory_prover/program/dependent_eval.ML,\n                   set_theory_prover/program/dependent_typechecker.ML,\n                   set_theory_prover/program/verified_theorems.ML\n     Generator:    set_theory_prover/program/nbg_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use nbg_html_generator.ML\n" ^ htCommentClose ^ ("\n\n# " ^ nameMKTD3 ^ " library\n\nAgent-friendly Markdown edition generated directly from `set_theory_prover/program/verified_theorems.ML` via `nbg_html_generator.ML` for **" ^ nameMKTD3 ^ "**.\n\n- **At generation time:** ") ^ stats_summary ^ ("\n- **Machine-Readable JSON Database:** [nbg_library.json](nbg_library.json)\n- **" ^ nameMKTD1 ^ ": all entries (Markdown):** [") ^ entries_stem ^ ".md](" ^ entries_stem ^ ".md)\n\n" ^ String.concat (List.map thm_to_markdown VerifiedTheorems.allTheorems)
    val plain_str =
      "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "# Source: set_theory_prover/program/verified_theorems.ML\n" ^
      "# Generator: set_theory_prover/program/nbg_html_generator.ML\n" ^
      "# Summary: " ^ stats_summary ^ "\n\n" ^
      String.concat (List.map thm_to_plain_text VerifiedTheorems.allTheorems)
    val _ = write_both "assistant2.html" (make_page (nameMKTD3, "Reference index",
      htUl (String.concat (map (fn (href, label) => htLi (htAA [htAttr "href" href] label))
        [("outline_mktd3.html", "Outline"), ("nbg_library.html", "Index entries"),
         ("symbols/index.html", "Symbol index")]))))
    val _ = write_both "nbg_library.html" nbg_html
    val _ = List.app remove_generated retired_outputs
    val _ = write_both pages_css_file pages_css
    val _ = List.app (fn (sid, stitle, sdesc, rows) =>
        write_both (section_page sid)
          (make_page (stitle, sdesc ^ " " ^ htAA [htAttr "href" "nbg_library.html"] ("All " ^ nameMKTD3 ^ " entries"),
                      render_nbg_sections [(sid, stitle, sdesc, rows)]))) grouped
    val _ = write_both "nbg_library.md" md_str
    val _ = write_both "nbg_library.txt" plain_str
    val _ = write_both "nbg_library.json" json_str
    val o2rows = outline2_rows ()
    val back = htAA [htAttr "href" (outline_mktd3_stem ^ ".html")] (nameMKTD3 ^ " outline")
    fun write_record (th: VerifiedTheorems.TheoremRecord) =
      let val num = "NBG-" ^ pad3 (#id th)
          val name = #name th
          val body = render_nbg_sections [("record", "Details", "", [render_nbg_row th])] ^
            (case References.lookup name of
                 SOME {kind = References.RecordedAxiom, statement = ty, ...} => htH2 "Kernel declaration" ^ htPre
                   (html_escape name ^ " : " ^ linked_term false (fn () => term_to_unicode ty))
               | _ => "")
          val kind = VerifiedTheorems.proofKind th
          val label = (case kind of VerifiedTheorems.Derived => "Theorem"
                                  | VerifiedTheorems.Definitional => "Definition"
                                  | VerifiedTheorems.Axiomatic => "Axiom") ^
                      (if MKTD2Classification.isScheme name then " scheme " else " ")
          val system = if MKTD2Classification.inMKTD2 name then nameMKTD2 else nameMKTD3
          val derived = kind = VerifiedTheorems.Derived
          val proof = References.proofPage name
          val _ = if derived then write_both proof (make_page ("Proof of " ^ html_escape name,
            htAA [htAttr "href" (References.recordPage name)] "Theorem",
            htH2 "Checked proof" ^ htPre (linked_term false (fn () => term_to_unicode (#proofProgram th))))) else ()
      in write_both (References.recordPage name)
           (make_page (label ^ html_escape name, system ^ " &middot; " ^ num ^ " &middot; " ^ back, body ^
             (if derived then htP (htAA [htAttr "href" proof] "Checked proof") else ""))) end
    fun context_evidence name =
      case List.find (fn (n, _) => n = name) VerifiedTheorems.eliminablePostulates of
        SOME (_, proof) =>
          htH2 "Proof program" ^ htPreA [htAttr "class" "outline"]
            (linked_term false (fn () => term_to_unicode proof))
      | NONE =>
          let
            val argument =
              case name of
                "pst_cardof_omega" =>
                  SOME ("In the intended class model, CardOf takes the intersection of On with all " ^
                    "ordinal sets admitting an injection from the given class. The identity on omega " ^
                    "makes omega one of these ordinals, so the intersection is contained in omega. " ^
                    "Every ordinal below omega is a finite n. An injection of omega into n would " ^
                    "restrict to an injection of n+1 into n. This is impossible by induction: there " ^
                    "is no map from 1 to 0; given an injection from n+2 into n+1, interchange the " ^
                    "image of the last input with the last output and discard both. This leaves an " ^
                    "injection from n+1 into n. Thus every eligible ordinal contains omega as a " ^
                    "subset, by comparison of ordinals. The intersection is exactly omega.")
              | "pst_cardof_on" =>
                  SOME ("Suppose a class injection sent On into an ordinal set a. Its range is a " ^
                    "subclass of a and hence a set. On that range the inverse is single-valued, " ^
                    "so class replacement in the intended model makes its image On a set. " ^
                    "The union of a set of ordinals is an ordinal; its successor would then " ^
                    "be an ordinal strictly above every member of On, including itself. Hence " ^
                    "no ordinal set admits this injection. Membership in the intersection of " ^
                    "the eligible ordinals is therefore vacuous for every set. Intersecting " ^
                    "with On, as required by the definition of CardOf, gives On.")
              | _ => NONE
          in case argument of
               NONE => ""
             | SOME proof => htH2 "Proof in the intended class model" ^ htP proof ^
                 htP ("The " ^ nameMKTD3 ^ " context still assumes this equality. This argument is a mathematical proof in the model.") ^
                 (if name = "pst_cardof_omega" then htP (htAA
                     [htAttr "href" "proofs/lem_omega_card_eq.html"] (nameMKTD1 ^ " kernel proof of the corresponding equality"))
                  else "")
          end
    fun formula prefix t =
      htDivA [htAttr "class" "formula-unicode"] (html_escape prefix ^ linked_term false (fn () => term_to_unicode t)) ^
      htDivA [htAttr "class" "formula-latex"] ("\\(" ^ str_replace "_" "\\_" prefix ^ linked_term true (fn () => term_to_unicode t) ^ "\\)") ^
      htDivA [htAttr "class" "formula-ansii"] (htCode (html_escape prefix ^ linked_term false (fn () => term_to_ansii t)))
    fun declaration name ty = htH2 "Kernel declaration" ^ formula (name ^ " : ") ty
    fun definition NONE = ""
      | definition (SOME (th: VerifiedTheorems.TheoremRecord)) =
          htH2 "Definition" ^ formula "" (#statement th) ^
          htP (htAA [htAttr "href" (References.recordPage (#name th))] (#name th ^ " (checked proof)"))
    fun evidence links =
      let fun link (id, label) = htAA [htAttr "href" (References.recordPage id)] label
      in case map link links of [] => "" | [one] => htP one | many => htUl (String.concat (map htLi many)) end
    fun write_declaration (d: References.declaration) =
      let val body = htSectionA [htAttr "class" "entries-section"]
            ((if #explanation d = "" then "" else htP (html_escape (#explanation d))) ^ declaration (#name d) (#statement d) ^
             definition (#definition d) ^ evidence (#related d) ^ context_evidence (#name d))
      in write_both (#href d) (make_page (html_escape (#title d), #number d ^ " &middot; " ^ back, body)) end
    fun write_notation {href, title, explanation, target, related} =
      let val decl = case target of NONE => ""
                | SOME name => htP (htAA [htAttr "href" (declaration_page name)] name)
      in write_both href (make_page (title, "Notation", htSectionA [htAttr "class" "entries-section"]
           (htP explanation ^ decl ^ evidence related))) end
    fun index_list link_class entries = htUl (String.concat (map (fn (href, label) =>
      htLi (htAA [htAttr "class" link_class, htAttr "href" href] (html_escape label))) entries))
    val symbols = map (fn d => (#href d, #name d)) (#symbols index)
    val notation = map (fn n => (#href n, #title n)) (#notation index)
    val shared = map (fn stem => ("symbols/" ^ stem ^ ".html", stem)) (#shared index)
    val _ = write_both (References.symbolPage "index") (make_page ("Symbol index", nameMKTD3,
      htH2 "Kernel symbols" ^ index_list "kernel-symbol" symbols ^ htH2 "Notation" ^ index_list "sym-link" (notation @ shared)))
    val _ = List.app write_record (#records index)
    val _ = List.app write_declaration (#declarationPages index)
    val _ = List.app write_notation (#notation index)
    (* [WHY] Operator 2026-12-08: collapsible sections from program/outlines/mktd3_sections.txt
       (records by name). The kernel declarations follow the records in o2rows. Type
       declarations and constants are outline items: the spec may place one in a structure, the
       others form the leading sections "Types" and "Constants". Postulates and the axioms as declared in the kernel stay
       collapsed: the declared axioms under "Axioms", the postulates at the end. *)
    val nRecords = List.length (#records index)
    val recRows = List.take (o2rows, nRecords) and declRows = List.drop (o2rows, nRecords)
    fun row (r as (_, kind, name, _, _, _)) =
      {name = name, kind = kind, html = outline2_html [r], text = outline2_plain [r]}
    fun declsOf k = List.filter (fn (_, kind, _, _, _, _) => kind = k) declRows
    val tree0 = outline_tree {spec = read_outline_spec "mktd3_sections.txt",
                              items = List.map row recRows @ List.map row (declsOf "Typ" @ declsOf "Con"),
                              lemmas = [], owner = fn _ => NONE, extra = fn _ => NONE}
    (* the declared axioms share their names with the records: the namespace "kernel" keeps
       their anchors distinct (kernel__axm_...) *)
    fun collapsed (title, st, rs) =
      OlSection {title = title, expanded = true, namespace = st,
                 children = List.map (fn r => OlItem (row r, [])) rs}
    val declaredAxioms = collapsed ("Axioms as declared in the kernel", SOME "kernel", declsOf "Axm")
    val tree =
      List.map (fn OlSection (s as {title = "Axioms", children, ...}) =>
                     OlSection {title = #title s, expanded = #expanded s, namespace = #namespace s,
                                children = children @ [declaredAxioms]}
                 | n => n) tree0 @
      [collapsed ("Postulates", NONE, declsOf "Pst")]
    val _ = write_both (outline_mktd3_stem ^ ".txt")
              ((nameMKTD3 ^ " Outline\n\n") ^
               "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
               "# Source: set_theory_prover/program/verified_theorems.ML\n" ^
               "# Generator: set_theory_prover/program/nbg_html_generator.ML (outline2_rows)\n" ^
               "# Columns: number, kind (Def Axm Thm; declarations: Typ Con Axm Pst), name; statement.\n" ^
               "# Sections: set_theory_prover/program/outlines/mktd3_sections.txt\n" ^
               outline_tree_text tree)
    val _ = write_both (outline_mktd3_stem ^ ".html")
              (outline_document (nameMKTD3, outline_mktd3_stem ^ ".txt", outline_tree_html tree))
    (* [WHY] #8231: the MKTD2 outline lists the records of MKTD2 and the types, type formers,
       symbols and strict constants of the shared signature, in the sections of the MKTD3 spec;
       sections left empty are dropped. Its records' pages live under generated/MKTD2/. *)
    fun recName (_, _, name, _, _, _) = name
    val recRows2 = List.filter (MKTD2Classification.inMKTD2 o recName) recRows
    fun strictDecl (_, _, name, ty, _, _) =
      case MKTD2Classification.classifyConstant ty of MKTD2Classification.NotStrict _ => false | _ => true
    val declRows2 = List.filter strictDecl (declsOf "Typ" @ declsOf "Con")
    val names2 = List.map recName (recRows2 @ declRows2)
    fun keep (OlsEntry e) = List.exists (fn n => n = e) names2
      | keep (OlsLemma _) = false
      | keep (OlsHeading _) = true
    fun prune nodes =
      List.mapPartial (fn OlSection {title, expanded, namespace, children} =>
                            (case prune children of
                               [] => NONE
                             | cs => SOME (OlSection {title = title, expanded = expanded,
                                                      namespace = namespace, children = cs}))
                        | n => SOME n) nodes
    val tree2 = prune (outline_tree {spec = List.filter keep (read_outline_spec "mktd3_sections.txt"),
                                     items = List.map row (recRows2 @ declRows2),
                                     lemmas = [], owner = fn _ => NONE, extra = fn _ => NONE})
    val _ = write_both (outline_mktd2_stem ^ ".txt")
              ((nameMKTD2 ^ " Outline\n\n") ^
               "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
               "# Source: set_theory_prover/program/verified_theorems.ML; membership: program/mktd2_classification.ML\n" ^
               "# Generator: set_theory_prover/program/nbg_html_generator.ML (outline2_rows)\n" ^
               "# Columns: number, kind (Def Axm Thm, with Scheme for a scheme; declarations: Typ Con), name; statement.\n" ^
               "# Sections: set_theory_prover/program/outlines/mktd3_sections.txt\n" ^
               outline_tree_text tree2)
    val _ = write_both (outline_mktd2_stem ^ ".html")
              (outline_document (nameMKTD2, outline_mktd2_stem ^ ".txt", outline_tree_html tree2))
    (* the entries of MKTD2: number, kind (with Scheme), name; and the same records as JSON *)
    val records2 = List.filter (fn th => MKTD2Classification.inMKTD2 (#name th)) VerifiedTheorems.allTheorems
    fun kindLabel th =
      (case VerifiedTheorems.proofKind th of
         VerifiedTheorems.Derived => "Thm" | VerifiedTheorems.Definitional => "Def" | VerifiedTheorems.Axiomatic => "Axm") ^
      (if MKTD2Classification.isScheme (#name th) then " " ^ schemeWord else "")
    val _ = write_both "mktd2_entries.html" (make_page (nameMKTD2 ^ " entries",
      Int.toString (List.length records2) ^ " of " ^ Int.toString (List.length VerifiedTheorems.allTheorems) ^
      " records of the shared library are " ^ nameMKTD2 ^ " records; each is also an " ^ nameMKTD3 ^ " record.",
      htUlA [htAttr "class" "entry-index"] (
        String.concat (List.map (fn th =>
          htLi (htCode ("NBG-" ^ pad3 (#id th)) ^ " " ^ htSpan (kindLabel th) ^ " " ^
                htAA [htAttr "href" (References.recordPage (#name th))] (htCode (html_escape (#name th))))) records2))))
    val _ = write_both "mktd2_library.json"
      ("{\n" ^
       "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/nbg_html_generator.ML from verified_theorems.ML and mktd2_classification.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
       "  \"system\": \"" ^ nameMKTD2 ^ "\",\n" ^
       "  \"total_count\": " ^ Int.toString (List.length records2) ^ ",\n" ^
       "  \"schemes\": [" ^ String.concatWith ", " (List.map (fn th => "\"" ^ #name th ^ "\"")
                                (List.filter (fn th => MKTD2Classification.isScheme (#name th)) records2)) ^ "],\n" ^
       "  \"theorems\": [\n" ^ String.concatWith ",\n" (List.map thm_to_json records2) ^ "\n  ]\n}\n")
    val _ = write_both "mktd2_index.html" (make_page (nameMKTD2, "Strict dependent types: every type is a predicate on classes",
      htP ("The records of the shared kernel that satisfy the strict rules of " ^ nameMKTD2 ^
           " (no " ^ DependentSyntax.largeTypeWord ^ " as a value, data functions only over set-elemented domains, small W arities). " ^
           "A scheme has type or symbol parameters. The other records are " ^ nameMKTD3 ^ " only.") ^
      htUl (String.concat (map (fn (href, label) => htLi (htAA [htAttr "href" href] label))
        [(outline_mktd2_stem ^ ".html", nameMKTD2 ^ " outline"), ("mktd2_entries.html", nameMKTD2 ^ " entries"),
         ("mktd2_library.json", nameMKTD2 ^ " records (JSON)"), (outline_mktd3_stem ^ ".html", nameMKTD3 ^ " outline"),
         ("../articles/mktd2_model.pdf", nameMKTD2 ^ " model and rules (PDF)")]))))
    val _ = print ("Successfully generated obeliskproofassistant.github.io/generated/{nbg_library.html,nbg_library.md,nbg_library.txt,nbg_library.json} (" ^ stats_summary ^ ")\n")
  in
    ()
  end;

val _ = publish_pages nameMKTD3 generated_out_dir;
