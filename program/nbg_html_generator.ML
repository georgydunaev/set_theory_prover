(**
  set_theory_prover/program/nbg_html_generator.ML
  Direct SML HTML, Unicode & JSON Generator for Obelisk MKTD2-system:
  MKTD2-framework Formulas-as-Types Library (`verified_theorems.ML`).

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

use "libs/unicodedefs.ML"; use "dependent_syntax.ML";
use "dependent_eval.ML";
use "dependent_typechecker.ML";
use "verified_theorems.ML";
use "html_common.ML";


(* [WHY] #8097: NBG-only entries first, then the shared table (html_common.ML).
   "in" is membership in .nbg sources, but "let ... in" on the MKTD1 pages, so it is overridden here. *)
val nbg_extra_word_symbols : (string * string * string * string) list = [
  ("in", "symbols/in-pred.html", "Class membership relation / let scope (in)", "\\in"),
  ("ValOf", "symbols/valof-op.html", "Evaluation of a function/family (ValOf, AST constructor: CpSymbol ValOf)", "\\mathsf{ValOf}"),
  ("Image", "symbols/image-op.html", "Relational image f[A] (Image, AST constructor: CpSymbol Image)", "\\mathsf{Image}"),
  ("IsSet", "symbols/set-pred.html", "Sethood predicate IsSet(x) (MKTD1 head: TpSymbol \"set\")", "\\mathsf{IsSet}"),
  ("IsProper", "symbols/proper-pred.html", "Proper class predicate IsProper (MKTD1 head: TpSymbol \"proper\")", "\\mathsf{IsProper}"),
  ("UnivV", "symbols/universal-class-const.html", "Universal class V (MKTD1 head: CpSymbol \"Sets\")", "\\mathbf{V}"),
  ("EmptySet", "symbols/emptyset-const.html", "Empty set / class (MKTD1 head: CpSymbol \"EmptySet\")", "\\emptyset"),
  ("UPair", "symbols/upair-op.html", "Unordered pair {x, y} (MKTD1 head: CpSymbol \"UPair\")", "\\mathsf{UPair}"),
  ("Singleton", "symbols/singleton-op.html", "Singleton class {x} (MKTD1 head: CpSymbol \"Singleton\")", "\\mathsf{Singleton}"),
  ("Subset", "symbols/sub-pred.html", "Subclass relation (MKTD1 head: TpSymbol \"Sub\")", "\\subseteq"),
  ("BinUnion", "symbols/binunion-op.html", "Binary union of classes (MKTD1 head: CpSymbol \"BinUnion\")", "\\cup"),
  ("BinInter", "symbols/bininter-op.html", "Binary intersection of classes (MKTD1 head: CpSymbol \"BinInter\")", "\\cap"),
  ("UnaryUnion", "symbols/bigunion-op.html", "Unary union of a class (MKTD1 head: CpSymbol \"Union\")", "\\bigcup"),
  ("UnaryInter", "symbols/biginter-op.html", "Unary intersection of a class (MKTD1 head: CpSymbol \"Inter\")", "\\bigcap"),
  ("DunaevPair", "symbols/opair-op.html", "Dunaev ordered pair / class-list cons (MKTD1 head: CpSymbol \"OPair\")", "\\mathsf{DunaevPair}"),
  ("DunaevPr1", "symbols/pr1-op.html", "First projection of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("DunaevPr2", "symbols/pr2-op.html", "Second projection of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("Omega", "symbols/omega-const.html", "Smallest successor-inductive ordinal (omega, AST constructor: CpSymbol Omega)", "\\omega"),
  ("fst", "symbols/fst-op.html", "First projection of Sigma pair (fst)", "\\mathsf{fst}"),
  ("snd", "symbols/snd-op.html", "Second projection of Sigma pair (snd)", "\\mathsf{snd}"),
  ("transport", "symbols/eq-pred.html", "Equality transport into propositions", "\\mathsf{transport}"),
  ("refl", "symbols/eq-pred.html", "Reflexivity witness of identity type (refl)", "\\mathsf{refl}"),
  ("choice", "symbols/eps-binder.html", "Global choice operator (choice, AST constructor: CpEps)", "\\mathsf{choice}"),
  ("SuccOrd", "symbols/binunion-op.html", "Ordinal successor x U {x} (SuccOrd)", "\\mathsf{SuccOrd}"),
  ("succ", "symbols/omega-const.html", "Peano successor operator (succ)", "\\mathsf{succ}"),
  ("nat_rec", "symbols/omega-const.html", "Peano natural number recursor (nat_rec)", "\\mathsf{nat\\_rec}"),
  ("CardOf", "symbols/card-op.html", "Cardinality assignment operator (CardOf, AST constructor: CpSymbol Cardinality)", "\\mathsf{CardOf}"),
  ("SymDiff", "symbols/binunion-op.html", "Symmetric difference operator A \\triangle B (SymDiff)", "\\mathrm{SymDiff}"),
  ("IdMor", "symbols/func-pred.html", "Identity morphism operator id_A (IdMor)", "\\mathrm{IdMor}"),
  ("Universe", "symbols/universe-pred.html", "Grothendieck/Tarski universe predicate (MKTD1 head: TpSymbol \"universe\")", "\\mathsf{Universe}"),
  ("True", "symbols/top-const.html", "Logical Truth (True, AST constructor: TpTop)", "\\top"),
  ("False", "symbols/bot-const.html", "Logical Falsity (False, AST constructor: TpBot)", "\\bot"),
  ("Nat", "symbols/omega-const.html", "Natural numbers sort (Nat / omega)", "\\mathsf{Nat}"),
  ("MKTD1", "symbols/theory-sort.html", "Default MKTD1-theory: Morse-Kelley + Tarski + Dunaev (MKTD1)", "\\mathsf{MKTD1}"),
  ("MKTD2", "symbols/theory-sort.html", "Default MKTD2-theory: Morse-Kelley + Tarski + Dunaev (MKTD2)", "\\mathsf{MKTD2}"),
  ("Pi", "symbols/pi-binder.html", "Dependent Product Binder (Pi)", "\\Pi"),
  ("Sigma", "symbols/sigma-binder.html", "Dependent Sum Binder (Sigma)", "\\Sigma"),
  ("fun", "symbols/lambda-binder.html", "Lambda Abstraction Binder (fun / lambda)", "\\lambda"),
  ("Power", "symbols/power-op.html", "Powerclass / Exponent operator (Power)", "\\mathcal{P}"),
  ("Union", "symbols/bigunion-op.html", "Unary union of a class (Union)", "\\bigcup"),
  ("Inter", "symbols/biginter-op.html", "Unary intersection of a class (Inter)", "\\bigcap"),
  ("omega", "symbols/omega-const.html", "Smallest successor-inductive ordinal (omega)", "\\omega"),
  ("E", "symbols/variables.html", "Bound class variable E", "E"),
  ("P", "symbols/variables.html", "Bound predicate / family variable P", "P"),
  ("S", "symbols/variables.html", "Bound class variable S", "S"),
  ("T", "symbols/variables.html", "Bound class variable or type-family variable T", "T"),
  ("r", "symbols/variables.html", "Bound class variable r", "r")
];
val word_symbols = nbg_extra_word_symbols @ shared_word_symbols;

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
  ("===", "symbols/definitional-eq.html", "Definitional / Eta Equivalence (===)", "\\equiv"),
  ("->", "symbols/func-arrow.html", "MKTD2-theory Function Space Operator", "\\rightarrow"),
  ("<->", "symbols/type-iff.html", "MKTD2-theory Type Equivalence", "\\leftrightarrow"),
  ("c=", "symbols/sub-pred.html", "Subclass relation (c=)", "\\subseteq"),
  ("u+", "symbols/binunion-op.html", "Binary union (u+)", "\\cup"),
  ("n*", "symbols/bininter-op.html", "Binary intersection (n*)", "\\cap"),
  ("*", "symbols/prod-type.html", "MKTD2-theory Non-Dependent Product Type (*)", "\\times"),
  ("[", "symbols/square-brackets.html", "Left square bracket [", "["),
  ("]", "symbols/square-brackets.html", "Right square bracket ]", "]")
];
val utf8_operators = nbg_extra_utf8_operators @ shared_utf8_operators;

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
  "class-function",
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
  if String.isPrefix "symbols/" href then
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
                       ("Class comprehension separator | in { x | " ^ gGreekKaiSymbol ^ " } (AST constructor: CpKappa, binder)"))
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
val application_delimiter = term_token (TermLink "symbols/mktd2-application.html");
fun term_constant name spelling =
  if List.exists (fn (declared, _) => declared = name) VerifiedTheorems.globalTheoremContext then
    term_token (TermLink ("mktd2_context_" ^ name ^ ".html")) spelling
  else term_token TermFree spelling;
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
        Universe i => "Type_" ^ Int.toString i
      | TProp => "Prop"
      | TSet => "Set"
      | TClass => "Class"
      | TNat => "Nat"
      | Var x => term_variable x
      | Const "EmptySet" => gEmptySet
      | Const "omega" => gGreekSmallOmega
      | Const "False" => gMathDoubleStruckDigitZero
      | Const "True" => gMathDoubleStruckDigitOne
      | Const c => term_constant c c
      | NatLit n => Int.toString n
      | Succ n => "succ(" ^ term_to_unicode n ^ ")"
      | App (App (Const "In", x), y) =>
          "(" ^ term_to_unicode x ^ (" " ^ gElementOf ^ " ") ^ term_to_unicode y ^ ")"
      | App (App (Const "Subset", x), y) =>
          "(" ^ term_to_unicode x ^ (" " ^ gSubsetOfOrEqualTo ^ " ") ^ term_to_unicode y ^ ")"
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
          "(" ^ paren_quant a ^ (" " ^ gRightwardsArrow ^ " " ^ gMathDoubleStruckDigitZero ^ ")")
      | Pi ("_", a, b) =>
          "(" ^ paren_quant a ^ (" " ^ gRightwardsArrow ^ " ") ^ term_to_unicode b ^ ")"
      | Pi (x, a, b) =>
          term_binder x ((gGreekCapPi ^ "(")) (":" ^ term_to_unicode a ^ "), ") (fn () => term_to_unicode b)
      | Sigma ("_", a, b) =>
          "(" ^ paren_quant a ^ (" " ^ gMultiplicationSign ^ " ") ^ paren_quant b ^ ")"
      | Sigma (x, a, b) =>
          term_binder x ((gGreekCapSigma ^ "(")) (":" ^ term_to_unicode a ^ "), ") (fn () => term_to_unicode b)
      | Lam (x, a, body) =>
          term_binder x (("(" ^ gGreekSmallLamda ^ "(")) (":" ^ term_to_unicode a ^ "). ") (fn () => term_to_unicode body ^ ")")
      | Pair (e1, e2) =>
          gMathLeftAngleBracket ^ term_to_unicode e1 ^ ", " ^ term_to_unicode e2 ^ gMathRightAngleBracket
      | Fst e => "fst(" ^ term_to_unicode e ^ ")"
      | Snd e => "snd(" ^ term_to_unicode e ^ ")"
      | Transport (a, p, x, y, e, px) =>
          "transport(" ^ String.concatWith ", " (List.map term_to_unicode [a, p, x, y, e, px]) ^ ")"
      | TSum (a, b) => "Sum(" ^ String.concatWith ", " (List.map term_to_unicode [a, b]) ^ ")"
      | InL (a, b, x) => "inl(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, x]) ^ ")"
      | InR (a, b, x) => "inr(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, x]) ^ ")"
      | SumRec (a, b, p, l, r, v) => "sum_rec(" ^ String.concatWith ", " (List.map term_to_unicode [a, b, p, l, r, v]) ^ ")"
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
      | App (Const "Power", x) => named_application "Power" gMathScriptCapP (term_to_unicode x)
      | App (Const "Union", x) => named_application "Union" gNAryUnion (term_to_unicode x)
      | App (Const "Inter", x) => named_application "Inter" gNAryIntersection (term_to_unicode x)
      | App (Const "Singleton", x) => "{" ^ term_to_unicode x ^ "}"
      | App (Const "DunaevPr1", x) => named_application "DunaevPr1" "pr1" (term_to_unicode x)
      | App (Const "DunaevPr2", x) => named_application "DunaevPr2" "pr2" (term_to_unicode x)
      | App (Const "Card", x) => named_application "Card" "Card" (term_to_unicode x)
      | App (Const "CardOf", x) => named_application "CardOf" "CardOf" (term_to_unicode x)
      | App (Const "Universe", x) => named_application "Universe" "universe" (term_to_unicode x)
      | App (Const "SuccOrd", x) => named_application "SuccOrd" "SuccOrd" (term_to_unicode x)
      | App (Const "choice", x) => named_application "choice" "choice" (term_to_unicode x)
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_unicode a ^ (" " ^ gUnion ^ " ") ^ term_to_unicode b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_unicode a ^ (" " ^ gIntersection ^ " ") ^ term_to_unicode b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ "}"
      | App (App (Const "DunaevPair", a), b) => term_constant "DunaevPair" "(" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ term_constant "DunaevPair" ")"
      | App (App (Const "Pair", a), b) => term_constant "Pair" "(" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ term_constant "Pair" ")"
      | App (App (Const c, a), b) => named_application c c (term_to_unicode a ^ ", " ^ term_to_unicode b)
      | App (Const c, x) => named_application c c (term_to_unicode x)
      | App (e1, e2) => application_delimiter "(" ^ term_to_unicode e1 ^ " " ^ term_to_unicode e2 ^ application_delimiter ")"

  and paren_quant (t: Term) : string =
    if is_quantified t then "(" ^ term_to_unicode t ^ ")"
    else term_to_unicode t

  fun term_to_ansii (t: Term) : string =
    case t of
        Universe i => "Type_" ^ Int.toString i
      | TProp => "Prop"
      | TSet => "Set"
      | TClass => "Class"
      | TNat => "Nat"
      | Var x => term_variable x
      | Const "EmptySet" => "EmptySet"
      | Const "omega" => "omega"
      | Const "False" => "Void"
      | Const "True" => "Unit"
      | Const c => term_constant c c
      | NatLit n => Int.toString n
      | Succ n => "succ(" ^ term_to_ansii n ^ ")"
      | App (App (Const "In", x), y) =>
          "(" ^ term_to_ansii x ^ " in " ^ term_to_ansii y ^ ")"
      | App (App (Const "Subset", x), y) =>
          "(" ^ term_to_ansii x ^ " c= " ^ term_to_ansii y ^ ")"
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
      | App (Const "Universe", x) => named_application "Universe" "universe" (term_to_ansii x)
      | App (Const "SuccOrd", x) => named_application "SuccOrd" "SuccOrd" (term_to_ansii x)
      | App (Const "choice", x) => named_application "choice" "choice" (term_to_ansii x)
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_ansii a ^ " u+ " ^ term_to_ansii b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_ansii a ^ " n* " ^ term_to_ansii b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ "}"
      | App (App (Const "DunaevPair", a), b) => term_constant "DunaevPair" "(" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ term_constant "DunaevPair" ")"
      | App (App (Const "Pair", a), b) => term_constant "Pair" "(" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ term_constant "Pair" ")"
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
     ("Dependent product (Pi), dependent sum (Sigma), and Martin-L" ^ gLatinSmallOWithDiaeresis ^ "f identity type theorems in MKTD2-theory."))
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
          VerifiedTheorems.Derived => (("Derived Theorem (" ^ gGreekSmallLamda ^ "-Proof)"), "badge-theorem")
        | VerifiedTheorems.Definitional => ("Conservative Definition", "badge-def")
        | VerifiedTheorems.Axiomatic => ("Irreducible MK/NBG Axiom", "badge-axiom")
    val ver_status =
      case VerifiedTheorems.verifyTheorem th of
          VerifiedTheorems.Verified _ =>
            (if id = 3 then
               case (VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta,
                     VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta_equiv) of
                   (VerifiedTheorems.Verified _, VerifiedTheorems.Verified _) =>
                     (htSpanA [htAttr "class" "ansi-bold-green"] ("Mechanically Type-Checked (DependentTypeChecker.check; both expanded &amp; " ^ gGreekSmallEta ^ "-reduced fst forms verified equal via refl)"))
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
    val prog_html = linked_term false (program term_to_unicode (" " ^ gIdenticalTo ^ " "))
    val prog_latex = linked_term true (program term_to_unicode (" " ^ gIdenticalTo ^ " "))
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
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sec_id] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 sec_title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] sec_desc ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] ("NBG Formulas-as-Types Record (Vertical Field Table)") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    String.concat (List.map render_one grouped)
  end;

(* [WHY] #8114: the one axiom list of MKTD1 and MKTD2 on the website, generated from the tables in
   verified_theorems.ML (mktd1AxiomRules, mktdAxiomTable, eliminablePostulates,
   mktd2PostulateTable); the same data as docs/MKTD2_AXIOM_FOOTPRINT.txt. *)
fun render_axiom_table_section () =
  let
    fun row cells = "        " ^ htTr (String.concat (List.map (fn c => htTd c) cells)) ^ "\n"
    fun head cells = htThead (htTr (String.concat (List.map (fn c => htTh c) cells)))
    fun table hd rows =
      htDivA [htAttr "class" "table-container"]
        (htTableA [htAttr "class" "section-external-table"] (head hd ^ htTbody ("\n" ^ String.concat rows)))
    val t1 = table ["MKTD1 kernel axiom rule", "MKTD2 counterpart"]
      (List.map (fn (r, c) => row [htCode r, html_escape c]) VerifiedTheorems.mktd1AxiomRules)
    val t2 = table ["MKTD2 postulate", "MKTD1 entry", "Relation"]
      (List.map (fn (n, m1, note) => row [htCode n, html_escape m1, html_escape note]) VerifiedTheorems.mktdAxiomTable)
    val t3 = table ["MKTD2 postulate", "Kind", "Note"]
      (List.map (fn (n, _) => row [htCode n, "eliminable", "a closed proof from the other postulates, re-checked at load time"])
         VerifiedTheorems.eliminablePostulates @
       List.map (fn (n, k, note) => row [htCode n, html_escape k, html_escape note]) VerifiedTheorems.mktd2PostulateTable)
  in
    "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "axiom-table"]
      ("\n    " ^ htDivA [htAttr "class" "section-header"]
         (htH2 "One axiom list for MKTD1 and MKTD2" ^
          htPA [htAttr "class" "section-desc"]
            ("Every primitive axiom rule of the MKTD1 kernel with its MKTD2 counterpart; the MKTD axioms that MKTD2 postulates; and every other MKTD2 postulate with its kind. A theorem of kind " ^ htCode "theorem" ^ " is a theorem of MKTD that MKTD2 assumes until it is derived there. The program refuses to load with an unclassified postulate, and the gate fails on an MKTD1 kernel axiom without a row.")) ^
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
        term_to_unicode (#proofProgram th) ^ (" " ^ gIdenticalTo ^ " ") ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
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
        term_to_unicode (#proofProgram th) ^ (" " ^ gIdenticalTo ^ " ") ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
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
        term_to_unicode (#proofProgram th) ^ (" " ^ gIdenticalTo ^ " ") ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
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


(* ---------------- MKTD2 outline (operator 2026-12-05) ----------------
   [WHY] Companion of the MKTD1 outline (html_generator.ML, outline_mktd1.html): one compact list in the
   look of the old terminal demo. Rows: every record of allTheorems (number, kind, name, statement),
   then every postulate of globalTheoremContext (P.n, kind from its classification, name, type).
   MKTD2 rules carry no side conditions; the last column names the postulate's classification. *)
fun outline2_pad (n: int) (s: string) : string =
  if String.size s >= n then s ^ " " else s ^ CharVector.tabulate (n - String.size s, fn _ => #" ");

fun outline2_rows () : (string * string * string * DependentSyntax.Term * string) list =
  let
    fun recRow (th: VerifiedTheorems.TheoremRecord) =
      let
        val kind =
          case VerifiedTheorems.proofKind th of
              VerifiedTheorems.Derived => "Thm"
            | VerifiedTheorems.Definitional => "Def"
            | VerifiedTheorems.Axiomatic => "Axm"
      in
        ("NBG-" ^ pad3 (#id th), kind, #name th, #statement th,
         if kind <> "Thm" then "" else
           case List.filter (fn n => VerifiedTheorems.postulateClass n = SOME "theorem")
                            (VerifiedTheorems.irreducibleAxiomsUsed th) of
             [] => "proof program"
           | names => "proof program assumes " ^ String.concatWith ", " names)
      end
    fun number _ [] = []
      | number i (x :: xs) = (i, x) :: number (i + 1) xs
    fun postRow (i, (name, ty)) =
      let
        val cls = case VerifiedTheorems.postulateClass name of SOME c => c | NONE => "constant"
        val kind = if cls = "MKTD axiom" then "Axm" else if cls = "constant" then "Con" else "Pst"
      in
        ("P." ^ Int.toString i, kind, name, ty,
          if cls = "constant" then "" else if cls = "theorem" then "theorem assumed in MKTD2"
          else cls)
      end
  in
    List.map recRow VerifiedTheorems.allTheorems @
    List.map postRow (number 1 VerifiedTheorems.globalTheoremContext)
  end;

fun outline2_plain rows : string =
  String.concat (List.map (fn (num, kind, name, st, note) =>
    outline2_pad 9 num ^ outline2_pad 4 kind ^ name ^ (if note = "" then "" else "   [" ^ note ^ "]") ^ "\n" ^
    "           " ^ term_to_unicode st ^ "\n") rows);

(* Context symbols and checked records may use the same name. Keep their pages distinct. *)
fun outline2_entry_page num name =
  (if String.isPrefix "NBG-" num then "mktd2_record_" else "mktd2_context_") ^ name ^ ".html";

fun outline2_html rows : string =
  String.concat (List.map (fn (num, kind, name, st, note) =>
    (if String.isPrefix "NBG-" num
     then htAA [htAttr "class" "ol-num", htAttr "href" ("nbg_library.html#item-" ^ num)] num ^
          CharVector.tabulate (Int.max (1, 9 - String.size num), fn _ => #" ")
     else htSpanA [htAttr "class" "ol-num"] (outline2_pad 9 num)) ^
    htSpanA [htAttr "class" ("ol-kind ol-" ^ kind)] (outline2_pad 4 kind) ^
    htAA [htAttr "class" "ol-name", htAttr "href" (outline2_entry_page num name)] (html_escape name) ^
    (if note = "" then "" else "   " ^ htSpanA [htAttr "class" "ol-side"] ("[" ^ html_escape note ^ "]")) ^ "\n" ^
    "           " ^ linked_term false (fn () => term_to_unicode st) ^ "\n") rows);

fun write_both rel_path content =
  let
    val _ = write_file (generated_out_dir ^ "/" ^ rel_path) content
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
       section (mktd2_<section>.html) that carries the full linked formulas. The section pages sit
       next to nbg_library.html because the formula links are relative to generated/. *)
    fun section_page sid = "mktd2_" ^ sid ^ ".html"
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
    val body_html = render_axiom_table_section () ^ index_html

    fun make_page (title_str, sub_str, body_html) =
      htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/dependent_syntax.ML,\n                   set_theory_prover/program/dependent_eval.ML,\n                   set_theory_prover/program/dependent_typechecker.ML,\n                   set_theory_prover/program/verified_theorems.ML\n     Generator:    set_theory_prover/program/nbg_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use nbg_html_generator.ML\n" ^ htCommentClose ^ "\n" ^ htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"] ("\n" ^ htHead ("\n  " ^ htMetaA [htAttr "charset" "UTF-8"] ^ "\n  " ^ htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^ "\n  " ^ htTitle title_str ^ "\n  " ^ htScript ("\n    window.MathJax = {\n      tex: {\n        inlineMath: [['\\\\(', '\\\\)']],\n        displayMath: [['\\\\[', '\\\\]']],\n        packages: {'[+]': ['ams', 'color', 'noerrors', 'noundefined']}\n      },\n      startup: { typeset: true }\n    };\n  ") ^ "\n  " ^ htScriptA [htAttr "id" "MathJax-script", htFlag "async", htAttr "src" "https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"] "" ^ "\n  " ^ pages_css_link "" ^ "\n") ^ "\n" ^ htBodyA [htAttr "class" "mode-unicode hide-ansii"] ("\n  " ^ htHeader ("\n    " ^ htDivA [htAttr "class" "header-inner"] ("\n      " ^ page_provenance_html {generator = "set_theory_prover/program/nbg_html_generator.ML", sources_html = htCode "verified_theorems.ML", rel_root = ""} ^ "\n      " ^ htNavA [htAttr "class" "nav-bar"] ("\n        " ^ htAA [htAttr "class" "nav-link obelisk-portal-link", htAttr "href" "../index.html"] ("Obelisk Portal") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" entries_page] ("All Entries (1.01&ndash;5.02)") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "nbg_library.html"] "MKTD2" ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "proofs.html"] ("Theorems &amp; Rules") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "symbols.html"] ("Symbol &amp; Type Index") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "nbg_library.json"] ("NBG JSON DB") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" "../repl.html"] ("Interactive REPL") ^ "\n      ") ^ "\n      " ^ htH1 title_str ^ "\n      " ^ htPA [htAttr "class" "subtitle"] (sub_str ^ htBr ^ htStrong ("Live Kernel Audit:") ^ " " ^ stats_summary) ^ "\n      " ^ htDivA [htAttr "class" "controls-bar"] ("\n        " ^ htDivA [htAttr "class" "control-group"] ("\n          " ^ htSpanA [htAttr "class" "control-label"] ("Visibility Controls (all 3 notations shown by default):") ^ "\n          " ^ htButtonA [htAttr "id" "btn-hide-latex", htAttr "class" "toggle-btn", htAttr "onclick" "toggleFormatHide('latex')"] ("Hide LaTeX") ^ "\n          " ^ htButtonA [htAttr "id" "btn-hide-unicode", htAttr "class" "toggle-btn", htAttr "onclick" "toggleFormatHide('unicode')"] ("Hide Unicode") ^ "\n          " ^ htButtonA [htAttr "id" "btn-hide-ansii", htAttr "class" "toggle-btn active", htAttr "onclick" "toggleFormatHide('ansii')"] ("Hide ASCII") ^ "\n        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htMain ("\n" ^ body_html ^ "  ") ^ "\n  " ^ htScript ("\n    function toggleFormatHide(fmt) {\n      var cls = 'hide-' + fmt;\n      var isHidden = document.body.classList.toggle(cls);\n      var btn = document.getElementById('btn-hide-' + fmt);\n      if (btn) btn.classList.toggle('active', isHidden);\n      if (!isHidden && fmt === 'latex' && window.MathJax && window.MathJax.typesetPromise) {\n        window.MathJax.typesetPromise();\n      }\n    }\n    function setFormatMode(mode) {\n      if (mode === 'latex' && window.MathJax && window.MathJax.typesetPromise) {\n        window.MathJax.typesetPromise();\n      }\n    }\n  ") ^ "\n") ^ "\n") ^ "\n"

    val nbg_html = make_page (
      "Obelisk MKTD2-system Formulas-as-Types Library (MKTD2-theory)",
      ("Generated directly from " ^ htCode "set_theory_prover/program/verified_theorems.ML" ^ " via " ^ htCode "nbg_html_generator.ML" ^ " for " ^ htStrong ("MKTD2-system / MKTD2-prover") ^ ". Each record in this catalog is checked by " ^ htCode "DependentTypeChecker.check" ^ " (" ^ htCode "program/dependent_typechecker.ML" ^ "); " ^ htCode ".nbg" ^ " surface files and " ^ htCode "VariantBridge" ^ " proof programs are checked by " ^ htCode "NBGCompiler.typeCheck" ^ " (" ^ htCode "program/nbg_compiler.ML" ^ "). Formulas are types: implications are function spaces, quantifiers are dependent products and sums (Pi, Sigma), and proofs are lambda-terms."),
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
      htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/dependent_syntax.ML,\n                   set_theory_prover/program/dependent_eval.ML,\n                   set_theory_prover/program/dependent_typechecker.ML,\n                   set_theory_prover/program/verified_theorems.ML\n     Generator:    set_theory_prover/program/nbg_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use nbg_html_generator.ML\n" ^ htCommentClose ^ "\n\n# Obelisk MKTD2-system Formulas-as-Types Library (MKTD2-theory)\n\nAgent-friendly Markdown edition generated directly from `set_theory_prover/program/verified_theorems.ML` via `nbg_html_generator.ML` for **MKTD2-system / MKTD2-prover (MKTD2-framework, MKTD2-theory)**.\n\n- **Live Kernel Audit:** " ^ stats_summary ^ "\n- **Machine-Readable JSON Database:** [nbg_library.json](nbg_library.json)\n- **MKTD1: all entries (Markdown):** [" ^ entries_stem ^ ".md](" ^ entries_stem ^ ".md)\n\n" ^ String.concat (List.map thm_to_markdown VerifiedTheorems.allTheorems)
    val plain_str =
      "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "# Source: set_theory_prover/program/verified_theorems.ML\n" ^
      "# Generator: set_theory_prover/program/nbg_html_generator.ML\n" ^
      "# Summary: " ^ stats_summary ^ "\n\n" ^
      String.concat (List.map thm_to_plain_text VerifiedTheorems.allTheorems)
    val _ = write_both "nbg_library.html" nbg_html
    val _ = List.app remove_generated retired_outputs
    val _ = write_both pages_css_file pages_css
    val _ = List.app (fn (sid, stitle, sdesc, rows) =>
        write_both (section_page sid)
          (make_page (stitle, sdesc ^ " " ^ htAA [htAttr "href" "nbg_library.html"] "All MKTD2 entries",
                      render_nbg_sections [(sid, stitle, sdesc, rows)]))) grouped
    val _ = write_both "nbg_library.md" md_str
    val _ = write_both "nbg_library.txt" plain_str
    val _ = write_both "nbg_library.json" json_str
    val o2rows = outline2_rows ()
    val back = htAA [htAttr "href" (outline_mktd2_stem ^ ".html")] "MKTD2 outline"
    fun write_record (th: VerifiedTheorems.TheoremRecord) =
      let val num = "NBG-" ^ pad3 (#id th)
          val name = #name th
          val body = render_nbg_sections [("record", "Details", "", [render_nbg_row th])]
      in write_both (outline2_entry_page num name)
           (make_page (html_escape name, num ^ " &middot; " ^ back, body)) end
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
                 htP "The MKTD2 context still assumes this equality. This argument is a mathematical proof in the model." ^
                 (if name = "pst_cardof_omega" then htP (htAA
                     [htAttr "href" "proofs/lem_omega_card_eq.html"] "MKTD1 kernel proof of the corresponding equality")
                  else "")
          end
    fun write_context (num, _, name, statement, note) =
      if String.isPrefix "NBG-" num then ()
      else
        let val classification = if note = "" then "constant" else note
            val body = htPreA [htAttr "class" "outline"]
              (linked_term false (fn () => term_to_unicode statement)) ^ context_evidence name
        in write_both (outline2_entry_page num name)
             (make_page (html_escape name, num ^ " &middot; " ^ html_escape classification ^
                         " &middot; " ^ back, body)) end
    val _ = List.app write_record VerifiedTheorems.allTheorems
    val _ = List.app write_context o2rows
    val _ = write_both (outline_mktd2_stem ^ ".txt")
              ("MKTD2 Outline\n\n" ^
               "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
               "# Source: set_theory_prover/program/verified_theorems.ML\n" ^
               "# Generator: set_theory_prover/program/nbg_html_generator.ML (outline2_rows)\n" ^
               "# Columns: number, kind (Def Axm Thm; postulates: Axm Pst Con), name; statement.\n\n" ^
               outline2_plain o2rows)
    val _ = write_both (outline_mktd2_stem ^ ".html")
              (make_page ("MKTD2 Outline",
                          "Every MKTD2 record and every postulate of the context (" ^ Int.toString (List.length o2rows) ^
                          " rows): number, kind, name, statement. Plain text: " ^
                          htAA [htAttr "href" (outline_mktd2_stem ^ ".txt")] (outline_mktd2_stem ^ ".txt") ^ ". MKTD1: " ^
                          htAA [htAttr "href" (outline_mktd1_stem ^ ".html")] (outline_mktd1_stem ^ ".html") ^ ".",
                          htPreA [htAttr "class" "outline"] (outline2_html o2rows)))
    val _ = print ("Successfully generated obeliskproofassistant.github.io/generated/{nbg_library.html,nbg_library.md,nbg_library.txt,nbg_library.json} (" ^ stats_summary ^ ")\n")
  in
    ()
  end;
