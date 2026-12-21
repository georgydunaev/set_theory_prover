(**
  set_theory_prover/program/mktd3/site/dependent_html_common.ML
  Rendering shared by the generators of the two dependent-type systems, MKTD3
  (MKTD3_html_generator.ML) and its strict part MKTD2 (MKTD2_html_generator.ML): linked
  Unicode / LaTeX / ASCII terms, record rows, outline rows, the page frame. It writes nothing;
  each generator calls new_stage, writes with write_both and publishes its own stage.

  IMPORTANT POLICY (CAPSLOCK RULE):
    - LaTeX and Unicode formula texts MUST NEVER be changed by AI processes directly!
    - Everything inside `obeliskproofassistant.github.io/generated/` and the system trees
      MKTD1/, MKTD2/, MKTD3/ is produced exclusively by running `.ML` scripts in
      `set_theory_prover`.
    - All symbols and types inside both Unicode and LaTeX formulas are made clickable
      ALGORITHMICALLY here, linking to their kernel declarations and symbol pages.
    - Unicode formula view is the default across all generated pages.
**)

(* [WHY] ticket local-2026-12-09-standalone-mktd2-generator: the renderers use v2TypeSymbols
   (shared/libs/notation.ML); loading the libraries here makes every generator run in a fresh Poly/ML. *)
use "shared/libs/000_use_all_libs.ML";
use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/kernel/dependent_syntax.ML";
use "mktd3/kernel/dependent_eval.ML";
use "mktd3/kernel/dependent_typechecker.ML";
use "mktd3/library/verified_theorems.ML";
use "shared/html/html_common.ML";
use "mktd3/theories/term_to_obt.ML";
use "mktd2/mktd2_classification.ML";
use "mktd3/site/mktd3_symbol_references.ML";
(* [WHY] The page of thm_a03 also shows that its proof equals the eta-reduced form (fn A B => fst):
   both forms are checked against its statement, and their equality by refl. These two terms are
   checked here for that page; they are not library records. *)
local
  open DependentSyntax
  val a03Statement = Pi ("A", TProp, Pi ("B", TProp, LibraryBase.Impl (LibraryBase.And (Var "A") (Var "B")) (Var "A")))
  val a03Expanded = Lam ("A", TProp, Lam ("B", TProp, Lam ("p", LibraryBase.And (Var "A") (Var "B"), Fst (Var "p"))))
in
  val a03EtaProgram = Lam ("A", TProp, Lam ("B", TProp, Const "fst"))
  val a03Eta : LibraryBase.TheoremRecord =
    { id = 0, name = "thm_a03_eta", statement = a03Statement, proofProgram = a03EtaProgram }
  val a03EtaEquiv : LibraryBase.TheoremRecord =
    { id = 0, name = "thm_a03_eta_equiv", statement = Id (a03Statement, a03Expanded, a03EtaProgram),
      proofProgram = Refl a03Expanded }
end;
(* [WHY] Each generator publishes its own stage (tools/publish_pages.py owner); new_stage starts one. *)
val stage_dir = ref "";
fun new_stage () = stage_dir := page_export_stage ();
(* The system whose pages are being written (nameMKTD3 or nameMKTD2) and its generator file. *)
val page_system = ref nameMKTD3;
val page_generator = ref "mktd3/site/MKTD3_html_generator.ML";

structure References = MKTD3References;
val index = References.index;
val declaration_page = References.declarationPage;

(* [WHY] #8097: NBG-only entries first, then the shared table (html_common.ML).
   "in" is membership in .mktd3 sources, but "let ... in" on the MKTD1 pages, so it is overridden here. *)
val nbg_extra_word_symbols : (string * string * string * string) list = [
  ("exists", References.symbolPage "exists-binder", "Existential quantifier", "\\exists"),
  ("forall", References.symbolPage "pi-binder", "Universal quantifier", "\\forall"),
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
  ("ClassPreuniverse", declaration_page "ClassPreuniverse", "Grothendieck/Tarski class-preuniverse predicate", "\\text{class-preuniverse}"),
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

(* [WHY] #8097: the ASCII operators of the .mktd3 surface syntax, then the shared table
   (html_common.ML).  ASCII and UTF-8 patterns never start with the same byte, so the order
   between the two groups does not matter for prefix matching. *)
val nbg_extra_utf8_operators : (string * string * string * string) list = [
  (g_math_double_struck_digit_zero, declaration_page "False", "False", "\\mathbb{0}"),
  (g_math_double_struck_digit_one, declaration_page "True", "True", "\\mathbb{1}"),
  (g_for_all, "symbols/pi-binder.html", "Dependent product", "\\forall"),
  (g_there_exists, References.symbolPage "exists-binder", "Existential quantifier", "\\exists"),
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
  s_if_dep,
  s_te,
  st1,
  st2,
  "semi-singleton",
  "class-preuniverse", "class-universe", "class-function", "class-injection",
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
  if String.isPrefix "symbols/" href orelse String.isPrefix "mktd3_" href
     orelse String.isPrefix "mktd2_" href then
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
val term_types : DependentTypeChecker.Context ref = ref [];
val term_serial = ref 0;
fun term_token role text =
  case !term_writer of NONE => text | SOME emit => emit (role,text);
fun term_variable x =
  case List.find (fn (name,_) => name = x) (!term_bindings) of
    SOME (_,id) => term_token (TermUse id) x | NONE => term_token TermFree x;
fun term_binder x sort prefix annotation body =
  let val id = "term-binding-" ^ Int.toString (!term_serial)
      val _ = term_serial := !term_serial + 1
      val head = prefix ^ term_token (TermDecl id) x ^ annotation
      val outer = !term_bindings and types = !term_types
      val _ = (term_bindings := (x,id) :: outer; term_types := (x,sort) :: types)
      fun restore () = (term_bindings := outer; term_types := types)
  in (head ^ body () before restore ()) handle e => (restore (); raise e) end;
val application_delimiter = term_token (TermLink "symbols/mktd3-application.html");
fun term_constant name spelling =
  case References.lookup name of
      SOME decl => term_token (TermLink (References.declarationHref decl)) spelling
    | NONE => term_token TermFree spelling;
(* the defined symbols with three parameters: applied, they are printed c(a, b, d) like those with one or two *)
val ternary_symbols =
  List.mapPartial (fn d => case DependentTypeChecker.definitionType d of
                             DependentSyntax.Pi (_, _, DependentSyntax.Pi (_, _, DependentSyntax.Pi _)) => SOME (DependentEval.definitionHead d)
                           | _ => NONE) (DependentEval.definitionTable ());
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

  (* Recognise the actual impredicative existential, including its freshness
     conditions. A strong Sigma over Class is a data type and stays a Sigma. *)
  fun productBinder ascii render (x, sort, body) =
    let
      val piSign = if ascii then "Pi" else g_greek_cap_pi
      val allSign = if ascii then "forall" else g_for_all
      val exSign = if ascii then "exists" else g_there_exists
      val member = if ascii then " in " else g_element_of
      fun bind sign var ty annotation b =
        term_binder var ty (sign ^ "(") annotation (fn () => render b)
      fun guarded var (App (App (Const "In", Var u), domain)) =
            if u = var andalso not (List.exists (fn v => v = var) (DependentEval.freeVars domain))
            then SOME domain else NONE
        | guarded _ _ = NONE
      fun bounded sign var domain b =
        bind sign var TClass (member ^ render domain ^ ")(") b ^ ")"
      fun standard () = bind piSign x sort (":" ^ render sort ^ "), ") body
      fun existential y ty predicate =
        case (ty,predicate) of
          (TClass, Sigma ("_", guard, b)) =>
            (case guarded y guard of SOME domain => bounded exSign y domain b
             | NONE => bind exSign y ty (":" ^ render ty ^ ")(") predicate ^ ")")
        | _ => bind exSign y ty (":" ^ render ty ^ ")(") predicate ^ ")"
    in case (sort,body) of
        (TProp, Pi ("_", Pi (y,ty,Pi ("_",predicate,Var c)), Var d)) =>
          if x = c andalso x = d andalso x <> y andalso
             not (List.exists (fn n => n = x) (DependentEval.freeVars ty @ DependentEval.freeVars predicate))
          then existential y ty predicate else standard ()
      | (TClass, Pi ("_", guard, b)) =>
          (case guarded x guard of SOME domain =>
            if (DependentTypeChecker.sortOf ((x,TClass) :: !term_types @ VerifiedTheorems.globalTheoremContext) b = TProp
                handle DependentTypeChecker.TypeError _ => false)
            then bounded allSign x domain b else standard ()
           | NONE => standard ())
      | _ => standard ()
    end

  fun term_to_unicode (t: Term) : string =
    case t of
        Universe i => largeTypeWord ^ "_" ^ Int.toString i
      | SmallUniverse i => smallTypeWord ^ "_" ^ Int.toString i
      | TProp => "Prop"
      | TSet => term_constant setSortWord setSortWord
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
      | App (App (Const "Or", a), b) =>
          "(" ^ paren_quant a ^ " " ^ term_constant "Or" (#unicode (#disj v1FormulaSymbols)) ^ " " ^ paren_quant b ^ ")"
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
          productBinder false term_to_unicode (x,a,b)
      | Sigma ("_", a, b) =>
          "(" ^ paren_quant a ^ (" " ^ g_multiplication_sign ^ " ") ^ paren_quant b ^ ")"
      | Sigma (x, a, b) =>
          term_binder x a ((g_greek_cap_sigma ^ "(")) (":" ^ term_to_unicode a ^ "), ") (fn () => term_to_unicode b)
      | Lam (x, a, body) =>
          term_binder x a (("(" ^ g_greek_small_lamda ^ "(")) (":" ^ term_to_unicode a ^ "). ") (fn () => term_to_unicode body ^ ")")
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
          term_binder x ty ("let ") (":" ^ term_to_unicode ty ^ " = " ^ term_to_unicode e1 ^ " in ") (fn () => term_to_unicode e2)
      | App (Const "Power", x) => named_application "Power" g_math_script_cap_p (term_to_unicode x)
      | App (Const "Union", x) => named_application "Union" g_n_ary_union (term_to_unicode x)
      | App (Const "Inter", x) => named_application "Inter" g_n_ary_intersection (term_to_unicode x)
      | App (Const "Singleton", x) => "{" ^ term_to_unicode x ^ "}"
      | App (App (Const "pr", s), l) =>
          named_application "pr" "pr" (term_to_unicode s) ^ application_delimiter "(" ^ term_to_unicode l ^ application_delimiter ")"
      | App (Const "DunaevPr1", x) => named_application "DunaevPr1" "pr1" (term_to_unicode x)
      | App (Const "DunaevPr2", x) => named_application "DunaevPr2" "pr2" (term_to_unicode x)
      | App (Const "Card", x) => named_application "Card" "Card" (term_to_unicode x)
      | App (Const "CardOf", x) => named_application "CardOf" "CardOf" (term_to_unicode x)
      | App (Const "ClassPreuniverse", x) => named_application "ClassPreuniverse" "class-preuniverse" (term_to_unicode x)
      | App (Const "ClassUniverse", x) => named_application "ClassUniverse" "class-universe" (term_to_unicode x)
      | App (Const "Universe", x) => named_application "Universe" "universe" (term_to_unicode x)
      | App (Const "SuccOrd", x) => named_application "SuccOrd" "SuccOrd" (term_to_unicode x)
      | App (Const "choice", x) => named_application "choice" "choice" (term_to_unicode x)
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_unicode a ^ (" " ^ g_union ^ " ") ^ term_to_unicode b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_unicode a ^ (" " ^ g_intersection ^ " ") ^ term_to_unicode b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ "}"
      | App (App (Const "CardLessEq", a), b) =>
          "(" ^ term_to_unicode a ^ " " ^ term_constant "CardLessEq" g_precedes_or_equal_to ^ " " ^ term_to_unicode b ^ ")"
      | App (App (Const "CardLess", a), b) =>
          "(" ^ term_to_unicode a ^ " " ^ term_constant "CardLess" g_precedes ^ " " ^ term_to_unicode b ^ ")"
      | App (App (Const "Mark", a), n) =>
          named_application "Mark" "mark" (term_to_unicode a ^ ", " ^ term_to_unicode n)
      | App (App (App (Const "ClassMap", f), a), b) =>
          "(" ^ term_to_unicode f ^ term_constant "ClassMap" " : " ^ term_to_unicode a ^
          term_constant "ClassMap" (" " ^ g_rightwards_arrow ^ " ") ^ term_to_unicode b ^ ")"
      | App (App (App (Const c, a), b), d) =>
          if List.exists (fn n => n = c) ternary_symbols
          then named_application c c (term_to_unicode a ^ ", " ^ term_to_unicode b ^ ", " ^ term_to_unicode d)
          else application_delimiter "(" ^ term_to_unicode (App (App (Const c, a), b)) ^ " " ^ term_to_unicode d ^ application_delimiter ")"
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
      | TSet => term_constant setSortWord setSortWord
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
      | App (App (Const "Or", a), b) =>
          "(" ^ paren_quant_ansii a ^ " " ^ term_constant "Or" (#ascii (#disj v1FormulaSymbols)) ^ " " ^ paren_quant_ansii b ^ ")"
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
          productBinder true term_to_ansii (x,a,b)
      | Sigma ("_", a, b) =>
          "(" ^ paren_quant_ansii a ^ " * " ^ paren_quant_ansii b ^ ")"
      | Sigma (x, a, b) =>
          term_binder x a ("Sigma(") (":" ^ term_to_ansii a ^ "), ") (fn () => term_to_ansii b)
      | Lam (x, a, body) =>
          term_binder x a ("(fun (") (":" ^ term_to_ansii a ^ "). ") (fn () => term_to_ansii body ^ ")")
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
          term_binder x ty ("let ") (":" ^ term_to_ansii ty ^ " = " ^ term_to_ansii e1 ^ " in ") (fn () => term_to_ansii e2)
      | App (Const "Power", x) => named_application "Power" "Power" (term_to_ansii x)
      | App (Const "Union", x) => named_application "Union" "Union" (term_to_ansii x)
      | App (Const "Inter", x) => named_application "Inter" "Inter" (term_to_ansii x)
      | App (Const "Singleton", x) => "{" ^ term_to_ansii x ^ "}"
      | App (App (Const "pr", s), l) =>
          named_application "pr" "pr" (term_to_ansii s) ^ application_delimiter "(" ^ term_to_ansii l ^ application_delimiter ")"
      | App (Const "DunaevPr1", x) => named_application "DunaevPr1" "pr1" (term_to_ansii x)
      | App (Const "DunaevPr2", x) => named_application "DunaevPr2" "pr2" (term_to_ansii x)
      | App (Const "Card", x) => named_application "Card" "Card" (term_to_ansii x)
      | App (Const "CardOf", x) => named_application "CardOf" "CardOf" (term_to_ansii x)
      | App (Const "ClassPreuniverse", x) => named_application "ClassPreuniverse" "class-preuniverse" (term_to_ansii x)
      | App (Const "ClassUniverse", x) => named_application "ClassUniverse" "class-universe" (term_to_ansii x)
      | App (Const "Universe", x) => named_application "Universe" "universe" (term_to_ansii x)
      | App (Const "SuccOrd", x) => named_application "SuccOrd" "SuccOrd" (term_to_ansii x)
      | App (Const "choice", x) => named_application "choice" "choice" (term_to_ansii x)
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_ansii a ^ " u+ " ^ term_to_ansii b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_ansii a ^ " n* " ^ term_to_ansii b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ "}"
      | App (App (Const "CardLessEq", a), b) =>
          "(" ^ term_to_ansii a ^ " " ^ term_constant "CardLessEq" "<=" ^ " " ^ term_to_ansii b ^ ")"
      | App (App (Const "CardLess", a), b) =>
          "(" ^ term_to_ansii a ^ " " ^ term_constant "CardLess" "<" ^ " " ^ term_to_ansii b ^ ")"
      | App (App (Const "Mark", a), n) =>
          named_application "Mark" "mark" (term_to_ansii a ^ ", " ^ term_to_ansii n)
      | App (App (App (Const "ClassMap", f), a), b) =>
          "(" ^ term_to_ansii f ^ term_constant "ClassMap" " : " ^ term_to_ansii a ^
          term_constant "ClassMap" (" " ^ "->" ^ " ") ^ term_to_ansii b ^ ")"
      | App (App (App (Const c, a), b), d) =>
          if List.exists (fn n => n = c) ternary_symbols
          then named_application c c (term_to_ansii a ^ ", " ^ term_to_ansii b ^ ", " ^ term_to_ansii d)
          else application_delimiter "(" ^ term_to_ansii (App (App (Const c, a), b)) ^ " " ^ term_to_ansii d ^ application_delimiter ")"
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
   "Definitions Used" row/line. *)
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

fun nbg_kind_badge (th: VerifiedTheorems.TheoremRecord) =
  case VerifiedTheorems.proofKind th of
      VerifiedTheorems.Derived => (("Derived Theorem (" ^ g_greek_small_lamda ^ "-Proof)"), "badge-theorem")
    | VerifiedTheorems.Definitional => ("Conservative Definition", "badge-def")
    | VerifiedTheorems.Axiomatic => ("Irreducible MK/NBG Axiom", "badge-axiom");

fun render_nbg_row_with in_systems_row (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt = #statement th
    val prog = #proofProgram th
    val (kind_label, b_class) = nbg_kind_badge th
    val ver_status =
      case VerifiedTheorems.verifyTheorem th of
          VerifiedTheorems.Verified _ =>
            (if name = "thm_a03" then
               case (VerifiedTheorems.verifyTheorem a03Eta,
                     VerifiedTheorems.verifyTheorem a03EtaEquiv) of
                   (VerifiedTheorems.Verified _, VerifiedTheorems.Verified _) =>
                     (htSpanA [htAttr "class" "ansi-bold-green"] ("Mechanically Type-Checked (DependentTypeChecker.check; both expanded &amp; " ^ g_greek_small_eta ^ "-reduced fst forms verified equal via refl)"))
                 | _ => (htSpanA [htAttr "class" "ansi-bold-red"] ("FAILED: thm_a03 eta equivalence check"))
             else
               (htSpanA [htAttr "class" "ansi-bold-green"] ("Mechanically Type-Checked (DependentTypeChecker.check)")))
        | VerifiedTheorems.VerificationFailed {error, ...} => htSpanA [htAttr "class" "ansi-bold-red"] ("FAILED: " ^ html_escape error)
    fun program print separator () =
      if name = "thm_a03" then print prog ^ separator ^ print a03EtaProgram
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
    "      " ^ htTrA [htAttr "id" (name), htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htAA [htAttr "href" ("#" ^ name), htAttr "class" "num-anchor"] num_str) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Identifier" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (htCode (html_escape name)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" ("badge " ^ b_class)] kind_label) ^ "\n            ") ^ "\n            " ^ in_systems_row ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ stmt_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0 ^ "\\(" ^ stmt_latex ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ htCode stmt_ansii_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ prog_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0 ^ "\\(" ^ prog_latex ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ htCode prog_ansii_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("SML Kernel AST") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htCode raw_ast) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Verification" ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] ver_status ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Axioms Used") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (render_nbg_axioms_used th) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Definitions Used") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (render_nbg_defs_used th) ^ "\n            ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
  end;

(* A row of a section page: what the record states, and a link to its page (#8434). *)
fun render_nbg_short (th: VerifiedTheorems.TheoremRecord) =
  let val (kind_label, b_class) = nbg_kind_badge th
  in
    record_short_row (#name th)
      [("Num", htAA [htAttr "href" ("#" ^ #name th), htAttr "class" "num-anchor"] ("NBG-" ^ pad3 (#id th))),
       ("Identifier", htCode (html_escape (#name th))),
       ("Classification", htSpanA [htAttr "class" ("badge " ^ b_class)] kind_label),
       ("Statement", linked_term false (fn () => term_to_unicode (#statement th)))]
      (References.recordPage (#name th))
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
            val row_html = render_nbg_short th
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
   mktd3PostulateTable); the same data as docs/generated/MKTD3_AXIOM_FOOTPRINT.txt. *)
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
      if name = "thm_a03" then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode a03EtaProgram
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
      if name = "thm_a03" then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode a03EtaProgram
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
      if name = "thm_a03" then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode a03EtaProgram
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


(* ---------------- MKTD3 outline ----------------
   [WHY] Companion of the MKTD1 outline (MKTD1_html_generator.ML, MKTD1_outline.html): one compact list in the
   look of the old terminal demo. Rows: every record of allTheorems (number, kind, name, statement),
   then every postulate of globalTheoremContext (P.n, kind from its classification, name, type).
   MKTD3 rules carry no side conditions; the last column names the postulate's classification. *)
fun outline2_pad (n: int) (s: string) : string =
  if String.size s >= n then s ^ " " else s ^ CharVector.tabulate (n - String.size s, fn _ => #" ");


(* the colour class and rank of a kind are those of its first word ("Thm Schema": Thm) *)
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
        (* [WHY] A record with type or symbol parameters is a schema of
           MKTD2, shown as "Thm Schema", "Axm Schema", ... on the MKTD2 pages only: in MKTD3 the
           parameters are ordinary bound variables of the statement. *)
        val shown = if !References.strictPages andalso MKTD2Classification.isSchema (#name th)
                    then kind ^ " " ^ schemaWord else kind
      in
        ("NBG-" ^ pad3 (#id th), shown, #name th, #statement th,
         References.recordPage (#name th), if kind <> "Thm" then "" else
           case List.filter (fn n => VerifiedTheorems.postulateClass n = SOME "theorem")
                            (VerifiedTheorems.irreducibleAxiomsUsed th) of
             [] => ""
           | names => "the proof assumes " ^ String.concatWith ", " names)
      end
    fun postRow (d: References.declaration) =
      let
        (* [WHY] a constant whose type is a sort declares a type (Class, Nat, True, ...): kind
           Typ, the outline's first section *)
        fun isSort (DependentSyntax.Universe _) = true
          | isSort (DependentSyntax.SmallUniverse _) = true
          | isSort DependentSyntax.TProp = true
          | isSort (DependentSyntax.Pi (_, _, b)) = family b
          | isSort _ = false
        (* a type family such as ListW : LargeType_0 -> LargeType_0 is a type too; a predicate (codomain Prop) stays a constant *)
        and family (DependentSyntax.Universe _) = true
          | family (DependentSyntax.SmallUniverse _) = true
          | family (DependentSyntax.Pi (_, _, b)) = family b
          | family _ = false
        val kind = case #kind d of
                     References.Constant => if isSort (#statement d) then "Typ" else symbolWord
                   | References.Former => "Typ"
                   | References.Postulate => "Pst" | _ => "Axm"
        (* the reason a symbol has no definition (LibraryBase.primitiveSymbols) is a comment beside it *)
        val note = case List.find (fn (n, _) => n = #name d) LibraryBase.primitiveSymbols of
                       NONE => #note d
                     | SOME (_, why) => if #note d = "" then why else #note d ^ "; " ^ why
      in (#number d, kind, #name d, #statement d, References.declarationHref d, note) end
  in
    map recRow (#records index) @ map postRow (#declarations index)
  end;

(* [WHY] (operator, 2026-12-20) A symbol the kernel defines (DependentEval.definitionTable) is
   defined in the outline and its PDF, not only on its symbol page: the outline prints the defining
   equation "Aleph(A) := ..." under the symbol's row, so that no symbol is used without a definition
   in sight. registered_equation gives (left side, right side) of that equation; the symbol page
   (registered_definition) shows the same equation (shown_equations). *)
fun registered_equation name : (DependentSyntax.Term * DependentSyntax.Term) option =
  let
    open DependentEval
    fun apply args = List.foldl (fn (a, f) => App (f, Var a)) (Const name) args
    fun numbered args = ListPair.zip (List.tabulate (List.length args, fn i => "%" ^ Int.toString (i + 1)), args)
    fun inst body binds = instantiate body (List.map (fn (p, a) => (p, Var a)) binds)
    val args = fn n => List.take (["A", "B", "C"], n)
    fun member x c = App (App (Const "In", x), c)
    fun equation d =
      case d of
        DefPred (_, n, body) => (apply (args n), inst body (numbered (args n)))
      | DefOperator (_, n, body) => (apply (args n), inst body (numbered (args n)))
      | DefType (_, tys, body) => let val a = args (List.length tys) in (apply a, inst body (numbered a)) end
      | DefClass (_, body) => (Const name, body)
      | DefTerm (_, _, body) => (Const name, body)
      | DefMember (_, n, body) => (member (Var "z") (apply (args n)), inst body (("%0", "z") :: numbered (args n)))
      | DefMemberTyped (_, tys, body) =>
          let val a = List.take (["P", "Q", "R"], List.length tys)
          in (member (Var "z") (apply a), inst body (("%0", "z") :: numbered a)) end
      | DefPairMember (_, n, body) =>
          (member (App (App (Const "DOPair", Var "x"), Var "y")) (apply (args n)),
           inst body ([("%x", "x"), ("%y", "y")] @ numbered (args n)))
  in
    Option.map equation (List.find (fn d => definitionHead d = name) (definitionTable ()))
  end;

(* [WHY] (operator, 2026-12-21) A symbol that a .mktd3 file defines is shown with the equation the file writes:
   the names of its parameters and of the abbreviations are kept, and each abbreviation used is defined under it
   ("where aleph_step := ..."), so that the equation is short and still nothing is used without a definition in
   sight. written_equations gives the equation of the symbol, then those of the abbreviations; NONE for a symbol
   defined in the kernel. *)
local
  open DependentSyntax
  val entries = List.map #2 (NbgTermLayer.sourceEntries TheorySource.library)
  val notations = List.filter (fn (n, _, _) => List.exists (fn m => m = n) NbgTermLayer.notations)
                    (NbgTermLayer.abbreviationsOf TheorySource.library)
  val abbreviations = List.mapPartial
    (fn NbgTermLayer.SourceAbbrev { name, params, term, ... } => SOME (name, params, term) | _ => NONE) entries
  fun body params term =
    let fun peel [] t = t
          | peel (_ :: ps) (Lam (_, _, b)) = peel ps b
          | peel _ _ = raise Fail "written_equations: malformed parameters"
    in peel params (NbgTermLayer.expand TheorySource.library notations term) end
  fun applied name params = List.foldl (fn (x, f) => App (f, Var x)) (Const name) params
  (* the abbreviations used by the terms todo, each once, an abbreviation before those it uses *)
  fun used found [] = List.rev found
    | used found (t :: todo) =
        let
          val new = List.foldl (fn (c, acc) =>
              if List.exists (fn (n, _) => n = c) (acc @ found) then acc
              else case List.find (fn (n, _, _) => n = c) abbreviations of
                       SOME (_, params, term) => acc @ [(c, (applied c params, body params term))]
                     | NONE => acc) [] (DependentEval.constsOf t)
        in used (List.rev new @ found) (todo @ List.map (#2 o #2) new) end
in
  fun written_equations name : (Term * Term) list option =
    case List.mapPartial (fn NbgTermLayer.SourceDefinition d => if #name d = name then SOME d else NONE | _ => NONE) entries of
      [] => NONE
    | { form, params, term, ... } :: _ =>
        let
          val right = body params term
          fun member z k = App (App (Const "In", z), applied name (List.take (params, List.length params - k)))
          fun param k = Var (List.nth (params, List.length params - k))
          val left = case form of
              NbgTermLayer.Equation => applied name params
            | NbgTermLayer.ByMembers => member (param 1) 1
            | NbgTermLayer.ByPairs => member (App (App (Const "DOPair", param 2), param 1)) 2
        in SOME ((left, right) :: List.map #2 (used [] [right])) end
end;

(* the equations shown for a defined symbol: the first is its own *)
fun shown_equations name : (DependentSyntax.Term * DependentSyntax.Term) list =
  case written_equations name of
    SOME es => es
  | NONE => (case registered_equation name of SOME e => [e] | NONE => []);

(* [WHY] A symbol row declares the symbol with its type ("Symb In :
   Class → Class → Prop"); its notation follows as a separate "Notation" row; the note of
   a row is a comment ("# ..."). The notation is not written by hand: it is the printer's output
   for the symbol applied to variables, shown only when it differs from plain application: first its form
   (notation_form_of), then an example. *)
fun outline2_notation name ty =
  let
    fun arity (DependentSyntax.Pi (_, _, b)) = 1 + arity b
      | arity _ = 0
    val vars = ["x", "y", "z", "u", "v", "w"]
    val n = arity ty
  in
    if n = 0 orelse n > List.length vars then NONE
    else
      let
        val args = List.take (vars, n)
        val t = List.foldl (fn (v, f) => DependentSyntax.App (f, DependentSyntax.Var v))
                           (DependentSyntax.Const name) args
        val plain = String.concatWith " " (name :: args)
        val shown = term_to_unicode t
      in if shown = plain orelse shown = "(" ^ plain ^ ")" then NONE else SOME (t, notation_form (notation_form_of args shown)) end
  end;

fun outline2_plain rows : string =
  String.concat (List.map (fn (num, kind, name, st, _, note) =>
    outline2_pad 9 num ^ outline2_pad 4 kind ^ name ^
    (if kind = symbolWord then " : " ^ term_to_unicode st else "") ^
    (if note = "" then "" else "   " ^ outline_comment_text note) ^ "\n" ^
    (if kind = symbolWord then
       (case outline2_notation name st of
          NONE => ""
        | SOME (t, form) => outline2_pad 9 "" ^ outline2_pad 4 notationWord ^ name ^ " " ^ form ^ "   " ^
                            outline_comment_text (term_to_unicode t) ^ "\n") ^
       (case shown_equations name of
          [] => ""
        | e :: others =>
            let fun line word (l, r) = outline2_pad 9 "" ^ outline2_pad 4 word ^ term_to_unicode l ^ " := " ^ term_to_unicode r ^ "\n"
            in line "Def" e ^ String.concat (List.map (line "  where") others) end)
     else "           " ^ term_to_unicode st ^ "\n")) rows);

(* The symbol a definitional statement defines, after its Pi binders: the head S of
   Iff (S ...) _, Iff (In z (S ...)) _ (by its members), Iff (Id Class X (S ...)) _ (X bound) or
   Id _ (S ...) _ (outline_prepare links a symbol row's name to its definition). *)
fun outline2_defined_symbol (st : DependentSyntax.Term) : string option =
  let
    open DependentSyntax
    fun body (Pi (_, _, b)) = body b
      | body t = t
    fun head (App (f, _)) = head f
      | head (Const c) = SOME c
      | head _ = NONE
    fun defined (App (App (Const "In", _), t)) = head t
      | defined (Id (_, Var _, r)) = head r
      | defined l = head l
  in
    case body st of
        App (App (Const "Iff", l), _) => defined l
      | Id (_, l, _) => head l
      | _ => NONE
  end;

(* (symbol, definition) for the definitional records of the library *)
val outline2_definitions_cache : (string * string) list option ref = ref NONE;
fun outline2_definitions () =
  case !outline2_definitions_cache of
      SOME ds => ds
    | NONE =>
        let val ds = List.mapPartial (fn (th : VerifiedTheorems.TheoremRecord) =>
                       if VerifiedTheorems.proofKind th = VerifiedTheorems.Definitional
                       then Option.map (fn c => (c, #name th)) (outline2_defined_symbol (#statement th)) else NONE)
                       VerifiedTheorems.allTheorems
        in outline2_definitions_cache := SOME ds; ds end;

(* [WHY] (operator, 2026-12-20) No symbol is used without a definition: a symbol row needs a
   defining equation in the kernel's table (registered_equation), a definitional record
   (outline2_definitions) or an entry with its reason in LibraryBase.primitiveSymbols; an entry
   there that has a definition after all is stale. The outline is not written otherwise. *)
fun outline2_check_defined rows =
  let
    val recorded = List.map #1 (outline2_definitions ())
    fun defined name = Option.isSome (registered_equation name) orelse List.exists (fn d => d = name) recorded
    fun listed name = List.exists (fn (p, _) => p = name) LibraryBase.primitiveSymbols
    val symbols = List.mapPartial (fn (_, kind, name, _, _, _) => if kind = symbolWord then SOME name else NONE) rows
    val undefined = List.filter (fn n => not (defined n) andalso not (listed n)) symbols
    val stale = List.filter defined (List.map #1 LibraryBase.primitiveSymbols)
  in
    case (undefined, stale) of
      ([], []) => ()
    | _ => raise Fail ("outline: symbols without a definition and not in LibraryBase.primitiveSymbols: [" ^
                       String.concatWith ", " undefined ^ "]; listed there but defined: [" ^
                       String.concatWith ", " stale ^ "]")
  end;

fun outline2_html rows : string =
  String.concat (List.map (fn (num, kind, name, st, href, note) =>
    htSpanA [htAttr "class" "ol-num"] (outline2_pad 9 num) ^
    htSpanA [htAttr "class" ("ol-kind ol-" ^ outline2_base_kind kind)] (outline2_pad 4 kind) ^
    htAA [htAttr "class" "ol-name", htAttr "href" href] (html_escape name) ^
    (if kind = symbolWord then " : " ^ linked_term false (fn () => term_to_unicode st) else "") ^
    (if note = "" then "" else "   " ^ outline_comment_html note) ^ "\n" ^
    (if kind = symbolWord then
       (case outline2_notation name st of
          NONE => ""
        | SOME (t, form) => htSpanA [htAttr "class" "ol-num"] (outline2_pad 9 "") ^
                    htSpanA [htAttr "class" "ol-kind ol-Notation"] (outline2_pad 4 notationWord) ^
                    html_escape (name ^ " " ^ form) ^ "   " ^ linked_term false (fn () => term_to_unicode t) ^ "\n") ^
       (case shown_equations name of
          [] => ""
        | e :: others =>
            let fun line word (l, r) = htSpanA [htAttr "class" "ol-num"] (outline2_pad 9 "") ^
                    htSpanA [htAttr "class" "ol-kind ol-Def"] (outline2_pad 4 word) ^
                    linked_term false (fn () => term_to_unicode l) ^ " := " ^
                    linked_term false (fn () => term_to_unicode r) ^ "\n"
            in line "Def" e ^ String.concat (List.map (line "  where") others) end)
     else "           " ^ linked_term false (fn () => term_to_unicode st) ^ "\n" ^
          (if outline2_base_kind kind = "Thm" then outline_proof_line "           " (References.proofPage name) else ""))) rows);

(* [WHY] The navigation of a page names the pages of its own system first (#8231: MKTD2 pages had
   MKTD3's index and JSON), then the other systems (html_common.ML: other_systems_nav). Symbols are MKTD3's for both systems (one kernel signature). *)
fun page_nav () =
  [("../index.html", "Obelisk Portal")] @
  (if !page_system = nameMKTD2 then
     [(outline_mktd2_stem ^ ".html", nameMKTD2 ^ " Outline"), (mktd2_entries_page, nameMKTD2 ^ " entries"),
      (system_index_page nameMKTD2, nameMKTD2 ^ " index"), (mktd2_library_stem ^ ".json", nameMKTD2 ^ " JSON")]
   else
     [(outline_mktd3_stem ^ ".html", nameMKTD3 ^ " Outline"), (mktd3_library_stem ^ ".html", nameMKTD3 ^ " library"),
      (system_index_page nameMKTD3, nameMKTD3 ^ " index"), (mktd3_library_stem ^ ".json", nameMKTD3 ^ " JSON")]) @
  other_systems_nav (!page_system) @
  [(References.symbolPage "index", "Symbol &amp; Type Index"), ("../repl.html", "Interactive REPL")];

fun make_page (title_str, sub_str, body_html) =
  htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/mktd3/kernel/dependent_syntax.ML,\n                   set_theory_prover/program/mktd3/kernel/dependent_eval.ML,\n                   set_theory_prover/program/mktd3/kernel/dependent_typechecker.ML,\n                   set_theory_prover/program/mktd3/library/verified_theorems.ML\n     Generator:    set_theory_prover/program/" ^ !page_generator ^ "\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use " ^ !page_generator ^ "\n" ^ htCommentClose ^ "\n" ^ htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"] ("\n" ^ htHead ("\n  " ^ htMetaA [htAttr "charset" "UTF-8"] ^ "\n  " ^ htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^ "\n  " ^ htTitle title_str ^ "\n  " ^ htScript ("\n    window.MathJax = {\n      tex: {\n        inlineMath: [['\\\\(', '\\\\)']],\n        displayMath: [['\\\\[', '\\\\]']],\n        packages: {'[+]': ['ams', 'color', 'noerrors', 'noundefined']}\n      },\n      startup: { typeset: true }\n    };\n  ") ^ "\n  " ^ htScriptA [htAttr "id" "MathJax-script", htFlag "async", htAttr "src" "https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"] "" ^ "\n  " ^ pages_css_link "" ^ "\n  " ^ formula_display_assets "" ^ "\n") ^ "\n" ^ htBodyA [htAttr "class" "mode-unicode hide-ansii"] ("\n  " ^ htHeader ("\n    " ^ htDivA [htAttr "class" "header-inner"] ("\n      " ^ page_provenance_html {generator = "set_theory_prover/program/" ^ !page_generator, sources_html = htCode "mktd3/library/verified_theorems.ML", rel_root = "", changelog = false} ^ "\n      " ^ htNavA [htAttr "class" "nav-bar"] (String.concat (map (fn (href, label) => "\n        " ^ htAA [htAttr "class" (if href = "../index.html" then "nav-link obelisk-portal-link" else "nav-link"), htAttr "href" href] label) (page_nav ())) ^ "\n      ") ^ "\n      " ^ htH1 title_str ^ "\n      " ^ htPA [htAttr "class" "subtitle"] ((!page_system ^ " &middot; ") ^ sub_str) ^ "\n      " ^ htDivA [htAttr "class" "controls-bar"] ("\n        " ^ htDivA [htAttr "class" "control-group"] ("\n          " ^ htSpanA [htAttr "class" "control-label"] ("Formula Display:") ^ "\n          " ^ formula_toggle_button ("latex", "Hide LaTeX", false) ^ "\n          " ^ formula_toggle_button ("unicode", "Hide Unicode", false) ^ "\n          " ^ formula_toggle_button ("ansii", "Hide ASCII", true) ^ "\n        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htMain ("\n" ^ body_html ^ "  ") ^ "\n") ^ "\n") ^ "\n";

(* [WHY] symbol_systems.ML marks every page of the shared kernel as MKTD3 (theory_html); a page
   of MKTD2 is marked as MKTD2 so that it gets its own colours. *)
fun write_both rel_path content =
  write_file (!stage_dir ^ "/" ^ rel_path)
    (if String.isSuffix ".html" rel_path then
       str_replace ("data-theory=\"" ^ nameMKTD3 ^ "\"") ("data-theory=\"" ^ !page_system ^ "\"")
         (theory_html InMKTD3 false content)
     else content);

(* [WHY] The library as one .mktd3 file, the "mktd3" download of the outlines: each line
   use "f.mktd3"; is replaced by the file f (its own use lines first), a file at most once, under one
   "theory MKTD3;" line. The line "# ---- f ----" stands right before the lines of f itself, after the
   files f uses, so that the file begins with the first definitions. MKTD3_html_generator.ML reads the
   result back and compares it with the checked records. *)
fun nbg_bundle (path : string) : string =
  let
    val dir = OS.Path.dir path
    val seen = ref ([] : string list)
    fun lines file =
      let val ins = TextIO.openIn (OS.Path.concat (dir, file))
          val text = TextIO.inputAll ins before TextIO.closeIn ins
      in String.fields (fn c => c = #"\n") text end
    fun used line =
      case String.tokens (fn c => c = #"\"") line of
          [u, f, ";"] => if String.isPrefix "use" (String.concat (String.tokens Char.isSpace u)) andalso
                            String.isSuffix ".mktd3" f then SOME f else NONE
        | _ => NONE
    fun file f =
      if List.exists (fn g => g = f) (!seen) then []
      else
        let val _ = seen := f :: !seen
            val ls = lines f
            val uses = List.concat (List.map file (List.mapPartial used ls))
        in uses @ ["# ---- " ^ f ^ " ----"] @ List.filter (not o Option.isSome o used) ls end
    val header = "theory MKTD3;\n# The MKTD3 library in one file, with every proof; MKTD3.obt is the same as a theory file,\n" ^
                 "# MKTD3_outline.txt the outline without proofs."
    fun theoryLine l = String.concat (String.tokens Char.isSpace l) = "theoryMKTD3;"
  in String.concatWith "\n" (header :: List.filter (not o theoryLine) (file (OS.Path.file path))) end;

(* The link from a page of the current system back to that system's outline. *)
fun outline_back () =
  htAA [htAttr "href" ((if !page_system = nameMKTD2 then outline_mktd2_stem else outline_mktd3_stem) ^ ".html")]
       (!page_system ^ " outline");

(* [WHY] #8233: the page of a kernel declaration (postulate or axiom), written by the generator of
   each system that contains it (MKTD3: all; MKTD2: the strict ones), at
   References.declarationHref. Moved here from MKTD3_html_generator.ML. *)
fun context_evidence name =
  case List.find (fn (n, _) => n = name) VerifiedTheorems.eliminablePostulates of
    SOME (_, proof) =>
      htH2 "Proof program" ^ htPreA [htAttr "class" "outline"]
        (linked_term false (fn () => term_to_unicode proof))
  | NONE => ""
fun formula prefix t =
  htDivA [htAttr "class" "formula-unicode"] (html_escape prefix ^ linked_term false (fn () => term_to_unicode t)) ^
  htDivA [htAttr "class" "formula-latex"] ("\\(" ^ str_replace "_" "\\_" prefix ^ linked_term true (fn () => term_to_unicode t) ^ "\\)") ^
  htDivA [htAttr "class" "formula-ansii"] (htCode (html_escape prefix ^ linked_term false (fn () => term_to_ansii t)))
fun declaration name ty = htH2 "Kernel declaration" ^ formula (name ^ " : ") ty
fun definition NONE = ""
  | definition (SOME (th: VerifiedTheorems.TheoremRecord)) =
      htH2 "Definition" ^ formula "" (#statement th) ^
      htP (htAA [htAttr "href" (References.recordPage (#name th))] (#name th ^ " (checked proof)"))
(* The defining equation of a constant without a recorded definition. *)
fun registered_definition name =
  let
    fun both latex show (l, r) = linked_term latex (fn () => show l) ^ " := " ^ linked_term latex (fn () => show r)
  in
    case shown_equations name of
      [] => ""
    | e :: others =>
        let fun shown e =
              htDivA [htAttr "class" "formula-unicode"] (both false term_to_unicode e) ^
              htDivA [htAttr "class" "formula-latex"] ("\\(" ^ both true term_to_unicode e ^ "\\)") ^
              htDivA [htAttr "class" "formula-ansii"] (htCode (both false term_to_ansii e))
        in htH2 "Definition" ^ shown e ^
           (if null others then "" else htP "where" ^ String.concat (List.map shown others)) end
  end
fun evidence links =
  let fun link (id, label) = htAA [htAttr "href" (References.recordPage id)] label
  in case map link links of [] => "" | [one] => htP one | many => htUl (String.concat (map htLi many)) end
(* The field "In Systems" (shared_theorems.ML) of a record or kernel declaration under the current
   system. A theorem or axiom that the table does not list is still shared when it is a record of
   MKTD2: MKTD3 has every record of MKTD2. *)
fun in_systems_cell name =
  systems_cell ""
    (case same_statement (!page_system) name of
         [] => if MKTD2Classification.inMKTD2 name then [(nameMKTD2, name), (nameMKTD3, name)] else []
       | present => present);
(* A kernel axiom is listed under its declaration (kernel__x) or under its record (x). *)
fun declaration_systems (d: References.declaration) =
  if #kind d <> References.Axiom then ""
  else
    let val name = #name d
        val declared = "kernel__" ^ name
    in case in_systems_cell (if null (same_statement (!page_system) declared) then name else declared) of
           NONE => ""
         | SOME cell => htP (in_systems_label ^ ": " ^ cell) end
fun write_declaration (d: References.declaration) =
  let val body = htSectionA [htAttr "class" "entries-section"]
        ((if #explanation d = "" then "" else htP (html_escape (#explanation d))) ^ declaration_systems d ^ declaration (#name d) (#statement d) ^
         (if Option.isSome (#definition d) then definition (#definition d) else registered_definition (#name d)) ^ evidence (#related d) ^ context_evidence (#name d))
  in write_both (References.declarationHref d) (make_page (html_escape (#title d), #number d ^ " &middot; " ^ outline_back (), body)) end

(* The page of one record and, for a derived record, the page of its checked proof, under the
   current system (References.strictPages). *)
(* The proof term in the notation of theory files, with links from the names of records and constants.
   NONE: it uses a type whose rules are not written in this notation (term_to_obt.ML), or it is longer
   than the limit because this notation replaces each local definition by its value. *)
val obt_proof_limit = 20000
fun obt_proof (th: VerifiedTheorems.TheoremRecord) : string option =
  let
    val constants = VerifiedTheorems.citationContext th
    val state = {constants = constants, used = ref (TermToObt.keywords @ List.map #1 constants), needed = ref [], abbrevs = [], expand = fn t => t}
    val text = TermToObt.pretty 0 (TermToObt.term state constants (#proofProgram th) (SOME (#statement th)))
    fun isWord c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
    fun link word =
      if List.exists (fn r : VerifiedTheorems.TheoremRecord => #name r = word) (#records index)
      then htAA [htAttr "class" "sym-link", htAttr "href" (References.recordPage word)] (html_escape word)
      else case References.lookup word of
               SOME d => htAA [htAttr "class" "sym-link", htAttr "href" (References.declarationHref d)] (html_escape word)
             | NONE => html_escape word
    (* the symbols of tools/view_obt.py *)
    fun symbol word = case word of
        "fn" => g_greek_small_lamda | "Forall" => g_for_all | "Exists" => s_exis | "And" => s_and
      | "Pi" => g_greek_cap_pi | "Sigma" => g_greek_cap_sigma | _ => ""
    val link = fn word => if symbol word = "" then link word else symbol word
    val marks = str_replace "=>" g_rightwards_double_arrow o str_replace "->" g_rightwards_arrow
                o str_replace "*" g_multiplication_sign
    fun html rest =
      if Substring.isEmpty rest then []
      else let val (word, rest) = Substring.splitl isWord rest
               val (other, rest) = Substring.splitl (not o isWord) rest
           in (if Substring.isEmpty word then "" else link (Substring.string word)) ^
              html_escape (marks (Substring.string other)) :: html rest end
  in if size text > obt_proof_limit then NONE else SOME (String.concat (html (Substring.full text))) end
  handle TermToObt.NotTranslated _ => NONE | DependentTypeChecker.TypeError _ => NONE;

fun write_record (th: VerifiedTheorems.TheoremRecord) =
  let val num = "NBG-" ^ pad3 (#id th)
      val name = #name th
      val in_systems_row =
        if VerifiedTheorems.proofKind th = VerifiedTheorems.Definitional then ""
        else case in_systems_cell name of
                 NONE => ""
               | SOME cell => htTr (htThA [htAttr "class" "field-name"] in_systems_label ^
                                    htTdA [htAttr "class" "field-value"] cell) ^ "\n            "
      val body = render_nbg_sections [("record", "Details", "", [render_nbg_row_with in_systems_row th])] ^
        (case References.lookup name of
             SOME {kind = References.RecordedAxiom, statement = ty, ...} => htH2 "Kernel declaration" ^ htPre
               (html_escape name ^ " : " ^ linked_term false (fn () => term_to_unicode ty))
           | _ => "")
      val kind = VerifiedTheorems.proofKind th
      val label = (case kind of VerifiedTheorems.Derived => "Theorem"
                              | VerifiedTheorems.Definitional => "Definition"
                              | VerifiedTheorems.Axiomatic => "Axiom") ^
                  (if !References.strictPages andalso MKTD2Classification.isSchema name
                   then " schema " else " ")
      val derived = kind = VerifiedTheorems.Derived
      val proof = References.proofPage name
      val _ = if derived then write_both proof (make_page ("Proof of " ^ html_escape name,
        htAA [htAttr "href" (References.recordPage name)] "Theorem",
        let
          val term = linked_term false (fn () => term_to_unicode (#proofProgram th))
        in
          case obt_proof th of
              SOME text => htH2 "Checked proof" ^ htPreA [htAttr "id" proof_id] text ^
                           htH2 "The same term in the notation of the outline, with its type annotations" ^ htPre term
            | NONE => htH2 "Checked proof" ^ htPreA [htAttr "id" proof_id] term
        end)) else ()
  in write_both (References.recordPage name)
       (make_page (label ^ html_escape name, num ^ " &middot; " ^ outline_back (), body ^
         (if derived then htP (htAA [htAttr "href" proof] "Checked proof") else ""))) end;

(* The outline rows of the records and of the kernel declarations (outline2_rows); both
   outlines are built from these. *)
fun outline_parts () =
  let val o2rows = outline2_rows ()
      val () = outline2_check_defined o2rows
      val nRecords = List.length (#records index)
  in (List.take (o2rows, nRecords), List.drop (o2rows, nRecords)) end;
(* The outlines of MKTD3 and MKTD2 begin with the rules of the types that .mktd3 files use. *)
val types_file = "mktd3/theories/mktd3_types.obt";
fun rules_notes system =
  "The rules of the types. Not written yet: the universes." ::
  (if system = nameMKTD2 then [nameMKTD2 ^ " restricts these rules further (docs/reference/rules/mktd2_rules.tex); the blocks do not show it."] else []);
fun rules_html system = outline_rules_html types_file (rules_notes system) (valOf (theory_file_fragments types_file "rules"));
fun rules_text system = outline_rules_text types_file (rules_notes system);
fun outline_row (r as (_, kind, name, _, _, _)) =
  {name = name, kind = kind, html = outline2_html [r], text = outline2_plain [r]};
fun outline_decls_of declRows k = List.filter (fn (_, kind, _, _, _, _) => kind = k) declRows;
(* [WHY] The axioms as declared in the kernel and the postulates are the last two sections, whatever
   the sections of the .mktd3 files are called: the pages link to the rows of the declared axioms.
   Shared by the MKTD3 and MKTD2 outlines (#8233). The declared axioms share their names with the
   records: the namespace "kernel" keeps their anchors distinct (kernel__axm_...). *)
fun outline_with_declarations tree0 declsOf =
  let
    fun collapsed (title, st, rs) =
      OlSection {title = title, expanded = true, namespace = st,
                 children = List.map (fn r => OlItem (outline_row r, [])) rs}
    val declaredAxioms = collapsed ("Axioms as declared in the kernel", SOME "kernel", declsOf "Axm")
  in
    tree0 @ [declaredAxioms, collapsed ("Postulates", NONE, declsOf "Pst")]
  end;

(* Outline occurrences use the declaration of their symbol. The legacy notation printer
   and the AST printer can spell the same page address in two ways. *)
fun prepare_dependent_outline tree =
  let
    fun rows (OlItem (row, _) : outline_node) = [row]
      | rows (OlSection {children, ...}) = List.concat (List.map rows children)
    val existing = List.concat (List.map rows tree)
    fun present name = List.exists (fn (row: outline_row) => #name row = name) existing
    val paths = HashArray.hash 256 : bool HashArray.hash
    fun remember path = (HashArray.update (paths, path, true); path)
    val _ = List.app (fn (row: outline_row) => ignore (outline_map_hrefs remember (#html row))) existing
    fun used path = Option.isSome (HashArray.sub (paths, path))
    fun legacy slug = "symbols/" ^ slug ^ ".html"
    fun slugOf page = String.extract (OS.Path.base page, size "mktd3_symbol_", NONE)
    val symbolAliases = List.mapPartial (fn d =>
          if present (#name d) then SOME (legacy (slugOf (#href d)), #name d) else NONE) (#symbols index)
    (* Independent syntax has its own notation row. Where the signature already declares
       the construct, its notation (for example equality) links to the type former. *)
    val formers = [("eq-pred", "Id"), ("pi-binder", "Pi"), ("func-arrow", "Pi"),
                   ("sigma-binder", "Sigma"), ("prod-type", "Sigma"), ("type-iff", "Iff")]
    fun existingTarget slug target =
      case target of SOME name => if present name then SOME name else NONE
        | NONE => case List.find (fn (s, n) => s = slug andalso present n) formers of
                    SOME (_, n) => SOME n | NONE => NONE
    (* the notations that do not belong to one constant *)
    fun referenceForm slug = case slug of
        "mktd3-application" => " " ^ notation_form (NfMixfix "_ _")
      | "exists-binder" => " " ^ notation_form (NfBinder s_exis)
      | "lambda-binder" => " " ^ notation_form (NfBinder g_greek_small_lamda)
      | _ => ""
    fun referenceRow kind (slug, title, page) =
      let val num = outline2_pad 9 ""
      in OlItem ({name = slug, kind = kind,
        html = htSpanA [htAttr "class" "ol-num"] num ^
               htSpanA [htAttr "class" ("ol-kind ol-" ^ kind)] (kind ^ " ") ^
               htAA [htAttr "class" "ol-name", htAttr "href" page] (html_escape slug) ^
               html_escape (referenceForm slug) ^ "   " ^ outline_comment_html title ^ "\n",
        text = num ^ kind ^ " " ^ slug ^ referenceForm slug ^ "   " ^ outline_comment_text title ^ "\n"}, []) end
    val notations = ("mktd3-application", "Function application", legacy "mktd3-application", NONE) ::
      List.map (fn {href, title, target, ...} => (slugOf href, title, href, target)) (#notation index)
    val active = List.filter (fn (s, _, page, _) => used (legacy s) orelse used page) notations
    val syntax = List.mapPartial (fn (s, title, page, t) =>
          if Option.isSome (existingTarget s t) then NONE else SOME (referenceRow notationWord (s,title,page))) active
    val aliases = List.concat (List.map (fn (s, _, page, t) =>
          let val name = case existingTarget s t of SOME n => n | NONE => s
          in [(legacy s, name), (page, name)] end) active)
    val syntaxSection = OlSection {title = "Notation", expanded = true, namespace = NONE, children = syntax}
    val prepared = outline_prepare {aliases = symbolAliases @ aliases, definitions = [], tree = syntaxSection :: tree}

    (* Move a declaration ahead of its first local use. Other rows keep their order.
       The type formers use primitive notation in their own signatures. *)
    fun arrange namespace (OlSection {title, expanded, namespace = own, children}) =
          let val scope = case own of NONE => namespace | SOME _ => own
              val children' = List.map (arrange scope) children
              fun id (OlItem (r,_)) = SOME (outline_derived_name scope (#name r)) | id _ = NONE
              fun uses (OlItem (r,_)) =
                    let val refs = ref []
                        fun collect path = (if String.isPrefix "#" path then refs := String.extract (path,1,NONE) :: !refs else (); path)
                    in ignore (outline_map_hrefs collect (#html r)); !refs end
                | uses _ = []
              val named = List.mapPartial (fn n => Option.map (fn k => (k,n)) (id n)) children'
              fun deps k n =
                    let val references = uses n
                    in List.filter (fn (d,_) => d <> k andalso List.exists (fn name => name = d) references) named end
              val done = ref ([] : string list)
              fun emit trail n = case id n of NONE => [n] | SOME k =>
                    if List.exists (fn d => d = k) (!done) then []
                    else if List.exists (fn d => d = k) trail then raise Fail ("cyclic outline declarations: " ^ String.concatWith ", " (k :: trail))
                    else let val prior = List.concat (List.map (fn (_,d) => emit (k :: trail) d) (deps k n))
                         in done := k :: !done; prior @ [n] end
          in OlSection {title = title, expanded = expanded, namespace = own,
                        children = List.concat (List.map (emit []) children')} end
      | arrange _ n = n
    val ordered = List.map (arrange NONE) prepared
  (* [WHY] the definitions only in this last pass: it renumbers, and a number that is a link already
     would not be read as a number column *)
  in outline_prepare {aliases = [], definitions = outline2_definitions (), tree = ordered} end;
