(* ========================================================================= *)

(* Dedicated Symbol Pages (generated/symbols/*.html)      *)
(* Explains how each quotation/antiquotation, encoding/decoding, embedding,  *)
(* interpretation, type/sort, binder, conditional, and delimiter symbol      *)
(* should be understood in MKTD1-system (MKTD1-theory) and MKTD2-system (MKTD2-theory). *)
(* Uses shared HTML/text escaping and file I/O helpers from html_common.ML.  *)
(* ========================================================================= *)

use "html_common.ML";
open HtmlCommon;

(* [WHY] Symbol kinds and signatures used by many rows below; one definition each, so the
   wording cannot drift between symbols (#8097 clarity audit 2026-11-28). *)
val kind_unary_pred = "Predicate Symbol (Unary Class Predicate)";
val kind_unary_postfix_pred = "Predicate Symbol (Unary Postfix Class Predicate)";
val kind_binary_rel = "Predicate Symbol (Binary Class Relation)";
val kind_side_condition = "Predicate Symbol (Metatheoretic Side-Condition Predicate)";
val kind_unary_op = "Functional Symbol (Unary Class Operator)";
val kind_binary_op = "Functional Symbol (Binary Class Operator)";
val kind_constant = "Functional Symbol (0-ary Class Constant)";
val kind_ordinal_numeral = "Functional Symbol (0-ary Ordinal Numeral Constant)";
val sig_unary_pred = ("Class.Expression " ^ gRightwardsArrow ^ " Fm   |   Class " ^ gRightwardsArrow ^ " Bool");
val sig_unary_op = ("Class.Expression " ^ gRightwardsArrow ^ " Class.Expression   |   Class " ^ gRightwardsArrow ^ " Class");
val sig_binary_op = ("Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression   |   Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Class");
val sig_binary_rel = ("Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm   |   Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Bool");
val sig_constant = "Class.Expression (0-ary)   |   Class";

(* [WHY] "Symbol" has several senses (glossary entry "symbol"). Only a symbol of the theory or
   of its logic has defining laws; ':' or a parenthesis is notation, '@' only appears in printed
   schemes of types. Each page states its kind and the formal system it belongs to, from this one
   table; the build stops if a page has no row (until 2026-11-28 the system was guessed by
   searching page titles for "MKTD1"/"MKTD2", in three separate places). *)
datatype symbol_role =
    RoleTheory       (* a predicate, operation or constant of MKTD, with defining laws *)
  | RoleLogic        (* a connective, quantifier or type former of the logic *)
  | RoleMeta         (* a reflective symbol: speaks about syntax or derivability *)
  | RoleJudgement    (* forms a judgement of the framework, not part of formulas *)
  | RoleNotation     (* punctuation or part of a binder; carries no meaning of its own *)
  | RoleSort         (* the name of a sort or type *)
  | RoleVariable     (* letters used as variables *)
  | RoleAnnotation   (* printer annotation, only in displayed schemes of types *)
  | RoleMetatheory   (* notation of the metatheory (semantic values); in neither language *)
  | RoleOverview     (* a page that surveys several symbols *)

datatype symbol_system = InMKTD1 | InMKTD2 | InBoth | InNeither

val symbol_roles : (string * symbol_role list * symbol_system) list = [
  ("quotation.html", [RoleMeta], InMKTD1),
  ("antiquotation.html", [RoleMeta], InMKTD1),
  ("metalevel-brackets.html", [RoleNotation], InMKTD1),
  ("enc.html", [RoleMeta], InMKTD1),
  ("dec.html", [RoleMeta], InMKTD1),
  ("emb.html", [RoleMeta], InMKTD1),
  ("mu-interpretation.html", [RoleMetatheory], InNeither),
  ("eval.html", [RoleMeta], InMKTD1),
  ("class-type.html", [RoleSort], InBoth),
  ("typing-colon.html", [RoleNotation, RoleJudgement], InBoth),
  ("type-sort.html", [RoleSort], InBoth),
  ("fm-sort.html", [RoleSort], InMKTD1),
  ("stmt-sort.html", [RoleSort], InMKTD1),
  ("ctx-sort.html", [RoleSort], InMKTD1),
  ("theory-sort.html", [RoleSort], InMKTD1),
  ("prf-sort.html", [RoleSort], InMKTD1),
  ("implicit-substitution.html", [RoleMeta], InMKTD1),
  ("explicit-substitution.html", [RoleLogic], InMKTD1),
  ("where-let.html", [RoleNotation], InMKTD1),
  ("binders.html", [RoleOverview], InBoth),
  ("conditionals-if-dep.html", [RoleTheory], InMKTD1),
  ("formula-metavariables.html", [RoleVariable], InMKTD1),
  ("parentheses.html", [RoleNotation], InBoth),
  ("stored-type-brackets.html", [RoleAnnotation], InMKTD1),
  ("square-brackets.html", [RoleNotation], InBoth),
  ("delimiters-brackets.html", [RoleOverview], InBoth),
  ("variables.html", [RoleVariable, RoleOverview], InBoth),
  ("class-comprehension.html", [RoleTheory], InMKTD1),
  ("impl-conn.html", [RoleLogic], InMKTD1),
  ("func-arrow.html", [RoleLogic], InMKTD2),
  ("iff-conn.html", [RoleLogic], InMKTD1),
  ("type-iff.html", [RoleLogic], InMKTD2),
  ("prod-type.html", [RoleLogic], InMKTD2),
  ("and-conn.html", [RoleLogic], InMKTD1),
  ("or-conn.html", [RoleLogic], InMKTD1),
  ("neg-conn.html", [RoleLogic], InMKTD1),
  ("top-const.html", [RoleLogic], InMKTD1),
  ("bot-const.html", [RoleLogic], InMKTD1),
  ("unit-type.html", [RoleLogic], InMKTD2),
  ("void-type.html", [RoleLogic], InMKTD2),
  ("bool-true.html", [RoleMetatheory], InNeither),
  ("bool-false.html", [RoleMetatheory], InNeither),
  ("forall-binder.html", [RoleLogic], InMKTD1),
  ("exists-binder.html", [RoleLogic], InMKTD1),
  ("uniq-binder.html", [RoleLogic], InMKTD1),
  ("exists-uniq-binder.html", [RoleLogic], InMKTD1),
  ("iota-binder.html", [RoleLogic], InMKTD1),
  ("eps-binder.html", [RoleLogic], InMKTD1),
  ("lambda-binder.html", [RoleLogic], InMKTD2),
  ("sigma-binder.html", [RoleTheory, RoleLogic], InBoth),
  ("pi-binder.html", [RoleTheory, RoleLogic], InBoth),
  ("in-pred.html", [RoleTheory], InBoth),
  ("notin-pred.html", [RoleTheory], InMKTD1),
  ("eq-pred.html", [RoleTheory], InBoth),
  ("neq-pred.html", [RoleTheory], InMKTD1),
  ("sub-pred.html", [RoleTheory], InBoth),
  ("set-pred.html", [RoleTheory], InBoth),
  ("proper-pred.html", [RoleTheory], InBoth),
  ("emptyset-const.html", [RoleTheory], InBoth),
  ("universal-class-const.html", [RoleTheory], InBoth),
  ("power-op.html", [RoleTheory], InBoth),
  ("trans-pred.html", [RoleTheory], InBoth),
  ("ord-pred.html", [RoleTheory], InBoth),
  ("on-const.html", [RoleTheory], InBoth),
  ("bigunion-op.html", [RoleTheory], InBoth),
  ("biginter-op.html", [RoleTheory], InBoth),
  ("binunion-op.html", [RoleTheory], InBoth),
  ("bininter-op.html", [RoleTheory], InBoth),
  ("dom-op.html", [RoleTheory], InBoth),
  ("valof-op.html", [RoleTheory], InBoth),
  ("image-op.html", [RoleTheory], InBoth),
  ("singleton-op.html", [RoleTheory], InBoth),
  ("singleton-pred.html", [RoleTheory], InMKTD1),
  ("upair-op.html", [RoleTheory], InBoth),
  ("opair-op.html", [RoleTheory], InBoth),
  ("set-valued-pred.html", [RoleTheory], InMKTD1),
  ("concentrated-pred.html", [RoleTheory], InMKTD1),
  ("flat-pred.html", [RoleTheory], InMKTD1),
  ("family-pred.html", [RoleTheory], InMKTD1),
  ("class-func-pred.html", [RoleTheory], InMKTD1),
  ("injective-pred.html", [RoleTheory], InMKTD1),
  ("func-pred.html", [RoleTheory], InBoth),
  ("semi-singleton-pred.html", [RoleTheory], InMKTD1),
  ("sss-pred.html", [RoleTheory], InMKTD1),
  ("card-leq-pred.html", [RoleTheory], InMKTD1),
  ("card-lt-pred.html", [RoleTheory], InMKTD1),
  ("card-op.html", [RoleTheory], InBoth),
  ("card-pred.html", [RoleTheory], InBoth),
  ("hereditary-pred.html", [RoleTheory], InMKTD1),
  ("powerful-pred.html", [RoleTheory], InMKTD1),
  ("pairful-pred.html", [RoleTheory], InMKTD1),
  ("tight-pred.html", [RoleTheory], InMKTD1),
  ("universe-pred.html", [RoleTheory], InBoth),
  ("mark-op.html", [RoleTheory], InMKTD1),
  ("pr1-op.html", [RoleTheory], InBoth),
  ("pr2-op.html", [RoleTheory], InBoth),
  ("arrow-op.html", [RoleTheory], InBoth),
  ("w-closed-pred.html", [RoleTheory], InBoth),
  ("w-type-op.html", [RoleTheory], InBoth),
  ("ind-pred.html", [RoleTheory], InBoth),
  ("omega-const.html", [RoleTheory], InBoth),
  ("class-if-then-else.html", [RoleTheory], InMKTD1),
  ("simple-if.html", [RoleTheory], InMKTD1),
  ("let-binder.html", [RoleLogic], InBoth),
  ("fst-op.html", [RoleLogic], InMKTD2),
  ("snd-op.html", [RoleLogic], InMKTD2),
  ("turnstile-derivability.html", [RoleMeta, RoleJudgement], InMKTD1),
  ("fv-op.html", [RoleMeta], InMKTD1),
  ("ifv-pred.html", [RoleMeta], InMKTD1),
  ("ffi-pred.html", [RoleMeta], InMKTD1),
  ("nfv-pred.html", [RoleMeta], InMKTD1),
  ("fresh-pred.html", [RoleMeta], InMKTD1),
  ("variable-sort.html", [RoleSort], InMKTD1),
  ("expression-sort.html", [RoleSort], InMKTD1),
  ("name-sort.html", [RoleSort], InMKTD1),
  ("bool-sort.html", [RoleMetatheory], InNeither),
  ("prop-sort.html", [RoleSort], InMKTD2),
  ("lcewip-sort.html", [RoleSort], InMKTD1),
  ("empty-list-const.html", [RoleMeta], InMKTD1),
  ("comma-delim.html", [RoleNotation], InBoth),
  ("dot-delim.html", [RoleNotation], InBoth),
  ("subst-slash.html", [RoleNotation], InMKTD1),
  ("model-const.html", [RoleMetatheory], InNeither),
  ("nat-model-pred.html", [RoleTheory], InMKTD1),
  ("numeral-0.html", [RoleTheory], InMKTD1),
  ("numeral-1.html", [RoleTheory], InMKTD1),
  ("numeral-2.html", [RoleTheory], InMKTD1),
  ("numeral-3.html", [RoleTheory], InMKTD1),
  ("theory-tau.html", [RoleMeta], InMKTD1),
  ("theory-fau.html", [RoleMeta], InMKTD1),
  ("theory-eau.html", [RoleMeta], InMKTD1),
  ("theory-wau.html", [RoleMeta], InMKTD1),
  ("ordered-pair.html", [RoleTheory], InBoth),
  ("definitional-eq.html", [RoleMetatheory], InNeither),
  ("limit-ord-pred.html", [RoleTheory], InMKTD1),
  ("indexed-union-closed-pred.html", [RoleTheory], InMKTD1),
  ("v-stage-laws-pred.html", [RoleTheory], InMKTD1),
  ("v-stage-graph-const.html", [RoleTheory], InMKTD1),
  ("set-rank-laws-pred.html", [RoleTheory], InMKTD1),
  ("set-rank-graph-const.html", [RoleTheory], InMKTD1),
  ("restrict-op.html", [RoleTheory], InBoth),
  ("transfinite-approx-pred.html", [RoleTheory], InMKTD1),
  ("transfinite-rec-op.html", [RoleTheory], InMKTD1),
  ("von-neumann-step-g-op.html", [RoleTheory], InBoth),
  ("subst-var-op.html", [RoleTheory], InBoth)
];

fun symbol_role_info (slug: string) : symbol_role list * symbol_system =
  case List.find (fn (s, _, _) => s = slug) symbol_roles of
      SOME (_, r, sy) => (r, sy)
    | NONE => raise Fail ("symbol_pages.ML: no row in symbol_roles for " ^ slug);

fun role_text (r: symbol_role) : string =
  case r of
      RoleTheory => "symbol of the theory (a predicate, operation or constant of MKTD)"
    | RoleLogic => "logical symbol (connective, quantifier or type former)"
    | RoleMeta => "reflective symbol (speaks about syntax or derivability)"
    | RoleJudgement => "judgement symbol (forms a judgement, not a formula)"
    | RoleNotation => "notation (punctuation or part of a binder, no meaning of its own)"
    | RoleSort => "name of a sort or type"
    | RoleVariable => "variable letters"
    | RoleAnnotation => "printer annotation (only in displayed schemes of types)"
    | RoleMetatheory => "notation of the metatheory (not in either formal language)"
    | RoleOverview => "overview of several symbols";

fun role_short (r: symbol_role) : string =
  case r of
      RoleTheory => "theory"
    | RoleLogic => "logical"
    | RoleMeta => "reflective"
    | RoleJudgement => "judgement"
    | RoleNotation => "notation"
    | RoleSort => "sort"
    | RoleVariable => "variables"
    | RoleAnnotation => "annotation"
    | RoleMetatheory => "metatheory"
    | RoleOverview => "overview";

fun system_text (sy: symbol_system) : string =
  case sy of
      InMKTD1 => "MKTD1"
    | InMKTD2 => "MKTD2"
    | InBoth => "MKTD1 and MKTD2"
    | InNeither => "neither (metatheory)";

(* Laws and a formation rule exist only for symbols that build expressions with a meaning. *)
fun has_laws (slug: string) : bool =
  List.exists (fn r => r = RoleTheory orelse r = RoleLogic orelse r = RoleMeta orelse r = RoleSort)
    (#1 (symbol_role_info slug));

fun symbol_kind_html slug =
  String.concatWith "; " (List.map role_text (#1 (symbol_role_info slug))) ^ " (" ^ htAA [htAttr "href" "../glossary.html#symbol", htAttr "class" "sym-link"] ("what \"symbol\" means") ^ ")";

val personal_symbol_pages : (string * string * string * string * string * string * string * string * string * (string * string) list) list = [
  ("quotation.html",
   (gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark),
   "\\langle \\dots \\rangle",
   ("Explicit Syntactic Quotation Brackets (Syntax Coding: A.Expression " ^ gRightwardsArrow ^ " Class)"),
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("A.Expression " ^ gRightwardsArrow ^ " Class (or Fm " ^ gRightwardsArrow ^ " Class)"),
   ("Encodes an already formed finite syntactic formula or expression " ^ htCode ("e : A.Expression") ^ " into its canonical hereditary set code " ^ htCode ("Enc_A(e) " ^ gElementOf ^ " Code_A " ^ gSubsetOfOrEqualTo ^ " V") ^ " inside " ^ htStrong ("MKTD1-system (MKTD1-theory)") ^ " and " ^ htStrong ("MKTD2-system (MKTD2-theory)") ^ " (does not reify arbitrary unnameable semantic classes into syntax)."),
   (htP ("In the " ^ htStrong ("Morse-Kelley + Tarski + Dunaev") ^ " foundational framework &mdash; " ^ htStrong ("MKTD1-system (MKTD1-theory, MKTD1-framework)") ^ " and " ^ htStrong ("MKTD2-system (MKTD2-theory, MKTD2-framework)") ^ " &mdash; " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallAlpha ^ gSingleRightPointingAngleQuotationMark) ^ " denotes " ^ htStrong ("explicit syntactic quotation") ^ " (Corner / Guillemet Quotation). Rather than confusing a formula " ^ htCode (gMathBoldSmallAlpha ^ " : Fm") ^ " (or expression " ^ htCode ("e : A.Expression") ^ ") with its semantic denotation or its code inside the universe of classes, quotation explicitly maps finite syntax into the valid-code carrier " ^ htCode ("Code_A " ^ gSubsetOfOrEqualTo ^ " V") ^ ":")) ^ htUl ((htLi (htStrong ("Acts on Existing Syntax (Not Arbitrary Semantic Reification)") ^ ": Quotation consumes an already represented finite syntactic expression " ^ htCode ("e : A.Expression") ^ " and produces its set code " ^ htCode ("Enc_A(e) : Class") ^ ". By the cardinal/diagonal obstruction in " ^ htCode "130_classes_as_types.tex" ^ ", countable finite syntax cannot name every semantic class (e.g. every function " ^ htCode ("N " ^ gRightwardsArrow ^ " {0,1}") ^ "), nor is semantic valuation injective on syntax (" ^ htCode ("Enc(" ^ gSingleLeftPointingAngleQuotationMark ^ "0+0" ^ gSingleRightPointingAngleQuotationMark ^ ") " ^ gNotEqualTo ^ " Enc(" ^ gSingleLeftPointingAngleQuotationMark ^ "0" ^ gSingleRightPointingAngleQuotationMark ^ ")") ^ " despite equal denotation).")) ^ (htLi (htStrong ("Compositional Quasi-Quotation") ^ ": Inside a quoted expression " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark) ^ ", logical connectives and binders are quoted as AST constructors unless spliced at the syntactic level via antiquotation " ^ htCode (gMathLeftWhiteSquareBracket ^ " ... " ^ gMathRightWhiteSquareBracket) ^ " (angle brackets are quotation brackets, never antiquotation; NOTATION.txt).")) ^ htLiOpen ^ htStrong ("Role in Reflection &amp; Incompleteness") ^ ": Used throughout Section " ^ ref_entry "rul_soundness_of_full_theory" ^ "&ndash;" ^ ref_entry "thm_dunaev_second_projection" ^ (", Section 4 (Metalogical Laws), and Section 5 (L" ^ gLatinSmallOWithDiaeresis ^ "b's Theorem ") ^ ref_entry "thm_loeb" ^ (" and G" ^ gLatinSmallOWithDiaeresis ^ "del's Second Incompleteness Theorem ") ^ ref_entry "thm_second_incompleteness" ^ (") to state provability " ^ htCode (gMathScriptCapT ^ " " ^ gRightTack ^ " " ^ gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallAlpha ^ gSingleRightPointingAngleQuotationMark) ^ " cleanly." ^ htLiClose)),
   ("(" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " " ^ gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallAlpha ^ gSingleRightPointingAngleQuotationMark ^ ") " ^ gLogicalAnd ^ " (" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " " ^ gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallBeta ^ gSingleRightPointingAngleQuotationMark ^ ") " ^ gRightwardsDoubleArrow ^ " (" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " " ^ gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " " ^ gMathBoldSmallBeta ^ gSingleRightPointingAngleQuotationMark ^ ")"),
   [rel_entry "axm_meta_conecessitation",
    rel_entry "thm_loeb",
    rel_entry "thm_second_incompleteness",
    ("antiquotation.html", ("Explicit Antiquotation " ^ gMathLeftWhiteSquareBracket ^ " ... " ^ gMathRightWhiteSquareBracket)),
    ("enc.html", "Syntactic Encoding Enc")]),

  ("antiquotation.html",
   (gMathLeftWhiteSquareBracket ^ " ... " ^ gMathRightWhiteSquareBracket),
   "[\\![ \\dots ]\\!]",
   "Explicit Antiquotation Brackets (EAnti)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("A.Expression " ^ gRightwardsArrow ^ " A"),
   ("Antiquotation " ^ htCode (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket) ^ " takes a syntactic expression " ^ htCode ("u : A.Expression") ^ " one level down to " ^ htCode "A" ^ ": it splices " ^ htCode "u" ^ " into the surrounding quoted syntax " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark) ^ " (constructor " ^ htCode "EAnti" ^ "). It is the inverse direction of quotation. Evaluation of an expression is a different constructor with its own notation, " ^ htCode "eval(u)" ^ " (" ^ htCode "EEval" ^ ")."),
   (htP ("In " ^ htStrong "MKTD1-system" ^ " quotation and antiquotation are dual constructors of the expression layer (" ^ htCode "typetheory.ML" ^ "): quotation " ^ htCode ("HQuote : A " ^ gRightwardsArrow ^ " A.Expression") ^ " goes one metalevel up, antiquotation " ^ htCode ("EAnti : A.Expression " ^ gRightwardsArrow ^ " A") ^ " goes one metalevel down. Evaluation " ^ htCode "EEval" ^ ", written " ^ htCode "eval(u)" ^ ", is a separate constructor (" ^ htAA [htAttr "href" "eval.html"] "eval.html" ^ ").")) ^ htOl ((htLi (htStrong "Brackets" ^ " (NOTATION.txt): quotation is written with angle brackets, " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallPhi ^ gSingleRightPointingAngleQuotationMark) ^ " in Unicode and " ^ htCode "\\langle\\varphi\\rangle" ^ " in LaTeX; antiquotation is written with white square brackets " ^ htCode (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket) ^ " (ASCII " ^ htCode "[|u|]" ^ "). Angle brackets are never antiquotation brackets.")) ^ (htLi (htStrong ("Splicing inside a quotation") ^ ": " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ " " ^ gForAll ^ "x:Class. " ^ gMathLeftWhiteSquareBracket ^ "Dec_Fm(c)" ^ gMathRightWhiteSquareBracket ^ " " ^ gSingleRightPointingAngleQuotationMark) ^ " places the syntax tree " ^ htCode "Dec_Fm(c)" ^ " under the quoted binder.")) ^ htLi (htStrong ("Not evaluation, not a scope") ^ ": white square brackets mean only antiquotation. Evaluation is " ^ htCode "eval(u)" ^ " (" ^ htCode "EEval" ^ "); scopes are delimited by binders and parentheses.") ^ htLi (htStrong "Pairs" ^ ": the ordered pair is written " ^ htCode ("(a, b)") ^ " (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ "); angle brackets never denote a pair.")),
   (gSingleLeftPointingAngleQuotationMark ^ "(" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " " ^ gMathLeftWhiteSquareBracket ^ "Enc(" ^ gMathBoldSmallAlpha ^ ")" ^ gMathRightWhiteSquareBracket ^ ") " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallAlpha ^ gSingleRightPointingAngleQuotationMark),
   [("quotation.html", ("Explicit Quotation " ^ gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark)),
    ("enc.html", "Syntactic Encoding Enc"),
    ("dec.html", "Syntactic Decoding Dec"),
    rel_entry "def_dunaev_ordered_pair"]),

  ("metalevel-brackets.html",
   (gLeftWhiteCurlyBracket ^ " ... " ^ gRightWhiteCurlyBracket),
   "\\lbrace\\!\\!\\lvert \\dots \\rvert\\!\\!\\rbrace",
   ("Variable-Name Brackets " ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ " (a Variable as a Syntactic Object)"),
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("Variable " ^ gRightwardsArrow ^ " Variable"),
   (htCode (gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket) ^ " denotes the variable " ^ htCode "v" ^ " itself, as an element of the sort " ^ htCode "Variable" ^ ", where a hygiene predicate or a substitution needs the variable as data rather than as an occurrence (formation rule F.16: " ^ htCode ("(v : Variable) " ^ gLongRightwardsDoubleArrow ^ " (" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ " : Variable)") ^ ")."),
   (htP ("White curly brackets " ^ htCode (gLeftWhiteCurlyBracket ^ " ... " ^ gRightWhiteCurlyBracket) ^ " (U+2983 / U+2984; ASCII " ^ htCode ("{| ... |}") ^ ") have one meaning: they mark a variable name used as a syntactic object (constructor " ^ htCode "IVariable_t" ^ "). They are not set or class braces (those are " ^ htCode ("{ ... }") ^ "), not quotation (" ^ htCode (gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark) ^ ") and not antiquotation (" ^ htCode (gMathLeftWhiteSquareBracket ^ " ... " ^ gMathRightWhiteSquareBracket) ^ ").")),
   (gLeftWhiteCurlyBracket ^ "x" ^ gRightWhiteCurlyBracket ^ " : Variable"),
   [("quotation.html", ("Explicit Quotation " ^ gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark)),
    ("antiquotation.html", ("Antiquotation " ^ gMathLeftWhiteSquareBracket ^ " ... " ^ gMathRightWhiteSquareBracket)),
    ("variable-sort.html", "Variable Sort")]),

  ("enc.html",
   "Enc",
   "\\mathsf{Enc}",
   ("Syntactic Encoding Operator (A.Expression " ^ gRightwardsArrow ^ " Code_A " ^ gSubsetOfOrEqualTo ^ " Class)"),
   "Encoding, Decoding &amp; Reflection",
   ("A.Expression " ^ gRightwardsArrow ^ " Class  (and Fm " ^ gRightwardsArrow ^ " Class, Prf " ^ gRightwardsArrow ^ " Class)"),
   ("Injectively encodes any finite syntactic expression, formula, context, or proof tree into its valid-code domain " ^ htCode ("Code_A " ^ gSubsetOfOrEqualTo ^ " V " ^ gSubsetOfOrEqualTo ^ " Class") ^ " in " ^ htStrong ("MKTD1-system (MKTD1-theory)") ^ " and " ^ htStrong ("MKTD2-system (MKTD2-theory)") ^ "."),
   htP (htStrong ("How to Understand " ^ htCode "Enc" ^ " (" ^ htCode "Enc_A" ^ "):")) ^ (htP ("In Dunaev's refinement of Morse-Kelley + Tarski &mdash; " ^ htStrong ("MKTD1-system (MKTD1-theory)") ^ " and " ^ htStrong ("MKTD2-system (MKTD2-theory)") ^ " &mdash; finite syntax is reflected inside the universe of classes via hereditary set codes in " ^ htCode ("Code_A = im(Enc_A) " ^ gSubsetOfOrEqualTo ^ " V") ^ ". " ^ htCode "Enc_A(e)" ^ " maps an already constructed syntactic entity " ^ htCode ("e : A.Expression") ^ " (such as a variable, class expression, formula " ^ htCode (gMathBoldSmallAlpha ^ " : Fm") ^ ", or proof " ^ htCode ("p : Prf") ^ ") to its canonical set code:")) ^ htUl ((htLi (htStrong ("Injectivity on Syntax (Not Semantic Equivalence)") ^ ": Each AST constructor has a distinct tag, so " ^ htCode ("Enc_A(e_1) = Enc_A(e_2) " ^ gRightwardsDoubleArrow ^ " e_1 = e_2") ^ " as syntactic trees. Distinct expressions with equal denotation (such as " ^ htCode "0+0" ^ " and " ^ htCode "0" ^ ") have distinct codes " ^ htCode ("Enc_A(" ^ gSingleLeftPointingAngleQuotationMark ^ "0+0" ^ gSingleRightPointingAngleQuotationMark ^ ") " ^ gNotEqualTo ^ " Enc_A(" ^ gSingleLeftPointingAngleQuotationMark ^ "0" ^ gSingleRightPointingAngleQuotationMark ^ ")") ^ ".")) ^ (htLiOpen ^ htStrong ("Syntax Round-Trip Identity with " ^ htCode "Dec_A") ^ ": For every well-formed syntactic object " ^ htCode ("e : A.Expression") ^ ", " ^ htCode ("Dec_A(Enc_A(e)) = e") ^ "; conversely, for every class " ^ htCode ("c : Class") ^ ", " ^ htCode ("Enc_A(Dec_A(c)) = c") ^ " holds on the valid-code domain " ^ htCode ("c " ^ gElementOf ^ " Code_A") ^ " (see Entries ") ^ ref_entry "axm_meta_instantiation" ^ "&ndash;" ^ ref_entry "axm_meta_generalisation" ^ ")." ^ htLiClose ^ (htLi (htStrong ("Connection to Quotation") ^ ": For a static formula " ^ htCode (gMathBoldSmallAlpha ^ " : Fm") ^ ", its quotation " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallAlpha ^ gSingleRightPointingAngleQuotationMark) ^ " evaluates to " ^ htCode ("Enc(" ^ gMathBoldSmallAlpha ^ ")") ^ "; superscript " ^ htCode (gMathBoldSmallAlpha ^ gModifierSmallC ^ gModifierSmallO ^ gModifierSmallD ^ gModifierSmallE) ^ " is shorthand for " ^ htCode ("Enc(" ^ gMathBoldSmallAlpha ^ ")") ^ "."))),
   (gForAll ^ "(e:A.Expression). (Dec_A(Enc_A(e)) = e)"),
   [("dec.html", "Syntactic Decoding Operator Dec"),
    ("enc.html", ("G" ^ gLatinSmallOWithDiaeresis ^ "del Code Superscript " ^ gModifierSmallC ^ gModifierSmallO ^ gModifierSmallD ^ gModifierSmallE)),
    ("quotation.html", ("Explicit Quotation " ^ gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark)),
    rel_entry "axm_meta_class_comprehension",
    rel_entry "axm_meta_generalisation"]),

  ("dec.html",
   "Dec",
   "\\mathsf{Dec}",
   ("Syntactic Decoding / Reflection Operator (Class " ^ gRightwardsArrow ^ " A.Expression on Valid Codes Code_A)"),
   "Encoding, Decoding &amp; Reflection",
   ("Class " ^ gRightwardsArrow ^ " A.Expression  (or Class " ^ gRightwardsArrow ^ " Fm)"),
   ("Decodes a class-level syntactic code " ^ htCode ("c " ^ gElementOf ^ " Code_A " ^ gSubsetOfOrEqualTo ^ " V") ^ " back into the corresponding syntactic expression or formula in " ^ htCode "A.Expression" ^ "."),
   htP (htStrong ("How to Understand " ^ htCode "Dec" ^ " (" ^ htCode "Dec_A" ^ "):")) ^ (htPOpen ^ htCode ("Dec_A : Class " ^ gRightwardsArrow ^ " A.Expression") ^ " is the left-inverse of " ^ htCode "Enc_A" ^ ". Given a class " ^ htCode ("c " ^ gElementOf ^ " Code_A") ^ " that encodes a syntactic expression or formula of sort " ^ htCode "A" ^ ", " ^ htCode "Dec_A(c)" ^ " recovers the syntactic AST object so that it can participate in meta-rules (such as Entry ") ^ ref_entry "axm_meta_instantiation" ^ " Class Comprehension Schema and Entry " ^ ref_entry "axm_meta_generalisation" ^ (" Generalisation) or be translated and evaluated via " ^ htCode ("Eval_(A," ^ gGreekSmallRho ^ ")(c) = Val_" ^ gGreekSmallRho ^ "(" ^ gGreekSmallMu ^ "_A(Dec_A(c)))") ^ ":" ^ htPClose) ^ htUl ((htLi (htStrong ("Syntax Round-Trip Law") ^ ": " ^ htCode ("Dec_A(Enc_A(e)) = e") ^ " for every syntactic object " ^ htCode ("e : A.Expression") ^ ", and " ^ htCode ("c " ^ gElementOf ^ " Code_A " ^ gRightwardsDoubleArrow ^ " Enc_A(Dec_A(c)) = c") ^ " (with a fixed fallback default expression for " ^ htCode ("c " ^ gNotAnElementOf ^ " Code_A") ^ ").")) ^ (htLi (htStrong ("Semantic Bridge") ^ ": Combining " ^ htCode "Dec_A" ^ " with type-indexed expression translation " ^ htCode (gGreekSmallMu ^ "_A : A.Expression " ^ gRightwardsArrow ^ " Class.Expression") ^ " and semantic valuation " ^ htCode ("Val_" ^ gGreekSmallRho ^ " : Class.Expression " ^ gRightwardsArrow ^ " Class") ^ " yields " ^ htCode ("Eval_(A," ^ gGreekSmallRho ^ ")(c) = Val_" ^ gGreekSmallRho ^ "(" ^ gGreekSmallMu ^ "_A(Dec_A(c)))") ^ "."))),
   ("(" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " (" ^ gMathLeftWhiteSquareBracket ^ gMathScriptCapC ^ gMathRightWhiteSquareBracket ^ " " ^ gAssertion ^ " Dec(Enc(" ^ gMathBoldSmallAlpha ^ ")))) " ^ gRightwardsDoubleArrow ^ " (" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " (" ^ gMathLeftWhiteSquareBracket ^ gMathScriptCapC ^ gMathRightWhiteSquareBracket ^ " " ^ gAssertion ^ " (" ^ gForAll ^ "x:Class. " ^ gMathBoldSmallAlpha ^ ")))"),
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("mu-interpretation.html", ("Expression Translation " ^ gGreekSmallMu ^ "_A &amp; Valuation " ^ gGreekSmallMu ^ "_" ^ gGreekSmallRho)),
    rel_entry "axm_meta_class_comprehension",
    rel_entry "axm_meta_generalisation"]),

  ("emb.html",
   "Emb",
   "\\mathsf{Emb}",
   "Type-to-Predicate Embedding (Emb, constructors LTpEmb / TyTpEmb)",
   "Embedding &amp; Interpretation",
   ("Type.Expression " ^ gRightwardsArrow ^ " Predicate"),
   (htCode "Emb(A)" ^ " is the predicate of a type expression " ^ htCode "A" ^ ": it holds of " ^ htCode "x" ^ " exactly when " ^ htCode ("x : A") ^ ". A predicate (" ^ htCode "LPredicate_p" ^ ") is either " ^ htCode ("Def(x. " ^ gMathBoldSmallPhi ^ ")") ^ ", given by a formula, or " ^ htCode "Emb(A)" ^ ", given by a type."),
   (htP ("In " ^ htCode "typetheory.ML" ^ " the datatype " ^ htCode "LPredicate_p" ^ " has the two constructors " ^ htCode "LTpDef" ^ " and " ^ htCode "LTpEmb" ^ " (and " ^ htCode "TyPredicate_p" ^ " the analogous " ^ htCode "TyTpDef" ^ " and " ^ htCode "TyTpEmb" ^ "). " ^ htCode "Emb" ^ " therefore turns a type, which is a conglomerate (FACTBOOK section 4), into the corresponding predicate on classes. It does not map classes to expressions and is not an inclusion of universes.")),
   "Emb(Class)",
   [("class-type.html", "Default Type Class"),
    ("type-sort.html", "Kind of Types Type"),
    ("typing-colon.html", "Typing Colon (x : A)")]),
  ("mu-interpretation.html",
   (gGreekSmallMu ^ "_A  /  " ^ gGreekSmallMu ^ "_" ^ gGreekSmallRho),
   "\\mu_{A} \\; / \\; \\mu^{\\mathrm{val}}_{\\rho}",
   ("Type-Indexed Expression Translation (" ^ gGreekSmallMu ^ "_A) &amp; Assignment-Indexed Valuation (" ^ gGreekSmallMu ^ "_" ^ gGreekSmallRho ^ ")"),
   "Embedding &amp; Interpretation",
   (gGreekSmallMu ^ "_A : A.Expression " ^ gRightwardsArrow ^ " Class.Expression  |  " ^ gGreekSmallMu ^ "_" ^ gGreekSmallRho ^ " : A.Expression " ^ gRightwardsArrow ^ " Class"),
   ("Distinguishes the type-indexed syntactic translation " ^ htCode (gGreekSmallMu ^ "_A : A.Expression " ^ gRightwardsArrow ^ " Class.Expression") ^ " (Entry " ^ htCode "axm_meta_generalisation" ^ " 4.02 &amp; " ^ htCode "130_classes_as_types.tex" ^ ") from the assignment-indexed semantic valuation shorthand " ^ htCode (gGreekSmallMu ^ "_" ^ gGreekSmallRho ^ "(e) = Val_" ^ gGreekSmallRho ^ "(" ^ gGreekSmallMu ^ "_A(e)) : Class") ^ "."),
   (htP (htStrong ("Reconciling the Two Signatures of " ^ htCode gGreekSmallMu ^ " in Obelisk:"))) ^ htPOpen ^ "Across the book (" ^ htCode "130_classes_as_types.tex" ^ ") and the catalog (Entries " ^ ref_entry "axm_meta_class_comprehension" ^ " and " ^ ref_entry "axm_meta_generalisation" ^ ("), the symbol " ^ htCode gGreekSmallMu ^ " is used in two distinct, compatible ways depending on whether the subscript is a " ^ htStrong "type/conglomerate" ^ " " ^ htCode ("A : Type") ^ " or a " ^ htStrong ("variable assignment") ^ " " ^ htCode (gGreekSmallRho ^ " : Variable " ^ gRightwardsArrow ^ " Class") ^ ":" ^ htPClose) ^ htUl ((htLiOpen ^ htStrong ("1. Type-Indexed Expression Translation (" ^ htCode (gGreekSmallMu ^ "_A : A.Expression " ^ gRightwardsArrow ^ " Class.Expression") ^ ")") ^ ": In " ^ htCode "130_classes_as_types.tex" ^ " and Entry ") ^ ref_entry "axm_meta_generalisation" ^ (" (" ^ htCode "4.02" ^ ", where " ^ htCode (gGreekSmallMu ^ "_Variable : Variable.Expression " ^ gRightwardsArrow ^ " Class.Expression") ^ "), " ^ htCode (gGreekSmallMu ^ "_A") ^ " is a syntactic translation mapping expressions of sort " ^ htCode "A" ^ " into class expressions." ^ htLiClose) ^ (htLiOpen ^ htStrong ("2. Assignment-Indexed Semantic Valuation (" ^ htCode (gGreekSmallMu ^ "_" ^ gGreekSmallRho ^ " : A.Expression " ^ gRightwardsArrow ^ " Class") ^ ", often written " ^ htCode (gGreekSmallMu ^ "_A") ^ " when " ^ htCode ("A = " ^ gGreekSmallRho) ^ " is an assignment)") ^ ": Composing " ^ htCode (gGreekSmallMu ^ "_A") ^ " with Tarski semantic valuation " ^ htCode ("Val_" ^ gGreekSmallRho ^ " : Class.Expression " ^ gRightwardsArrow ^ " Class") ^ " yields the semantic denotation " ^ htCode (gGreekSmallMu ^ "^val_" ^ gGreekSmallRho ^ "(e) = Val_" ^ gGreekSmallRho ^ "(" ^ gGreekSmallMu ^ "_A(e)) : Class") ^ " (so that in Entry ") ^ ref_entry "axm_meta_class_comprehension" ^ (", " ^ htCode ("x " ^ gElementOf ^ " " ^ gGreekSmallMu ^ "_" ^ gGreekSmallRho ^ "(Dec_A(e)) " ^ gLeftRightDoubleArrow ^ " ((x set) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallAlpha ^ "(x))") ^ " under hygiene condition " ^ htCode ("NFV(e, x)") ^ ")." ^ htLiClose)),
   (gForAll ^ "x:Class. ((x " ^ gElementOf ^ " Val_" ^ gGreekSmallRho ^ "(" ^ gGreekSmallMu ^ "_A(Dec_A(e)))) " ^ gLeftRightDoubleArrow ^ " ((x set) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallAlpha ^ "(x)))"),
   [("eval.html", ("Composite Code Evaluator Eval_(A," ^ gGreekSmallRho ^ ") / eval")),
    ("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("ffi-pred.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    rel_entry "axm_meta_class_comprehension",
    rel_entry "axm_meta_generalisation"]),

  ("eval.html",
   "eval",
   "\\mathsf{eval}",
   "Evaluation eval(u) (constructor EEval)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   ("A.Expression.Expression " ^ gRightwardsArrow ^ " A.Expression   (e.g. Fm.Expression " ^ gRightwardsArrow ^ " Fm)"),
   (htCode "eval(u)" ^ " evaluates the expression " ^ htCode "u" ^ " one metalevel down, under the current assignment (constructor " ^ htCode "EEval" ^ ", " ^ htCode "typetheory.ML" ^ "). It is distinct from antiquotation " ^ htCode (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket) ^ " (" ^ htCode "EAnti" ^ "), which splices " ^ htCode "u" ^ " into a surrounding quotation."),
   htPOpen ^ "Entry " ^ ref_entry "stm_semantic_completeness_of_full_theory" ^ (" is stated with it: " ^ htCode (gForAll ^ "(" ^ gMathBoldSmallPhi ^ ":Fm)(eval(" ^ gMathBoldSmallPhi ^ ") " ^ gEmDash ^ gRightwardsArrow ^ " (" ^ gMathSansSerifItalicCapF ^ ", [] " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ "))") ^ ". Like " ^ htCode "Holds" ^ ", " ^ htCode "FFI" ^ " and " ^ htCode "IFV" ^ ", " ^ htCode "eval" ^ " is a metalevel symbol: formulas containing it are not object-level (" ^ htCode ("Fm" ^ gSubscriptZero) ^ "), so they cannot be used in comprehension or definitions (FACTBOOK section 3). The kernel has no typing rule for " ^ htCode "EEval" ^ " yet." ^ htPClose),
   ("eval(" ^ gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallPhi ^ gSingleRightPointingAngleQuotationMark ^ ")"),
   [("antiquotation.html", ("Antiquotation " ^ gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket ^ " (EAnti)")),
    ("quotation.html", ("Quotation " ^ gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark)),
    rel_entry "stm_semantic_completeness_of_full_theory"]),
  ("class-type.html",
   "Class",
   "\\mathsf{Class}",
   "Default Universe Type of Classes (Constant True Predicate on Classes)",
   "Foundational Types &amp; Sorts",
   "Type  (Conglomerate / Predicate on Classes)",
   ("The default domain type in " ^ htStrong ("MKTD1-system (MKTD1-theory)") ^ " and " ^ htStrong ("MKTD2-system (MKTD2-theory)") ^ ": every MKTD1 object term is interpreted as a " ^ htCode "Class" ^ ", and " ^ htCode "Class" ^ " as a type is the constant-true conglomerate predicate."),
   htP (htStrong ("Core Foundational Semantics of " ^ htCode "Class" ^ " (Directives 1&ndash;3 &amp; 8):")) ^ htUl (htLi (htStrong ("Terms are Classes; Conglomerates are Types") ^ ": Unlike standard set-theoretic type theories where terms are sets and classes are types, in Obelisk &mdash; " ^ htStrong ("MKTD1-system (MKTD1-theory)") ^ " and " ^ htStrong ("MKTD2-system (MKTD2-theory)") ^ " &mdash; " ^ htEm ("terms are interpreted as classes") ^ ", and " ^ htEm ("types are interpreted as conglomerates") ^ " (predicates on the conglomerate of all classes).") ^ (htLi (htStrong (htCode "Class" ^ " as a Conglomerate") ^ ": Each type " ^ htCode ("T : Type") ^ " represents a predicate on classes (informally, a conglomerate-function " ^ htCode ("Class " ^ gRightwardsArrow ^ " Bool") ^ "). The type " ^ htCode "Class" ^ " itself is the constant predicate on classes that is always true.")) ^ (htLi (htStrong ("Default Type") ^ ": " ^ htCode "Class" ^ " is the default type for all untyped binders and bound quantifiers: " ^ htCode (gForAll ^ "(x " ^ gElementOf ^ " Y), " ^ gMathBoldSmallAlpha ^ "(x)") ^ " expands to " ^ htCode (gForAll ^ "(x:Class). ((x " ^ gElementOf ^ " Y) " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallAlpha ^ "(x))") ^ ", and " ^ htCode (gThereExists ^ "(x " ^ gElementOf ^ " Y), " ^ gMathBoldSmallAlpha ^ "(x)") ^ " expands to " ^ htCode (gThereExists ^ "(x:Class). ((x " ^ gElementOf ^ " Y) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallAlpha ^ "(x))") ^ ".")) ^ htLiOpen ^ htStrong ("Strict Avoidance of " ^ htCode "Set" ^ " as a Type") ^ ": We never use " ^ htCode "Set" ^ " as a variable type annotation; class comprehension always binds " ^ htCode "(x:Class)" ^ " and tests sethood via the predicate " ^ htCode "Set(x)" ^ " (Entry " ^ ref_entry "def_is_set" ^ (": " ^ htCode ("Set(x) " ^ gLeftRightDoubleArrow ^ " " ^ gThereExists ^ "(u:Class). (x " ^ gElementOf ^ " u)") ^ ")." ^ htLiClose)),
   (gForAll ^ "(X:Class)((X set) " ^ gLongLeftRightArrow ^ " (" ^ gThereExists ^ "(Y:Class)(X " ^ gElementOf ^ " Y)))"),
   [("typing-colon.html", "Typing Colon (x : A)"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    rel_entry "def_is_set",
    rel_entry "rul_class_comprehension"]),

  ("typing-colon.html",
   ":",
   ":",
   "Typing Colon (x : A)",
   "Delimiters &amp; Structural Punctuation",
   ("(x : A) in a binder: Variable " ^ gMultiplicationSign ^ " Type.Expression;   (e : S) in a judgement"),
   ("The colon is not a symbol of the theory: no formula of MKTD says " ^ gLeftDoubleQuotationMark ^ "x : A" ^ gRightDoubleQuotationMark ^ ", and no definition or axiom is about it. It is notation. Inside a binder, " ^ htCode ("(x : A)") ^ " is a " ^ htEm ("typed variable") ^ ": in " ^ htCode (gForAll ^ "(x : Class) " ^ gMathBoldSmallPhi) ^ " it binds the variable " ^ htCode "x" ^ " with type " ^ htCode "Class" ^ ". In a " ^ htEm "judgement" ^ ", " ^ htCode ("(e : S)") ^ " says that the expression or term " ^ htCode "e" ^ " has sort or type " ^ htCode "S" ^ "."),
   (htP ("The colon has three uses. Each forms something different, so none of them is a formula of the theory.") ^ htOl (htLi (htStrong ("Typed variable in a binder") ^ " (MKTD1 and MKTD2). " ^ htCode ("(x : A)") ^ " with a variable name " ^ htCode "x" ^ " and a type expression " ^ htCode "A" ^ " is the first part of a binder: " ^ htCode (gForAll ^ "(x : Class) " ^ gMathBoldSmallPhi) ^ ", " ^ htCode (gThereExists ^ "(x : A) " ^ gMathBoldSmallPhi) ^ " in MKTD1; " ^ htCode (gGreekCapPi ^ "(x : A) B") ^ ", " ^ htCode (gGreekSmallLamda ^ "(x : A) e") ^ " in MKTD2. In the MKTD1 kernel it is the pair " ^ htCode ("TyVariable_id (x, A)") ^ " (" ^ htCode ("x : Variable") ^ ", " ^ htCode ("A : Type.Expression") ^ "); it is neither a term nor a formula, only a part of the binder.") ^ htLi (htStrong ("Judgement of the metalanguage") ^ " (metalevel +1). " ^ htCode ("(e : S)") ^ " says that what " ^ htCode "e" ^ " stands for belongs to " ^ htCode "S" ^ ": in " ^ htCode ("(x : Variable)") ^ " the letter x stands for a variable name, in " ^ htCode ("(" ^ gMathBoldSmallPhi ^ " : Fm)") ^ " the letter " ^ gMathBoldSmallPhi ^ " stands for a formula, in " ^ htCode ("(t : Class.Expression)") ^ " t stands for a class expression. Such judgements appear in the formation rules and in the " ^ htEm "Judgements" ^ " row of entry pages; they are statements about expressions, not formulas of MKTD1.") ^ htLi (htStrong ("Typing judgement of MKTD2.") ^ " " ^ htCode ("p : A") ^ ", " ^ gLeftDoubleQuotationMark ^ "p has type A" ^ gRightDoubleQuotationMark ^ " (for a proposition A: " ^ gLeftDoubleQuotationMark ^ "p is a proof of A" ^ gRightDoubleQuotationMark ^ "), is the primitive judgement of the MKTD2-framework, checked by the MKTD2 kernel. It belongs to the framework, not to the theory.")) ^ htP (htEm ("Colon and @ on entry pages.") ^ " The " ^ htEm "Judgements" ^ " row says " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " : Fm)") ^ ": the letter stands for a formula. The " ^ htEm ("Scheme of Types") ^ " row shows the same letter as " ^ htCode ("[" ^ gMathBoldSmallAlpha ^ " @ Fm.Expression]") ^ ": written inside the formula, the letter itself is an expression whose value is a formula, one metalevel higher, and " ^ htCode (gMathLeftWhiteSquareBracket ^ gMathBoldSmallAlpha ^ gMathRightWhiteSquareBracket) ^ " turns it into the formula. Likewise " ^ htCode ("(X : Class)") ^ " and " ^ htCode ("[X @ Class.Expression]") ^ ".") ^ htP ("A " ^ gLeftDoubleQuotationMark ^ "typed term" ^ gRightDoubleQuotationMark ^ " " ^ htCode ("(t : A)") ^ " exists only as a judgement (uses 2 and 3); neither language has it as a term.") ^ htP (htStrong ("Not to be confused with:") ^ " " ^ htCode ("[x @ T]") ^ " in displayed schemes of types, a printer annotation that shows the stored sort of a subterm (" ^ htAA [htAttr "href" "stored-type-brackets.html"] ("stored-type brackets") ^ "); and membership " ^ htCode ("x " ^ gElementOf ^ " Y") ^ ", a formula about two classes (" ^ htCode ("x " ^ gElementOf ^ " Class") ^ " would be a type error, because " ^ htCode "Class" ^ " is a type, not a class).")),
   (gForAll ^ "(x:Class)(x " ^ gSubsetOfOrEqualTo ^ " x)"),
   [("binders.html", "Binders"),
    ("class-type.html", "Default Domain Type Class"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    ("variable-sort.html", "Variable Sort Variable"),
    ("stored-type-brackets.html", "Stored-Type Brackets [x @ T]"),
    ("in-pred.html", ("Membership " ^ gElementOf))]),

  ("type-sort.html",
   "Type",
   "\\mathsf{Type}",
   "Kind of Types / Conglomerates (Predicates on Classes)",
   "Foundational Types &amp; Sorts",
   "Super-Kind of Types",
   ("The kind of all types " ^ htCode ("T : Type") ^ ". Semantically, each type in " ^ htCode "Type" ^ " corresponds to a conglomerate (a predicate on the conglomerate of all classes)."),
   htP (htStrong ("How to Understand " ^ htCode "Type" ^ " in MKTD1-system (MKTD1-theory) &amp; MKTD2-system (MKTD2-theory):")) ^ (htPOpen ^ "In our foundational setting, terms are classes and types are conglomerates (predicates on classes). When an entry quantifies over " ^ htCode ("(A : Type)") ^ " or a type family " ^ htCode ("(B : A " ^ gRightwardsArrow ^ " Type)") ^ " (Entries ") ^ ref_entry "def_class_conditional" ^ "&ndash;" ^ ref_entry "def_tight_class" ^ "):" ^ htPClose ^ htUl ((htLi (htCode ("A : Type") ^ " ranges over conglomerate predicates on classes (including " ^ htCode "Class" ^ ", " ^ htCode "Bool" ^ ", " ^ htCode "Prop" ^ ", dependent product types " ^ htCode (gGreekCapPi ^ "(x:A). B(x)") ^ ", and dependent sum types " ^ htCode (gGreekCapSigma ^ "(x:A). B(x)") ^ ").")) ^ (htLi (htCode ("B : A " ^ gRightwardsArrow ^ " Type") ^ " is an " ^ htCode "A" ^ "-indexed family of conglomerates (dependent type family)."))),
   (gForAll ^ "(A:Type). " ^ gForAll ^ "(B:(A " ^ gRightwardsArrow ^ " Type)). Type"),
   [("class-type.html", "Default Domain Type Class"),
    ("bool-sort.html", "Propositions Prop and Booleans Bool"),
    rel_entry "thm_sigma_model",
    rel_entry "thm_pi_predicate_model"]),

  ("fm-sort.html",
   "Fm",
   "\\mathsf{Fm}",
   "Syntactic Formula AST Sort (MKTD1-system Kernel)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (MKTD1-system AST)",
   ("The ML and metatheoretic sort of MKTD1 object formulas (" ^ htCode (gMathBoldSmallAlpha ^ ", " ^ gMathBoldSmallBeta ^ ", " ^ gMathBoldSmallGamma ^ " : Fm") ^ ") manipulated by the MKTD1-system kernel (" ^ htCode "newchecker.ML" ^ ")."),
   htP ("In " ^ htStrong ("MKTD1-system (MKTD1-theory)") ^ ", object-level formulas belong to the explicit syntactic sort " ^ htCode "Fm" ^ ":") ^ htUl ((htLi ("Constructed from atomic predicates (" ^ htCode ("x " ^ gElementOf ^ " y") ^ ", " ^ htCode ("x = y") ^ ", " ^ htCode "Set(x)" ^ "), propositional connectives (" ^ htCode (gLogicalAnd ^ ", " ^ gLogicalOr ^ ", " ^ gRightwardsDoubleArrow ^ ", " ^ gLeftRightDoubleArrow ^ ", " ^ gNotSign ^ ", " ^ gDownTack ^ ", " ^ gUpTack) ^ "), and quantifiers (" ^ htCode (gForAll ^ ", " ^ gThereExists ^ ", " ^ gThereExists ^ "!") ^ ").")) ^ (htLi ("Encoded into the class universe via " ^ htCode ("Enc : Fm " ^ gRightwardsArrow ^ " Class") ^ " and quoted via " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallAlpha ^ gSingleRightPointingAngleQuotationMark) ^ "."))),
   (gForAll ^ "(" ^ gMathBoldSmallAlpha ^ ":Fm). " ^ gForAll ^ "(" ^ gMathBoldSmallBeta ^ ":Fm). Fm"),
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("ctx-sort.html", ("Assumption Context Sort Ctx (" ^ gMathScriptCapC ^ ")")),
    ("formula-metavariables.html", ("Greek Formula Metavariables " ^ gMathBoldSmallAlpha ^ ", " ^ gMathBoldSmallBeta ^ ", " ^ gMathBoldSmallGamma))]),

  ("stmt-sort.html",
   "Stmt",
   "\\mathsf{Stmt}",
   ("Sequent Statement Sort (" ^ gMathScriptCapC ^ " " ^ gAssertion ^ " " ^ gMathBoldSmallAlpha ^ ")"),
   "Metatheoretic AST Sorts",
   "Syntactic Sort (MKTD1-system Sequent Judgment)",
   ("Represents a hypothetical sequent judgment " ^ htCode (gMathScriptCapC ^ " " ^ gAssertion ^ " " ^ gMathBoldSmallAlpha) ^ " pairing a finite context of assumption formulas " ^ htCode (gMathScriptCapC ^ " : Ctx") ^ " with a conclusion formula " ^ htCode (gMathBoldSmallAlpha ^ " : Fm") ^ "."),
   htP ("In the " ^ htStrong "MKTD1-system" ^ " kernel (" ^ htCode "program/types/foundations.ML" ^ " and " ^ htCode "newchecker.ML" ^ "), theorems are proved about sequent statements of sort " ^ htCode "Stmt" ^ ":") ^ htUl ((htLi ("Written " ^ htCode (gMathScriptCapC ^ " " ^ gAssertion ^ " " ^ gMathBoldSmallAlpha) ^ ", where " ^ htCode gAssertion ^ " is the syntactic consequence turnstile within a theory.")) ^ (htLiOpen ^ "A theory " ^ htCode (gMathScriptCapT ^ " : Theory") ^ " proving a statement is written " ^ htCode (gMathScriptCapT ^ " " ^ gRightTack ^ " (" ^ gMathScriptCapC ^ " " ^ gAssertion ^ " " ^ gMathBoldSmallAlpha ^ ")") ^ " (Entries ") ^ ref_entry "rul_soundness_of_full_theory" ^ "&ndash;" ^ ref_entry "stm_base_subtheory_of_full" ^ ")." ^ htLiClose),
   (gMathScriptCapT ^ " " ^ gRightTack ^ " (" ^ gMathScriptCapC ^ " " ^ gAssertion ^ " " ^ gMathBoldSmallAlpha ^ ")"),
   [("fm-sort.html", "Formula Sort Fm"),
    ("ctx-sort.html", ("Context Sort Ctx (" ^ gMathScriptCapC ^ ")")),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    rel_entry "rul_soundness_of_full_theory"]),

  ("ctx-sort.html",
   ("Ctx  /  " ^ gMathScriptCapC),
   "\\mathsf{Ctx} \\; / \\; \\mathcal{C}",
   ("Assumption Context Sort (" ^ gMathScriptCapC ^ " : Ctx)"),
   "Metatheoretic AST Sorts",
   "Syntactic Sort (Finite List/Set of Assumption Formulas)",
   ("Represents an assumption context " ^ htCode (gMathScriptCapC ^ " : Ctx") ^ " (or " ^ htCode gGreekCapGamma ^ ") in sequent judgments " ^ htCode (gMathScriptCapC ^ " " ^ gAssertion ^ " " ^ gMathBoldSmallAlpha) ^ "."),
   (htP ("In " ^ htStrong ("MKTD1-system (MKTD1-theory)") ^ ", " ^ htCode (gMathScriptCapC ^ " : Ctx") ^ " denotes the context of local hypotheses on the left of the sequent turnstile " ^ htCode gAssertion ^ ":")) ^ htUl ((htLiOpen ^ "Supports context extension " ^ htCode (gMathScriptCapC ^ ", " ^ gMathBoldSmallAlpha) ^ ", context weakening (Entry ") ^ ref_entry "rul_soundness_of_full_theory" ^ "), deduction theorem / implication introduction (Entry " ^ ref_entry "rul_soundness_of_full_theory" ^ "), and modus ponens (Entry " ^ ref_entry "stm_base_subtheory_of_full" ^ ")." ^ htLiClose ^ (htLiOpen ^ "Reflected at the class level via " ^ htCode (gMathLeftWhiteSquareBracket ^ gMathScriptCapC ^ gMathRightWhiteSquareBracket) ^ " in metalogical laws (Entries ") ^ ref_entry "axm_meta_instantiation" ^ "&ndash;" ^ ref_entry "axm_meta_generalisation" ^ ")." ^ htLiClose),
   ("(" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " ((" ^ gMathScriptCapC ^ ", " ^ gMathBoldSmallAlpha ^ ") " ^ gAssertion ^ " " ^ gMathBoldSmallBeta ^ ")) " ^ gLeftRightDoubleArrow ^ " (" ^ gMathScriptCapT ^ " " ^ gRightTack ^ " (" ^ gMathScriptCapC ^ " " ^ gAssertion ^ " (" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallBeta ^ ")))"),
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    rel_entry "rul_soundness_of_full_theory"]),

  ("theory-sort.html",
   "Theory",
   "\\mathsf{Theory}",
   "Sort of Theories (Theory, datatype Theory_p)",
   "Metatheoretic AST Sorts",
   "Syntactic sort (Theory.Expression)",
   ("The sort of the theory component of a statement " ^ htCode ("(" ^ gMathSansSerifItalicCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")") ^ " and of " ^ htCode "Holds" ^ ". Its constants are " ^ htCode gMathSansSerifItalicCapT ^ ", " ^ htCode gMathSansSerifItalicCapF ^ ", " ^ htCode gMathSansSerifItalicCapE ^ " and the theory variable " ^ htCode gMathSansSerifItalicCapW ^ " (FACTBOOK section 2)."),
   htUl ((htLi (htCode gMathSansSerifItalicCapT ^ " (" ^ htCode "IpTau" ^ "): the base theory, consistent and recursively axiomatizable.")) ^ (htLi (htCode gMathSansSerifItalicCapF ^ " (" ^ htCode "IpFau" ^ "): the theory of the intended model; a complete extension of " ^ htCode gMathSansSerifItalicCapT ^ ", not recursively axiomatizable.")) ^ (htLi (htCode gMathSansSerifItalicCapE ^ " (" ^ htCode "IpEau" ^ "): an unspecified elementary metatheory, strong enough for the Hilbert&ndash;Bernays&ndash;L&ouml;b conditions.")) ^ (htLi (htCode gMathSansSerifItalicCapW ^ " (" ^ htCode "IpWau" ^ "): an arbitrary MKTD1 theory (a parameter)."))) ^ htP ("The names " ^ htCode "NBG1" ^ ", " ^ htCode "MKTD2" ^ ", &hellip; in the headers of " ^ htCode ".nbg" ^ " files name the target system and theory of a file. They are not values of this sort."),
   ("(" ^ gMathSansSerifItalicCapW ^ ", [] " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")"),
   [("theory-tau.html", ("Base Theory " ^ gMathSansSerifItalicCapT)),
    ("theory-fau.html", ("Theory of the Intended Model " ^ gMathSansSerifItalicCapF)),
    ("theory-eau.html", ("Elementary Metatheory " ^ gMathSansSerifItalicCapE)),
    ("theory-wau.html", ("Theory Variable " ^ gMathSansSerifItalicCapW))]),
  ("prf-sort.html",
   "Prf",
   "\\mathsf{Prf}",
   "Formal Proof / Derivation Tree Sort",
   "Metatheoretic AST Sorts",
   "Syntactic Sort of Proof Certificates",
   ("Represents a formal derivation tree / proof certificate " ^ htCode ("p : Prf") ^ " witnessing that a theory " ^ htCode gMathScriptCapT ^ " derives a statement " ^ htCode ("S : Stmt") ^ "."),
   htPOpen ^ "In " ^ htStrong "MKTD1-system" ^ " (" ^ htCode "newchecker.ML" ^ "), every theorem entry is accompanied by an explicit derivation tree checked by the kernel. In metatheoretic reflection (Entries " ^ ref_entry "rul_soundness_of_full_theory" ^ "&ndash;" ^ ref_entry "thm_dunaev_second_projection" ^ ("), " ^ htCode "Prf" ^ " is the sort of proof objects whose existence witnesses " ^ htCode (gMathScriptCapT ^ " " ^ gRightTack ^ " S") ^ "." ^ htPClose),
   (gThereExists ^ "(p:Prf). Proofs(p, Enc(" ^ gMathBoldSmallAlpha ^ "))"),
   [("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    ("stmt-sort.html", "Sequent Statement Sort Stmt"),
    rel_entry "stm_semantic_completeness_of_full_theory"]),

  ("implicit-substitution.html",
   (gMathBoldSmallAlpha ^ "[t/x]"),
   "\\alpha[t/x]",
   ("Implicit Substitution " ^ gMathBoldSmallAlpha ^ "[t/x]"),
   "Syntactic Hygiene &amp; Substitution",
   (gMathBoldSmallAlpha ^ " : A.Expression, t : Class.Expression, x : Variable  " ^ gRightwardsArrow ^ "  A.Expression"),
   (htCode (gMathBoldSmallAlpha ^ "[t/x]") ^ " is the result of putting " ^ htCode "t" ^ " for the free occurrences of " ^ htCode "x" ^ " in " ^ htCode gMathBoldSmallAlpha ^ ", renaming bound variables to avoid capture. It is carried out at once when a term is built (" ^ htCode "simSubst" ^ ", " ^ htCode "04_subst.ML" ^ "; " ^ htCode "LetSubst.subst_fm" ^ ") and leaves no node in the syntax. It is refused when " ^ htCode "x" ^ " occurs inside a quotation."),
   (htP ("One of four constructs (FACTBOOK section 4): the explicit substitution " ^ htCode (gMathBoldSmallAlpha ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket) ^ " (" ^ htAA [htAttr "href" "explicit-substitution.html"] "explicit-substitution.html" ^ ") is a node whose meaning is this operation (rule SigmaAx); the explicit let-binder is " ^ htAA [htAttr "href" "let-binder.html"] "let-binder.html" ^ " and the implicit let is " ^ htAA [htAttr "href" "where-let.html"] "where-let.html" ^ ". Whether " ^ htCode "t" ^ " may be substituted is the side condition " ^ htCode ("Fm.FFI(t, x, " ^ gMathBoldSmallAlpha ^ ")") ^ ".")),
   ("(" ^ gForAll ^ "x. " ^ gMathBoldSmallAlpha ^ ") " ^ gLongRightwardsDoubleArrow ^ " " ^ gMathBoldSmallAlpha ^ "[t/x]"),
   [("explicit-substitution.html", ("Explicit Substitution " ^ gMathBoldSmallAlpha ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket)),
    ("ffi-pred.html", "Free-For-Instantiation Fm.FFI"),
    rel_entry "rul_forall_instantiation"]),
  ("explicit-substitution.html",
   (gMathBoldSmallAlpha ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket),
   "\\alpha\\llparenthesis t/x\\rrparenthesis",
   ("Explicit Substitution " ^ gMathBoldSmallAlpha ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket ^ " (ESubst)"),
   "Syntactic Hygiene &amp; Substitution",
   (gMathBoldSmallAlpha ^ " : A.Expression, t : Class.Expression, x : Variable  " ^ gRightwardsArrow ^ "  A.Expression"),
   (htCode (gMathBoldSmallAlpha ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket) ^ " is a node of the syntax (" ^ htCode "ESubst" ^ ", every sort) that stands for " ^ htCode gMathBoldSmallAlpha ^ " with " ^ htCode "t" ^ " put for " ^ htCode "x" ^ "; " ^ htCode "x" ^ " is bound in " ^ htCode gMathBoldSmallAlpha ^ ". The kernel rule " ^ htCode "SigmaAx" ^ " removes it: " ^ htCode (gMathBoldSmallAlpha ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket ^ " " ^ gLeftRightArrow ^ " " ^ gMathBoldSmallAlpha ^ "[t/x]") ^ " (class version " ^ htCode "SigmaClassAx" ^ "), for object-level arguments."),
   (htP ("The substitution is kept in the term until the rule is applied, which lets a statement such as 4.06 (class comprehension) speak about " ^ htCode (gMathBoldSmallPhi ^ gZNotationLeftImageBracket ^ "k/x" ^ gZNotationRightImageBracket) ^ " without computing it. Implicit substitution: " ^ htAA [htAttr "href" "implicit-substitution.html"] "implicit-substitution.html" ^ "; explicit let: " ^ htAA [htAttr "href" "let-binder.html"] "let-binder.html" ^ ".")),
   ("(x " ^ gElementOf ^ " " ^ gGreekSmallOmega ^ ")" ^ gZNotationLeftImageBracket ^ gEmptySet ^ "/x" ^ gZNotationRightImageBracket ^ " " ^ gLeftRightArrow ^ " (" ^ gEmptySet ^ " " ^ gElementOf ^ " " ^ gGreekSmallOmega ^ ")"),
   [("implicit-substitution.html", ("Implicit Substitution " ^ gMathBoldSmallAlpha ^ "[t/x]")),
    ("let-binder.html", "Explicit Let-Binder"),
    rel_entry "axm_meta_class_comprehension"]),
  ("where-let.html",
   (gMathBoldSmallPhi ^ " where x = t"),
   "\\varphi\\ \\mathsf{where}\\ x = t",
   ("Implicit Let " ^ gMathBoldSmallPhi ^ " where x = t"),
   "Binder (Implicit Let)",
   (gMathBoldSmallPhi ^ " : Fm, x : Variable, t : Class.Expression  " ^ gRightwardsArrow ^ "  Fm"),
   (htCode (gMathBoldSmallPhi ^ " where x = t") ^ " abbreviates " ^ htCode (gThereExists ^ "(x:Class)((x = t) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallPhi ^ ")") ^ ", with " ^ htCode "x" ^ " not free in " ^ htCode "t" ^ ". It is built at once (" ^ htCode "LetSubst.where_fm" ^ ") and leaves no node; for a class body it is " ^ htCode ("{z | " ^ gThereExists ^ "(x:Class)((x = t) " ^ gLogicalAnd ^ " (z " ^ gElementOf ^ " A))}") ^ " (" ^ htCode "LetSubst.where_class" ^ ")."),
   (htP ("It is the right-hand side of the rule ZetaAx for the explicit let-binder (" ^ htAA [htAttr "href" "let-binder.html"] "let-binder.html" ^ "). On object-level formulas it is equivalent to " ^ htCode (gMathBoldSmallPhi ^ "[t/x]") ^ " (derived theorem " ^ htCode "LetSubst.where_iff_subst" ^ ").")),
   ("(x " ^ gElementOf ^ " " ^ gGreekSmallOmega ^ ") where x = " ^ gEmptySet),
   [("let-binder.html", "Explicit Let-Binder"),
    ("implicit-substitution.html", ("Implicit Substitution " ^ gMathBoldSmallAlpha ^ "[t/x]"))]),
  ("binders.html",
   (gForAll ^ "  " ^ gThereExists ^ "  " ^ gThereExists ^ "!  " ^ gGreekSmallKappa ^ "  " ^ gGreekSmallIota ^ "  " ^ gGreekSmallEpsilon ^ "  " ^ gGreekSmallLamda ^ "  " ^ gGreekCapPi ^ "  " ^ gGreekCapSigma),
   "\\forall, \\exists, \\exists!, \\kappa, \\iota, \\varepsilon, \\lambda, \\Pi, \\Sigma",
   "Unified Variable-Binding Operators (Quantifiers, Class Comprehension &amp; Selection Operators)",
   "Binders, Scopes &amp; Substitution",
   ("(Variable : Type) " ^ gRightwardsArrow ^ " Body " ^ gRightwardsArrow ^ " Term/Formula"),
   ("All quantifier-like variable-binding structures in " ^ htStrong "MKTD1-system" ^ " and " ^ htStrong "MKTD2-system" ^ ": universal (" ^ htCode gForAll ^ "), existential (" ^ htCode gThereExists ^ "), unique existential (" ^ htCode (gThereExists ^ "!") ^ "), class comprehension (" ^ htCode gGreekSmallKappa ^ "), definite description (" ^ htCode gGreekSmallIota ^ "), Hilbert choice (" ^ htCode gGreekSmallEpsilon ^ "), lambda abstraction (" ^ htCode gGreekSmallLamda ^ "), dependent product (" ^ htCode gGreekCapPi ^ "), and dependent sum (" ^ htCode gGreekCapSigma ^ ")."),
   htP (htStrong ("Unified Binder Architecture (Directives 1, 2, 8 &amp; 10):")) ^ htP ("In Obelisk, quantifiers are one specialization of the general family of " ^ htStrong ("variable-binding operators (binders)") ^ ":") ^ htUl ((htLiOpen ^ htStrong ("Universal &amp; Existential Quantifiers (" ^ htCode (gForAll ^ "(x:Class). " ^ gMathBoldSmallAlpha) ^ ", " ^ htCode (gThereExists ^ "(x:Class). " ^ gMathBoldSmallAlpha) ^ ", " ^ htCode (gThereExists ^ "!(x:Class). " ^ gMathBoldSmallAlpha) ^ ")") ^ ": Logical binders over classes (Entries ") ^ ref_entry "axm_discourse_non_empty" ^ "&ndash;" ^ ref_entry "rul_generalisation" ^ ", " ^ ref_entry "thm_extensionality" ^ ")." ^ htLiClose ^ (htLi (htStrong ("Bound Quantifiers") ^ ": " ^ htCode (gForAll ^ "(x " ^ gElementOf ^ " Y), " ^ gMathBoldSmallAlpha) ^ " is syntactic sugar for " ^ htCode (gForAll ^ "(x:Class). ((x " ^ gElementOf ^ " Y) " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallAlpha ^ ")") ^ ", and " ^ htCode (gThereExists ^ "(x " ^ gElementOf ^ " Y), " ^ gMathBoldSmallAlpha) ^ " is syntactic sugar for " ^ htCode (gThereExists ^ "(x:Class). ((x " ^ gElementOf ^ " Y) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallAlpha ^ ")") ^ ".")) ^ (htLiOpen ^ htStrong ("Class Comprehension Binder (" ^ htCode (gGreekSmallKappa ^ "(x:Class). " ^ gMathBoldSmallAlpha ^ "(x)") ^ " / " ^ htCode ("{x:Class | " ^ gMathBoldSmallAlpha ^ "(x)}") ^ ")") ^ ": Forms the class of all sets " ^ htCode ("x : Class") ^ " satisfying " ^ htCode (gMathBoldSmallAlpha ^ "(x)") ^ " (Entry ") ^ ref_entry "def_is_set" ^ "). Always binds a " ^ htCode "Class" ^ " variable!" ^ htLiClose ^ (htLi (htStrong ("Definite Description (" ^ htCode (gGreekSmallIota ^ "(x:Class). " ^ gMathBoldSmallAlpha ^ "(x)") ^ ", Iota-Operator)") ^ ": Selects the unique class satisfying " ^ htCode (gMathBoldSmallAlpha ^ "(x)") ^ " (or the default empty class when uniqueness fails).")) ^ (htLi (htStrong ("Hilbert Choice Operator (" ^ htCode (gGreekSmallEpsilon ^ "(x:Class). " ^ gMathBoldSmallAlpha ^ "(x)") ^ ", constructor " ^ htCode "CpEps" ^ ")") ^ ": Canonical global choice binder selecting a witness if one exists.")) ^ (htLiOpen ^ htStrong ("Type-Theoretic Binders (" ^ htCode gGreekSmallLamda ^ ", " ^ htCode gGreekCapPi ^ ", " ^ htCode gGreekCapSigma ^ ")") ^ ": Constructive function abstraction, dependent product, and dependent sum binders (Entries ") ^ ref_entry "def_relational_image" ^ "&ndash;" ^ ref_entry "def_tight_class" ^ ")." ^ htLiClose),
   (gForAll ^ "(x:Class). ((x " ^ gElementOf ^ " (" ^ gGreekSmallKappa ^ "(y:Class). " ^ gMathBoldSmallAlpha ^ "(y))) " ^ gLeftRightDoubleArrow ^ " ((x set) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallAlpha ^ "(x)))"),
   [("class-type.html", "Default Domain Type Class"),
    rel_entry "axm_discourse_non_empty",
    rel_entry "rul_class_comprehension",
    rel_entry "def_exists_unique_binder",
    rel_entry "thm_sigma_model",
    rel_entry "thm_pi_predicate_model"]),

  ("conditionals-if-dep.html",
   sIfDep,
   "\\mathsf{if}_{\\mathsf{dep}}",
   "Dependent Conditional (" ^ sIfDep ^ ", Entry 3.24)",
   "Conditionals &amp; Dependent Elimination",
   (gGreekCapPi ^ "(") ^ sTe ^ (" : Bool " ^ gRightwardsArrow ^ " Type), " ^ gGreekCapPi ^ "(b : Bool), ") ^ sTe ^ ("(true) " ^ gRightwardsArrow ^ " ") ^ sTe ^ ("(false) " ^ gRightwardsArrow ^ " ") ^ sTe ^ "(b)",
   "Eliminates a Boolean condition " ^ htCode ("b : Bool") ^ " into a dependent type family " ^ htCodeOpen ^ sTe ^ (" : Bool " ^ gRightwardsArrow ^ " Type" ^ htCodeClose ^ " (Entry ") ^ ref_entry "thm_dependent_conditional" ^ "), where the true branch has type " ^ htCode (sTe ^ "(true)") ^ " and the false branch has type " ^ htCode (sTe ^ "(false)") ^ ".",
   htP (htStrong ("Notation &amp; Semantics of " ^ htCode sIfDep ^ " (Directive 13 &amp; Entries " ^ ref_entry "thm_simple_conditional" ^ "&ndash;" ^ ref_entry "thm_dependent_conditional" ^ "):")) ^ htUl (htLi (htStrong ("Unicode Subscript Rendering") ^ ": In Unicode formula mode, the dependent conditional is rendered with true Unicode subscript/modifier letters as " ^ htCode sIfDep ^ ", and its branch parameters use Unicode subscripts " ^ htCode sTe ^ ", " ^ htCode st1 ^ ", " ^ htCode st2 ^ ".") ^ htLi (htStrong ("LaTeX Rendering") ^ ": In LaTeX mode, it renders via MathJax as " ^ htCode "\\mathsf{if}_{\\mathsf{dep}}" ^ " with branch parameters " ^ htCode ("T_e, t_1, t_2") ^ " and boolean values " ^ htCode ("\\mathsf{true}, \\mathsf{false}") ^ ".") ^ htLi (htStrong ("Dependent Typing Rule (Entry " ^ ref_entry "thm_dependent_conditional" ^ ")") ^ ": Given a family of types " ^ htCode (sTe ^ (" : Bool " ^ gRightwardsArrow ^ " Type" ^ htCodeClose ^ ", a Boolean " ^ htCode ("b : Bool") ^ ", a true-branch witness " ^ htCodeOpen) ^ st1 ^ " : " ^ sTe ^ "(true)") ^ ", and a false-branch witness " ^ htCode (st2 ^ " : " ^ sTe ^ "(false)") ^ ", the term " ^ htCode (sIfDep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ")") ^ " has type " ^ htCode (sTe ^ "(b)") ^ " and satisfies the beta-reduction laws " ^ htCode (sIfDep ^ "(true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1) ^ " and " ^ htCode (sIfDep ^ "(false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2) ^ " (verified in MKTD2-system as " ^ htCode "thm_85_if_dep_true_branch" ^ " and " ^ htCode "thm_86_if_dep_false_branch" ^ ").")),
   "(" ^ sIfDep ^ "(true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ (") " ^ gLogicalAnd ^ " (") ^ sIfDep ^ "(false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ ")",
   [("bool-sort.html", "Propositions Prop and Booleans Bool"),
    ("bool-true.html", "Boolean Value true : Bool"),
    ("bool-false.html", "Boolean Value false : Bool"),
    rel_entry "thm_simple_conditional",
    rel_entry "thm_dependent_conditional"]),

  ("formula-metavariables.html",
   (gMathBoldSmallAlpha ^ "  " ^ gMathBoldSmallBeta ^ "  " ^ gMathBoldSmallGamma ^ "  " ^ gMathBoldSmallPhi ^ "  " ^ gMathBoldSmallPsi ^ "  " ^ gMathBoldSmallChi),
   "\\alpha, \\beta, \\gamma, \\varphi, \\psi, \\chi",
   "Greek Formula &amp; Schema Metavariables",
   "Variables &amp; Metavariables",
   "Fm  (or Prop in MKTD2-system)",
   "Mathematical bold Greek metavariables ranging over arbitrary object formulas in logical axiom schemas and inference rules (Sections 1&ndash;5).",
   (htP ("In " ^ htStrong "MKTD1-system" ^ ", bold mathematical Greek letters " ^ htCode (gMathBoldSmallAlpha ^ ", " ^ gMathBoldSmallBeta ^ ", " ^ gMathBoldSmallGamma ^ ", " ^ gMathBoldSmallPhi ^ ", " ^ gMathBoldSmallPsi ^ ", " ^ gMathBoldSmallChi) ^ " (FACTBOOK section 4) represent schematic formula variables of sort " ^ htCode "Fm" ^ ":")) ^ htUl (htLiOpen ^ "In propositional logic (Entries " ^ ref_entry "axm_prop_weakening" ^ "&ndash;" ^ ref_entry "axm_prop_verum" ^ "), they stand for any well-formed formula instantiated into an axiom schema (such as Frege's Axiom " ^ ref_entry "axm_prop_frege" ^ (" " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsDoubleArrow ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallGamma ^ ")) " ^ gRightwardsDoubleArrow ^ " ((" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gRightwardsDoubleArrow ^ " (" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallGamma ^ "))") ^ ")." ^ htLiClose) ^ (htLi ("In " ^ htStrong "MKTD2-system" ^ ", these correspond to explicitly quantified propositional type variables " ^ htCode (gForAll ^ "(A:Prop). " ^ gForAll ^ "(B:Prop). ...") ^ "."))),
   ("(" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsDoubleArrow ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gRightwardsDoubleArrow ^ " " ^ gMathBoldSmallAlpha ^ "))"),
   [("fm-sort.html", "Syntactic Formula Sort Fm"),
    rel_entry "axm_prop_weakening",
    rel_entry "axm_prop_frege"]),

  ("parentheses.html",
   "( )",
   "( \\dots )",
   "Grouping Parentheses &amp; Application Delimiters ( )",
   "Delimiters &amp; Structural Punctuation",
   "Syntactic Delimiter Token",
   ("Delimits operator precedence in expressions and formulas, encloses function/predicate arguments " ^ htCode "f(x)" ^ ", and forms ordered pairs " ^ htCode ("(x, y)") ^ " in " ^ htStrong "MKTD1-system" ^ " and " ^ htStrong "MKTD2-system" ^ "."),
   htP (htStrong ("Meaning of Grouping Parentheses in Obelisk Formulas:")) ^ htUl ((htLi (htStrong ("Precedence Grouping") ^ ": Disambiguates operator precedence, e.g. " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallGamma) ^ " versus " ^ htCode (gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallGamma ^ ")") ^ ".")) ^ htLi (htStrong ("Operator &amp; Function Application") ^ ": Encloses arguments in functional and predicate expressions, e.g. " ^ htCode ("valOf(F, x)") ^ " (Entry " ^ ref_entry "def_value_at_arg" ^ "), " ^ htCode "Card(X)" ^ " (Entry " ^ ref_entry "def_cardinality" ^ "), and " ^ htCode ("In(x, y)") ^ ".") ^ htLi (htStrong ("Ordered Pairing") ^ ": Encloses Dunaev tagged ordered pairs " ^ htCode ("(A, B)") ^ " (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ ").")),
   ("((" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ ")"),
   [("opair-op.html", "Dunaev Ordered Pair (A, B)"),
    ("delimiters-brackets.html", "Delimiters &amp; Brackets Index"),
    rel_entry "def_dunaev_ordered_pair",
    rel_entry "axm_prop_weakening"]),

  ("stored-type-brackets.html",
   "[ ... @ ... ]",
   "[ \\dots @ \\dots ]",
   "Printer Annotation [x @ S] (Schemes of Types)",
   "Type Annotations &amp; Kernel AST Scopes",
   "written symbol x, its sort S as written",
   ("Not part of any formula. In the rows " ^ htEm ("Scheme of Types") ^ ", the printer writes each variable and constant as " ^ htCode ("[x @ S]") ^ ", where " ^ htCode "S" ^ " is the sort of " ^ htCode "x" ^ " " ^ htEm ("as written inside the formula") ^ ": " ^ htCode ("[z @ Class.Expression]") ^ ", " ^ htCode ("[" ^ gMathBoldSmallAlpha ^ " @ Fm.Expression]") ^ ", " ^ htCode ("[Class @ Type]") ^ "."),
   (htP ("The annotation answers the question " ^ gLeftDoubleQuotationMark ^ "what kind of piece of syntax is written here?" ^ gRightDoubleQuotationMark ^ ". The typing colon answers a different question, " ^ gLeftDoubleQuotationMark ^ "what does this letter stand for?" ^ gRightDoubleQuotationMark ^ ", one metalevel lower:") ^ htUl (htLi (htCode ("(X : Class)") ^ " in the " ^ htEm "Judgements" ^ " row: X stands for a class. " ^ htCode ("[X @ Class.Expression]") ^ " in the scheme: the written X is a class expression.") ^ htLi (htCode ("(" ^ gMathBoldSmallAlpha ^ " : Fm)") ^ ": " ^ gMathBoldSmallAlpha ^ " stands for a formula. " ^ htCode ("[" ^ gMathBoldSmallAlpha ^ " @ Fm.Expression]") ^ ": the written " ^ gMathBoldSmallAlpha ^ " is an expression whose value is a formula, and " ^ htCode (gMathLeftWhiteSquareBracket ^ gMathBoldSmallAlpha ^ gMathRightWhiteSquareBracket) ^ " turns it into that formula (antiquotation lowers the metalevel by one).")) ^ htP ("The square brackets here are not the substitution brackets " ^ htCode (gMathBoldSmallPhi ^ "[t/x]") ^ " (" ^ htAA [htAttr "href" "square-brackets.html"] ("square brackets") ^ ") and not the image " ^ htCode "f[A]" ^ " (" ^ htAA [htAttr "href" "image-op.html"] "image" ^ "). The annotation is produced by the printer of " ^ htCode "program/newchecker/03_printers.ML" ^ " when it shows types; the kernel stores the same information in the type of each expression.")),
   ("[z @ Class.Expression] " ^ gElementOf ^ " [X @ Class.Expression]"),
   [("typing-colon.html", "Typing Colon (x : A)"),
    ("square-brackets.html", "Structural Square Brackets [ ]"),
    ("image-op.html", "Relational Image Brackets f[A]"),
    ("fm-sort.html", "Formula Sort Fm"),
    ("antiquotation.html", "Antiquotation")]),
  ("square-brackets.html",
   "[ ]",
   "[ \\dots ]",
   "Structural Square Brackets &amp; List Delimiters [ ]",
   "Delimiters &amp; Structural Punctuation",
   "Syntactic Delimiter Token",
   ("Structural square brackets used for context lists " ^ htCode ("[A, B]") ^ ", empty context constant " ^ htCode "[]" ^ " (see " ^ htAA [htAttr "href" "empty-list-const.html"] (htCode "empty-list-const.html") ^ "), substitution notation " ^ htCode (gMathBoldSmallPhi ^ "[x/t]") ^ ", and syntactic grouping in " ^ htStrong "MKTD1-system" ^ " and " ^ htStrong "MKTD2-system" ^ "."),
   htP (htStrong ("Roles of Structural Square Brackets in Obelisk:")) ^ htUl ((htLiOpen ^ htStrong ("Context &amp; Class Lists") ^ ": Encloses lists of assumption formulas in sequent judgments " ^ htCode ("(" ^ gMathSansSerifItalicCapW ^ ", [" ^ gMathBoldSmallAlpha ^ ", " ^ gMathBoldSmallBeta ^ "] " ^ gRightTack ^ " " ^ gMathBoldSmallGamma ^ ")") ^ " and finite Dunaev class lists (Entry ") ^ ref_entry "def_class_lists" ^ ")." ^ htLiClose ^ (htLi (htStrong ("Substitution Notation") ^ ": Denotes capture-avoiding syntactic replacement " ^ htCode (gMathBoldSmallPhi ^ "[x/t]") ^ " (see " ^ htAA [htAttr "href" "implicit-substitution.html"] (htCode "implicit-substitution.html") ^ " and " ^ htAA [htAttr "href" "subst-slash.html"] (htCode "subst-slash.html") ^ ").")) ^ htLi (htStrong ("Syntax Decoupling Note") ^ ": In Obelisk, " ^ htCode "[" ^ " and " ^ htCode "]" ^ " have distinct semantic roles. Stored-type AST annotations use " ^ htAA [htAttr "href" "stored-type-brackets.html"] (htCode "stored-type-brackets.html") ^ ", relational images use " ^ htAA [htAttr "href" "image-op.html"] (htCode "image-op.html") ^ ", and empty lists use " ^ htAA [htAttr "href" "empty-list-const.html"] (htCode "empty-list-const.html") ^ ".")),
   (gMathBoldSmallPhi ^ "[x/t]"),
   [("stored-type-brackets.html", "Stored-Type AST Brackets [ @ ]"),
    ("empty-list-const.html", "Empty List Constant []"),
    ("subst-slash.html", "Substitution Slash /"),
    ("image-op.html", "Relational Image Brackets f[A]"),
    ("delimiters-brackets.html", "Delimiters &amp; Brackets Index")]),

  ("delimiters-brackets.html",
   "( )  [ ]  { }  |  ,  .",
   "( \\dots ) \\; [ \\dots ] \\; \\{ \\dots \\} \\; | \\; , \\; .",
   "Structural Delimiters &amp; Brackets Index (Disambiguation Directory)",
   "Delimiters &amp; Structural Punctuation",
   "Syntactic Delimiters Index &amp; Disambiguation",
   "Index and disambiguation directory for structural punctuation in Obelisk formulas. Every parenthesis, brace, bracket, and delimiter has a distinct mathematical role and dedicated reference page.",
   htP (htStrong ("Decoupled Dedicated Symbol Reference Pages for Delimiters &amp; Brackets:")) ^ htUl (htLi (htStrong ("Parentheses " ^ htCode ("( ... )")) ^ ": Grouping and application &mdash; see " ^ htAA [htAttr "href" "parentheses.html"] (htCode "parentheses.html") ^ ".") ^ htLi (htStrong ("Stored-Type AST Brackets " ^ htCode ("[ ... @ ... ]")) ^ ": Scheme of types annotations &mdash; see " ^ htAA [htAttr "href" "stored-type-brackets.html"] (htCode "stored-type-brackets.html") ^ ".") ^ htLi (htStrong ("Structural Square Brackets " ^ htCode ("[ ... ]")) ^ ": Lists and substitution &mdash; see " ^ htAA [htAttr "href" "square-brackets.html"] (htCode "square-brackets.html") ^ ".") ^ htLi (htStrong ("Relational Image Brackets " ^ htCode "f[A]") ^ ": Class relational image &mdash; see " ^ htAA [htAttr "href" "image-op.html"] (htCode "image-op.html") ^ ".") ^ htLi (htStrong ("Empty List Constant " ^ htCode "[]") ^ ": Empty hypothesis context &mdash; see " ^ htAA [htAttr "href" "empty-list-const.html"] (htCode "empty-list-const.html") ^ ".") ^ (htLi (htStrong ("Class Comprehension Braces " ^ htCode ("{ x | " ^ gMathBoldSmallPhi ^ " }")) ^ ": Class comprehension &mdash; see " ^ htAA [htAttr "href" "class-comprehension.html"] (htCode "class-comprehension.html") ^ ".")) ^ htLi (htStrong ("Unordered Pair Braces " ^ htCode ("{ a, b }")) ^ ": Binary pair &mdash; see " ^ htAA [htAttr "href" "upair-op.html"] (htCode "upair-op.html") ^ ".") ^ htLi (htStrong ("Singleton Braces " ^ htCode ("{ a }")) ^ ": Singleton set &mdash; see " ^ htAA [htAttr "href" "singleton-op.html"] (htCode "singleton-op.html") ^ ".") ^ (htLi (htStrong ("White Square Brackets " ^ htCode (gMathLeftWhiteSquareBracket ^ " ... " ^ gMathRightWhiteSquareBracket)) ^ ": Antiquotation and evaluation only (never a scope delimiter) &mdash; see " ^ htAA [htAttr "href" "antiquotation.html"] (htCode "antiquotation.html") ^ ".")) ^ (htLi (htStrong ("Metalevel Braces " ^ htCode (gLeftWhiteCurlyBracket ^ " ... " ^ gRightWhiteCurlyBracket)) ^ ": A variable as a syntactic object &mdash; see " ^ htAA [htAttr "href" "metalevel-brackets.html"] (htCode "metalevel-brackets.html") ^ ".")) ^ (htLi (htStrong ("Quotation Brackets " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark)) ^ ": Explicit syntax coding &mdash; see " ^ htAA [htAttr "href" "quotation.html"] (htCode "quotation.html") ^ ".")) ^ (htLi (htStrong ("Angle Brackets " ^ htCode (gMathLeftAngleBracket ^ " ... " ^ gMathRightAngleBracket)) ^ ": Quotation (LaTeX form of " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ " ... " ^ gSingleRightPointingAngleQuotationMark) ^ ") and pair delimiters &mdash; see " ^ htAA [htAttr "href" "quotation.html"] (htCode "quotation.html") ^ ".")) ^ (htLi (htStrong ("Antiquotation Brackets " ^ htCode (gMathLeftWhiteSquareBracket ^ " ... " ^ gMathRightWhiteSquareBracket)) ^ ": Antiquotation (EAnti) &mdash; see " ^ htAA [htAttr "href" "antiquotation.html"] (htCode "antiquotation.html") ^ ".")) ^ htLi (htStrong ("Tuple Comma " ^ htCode ",") ^ ": Argument and tuple separator &mdash; see " ^ htAA [htAttr "href" "comma-delim.html"] (htCode "comma-delim.html") ^ ".") ^ htLi (htStrong ("Binder Scope Dot " ^ htCode ".") ^ ": Binder scope dot &mdash; see " ^ htAA [htAttr "href" "dot-delim.html"] (htCode "dot-delim.html") ^ ".") ^ htLi (htStrong ("Substitution Slash " ^ htCode "/") ^ ": Substitution separator &mdash; see " ^ htAA [htAttr "href" "subst-slash.html"] (htCode "subst-slash.html") ^ ".")),
   ("((A " ^ gLogicalAnd ^ " B) " ^ gRightwardsArrow ^ " {x:Class | (x " ^ gElementOf ^ " A) " ^ gLogicalAnd ^ " (x " ^ gElementOf ^ " B)})"),
   [("parentheses.html", "Grouping Parentheses ( )"),
    ("stored-type-brackets.html", "Stored-Type Brackets [ @ ]"),
    ("square-brackets.html", "Square Brackets [ ]"),
    ("class-comprehension.html", "Class Comprehension { | }"),
    ("comma-delim.html", "Tuple Comma ,"),
    ("dot-delim.html", "Binder Dot .")]),

  ("variables.html",
   "x, y, z, u, v, w, A, B, C, X, Y, Z, f, g, p, " ^ sTe ^ ", " ^ st1 ^ ", " ^ st2,
   "x, y, z, A, B, C, f, g, p, T_e, t_1, t_2",
   "Class Variables, Variable-Name Variables, Class Expression Variables &amp; Type Variables",
   "Variables &amp; Metavariables",
   ("Class | Variable | Class.Expression | Prop | Type | (A " ^ gRightwardsArrow ^ " B)"),
   "Alphabet variables ranging over classes (" ^ htStrong ("class variables") ^ " " ^ htCode ("x, y, z, A, B, C, X, Y : Class") ^ "), variable identifiers (" ^ htStrong ("variable-name variables") ^ " " ^ htCode ("v : Variable") ^ ", " ^ htCode ("x : Name") ^ "), syntactic class terms (" ^ htStrong ("class expression variables") ^ " " ^ htCode ("k, t : Class.Expression") ^ "), functions/relations (" ^ htCode ("f, g, R : Class") ^ "), propositions/types (" ^ htStrong ("type variables") ^ " " ^ htCode ("A, B, X : Type") ^ " or " ^ htCode "Prop" ^ "), dependent type families (" ^ htCode (sTe ^ (" : Bool " ^ gRightwardsArrow ^ " Type" ^ htCodeClose ^ "), and branch terms (" ^ htCodeOpen) ^ st1 ^ ", " ^ st2) ^ ").",
   htP (htStrong ("Core Ontological &amp; Syntactic Rules for Variables (See " ^ htCode "FACTBOOK.md" ^ "):")) ^ htUl ((htLi (htStrong ("Classes Cannot Be Free or Bound") ^ ": A " ^ htCode "Class" ^ " is a semantic collection, not a syntactic variable. Only " ^ htStrong "variables" ^ " have " ^ htStrong "binder" ^ " occurrences (at the binding site " ^ htCode ("{x | " ^ gMathBoldSmallPhi ^ "}") ^ ", " ^ htCode (gForAll ^ "(x:Class)" ^ gMathBoldSmallPhi) ^ ", " ^ htCode ("let x = t in " ^ gMathBoldSmallPhi) ^ ", displayed in yellow with tooltip ending in " ^ htCode "(binder)" ^ "), " ^ htStrong "bound" ^ " occurrences (inside the scope of a binder, displayed in yellow), or " ^ htStrong "free" ^ " occurrences (displayed in red).")) ^ (htLi (htStrong ("Strict Sort Distinction") ^ ": Obelisk distinguishes " ^ htCode "variable" ^ " (" ^ htCode "Variable" ^ "/" ^ htCode "Name" ^ "), " ^ htCode "class" ^ " (" ^ htCode "Class" ^ "), " ^ htCode ("class variable") ^ " (" ^ htCode ("x : Class") ^ "), " ^ htCode ("variable-name variable") ^ " (" ^ htCode ("v : Variable") ^ " / " ^ htCode ("x : Name") ^ "), " ^ htCode ("class expression variable") ^ " (" ^ htCode ("k, t : Class.Expression") ^ "), " ^ htCode ("formula variable") ^ " (" ^ htCode (gMathBoldSmallPhi ^ " : Fm") ^ "), and " ^ htCode ("type variable") ^ " (" ^ htCode ("A, X : Type") ^ ").")) ^ htLi (htStrong ("Class Variables (" ^ htCode ("x, y, z, u, w, A, B, C, K, Q, X, Y, Z : Class") ^ ")") ^ ": By default, object variables range over " ^ htCode "Class" ^ ". Whether a class " ^ htCode "x" ^ " is a set is expressed by the predicate " ^ htCode ("(x set)") ^ " (Entry " ^ ref_entry "def_is_set" ^ "), never by changing its type away from " ^ htCode "Class" ^ ".") ^ htLi (htStrong ("Subscripted Dependent-Branch Variables (" ^ htCode (sTe ^ ", " ^ st1 ^ ", " ^ st2) ^ ")") ^ ": Used in Entry " ^ ref_entry "thm_simple_conditional" ^ " and Entry " ^ ref_entry "thm_dependent_conditional" ^ " (" ^ htCode sIfDep ^ ") for the target type family " ^ htCode sTe ^ " and the true/false branch witnesses " ^ htCode st1 ^ " and " ^ htCode st2 ^ ".")),
   (gForAll ^ "(x:Class). " ^ gForAll ^ "(Y:Class). ((x " ^ gElementOf ^ " Y) " ^ gRightwardsDoubleArrow ^ " (x set))"),
   [("class-type.html", "Default Domain Type Class"),
    ("variable-sort.html", "Syntactic Variable Sort Variable"),
    ("typing-colon.html", "Typing Colon (x : A)"),
    ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep)]),

  ("class-comprehension.html",
   ("{ x | " ^ gMathBoldSmallPhi ^ " }  /  " ^ gGreekSmallKappa),
   "\\{ x \\mid \\varphi \\} \\;/\\; \\kappa",
   ("Class Comprehension Binder ({ x | " ^ gMathBoldSmallPhi ^ " }, AST Constructor: CpKappa)"),
   "Binder (Class-Forming Variable-Binding Functional Symbol)",
   ("(Variable " ^ gMultiplicationSign ^ " Fm) " ^ gRightwardsArrow ^ " Class.Expression   |   Semantically: (Class " ^ gRightwardsArrow ^ " Bool) " ^ gRightwardsArrow ^ " Class"),
   ("The primitive class comprehension binder " ^ htCode ("{ x | " ^ gMathBoldSmallPhi ^ " }") ^ " (also denoted " ^ htCode gGreekSmallKappa ^ ") forms the class of all sets " ^ htCode ("x : Class") ^ " satisfying syntactic formula " ^ htCode (gMathBoldSmallPhi ^ " : Fm") ^ ". All three tokens " ^ htCode "{" ^ ", " ^ htCode "|" ^ ", and " ^ htCode "}" ^ " in a comprehension expression resolve to this single binder symbol."),
   htP (htStrong ("Kernel AST &amp; Logical Specification of Class Comprehension:")) ^ htUl (htLi (htStrong ("SML AST Constructor (in " ^ htCode "ClassTerm" ^ " / " ^ htCode "Class_p" ^ ", " ^ htCode "typetheory.ML:554" ^ ")") ^ ": " ^ htCode ("HC (CpKappa of 'Class_Truth_FUNEX)") ^ " where " ^ htCode ("'Class_Truth_FUNEX = Fm_LBound_id (LBound_id (LVariable_id vx, phi))") ^ ".") ^ (htLi (htStrong ("Constructor Arguments (Arity 1 variable-binding operator / 2 syntactic components)") ^ ": " ^ htOl (htLi ("Bound variable " ^ htCode ("x : Variable") ^ " (ranging over default object type " ^ htCode "Class" ^ "; never " ^ htCode "Set" ^ "),") ^ htLi ("Comprehension matrix / formula body " ^ htCode (gMathBoldSmallPhi ^ " : Fm") ^ " (" ^ htCode ("= Bool.Expression") ^ ").")))) ^ (htLi (htStrong ("Metatype / Signature") ^ ": " ^ htCode ("(Variable " ^ gMultiplicationSign ^ " Fm) " ^ gRightwardsArrow ^ " Class.Expression") ^ " (or semantic binder signature " ^ htCode ("(Class " ^ gRightwardsArrow ^ " Bool) " ^ gRightwardsArrow ^ " Class") ^ ").")) ^ (htLi (htStrong ("Symbol Classification") ^ ": " ^ htStrong "Binder" ^ " (variable-binding class-forming functional symbol). Clicking " ^ htCode "{" ^ ", " ^ htCode "|" ^ ", or " ^ htCode "}" ^ " in " ^ htCode ("{x | " ^ gMathBoldSmallPhi ^ "}") ^ " always navigates to this single symbol page.")) ^ htLi (htStrong ("Defining Axiom &amp; Rule") ^ ": Governed by " ^ htAA [htAttr "href" ("../" ^ entries_page ^ "#rul_class_comprehension"), htAttr "class" "sym-link"] (htCode "rul_class_comprehension" ^ " (" ^ entry_num "rul_class_comprehension" ^ ")") ^ " and " ^ htAA [htAttr "href" ("../" ^ entries_page ^ "#axm_meta_class_comprehension"), htAttr "class" "sym-link"] (htCode "axm_meta_class_comprehension" ^ " (" ^ entry_num "axm_meta_class_comprehension" ^ ")") ^ ", printed in full below.")),
   (gForAll ^ "(k:Class.Expression)" ^ gForAll ^ "(x:Name)" ^ gForAll ^ "(" ^ gMathBoldSmallPhi ^ ":Fm)(FFI(k," ^ gSingleLeftPointingAngleQuotationMark ^ "x" ^ gSingleRightPointingAngleQuotationMark ^ "," ^ gMathBoldSmallPhi ^ ") " ^ gRightwardsArrow ^ " ((" ^ gMathLeftWhiteSquareBracket ^ "k" ^ gMathRightWhiteSquareBracket ^ " " ^ gElementOf ^ " {" ^ gLeftWhiteCurlyBracket ^ "x" ^ gRightWhiteCurlyBracket ^ "|" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ "}) " ^ gLongLeftRightArrow ^ " ((" ^ gMathLeftWhiteSquareBracket ^ "k" ^ gMathRightWhiteSquareBracket ^ " set) " ^ gLogicalAnd ^ " (let " ^ gSingleLeftPointingAngleQuotationMark ^ "x" ^ gSingleRightPointingAngleQuotationMark ^ " = " ^ gMathLeftWhiteSquareBracket ^ "k" ^ gMathRightWhiteSquareBracket ^ " in " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ "))))"),
   [rel_entry "rul_class_comprehension",
    rel_entry "axm_meta_class_comprehension",
    ("in-pred.html", ("Membership Predicate " ^ gElementOf ^ " (TpIn)")),
    ("set-pred.html", "Sethood Predicate set")]),

  ("impl-conn.html", (gEmDash ^ gRightwardsArrow), "\\longrightarrow", "Material Implication Connective", "Logical Connective (MKTD1-system Formula Implication)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Primitive binary logical connective of material implication on formulas in MKTD1-system (Unicode: " ^ htCode (gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta) ^ ", LaTeX: " ^ htCode "\\longrightarrow" ^ ", Plain-text ASCII: " ^ htCode "--&gt;" ^ "), governed by Hilbert axioms A01, A02 and Modus Ponens (Rule ") ^ ref_entry "rul_modus_ponens" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpImpl of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:651" ^ "). Takes two formula arguments " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " : Fm, " ^ gMathBoldSmallBeta ^ " : Fm)") ^ ". Distinguished across all three printing strategies (using a horizontal dash in front of the arrow in Unicode " ^ htCode (gEmDash ^ gRightwardsArrow) ^ " so it is twice as long in monospace fonts) from MKTD2-system's function space / type arrow " ^ htCode gRightwardsArrow ^ " (LaTeX " ^ htCode "\\rightarrow" ^ ", ASCII " ^ htCode "-&gt;" ^ ").")),
   (gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ ")"),
   [rel_entry "axm_prop_weakening", rel_entry "axm_prop_frege", rel_entry "rul_modus_ponens", ("func-arrow.html", "Function Space Type (MKTD2-system)")]),

  ("func-arrow.html", gRightwardsArrow, "\\rightarrow", "Function Space Arrow", ("Type Constructor (MKTD2 kernel notation for " ^ gGreekCapPi ^ " _ : A. B; .nbg constructor TArrow)"), ("Type " ^ gMultiplicationSign ^ " Type " ^ gRightwardsArrow ^ " Type"),
   ("Function space / non-dependent arrow type constructor in MKTD2-system and type signatures (Unicode: " ^ htCode ("A " ^ gRightwardsArrow ^ " B") ^ ", LaTeX: " ^ htCode "\\rightarrow" ^ ", Plain-text ASCII: " ^ htCode "-&gt;" ^ "), distinct from MKTD1-system's formula implication " ^ htCode (gEmDash ^ gRightwardsArrow) ^ " (" ^ htCode "\\longrightarrow" ^ " / " ^ htCode "--&gt;" ^ ")."),
   (htPOpen ^ htStrong ("SML AST Constructor:") ^ " " ^ htCode ("TArrow (A, B)") ^ " in " ^ htCode "nbg_compiler.ML" ^ " and non-dependent " ^ htCode ("Pi (\"_\", A, B)") ^ " in " ^ htCode "dependent_syntax.ML" ^ ", as well as type family signatures such as " ^ htCode ("Bool " ^ gRightwardsArrow ^ " Type") ^ " in " ^ htCodeOpen) ^ sIfDep ^ htCodeClose ^ "." ^ htPClose,
   ("A " ^ gRightwardsArrow ^ " (B " ^ gRightwardsArrow ^ " A)"),
   [("impl-conn.html", "Material Implication (MKTD1-system)"), ("pi-binder.html", ("Dependent Product " ^ gGreekCapPi ^ " (Pi)")), rel_entry "thm_dependent_conditional"]),

  ("iff-conn.html", gLongLeftRightArrow, "\\longleftrightarrow", "Logical Bi-Implication Connective", "Logical Connective (MKTD1-system Formula Equivalence)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Binary bi-implication connective on formulas in MKTD1-system (Unicode: " ^ htCode (gMathBoldSmallAlpha ^ " " ^ gLongLeftRightArrow ^ " " ^ gMathBoldSmallBeta) ^ ", LaTeX: " ^ htCode "\\longleftrightarrow" ^ ", Plain-text ASCII: " ^ htCode "&lt;--&gt;" ^ "), asserting logical equivalence of two formulas."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpIff of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:652" ^ "). Semantically equivalent to " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gLogicalAnd ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ ")") ^ ". Distinguished from MKTD2-system's type equivalence " ^ htCode gLeftRightArrow ^ " (" ^ htCode "\\leftrightarrow" ^ " / " ^ htCode "&lt;-&gt;" ^ ").")),
   ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLongLeftRightArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gLongLeftRightArrow ^ " ((" ^ gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gLogicalAnd ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ "))"),
   [rel_entry "thm_extensionality", ("impl-conn.html", "Implication (TpImpl)"), ("type-iff.html", "Type Equivalence (MKTD2-system)")]),

  ("type-iff.html", gLeftRightArrow, "\\leftrightarrow", "Type Equivalence Bi-Arrow", "Type Constructor (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", ("Type " ^ gMultiplicationSign ^ " Type " ^ gRightwardsArrow ^ " Type"),
   ("Type-level equivalence / logical isomorphism in MKTD2-system (Unicode: " ^ htCode ("A " ^ gLeftRightArrow ^ " B") ^ ", LaTeX: " ^ htCode "\\leftrightarrow" ^ ", Plain-text ASCII: " ^ htCode "&lt;-&gt;" ^ "), defined as the product of function spaces " ^ htCode ("(A " ^ gRightwardsArrow ^ " B) " ^ gMultiplicationSign ^ " (B " ^ gRightwardsArrow ^ " A)") ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("TIff (A, B)") ^ " in " ^ htCode "nbg_compiler.ML" ^ ". Distinguished from MKTD1-system's formula bi-implication " ^ htCode gLongLeftRightArrow ^ " (" ^ htCode "\\longleftrightarrow" ^ " / " ^ htCode "&lt;--&gt;" ^ ").")),
   ("(A " ^ gLeftRightArrow ^ " B) " ^ gIdenticalTo ^ " ((A " ^ gRightwardsArrow ^ " B) " ^ gMultiplicationSign ^ " (B " ^ gRightwardsArrow ^ " A))"),
   [("iff-conn.html", "Formula Bi-Implication (MKTD1-system)"), ("func-arrow.html", "Function Space Type"), ("prod-type.html", ("Product Type " ^ gMultiplicationSign))]),

  ("prod-type.html", gMultiplicationSign, "\\times", "Binary Cartesian Product Type", "Type Constructor (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", ("Type " ^ gMultiplicationSign ^ " Type " ^ gRightwardsArrow ^ " Type"),
   ("Binary Cartesian product type in MKTD2-system (Unicode: " ^ htCode ("A " ^ gMultiplicationSign ^ " B") ^ ", LaTeX: " ^ htCode "\\times" ^ ", Plain-text ASCII: " ^ htCode ("A * B") ^ "), inhabited by pairs " ^ htCode (gMathLeftAngleBracket ^ "a, b" ^ gMathRightAngleBracket) ^ " with projections " ^ htCode "fst" ^ " and " ^ htCode "snd" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("UBinaryProduct (A, B)") ^ " in " ^ htCode "typetheory.ML" ^ ", " ^ htCode ("TProd (A, B)") ^ " in " ^ htCode "nbg_compiler.ML" ^ ", and non-dependent " ^ htCode ("Sigma (\"_\", A, B)") ^ " in " ^ htCode "dependent_syntax.ML" ^ ". Distinguished from MKTD1-system's formula conjunction " ^ htCode gLogicalAnd ^ " (" ^ htCode "\\land" ^ " / " ^ htCode "/\\" ^ ").")),
   ("(A " ^ gMultiplicationSign ^ " B) " ^ gRightwardsArrow ^ " A"),
   [("and-conn.html", ("Formula Conjunction " ^ gLogicalAnd ^ " (MKTD1-system)")), ("sigma-binder.html", ("Dependent Sum " ^ gGreekCapSigma ^ " (Sigma)"))]),

  ("and-conn.html", gLogicalAnd, "\\land", "Logical Conjunction Connective", "Logical Connective (MKTD1-system Formula Conjunction)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Binary logical conjunction connective on formulas in MKTD1-system (Unicode: " ^ htCode (gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " " ^ gMathBoldSmallBeta) ^ ", LaTeX: " ^ htCode "\\land" ^ ", Plain-text ASCII: " ^ htCode "/\\" ^ "), governed by axioms A03, A04, and A05."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpAnd of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:653" ^ "). Takes left conjunct " ^ htCode (gMathBoldSmallAlpha ^ " : Fm") ^ " and right conjunct " ^ htCode (gMathBoldSmallBeta ^ " : Fm") ^ ".")),
   ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha),
   [rel_entry "axm_prop_conj_left", rel_entry "axm_prop_conj_right", rel_entry "axm_prop_conj_intro", ("prod-type.html", ("Product Type " ^ gMultiplicationSign ^ " (MKTD2-system)"))]),

  ("or-conn.html", gLogicalOr, "\\lor", "Logical Disjunction Connective", "Logical Connective (MKTD1-system Formula Disjunction)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Binary inclusive logical disjunction connective on formulas in MKTD1-system (Unicode: " ^ htCode (gMathBoldSmallAlpha ^ " " ^ gLogicalOr ^ " " ^ gMathBoldSmallBeta) ^ ", LaTeX: " ^ htCode "\\lor" ^ ", Plain-text ASCII: " ^ htCode "\\/" ^ "), governed by axioms A06, A07, and A08."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpOr of ('Truth_EXP * 'Truth_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:654" ^ "). Takes left disjunct " ^ htCode (gMathBoldSmallAlpha ^ " : Fm") ^ " and right disjunct " ^ htCode (gMathBoldSmallBeta ^ " : Fm") ^ ".")),
   (gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " (" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalOr ^ " " ^ gMathBoldSmallBeta ^ ")"),
   [rel_entry "axm_prop_disj_left", rel_entry "axm_prop_disj_right", rel_entry "axm_prop_disj_elim"]),

  ("neg-conn.html", gNotSign, "\\neg", "Logical Negation Connective", "Logical Connective (MKTD1-system Formula Negation)", ("Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Unary logical negation connective on formulas in MKTD1-system (Unicode: " ^ htCode (gNotSign ^ gMathBoldSmallAlpha) ^ ", LaTeX: " ^ htCode "\\neg" ^ ", Plain-text ASCII: " ^ htCode "~" ^ "), governed by axioms A09, A10, and Law of Excluded Middle A12."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpNeg of 'Truth_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:650" ^ "). Takes one formula argument " ^ htCode (gMathBoldSmallAlpha ^ " : Fm") ^ ".")),
   (gMathBoldSmallAlpha ^ " " ^ gLogicalOr ^ " (" ^ gNotSign ^ gMathBoldSmallAlpha ^ ")"),
   [rel_entry "axm_prop_neg_elim", rel_entry "axm_prop_neg_intro", rel_entry "axm_prop_excluded_middle"]),

  ("top-const.html", gDownTack, "\\top", "Verum (Logical Truth Formula)", "Logical Formula Constant (MKTD1-system Sort Fm)", "Fm",
   ("0-ary logical truth formula constant in MKTD1-system (Unicode: " ^ htCode gDownTack ^ ", LaTeX: " ^ htCode "\\top" ^ ", Plain-text ASCII: " ^ htCode "T" ^ "), postulated directly by Axiom A13 (" ^ htCodeOpen) ^ ref_entry "axm_prop_verum" ^ (": " ^ gDownTack ^ htCodeClose ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP TpTop") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:649" ^ "). 0-ary formula constructor of sort " ^ htCode "Fm" ^ ". Strictly distinguished from MKTD2-system's Unit type " ^ htCode gMathDoubleStruckDigitOne ^ " (" ^ htCode "Unit" ^ " / " ^ htCode "\\mathbf{1}" ^ ") and from the Boolean value " ^ htCode ("true : Bool") ^ " (" ^ htCode "\\mathsf{true}" ^ ").")),
   gDownTack,
   [rel_entry "axm_prop_verum", ("bot-const.html", ("Falsum Formula " ^ gUpTack)), ("unit-type.html", ("Unit Type " ^ gMathDoubleStruckDigitOne ^ " (MKTD2-system)")), ("bool-true.html", "Boolean Value true : Bool")]),

  ("bot-const.html", gUpTack, "\\bot", "Falsum (Logical Absurdity Formula)", "Logical Formula Constant (MKTD1-system Sort Fm)", "Fm",
   ("0-ary logical absurdity formula constant in MKTD1-system (Unicode: " ^ htCode gUpTack ^ ", LaTeX: " ^ htCode "\\bot" ^ ", Plain-text ASCII: " ^ htCode "F" ^ "), governed by Ex Falso Quodlibet A11 (" ^ htCode (gUpTack ^ " -" ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha) ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP TpBot") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:648" ^ "). 0-ary formula constructor of sort " ^ htCode "Fm" ^ ". Strictly distinguished from MKTD2-system's Void/Empty type " ^ htCode gMathDoubleStruckDigitZero ^ " (" ^ htCode "Void" ^ " / " ^ htCode "\\mathbf{0}" ^ ") and from the Boolean value " ^ htCode ("false : Bool") ^ " (" ^ htCode "\\mathsf{false}" ^ ").")),
   (gUpTack ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha),
   [rel_entry "axm_prop_ex_falso", ("top-const.html", ("Verum Formula " ^ gDownTack)), ("void-type.html", ("Void Type " ^ gMathDoubleStruckDigitZero ^ " (MKTD2-system)")), ("bool-false.html", "Boolean Value false : Bool")]),

  ("unit-type.html", gMathDoubleStruckDigitOne, "\\mathbf{1} \\; (\\mathsf{Unit} \\;/\\; \\top)", "Unit Type (Singleton Top Type)", "Type Constant (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", "Type",
   ("Singleton / top type in MKTD2-system (Unicode: " ^ htCode gMathDoubleStruckDigitOne ^ ", LaTeX: " ^ htCode "\\mathbf{1}" ^ " or " ^ htCode "\\mathsf{Unit}" ^ " / " ^ htCode "\\top" ^ ", Plain-text ASCII: " ^ htCode "Unit" ^ ") with canonical inhabitant " ^ htCode "()" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "UUnit" ^ " in " ^ htCode "typetheory.ML" ^ " and " ^ htCode "TTop" ^ " / " ^ htCode ("Const \"True\"") ^ " in MKTD2-system. Distinguished from MKTD1-system's formula Verum " ^ htCode (gDownTack ^ " : Fm") ^ " (ASCII " ^ htCode "T" ^ ") and from the Boolean value " ^ htCode ("true : Bool") ^ ".")),
   ("() : " ^ gMathDoubleStruckDigitOne),
   [("void-type.html", ("Void Type " ^ gMathDoubleStruckDigitZero ^ " (MKTD2-system)")), ("top-const.html", ("Formula Verum " ^ gDownTack ^ " (MKTD1-system)")), ("bool-true.html", "Boolean Value true : Bool")]),

  ("void-type.html", gMathDoubleStruckDigitZero, "\\mathbf{0} \\; (\\mathsf{Void} \\;/\\; \\bot)", "Void Type (Empty Bottom Type)", "Type Constant (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", "Type",
   ("Uninhabited empty / bottom type in MKTD2-system (Unicode: " ^ htCode gMathDoubleStruckDigitZero ^ ", LaTeX: " ^ htCode "\\mathbf{0}" ^ " or " ^ htCode "\\mathsf{Void}" ^ " / " ^ htCode "\\bot" ^ ", Plain-text ASCII: " ^ htCode "Void" ^ ") with empty eliminator " ^ htCode "abort" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "UVoid" ^ " in " ^ htCode "typetheory.ML" ^ " and " ^ htCode "TBottom" ^ " / " ^ htCode ("Const \"False\"") ^ " in MKTD2-system. Distinguished from MKTD1-system's formula Falsum " ^ htCode (gUpTack ^ " : Fm") ^ " (ASCII " ^ htCode "F" ^ ") and from the Boolean value " ^ htCode ("false : Bool") ^ ".")),
   (gGreekCapPi ^ "(A:Prop), (" ^ gMathDoubleStruckDigitZero ^ " " ^ gRightwardsArrow ^ " A)"),
   [("unit-type.html", ("Unit Type " ^ gMathDoubleStruckDigitOne ^ " (MKTD2-system)")), ("bot-const.html", ("Formula Falsum " ^ gUpTack ^ " (MKTD1-system)")), ("bool-false.html", "Boolean Value false : Bool")]),

  ("bool-true.html", "true", "\\mathsf{true}", "Boolean Truth Value (true : Bool)", "Semantic Truth Value (metatheory; not a symbol of the MKTD1 or MKTD2 language)", "Bool",
   ("Canonical truth value " ^ htCode ("true : Bool") ^ " (LaTeX: " ^ htCode "\\mathsf{true}" ^ ", Unicode/ASCII: " ^ htCode "true" ^ ") inhabiting the two-element Boolean type " ^ htCode "Bool" ^ "."),
   htPOpen ^ "Used as the first branch selector in polymorphic conditional " ^ htCode ("simple_if(T_e, true, t_1, t_2) = t_1") ^ " (Entry " ^ ref_entry "thm_simple_conditional" ^ ") and dependent conditional " ^ htCodeOpen ^ sIfDep ^ ("(true, t_1, t_2) = t_1" ^ htCodeClose ^ " over " ^ htCode ("T_e : Bool " ^ gRightwardsArrow ^ " Type") ^ " (Entry ") ^ ref_entry "thm_dependent_conditional" ^ ("). Strictly distinct from MKTD1-system's formula Verum " ^ htCode (gDownTack ^ " : Fm") ^ " (ASCII " ^ htCode "T" ^ ") and MKTD2-system's type " ^ htCode "Unit" ^ " (" ^ htCode gMathDoubleStruckDigitOne ^ ")." ^ htPClose),
   "simple_if(" ^ sTe ^ ", true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1,
   [("bool-false.html", "Boolean Value false : Bool"), ("bool-sort.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep), rel_entry "thm_simple_conditional", rel_entry "thm_dependent_conditional"]),

  ("bool-false.html", "false", "\\mathsf{false}", "Boolean Falsity Value (false : Bool)", "Semantic Truth Value (metatheory; not a symbol of the MKTD1 or MKTD2 language)", "Bool",
   ("Canonical falsity value " ^ htCode ("false : Bool") ^ " (LaTeX: " ^ htCode "\\mathsf{false}" ^ ", Unicode/ASCII: " ^ htCode "false" ^ ") inhabiting the two-element Boolean type " ^ htCode "Bool" ^ "."),
   htPOpen ^ "Used as the second branch selector in polymorphic conditional " ^ htCode ("simple_if(T_e, false, t_1, t_2) = t_2") ^ " (Entry " ^ ref_entry "thm_simple_conditional" ^ ") and dependent conditional " ^ htCodeOpen ^ sIfDep ^ ("(false, t_1, t_2) = t_2" ^ htCodeClose ^ " over " ^ htCode ("T_e : Bool " ^ gRightwardsArrow ^ " Type") ^ " (Entry ") ^ ref_entry "thm_dependent_conditional" ^ ("). Strictly distinct from MKTD1-system's formula Falsum " ^ htCode (gUpTack ^ " : Fm") ^ " (ASCII " ^ htCode "F" ^ ") and MKTD2-system's type " ^ htCode "Void" ^ " (" ^ htCode gMathDoubleStruckDigitZero ^ ")." ^ htPClose),
   "simple_if(" ^ sTe ^ ", false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2,
   [("bool-true.html", "Boolean Value true : Bool"), ("bool-sort.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep), rel_entry "thm_simple_conditional", rel_entry "thm_dependent_conditional"]),

  ("forall-binder.html", gForAll, "\\forall", ("Universal Quantifier Binder (" ^ gForAll ^ ", AST Constructor: TpFora)"), "Binder (Universal Quantifier)", ("(Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Primitive universal quantifier binder " ^ htCode (gForAll ^ "(x:A), " ^ gMathBoldSmallPhi) ^ " (and bounded macro " ^ htCode (gForAll ^ "(x" ^ gElementOf ^ "Y), " ^ gMathBoldSmallPhi ^ " " ^ gIdenticalTo ^ " " ^ gForAll ^ "(x:Class), ((x" ^ gElementOf ^ "Y)" ^ gRightwardsArrow ^ gMathBoldSmallPhi ^ ")") ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpFora of (UCol * 'Truth_AFUNEX))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:655" ^ "). " ^ htStrong "Classification:" ^ " Binder. Takes domain conglomerate type " ^ htCode ("A : UCol") ^ " (default " ^ htCode "Class" ^ ") and bound formula abstraction " ^ htCode ("(x, " ^ gMathBoldSmallPhi ^ ")") ^ ".")),
   ("(" ^ gForAll ^ "(x:X)" ^ gMathBoldSmallPhi ^ ") " ^ gRightwardsArrow ^ " (let x = t in " ^ gMathBoldSmallPhi ^ ")"),
   [rel_entry "rul_forall_instantiation", rel_entry "rul_forall_abstraction"]),

  ("exists-binder.html", gThereExists, "\\exists", ("Existential Quantifier Binder (" ^ gThereExists ^ ", AST Constructor: TpExis)"), "Binder (Existential Quantifier)", ("(Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Primitive existential quantifier binder " ^ htCode (gThereExists ^ "(x:A), " ^ gMathBoldSmallPhi) ^ " (and bounded macro " ^ htCode (gThereExists ^ "(x" ^ gElementOf ^ "Y), " ^ gMathBoldSmallPhi ^ " " ^ gIdenticalTo ^ " " ^ gThereExists ^ "(x:Class), ((x" ^ gElementOf ^ "Y)" ^ gLogicalAnd ^ gMathBoldSmallPhi ^ ")") ^ ")."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpExis of (UCol * 'Truth_AFUNEX))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:656" ^ "). " ^ htStrong "Classification:" ^ " Binder. Governed by Non-emptiness of Class (" ^ ref_entry "axm_discourse_non_empty" ^ "), Exists Introduction (" ^ ref_entry "rul_exists_instantiation" ^ "), and Exists Elimination/Abstraction (" ^ ref_entry "rul_exists_abstraction" ^ ")."),
   ("(let x = t in " ^ gMathBoldSmallPhi ^ ") " ^ gRightwardsArrow ^ " (" ^ gThereExists ^ "(x:X)" ^ gMathBoldSmallPhi ^ ")"),
   [rel_entry "axm_discourse_non_empty", rel_entry "rul_exists_instantiation", rel_entry "rul_exists_abstraction"]),

  ("uniq-binder.html", "!", "!", "At-Most-One Uniqueness Binder (!, AST Constructor: TpBinder AtMostOne)", "Binder (Uniqueness Quantifier)", ("(Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Defined uniqueness binder " ^ htCode ("!(v:A), " ^ gMathBoldSmallPhi) ^ " asserting that at most one element of type " ^ htCode "A" ^ " satisfies " ^ htCode gMathBoldSmallPhi ^ "."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpBinder (AtMostOne, _)), defined by def_at_most_one") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:657" ^ "). " ^ htStrong "Classification:" ^ " Binder. Defined by Entry " ^ ref_entry "def_at_most_one_binder" ^ "."),
   ("(!(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(v" ^ gSubscriptOne ^ ":A)" ^ gForAll ^ "(v" ^ gSubscriptTwo ^ ":A)((" ^ gMathBoldSmallPhi ^ "[v" ^ gSubscriptOne ^ "/v] " ^ gLogicalAnd ^ " " ^ gMathBoldSmallPhi ^ "[v" ^ gSubscriptTwo ^ "/v]) " ^ gRightwardsArrow ^ " (v" ^ gSubscriptOne ^ " = v" ^ gSubscriptTwo ^ "))"),
   [rel_entry "def_at_most_one_binder", ("exists-uniq-binder.html", ("Unique Existence " ^ gThereExists ^ "! (TpBinder ExistsUnique)"))]),

  ("exists-uniq-binder.html", (gThereExists ^ "!"), "\\exists!", ("Unique Existence Binder (" ^ gThereExists ^ "!, AST Constructor: TpBinder ExistsUnique)"), "Binder (Unique Existence Quantifier)", ("(Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm"),
   ("Defined unique-existence quantifier binder " ^ htCode (gThereExists ^ "!(v:A), " ^ gMathBoldSmallPhi) ^ " combining existence (" ^ htCode gThereExists ^ ") and uniqueness (" ^ htCode "!" ^ ")."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpBinder (ExistsUnique, _)), defined by def_exists_unique") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:658" ^ "). " ^ htStrong "Classification:" ^ " Binder. Defined by Entry " ^ ref_entry "def_exists_unique_binder" ^ "."),
   ("(" ^ gThereExists ^ "!(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLongLeftRightArrow ^ " ((" ^ gThereExists ^ "(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLogicalAnd ^ " (!(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ "))"),
   [rel_entry "def_exists_unique_binder", ("uniq-binder.html", "Uniqueness Binder ! (TpBinder AtMostOne)")]),

  ("iota-binder.html", gGreekSmallIota, "\\iota", ("Definite Description Binder (" ^ gGreekSmallIota ^ ", AST Constructor: CpBinder Description)"), "Binder (Definite Description Operator)", ("(Variable : Class) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Class.Expression   |   (Class " ^ gRightwardsArrow ^ " Bool) " ^ gRightwardsArrow ^ " Class"),
   ("Definite description binder " ^ htCode (gGreekSmallIota ^ "(x:Class), " ^ gMathBoldSmallPhi ^ "(x)") ^ " denoting the unique class satisfying " ^ htCode gMathBoldSmallPhi ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HC (CpBinder (Description, _)), defined by def_description") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:573" ^ "). " ^ htStrong "Classification:" ^ " Binder.")),
   ("(" ^ gThereExists ^ "!(x:Class)" ^ gMathBoldSmallPhi ^ "(x)) " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallPhi ^ "(" ^ gGreekSmallIota ^ "(x:Class)" ^ gMathBoldSmallPhi ^ "(x))"),
   [("exists-uniq-binder.html", ("Unique Existence " ^ gThereExists ^ "! (TpBinder ExistsUnique)")), ("eps-binder.html", ("Hilbert Choice " ^ gGreekSmallEpsilon ^ " (CpEps)"))]),

  ("eps-binder.html", gGreekSmallEpsilon, "\\varepsilon", ("Hilbert Indefinite Choice Binder (" ^ gGreekSmallEpsilon ^ ", AST Constructor: CpEps)"), "Binder (Hilbert Indefinite Choice)", ("(Variable : Class) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Class.Expression   |   (Class " ^ gRightwardsArrow ^ " Bool) " ^ gRightwardsArrow ^ " Class"),
   ("Hilbert indefinite choice binder " ^ htCode (gGreekSmallEpsilon ^ "(x:Class), " ^ gMathBoldSmallPhi ^ "(x)") ^ " selecting a canonical witness when one exists."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HC (CpEps of 'Class_Truth_FUNEX)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:572" ^ "). " ^ htStrong "Classification:" ^ " Binder.")),
   ("(" ^ gThereExists ^ "(x:Class)" ^ gMathBoldSmallPhi ^ "(x)) " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallPhi ^ "(" ^ gGreekSmallEpsilon ^ "(x:Class)" ^ gMathBoldSmallPhi ^ "(x))"),
   [rel_entry "axm_size_limitation", ("iota-binder.html", ("Definite Description " ^ gGreekSmallIota ^ " (CpBinder Description)"))]),

  ("lambda-binder.html", gGreekSmallLamda, "\\lambda", ("Function &amp; Family Abstraction Binder (" ^ gGreekSmallLamda ^ ", AST Constructor: EFun / Class Lambda)"), "Binder (Function / Family Abstraction)", ("(Variable : A) " ^ gMultiplicationSign ^ " B(x) " ^ gRightwardsArrow ^ " (" ^ gGreekCapPi ^ "(x:A), B(x))"),
   ("Variable-binding abstraction operator " ^ htCode (gGreekSmallLamda ^ "(x:A). t(x)") ^ " constructing a class-family (") ^ ref_entry "thm_family_evaluation" ^ (") or dependent function in " ^ htCode (gGreekCapPi ^ "(x:A), B(x)") ^ " (") ^ ref_entry "thm_sigma_model" ^ ").",
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("EFun of (UCol * 'a LBound_id)") ^ " and class-family comprehension " ^ htCode ("{(x,s) | s sss t}") ^ " (Entry " ^ ref_entry "thm_family_evaluation" ^ "). " ^ htStrong "Classification:" ^ " Binder."),
   ("(" ^ gGreekSmallLamda ^ "(x:Class). t(x))(a) = t(a)"),
   [rel_entry "thm_family_evaluation", rel_entry "thm_pi_predicate_model"]),

  ("sigma-binder.html", gGreekCapSigma, "\\Sigma", ("Dependent Sum " ^ gGreekCapSigma ^ "(B) (Entry ") ^ ref_entry "def_dependent_sum" ^ ")", kind_unary_op, sig_unary_op,
   ("Class model of the dependent sum type: " ^ htCode (gGreekCapSigma ^ "(B) = {s | " ^ gThereExists ^ "a " ^ gThereExists ^ "b ((s = (a, b)) " ^ gLogicalAnd ^ " (a " ^ gElementOf ^ " Dom(B)) " ^ gLogicalAnd ^ " (b " ^ gElementOf ^ " B(a)))}") ^ ", the class of Dunaev pairs whose first coordinate is an index of B and whose second coordinate lies in the value of B at that index (Entry ") ^ ref_entry "def_dependent_sum" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_sigma_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"Sigma\", ...))" ^ "). Pairing: " ^ ref_entry "thm_dependent_sum_pairs" ^ "; projections and eta: " ^ ref_entry "thm_dependent_sum_projections" ^ "; beta: " ^ ref_entry "thm_projections_of_pair" ^ "."),
   ("((x " ^ gElementOf ^ " Dom(B)) " ^ gLogicalAnd ^ " (y " ^ gElementOf ^ " B(x))) " ^ gLongLeftRightArrow ^ " ((x, y) " ^ gElementOf ^ " " ^ gGreekCapSigma ^ "(B))"),
   [rel_entry "def_dependent_sum", rel_entry "thm_dependent_sum_pairs", rel_entry "thm_dependent_sum_projections", rel_entry "thm_sigma_model", ("pi-binder.html", ("Dependent Product " ^ gGreekCapPi))]),

  ("pi-binder.html", gGreekCapPi, "\\Pi", ("Dependent Product " ^ gGreekCapPi ^ "(B) (Entry ") ^ ref_entry "def_dependent_product" ^ ")", kind_unary_op, sig_unary_op,
   ("Class model of the dependent product type: " ^ htCode (gGreekCapPi ^ "(B)") ^ " is the class of sets " ^ htCode ("f " ^ gSubsetOfOrEqualTo ^ " " ^ gGreekCapSigma ^ "(B)") ^ " that give every " ^ htCode ("x " ^ gElementOf ^ " Dom(B)") ^ " exactly one value (Entry ") ^ ref_entry "def_dependent_product" ^ "). For a proper-class index class the predicate reading " ^ ref_entry "thm_pi_predicate_model" ^ " remains the model.",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_pi_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"Pi\", ...))" ^ "). Application: " ^ ref_entry "thm_dependent_product_application" ^ "; lambda and beta: " ^ ref_entry "thm_dependent_product_lambda" ^ "; eta (extensionality): " ^ ref_entry "thm_dependent_product_extensionality" ^ "."),
   ("((f " ^ gElementOf ^ " " ^ gGreekCapPi ^ "(B)) " ^ gLogicalAnd ^ " (x " ^ gElementOf ^ " Dom(B))) " ^ gRightwardsArrow ^ " (((x, f(x)) " ^ gElementOf ^ " f) " ^ gLogicalAnd ^ " (f(x) " ^ gElementOf ^ " B(x)))"),
   [rel_entry "def_dependent_product", rel_entry "thm_dependent_product_application", rel_entry "thm_dependent_product_lambda", rel_entry "thm_dependent_product_extensionality", rel_entry "thm_pi_predicate_model", ("sigma-binder.html", ("Dependent Sum " ^ gGreekCapSigma)), ("arrow-op.html", "Function Space Arrow")]),

  ("in-pred.html", gElementOf, "\\in", ("Primitive Class Membership Predicate (" ^ gElementOf ^ ", AST Constructor: TpIn)"), "Predicate Symbol (Binary Primitive Relation)", ("Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Bool   |   Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm"),
   ("Undefinable primitive binary membership predicate " ^ htCode ("x " ^ gElementOf ^ " Y") ^ " asserting that class " ^ htCode "x" ^ " is an element of class " ^ htCode "Y" ^ " (which implies " ^ htCode ("x set") ^ " by Entry ") ^ ref_entry "def_is_set" ^ "). Never used for typing (use " ^ htCode ":" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpIn of ('Class_EXP * 'Class_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:659" ^ "). Takes two class term arguments " ^ htCode ("(x : Class, Y : Class)") ^ ".")),
   (gForAll ^ "(X:Class)((X set) " ^ gLongLeftRightArrow ^ " (" ^ gThereExists ^ "(Y:Class)(X " ^ gElementOf ^ " Y)))"),
   [rel_entry "rul_class_comprehension", rel_entry "def_is_set", rel_entry "thm_extensionality"]),

  ("notin-pred.html", gNotAnElementOf, "\\notin", ("Defined Negated Class Membership Predicate (" ^ gNotAnElementOf ^ ")"), "Predicate Symbol (Binary Defined Relation)", ("Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Bool   |   Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm"),
   ("Defined binary negated membership predicate " ^ htCode ("x " ^ gNotAnElementOf ^ " Y") ^ " asserting that class " ^ htCode "x" ^ " is not an element of class " ^ htCode "Y" ^ " (defined as " ^ htCode (gNotSign ^ "(x " ^ gElementOf ^ " Y)") ^ ")."),
   htP (htStrong ("SML AST Representation:") ^ " Formed by applying logical negation " ^ htCode ("HP (TpNeg ...)") ^ " to the primitive membership relation " ^ htCode ("HP (TpIn (x, Y))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Asserts that class " ^ htCode "x" ^ " is not a member of class " ^ htCode "Y" ^ ".") ^ (htPOpen ^ "In " ^ htStrong "MKTD1-system" ^ " and " ^ htStrong "MKTD2-system" ^ ", " ^ htCode ("x " ^ gNotAnElementOf ^ " Y") ^ " is logically equivalent to " ^ htCode (gNotSign ^ "(x " ^ gElementOf ^ " Y)") ^ ". In particular, for the empty set " ^ htCode gEmptySet ^ ", " ^ htCode (gForAll ^ "(x:Class)(x " ^ gNotAnElementOf ^ " " ^ gEmptySet ^ ")") ^ " holds unconditionally by Entry ") ^ ref_entry "def_empty_set" ^ "." ^ htPClose,
   (gForAll ^ "(x:Class)(x " ^ gNotAnElementOf ^ " " ^ gEmptySet ^ ")"),
   [("in-pred.html", ("Membership Predicate " ^ gElementOf ^ " (TpIn)")), ("neg-conn.html", ("Negation Connective " ^ gNotSign ^ " (TpNeg)")), rel_entry "def_empty_set", rel_entry "def_is_set"]),

  ("eq-pred.html", "=", "=", "Class &amp; Term Equality Predicate (=, AST Constructor: TpSymbol \"Eq\")", "Predicate Symbol (Binary Identity Relation)", ("Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm   |   Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Bool   |   A " ^ gMultiplicationSign ^ " A " ^ gRightwardsArrow ^ " Bool"),
   ("Binary identity predicate " ^ htCode ("X = Y") ^ " on classes and typed terms, governed by Left/Right " ^ gElementOf ^ "-Soundness (") ^ ref_entry "axm_left_in_sound" ^ ", " ^ ref_entry "axm_right_in_sound" ^ "), Extensionality (" ^ ref_entry "thm_extensionality" ^ "), and Intensionality (" ^ ref_entry "thm_intensionality" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPEq of (UCol * 'a * 'a)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:660" ^ "). Takes conglomerate type " ^ htCode ("A : UCol") ^ " and two operands " ^ htCode ("(X : A, Y : A)") ^ ".")),
   ("(" ^ gForAll ^ "(z:Class)((z " ^ gElementOf ^ " X) " ^ gLongLeftRightArrow ^ " (z " ^ gElementOf ^ " Y))) " ^ gRightwardsArrow ^ " (X = Y)"),
   [rel_entry "axm_left_in_sound", rel_entry "axm_right_in_sound", rel_entry "thm_extensionality", rel_entry "thm_intensionality"]),

  ("neq-pred.html", gNotEqualTo, "\\neq", ("Defined Class &amp; Term Inequality Predicate (" ^ gNotEqualTo ^ ")"), "Predicate Symbol (Binary Defined Relation)", ("Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm   |   Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Bool   |   A " ^ gMultiplicationSign ^ " A " ^ gRightwardsArrow ^ " Bool"),
   ("Defined binary inequality predicate " ^ htCode ("X " ^ gNotEqualTo ^ " Y") ^ " asserting that " ^ htCode "X" ^ " and " ^ htCode "Y" ^ " are distinct objects (defined as " ^ htCode (gNotSign ^ "(X = Y)") ^ ")."),
   htP (htStrong ("SML AST Representation:") ^ " Formed by applying logical negation " ^ htCode ("HP (TpNeg ...)") ^ " to the identity relation " ^ htCode ("HPEq (A, X, Y)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Asserts that classes or typed terms " ^ htCode "X" ^ " and " ^ htCode "Y" ^ " do not denote the same object.") ^ (htP ("In " ^ htStrong "MKTD1-system" ^ " and " ^ htStrong "MKTD2-system" ^ ", " ^ htCode ("X " ^ gNotEqualTo ^ " Y") ^ " is logically equivalent to " ^ htCode (gNotSign ^ "(X = Y)") ^ ". In particular, the empty set and the universal class are provably distinct: " ^ htCode (gEmptySet ^ " " ^ gNotEqualTo ^ " " ^ gMathScriptCapV) ^ ".")),
   (gEmptySet ^ " " ^ gNotEqualTo ^ " " ^ gMathScriptCapV),
   [("eq-pred.html", "Equality Predicate ="), ("neg-conn.html", ("Negation Connective " ^ gNotSign ^ " (TpNeg)")), rel_entry "thm_extensionality", rel_entry "def_universal_class"]),

  ("sub-pred.html", gSubsetOfOrEqualTo, "\\subseteq", ("Subclass Inclusion Predicate (" ^ gSubsetOfOrEqualTo ^ ", AST Constructor: TpSymbol \"Sub\")"), kind_binary_rel, sig_binary_rel,
   ("Binary subclass inclusion predicate " ^ htCode ("X " ^ gSubsetOfOrEqualTo ^ " Y") ^ " defined by " ^ htCode (gForAll ^ "(z:Class)((z" ^ gElementOf ^ "X) " ^ gRightwardsArrow ^ " (z" ^ gElementOf ^ "Y))") ^ " (Entry ") ^ ref_entry "def_subclass" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPSub of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:679" ^ "). Takes two class arguments " ^ htCode ("(X : Class, Y : Class)") ^ ".")),
   (gForAll ^ "(X:Class)" ^ gForAll ^ "(Y:Class)((X " ^ gSubsetOfOrEqualTo ^ " Y) " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(z:Class)((z " ^ gElementOf ^ " X) " ^ gRightwardsArrow ^ " (z " ^ gElementOf ^ " Y))))"),
   [rel_entry "def_subclass", ("in-pred.html", ("Membership " ^ gElementOf ^ " (TpIn)"))]),

  ("set-pred.html", "set", "\\mathrm{set}", "Sethood Predicate (set, AST Constructor: TpSymbol \"set\")", kind_unary_postfix_pred, sig_unary_pred,
   "Unary sethood predicate " ^ htCode ("X set") ^ " asserting that class " ^ htCode "X" ^ " is an element of some class " ^ htCode "Y" ^ " (Entry " ^ ref_entry "def_is_set" ^ "). Variables always keep default type " ^ htCode "Class" ^ "; sethood is always a predicate on " ^ htCode "Class" ^ ".",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"set\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPSet" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (gForAll ^ "(X:Class)((X set) " ^ gLongLeftRightArrow ^ " (" ^ gThereExists ^ "(Y:Class)(X " ^ gElementOf ^ " Y)))"),
   [rel_entry "def_is_set", ("proper-pred.html", "Proper Class Predicate proper")]),

  ("proper-pred.html", "proper", "\\mathrm{proper}", "Proper Class Predicate (proper, AST Constructor: TpSymbol \"proper\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("K proper") ^ " asserting that class " ^ htCode "K" ^ " is not a set: " ^ htCode (gNotSign ^ "(K set)") ^ " (Entry ") ^ ref_entry "def_is_proper_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"proper\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPProper" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("K : Class") ^ ".")),
   (gForAll ^ "(K:Class)((K proper) " ^ gLongLeftRightArrow ^ " (" ^ gNotSign ^ "(K set)))"),
   [rel_entry "def_is_proper_class", ("set-pred.html", "Sethood Predicate set")]),

  ("emptyset-const.html", gEmptySet, "\\emptyset", ("Empty Class Constant (" ^ gEmptySet ^ ", AST Constructor: CpSymbol \"EmptySet\")"), kind_constant, sig_constant,
   ("0-ary class constant " ^ htCode (gEmptySet ^ " = {x | " ^ gUpTack ^ "}") ^ " denoting the unique empty class/set (Entry ") ^ ref_entry "def_empty_set" ^ ") and the ordinal " ^ htCode "0" ^ ".",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHEmptySet") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:555" ^ "). 0-ary constant taking no arguments.")),
   (gEmptySet ^ " = {x | " ^ gUpTack ^ "}"),
   [rel_entry "def_empty_set", rel_entry "thm_empty_set_is_subclass"]),

  ("universal-class-const.html", "V", "\\mathrm{V}", "Universal Class of All Sets (V, AST Constructor: CpSymbol \"Sets\")", kind_constant, sig_constant,
   ("0-ary class constant " ^ htCode ("V = {x | " ^ gDownTack ^ "}") ^ " denoting the proper class of all sets (Entry ") ^ ref_entry "def_universal_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHSets") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:556" ^ "). 0-ary constant taking no arguments.")),
   (gMathScriptCapV ^ " = {x | " ^ gDownTack ^ "}"),
   [rel_entry "def_universal_class", ("class-comprehension.html", ("Class Comprehension {x|" ^ gMathBoldSmallPhi ^ "} (CpKappa)"))]),

  ("power-op.html", gMathScriptCapP, "\\mathcal{P}", ("Powerclass / Powerset Functional Symbol (" ^ gMathScriptCapP ^ ", AST Constructor: CpSymbol \"Power\")"), kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode (gMathScriptCapP ^ "(X) = {y | y " ^ gSubsetOfOrEqualTo ^ " X}") ^ " mapping any class " ^ htCode "X" ^ " to the class of all its subsets (Entry ") ^ ref_entry "def_power_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHPower of 'Class_EXP") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:559" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (gForAll ^ "(X:Class)(" ^ gMathScriptCapP ^ "(X) = {y | y " ^ gSubsetOfOrEqualTo ^ " X})"),
   [rel_entry "axm_exponent", rel_entry "def_powerful_class"]),

  ("trans-pred.html", "Tr", "\\mathrm{Tr}", "Transitive Class Predicate (Tr, AST Constructor: TpSymbol \"Tr\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate " ^ htCode "Tr(X)" ^ " asserting that every element of " ^ htCode "X" ^ " is a subclass of " ^ htCode "X" ^ " (Entry " ^ ref_entry "def_transitive_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Tr\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPTrans" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (gForAll ^ "(X:Class)(Tr(X) " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(y:Class)((y " ^ gElementOf ^ " X) " ^ gRightwardsArrow ^ " (y " ^ gSubsetOfOrEqualTo ^ " X))))"),
   [rel_entry "def_transitive_class", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("ord-pred.html", "Ord", "\\mathrm{Ord}", "Ordinal Class Predicate (Ord, AST Constructor: TpSymbol \"Ord\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate " ^ htCode "Ord(X)" ^ " asserting that " ^ htCode "X" ^ " is transitive and all its elements are transitive (Entry " ^ ref_entry "def_ordinal_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Ord\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPOrd" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (gForAll ^ "(X:Class)(Ord(X) " ^ gLongLeftRightArrow ^ " (Tr(X) " ^ gLogicalAnd ^ " (" ^ gForAll ^ "(y:Class)((y " ^ gElementOf ^ " X) " ^ gRightwardsArrow ^ " Tr(y)))))"),
   [rel_entry "def_ordinal_class", ("on-const.html", "Ordinal Class On")]),

  ("on-const.html", "On", "\\mathrm{On}", "Class of All Ordinals Constant (On, AST Constructor: CpSymbol \"On\")", kind_constant, sig_constant,
   "0-ary class constant " ^ htCode ("On = {x | Ord(x)}") ^ " denoting the proper class of all ordinal sets (Entry " ^ ref_entry "def_class_of_ordinals" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHOn") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:557" ^ "). 0-ary constant taking no arguments.")),
   "On = {x | Ord(x)}",
   [rel_entry "def_class_of_ordinals", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("bigunion-op.html", gNAryUnion, "\\bigcup", ("Unary Class Union Functional Symbol (" ^ gNAryUnion ^ ", AST Constructor: CpSymbol \"Union\")"), kind_unary_op, sig_unary_op,
   ("Unary union functional symbol " ^ htCode (gNAryUnion ^ "X = {z | " ^ gThereExists ^ "(y:Class)((z" ^ gElementOf ^ "y) " ^ gLogicalAnd ^ " (y" ^ gElementOf ^ "X))}") ^ " (Entry ") ^ ref_entry "def_unary_union" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHUnion of 'Class_EXP") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:570" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (gForAll ^ "(X:Class)(" ^ gNAryUnion ^ "X = {z | " ^ gThereExists ^ "(y:Class)((z " ^ gElementOf ^ " y) " ^ gLogicalAnd ^ " (y " ^ gElementOf ^ " X))})"),
   [rel_entry "def_unary_union", rel_entry "def_binary_union"]),

  ("biginter-op.html", gNAryIntersection, "\\bigcap", ("Unary Class Intersection Functional Symbol (" ^ gNAryIntersection ^ ", AST Constructor: CpSymbol \"Inter\")"), kind_unary_op, sig_unary_op,
   ("Unary intersection functional symbol " ^ htCode (gNAryIntersection ^ "X = {z | " ^ gForAll ^ "(y:Class)((y" ^ gElementOf ^ "X) " ^ gRightwardsArrow ^ " (z" ^ gElementOf ^ "y))}") ^ " (Entry ") ^ ref_entry "def_unary_intersection" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHInter of 'Class_EXP") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:569" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   (gForAll ^ "(X:Class)(" ^ gNAryIntersection ^ "X = {z | " ^ gForAll ^ "(y:Class)((y " ^ gElementOf ^ " X) " ^ gRightwardsArrow ^ " (z " ^ gElementOf ^ " y))})"),
   [rel_entry "def_unary_intersection", ("bigunion-op.html", ("Unary Union " ^ gNAryUnion ^ ""))]),

  ("binunion-op.html", gUnion, "\\cup", ("Binary Class Union Functional Symbol (" ^ gUnion ^ ", AST Constructor: CpSymbol \"BinUnion\")"), kind_binary_op, sig_binary_op,
   ("Binary class union functional symbol " ^ htCode ("A " ^ gUnion ^ " B = {x | (x" ^ gElementOf ^ "A) " ^ gLogicalOr ^ " (x" ^ gElementOf ^ "B)}") ^ " (Entry ") ^ ref_entry "def_binary_union" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHBinUnion of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:568" ^ "). Takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   (gForAll ^ "(A:Class)" ^ gForAll ^ "(B:Class)((A " ^ gUnion ^ " B) = {x | (x " ^ gElementOf ^ " A) " ^ gLogicalOr ^ " (x " ^ gElementOf ^ " B)})"),
   [rel_entry "def_binary_union", ("bininter-op.html", ("Binary Intersection " ^ gIntersection ^ ""))]),

  ("bininter-op.html", gIntersection, "\\cap", ("Binary Class Intersection Functional Symbol (" ^ gIntersection ^ ", AST Constructor: CpSymbol \"BinInter\")"), kind_binary_op, sig_binary_op,
   ("Binary class intersection functional symbol " ^ htCode ("A " ^ gIntersection ^ " B = {x | (x" ^ gElementOf ^ "A) " ^ gLogicalAnd ^ " (x" ^ gElementOf ^ "B)}") ^ " (Entry ") ^ ref_entry "def_binary_intersection" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHBinInter of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:567" ^ "). Takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   (gForAll ^ "(A:Class)" ^ gForAll ^ "(B:Class)((A " ^ gIntersection ^ " B) = {x | (x " ^ gElementOf ^ " A) " ^ gLogicalAnd ^ " (x " ^ gElementOf ^ " B)})"),
   [rel_entry "def_binary_intersection", ("binunion-op.html", ("Binary Union " ^ gUnion ^ ""))]),

  ("dom-op.html", "Dom", "\\mathrm{Dom}", "Domain Functional Symbol (Dom, AST Constructor: CpSymbol \"Dom\")", kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode ("Dom(F) = {x | " ^ gThereExists ^ "(y:Class)((x,y) " ^ gElementOf ^ " F)}") ^ " returning the domain class of relation " ^ htCode "F" ^ " (Entry ") ^ ref_entry "def_big_domain" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHDom of 'Class_EXP") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:560" ^ "). Takes one class argument " ^ htCode ("F : Class") ^ ".")),
   ("Dom(F) = {x | " ^ gThereExists ^ "(y:Class)((x,y) " ^ gElementOf ^ " F)}"),
   [rel_entry "def_big_domain", ("valof-op.html", "Value Operator valOf")]),

  ("valof-op.html", "valOf  /  F(x)", "\\mathrm{valOf}(F, x)", "Class Relation Evaluation Functional Symbol (valOf, AST Constructor: CpSymbol \"ValOf\")", kind_binary_op, sig_binary_op,
   ("Binary functional symbol " ^ htCode ("F(x) = " ^ gNAryUnion ^ "{y | (x,y) " ^ gElementOf ^ " F}") ^ " evaluating a class relation/family " ^ htCode "F" ^ " at argument " ^ htCode "x" ^ " (Entry ") ^ ref_entry "thm_dependent_conditional" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHValOf of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:566" ^ "). Takes two class arguments " ^ htCode ("(F : Class, x : Class)") ^ ".")),
   ("F(x) = " ^ gNAryUnion ^ "{y | (x,y) " ^ gElementOf ^ " F}"),
   [rel_entry "def_value_at_arg", ("dom-op.html", "Domain Dom")]),

  ("image-op.html", "f[A]", "f[A]", "Relational Image Functional Symbol (f[A], AST Constructor: CpSymbol \"Image\")", kind_binary_op, sig_binary_op,
   ("Binary functional symbol " ^ htCode ("f[A] = {y | " ^ gThereExists ^ "(x" ^ gElementOf ^ "A)(y = f(x))}") ^ " returning the image of class " ^ htCode "A" ^ " under " ^ htCode "f" ^ " (Entry ") ^ ref_entry "def_value_at_arg" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHImage of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:563" ^ "). Takes two class arguments " ^ htCode ("(f : Class, A : Class)") ^ ".")),
   ("f[A] = {y | " ^ gThereExists ^ "(x " ^ gElementOf ^ " A)(y = f(x))}"),
   [rel_entry "def_relational_image", ("valof-op.html", "Value Operator valOf")]),

  ("singleton-op.html", "{a}", "\\{a\\}", "Singleton Class Functional Symbol ({a}, AST Constructor: CpSymbol \"Singleton\")", kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode ("{a} = {x | (a set) " ^ gRightwardsArrow ^ " (x = a)}") ^ " (Entry ") ^ ref_entry "def_singleton_set" ^ "). Clicking " ^ htCode "{" ^ " or " ^ htCode "}" ^ " in a 1-element brace expression " ^ htCode "{a}" ^ " navigates to this page.",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHSingleton of 'Class_EXP") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:561" ^ "). Takes one class argument " ^ htCode ("a : Class") ^ ".")),
   ("{a} = {x | (a set) " ^ gRightwardsArrow ^ " (x = a)}"),
   [rel_entry "def_singleton_set", ("singleton-pred.html", "Singleton Predicate singleton"), ("upair-op.html", "Unordered Pair {a,b}")]),

  ("singleton-pred.html", "singleton", "\\mathrm{singleton}", "Singleton Class Predicate (singleton, AST Constructor: TpSymbol \"singleton\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary postfix predicate symbol " ^ htCode ("(s singleton) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(y:Class)((y set) " ^ gLogicalAnd ^ " (s = {y}))") ^ " (Entry ") ^ ref_entry "def_is_singleton" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"singleton\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPSingleton" ^ " in " ^ htCode "02_globvars.ML" ^ "). Printed in postfix notation " ^ htCode ("(s singleton)") ^ " by " ^ htCode "03_printers.ML" ^ ". Takes one class term argument " ^ htCode ("s : Class.Expression") ^ " to form a formula " ^ htCode ("(s singleton) : Fm") ^ ".")),
   (gForAll ^ "(s:Class)((s singleton) " ^ gLongLeftRightArrow ^ " (" ^ gThereExists ^ "(y:Class)((y set) " ^ gLogicalAnd ^ " (s = {y}))))"),
   [rel_entry "def_is_singleton", ("singleton-op.html", "Singleton Operator {a}")]),

  ("upair-op.html", "{a, b}", "\\{a, b\\}", "Unordered Pair Functional Symbol ({a, b}, AST Constructor: CpSymbol \"UPair\")", kind_binary_op, sig_binary_op,
   ("Binary functional symbol " ^ htCode ("{a, b} = {a} " ^ gUnion ^ " {b}") ^ " (Entry ") ^ ref_entry "def_unordered_pair" ^ "). Clicking " ^ htCode "{" ^ " or " ^ htCode "}" ^ " in a 2-element pair expression " ^ htCode ("{a, b}") ^ " navigates to this page.",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHUPair of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:564" ^ "). Takes two class arguments " ^ htCode ("(a : Class, b : Class)") ^ ".")),
   ("{a, b} = {a} " ^ gUnion ^ " {b}"),
   [rel_entry "def_unordered_pair", rel_entry "def_pairful_class"]),

  ("opair-op.html", "(a, b)", "(a, b)", "Ordered Class-Pair Functional Symbol ((A, B), AST Constructors: CpSymbol OPair in 3.76 vs. CpKuratowskiPair in 3.52)", kind_binary_op, sig_binary_op,
   ("Binary ordered pair notation: in Entry " ^ htCode "def_dunaev_ordered_pair" ^ " (3.76, " ^ htCode "CpSymbol OPair" ^ "), denotes the 3-layer marker-tagged Dunaev class pair " ^ htCode ("D_mark(A, B) = M_3(A, 1) " ^ gUnion ^ " M_3(B, 2)") ^ " supporting arbitrary proper classes; in Entry " ^ htCode "def_kuratowski_pair" ^ " (3.52, " ^ htCode "CpKuratowskiPair" ^ "), denotes the classical Kuratowski set pair " ^ htCode ("K(a, b) = {{a, a}, {a, b}}") ^ " (injective only when " ^ htCode ("Set(a) " ^ gLogicalAnd ^ " Set(b)") ^ ")."),
   htP (htStrong ("Distinguishing the Three Ordered-Pair Constructors in Obelisk:")) ^ htUl (htLiOpen ^ htStrongOpen ^ "1. 3-Layer Marker-Tagged Dunaev Class Pair (" ^ htCode "CpSymbol OPair" ^ ", Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ (" " ^ htCode "3.76" ^ ")" ^ htStrongClose ^ ": Defined for arbitrary classes " ^ htCode ("A, B : Class") ^ " using purely unordered set braces (" ^ htCode "CpSymbol Singleton" ^ ", " ^ htCode "CpSymbol UPair" ^ ") via " ^ htCode ("S_3(a) = {{{a}}}") ^ ", " ^ htCode ("M_3(A, n) = {{0, n}} " ^ gUnion ^ " {{S_3(a), n} | a " ^ gElementOf ^ " A}") ^ ", and " ^ htCode ("D_mark(A, B) = M_3(A, 1) " ^ gUnion ^ " M_3(B, 2)") ^ ". Its empty-pair value is nonempty: " ^ htCode ("D_mark(0, 0) = {{0, 1}, {0, 2}} " ^ gNotEqualTo ^ " " ^ gEmptySet) ^ ", and for proper class " ^ htCode "V" ^ " and " ^ htCode gEmptySet ^ ", " ^ htCode ("pr1(D_mark(V, " ^ gEmptySet ^ ")) = V") ^ " and " ^ htCode ("pr2(D_mark(V, " ^ gEmptySet ^ ")) = " ^ gEmptySet) ^ " (Entries ") ^ ref_entry "thm_dunaev_first_projection" ^ ", " ^ ref_entry "thm_dunaev_second_projection" ^ ("). Used as the pair constructor in binary relations, " ^ htCode "Dom" ^ ", " ^ htCode "valOf" ^ ", and " ^ htCode (gGreekCapSigma ^ "/" ^ gGreekCapPi) ^ " models." ^ htLiClose) ^ htLiOpen ^ htStrongOpen ^ "2. Kuratowski Set Pair (" ^ htCode "CpKuratowskiPair" ^ ", Entry " ^ ref_entry "def_kuratowski_pair" ^ (" " ^ htCode "3.52" ^ ")" ^ htStrongClose ^ ": Defined by " ^ htCode ("K(a, b) = {{a, a}, {a, b}}") ^ ". Requires explicit sethood guards " ^ htCode ("Set(a) " ^ gLogicalAnd ^ " Set(b)") ^ " to recover components injectively (collapses on proper classes since " ^ htCode ("{V} = " ^ gEmptySet) ^ "), and satisfies " ^ htCode ("K(0, 0) = {{0}} = {1} " ^ gNotEqualTo ^ " " ^ gEmptySet) ^ "." ^ htLiClose) ^ (htLi (htStrong ("3. Book Recursive Class Pair (" ^ htCode "070_ordered_pair.tex" ^ ", " ^ htCode "P_rec" ^ ")") ^ ": Satisfies " ^ htCode ("P_rec(A, B) = {P_rec(0, a) | a " ^ gElementOf ^ " A} " ^ gUnion ^ " {P_rec(1, b) | b " ^ gElementOf ^ " B}") ^ " with empty-pair value " ^ htCode ("P_rec(0, 0) = " ^ gEmptySet) ^ "."))),
   (gForAll ^ "(A:Class)" ^ gForAll ^ "(B:Class)((A, B) = (mark(A, 1) " ^ gUnion ^ " mark(B, 2)))"),
   [rel_entry "def_dunaev_ordered_pair", rel_entry "def_kuratowski_pair", ("mark-op.html", "List Tagging mark (Entries 3.51 &amp; 3.76)"), ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "thm_dunaev_first_projection" ^ ")")]),

  ("set-valued-pred.html", "set-valued", "\\text{set-valued}", "Set-Valued Relation Predicate (set-valued, AST Constructor: TpSymbol \"set-valued\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary hyphenated postfix predicate symbol " ^ htCode ("(F set-valued) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x:Class)(x " ^ gElementOf ^ " Dom(F) " ^ gEmDash ^ gRightwardsArrow ^ " (F(x) set))") ^ " (Entry ") ^ ref_entry "def_is_set_valued" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"set-valued\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPSetValued" ^ " in " ^ htCode "02_globvars.ML" ^ "). Printed in postfix syntax " ^ htCode ("(F set-valued)") ^ " as a single hyphenated predicate symbol taking one class term " ^ htCode ("F : Class.Expression") ^ " and producing a formula in " ^ htCode "Fm" ^ ".")),
   (gForAll ^ "(F:Class)((F set-valued) " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(x:Class)((x " ^ gElementOf ^ " Dom(F)) " ^ gEmDash ^ gRightwardsArrow ^ " (F(x) set))))"),
   [rel_entry "def_is_set_valued", ("family-pred.html", "Family Predicate family")]),

  ("concentrated-pred.html", "concentrated set values", "\\mathsf{concentrated\\ set\\ values}", "Concentrated Set Values Multi-Word Predicate Symbol (concentrated set values, AST Constructor: TpSymbol \"concentrated set values\")", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", sig_unary_pred,
   ("Single indivisible multi-word unary postfix predicate symbol " ^ htCode ("(F concentrated set values)") ^ " asserting that for every " ^ htCode ("x " ^ gElementOf ^ " Dom(F)") ^ ", if " ^ htCode "F(x)" ^ " is a set then the fiber " ^ htCode ("{y | (x,y)" ^ gElementOf ^ "F}") ^ " is a singleton (Entry ") ^ ref_entry "def_has_concentrated_values" ^ ").",
   (htP (htStrong ("SML AST Constructor &amp; Multi-Word Symbol Architecture:") ^ " " ^ htCode ("HPConcentrated of 'Class_EXP") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:673" ^ "), printed by " ^ htCode "03_printers.ML:2501" ^ " as " ^ htCode ("(F concentrated set values)") ^ ". In formal mathematical logic, a " ^ htStrong ("predicate symbol") ^ " of arity 1 is an atomic syntactic formation operator of syntactic type " ^ htCode ("Class.Expression " ^ gRightwardsArrow ^ " Fm") ^ "; even though its surface notation contains whitespace between three English words, " ^ htCode ("concentrated set values") ^ " is " ^ htStrong ("one single unary predicate symbol") ^ " (NOT three separate symbols, and the word " ^ htCode "set" ^ " inside it is part of this predicate symbol's name, not the standalone sethood predicate " ^ htCode "TpSet" ^ ").")),
   (gForAll ^ "(F:Class)((F concentrated set values) " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(x:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) set)) " ^ gEmDash ^ gRightwardsArrow ^ " ({y | (x,y) " ^ gElementOf ^ " F} singleton))))"),
   [rel_entry "def_has_concentrated_values", rel_entry "def_family", ("flat-pred.html", "Flat Proper Values Predicate flat proper values"), ("family-pred.html", "Family Predicate family")]),

  ("flat-pred.html", "flat proper values", "\\mathsf{flat\\ proper\\ values}", "Flat Proper Values Multi-Word Predicate Symbol (flat proper values, AST Constructor: TpSymbol \"flat proper values\")", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", sig_unary_pred,
   "Single indivisible multi-word unary postfix predicate symbol " ^ htCode ("(F flat proper values)") ^ " asserting that proper-class fibers of " ^ htCode "F" ^ " are stored directly via their elements (Entry " ^ ref_entry "def_flat_values" ^ ").",
   (htP (htStrong ("SML AST Constructor &amp; Multi-Word Symbol Architecture:") ^ " " ^ htCode ("HP (TpSymbol (\"flat proper values\", true, [F]))") ^ ", built by " ^ htCode "HPFlat" ^ " in " ^ htCode "02_globvars.ML" ^ " and printed after its argument as " ^ htCode ("(F flat proper values)") ^ ". Just like " ^ htCode ("concentrated set values") ^ ", the three-word phrase " ^ htCode ("flat proper values") ^ " is " ^ htStrong ("one single unary postfix predicate symbol") ^ " of syntactic signature " ^ htCode ("Class.Expression " ^ gRightwardsArrow ^ " Fm") ^ " (and semantic signature " ^ htCode ("Class " ^ gRightwardsArrow ^ " Bool") ^ "), not three separate tokens (the word " ^ htCode "proper" ^ " inside it is part of this single symbol's name, not a separate invocation of " ^ htCode ("TpSymbol \"proper\"") ^ ").")),
   (gForAll ^ "(F:Class)((F flat proper values) " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(x:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) proper)) " ^ gEmDash ^ gRightwardsArrow ^ " (" ^ gForAll ^ "(y:Class)(((x,y) " ^ gElementOf ^ " F) " ^ gLongLeftRightArrow ^ " (y " ^ gElementOf ^ " F(x)))))))"),
   [rel_entry "def_flat_values", rel_entry "def_family", ("concentrated-pred.html", "Concentrated Set Values Predicate concentrated set values"), ("family-pred.html", "Family Predicate family")]),

  ("family-pred.html", "family", "\\mathrm{family}", "Set-and-Class-Valued Family Predicate (family, AST Constructor: TpSymbol \"family\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary postfix predicate symbol " ^ htCode ("(F family) " ^ gLongLeftRightArrow ^ " ((F concentrated set values) " ^ gLogicalAnd ^ " (F flat proper values))") ^ " (Entry ") ^ ref_entry "def_family" ^ "), defining a unified set-and-class-valued family in terms of the two multi-word unary postfix predicate symbols " ^ htCode ("concentrated set values") ^ " (" ^ htCode ("TpSymbol \"concentrated set values\"") ^ ") and " ^ htCode ("flat proper values") ^ " (" ^ htCode ("TpSymbol \"flat proper values\"") ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPFamily of 'Class_EXP") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:674" ^ "), printed in postfix notation " ^ htCode ("(F family)") ^ ". Takes one class term argument " ^ htCode ("F : Class.Expression") ^ " to construct the formula " ^ htCode ("(F family) : Fm") ^ ".")),
   (gForAll ^ "(F:Class)((F family) " ^ gLongLeftRightArrow ^ " ((F concentrated set values) " ^ gLogicalAnd ^ " (F flat proper values)))"),
   [rel_entry "def_family", ("class-func-pred.html", "Class-Function Predicate class-function")]),

  ("class-func-pred.html", "class-function", "\\text{class-function}", "Class-Function Predicate (class-function, AST Constructor: TpSymbol \"class-function\")", kind_unary_postfix_pred, sig_unary_pred,
   ("Unary hyphenated postfix predicate symbol " ^ htCode ("(F class-function) " ^ gLongLeftRightArrow ^ " ((F family) " ^ gLogicalAnd ^ " (F set-valued))") ^ " (Entry ") ^ ref_entry "def_class_function" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPClassFunc of 'Class_EXP") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:676" ^ "), printed in postfix syntax " ^ htCode ("(F class-function)") ^ ". Takes one class term argument " ^ htCode ("F : Class.Expression") ^ " to construct a formula in " ^ htCode "Fm" ^ ".")),
   (gForAll ^ "(F:Class)((F class-function) " ^ gLongLeftRightArrow ^ " ((F family) " ^ gLogicalAnd ^ " (F set-valued)))"),
   [rel_entry "def_class_function", ("func-pred.html", "Set-Sized Function Predicate function")]),

  ("injective-pred.html", "injective", "\\mathrm{injective}", "Injective Class-Function Predicate (injective, AST Constructor: TpSymbol \"injective\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate asserting that " ^ htCode "F" ^ " is a class-function that is one-to-one on " ^ htCode "Dom(F)" ^ " (Entry " ^ ref_entry "def_injective_class_function" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"injective\", true, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPInjective" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("F : Class") ^ ".")),
   (gForAll ^ "(F:Class)((F injective) " ^ gLongLeftRightArrow ^ " ((F class-function) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(x:Class)" ^ gForAll ^ "(y:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " ((y " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) = F(y)))) " ^ gEmDash ^ gRightwardsArrow ^ " (x = y))))"),
   [rel_entry "def_injective_class_function", ("class-func-pred.html", "Class-Function class-function"), ("card-leq-pred.html", ("Cardinality Order " ^ sLessEq ^ ""))]),

  ("func-pred.html", "function", "\\mathrm{function}", "Set-Sized Function Predicate (function, AST Constructor: TpSymbol \"function\")", kind_unary_pred, sig_unary_pred,
   ("Unary postfix predicate symbol " ^ htCode ("(f function) " ^ gLongLeftRightArrow ^ " ((f class-function) " ^ gLogicalAnd ^ " (f set))") ^ " (Entry ") ^ ref_entry "def_set_function" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPFunc of 'Class_EXP") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:678" ^ "), printed in postfix notation " ^ htCode ("(f function)") ^ ".")),
   (gForAll ^ "(f:Class)((f function) " ^ gLongLeftRightArrow ^ " ((f class-function) " ^ gLogicalAnd ^ " (f set)))"),
   [rel_entry "def_set_function", ("class-func-pred.html", "Class-Function class-function")]),

  ("semi-singleton-pred.html", "semi-singleton", "\\text{semi-singleton}", "Semi-Singleton Class Predicate (semi-singleton, Entry " ^ ref_entry "def_semi_singleton" ^ ")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate asserting that class " ^ htCode "X" ^ " has at most one element: " ^ htCode (gForAll ^ "(u" ^ gElementOf ^ "X)" ^ gForAll ^ "(v" ^ gElementOf ^ "X)(u=v)") ^ " (Entry ") ^ ref_entry "def_semi_singleton" ^ ").",
   htP (htStrong ("SML AST Constructor:") ^ " Defined unary class predicate in Entry " ^ ref_entry "def_semi_singleton" ^ " (" ^ htCode "SemiSingleton_def_entry" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ "."),
   (gForAll ^ "(s:Class)((s semi-singleton) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(u:Class)" ^ gForAll ^ "(v:Class)(((u " ^ gElementOf ^ " s) " ^ gLogicalAnd ^ " (v " ^ gElementOf ^ " s)) " ^ gEmDash ^ gRightwardsArrow ^ " (u = v)))"),
   [rel_entry "def_semi_singleton", ("sss-pred.html", "Semi-Singleton Subclass sss (Entry " ^ ref_entry "def_semi_singleton_subclass" ^ ")")]),

  ("sss-pred.html", "sss", "\\mathrm{sss}", "Semi-Singleton Subclass Relation (sss, Entry " ^ ref_entry "def_semi_singleton_subclass" ^ ")", kind_binary_rel, sig_binary_rel,
   "Binary relation " ^ htCode ("s sss t") ^ " used to uniformly encode both set-valued and proper-class-valued fibers in lambda families (Entry " ^ ref_entry "def_semi_singleton_subclass" ^ ").",
   htP (htStrong ("SML AST Constructor:") ^ " Defined binary class predicate in Entry " ^ ref_entry "def_semi_singleton_subclass" ^ " (" ^ htCode "Sss_def_entry" ^ "). Takes two class arguments " ^ htCode ("(s : Class, t : Class)") ^ "."),
   ("(s sss A) " ^ gLongLeftRightArrow ^ " ((s semi-singleton) " ^ gLogicalAnd ^ " (s " ^ gSubsetOfOrEqualTo ^ " A))"),
   [rel_entry "def_semi_singleton_subclass", rel_entry "thm_family_evaluation"]),

  ("card-leq-pred.html", sLessEq, "\\preccurlyeq", ("Cardinality Injection Order Predicate (" ^ sLessEq ^ ", AST Constructor: TpSymbol \"LessEq\")"), kind_binary_rel, sig_binary_rel,
   ("Binary cardinality preorder " ^ htCode ("A " ^ sLessEq ^ " B") ^ " asserting existence of an injective class-function from " ^ htCode "A" ^ " into " ^ htCode "B" ^ " (Entry ") ^ ref_entry "thm_pi_predicate_model" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPLessEq of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:681" ^ "). Takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   (gForAll ^ "(A:Class)" ^ gForAll ^ "(B:Class)((A " ^ sLessEq ^ " B) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(f:Class)((f injective) " ^ gLogicalAnd ^ " ((A " ^ gSubsetOfOrEqualTo ^ " Dom(f)) " ^ gLogicalAnd ^ " (f[A] " ^ gSubsetOfOrEqualTo ^ " B))))"),
   [rel_entry "def_card_less_eq", ("card-lt-pred.html", ("Strict Cardinality Order " ^ gPrecedes ^ "")), ("card-op.html", "Cardinality Operator |C|")]),

  ("card-lt-pred.html", gPrecedes, "\\prec", ("Strict Cardinality Order Predicate (" ^ gPrecedes ^ ", AST Constructor: TpSymbol \"Less\")"), kind_binary_rel, sig_binary_rel,
   ("Binary strict cardinality relation " ^ htCode ("(A " ^ gPrecedes ^ " B) " ^ gLongLeftRightArrow ^ " " ^ gNotSign ^ "(B " ^ sLessEq ^ " A)") ^ " (Entry ") ^ ref_entry "def_card_less" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPLess of ('Class_EXP * 'Class_EXP)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:680" ^ "). Takes two class arguments " ^ htCode ("(A : Class, B : Class)") ^ ".")),
   ("(A " ^ gPrecedes ^ " B) " ^ gLongLeftRightArrow ^ " " ^ gNotSign ^ "(B " ^ sLessEq ^ " A)"),
   [rel_entry "def_card_less", ("card-leq-pred.html", ("Cardinality Order " ^ sLessEq ^ ""))]),

  ("card-op.html", "|C|", "|C|", "Cardinality Functional Symbol (|C|, AST Constructor: CpSymbol \"Cardinality\")", kind_unary_op, sig_unary_op,
   ("Unary functional symbol " ^ htCode ("|C| = " ^ gNAryIntersection ^ "{w | (w" ^ gElementOf ^ "On) " ^ gLogicalAnd ^ " (C " ^ sLessEq ^ " w)}") ^ " mapping a class " ^ htCode "C" ^ " to its initial ordinal cardinal (Entry ") ^ ref_entry "def_cardinality" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHCard of 'Class_EXP") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:571" ^ "). Takes one class argument " ^ htCode ("C : Class") ^ ". Vertical bars " ^ htCode "|C|" ^ " outside comprehension braces resolve to this functional symbol.")),
   ("|C| = " ^ gNAryIntersection ^ "{w | (w " ^ gElementOf ^ " On) " ^ gLogicalAnd ^ " (C " ^ sLessEq ^ " w)}"),
   [rel_entry "def_cardinality", ("card-pred.html", "Cardinal Predicate Card")]),

  ("card-pred.html", "Card", "\\mathrm{Card}", "Cardinal Class Predicate (Card, AST Constructor: TpSymbol \"Card\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Card(K) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(C:Class)(|C| = K)") ^ " asserting that " ^ htCode "K" ^ " is the cardinality of some class (Entry ") ^ ref_entry "thm_omega_in_ordinals" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Card\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPCard" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("K : Class") ^ ".")),
   ("Card(K) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(C:Class)(|C| = K)"),
   [rel_entry "def_is_cardinal", ("card-op.html", "Cardinality Operator |C|")]),

  ("hereditary-pred.html", "Hereditary", "\\mathrm{Hereditary}", "Hereditary Class Predicate (Hereditary, AST Constructor: TpSymbol \"Hereditary\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Hereditary(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)((" ^ gMathScriptCapP ^ "(x) " ^ gIntersection ^ " " ^ gMathScriptCapV ^ ") " ^ gSubsetOfOrEqualTo ^ " U)") ^ " asserting closure under subsets (Entry ") ^ ref_entry "def_hereditary_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Hereditary\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPHereditary" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   ("Hereditary(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)((" ^ gMathScriptCapP ^ "(x) " ^ gIntersection ^ " " ^ gMathScriptCapV ^ ") " ^ gSubsetOfOrEqualTo ^ " U)"),
   [rel_entry "def_hereditary_class", ("universe-pred.html", "Universe Predicate universe")]),

  ("powerful-pred.html", "Powerful", "\\mathrm{Powerful}", "Power-Closed Class Predicate (Powerful, AST Constructor: TpSymbol \"Powerful\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Powerful(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)(" ^ gMathScriptCapP ^ "(x) " ^ gElementOf ^ " U)") ^ " asserting closure under power sets (Entry ") ^ ref_entry "def_powerful_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Powerful\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPPowerful" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   ("Powerful(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)(" ^ gMathScriptCapP ^ "(x) " ^ gElementOf ^ " U)"),
   [rel_entry "def_powerful_class", ("universe-pred.html", "Universe Predicate universe")]),

  ("pairful-pred.html", "Pairful", "\\mathrm{Pairful}", "Pair-Closed Class Predicate (Pairful, AST Constructor: TpSymbol \"Pairful\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Pairful(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)" ^ gForAll ^ "(y" ^ gElementOf ^ "U)({x,y} " ^ gElementOf ^ " U)") ^ " asserting closure under unordered pairs (Entry ") ^ ref_entry "def_pairful_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Pairful\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPPairful" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   ("Pairful(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)" ^ gForAll ^ "(y" ^ gElementOf ^ "U)({x,y} " ^ gElementOf ^ " U)"),
   [rel_entry "def_pairful_class", ("universe-pred.html", "Universe Predicate universe")]),

  ("tight-pred.html", "Tight", "\\mathrm{Tight}", "Tight Class Predicate (Tight, AST Constructor: TpSymbol \"Tight\")", kind_unary_pred, sig_unary_pred,
   "Unary predicate " ^ htCode "Tight(U)" ^ ": a subclass of " ^ htCode "U" ^ " is smaller than " ^ htCode "U" ^ " exactly when it is an element of " ^ htCode "U" ^ " (Entry " ^ ref_entry "def_tight_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Tight\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPTight" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("U : Class") ^ ".")),
   (gForAll ^ "(U:Class)(Tight(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(B:Class)((B " ^ gSubsetOfOrEqualTo ^ " U) " ^ gEmDash ^ gRightwardsArrow ^ " ((B " ^ sLess ^ " U) " ^ gLongLeftRightArrow ^ " (B " ^ gElementOf ^ " U))))"),
   [rel_entry "def_tight_class", ("universe-pred.html", "Universe Predicate universe")]),

  ("universe-pred.html", "universe", "\\mathrm{universe}", "Grothendieck-Tarski Universe Predicate (universe, AST Constructor: TpSymbol \"universe\")", kind_unary_pred, sig_unary_pred,
   ("Unary postfix predicate symbol " ^ htCode ("(U universe) " ^ gLongLeftRightArrow ^ " (Tr(U) " ^ gLogicalAnd ^ " Hereditary(U) " ^ gLogicalAnd ^ " Powerful(U) " ^ gLogicalAnd ^ " Pairful(U) " ^ gLogicalAnd ^ " Tight(U))") ^ " (Entries ") ^ ref_entry "def_grothendieck_universe" ^ ", " ^ ref_entry "axm_tarski_universes" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HPUniverse of 'Class_EXP") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:663" ^ "), printed in postfix notation " ^ htCode ("(U universe)") ^ ".")),
   (gForAll ^ "(U:Class)((U universe) " ^ gLongLeftRightArrow ^ " (Tr(U) " ^ gLogicalAnd ^ " (Hereditary(U) " ^ gLogicalAnd ^ " (Powerful(U) " ^ gLogicalAnd ^ " (Pairful(U) " ^ gLogicalAnd ^ " Tight(U))))))"),
   [rel_entry "def_grothendieck_universe", rel_entry "axm_tarski_universes"]),

  ("mark-op.html", "mark", "\\mathrm{mark}", "Dunaev Class-List Tagging Functional Symbol (mark, Entries " ^ ref_entry "def_class_lists" ^ " &amp; " ^ ref_entry "def_dunaev_ordered_pair" ^ ")", kind_binary_op, sig_binary_op,
   "Binary tagging operator tagging elements of an arbitrary class " ^ htCode "A" ^ " with index " ^ htCode "n" ^ " so proper classes can be paired: in canonical 3-layer unordered-set form (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ (" " ^ htCode "3.76" ^ "), " ^ htCode ("M_3(A, n) = {{0, n}} " ^ gUnion ^ " {{{{{a}}}, n} | a " ^ gElementOf ^ " A}") ^ "; in schematic 2-layer list form (Entry ") ^ ref_entry "def_class_lists" ^ (" " ^ htCode "3.51" ^ "), " ^ htCode ("mark(A, n) = {{0, n}} " ^ gUnion ^ " {({{{a}}, n}:Class) | a " ^ gElementOf ^ " A}") ^ "."),
   htP (htStrong ("Canonical 3-Layer Unordered-Set Payload (" ^ htCode "3.76" ^ ") vs. Schematic List Overview (" ^ htCode "3.51" ^ "):")) ^ htUl (htLiOpen ^ htStrongOpen ^ "Canonical 3-Layer Unordered Payload (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ (" " ^ htCode "3.76" ^ ")" ^ htStrongClose ^ ": Uses only unordered set braces " ^ htCode ("S_3(a) = {{{a}}}") ^ " and " ^ htCode ("M_3(A, n) = {{0, n}} " ^ gUnion ^ " {{S_3(a), n} | a " ^ gElementOf ^ " A}") ^ " so that the 3-layer singleton " ^ htCode "S_3(a)" ^ " (rank " ^ gGreaterThanOrEqualTo ^ " 3) never collides with " ^ htCode ("0 = " ^ gEmptySet) ^ " or tags " ^ htCode ("1 = {0}") ^ ", " ^ htCode ("2 = {1}") ^ "." ^ htLiClose) ^ htLi (htStrong ("Schematic List Entry (Entry " ^ ref_entry "def_class_lists" ^ " " ^ htCode "3.51" ^ ")") ^ ": Introduces " ^ htCode "mark" ^ ", " ^ htCode "pr1" ^ ", and " ^ htCode "pr2" ^ " for finite lists of proper classes before " ^ htCode "3.76" ^ "&ndash;" ^ htCode "3.78" ^ " expand the primitive unordered-set encoding verified by the kernel.")),
   (gForAll ^ "(A:Class)" ^ gForAll ^ "(n:Class)(mark(A, n) = ({{0, n}} " ^ gUnion ^ " {{{{{a}}}, n} | a " ^ gElementOf ^ " A}))"),
   [rel_entry "def_class_lists", rel_entry "def_dunaev_ordered_pair", ("opair-op.html", "Ordered Pair (A,B) (CpSymbol OPair vs. CpKuratowskiPair)"), ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "thm_dunaev_first_projection" ^ ")")]),

  ("pr1-op.html", "pr1", "\\mathrm{pr}_1", "First Projection of a Dunaev Pair (pr1, Entry " ^ ref_entry "def_first_projection" ^ ")", kind_unary_op, sig_unary_op,
   ("Defined unary operator " ^ htCode ("pr1(L) = {a | {{{{a}}}, {" ^ gEmptySet ^ "}} " ^ gElementOf ^ " L}") ^ " (Entry ") ^ ref_entry "def_first_projection" ^ "). On a Dunaev pair it returns the first component: " ^ htCode "pr1((A, B)) = A" ^ " (" ^ ref_entry "thm_projections_of_pair" ^ ", from " ^ ref_entry "thm_dunaev_first_projection" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_pr1_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ ". Holds for arbitrary classes, including proper-class and empty components."),
   (gForAll ^ "(L:Class)(pr1(L) = {a | {{{{a}}}, {" ^ gEmptySet ^ "}} " ^ gElementOf ^ " L})"),
   [rel_entry "def_first_projection", rel_entry "thm_projections_of_pair", rel_entry "thm_dunaev_first_projection", rel_entry "def_dunaev_ordered_pair", ("pr2-op.html", "Second Projection pr2")]),

  ("pr2-op.html", "pr2", "\\mathrm{pr}_2", "Second Projection of a Dunaev Pair (pr2, Entry " ^ ref_entry "def_second_projection" ^ ")", kind_unary_op, sig_unary_op,
   ("Defined unary operator " ^ htCode ("pr2(L) = {b | {{{{b}}}, {" ^ gEmptySet ^ ", {" ^ gEmptySet ^ "}}} " ^ gElementOf ^ " L}") ^ " (Entry ") ^ ref_entry "def_second_projection" ^ "). On a Dunaev pair it returns the second component: " ^ htCode "pr2((A, B)) = B" ^ " (" ^ ref_entry "thm_projections_of_pair" ^ ", from " ^ ref_entry "thm_dunaev_second_projection" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_pr2_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ ". Holds for arbitrary classes, including proper-class and empty components."),
   (gForAll ^ "(L:Class)(pr2(L) = {b | {{{{b}}}, {" ^ gEmptySet ^ ", {" ^ gEmptySet ^ "}}} " ^ gElementOf ^ " L})"),
   [rel_entry "def_second_projection", rel_entry "thm_projections_of_pair", rel_entry "thm_dunaev_second_projection", rel_entry "def_dunaev_ordered_pair", ("pr1-op.html", "First Projection pr1")]),

   ("nat-model-pred.html", "NatModel", "\\mathsf{NatModel}", "Set-Theoretic Natural Number Model Predicate (NatModel, AST Constructor: TpSymbol (\"NatModel\", false, ...))", kind_unary_pred, sig_unary_pred,
    ("Unary predicate " ^ htCode ("NatModel(M) " ^ gLongLeftRightArrow ^ " ((" ^ gEmptySet ^ gElementOf ^ "M) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(n:Class)((n" ^ gElementOf ^ "M)" ^ gRightwardsArrow ^ "((n" ^ gUnion ^ "{n})" ^ gElementOf ^ "M)))") ^ " characterizing a set-theoretic model of natural numbers (Entry ") ^ ref_entry "def_natural_number_models" ^ ").",
    htPOpen ^ htStrongOpen ^ "Formal Conservative Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("NatModel(M) " ^ gLongLeftRightArrow ^ " ((" ^ gEmptySet ^ gElementOf ^ "M) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(n:Class)((n" ^ gElementOf ^ "M)" ^ gRightwardsArrow ^ "((n" ^ gUnion ^ "{n})" ^ gElementOf ^ "M)))") ^ ". Registered via " ^ htCode "KernelDefinitions" ^ "." ^ htPClose),
    ("NatModel(M) " ^ gLongLeftRightArrow ^ " ((" ^ gEmptySet ^ " " ^ gElementOf ^ " M) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(n:Class)((n " ^ gElementOf ^ " M) " ^ gRightwardsArrow ^ " ((n " ^ gUnion ^ " {n}) " ^ gElementOf ^ " M)))"),
    [rel_entry "def_natural_number_models", ("ind-pred.html", "Inductive Predicate Ind"), ("omega-const.html", ("Smallest Inductive Ordinal " ^ gGreekSmallOmega ^ ""))]),

  ("ind-pred.html", "Ind", "\\mathrm{Ind}", "Successor-Inductive Class Predicate (Ind, AST Constructor: TpSymbol \"Ind\")", kind_unary_pred, sig_unary_pred,
   ("Unary predicate " ^ htCode ("Ind(X) " ^ gLongLeftRightArrow ^ " ((" ^ gEmptySet ^ gElementOf ^ "X) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(a:Class)((a" ^ gElementOf ^ "X)" ^ gRightwardsArrow ^ "((a" ^ gUnion ^ "{a})" ^ gElementOf ^ "X)))") ^ " expressing the narrowest Peano successor-inductive property (Entry ") ^ ref_entry "def_inductive_class" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpSymbol (\"Ind\", false, [U]))") ^ ", the generic defined-predicate head of " ^ htCode "Truth_p" ^ " (built by " ^ htCode "HPInd" ^ " in " ^ htCode "02_globvars.ML" ^ "). Takes one class argument " ^ htCode ("X : Class") ^ ".")),
   ("Ind(X) " ^ gLongLeftRightArrow ^ " ((" ^ gEmptySet ^ " " ^ gElementOf ^ " X) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(a:Class)((a " ^ gElementOf ^ " X) " ^ gRightwardsArrow ^ " ((a " ^ gUnion ^ " {a}) " ^ gElementOf ^ " X)))"),
   [rel_entry "def_inductive_class", ("omega-const.html", ("Smallest Inductive Ordinal " ^ gGreekSmallOmega ^ ""))]),

  ("omega-const.html", gGreekSmallOmega, "\\omega", ("Smallest Successor-Inductive Ordinal Constant (" ^ gGreekSmallOmega ^ ", AST Constructor: CpSymbol \"Omega\")"), kind_constant, sig_constant,
   ("0-ary class constant " ^ htCode gGreekSmallOmega ^ " defined as the intersection of all successor-inductive classes " ^ htCode "Q" ^ " (Entry ") ^ ref_entry "def_inductive_class" ^ ("), making " ^ htCode gGreekSmallOmega ^ " both the smallest successor-inductive ordinal and the " ^ htCode gSubsetOfOrEqualTo ^ "-minimal successor-inductive class."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("CHOmega") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:558" ^ "). 0-ary constant taking no arguments.")),
   (gForAll ^ "(x:Class)((x " ^ gElementOf ^ " " ^ gGreekSmallOmega ^ ") " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(Q:Class)(Ind(Q) " ^ gRightwardsArrow ^ " (x " ^ gElementOf ^ " Q)))"),
   [rel_entry "def_omega", rel_entry "axm_omega_is_set", ("ind-pred.html", "Inductive Predicate Ind")]),

  ("class-if-then-else.html", ("IF " ^ gMathBoldSmallPsi ^ " THEN A ELSE B FI"), "\\mathrm{IF}\\;\\psi\\;\\mathrm{THEN}\\;A\\;\\mathrm{ELSE}\\;B\\;\\mathrm{FI}", "Class Conditional Functional Symbol (IF..THEN..ELSE..FI, AST Constructor: EIf)", "Functional Symbol (3-ary Mixfix Class Operator)", ("Bool/Fm " ^ gMultiplicationSign ^ " Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Class"),
   ("3-ary mixfix class conditional " ^ htCode ("IF " ^ gMathBoldSmallPsi ^ " THEN A ELSE B FI") ^ " defined by class comprehension (Entry ") ^ ref_entry "def_class_conditional" ^ "). Clicking any of " ^ htCode "IF" ^ ", " ^ htCode "THEN" ^ ", " ^ htCode "ELSE" ^ ", or " ^ htCode "FI" ^ " navigates to this single symbol page.",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("EIf of (Truth_Expre sion * 'a_expre sion * 'a_expre sion)") ^ " in " ^ htCode ("'a expression") ^ " (" ^ htCode "typetheory.ML:562" ^ "). Takes 3 arguments: condition " ^ htCode (gMathBoldSmallPsi ^ " : Fm/Bool") ^ ", true-branch " ^ htCode ("A : Class") ^ ", and false-branch " ^ htCode ("B : Class") ^ ".")),
   (gMathLeftWhiteSquareBracket ^ "IF " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " THEN A ELSE B FI" ^ gMathRightWhiteSquareBracket ^ " = {" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ " | (" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " " ^ gLogicalAnd ^ " (" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ gElementOf ^ "A)) " ^ gLogicalOr ^ " ((" ^ gNotSign ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLogicalAnd ^ " (" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ gElementOf ^ "B))}"),
   [rel_entry "def_class_conditional", ("simple-if.html", "Polymorphic Conditional simple_if (Entry " ^ ref_entry "thm_simple_conditional" ^ ")"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry " ^ ref_entry "thm_dependent_conditional" ^ ")")]),

  ("simple-if.html", "simple_if", "\\mathrm{simple\\_if}", "Polymorphic Non-Dependent Conditional Functional Symbol (simple_if, AST Constructor: EIf)", "Functional Symbol (Polymorphic Conditional Operator)", ("(T : Type) " ^ gMultiplicationSign ^ " Bool " ^ gMultiplicationSign ^ " T " ^ gMultiplicationSign ^ " T " ^ gRightwardsArrow ^ " T"),
   ("Polymorphic non-dependent conditional " ^ htCode ("simple_if(T" ^ gLatinSubscriptSmallE ^ ", b, t" ^ gSubscriptOne ^ ", t" ^ gSubscriptTwo ^ ")") ^ " returning " ^ htCode ("t" ^ gSubscriptOne) ^ " when " ^ htCode ("b = " ^ gDownTack) ^ " and " ^ htCode ("t" ^ gSubscriptTwo) ^ " when " ^ htCode ("b = " ^ gUpTack) ^ " (Entry ") ^ ref_entry "thm_simple_conditional" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("EIf of (UCol * 'Truth_EXP * 'a * 'a)") ^ " in " ^ htCode "typetheory.ML:806" ^ ". Takes target type " ^ htCode ("T" ^ gLatinSubscriptSmallE ^ " : Type") ^ ", boolean condition " ^ htCode ("b : Bool") ^ ", and branches " ^ htCode ("t" ^ gSubscriptOne ^ ", t" ^ gSubscriptTwo ^ " : T" ^ gLatinSubscriptSmallE) ^ ".")),
   ("(simple_if(T" ^ gLatinSubscriptSmallE ^ ", " ^ gDownTack ^ ", t" ^ gSubscriptOne ^ ", t" ^ gSubscriptTwo ^ ") = t" ^ gSubscriptOne ^ ") " ^ gLogicalAnd ^ " (simple_if(T" ^ gLatinSubscriptSmallE ^ ", " ^ gUpTack ^ ", t" ^ gSubscriptOne ^ ", t" ^ gSubscriptTwo ^ ") = t" ^ gSubscriptTwo ^ ")"),
   [rel_entry "thm_simple_conditional", ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry " ^ ref_entry "thm_dependent_conditional" ^ ")")]),

  ("let-binder.html",
   "let x = t in e",
   "\\mathsf{let}\\;x = t\\;\\mathsf{in}\\;e",
   "Explicit Let-Binder let x = t in e (MKTD1 ELet, MKTD2 Let)",
   "Binder (Explicit Let)",
   ("(x : Variable) " ^ gMultiplicationSign ^ " (t : Class.Expression) " ^ gMultiplicationSign ^ " (e : B.Expression) " ^ gRightwardsArrow ^ " B.Expression"),
   (htCode ("let x = t in e") ^ " is a node of the syntax (" ^ htCode "ELet" ^ ", every sort) that binds " ^ htCode "x" ^ " to the value of " ^ htCode "t" ^ " in " ^ htCode "e" ^ "; " ^ htCode "x" ^ " is bound in " ^ htCode "e" ^ " and not in " ^ htCode "t" ^ ". The kernel rule " ^ htCode "ZetaAx" ^ " removes it: " ^ htCode ("(let x = t in " ^ gMathBoldSmallPhi ^ ") " ^ gLeftRightArrow ^ " " ^ gThereExists ^ "(x:Class)((x = t) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallPhi ^ ")") ^ " when " ^ htCode "x" ^ " is not free in " ^ htCode "t" ^ " (class version " ^ htCode "ZetaClassAx" ^ ")."),
   (htP ("Let binds a value, substitution changes the syntax. On object-level formulas they agree: " ^ htCode ("(let x = t in " ^ gMathBoldSmallPhi ^ ") " ^ gLeftRightArrow ^ " " ^ gMathBoldSmallPhi ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket) ^ " (derived theorem " ^ htCode "LetSubst.let_iff_subst" ^ "). In MKTD2 the constructor " ^ htCode "Let" ^ " (" ^ htCode "dependent_syntax.ML" ^ ") reduces by &zeta; to " ^ htCode "e[t/x]" ^ ". The keywords " ^ htCode "let" ^ " and " ^ htCode "in" ^ " are parts of this one symbol.")),
   ("let x = " ^ gEmptySet ^ " in {x}"),
   [("where-let.html", ("Implicit Let " ^ gMathBoldSmallPhi ^ " where x = t")),
    ("explicit-substitution.html", ("Explicit Substitution " ^ gMathBoldSmallAlpha ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket)),
    ("binders.html", "Binders")]),
  ("fst-op.html", "fst", "\\mathrm{fst}", "Dependent Pair First Projection Functional Symbol (fst, Entry " ^ ref_entry "thm_sigma_model" ^ ")", "Functional Symbol (Unary Projection Operator)", (gGreekCapSigma ^ "(x:A), B(x) " ^ gRightwardsArrow ^ " A"),
   ("First projection functional symbol " ^ htCode "fst(p)" ^ " for dependent pairs in " ^ htCode (gGreekCapSigma ^ "(x:A), B(x)") ^ "."),
   (htPOpen ^ htStrong ("SML AST Constructor:") ^ " Projection on dependent sum " ^ htCode gGreekCapSigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ") and Dunaev class-pair " ^ htCode "pr1" ^ " (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ ")." ^ htPClose,
   "fst((a, b)) = a",
   [("sigma-binder.html", ("Dependent Sum " ^ gGreekCapSigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ")"), ("pr1-op.html", "Class-Pair First Projection pr1 (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ ")")]),

  ("snd-op.html", "snd", "\\mathrm{snd}", "Dependent Pair Second Projection Functional Symbol (snd, Entry " ^ ref_entry "thm_sigma_model" ^ ")", "Functional Symbol (Unary Projection Operator)", ("p : " ^ gGreekCapSigma ^ "(x:A), B(x) " ^ gRightwardsArrow ^ " B(fst(p))"),
   ("Second projection functional symbol " ^ htCode "snd(p)" ^ " for dependent pairs in " ^ htCode (gGreekCapSigma ^ "(x:A), B(x)") ^ "."),
   (htPOpen ^ htStrong ("SML AST Constructor:") ^ " Projection on dependent sum " ^ htCode gGreekCapSigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ") and Dunaev class-pair " ^ htCode "pr2" ^ " (Entry " ^ ref_entry "thm_dunaev_first_projection" ^ ")." ^ htPClose,
   "snd((a, b)) = b",
   [("sigma-binder.html", ("Dependent Sum " ^ gGreekCapSigma ^ " (Entry ") ^ ref_entry "thm_sigma_model" ^ ")"), ("pr2-op.html", "Class-Pair Second Projection pr2 (Entry " ^ ref_entry "thm_dunaev_first_projection" ^ ")")]),

  ("turnstile-derivability.html", gRightTack, "\\vdash", ("Formal Derivability Turnstile Predicate Symbol (" ^ gRightTack ^ ", AST Constructor: TpHolds)"), "Predicate Symbol (Ternary Metatheoretic Derivability Judgment)", ("Stmt.Expression " ^ gRightwardsArrow ^ " Fm   (Holds of a quoted statement, TpHolds)"),
   ("Ternary metatheoretic derivability predicate " ^ htCode ("(" ^ gMathSansSerifItalicCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")") ^ " asserting that syntactic formula " ^ htCode (gMathBoldSmallPhi ^ " : Fm") ^ " is formally derivable in object theory " ^ htCode (gMathSansSerifItalicCapW ^ " : Theory") ^ " from hypothesis context " ^ htCode (gGreekCapGamma ^ " : Ctx") ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:682" ^ "). Takes 3 arguments: theory " ^ htCode (gMathSansSerifItalicCapW ^ " : Theory") ^ ", context " ^ htCode (gGreekCapGamma ^ " : Ctx") ^ ", and formula " ^ htCode (gMathBoldSmallPhi ^ " : Fm") ^ ".")),
   ("(" ^ gMathSansSerifItalicCapF ^ ", [] " ^ gRightTack ^ " " ^ gMathBoldSmallPsi ^ ") " ^ gRightwardsArrow ^ " " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "axm_meta_instantiation", rel_entry "axm_meta_generalisation", rel_entry "axm_meta_conecessitation"]),

  ("fv-op.html", "FV", "\\mathrm{FV}", "Type-Qualified Free-Variables Metatheoretic Operator (Fm.FV, Ctx.FV, ClassTerm.FV, AST Constructor: CpFV / CpCtxFV)", "Functional Symbol (Metatheoretic Hygiene Operator)", ("A.Expression " ^ gRightwardsArrow ^ " Class"),
   ("Type-qualified metatheoretic operator " ^ htCode ("Fm.FV(" ^ gMathBoldSmallPsi ^ ")") ^ ", " ^ htCode ("Ctx.FV(" ^ gGreekCapGamma ^ ")") ^ ", " ^ htCode "ClassTerm.FV(k)" ^ " returning the class of encoded variable names occurring free in a syntactic expression (note: the binary predicate " ^ htCode ("Fm.IFV(v, " ^ gMathBoldSmallPsi ^ ")") ^ " / " ^ htCode ("Ctx.IFV(v, " ^ gGreekCapGamma ^ ")") ^ " is preferred over " ^ htCode ("x " ^ gElementOf ^ " Fm.FV(" ^ gMathBoldSmallPsi ^ ")") ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HC (CpFV of 'Large_Obj_Term_EXPRESSION)") ^ " and " ^ htCode ("HC (CpCtxFV of 'Ctx_EXPRESSION)") ^ " in " ^ htCode "Class_p" ^ " (" ^ htCode "typetheory.ML:599-600" ^ "). Operates strictly on syntactic expressions (metalevel 1 side conditions), never on semantic " ^ htCode "Class" ^ " or " ^ htCode "Bool" ^ ".")),
   ("Fm.FV(" ^ gMathBoldSmallPsi ^ ") , Ctx.FV(" ^ gGreekCapGamma ^ ") , ClassTerm.FV(k)"),
   [rel_entry "def_class_conditional", rel_entry "axm_meta_generalisation", ("ifv-pred.html", "Binary Free-Variable Predicate IFV (Fm.IFV / Ctx.IFV)"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ifv-pred.html", "IFV", "\\mathrm{IFV}", "Binary Free-Variable Occurrence Predicate (Fm.IFV, Ctx.IFV, ClassTerm.IFV, AST Constructor: TpIFV / TpCtxIFV)", kind_side_condition, ("Variable " ^ gMultiplicationSign ^ " A.Expression " ^ gRightwardsArrow ^ " Fm (= Bool.Expression; evaluates to Bool)"),
   ("Metalevel-1 type-qualified binary syntactic hygiene predicate " ^ htCode ("Fm.IFV(v, " ^ gMathBoldSmallPsi ^ ")") ^ ", " ^ htCode ("Ctx.IFV(v, " ^ gGreekCapGamma ^ ")") ^ ", " ^ htCode ("ClassTerm.IFV(v, k)") ^ " taking two arguments and asserting that variable " ^ htCode "v" ^ " occurs free in the formula " ^ htCode gMathBoldSmallPsi ^ ", context " ^ htCode gGreekCapGamma ^ ", or class term " ^ htCode "k" ^ " (used instead of " ^ htCode ("x " ^ gElementOf ^ " Fm.FV(" ^ gMathBoldSmallPsi ^ ")") ^ ")."),
   (htP (htStrong ("SML AST Constructor:") ^ " Stage 1a: " ^ htCode ("TpIFV of ('Variable_EXPRESSION * 'TERM)") ^ " and " ^ htCode ("TpCtxIFV of ('Variable_EXPRESSION * 'VALUE)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:806-811" ^ "); Stage 1b: " ^ htCode "HPIFV" ^ " / " ^ htCode "HPCtxIFV" ^ "; Stage 1c: " ^ htCode "FIFV" ^ " / " ^ htCode ("FCtxIFV : Variable.Expression * Large.Term.Expression ==&gt; Fm") ^ " (" ^ htCode "02_globvars.ML:371-372" ^ ").")),
   ("(" ^ gNotSign ^ "Fm.IFV(v, " ^ gMathBoldSmallPsi ^ ")) , (" ^ gNotSign ^ "Ctx.IFV(v, " ^ gGreekCapGamma ^ "))"),
   [rel_entry "def_class_conditional", rel_entry "axm_meta_generalisation", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ffi-pred.html", "FFI", "\\mathrm{FFI}", "Type-Qualified Free-For-Instantiation Hygiene Predicate (Fm.FFI, ClassTerm.FFI, AST Constructor: TpFFI)", kind_side_condition, ("X.Expression " ^ gMultiplicationSign ^ " Variable " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm (= Bool.Expression; evaluates to Bool)"),
   ("Metalevel-1 type-qualified syntactic hygiene predicate " ^ htCode ("Fm.FFI((t:X.Expression), x, " ^ gMathBoldSmallPhi ^ ")") ^ " (qualified by " ^ htCode "Fm." ^ " when its 3rd surface argument is a formula, or " ^ htCode "ClassTerm.FFI" ^ " when its 3rd surface argument is a class term) asserting that no free variable of term expression " ^ htCode "t" ^ " becomes captured when substituted for free occurrences of variable " ^ htCode "x" ^ " in " ^ htCode gMathBoldSmallPhi ^ "."),
   (htP (htStrong ("SML AST Constructor &amp; Argument Order:") ^ " Stage 1a: " ^ htCode ("TpFFI of ('TERM * 'TERM * 'Variable_EXPRESSION)") ^ " in " ^ htCode "Truth_p" ^ " (" ^ htCode "typetheory.ML:798" ^ "); Stage 1b: " ^ htCode ("HPFFI = HP o TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Truth.Expre") ^ "; Stage 1c: " ^ htCode ("FFFI = Fm_id o EInject o HPFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Fm") ^ " (" ^ htCode "02_globvars.ML:278,370" ^ "), together with the surface-order wrapper " ^ htCode ("FFFI_Term_Variable_Term_Truth_Expression (t, x, " ^ gMathBoldSmallPhi ^ ") = FFFI (" ^ gMathBoldSmallPhi ^ ", t, x)") ^ " (" ^ htCode "02_globvars.ML:414" ^ "). In the underlying constructor " ^ htCode ("TpFFI (" ^ gMathBoldSmallPhi ^ ", t, x)") ^ ", the 3 tuple slots are " ^ htCode ("(where_in = " ^ gMathBoldSmallPhi ^ ", with_what = t, instead_of = x)") ^ ", which the printer " ^ htCode "dStr" ^ " (" ^ htCode "03_printers.ML:2606" ^ ") projects to the 3-argument surface display " ^ htCode ("Fm.FFI((t:X.Expression), x, " ^ gMathBoldSmallPhi ^ ")") ^ ".")),
   ("Fm.FFI((t:X.Expression), x, " ^ gMathBoldSmallPhi ^ ")"),
   [rel_entry "rul_forall_instantiation", rel_entry "rul_exists_instantiation", rel_entry "axm_meta_class_comprehension", ("ifv-pred.html", "Binary Free-Variable Predicate IFV")]),

  ("nfv-pred.html", "NFV", "\\mathrm{NFV}", "Non-Free-Variable Hygiene Predicate (NFV, AST Constructor: NFV)", kind_side_condition, ("Type " ^ gMultiplicationSign ^ " Variable " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm (= Bool.Expression; evaluates to Bool)"),
   ("Metalevel-1 syntactic hygiene predicate " ^ htCode ("NFV(X, x, (" ^ gMathBoldSmallBeta ^ ":Fm))") ^ " asserting that variable " ^ htCode "x" ^ " of sort " ^ htCode "X" ^ " does not occur free in formula " ^ htCode (gMathBoldSmallBeta ^ " : Fm") ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("HP (TpNFV ...)") ^ " in " ^ htCode "typetheory.ML" ^ ". Used as the +1 meta-theory side condition in quantifier abstraction rules (FI/FA/EI/EA).")),
   ("NFV(X, x, (" ^ gMathBoldSmallBeta ^ ":Fm))"),
   [rel_entry "rul_forall_abstraction", rel_entry "rul_exists_abstraction", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("fresh-pred.html", "Fresh", "\\mathrm{Fresh}", "Variable Freshness Hygiene Predicate (Fresh)", kind_side_condition, ("Variable " ^ gMultiplicationSign ^ " A.Expression " ^ gRightwardsArrow ^ " Bool"),
   "Metalevel-1 syntactic hygiene predicate asserting that a variable name does not occur in a given syntactic expression or context.",
   (htP (htStrong "Semantics:" ^ " Ensures absence of variable collisions when introducing fresh binder variables in metatheoretic rules.")),
   ("Fresh(v, " ^ gMathBoldSmallPhi ^ ")"),
   [("fv-op.html", "Free Variables Operator FV"), ("nfv-pred.html", "Non-Free-Variable Guard NFV")]),

  ("variable-sort.html", "Variable", "\\mathsf{Variable}", "Syntactic Variable Identifier Sort (Variable, Constructor: UVariable)", "Metatheoretic AST Sorts", "Syntactic Sort (Variable Identifiers)",
   ("The syntactic sort " ^ htCode "Variable" ^ " of variable identifiers in the kernel AST. Distinct from " ^ htCode "Class" ^ " (semantic collections) and " ^ htCode "Class.Expression" ^ " (syntactic class terms)."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("OpConstructor UVariable") ^ " (" ^ htCode "TVariable" ^ ") in " ^ htCode "typetheory.ML" ^ ". A metavariable " ^ htCode ("v : Variable") ^ " is a " ^ htStrong ("variable-name variable") ^ " (or variable variable), whereas " ^ htCode ("x : Class") ^ " is a " ^ htStrong ("class variable") ^ ".")),
   "(x : Variable)",
   [("name-sort.html", "Syntactic Name Sort Name"), ("expression-sort.html", "Syntactic Expression Functor .Expression"), ("variables.html", "Alphabet Variables Reference")]),

  ("expression-sort.html", "Expression", "\\mathsf{Expression}", "Syntactic AST Expression Sort Constructor (.Expression)", "Metatheoretic AST Sorts", ("Sort Constructor (A " ^ gRightwardsArrow ^ " A.Expression)"),
   ("Postfix sort constructor " ^ htCode "A.Expression" ^ " mapping any semantic sort " ^ htCode "A" ^ " (such as " ^ htCode "Class" ^ ", " ^ htCode "Bool" ^ ", " ^ htCode "Ctx" ^ ") to the syntactic sort of its AST expressions (e.g., " ^ htCode "Class.Expression" ^ ", " ^ htCode ("Bool.Expression = Fm") ^ ")."),
   (htP (htStrong ("SML AST Representation:") ^ " Enforces the off-by-one metalevel invariant between semantic values (" ^ htCode "A" ^ ") and checkable syntactic AST expressions (" ^ htCode "A.Expression" ^ ").")),
   "(t : X.Expression)",
   [("variable-sort.html", "Variable Sort Variable"), ("fm-sort.html", "Formula Sort Fm (= Bool.Expression)"), ("quotation.html", ("Quotation Brackets " ^ gSingleLeftPointingAngleQuotationMark ^ "..." ^ gSingleRightPointingAngleQuotationMark))]),

  ("name-sort.html", "Name", "\\mathsf{Name}", "Syntactic Variable-Name Sort (Name)", "Metatheoretic AST Sorts", "Syntactic Sort (Raw Variable Names)",
   ("The underlying syntactic sort " ^ htCode "Name" ^ " of variable name tokens lifted into " ^ htCode "Variable" ^ " via " ^ htCode "IVariable_t" ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "TName" ^ " / " ^ htCode "IName_Expre" ^ " in " ^ htCode "typetheory.ML" ^ ". Used in judgments such as " ^ htCode ("(x : Name)") ^ " in " ^ htCode "rul_class_comprehension" ^ ".")),
   ("[(x : Name), (" ^ gMathBoldSmallPhi ^ " : Fm)]"),
   [rel_entry "rul_class_comprehension", ("variable-sort.html", "Variable Sort Variable")]),

  ("bool-sort.html", "Bool", "\\mathsf{Bool}", "Semantic Truth-Value Type (Bool, Constructor: UTruth)", "Conglomerate Types &amp; Sorts", "Semantic Type (2-Element Truth-Value Conglomerate)",
   ("The semantic truth-value type " ^ htCode "Bool" ^ " inhabited by truth values (" ^ htCode gDownTack ^ ", " ^ htCode gUpTack ^ "), distinct from the syntactic formula sort " ^ htCode ("Fm = Bool.Expression") ^ "."),
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("OpConstructor UTruth") ^ " (" ^ htCode "TTruth" ^ ") in " ^ htCode "typetheory.ML" ^ ". Because " ^ htCode "Bool" ^ " is a semantic type, it cannot contain free or bound variables; Greek formula metavariables always have sort " ^ htCode ("Fm = Bool.Expression") ^ ".")),
   (gForAll ^ "(b : Bool)((b = " ^ gDownTack ^ ") " ^ gLogicalOr ^ " (b = " ^ gUpTack ^ "))"),
   [rel_entry "thm_simple_conditional", rel_entry "thm_dependent_conditional", ("fm-sort.html", "Syntactic Formula Sort Fm")]),

  ("prop-sort.html", "Prop", "\\mathsf{Prop}", "Propositions-as-Types Universe (Prop, MKTD2-system)", "Conglomerate Types &amp; Sorts", "Type Universe (MKTD2-system Propositions-as-Types)",
   ("The propositions-as-types universe " ^ htCode "Prop" ^ " in MKTD2-system, where each proposition " ^ htCode ("A : Prop") ^ " is a type whose inhabitants are proof terms " ^ htCode ("p : A") ^ "."),
   (htP (htStrong "Semantics:" ^ " In MKTD2-system (" ^ htCode "nbg_compiler.ML" ^ "), logical connectives and quantifiers construct dependent types in " ^ htCode "Prop" ^ ".")),
   (gGreekCapPi ^ "(A : Prop), A " ^ gRightwardsArrow ^ " A"),
   [("bool-sort.html", "Semantic Truth-Value Type Bool"), ("fm-sort.html", "Syntactic Formula Sort Fm"), ("prf-sort.html", "Proof Sort Prf")]),

  ("lcewip-sort.html", "Term", "\\mathsf{Term}", "Polymorphic Term Sort (Term / Term.Expression, formerly LCEWIP)", "Metatheoretic AST Sorts", "Polymorphic Term Sort (Constructors: UTerm / TTerm_Expression / OpWoInPr)",
   ("Polymorphic metatheoretic term sort " ^ htCode "Term" ^ " (and its stored syntactic expression sort " ^ htCode "Term.Expression" ^ ", formerly placeholder " ^ htCode "LCEWIP" ^ ") for general large term expressions in " ^ htCode "newchecker.ML" ^ " (such as " ^ htCode "[t@Term.Expression]" ^ " in quantifier instantiation schemas)."),
   (htP (htStrong ("SML AST Representation:") ^ " Represented by " ^ htCode "UTerm" ^ " (" ^ htCode ("TTerm = hugf UTerm") ^ ", " ^ htCode ("TTerm_Expression = addexpr TTerm") ^ ") and " ^ htCode "Large.Term.Expression" ^ " in " ^ htCode "typetheory.ML" ^ " and " ^ htCode "03_printers.ML" ^ ".")),
   "Term.Expression",
   [("expression-sort.html", "Parameterized Expression Sort .Expression"), ("type-sort.html", "Conglomerate Type Sort Type"), ("class-type.html", "Default Type Class")]),

  ("empty-list-const.html", "[]", "[\\,]", "Empty Hypothesis Context ([])", "Metatheoretic &amp; Structural Constant", "Ctx",
   ("Denotes the empty hypothesis context " ^ htCode ("[] : Ctx") ^ " in sequent judgments " ^ htCode ("(" ^ gMathSansSerifItalicCapW ^ ", [] " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")") ^ " . It is never a class: the empty Dunaev class list is written " ^ htCode "nil" ^ " (= " ^ gEmptySet ^ ", Entry ") ^ ref_entry "def_class_lists" ^ ").",
   (htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode ("XCtx []") ^ " in " ^ htCode "Ctx_p" ^ " (" ^ htCode "typetheory.ML" ^ ").")),
   ("(" ^ gMathSansSerifItalicCapF ^ ", [] " ^ gRightTack ^ " " ^ gMathBoldSmallPsi ^ ") " ^ gRightwardsArrow ^ " " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "def_class_lists", ("ctx-sort.html", "Context Sort Ctx")]),

  ("comma-delim.html", ",", ",", "Tuple, Argument, Context &amp; Quantifier Separator Comma (,)", "Structural Delimiter", "Syntactic Separator Token",
   ("Separates arguments in functional/predicate applications " ^ htCode ("FFI(t, x, " ^ gMathBoldSmallPhi ^ ")") ^ ", components in Dunaev ordered pairs " ^ htCode ("(A, B)") ^ ", and sequent components " ^ htCode ("(" ^ gMathSansSerifItalicCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")") ^ "."),
   (htP (htStrong ("Role in Kernel Syntax:") ^ " Structural separator token in tuples, pairs, lists, and multi-argument operators.")),
   "(A, B) = [A, B]",
   [rel_entry "def_dunaev_ordered_pair", ("opair-op.html", "Dunaev Ordered Pair (A, B)"), ("parentheses.html", "Grouping Parentheses ( )")]),

  ("dot-delim.html", ".", ".", "Binder Scope &amp; Sort Projection Dot (.)", "Structural Delimiter", "Binder Body Separator / Sort Qualification Dot",
   ("Separates the bound variable from the body in descriptor/lambda binders (" ^ htCode (gGreekSmallIota ^ "x. " ^ gMathBoldSmallPhi) ^ ", " ^ htCode (gGreekSmallEpsilon ^ "x. " ^ gMathBoldSmallPhi) ^ ", " ^ htCode (gGreekSmallLamda ^ "x. t") ^ ") and qualifies syntactic expression sorts (" ^ htCode "Class.Expression" ^ ", " ^ htCode "Fm.Expression" ^ ")."),
   (htP (htStrong ("Role in Kernel Syntax:") ^ " Used both as a binder matrix delimiter and as the sort-projection dot in " ^ htCode "A.Expression" ^ ".")),
   ("(" ^ gGreekSmallLamda ^ "x. t)(x) = t"),
   [("iota-binder.html", ("Definite Description " ^ gGreekSmallIota)), ("eps-binder.html", ("Hilbert Choice " ^ gGreekSmallEpsilon)), ("expression-sort.html", "Expression Sort .Expression")]),

  ("subst-slash.html", "/", "/", "Syntactic Substitution Slash (/)", "Structural Delimiter (Substitution Notation)", "(Term / Variable) Substitution Separator",
   ("Separates the replacement term from the target variable in substitution notation " ^ htCode (gMathBoldSmallPhi ^ "[t/x]") ^ "."),
   (htP (htStrong ("Role in Kernel Syntax:") ^ " Appears in schematic substitution notation " ^ htCode "[t/x]" ^ " alongside explicit " ^ htCode ("let x = t in " ^ gMathBoldSmallPhi) ^ " bindings.")),
   (gMathBoldSmallPhi ^ "[t/x]"),
   [("let-binder.html", "Explicit Substitution let..in"), ("ffi-pred.html", "Free-For-Instantiation Guard FFI")]),

  ("model-const.html", "Model", "\\mathsf{Model}", "Inner Set Model Constant (Model)", "Metatheory Notation (book; not a symbol of the MKTD1 or MKTD2 language)", "Class",
   "Constant denoting a set model of the base theory constructed in metatheoretic consistency and reflection theorems.",
   (htP (htStrong "Semantics:" ^ " Used in metatheoretic reflection and consistency entries.")),
   "Model",
   [rel_entry "rul_soundness_of_full_theory", ("theory-sort.html", "Theory Sort Theory")]),

  ("numeral-0.html", "0", "0", ("Von Neumann Ordinal Numeral Zero (0 = " ^ gEmptySet ^ ")"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal zero " ^ htCode ("0 = " ^ gEmptySet) ^ ", base element of " ^ htCode gGreekSmallOmega ^ " and initial index in Dunaev class-list marking (Entry ") ^ ref_entry "def_natural_number_models" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("0 = " ^ gEmptySet) ^ "." ^ htPClose),
   ("0 = " ^ gEmptySet),
   [rel_entry "def_natural_number_models", ("emptyset-const.html", ("Empty Set " ^ gEmptySet)), ("numeral-1.html", "Ordinal Numeral 1")]),

  ("numeral-1.html", "1", "1", ("Von Neumann Ordinal Numeral One (1 = 0 " ^ gUnion ^ " {0})"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal one " ^ htCode ("1 = 0 " ^ gUnion ^ " {0} = {" ^ gEmptySet ^ "}") ^ ", used as the first-component tag index in Dunaev ordered pairs " ^ htCode "pr1" ^ " (Entries ") ^ ref_entry "def_natural_number_models" ^ ", " ^ ref_entry "def_dunaev_ordered_pair" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("1 = 0 " ^ gUnion ^ " {0}") ^ "." ^ htPClose),
   ("1 = 0 " ^ gUnion ^ " {0}"),
   [rel_entry "def_natural_number_models", rel_entry "def_dunaev_ordered_pair", ("numeral-0.html", "Ordinal Numeral 0"), ("numeral-2.html", "Ordinal Numeral 2")]),

  ("numeral-2.html", "2", "2", ("Von Neumann Ordinal Numeral Two (2 = 1 " ^ gUnion ^ " {1})"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal two " ^ htCode ("2 = 1 " ^ gUnion ^ " {1} = {0, 1}") ^ ", used as the second-component tag index in Dunaev ordered pairs " ^ htCode "pr2" ^ " (Entries ") ^ ref_entry "def_natural_number_models" ^ ", " ^ ref_entry "def_dunaev_ordered_pair" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("2 = 1 " ^ gUnion ^ " {1}") ^ "." ^ htPClose),
   ("2 = 1 " ^ gUnion ^ " {1}"),
   [rel_entry "def_natural_number_models", rel_entry "def_dunaev_ordered_pair", ("numeral-1.html", "Ordinal Numeral 1"), ("numeral-3.html", "Ordinal Numeral 3")]),

  ("numeral-3.html", "3", "3", ("Von Neumann Ordinal Numeral Three (3 = 2 " ^ gUnion ^ " {2})"), kind_ordinal_numeral, "Class",
   ("The von Neumann ordinal three " ^ htCode ("3 = 2 " ^ gUnion ^ " {2} = {0, 1, 2}") ^ " (Entry ") ^ ref_entry "def_natural_number_models" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " " ^ htCode ("3 = 2 " ^ gUnion ^ " {2}") ^ "." ^ htPClose),
   ("3 = 2 " ^ gUnion ^ " {2}"),
   [rel_entry "def_natural_number_models", ("numeral-2.html", "Ordinal Numeral 2"), ("omega-const.html", ("Smallest Inductive Ordinal " ^ gGreekSmallOmega))]),

  ("theory-tau.html", gMathSansSerifItalicCapT, "\\mathcal{T}", ("Recursively Enumerable Base Object Theory Constant (" ^ gMathSansSerifItalicCapT ^ ", Tau)"), "Metatheoretic Theory Constant", "Theory",
   ("Constant " ^ htCode (gMathSansSerifItalicCapT ^ " : Theory") ^ " denoting the recursively enumerable base object theory, subtheory of the non-r.e. theory of the intended model " ^ htCode gMathSansSerifItalicCapF ^ "."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "Tau" ^ " in " ^ htCode "Theory_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Governed by Entry " ^ ref_entry "stm_base_subtheory_of_full" ^ "."),
   ("(" ^ gMathSansSerifItalicCapT ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ") " ^ gRightwardsArrow ^ " (" ^ gMathSansSerifItalicCapF ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")"),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "stm_base_subtheory_of_full", ("theory-fau.html", ("Full Theory " ^ gMathSansSerifItalicCapF)), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-fau.html", gMathSansSerifItalicCapF, "\\mathcal{F}", ("Theory of the Intended Model, Constant (" ^ gMathSansSerifItalicCapF ^ ", Fau)"), "Metatheoretic Theory Constant", "Theory",
   ("Constant " ^ htCode (gMathSansSerifItalicCapF ^ " : Theory") ^ " denoting the non-r.e. theory of the intended model satisfying reflection " ^ htCode ("(" ^ gMathSansSerifItalicCapF ^ ", [] " ^ gRightTack ^ " " ^ gMathBoldSmallPsi ^ ") " ^ gRightwardsArrow ^ " " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket) ^ "."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "Fau" ^ " in " ^ htCode "Theory_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Governed by Entry " ^ ref_entry "rul_soundness_of_full_theory" ^ "."),
   ("(" ^ gMathSansSerifItalicCapF ^ ", [] " ^ gRightTack ^ " " ^ gMathBoldSmallPsi ^ ") " ^ gRightwardsArrow ^ " " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket),
   [rel_entry "rul_soundness_of_full_theory", rel_entry "axm_meta_conecessitation", ("theory-tau.html", ("Base Theory " ^ gMathSansSerifItalicCapT)), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-eau.html", gMathSansSerifItalicCapE, "\\mathcal{E}", ("Unspecified Elementary Metatheory Constant (" ^ gMathSansSerifItalicCapE ^ ", Eau)"), "Metatheoretic Theory Constant", "Theory",
   ("Constant " ^ htCode (gMathSansSerifItalicCapE ^ " : Theory") ^ " denoting the unspecified elementary metatheory ranging over " ^ htCode ("{I" ^ gGreekCapSigma ^ gSubscriptOne ^ ", PA, " ^ gMathSansSerifItalicCapT ^ ", NBG, MK}") ^ " in L" ^ gLatinSmallOWithDiaeresis ^ "b's theorem and G" ^ gLatinSmallOWithDiaeresis ^ "del's Second Incompleteness Theorem."),
   htP (htStrong ("SML AST Constructor:") ^ " " ^ htCode "Eau" ^ " in " ^ htCode "Theory_p" ^ " (" ^ htCode "typetheory.ML" ^ "). Governed by Entries " ^ ref_entry "thm_loeb" ^ " and " ^ ref_entry "thm_second_incompleteness" ^ "."),
   (gMathSansSerifItalicCapE ^ " " ^ gElementOf ^ " {I" ^ gGreekCapSigma ^ gSubscriptOne ^ ", PA, " ^ gMathSansSerifItalicCapT ^ ", NBG, MK}"),
   [rel_entry "thm_loeb", rel_entry "thm_second_incompleteness", ("theory-tau.html", ("Base Theory " ^ gMathSansSerifItalicCapT)), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-wau.html", gMathSansSerifItalicCapW, "\\mathcal{W}", ("Schematic Formal Theory Variable (" ^ gMathSansSerifItalicCapW ^ ", Wau)"), "Metatheoretic Theory Variable", "Theory",
   ("Schematic variable " ^ htCode (gMathSansSerifItalicCapW ^ " : Theory") ^ " ranging over formal theories in metatheoretic inference rules and sequent judgments " ^ htCode ("(" ^ gMathSansSerifItalicCapW ^ ", G " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")") ^ "."),
   (htP (htStrong ("SML AST Representation:") ^ " Theory metavariable " ^ htCode ("vW : Theory.Expression") ^ " in " ^ htCode "foundations.ML" ^ ".")),
   (gForAll ^ "(" ^ gMathSansSerifItalicCapW ^ " : Theory)" ^ gForAll ^ "(G : Ctx.Expression)" ^ gForAll ^ "(" ^ gMathBoldSmallPhi ^ " : Fm)((" ^ gMathSansSerifItalicCapW ^ ", G " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ") " ^ gEmDash ^ gRightwardsArrow ^ " (" ^ gMathSansSerifItalicCapW ^ ", G " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ "))"),
   [rel_entry "axm_meta_instantiation", rel_entry "axm_meta_generalisation", ("theory-sort.html", "Theory Sort Theory")]),

  ("ordered-pair.html", "opairK(a, b)", "\\mathrm{opairK}(a, b)", "Kuratowski Set-Level Ordered Pair Functional Symbol (opairK, Entry " ^ ref_entry "def_kuratowski_pair" ^ ")", kind_binary_op, sig_binary_op,
   "Binary functional symbol " ^ htCode ("opairK(a, b) = {{a, a}, {a, b}}") ^ " defining the classical Kuratowski set-level ordered pair (Entry " ^ ref_entry "def_kuratowski_pair" ^ " " ^ htCode "3.52" ^ "), contrasted with the 3-layer marker-tagged Dunaev class pair " ^ htCode ("(A, B)") ^ " (Entry " ^ ref_entry "def_dunaev_ordered_pair" ^ " " ^ htCode "3.76" ^ ").",
   (htPOpen ^ htStrong ("SML AST Constructor &amp; Syntactic Type:") ^ " Binary functional symbol of syntactic formation signature " ^ htCode ("Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression") ^ " (and semantic interpretation type " ^ htCode ("Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Class") ^ ") defined in Entry ") ^ ref_entry "def_kuratowski_pair" ^ (" (" ^ htCode ("3.52 def_kuratowski_pair") ^ "). While " ^ htCode ("opairK(a, b) = {{a, a}, {a, b}}") ^ " is injective when " ^ htCode ("(a set) " ^ gLogicalAnd ^ " (b set)") ^ ", it collapses on proper classes (since " ^ htCode ("{V} = " ^ gEmptySet) ^ "); therefore Obelisk uses the 3-layer marker-tagged Dunaev ordered pair " ^ htCode ("(A, B)") ^ " (" ^ htAA [htAttr "href" "opair-op.html", htAttr "class" "sym-link"] (htCode "symbols/opair-op.html") ^ ", Entry ") ^ ref_entry "def_dunaev_ordered_pair" ^ ") for general class pairs and relations." ^ htPClose,
   (gForAll ^ "(a:Class)" ^ gForAll ^ "(b:Class)(opairK(a, b) = {{a, a}, {a, b}})"),
   [rel_entry "def_kuratowski_pair", rel_entry "def_dunaev_ordered_pair", ("opair-op.html", "Dunaev Ordered Class-Pair (A, B)"), ("upair-op.html", "Unordered Pair {a, b}")]),

  ("definitional-eq.html", gIdenticalTo, "\\equiv", ("Definitional / Syntactic Identity Symbol (" ^ gIdenticalTo ^ ")"), "Metatheory Notation (book; not a symbol of the MKTD1 or MKTD2 language)", "Syntactic / Definitional Equivalence",
   ("Denotes definitional identity or syntactic abbreviation " ^ htCode ("M " ^ gIdenticalTo ^ " N") ^ ", distinct from MKTD1 extensional equality " ^ htCode ("X = Y") ^ " (" ^ htAA [htAttr "href" "eq-pred.html", htAttr "class" "sym-link"] (htCode "symbols/eq-pred.html") ^ ")."),
   (htP (htStrong "Semantics:" ^ " Asserts that two expressions are definitionally or syntactically identical.")),
   ("Fm " ^ gIdenticalTo ^ " Bool.Expression"),
   [("eq-pred.html", "Extensional Equality ="), ("iff-conn.html", ("Logical Equivalence " ^ gLongLeftRightArrow ^ " (TpIff)"))]),

  ("limit-ord-pred.html", "LimitOrd", "\\mathrm{LimitOrd}", "Nonzero Limit Ordinal Predicate Symbol (LimitOrd)", kind_unary_pred, sig_unary_pred,
   ("Asserts that class " ^ htCode "A" ^ " is a nonzero limit ordinal: " ^ htCode ("Ord(A) " ^ gLogicalAnd ^ " (" ^ gEmptySet ^ " " ^ gElementOf ^ " A) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(B:Class)((B " ^ gElementOf ^ " A) " ^ gEmDash ^ gRightwardsArrow ^ " ((B " ^ gUnion ^ " {B}) " ^ gElementOf ^ " A))") ^ " (Entry ") ^ ref_entry "def_limit_ordinal" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_limit_ordinal" ^ "):") ^ " Certified via " ^ htCode "def_limit_ord_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("LimitOrd(A) " ^ gLongLeftRightArrow ^ " (Ord(A) " ^ gLogicalAnd ^ " ((" ^ gEmptySet ^ " " ^ gElementOf ^ " A) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(B:Class)((B " ^ gElementOf ^ " A) " ^ gEmDash ^ gRightwardsArrow ^ " ((B " ^ gUnion ^ " {B}) " ^ gElementOf ^ " A))))"),
   [rel_entry "def_limit_ordinal", rel_entry "thm_universe_inter_on_is_limit_ordinal", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("indexed-union-closed-pred.html", "IndexedUnionClosed", "\\mathrm{IndexedUnionClosed}", "Indexed-Union Closure Predicate Symbol (IndexedUnionClosed)", kind_unary_pred, sig_unary_pred,
   "Asserts that class " ^ htCode "U" ^ " is closed under unions of families indexed by elements of " ^ htCode "U" ^ " (Entry " ^ ref_entry "def_indexed_union_closed" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_indexed_union_closed" ^ "):") ^ " Certified via " ^ htCode "def_indexed_union_closed_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("IndexedUnionClosed(U) " ^ gRightwardsArrow ^ " " ^ gForAll ^ "(x:Class)((x " ^ gElementOf ^ " U) " ^ gRightwardsArrow ^ " (" ^ gNAryUnion ^ "(x) " ^ gElementOf ^ " U))"),
   [rel_entry "def_indexed_union_closed", rel_entry "thm_universe_union_closed_from_indexed_union", ("universe-pred.html", "Universe Predicate universe")]),

  ("v-stage-laws-pred.html", "VStageLaws", "\\mathrm{VStageLaws}", "Von Neumann Cumulative Hierarchy Stage Laws Predicate (VStageLaws)", kind_unary_pred, sig_unary_pred,
   ("Characterizes class graphs " ^ htCode "V" ^ " satisfying the base, successor, and limit recursion equations of the von Neumann cumulative hierarchy " ^ htCode ("V_" ^ gGreekSmallAlpha) ^ " (Entry ") ^ ref_entry "def_von_neumann_stage_laws" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_von_neumann_stage_laws" ^ "):") ^ " Certified via " ^ htCode "def_v_stage_laws_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("VStageLaws(V) " ^ gRightwardsArrow ^ " (V(" ^ gEmptySet ^ ") = " ^ gEmptySet ^ ")"),
   [rel_entry "def_von_neumann_stage_laws", rel_entry "def_von_neumann_stage_graph", ("v-stage-graph-const.html", "Canonical Hierarchy Graph VStageGraph")]),

  ("v-stage-graph-const.html", "VStageGraph", "\\mathrm{VStageGraph}", "Canonical Von Neumann Cumulative Hierarchy Graph Constant (VStageGraph)", kind_constant, sig_constant,
   ("Canonical class graph of the von Neumann cumulative hierarchy " ^ htCode ("V_" ^ gGreekSmallAlpha) ^ ", defined as " ^ htCode ("{z : Class | forall (V : Class), ((V class-function) " ^ gLogicalAnd ^ " VStageLaws(V)) --> z in V}") ^ " (Entry ") ^ ref_entry "def_von_neumann_stage_graph" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_von_neumann_stage_graph" ^ "):") ^ " Certified via " ^ htCode "def_v_stage_graph_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("VStageGraph = " ^ "{z : Class | forall (V : Class), ((V class-function) " ^ gLogicalAnd ^ " VStageLaws(V)) --> z in V}"),
   [rel_entry "def_von_neumann_stage_graph", rel_entry "thm_universe_eq_von_neumann_stage_inter_on", ("v-stage-laws-pred.html", "Stage Laws VStageLaws")]),

  ("set-rank-laws-pred.html", "SetRankLaws", "\\mathrm{SetRankLaws}", "Mirimanoff-Von Neumann Set Rank Laws Predicate (SetRankLaws)", kind_binary_rel, sig_binary_rel,
   "Characterizes the Mirimanoff-von Neumann set rank operator graph " ^ htCode "R" ^ " relative to cumulative hierarchy graph " ^ htCode "V" ^ " (Entry " ^ ref_entry "def_set_rank_laws" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_set_rank_laws" ^ "):") ^ " Certified via " ^ htCode "def_rank_laws_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   "SetRankLaws(R, V)",
   [rel_entry "def_set_rank_laws", rel_entry "def_set_rank_graph", ("set-rank-graph-const.html", "Canonical Rank Graph SetRankGraph")]),

  ("set-rank-graph-const.html", "SetRankGraph", "\\mathrm{SetRankGraph}", "Canonical Mirimanoff-Von Neumann Set Rank Graph Constant (SetRankGraph)", kind_constant, sig_constant,
   ("Canonical class graph of the Mirimanoff-von Neumann set rank operator, defined as " ^ htCode ("{z : Class | forall (R : Class), ((R class-function) " ^ gLogicalAnd ^ " SetRankLaws(R, VStageGraph)) --> z in R}") ^ " (Entry ") ^ ref_entry "def_set_rank_graph" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_set_rank_graph" ^ "):") ^ " Certified via " ^ htCode "def_rank_graph_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ "."),
   ("SetRankGraph = " ^ "{z : Class | forall (R : Class), ((R class-function) " ^ gLogicalAnd ^ " SetRankLaws(R, VStageGraph)) --> z in R}"),
   [rel_entry "def_set_rank_graph", rel_entry "thm_universe_sub_von_neumann_stage", ("set-rank-laws-pred.html", "Rank Laws SetRankLaws")]),

  ("restrict-op.html", "Restrict", "\\mathrm{Restrict}", "Domain Restriction Operator on Class Relations and Functions (Restrict)", kind_binary_op, sig_binary_op,
   ("Restricts a class relation or function " ^ htCode "F" ^ " to pairs whose first Dunaev projection belongs to domain class " ^ htCode "A" ^ ": " ^ htCode ("Restrict(F, A) = {z : Class | (z " ^ gElementOf ^ " F) " ^ gLogicalAnd ^ " (pr1(z) " ^ gElementOf ^ " A)}") ^ " (Entry ") ^ ref_entry "def_domain_restriction" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_domain_restriction" ^ ("):" ^ htStrongClose ^ " Certified via " ^ htCode "def_domain_restriction_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". In NBG / MKTD1-theory, when " ^ htCode "F" ^ " is a class-function on " ^ htCode "On" ^ " and " ^ htCode (gGreekSmallAlpha ^ " " ^ gElementOf ^ " On") ^ ", " ^ htCode ("Restrict(F, " ^ gGreekSmallAlpha ^ ") = F " ^ gUpwardsHarpoonWithBarbRightwards ^ " " ^ gGreekSmallAlpha) ^ " is a set by Replacement/Separation and equals " ^ htCode ("Restrict(g_" ^ gGreekSmallAlpha ^ ", " ^ gGreekSmallAlpha ^ ")") ^ " for the ordinal approximation " ^ htCode ("g_" ^ gGreekSmallAlpha) ^ "." ^ htPClose),
   ("Restrict(F, A) = {z : Class | (z " ^ gElementOf ^ " F) " ^ gLogicalAnd ^ " (pr1(z) " ^ gElementOf ^ " A)}"),
   [rel_entry "def_domain_restriction", rel_entry "def_transfinite_approximation", rel_entry "thm_transfinite_recursion_equation", ("pr1-op.html", "First Projection pr1"), ("dom-op.html", "Domain Operator Dom")]),

  ("transfinite-approx-pred.html", "TransfiniteApprox", "\\mathrm{TransfiniteApprox}", "Transfinite Recursion Ordinal Approximation Predicate (TransfiniteApprox)", kind_binary_rel, sig_binary_rel,
   ("Asserts that " ^ htCode "g" ^ " is a set-sized function with ordinal domain " ^ htCode ("Dom(g) " ^ gElementOf ^ " On") ^ " satisfying the transfinite step equation " ^ htCode ("g(B) = G(Restrict(g, B))") ^ " for all " ^ htCode ("B " ^ gElementOf ^ " Dom(g)") ^ " (Entry ") ^ ref_entry "def_transfinite_approximation" ^ ").",
   htPOpen ^ htStrong ("Formal Definition (" ^ ref_entry "def_transfinite_approximation" ^ "):") ^ " Certified via " ^ htCode "def_transfinite_approx_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". Because " ^ htCode ("(g function)") ^ " implies " ^ htCode ("(g set)") ^ " (Entry " ^ ref_entry "def_set_function" ^ ("), predicative comprehension in NBG forms the class " ^ htCode (gMathScriptCapA ^ "(G) = {g : Class | TransfiniteApprox(G, g)}") ^ " of all approximations (proved in " ^ htCode "thm_approx_is_set" ^ " and " ^ htCode "thm_in_approx_class_iff" ^ ")." ^ htPClose),
   ("TransfiniteApprox(G, g) " ^ gLongLeftRightArrow ^ " ((g function) " ^ gLogicalAnd ^ " ((Dom(g) " ^ gElementOf ^ " On) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(B:Class)" ^ gForAll ^ "(X:Class)(((B " ^ gElementOf ^ " Dom(g)) " ^ gLogicalAnd ^ " (X = Restrict(g, B))) " ^ gRightwardsArrow ^ " (g(B) = G(X)))))"),
   [rel_entry "def_transfinite_approximation", rel_entry "def_transfinite_recursion_graph", rel_entry "thm_transfinite_approx_coherence", ("restrict-op.html", "Domain Restriction Restrict"), ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec")]),

  ("transfinite-rec-op.html", "TransfiniteRec", "\\mathrm{TransfiniteRec}", "Canonical Transfinite Recursion Class-Function Graph Operator (TransfiniteRec)", kind_unary_op, sig_unary_op,
   ("Constructs the global transfinite recursion class-function " ^ htCode ("F = TransfiniteRec(G) = " ^ gNAryUnion ^ "{g : Class | TransfiniteApprox(G, g)}") ^ " on " ^ htCode "On" ^ " for generator class-function " ^ htCode "G" ^ " (Entry ") ^ ref_entry "def_transfinite_recursion_graph" ^ ").",
   htP (htStrong ("Formal Definition (" ^ ref_entry "def_transfinite_recursion_graph" ^ "):") ^ " Certified via " ^ htCode "def_transfinite_rec_graph_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". By Step 1 coherence (" ^ ref_entry "thm_transfinite_approx_coherence" ^ ") and Step 2/3 union inclusion (" ^ ref_entry "thm_transfinite_recursion_equation" ^ ("), " ^ htCode ("F = TransfiniteRec(G)") ^ " is the unique class-function on " ^ htCode "On" ^ " satisfying " ^ htCode ("F(A) = G(Restrict(F, A))") ^ " for all " ^ htCode ("A " ^ gElementOf ^ " On") ^ " (") ^ ref_entry "thm_transfinite_recursion_uniqueness" ^ ")."),
   ("TransfiniteRec(G) = " ^ gNAryUnion ^ "{g : Class | TransfiniteApprox(G, g)}"),
   [rel_entry "def_transfinite_recursion_graph", rel_entry "thm_transfinite_recursion_equation", rel_entry "thm_transfinite_recursion_uniqueness", ("transfinite-approx-pred.html", "Approximation Predicate TransfiniteApprox"), ("restrict-op.html", "Domain Restriction Restrict")]),

  ("von-neumann-step-g-op.html", "VonNeumannStepG", "\\mathrm{VonNeumannStepG}", "Von Neumann Cumulative Hierarchy Transfinite Step Generator (VonNeumannStepG)", kind_unary_op, sig_unary_op,
   ("Maps any set-sized function " ^ htCode "f" ^ " to " ^ htCode ("VonNeumannStepG(f) = " ^ gNAryUnion ^ "{Y : Class | " ^ gThereExists ^ "(B:Class)((B " ^ gElementOf ^ " Dom(f)) " ^ gLogicalAnd ^ " (Y = " ^ gMathScriptCapP ^ "(f(B))))}") ^ ", generating the von Neumann cumulative hierarchy " ^ htCode ("V_A = " ^ gNAryUnion ^ "_{B " ^ gElementOf ^ " A} " ^ gMathScriptCapP ^ "(V_B)") ^ " via transfinite recursion on " ^ htCode "On" ^ " (Entries ") ^ ref_entry "def_von_neumann_step_generator" ^ " and " ^ ref_entry "thm_von_neumann_hierarchy_by_transfinite_recursion" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_von_neumann_step_generator" ^ ("):" ^ htStrongClose ^ " Certified via " ^ htCode "def_von_neumann_step_g_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". When " ^ htCode ("Dom(f) = " ^ gEmptySet) ^ ", " ^ htCode ("VonNeumannStepG(f) = " ^ gEmptySet) ^ " (proved in " ^ htCode "thm_von_neumann_step_g_empty" ^ "), yielding base stage " ^ htCode ("V_0 = " ^ gEmptySet) ^ ", successor stage " ^ htCode ("V_{A+1} = " ^ gMathScriptCapP ^ "(V_A)") ^ ", and limit stage " ^ htCode ("V_" ^ gGreekSmallLamda ^ " = " ^ gNAryUnion ^ "_{B " ^ gElementOf ^ " " ^ gGreekSmallLamda ^ "} V_B") ^ "." ^ htPClose),
   ("VonNeumannStepG(f) = " ^ gNAryUnion ^ "{Y : Class | " ^ gThereExists ^ "(B:Class)((B " ^ gElementOf ^ " Dom(f)) " ^ gLogicalAnd ^ " (Y = " ^ gMathScriptCapP ^ "(f(B))))}"),
   [rel_entry "def_von_neumann_step_generator", rel_entry "thm_von_neumann_hierarchy_by_transfinite_recursion", rel_entry "def_von_neumann_stage_laws", ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec"), ("power-op.html", ("Powerclass Operator " ^ gMathScriptCapP))]),

  ("arrow-op.html", "Arrow", "\\mathrm{Arrow}", "Function Space Arrow(A, X) (Entry " ^ ref_entry "def_function_space" ^ ")", kind_binary_op, sig_binary_op,
   ("The class of set functions from " ^ htCode "A" ^ " to " ^ htCode "X" ^ ": sets of pairs " ^ htCode "(u, v)" ^ " with " ^ htCode ("u " ^ gElementOf ^ " A") ^ " and " ^ htCode ("v " ^ gElementOf ^ " X") ^ " that give every element of " ^ htCode "A" ^ " exactly one value (Entry ") ^ ref_entry "def_function_space" ^ "). The non-dependent case of " ^ htCode (gGreekCapPi ^ "(B)") ^ "; used for the subtrees of a W-type node.",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_arrow_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"Arrow\", ...))" ^ ")."),
   ("Arrow(A, X) = {f | (every element of f is a pair (u, v) with u " ^ gElementOf ^ " A and v " ^ gElementOf ^ " X) " ^ gLogicalAnd ^ " (f gives every u " ^ gElementOf ^ " A exactly one value)}"),
   [rel_entry "def_function_space", rel_entry "def_w_closed", ("pi-binder.html", ("Dependent Product " ^ gGreekCapPi))]),

  ("w-closed-pred.html", "WClosed", "\\mathrm{WClosed}", "Closed under Tree Formation WClosed(B, X) (Entry " ^ ref_entry "def_w_closed" ^ ")", kind_binary_rel, sig_binary_rel,
   ("Says that the class " ^ htCode "X" ^ " contains every tree " ^ htCode "(r, s)" ^ " whose label " ^ htCode ("r " ^ gElementOf ^ " Dom(B)") ^ " and whose subtree function " ^ htCode ("s " ^ gElementOf ^ " Arrow(B(r), X)") ^ " maps the branches of " ^ htCode "r" ^ " into " ^ htCode "X" ^ " (Entry ") ^ ref_entry "def_w_closed" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_wclosed_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HP (TpSymbol (\"WClosed\", ...))" ^ ")."),
   ("WClosed(B, X) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "r " ^ gForAll ^ "s (((r " ^ gElementOf ^ " Dom(B)) " ^ gLogicalAnd ^ " (s " ^ gElementOf ^ " Arrow(B(r), X))) " ^ gRightwardsArrow ^ " ((r, s) " ^ gElementOf ^ " X))"),
   [rel_entry "def_w_closed", rel_entry "def_w_type", rel_entry "thm_w_type_induction", ("w-type-op.html", "W-type WType(B)")]),

  ("w-type-op.html", "WType", "\\mathrm{W}", "W-type WType(B) (Entry " ^ ref_entry "def_w_type" ^ ")", kind_unary_op, sig_unary_op,
   ("Class model of the W-type of well-founded trees: " ^ htCode ("WType(B) = {w | " ^ gForAll ^ "X (WClosed(B, X) " ^ gRightwardsArrow ^ " (w " ^ gElementOf ^ " X))}") ^ ", the least class closed under forming trees, defined like " ^ htCode (gGreekSmallOmega) ^ " in " ^ ref_entry "def_omega" ^ " (Entry ") ^ ref_entry "def_w_type" ^ ").",
   htP (htStrong "Formal Definition:" ^ " certified via " ^ htCode "def_w_cert" ^ " in " ^ htCode "types/type_former_models.ML" ^ " (" ^ htCode "HC (CpSymbol (\"WType\", ...))" ^ "). Introduction: " ^ ref_entry "thm_w_type_introduction" ^ "; induction: " ^ ref_entry "thm_w_type_induction" ^ "; inversion: " ^ ref_entry "thm_w_type_inversion" ^ ". The recursion rule with its computation equation is not yet formalised."),
   ("((a " ^ gElementOf ^ " Dom(B)) " ^ gLogicalAnd ^ " (f " ^ gElementOf ^ " Arrow(B(a), WType(B)))) " ^ gRightwardsArrow ^ " ((a, f) " ^ gElementOf ^ " WType(B))"),
   [rel_entry "def_w_type", rel_entry "thm_w_type_introduction", rel_entry "thm_w_type_induction", rel_entry "thm_w_type_inversion", ("w-closed-pred.html", "Tree Closure WClosed"), ("arrow-op.html", "Function Space Arrow")]),

  ("subst-var-op.html", "SubstVar", "\\mathrm{SubstVar}", "Reduced Variable-Substitution Operator on Classes (SubstVar)", "Functional Symbol (Ternary Class Operator)", ("Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression   |   Class " ^ gMultiplicationSign ^ " Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Class"),
   ("Class conditional " ^ htCode ("SubstVar(t, x, v) = {u : Class | ((v = x " ^ gLogicalAnd ^ " u " ^ gElementOf ^ " t) " ^ gLogicalOr ^ " (" ^ gNotSign ^ "(v = x) " ^ gLogicalAnd ^ " u " ^ gElementOf ^ " v))}") ^ " taking (1) what is being substituted (" ^ htCode "t" ^ "), (2) instead of what (" ^ htCode "x" ^ "), and (3) where (" ^ htCode "v" ^ ") (Entries ") ^ ref_entry "def_reduced_var_subst" ^ " and " ^ ref_entry "thm_reduced_var_subst_laws" ^ ").",
   htPOpen ^ htStrongOpen ^ "Formal Definition (" ^ ref_entry "def_reduced_var_subst" ^ ("):" ^ htStrongClose ^ " Certified via " ^ htCode "def_reduced_var_subst_cert" ^ " in " ^ htCode "universe_definitions.ML" ^ ". The hit and miss laws (" ^ htCode "thm_reduced_var_subst_laws" ^ ", entry 4.08) state " ^ htCode ("(v = x) " ^ gRightwardsArrow ^ " (SubstVar(t, x, v) = t)") ^ " and " ^ htCode ("(" ^ gNotSign ^ "(v = x)) " ^ gRightwardsArrow ^ " (SubstVar(t, x, v) = v)") ^ " inside " ^ htCode "MKTD1-theory" ^ "." ^ htPClose),
   ("SubstVar(t, x, v) = {u : Class | ((v = x) " ^ gLogicalAnd ^ " (u " ^ gElementOf ^ " t)) " ^ gLogicalOr ^ " ((" ^ gNotSign ^ "(v = x)) " ^ gLogicalAnd ^ " (u " ^ gElementOf ^ " v))}"),
   [rel_entry "def_reduced_var_subst", rel_entry "thm_reduced_var_subst_laws", ("ffi-pred.html", "Free-For-Instantiation Predicate FFI"), ("implicit-substitution.html", "Local Substitution let")])
];

(* Kernel AST Constructor, Arguments, Binder Classification, and Minimal Defining Law Entry Matchers for Symbol Pages *)
use "symbol_ontology_registry.ML";

fun symbol_page_kernel_metadata slug =
  SymbolOntologyRegistry.project_kernel_metadata slug;

fun find_matching_kernel_entries [] = []
  | find_matching_kernel_entries wanted_titles =
      List.filter (fn ((num, title, _, _, _, _), _) =>
        let
          val clean_t = clean_plain_text title
          val ename = lookup_entry_name (clean_plain_text num)
        in
          List.exists (fn w => clean_t = w orelse ename = w) wanted_titles
        end
      ) all_kernel_entries;

fun symbol_page_theory_info (slug, _, _) =
  let val sys = system_text (#2 (symbol_role_info slug))
  in
    ("Symbol page &mdash; formal system: " ^ htStrong sys,
     "Specification &mdash; " ^ sys)
  end;

fun clean_symbol_page_title (t: string) : string =
  let
    val len = String.size t
    fun find_last_open i best =
      if i >= len then best
      else if i + 2 <= len andalso String.substring(t, i, 2) = " (" then
        find_last_open (i + 1) (SOME i)
      else find_last_open (i + 1) best
  in
    case find_last_open 0 NONE of
        SOME idx =>
          let val suffix = String.extract(t, idx, NONE)
          in
            if String.isSubstring "AST Constructor" suffix orelse
               String.isSubstring "Constructor:" suffix orelse
               String.isSubstring "AST Constructors" suffix
            then String.substring(t, 0, idx)
            else t
          end
      | NONE => t
  end;

(* Formation-rule combinators: defined once in SymbolOntologyRegistry (symbol_ontology_registry.ML),
   which documents the convention: rules of the MKTD1 language are grammar over syntactic sorts. *)
val sBar = SymbolOntologyRegistry.sBar;
val sTurn = SymbolOntologyRegistry.sTurn;
val mk_j = SymbolOntologyRegistry.mk_j;
val mk_hyp_j = SymbolOntologyRegistry.mk_hyp_j;
val mk_form_nullary = SymbolOntologyRegistry.mk_form_nullary;
val mk_form_unary = SymbolOntologyRegistry.mk_form_unary;
val mk_form_binary = SymbolOntologyRegistry.mk_form_binary;
val mk_form_ternary = SymbolOntologyRegistry.mk_form_ternary;
val mk_form_quaternary = SymbolOntologyRegistry.mk_form_quaternary;
val mk_form_class_binder = SymbolOntologyRegistry.mk_form_class_binder;
val mk_form_quantifier = SymbolOntologyRegistry.mk_form_quantifier;
val mk_form_typed_binder = SymbolOntologyRegistry.mk_form_typed_binder;

(* Algorithmic cleanup of Binder Status so it never duplicates or contradicts Metatype / Signature *)
fun strip_duplicate_sig_from_binder_status (s: string) : string =
  let
    val len = String.size s
    fun find_sub pat i =
      let val plen = String.size pat
      in
        if i + plen > len then NONE
        else if String.substring(s, i, plen) = pat then SOME i
        else find_sub pat (i + 1)
      end
  in
    case find_sub " (Syntactic Signature:" 0 of
        SOME idx => String.substring(s, 0, idx)
      | NONE =>
          (case find_sub ", Syntactic Signature:" 0 of
               SOME idx =>
                 let
                   val prefix = String.substring(s, 0, idx)
                 in
                   if String.isSubstring "(" prefix andalso not (String.isSubstring ")" prefix)
                   then prefix ^ ")"
                   else prefix
                 end
             | NONE => s)
  end;

(* Algorithmic 4-Stage SML AST Constructor Derivation:
   Given a short Stage 1a pattern constructor annotation in symbol_page_kernel_metadata,
   algorithmically appends Stage 1b (.Expre) and Stage 1c (.Expression) constructors
   so every symbol page displays the complete 4-stage pipeline without manual duplication. *)
fun enrich_four_stage_ast_ctor (raw_ctor: string) : string =
  if String.isSubstring "Stage 1a:" raw_ctor then raw_ctor
  else
    let
      fun extract_stem pref =
        let
          val plen = String.size pref
          val rlen = String.size raw_ctor
          fun find_p i =
            if i + plen > rlen then NONE
            else if String.substring(raw_ctor, i, plen) = pref then SOME (i + plen)
            else find_p (i + 1)
          fun read_alnum j =
            if j >= rlen then j
            else if Char.isAlphaNum (String.sub(raw_ctor, j)) then read_alnum (j + 1)
            else j
        in
          case find_p 0 of
              NONE => NONE
            | SOME start_i =>
                let val end_i = read_alnum start_i
                in
                  if end_i > start_i then SOME (String.substring(raw_ctor, start_i, end_i - start_i))
                  else NONE
                end
        end
    in
      case extract_stem "Cp" of
          SOME stem =>
            if stem = "Symbol" then raw_ctor
            else
              "Stage 1a: Cp" ^ stem ^ " :: Class_p  |  Stage 1b: CH" ^ stem ^ " :: Class.Expre  |  Stage 1c: C" ^ stem ^ " :: Class.Expression  [" ^ raw_ctor ^ "]"
        | NONE =>
            (case extract_stem "Tp" of
                 SOME stem =>
                   if stem = "Symbol" then raw_ctor
                   else
                     "Stage 1a: Tp" ^ stem ^ " :: Truth_p  |  Stage 1b: HP" ^ stem ^ " :: Truth.Expre  |  Stage 1c: F" ^ stem ^ " :: Fm (= Truth.Expression)  [" ^ raw_ctor ^ "]"
               | NONE => raw_ctor)
    end;

val formation_rule_catalog : (string * string * string * string * string) list = [
  ("FormQuantifier", "F.01", "Quantifier Formula Formation Rule",
   mk_form_quantifier ("A", "Type.Expression", "x", gMathBoldSmallPhi, "Fm", ("(" ^ gForAll ^ "(x : A)" ^ gMathBoldSmallPhi ^ ")"), "Fm"),
   ("Quantifier formation rule (grammar): from a type expression A : Type.Expression (default Class), a variable x : Variable and a formula " ^ gMathBoldSmallPhi ^ " : Fm, the quantified formula (" ^ gForAll ^ "(x : A)" ^ gMathBoldSmallPhi ^ "), (" ^ gThereExists ^ "(x : A)" ^ gMathBoldSmallPhi ^ "), (!(x : A)" ^ gMathBoldSmallPhi ^ "), or (" ^ gThereExists ^ "!(x : A)" ^ gMathBoldSmallPhi ^ ") is well-formed of sort Fm (= Truth.Expression).")),
  ("FormClassComprehension", "F.02", "Class Comprehension Term Formation Rule",
   mk_form_class_binder ("x", gMathBoldSmallPhi, "Fm", ("{x : Class | " ^ gMathBoldSmallPhi ^ "}"), "Class.Expression"),
   ("Class-comprehension formation rule (grammar): from a variable x : Variable and a formula " ^ gMathBoldSmallPhi ^ " : Fm, the comprehension term {x : Class | " ^ gMathBoldSmallPhi ^ "} is a class expression (Class.Expression); x ranges over the default type Class, never Set.")),
  ("FormDescriptionBinder", "F.03", "Description & Choice Term-Binder Formation Rule",
   mk_form_class_binder ("x", gMathBoldSmallPhi, "Fm", ("(" ^ gGreekSmallIota ^ "(x : Class)" ^ gMathBoldSmallPhi ^ ")"), "Class.Expression"),
   ("Description and choice formation rule (grammar): from a variable x : Variable and a formula " ^ gMathBoldSmallPhi ^ " : Fm, the definite description (" ^ gGreekSmallIota ^ "(x : Class)" ^ gMathBoldSmallPhi ^ ") or choice term (" ^ gGreekSmallEpsilon ^ "(x : Class)" ^ gMathBoldSmallPhi ^ ") is a class expression (Class.Expression).")),
  ("FormDependentBinder", "F.04", "Lambda, Dependent Sum & Dependent Product Formation Rule",
   mk_form_typed_binder ("A", "Type", "x", "B(x)", "Type", ("(" ^ gGreekCapPi ^ "(x : A), B(x))"), "Type"),
   ("HoTT Book (Appendix A.2.4) dependent type and function abstraction formation rule: from a domain type A : Type and a type family B(x) : Type indexed by (x : A), form the dependent product (" ^ gGreekCapPi ^ "(x : A), B(x)) : Type and dependent sum (" ^ gGreekCapSigma ^ "(x : A), B(x)) : Type (or from a class family B : Class, form the internal class models " ^ gGreekCapPi ^ "(B) : Class and " ^ gGreekCapSigma ^ "(B) : Class).")),
  ("FormLet", "F.05", "Explicit Let-Binder Formation Rule",
   mk_form_ternary (("x", "Variable"), ("t", "Class.Expression"), ("e", "B.Expression"), "(let x = t in e)", "B.Expression"),
   "Explicit let formation rule (grammar): from a variable x : Variable, a class expression t and a body e : B.Expression, the let-expression (let x = t in e) is a B.Expression (ELet); x is bound in e and not in t. Its meaning is given by the rule ZetaAx."),
  ("FormNullaryFormulaConst", "F.06", "0-ary Propositional Formula Constant Formation Rule",
   mk_form_nullary (gDownTack, "Fm"),
   ("HoTT-style 0-ary formula constant formation rule: with zero premises above the horizontal inference bar, the canonical propositional constants " ^ gDownTack ^ " (verum) and " ^ gUpTack ^ " (falsum) are well-formed formulas of sort Fm (= Bool.Expression).")),
  ("FormUnaryConnective", "F.07", "Unary Logical Connective Formation Rule",
   mk_form_unary ((gMathBoldSmallAlpha, "Fm"), ("(" ^ gNotSign ^ gMathBoldSmallAlpha ^ ")"), "Fm"),
   ("Unary logical connective formation rule: from a well-formed formula " ^ gMathBoldSmallAlpha ^ " : Fm, construct the negated formula (" ^ gNotSign ^ gMathBoldSmallAlpha ^ ") : Fm.")),
  ("FormBinaryConnective", "F.08", "Binary Logical Connective Formation Rule",
   mk_form_binary ((gMathBoldSmallAlpha, "Fm"), (gMathBoldSmallBeta, "Fm"), ("(" ^ gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ ")"), "Fm"),
   ("Binary logical connective formation rule: from well-formed formulas " ^ gMathBoldSmallAlpha ^ " : Fm and " ^ gMathBoldSmallBeta ^ " : Fm, construct the compound formula (" ^ gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ "), (" ^ gMathBoldSmallAlpha ^ " " ^ gLongLeftRightArrow ^ " " ^ gMathBoldSmallBeta ^ "), (" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " " ^ gMathBoldSmallBeta ^ "), or (" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalOr ^ " " ^ gMathBoldSmallBeta ^ ") of sort Fm.")),
  ("FormNullaryClassConst", "F.09", "0-ary Class Constant Formation Rule",
   mk_form_nullary (gEmptySet, "Class.Expression"),
   ("HoTT-style 0-ary class constant formation rule: with zero premises above the horizontal inference bar, a 0-ary class constant (" ^ gEmptySet ^ ", " ^ gMathScriptCapV ^ ", On, " ^ gGreekSmallOmega ^ ", 0, 1, 2, 3, VStageGraph, SetRankGraph) is a class expression (Class.Expression).")),
  ("FormUnaryClassOp", "F.10", "Unary Class Functional Symbol Formation Rule",
   mk_form_unary (("K", "Class.Expression"), (gMathScriptCapP ^ "(K)"), "Class.Expression"),
   ("Unary class functional symbol formation rule: from a class expression K : Class.Expression, construct the unary class expression " ^ gMathScriptCapP ^ "(K), (" ^ gNAryUnion ^ "K), (" ^ gNAryIntersection ^ "K), Dom(K), {K}, |K|, pr1(K), pr2(K), TransfiniteRec(K), or VonNeumannStepG(K) : Class.Expression.")),
  ("FormBinaryClassOp", "F.11", "Binary Class Functional Symbol Formation Rule",
   mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), ("(A " ^ gUnion ^ " B)"), "Class.Expression"),
   ("Binary class functional symbol formation rule: from class expressions A, B : Class.Expression, construct the binary class expression (A " ^ gUnion ^ " B), (A " ^ gIntersection ^ " B), A(B), A[B], {A, B}, (A, B), opairK(A, B), mark(A, B), or Restrict(A, B) : Class.Expression.")),
  ("FormTernaryClassOp", "F.12", "Ternary & Conditional Functional Symbol Formation Rule",
   mk_form_ternary ((gMathBoldSmallPsi, "Fm"), ("A", "Class.Expression"), ("B", "Class.Expression"), ("(IF " ^ gMathBoldSmallPsi ^ " THEN A ELSE B FI)"), "Class.Expression"),
   ("Ternary class functional symbol formation rule: from a condition " ^ gMathBoldSmallPsi ^ " : Fm and branches A, B : Class.Expression (or three class expressions t, x, v : Class.Expression for SubstVar), construct a class expression (Class.Expression).")),
  ("FormUnaryClassPred", "F.13", "Unary Class Predicate Symbol Formation Rule",
   mk_form_unary (("X", "Class.Expression"), "(X set)", "Fm"),
   "Unary class predicate formation rule: from a class expression X : Class.Expression, construct the atomic or defined unary predicate formula (X set), (X proper), Tr(X), Ord(X), Ind(X), Card(X), (X universe), etc. of sort Fm."),
  ("FormBinaryClassPred", "F.14", "Binary Class Predicate Symbol Formation Rule",
   mk_form_binary (("x", "Class.Expression"), ("Y", "Class.Expression"), ("(x " ^ gElementOf ^ " Y)"), "Fm"),
   ("Binary class predicate formation rule: from class expressions x, Y : Class.Expression, construct the relational formula (x " ^ gElementOf ^ " Y), (x " ^ gNotAnElementOf ^ " Y), (x = Y), (x " ^ gNotEqualTo ^ " Y), (x " ^ gSubsetOfOrEqualTo ^ " Y), (x " ^ sLessEq ^ " Y), (x " ^ gPrecedes ^ " Y), etc. of sort Fm.")),
  ("FormTypeConstructor", "F.15", "Conglomerate Type, Variable & Sort Formation Rule",
   mk_form_binary (("A", "Type"), ("B", "Type"), ("(A " ^ gRightwardsArrow ^ " B)"), "Type"),
   ("HoTT Book type and sort formation rule: governs foundational sorts (Class, Bool, Prop, Type, Unit, Void, Fm, Stmt, Ctx, Theory, Prf, Variable) and type constructors (A " ^ gRightwardsArrow ^ " B, A " ^ gMultiplicationSign ^ " B, A " ^ gLeftRightArrow ^ " B, A.Expression).")),
  ("FormMetaHygiene", "F.16", "Metatheoretic Reflection, Derivability & Hygiene Formation Rule",
   mk_form_ternary (("t", "X.Expression"), ("x", "Variable"), (gMathBoldSmallPhi, "Fm"), ("Fm.FFI(t, x, " ^ gMathBoldSmallPhi ^ ")"), "Fm"),
   ("Metalevel-1 syntactic hygiene, reflection, and derivability formation rule: from reified syntactic arguments (t : X.Expression, x : Variable, " ^ gMathBoldSmallPhi ^ " : Fm), construct the metatheoretic formula Fm.FFI(t, x, " ^ gMathBoldSmallPhi ^ ") : Fm, Fm.IFV(v, " ^ gMathBoldSmallPhi ^ ") : Fm, NFV(X, x, " ^ gMathBoldSmallBeta ^ ") : Fm, (" ^ gMathSansSerifItalicCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ") : Fm, or coding term Enc(u) : Class.")),
  ("FormExplicitSubstitution", "F.17", "Explicit Substitution Formation Rule",
   mk_form_ternary (("e", "B.Expression"), ("t", "Class.Expression"), ("x", "Variable"), ("e" ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket), "B.Expression"),
   ("Explicit substitution formation rule (grammar): from a body e : B.Expression, a class expression t and a variable x : Variable, the explicit substitution e" ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket ^ " is a B.Expression (ESubst); x is bound in e. Its meaning is given by the rule SigmaAx.")),
  ("FormEval", "F.18", "Evaluation Formation and Typing Rule",
   mk_form_unary (("u", "A.Expression"), "eval(u)", "A"),
   "Evaluation rule: if u is an expression whose value is an expression of sort A (u : A.Expression), then eval(u) : A; its value is the value of the expression that u denotes, under the current assignment.")
];

fun lookup_formation_catalog form_id =
  case List.find (fn (id, _, _, _, _) => id = form_id) formation_rule_catalog of
      SOME r => r
    | NONE => ("FormTypeConstructor", "F.15", "Conglomerate Type, Variable & Sort Formation Rule", mk_form_unary (("A", "Type"), "A.Expression", "Type"), "");

fun symbol_formation_rule_info slug =
  SymbolOntologyRegistry.project_formation_rule_info lookup_formation_catalog slug;

val _ = SymbolOntologyRegistry.verify_symbol_ontology_consistency (List.map #1 personal_symbol_pages);


fun formation_rule_metalevel_badge form_id =
  if form_id = "FormDependentBinder" orelse form_id = "FormTypeConstructor" orelse form_id = "FormEval" then
    (htSpanA [htAttr "style" "color: #c084fc; font-weight: 600;"] ("Typing rule (judgements t : A), not grammar of the MKTD1 language"))
  else if form_id = "FormMetaHygiene" then
    (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: the rule builds a formula"] "1" ^ " " ^ htSpanA [htAttr "style" "color: #c084fc; font-weight: 600;"] ("Metalevel 1, like every formula; the formula is reflective (stratum above 0: it speaks about syntax), so comprehension and definitions do not admit it"))
  else
    (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: the rule builds an expression"] "1" ^ " " ^ htSpanA [htAttr "style" "color: #c084fc; font-weight: 600;"] ("Metalevel 1: builds an expression (a class term or a formula)"));

fun render_formation_rule_page (form_id, form_num, form_title, form_rule_uni, form_desc) =
  let
    val html_formula = format_unicode_html_base ("../" ^ entries_page) form_rule_uni
    val latex_formula = format_latex_linked_base ("../" ^ entries_page) form_rule_uni
    val ansii_formula = format_ansii_html_base ("../" ^ entries_page) form_rule_uni
    val ml_badge_html = formation_rule_metalevel_badge form_id
    val hdr = make_html_header (
      form_id ^ " (" ^ form_num ^ ", Formation Rule): " ^ html_escape form_title,
      ("Formation rule (grammar of the MKTD1 language) &mdash; " ^ htAA [htAttr "href" "../symbols/index.html", htAttr "style" "color: #38bdf8;"] ("All Symbol Pages") ^ " | " ^ htAA [htAttr "href" ("../" ^ entries_page), htAttr "style" "color: #38bdf8;"] ("All Entries")),
      "../",
      false
    )
    val row_html =
      "      " ^ htTrA [htAttr "id" form_id, htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htSpanA [htAttr "id" ("item-" ^ form_num)] "" ^ htAA [htAttr "href" ("#" ^ form_id), htAttr "class" "num-anchor"] form_num) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Title" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (html_escape form_title ^ " " ^ htCode ("#" ^ form_id)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" "badge badge-rule"] ("Formation Rule")) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Metalevel" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ml_badge_html ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formation Rule (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] (htDivA [htAttr "class" "formula-unicode"] html_formula) ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formation Rule (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] (htDivA [htAttr "class" "formula-latex"] ("\\(" ^ latex_formula ^ "\\)")) ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formation Rule (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] (htDivA [htAttr "class" "formula-ansii"] ansii_formula) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Kernel Grammar &amp; HoTT Formation Principle") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (html_escape form_desc ^ " " ^ htBr ^ htSmallA [htAttr "style" "color: #94a3b8;"] (htStrong ("HoTT Formation Principle:") ^ " Following the Homotopy Type Theory Book (Appendix A.2), a formation rule states strictly the typing premises above the horizontal bar (empty for 0-ary constants/base sorts, or hypothetical " ^ htCode ("(x : A) &#x22A2; (body : B)") ^ " for variable-binding operators) and the typing judgement of the formed expression below the horizontal bar. The internal 5-stage SML AST constructors (" ^ htCode "Cp*/Tp*" ^ " &#x27FE; " ^ htCode "CH*/HP*" ^ " &#x27FE; " ^ htCode "C*/F*" ^ ") and display projection (" ^ htCode "dStr" ^ ") are decoupled into the dedicated " ^ htCode ("SML AST Constructor") ^ " row.")) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Verification" ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] ("Syntactic Formation Rule (Enforced by SML AST Datatypes in " ^ htCode "program/types/typetheory.ML" ^ ", " ^ htCode "program/newchecker/01_core_ast.ML" ^ ", and " ^ htCode "program/newchecker/02_globvars.ML" ^ ")") ^ "\n            ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
    val body =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "sec-formation"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 (form_id ^ " (" ^ form_num ^ ") &mdash; " ^ html_escape form_title) ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Syntactic SML AST constructor formation rule governing well-formed expressions and formulas in " ^ htStrong "MKTD1-system" ^ " and " ^ htStrong "MKTD2-system" ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] ("Formal Formation Rule Specification") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ row_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer_sub
  end;

fun render_personal_symbol_page (slug, sym_uni, sym_ltx, raw_title, category, sig_str, summary, body_html, example_uni, related_links) =
  let
    val title = clean_symbol_page_title raw_title
    val sym_ansii = trim_spaces (unicode_str_to_ansii sym_uni)
    val (form_id, form_num, form_title, sym_form_rule_uni, _) = symbol_formation_rule_info slug
    val form_uni_linked = format_unicode_html_base ("../" ^ entries_page) sym_form_rule_uni
    val form_ltx = format_latex_linked_base ("../" ^ entries_page) sym_form_rule_uni
    val form_ansii_linked = format_ansii_html_base ("../" ^ entries_page) sym_form_rule_uni
    val (sub_theory_label, col_theory_label) = symbol_page_theory_info (slug, title, category)
    val hdr = make_html_header (
      "Symbol Reference: " ^ html_escape sym_uni ^ " &mdash; " ^ title,
      sub_theory_label ^ " &mdash; " ^ htAA [htAttr "href" "index.html", htAttr "style" "color: #38bdf8;"] ("All Symbol Pages") ^ " | " ^ htAA [htAttr "href" "../symbols.html", htAttr "style" "color: #38bdf8;"] ("Full Symbol Registry"),
      "../",
      false
    )
    val (raw_ast_ctor, ctor_args, raw_binder_status, wanted_titles) = symbol_page_kernel_metadata slug
    val ast_ctor = enrich_four_stage_ast_ctor raw_ast_ctor
    val binder_status = strip_duplicate_sig_from_binder_status raw_binder_status
    val effective_titles =
      case wanted_titles of
          _ :: _ => wanted_titles
        | [] => List.mapPartial (fn (rhref, _) =>
            if String.isPrefix ("../" ^ entries_page ^ "#") rhref
            then SOME (String.extract(rhref, String.size ("../" ^ entries_page ^ "#"), NONE))
            else NONE) related_links
    val matching_entries = find_matching_kernel_entries effective_titles
    val form_law_item_html =
      htLi (htSpanA [htAttr "class" "badge badge-rule"] ("Formation Rule") ^ " " ^ htAA [htAttr "href" ("../proofs/" ^ form_id ^ ".html"), htAttr "class" "sym-link"] (htStrong (form_id ^ " (" ^ form_num ^ "): " ^ html_escape form_title))) ^ "\n"
    val deductive_laws_items_html =
      String.concat (List.map (fn ((num, etitle, estatus, _, _, _), _) =>
        let
          val cnum = clean_plain_text num
          val ename = lookup_entry_name cnum
          val ctitle = clean_plain_text etitle
          val cstatus = clean_plain_text estatus
          val b_cls = badge_class cstatus
        in
          htLi (htSpanA [htAttr "class" ("badge " ^ b_cls)] (html_escape cstatus) ^ " " ^ htAA [htAttr "href" ("../proofs/" ^ ename ^ ".html"), htAttr "class" "sym-link"] (htStrong (html_escape ename ^ " (" ^ cnum ^ "): " ^ html_escape ctitle)) ^ " (" ^ htAA [htAttr "href" (("../" ^ entries_page ^ "#") ^ ename), htAttr "class" "sym-link"] (htCode ("#" ^ ename)) ^ ")") ^ "\n"
        end
      ) matching_entries)
    val minimal_laws_list_html =
      htOlA [htAttr "style" "margin: 0; padding-left: 1.35rem; line-height: 1.75;"] ("\n" ^ form_law_item_html ^ deductive_laws_items_html)
    val rendered_defining_entries_section =
      case (if has_laws slug then matching_entries else []) of
          [] => ""
        | es =>
            "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-defining-axioms"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("Minimal Defining &amp; Axiomatizing Laws (Rendered Directly from Kernel Entries)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Minimal necessary formal definitions, axioms, or inference rules for this symbol, linking to each law's page under " ^ htCode "generated/proofs/" ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] ("Formal Entity Specification") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat (List.map (render_entry_row_base ("../" ^ entries_page)) es) ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
    val rel_items = String.concat (List.map (fn (rhref, rlabel) =>
      htLi (htAA [htAttr "href" rhref, htAttr "class" "sym-link"] rlabel) ^ "\n"
    ) related_links)
    val content =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-personal-page"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] summary ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "Field" ^ "\n            " ^ htThA [htAttr "class" "col-entity"] col_theory_label ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n          " ^ htTrA [htAttr "class" "external-row row-unicode"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Symbol (Unicode)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode", htAttr "style" "font-size: 1.25rem; font-weight: 700;"] (html_escape sym_uni) ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-latex"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Symbol (LaTeX)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-latex", htAttr "style" "font-size: 1.25rem;"] ("\\(" ^ sym_ltx ^ "\\) &nbsp; " ^ htCodeA [htAttr "style" "font-size: 0.9rem; color: #94a3b8;"] (html_escape sym_ltx)) ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-ansii"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Symbol (ASCII)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-ansii", htAttr "style" "font-size: 1.15rem; font-weight: 700;"] (htCode (html_escape sym_ansii)) ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] "Theory" ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htStrong (system_text (#2 (symbol_role_info slug)))) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Kind of Symbol") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (symbol_kind_html slug) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] "Category" ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htSpanA [htAttr "class" "badge badge-def"] category) ^ "\n          ") ^ "\n" ^ (if has_laws slug then
      "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] "Metalevel" ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (formation_rule_metalevel_badge form_id) ^ "\n          ") ^ "\n" else "") ^ "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("SML AST Constructor") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape ast_ctor)) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Constructor Arguments") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (html_escape ctor_args) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Metatype / Signature") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape sig_str)) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Binder Status") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htStrong (html_escape binder_status)) ^ "\n          ") ^ "\n" ^ (if has_laws slug then
      "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Defining &amp; Formation Laws") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] minimal_laws_list_html ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-unicode"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Formation Rule (Unicode)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] (htDivA [htAttr "class" "formula-unicode"] form_uni_linked) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-latex"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Formation Rule (LaTeX)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] (htDivA [htAttr "class" "formula-latex"] ("\\(" ^ form_ltx ^ "\\)")) ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row row-ansii"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Formation Rule (ASCII)") ^ "\n            " ^ htTdA [htAttr "class" "external-entity formula-cell"] (htDivA [htAttr "class" "formula-ansii"] form_ansii_linked) ^ "\n          ") ^ "\n" else "") ^ "          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("How to Understand It") ^ "\n            " ^ htTdA [htAttr "class" "external-entity", htAttr "style" "line-height: 1.65;"] body_html ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] ("Related Symbols &amp; Kernel Entries") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htUlA [htAttr "style" "margin: 0; padding-left: 1.25rem;"] ("\n" ^ rel_items)) ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n" ^ rendered_defining_entries_section
  in
    hdr ^ content ^ html_footer_sub
  end;

(* [WHY] One row of the symbol index is one symbol. Pages that survey a family of symbols or
   explain the letters used as variables are not symbols; they are listed separately, unnumbered
   (GitLab #8102). Kind and formal system come from symbol_roles. *)
fun is_overview_symbol_page slug =
  List.exists (fn r => r = RoleOverview) (#1 (symbol_role_info slug));

fun symbol_language slug = system_text (#2 (symbol_role_info slug));

fun render_personal_symbols_index () =
  let
    fun number_list _ [] = []
      | number_list i (x :: xs) = (i, x) :: number_list (i + 1) xs
    (* [WHY] the index is a compact table; signature, laws, summary and the three renderings are
       on each symbol's own page and are not repeated here (#8107) *)
    fun render_row (idx, (slug, sym_uni, _, raw_title, _, _, _, _, _, _)) =
      let
        val title = clean_symbol_page_title raw_title
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym_uni)
        val num_str = if idx < 10 then "0" ^ Int.toString idx else Int.toString idx
      in
        "          " ^ htTrA [htAttr "id" ("psym-" ^ num_str)] ("\n            " ^ htTdA [htAttr "class" "col-num"] (htAA [htAttr "href" slug, htAttr "class" "num-anchor"] num_str) ^ "\n            " ^ htTd (htAA [htAttr "href" slug, htAttr "class" "sym-link"] (html_escape sym_uni)) ^ "\n            " ^ htTd (htCode (html_escape sym_ansii)) ^ "\n            " ^ htTd (htAA [htAttr "href" slug, htAttr "class" "sym-link"] title) ^ "\n            " ^ htTd (symbol_language slug) ^ "\n            " ^ htTd (String.concatWith ", " (List.map role_short (#1 (symbol_role_info slug)))) ^ "\n          ") ^ "\n"
      end
    val symbol_pages_only = List.filter (fn (slug, _, _, _, _, _, _, _, _, _) => not (is_overview_symbol_page slug)) personal_symbol_pages
    val overview_pages = List.filter (fn (slug, _, _, _, _, _, _, _, _, _) => is_overview_symbol_page slug) personal_symbol_pages
    val rows = List.map render_row (number_list 1 symbol_pages_only)
    val overview_items =
      String.concat (List.map (fn (slug, _, _, raw_title, _, _, _, _, _, _) =>
        "        " ^ htLi (htAA [htAttr "href" slug, htAttr "class" "sym-link"] (htStrong (clean_symbol_page_title raw_title)) ^ " (" ^ htCode ("symbols/" ^ slug) ^ ")") ^ "\n") overview_pages)
    val hdr = make_html_header (
      ("Obelisk Proof Assistant &mdash; Symbol Pages (" ^ htCode "generated/symbols/" ^ ")"),
      "A page for every symbol of MKTD1 and MKTD2 and of their notation, with its kind and the formal system it belongs to.",
      "../",
      false
    )
    val body =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "personal-symbols-index"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("Symbol Pages (" ^ Int.toString (List.length symbol_pages_only) ^ " Symbols)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("One row per symbol; the page of a symbol gives its signature, its laws and its LaTeX form. " ^ htEm "Kind" ^ ": theory = a predicate, operation or constant of MKTD; logical = connective, quantifier or type former; reflective = speaks about syntax or derivability; judgement = forms a judgement, not a formula; notation = punctuation or part of a binder; sort = name of a sort or type; annotation = only in displayed schemes of types; metatheory = in neither formal language (" ^ htAA [htAttr "href" "../glossary.html#symbol", htAttr "class" "sym-link"] ("what \"symbol\" means") ^ ").") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "No." ^ "\n            " ^ htTh "Symbol" ^ "\n            " ^ htTh "ASCII" ^ "\n            " ^ htTh "Page" ^ "\n            " ^ htTh ("Formal system") ^ "\n            " ^ htTh "Kind" ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-overviews"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("Overview Pages (not symbols)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Surveys of a family of symbols and the letters used as variables.") ^ "\n    ") ^ "\n    " ^ htUl ("\n" ^ overview_items ^ "    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer_sub
  end;

fun generate_all_personal_symbol_pages () =
  let
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/symbols") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/proofs") handle _ => ())
    val _ = List.app (fn f_rec =>
      let
        val (form_id, _, _, _, _) = f_rec
        val f_html = render_formation_rule_page f_rec
      in
        write_both ("proofs/" ^ form_id ^ ".html") f_html
      end) formation_rule_catalog
    val _ = write_both "symbols/index.html" (render_personal_symbols_index ())
    val _ = List.app (fn page =>
      let val (slug, _, _, _, _, _, _, _, _, _) = page
      in write_both ("symbols/" ^ slug) (render_personal_symbol_page page)
      end) personal_symbol_pages
  in
    ()
  end;

(* ========================================================================= *)
(* THREE DIFFERENTLY STRUCTURED KERNEL TABLES (Directive 17):                *)
(*   1) Symbols Table (Kind, Metatype, Explanation, Defining Axiom/Def Links)*)
(*   2) Types Table (Formation, Intro, Elim, Computation/Beta, Uniqueness/Eta)*)
(*   3) Variables Table (Category, Metatype, Hygiene/FV, Canonical Entries)  *)
(* ========================================================================= *)

val structured_symbols_rows : (string * string * string * string * string * string * string * (string * string) list) list = [
  ("sym-impl", (gEmDash ^ gRightwardsArrow ^ " / " ^ gRightwardsArrow), "\\longrightarrow / \\rightarrow", "Logical Connective &amp; Function Arrow (Primitive)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm  |  Type " ^ gMultiplicationSign ^ " Type " ^ gRightwardsArrow ^ " Type"),
   (htStrong ("[Primitive / Undefinable] Natural-Language Definition:") ^ " In MKTD1-system, material implication on formulas " ^ htCode (gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta) ^ " (LaTeX " ^ htCode "\\longrightarrow" ^ ", ASCII " ^ htCode "--&gt;" ^ "); in MKTD2-system, the non-dependent function type constructor " ^ htCode ("A " ^ gRightwardsArrow ^ " B " ^ gIdenticalTo ^ " " ^ gGreekCapPi ^ "(_:A), B") ^ " (LaTeX " ^ htCode "\\rightarrow" ^ ", ASCII " ^ htCode "-&gt;" ^ "). Characterized axiomatically by A01 (Weakening), A02 (Frege's distribution), and Rule ") ^ ref_entry "rul_modus_ponens" ^ " (Modus Ponens).",
   "symbols/impl-conn.html",
   [tbl_entry ("axm_prop_weakening", "A01 Weakening"), tbl_entry ("axm_prop_frege", "A02 Frege"), tbl_entry ("rul_modus_ponens", "Modus Ponens")]),
  ("sym-iff", gLongLeftRightArrow, "\\longleftrightarrow", "Logical Connective (Defined / Axiomatic)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm  |  Bool " ^ gMultiplicationSign ^ " Bool " ^ gRightwardsArrow ^ " Bool"),
   (htStrong ("[Defined] Formal &amp; Natural-Language Definition:") ^ " Logical bi-implication (equivalence, " ^ gLeftDoubleQuotationMark ^ gMathBoldSmallAlpha ^ " if and only if " ^ gMathBoldSmallBeta ^ gRightDoubleQuotationMark ^ "), formally defined as mutual implication: " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLongLeftRightArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gIdenticalTo ^ " ((" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gLogicalAnd ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ "))") ^ "."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_conj_left", (gLogicalAnd ^ " Rules")), tbl_entry ("rul_class_comprehension", ("Extensionality " ^ gLongLeftRightArrow))]),
  ("sym-and", gLogicalAnd, "\\land", "Logical Connective (Axiomatic)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm  |  Bool " ^ gMultiplicationSign ^ " Bool " ^ gRightwardsArrow ^ " Bool"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language Definition:") ^ " Logical conjunction (" ^ gLeftDoubleQuotationMark ^ "both " ^ gMathBoldSmallAlpha ^ " and " ^ gMathBoldSmallBeta ^ " hold simultaneously" ^ gRightDoubleQuotationMark ^ "); in MKTD2-system, the non-dependent product proposition " ^ htCode ("A " ^ gMultiplicationSign ^ " B") ^ ". Characterized by A03 (left projection), A04 (right projection), and A05 (pairing introduction)."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_conj_left", ("A03 " ^ gLogicalAnd ^ "-Elim 1")), tbl_entry ("axm_prop_conj_right", ("A04 " ^ gLogicalAnd ^ "-Elim 2")), tbl_entry ("axm_prop_conj_intro", ("A05 " ^ gLogicalAnd ^ "-Intro"))]),
  ("sym-or", gLogicalOr, "\\lor", "Logical Connective (Axiomatic)", ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm  |  Bool " ^ gMultiplicationSign ^ " Bool " ^ gRightwardsArrow ^ " Bool"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language Definition:") ^ " Inclusive logical disjunction (" ^ gLeftDoubleQuotationMark ^ "at least one of " ^ gMathBoldSmallAlpha ^ " or " ^ gMathBoldSmallBeta ^ " holds" ^ gRightDoubleQuotationMark ^ "); in MKTD2-system, the sum / coproduct proposition. Characterized by A06 (left injection), A07 (right injection), and A08 (case analysis)."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_disj_left", ("A06 " ^ gLogicalOr ^ "-Intro 1")), tbl_entry ("axm_prop_disj_right", ("A07 " ^ gLogicalOr ^ "-Intro 2")), tbl_entry ("axm_prop_disj_elim", ("A08 " ^ gLogicalOr ^ "-Elim"))]),
  ("sym-neg", gNotSign, "\\neg", "Logical Connective (Axiomatic / Defined)", ("Fm " ^ gRightwardsArrow ^ " Fm  |  Bool " ^ gRightwardsArrow ^ " Bool"),
   (htStrong ("[Axiomatic / Defined] Formal &amp; Natural-Language Definition:") ^ " Logical negation (" ^ gLeftDoubleQuotationMark ^ "it is not the case that " ^ gMathBoldSmallAlpha ^ " holds" ^ gRightDoubleQuotationMark ^ "), characterized by A09 " ^ htCode ("(" ^ gNotSign ^ gMathBoldSmallAlpha ^ ") " ^ gRightwardsArrow ^ " (" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsArrow ^ " " ^ gUpTack ^ ")") ^ ", A10 " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gRightwardsArrow ^ " ((" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsArrow ^ " " ^ gNotSign ^ gMathBoldSmallBeta ^ ") " ^ gRightwardsArrow ^ " " ^ gNotSign ^ gMathBoldSmallAlpha ^ ")") ^ ", and A12 " ^ htCode (gMathBoldSmallAlpha ^ " " ^ gLogicalOr ^ " (" ^ gNotSign ^ gMathBoldSmallAlpha ^ ")") ^ " (equivalent to " ^ htCode (gNotSign ^ gMathBoldSmallAlpha ^ " " ^ gLongLeftRightArrow ^ " (" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsArrow ^ " " ^ gUpTack ^ ")") ^ ")."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_neg_elim", "A09"), tbl_entry ("axm_prop_neg_intro", "A10"), tbl_entry ("axm_prop_excluded_middle", "A12 LEM")]),
  ("sym-top-bot", (gDownTack ^ " / " ^ gUpTack), "\\top / \\bot", "Logical Constants (0-ary)", ("Bool  |  Fm (when quoted " ^ gSingleLeftPointingAngleQuotationMark ^ gDownTack ^ gSingleRightPointingAngleQuotationMark ^ ", " ^ gSingleLeftPointingAngleQuotationMark ^ gUpTack ^ gSingleRightPointingAngleQuotationMark ^ ")"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Verum " ^ htCode gDownTack ^ " is the unconditionally true proposition / canonical true value of " ^ htCode "Bool" ^ ", postulated unconditionally by Axiom A13 (" ^ htCodeOpen) ^ ref_entry "axm_prop_verum" ^ (": " ^ gDownTack ^ htCodeClose ^ "). Falsum " ^ htCode gUpTack ^ " is the absurd / unconditionally false proposition, governed by Axiom A11 (" ^ htCodeOpen) ^ ref_entry "axm_prop_ex_falso" ^ (": " ^ gUpTack ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ htCodeClose ^ ", Ex Falso Quodlibet)."),
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_ex_falso", ("A11 " ^ gUpTack ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha)), tbl_entry ("axm_prop_verum", ("A13 " ^ gDownTack ^ " Verum Axiom")), tbl_entry ("axm_discourse_non_empty", ("(" ^ gThereExists ^ "(K:Class)" ^ gDownTack)), tbl_entry ("def_universal_class", (gMathScriptCapV ^ " = {x|" ^ gDownTack ^ "}"))]),
  ("sym-in", gElementOf, "\\in", "Binary Predicate Symbol (Kernel Primitive)", ("Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Bool  |  Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm"),
   (htStrong ("[Primitive / Undefinable] Natural-Language Definition:") ^ " The fundamental undefinable binary relation of class theory, read " ^ gLeftDoubleQuotationMark ^ "class " ^ htCode "x" ^ " is a member (element) of class " ^ htCode "Y" ^ gRightDoubleQuotationMark ^ ". Because it is the primitive membership relation at the root of the ontology, it is not defined in terms of prior notions; instead, it is governed by Class Comprehension (") ^ ref_entry "rul_class_comprehension" ^ " / " ^ ref_entry "axm_meta_class_comprehension" ^ "), Sethood (" ^ ref_entry "def_is_set" ^ (": " ^ htCode ("x set " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(Y:Class)(x " ^ gElementOf ^ " Y)") ^ ", i.e., only sets can be members of classes), and Extensionality (") ^ ref_entry "thm_extensionality" ^ "). Never used for typing (use " ^ htCode ":" ^ ").",
   "symbols/typing-colon.html",
   [tbl_entry ("rul_class_comprehension", "Comprehension Rule"), tbl_entry ("def_is_set", "Sethood Def"), tbl_entry ("thm_extensionality", "Extensionality"), tbl_entry ("axm_meta_class_comprehension", "Comprehension Schema")]),
  ("sym-eq", "=", "=", "Binary Predicate Symbol (Primitive / Extensional)", (gGreekCapPi ^ "(A:Type). A " ^ gMultiplicationSign ^ " A " ^ gRightwardsArrow ^ " Bool"),
   (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Identity / equality of objects of the same type (" ^ gLeftDoubleQuotationMark ^ htCode "X" ^ " and " ^ htCode "Y" ^ " denote the exact same mathematical entity" ^ gRightDoubleQuotationMark ^ "). On classes, characterized by Left/Right Soundness of Membership (") ^ ref_entry "axm_left_in_sound" ^ ", " ^ ref_entry "axm_right_in_sound" ^ ": equal classes have the same elements and belong to the same classes), Class Extensionality (" ^ ref_entry "thm_extensionality" ^ (": " ^ htCode ("(" ^ gForAll ^ "(z:Class)((z" ^ gElementOf ^ "X)" ^ gLongLeftRightArrow ^ "(z" ^ gElementOf ^ "Y))) " ^ gRightwardsArrow ^ " (X=Y)") ^ "), and Intensionality (") ^ ref_entry "thm_intensionality" ^ ").",
   "symbols/eq-pred.html",
   [tbl_entry ("axm_left_in_sound", ("Left " ^ gElementOf ^ "-Soundness")), tbl_entry ("axm_right_in_sound", ("Right " ^ gElementOf ^ "-Soundness")), tbl_entry ("thm_extensionality", "Extensionality"), tbl_entry ("thm_intensionality", "Intensionality")]),
  ("sym-set-pred", "set / proper", "\\mathsf{set} / \\mathsf{proper}", "Unary Postfix Predicate Symbols (Defined)", sig_unary_pred,
   (htStrong ("[Defined] Formal Definition:") ^ " " ^ htCode (gForAll ^ "(X:Class)((X set) " ^ gLongLeftRightArrow ^ " (" ^ gThereExists ^ "(Y:Class)(X " ^ gElementOf ^ " Y)))") ^ " (") ^ ref_entry "def_is_set" ^ (": a class is a set iff it belongs to some class) and " ^ htCode (gForAll ^ "(K:Class)((K proper) " ^ gLongLeftRightArrow ^ " (" ^ gNotSign ^ "(K set)))") ^ " (") ^ ref_entry "def_is_proper_class" ^ ": a class is a proper class iff it is not a set).",
   "symbols/class-type.html",
   [tbl_entry ("def_is_set", "Set Predicate Def"), tbl_entry ("def_is_proper_class", "Proper Class Def")]),
  ("sym-emptyset-v", (gEmptySet ^ " / " ^ gMathScriptCapV ^ " / On / " ^ gGreekSmallOmega), "\\emptyset / \\mathcal{V} / \\mathbf{On} / \\omega", "0-ary Functional Symbols / Class Constants (Defined)", "Class.Expression (0-ary)  |  Class",
   (htStrong ("[Defined] Formal Definitions:") ^ " Empty set " ^ htCode (gEmptySet ^ " = {x | " ^ gUpTack ^ "}") ^ " (") ^ ref_entry "def_empty_set" ^ ("); Universal class of all sets " ^ htCode (gMathScriptCapV ^ " = {x | " ^ gDownTack ^ "}") ^ " (") ^ ref_entry "def_universal_class" ^ "); Class of all ordinals " ^ htCode ("On = {x | Ord(x)}") ^ " (" ^ ref_entry "def_class_of_ordinals" ^ ("); Smallest successor-inductive class/ordinal " ^ htCode (gForAll ^ "(x:Class)((x " ^ gElementOf ^ " " ^ gGreekSmallOmega ^ ") " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(Q:Class)(Ind(Q) " ^ gRightwardsArrow ^ " (x " ^ gElementOf ^ " Q))))") ^ " (") ^ ref_entry "def_inductive_class" ^ ").",
   "symbols/class-type.html",
   [tbl_entry ("def_empty_set", (gEmptySet ^ " Def")), tbl_entry ("def_universal_class", (gMathScriptCapV ^ " Def")), tbl_entry ("def_class_of_ordinals", "On Def"), tbl_entry ("def_inductive_class", (gGreekSmallOmega ^ " Def"))]),
  ("sym-class-ops", (gSubsetOfOrEqualTo ^ " / " ^ gUnion ^ " / " ^ gIntersection ^ " / " ^ gNAryUnion ^ " / " ^ gNAryIntersection ^ " / " ^ gMathScriptCapP), "\\subseteq / \\cup / \\cap / \\bigcup / \\bigcap / \\mathcal{P}", "Class Functional &amp; Predicate Symbols (Defined)", ("Class.Expression " ^ gRightwardsArrow ^ " Class.Expression  |  Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm/Class.Expression"),
   (htStrong ("[Defined] Formal Definitions:") ^ " Subclass " ^ htCode ("(X " ^ gSubsetOfOrEqualTo ^ " Y) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(z:Class)((z" ^ gElementOf ^ "X)" ^ gRightwardsArrow ^ "(z" ^ gElementOf ^ "Y))") ^ " (") ^ ref_entry "def_subclass" ^ ("); Unary union " ^ htCode (gNAryUnion ^ "X = {z | " ^ gThereExists ^ "(y:Class)((z" ^ gElementOf ^ "y)" ^ gLogicalAnd ^ "(y" ^ gElementOf ^ "X))}") ^ " (") ^ ref_entry "def_unary_union" ^ ("); Unary intersection " ^ htCode (gNAryIntersection ^ "X = {z | " ^ gForAll ^ "(y:Class)((y" ^ gElementOf ^ "X)" ^ gRightwardsArrow ^ "(z" ^ gElementOf ^ "y))}") ^ " (") ^ ref_entry "def_unary_intersection" ^ ("); Binary union " ^ htCode ("A " ^ gUnion ^ " B = {x | (x" ^ gElementOf ^ "A)" ^ gLogicalOr ^ "(x" ^ gElementOf ^ "B)}") ^ " (") ^ ref_entry "def_binary_union" ^ ("); Binary intersection " ^ htCode ("A " ^ gIntersection ^ " B = {x | (x" ^ gElementOf ^ "A)" ^ gLogicalAnd ^ "(x" ^ gElementOf ^ "B)}") ^ " (") ^ ref_entry "def_binary_intersection" ^ ("); Powerclass " ^ htCode (gMathScriptCapP ^ "(X) = {y | y " ^ gSubsetOfOrEqualTo ^ " X}") ^ " (") ^ ref_entry "axm_exponent" ^ ").",
   "symbols/class-type.html",
   [tbl_entry ("def_subclass", (gSubsetOfOrEqualTo ^ " Def")), tbl_entry ("axm_exponent", (gMathScriptCapP ^ " Axiom")), tbl_entry ("def_unary_union", (gNAryUnion ^ " Def")), tbl_entry ("def_unary_intersection", (gNAryIntersection ^ " Def")), tbl_entry ("def_binary_union", (gUnion ^ " Def")), tbl_entry ("def_binary_intersection", (gIntersection ^ " Def"))]),
  ("sym-family-multiword", "concentrated set values / flat proper values / family / set-valued / class-function / injective / function", "\\mathsf{concentrated\\ set\\ values} / \\mathsf{flat\\ proper\\ values} / \\mathsf{family} / \\mathsf{class\\text{-}function}", "Multi-Word &amp; Postfix Unary Predicate Symbols (Defined)", sig_unary_pred,
   (htStrong ("[Defined Indivisible Multi-Word &amp; Postfix Predicate Symbols] Formal Definitions:") ^ " In mathematical logic, a 1-ary predicate symbol is a single syntactic operator of formation signature " ^ htCode ("Class.Expression " ^ gRightwardsArrow ^ " Fm") ^ " regardless of whether its surface notation contains spaces or hyphens. Specifically, " ^ htCode ("(F concentrated set values)") ^ " (" ^ htCode ("TpSymbol \"concentrated set values\"") ^ ", ") ^ ref_entry "def_has_concentrated_values" ^ ") and " ^ htCode ("(F flat proper values)") ^ " (" ^ htCode ("TpSymbol \"flat proper values\"") ^ ", " ^ ref_entry "def_flat_values" ^ ") are each " ^ htStrong ("one single indivisible multi-word unary postfix predicate symbol") ^ " (NOT three separate word tokens), and Entry " ^ ref_entry "def_family" ^ (" defines " ^ htCode ("(F family) " ^ gLongLeftRightArrow ^ " ((F concentrated set values) " ^ gLogicalAnd ^ " (F flat proper values))") ^ ". Likewise " ^ htCode ("(F set-valued)") ^ " (") ^ ref_entry "def_is_set_valued" ^ "), " ^ htCode ("(F class-function)") ^ " (" ^ ref_entry "def_class_function" ^ "), " ^ htCode ("(F injective)") ^ " (" ^ ref_entry "def_injective_class_function" ^ "), and " ^ htCode ("(f function)") ^ " (" ^ ref_entry "def_set_function" ^ ") are single unary postfix predicate symbols.",
   "symbols/family-pred.html",
   [tbl_entry ("def_has_concentrated_values", "concentrated set values"), tbl_entry ("def_flat_values", "flat proper values"), tbl_entry ("def_family", "family"), tbl_entry ("def_is_set_valued", "set-valued"), tbl_entry ("def_class_function", "class-function"), tbl_entry ("def_injective_class_function", "injective"), tbl_entry ("def_set_function", "function")]),
  ("sym-conditionals", "IF..FI / simple_if / " ^ sIfDep, "\\mathbf{IF..FI} / \\mathsf{simple\\_if} / \\mathsf{if}_{\\mathsf{dep}}", "Conditional Functional Symbols (Defined)", ("Fm " ^ gMultiplicationSign ^ " Class " ^ gMultiplicationSign ^ " Class " ^ gRightwardsArrow ^ " Class  |  " ^ gGreekCapPi ^ "(b:Bool). T(b)"),
   (htStrong ("[Defined] Formal Definitions:") ^ " Class conditional " ^ htCode (gMathLeftWhiteSquareBracket ^ "IF " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " THEN A ELSE B FI" ^ gMathRightWhiteSquareBracket ^ " = {" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ " | (" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " " ^ gLogicalAnd ^ " (" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ gElementOf ^ "A)) " ^ gLogicalOr ^ " ((" ^ gNotSign ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLogicalAnd ^ " (" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ gElementOf ^ "B))}") ^ " where " ^ htCode (gNotSign ^ "(Enc(" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ ") " ^ gElementOf ^ " FV(" ^ gMathBoldSmallPsi ^ ":Fm))") ^ " (") ^ ref_entry "def_class_conditional" ^ ("); polymorphic " ^ htCode ("simple_if(T" ^ gLatinSubscriptSmallE ^ "," ^ gDownTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptOne ^ " " ^ gLogicalAnd ^ " simple_if(T" ^ gLatinSubscriptSmallE ^ "," ^ gUpTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptTwo) ^ " (") ^ ref_entry "thm_simple_conditional" ^ "); dependent " ^ htCodeOpen ^ sIfDep ^ ("(" ^ gDownTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptOne ^ " " ^ gLogicalAnd ^ " ") ^ sIfDep ^ ("(" ^ gUpTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptTwo ^ htCodeClose ^ " (") ^ ref_entry "thm_dependent_conditional" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("def_class_conditional", "IF-THEN-ELSE-FI"), tbl_entry ("thm_simple_conditional", "simple_if"), tbl_entry ("thm_dependent_conditional", "" ^ sIfDep ^ "")]),
  ("sym-quote-anti", (gSingleLeftPointingAngleQuotationMark ^ "..." ^ gSingleRightPointingAngleQuotationMark ^ " / " ^ gMathLeftWhiteSquareBracket ^ "..." ^ gMathRightWhiteSquareBracket ^ " / " ^ gLeftWhiteCurlyBracket ^ "..." ^ gRightWhiteCurlyBracket), "\\langle\\dots\\rangle / [\\![\\dots]\\!] / \\lbrace\\!\\!\\lvert\\dots\\rvert\\!\\!\\rbrace", "Kernel Quotation &amp; Antiquotation Operators (Primitive)", ("A " ^ gRightwardsArrow ^ " A.Expression  |  A.Expression " ^ gRightwardsArrow ^ " A"),
   (htStrong ("[Primitive / Undefinable Reflection Operators] Natural-Language Definition:") ^ " Explicit syntax quotation " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ "e" ^ gSingleRightPointingAngleQuotationMark) ^ " suspends evaluation of an expression " ^ htCode "e:A" ^ " and returns its syntactic AST object of type " ^ htCode "A.Expression" ^ " (e.g., " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallPhi ^ gSingleRightPointingAngleQuotationMark ^ " : Fm = Bool.Expression") ^ "). Antiquotation / evaluation " ^ htCode (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket) ^ " splices or evaluates a syntactic expression " ^ htCode "u:A.Expression" ^ " back into semantic level " ^ htCode "A" ^ ". Binder-variable splice " ^ htCode (gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket) ^ " injects a metavariable " ^ htCode "v:Variable" ^ " into a binding site."),
   "symbols/quotation.html",
   [tbl_entry ("def_class_conditional", "Quotation in Class Conditional"), tbl_entry ("axm_meta_instantiation", "Meta-Instantiation"), tbl_entry ("axm_meta_class_comprehension", "Comprehension Schema"), tbl_entry ("thm_loeb", ("L" ^ gLatinSmallOWithDiaeresis ^ "b's Theorem"))]),
  ("sym-enc-dec", ("Enc / Dec / Emb / " ^ gGreekSmallMu ^ "_A / eval"), "\\mathsf{Enc} / \\mathsf{Dec} / \\mathsf{Emb} / \\mu_A / \\mathsf{eval}", "Kernel Reflection &amp; Coding Symbols (Primitive)", ("A.Expression " ^ gRightwardsArrow ^ " Class  |  Type.Expression " ^ gRightwardsArrow ^ " Type"),
   (htStrong ("[Primitive / Undefinable Metatheoretic Operators] Natural-Language Definition:") ^ " " ^ htCode "Enc" ^ " is the injective G" ^ gLatinSmallOWithDiaeresis ^ "del-Dunaev coding mapping syntactic AST objects into MKTD1 classes; " ^ htCode "Dec" ^ " is its partial inverse decoding class codes back into syntax; " ^ htCode "Emb" ^ " embeds lower-level objects into higher sorts; " ^ htCode (gGreekSmallMu ^ "_A") ^ " / " ^ htCode "eval" ^ " interprets syntactic expressions into their semantic denotation in model/conglomerate " ^ htCode "A" ^ "."),
   "symbols/enc.html",
   [tbl_entry ("def_class_conditional", "Enc in FV guard"), tbl_entry ("rul_soundness_of_full_theory", ("Soundness of " ^ gMathSansSerifItalicCapF)), tbl_entry ("axm_meta_instantiation", "eval(A).Expression"), tbl_entry ("axm_meta_generalisation", "Generalisation")]),
  ("sym-fv-ffi", "FV / Ctx.FV / FFI / NFV", "\\mathsf{FV} / \\mathsf{Ctx.FV} / \\mathsf{FFI} / \\mathsf{NFV}", "Kernel Syntactic Hygiene Symbols (Primitive)", ("A.Expression " ^ gRightwardsArrow ^ " Class  |  A.Expression " ^ gMultiplicationSign ^ " Variable " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Bool"),
   (htStrong ("[Primitive Syntactic Hygiene Operators] Natural-Language Definition:") ^ " " ^ htCode "FV(e:A.Expression)" ^ " returns the class of encoded free variables occurring unbound in syntactic expression " ^ htCode "e" ^ " (strictly requiring " ^ htCode ".Expression" ^ " sort such as " ^ htCode "Fm" ^ " or " ^ htCode "Class.Expression" ^ ", never semantic " ^ htCode "Bool" ^ "). " ^ htCode ("FFI((t:X.Expression),x,(" ^ gMathBoldSmallPhi ^ ":Fm))") ^ " holds iff no free variable of " ^ htCode "t" ^ " becomes captured when substituted for free occurrences of " ^ htCode "x" ^ " in " ^ htCode gMathBoldSmallPhi ^ ". " ^ htCode ("NFV(X,x,(" ^ gMathBoldSmallBeta ^ ":Fm))") ^ " asserts that " ^ htCode "x:X" ^ " does not occur free in " ^ htCode (gMathBoldSmallBeta ^ ":Fm") ^ "."),
   "symbols/ffi-pred.html",
   [tbl_entry ("rul_forall_instantiation", "Forall Instantiation"), tbl_entry ("rul_forall_abstraction", "Forall Abstraction"), tbl_entry ("def_class_conditional", ("FV(" ^ gMathBoldSmallPsi ^ ":Fm")), tbl_entry ("axm_meta_generalisation", ("Ctx.FV(" ^ gGreekCapGamma)), tbl_entry ("axm_meta_class_comprehension", ("FFI((k:Class.Expression)," ^ gSingleLeftPointingAngleQuotationMark ^ "x" ^ gSingleRightPointingAngleQuotationMark ^ ",(" ^ gMathBoldSmallPhi ^ ":Fm)"))]),
  ("sym-binders", (gForAll ^ " / " ^ gThereExists ^ " / " ^ gThereExists ^ "! / ! / {x|" ^ gMathBoldSmallPhi ^ "} / " ^ gGreekSmallLamda ^ " / " ^ gGreekCapPi ^ " / " ^ gGreekCapSigma), "\\forall / \\exists / \\exists! / ! / \\{x\\mid\\varphi\\} / \\lambda / \\Pi / \\Sigma", "Variable-Binding Operators (Binders)", ("(Variable : Type) " ^ gMultiplicationSign ^ " Body " ^ gRightwardsArrow ^ " Term/Fm"),
   (htStrong ("[Primitive &amp; Defined Binders] Formal &amp; Natural-Language Definitions:") ^ " Universal " ^ htCode (gForAll ^ "(x:A)," ^ gMathBoldSmallPhi) ^ " and Existential " ^ htCode (gThereExists ^ "(x:A)," ^ gMathBoldSmallPhi) ^ " are primitive quantifiers governed by FI/FA/EI/EA (") ^ ref_entry "rul_forall_instantiation" ^ ", " ^ ref_entry "rul_exists_instantiation" ^ ", " ^ ref_entry "rul_forall_abstraction" ^ ", " ^ ref_entry "rul_exists_abstraction" ^ ("); Bounded quantifiers are defined macros: " ^ htCode (gForAll ^ "(x" ^ gElementOf ^ "Y)," ^ gMathBoldSmallPhi ^ " " ^ gIdenticalTo ^ " " ^ gForAll ^ "(x:Class),((x" ^ gElementOf ^ "Y)" ^ gRightwardsArrow ^ gMathBoldSmallPhi ^ ")") ^ " and " ^ htCode (gThereExists ^ "(x" ^ gElementOf ^ "Y)," ^ gMathBoldSmallPhi ^ " " ^ gIdenticalTo ^ " " ^ gThereExists ^ "(x:Class),((x" ^ gElementOf ^ "Y)" ^ gLogicalAnd ^ gMathBoldSmallPhi ^ ")") ^ "; At-most-one " ^ htCode ("!(x:A)," ^ gMathBoldSmallPhi) ^ " (") ^ ref_entry "def_at_most_one_binder" ^ (") and Unique existence " ^ htCode (gThereExists ^ "!(x:A)," ^ gMathBoldSmallPhi ^ " " ^ gLongLeftRightArrow ^ " (" ^ gThereExists ^ "(x:A)," ^ gMathBoldSmallPhi ^ ")" ^ gLogicalAnd ^ "(!(x:A)," ^ gMathBoldSmallPhi ^ ")") ^ " (") ^ ref_entry "def_exists_unique_binder" ^ (") are defined; Class comprehension " ^ htCode ("{x|" ^ gMathBoldSmallPhi ^ "}") ^ " (" ^ gGreekSmallKappa ^ "-binder) is the primitive class-forming binder governed by ") ^ ref_entry "rul_class_comprehension" ^ " / " ^ ref_entry "axm_meta_class_comprehension" ^ ("; " ^ htCode gGreekCapSigma ^ " (") ^ ref_entry "thm_sigma_model" ^ (") and " ^ htCode (gGreekCapPi ^ " / " ^ gGreekSmallLamda) ^ " (") ^ ref_entry "thm_sigma_model" ^ ") are defined over set-valued families.",
   "symbols/binders.html",
   [tbl_entry ("rul_forall_instantiation", (gForAll ^ " Rules")), tbl_entry ("rul_exists_instantiation", (gThereExists ^ " Rules")), tbl_entry ("thm_sigma_model", (gGreekCapSigma ^ " Type")), tbl_entry ("thm_sigma_model", (gGreekCapPi ^ " &amp; " ^ gGreekSmallLamda)), tbl_entry ("def_at_most_one_binder", "! Def"), tbl_entry ("def_exists_unique_binder", (gThereExists ^ "! Def")), tbl_entry ("axm_meta_class_comprehension", ("{x|" ^ gMathBoldSmallPhi ^ "} Schema"))])
];

val structured_types_rows : (string * string * string * string * string * (string * string) list * (string * string) list * (string * string) list * (string * string) list * (string * string) list) list = [
  ("type-class", "Class", "\\mathsf{Class}", ("Huge_Col (Default Object Type; Constant-True Conglomerate " ^ gGreekSmallLamda ^ "(C:Class). " ^ gDownTack ^ ")"),
   "symbols/class-type.html",
   [tbl_entry ("axm_discourse_non_empty", "Non-emptiness"), tbl_entry ("rul_class_comprehension", "Class Equality")],
   [tbl_entry ("def_empty_set", gEmptySet), tbl_entry ("def_universal_class", "V"), tbl_entry ("axm_meta_class_comprehension", ("Comprehension {x|" ^ gMathBoldSmallPhi ^ "}"))],
   [tbl_entry ("rul_class_comprehension", ("Membership x " ^ gElementOf ^ " Y")), tbl_entry ("axm_size_limitation", "Global Choice")],
   [tbl_entry ("axm_meta_class_comprehension", (gGreekSmallKappa ^ "-Beta: k " ^ gElementOf ^ " {x|" ^ gMathBoldSmallPhi ^ "} " ^ gLeftRightDoubleArrow ^ " (k set) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallPhi ^ "[k/x]"))],
   [tbl_entry ("rul_class_comprehension", ("Extensionality: " ^ gForAll ^ "z(z" ^ gElementOf ^ "X " ^ gLeftRightDoubleArrow ^ " z" ^ gElementOf ^ "Y) " ^ gRightwardsArrow ^ " X=Y"))]),
  ("type-bool", "Bool  (Truth)", "\\mathsf{Bool}", "Small_Col / Huge_Col (Two-Element Truth Value Type)",
   "symbols/bool-sort.html",
   [tbl_entry ("axm_prop_weakening", "Propositional Basis"), tbl_entry ("def_class_conditional", "Bool Formation")],
   [tbl_entry ("axm_prop_ex_falso", (gDownTack ^ " / true")), tbl_entry ("axm_prop_neg_intro", (gUpTack ^ " / false"))],
   [tbl_entry ("thm_dependent_conditional", "simple_if"), tbl_entry ("thm_dependent_conditional", "" ^ sIfDep ^ " Dependent Elim")],
   [tbl_entry ("thm_dependent_conditional", ("simple_if(" ^ gDownTack ^ ")=t" ^ gSubscriptOne ^ ", simple_if(" ^ gUpTack ^ ")=t" ^ gSubscriptTwo)), ((entries_page ^ "#") ^ "thm_dependent_conditional", "" ^ ref_entry "thm_dependent_conditional" ^ " (" ^ sIfDep ^ ("(" ^ gDownTack ^ ")=t" ^ gSubscriptOne ^ ", ") ^ sIfDep ^ ("(" ^ gUpTack ^ ")=t" ^ gSubscriptTwo ^ ")"))],
   [tbl_entry ("axm_prop_neg_intro", "Two-Valued Exhaustiveness / DNE")]),
  ("type-fm", "Fm  (= Bool.Expression)", "\\mathsf{Fm}", "Huge_Col (Syntactic Formula Expression Type; UExpression TTruth)",
   "symbols/fm-sort.html",
   [tbl_entry ("rul_soundness_of_full_theory", "Syntactic Formula Sort"), tbl_entry ("axm_meta_instantiation", "Fm Quantification")],
   [tbl_entry ("thm_simple_conditional", ("Quotation " ^ gSingleLeftPointingAngleQuotationMark ^ "..." ^ gSingleRightPointingAngleQuotationMark ^ " : Fm")), tbl_entry ("axm_meta_generalisation", (gSingleLeftPointingAngleQuotationMark ^ gForAll ^ "(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ gSingleRightPointingAngleQuotationMark))],
   [tbl_entry ("thm_simple_conditional", ("Antiquotation " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " &amp; FV(" ^ gMathBoldSmallPsi ^ ":Fm")), tbl_entry ("rul_soundness_of_full_theory", ("Soundness " ^ gMathLeftWhiteSquareBracket ^ gGreekSmallPsi ^ gMathRightWhiteSquareBracket))],
   [tbl_entry ("axm_meta_instantiation", ("let v = t in " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket)), tbl_entry ("axm_meta_class_comprehension", "Substitution under FFI")],
   [tbl_entry ("stm_base_subtheory_of_full", "Injectivity of Enc on Fm")]),
  ("type-sigma", (gGreekCapSigma ^ "(a:A), B(a)"), "\\Sigma(a:A), B(a)", "Dependent Sum Conglomerate / Pair Type (" ^ ref_entry "thm_sigma_model" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("thm_sigma_model", (gGreekCapSigma ^ " Formation over Family B"))],
   [tbl_entry ("thm_sigma_model", ("Dependent Pair " ^ gMathLeftAngleBracket ^ "a, b" ^ gMathRightAngleBracket ^ " : " ^ gGreekCapSigma ^ "(a:A), B(a"))],
   [tbl_entry ("thm_sigma_model", "Projections fst(p) : A, snd(p) : B(fst(p)")],
   [tbl_entry ("thm_sigma_model", (gGreekCapSigma ^ "-Beta: fst(" ^ gMathLeftAngleBracket ^ "a,b" ^ gMathRightAngleBracket ^ ")=a " ^ gLogicalAnd ^ " snd(" ^ gMathLeftAngleBracket ^ "a,b" ^ gMathRightAngleBracket ^ ")=b"))],
   [tbl_entry ("thm_sigma_model", (gGreekCapSigma ^ "-Eta: " ^ gMathLeftAngleBracket ^ "fst(p), snd(p)" ^ gMathRightAngleBracket ^ " = p"))]),
  ("type-pi", (gGreekCapPi ^ "(a:A), B(a)"), "\\Pi(a:A), B(a)", "Dependent Product Conglomerate / Function Type (" ^ ref_entry "thm_pi_predicate_model" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("thm_pi_predicate_model", (gGreekCapPi ^ " Formation over Family B"))],
   [tbl_entry ("thm_pi_predicate_model", ("Lambda " ^ gGreekSmallLamda ^ "(a:A). t(a) : " ^ gGreekCapPi ^ "(a:A), B(a"))],
   [tbl_entry ("def_value_at_arg", "Evaluation valOf(f, a"), tbl_entry ("thm_pi_predicate_model", "Application f(a) : B(a")],
   [tbl_entry ("thm_pi_predicate_model", (gGreekCapPi ^ "-Beta: (" ^ gGreekSmallLamda ^ "(a:A). t(a))(x) = t(x"))],
   [tbl_entry ("thm_pi_predicate_model", (gGreekCapPi ^ "-Eta: (" ^ gGreekSmallLamda ^ "(a:A). f(a)) = f"))]),
  ("type-nat-omega", ("Nat  /  " ^ gGreekSmallOmega), "\\mathsf{Nat} / \\omega", "Peano Natural Numbers / Smallest Successor-Inductive Ordinal (" ^ ref_entry "def_natural_number_models" ^ ", " ^ ref_entry "def_omega" ^ ")",
   "symbols/class-type.html",
   [tbl_entry ("def_inductive_class", "Ind Predicate"), tbl_entry ("def_omega", (gGreekSmallOmega ^ " Def")), tbl_entry ("axm_omega_is_set", ("Axiom of Infinity: " ^ gGreekSmallOmega ^ " set"))],
   [tbl_entry ("def_natural_number_models", ("0 = " ^ gEmptySet ^ ", n+1 = n " ^ gUnion ^ " {n}")), tbl_entry ("thm_omega_inductive", ("Ind(" ^ gGreekSmallOmega))],
   [tbl_entry ("def_omega", (gSubsetOfOrEqualTo ^ "-Minimality / Peano Induction: Ind(Q) " ^ gRightwardsArrow ^ " " ^ gGreekSmallOmega ^ " " ^ gSubsetOfOrEqualTo ^ " Q"))],
   [tbl_entry ("def_natural_number_models", "Peano Recursion Base &amp; Step")],
   [tbl_entry ("thm_omega_in_ordinals", (gGreekSmallOmega ^ " " ^ gElementOf ^ " On: Ordinal Extensionality"))]),
  ("type-meta-sorts", "Ctx / Theory / Stmt / Prf / Variable / Type", "\\mathsf{Ctx}, \\mathsf{Theory}, \\mathsf{Stmt}, \\mathsf{Prf}, \\mathsf{Variable}, \\mathsf{Type}", "Kernel Metatheoretic &amp; Reflection Sorts",
   "symbols/theory-sort.html",
   [tbl_entry ("rul_soundness_of_full_theory", "Sequent &amp; Theory Sorts"), tbl_entry ("axm_meta_instantiation", "Type, Ctx, Variable Sorts")],
   [tbl_entry ("stm_base_subtheory_of_full", ("Sequent (" ^ gMathSansSerifItalicCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi))],
   [tbl_entry ("rul_soundness_of_full_theory", ("Soundness of " ^ gMathSansSerifItalicCapF)), tbl_entry ("axm_meta_conecessitation", "CoNecessitation")],
   [tbl_entry ("axm_meta_instantiation", "eval(A) Type Evaluation")],
   [tbl_entry ("thm_loeb", ("L" ^ gLatinSmallOWithDiaeresis ^ "b")), tbl_entry ("thm_second_incompleteness", ("G" ^ gLatinSmallOWithDiaeresis ^ "del 2nd Incompleteness"))])
];

val structured_variables_rows : (string * string * string * string * string * string * string * (string * string) list) list = [
  ("var-formula-greek", (gMathBoldSmallAlpha ^ ", " ^ gMathBoldSmallBeta ^ ", " ^ gMathBoldSmallGamma ^ ", " ^ gMathBoldSmallPhi ^ ", " ^ gMathBoldSmallPsi ^ ", " ^ gMathBoldSmallChi), "\\boldsymbol{\\alpha}, \\boldsymbol{\\beta}, \\boldsymbol{\\gamma}, \\boldsymbol{\\varphi}, \\boldsymbol{\\psi}, \\boldsymbol{\\chi}",
   "Syntactic Formula Variables (Greek Letters)", "Fm  (= Bool.Expression)",
   ("Greek letters are strictly reserved for syntactic formulas of type Fm (= Bool.Expression), NEVER semantic Bool. Because they have type Fm, free-variable operators FV(" ^ gMathBoldSmallPsi ^ ":Fm) and substitution guards FFI((t:X.Expression), x, (" ^ gMathBoldSmallPhi ^ ":Fm)) are well-typed on them."),
   "symbols/formula-metavariables.html",
   [tbl_entry ("axm_prop_weakening", (gMathBoldSmallAlpha ^ ", " ^ gMathBoldSmallBeta)), tbl_entry ("rul_forall_instantiation", (gMathBoldSmallPhi ^ ":Fm")), tbl_entry ("thm_simple_conditional", (gMathBoldSmallPsi ^ ":Fm in FV(" ^ gMathBoldSmallPsi ^ ":Fm")), tbl_entry ("axm_meta_class_comprehension", (gMathBoldSmallPhi ^ ":Fm in FFI"))]),
  ("var-set-lowercase", "x, y, z, a, b, c, u, w", "x, y, z, a, b, c, u, w",
   "Lowercase Class Variables (Set-Intended Class Variables)", "Class  (or Class.Expression when quoted)",
   "Class variables (having binder, bound, or free occurrences; note that a Class itself cannot be free or bound) of default type Class that typically range over elements of classes (and hence sets by " ^ ref_entry "def_is_set" ^ "). Always typed as ': Class', never ': Set'.",
   "symbols/variables.html",
   [tbl_entry ("rul_class_comprehension", "Extensionality"), tbl_entry ("def_is_set", "Sethood"), tbl_entry ("axm_meta_class_comprehension", "Comprehension Bound Variable")]),
  ("var-class-uppercase", "A, B, C, K, Q, X, Y, Z", "A, B, C, K, Q, X, Y, Z",
   "Uppercase Object Variables (General Class / Conglomerate Variables)", "Class  |  Type  |  Prop",
   "Variables ranging over arbitrary classes (including proper classes such as V, On), successor-inductive classes Q (" ^ ref_entry "def_omega" ^ "), or conglomerate types A : Type (" ^ ref_entry "axm_meta_instantiation" ^ ").",
   "symbols/variables.html",
   [tbl_entry ("def_subclass", ("Subclass A " ^ gSubsetOfOrEqualTo ^ " B")), tbl_entry ("thm_simple_conditional", "Branches A, B : Class"), tbl_entry ("def_omega", "Ind(Q"), tbl_entry ("axm_meta_instantiation", "A : Type")]),
  ("var-func-family", "F, R, f, g, s", "F, R, f, g, s",
   "Relation, Family &amp; Class-Function Variables", ("Class  |  Family  |  " ^ gGreekCapPi ^ "(a:A), B(a)"),
   "Variables denoting relations, set-valued families, class-functions, or dependent functions.",
   "symbols/variables.html",
   [tbl_entry ("def_value_at_arg", "valOf(F, x"), tbl_entry ("def_class_function", "family(F"), tbl_entry ("def_injective_class_function", "class-function(F")]),
  ("var-meta-syntax", "v, k, t", "v, k, t",
   "Syntactic Variable-Name &amp; Term-Expression Variables", "Variable  |  Name  |  Class.Expression  |  eval(A).Expression",
   "Metatheoretic variables ranging over syntactic variable identifiers (v : Variable, x : Name) and object-language term expressions (k : Class.Expression, t : eval(A).Expression).",
   "symbols/variable-sort.html",
   [tbl_entry ("thm_simple_conditional", "v : Variable"), tbl_entry ("axm_meta_instantiation", "t : eval(A).Expression"), tbl_entry ("axm_meta_class_comprehension", "k : Class.Expression")]),
  ("var-dep-branches", sTe ^ ", " ^ st1 ^ ", " ^ st2, "T_{e}, t_{1}, t_{2}",
   "Subscripted Type-Family &amp; Conditional Branch Variables", ("Type  |  (Bool " ^ gRightwardsArrow ^ " Type)  |  " ^ gMathLeftWhiteSquareBracket) ^ sTe ^ gMathRightWhiteSquareBracket,
   "Type-expression / family parameter " ^ sTe ^ " and true/false branch witnesses " ^ st1 ^ ", " ^ st2 ^ " in simple_if (" ^ ref_entry "thm_dependent_conditional" ^ ") and " ^ sIfDep ^ " (" ^ ref_entry "thm_dependent_conditional" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("thm_dependent_conditional", "simple_if"), tbl_entry ("thm_dependent_conditional", "" ^ sIfDep ^ "")]),
  ("var-ctx-theory", (gGreekCapGamma ^ ", G, " ^ gMathSansSerifItalicCapT ^ ", " ^ gMathSansSerifItalicCapF ^ ", " ^ gMathSansSerifItalicCapE ^ ", " ^ gMathSansSerifItalicCapW), "\\Gamma, G, \\mathcal{T}, \\mathcal{F}, \\mathcal{E}, \\mathcal{W}",
   "Sequent Context &amp; Formal Theory Variables/Constants", "Ctx  |  Ctx.Expression  |  Theory",
   ("Context variables (" ^ gGreekCapGamma ^ " : Ctx, G : Ctx.Expression) and formal theories: r.e. base theory " ^ gMathSansSerifItalicCapT ^ ", non-r.e. theory of the intended model " ^ gMathSansSerifItalicCapF ^ ", unspecified elementary metatheory " ^ gMathSansSerifItalicCapE ^ " " ^ gElementOf ^ " {I") ^ sSigma1 ^ (", PA, " ^ gMathSansSerifItalicCapT ^ ", NBG, MK}, and arbitrary theory " ^ gMathSansSerifItalicCapW ^ "."),
   "symbols/theory-sort.html",
   [tbl_entry ("rul_soundness_of_full_theory", (gMathSansSerifItalicCapT ^ ", " ^ gMathSansSerifItalicCapF)), tbl_entry ("axm_meta_instantiation", (gMathSansSerifItalicCapW ^ ", G:Ctx.Expression")), tbl_entry ("thm_loeb", (gMathSansSerifItalicCapE ^ ", " ^ gMathSansSerifItalicCapT ^ " in L" ^ gLatinSmallOWithDiaeresis ^ "b")), tbl_entry ("thm_second_incompleteness", "2nd Incompleteness")])
];

fun render_link_chips links =
  String.concatWith " &middot; " (List.map (fn (h, lbl) =>
    htAA [htAttr "href" h, htAttr "class" "sym-link"] lbl
  ) links);

fun render_three_structured_tables () =
  let
    val sym_rows_html = String.concat (List.map (fn (row_id, sym_u, sym_l, kind, mtype, expl, ppage, def_links) =>
      let
        val sym_a = trim_spaces (unicode_str_to_ansii sym_u)
      in
      "          " ^ htTrA [htAttr "id" row_id, htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (html_escape sym_u)) ^ "\n              " ^ htDivA [htAttr "class" "formula-latex"] ("\\(\\href{" ^ ppage ^ "}{" ^ sym_l ^ "}\\)") ^ "\n              " ^ htDivA [htAttr "class" "formula-ansii"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (htCode (html_escape sym_a))) ^ "\n            ") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htSpanA [htAttr "class" "badge badge-def"] kind) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape mtype)) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (expl ^ " (" ^ htAA [htAttr "href" ppage, htAttr "class" "sym-link"] "Page" ^ ")") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips def_links) ^ "\n          ") ^ "\n"
      end
    ) structured_symbols_rows)

    val type_rows_html = String.concat (List.map (fn (row_id, ty_u, ty_l, mtype, ppage, form_l, intro_l, elim_l, comp_l, uniq_l) =>
      let
        val ty_a = trim_spaces (unicode_str_to_ansii ty_u)
      in
      "          " ^ htTrA [htAttr "id" row_id, htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (html_escape ty_u)) ^ "\n              " ^ htDivA [htAttr "class" "formula-latex"] ("\\(\\href{" ^ ppage ^ "}{" ^ ty_l ^ "}\\)") ^ "\n              " ^ htDivA [htAttr "class" "formula-ansii"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (htCode (html_escape ty_a))) ^ "\n            ") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape mtype) ^ " (" ^ htAA [htAttr "href" ppage, htAttr "class" "sym-link"] ("Symbol Page") ^ ")") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips form_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips intro_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips elim_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips comp_l) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips uniq_l) ^ "\n          ") ^ "\n"
      end
    ) structured_types_rows)

    val var_rows_html = String.concat (List.map (fn (row_id, var_u, var_l, cat, mtype, expl, ppage, use_links) =>
      let
        val var_a = trim_spaces (unicode_str_to_ansii var_u)
      in
      "          " ^ htTrA [htAttr "id" row_id, htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num formula-cell"] ("\n              " ^ htDivA [htAttr "class" "formula-unicode"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (html_escape var_u)) ^ "\n              " ^ htDivA [htAttr "class" "formula-latex"] ("\\(\\href{" ^ ppage ^ "}{" ^ var_l ^ "}\\)") ^ "\n              " ^ htDivA [htAttr "class" "formula-ansii"] (htAA [htAttr "href" ppage, htAttr "class" "sym-link"] (htCode (html_escape var_a))) ^ "\n            ") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htSpanA [htAttr "class" "badge badge-thm"] cat) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (htCode (html_escape mtype)) ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (expl ^ " (" ^ htAA [htAttr "href" ppage, htAttr "class" "sym-link"] ("Symbol Page") ^ ")") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] (render_link_chips use_links) ^ "\n          ") ^ "\n"
      end
    ) structured_variables_rows)
  in
    "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbol-architecture"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("0. Formal Logic Architecture of Symbols: Functional Symbols, Predicate Symbols, Binders &amp; Syntactic Types") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Standard mathematical logic (Mendelson, Enderton, Shoenfield, Rautenberg, Bourbaki) and logical framework (Edinburgh LF) classification of symbols in " ^ htStrong "MKTD1-system" ^ " and " ^ htStrong "MKTD2-system" ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "note-box", htAttr "style" "margin-bottom: 1.5rem; line-height: 1.65;"] ("\n      " ^ htUlA [htAttr "style" "margin: 0.25rem 0; padding-left: 1.35rem;"] ("\n        " ^ htLi (htStrong ("What a Symbol Is in Formal Logic (vs. Whitespace Lexemes)") ^ ": In mathematical logic, a " ^ htEm "symbol" ^ " of a formal language is an atomic syntactic constructor of the abstract syntax tree (AST) with a fixed arity and syntactic formation signature &mdash; " ^ htStrong "not" ^ " merely a whitespace-delimited English word. Consequently, multi-word postfix predicates such as " ^ htCode ("concentrated set values") ^ " (AST constructor " ^ htCode ("TpSymbol \"concentrated set values\"") ^ ", Entry " ^ ref_entry "def_has_concentrated_values" ^ ") and " ^ htCode ("flat proper values") ^ " (AST constructor " ^ htCode ("TpSymbol \"flat proper values\"") ^ ", Entry " ^ ref_entry "def_flat_values" ^ ("), which define " ^ htCode ("(F family) " ^ gLongLeftRightArrow ^ " ((F concentrated set values) " ^ gLogicalAnd ^ " (F flat proper values))") ^ " in Entry ") ^ ref_entry "def_family" ^ ", are each " ^ htStrong ("one single indivisible unary predicate symbol") ^ ", tokenized and hyperlinked as a single unit across Unicode, LaTeX, and ASCII.") ^ "\n" ^ ("        " ^ htLi (htStrong ("Syntactic Formation Types vs. Semantic Interpretation Types") ^ ": Every symbol carries two complementary type signatures: (1) its " ^ htStrong ("Syntactic Formation Type (Arity / AST Sort Signature)") ^ " specifying how it constructs a syntactic term or formula (e.g., " ^ htCode ("Class.Expression " ^ gRightwardsArrow ^ " Class.Expression") ^ " for a unary functional symbol, " ^ htCode ("Class.Expression " ^ gRightwardsArrow ^ " Fm") ^ " for a unary predicate symbol, " ^ htCode ("Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm") ^ " for a binary logical connective, and " ^ htCode ("Variable " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Class.Expression") ^ " for the class comprehension binder " ^ htCode ("{x | " ^ gMathBoldSmallPhi ^ "}") ^ "), and (2) its " ^ htStrong ("Semantic Interpretation Type") ^ " under Tarski valuation " ^ htCode (gMathLeftWhiteSquareBracket ^ gMiddleDot ^ gMathRightWhiteSquareBracket) ^ " (e.g., " ^ htCode ("Class " ^ gRightwardsArrow ^ " Class") ^ " or " ^ htCode ("Class " ^ gRightwardsArrow ^ " Bool") ^ ").") ^ "\n") ^ ("        " ^ htLi (htStrong ("The Four Non-Variable Symbol Classes") ^ ": (a) " ^ htStrong ("Functional Symbols") ^ " (0-ary constants " ^ htCode (gEmptySet ^ ", " ^ gMathScriptCapV ^ ", On, " ^ gGreekSmallOmega ^ " : Class.Expression") ^ "; unary/binary/mixfix term constructors " ^ htCode (gMathScriptCapP ^ "(X), " ^ gNAryUnion ^ "X, " ^ gNAryIntersection ^ "X, Dom(F), A" ^ gUnion ^ "B, A" ^ gIntersection ^ "B, F(x), f[A], {a}, {a,b}, (A,B), |C|, Restrict(F,A), TransfiniteRec(G)") ^ "); (b) " ^ htStrong ("Predicate Symbols") ^ " (primitive " ^ htCode (gElementOf ^ ", =") ^ " and defined prefix/infix/postfix relation constructors " ^ htCode (gSubsetOfOrEqualTo ^ ", " ^ sLessEq ^ ", " ^ gPrecedes ^ ", set, proper, singleton, set-valued, concentrated set values, flat proper values, family, class-function, injective, function, Tr, Ord, Card, Ind, Hereditary, Powerful, Pairful, Tight, universe") ^ " producing formulas in " ^ htCode "Fm" ^ "); (c) " ^ htStrong ("Logical Connectives") ^ " (" ^ htCode (gNotSign ^ ", " ^ gLogicalAnd ^ ", " ^ gLogicalOr ^ ", " ^ gEmDash ^ gRightwardsArrow ^ ", " ^ gLongLeftRightArrow ^ ", " ^ gDownTack ^ ", " ^ gUpTack) ^ " on " ^ htCode "Fm" ^ "); and (d) " ^ htStrong ("Variable-Binding Operators (Binders)") ^ " (quantifiers " ^ htCode (gForAll ^ ", " ^ gThereExists ^ ", " ^ gThereExists ^ "!, !") ^ ", class comprehension " ^ htCode ("{x | " ^ gMathBoldSmallPhi ^ "}") ^ ", descriptors " ^ htCode (gGreekSmallIota ^ ", " ^ gGreekSmallEpsilon) ^ ", abstraction " ^ htCode (gGreekSmallLamda ^ ", " ^ gGreekCapPi ^ ", " ^ gGreekCapSigma) ^ ", and explicit substitution " ^ htCode ("let v = t in " ^ gMathBoldSmallPhi) ^ ").") ^ "\n") ^ "      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbols-table"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("1. Kernel &amp; Object Symbols Table (Constants, Functions, Predicates, Connectives &amp; Binders)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Structured by Symbol Kind, Metatype/Signature, Semantic Explanation in MKTD1-system and MKTD2-system, and Direct Hyperlinks to Defining Axioms &amp; Definitions.") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htTh "Symbol" ^ "\n            " ^ htTh ("Symbol Kind") ^ "\n            " ^ htTh ("Metatype / Signature") ^ "\n            " ^ htTh ("Kernel Meaning &amp; Semantics") ^ "\n            " ^ htTh ("Defining Axioms, Rules &amp; Definitions") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ sym_rows_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "types-table"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("2. Types, Conglomerates &amp; Kernel Sorts Table (Formation, Intro, Elim, Computation &amp; Uniqueness Rules)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Structured type-theoretically: each conglomerate type or syntactic sort is indexed with hyperlinks to its Formation, Introduction, Elimination, Computation (&beta;), and Uniqueness (&eta;/Extensionality) rules.") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htTh ("Type / Sort") ^ "\n            " ^ htTh ("Metatype / Conglomerate Meaning") ^ "\n            " ^ htTh "Formation" ^ "\n            " ^ htTh ("Introduction (Constructors)") ^ "\n            " ^ htTh ("Elimination (Destructors)") ^ "\n            " ^ htTh ("Computation (&beta;)") ^ "\n            " ^ htTh ("Uniqueness (&eta; / Ext)") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ type_rows_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "variables-table"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("3. Variables &amp; Metavariables Table (Sorts, Free-Variable Hygiene &amp; Scoping Conventions)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Structured by Variable Category, Default Type/Metatype (e.g., Greek letters strictly have type " ^ htCode ("Fm = Bool.Expression") ^ ", never " ^ htCode "Bool" ^ "), Hygiene Rules (" ^ htCode "FV" ^ ", " ^ htCode "NFV" ^ ", " ^ htCode "FFI" ^ "), and Canonical Entries.") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htTh "Variables" ^ "\n            " ^ htTh ("Variable Category") ^ "\n            " ^ htTh ("Metatype / Default Type") ^ "\n            " ^ htTh ("Scoping &amp; Free-Variable (FV / FFI) Semantics") ^ "\n            " ^ htTh ("Canonical Entries") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ var_rows_html ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  end;

(* Explicit Formal Definition or Natural-Language Primitive Specification for every token *)
fun symbol_formal_or_natural_def (sym: string, href: string, desc: string) : string =
  (* [WHY] an if-chain, not a case: the keys are built from named characters (unicodedefs.ML) *)
    if sym = gElementOf then (
        (htStrong ("[Primitive / Undefinable] Natural-Language Definition:") ^ " Binary class-membership relation (" ^ gLeftDoubleQuotationMark ^ "class " ^ htCode "x" ^ " is an element/member of class " ^ htCode "Y" ^ gRightDoubleQuotationMark ^ "). Undefinable primitive at the root of the class-theoretic ontology; governed by Class Comprehension (") ^ ref_entry "rul_class_comprehension" ^ " / " ^ ref_entry "axm_meta_class_comprehension" ^ "), Sethood (" ^ ref_entry "def_is_set" ^ "), and Extensionality (" ^ ref_entry "thm_extensionality" ^ "). Never used for typing (use " ^ htCode ":" ^ ")."
    ) else if sym = gNotAnElementOf then (
        (htStrong ("[Defined Relation] Natural-Language &amp; Formal Definition:") ^ " Negated class membership relation (" ^ gLeftDoubleQuotationMark ^ "class " ^ htCode "x" ^ " is not an element of class " ^ htCode "Y" ^ gRightDoubleQuotationMark ^ "), defined as " ^ htCode ("(x " ^ gNotAnElementOf ^ " Y) " ^ gLongLeftRightArrow ^ " " ^ gNotSign ^ "(x " ^ gElementOf ^ " Y)") ^ ".")
    ) else if sym = "=" then (
        (htStrong ("[Primitive / Extensional] Natural-Language Definition:") ^ " Identity relation (" ^ gLeftDoubleQuotationMark ^ htCode "X" ^ " and " ^ htCode "Y" ^ " denote the same object" ^ gRightDoubleQuotationMark ^ "); on classes, characterized by Left/Right " ^ gElementOf ^ "-Soundness (") ^ ref_entry "axm_left_in_sound" ^ ", " ^ ref_entry "axm_right_in_sound" ^ ("), Extensionality " ^ htCode ("(" ^ gForAll ^ "(z:Class)((z" ^ gElementOf ^ "X)" ^ gLongLeftRightArrow ^ "(z" ^ gElementOf ^ "Y)))" ^ gRightwardsArrow ^ "(X=Y)") ^ " (") ^ ref_entry "thm_extensionality" ^ "), and Intensionality (" ^ ref_entry "thm_intensionality" ^ ")."
    ) else if sym = gNotEqualTo then (
        (htStrong ("[Defined Relation] Natural-Language &amp; Formal Definition:") ^ " Negated identity relation (" ^ gLeftDoubleQuotationMark ^ htCode "X" ^ " and " ^ htCode "Y" ^ " denote distinct objects" ^ gRightDoubleQuotationMark ^ "), defined as " ^ htCode ("(X " ^ gNotEqualTo ^ " Y) " ^ gLongLeftRightArrow ^ " " ^ gNotSign ^ "(X = Y)") ^ ".")
    ) else if sym = ":" then (
        (htStrong ("[Primitive Kernel Judgment] Natural-Language Definition:") ^ " Typing / conglomerate sort annotation (" ^ gLeftDoubleQuotationMark ^ "term or variable " ^ htCode "t" ^ " has type/conglomerate " ^ htCode "A" ^ gRightDoubleQuotationMark ^ "). Each type " ^ htCode ("A : Type") ^ " is a predicate on the conglomerate of all classes; " ^ htCode "Class" ^ " is the constant-true predicate " ^ htCode (gGreekSmallLamda ^ "(C:Class)." ^ gDownTack) ^ ".")
    ) else if sym = gDownTack then (
        (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Verum / logical truth constant (" ^ gLeftDoubleQuotationMark ^ "the unconditionally true proposition / canonical truth value in " ^ htCode "Bool" ^ gRightDoubleQuotationMark ^ "), postulated as a theorem by Axiom A13 (" ^ htCodeOpen) ^ ref_entry "axm_prop_verum" ^ (": " ^ gDownTack ^ htCodeClose ^ ").")
    ) else if sym = gUpTack then (
        (htStrong ("[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:") ^ " Falsum / logical absurdity (" ^ gLeftDoubleQuotationMark ^ "the unconditionally false proposition / canonical false value in " ^ htCode "Bool" ^ gRightDoubleQuotationMark ^ "), characterized by Axiom A11 (" ^ htCodeOpen) ^ ref_entry "axm_prop_ex_falso" ^ (": " ^ gUpTack ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ htCodeClose ^ ", Ex Falso Quodlibet).")
    ) else if sym = gRightwardsArrow then (
        (htStrong ("[Primitive Connective] Natural-Language Definition:") ^ " Material implication (" ^ gLeftDoubleQuotationMark ^ "if " ^ gMathBoldSmallAlpha ^ " then " ^ gMathBoldSmallBeta ^ gRightDoubleQuotationMark ^ ") and function type arrow, characterized by A01 (Weakening), A02 (Frege distribution), and Rule ") ^ ref_entry "rul_modus_ponens" ^ " (Modus Ponens)."
    ) else if sym = gLongLeftRightArrow then (
        (htStrong ("[Defined Connective] Formal Definition:") ^ " Logical equivalence (" ^ gLeftDoubleQuotationMark ^ gMathBoldSmallAlpha ^ " if and only if " ^ gMathBoldSmallBeta ^ gRightDoubleQuotationMark ^ "): " ^ htCode ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLongLeftRightArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gIdenticalTo ^ " ((" ^ gMathBoldSmallAlpha ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ ") " ^ gLogicalAnd ^ " (" ^ gMathBoldSmallBeta ^ " " ^ gRightwardsArrow ^ " " ^ gMathBoldSmallAlpha ^ "))") ^ ".")
    ) else if sym = gLogicalAnd then (
        (htStrong ("[Primitive / Axiomatic Connective] Natural-Language Definition:") ^ " Logical conjunction (" ^ gLeftDoubleQuotationMark ^ "both " ^ gMathBoldSmallAlpha ^ " and " ^ gMathBoldSmallBeta ^ " hold" ^ gRightDoubleQuotationMark ^ "), characterized by A03 (left projection), A04 (right projection), and A05 (conjunction introduction).")
    ) else if sym = gLogicalOr then (
        (htStrong ("[Primitive / Axiomatic Connective] Natural-Language Definition:") ^ " Inclusive logical disjunction (" ^ gLeftDoubleQuotationMark ^ "at least one of " ^ gMathBoldSmallAlpha ^ " or " ^ gMathBoldSmallBeta ^ " holds" ^ gRightDoubleQuotationMark ^ "), characterized by A06, A07 (injections), and A08 (case analysis).")
    ) else if sym = gNotSign then (
        (htStrong ("[Axiomatic / Defined Connective] Formal &amp; Natural-Language Definition:") ^ " Logical negation (" ^ gLeftDoubleQuotationMark ^ "not " ^ gMathBoldSmallAlpha ^ gRightDoubleQuotationMark ^ "), characterized by A09 " ^ htCode ("(" ^ gNotSign ^ gMathBoldSmallAlpha ^ ")" ^ gRightwardsArrow ^ "(" ^ gMathBoldSmallAlpha ^ gRightwardsArrow ^ gUpTack ^ ")") ^ ", A10, and A12 " ^ htCode (gMathBoldSmallAlpha ^ gLogicalOr ^ "(" ^ gNotSign ^ gMathBoldSmallAlpha ^ ")") ^ ".")
    ) else if sym = gForAll then (
        (htStrong ("[Primitive Binder &amp; Defined Bounded Macro] Definition:") ^ " Universal quantifier (" ^ gLeftDoubleQuotationMark ^ "for all " ^ htCode "x:A" ^ ", " ^ htCode (gMathBoldSmallPhi ^ "(x)") ^ " holds" ^ gRightDoubleQuotationMark ^ "), governed by Rules ") ^ ref_entry "rul_forall_instantiation" ^ " (FI) and " ^ ref_entry "rul_forall_abstraction" ^ (" (FA). Bounded form is a defined macro: " ^ htCode (gForAll ^ "(x" ^ gElementOf ^ "Y)," ^ gMathBoldSmallPhi ^ " " ^ gIdenticalTo ^ " " ^ gForAll ^ "(x:Class),((x" ^ gElementOf ^ "Y)" ^ gRightwardsArrow ^ gMathBoldSmallPhi ^ ")") ^ ".")
    ) else if sym = gThereExists then (
        (htStrong ("[Primitive Binder &amp; Defined Bounded Macro] Definition:") ^ " Existential quantifier (" ^ gLeftDoubleQuotationMark ^ "there exists at least one " ^ htCode "x:A" ^ " such that " ^ htCode (gMathBoldSmallPhi ^ "(x)") ^ " holds" ^ gRightDoubleQuotationMark ^ "), governed by Rules ") ^ ref_entry "rul_exists_instantiation" ^ " (EI) and " ^ ref_entry "rul_exists_abstraction" ^ (" (EA). Bounded form is a defined macro: " ^ htCode (gThereExists ^ "(x" ^ gElementOf ^ "Y)," ^ gMathBoldSmallPhi ^ " " ^ gIdenticalTo ^ " " ^ gThereExists ^ "(x:Class),((x" ^ gElementOf ^ "Y)" ^ gLogicalAnd ^ gMathBoldSmallPhi ^ ")") ^ ".")
    ) else if sym = "!" then (
        htStrongOpen ^ "[Defined Binder] Formal Definition (" ^ ref_entry "def_at_most_one_binder" ^ ("):" ^ htStrongClose ^ " At-most-one binder: " ^ htCode ("(!(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(v" ^ gSubscriptOne ^ ":A)" ^ gForAll ^ "(v" ^ gSubscriptTwo ^ ":A)((" ^ gMathBoldSmallPhi ^ "[v" ^ gSubscriptOne ^ "/v] " ^ gLogicalAnd ^ " " ^ gMathBoldSmallPhi ^ "[v" ^ gSubscriptTwo ^ "/v]) " ^ gRightwardsArrow ^ " (v" ^ gSubscriptOne ^ " = v" ^ gSubscriptTwo ^ "))") ^ ".")
    ) else if sym = (gThereExists ^ "!") then (
        htStrongOpen ^ "[Defined Binder] Formal Definition (" ^ ref_entry "def_exists_unique_binder" ^ ("):" ^ htStrongClose ^ " Unique existence binder: " ^ htCode ("(" ^ gThereExists ^ "!(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLongLeftRightArrow ^ " ((" ^ gThereExists ^ "(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLogicalAnd ^ " (!(v:A)" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ "))") ^ ".")
    ) else if sym = "set" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_is_set" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(X:Class)((X set) " ^ gLongLeftRightArrow ^ " (" ^ gThereExists ^ "(Y:Class)(X " ^ gElementOf ^ " Y)))") ^ " " ^ gEmDash ^ " a class is a set iff it is an element of some class.")
    ) else if sym = "Set" then (
        htStrongOpen ^ "[Defined Predicate / Restricted Domain] Formal Definition (" ^ ref_entry "def_is_set" ^ ("):" ^ htStrongClose ^ " Denotes sethood " ^ htCode ("(X set) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(Y:Class)(X " ^ gElementOf ^ " Y)") ^ "; note that variables in binders always use the default type " ^ htCode "Class" ^ ", never " ^ htCode "Set" ^ ".")
    ) else if sym = "proper" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_is_proper_class" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(K:Class)((K proper) " ^ gLongLeftRightArrow ^ " (" ^ gNotSign ^ "(K set)))") ^ " " ^ gEmDash ^ " a class is a proper class iff it is not a set.")
    ) else if sym = gEmptySet then (
        htStrongOpen ^ "[Defined Constant] Formal Definition (" ^ ref_entry "def_empty_set" ^ ("):" ^ htStrongClose ^ " Empty set/class: " ^ htCode (gEmptySet ^ " = {x | " ^ gUpTack ^ "}") ^ " " ^ gEmDash ^ " the unique class containing no elements.")
    ) else if sym = "V" then (
        htStrongOpen ^ "[Defined Constant] Formal Definition (" ^ ref_entry "def_universal_class" ^ ("):" ^ htStrongClose ^ " Universal class of all sets: " ^ htCode (gMathScriptCapV ^ " = {x | " ^ gDownTack ^ "}") ^ " " ^ gEmDash ^ " the proper class whose elements are all sets.")
    ) else if sym = gSubsetOfOrEqualTo then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "def_subclass" ^ ("):" ^ htStrongClose ^ " Subclass inclusion: " ^ htCode (gForAll ^ "(X:Class)" ^ gForAll ^ "(Y:Class)((X " ^ gSubsetOfOrEqualTo ^ " Y) " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(z:Class)((z" ^ gElementOf ^ "X) " ^ gRightwardsArrow ^ " (z" ^ gElementOf ^ "Y))))") ^ ".")
    ) else if sym = gMathScriptCapP then (
        htStrongOpen ^ "[Defined / Axiomatic Operator] Formal Specification (" ^ ref_entry "axm_exponent" ^ ("):" ^ htStrongClose ^ " Powerclass / exponent operator: " ^ htCode (gMathScriptCapP ^ "(X) = {y | y " ^ gSubsetOfOrEqualTo ^ " X}") ^ "; by Axiom ") ^ ref_entry "axm_exponent" ^ (", if " ^ htCode "x" ^ " is a set then " ^ htCode (gMathScriptCapP ^ "(x)") ^ " is a set.")
    ) else if sym = "Tr" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_transitive_class" ^ ("):" ^ htStrongClose ^ " Transitive class predicate: " ^ htCode (gForAll ^ "(X:Class)(Tr(X) " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(y:Class)((y" ^ gElementOf ^ "X) " ^ gRightwardsArrow ^ " (y " ^ gSubsetOfOrEqualTo ^ " X))))") ^ ".")
    ) else if sym = "Ord" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_ordinal_class" ^ ("):" ^ htStrongClose ^ " Ordinal class predicate: " ^ htCode (gForAll ^ "(X:Class)(Ord(X) " ^ gLongLeftRightArrow ^ " (Tr(X) " ^ gLogicalAnd ^ " (" ^ gForAll ^ "(y:Class)((y" ^ gElementOf ^ "X) " ^ gRightwardsArrow ^ " Tr(y)))))") ^ ".")
    ) else if sym = "On" then (
        htStrong ("[Defined Constant] Formal Definition (" ^ ref_entry "def_class_of_ordinals" ^ "):") ^ " Class of all ordinal sets: " ^ htCode ("On = {x | Ord(x)}") ^ "."
    ) else if sym = gNAryUnion then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_unary_union" ^ ("):" ^ htStrongClose ^ " Unary union: " ^ htCode (gForAll ^ "(X:Class)(" ^ gNAryUnion ^ "X = {z | " ^ gThereExists ^ "(y:Class)((z" ^ gElementOf ^ "y) " ^ gLogicalAnd ^ " (y" ^ gElementOf ^ "X))})") ^ ".")
    ) else if sym = gNAryIntersection then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_unary_intersection" ^ ("):" ^ htStrongClose ^ " Unary intersection: " ^ htCode (gForAll ^ "(X:Class)(" ^ gNAryIntersection ^ "X = {z | " ^ gForAll ^ "(y:Class)((y" ^ gElementOf ^ "X) " ^ gRightwardsArrow ^ " (z" ^ gElementOf ^ "y))})") ^ ".")
    ) else if sym = gUnion then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_binary_union" ^ ("):" ^ htStrongClose ^ " Binary union: " ^ htCode (gForAll ^ "(A:Class)" ^ gForAll ^ "(B:Class)((A " ^ gUnion ^ " B) = {x | (x" ^ gElementOf ^ "A) " ^ gLogicalOr ^ " (x" ^ gElementOf ^ "B)})") ^ ".")
    ) else if sym = gIntersection then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_binary_intersection" ^ ("):" ^ htStrongClose ^ " Binary intersection: " ^ htCode (gForAll ^ "(A:Class)" ^ gForAll ^ "(B:Class)((A " ^ gIntersection ^ " B) = {x | (x" ^ gElementOf ^ "A) " ^ gLogicalAnd ^ " (x" ^ gElementOf ^ "B)})") ^ ".")
    ) else if sym = "Ind" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_inductive_class" ^ ("):" ^ htStrongClose ^ " Narrowest Peano successor-inductive class predicate: " ^ htCode (gForAll ^ "(X:Class)(Ind(X) " ^ gLongLeftRightArrow ^ " ((" ^ gEmptySet ^ gElementOf ^ "X) " ^ gLogicalAnd ^ " (" ^ gForAll ^ "(a:Class)((a" ^ gElementOf ^ "X) " ^ gRightwardsArrow ^ " ((a" ^ gUnion ^ "{a})" ^ gElementOf ^ "X)))))") ^ ".")
    ) else if sym = gGreekSmallOmega then (
        htStrongOpen ^ "[Defined Constant] Formal Definition (" ^ ref_entry "def_inductive_class" ^ ("):" ^ htStrongClose ^ " Smallest successor-inductive ordinal and " ^ gSubsetOfOrEqualTo ^ "-minimal successor-inductive class: " ^ htCode (gForAll ^ "(x:Class)((x" ^ gElementOf ^ gGreekSmallOmega ^ ") " ^ gLongLeftRightArrow ^ " (" ^ gForAll ^ "(Q:Class)(Ind(Q) " ^ gRightwardsArrow ^ " (x" ^ gElementOf ^ "Q))))") ^ ".")
    ) else if sym = "Dom" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_big_domain" ^ ("):" ^ htStrongClose ^ " Domain of a class relation: " ^ htCode ("Dom(F) = {x | " ^ gThereExists ^ "(y:Class)((x,y) " ^ gElementOf ^ " F)}") ^ ".")
    ) else if sym = "valOf" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dependent_conditional" ^ ("):" ^ htStrongClose ^ " Value / fiber evaluation of a class relation at argument " ^ htCode "x" ^ ": " ^ htCode ("F(x) = " ^ gNAryUnion ^ "{y | (x,y) " ^ gElementOf ^ " F}") ^ ".")
    ) else if sym = "singleton" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm)] Formal Definition (") ^ ref_entry "def_is_singleton" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(s:Class)((s singleton) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(y:Class)((y set) " ^ gLogicalAnd ^ " (s = {y})))") ^ ".")
    ) else if sym = "set-valued" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm)] Formal Definition (") ^ ref_entry "def_is_set_valued" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(F:Class)((F set-valued) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x:Class)((x " ^ gElementOf ^ " Dom(F)) " ^ gEmDash ^ gRightwardsArrow ^ " (F(x) set)))") ^ ".")
    ) else if sym = "concentrated set values" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"concentrated set values\")] Formal Definition (") ^ ref_entry "def_has_concentrated_values" ^ ("):" ^ htStrongClose ^ " Single indivisible multi-word predicate symbol: " ^ htCode (gForAll ^ "(F:Class)((F concentrated set values) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) set)) " ^ gEmDash ^ gRightwardsArrow ^ " ({y | (x,y) " ^ gElementOf ^ " F} singleton)))") ^ ".")
    ) else if sym = "concentrated" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"concentrated set values\")] Formal Definition (") ^ ref_entry "def_has_concentrated_values" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(F:Class)((F concentrated set values) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) set)) " ^ gEmDash ^ gRightwardsArrow ^ " ({y | (x,y) " ^ gElementOf ^ " F} singleton)))") ^ ".")
    ) else if sym = "flat proper values" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"flat proper values\")] Formal Definition (") ^ ref_entry "def_flat_values" ^ ("):" ^ htStrongClose ^ " Single indivisible multi-word predicate symbol: " ^ htCode (gForAll ^ "(F:Class)((F flat proper values) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) proper)) " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gForAll ^ "(y:Class)(((x,y) " ^ gElementOf ^ " F) " ^ gLongLeftRightArrow ^ " (y " ^ gElementOf ^ " F(x)))))") ^ ".")
    ) else if sym = "flat" then (
        (htStrongOpen ^ "[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"flat proper values\")] Formal Definition (") ^ ref_entry "def_flat_values" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(F:Class)((F flat proper values) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) proper)) " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gForAll ^ "(y:Class)(((x,y) " ^ gElementOf ^ " F) " ^ gLongLeftRightArrow ^ " (y " ^ gElementOf ^ " F(x)))))") ^ ".")
    ) else if sym = "family" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"family\")] Formal Definition (") ^ ref_entry "def_family" ^ ("):" ^ htStrongClose ^ " Set-and-class-valued family defined via the two multi-word predicate symbols: " ^ htCode (gForAll ^ "(F:Class)((F family) " ^ gLongLeftRightArrow ^ " ((F concentrated set values) " ^ gLogicalAnd ^ " (F flat proper values)))") ^ ".")
    ) else if sym = "Family" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"family\")] Formal Definition (") ^ ref_entry "def_family" ^ ("):" ^ htStrongClose ^ " Set-and-class-valued family: " ^ htCode (gForAll ^ "(F:Class)((F family) " ^ gLongLeftRightArrow ^ " ((F concentrated set values) " ^ gLogicalAnd ^ " (F flat proper values)))") ^ ".")
    ) else if sym = "class-function" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"class-function\")] Formal Definition (") ^ ref_entry "def_class_function" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(F:Class)((F class-function) " ^ gLongLeftRightArrow ^ " ((F family) " ^ gLogicalAnd ^ " (F set-valued)))") ^ ".")
    ) else if sym = "injective" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"injective\")] Formal Definition (") ^ ref_entry "def_injective_class_function" ^ ("):" ^ htStrongClose ^ " " ^ htCode (gForAll ^ "(F:Class)((F injective) " ^ gLongLeftRightArrow ^ " ((F class-function) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(x:Class)" ^ gForAll ^ "(y:Class)(((x " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " ((y " ^ gElementOf ^ " Dom(F)) " ^ gLogicalAnd ^ " (F(x) = F(y)))) " ^ gEmDash ^ gRightwardsArrow ^ " (x = y))))") ^ ".")
    ) else if sym = "function" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"function\")] Formal Definition (") ^ ref_entry "def_set_function" ^ ("):" ^ htStrongClose ^ " Set-sized function: " ^ htCode (gForAll ^ "(f:Class)((f function) " ^ gLongLeftRightArrow ^ " ((f class-function) " ^ gLogicalAnd ^ " (f set)))") ^ ".")
    ) else if sym = "Func" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm, AST Constructor: TpSymbol \"function\")] Formal Definition (") ^ ref_entry "def_set_function" ^ ("):" ^ htStrongClose ^ " Set-sized function: " ^ htCode (gForAll ^ "(f:Class)((f function) " ^ gLongLeftRightArrow ^ " ((f class-function) " ^ gLogicalAnd ^ " (f set)))") ^ ".")
    ) else if sym = "semi-singleton" then (
        (htStrongOpen ^ "[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression " ^ gRightwardsArrow ^ " Fm)] Formal Definition (") ^ ref_entry "def_semi_singleton" ^ ("):" ^ htStrongClose ^ " At-most-one-element class: " ^ htCode (gForAll ^ "(s:Class)((s semi-singleton) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(u:Class)" ^ gForAll ^ "(v:Class)(((u " ^ gElementOf ^ " s) " ^ gLogicalAnd ^ " (v " ^ gElementOf ^ " s)) " ^ gEmDash ^ gRightwardsArrow ^ " (u = v)))") ^ ".")
    ) else if sym = "opairK" then (
        (htStrongOpen ^ "[Defined Binary Functional Symbol (Syntactic Type: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)] Formal Definition (") ^ ref_entry "def_kuratowski_pair" ^ ("):" ^ htStrongClose ^ " Kuratowski set-level ordered pair: " ^ htCode (gForAll ^ "(a:Class)" ^ gForAll ^ "(b:Class)(opairK(a, b) = {{a, a}, {a, b}})") ^ ".")
    ) else if sym = "sss" then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "def_semi_singleton_subclass" ^ ("):" ^ htStrongClose ^ " Semi-singleton subclass relation: " ^ htCode ("(s sss A) " ^ gLongLeftRightArrow ^ " ((s semi-singleton) " ^ gLogicalAnd ^ " (s " ^ gSubsetOfOrEqualTo ^ " A))") ^ ".")
    ) else if sym = gGreekCapSigma then (
        htStrongOpen ^ "[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "thm_sigma_model" ^ ("):" ^ htStrongClose ^ " Dependent sum over a family " ^ htCode "B" ^ ": " ^ htCode ("(x,y) " ^ gElementOf ^ " " ^ gGreekCapSigma ^ "(B) " ^ gLongLeftRightArrow ^ " ((x" ^ gElementOf ^ "Dom(B)) " ^ gLogicalAnd ^ " (y" ^ gElementOf ^ "B(x)))") ^ ".")
    ) else if sym = gGreekCapPi then (
        htStrongOpen ^ "[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "thm_sigma_model" ^ ("):" ^ htStrongClose ^ " Dependent product over a family " ^ htCode "B" ^ ": " ^ htCode ("(f : " ^ gGreekCapPi ^ "(B)) " ^ gLongLeftRightArrow ^ " ((f is a family) " ^ gLogicalAnd ^ " (Dom(f)=Dom(B)) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "Dom(B))(f(x)" ^ gElementOf ^ "B(x)))") ^ ".")
    ) else if sym = gGreekSmallLamda then (
        htStrongOpen ^ "[Defined / Primitive Binder] Formal Definition (" ^ ref_entry "thm_sigma_model" ^ ("):" ^ htStrongClose ^ " Function / family abstraction " ^ htCode ("(" ^ gGreekSmallLamda ^ "(x:A). t(x))") ^ "; on classes, " ^ htCode ("(" ^ gGreekSmallLamda ^ "x. t) = {(x,s) | s sss t}") ^ " satisfying " ^ htCode ("(" ^ gGreekSmallLamda ^ "x. t)(x) = t") ^ " (") ^ ref_entry "thm_family_evaluation" ^ ")."
    ) else if sym = sLessEq then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "thm_pi_predicate_model" ^ ("):" ^ htStrongClose ^ " Cardinality injection order: " ^ htCode ("(A " ^ sLessEq ^ " B) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(f:Class)((f is injective) " ^ gLogicalAnd ^ " (A" ^ gSubsetOfOrEqualTo ^ "Dom(f)) " ^ gLogicalAnd ^ " (f[A]" ^ gSubsetOfOrEqualTo ^ "B))") ^ ".")
    ) else if sym = gPrecedes then (
        htStrongOpen ^ "[Defined Relation] Formal Definition (" ^ ref_entry "def_card_less" ^ ("):" ^ htStrongClose ^ " Strict cardinality order: " ^ htCode ("(A " ^ gPrecedes ^ " B) " ^ gLongLeftRightArrow ^ " " ^ gNotSign ^ "(B " ^ sLessEq ^ " A)") ^ ".")
    ) else if sym = "Card" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "thm_omega_in_ordinals" ^ ("):" ^ htStrongClose ^ " Initial-ordinal cardinal predicate: " ^ htCode ("Card(K) " ^ gLongLeftRightArrow ^ " " ^ gThereExists ^ "(C:Class)(|C| = K)") ^ " where " ^ htCode ("|C| = " ^ gNAryIntersection ^ "{w | (w" ^ gElementOf ^ "On) " ^ gLogicalAnd ^ " (C " ^ sLessEq ^ " w)}") ^ " (") ^ ref_entry "def_cardinality" ^ ")."
    ) else if sym = "Hereditary" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_hereditary_class" ^ ("):" ^ htStrongClose ^ " Subclass-closed class: " ^ htCode ("Hereditary(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)((" ^ gMathScriptCapP ^ "(x) " ^ gIntersection ^ " " ^ gMathScriptCapV ^ ") " ^ gSubsetOfOrEqualTo ^ " U)") ^ ".")
    ) else if sym = "Powerful" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_powerful_class" ^ ("):" ^ htStrongClose ^ " Power-set-closed class: " ^ htCode ("Powerful(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)(" ^ gMathScriptCapP ^ "(x) " ^ gElementOf ^ " U)") ^ ".")
    ) else if sym = "Pairful" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_pairful_class" ^ ("):" ^ htStrongClose ^ " Unordered-pair-closed class: " ^ htCode ("Pairful(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)" ^ gForAll ^ "(y" ^ gElementOf ^ "U)({x,y} " ^ gElementOf ^ " U)") ^ ".")
    ) else if sym = "Tight" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_tight_class" ^ ("):" ^ htStrongClose ^ " Image/Replacement-closed class: " ^ htCode ("Tight(U) " ^ gLongLeftRightArrow ^ " " ^ gForAll ^ "(f:Class)((f is a class-function) " ^ gRightwardsArrow ^ " " ^ gForAll ^ "(x" ^ gElementOf ^ "U)((x" ^ gSubsetOfOrEqualTo ^ "Dom(f)) " ^ gRightwardsArrow ^ " (f[x]" ^ gElementOf ^ "U)))") ^ ".")
    ) else if sym = "universe" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_grothendieck_universe" ^ ("):" ^ htStrongClose ^ " Grothendieck-Tarski universe: " ^ htCode ("(U is a universe) " ^ gLongLeftRightArrow ^ " (Tr(U) " ^ gLogicalAnd ^ " Hereditary(U) " ^ gLogicalAnd ^ " Powerful(U) " ^ gLogicalAnd ^ " Pairful(U) " ^ gLogicalAnd ^ " Tight(U))") ^ ".")
    ) else if sym = "mark" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_natural_number_models" ^ ("):" ^ htStrongClose ^ " Dunaev class-list index tagging operator: " ^ htCode ("mark(A,n) = ({{0,n}} " ^ gUnion ^ " {({{{a}},n}:Class) | a" ^ gElementOf ^ "A})") ^ ", enabling lists and ordered pairs of arbitrary proper classes.")
    ) else if sym = "pr1" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_dunaev_ordered_pair" ^ ("):" ^ htStrongClose ^ " First projection of a Dunaev class-pair: " ^ htCode ("pr1(L) = {a | ({{{a}},1} " ^ gElementOf ^ " L)}") ^ ", satisfying " ^ htCode ("pr1((A,B)) = A") ^ " for all classes " ^ htCode "A,B:Class" ^ ".")
    ) else if sym = "pr2" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dunaev_first_projection" ^ ("):" ^ htStrongClose ^ " Second projection of a Dunaev class-pair: " ^ htCode ("pr2(L) = {b | ({{{b}},2} " ^ gElementOf ^ " L)}") ^ ", satisfying " ^ htCode ("pr2((A,B)) = B") ^ " for all classes " ^ htCode "A,B:Class" ^ ".")
    ) else if sym = "Restrict" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_domain_restriction" ^ ("):" ^ htStrongClose ^ " Domain restriction of a class relation or function " ^ htCode "F" ^ " to class " ^ htCode "A" ^ ": " ^ htCode ("Restrict(F, A) = {z : Class | (z " ^ gElementOf ^ " F) " ^ gLogicalAnd ^ " (pr1(z) " ^ gElementOf ^ " A)}") ^ ".")
    ) else if sym = "TransfiniteApprox" then (
        htStrongOpen ^ "[Defined Predicate] Formal Definition (" ^ ref_entry "def_transfinite_approximation" ^ ("):" ^ htStrongClose ^ " Transfinite recursion approximation predicate on ordinal domains: " ^ htCode ("TransfiniteApprox(G, g) " ^ gLongLeftRightArrow ^ " ((g function) " ^ gLogicalAnd ^ " (Dom(g) " ^ gElementOf ^ " On) " ^ gLogicalAnd ^ " " ^ gForAll ^ "(B:Class)" ^ gForAll ^ "(X:Class)(((B " ^ gElementOf ^ " Dom(g)) " ^ gLogicalAnd ^ " (X = Restrict(g, B))) " ^ gRightwardsArrow ^ " (g(B) = G(X))))") ^ ".")
    ) else if sym = "TransfiniteRec" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_transfinite_recursion_graph" ^ ("):" ^ htStrongClose ^ " Canonical transfinite recursion class-function graph on " ^ htCode "On" ^ ": " ^ htCode ("TransfiniteRec(G) = " ^ gNAryUnion ^ "{g : Class | TransfiniteApprox(G, g)}") ^ ".")
    ) else if sym = "VonNeumannStepG" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_von_neumann_step_generator" ^ ("):" ^ htStrongClose ^ " Von Neumann cumulative hierarchy transfinite step generator: " ^ htCode ("VonNeumannStepG(f) = " ^ gNAryUnion ^ "{Y : Class | " ^ gThereExists ^ "(B:Class)((B " ^ gElementOf ^ " Dom(f)) " ^ gLogicalAnd ^ " (Y = " ^ gMathScriptCapP ^ "(f(B))))}") ^ ".")
    ) else if sym = "IF" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Class conditional " ^ htCode (gMathLeftWhiteSquareBracket ^ "IF " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " THEN A ELSE B FI" ^ gMathRightWhiteSquareBracket ^ " = {" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ " | (" ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " " ^ gLogicalAnd ^ " (" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ gElementOf ^ "A)) " ^ gLogicalOr ^ " ((" ^ gNotSign ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ ") " ^ gLogicalAnd ^ " (" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ gElementOf ^ "B))}") ^ " where " ^ htCode (gNotSign ^ "(Enc(" ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ ") " ^ gElementOf ^ " FV(" ^ gMathBoldSmallPsi ^ ":Fm))") ^ ".")
    ) else if sym = "THEN" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Then-branch delimiter of class conditional " ^ htCode (gMathLeftWhiteSquareBracket ^ "IF " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " THEN A ELSE B FI" ^ gMathRightWhiteSquareBracket) ^ ".")
    ) else if sym = "ELSE" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Else-branch delimiter of class conditional " ^ htCode (gMathLeftWhiteSquareBracket ^ "IF " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " THEN A ELSE B FI" ^ gMathRightWhiteSquareBracket) ^ ".")
    ) else if sym = "FI" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "def_class_conditional" ^ ("):" ^ htStrongClose ^ " Closing delimiter of class conditional " ^ htCode (gMathLeftWhiteSquareBracket ^ "IF " ^ gMathLeftWhiteSquareBracket ^ gMathBoldSmallPsi ^ gMathRightWhiteSquareBracket ^ " THEN A ELSE B FI" ^ gMathRightWhiteSquareBracket) ^ ".")
    ) else if sym = "simple_if" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_simple_conditional" ^ ("):" ^ htStrongClose ^ " Polymorphic non-dependent conditional over " ^ htCode ("T" ^ gLatinSubscriptSmallE ^ ":Type") ^ ": " ^ htCode ("simple_if(T" ^ gLatinSubscriptSmallE ^ "," ^ gDownTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptOne ^ " " ^ gLogicalAnd ^ " simple_if(T" ^ gLatinSubscriptSmallE ^ "," ^ gUpTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptTwo) ^ ".")
    ) else if sym = "if_dep" then (
        htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dependent_conditional" ^ ("):" ^ htStrongClose ^ " Dependent conditional over type family " ^ htCode ("T" ^ gLatinSubscriptSmallE ^ ":Bool" ^ gRightwardsArrow ^ "Type") ^ ": " ^ htCodeOpen ^ "(") ^ sIfDep ^ ("(b,t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ "):" ^ gMathLeftWhiteSquareBracket ^ "T" ^ gLatinSubscriptSmallE ^ "(b)" ^ gMathRightWhiteSquareBracket ^ ") " ^ gLogicalAnd ^ " (") ^ sIfDep ^ ("(" ^ gDownTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptOne ^ ") " ^ gLogicalAnd ^ " (") ^ sIfDep ^ ("(" ^ gUpTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptTwo ^ ")" ^ htCodeClose ^ ".")
    ) else if sym = gSingleLeftPointingAngleQuotationMark then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left syntactic quotation bracket " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ "e" ^ gSingleRightPointingAngleQuotationMark) ^ " reifying an object-language formula or term " ^ htCode "e:A" ^ " into its syntactic AST representation of sort " ^ htCode "A.Expression" ^ " (e.g., " ^ htCode ("Fm = Bool.Expression") ^ ").")
    ) else if sym = gSingleRightPointingAngleQuotationMark then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right syntactic quotation bracket " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ "e" ^ gSingleRightPointingAngleQuotationMark) ^ " closing a quoted syntactic expression of sort " ^ htCode "A.Expression" ^ ".")
    ) else if sym = gMathLeftAngleBracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left angle bracket: syntactic " ^ htEm "quotation" ^ " " ^ htCode (gMathLeftAngleBracket ^ gGreekSmallPhi ^ gMathRightAngleBracket) ^ " (LaTeX " ^ htCode "\\langle\\varphi\\rangle" ^ "; Unicode form " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ gGreekSmallPhi ^ gSingleRightPointingAngleQuotationMark) ^ ", NOTATION.txt), constructor " ^ htCode ("HQuote : A " ^ gRightwardsArrow ^ " A.Expression") ^ ". With a comma, " ^ htCode (gMathLeftAngleBracket ^ "a, b" ^ gMathRightAngleBracket) ^ " is an ordered or dependent pair. Angle brackets are never antiquotation brackets; antiquotation is " ^ htCode (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket) ^ ".")
    ) else if sym = gMathRightAngleBracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right angle bracket closing a quotation " ^ htCode (gMathLeftAngleBracket ^ gGreekSmallPhi ^ gMathRightAngleBracket) ^ " or a pair " ^ htCode (gMathLeftAngleBracket ^ "a, b" ^ gMathRightAngleBracket) ^ " (see the left bracket).")
    ) else if sym = gMathLeftWhiteSquareBracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left antiquotation bracket " ^ htCode (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket) ^ " (constructor " ^ htCode "EAnti" ^ ", NOTATION.txt): takes " ^ htCode ("u : A.Expression") ^ " one metalevel down to " ^ htCode "A" ^ " by splicing it into the surrounding quotation. Evaluation is the separate constructor " ^ htCode "EEval" ^ ", written " ^ htCode "eval(u)" ^ ". Dual of quotation " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ " " ^ gSingleRightPointingAngleQuotationMark) ^ " / " ^ htCode (gMathLeftAngleBracket ^ " " ^ gMathRightAngleBracket) ^ ".")
    ) else if sym = gMathRightWhiteSquareBracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right antiquotation bracket closing " ^ htCode (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket) ^ ".")
    ) else if sym = gLeftWhiteCurlyBracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Left binder-variable splice bracket " ^ htCode (gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket) ^ " injecting a metavariable " ^ htCode "v:Variable" ^ " into a binding site or bound occurrence.")
    ) else if sym = gRightWhiteCurlyBracket then (
        (htStrong ("[Primitive Reflection Operator] Natural-Language Definition:") ^ " Right binder-variable splice bracket " ^ htCode (gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket) ^ ".")
    ) else if sym = gZNotationLeftImageBracket then (
        (htStrong ("[Primitive Metalevel Delimiter] Natural-Language Definition:") ^ " Left metalevel substitution / grouping delimiter " ^ htCode (gZNotationLeftImageBracket ^ "..." ^ gZNotationRightImageBracket) ^ ".")
    ) else if sym = gZNotationRightImageBracket then (
        (htStrong ("[Primitive Metalevel Delimiter] Natural-Language Definition:") ^ " Right metalevel substitution / grouping delimiter " ^ htCode (gZNotationLeftImageBracket ^ "..." ^ gZNotationRightImageBracket) ^ ".")
    ) else if sym = "Enc" then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Injective G" ^ gLatinSmallOWithDiaeresis ^ "del-Dunaev encoding mapping syntactic expressions " ^ htCode "u:A.Expression" ^ " into MKTD1 classes " ^ htCode "Enc(u):Class" ^ ".")
    ) else if sym = "Dec" then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Partial inverse decoding operator mapping class codes back into typed syntactic expressions " ^ htCode "A.Expression" ^ ".")
    ) else if sym = "Emb" then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Structure-preserving syntactic/semantic embedding of a lower-level sort or subtheory into a richer sort or theory.")
    ) else if sym = gRightwardsArrowWithHook then (
        (htStrong ("[Primitive Metatheoretic Operator] Natural-Language Definition:") ^ " Syntactic/semantic theory embedding arrow (" ^ htCode "Emb" ^ ").")
    ) else if sym = (gGreekSmallMu ^ "_A") then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit Tarski-Dunaev valuation / interpretation mapping a syntactic expression of sort " ^ htCode "A.Expression" ^ " to its semantic denotation in " ^ htCode "A" ^ ".")
    ) else if sym = "mu_A" then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit Tarski-Dunaev valuation / interpretation mapping a syntactic expression of sort " ^ htCode "A.Expression" ^ " to its semantic denotation in " ^ htCode "A" ^ ".")
    ) else if sym = (gGreekSmallMu ^ "_Variable") then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit valuation for the syntactic " ^ htCode "Variable" ^ " sort.")
    ) else if sym = (gGreekSmallMu ^ "_Nat") then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Explicit valuation for the " ^ htCode "Nat" ^ " sort.")
    ) else if sym = "eval" then (
        (htStrong ("[Primitive Semantic Valuation] Natural-Language Definition:") ^ " Type-expression and formula evaluation mapping " ^ htCode "A:Type.Expression" ^ " to " ^ htCode "eval(A):Type" ^ " and " ^ htCode (gMathBoldSmallPhi ^ ":Fm") ^ " to " ^ htCode (gMathLeftWhiteSquareBracket ^ gMathBoldSmallPhi ^ gMathRightWhiteSquareBracket ^ ":Bool") ^ ".")
    ) else if sym = "FV" then (
        (htStrong ("[Primitive Syntactic Hygiene Operator] Natural-Language Definition:") ^ " Type-qualified operator (" ^ htCode "Fm.FV" ^ ", " ^ htCode "Ctx.FV" ^ ", " ^ htCode "ClassTerm.FV" ^ ") returning the class of encoded free variables occurring unbound in a syntactic expression (note: the 2-argument predicate " ^ htCode ("Fm.IFV(x," ^ gMathBoldSmallPsi ^ ")") ^ " is preferred over " ^ htCode ("x " ^ gElementOf ^ " Fm.FV(" ^ gMathBoldSmallPsi ^ ")") ^ ").")
    ) else if sym = "IFV" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " Type-qualified 2-argument predicate (" ^ htCode ("Fm.IFV(x," ^ gMathBoldSmallPsi ^ ")") ^ ", " ^ htCode ("Ctx.IFV(v," ^ gGreekCapGamma ^ ")") ^ ", " ^ htCode "ClassTerm.IFV(x,k)" ^ ") asserting that a variable occurs free in a formula, context, or class term.")
    ) else if sym = "FFI" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " Type-qualified 3-argument predicate " ^ htCode ("Fm.FFI((t:X.Expression),x," ^ gMathBoldSmallPhi ^ ")") ^ " (" ^ gLeftDoubleQuotationMark ^ "Free For Instantiation" ^ gRightDoubleQuotationMark ^ ") holding iff no free variable of term expression " ^ htCode "t" ^ " becomes bound when substituted for free occurrences of variable " ^ htCode "x" ^ " in formula " ^ htCode gMathBoldSmallPhi ^ ".")
    ) else if sym = "NFV" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " " ^ htCode ("NFV(X,x,(" ^ gMathBoldSmallBeta ^ ":Fm))") ^ " asserts that variable " ^ htCode "x" ^ " of sort " ^ htCode "X" ^ " does not occur free in syntactic formula " ^ htCode (gMathBoldSmallBeta ^ ":Fm") ^ ".")
    ) else if sym = "Fresh" then (
        (htStrong ("[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:") ^ " Variable freshness predicate asserting that a variable does not occur in a given syntactic expression or context.")
    ) else if sym = gRightTack then (
        (htStrong ("[Primitive Metatheoretic Judgment] Natural-Language Definition:") ^ " Formal derivability turnstile " ^ htCode ("(" ^ gMathSansSerifItalicCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")") ^ " asserting that syntactic formula " ^ htCode (gMathBoldSmallPhi ^ ":Fm") ^ " is formally derivable in theory " ^ htCode (gMathSansSerifItalicCapW ^ ":Theory") ^ " from hypothesis context " ^ htCode (gGreekCapGamma ^ ":Ctx") ^ ".")
    ) else if sym = "Class" then (
        (htStrong ("[Primitive Default Type / Conglomerate] Natural-Language Definition:") ^ " The default object type of all classes (both sets and proper classes); in conglomerate semantics, the constant-true predicate " ^ htCode (gGreekSmallLamda ^ "(C:Class)." ^ gDownTack) ^ ".")
    ) else if sym = "Bool" then (
        (htStrong ("[Primitive Semantic Type] Natural-Language Definition:") ^ " The 2-element semantic truth-value conglomerate inhabited by truth values (" ^ htCode (gDownTack ^ "/true") ^ ", " ^ htCode (gUpTack ^ "/false") ^ ") and eliminated by " ^ htCode "simple_if" ^ " (") ^ ref_entry "thm_simple_conditional" ^ ") and " ^ htCode sIfDep ^ " (" ^ ref_entry "thm_dependent_conditional" ^ ")."
    ) else if sym = "Fm" then (
        (htStrong ("[Primitive Syntactic Sort] Formal &amp; Natural-Language Definition:") ^ " " ^ htCode ("Fm " ^ gIdenticalTo ^ " Bool.Expression") ^ " " ^ gEmDash ^ " the syntactic sort of object-language formula ASTs, inhabited by Greek formula variables (" ^ htCode (gMathBoldSmallAlpha ^ "," ^ gMathBoldSmallBeta ^ "," ^ gMathBoldSmallGamma ^ "," ^ gMathBoldSmallPhi ^ "," ^ gMathBoldSmallPsi ^ "," ^ gMathBoldSmallChi ^ ":Fm") ^ ") and quoted formulas " ^ htCode (gSingleLeftPointingAngleQuotationMark ^ "..." ^ gSingleRightPointingAngleQuotationMark) ^ ".")
    ) else if sym = "Prop" then (
        (htStrong ("[Primitive Curry-Howard Universe] Natural-Language Definition:") ^ " In MKTD2-system, the universe of propositions-as-types where each formula " ^ htCode "A:Prop" ^ " is the type of its proof terms " ^ htCode "p:A" ^ ".")
    ) else if sym = "Type" then (
        (htStrong ("[Primitive Metasort] Natural-Language Definition:") ^ " The universe of types / conglomerates (predicates on the conglomerate of all classes).")
    ) else (
        if sym = sIfDep then
          htStrongOpen ^ "[Defined Operator] Formal Definition (" ^ ref_entry "thm_dependent_conditional" ^ ("):" ^ htStrongClose ^ " Dependent conditional over type family " ^ htCode ("T" ^ gLatinSubscriptSmallE ^ ":Bool" ^ gRightwardsArrow ^ "Type") ^ ": " ^ htCodeOpen ^ "(") ^ sIfDep ^ ("(b,t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ "):" ^ gMathLeftWhiteSquareBracket ^ "T" ^ gLatinSubscriptSmallE ^ "(b)" ^ gMathRightWhiteSquareBracket ^ ") " ^ gLogicalAnd ^ " (") ^ sIfDep ^ ("(" ^ gDownTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptOne ^ ") " ^ gLogicalAnd ^ " (") ^ sIfDep ^ ("(" ^ gUpTack ^ ",t" ^ gSubscriptOne ^ ",t" ^ gSubscriptTwo ^ ")=t" ^ gSubscriptTwo ^ ")" ^ htCodeClose ^ ".")
        else if String.isSubstring "symbols/variables.html" href orelse String.isSubstring "symbols/formula-metavariables.html" href orelse String.isSubstring "symbols/variable-sort.html" href then
          htStrong ("[Typed Variable / Metavariable] Natural-Language Definition:") ^ " " ^ html_escape desc ^ " &mdash; bound or free schematic variable governed by capture-avoiding substitution (" ^ htCode "FFI" ^ ") and free-variable hygiene (" ^ htCode "FV" ^ "); see " ^ htAA [htAttr "href" href, htAttr "class" "sym-link"] (htCode (html_escape href)) ^ "."
        else if String.isSubstring "symbols/" href then
          htStrong ("[Primitive / Structural Kernel Symbol] Natural-Language Definition:") ^ " " ^ html_escape desc ^ " &mdash; see linked " ^ htAA [htAttr "href" href, htAttr "class" "sym-link"] ("Symbol Page") ^ " for full typing rules and formal semantics."
        else
          htStrong ("[Defined / Axiomatic Kernel Symbol] Formal Specification:") ^ " " ^ html_escape desc ^ " &mdash; formally specified at " ^ htAA [htAttr "href" (entries_page ^ href), htAttr "class" "sym-link"] (htCode (entries_page ^ href)) ^ "."
    )
;
