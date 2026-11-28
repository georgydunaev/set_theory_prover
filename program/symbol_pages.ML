(* ========================================================================= *)
(* symbol_pages.ML                                                           *)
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
val sig_unary_pred = "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool";
val sig_unary_op = "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class";
val sig_binary_op = "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class";
val sig_binary_rel = "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool";
val sig_constant = "Class.Expression (0-ary)   |   Class";

(* [WHY] "Symbol" has several senses (glossary entry "symbol"). Only a symbol of the theory or
   of its logic has defining laws; ':' or a parenthesis is notation, '@' only appears in printed
   schemes of types. Each page states its kind and the formal system it belongs to, from this one
   table; the build stops if a page has no row (until 2026-11-28 the system was guessed by
   searching page titles for "MKTD1"/"MKTD2", in three separate places). *)
datatype symbol_role =
    RoleTheory       (* a predicate, operation or constant of MKTD, with defining laws *)
  | RoleLogic        (* a connective, quantifier or type former of the logic *)
  | RoleMeta         (* a metalevel symbol: speaks about syntax or derivability *)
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
    | RoleMeta => "metalevel symbol (speaks about syntax or derivability)"
    | RoleJudgement => "judgement symbol (forms a judgement, not a formula)"
    | RoleNotation => "notation (punctuation or part of a binder, no meaning of its own)"
    | RoleSort => "name of a sort or type"
    | RoleVariable => "variable letters"
    | RoleAnnotation => "printer annotation (only in displayed schemes of types)"
    | RoleMetatheory => "notation of the metatheory (not in either formal language)"
    | RoleOverview => "overview of several symbols";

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
  String.concatWith "; " (List.map role_text (#1 (symbol_role_info slug))) ^
  " (<a href=\"../glossary.html#symbol\" class=\"sym-link\">what \"symbol\" means</a>)";

val personal_symbol_pages : (string * string * string * string * string * string * string * string * string * (string * string) list) list = [
  ("quotation.html",
   "\226\128\185 ... \226\128\186",
   "\\langle \\dots \\rangle",
   "Explicit Syntactic Quotation Brackets (Syntax Coding: A.Expression \226\134\146 Class)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "A.Expression \226\134\146 Class (or Fm \226\134\146 Class)",
   "Encodes an already formed finite syntactic formula or expression <code>e : A.Expression</code> into its canonical hereditary set code <code>Enc_A(e) \226\136\136 Code_A \226\138\134 V</code> inside <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong> (does not reify arbitrary unnameable semantic classes into syntax).",
   "<p>In the <strong>Morse-Kelley + Tarski + Dunaev</strong> foundational framework &mdash; <strong>MKTD1-system (MKTD1-theory, MKTD1-framework)</strong> and <strong>MKTD2-system (MKTD2-theory, MKTD2-framework)</strong> &mdash; <code>\226\128\185\240\157\155\130\226\128\186</code> denotes <strong>explicit syntactic quotation</strong> (Corner / Guillemet Quotation). Rather than confusing a formula <code>\240\157\155\130 : Fm</code> (or expression <code>e : A.Expression</code>) with its semantic denotation or its code inside the universe of classes, quotation explicitly maps finite syntax into the valid-code carrier <code>Code_A \226\138\134 V</code>:</p>" ^
   "<ul>" ^
   "<li><strong>Acts on Existing Syntax (Not Arbitrary Semantic Reification)</strong>: Quotation consumes an already represented finite syntactic expression <code>e : A.Expression</code> and produces its set code <code>Enc_A(e) : Class</code>. By the cardinal/diagonal obstruction in <code>130_classes_as_types.tex</code>, countable finite syntax cannot name every semantic class (e.g. every function <code>N \226\134\146 {0,1}</code>), nor is semantic valuation injective on syntax (<code>Enc(\226\128\1850+0\226\128\186) \226\137\160 Enc(\226\128\1850\226\128\186)</code> despite equal denotation).</li>" ^
   "<li><strong>Compositional Quasi-Quotation</strong>: Inside a quoted expression <code>\226\128\185 ... \226\128\186</code>, logical connectives and binders are quoted as AST constructors unless spliced at the syntactic level via antiquotation <code>\226\159\166 ... \226\159\167</code> (angle brackets are quotation brackets, never antiquotation; NOTATION.txt).</li>" ^
   "<li><strong>Role in Reflection &amp; Incompleteness</strong>: Used throughout Section " ^ ref_entry "RulSoundnessOfFullTheory" ^ "&ndash;" ^ ref_entry "ThmDunaevSecondProjection" ^ ", Section 4 (Metalogical Laws), and Section 5 (L\195\182b's Theorem " ^ ref_entry "ThmLoeb" ^ " and G\195\182del's Second Incompleteness Theorem " ^ ref_entry "ThmSecondIncompleteness" ^ ") to state provability <code>\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130\226\128\186</code> cleanly.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130\226\128\186) \226\136\167 (\240\157\146\175 \226\138\162 \226\128\185\240\157\155\131\226\128\186) \226\135\146 (\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130 \226\136\167 \240\157\155\131\226\128\186)",
   [rel_entry "AxmMetaConecessitation",
    rel_entry "ThmLoeb",
    rel_entry "ThmSecondIncompleteness",
    ("antiquotation.html", "Explicit Antiquotation \226\159\166 ... \226\159\167"),
    ("enc.html", "Syntactic Encoding Enc")]),

  ("antiquotation.html",
   "\226\159\166 ... \226\159\167",
   "[\\![ \\dots ]\\!]",
   "Explicit Antiquotation Brackets (EAnti)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "A.Expression \226\134\146 A",
   "Antiquotation <code>\226\159\166u\226\159\167</code> takes a syntactic expression <code>u : A.Expression</code> one level down to <code>A</code>: it splices <code>u</code> into the surrounding quoted syntax <code>\226\128\185 ... \226\128\186</code> (constructor <code>EAnti</code>). It is the inverse direction of quotation. Evaluation of an expression is a different constructor with its own notation, <code>eval(u)</code> (<code>EEval</code>).",
   "<p>In <strong>MKTD1-system</strong> quotation and antiquotation are dual constructors of the expression layer (<code>typetheory.ML</code>): quotation <code>HQuote : A \226\134\146 A.Expression</code> goes one metalevel up, antiquotation <code>EAnti : A.Expression \226\134\146 A</code> goes one metalevel down. Evaluation <code>EEval</code>, written <code>eval(u)</code>, is a separate constructor (<a href=\"eval.html\">eval.html</a>).</p>" ^
   "<ol>" ^
   "<li><strong>Brackets</strong> (NOTATION.txt): quotation is written with angle brackets, <code>\226\128\185\240\157\155\151\226\128\186</code> in Unicode and <code>\\langle\\varphi\\rangle</code> in LaTeX; antiquotation is written with white square brackets <code>\226\159\166u\226\159\167</code> (ASCII <code>[|u|]</code>). Angle brackets are never antiquotation brackets.</li>" ^
   "<li><strong>Splicing inside a quotation</strong>: <code>\226\128\185 \226\136\128x:Class. \226\159\166Dec_Fm(c)\226\159\167 \226\128\186</code> places the syntax tree <code>Dec_Fm(c)</code> under the quoted binder.</li>" ^
   "<li><strong>Not evaluation, not a scope</strong>: white square brackets mean only antiquotation. Evaluation is <code>eval(u)</code> (<code>EEval</code>); scopes are delimited by binders and parentheses.</li>" ^
   "<li><strong>Pairs</strong>: the ordered pair is written <code>(a, b)</code> (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ "); angle brackets never denote a pair.</li>" ^
   "</ol>",
   "\226\128\185(\240\157\146\175 \226\138\162 \226\159\166Enc(\240\157\155\130)\226\159\167) \226\135\146 \240\157\155\130\226\128\186",
   [("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    ("enc.html", "Syntactic Encoding Enc"),
    ("dec.html", "Syntactic Decoding Dec"),
    rel_entry "DefDunaevOrderedPair"]),

  ("metalevel-brackets.html",
   "\226\166\131 ... \226\166\132",
   "\\lbrace\\!\\!\\lvert \\dots \\rvert\\!\\!\\rbrace",
   "Variable-Name Brackets \226\166\131v\226\166\132 (a Variable as a Syntactic Object)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "Variable \226\134\146 Variable",
   "<code>\226\166\131v\226\166\132</code> denotes the variable <code>v</code> itself, as an element of the sort <code>Variable</code>, where a hygiene predicate or a substitution needs the variable as data rather than as an occurrence (formation rule F.16: <code>(v : Variable) \226\159\185 (\226\166\131v\226\166\132 : Variable)</code>).",
   "<p>White curly brackets <code>\226\166\131 ... \226\166\132</code> (U+2983 / U+2984; ASCII <code>{| ... |}</code>) have one meaning: they mark a variable name used as a syntactic object (constructor <code>IVariable_t</code>). They are not set or class braces (those are <code>{ ... }</code>), not quotation (<code>\226\128\185 ... \226\128\186</code>) and not antiquotation (<code>\226\159\166 ... \226\159\167</code>).</p>",
   "\226\166\131x\226\166\132 : Variable",
   [("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    ("antiquotation.html", "Antiquotation \226\159\166 ... \226\159\167"),
    ("variable-sort.html", "Variable Sort")]),

  ("enc.html",
   "Enc",
   "\\mathsf{Enc}",
   "Syntactic Encoding Operator (A.Expression \226\134\146 Code_A \226\138\134 Class)",
   "Encoding, Decoding &amp; Reflection",
   "A.Expression \226\134\146 Class  (and Fm \226\134\146 Class, Prf \226\134\146 Class)",
   "Injectively encodes any finite syntactic expression, formula, context, or proof tree into its valid-code domain <code>Code_A \226\138\134 V \226\138\134 Class</code> in <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong>.",
   "<p><strong>How to Understand <code>Enc</code> (<code>Enc_A</code>):</strong></p>" ^
   "<p>In Dunaev's refinement of Morse-Kelley + Tarski &mdash; <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong> &mdash; finite syntax is reflected inside the universe of classes via hereditary set codes in <code>Code_A = im(Enc_A) \226\138\134 V</code>. <code>Enc_A(e)</code> maps an already constructed syntactic entity <code>e : A.Expression</code> (such as a variable, class expression, formula <code>\240\157\155\130 : Fm</code>, or proof <code>p : Prf</code>) to its canonical set code:</p>" ^
   "<ul>" ^
   "<li><strong>Injectivity on Syntax (Not Semantic Equivalence)</strong>: Each AST constructor has a distinct tag, so <code>Enc_A(e_1) = Enc_A(e_2) \226\135\146 e_1 = e_2</code> as syntactic trees. Distinct expressions with equal denotation (such as <code>0+0</code> and <code>0</code>) have distinct codes <code>Enc_A(\226\128\1850+0\226\128\186) \226\137\160 Enc_A(\226\128\1850\226\128\186)</code>.</li>" ^
   "<li><strong>Syntax Round-Trip Identity with <code>Dec_A</code></strong>: For every well-formed syntactic object <code>e : A.Expression</code>, <code>Dec_A(Enc_A(e)) = e</code>; conversely, for every class <code>c : Class</code>, <code>Enc_A(Dec_A(c)) = c</code> holds on the valid-code domain <code>c \226\136\136 Code_A</code> (see Entries " ^ ref_entry "AxmMetaInstantiation" ^ "&ndash;" ^ ref_entry "AxmMetaGeneralisation" ^ ").</li>" ^
   "<li><strong>Connection to Quotation</strong>: For a static formula <code>\240\157\155\130 : Fm</code>, its quotation <code>\226\128\185\240\157\155\130\226\128\186</code> evaluates to <code>Enc(\240\157\155\130)</code>; superscript <code>\240\157\155\130\225\182\156\225\181\146\225\181\136\225\181\137</code> is shorthand for <code>Enc(\240\157\155\130)</code>.</li>" ^
   "</ul>",
   "\226\136\128(e:A.Expression). (Dec_A(Enc_A(e)) = e)",
   [("dec.html", "Syntactic Decoding Operator Dec"),
    ("enc.html", "G\195\182del Code Superscript \225\182\156\225\181\146\225\181\136\225\181\137"),
    ("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    rel_entry "AxmMetaClassComprehension",
    rel_entry "AxmMetaGeneralisation"]),

  ("dec.html",
   "Dec",
   "\\mathsf{Dec}",
   "Syntactic Decoding / Reflection Operator (Class \226\134\146 A.Expression on Valid Codes Code_A)",
   "Encoding, Decoding &amp; Reflection",
   "Class \226\134\146 A.Expression  (or Class \226\134\146 Fm)",
   "Decodes a class-level syntactic code <code>c \226\136\136 Code_A \226\138\134 V</code> back into the corresponding syntactic expression or formula in <code>A.Expression</code>.",
   "<p><strong>How to Understand <code>Dec</code> (<code>Dec_A</code>):</strong></p>" ^
   "<p><code>Dec_A : Class \226\134\146 A.Expression</code> is the left-inverse of <code>Enc_A</code>. Given a class <code>c \226\136\136 Code_A</code> that encodes a syntactic expression or formula of sort <code>A</code>, <code>Dec_A(c)</code> recovers the syntactic AST object so that it can participate in meta-rules (such as Entry " ^ ref_entry "AxmMetaInstantiation" ^ " Class Comprehension Schema and Entry " ^ ref_entry "AxmMetaGeneralisation" ^ " Generalisation) or be translated and evaluated via <code>Eval_(A,\207\129)(c) = Val_\207\129(\206\188_A(Dec_A(c)))</code>:</p>" ^
   "<ul>" ^
   "<li><strong>Syntax Round-Trip Law</strong>: <code>Dec_A(Enc_A(e)) = e</code> for every syntactic object <code>e : A.Expression</code>, and <code>c \226\136\136 Code_A \226\135\146 Enc_A(Dec_A(c)) = c</code> (with a fixed fallback default expression for <code>c \226\136\137 Code_A</code>).</li>" ^
   "<li><strong>Semantic Bridge</strong>: Combining <code>Dec_A</code> with type-indexed expression translation <code>\206\188_A : A.Expression \226\134\146 Class.Expression</code> and semantic valuation <code>Val_\207\129 : Class.Expression \226\134\146 Class</code> yields <code>Eval_(A,\207\129)(c) = Val_\207\129(\206\188_A(Dec_A(c)))</code>.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 (\226\159\166\240\157\146\158\226\159\167 \226\138\166 Dec(Enc(\240\157\155\130)))) \226\135\146 (\240\157\146\175 \226\138\162 (\226\159\166\240\157\146\158\226\159\167 \226\138\166 (\226\136\128x:Class. \240\157\155\130)))",
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("mu-interpretation.html", "Expression Translation \206\188_A &amp; Valuation \206\188_\207\129"),
    rel_entry "AxmMetaClassComprehension",
    rel_entry "AxmMetaGeneralisation"]),

  ("emb.html",
   "Emb",
   "\\mathsf{Emb}",
   "Type-to-Predicate Embedding (Emb, constructors LTpEmb / TyTpEmb)",
   "Embedding &amp; Interpretation",
   "Type.Expression \226\134\146 Predicate",
   "<code>Emb(A)</code> is the predicate of a type expression <code>A</code>: it holds of <code>x</code> exactly when <code>x : A</code>. A predicate (<code>LPredicate_p</code>) is either <code>Def(x. \240\157\155\151)</code>, given by a formula, or <code>Emb(A)</code>, given by a type.",
   "<p>In <code>typetheory.ML</code> the datatype <code>LPredicate_p</code> has the two constructors <code>LTpDef</code> and <code>LTpEmb</code> (and <code>TyPredicate_p</code> the analogous <code>TyTpDef</code> and <code>TyTpEmb</code>). <code>Emb</code> therefore turns a type, which is a conglomerate (FACTBOOK section 4), into the corresponding predicate on classes. It does not map classes to expressions and is not an inclusion of universes.</p>",
   "Emb(Class)",
   [("class-type.html", "Default Type Class"),
    ("type-sort.html", "Kind of Types Type"),
    ("typing-colon.html", "Typing Colon (x : A)")]),
  ("mu-interpretation.html",
   "\206\188_A  /  \206\188_\207\129",
   "\\mu_{A} \\; / \\; \\mu^{\\mathrm{val}}_{\\rho}",
   "Type-Indexed Expression Translation (\206\188_A) &amp; Assignment-Indexed Valuation (\206\188_\207\129)",
   "Embedding &amp; Interpretation",
   "\206\188_A : A.Expression \226\134\146 Class.Expression  |  \206\188_\207\129 : A.Expression \226\134\146 Class",
   "Distinguishes the type-indexed syntactic translation <code>\206\188_A : A.Expression \226\134\146 Class.Expression</code> (Entry <code>AxmMetaGeneralisation</code> 4.02 &amp; <code>130_classes_as_types.tex</code>) from the assignment-indexed semantic valuation shorthand <code>\206\188_\207\129(e) = Val_\207\129(\206\188_A(e)) : Class</code>.",
   "<p><strong>Reconciling the Two Signatures of <code>\206\188</code> in Obelisk:</strong></p>" ^
   "<p>Across the book (<code>130_classes_as_types.tex</code>) and the catalog (Entries " ^ ref_entry "AxmMetaClassComprehension" ^ " and " ^ ref_entry "AxmMetaGeneralisation" ^ "), the symbol <code>\206\188</code> is used in two distinct, compatible ways depending on whether the subscript is a <strong>type/conglomerate</strong> <code>A : Type</code> or a <strong>variable assignment</strong> <code>\207\129 : Variable \226\134\146 Class</code>:</p>" ^
   "<ul>" ^
   "<li><strong>1. Type-Indexed Expression Translation (<code>\206\188_A : A.Expression \226\134\146 Class.Expression</code>)</strong>: In <code>130_classes_as_types.tex</code> and Entry " ^ ref_entry "AxmMetaGeneralisation" ^ " (<code>4.02</code>, where <code>\206\188_Variable : Variable.Expression \226\134\146 Class.Expression</code>), <code>\206\188_A</code> is a syntactic translation mapping expressions of sort <code>A</code> into class expressions.</li>" ^
   "<li><strong>2. Assignment-Indexed Semantic Valuation (<code>\206\188_\207\129 : A.Expression \226\134\146 Class</code>, often written <code>\206\188_A</code> when <code>A = \207\129</code> is an assignment)</strong>: Composing <code>\206\188_A</code> with Tarski semantic valuation <code>Val_\207\129 : Class.Expression \226\134\146 Class</code> yields the semantic denotation <code>\206\188^val_\207\129(e) = Val_\207\129(\206\188_A(e)) : Class</code> (so that in Entry " ^ ref_entry "AxmMetaClassComprehension" ^ ", <code>x \226\136\136 \206\188_\207\129(Dec_A(e)) \226\135\148 ((x set) \226\136\167 \240\157\155\130(x))</code> under hygiene condition <code>NFV(e, x)</code>).</li>" ^
   "</ul>",
   "\226\136\128x:Class. ((x \226\136\136 Val_\207\129(\206\188_A(Dec_A(e)))) \226\135\148 ((x set) \226\136\167 \240\157\155\130(x)))",
   [("eval.html", "Composite Code Evaluator Eval_(A,\207\129) / eval"),
    ("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("ffi-pred.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    rel_entry "AxmMetaClassComprehension",
    rel_entry "AxmMetaGeneralisation"]),

  ("eval.html",
   "eval",
   "\\mathsf{eval}",
   "Evaluation eval(u) (constructor EEval)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "A.Expression.Expression \226\134\146 A.Expression   (e.g. Fm.Expression \226\134\146 Fm)",
   "<code>eval(u)</code> evaluates the expression <code>u</code> one metalevel down, under the current assignment (constructor <code>EEval</code>, <code>typetheory.ML</code>). It is distinct from antiquotation <code>\226\159\166u\226\159\167</code> (<code>EAnti</code>), which splices <code>u</code> into a surrounding quotation.",
   "<p>Entry " ^ ref_entry "StmSemanticCompletenessOfFullTheory" ^ " is stated with it: <code>\226\136\128(\240\157\155\151:Fm)(eval(\240\157\155\151) \226\128\148\226\134\146 (\240\157\152\141, [] \226\138\162 \240\157\155\151))</code>. Like <code>Holds</code>, <code>FFI</code> and <code>IFV</code>, <code>eval</code> is a metalevel symbol: formulas containing it are not object-level (<code>Fm\226\130\128</code>), so they cannot be used in comprehension or definitions (FACTBOOK section 3). The kernel has no typing rule for <code>EEval</code> yet.</p>",
   "eval(\226\128\185\240\157\155\151\226\128\186)",
   [("antiquotation.html", "Antiquotation \226\159\166u\226\159\167 (EAnti)"),
    ("quotation.html", "Quotation \226\128\185 ... \226\128\186"),
    rel_entry "StmSemanticCompletenessOfFullTheory"]),
  ("class-type.html",
   "Class",
   "\\mathsf{Class}",
   "Default Universe Type of Classes (Constant True Predicate on Classes)",
   "Foundational Types &amp; Sorts",
   "Type  (Conglomerate / Predicate on Classes)",
   "The default domain type in <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong>: every MKTD1 object term is interpreted as a <code>Class</code>, and <code>Class</code> as a type is the constant-true conglomerate predicate.",
   "<p><strong>Core Foundational Semantics of <code>Class</code> (Directives 1&ndash;3 &amp; 8):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Terms are Classes; Conglomerates are Types</strong>: Unlike standard set-theoretic type theories where terms are sets and classes are types, in Obelisk &mdash; <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong> &mdash; <em>terms are interpreted as classes</em>, and <em>types are interpreted as conglomerates</em> (predicates on the conglomerate of all classes).</li>" ^
   "<li><strong><code>Class</code> as a Conglomerate</strong>: Each type <code>T : Type</code> represents a predicate on classes (informally, a conglomerate-function <code>Class \226\134\146 Bool</code>). The type <code>Class</code> itself is the constant predicate on classes that is always true.</li>" ^
   "<li><strong>Default Type</strong>: <code>Class</code> is the default type for all untyped binders and bound quantifiers: <code>\226\136\128(x \226\136\136 Y), \240\157\155\130(x)</code> expands to <code>\226\136\128(x:Class). ((x \226\136\136 Y) \226\135\146 \240\157\155\130(x))</code>, and <code>\226\136\131(x \226\136\136 Y), \240\157\155\130(x)</code> expands to <code>\226\136\131(x:Class). ((x \226\136\136 Y) \226\136\167 \240\157\155\130(x))</code>.</li>" ^
   "<li><strong>Strict Avoidance of <code>Set</code> as a Type</strong>: We never use <code>Set</code> as a variable type annotation; class comprehension always binds <code>(x:Class)</code> and tests sethood via the predicate <code>Set(x)</code> (Entry " ^ ref_entry "DefIsSet" ^ ": <code>Set(x) \226\135\148 \226\136\131(u:Class). (x \226\136\136 u)</code>).</li>" ^
   "</ul>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [("typing-colon.html", "Typing Colon (x : A)"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    rel_entry "DefIsSet",
    rel_entry "RulClassComprehension"]),

  ("typing-colon.html",
   ":",
   ":",
   "Typing Colon (x : A)",
   "Delimiters &amp; Structural Punctuation",
   "(x : A) in a binder: Variable \195\151 Type.Expression;   (e : S) in a judgement",
   "The colon is not a symbol of the theory: no formula of MKTD says \226\128\156x : A\226\128\157, and no definition or axiom is about it. It is notation. Inside a binder, <code>(x : A)</code> is a <em>typed variable</em>: in <code>\226\136\128(x : Class) \240\157\155\151</code> it binds the variable <code>x</code> with type <code>Class</code>. In a <em>judgement</em>, <code>(e : S)</code> says that the expression or term <code>e</code> has sort or type <code>S</code>.",
   "<p>The colon has three uses. Each forms something different, so none of them is a formula of the theory.</p><ol><li><strong>Typed variable in a binder</strong> (MKTD1 and MKTD2). <code>(x : A)</code> with a variable name <code>x</code> and a type expression <code>A</code> is the first part of a binder: <code>\226\136\128(x : Class) \240\157\155\151</code>, <code>\226\136\131(x : A) \240\157\155\151</code> in MKTD1; <code>\206\160(x : A) B</code>, <code>\206\187(x : A) e</code> in MKTD2. In the MKTD1 kernel it is the pair <code>TyVariable_id (x, A)</code> (<code>x : Variable</code>, <code>A : Type.Expression</code>); it is neither a term nor a formula, only a part of the binder.</li><li><strong>Judgement of the metalanguage</strong> (metalevel +1). <code>(e : S)</code> says that what <code>e</code> stands for belongs to <code>S</code>: in <code>(x : Variable)</code> the letter x stands for a variable name, in <code>(\240\157\155\151 : Fm)</code> the letter \240\157\155\151 stands for a formula, in <code>(t : Class.Expression)</code> t stands for a class expression. Such judgements appear in the formation rules and in the <em>Judgements</em> row of entry pages; they are statements about expressions, not formulas of MKTD1.</li><li><strong>Typing judgement of MKTD2.</strong> <code>p : A</code>, \226\128\156p has type A\226\128\157 (for a proposition A: \226\128\156p is a proof of A\226\128\157), is the primitive judgement of the MKTD2-framework, checked by the MKTD2 kernel. It belongs to the framework, not to the theory.</li></ol><p><em>Colon and @ on entry pages.</em> The <em>Judgements</em> row says <code>(\240\157\155\130 : Fm)</code>: the letter stands for a formula. The <em>Scheme of Types</em> row shows the same letter as <code>[\240\157\155\130 @ Fm.Expression]</code>: written inside the formula, the letter itself is an expression whose value is a formula, one metalevel higher, and <code>\226\159\166\240\157\155\130\226\159\167</code> turns it into the formula. Likewise <code>(X : Class)</code> and <code>[X @ Class.Expression]</code>.</p><p>A \226\128\156typed term\226\128\157 <code>(t : A)</code> exists only as a judgement (uses 2 and 3); neither language has it as a term.</p><p><strong>Not to be confused with:</strong> <code>[x @ T]</code> in displayed schemes of types, a printer annotation that shows the stored sort of a subterm (<a href=\"stored-type-brackets.html\">stored-type brackets</a>); and membership <code>x \226\136\136 Y</code>, a formula about two classes (<code>x \226\136\136 Class</code> would be a type error, because <code>Class</code> is a type, not a class).</p>",
   "\226\136\128(x:Class)(x \226\138\134 x)",
   [("binders.html", "Binders"),
    ("class-type.html", "Default Domain Type Class"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    ("variable-sort.html", "Variable Sort Variable"),
    ("stored-type-brackets.html", "Stored-Type Brackets [x @ T]"),
    ("in-pred.html", "Membership \226\136\136")]),

  ("type-sort.html",
   "Type",
   "\\mathsf{Type}",
   "Kind of Types / Conglomerates (Predicates on Classes)",
   "Foundational Types &amp; Sorts",
   "Super-Kind of Types",
   "The kind of all types <code>T : Type</code>. Semantically, each type in <code>Type</code> corresponds to a conglomerate (a predicate on the conglomerate of all classes).",
   "<p><strong>How to Understand <code>Type</code> in MKTD1-system (MKTD1-theory) &amp; MKTD2-system (MKTD2-theory):</strong></p>" ^
   "<p>In our foundational setting, terms are classes and types are conglomerates (predicates on classes). When an entry quantifies over <code>(A : Type)</code> or a type family <code>(B : A \226\134\146 Type)</code> (Entries " ^ ref_entry "DefClassConditional" ^ "&ndash;" ^ ref_entry "DefTightClass" ^ "):</p>" ^
   "<ul>" ^
   "<li><code>A : Type</code> ranges over conglomerate predicates on classes (including <code>Class</code>, <code>Bool</code>, <code>Prop</code>, dependent product types <code>\206\160(x:A). B(x)</code>, and dependent sum types <code>\206\163(x:A). B(x)</code>).</li>" ^
   "<li><code>B : A \226\134\146 Type</code> is an <code>A</code>-indexed family of conglomerates (dependent type family).</li>" ^
   "</ul>",
   "\226\136\128(A:Type). \226\136\128(B:(A \226\134\146 Type)). Type",
   [("class-type.html", "Default Domain Type Class"),
    ("bool-sort.html", "Propositions Prop and Booleans Bool"),
    rel_entry "ThmSigmaModel",
    rel_entry "ThmPiPredicateModel"]),

  ("fm-sort.html",
   "Fm",
   "\\mathsf{Fm}",
   "Syntactic Formula AST Sort (MKTD1-system Kernel)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (MKTD1-system AST)",
   "The ML and metatheoretic sort of MKTD1 object formulas (<code>\240\157\155\130, \240\157\155\131, \240\157\155\132 : Fm</code>) manipulated by the MKTD1-system kernel (<code>newchecker.ML</code>).",
   "<p>In <strong>MKTD1-system (MKTD1-theory)</strong>, object-level formulas belong to the explicit syntactic sort <code>Fm</code>:</p>" ^
   "<ul>" ^
   "<li>Constructed from atomic predicates (<code>x \226\136\136 y</code>, <code>x = y</code>, <code>Set(x)</code>), propositional connectives (<code>\226\136\167, \226\136\168, \226\135\146, \226\135\148, \194\172, \226\138\164, \226\138\165</code>), and quantifiers (<code>\226\136\128, \226\136\131, \226\136\131!</code>).</li>" ^
   "<li>Encoded into the class universe via <code>Enc : Fm \226\134\146 Class</code> and quoted via <code>\226\128\185\240\157\155\130\226\128\186</code>.</li>" ^
   "</ul>",
   "\226\136\128(\240\157\155\130:Fm). \226\136\128(\240\157\155\131:Fm). Fm",
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("ctx-sort.html", "Assumption Context Sort Ctx (\240\157\146\158)"),
    ("formula-metavariables.html", "Greek Formula Metavariables \240\157\155\130, \240\157\155\131, \240\157\155\132")]),

  ("stmt-sort.html",
   "Stmt",
   "\\mathsf{Stmt}",
   "Sequent Statement Sort (\240\157\146\158 \226\138\166 \240\157\155\130)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (MKTD1-system Sequent Judgment)",
   "Represents a hypothetical sequent judgment <code>\240\157\146\158 \226\138\166 \240\157\155\130</code> pairing a finite context of assumption formulas <code>\240\157\146\158 : Ctx</code> with a conclusion formula <code>\240\157\155\130 : Fm</code>.",
   "<p>In the <strong>MKTD1-system</strong> kernel (<code>program/types/foundations.ML</code> and <code>newchecker.ML</code>), theorems are proved about sequent statements of sort <code>Stmt</code>:</p>" ^
   "<ul>" ^
   "<li>Written <code>\240\157\146\158 \226\138\166 \240\157\155\130</code>, where <code>\226\138\166</code> is the syntactic consequence turnstile within a theory.</li>" ^
   "<li>A theory <code>\240\157\146\175 : Theory</code> proving a statement is written <code>\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)</code> (Entries " ^ ref_entry "RulSoundnessOfFullTheory" ^ "&ndash;" ^ ref_entry "StmBaseSubtheoryOfFull" ^ ").</li>" ^
   "</ul>",
   "\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)",
   [("fm-sort.html", "Formula Sort Fm"),
    ("ctx-sort.html", "Context Sort Ctx (\240\157\146\158)"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    rel_entry "RulSoundnessOfFullTheory"]),

  ("ctx-sort.html",
   "Ctx  /  \240\157\146\158",
   "\\mathsf{Ctx} \\; / \\; \\mathcal{C}",
   "Assumption Context Sort (\240\157\146\158 : Ctx)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (Finite List/Set of Assumption Formulas)",
   "Represents an assumption context <code>\240\157\146\158 : Ctx</code> (or <code>\206\147</code>) in sequent judgments <code>\240\157\146\158 \226\138\166 \240\157\155\130</code>.",
   "<p>In <strong>MKTD1-system (MKTD1-theory)</strong>, <code>\240\157\146\158 : Ctx</code> denotes the context of local hypotheses on the left of the sequent turnstile <code>\226\138\166</code>:</p>" ^
   "<ul>" ^
   "<li>Supports context extension <code>\240\157\146\158, \240\157\155\130</code>, context weakening (Entry " ^ ref_entry "RulSoundnessOfFullTheory" ^ "), deduction theorem / implication introduction (Entry " ^ ref_entry "RulSoundnessOfFullTheory" ^ "), and modus ponens (Entry " ^ ref_entry "StmBaseSubtheoryOfFull" ^ ").</li>" ^
   "<li>Reflected at the class level via <code>\226\159\166\240\157\146\158\226\159\167</code> in metalogical laws (Entries " ^ ref_entry "AxmMetaInstantiation" ^ "&ndash;" ^ ref_entry "AxmMetaGeneralisation" ^ ").</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 ((\240\157\146\158, \240\157\155\130) \226\138\166 \240\157\155\131)) \226\135\148 (\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 (\240\157\155\130 \226\135\146 \240\157\155\131)))",
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    rel_entry "RulSoundnessOfFullTheory"]),

  ("theory-sort.html",
   "Theory",
   "\\mathsf{Theory}",
   "Sort of Theories (Theory, datatype Theory_p)",
   "Metatheoretic AST Sorts",
   "Syntactic sort (Theory.Expression)",
   "The sort of the theory component of a statement <code>(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)</code> and of <code>Holds</code>. Its constants are <code>\240\157\152\155</code>, <code>\240\157\152\141</code>, <code>\240\157\152\140</code> and the theory variable <code>\240\157\152\158</code> (FACTBOOK section 2).",
   "<ul>" ^
   "<li><code>\240\157\152\155</code> (<code>IpTau</code>): the base theory, consistent and recursively axiomatizable.</li>" ^
   "<li><code>\240\157\152\141</code> (<code>IpFau</code>): the theory of the intended model; a complete extension of <code>\240\157\152\155</code>, not recursively axiomatizable.</li>" ^
   "<li><code>\240\157\152\140</code> (<code>IpEau</code>): an unspecified elementary metatheory, strong enough for the Hilbert&ndash;Bernays&ndash;L&ouml;b conditions.</li>" ^
   "<li><code>\240\157\152\158</code> (<code>IpWau</code>): an arbitrary MKTD1 theory (a parameter).</li>" ^
   "</ul>" ^
   "<p>The names <code>NBG1</code>, <code>MKTD2</code>, &hellip; in the headers of <code>.nbg</code> files name the target system and theory of a file. They are not values of this sort.</p>",
   "(\240\157\152\158, [] \226\138\162 \240\157\155\151)",
   [("theory-tau.html", "Base Theory \240\157\152\155"),
    ("theory-fau.html", "Theory of the Intended Model \240\157\152\141"),
    ("theory-eau.html", "Elementary Metatheory \240\157\152\140"),
    ("theory-wau.html", "Theory Variable \240\157\152\158")]),
  ("prf-sort.html",
   "Prf",
   "\\mathsf{Prf}",
   "Formal Proof / Derivation Tree Sort",
   "Metatheoretic AST Sorts",
   "Syntactic Sort of Proof Certificates",
   "Represents a formal derivation tree / proof certificate <code>p : Prf</code> witnessing that a theory <code>\240\157\146\175</code> derives a statement <code>S : Stmt</code>.",
   "<p>In <strong>MKTD1-system</strong> (<code>newchecker.ML</code>), every theorem entry is accompanied by an explicit derivation tree checked by the kernel. In metatheoretic reflection (Entries " ^ ref_entry "RulSoundnessOfFullTheory" ^ "&ndash;" ^ ref_entry "ThmDunaevSecondProjection" ^ "), <code>Prf</code> is the sort of proof objects whose existence witnesses <code>\240\157\146\175 \226\138\162 S</code>.</p>",
   "\226\136\131(p:Prf). Proofs(p, Enc(\240\157\155\130))",
   [("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    ("stmt-sort.html", "Sequent Statement Sort Stmt"),
    rel_entry "StmSemanticCompletenessOfFullTheory"]),

  ("implicit-substitution.html",
   "\240\157\155\130[t/x]",
   "\\alpha[t/x]",
   "Implicit Substitution \240\157\155\130[t/x]",
   "Syntactic Hygiene &amp; Substitution",
   "\240\157\155\130 : A.Expression, t : Class.Expression, x : Variable  \226\134\146  A.Expression",
   "<code>\240\157\155\130[t/x]</code> is the result of putting <code>t</code> for the free occurrences of <code>x</code> in <code>\240\157\155\130</code>, renaming bound variables to avoid capture. It is carried out at once when a term is built (<code>simSubst</code>, <code>04_subst.ML</code>; <code>LetSubst.subst_fm</code>) and leaves no node in the syntax. It is refused when <code>x</code> occurs inside a quotation.",
   "<p>One of four constructs (FACTBOOK section 4): the explicit substitution <code>\240\157\155\130\226\166\135t/x\226\166\136</code> (<a href=\"explicit-substitution.html\">explicit-substitution.html</a>) is a node whose meaning is this operation (rule SigmaAx); the explicit let-binder is <a href=\"let-binder.html\">let-binder.html</a> and the implicit let is <a href=\"where-let.html\">where-let.html</a>. Whether <code>t</code> may be substituted is the side condition <code>Fm.FFI(t, x, \240\157\155\130)</code>.</p>",
   "(\226\136\128x. \240\157\155\130) \226\159\185 \240\157\155\130[t/x]",
   [("explicit-substitution.html", "Explicit Substitution \240\157\155\130\226\166\135t/x\226\166\136"),
    ("ffi-pred.html", "Free-For-Instantiation Fm.FFI"),
    rel_entry "RulForallInstantiation"]),
  ("explicit-substitution.html",
   "\240\157\155\130\226\166\135t/x\226\166\136",
   "\\alpha\\llparenthesis t/x\\rrparenthesis",
   "Explicit Substitution \240\157\155\130\226\166\135t/x\226\166\136 (ESubst)",
   "Syntactic Hygiene &amp; Substitution",
   "\240\157\155\130 : A.Expression, t : Class.Expression, x : Variable  \226\134\146  A.Expression",
   "<code>\240\157\155\130\226\166\135t/x\226\166\136</code> is a node of the syntax (<code>ESubst</code>, every sort) that stands for <code>\240\157\155\130</code> with <code>t</code> put for <code>x</code>; <code>x</code> is bound in <code>\240\157\155\130</code>. The kernel rule <code>SigmaAx</code> removes it: <code>\240\157\155\130\226\166\135t/x\226\166\136 \226\134\148 \240\157\155\130[t/x]</code> (class version <code>SigmaClassAx</code>), for object-level arguments.",
   "<p>The substitution is kept in the term until the rule is applied, which lets a statement such as 4.06 (class comprehension) speak about <code>\240\157\155\151\226\166\135k/x\226\166\136</code> without computing it. Implicit substitution: <a href=\"implicit-substitution.html\">implicit-substitution.html</a>; explicit let: <a href=\"let-binder.html\">let-binder.html</a>.</p>",
   "(x \226\136\136 \207\137)\226\166\135\226\136\133/x\226\166\136 \226\134\148 (\226\136\133 \226\136\136 \207\137)",
   [("implicit-substitution.html", "Implicit Substitution \240\157\155\130[t/x]"),
    ("let-binder.html", "Explicit Let-Binder"),
    rel_entry "AxmMetaClassComprehension"]),
  ("where-let.html",
   "\240\157\155\151 where x = t",
   "\\varphi\\ \\mathsf{where}\\ x = t",
   "Implicit Let \240\157\155\151 where x = t",
   "Binder (Implicit Let)",
   "\240\157\155\151 : Fm, x : Variable, t : Class.Expression  \226\134\146  Fm",
   "<code>\240\157\155\151 where x = t</code> abbreviates <code>\226\136\131(x:Class)((x = t) \226\136\167 \240\157\155\151)</code>, with <code>x</code> not free in <code>t</code>. It is built at once (<code>LetSubst.where_fm</code>) and leaves no node; for a class body it is <code>{z | \226\136\131(x:Class)((x = t) \226\136\167 (z \226\136\136 A))}</code> (<code>LetSubst.where_class</code>).",
   "<p>It is the right-hand side of the rule ZetaAx for the explicit let-binder (<a href=\"let-binder.html\">let-binder.html</a>). On object-level formulas it is equivalent to <code>\240\157\155\151[t/x]</code> (derived theorem <code>LetSubst.where_iff_subst</code>).</p>",
   "(x \226\136\136 \207\137) where x = \226\136\133",
   [("let-binder.html", "Explicit Let-Binder"),
    ("implicit-substitution.html", "Implicit Substitution \240\157\155\130[t/x]")]),
  ("binders.html",
   "\226\136\128  \226\136\131  \226\136\131!  \206\186  \206\185  \206\181  \206\187  \206\160  \206\163",
   "\\forall, \\exists, \\exists!, \\kappa, \\iota, \\varepsilon, \\lambda, \\Pi, \\Sigma",
   "Unified Variable-Binding Operators (Quantifiers, Class Comprehension &amp; Selection Operators)",
   "Binders, Scopes &amp; Substitution",
   "(Variable : Type) \226\134\146 Body \226\134\146 Term/Formula",
   "All quantifier-like variable-binding structures in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>: universal (<code>\226\136\128</code>), existential (<code>\226\136\131</code>), unique existential (<code>\226\136\131!</code>), class comprehension (<code>\206\186</code>), definite description (<code>\206\185</code>), Hilbert choice (<code>\206\181</code>), lambda abstraction (<code>\206\187</code>), dependent product (<code>\206\160</code>), and dependent sum (<code>\206\163</code>).",
   "<p><strong>Unified Binder Architecture (Directives 1, 2, 8 &amp; 10):</strong></p>" ^
   "<p>In Obelisk, quantifiers are one specialization of the general family of <strong>variable-binding operators (binders)</strong>:</p>" ^
   "<ul>" ^
   "<li><strong>Universal &amp; Existential Quantifiers (<code>\226\136\128(x:Class). \240\157\155\130</code>, <code>\226\136\131(x:Class). \240\157\155\130</code>, <code>\226\136\131!(x:Class). \240\157\155\130</code>)</strong>: Logical binders over classes (Entries " ^ ref_entry "AxmDiscourseNonEmpty" ^ "&ndash;" ^ ref_entry "RulGeneralisation" ^ ", " ^ ref_entry "ThmExtensionality" ^ ").</li>" ^
   "<li><strong>Bound Quantifiers</strong>: <code>\226\136\128(x \226\136\136 Y), \240\157\155\130</code> is syntactic sugar for <code>\226\136\128(x:Class). ((x \226\136\136 Y) \226\135\146 \240\157\155\130)</code>, and <code>\226\136\131(x \226\136\136 Y), \240\157\155\130</code> is syntactic sugar for <code>\226\136\131(x:Class). ((x \226\136\136 Y) \226\136\167 \240\157\155\130)</code>.</li>" ^
   "<li><strong>Class Comprehension Binder (<code>\206\186(x:Class). \240\157\155\130(x)</code> / <code>{x:Class | \240\157\155\130(x)}</code>)</strong>: Forms the class of all sets <code>x : Class</code> satisfying <code>\240\157\155\130(x)</code> (Entry " ^ ref_entry "DefIsSet" ^ "). Always binds a <code>Class</code> variable!</li>" ^
   "<li><strong>Definite Description (<code>\206\185(x:Class). \240\157\155\130(x)</code>, Iota-Operator)</strong>: Selects the unique class satisfying <code>\240\157\155\130(x)</code> (or the default empty class when uniqueness fails).</li>" ^
   "<li><strong>Hilbert Choice Operator (<code>\206\181(x:Class). \240\157\155\130(x)</code>, constructor <code>CpEps</code>)</strong>: Canonical global choice binder selecting a witness if one exists.</li>" ^
   "<li><strong>Type-Theoretic Binders (<code>\206\187</code>, <code>\206\160</code>, <code>\206\163</code>)</strong>: Constructive function abstraction, dependent product, and dependent sum binders (Entries " ^ ref_entry "DefRelationalImage" ^ "&ndash;" ^ ref_entry "DefTightClass" ^ ").</li>" ^
   "</ul>",
   "\226\136\128(x:Class). ((x \226\136\136 (\206\186(y:Class). \240\157\155\130(y))) \226\135\148 ((x set) \226\136\167 \240\157\155\130(x)))",
   [("class-type.html", "Default Domain Type Class"),
    rel_entry "AxmDiscourseNonEmpty",
    rel_entry "RulClassComprehension",
    rel_entry "DefExistsUniqueBinder",
    rel_entry "ThmSigmaModel",
    rel_entry "ThmPiPredicateModel"]),

  ("conditionals-if-dep.html",
   sIfDep,
   "\\mathsf{if}_{\\mathsf{dep}}",
   "Dependent Conditional (" ^ sIfDep ^ ", Entry 3.24)",
   "Conditionals &amp; Dependent Elimination",
   "\206\160(" ^ sTe ^ " : Bool \226\134\146 Type), \206\160(b : Bool), " ^ sTe ^ "(true) \226\134\146 " ^ sTe ^ "(false) \226\134\146 " ^ sTe ^ "(b)",
   "Eliminates a Boolean condition <code>b : Bool</code> into a dependent type family <code>" ^ sTe ^ " : Bool \226\134\146 Type</code> (Entry " ^ ref_entry "DefDependentConditional" ^ "), where the true branch has type <code>" ^ sTe ^ "(true)</code> and the false branch has type <code>" ^ sTe ^ "(false)</code>.",
   "<p><strong>Notation &amp; Semantics of <code>" ^ sIfDep ^ "</code> (Directive 13 &amp; Entries " ^ ref_entry "DefSimpleConditional" ^ "&ndash;" ^ ref_entry "DefDependentConditional" ^ "):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Unicode Subscript Rendering</strong>: In Unicode formula mode, the dependent conditional is rendered with true Unicode subscript/modifier letters as <code>" ^ sIfDep ^ "</code>, and its branch parameters use Unicode subscripts <code>" ^ sTe ^ "</code>, <code>" ^ st1 ^ "</code>, <code>" ^ st2 ^ "</code>.</li>" ^
   "<li><strong>LaTeX Rendering</strong>: In LaTeX mode, it renders via MathJax as <code>\\mathsf{if}_{\\mathsf{dep}}</code> with branch parameters <code>T_e, t_1, t_2</code> and boolean values <code>\\mathsf{true}, \\mathsf{false}</code>.</li>" ^
   "<li><strong>Dependent Typing Rule (Entry " ^ ref_entry "DefDependentConditional" ^ ")</strong>: Given a family of types <code>" ^ sTe ^ " : Bool \226\134\146 Type</code>, a Boolean <code>b : Bool</code>, a true-branch witness <code>" ^ st1 ^ " : " ^ sTe ^ "(true)</code>, and a false-branch witness <code>" ^ st2 ^ " : " ^ sTe ^ "(false)</code>, the term <code>" ^ sIfDep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ")</code> has type <code>" ^ sTe ^ "(b)</code> and satisfies the beta-reduction laws <code>" ^ sIfDep ^ "(true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ "</code> and <code>" ^ sIfDep ^ "(false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ "</code> (verified in MKTD2-system as <code>thm_85_if_dep_true_branch</code> and <code>thm_86_if_dep_false_branch</code>).</li>" ^
   "</ul>",
   "(" ^ sIfDep ^ "(true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ ") \226\136\167 (" ^ sIfDep ^ "(false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ ")",
   [("bool-sort.html", "Propositions Prop and Booleans Bool"),
    ("bool-true.html", "Boolean Value true : Bool"),
    ("bool-false.html", "Boolean Value false : Bool"),
    rel_entry "DefSimpleConditional",
    rel_entry "DefDependentConditional"]),

  ("formula-metavariables.html",
   "\240\157\155\130  \240\157\155\131  \240\157\155\132  \240\157\155\151  \240\157\155\153  \240\157\155\152",
   "\\alpha, \\beta, \\gamma, \\varphi, \\psi, \\chi",
   "Greek Formula &amp; Schema Metavariables",
   "Variables &amp; Metavariables",
   "Fm  (or Prop in MKTD2-system)",
   "Mathematical bold Greek metavariables ranging over arbitrary object formulas in logical axiom schemas and inference rules (Sections 1&ndash;5).",
   "<p>In <strong>MKTD1-system</strong>, bold mathematical Greek letters <code>\240\157\155\130, \240\157\155\131, \240\157\155\132, \240\157\155\151, \240\157\155\153, \240\157\155\152</code> (FACTBOOK section 4) represent schematic formula variables of sort <code>Fm</code>:</p>" ^
   "<ul>" ^
   "<li>In propositional logic (Entries " ^ ref_entry "AxmPropWeakening" ^ "&ndash;" ^ ref_entry "AxmPropVerum" ^ "), they stand for any well-formed formula instantiated into an axiom schema (such as Frege's Axiom " ^ ref_entry "AxmPropFrege" ^ " <code>(\240\157\155\130 \226\135\146 (\240\157\155\131 \226\135\146 \240\157\155\132)) \226\135\146 ((\240\157\155\130 \226\135\146 \240\157\155\131) \226\135\146 (\240\157\155\130 \226\135\146 \240\157\155\132))</code>).</li>" ^
   "<li>In <strong>MKTD2-system</strong>, these correspond to explicitly quantified propositional type variables <code>\226\136\128(A:Prop). \226\136\128(B:Prop). ...</code>.</li>" ^
   "</ul>",
   "(\240\157\155\130 \226\135\146 (\240\157\155\131 \226\135\146 \240\157\155\130))",
   [("fm-sort.html", "Syntactic Formula Sort Fm"),
    rel_entry "AxmPropWeakening",
    rel_entry "AxmPropFrege"]),

  ("parentheses.html",
   "( )",
   "( \\dots )",
   "Grouping Parentheses &amp; Application Delimiters ( )",
   "Delimiters &amp; Structural Punctuation",
   "Syntactic Delimiter Token",
   "Delimits operator precedence in expressions and formulas, encloses function/predicate arguments <code>f(x)</code>, and forms ordered pairs <code>(x, y)</code> in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>.",
   "<p><strong>Meaning of Grouping Parentheses in Obelisk Formulas:</strong></p>" ^
   "<ul>" ^
   "<li><strong>Precedence Grouping</strong>: Disambiguates operator precedence, e.g. <code>(\240\157\155\130 \226\136\167 \240\157\155\131) \226\134\146 \240\157\155\132</code> versus <code>\240\157\155\130 \226\136\167 (\240\157\155\131 \226\134\146 \240\157\155\132)</code>.</li>" ^
   "<li><strong>Operator &amp; Function Application</strong>: Encloses arguments in functional and predicate expressions, e.g. <code>valOf(F, x)</code> (Entry " ^ ref_entry "DefValueAtArg" ^ "), <code>Card(X)</code> (Entry " ^ ref_entry "DefCardinality" ^ "), and <code>In(x, y)</code>.</li>" ^
   "<li><strong>Ordered Pairing</strong>: Encloses Dunaev tagged ordered pairs <code>(A, B)</code> (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ ").</li>" ^
   "</ul>",
   "((\240\157\155\130 \226\136\167 \240\157\155\131) \226\134\146 \240\157\155\130)",
   [("opair-op.html", "Dunaev Ordered Pair (A, B)"),
    ("delimiters-brackets.html", "Delimiters &amp; Brackets Index"),
    rel_entry "DefDunaevOrderedPair",
    rel_entry "AxmPropWeakening"]),

  ("stored-type-brackets.html",
   "[ ... @ ... ]",
   "[ \\dots @ \\dots ]",
   "Printer Annotation [x @ S] (Schemes of Types)",
   "Type Annotations &amp; Kernel AST Scopes",
   "written symbol x, its sort S as written",
   "Not part of any formula. In the rows <em>Scheme of Types</em>, the printer writes each variable and constant as <code>[x @ S]</code>, where <code>S</code> is the sort of <code>x</code> <em>as written inside the formula</em>: <code>[z @ Class.Expression]</code>, <code>[\240\157\155\130 @ Fm.Expression]</code>, <code>[Class @ Type]</code>.",
   "<p>The annotation answers the question \226\128\156what kind of piece of syntax is written here?\226\128\157. The typing colon answers a different question, \226\128\156what does this letter stand for?\226\128\157, one metalevel lower:</p><ul><li><code>(X : Class)</code> in the <em>Judgements</em> row: X stands for a class. <code>[X @ Class.Expression]</code> in the scheme: the written X is a class expression.</li><li><code>(\240\157\155\130 : Fm)</code>: \240\157\155\130 stands for a formula. <code>[\240\157\155\130 @ Fm.Expression]</code>: the written \240\157\155\130 is an expression whose value is a formula, and <code>\226\159\166\240\157\155\130\226\159\167</code> turns it into that formula (antiquotation lowers the metalevel by one).</li></ul><p>The square brackets here are not the substitution brackets <code>\240\157\155\151[t/x]</code> (<a href=\"square-brackets.html\">square brackets</a>) and not the image <code>f[A]</code> (<a href=\"image-op.html\">image</a>). The annotation is produced by the printer of <code>program/newchecker/03_printers.ML</code> when it shows types; the kernel stores the same information in the type of each expression.</p>",
   "[z @ Class.Expression] \226\136\136 [X @ Class.Expression]",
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
   "Structural square brackets used for context lists <code>[A, B]</code>, empty context constant <code>[]</code> (see <a href=\"empty-list-const.html\"><code>empty-list-const.html</code></a>), substitution notation <code>\240\157\155\151[x/t]</code>, and syntactic grouping in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>.",
   "<p><strong>Roles of Structural Square Brackets in Obelisk:</strong></p>" ^
   "<ul>" ^
   "<li><strong>Context &amp; Class Lists</strong>: Encloses lists of assumption formulas in sequent judgments <code>(\240\157\152\158, [\240\157\155\130, \240\157\155\131] \226\138\162 \240\157\155\132)</code> and finite Dunaev class lists (Entry " ^ ref_entry "DefClassLists" ^ ").</li>" ^
   "<li><strong>Substitution Notation</strong>: Denotes capture-avoiding syntactic replacement <code>\240\157\155\151[x/t]</code> (see <a href=\"implicit-substitution.html\"><code>implicit-substitution.html</code></a> and <a href=\"subst-slash.html\"><code>subst-slash.html</code></a>).</li>" ^
   "<li><strong>Syntax Decoupling Note</strong>: In Obelisk, <code>[</code> and <code>]</code> have distinct semantic roles. Stored-type AST annotations use <a href=\"stored-type-brackets.html\"><code>stored-type-brackets.html</code></a>, relational images use <a href=\"image-op.html\"><code>image-op.html</code></a>, and empty lists use <a href=\"empty-list-const.html\"><code>empty-list-const.html</code></a>.</li>" ^
   "</ul>",
   "\240\157\155\151[x/t]",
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
   "<p><strong>Decoupled Dedicated Symbol Reference Pages for Delimiters &amp; Brackets:</strong></p>" ^
   "<ul>" ^
   "<li><strong>Parentheses <code>( ... )</code></strong>: Grouping and application &mdash; see <a href=\"parentheses.html\"><code>parentheses.html</code></a>.</li>" ^
   "<li><strong>Stored-Type AST Brackets <code>[ ... @ ... ]</code></strong>: Scheme of types annotations &mdash; see <a href=\"stored-type-brackets.html\"><code>stored-type-brackets.html</code></a>.</li>" ^
   "<li><strong>Structural Square Brackets <code>[ ... ]</code></strong>: Lists and substitution &mdash; see <a href=\"square-brackets.html\"><code>square-brackets.html</code></a>.</li>" ^
   "<li><strong>Relational Image Brackets <code>f[A]</code></strong>: Class relational image &mdash; see <a href=\"image-op.html\"><code>image-op.html</code></a>.</li>" ^
   "<li><strong>Empty List Constant <code>[]</code></strong>: Empty hypothesis context &mdash; see <a href=\"empty-list-const.html\"><code>empty-list-const.html</code></a>.</li>" ^
   "<li><strong>Class Comprehension Braces <code>{ x | \240\157\155\151 }</code></strong>: Class comprehension &mdash; see <a href=\"class-comprehension.html\"><code>class-comprehension.html</code></a>.</li>" ^
   "<li><strong>Unordered Pair Braces <code>{ a, b }</code></strong>: Binary pair &mdash; see <a href=\"upair-op.html\"><code>upair-op.html</code></a>.</li>" ^
   "<li><strong>Singleton Braces <code>{ a }</code></strong>: Singleton set &mdash; see <a href=\"singleton-op.html\"><code>singleton-op.html</code></a>.</li>" ^
   "<li><strong>White Square Brackets <code>\226\159\166 ... \226\159\167</code></strong>: Antiquotation and evaluation only (never a scope delimiter) &mdash; see <a href=\"antiquotation.html\"><code>antiquotation.html</code></a>.</li>" ^
   "<li><strong>Metalevel Braces <code>\226\166\131 ... \226\166\132</code></strong>: A variable as a syntactic object &mdash; see <a href=\"metalevel-brackets.html\"><code>metalevel-brackets.html</code></a>.</li>" ^
   "<li><strong>Quotation Brackets <code>\226\128\185 ... \226\128\186</code></strong>: Explicit syntax coding &mdash; see <a href=\"quotation.html\"><code>quotation.html</code></a>.</li>" ^
   "<li><strong>Angle Brackets <code>\226\159\168 ... \226\159\169</code></strong>: Quotation (LaTeX form of <code>\226\128\185 ... \226\128\186</code>) and pair delimiters &mdash; see <a href=\"quotation.html\"><code>quotation.html</code></a>.</li>" ^
   "<li><strong>Antiquotation Brackets <code>\226\159\166 ... \226\159\167</code></strong>: Antiquotation (EAnti) &mdash; see <a href=\"antiquotation.html\"><code>antiquotation.html</code></a>.</li>" ^
   "<li><strong>Tuple Comma <code>,</code></strong>: Argument and tuple separator &mdash; see <a href=\"comma-delim.html\"><code>comma-delim.html</code></a>.</li>" ^
   "<li><strong>Binder Scope Dot <code>.</code></strong>: Binder scope dot &mdash; see <a href=\"dot-delim.html\"><code>dot-delim.html</code></a>.</li>" ^
   "<li><strong>Substitution Slash <code>/</code></strong>: Substitution separator &mdash; see <a href=\"subst-slash.html\"><code>subst-slash.html</code></a>.</li>" ^
   "</ul>",
   "((A \226\136\167 B) \226\134\146 {x:Class | (x \226\136\136 A) \226\136\167 (x \226\136\136 B)})",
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
   "Class | Variable | Class.Expression | Prop | Type | (A \226\134\146 B)",
   "Alphabet variables ranging over classes (<strong>class variables</strong> <code>x, y, z, A, B, C, X, Y : Class</code>), variable identifiers (<strong>variable-name variables</strong> <code>v : Variable</code>, <code>x : Name</code>), syntactic class terms (<strong>class expression variables</strong> <code>k, t : Class.Expression</code>), functions/relations (<code>f, g, R : Class</code>), propositions/types (<strong>type variables</strong> <code>A, B, X : Type</code> or <code>Prop</code>), dependent type families (<code>" ^ sTe ^ " : Bool \226\134\146 Type</code>), and branch terms (<code>" ^ st1 ^ ", " ^ st2 ^ "</code>).",
   "<p><strong>Core Ontological &amp; Syntactic Rules for Variables (See <code>FACTBOOK.md</code>):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Classes Cannot Be Free or Bound</strong>: A <code>Class</code> is a semantic collection, not a syntactic variable. Only <strong>variables</strong> have <strong>binder</strong> occurrences (at the binding site <code>{x | \240\157\155\151}</code>, <code>\226\136\128(x:Class)\240\157\155\151</code>, <code>let x = t in \240\157\155\151</code>, displayed in yellow with tooltip ending in <code>(binder)</code>), <strong>bound</strong> occurrences (inside the scope of a binder, displayed in yellow), or <strong>free</strong> occurrences (displayed in red).</li>" ^
   "<li><strong>Strict Sort Distinction</strong>: Obelisk distinguishes <code>variable</code> (<code>Variable</code>/<code>Name</code>), <code>class</code> (<code>Class</code>), <code>class variable</code> (<code>x : Class</code>), <code>variable-name variable</code> (<code>v : Variable</code> / <code>x : Name</code>), <code>class expression variable</code> (<code>k, t : Class.Expression</code>), <code>formula variable</code> (<code>\240\157\155\151 : Fm</code>), and <code>type variable</code> (<code>A, X : Type</code>).</li>" ^
   "<li><strong>Class Variables (<code>x, y, z, u, w, A, B, C, K, Q, X, Y, Z : Class</code>)</strong>: By default, object variables range over <code>Class</code>. Whether a class <code>x</code> is a set is expressed by the predicate <code>(x set)</code> (Entry " ^ ref_entry "DefIsSet" ^ "), never by changing its type away from <code>Class</code>.</li>" ^
   "<li><strong>Subscripted Dependent-Branch Variables (<code>" ^ sTe ^ ", " ^ st1 ^ ", " ^ st2 ^ "</code>)</strong>: Used in Entry " ^ ref_entry "DefSimpleConditional" ^ " and Entry " ^ ref_entry "DefDependentConditional" ^ " (<code>" ^ sIfDep ^ "</code>) for the target type family <code>" ^ sTe ^ "</code> and the true/false branch witnesses <code>" ^ st1 ^ "</code> and <code>" ^ st2 ^ "</code>.</li>" ^
   "</ul>",
   "\226\136\128(x:Class). \226\136\128(Y:Class). ((x \226\136\136 Y) \226\135\146 (x set))",
   [("class-type.html", "Default Domain Type Class"),
    ("variable-sort.html", "Syntactic Variable Sort Variable"),
    ("typing-colon.html", "Typing Colon (x : A)"),
    ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep)]),

  ("class-comprehension.html",
   "{ x | \240\157\155\151 }  /  \206\186",
   "\\{ x \\mid \\varphi \\} \\;/\\; \\kappa",
   "Class Comprehension Binder ({ x | \240\157\155\151 }, AST Constructor: CpKappa)",
   "Binder (Class-Forming Variable-Binding Functional Symbol)",
   "(Variable \195\151 Fm) \226\134\146 Class.Expression   |   Semantically: (Class \226\134\146 Bool) \226\134\146 Class",
   "The primitive class comprehension binder <code>{ x | \240\157\155\151 }</code> (also denoted <code>\206\186</code>) forms the class of all sets <code>x : Class</code> satisfying syntactic formula <code>\240\157\155\151 : Fm</code>. All three tokens <code>{</code>, <code>|</code>, and <code>}</code> in a comprehension expression resolve to this single binder symbol.",
   "<p><strong>Kernel AST &amp; Logical Specification of Class Comprehension:</strong></p>" ^
   "<ul>" ^
   "<li><strong>SML AST Constructor (in <code>ClassTerm</code> / <code>Class_p</code>, <code>typetheory.ML:554</code>)</strong>: <code>HC (CpKappa of 'Class_Truth_FUNEX)</code> where <code>'Class_Truth_FUNEX = Fm_LBound_id (LBound_id (LVariable_id vx, phi))</code>.</li>" ^
   "<li><strong>Constructor Arguments (Arity 1 variable-binding operator / 2 syntactic components)</strong>: <ol><li>Bound variable <code>x : Variable</code> (ranging over default object type <code>Class</code>; never <code>Set</code>),</li><li>Comprehension matrix / formula body <code>\240\157\155\151 : Fm</code> (<code>= Bool.Expression</code>).</li></ol></li>" ^
   "<li><strong>Metatype / Signature</strong>: <code>(Variable \195\151 Fm) \226\134\146 Class.Expression</code> (or semantic binder signature <code>(Class \226\134\146 Bool) \226\134\146 Class</code>).</li>" ^
   "<li><strong>Symbol Classification</strong>: <strong>Binder</strong> (variable-binding class-forming functional symbol). Clicking <code>{</code>, <code>|</code>, or <code>}</code> in <code>{x | \240\157\155\151}</code> always navigates to this single symbol page.</li>" ^
   "<li><strong>Defining Axiom &amp; Rule</strong>: Governed by <a href=\"../manual.html#RulClassComprehension\" class=\"sym-link\"><code>RulClassComprehension</code> (" ^ entry_num "RulClassComprehension" ^ ")</a> and <a href=\"../manual.html#AxmMetaClassComprehension\" class=\"sym-link\"><code>AxmMetaClassComprehension</code> (" ^ entry_num "AxmMetaClassComprehension" ^ ")</a>, printed in full below.</li>" ^
   "</ul>",
   "\226\136\128(k:Class.Expression)\226\136\128(x:Name)\226\136\128(\240\157\155\151:Fm)(FFI(k,\226\128\185x\226\128\186,\240\157\155\151) \226\134\146 ((\226\159\166k\226\159\167 \226\136\136 {\226\166\131x\226\166\132|\226\159\166\240\157\155\151\226\159\167}) \226\159\183 ((\226\159\166k\226\159\167 set) \226\136\167 (let \226\128\185x\226\128\186 = \226\159\166k\226\159\167 in \226\159\166\240\157\155\151\226\159\167))))",
   [rel_entry "RulClassComprehension",
    rel_entry "AxmMetaClassComprehension",
    ("in-pred.html", "Membership Predicate \226\136\136 (TpIn)"),
    ("set-pred.html", "Sethood Predicate set (TpSet)")]),

  ("impl-conn.html", "\226\128\148\226\134\146", "\\longrightarrow", "Material Implication Connective", "Logical Connective (MKTD1-system Formula Implication)", "Fm \195\151 Fm \226\134\146 Fm",
   "Primitive binary logical connective of material implication on formulas in MKTD1-system (Unicode: <code>\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131</code>, LaTeX: <code>\\longrightarrow</code>, Plain-text ASCII: <code>--&gt;</code>), governed by Hilbert axioms A01, A02 and Modus Ponens (Rule " ^ ref_entry "RulModusPonens" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpImpl of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:651</code>). Takes two formula arguments <code>(\240\157\155\130 : Fm, \240\157\155\131 : Fm)</code>. Distinguished across all three printing strategies (using a horizontal dash in front of the arrow in Unicode <code>\226\128\148\226\134\146</code> so it is twice as long in monospace fonts) from MKTD2-system's function space / type arrow <code>\226\134\146</code> (LaTeX <code>\\rightarrow</code>, ASCII <code>-&gt;</code>).</p>",
   "\240\157\155\130 \226\128\148\226\134\146 (\240\157\155\131 \226\128\148\226\134\146 \240\157\155\130)",
   [rel_entry "AxmPropWeakening", rel_entry "AxmPropFrege", rel_entry "RulModusPonens", ("func-arrow.html", "Function Space Type (MKTD2-system)")]),

  ("func-arrow.html", "\226\134\146", "\\rightarrow", "Function Space Arrow", "Type Constructor (MKTD2 kernel notation for \206\160 _ : A. B; .nbg constructor TArrow)", "Type \195\151 Type \226\134\146 Type",
   "Function space / non-dependent arrow type constructor in MKTD2-system and type signatures (Unicode: <code>A \226\134\146 B</code>, LaTeX: <code>\\rightarrow</code>, Plain-text ASCII: <code>-&gt;</code>), distinct from MKTD1-system's formula implication <code>\226\128\148\226\134\146</code> (<code>\\longrightarrow</code> / <code>--&gt;</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>TArrow (A, B)</code> in <code>nbg_compiler.ML</code> and non-dependent <code>Pi (\"_\", A, B)</code> in <code>dependent_syntax.ML</code>, as well as type family signatures such as <code>Bool \226\134\146 Type</code> in <code>" ^ sIfDep ^ "</code>.</p>",
   "A \226\134\146 (B \226\134\146 A)",
   [("impl-conn.html", "Material Implication (MKTD1-system)"), ("pi-binder.html", "Dependent Product \206\160 (Pi)"), rel_entry "DefDependentConditional"]),

  ("iff-conn.html", "\226\159\183", "\\longleftrightarrow", "Logical Bi-Implication Connective", "Logical Connective (MKTD1-system Formula Equivalence)", "Fm \195\151 Fm \226\134\146 Fm",
   "Binary bi-implication connective on formulas in MKTD1-system (Unicode: <code>\240\157\155\130 \226\159\183 \240\157\155\131</code>, LaTeX: <code>\\longleftrightarrow</code>, Plain-text ASCII: <code>&lt;--&gt;</code>), asserting logical equivalence of two formulas.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpIff of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:652</code>). Semantically equivalent to <code>(\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\128\148\226\134\146 \240\157\155\130)</code>. Distinguished from MKTD2-system's type equivalence <code>\226\134\148</code> (<code>\\leftrightarrow</code> / <code>&lt;-&gt;</code>).</p>",
   "(\240\157\155\130 \226\159\183 \240\157\155\131) \226\159\183 ((\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\128\148\226\134\146 \240\157\155\130))",
   [rel_entry "ThmExtensionality", ("impl-conn.html", "Implication (TpImpl)"), ("type-iff.html", "Type Equivalence (MKTD2-system)")]),

  ("type-iff.html", "\226\134\148", "\\leftrightarrow", "Type Equivalence Bi-Arrow", "Type Constructor (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", "Type \195\151 Type \226\134\146 Type",
   "Type-level equivalence / logical isomorphism in MKTD2-system (Unicode: <code>A \226\134\148 B</code>, LaTeX: <code>\\leftrightarrow</code>, Plain-text ASCII: <code>&lt;-&gt;</code>), defined as the product of function spaces <code>(A \226\134\146 B) \195\151 (B \226\134\146 A)</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>TIff (A, B)</code> in <code>nbg_compiler.ML</code>. Distinguished from MKTD1-system's formula bi-implication <code>\226\159\183</code> (<code>\\longleftrightarrow</code> / <code>&lt;--&gt;</code>).</p>",
   "(A \226\134\148 B) \226\137\161 ((A \226\134\146 B) \195\151 (B \226\134\146 A))",
   [("iff-conn.html", "Formula Bi-Implication (MKTD1-system)"), ("func-arrow.html", "Function Space Type"), ("prod-type.html", "Product Type \195\151")]),

  ("prod-type.html", "\195\151", "\\times", "Binary Cartesian Product Type", "Type Constructor (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", "Type \195\151 Type \226\134\146 Type",
   "Binary Cartesian product type in MKTD2-system (Unicode: <code>A \195\151 B</code>, LaTeX: <code>\\times</code>, Plain-text ASCII: <code>A * B</code>), inhabited by pairs <code>\226\159\168a, b\226\159\169</code> with projections <code>fst</code> and <code>snd</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>UBinaryProduct (A, B)</code> in <code>typetheory.ML</code>, <code>TProd (A, B)</code> in <code>nbg_compiler.ML</code>, and non-dependent <code>Sigma (\"_\", A, B)</code> in <code>dependent_syntax.ML</code>. Distinguished from MKTD1-system's formula conjunction <code>\226\136\167</code> (<code>\\land</code> / <code>/\\</code>).</p>",
   "(A \195\151 B) \226\134\146 A",
   [("and-conn.html", "Formula Conjunction \226\136\167 (MKTD1-system)"), ("sigma-binder.html", "Dependent Sum \206\163 (Sigma)")]),

  ("and-conn.html", "\226\136\167", "\\land", "Logical Conjunction Connective", "Logical Connective (MKTD1-system Formula Conjunction)", "Fm \195\151 Fm \226\134\146 Fm",
   "Binary logical conjunction connective on formulas in MKTD1-system (Unicode: <code>\240\157\155\130 \226\136\167 \240\157\155\131</code>, LaTeX: <code>\\land</code>, Plain-text ASCII: <code>/\\</code>), governed by axioms A03, A04, and A05.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpAnd of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:653</code>). Takes left conjunct <code>\240\157\155\130 : Fm</code> and right conjunct <code>\240\157\155\131 : Fm</code>.</p>",
   "(\240\157\155\130 \226\136\167 \240\157\155\131) \226\128\148\226\134\146 \240\157\155\130",
   [rel_entry "AxmPropConjLeft", rel_entry "AxmPropConjRight", rel_entry "AxmPropConjIntro", ("prod-type.html", "Product Type \195\151 (MKTD2-system)")]),

  ("or-conn.html", "\226\136\168", "\\lor", "Logical Disjunction Connective", "Logical Connective (MKTD1-system Formula Disjunction)", "Fm \195\151 Fm \226\134\146 Fm",
   "Binary inclusive logical disjunction connective on formulas in MKTD1-system (Unicode: <code>\240\157\155\130 \226\136\168 \240\157\155\131</code>, LaTeX: <code>\\lor</code>, Plain-text ASCII: <code>\\/</code>), governed by axioms A06, A07, and A08.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpOr of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:654</code>). Takes left disjunct <code>\240\157\155\130 : Fm</code> and right disjunct <code>\240\157\155\131 : Fm</code>.</p>",
   "\240\157\155\130 \226\128\148\226\134\146 (\240\157\155\130 \226\136\168 \240\157\155\131)",
   [rel_entry "AxmPropDisjLeft", rel_entry "AxmPropDisjRight", rel_entry "AxmPropDisjElim"]),

  ("neg-conn.html", "\194\172", "\\neg", "Logical Negation Connective", "Logical Connective (MKTD1-system Formula Negation)", "Fm \226\134\146 Fm",
   "Unary logical negation connective on formulas in MKTD1-system (Unicode: <code>\194\172\240\157\155\130</code>, LaTeX: <code>\\neg</code>, Plain-text ASCII: <code>~</code>), governed by axioms A09, A10, and Law of Excluded Middle A12.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpNeg of 'Truth_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:650</code>). Takes one formula argument <code>\240\157\155\130 : Fm</code>.</p>",
   "\240\157\155\130 \226\136\168 (\194\172\240\157\155\130)",
   [rel_entry "AxmPropNegElim", rel_entry "AxmPropNegIntro", rel_entry "AxmPropExcludedMiddle"]),

  ("top-const.html", "\226\138\164", "\\top", "Verum (Logical Truth Formula)", "Logical Formula Constant (MKTD1-system Sort Fm)", "Fm",
   "0-ary logical truth formula constant in MKTD1-system (Unicode: <code>\226\138\164</code>, LaTeX: <code>\\top</code>, Plain-text ASCII: <code>T</code>), postulated directly by Axiom A13 (<code>" ^ ref_entry "AxmPropVerum" ^ ": \226\138\164</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP TpTop</code> in <code>Truth_p</code> (<code>typetheory.ML:649</code>). 0-ary formula constructor of sort <code>Fm</code>. Strictly distinguished from MKTD2-system's Unit type <code>\240\157\159\153</code> (<code>Unit</code> / <code>\\mathbf{1}</code>) and from the Boolean value <code>true : Bool</code> (<code>\\mathsf{true}</code>).</p>",
   "\226\138\164",
   [rel_entry "AxmPropVerum", ("bot-const.html", "Falsum Formula \226\138\165"), ("unit-type.html", "Unit Type \240\157\159\153 (MKTD2-system)"), ("bool-true.html", "Boolean Value true : Bool")]),

  ("bot-const.html", "\226\138\165", "\\bot", "Falsum (Logical Absurdity Formula)", "Logical Formula Constant (MKTD1-system Sort Fm)", "Fm",
   "0-ary logical absurdity formula constant in MKTD1-system (Unicode: <code>\226\138\165</code>, LaTeX: <code>\\bot</code>, Plain-text ASCII: <code>F</code>), governed by Ex Falso Quodlibet A11 (<code>\226\138\165 -\226\134\146 \240\157\155\130</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP TpBot</code> in <code>Truth_p</code> (<code>typetheory.ML:648</code>). 0-ary formula constructor of sort <code>Fm</code>. Strictly distinguished from MKTD2-system's Void/Empty type <code>\240\157\159\152</code> (<code>Void</code> / <code>\\mathbf{0}</code>) and from the Boolean value <code>false : Bool</code> (<code>\\mathsf{false}</code>).</p>",
   "\226\138\165 \226\128\148\226\134\146 \240\157\155\130",
   [rel_entry "AxmPropExFalso", ("top-const.html", "Verum Formula \226\138\164"), ("void-type.html", "Void Type \240\157\159\152 (MKTD2-system)"), ("bool-false.html", "Boolean Value false : Bool")]),

  ("unit-type.html", "\240\157\159\153", "\\mathbf{1} \\; (\\mathsf{Unit} \\;/\\; \\top)", "Unit Type (Singleton Top Type)", "Type Constant (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", "Type",
   "Singleton / top type in MKTD2-system (Unicode: <code>\240\157\159\153</code>, LaTeX: <code>\\mathbf{1}</code> or <code>\\mathsf{Unit}</code> / <code>\\top</code>, Plain-text ASCII: <code>Unit</code>) with canonical inhabitant <code>()</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>UUnit</code> in <code>typetheory.ML</code> and <code>TTop</code> / <code>Const \"True\"</code> in MKTD2-system. Distinguished from MKTD1-system's formula Verum <code>\226\138\164 : Fm</code> (ASCII <code>T</code>) and from the Boolean value <code>true : Bool</code>.</p>",
   "() : \240\157\159\153",
   [("void-type.html", "Void Type \240\157\159\152 (MKTD2-system)"), ("top-const.html", "Formula Verum \226\138\164 (MKTD1-system)"), ("bool-true.html", "Boolean Value true : Bool")]),

  ("void-type.html", "\240\157\159\152", "\\mathbf{0} \\; (\\mathsf{Void} \\;/\\; \\bot)", "Void Type (Empty Bottom Type)", "Type Constant (.nbg surface language only (second checker NBGCompiler; not in the MKTD2 kernel))", "Type",
   "Uninhabited empty / bottom type in MKTD2-system (Unicode: <code>\240\157\159\152</code>, LaTeX: <code>\\mathbf{0}</code> or <code>\\mathsf{Void}</code> / <code>\\bot</code>, Plain-text ASCII: <code>Void</code>) with empty eliminator <code>abort</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>UVoid</code> in <code>typetheory.ML</code> and <code>TBottom</code> / <code>Const \"False\"</code> in MKTD2-system. Distinguished from MKTD1-system's formula Falsum <code>\226\138\165 : Fm</code> (ASCII <code>F</code>) and from the Boolean value <code>false : Bool</code>.</p>",
   "\206\160(A:Prop), (\240\157\159\152 \226\134\146 A)",
   [("unit-type.html", "Unit Type \240\157\159\153 (MKTD2-system)"), ("bot-const.html", "Formula Falsum \226\138\165 (MKTD1-system)"), ("bool-false.html", "Boolean Value false : Bool")]),

  ("bool-true.html", "true", "\\mathsf{true}", "Boolean Truth Value (true : Bool)", "Semantic Truth Value (metatheory; not a symbol of the MKTD1 or MKTD2 language)", "Bool",
   "Canonical truth value <code>true : Bool</code> (LaTeX: <code>\\mathsf{true}</code>, Unicode/ASCII: <code>true</code>) inhabiting the two-element Boolean type <code>Bool</code>.",
   "<p>Used as the first branch selector in polymorphic conditional <code>simple_if(T_e, true, t_1, t_2) = t_1</code> (Entry " ^ ref_entry "DefSimpleConditional" ^ ") and dependent conditional <code>" ^ sIfDep ^ "(true, t_1, t_2) = t_1</code> over <code>T_e : Bool \226\134\146 Type</code> (Entry " ^ ref_entry "DefDependentConditional" ^ "). Strictly distinct from MKTD1-system's formula Verum <code>\226\138\164 : Fm</code> (ASCII <code>T</code>) and MKTD2-system's type <code>Unit</code> (<code>\240\157\159\153</code>).</p>",
   "simple_if(" ^ sTe ^ ", true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1,
   [("bool-false.html", "Boolean Value false : Bool"), ("bool-sort.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep), rel_entry "DefSimpleConditional", rel_entry "DefDependentConditional"]),

  ("bool-false.html", "false", "\\mathsf{false}", "Boolean Falsity Value (false : Bool)", "Semantic Truth Value (metatheory; not a symbol of the MKTD1 or MKTD2 language)", "Bool",
   "Canonical falsity value <code>false : Bool</code> (LaTeX: <code>\\mathsf{false}</code>, Unicode/ASCII: <code>false</code>) inhabiting the two-element Boolean type <code>Bool</code>.",
   "<p>Used as the second branch selector in polymorphic conditional <code>simple_if(T_e, false, t_1, t_2) = t_2</code> (Entry " ^ ref_entry "DefSimpleConditional" ^ ") and dependent conditional <code>" ^ sIfDep ^ "(false, t_1, t_2) = t_2</code> over <code>T_e : Bool \226\134\146 Type</code> (Entry " ^ ref_entry "DefDependentConditional" ^ "). Strictly distinct from MKTD1-system's formula Falsum <code>\226\138\165 : Fm</code> (ASCII <code>F</code>) and MKTD2-system's type <code>Void</code> (<code>\240\157\159\152</code>).</p>",
   "simple_if(" ^ sTe ^ ", false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2,
   [("bool-true.html", "Boolean Value true : Bool"), ("bool-sort.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep), rel_entry "DefSimpleConditional", rel_entry "DefDependentConditional"]),

  ("forall-binder.html", "\226\136\128", "\\forall", "Universal Quantifier Binder (\226\136\128, AST Constructor: TpFora)", "Binder (Universal Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Primitive universal quantifier binder <code>\226\136\128(x:A), \240\157\155\151</code> (and bounded macro <code>\226\136\128(x\226\136\136Y), \240\157\155\151 \226\137\161 \226\136\128(x:Class), ((x\226\136\136Y)\226\134\146\240\157\155\151)</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFora of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:655</code>). <strong>Classification:</strong> Binder. Takes domain conglomerate type <code>A : UCol</code> (default <code>Class</code>) and bound formula abstraction <code>(x, \240\157\155\151)</code>.</p>",
   "(\226\136\128(x:X)\240\157\155\151) \226\134\146 (let x = t in \240\157\155\151)",
   [rel_entry "RulForallInstantiation", rel_entry "RulForallAbstraction"]),

  ("exists-binder.html", "\226\136\131", "\\exists", "Existential Quantifier Binder (\226\136\131, AST Constructor: TpExis)", "Binder (Existential Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Primitive existential quantifier binder <code>\226\136\131(x:A), \240\157\155\151</code> (and bounded macro <code>\226\136\131(x\226\136\136Y), \240\157\155\151 \226\137\161 \226\136\131(x:Class), ((x\226\136\136Y)\226\136\167\240\157\155\151)</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpExis of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:656</code>). <strong>Classification:</strong> Binder. Governed by Non-emptiness of Class (" ^ ref_entry "AxmDiscourseNonEmpty" ^ "), Exists Introduction (" ^ ref_entry "RulExistsInstantiation" ^ "), and Exists Elimination/Abstraction (" ^ ref_entry "RulExistsAbstraction" ^ ").</p>",
   "(let x = t in \240\157\155\151) \226\134\146 (\226\136\131(x:X)\240\157\155\151)",
   [rel_entry "AxmDiscourseNonEmpty", rel_entry "RulExistsInstantiation", rel_entry "RulExistsAbstraction"]),

  ("uniq-binder.html", "!", "!", "At-Most-One Uniqueness Binder (!, AST Constructor: TpUniq)", "Binder (Uniqueness Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Defined uniqueness binder <code>!(v:A), \240\157\155\151</code> asserting that at most one element of type <code>A</code> satisfies <code>\240\157\155\151</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpUniq of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:657</code>). <strong>Classification:</strong> Binder. Defined by Entry " ^ ref_entry "DefAtMostOneBinder" ^ ".</p>",
   "(!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 \226\136\128(v\226\130\129:A)\226\136\128(v\226\130\130:A)((\240\157\155\151[v\226\130\129/v] \226\136\167 \240\157\155\151[v\226\130\130/v]) \226\134\146 (v\226\130\129 = v\226\130\130))",
   [rel_entry "DefAtMostOneBinder", ("exists-uniq-binder.html", "Unique Existence \226\136\131! (TpExisUniq)")]),

  ("exists-uniq-binder.html", "\226\136\131!", "\\exists!", "Unique Existence Binder (\226\136\131!, AST Constructor: TpExisUniq)", "Binder (Unique Existence Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Defined unique-existence quantifier binder <code>\226\136\131!(v:A), \240\157\155\151</code> combining existence (<code>\226\136\131</code>) and uniqueness (<code>!</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpExisUniq of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:658</code>). <strong>Classification:</strong> Binder. Defined by Entry " ^ ref_entry "DefExistsUniqueBinder" ^ ".</p>",
   "(\226\136\131!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 ((\226\136\131(v:A)\226\159\166\240\157\155\151\226\159\167) \226\136\167 (!(v:A)\226\159\166\240\157\155\151\226\159\167))",
   [rel_entry "DefExistsUniqueBinder", ("uniq-binder.html", "Uniqueness Binder ! (TpUniq)")]),

  ("iota-binder.html", "\206\185", "\\iota", "Definite Description Binder (\206\185, AST Constructor: CpIota)", "Binder (Definite Description Operator)", "(Variable : Class) \195\151 Fm \226\134\146 Class.Expression   |   (Class \226\134\146 Bool) \226\134\146 Class",
   "Definite description binder <code>\206\185(x:Class), \240\157\155\151(x)</code> denoting the unique class satisfying <code>\240\157\155\151</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpIota of 'Class_Truth_FUNEX)</code> in <code>Class_p</code> (<code>typetheory.ML:573</code>). <strong>Classification:</strong> Binder.</p>",
   "(\226\136\131!(x:Class)\240\157\155\151(x)) \226\134\146 \240\157\155\151(\206\185(x:Class)\240\157\155\151(x))",
   [("exists-uniq-binder.html", "Unique Existence \226\136\131! (TpExisUniq)"), ("eps-binder.html", "Hilbert Choice \206\181 (CpEps)")]),

  ("eps-binder.html", "\206\181", "\\varepsilon", "Hilbert Indefinite Choice Binder (\206\181, AST Constructor: CpEps)", "Binder (Hilbert Indefinite Choice)", "(Variable : Class) \195\151 Fm \226\134\146 Class.Expression   |   (Class \226\134\146 Bool) \226\134\146 Class",
   "Hilbert indefinite choice binder <code>\206\181(x:Class), \240\157\155\151(x)</code> selecting a canonical witness when one exists.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpEps of 'Class_Truth_FUNEX)</code> in <code>Class_p</code> (<code>typetheory.ML:572</code>). <strong>Classification:</strong> Binder.</p>",
   "(\226\136\131(x:Class)\240\157\155\151(x)) \226\134\146 \240\157\155\151(\206\181(x:Class)\240\157\155\151(x))",
   [rel_entry "AxmSizeLimitation", ("iota-binder.html", "Definite Description \206\185 (CpIota)")]),

  ("lambda-binder.html", "\206\187", "\\lambda", "Function &amp; Family Abstraction Binder (\206\187, AST Constructor: EFun / Class Lambda)", "Binder (Function / Family Abstraction)", "(Variable : A) \195\151 B(x) \226\134\146 (\206\160(x:A), B(x))",
   "Variable-binding abstraction operator <code>\206\187(x:A). t(x)</code> constructing a class-family (" ^ ref_entry "ThmFamilyEvaluation" ^ ") or dependent function in <code>\206\160(x:A), B(x)</code> (" ^ ref_entry "ThmSigmaModel" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>EFun of (UCol * 'a LBound_id)</code> and class-family comprehension <code>{(x,s) | s sss t}</code> (Entry " ^ ref_entry "ThmFamilyEvaluation" ^ "). <strong>Classification:</strong> Binder.</p>",
   "(\206\187(x:Class). t(x))(a) = t(a)",
   [rel_entry "ThmFamilyEvaluation", rel_entry "ThmPiPredicateModel"]),

  ("sigma-binder.html", "\206\163", "\\Sigma", "Dependent Sum Type Binder (\206\163, Entry " ^ ref_entry "ThmSigmaModel" ^ ")", "Binder / Type Constructor (Dependent Sum)", "(F : Family) \226\134\146 Class   |   (x : A) \195\151 B(x) \226\134\146 Type",
   "Dependent sum / disjoint union constructor <code>\206\163(B)</code> consisting of all Dunaev pairs <code>(x, y)</code> with <code>x \226\136\136 Dom(B)</code> and <code>y \226\136\136 B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Defined class/type binder in Entry " ^ ref_entry "ThmSigmaModel" ^ " (<code>Sigma_def_entry</code>). <strong>Classification:</strong> Binder / Dependent Type Constructor.</p>",
   "((x,y) \226\136\136 \206\163(B)) \226\159\183 ((x \226\136\136 Dom(B)) \226\136\167 (y \226\136\136 B(x)))",
   [rel_entry "ThmSigmaModel", ("pi-binder.html", "Dependent Product \206\160 (Entry " ^ ref_entry "ThmSigmaModel" ^ ")")]),

  ("pi-binder.html", "\206\160", "\\Pi", "Dependent Product Type Binder (\206\160, Entry " ^ ref_entry "ThmSigmaModel" ^ ")", "Binder / Type Constructor (Dependent Product)", "(F : Family) \226\134\146 Class   |   (x : A) \195\151 B(x) \226\134\146 Type",
   "Dependent product constructor <code>\206\160(B)</code> consisting of all families <code>f</code> with <code>Dom(f) = Dom(B)</code> and <code>\226\136\128(x\226\136\136Dom(B))(f(x) \226\136\136 B(x))</code>.",
   "<p><strong>SML AST Constructor:</strong> Defined class/type binder in Entry " ^ ref_entry "ThmSigmaModel" ^ " (<code>Pi_def_entry</code>). <strong>Classification:</strong> Binder / Dependent Type Constructor.</p>",
   "(f \226\136\136 \206\160(B)) \226\159\183 ((f family) \226\136\167 (Dom(f)=Dom(B)) \226\136\167 \226\136\128(x\226\136\136Dom(B))(f(x)\226\136\136B(x)))",
   [rel_entry "ThmPiPredicateModel", ("sigma-binder.html", "Dependent Sum \206\163 (Entry " ^ ref_entry "ThmSigmaModel" ^ ")")]),

  ("in-pred.html", "\226\136\136", "\\in", "Primitive Class Membership Predicate (\226\136\136, AST Constructor: TpIn)", "Predicate Symbol (Binary Primitive Relation)", "Class \195\151 Class \226\134\146 Bool   |   Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "Undefinable primitive binary membership predicate <code>x \226\136\136 Y</code> asserting that class <code>x</code> is an element of class <code>Y</code> (which implies <code>x set</code> by Entry " ^ ref_entry "DefIsSet" ^ "). Never used for typing (use <code>:</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpIn of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:659</code>). Takes two class term arguments <code>(x : Class, Y : Class)</code>.</p>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [rel_entry "RulClassComprehension", rel_entry "DefIsSet", rel_entry "ThmExtensionality"]),

  ("notin-pred.html", "\226\136\137", "\\notin", "Defined Negated Class Membership Predicate (\226\136\137)", "Predicate Symbol (Binary Defined Relation)", "Class \195\151 Class \226\134\146 Bool   |   Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "Defined binary negated membership predicate <code>x \226\136\137 Y</code> asserting that class <code>x</code> is not an element of class <code>Y</code> (defined as <code>\194\172(x \226\136\136 Y)</code>).",
   "<p><strong>SML AST Representation:</strong> Formed by applying logical negation <code>HP (TpNeg ...)</code> to the primitive membership relation <code>HP (TpIn (x, Y))</code> in <code>Truth_p</code> (<code>typetheory.ML</code>). Asserts that class <code>x</code> is not a member of class <code>Y</code>.</p>" ^
   "<p>In <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>, <code>x \226\136\137 Y</code> is logically equivalent to <code>\194\172(x \226\136\136 Y)</code>. In particular, for the empty set <code>\226\136\133</code>, <code>\226\136\128(x:Class)(x \226\136\137 \226\136\133)</code> holds unconditionally by Entry " ^ ref_entry "DefEmptySet" ^ ".</p>",
   "\226\136\128(x:Class)(x \226\136\137 \226\136\133)",
   [("in-pred.html", "Membership Predicate \226\136\136 (TpIn)"), ("neg-conn.html", "Negation Connective \194\172 (TpNeg)"), rel_entry "DefEmptySet", rel_entry "DefIsSet"]),

  ("eq-pred.html", "=", "=", "Class &amp; Term Equality Predicate (=, AST Constructor: TpEq)", "Predicate Symbol (Binary Identity Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool   |   A \195\151 A \226\134\146 Bool",
   "Binary identity predicate <code>X = Y</code> on classes and typed terms, governed by Left/Right \226\136\136-Soundness (" ^ ref_entry "AxmLeftInSound" ^ ", " ^ ref_entry "AxmRightInSound" ^ "), Extensionality (" ^ ref_entry "ThmExtensionality" ^ "), and Intensionality (" ^ ref_entry "ThmIntensionality" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpEq of (UCol * 'a * 'a))</code> in <code>Truth_p</code> (<code>typetheory.ML:660</code>). Takes conglomerate type <code>A : UCol</code> and two operands <code>(X : A, Y : A)</code>.</p>",
   "(\226\136\128(z:Class)((z \226\136\136 X) \226\159\183 (z \226\136\136 Y))) \226\134\146 (X = Y)",
   [rel_entry "AxmLeftInSound", rel_entry "AxmRightInSound", rel_entry "ThmExtensionality", rel_entry "ThmIntensionality"]),

  ("neq-pred.html", "\226\137\160", "\\neq", "Defined Class &amp; Term Inequality Predicate (\226\137\160)", "Predicate Symbol (Binary Defined Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool   |   A \195\151 A \226\134\146 Bool",
   "Defined binary inequality predicate <code>X \226\137\160 Y</code> asserting that <code>X</code> and <code>Y</code> are distinct objects (defined as <code>\194\172(X = Y)</code>).",
   "<p><strong>SML AST Representation:</strong> Formed by applying logical negation <code>HP (TpNeg ...)</code> to the identity relation <code>HP (TpEq (A, X, Y))</code> in <code>Truth_p</code> (<code>typetheory.ML</code>). Asserts that classes or typed terms <code>X</code> and <code>Y</code> do not denote the same object.</p>" ^
   "<p>In <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>, <code>X \226\137\160 Y</code> is logically equivalent to <code>\194\172(X = Y)</code>. In particular, the empty set and the universal class are provably distinct: <code>\226\136\133 \226\137\160 \240\157\146\177</code>.</p>",
   "\226\136\133 \226\137\160 \240\157\146\177",
   [("eq-pred.html", "Equality Predicate = (TpEq)"), ("neg-conn.html", "Negation Connective \194\172 (TpNeg)"), rel_entry "ThmExtensionality", rel_entry "DefUniversalClass"]),

  ("sub-pred.html", "\226\138\134", "\\subseteq", "Subclass Inclusion Predicate (\226\138\134, AST Constructor: TpSub)", kind_binary_rel, sig_binary_rel,
   "Binary subclass inclusion predicate <code>X \226\138\134 Y</code> defined by <code>\226\136\128(z:Class)((z\226\136\136X) \226\134\146 (z\226\136\136Y))</code> (Entry " ^ ref_entry "DefSubclass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSub of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:679</code>). Takes two class arguments <code>(X : Class, Y : Class)</code>.</p>",
   "\226\136\128(X:Class)\226\136\128(Y:Class)((X \226\138\134 Y) \226\159\183 (\226\136\128(z:Class)((z \226\136\136 X) \226\134\146 (z \226\136\136 Y))))",
   [rel_entry "DefSubclass", ("in-pred.html", "Membership \226\136\136 (TpIn)")]),

  ("set-pred.html", "set", "\\mathrm{set}", "Sethood Predicate (set, AST Constructor: TpSet)", kind_unary_postfix_pred, sig_unary_pred,
   "Unary sethood predicate <code>X set</code> asserting that class <code>X</code> is an element of some class <code>Y</code> (Entry " ^ ref_entry "DefIsSet" ^ "). Variables always keep default type <code>Class</code>; sethood is always a predicate on <code>Class</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSet of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:661</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [rel_entry "DefIsSet", ("proper-pred.html", "Proper Class Predicate proper (TpProper)")]),

  ("proper-pred.html", "proper", "\\mathrm{proper}", "Proper Class Predicate (proper, AST Constructor: TpProper)", kind_unary_postfix_pred, sig_unary_pred,
   "Unary predicate <code>K proper</code> asserting that class <code>K</code> is not a set: <code>\194\172(K set)</code> (Entry " ^ ref_entry "DefIsProperClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpProper of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:662</code>). Takes one class argument <code>K : Class</code>.</p>",
   "\226\136\128(K:Class)((K proper) \226\159\183 (\194\172(K set)))",
   [rel_entry "DefIsProperClass", ("set-pred.html", "Sethood Predicate set (TpSet)")]),

  ("emptyset-const.html", "\226\136\133", "\\emptyset", "Empty Class Constant (\226\136\133, AST Constructor: CpEmptySet)", kind_constant, sig_constant,
   "0-ary class constant <code>\226\136\133 = {x | \226\138\165}</code> denoting the unique empty class/set (Entry " ^ ref_entry "DefEmptySet" ^ ") and the ordinal <code>0</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpEmptySet</code> in <code>Class_p</code> (<code>typetheory.ML:555</code>). 0-ary constant taking no arguments.</p>",
   "\226\136\133 = {x | \226\138\165}",
   [rel_entry "DefEmptySet", rel_entry "ThmEmptySetIsSubclass"]),

  ("universal-class-const.html", "V", "\\mathrm{V}", "Universal Class of All Sets (V, AST Constructor: CpSets)", kind_constant, sig_constant,
   "0-ary class constant <code>V = {x | \226\138\164}</code> denoting the proper class of all sets (Entry " ^ ref_entry "DefUniversalClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpSets</code> in <code>Class_p</code> (<code>typetheory.ML:556</code>). 0-ary constant taking no arguments.</p>",
   "\240\157\146\177 = {x | \226\138\164}",
   [rel_entry "DefUniversalClass", ("class-comprehension.html", "Class Comprehension {x|\240\157\155\151} (CpKappa)")]),

  ("power-op.html", "\240\157\146\171", "\\mathcal{P}", "Powerclass / Powerset Functional Symbol (\240\157\146\171, AST Constructor: CpPower)", kind_unary_op, sig_unary_op,
   "Unary functional symbol <code>\240\157\146\171(X) = {y | y \226\138\134 X}</code> mapping any class <code>X</code> to the class of all its subsets (Entry " ^ ref_entry "DefPowerClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpPower of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:559</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\240\157\146\171(X) = {y | y \226\138\134 X})",
   [rel_entry "AxmExponent", rel_entry "DefPowerfulClass"]),

  ("trans-pred.html", "Tr", "\\mathrm{Tr}", "Transitive Class Predicate (Tr, AST Constructor: TpTrans)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Tr(X)</code> asserting that every element of <code>X</code> is a subclass of <code>X</code> (Entry " ^ ref_entry "DefTransitiveClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpTrans of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:664</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(Tr(X) \226\159\183 (\226\136\128(y:Class)((y \226\136\136 X) \226\134\146 (y \226\138\134 X))))",
   [rel_entry "DefTransitiveClass", ("ord-pred.html", "Ordinal Predicate Ord (TpOrd)")]),

  ("ord-pred.html", "Ord", "\\mathrm{Ord}", "Ordinal Class Predicate (Ord, AST Constructor: TpOrd)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Ord(X)</code> asserting that <code>X</code> is transitive and all its elements are transitive (Entry " ^ ref_entry "DefOrdinalClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpOrd of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:670</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(Ord(X) \226\159\183 (Tr(X) \226\136\167 (\226\136\128(y:Class)((y \226\136\136 X) \226\134\146 Tr(y)))))",
   [rel_entry "DefOrdinalClass", ("on-const.html", "Ordinal Class On (CpOn)")]),

  ("on-const.html", "On", "\\mathrm{On}", "Class of All Ordinals Constant (On, AST Constructor: CpOn)", kind_constant, sig_constant,
   "0-ary class constant <code>On = {x | Ord(x)}</code> denoting the proper class of all ordinal sets (Entry " ^ ref_entry "DefClassOfOrdinals" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpOn</code> in <code>Class_p</code> (<code>typetheory.ML:557</code>). 0-ary constant taking no arguments.</p>",
   "On = {x | Ord(x)}",
   [rel_entry "DefClassOfOrdinals", ("ord-pred.html", "Ordinal Predicate Ord (TpOrd)")]),

  ("bigunion-op.html", "\226\139\131", "\\bigcup", "Unary Class Union Functional Symbol (\226\139\131, AST Constructor: CpUnion)", kind_unary_op, sig_unary_op,
   "Unary union functional symbol <code>\226\139\131X = {z | \226\136\131(y:Class)((z\226\136\136y) \226\136\167 (y\226\136\136X))}</code> (Entry " ^ ref_entry "DefUnaryUnion" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpUnion of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:570</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\226\139\131X = {z | \226\136\131(y:Class)((z \226\136\136 y) \226\136\167 (y \226\136\136 X))})",
   [rel_entry "DefUnaryUnion", rel_entry "DefBinaryUnion"]),

  ("biginter-op.html", "\226\139\130", "\\bigcap", "Unary Class Intersection Functional Symbol (\226\139\130, AST Constructor: CpInter)", kind_unary_op, sig_unary_op,
   "Unary intersection functional symbol <code>\226\139\130X = {z | \226\136\128(y:Class)((y\226\136\136X) \226\134\146 (z\226\136\136y))}</code> (Entry " ^ ref_entry "DefUnaryIntersection" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpInter of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:569</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\226\139\130X = {z | \226\136\128(y:Class)((y \226\136\136 X) \226\134\146 (z \226\136\136 y))})",
   [rel_entry "DefUnaryIntersection", ("bigunion-op.html", "Unary Union \226\139\131 (CpUnion)")]),

  ("binunion-op.html", "\226\136\170", "\\cup", "Binary Class Union Functional Symbol (\226\136\170, AST Constructor: CpBinUnion)", kind_binary_op, sig_binary_op,
   "Binary class union functional symbol <code>A \226\136\170 B = {x | (x\226\136\136A) \226\136\168 (x\226\136\136B)}</code> (Entry " ^ ref_entry "DefBinaryUnion" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpBinUnion of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:568</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\170 B) = {x | (x \226\136\136 A) \226\136\168 (x \226\136\136 B)})",
   [rel_entry "DefBinaryUnion", ("bininter-op.html", "Binary Intersection \226\136\169 (CpBinInter)")]),

  ("bininter-op.html", "\226\136\169", "\\cap", "Binary Class Intersection Functional Symbol (\226\136\169, AST Constructor: CpBinInter)", kind_binary_op, sig_binary_op,
   "Binary class intersection functional symbol <code>A \226\136\169 B = {x | (x\226\136\136A) \226\136\167 (x\226\136\136B)}</code> (Entry " ^ ref_entry "DefBinaryIntersection" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpBinInter of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:567</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\169 B) = {x | (x \226\136\136 A) \226\136\167 (x \226\136\136 B)})",
   [rel_entry "DefBinaryIntersection", ("binunion-op.html", "Binary Union \226\136\170 (CpBinUnion)")]),

  ("dom-op.html", "Dom", "\\mathrm{Dom}", "Domain Functional Symbol (Dom, AST Constructor: CpDom)", kind_unary_op, sig_unary_op,
   "Unary functional symbol <code>Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}</code> returning the domain class of relation <code>F</code> (Entry " ^ ref_entry "DefBigDomain" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpDom of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:560</code>). Takes one class argument <code>F : Class</code>.</p>",
   "Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}",
   [rel_entry "DefBigDomain", ("valof-op.html", "Value Operator valOf (CpValOf)")]),

  ("valof-op.html", "valOf  /  F(x)", "\\mathrm{valOf}(F, x)", "Class Relation Evaluation Functional Symbol (valOf, AST Constructor: CpValOf)", kind_binary_op, sig_binary_op,
   "Binary functional symbol <code>F(x) = \226\139\131{y | (x,y) \226\136\136 F}</code> evaluating a class relation/family <code>F</code> at argument <code>x</code> (Entry " ^ ref_entry "DefDependentConditional" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpValOf of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:566</code>). Takes two class arguments <code>(F : Class, x : Class)</code>.</p>",
   "F(x) = \226\139\131{y | (x,y) \226\136\136 F}",
   [rel_entry "DefValueAtArg", ("dom-op.html", "Domain Dom (CpDom)")]),

  ("image-op.html", "f[A]", "f[A]", "Relational Image Functional Symbol (f[A], AST Constructor: CpImage)", kind_binary_op, sig_binary_op,
   "Binary functional symbol <code>f[A] = {y | \226\136\131(x\226\136\136A)(y = f(x))}</code> returning the image of class <code>A</code> under <code>f</code> (Entry " ^ ref_entry "DefValueAtArg" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpImage of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:563</code>). Takes two class arguments <code>(f : Class, A : Class)</code>.</p>",
   "f[A] = {y | \226\136\131(x \226\136\136 A)(y = f(x))}",
   [rel_entry "DefRelationalImage", ("valof-op.html", "Value Operator valOf (CpValOf)")]),

  ("singleton-op.html", "{a}", "\\{a\\}", "Singleton Class Functional Symbol ({a}, AST Constructor: CpSingleton)", kind_unary_op, sig_unary_op,
   "Unary functional symbol <code>{a} = {x | (a set) \226\134\146 (x = a)}</code> (Entry " ^ ref_entry "DefSingletonSet" ^ "). Clicking <code>{</code> or <code>}</code> in a 1-element brace expression <code>{a}</code> navigates to this page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpSingleton of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:561</code>). Takes one class argument <code>a : Class</code>.</p>",
   "{a} = {x | (a set) \226\134\146 (x = a)}",
   [rel_entry "DefSingletonSet", ("singleton-pred.html", "Singleton Predicate singleton (TpSingleton)"), ("upair-op.html", "Unordered Pair {a,b} (CpUPair)")]),

  ("singleton-pred.html", "singleton", "\\mathrm{singleton}", "Singleton Class Predicate (singleton, AST Constructor: TpSingleton)", kind_unary_postfix_pred, sig_unary_pred,
   "Unary postfix predicate symbol <code>(s singleton) \226\159\183 \226\136\131(y:Class)((y set) \226\136\167 (s = {y}))</code> (Entry " ^ ref_entry "DefIsSingleton" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSingleton of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:672</code>). Printed in postfix notation <code>(s singleton)</code> by <code>03_printers.ML</code>. Takes one class term argument <code>s : Class.Expression</code> to form a formula <code>(s singleton) : Fm</code>.</p>",
   "\226\136\128(s:Class)((s singleton) \226\159\183 (\226\136\131(y:Class)((y set) \226\136\167 (s = {y}))))",
   [rel_entry "DefIsSingleton", ("singleton-op.html", "Singleton Operator {a} (CpSingleton)")]),

  ("upair-op.html", "{a, b}", "\\{a, b\\}", "Unordered Pair Functional Symbol ({a, b}, AST Constructor: CpUPair)", kind_binary_op, sig_binary_op,
   "Binary functional symbol <code>{a, b} = {a} \226\136\170 {b}</code> (Entry " ^ ref_entry "DefUnorderedPair" ^ "). Clicking <code>{</code> or <code>}</code> in a 2-element pair expression <code>{a, b}</code> navigates to this page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpUPair of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:564</code>). Takes two class arguments <code>(a : Class, b : Class)</code>.</p>",
   "{a, b} = {a} \226\136\170 {b}",
   [rel_entry "DefUnorderedPair", rel_entry "DefPairfulClass"]),

  ("opair-op.html", "(a, b)", "(a, b)", "Ordered Class-Pair Functional Symbol ((A, B), AST Constructors: CpOPair in 3.76 vs. CpKuratowskiPair in 3.52)", kind_binary_op, sig_binary_op,
   "Binary ordered pair notation: in Entry <code>DefDunaevOrderedPair</code> (3.76, <code>CpOPair</code>), denotes the 3-layer marker-tagged Dunaev class pair <code>D_mark(A, B) = M_3(A, 1) \226\136\170 M_3(B, 2)</code> supporting arbitrary proper classes; in Entry <code>DefKuratowskiPair</code> (3.52, <code>CpKuratowskiPair</code>), denotes the classical Kuratowski set pair <code>K(a, b) = {{a, a}, {a, b}}</code> (injective only when <code>Set(a) \226\136\167 Set(b)</code>).",
   "<p><strong>Distinguishing the Three Ordered-Pair Constructors in Obelisk:</strong></p>" ^
   "<ul>" ^
   "<li><strong>1. 3-Layer Marker-Tagged Dunaev Class Pair (<code>CpOPair</code>, Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>)</strong>: Defined for arbitrary classes <code>A, B : Class</code> using purely unordered set braces (<code>CpSingleton</code>, <code>CpUPair</code>) via <code>S_3(a) = {{{a}}}</code>, <code>M_3(A, n) = {{0, n}} \226\136\170 {{S_3(a), n} | a \226\136\136 A}</code>, and <code>D_mark(A, B) = M_3(A, 1) \226\136\170 M_3(B, 2)</code>. Its empty-pair value is nonempty: <code>D_mark(0, 0) = {{0, 1}, {0, 2}} \226\137\160 \226\136\133</code>, and for proper class <code>V</code> and <code>\226\136\133</code>, <code>pr1(D_mark(V, \226\136\133)) = V</code> and <code>pr2(D_mark(V, \226\136\133)) = \226\136\133</code> (Entries " ^ ref_entry "ThmDunaevFirstProjection" ^ ", " ^ ref_entry "ThmDunaevSecondProjection" ^ "). Used as the pair constructor in binary relations, <code>Dom</code>, <code>valOf</code>, and <code>\206\163/\206\160</code> models.</li>" ^
   "<li><strong>2. Kuratowski Set Pair (<code>CpKuratowskiPair</code>, Entry " ^ ref_entry "DefKuratowskiPair" ^ " <code>3.52</code>)</strong>: Defined by <code>K(a, b) = {{a, a}, {a, b}}</code>. Requires explicit sethood guards <code>Set(a) \226\136\167 Set(b)</code> to recover components injectively (collapses on proper classes since <code>{V} = \226\136\133</code>), and satisfies <code>K(0, 0) = {{0}} = {1} \226\137\160 \226\136\133</code>.</li>" ^
   "<li><strong>3. Book Recursive Class Pair (<code>070_ordered_pair.tex</code>, <code>P_rec</code>)</strong>: Satisfies <code>P_rec(A, B) = {P_rec(0, a) | a \226\136\136 A} \226\136\170 {P_rec(1, b) | b \226\136\136 B}</code> with empty-pair value <code>P_rec(0, 0) = \226\136\133</code>.</li>" ^
   "</ul>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A, B) = (mark(A, 1) \226\136\170 mark(B, 2)))",
   [rel_entry "DefDunaevOrderedPair", rel_entry "DefKuratowskiPair", ("mark-op.html", "List Tagging mark (Entries 3.51 &amp; 3.76)"), ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

  ("set-valued-pred.html", "set-valued", "\\text{set-valued}", "Set-Valued Relation Predicate (set-valued, AST Constructor: TpSetValued)", kind_unary_postfix_pred, sig_unary_pred,
   "Unary hyphenated postfix predicate symbol <code>(F set-valued) \226\159\183 \226\136\128(x:Class)(x \226\136\136 Dom(F) \226\128\148\226\134\146 (F(x) set))</code> (Entry " ^ ref_entry "DefIsSetValued" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSetValued of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:675</code>). Printed in postfix syntax <code>(F set-valued)</code> as a single hyphenated predicate symbol taking one class term <code>F : Class.Expression</code> and producing a formula in <code>Fm</code>.</p>",
   "\226\136\128(F:Class)((F set-valued) \226\159\183 (\226\136\128(x:Class)((x \226\136\136 Dom(F)) \226\128\148\226\134\146 (F(x) set))))",
   [rel_entry "DefIsSetValued", ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("concentrated-pred.html", "concentrated set values", "\\mathsf{concentrated\\ set\\ values}", "Concentrated Set Values Multi-Word Predicate Symbol (concentrated set values, AST Constructor: TpConcentrated)", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", sig_unary_pred,
   "Single indivisible multi-word unary postfix predicate symbol <code>(F concentrated set values)</code> asserting that for every <code>x \226\136\136 Dom(F)</code>, if <code>F(x)</code> is a set then the fiber <code>{y | (x,y)\226\136\136F}</code> is a singleton (Entry " ^ ref_entry "DefHasConcentratedValues" ^ ").",
   "<p><strong>SML AST Constructor &amp; Multi-Word Symbol Architecture:</strong> <code>HP (TpConcentrated of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:673</code>), printed by <code>03_printers.ML:2501</code> as <code>(F concentrated set values)</code>. In formal mathematical logic, a <strong>predicate symbol</strong> of arity 1 is an atomic syntactic formation operator of syntactic type <code>Class.Expression \226\134\146 Fm</code>; even though its surface notation contains whitespace between three English words, <code>concentrated set values</code> is <strong>one single unary predicate symbol</strong> (NOT three separate symbols, and the word <code>set</code> inside it is part of this predicate symbol's name, not the standalone sethood predicate <code>TpSet</code>).</p>",
   "\226\136\128(F:Class)((F concentrated set values) \226\159\183 (\226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) set)) \226\128\148\226\134\146 ({y | (x,y) \226\136\136 F} singleton))))",
   [rel_entry "DefHasConcentratedValues", rel_entry "DefFamily", ("flat-pred.html", "Flat Proper Values Predicate flat proper values (TpFlat)"), ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("flat-pred.html", "flat proper values", "\\mathsf{flat\\ proper\\ values}", "Flat Proper Values Multi-Word Predicate Symbol (flat proper values, AST Constructor: TpFlat)", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", sig_unary_pred,
   "Single indivisible multi-word unary postfix predicate symbol <code>(F flat proper values)</code> asserting that proper-class fibers of <code>F</code> are stored directly via their elements (Entry " ^ ref_entry "DefFlatValues" ^ ").",
   "<p><strong>SML AST Constructor &amp; Multi-Word Symbol Architecture:</strong> <code>HP (TpFlat of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:672</code>), printed by <code>03_printers.ML:2502</code> as <code>(F flat proper values)</code>. Just like <code>concentrated set values</code>, the three-word phrase <code>flat proper values</code> is <strong>one single unary postfix predicate symbol</strong> of syntactic signature <code>Class.Expression \226\134\146 Fm</code> (and semantic signature <code>Class \226\134\146 Bool</code>), not three separate tokens (the word <code>proper</code> inside it is part of this single symbol's name, not a separate invocation of <code>TpProper</code>).</p>",
   "\226\136\128(F:Class)((F flat proper values) \226\159\183 (\226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) proper)) \226\128\148\226\134\146 (\226\136\128(y:Class)(((x,y) \226\136\136 F) \226\159\183 (y \226\136\136 F(x)))))))",
   [rel_entry "DefFlatValues", rel_entry "DefFamily", ("concentrated-pred.html", "Concentrated Set Values Predicate concentrated set values (TpConcentrated)"), ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("family-pred.html", "family", "\\mathrm{family}", "Set-and-Class-Valued Family Predicate (family, AST Constructor: TpFamily)", kind_unary_postfix_pred, sig_unary_pred,
   "Unary postfix predicate symbol <code>(F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values))</code> (Entry " ^ ref_entry "DefFamily" ^ "), defining a unified set-and-class-valued family in terms of the two multi-word unary postfix predicate symbols <code>concentrated set values</code> (<code>TpConcentrated</code>) and <code>flat proper values</code> (<code>TpFlat</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFamily of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:674</code>), printed in postfix notation <code>(F family)</code>. Takes one class term argument <code>F : Class.Expression</code> to construct the formula <code>(F family) : Fm</code>.</p>",
   "\226\136\128(F:Class)((F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values)))",
   [rel_entry "DefFamily", ("class-func-pred.html", "Class-Function Predicate class-function (TpClassFunc)")]),

  ("class-func-pred.html", "class-function", "\\text{class-function}", "Class-Function Predicate (class-function, AST Constructor: TpClassFunc)", kind_unary_postfix_pred, sig_unary_pred,
   "Unary hyphenated postfix predicate symbol <code>(F class-function) \226\159\183 ((F family) \226\136\167 (F set-valued))</code> (Entry " ^ ref_entry "DefClassFunction" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpClassFunc of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:676</code>), printed in postfix syntax <code>(F class-function)</code>. Takes one class term argument <code>F : Class.Expression</code> to construct a formula in <code>Fm</code>.</p>",
   "\226\136\128(F:Class)((F class-function) \226\159\183 ((F family) \226\136\167 (F set-valued)))",
   [rel_entry "DefClassFunction", ("func-pred.html", "Set-Sized Function Predicate function (TpFunc)")]),

  ("injective-pred.html", "injective", "\\mathrm{injective}", "Injective Class-Function Predicate (injective, AST Constructor: TpInjective)", kind_unary_pred, sig_unary_pred,
   "Unary predicate asserting that <code>F</code> is a class-function that is one-to-one on <code>Dom(F)</code> (Entry " ^ ref_entry "DefInjectiveClassFunction" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpInjective of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:677</code>). Takes one class argument <code>F : Class</code>.</p>",
   "\226\136\128(F:Class)((F injective) \226\159\183 ((F class-function) \226\136\167 \226\136\128(x:Class)\226\136\128(y:Class)(((x \226\136\136 Dom(F)) \226\136\167 ((y \226\136\136 Dom(F)) \226\136\167 (F(x) = F(y)))) \226\128\148\226\134\146 (x = y))))",
   [rel_entry "DefInjectiveClassFunction", ("class-func-pred.html", "Class-Function class-function (TpClassFunc)"), ("card-leq-pred.html", "Cardinality Order \226\170\175 (TpLessEq)")]),

  ("func-pred.html", "function", "\\mathrm{function}", "Set-Sized Function Predicate (function, AST Constructor: TpFunc)", kind_unary_pred, sig_unary_pred,
   "Unary postfix predicate symbol <code>(f function) \226\159\183 ((f class-function) \226\136\167 (f set))</code> (Entry " ^ ref_entry "DefSetFunction" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFunc of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:678</code>), printed in postfix notation <code>(f function)</code>.</p>",
   "\226\136\128(f:Class)((f function) \226\159\183 ((f class-function) \226\136\167 (f set)))",
   [rel_entry "DefSetFunction", ("class-func-pred.html", "Class-Function class-function (TpClassFunc)")]),

  ("semi-singleton-pred.html", "semi-singleton", "\\text{semi-singleton}", "Semi-Singleton Class Predicate (semi-singleton, Entry " ^ ref_entry "DefSemiSingleton" ^ ")", kind_unary_pred, sig_unary_pred,
   "Unary predicate asserting that class <code>X</code> has at most one element: <code>\226\136\128(u\226\136\136X)\226\136\128(v\226\136\136X)(u=v)</code> (Entry " ^ ref_entry "DefSemiSingleton" ^ ").",
   "<p><strong>SML AST Constructor:</strong> Defined unary class predicate in Entry " ^ ref_entry "DefSemiSingleton" ^ " (<code>SemiSingleton_def_entry</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(s:Class)((s semi-singleton) \226\159\183 \226\136\128(u:Class)\226\136\128(v:Class)(((u \226\136\136 s) \226\136\167 (v \226\136\136 s)) \226\128\148\226\134\146 (u = v)))",
   [rel_entry "DefSemiSingleton", ("sss-pred.html", "Semi-Singleton Subclass sss (Entry " ^ ref_entry "DefSemiSingletonSubclass" ^ ")")]),

  ("sss-pred.html", "sss", "\\mathrm{sss}", "Semi-Singleton Subclass Relation (sss, Entry " ^ ref_entry "DefSemiSingletonSubclass" ^ ")", kind_binary_rel, sig_binary_rel,
   "Binary relation <code>s sss t</code> used to uniformly encode both set-valued and proper-class-valued fibers in lambda families (Entry " ^ ref_entry "DefSemiSingletonSubclass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> Defined binary class predicate in Entry " ^ ref_entry "DefSemiSingletonSubclass" ^ " (<code>Sss_def_entry</code>). Takes two class arguments <code>(s : Class, t : Class)</code>.</p>",
   "(s sss A) \226\159\183 ((s semi-singleton) \226\136\167 (s \226\138\134 A))",
   [rel_entry "DefSemiSingletonSubclass", rel_entry "ThmFamilyEvaluation"]),

  ("card-leq-pred.html", "\226\170\175", "\\preceq", "Cardinality Injection Order Predicate (\226\170\175, AST Constructor: TpLessEq)", kind_binary_rel, sig_binary_rel,
   "Binary cardinality preorder <code>A \226\170\175 B</code> asserting existence of an injective class-function from <code>A</code> into <code>B</code> (Entry " ^ ref_entry "ThmPiPredicateModel" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpLessEq of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:681</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\170\175 B) \226\159\183 \226\136\131(f:Class)((f injective) \226\136\167 ((A \226\138\134 Dom(f)) \226\136\167 (f[A] \226\138\134 B))))",
   [rel_entry "DefCardLessEq", ("card-lt-pred.html", "Strict Cardinality Order \226\137\186 (TpLess)"), ("card-op.html", "Cardinality Operator |C| (CpCard)")]),

  ("card-lt-pred.html", "\226\137\186", "\\prec", "Strict Cardinality Order Predicate (\226\137\186, AST Constructor: TpLess)", kind_binary_rel, sig_binary_rel,
   "Binary strict cardinality relation <code>(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)</code> (Entry " ^ ref_entry "DefCardLess" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpLess of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:680</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)",
   [rel_entry "DefCardLess", ("card-leq-pred.html", "Cardinality Order \226\170\175 (TpLessEq)")]),

  ("card-op.html", "|C|", "|C|", "Cardinality Functional Symbol (|C|, AST Constructor: CpCard)", kind_unary_op, sig_unary_op,
   "Unary functional symbol <code>|C| = \226\139\130{w | (w\226\136\136On) \226\136\167 (C \226\170\175 w)}</code> mapping a class <code>C</code> to its initial ordinal cardinal (Entry " ^ ref_entry "DefCardinality" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpCard of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:571</code>). Takes one class argument <code>C : Class</code>. Vertical bars <code>|C|</code> outside comprehension braces resolve to this functional symbol.</p>",
   "|C| = \226\139\130{w | (w \226\136\136 On) \226\136\167 (C \226\170\175 w)}",
   [rel_entry "DefCardinality", ("card-pred.html", "Cardinal Predicate Card (TpCard)")]),

  ("card-pred.html", "Card", "\\mathrm{Card}", "Cardinal Class Predicate (Card, AST Constructor: TpCard)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)</code> asserting that <code>K</code> is the cardinality of some class (Entry " ^ ref_entry "ThmOmegaInOrdinals" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpCard of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:671</code>). Takes one class argument <code>K : Class</code>.</p>",
   "Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)",
   [rel_entry "DefIsCardinal", ("card-op.html", "Cardinality Operator |C| (CpCard)")]),

  ("hereditary-pred.html", "Hereditary", "\\mathrm{Hereditary}", "Hereditary Class Predicate (Hereditary, AST Constructor: TpHereditary)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)</code> asserting closure under subsets (Entry " ^ ref_entry "DefHereditaryClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpHereditary of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:665</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)",
   [rel_entry "DefHereditaryClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("powerful-pred.html", "Powerful", "\\mathrm{Powerful}", "Power-Closed Class Predicate (Powerful, AST Constructor: TpPowerful)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)</code> asserting closure under power sets (Entry " ^ ref_entry "DefPowerfulClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpPowerful of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:666</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)",
   [rel_entry "DefPowerfulClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("pairful-pred.html", "Pairful", "\\mathrm{Pairful}", "Pair-Closed Class Predicate (Pairful, AST Constructor: TpPairful)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)</code> asserting closure under unordered pairs (Entry " ^ ref_entry "DefPairfulClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpPairful of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:667</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)",
   [rel_entry "DefPairfulClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("tight-pred.html", "Tight", "\\mathrm{Tight}", "Replacement-Closed Class Predicate (Tight, AST Constructor: TpTight)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Tight(U)</code> asserting closure of <code>U</code> under images of class-functions (Entry " ^ ref_entry "DefTightClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpTight of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:668</code>). Takes one class argument <code>U : Class</code>.</p>",
   "\226\136\128(U:Class)(Tight(U) \226\159\183 \226\136\128(f:Class)((f class-function) \226\128\148\226\134\146 \226\136\128(x:Class)(((x \226\136\136 U) \226\136\167 (x \226\138\134 Dom(f))) \226\128\148\226\134\146 (f[x] \226\136\136 U))))",
   [rel_entry "DefTightClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("universe-pred.html", "universe", "\\mathrm{universe}", "Grothendieck-Tarski Universe Predicate (universe, AST Constructor: TpUniverse)", kind_unary_pred, sig_unary_pred,
   "Unary postfix predicate symbol <code>(U universe) \226\159\183 (Tr(U) \226\136\167 Hereditary(U) \226\136\167 Powerful(U) \226\136\167 Pairful(U) \226\136\167 Tight(U))</code> (Entries " ^ ref_entry "DefGrothendieckUniverse" ^ ", " ^ ref_entry "AxmTarskiUniverses" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpUniverse of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:663</code>), printed in postfix notation <code>(U universe)</code>.</p>",
   "\226\136\128(U:Class)((U universe) \226\159\183 (Tr(U) \226\136\167 (Hereditary(U) \226\136\167 (Powerful(U) \226\136\167 (Pairful(U) \226\136\167 Tight(U))))))",
   [rel_entry "DefGrothendieckUniverse", rel_entry "AxmTarskiUniverses"]),

  ("mark-op.html", "mark", "\\mathrm{mark}", "Dunaev Class-List Tagging Functional Symbol (mark, Entries " ^ ref_entry "DefClassLists" ^ " &amp; " ^ ref_entry "DefDunaevOrderedPair" ^ ")", kind_binary_op, sig_binary_op,
   "Binary tagging operator tagging elements of an arbitrary class <code>A</code> with index <code>n</code> so proper classes can be paired: in canonical 3-layer unordered-set form (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>), <code>M_3(A, n) = {{0, n}} \226\136\170 {{{{{a}}}, n} | a \226\136\136 A}</code>; in schematic 2-layer list form (Entry " ^ ref_entry "DefClassLists" ^ " <code>3.51</code>), <code>mark(A, n) = {{0, n}} \226\136\170 {({{{a}}, n}:Class) | a \226\136\136 A}</code>.",
   "<p><strong>Canonical 3-Layer Unordered-Set Payload (<code>3.76</code>) vs. Schematic List Overview (<code>3.51</code>):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Canonical 3-Layer Unordered Payload (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>)</strong>: Uses only unordered set braces <code>S_3(a) = {{{a}}}</code> and <code>M_3(A, n) = {{0, n}} \226\136\170 {{S_3(a), n} | a \226\136\136 A}</code> so that the 3-layer singleton <code>S_3(a)</code> (rank \226\137\165 3) never collides with <code>0 = \226\136\133</code> or tags <code>1 = {0}</code>, <code>2 = {1}</code>.</li>" ^
   "<li><strong>Schematic List Entry (Entry " ^ ref_entry "DefClassLists" ^ " <code>3.51</code>)</strong>: Introduces <code>mark</code>, <code>pr1</code>, and <code>pr2</code> for finite lists of proper classes before <code>3.76</code>&ndash;<code>3.78</code> expand the primitive unordered-set encoding verified by the kernel.</li>" ^
   "</ul>",
   "\226\136\128(A:Class)\226\136\128(n:Class)(mark(A, n) = ({{0, n}} \226\136\170 {{{{{a}}}, n} | a \226\136\136 A}))",
   [rel_entry "DefClassLists", rel_entry "DefDunaevOrderedPair", ("opair-op.html", "Ordered Pair (A,B) (CpOPair vs. CpKuratowskiPair)"), ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

  ("pr1-op.html", "pr1", "\\mathrm{pr}_1", "First Class-Pair Projection Functional Symbol (pr1, Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " &amp; " ^ ref_entry "ThmDunaevFirstProjection" ^ ")", kind_unary_op, sig_unary_op,
   "Unary functional symbol <code>pr1(L) = {a | {{{{a}}}, 1} \226\136\136 L}</code> extracting the first component of a 3-layer marker-tagged Dunaev class-pair (Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>, " ^ ref_entry "ThmDunaevFirstProjection" ^ " <code>3.77</code>).",
   "<p><strong>SML AST Constructor &amp; Proper-Class Examples:</strong> Decodes the tag-<code>1</code> unordered payload sets <code>{S_3(a), 1} = {{{{a}}}, {\226\136\133}}</code> from <code>D_mark(A, B)</code>. Holds unconditionally for arbitrary classes <code>A, B : Class</code>, including proper-class and empty components: <code>pr1(D_mark(V, \226\136\133)) = V</code> and <code>pr1(D_mark(\226\136\133, V)) = \226\136\133</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)({a | {{{{a}}}, {\226\136\133}} \226\136\136 (A, B)} = A)",
   [rel_entry "ThmDunaevFirstProjection", rel_entry "DefDunaevOrderedPair", ("pr2-op.html", "Second Projection pr2 (Entry " ^ ref_entry "ThmDunaevSecondProjection" ^ ")")]),

  ("pr2-op.html", "pr2", "\\mathrm{pr}_2", "Second Class-Pair Projection Functional Symbol (pr2, Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " &amp; " ^ ref_entry "ThmDunaevSecondProjection" ^ ")", kind_unary_op, sig_unary_op,
   "Unary functional symbol <code>pr2(L) = {b | {{{{b}}}, 2} \226\136\136 L}</code> extracting the second component of a 3-layer marker-tagged Dunaev class-pair (Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>, " ^ ref_entry "ThmDunaevSecondProjection" ^ " <code>3.78</code>).",
   "<p><strong>SML AST Constructor &amp; Proper-Class Examples:</strong> Decodes the tag-<code>2</code> unordered payload sets <code>{S_3(b), 2} = {{{{b}}}, {{\226\136\133}}}</code> from <code>D_mark(A, B)</code>. Holds unconditionally for arbitrary classes <code>A, B : Class</code>, including proper-class and empty components: <code>pr2(D_mark(V, \226\136\133)) = \226\136\133</code> and <code>pr2(D_mark(\226\136\133, V)) = V</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)({b | {{{{b}}}, {\226\136\133, {\226\136\133}}} \226\136\136 (A, B)} = B)",
   [rel_entry "ThmDunaevSecondProjection", rel_entry "DefDunaevOrderedPair", ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

   ("nat-model-pred.html", "NatModel", "\\mathsf{NatModel}", "Set-Theoretic Natural Number Model Predicate (NatModel, AST Constructor: TpSymbol (\"NatModel\", false, ...))", kind_unary_pred, sig_unary_pred,
    "Unary predicate <code>NatModel(M) \226\159\183 ((\226\136\133\226\136\136M) \226\136\167 \226\136\128(n:Class)((n\226\136\136M)\226\134\146((n\226\136\170{n})\226\136\136M)))</code> characterizing a set-theoretic model of natural numbers (Entry " ^ ref_entry "DefNaturalNumberModels" ^ ").",
    "<p><strong>Formal Conservative Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>NatModel(M) \226\159\183 ((\226\136\133\226\136\136M) \226\136\167 \226\136\128(n:Class)((n\226\136\136M)\226\134\146((n\226\136\170{n})\226\136\136M)))</code>. Registered via <code>KernelDefinitions</code>.</p>",
    "NatModel(M) \226\159\183 ((\226\136\133 \226\136\136 M) \226\136\167 \226\136\128(n:Class)((n \226\136\136 M) \226\134\146 ((n \226\136\170 {n}) \226\136\136 M)))",
    [rel_entry "DefNaturalNumberModels", ("ind-pred.html", "Inductive Predicate Ind (TpInd)"), ("omega-const.html", "Smallest Inductive Ordinal \207\137 (CpOmega)")]),

  ("ind-pred.html", "Ind", "\\mathrm{Ind}", "Successor-Inductive Class Predicate (Ind, AST Constructor: TpInd)", kind_unary_pred, sig_unary_pred,
   "Unary predicate <code>Ind(X) \226\159\183 ((\226\136\133\226\136\136X) \226\136\167 \226\136\128(a:Class)((a\226\136\136X)\226\134\146((a\226\136\170{a})\226\136\136X)))</code> expressing the narrowest Peano successor-inductive property (Entry " ^ ref_entry "DefInductiveClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpInd of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:669</code>). Takes one class argument <code>X : Class</code>.</p>",
   "Ind(X) \226\159\183 ((\226\136\133 \226\136\136 X) \226\136\167 \226\136\128(a:Class)((a \226\136\136 X) \226\134\146 ((a \226\136\170 {a}) \226\136\136 X)))",
   [rel_entry "DefInductiveClass", ("omega-const.html", "Smallest Inductive Ordinal \207\137 (CpOmega)")]),

  ("omega-const.html", "\207\137", "\\omega", "Smallest Successor-Inductive Ordinal Constant (\207\137, AST Constructor: CpOmega)", kind_constant, sig_constant,
   "0-ary class constant <code>\207\137</code> defined as the intersection of all successor-inductive classes <code>Q</code> (Entry " ^ ref_entry "DefInductiveClass" ^ "), making <code>\207\137</code> both the smallest successor-inductive ordinal and the <code>\226\138\134</code>-minimal successor-inductive class.",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpOmega</code> in <code>Class_p</code> (<code>typetheory.ML:558</code>). 0-ary constant taking no arguments.</p>",
   "\226\136\128(x:Class)((x \226\136\136 \207\137) \226\159\183 \226\136\128(Q:Class)(Ind(Q) \226\134\146 (x \226\136\136 Q)))",
   [rel_entry "DefOmega", rel_entry "AxmOmegaIsSet", ("ind-pred.html", "Inductive Predicate Ind (TpInd)")]),

  ("class-if-then-else.html", "IF \240\157\155\153 THEN A ELSE B FI", "\\mathrm{IF}\\;\\psi\\;\\mathrm{THEN}\\;A\\;\\mathrm{ELSE}\\;B\\;\\mathrm{FI}", "Class Conditional Functional Symbol (IF..THEN..ELSE..FI, AST Constructor: EIf)", "Functional Symbol (3-ary Mixfix Class Operator)", "Bool/Fm \195\151 Class \195\151 Class \226\134\146 Class",
   "3-ary mixfix class conditional <code>IF \240\157\155\153 THEN A ELSE B FI</code> defined by class comprehension (Entry " ^ ref_entry "DefClassConditional" ^ "). Clicking any of <code>IF</code>, <code>THEN</code>, <code>ELSE</code>, or <code>FI</code> navigates to this single symbol page.",
   "<p><strong>SML AST Constructor:</strong> <code>EIf of (Truth_Expre sion * 'a_expre sion * 'a_expre sion)</code> in <code>'a expression</code> (<code>typetheory.ML:562</code>). Takes 3 arguments: condition <code>\240\157\155\153 : Fm/Bool</code>, true-branch <code>A : Class</code>, and false-branch <code>B : Class</code>.</p>",
   "\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}",
   [rel_entry "DefClassConditional", ("simple-if.html", "Polymorphic Conditional simple_if (Entry " ^ ref_entry "DefSimpleConditional" ^ ")"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry " ^ ref_entry "DefDependentConditional" ^ ")")]),

  ("simple-if.html", "simple_if", "\\mathrm{simple\\_if}", "Polymorphic Non-Dependent Conditional Functional Symbol (simple_if, AST Constructor: EIf)", "Functional Symbol (Polymorphic Conditional Operator)", "(T : Type) \195\151 Bool \195\151 T \195\151 T \226\134\146 T",
   "Polymorphic non-dependent conditional <code>simple_if(T\226\130\145, b, t\226\130\129, t\226\130\130)</code> returning <code>t\226\130\129</code> when <code>b = \226\138\164</code> and <code>t\226\130\130</code> when <code>b = \226\138\165</code> (Entry " ^ ref_entry "DefSimpleConditional" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>EIf of (UCol * 'Truth_EXP * 'a * 'a)</code> in <code>typetheory.ML:806</code>. Takes target type <code>T\226\130\145 : Type</code>, boolean condition <code>b : Bool</code>, and branches <code>t\226\130\129, t\226\130\130 : T\226\130\145</code>.</p>",
   "(simple_if(T\226\130\145, \226\138\164, t\226\130\129, t\226\130\130) = t\226\130\129) \226\136\167 (simple_if(T\226\130\145, \226\138\165, t\226\130\129, t\226\130\130) = t\226\130\130)",
   [rel_entry "DefSimpleConditional", ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry " ^ ref_entry "DefDependentConditional" ^ ")")]),

  ("let-binder.html",
   "let x = t in e",
   "\\mathsf{let}\\;x = t\\;\\mathsf{in}\\;e",
   "Explicit Let-Binder let x = t in e (MKTD1 ELet, MKTD2 Let)",
   "Binder (Explicit Let)",
   "(x : Variable) \195\151 (t : Class.Expression) \195\151 (e : B.Expression) \226\134\146 B.Expression",
   "<code>let x = t in e</code> is a node of the syntax (<code>ELet</code>, every sort) that binds <code>x</code> to the value of <code>t</code> in <code>e</code>; <code>x</code> is bound in <code>e</code> and not in <code>t</code>. The kernel rule <code>ZetaAx</code> removes it: <code>(let x = t in \240\157\155\151) \226\134\148 \226\136\131(x:Class)((x = t) \226\136\167 \240\157\155\151)</code> when <code>x</code> is not free in <code>t</code> (class version <code>ZetaClassAx</code>).",
   "<p>Let binds a value, substitution changes the syntax. On object-level formulas they agree: <code>(let x = t in \240\157\155\151) \226\134\148 \240\157\155\151\226\166\135t/x\226\166\136</code> (derived theorem <code>LetSubst.let_iff_subst</code>). In MKTD2 the constructor <code>Let</code> (<code>dependent_syntax.ML</code>) reduces by &zeta; to <code>e[t/x]</code>. The keywords <code>let</code> and <code>in</code> are parts of this one symbol.</p>",
   "let x = \226\136\133 in {x}",
   [("where-let.html", "Implicit Let \240\157\155\151 where x = t"),
    ("explicit-substitution.html", "Explicit Substitution \240\157\155\130\226\166\135t/x\226\166\136"),
    ("binders.html", "Binders")]),
  ("fst-op.html", "fst", "\\mathrm{fst}", "Dependent Pair First Projection Functional Symbol (fst, Entry " ^ ref_entry "ThmSigmaModel" ^ ")", "Functional Symbol (Unary Projection Operator)", "\206\163(x:A), B(x) \226\134\146 A",
   "First projection functional symbol <code>fst(p)</code> for dependent pairs in <code>\206\163(x:A), B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Projection on dependent sum <code>\206\163</code> (Entry " ^ ref_entry "ThmSigmaModel" ^ ") and Dunaev class-pair <code>pr1</code> (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ ").</p>",
   "fst((a, b)) = a",
   [("sigma-binder.html", "Dependent Sum \206\163 (Entry " ^ ref_entry "ThmSigmaModel" ^ ")"), ("pr1-op.html", "Class-Pair First Projection pr1 (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ ")")]),

  ("snd-op.html", "snd", "\\mathrm{snd}", "Dependent Pair Second Projection Functional Symbol (snd, Entry " ^ ref_entry "ThmSigmaModel" ^ ")", "Functional Symbol (Unary Projection Operator)", "p : \206\163(x:A), B(x) \226\134\146 B(fst(p))",
   "Second projection functional symbol <code>snd(p)</code> for dependent pairs in <code>\206\163(x:A), B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Projection on dependent sum <code>\206\163</code> (Entry " ^ ref_entry "ThmSigmaModel" ^ ") and Dunaev class-pair <code>pr2</code> (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ").</p>",
   "snd((a, b)) = b",
   [("sigma-binder.html", "Dependent Sum \206\163 (Entry " ^ ref_entry "ThmSigmaModel" ^ ")"), ("pr2-op.html", "Class-Pair Second Projection pr2 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

  ("turnstile-derivability.html", "\226\138\162", "\\vdash", "Formal Derivability Turnstile Predicate Symbol (\226\138\162, AST Constructor: TpHolds)", "Predicate Symbol (Ternary Metatheoretic Derivability Judgment)", "Stmt.Expression \226\134\146 Fm   (Holds of a quoted statement, TpHolds)",
   "Ternary metatheoretic derivability predicate <code>(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)</code> asserting that syntactic formula <code>\240\157\155\151 : Fm</code> is formally derivable in object theory <code>\240\157\152\158 : Theory</code> from hypothesis context <code>\206\147 : Ctx</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:682</code>). Takes 3 arguments: theory <code>\240\157\152\158 : Theory</code>, context <code>\206\147 : Ctx</code>, and formula <code>\240\157\155\151 : Fm</code>.</p>",
   "(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167",
   [rel_entry "RulSoundnessOfFullTheory", rel_entry "AxmMetaInstantiation", rel_entry "AxmMetaGeneralisation", rel_entry "AxmMetaConecessitation"]),

  ("fv-op.html", "FV", "\\mathrm{FV}", "Type-Qualified Free-Variables Metatheoretic Operator (Fm.FV, Ctx.FV, ClassTerm.FV, AST Constructor: CpFV / CpCtxFV)", "Functional Symbol (Metatheoretic Hygiene Operator)", "A.Expression \226\134\146 Class",
   "Type-qualified metatheoretic operator <code>Fm.FV(\240\157\155\153)</code>, <code>Ctx.FV(\206\147)</code>, <code>ClassTerm.FV(k)</code> returning the class of encoded variable names occurring free in a syntactic expression (note: the binary predicate <code>Fm.IFV(v, \240\157\155\153)</code> / <code>Ctx.IFV(v, \206\147)</code> is preferred over <code>x \226\136\136 Fm.FV(\240\157\155\153)</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpFV of 'Large_Obj_Term_EXPRESSION)</code> and <code>HC (CpCtxFV of 'Ctx_EXPRESSION)</code> in <code>Class_p</code> (<code>typetheory.ML:599-600</code>). Operates strictly on syntactic expressions (metalevel 1 side conditions), never on semantic <code>Class</code> or <code>Bool</code>.</p>",
   "Fm.FV(\240\157\155\153) , Ctx.FV(\206\147) , ClassTerm.FV(k)",
   [rel_entry "DefClassConditional", rel_entry "AxmMetaGeneralisation", ("ifv-pred.html", "Binary Free-Variable Predicate IFV (Fm.IFV / Ctx.IFV)"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ifv-pred.html", "IFV", "\\mathrm{IFV}", "Binary Free-Variable Occurrence Predicate (Fm.IFV, Ctx.IFV, ClassTerm.IFV, AST Constructor: TpIFV / TpCtxIFV)", kind_side_condition, "Variable \195\151 A.Expression \226\134\146 Fm (= Bool.Expression; evaluates to Bool)",
   "Metalevel-1 type-qualified binary syntactic hygiene predicate <code>Fm.IFV(v, \240\157\155\153)</code>, <code>Ctx.IFV(v, \206\147)</code>, <code>ClassTerm.IFV(v, k)</code> taking two arguments and asserting that variable <code>v</code> occurs free in the formula <code>\240\157\155\153</code>, context <code>\206\147</code>, or class term <code>k</code> (used instead of <code>x \226\136\136 Fm.FV(\240\157\155\153)</code>).",
   "<p><strong>SML AST Constructor:</strong> Stage 1a: <code>TpIFV of ('Variable_EXPRESSION * 'TERM)</code> and <code>TpCtxIFV of ('Variable_EXPRESSION * 'VALUE)</code> in <code>Truth_p</code> (<code>typetheory.ML:806-811</code>); Stage 1b: <code>HPIFV</code> / <code>HPCtxIFV</code>; Stage 1c: <code>FIFV</code> / <code>FCtxIFV : Variable.Expression * Large.Term.Expression ==&gt; Fm</code> (<code>02_globvars.ML:371-372</code>).</p>",
   "(\194\172Fm.IFV(v, \240\157\155\153)) , (\194\172Ctx.IFV(v, \206\147))",
   [rel_entry "DefClassConditional", rel_entry "AxmMetaGeneralisation", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ffi-pred.html", "FFI", "\\mathrm{FFI}", "Type-Qualified Free-For-Instantiation Hygiene Predicate (Fm.FFI, ClassTerm.FFI, AST Constructor: TpFFI)", kind_side_condition, "X.Expression \195\151 Variable \195\151 Fm \226\134\146 Fm (= Bool.Expression; evaluates to Bool)",
   "Metalevel-1 type-qualified syntactic hygiene predicate <code>Fm.FFI((t:X.Expression), x, \240\157\155\151)</code> (qualified by <code>Fm.</code> when its 3rd surface argument is a formula, or <code>ClassTerm.FFI</code> when its 3rd surface argument is a class term) asserting that no free variable of term expression <code>t</code> becomes captured when substituted for free occurrences of variable <code>x</code> in <code>\240\157\155\151</code>.",
   "<p><strong>SML AST Constructor &amp; Argument Order:</strong> Stage 1a: <code>TpFFI of ('TERM * 'TERM * 'Variable_EXPRESSION)</code> in <code>Truth_p</code> (<code>typetheory.ML:798</code>); Stage 1b: <code>HPFFI = HP o TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Truth.Expre</code>; Stage 1c: <code>FFFI = Fm_id o EInject o HPFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Fm</code> (<code>02_globvars.ML:278,370</code>), together with the surface-order wrapper <code>FFFI_Term_Variable_Term_Truth_Expression (t, x, \240\157\155\151) = FFFI (\240\157\155\151, t, x)</code> (<code>02_globvars.ML:414</code>). In the underlying constructor <code>TpFFI (\240\157\155\151, t, x)</code>, the 3 tuple slots are <code>(where_in = \240\157\155\151, with_what = t, instead_of = x)</code>, which the printer <code>dStr</code> (<code>03_printers.ML:2606</code>) projects to the 3-argument surface display <code>Fm.FFI((t:X.Expression), x, \240\157\155\151)</code>.</p>",
   "Fm.FFI((t:X.Expression), x, \240\157\155\151)",
   [rel_entry "RulForallInstantiation", rel_entry "RulExistsInstantiation", rel_entry "AxmMetaClassComprehension", ("ifv-pred.html", "Binary Free-Variable Predicate IFV")]),

  ("nfv-pred.html", "NFV", "\\mathrm{NFV}", "Non-Free-Variable Hygiene Predicate (NFV, AST Constructor: NFV)", kind_side_condition, "Type \195\151 Variable \195\151 Fm \226\134\146 Fm (= Bool.Expression; evaluates to Bool)",
   "Metalevel-1 syntactic hygiene predicate <code>NFV(X, x, (\240\157\155\131:Fm))</code> asserting that variable <code>x</code> of sort <code>X</code> does not occur free in formula <code>\240\157\155\131 : Fm</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpNFV ...)</code> in <code>typetheory.ML</code>. Used as the +1 meta-theory side condition in quantifier abstraction rules (FI/FA/EI/EA).</p>",
   "NFV(X, x, (\240\157\155\131:Fm))",
   [rel_entry "RulForallAbstraction", rel_entry "RulExistsAbstraction", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("fresh-pred.html", "Fresh", "\\mathrm{Fresh}", "Variable Freshness Hygiene Predicate (Fresh)", kind_side_condition, "Variable \195\151 A.Expression \226\134\146 Bool",
   "Metalevel-1 syntactic hygiene predicate asserting that a variable name does not occur in a given syntactic expression or context.",
   "<p><strong>Semantics:</strong> Ensures absence of variable collisions when introducing fresh binder variables in metatheoretic rules.</p>",
   "Fresh(v, \240\157\155\151)",
   [("fv-op.html", "Free Variables Operator FV"), ("nfv-pred.html", "Non-Free-Variable Guard NFV")]),

  ("variable-sort.html", "Variable", "\\mathsf{Variable}", "Syntactic Variable Identifier Sort (Variable, Constructor: UVariable)", "Metatheoretic AST Sorts", "Syntactic Sort (Variable Identifiers)",
   "The syntactic sort <code>Variable</code> of variable identifiers in the kernel AST. Distinct from <code>Class</code> (semantic collections) and <code>Class.Expression</code> (syntactic class terms).",
   "<p><strong>SML AST Constructor:</strong> <code>OpConstructor UVariable</code> (<code>TVariable</code>) in <code>typetheory.ML</code>. A metavariable <code>v : Variable</code> is a <strong>variable-name variable</strong> (or variable variable), whereas <code>x : Class</code> is a <strong>class variable</strong>.</p>",
   "(x : Variable)",
   [("name-sort.html", "Syntactic Name Sort Name"), ("expression-sort.html", "Syntactic Expression Functor .Expression"), ("variables.html", "Alphabet Variables Reference")]),

  ("expression-sort.html", "Expression", "\\mathsf{Expression}", "Syntactic AST Expression Sort Constructor (.Expression)", "Metatheoretic AST Sorts", "Sort Constructor (A \226\134\146 A.Expression)",
   "Postfix sort constructor <code>A.Expression</code> mapping any semantic sort <code>A</code> (such as <code>Class</code>, <code>Bool</code>, <code>Ctx</code>) to the syntactic sort of its AST expressions (e.g., <code>Class.Expression</code>, <code>Bool.Expression = Fm</code>).",
   "<p><strong>SML AST Representation:</strong> Enforces the off-by-one metalevel invariant between semantic values (<code>A</code>) and checkable syntactic AST expressions (<code>A.Expression</code>).</p>",
   "(t : X.Expression)",
   [("variable-sort.html", "Variable Sort Variable"), ("fm-sort.html", "Formula Sort Fm (= Bool.Expression)"), ("quotation.html", "Quotation Brackets \226\128\185...\226\128\186")]),

  ("name-sort.html", "Name", "\\mathsf{Name}", "Syntactic Variable-Name Sort (Name)", "Metatheoretic AST Sorts", "Syntactic Sort (Raw Variable Names)",
   "The underlying syntactic sort <code>Name</code> of variable name tokens lifted into <code>Variable</code> via <code>IVariable_t</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>TName</code> / <code>IName_Expre</code> in <code>typetheory.ML</code>. Used in judgments such as <code>(x : Name)</code> in <code>RulClassComprehension</code>.</p>",
   "[(x : Name), (\240\157\155\151 : Fm)]",
   [rel_entry "RulClassComprehension", ("variable-sort.html", "Variable Sort Variable")]),

  ("bool-sort.html", "Bool", "\\mathsf{Bool}", "Semantic Truth-Value Type (Bool, Constructor: UTruth)", "Conglomerate Types &amp; Sorts", "Semantic Type (2-Element Truth-Value Conglomerate)",
   "The semantic truth-value type <code>Bool</code> inhabited by truth values (<code>\226\138\164</code>, <code>\226\138\165</code>), distinct from the syntactic formula sort <code>Fm = Bool.Expression</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>OpConstructor UTruth</code> (<code>TTruth</code>) in <code>typetheory.ML</code>. Because <code>Bool</code> is a semantic type, it cannot contain free or bound variables; Greek formula metavariables always have sort <code>Fm = Bool.Expression</code>.</p>",
   "\226\136\128(b : Bool)((b = \226\138\164) \226\136\168 (b = \226\138\165))",
   [rel_entry "DefSimpleConditional", rel_entry "DefDependentConditional", ("fm-sort.html", "Syntactic Formula Sort Fm")]),

  ("prop-sort.html", "Prop", "\\mathsf{Prop}", "Propositions-as-Types Universe (Prop, MKTD2-system)", "Conglomerate Types &amp; Sorts", "Type Universe (MKTD2-system Propositions-as-Types)",
   "The propositions-as-types universe <code>Prop</code> in MKTD2-system, where each proposition <code>A : Prop</code> is a type whose inhabitants are proof terms <code>p : A</code>.",
   "<p><strong>Semantics:</strong> In MKTD2-system (<code>nbg_compiler.ML</code>), logical connectives and quantifiers construct dependent types in <code>Prop</code>.</p>",
   "\206\160(A : Prop), A \226\134\146 A",
   [("bool-sort.html", "Semantic Truth-Value Type Bool"), ("fm-sort.html", "Syntactic Formula Sort Fm"), ("prf-sort.html", "Proof Sort Prf")]),

  ("lcewip-sort.html", "Term", "\\mathsf{Term}", "Polymorphic Term Sort (Term / Term.Expression, formerly LCEWIP)", "Metatheoretic AST Sorts", "Polymorphic Term Sort (Constructors: UTerm / TTerm_Expression / OpWoInPr)",
   "Polymorphic metatheoretic term sort <code>Term</code> (and its stored syntactic expression sort <code>Term.Expression</code>, formerly placeholder <code>LCEWIP</code>) for general large term expressions in <code>newchecker.ML</code> (such as <code>[t@Term.Expression]</code> in quantifier instantiation schemas).",
   "<p><strong>SML AST Representation:</strong> Represented by <code>UTerm</code> (<code>TTerm = hugf UTerm</code>, <code>TTerm_Expression = addexpr TTerm</code>) and <code>Large.Term.Expression</code> in <code>typetheory.ML</code> and <code>03_printers.ML</code>.</p>",
   "Term.Expression",
   [("expression-sort.html", "Parameterized Expression Sort .Expression"), ("type-sort.html", "Conglomerate Type Sort Type"), ("class-type.html", "Default Type Class")]),

  ("empty-list-const.html", "[]", "[\\,]", "Empty Hypothesis Context ([])", "Metatheoretic &amp; Structural Constant", "Ctx",
   "Denotes the empty hypothesis context <code>[] : Ctx</code> in sequent judgments <code>(\240\157\152\158, [] \226\138\162 \240\157\155\151)</code> . It is never a class: the empty Dunaev class list is written <code>nil</code> (= \226\136\133, Entry " ^ ref_entry "DefClassLists" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>XCtx []</code> in <code>Ctx_p</code> (<code>typetheory.ML</code>).</p>",
   "(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167",
   [rel_entry "RulSoundnessOfFullTheory", rel_entry "DefClassLists", ("ctx-sort.html", "Context Sort Ctx")]),

  ("comma-delim.html", ",", ",", "Tuple, Argument, Context &amp; Quantifier Separator Comma (,)", "Structural Delimiter", "Syntactic Separator Token",
   "Separates arguments in functional/predicate applications <code>FFI(t, x, \240\157\155\151)</code>, components in Dunaev ordered pairs <code>(A, B)</code>, and sequent components <code>(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)</code>.",
   "<p><strong>Role in Kernel Syntax:</strong> Structural separator token in tuples, pairs, lists, and multi-argument operators.</p>",
   "(A, B) = [A, B]",
   [rel_entry "DefDunaevOrderedPair", ("opair-op.html", "Dunaev Ordered Pair (A, B)"), ("parentheses.html", "Grouping Parentheses ( )")]),

  ("dot-delim.html", ".", ".", "Binder Scope &amp; Sort Projection Dot (.)", "Structural Delimiter", "Binder Body Separator / Sort Qualification Dot",
   "Separates the bound variable from the body in descriptor/lambda binders (<code>\206\185x. \240\157\155\151</code>, <code>\206\181x. \240\157\155\151</code>, <code>\206\187x. t</code>) and qualifies syntactic expression sorts (<code>Class.Expression</code>, <code>Fm.Expression</code>).",
   "<p><strong>Role in Kernel Syntax:</strong> Used both as a binder matrix delimiter and as the sort-projection dot in <code>A.Expression</code>.</p>",
   "(\206\187x. t)(x) = t",
   [("iota-binder.html", "Definite Description \206\185"), ("eps-binder.html", "Hilbert Choice \206\181"), ("expression-sort.html", "Expression Sort .Expression")]),

  ("subst-slash.html", "/", "/", "Syntactic Substitution Slash (/)", "Structural Delimiter (Substitution Notation)", "(Term / Variable) Substitution Separator",
   "Separates the replacement term from the target variable in substitution notation <code>\240\157\155\151[t/x]</code>.",
   "<p><strong>Role in Kernel Syntax:</strong> Appears in schematic substitution notation <code>[t/x]</code> alongside explicit <code>let x = t in \240\157\155\151</code> bindings.</p>",
   "\240\157\155\151[t/x]",
   [("let-binder.html", "Explicit Substitution let..in"), ("ffi-pred.html", "Free-For-Instantiation Guard FFI")]),

  ("model-const.html", "Model", "\\mathsf{Model}", "Inner Set Model Constant (Model)", "Metatheory Notation (book; not a symbol of the MKTD1 or MKTD2 language)", "Class",
   "Constant denoting a set model of the base theory constructed in metatheoretic consistency and reflection theorems.",
   "<p><strong>Semantics:</strong> Used in metatheoretic reflection and consistency entries.</p>",
   "Model",
   [rel_entry "RulSoundnessOfFullTheory", ("theory-sort.html", "Theory Sort Theory")]),

  ("numeral-0.html", "0", "0", "Von Neumann Ordinal Numeral Zero (0 = \226\136\133)", kind_ordinal_numeral, "Class",
   "The von Neumann ordinal zero <code>0 = \226\136\133</code>, base element of <code>\207\137</code> and initial index in Dunaev class-list marking (Entry " ^ ref_entry "DefNaturalNumberModels" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>0 = \226\136\133</code>.</p>",
   "0 = \226\136\133",
   [rel_entry "DefNaturalNumberModels", ("emptyset-const.html", "Empty Set \226\136\133"), ("numeral-1.html", "Ordinal Numeral 1")]),

  ("numeral-1.html", "1", "1", "Von Neumann Ordinal Numeral One (1 = 0 \226\136\170 {0})", kind_ordinal_numeral, "Class",
   "The von Neumann ordinal one <code>1 = 0 \226\136\170 {0} = {\226\136\133}</code>, used as the first-component tag index in Dunaev ordered pairs <code>pr1</code> (Entries " ^ ref_entry "DefNaturalNumberModels" ^ ", " ^ ref_entry "DefDunaevOrderedPair" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>1 = 0 \226\136\170 {0}</code>.</p>",
   "1 = 0 \226\136\170 {0}",
   [rel_entry "DefNaturalNumberModels", rel_entry "DefDunaevOrderedPair", ("numeral-0.html", "Ordinal Numeral 0"), ("numeral-2.html", "Ordinal Numeral 2")]),

  ("numeral-2.html", "2", "2", "Von Neumann Ordinal Numeral Two (2 = 1 \226\136\170 {1})", kind_ordinal_numeral, "Class",
   "The von Neumann ordinal two <code>2 = 1 \226\136\170 {1} = {0, 1}</code>, used as the second-component tag index in Dunaev ordered pairs <code>pr2</code> (Entries " ^ ref_entry "DefNaturalNumberModels" ^ ", " ^ ref_entry "DefDunaevOrderedPair" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>2 = 1 \226\136\170 {1}</code>.</p>",
   "2 = 1 \226\136\170 {1}",
   [rel_entry "DefNaturalNumberModels", rel_entry "DefDunaevOrderedPair", ("numeral-1.html", "Ordinal Numeral 1"), ("numeral-3.html", "Ordinal Numeral 3")]),

  ("numeral-3.html", "3", "3", "Von Neumann Ordinal Numeral Three (3 = 2 \226\136\170 {2})", kind_ordinal_numeral, "Class",
   "The von Neumann ordinal three <code>3 = 2 \226\136\170 {2} = {0, 1, 2}</code> (Entry " ^ ref_entry "DefNaturalNumberModels" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>3 = 2 \226\136\170 {2}</code>.</p>",
   "3 = 2 \226\136\170 {2}",
   [rel_entry "DefNaturalNumberModels", ("numeral-2.html", "Ordinal Numeral 2"), ("omega-const.html", "Smallest Inductive Ordinal \207\137")]),

  ("theory-tau.html", "\240\157\152\155", "\\mathcal{T}", "Recursively Enumerable Base Object Theory Constant (\240\157\152\155, Tau)", "Metatheoretic Theory Constant", "Theory",
   "Constant <code>\240\157\152\155 : Theory</code> denoting the recursively enumerable base object theory, subtheory of the non-r.e. theory of the intended model <code>\240\157\152\141</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>Tau</code> in <code>Theory_p</code> (<code>typetheory.ML</code>). Governed by Entry " ^ ref_entry "StmBaseSubtheoryOfFull" ^ ".</p>",
   "(\240\157\152\155, \206\147 \226\138\162 \240\157\155\151) \226\134\146 (\240\157\152\141, \206\147 \226\138\162 \240\157\155\151)",
   [rel_entry "RulSoundnessOfFullTheory", rel_entry "StmBaseSubtheoryOfFull", ("theory-fau.html", "Full Theory \240\157\152\141"), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-fau.html", "\240\157\152\141", "\\mathcal{F}", "Theory of the Intended Model, Constant (\240\157\152\141, Fau)", "Metatheoretic Theory Constant", "Theory",
   "Constant <code>\240\157\152\141 : Theory</code> denoting the non-r.e. theory of the intended model satisfying reflection <code>(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>Fau</code> in <code>Theory_p</code> (<code>typetheory.ML</code>). Governed by Entry " ^ ref_entry "RulSoundnessOfFullTheory" ^ ".</p>",
   "(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167",
   [rel_entry "RulSoundnessOfFullTheory", rel_entry "AxmMetaConecessitation", ("theory-tau.html", "Base Theory \240\157\152\155"), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-eau.html", "\240\157\152\140", "\\mathcal{E}", "Unspecified Elementary Metatheory Constant (\240\157\152\140, Eau)", "Metatheoretic Theory Constant", "Theory",
   "Constant <code>\240\157\152\140 : Theory</code> denoting the unspecified elementary metatheory ranging over <code>{I\206\163\226\130\129, PA, \240\157\152\155, NBG, MK}</code> in L\195\182b's theorem and G\195\182del's Second Incompleteness Theorem.",
   "<p><strong>SML AST Constructor:</strong> <code>Eau</code> in <code>Theory_p</code> (<code>typetheory.ML</code>). Governed by Entries " ^ ref_entry "ThmLoeb" ^ " and " ^ ref_entry "ThmSecondIncompleteness" ^ ".</p>",
   "\240\157\152\140 \226\136\136 {I\206\163\226\130\129, PA, \240\157\152\155, NBG, MK}",
   [rel_entry "ThmLoeb", rel_entry "ThmSecondIncompleteness", ("theory-tau.html", "Base Theory \240\157\152\155"), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-wau.html", "\240\157\152\158", "\\mathcal{W}", "Schematic Formal Theory Variable (\240\157\152\158, Wau)", "Metatheoretic Theory Variable", "Theory",
   "Schematic variable <code>\240\157\152\158 : Theory</code> ranging over formal theories in metatheoretic inference rules and sequent judgments <code>(\240\157\152\158, G \226\138\162 \240\157\155\151)</code>.",
   "<p><strong>SML AST Representation:</strong> Theory metavariable <code>vW : Theory.Expression</code> in <code>foundations.ML</code>.</p>",
   "\226\136\128(\240\157\152\158 : Theory)\226\136\128(G : Ctx.Expression)\226\136\128(\240\157\155\151 : Fm)((\240\157\152\158, G \226\138\162 \240\157\155\151) \226\128\148\226\134\146 (\240\157\152\158, G \226\138\162 \240\157\155\151))",
   [rel_entry "AxmMetaInstantiation", rel_entry "AxmMetaGeneralisation", ("theory-sort.html", "Theory Sort Theory")]),

  ("ordered-pair.html", "opairK(a, b)", "\\mathrm{opairK}(a, b)", "Kuratowski Set-Level Ordered Pair Functional Symbol (opairK, Entry " ^ ref_entry "DefKuratowskiPair" ^ ")", kind_binary_op, sig_binary_op,
   "Binary functional symbol <code>opairK(a, b) = {{a, a}, {a, b}}</code> defining the classical Kuratowski set-level ordered pair (Entry " ^ ref_entry "DefKuratowskiPair" ^ " <code>3.52</code>), contrasted with the 3-layer marker-tagged Dunaev class pair <code>(A, B)</code> (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>).",
   "<p><strong>SML AST Constructor &amp; Syntactic Type:</strong> Binary functional symbol of syntactic formation signature <code>Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression</code> (and semantic interpretation type <code>Class \195\151 Class \226\134\146 Class</code>) defined in Entry " ^ ref_entry "DefKuratowskiPair" ^ " (<code>3.52 DefKuratowskiPair</code>). While <code>opairK(a, b) = {{a, a}, {a, b}}</code> is injective when <code>(a set) \226\136\167 (b set)</code>, it collapses on proper classes (since <code>{V} = \226\136\133</code>); therefore Obelisk uses the 3-layer marker-tagged Dunaev ordered pair <code>(A, B)</code> (<a href=\"opair-op.html\" class=\"sym-link\"><code>symbols/opair-op.html</code></a>, Entry " ^ ref_entry "DefDunaevOrderedPair" ^ ") for general class pairs and relations.</p>",
   "\226\136\128(a:Class)\226\136\128(b:Class)(opairK(a, b) = {{a, a}, {a, b}})",
   [rel_entry "DefKuratowskiPair", rel_entry "DefDunaevOrderedPair", ("opair-op.html", "Dunaev Ordered Class-Pair (A, B) (CpOPair)"), ("upair-op.html", "Unordered Pair {a, b} (CpUPair)")]),

  ("definitional-eq.html", "\226\137\161", "\\equiv", "Definitional / Syntactic Identity Symbol (\226\137\161)", "Metatheory Notation (book; not a symbol of the MKTD1 or MKTD2 language)", "Syntactic / Definitional Equivalence",
   "Denotes definitional identity or syntactic abbreviation <code>M \226\137\161 N</code>, distinct from MKTD1 extensional equality <code>X = Y</code> (<a href=\"eq-pred.html\" class=\"sym-link\"><code>symbols/eq-pred.html</code></a>).",
   "<p><strong>Semantics:</strong> Asserts that two expressions are definitionally or syntactically identical.</p>",
   "Fm \226\137\161 Bool.Expression",
   [("eq-pred.html", "Extensional Equality = (TpEq)"), ("iff-conn.html", "Logical Equivalence \226\159\183 (TpIff)")]),

  ("limit-ord-pred.html", "LimitOrd", "\\mathrm{LimitOrd}", "Nonzero Limit Ordinal Predicate Symbol (LimitOrd)", kind_unary_pred, sig_unary_pred,
   "Asserts that class <code>A</code> is a nonzero limit ordinal: <code>Ord(A) \226\136\167 (\226\136\133 \226\136\136 A) \226\136\167 \226\136\128(B:Class)((B \226\136\136 A) \226\128\148\226\134\146 ((B \226\136\170 {B}) \226\136\136 A))</code> (Entry " ^ ref_entry "DefLimitOrdinal" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefLimitOrdinal" ^ "):</strong> Certified via <code>def_limit_ord_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "LimitOrd(A) \226\159\183 (Ord(A) \226\136\167 ((\226\136\133 \226\136\136 A) \226\136\167 \226\136\128(B:Class)((B \226\136\136 A) \226\128\148\226\134\146 ((B \226\136\170 {B}) \226\136\136 A))))",
   [rel_entry "DefLimitOrdinal", rel_entry "ThmUniverseInterOnIsLimitOrdinal", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("indexed-union-closed-pred.html", "IndexedUnionClosed", "\\mathrm{IndexedUnionClosed}", "Indexed-Union Closure Predicate Symbol (IndexedUnionClosed)", kind_unary_pred, sig_unary_pred,
   "Asserts that class <code>U</code> is closed under unions of families indexed by elements of <code>U</code> (Entry " ^ ref_entry "DefIndexedUnionClosed" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefIndexedUnionClosed" ^ "):</strong> Certified via <code>def_indexed_union_closed_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "IndexedUnionClosed(U) \226\134\146 \226\136\128(x:Class)((x \226\136\136 U) \226\134\146 (\226\139\131(x) \226\136\136 U))",
   [rel_entry "DefIndexedUnionClosed", rel_entry "ThmUniverseUnionClosedFromIndexedUnion", ("universe-pred.html", "Universe Predicate universe")]),

  ("v-stage-laws-pred.html", "VStageLaws", "\\mathrm{VStageLaws}", "Von Neumann Cumulative Hierarchy Stage Laws Predicate (VStageLaws)", kind_unary_pred, sig_unary_pred,
   "Characterizes class graphs <code>V</code> satisfying the base, successor, and limit recursion equations of the von Neumann cumulative hierarchy <code>V_\206\177</code> (Entry " ^ ref_entry "DefVonNeumannStageLaws" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefVonNeumannStageLaws" ^ "):</strong> Certified via <code>def_v_stage_laws_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "VStageLaws(V) \226\134\146 (V(\226\136\133) = \226\136\133)",
   [rel_entry "DefVonNeumannStageLaws", rel_entry "DefVonNeumannStageGraph", ("v-stage-graph-const.html", "Canonical Hierarchy Graph VStageGraph")]),

  ("v-stage-graph-const.html", "VStageGraph", "\\mathrm{VStageGraph}", "Canonical Von Neumann Cumulative Hierarchy Graph Constant (VStageGraph)", kind_constant, sig_constant,
   "Canonical class graph of the von Neumann cumulative hierarchy <code>V_\206\177</code>, defined as <code>\226\139\130{V : Class | (V class-function) \226\136\167 VStageLaws(V)}</code> (Entry " ^ ref_entry "DefVonNeumannStageGraph" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefVonNeumannStageGraph" ^ "):</strong> Certified via <code>def_v_stage_graph_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "VStageGraph = \226\139\130{V : Class | (V class-function) \226\136\167 VStageLaws(V)}",
   [rel_entry "DefVonNeumannStageGraph", rel_entry "ThmUniverseEqVonNeumannStageInterOn", ("v-stage-laws-pred.html", "Stage Laws VStageLaws")]),

  ("set-rank-laws-pred.html", "SetRankLaws", "\\mathrm{SetRankLaws}", "Mirimanoff-Von Neumann Set Rank Laws Predicate (SetRankLaws)", kind_binary_rel, sig_binary_rel,
   "Characterizes the Mirimanoff-von Neumann set rank operator graph <code>R</code> relative to cumulative hierarchy graph <code>V</code> (Entry " ^ ref_entry "DefSetRankLaws" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefSetRankLaws" ^ "):</strong> Certified via <code>def_rank_laws_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "SetRankLaws(R, V)",
   [rel_entry "DefSetRankLaws", rel_entry "DefSetRankGraph", ("set-rank-graph-const.html", "Canonical Rank Graph SetRankGraph")]),

  ("set-rank-graph-const.html", "SetRankGraph", "\\mathrm{SetRankGraph}", "Canonical Mirimanoff-Von Neumann Set Rank Graph Constant (SetRankGraph)", kind_constant, sig_constant,
   "Canonical class graph of the Mirimanoff-von Neumann set rank operator, defined as <code>\226\139\130{R : Class | (R class-function) \226\136\167 SetRankLaws(R, VStageGraph)}</code> (Entry " ^ ref_entry "DefSetRankGraph" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefSetRankGraph" ^ "):</strong> Certified via <code>def_rank_graph_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "SetRankGraph = \226\139\130{R : Class | (R class-function) \226\136\167 SetRankLaws(R, VStageGraph)}",
   [rel_entry "DefSetRankGraph", rel_entry "ThmUniverseSubVonNeumannStage", ("set-rank-laws-pred.html", "Rank Laws SetRankLaws")]),

  ("restrict-op.html", "Restrict", "\\mathrm{Restrict}", "Domain Restriction Operator on Class Relations and Functions (Restrict)", kind_binary_op, sig_binary_op,
   "Restricts a class relation or function <code>F</code> to pairs whose first Dunaev projection belongs to domain class <code>A</code>: <code>Restrict(F, A) = {z : Class | (z \226\136\136 F) \226\136\167 (pr1(z) \226\136\136 A)}</code> (Entry " ^ ref_entry "DefDomainRestriction" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefDomainRestriction" ^ "):</strong> Certified via <code>def_domain_restriction_cert</code> in <code>universe_definitions.ML</code>. In NBG / MKTD1-theory, when <code>F</code> is a class-function on <code>On</code> and <code>\206\177 \226\136\136 On</code>, <code>Restrict(F, \206\177) = F \226\134\190 \206\177</code> is a set by Replacement/Separation and equals <code>Restrict(g_\206\177, \206\177)</code> for the ordinal approximation <code>g_\206\177</code>.</p>",
   "Restrict(F, A) = {z : Class | (z \226\136\136 F) \226\136\167 (pr1(z) \226\136\136 A)}",
   [rel_entry "DefDomainRestriction", rel_entry "DefTransfiniteApproximation", rel_entry "ThmTransfiniteRecursionEquation", ("pr1-op.html", "First Projection pr1"), ("dom-op.html", "Domain Operator Dom")]),

  ("transfinite-approx-pred.html", "TransfiniteApprox", "\\mathrm{TransfiniteApprox}", "Transfinite Recursion Ordinal Approximation Predicate (TransfiniteApprox)", kind_binary_rel, sig_binary_rel,
   "Asserts that <code>g</code> is a set-sized function with ordinal domain <code>Dom(g) \226\136\136 On</code> satisfying the transfinite step equation <code>g(B) = G(Restrict(g, B))</code> for all <code>B \226\136\136 Dom(g)</code> (Entry " ^ ref_entry "DefTransfiniteApproximation" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefTransfiniteApproximation" ^ "):</strong> Certified via <code>def_transfinite_approx_cert</code> in <code>universe_definitions.ML</code>. Because <code>(g function)</code> implies <code>(g set)</code> (Entry " ^ ref_entry "DefSetFunction" ^ "), predicative comprehension in NBG forms the class <code>\240\157\146\156(G) = {g : Class | TransfiniteApprox(G, g)}</code> of all approximations (proved in <code>thm_approx_is_set</code> and <code>thm_in_approx_class_iff</code>).</p>",
   "TransfiniteApprox(G, g) \226\159\183 ((g function) \226\136\167 ((Dom(g) \226\136\136 On) \226\136\167 \226\136\128(B:Class)\226\136\128(X:Class)(((B \226\136\136 Dom(g)) \226\136\167 (X = Restrict(g, B))) \226\134\146 (g(B) = G(X)))))",
   [rel_entry "DefTransfiniteApproximation", rel_entry "DefTransfiniteRecursionGraph", rel_entry "ThmTransfiniteApproxCoherence", ("restrict-op.html", "Domain Restriction Restrict"), ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec")]),

  ("transfinite-rec-op.html", "TransfiniteRec", "\\mathrm{TransfiniteRec}", "Canonical Transfinite Recursion Class-Function Graph Operator (TransfiniteRec)", kind_unary_op, sig_unary_op,
   "Constructs the global transfinite recursion class-function <code>F = TransfiniteRec(G) = \226\139\131{g : Class | TransfiniteApprox(G, g)}</code> on <code>On</code> for generator class-function <code>G</code> (Entry " ^ ref_entry "DefTransfiniteRecursionGraph" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefTransfiniteRecursionGraph" ^ "):</strong> Certified via <code>def_transfinite_rec_graph_cert</code> in <code>universe_definitions.ML</code>. By Step 1 coherence (" ^ ref_entry "ThmTransfiniteApproxCoherence" ^ ") and Step 2/3 union inclusion (" ^ ref_entry "ThmTransfiniteRecursionEquation" ^ "), <code>F = TransfiniteRec(G)</code> is the unique class-function on <code>On</code> satisfying <code>F(A) = G(Restrict(F, A))</code> for all <code>A \226\136\136 On</code> (" ^ ref_entry "ThmTransfiniteRecursionUniqueness" ^ ").</p>",
   "TransfiniteRec(G) = \226\139\131{g : Class | TransfiniteApprox(G, g)}",
   [rel_entry "DefTransfiniteRecursionGraph", rel_entry "ThmTransfiniteRecursionEquation", rel_entry "ThmTransfiniteRecursionUniqueness", ("transfinite-approx-pred.html", "Approximation Predicate TransfiniteApprox"), ("restrict-op.html", "Domain Restriction Restrict")]),

  ("von-neumann-step-g-op.html", "VonNeumannStepG", "\\mathrm{VonNeumannStepG}", "Von Neumann Cumulative Hierarchy Transfinite Step Generator (VonNeumannStepG)", kind_unary_op, sig_unary_op,
   "Maps any set-sized function <code>f</code> to <code>VonNeumannStepG(f) = \226\139\131{Y : Class | \226\136\131(B:Class)((B \226\136\136 Dom(f)) \226\136\167 (Y = \240\157\146\171(f(B))))}</code>, generating the von Neumann cumulative hierarchy <code>V_A = \226\139\131_{B \226\136\136 A} \240\157\146\171(V_B)</code> via transfinite recursion on <code>On</code> (Entries " ^ ref_entry "DefVonNeumannStepGenerator" ^ " and " ^ ref_entry "ThmVonNeumannHierarchyByTransfiniteRecursion" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefVonNeumannStepGenerator" ^ "):</strong> Certified via <code>def_von_neumann_step_g_cert</code> in <code>universe_definitions.ML</code>. When <code>Dom(f) = \226\136\133</code>, <code>VonNeumannStepG(f) = \226\136\133</code> (proved in <code>thm_von_neumann_step_g_empty</code>), yielding base stage <code>V_0 = \226\136\133</code>, successor stage <code>V_{A+1} = \240\157\146\171(V_A)</code>, and limit stage <code>V_\206\187 = \226\139\131_{B \226\136\136 \206\187} V_B</code>.</p>",
   "VonNeumannStepG(f) = \226\139\131{Y : Class | \226\136\131(B:Class)((B \226\136\136 Dom(f)) \226\136\167 (Y = \240\157\146\171(f(B))))}",
   [rel_entry "DefVonNeumannStepGenerator", rel_entry "ThmVonNeumannHierarchyByTransfiniteRecursion", rel_entry "DefVonNeumannStageLaws", ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec"), ("power-op.html", "Powerclass Operator \240\157\146\171")]),

  ("subst-var-op.html", "SubstVar", "\\mathrm{SubstVar}", "Reduced Variable-Substitution Operator on Classes (SubstVar)", "Functional Symbol (Ternary Class Operator)", "Class.Expression \195\151 Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \195\151 Class \226\134\146 Class",
   "Class conditional <code>SubstVar(t, x, v) = {u : Class | ((v = x \226\136\167 u \226\136\136 t) \226\136\168 (\194\172(v = x) \226\136\167 u \226\136\136 v))}</code> taking (1) what is being substituted (<code>t</code>), (2) instead of what (<code>x</code>), and (3) where (<code>v</code>) (Entries " ^ ref_entry "DefReducedVarSubst" ^ " and " ^ ref_entry "ThmReducedVarSubstLaws" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefReducedVarSubst" ^ "):</strong> Certified via <code>def_reduced_var_subst_cert</code> in <code>universe_definitions.ML</code>. The hit and miss laws (<code>thm_reduced_var_subst_laws</code>, entry 4.08) state <code>(v = x) \226\134\146 (SubstVar(t, x, v) = t)</code> and <code>(\194\172(v = x)) \226\134\146 (SubstVar(t, x, v) = v)</code> inside <code>MKTD1-theory</code>.</p>",
   "SubstVar(t, x, v) = {u : Class | ((v = x) \226\136\167 (u \226\136\136 t)) \226\136\168 ((\194\172(v = x)) \226\136\167 (u \226\136\136 v))}",
   [rel_entry "DefReducedVarSubst", rel_entry "ThmReducedVarSubstLaws", ("ffi-pred.html", "Free-For-Instantiation Predicate FFI"), ("implicit-substitution.html", "Local Substitution let")])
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
    ("Symbol page &mdash; formal system: <strong>" ^ sys ^ "</strong>",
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
   mk_form_quantifier ("A", "Type.Expression", "x", "\240\157\155\151", "Fm", "(\226\136\128(x : A)\240\157\155\151)", "Fm"),
   "Quantifier formation rule (grammar): from a type expression A : Type.Expression (default Class), a variable x : Variable and a formula \240\157\155\151 : Fm, the quantified formula (\226\136\128(x : A)\240\157\155\151), (\226\136\131(x : A)\240\157\155\151), (!(x : A)\240\157\155\151), or (\226\136\131!(x : A)\240\157\155\151) is well-formed of sort Fm (= Truth.Expression)."),
  ("FormClassComprehension", "F.02", "Class Comprehension Term Formation Rule",
   mk_form_class_binder ("x", "\240\157\155\151", "Fm", "{x : Class | \240\157\155\151}", "Class.Expression"),
   "Class-comprehension formation rule (grammar): from a variable x : Variable and a formula \240\157\155\151 : Fm, the comprehension term {x : Class | \240\157\155\151} is a class expression (Class.Expression); x ranges over the default type Class, never Set."),
  ("FormDescriptionBinder", "F.03", "Description & Choice Term-Binder Formation Rule",
   mk_form_class_binder ("x", "\240\157\155\151", "Fm", "(\206\185(x : Class)\240\157\155\151)", "Class.Expression"),
   "Description and choice formation rule (grammar): from a variable x : Variable and a formula \240\157\155\151 : Fm, the definite description (\206\185(x : Class)\240\157\155\151) or choice term (\206\181(x : Class)\240\157\155\151) is a class expression (Class.Expression)."),
  ("FormDependentBinder", "F.04", "Lambda, Dependent Sum & Dependent Product Formation Rule",
   mk_form_typed_binder ("A", "Type", "x", "B(x)", "Type", "(\206\160(x : A), B(x))", "Type"),
   "HoTT Book (Appendix A.2.4) dependent type and function abstraction formation rule: from a domain type A : Type and a type family B(x) : Type indexed by (x : A), form the dependent product (\206\160(x : A), B(x)) : Type and dependent sum (\206\163(x : A), B(x)) : Type (or from a class family B : Class, form the internal class models \206\160(B) : Class and \206\163(B) : Class)."),
  ("FormLet", "F.05", "Explicit Let-Binder Formation Rule",
   mk_form_ternary (("x", "Variable"), ("t", "Class.Expression"), ("e", "B.Expression"), "(let x = t in e)", "B.Expression"),
   "Explicit let formation rule (grammar): from a variable x : Variable, a class expression t and a body e : B.Expression, the let-expression (let x = t in e) is a B.Expression (ELet); x is bound in e and not in t. Its meaning is given by the rule ZetaAx."),
  ("FormNullaryFormulaConst", "F.06", "0-ary Propositional Formula Constant Formation Rule",
   mk_form_nullary ("\226\138\164", "Fm"),
   "HoTT-style 0-ary formula constant formation rule: with zero premises above the horizontal inference bar, the canonical propositional constants \226\138\164 (verum) and \226\138\165 (falsum) are well-formed formulas of sort Fm (= Bool.Expression)."),
  ("FormUnaryConnective", "F.07", "Unary Logical Connective Formation Rule",
   mk_form_unary (("\240\157\155\130", "Fm"), "(\194\172\240\157\155\130)", "Fm"),
   "Unary logical connective formation rule: from a well-formed formula \240\157\155\130 : Fm, construct the negated formula (\194\172\240\157\155\130) : Fm."),
  ("FormBinaryConnective", "F.08", "Binary Logical Connective Formation Rule",
   mk_form_binary (("\240\157\155\130", "Fm"), ("\240\157\155\131", "Fm"), "(\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131)", "Fm"),
   "Binary logical connective formation rule: from well-formed formulas \240\157\155\130 : Fm and \240\157\155\131 : Fm, construct the compound formula (\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131), (\240\157\155\130 \226\159\183 \240\157\155\131), (\240\157\155\130 \226\136\167 \240\157\155\131), or (\240\157\155\130 \226\136\168 \240\157\155\131) of sort Fm."),
  ("FormNullaryClassConst", "F.09", "0-ary Class Constant Formation Rule",
   mk_form_nullary ("\226\136\133", "Class.Expression"),
   "HoTT-style 0-ary class constant formation rule: with zero premises above the horizontal inference bar, a 0-ary class constant (\226\136\133, \240\157\146\177, On, \207\137, 0, 1, 2, 3, VStageGraph, SetRankGraph) is a class expression (Class.Expression)."),
  ("FormUnaryClassOp", "F.10", "Unary Class Functional Symbol Formation Rule",
   mk_form_unary (("K", "Class.Expression"), "\240\157\146\171(K)", "Class.Expression"),
   "Unary class functional symbol formation rule: from a class expression K : Class.Expression, construct the unary class expression \240\157\146\171(K), (\226\139\131K), (\226\139\130K), Dom(K), {K}, |K|, pr1(K), pr2(K), TransfiniteRec(K), or VonNeumannStepG(K) : Class.Expression."),
  ("FormBinaryClassOp", "F.11", "Binary Class Functional Symbol Formation Rule",
   mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), "(A \226\136\170 B)", "Class.Expression"),
   "Binary class functional symbol formation rule: from class expressions A, B : Class.Expression, construct the binary class expression (A \226\136\170 B), (A \226\136\169 B), A(B), A[B], {A, B}, (A, B), opairK(A, B), mark(A, B), or Restrict(A, B) : Class.Expression."),
  ("FormTernaryClassOp", "F.12", "Ternary & Conditional Functional Symbol Formation Rule",
   mk_form_ternary (("\240\157\155\153", "Fm"), ("A", "Class.Expression"), ("B", "Class.Expression"), "(IF \240\157\155\153 THEN A ELSE B FI)", "Class.Expression"),
   "Ternary class functional symbol formation rule: from a condition \240\157\155\153 : Fm and branches A, B : Class.Expression (or three class expressions t, x, v : Class.Expression for SubstVar), construct a class expression (Class.Expression)."),
  ("FormUnaryClassPred", "F.13", "Unary Class Predicate Symbol Formation Rule",
   mk_form_unary (("X", "Class.Expression"), "(X set)", "Fm"),
   "Unary class predicate formation rule: from a class expression X : Class.Expression, construct the atomic or defined unary predicate formula (X set), (X proper), Tr(X), Ord(X), Ind(X), Card(X), (X universe), etc. of sort Fm."),
  ("FormBinaryClassPred", "F.14", "Binary Class Predicate Symbol Formation Rule",
   mk_form_binary (("x", "Class.Expression"), ("Y", "Class.Expression"), "(x \226\136\136 Y)", "Fm"),
   "Binary class predicate formation rule: from class expressions x, Y : Class.Expression, construct the relational formula (x \226\136\136 Y), (x \226\136\137 Y), (x = Y), (x \226\137\160 Y), (x \226\138\134 Y), (x \226\170\175 Y), (x \226\137\186 Y), etc. of sort Fm."),
  ("FormTypeConstructor", "F.15", "Conglomerate Type, Variable & Sort Formation Rule",
   mk_form_binary (("A", "Type"), ("B", "Type"), "(A \226\134\146 B)", "Type"),
   "HoTT Book type and sort formation rule: governs foundational sorts (Class, Bool, Prop, Type, Unit, Void, Fm, Stmt, Ctx, Theory, Prf, Variable) and type constructors (A \226\134\146 B, A \195\151 B, A \226\134\148 B, A.Expression)."),
  ("FormMetaHygiene", "F.16", "Metatheoretic Reflection, Derivability & Hygiene Formation Rule",
   mk_form_ternary (("t", "X.Expression"), ("x", "Variable"), ("\240\157\155\151", "Fm"), "Fm.FFI(t, x, \240\157\155\151)", "Fm"),
   "Metalevel-1 syntactic hygiene, reflection, and derivability formation rule: from reified syntactic arguments (t : X.Expression, x : Variable, \240\157\155\151 : Fm), construct the metatheoretic formula Fm.FFI(t, x, \240\157\155\151) : Fm, Fm.IFV(v, \240\157\155\151) : Fm, NFV(X, x, \240\157\155\131) : Fm, (\240\157\152\158, \206\147 \226\138\162 \240\157\155\151) : Fm, or coding term Enc(u) : Class."),
  ("FormExplicitSubstitution", "F.17", "Explicit Substitution Formation Rule",
   mk_form_ternary (("e", "B.Expression"), ("t", "Class.Expression"), ("x", "Variable"), "e\226\166\135t/x\226\166\136", "B.Expression"),
   "Explicit substitution formation rule (grammar): from a body e : B.Expression, a class expression t and a variable x : Variable, the explicit substitution e\226\166\135t/x\226\166\136 is a B.Expression (ESubst); x is bound in e. Its meaning is given by the rule SigmaAx."),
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
    "<span style=\"color: #c084fc; font-weight: 600;\">Typing rule (judgements t : A), not grammar of the MKTD1 language</span>"
  else if form_id = "FormMetaHygiene" then
    "<span class=\"metalevel-badge lvl-1\" title=\"Metalevel 1 (+1 prefix meta-theory: side conditions, syntactic hygiene, and reflected AST formation judgements)\">1</span> <span style=\"color: #c084fc; font-weight: 600;\">Metalevel 1 (+1 Metatheory: Side Conditions, Syntactic Hygiene &amp; Reflected AST Layer)</span>"
  else
    "<span class=\"metalevel-badge lvl-1\" title=\"Metalevel 1 (+1 prefix meta-theory: SML AST constructor formation judgement)\">1</span> <span style=\"color: #c084fc; font-weight: 600;\">Metalevel 1 (+1 Metatheory: Syntactic Expression AST Layer <code>Class_p / Truth_p \226\134\166 .Expre \226\134\166 .Expression</code>)</span>";

fun render_formation_rule_page (form_id, form_num, form_title, form_rule_uni, form_desc) =
  let
    val html_formula = format_unicode_html_base "../manual.html" form_rule_uni
    val latex_formula = format_latex_linked_base "../manual.html" form_rule_uni
    val ansii_formula = format_ansii_html_base "../manual.html" form_rule_uni
    val ml_badge_html = formation_rule_metalevel_badge form_id
    val hdr = make_html_header (
      form_id ^ " (" ^ form_num ^ ", Formation Rule): " ^ html_escape form_title,
      "Formation rule (grammar of the MKTD1 language) &mdash; <a href=\"../symbols/index.html\" style=\"color: #38bdf8;\">All Symbol Pages</a> | <a href=\"../manual.html\" style=\"color: #38bdf8;\">All Entries</a>",
      "../",
      false
    )
    val row_html =
      "      <tr id=\"" ^ form_id ^ "\" class=\"external-row\">\n" ^
      "        <td class=\"external-entity\">\n" ^
      "          <table class=\"internal-entity-table\">\n" ^
      "            <tbody>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Num</th>\n" ^
      "              <td class=\"field-value entry-num-cell\"><span id=\"item-" ^ form_num ^ "\"></span><a href=\"#" ^ form_id ^ "\" class=\"num-anchor\">" ^ form_num ^ "</a></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Title</th>\n" ^
      "              <td class=\"field-value entry-title-cell\">" ^ html_escape form_title ^ " <code>#" ^ form_id ^ "</code></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Classification</th>\n" ^
      "              <td class=\"field-value\"><span class=\"badge badge-rule\">Formation Rule</span></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Metalevel</th>\n" ^
      "              <td class=\"field-value\">" ^ ml_badge_html ^ "</td>\n" ^
      "            </tr>\n" ^
      "            <tr class=\"row-unicode\">\n" ^
      "              <th class=\"field-name\">Formation Rule (Unicode)</th>\n" ^
      "              <td class=\"field-value formula-cell\"><div class=\"formula-unicode\">" ^ html_formula ^ "</div></td>\n" ^
      "            </tr>\n" ^
      "            <tr class=\"row-latex\">\n" ^
      "              <th class=\"field-name\">Formation Rule (LaTeX)</th>\n" ^
      "              <td class=\"field-value formula-cell\"><div class=\"formula-latex\">\\(" ^ latex_formula ^ "\\)</div></td>\n" ^
      "            </tr>\n" ^
      "            <tr class=\"row-ansii\">\n" ^
      "              <th class=\"field-name\">Formation Rule (ASCII)</th>\n" ^
      "              <td class=\"field-value formula-cell\"><div class=\"formula-ansii\">" ^ ansii_formula ^ "</div></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Kernel Grammar &amp; HoTT Formation Principle</th>\n" ^
      "              <td class=\"field-value proof-cell\">" ^ html_escape form_desc ^ " <br/><small style=\"color: #94a3b8;\"><strong>HoTT Formation Principle:</strong> Following the Homotopy Type Theory Book (Appendix A.2), a formation rule states strictly the typing premises above the horizontal bar (empty for 0-ary constants/base sorts, or hypothetical <code>(x : A) &#x22A2; (body : B)</code> for variable-binding operators) and the typing judgement of the formed expression below the horizontal bar. The internal 5-stage SML AST constructors (<code>Cp*/Tp*</code> &#x27FE; <code>CH*/HP*</code> &#x27FE; <code>C*/F*</code>) and display projection (<code>dStr</code>) are decoupled into the dedicated <code>SML AST Constructor</code> row.</small></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Verification</th>\n" ^
      "              <td class=\"field-value proof-cell\">Syntactic Formation Rule (Enforced by SML AST Datatypes in <code>program/types/typetheory.ML</code>, <code>program/newchecker/01_core_ast.ML</code>, and <code>program/newchecker/02_globvars.ML</code>)</td>\n" ^
      "            </tr>\n" ^
      "            </tbody>\n" ^
      "          </table>\n" ^
      "        </td>\n" ^
      "      </tr>\n"
    val body =
      "  <section class=\"manual-section\" id=\"sec-formation\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>" ^ form_id ^ " (" ^ form_num ^ ") &mdash; " ^ html_escape form_title ^ "</h2>\n" ^
      "      <p class=\"section-desc\">Syntactic SML AST constructor formation rule governing well-formed expressions and formulas in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>.</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-entity\">Formal Formation Rule Specification</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      row_html ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n"
  in
    hdr ^ body ^ html_footer_sub
  end;

fun render_personal_symbol_page (slug, sym_uni, sym_ltx, raw_title, category, sig_str, summary, body_html, example_uni, related_links) =
  let
    val title = clean_symbol_page_title raw_title
    val sym_ansii = trim_spaces (unicode_str_to_ansii sym_uni)
    val (form_id, form_num, form_title, sym_form_rule_uni, _) = symbol_formation_rule_info slug
    val form_uni_linked = format_unicode_html_base "../manual.html" sym_form_rule_uni
    val form_ltx = format_latex_linked_base "../manual.html" sym_form_rule_uni
    val form_ansii_linked = format_ansii_html_base "../manual.html" sym_form_rule_uni
    val (sub_theory_label, col_theory_label) = symbol_page_theory_info (slug, title, category)
    val hdr = make_html_header (
      "Symbol Reference: " ^ html_escape sym_uni ^ " &mdash; " ^ title,
      sub_theory_label ^ " &mdash; <a href=\"index.html\" style=\"color: #38bdf8;\">All Symbol Pages</a> | <a href=\"../symbols.html\" style=\"color: #38bdf8;\">Full Symbol Registry</a>",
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
            if String.isPrefix "../manual.html#" rhref
            then SOME (String.extract(rhref, String.size "../manual.html#", NONE))
            else NONE) related_links
    val matching_entries = find_matching_kernel_entries effective_titles
    val form_law_item_html =
      "<li><span class=\"badge badge-rule\">Formation Rule</span> <a href=\"../proofs/" ^ form_id ^ ".html\" class=\"sym-link\"><strong>" ^ form_id ^ " (" ^ form_num ^ "): " ^ html_escape form_title ^ "</strong></a></li>\n"
    val deductive_laws_items_html =
      String.concat (List.map (fn ((num, etitle, estatus, _, _, _), _) =>
        let
          val cnum = clean_plain_text num
          val ename = lookup_entry_name cnum
          val ctitle = clean_plain_text etitle
          val cstatus = clean_plain_text estatus
          val b_cls = badge_class cstatus
        in
          "<li><span class=\"badge " ^ b_cls ^ "\">" ^ html_escape cstatus ^ "</span> <a href=\"../proofs/" ^ ename ^ ".html\" class=\"sym-link\"><strong>" ^ html_escape ename ^ " (" ^ cnum ^ "): " ^ html_escape ctitle ^ "</strong></a> (<a href=\"../manual.html#" ^ ename ^ "\" class=\"sym-link\"><code>#" ^ ename ^ "</code></a>)</li>\n"
        end
      ) matching_entries)
    val minimal_laws_list_html =
      "<ol style=\"margin: 0; padding-left: 1.35rem; line-height: 1.75;\">\n" ^
      form_law_item_html ^
      deductive_laws_items_html ^
      "</ol>"
    val rendered_defining_entries_section =
      case (if has_laws slug then matching_entries else []) of
          [] => ""
        | es =>
            "  <section class=\"manual-section\" id=\"symbol-defining-axioms\">\n" ^
            "    <div class=\"section-header\">\n" ^
            "      <h2>Minimal Defining &amp; Axiomatizing Laws (Rendered Directly from Kernel Entries)</h2>\n" ^
            "      <p class=\"section-desc\">Minimal necessary formal definitions, axioms, or inference rules for this symbol, linking directly to each law's standalone personal page under <code>generated/proofs/</code>.</p>\n" ^
            "    </div>\n" ^
            "    <div class=\"table-container\">\n" ^
            "      <table class=\"section-external-table\">\n" ^
            "        <thead>\n" ^
            "          <tr>\n" ^
            "            <th class=\"col-entity\">Formal Entity Specification</th>\n" ^
            "          </tr>\n" ^
            "        </thead>\n" ^
            "        <tbody>\n" ^
            String.concat (List.map (render_entry_row_base "../manual.html") es) ^
            "        </tbody>\n" ^
            "      </table>\n" ^
            "    </div>\n" ^
            "  </section>\n"
    val rel_items = String.concat (List.map (fn (rhref, rlabel) =>
      "<li><a href=\"" ^ rhref ^ "\" class=\"sym-link\">" ^ rlabel ^ "</a></li>\n"
    ) related_links)
    val content =
      "  <section class=\"manual-section\" id=\"symbol-personal-page\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>" ^ title ^ "</h2>\n" ^
      "      <p class=\"section-desc\">" ^ summary ^ "</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">Field</th>\n" ^
      "            <th class=\"col-entity\">" ^ col_theory_label ^ "</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      "          <tr class=\"external-row row-unicode\">\n" ^
      "            <td class=\"external-num\">Symbol (Unicode)</td>\n" ^
      "            <td class=\"external-entity formula-cell\">\n" ^
      "              <div class=\"formula-unicode\" style=\"font-size: 1.25rem; font-weight: 700;\">" ^ html_escape sym_uni ^ "</div>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row row-latex\">\n" ^
      "            <td class=\"external-num\">Symbol (LaTeX)</td>\n" ^
      "            <td class=\"external-entity formula-cell\">\n" ^
      "              <div class=\"formula-latex\" style=\"font-size: 1.25rem;\">\\(" ^ sym_ltx ^ "\\) &nbsp; <code style=\"font-size: 0.9rem; color: #94a3b8;\">" ^ html_escape sym_ltx ^ "</code></div>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row row-ansii\">\n" ^
      "            <td class=\"external-num\">Symbol (ASCII)</td>\n" ^
      "            <td class=\"external-entity formula-cell\">\n" ^
      "              <div class=\"formula-ansii\" style=\"font-size: 1.15rem; font-weight: 700;\"><code>" ^ html_escape sym_ansii ^ "</code></div>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Theory</td>\n" ^
      "            <td class=\"external-entity\"><strong>" ^ system_text (#2 (symbol_role_info slug)) ^ "</strong></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Kind of Symbol</td>\n" ^
      "            <td class=\"external-entity\">" ^ symbol_kind_html slug ^ "</td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Category</td>\n" ^
      "            <td class=\"external-entity\"><span class=\"badge badge-def\">" ^ category ^ "</span></td>\n" ^
      "          </tr>\n" ^
      (if has_laws slug then
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Metalevel</td>\n" ^
      "            <td class=\"external-entity\">" ^ (formation_rule_metalevel_badge form_id) ^ "</td>\n" ^
      "          </tr>\n" else "") ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">SML AST Constructor</td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape ast_ctor ^ "</code></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Constructor Arguments</td>\n" ^
      "            <td class=\"external-entity\">" ^ html_escape ctor_args ^ "</td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Metatype / Signature</td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape sig_str ^ "</code></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Binder Status</td>\n" ^
      "            <td class=\"external-entity\"><strong>" ^ html_escape binder_status ^ "</strong></td>\n" ^
      "          </tr>\n" ^
      (if has_laws slug then
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Defining &amp; Formation Laws</td>\n" ^
      "            <td class=\"external-entity\">" ^ minimal_laws_list_html ^ "</td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row row-unicode\">\n" ^
      "            <td class=\"external-num\">Formation Rule (Unicode)</td>\n" ^
      "            <td class=\"external-entity formula-cell\"><div class=\"formula-unicode\">" ^ form_uni_linked ^ "</div></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row row-latex\">\n" ^
      "            <td class=\"external-num\">Formation Rule (LaTeX)</td>\n" ^
      "            <td class=\"external-entity formula-cell\"><div class=\"formula-latex\">\\(" ^ form_ltx ^ "\\)</div></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row row-ansii\">\n" ^
      "            <td class=\"external-num\">Formation Rule (ASCII)</td>\n" ^
      "            <td class=\"external-entity formula-cell\"><div class=\"formula-ansii\">" ^ form_ansii_linked ^ "</div></td>\n" ^
      "          </tr>\n" else "") ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">How to Understand It</td>\n" ^
      "            <td class=\"external-entity\" style=\"line-height: 1.65;\">" ^ body_html ^ "</td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Related Symbols &amp; Kernel Entries</td>\n" ^
      "            <td class=\"external-entity\"><ul style=\"margin: 0; padding-left: 1.25rem;\">\n" ^ rel_items ^ "</ul></td>\n" ^
      "          </tr>\n" ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n" ^
      rendered_defining_entries_section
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
    fun render_row (idx, (slug, sym_uni, sym_ltx, raw_title, category, sig_str, summary, _, _, _)) =
      let
        val title = clean_symbol_page_title raw_title
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym_uni)
        val num_str = if idx < 10 then "0" ^ Int.toString idx else Int.toString idx
        val (form_id, form_num, _, _, _) = symbol_formation_rule_info slug
        val (_, _, _, wanted_titles) = symbol_page_kernel_metadata slug
        val matching_entries = find_matching_kernel_entries wanted_titles
        val law_chips =
          ("<a href=\"../proofs/" ^ form_id ^ ".html\" class=\"sym-link\"><code>" ^ form_id ^ "</code> (" ^ form_num ^ ")</a>") ::
          (List.map (fn ((num, _, _, _, _, _), _) =>
            let
              val cnum = clean_plain_text num
              val ename = lookup_entry_name cnum
            in
              "<a href=\"../proofs/" ^ ename ^ ".html\" class=\"sym-link\"><code>" ^ html_escape ename ^ "</code> (" ^ cnum ^ ")</a>"
            end) matching_entries)
        val laws_summary_html = String.concatWith " &middot; " law_chips
      in
        "      <tr id=\"psym-" ^ num_str ^ "\" class=\"external-row\">\n" ^
        "        <td class=\"external-num\"><a href=\"" ^ slug ^ "\" class=\"num-anchor\">" ^ num_str ^ "</a></td>\n" ^
        "        <td class=\"external-entity\">\n" ^
        "          <table class=\"internal-entity-table\">\n" ^
        "            <tbody>\n" ^
        "            <tr class=\"row-unicode\">\n" ^
        "              <th class=\"field-name\">Symbol (Unicode)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-unicode\"><a href=\"" ^ slug ^ "\" class=\"sym-link\">" ^ html_escape sym_uni ^ "</a></div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-latex\">\n" ^
        "              <th class=\"field-name\">Symbol (LaTeX)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-latex\">\\(\\href{" ^ slug ^ "}{" ^ sym_ltx ^ "}\\) &nbsp; <code style=\"font-size:0.82rem; color:#94a3b8;\">" ^ html_escape sym_ltx ^ "</code></div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-ansii\">\n" ^
        "              <th class=\"field-name\">Symbol (ASCII)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-ansii\"><a href=\"" ^ slug ^ "\" class=\"sym-link\"><code>" ^ html_escape sym_ansii ^ "</code></a></div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Page</th>\n" ^
        "              <td class=\"field-value entry-title-cell\"><a href=\"" ^ slug ^ "\" class=\"sym-link\"><strong>" ^ title ^ "</strong> (<code>symbols/" ^ slug ^ "</code>)</a></td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Category &amp; Signature</th>\n" ^
        "              <td class=\"field-value\"><span class=\"badge badge-def\">" ^ category ^ "</span> &nbsp; <code>" ^ html_escape sig_str ^ "</code></td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Theory</th>\n" ^
        "              <td class=\"field-value\">" ^ symbol_language slug ^ "</td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Kind of Symbol</th>\n" ^
        "              <td class=\"field-value\">" ^ symbol_kind_html slug ^ "</td>\n" ^
        (if has_laws slug then
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Defining &amp; Formation Laws</th>\n" ^
        "              <td class=\"field-value\">" ^ laws_summary_html ^ "</td>\n"
         else "") ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Summary</th>\n" ^
        "              <td class=\"field-value\">" ^ summary ^ "</td>\n" ^
        "            </tr>\n" ^
        "            </tbody>\n" ^
        "          </table>\n" ^
        "        </td>\n" ^
        "      </tr>\n"
      end
    val symbol_pages_only = List.filter (fn (slug, _, _, _, _, _, _, _, _, _) => not (is_overview_symbol_page slug)) personal_symbol_pages
    val overview_pages = List.filter (fn (slug, _, _, _, _, _, _, _, _, _) => is_overview_symbol_page slug) personal_symbol_pages
    val rows = List.map render_row (number_list 1 symbol_pages_only)
    val overview_items =
      String.concat (List.map (fn (slug, _, _, raw_title, _, _, _, _, _, _) =>
        "        <li><a href=\"" ^ slug ^ "\" class=\"sym-link\"><strong>" ^ clean_symbol_page_title raw_title ^ "</strong></a> (<code>symbols/" ^ slug ^ "</code>)</li>\n") overview_pages)
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Symbol Pages (<code>generated/symbols/</code>)",
      "Dedicated reference pages explaining quotation/antiquotation (<code>\226\128\185...\226\128\186</code>, <code>\226\159\166...\226\159\167</code>), encoding/decoding (<code>Enc</code>, <code>Dec</code>), embedding (<code>Emb</code>), valuation (<code>\206\188_A</code>), conglomerate types (<code>Class</code>, <code>Type</code>), binders, and dependent conditionals (<code>" ^ sIfDep ^ "</code>) in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>.",
      "../",
      false
    )
    val body =
      "  <section class=\"manual-section\" id=\"personal-symbols-index\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>Symbol Pages (" ^ Int.toString (List.length symbol_pages_only) ^ " Symbols)</h2>\n" ^
      "      <p class=\"section-desc\">Every metatheoretic, reflection, type, binder, and structural symbol in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong> links directly to its corresponding personal page below rather than to an unrelated theorem.</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">ID</th>\n" ^
      "            <th class=\"col-entity\">Symbol Page</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      String.concat rows ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n" ^
      "  <section class=\"manual-section\" id=\"symbol-overviews\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>Overview Pages (not symbols)</h2>\n" ^
      "      <p class=\"section-desc\">Surveys of a family of symbols and the letters used as variables.</p>\n" ^
      "    </div>\n" ^
      "    <ul>\n" ^ overview_items ^ "    </ul>\n" ^
      "  </section>\n"
  in
    hdr ^ body ^ html_footer_sub
  end;

fun generate_all_personal_symbol_pages () =
  let
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/symbols") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/proofs") handle _ => ())
    val _ = List.app (fn f_rec =>
      let
        val (form_id, form_num, _, _, _) = f_rec
        val f_html = render_formation_rule_page f_rec
      in
        write_both ("proofs/" ^ form_id ^ ".html") f_html;
        write_both ("proofs/item-" ^ form_num ^ ".html") f_html
      end) formation_rule_catalog
    val _ = write_both "symbols/index.html" (render_personal_symbols_index ())
    val _ = List.app (fn page =>
      let val (slug, _, _, _, _, _, _, _, _, _) = page
      in write_both ("symbols/" ^ slug) (render_personal_symbol_page page)
      end) personal_symbol_pages
    val _ = case List.find (fn (s, _, _, _, _, _, _, _, _, _) => s = "concentrated-pred.html") personal_symbol_pages of
        SOME p => write_both "symbols/values-pred.html" (render_personal_symbol_page p)
      | NONE => ()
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
  ("sym-impl", "\226\128\148\226\134\146 / \226\134\146", "\\longrightarrow / \\rightarrow", "Logical Connective &amp; Function Arrow (Primitive)", "Fm \195\151 Fm \226\134\146 Fm  |  Type \195\151 Type \226\134\146 Type",
   "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> In MKTD1-system, material implication on formulas <code>\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131</code> (LaTeX <code>\\longrightarrow</code>, ASCII <code>--&gt;</code>); in MKTD2-system, the non-dependent function type constructor <code>A \226\134\146 B \226\137\161 \206\160(_:A), B</code> (LaTeX <code>\\rightarrow</code>, ASCII <code>-&gt;</code>). Characterized axiomatically by A01 (Weakening), A02 (Frege's distribution), and Rule " ^ ref_entry "RulModusPonens" ^ " (Modus Ponens).",
   "symbols/impl-conn.html",
   [tbl_entry ("AxmPropWeakening", "A01 Weakening"), tbl_entry ("AxmPropFrege", "A02 Frege"), tbl_entry ("RulModusPonens", "Modus Ponens")]),
  ("sym-iff", "\226\159\183", "\\longleftrightarrow", "Logical Connective (Defined / Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Defined] Formal &amp; Natural-Language Definition:</strong> Logical bi-implication (equivalence, \226\128\156\240\157\155\130 if and only if \240\157\155\131\226\128\157), formally defined as mutual implication: <code>(\240\157\155\130 \226\159\183 \240\157\155\131) \226\137\161 ((\240\157\155\130 \226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\134\146 \240\157\155\130))</code>.",
   "symbols/bool-sort.html",
   [tbl_entry ("AxmPropConjLeft", "\226\136\167 Rules"), tbl_entry ("RulClassComprehension", "Extensionality \226\159\183")]),
  ("sym-and", "\226\136\167", "\\land", "Logical Connective (Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language Definition:</strong> Logical conjunction (\226\128\156both \240\157\155\130 and \240\157\155\131 hold simultaneously\226\128\157); in MKTD2-system, the non-dependent product proposition <code>A \195\151 B</code>. Characterized by A03 (left projection), A04 (right projection), and A05 (pairing introduction).",
   "symbols/bool-sort.html",
   [tbl_entry ("AxmPropConjLeft", "A03 \226\136\167-Elim 1"), tbl_entry ("AxmPropConjRight", "A04 \226\136\167-Elim 2"), tbl_entry ("AxmPropConjIntro", "A05 \226\136\167-Intro")]),
  ("sym-or", "\226\136\168", "\\lor", "Logical Connective (Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language Definition:</strong> Inclusive logical disjunction (\226\128\156at least one of \240\157\155\130 or \240\157\155\131 holds\226\128\157); in MKTD2-system, the sum / coproduct proposition. Characterized by A06 (left injection), A07 (right injection), and A08 (case analysis).",
   "symbols/bool-sort.html",
   [tbl_entry ("AxmPropDisjLeft", "A06 \226\136\168-Intro 1"), tbl_entry ("AxmPropDisjRight", "A07 \226\136\168-Intro 2"), tbl_entry ("AxmPropDisjElim", "A08 \226\136\168-Elim")]),
  ("sym-neg", "\194\172", "\\neg", "Logical Connective (Axiomatic / Defined)", "Fm \226\134\146 Fm  |  Bool \226\134\146 Bool",
   "<strong>[Axiomatic / Defined] Formal &amp; Natural-Language Definition:</strong> Logical negation (\226\128\156it is not the case that \240\157\155\130 holds\226\128\157), characterized by A09 <code>(\194\172\240\157\155\130) \226\134\146 (\240\157\155\130 \226\134\146 \226\138\165)</code>, A10 <code>(\240\157\155\130 \226\134\146 \240\157\155\131) \226\134\146 ((\240\157\155\130 \226\134\146 \194\172\240\157\155\131) \226\134\146 \194\172\240\157\155\130)</code>, and A12 <code>\240\157\155\130 \226\136\168 (\194\172\240\157\155\130)</code> (equivalent to <code>\194\172\240\157\155\130 \226\159\183 (\240\157\155\130 \226\134\146 \226\138\165)</code>).",
   "symbols/bool-sort.html",
   [tbl_entry ("AxmPropNegElim", "A09"), tbl_entry ("AxmPropNegIntro", "A10"), tbl_entry ("AxmPropExcludedMiddle", "A12 LEM")]),
  ("sym-top-bot", "\226\138\164 / \226\138\165", "\\top / \\bot", "Logical Constants (0-ary)", "Bool  |  Fm (when quoted \226\128\185\226\138\164\226\128\186, \226\128\185\226\138\165\226\128\186)",
   "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Verum <code>\226\138\164</code> is the unconditionally true proposition / canonical true value of <code>Bool</code>, postulated unconditionally by Axiom A13 (<code>" ^ ref_entry "AxmPropVerum" ^ ": \226\138\164</code>). Falsum <code>\226\138\165</code> is the absurd / unconditionally false proposition, governed by Axiom A11 (<code>" ^ ref_entry "AxmPropExFalso" ^ ": \226\138\165 \226\134\146 \240\157\155\130</code>, Ex Falso Quodlibet).",
   "symbols/bool-sort.html",
   [tbl_entry ("AxmPropExFalso", "A11 \226\138\165 \226\134\146 \240\157\155\130"), tbl_entry ("AxmPropVerum", "A13 \226\138\164 Verum Axiom"), tbl_entry ("AxmDiscourseNonEmpty", "(\226\136\131(K:Class)\226\138\164"), tbl_entry ("DefUniversalClass", "\240\157\146\177 = {x|\226\138\164}")]),
  ("sym-in", "\226\136\136", "\\in", "Binary Predicate Symbol (Kernel Primitive)", "Class \195\151 Class \226\134\146 Bool  |  Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> The fundamental undefinable binary relation of class theory, read \226\128\156class <code>x</code> is a member (element) of class <code>Y</code>\226\128\157. Because it is the primitive membership relation at the root of the ontology, it is not defined in terms of prior notions; instead, it is governed by Class Comprehension (" ^ ref_entry "RulClassComprehension" ^ " / " ^ ref_entry "AxmMetaClassComprehension" ^ "), Sethood (" ^ ref_entry "DefIsSet" ^ ": <code>x set \226\159\183 \226\136\131(Y:Class)(x \226\136\136 Y)</code>, i.e., only sets can be members of classes), and Extensionality (" ^ ref_entry "ThmExtensionality" ^ "). Never used for typing (use <code>:</code>).",
   "symbols/typing-colon.html",
   [tbl_entry ("RulClassComprehension", "Comprehension Rule"), tbl_entry ("DefIsSet", "Sethood Def"), tbl_entry ("ThmExtensionality", "Extensionality"), tbl_entry ("AxmMetaClassComprehension", "Comprehension Schema")]),
  ("sym-eq", "=", "=", "Binary Predicate Symbol (Primitive / Extensional)", "\206\160(A:Type). A \195\151 A \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Identity / equality of objects of the same type (\226\128\156<code>X</code> and <code>Y</code> denote the exact same mathematical entity\226\128\157). On classes, characterized by Left/Right Soundness of Membership (" ^ ref_entry "AxmLeftInSound" ^ ", " ^ ref_entry "AxmRightInSound" ^ ": equal classes have the same elements and belong to the same classes), Class Extensionality (" ^ ref_entry "ThmExtensionality" ^ ": <code>(\226\136\128(z:Class)((z\226\136\136X)\226\159\183(z\226\136\136Y))) \226\134\146 (X=Y)</code>), and Intensionality (" ^ ref_entry "ThmIntensionality" ^ ").",
   "symbols/eq-pred.html",
   [tbl_entry ("AxmLeftInSound", "Left \226\136\136-Soundness"), tbl_entry ("AxmRightInSound", "Right \226\136\136-Soundness"), tbl_entry ("ThmExtensionality", "Extensionality"), tbl_entry ("ThmIntensionality", "Intensionality")]),
  ("sym-set-pred", "set / proper", "\\mathsf{set} / \\mathsf{proper}", "Unary Postfix Predicate Symbols (Defined)", sig_unary_pred,
   "<strong>[Defined] Formal Definition:</strong> <code>\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))</code> (" ^ ref_entry "DefIsSet" ^ ": a class is a set iff it belongs to some class) and <code>\226\136\128(K:Class)((K proper) \226\159\183 (\194\172(K set)))</code> (" ^ ref_entry "DefIsProperClass" ^ ": a class is a proper class iff it is not a set).",
   "symbols/class-type.html",
   [tbl_entry ("DefIsSet", "Set Predicate Def"), tbl_entry ("DefIsProperClass", "Proper Class Def")]),
  ("sym-emptyset-v", "\226\136\133 / \240\157\146\177 / On / \207\137", "\\emptyset / \\mathcal{V} / \\mathbf{On} / \\omega", "0-ary Functional Symbols / Class Constants (Defined)", "Class.Expression (0-ary)  |  Class",
   "<strong>[Defined] Formal Definitions:</strong> Empty set <code>\226\136\133 = {x | \226\138\165}</code> (" ^ ref_entry "DefEmptySet" ^ "); Universal class of all sets <code>\240\157\146\177 = {x | \226\138\164}</code> (" ^ ref_entry "DefUniversalClass" ^ "); Class of all ordinals <code>On = {x | Ord(x)}</code> (" ^ ref_entry "DefClassOfOrdinals" ^ "); Smallest successor-inductive class/ordinal <code>\226\136\128(x:Class)((x \226\136\136 \207\137) \226\159\183 (\226\136\128(Q:Class)(Ind(Q) \226\134\146 (x \226\136\136 Q))))</code> (" ^ ref_entry "DefInductiveClass" ^ ").",
   "symbols/class-type.html",
   [tbl_entry ("DefEmptySet", "\226\136\133 Def"), tbl_entry ("DefUniversalClass", "\240\157\146\177 Def"), tbl_entry ("DefClassOfOrdinals", "On Def"), tbl_entry ("DefInductiveClass", "\207\137 Def")]),
  ("sym-class-ops", "\226\138\134 / \226\136\170 / \226\136\169 / \226\139\131 / \226\139\130 / \240\157\146\171", "\\subseteq / \\cup / \\cap / \\bigcup / \\bigcap / \\mathcal{P}", "Class Functional &amp; Predicate Symbols (Defined)", "Class.Expression \226\134\146 Class.Expression  |  Class.Expression \195\151 Class.Expression \226\134\146 Fm/Class.Expression",
   "<strong>[Defined] Formal Definitions:</strong> Subclass <code>(X \226\138\134 Y) \226\159\183 \226\136\128(z:Class)((z\226\136\136X)\226\134\146(z\226\136\136Y))</code> (" ^ ref_entry "DefSubclass" ^ "); Unary union <code>\226\139\131X = {z | \226\136\131(y:Class)((z\226\136\136y)\226\136\167(y\226\136\136X))}</code> (" ^ ref_entry "DefUnaryUnion" ^ "); Unary intersection <code>\226\139\130X = {z | \226\136\128(y:Class)((y\226\136\136X)\226\134\146(z\226\136\136y))}</code> (" ^ ref_entry "DefUnaryIntersection" ^ "); Binary union <code>A \226\136\170 B = {x | (x\226\136\136A)\226\136\168(x\226\136\136B)}</code> (" ^ ref_entry "DefBinaryUnion" ^ "); Binary intersection <code>A \226\136\169 B = {x | (x\226\136\136A)\226\136\167(x\226\136\136B)}</code> (" ^ ref_entry "DefBinaryIntersection" ^ "); Powerclass <code>\240\157\146\171(X) = {y | y \226\138\134 X}</code> (" ^ ref_entry "AxmExponent" ^ ").",
   "symbols/class-type.html",
   [tbl_entry ("DefSubclass", "\226\138\134 Def"), tbl_entry ("AxmExponent", "\240\157\146\171 Axiom"), tbl_entry ("DefUnaryUnion", "\226\139\131 Def"), tbl_entry ("DefUnaryIntersection", "\226\139\130 Def"), tbl_entry ("DefBinaryUnion", "\226\136\170 Def"), tbl_entry ("DefBinaryIntersection", "\226\136\169 Def")]),
  ("sym-family-multiword", "concentrated set values / flat proper values / family / set-valued / class-function / injective / function", "\\mathsf{concentrated\\ set\\ values} / \\mathsf{flat\\ proper\\ values} / \\mathsf{family} / \\mathsf{class\\text{-}function}", "Multi-Word &amp; Postfix Unary Predicate Symbols (Defined)", sig_unary_pred,
   "<strong>[Defined Indivisible Multi-Word &amp; Postfix Predicate Symbols] Formal Definitions:</strong> In mathematical logic, a 1-ary predicate symbol is a single syntactic operator of formation signature <code>Class.Expression \226\134\146 Fm</code> regardless of whether its surface notation contains spaces or hyphens. Specifically, <code>(F concentrated set values)</code> (<code>TpConcentrated</code>, " ^ ref_entry "DefHasConcentratedValues" ^ ") and <code>(F flat proper values)</code> (<code>TpFlat</code>, " ^ ref_entry "DefFlatValues" ^ ") are each <strong>one single indivisible multi-word unary postfix predicate symbol</strong> (NOT three separate word tokens), and Entry " ^ ref_entry "DefFamily" ^ " defines <code>(F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values))</code>. Likewise <code>(F set-valued)</code> (" ^ ref_entry "DefIsSetValued" ^ "), <code>(F class-function)</code> (" ^ ref_entry "DefClassFunction" ^ "), <code>(F injective)</code> (" ^ ref_entry "DefInjectiveClassFunction" ^ "), and <code>(f function)</code> (" ^ ref_entry "DefSetFunction" ^ ") are single unary postfix predicate symbols.",
   "symbols/family-pred.html",
   [tbl_entry ("DefHasConcentratedValues", "concentrated set values"), tbl_entry ("DefFlatValues", "flat proper values"), tbl_entry ("DefFamily", "family"), tbl_entry ("DefIsSetValued", "set-valued"), tbl_entry ("DefClassFunction", "class-function"), tbl_entry ("DefInjectiveClassFunction", "injective"), tbl_entry ("DefSetFunction", "function")]),
  ("sym-conditionals", "IF..FI / simple_if / " ^ sIfDep, "\\mathbf{IF..FI} / \\mathsf{simple\\_if} / \\mathsf{if}_{\\mathsf{dep}}", "Conditional Functional Symbols (Defined)", "Fm \195\151 Class \195\151 Class \226\134\146 Class  |  \206\160(b:Bool). T(b)",
   "<strong>[Defined] Formal Definitions:</strong> Class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}</code> where <code>\194\172(Enc(\226\166\131v\226\166\132) \226\136\136 FV(\240\157\155\153:Fm))</code> (" ^ ref_entry "DefClassConditional" ^ "); polymorphic <code>simple_if(T\226\130\145,\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 simple_if(T\226\130\145,\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code> (" ^ ref_entry "DefSimpleConditional" ^ "); dependent <code>" ^ sIfDep ^ "(\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 " ^ sIfDep ^ "(\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code> (" ^ ref_entry "DefDependentConditional" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("DefClassConditional", "IF-THEN-ELSE-FI"), tbl_entry ("DefSimpleConditional", "simple_if"), tbl_entry ("DefDependentConditional", "" ^ sIfDep ^ "")]),
  ("sym-quote-anti", "\226\128\185...\226\128\186 / \226\159\166...\226\159\167 / \226\166\131...\226\166\132", "\\langle\\dots\\rangle / [\\![\\dots]\\!] / \\lbrace\\!\\!\\lvert\\dots\\rvert\\!\\!\\rbrace", "Kernel Quotation &amp; Antiquotation Operators (Primitive)", "A \226\134\146 A.Expression  |  A.Expression \226\134\146 A",
   "<strong>[Primitive / Undefinable Reflection Operators] Natural-Language Definition:</strong> Explicit syntax quotation <code>\226\128\185e\226\128\186</code> suspends evaluation of an expression <code>e:A</code> and returns its syntactic AST object of type <code>A.Expression</code> (e.g., <code>\226\128\185\240\157\155\151\226\128\186 : Fm = Bool.Expression</code>). Antiquotation / evaluation <code>\226\159\166u\226\159\167</code> splices or evaluates a syntactic expression <code>u:A.Expression</code> back into semantic level <code>A</code>. Binder-variable splice <code>\226\166\131v\226\166\132</code> injects a metavariable <code>v:Variable</code> into a binding site.",
   "symbols/quotation.html",
   [tbl_entry ("DefClassConditional", "Quotation in Class Conditional"), tbl_entry ("AxmMetaInstantiation", "Meta-Instantiation"), tbl_entry ("AxmMetaClassComprehension", "Comprehension Schema"), tbl_entry ("ThmLoeb", "L\195\182b's Theorem")]),
  ("sym-enc-dec", "Enc / Dec / Emb / \206\188_A / eval", "\\mathsf{Enc} / \\mathsf{Dec} / \\mathsf{Emb} / \\mu_A / \\mathsf{eval}", "Kernel Reflection &amp; Coding Symbols (Primitive)", "A.Expression \226\134\146 Class  |  Type.Expression \226\134\146 Type",
   "<strong>[Primitive / Undefinable Metatheoretic Operators] Natural-Language Definition:</strong> <code>Enc</code> is the injective G\195\182del-Dunaev coding mapping syntactic AST objects into MKTD1 classes; <code>Dec</code> is its partial inverse decoding class codes back into syntax; <code>Emb</code> embeds lower-level objects into higher sorts; <code>\206\188_A</code> / <code>eval</code> interprets syntactic expressions into their semantic denotation in model/conglomerate <code>A</code>.",
   "symbols/enc.html",
   [tbl_entry ("DefClassConditional", "Enc in FV guard"), tbl_entry ("RulSoundnessOfFullTheory", "Soundness of \240\157\152\141"), tbl_entry ("AxmMetaInstantiation", "eval(A).Expression"), tbl_entry ("AxmMetaGeneralisation", "Generalisation")]),
  ("sym-fv-ffi", "FV / Ctx.FV / FFI / NFV", "\\mathsf{FV} / \\mathsf{Ctx.FV} / \\mathsf{FFI} / \\mathsf{NFV}", "Kernel Syntactic Hygiene Symbols (Primitive)", "A.Expression \226\134\146 Class  |  A.Expression \195\151 Variable \195\151 Fm \226\134\146 Bool",
   "<strong>[Primitive Syntactic Hygiene Operators] Natural-Language Definition:</strong> <code>FV(e:A.Expression)</code> returns the class of encoded free variables occurring unbound in syntactic expression <code>e</code> (strictly requiring <code>.Expression</code> sort such as <code>Fm</code> or <code>Class.Expression</code>, never semantic <code>Bool</code>). <code>FFI((t:X.Expression),x,(\240\157\155\151:Fm))</code> holds iff no free variable of <code>t</code> becomes captured when substituted for free occurrences of <code>x</code> in <code>\240\157\155\151</code>. <code>NFV(X,x,(\240\157\155\131:Fm))</code> asserts that <code>x:X</code> does not occur free in <code>\240\157\155\131:Fm</code>.",
   "symbols/ffi-pred.html",
   [tbl_entry ("RulForallInstantiation", "Forall Instantiation"), tbl_entry ("RulForallAbstraction", "Forall Abstraction"), tbl_entry ("DefClassConditional", "FV(\240\157\155\153:Fm"), tbl_entry ("AxmMetaGeneralisation", "Ctx.FV(\206\147"), tbl_entry ("AxmMetaClassComprehension", "FFI((k:Class.Expression),\226\128\185x\226\128\186,(\240\157\155\151:Fm)")]),
  ("sym-binders", "\226\136\128 / \226\136\131 / \226\136\131! / ! / {x|\240\157\155\151} / \206\187 / \206\160 / \206\163", "\\forall / \\exists / \\exists! / ! / \\{x\\mid\\varphi\\} / \\lambda / \\Pi / \\Sigma", "Variable-Binding Operators (Binders)", "(Variable : Type) \195\151 Body \226\134\146 Term/Fm",
   "<strong>[Primitive &amp; Defined Binders] Formal &amp; Natural-Language Definitions:</strong> Universal <code>\226\136\128(x:A),\240\157\155\151</code> and Existential <code>\226\136\131(x:A),\240\157\155\151</code> are primitive quantifiers governed by FI/FA/EI/EA (" ^ ref_entry "RulForallInstantiation" ^ ", " ^ ref_entry "RulExistsInstantiation" ^ ", " ^ ref_entry "RulForallAbstraction" ^ ", " ^ ref_entry "RulExistsAbstraction" ^ "); Bounded quantifiers are defined macros: <code>\226\136\128(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\128(x:Class),((x\226\136\136Y)\226\134\146\240\157\155\151)</code> and <code>\226\136\131(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\131(x:Class),((x\226\136\136Y)\226\136\167\240\157\155\151)</code>; At-most-one <code>!(x:A),\240\157\155\151</code> (" ^ ref_entry "DefAtMostOneBinder" ^ ") and Unique existence <code>\226\136\131!(x:A),\240\157\155\151 \226\159\183 (\226\136\131(x:A),\240\157\155\151)\226\136\167(!(x:A),\240\157\155\151)</code> (" ^ ref_entry "DefExistsUniqueBinder" ^ ") are defined; Class comprehension <code>{x|\240\157\155\151}</code> (\206\186-binder) is the primitive class-forming binder governed by " ^ ref_entry "RulClassComprehension" ^ " / " ^ ref_entry "AxmMetaClassComprehension" ^ "; <code>\206\163</code> (" ^ ref_entry "ThmSigmaModel" ^ ") and <code>\206\160 / \206\187</code> (" ^ ref_entry "ThmSigmaModel" ^ ") are defined over set-valued families.",
   "symbols/binders.html",
   [tbl_entry ("RulForallInstantiation", "\226\136\128 Rules"), tbl_entry ("RulExistsInstantiation", "\226\136\131 Rules"), tbl_entry ("ThmSigmaModel", "\206\163 Type"), tbl_entry ("ThmSigmaModel", "\206\160 &amp; \206\187"), tbl_entry ("DefAtMostOneBinder", "! Def"), tbl_entry ("DefExistsUniqueBinder", "\226\136\131! Def"), tbl_entry ("AxmMetaClassComprehension", "{x|\240\157\155\151} Schema")])
];

val structured_types_rows : (string * string * string * string * string * (string * string) list * (string * string) list * (string * string) list * (string * string) list * (string * string) list) list = [
  ("type-class", "Class", "\\mathsf{Class}", "Huge_Col (Default Object Type; Constant-True Conglomerate \206\187(C:Class). \226\138\164)",
   "symbols/class-type.html",
   [tbl_entry ("AxmDiscourseNonEmpty", "Non-emptiness"), tbl_entry ("RulClassComprehension", "Class Equality")],
   [tbl_entry ("DefEmptySet", "\226\136\133"), tbl_entry ("DefUniversalClass", "V"), tbl_entry ("AxmMetaClassComprehension", "Comprehension {x|\240\157\155\151}")],
   [tbl_entry ("RulClassComprehension", "Membership x \226\136\136 Y"), tbl_entry ("AxmSizeLimitation", "Global Choice")],
   [tbl_entry ("AxmMetaClassComprehension", "\206\186-Beta: k \226\136\136 {x|\240\157\155\151} \226\135\148 (k set) \226\136\167 \240\157\155\151[k/x]")],
   [tbl_entry ("RulClassComprehension", "Extensionality: \226\136\128z(z\226\136\136X \226\135\148 z\226\136\136Y) \226\134\146 X=Y")]),
  ("type-bool", "Bool  (Truth)", "\\mathsf{Bool}", "Small_Col / Huge_Col (Two-Element Truth Value Type)",
   "symbols/bool-sort.html",
   [tbl_entry ("AxmPropWeakening", "Propositional Basis"), tbl_entry ("DefClassConditional", "Bool Formation")],
   [tbl_entry ("AxmPropExFalso", "\226\138\164 / true"), tbl_entry ("AxmPropNegIntro", "\226\138\165 / false")],
   [tbl_entry ("DefDependentConditional", "simple_if"), tbl_entry ("DefDependentConditional", "" ^ sIfDep ^ " Dependent Elim")],
   [tbl_entry ("DefDependentConditional", "simple_if(\226\138\164)=t\226\130\129, simple_if(\226\138\165)=t\226\130\130"), ("manual.html#" ^ "DefDependentConditional", "" ^ ref_entry "DefDependentConditional" ^ " (" ^ sIfDep ^ "(\226\138\164)=t\226\130\129, " ^ sIfDep ^ "(\226\138\165)=t\226\130\130)")],
   [tbl_entry ("AxmPropNegIntro", "Two-Valued Exhaustiveness / DNE")]),
  ("type-fm", "Fm  (= Bool.Expression)", "\\mathsf{Fm}", "Huge_Col (Syntactic Formula Expression Type; UExpression TTruth)",
   "symbols/fm-sort.html",
   [tbl_entry ("RulSoundnessOfFullTheory", "Syntactic Formula Sort"), tbl_entry ("AxmMetaInstantiation", "Fm Quantification")],
   [tbl_entry ("DefSimpleConditional", "Quotation \226\128\185...\226\128\186 : Fm"), tbl_entry ("AxmMetaGeneralisation", "\226\128\185\226\136\128(v:A)\226\159\166\240\157\155\151\226\159\167\226\128\186")],
   [tbl_entry ("DefSimpleConditional", "Antiquotation \226\159\166\240\157\155\153\226\159\167 &amp; FV(\240\157\155\153:Fm"), tbl_entry ("RulSoundnessOfFullTheory", "Soundness \226\159\166\207\136\226\159\167")],
   [tbl_entry ("AxmMetaInstantiation", "let v = t in \226\159\166\240\157\155\151\226\159\167"), tbl_entry ("AxmMetaClassComprehension", "Substitution under FFI")],
   [tbl_entry ("StmBaseSubtheoryOfFull", "Injectivity of Enc on Fm")]),
  ("type-sigma", "\206\163(a:A), B(a)", "\\Sigma(a:A), B(a)", "Dependent Sum Conglomerate / Pair Type (" ^ ref_entry "ThmSigmaModel" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("ThmSigmaModel", "\206\163 Formation over Family B")],
   [tbl_entry ("ThmSigmaModel", "Dependent Pair \226\159\168a, b\226\159\169 : \206\163(a:A), B(a")],
   [tbl_entry ("ThmSigmaModel", "Projections fst(p) : A, snd(p) : B(fst(p)")],
   [tbl_entry ("ThmSigmaModel", "\206\163-Beta: fst(\226\159\168a,b\226\159\169)=a \226\136\167 snd(\226\159\168a,b\226\159\169)=b")],
   [tbl_entry ("ThmSigmaModel", "\206\163-Eta: \226\159\168fst(p), snd(p)\226\159\169 = p")]),
  ("type-pi", "\206\160(a:A), B(a)", "\\Pi(a:A), B(a)", "Dependent Product Conglomerate / Function Type (" ^ ref_entry "ThmPiPredicateModel" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("ThmPiPredicateModel", "\206\160 Formation over Family B")],
   [tbl_entry ("ThmPiPredicateModel", "Lambda \206\187(a:A). t(a) : \206\160(a:A), B(a")],
   [tbl_entry ("DefValueAtArg", "Evaluation valOf(f, a"), tbl_entry ("ThmPiPredicateModel", "Application f(a) : B(a")],
   [tbl_entry ("ThmPiPredicateModel", "\206\160-Beta: (\206\187(a:A). t(a))(x) = t(x")],
   [tbl_entry ("ThmPiPredicateModel", "\206\160-Eta: (\206\187(a:A). f(a)) = f")]),
  ("type-nat-omega", "Nat  /  \207\137", "\\mathsf{Nat} / \\omega", "Peano Natural Numbers / Smallest Successor-Inductive Ordinal (" ^ ref_entry "DefNaturalNumberModels" ^ ", " ^ ref_entry "DefOmega" ^ ")",
   "symbols/class-type.html",
   [tbl_entry ("DefInductiveClass", "Ind Predicate"), tbl_entry ("DefOmega", "\207\137 Def"), tbl_entry ("AxmOmegaIsSet", "Axiom of Infinity: \207\137 set")],
   [tbl_entry ("DefNaturalNumberModels", "0 = \226\136\133, n+1 = n \226\136\170 {n}"), tbl_entry ("ThmOmegaInductive", "Ind(\207\137")],
   [tbl_entry ("DefOmega", "\226\138\134-Minimality / Peano Induction: Ind(Q) \226\134\146 \207\137 \226\138\134 Q")],
   [tbl_entry ("DefNaturalNumberModels", "Peano Recursion Base &amp; Step")],
   [tbl_entry ("ThmOmegaInOrdinals", "\207\137 \226\136\136 On: Ordinal Extensionality")]),
  ("type-meta-sorts", "Ctx / Theory / Stmt / Prf / Variable / Type", "\\mathsf{Ctx}, \\mathsf{Theory}, \\mathsf{Stmt}, \\mathsf{Prf}, \\mathsf{Variable}, \\mathsf{Type}", "Kernel Metatheoretic &amp; Reflection Sorts",
   "symbols/theory-sort.html",
   [tbl_entry ("RulSoundnessOfFullTheory", "Sequent &amp; Theory Sorts"), tbl_entry ("AxmMetaInstantiation", "Type, Ctx, Variable Sorts")],
   [tbl_entry ("StmBaseSubtheoryOfFull", "Sequent (\240\157\152\158, \206\147 \226\138\162 \240\157\155\151")],
   [tbl_entry ("RulSoundnessOfFullTheory", "Soundness of \240\157\152\141"), tbl_entry ("AxmMetaConecessitation", "CoNecessitation")],
   [tbl_entry ("AxmMetaInstantiation", "eval(A) Type Evaluation")],
   [tbl_entry ("ThmLoeb", "L\195\182b"), tbl_entry ("ThmSecondIncompleteness", "G\195\182del 2nd Incompleteness")])
];

val structured_variables_rows : (string * string * string * string * string * string * string * (string * string) list) list = [
  ("var-formula-greek", "\240\157\155\130, \240\157\155\131, \240\157\155\132, \240\157\155\151, \240\157\155\153, \240\157\155\152", "\\boldsymbol{\\alpha}, \\boldsymbol{\\beta}, \\boldsymbol{\\gamma}, \\boldsymbol{\\varphi}, \\boldsymbol{\\psi}, \\boldsymbol{\\chi}",
   "Syntactic Formula Variables (Greek Letters)", "Fm  (= Bool.Expression)",
   "Greek letters are strictly reserved for syntactic formulas of type Fm (= Bool.Expression), NEVER semantic Bool. Because they have type Fm, free-variable operators FV(\240\157\155\153:Fm) and substitution guards FFI((t:X.Expression), x, (\240\157\155\151:Fm)) are well-typed on them.",
   "symbols/formula-metavariables.html",
   [tbl_entry ("AxmPropWeakening", "\240\157\155\130, \240\157\155\131"), tbl_entry ("RulForallInstantiation", "\240\157\155\151:Fm"), tbl_entry ("DefSimpleConditional", "\240\157\155\153:Fm in FV(\240\157\155\153:Fm"), tbl_entry ("AxmMetaClassComprehension", "\240\157\155\151:Fm in FFI")]),
  ("var-set-lowercase", "x, y, z, a, b, c, u, w", "x, y, z, a, b, c, u, w",
   "Lowercase Class Variables (Set-Intended Class Variables)", "Class  (or Class.Expression when quoted)",
   "Class variables (having binder, bound, or free occurrences; note that a Class itself cannot be free or bound) of default type Class that typically range over elements of classes (and hence sets by " ^ ref_entry "DefIsSet" ^ "). Always typed as ': Class', never ': Set'.",
   "symbols/variables.html",
   [tbl_entry ("RulClassComprehension", "Extensionality"), tbl_entry ("DefIsSet", "Sethood"), tbl_entry ("AxmMetaClassComprehension", "Comprehension Bound Variable")]),
  ("var-class-uppercase", "A, B, C, K, Q, X, Y, Z", "A, B, C, K, Q, X, Y, Z",
   "Uppercase Object Variables (General Class / Conglomerate Variables)", "Class  |  Type  |  Prop",
   "Variables ranging over arbitrary classes (including proper classes such as V, On), successor-inductive classes Q (" ^ ref_entry "DefOmega" ^ "), or conglomerate types A : Type (" ^ ref_entry "AxmMetaInstantiation" ^ ").",
   "symbols/variables.html",
   [tbl_entry ("DefSubclass", "Subclass A \226\138\134 B"), tbl_entry ("DefSimpleConditional", "Branches A, B : Class"), tbl_entry ("DefOmega", "Ind(Q"), tbl_entry ("AxmMetaInstantiation", "A : Type")]),
  ("var-func-family", "F, R, f, g, s", "F, R, f, g, s",
   "Relation, Family &amp; Class-Function Variables", "Class  |  Family  |  \206\160(a:A), B(a)",
   "Variables denoting relations, set-valued families, class-functions, or dependent functions.",
   "symbols/variables.html",
   [tbl_entry ("DefValueAtArg", "valOf(F, x"), tbl_entry ("DefClassFunction", "family(F"), tbl_entry ("DefInjectiveClassFunction", "class-function(F")]),
  ("var-meta-syntax", "v, k, t", "v, k, t",
   "Syntactic Variable-Name &amp; Term-Expression Variables", "Variable  |  Name  |  Class.Expression  |  eval(A).Expression",
   "Metatheoretic variables ranging over syntactic variable identifiers (v : Variable, x : Name) and object-language term expressions (k : Class.Expression, t : eval(A).Expression).",
   "symbols/variable-sort.html",
   [tbl_entry ("DefSimpleConditional", "v : Variable"), tbl_entry ("AxmMetaInstantiation", "t : eval(A).Expression"), tbl_entry ("AxmMetaClassComprehension", "k : Class.Expression")]),
  ("var-dep-branches", sTe ^ ", " ^ st1 ^ ", " ^ st2, "T_{e}, t_{1}, t_{2}",
   "Subscripted Type-Family &amp; Conditional Branch Variables", "Type  |  (Bool \226\134\146 Type)  |  \226\159\166" ^ sTe ^ "\226\159\167",
   "Type-expression / family parameter " ^ sTe ^ " and true/false branch witnesses " ^ st1 ^ ", " ^ st2 ^ " in simple_if (" ^ ref_entry "DefDependentConditional" ^ ") and " ^ sIfDep ^ " (" ^ ref_entry "DefDependentConditional" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("DefDependentConditional", "simple_if"), tbl_entry ("DefDependentConditional", "" ^ sIfDep ^ "")]),
  ("var-ctx-theory", "\206\147, G, \240\157\152\155, \240\157\152\141, \240\157\152\140, \240\157\152\158", "\\Gamma, G, \\mathcal{T}, \\mathcal{F}, \\mathcal{E}, \\mathcal{W}",
   "Sequent Context &amp; Formal Theory Variables/Constants", "Ctx  |  Ctx.Expression  |  Theory",
   "Context variables (\206\147 : Ctx, G : Ctx.Expression) and formal theories: r.e. base theory \240\157\152\155, non-r.e. theory of the intended model \240\157\152\141, unspecified elementary metatheory \240\157\152\140 \226\136\136 {I" ^ sSigma1 ^ ", PA, \240\157\152\155, NBG, MK}, and arbitrary theory \240\157\152\158.",
   "symbols/theory-sort.html",
   [tbl_entry ("RulSoundnessOfFullTheory", "\240\157\152\155, \240\157\152\141"), tbl_entry ("AxmMetaInstantiation", "\240\157\152\158, G:Ctx.Expression"), tbl_entry ("ThmLoeb", "\240\157\152\140, \240\157\152\155 in L\195\182b"), tbl_entry ("ThmSecondIncompleteness", "2nd Incompleteness")])
];

fun render_link_chips links =
  String.concatWith " &middot; " (List.map (fn (h, lbl) =>
    "<a href=\"" ^ h ^ "\" class=\"sym-link\">" ^ lbl ^ "</a>"
  ) links);

fun render_three_structured_tables () =
  let
    val sym_rows_html = String.concat (List.map (fn (row_id, sym_u, sym_l, kind, mtype, expl, ppage, def_links) =>
      let
        val sym_a = trim_spaces (unicode_str_to_ansii sym_u)
      in
      "          <tr id=\"" ^ row_id ^ "\" class=\"external-row\">\n" ^
      "            <td class=\"external-num formula-cell\">\n" ^
      "              <div class=\"formula-unicode\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\">" ^ html_escape sym_u ^ "</a></div>\n" ^
      "              <div class=\"formula-latex\">\\(\\href{" ^ ppage ^ "}{" ^ sym_l ^ "}\\)</div>\n" ^
      "              <div class=\"formula-ansii\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\"><code>" ^ html_escape sym_a ^ "</code></a></div>\n" ^
      "            </td>\n" ^
      "            <td class=\"external-entity\"><span class=\"badge badge-def\">" ^ kind ^ "</span></td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape mtype ^ "</code></td>\n" ^
      "            <td class=\"external-entity\">" ^ expl ^ " (<a href=\"" ^ ppage ^ "\" class=\"sym-link\">Page</a>)</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips def_links ^ "</td>\n" ^
      "          </tr>\n"
      end
    ) structured_symbols_rows)

    val type_rows_html = String.concat (List.map (fn (row_id, ty_u, ty_l, mtype, ppage, form_l, intro_l, elim_l, comp_l, uniq_l) =>
      let
        val ty_a = trim_spaces (unicode_str_to_ansii ty_u)
      in
      "          <tr id=\"" ^ row_id ^ "\" class=\"external-row\">\n" ^
      "            <td class=\"external-num formula-cell\">\n" ^
      "              <div class=\"formula-unicode\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\">" ^ html_escape ty_u ^ "</a></div>\n" ^
      "              <div class=\"formula-latex\">\\(\\href{" ^ ppage ^ "}{" ^ ty_l ^ "}\\)</div>\n" ^
      "              <div class=\"formula-ansii\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\"><code>" ^ html_escape ty_a ^ "</code></a></div>\n" ^
      "            </td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape mtype ^ "</code> (<a href=\"" ^ ppage ^ "\" class=\"sym-link\">Symbol Page</a>)</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips form_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips intro_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips elim_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips comp_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips uniq_l ^ "</td>\n" ^
      "          </tr>\n"
      end
    ) structured_types_rows)

    val var_rows_html = String.concat (List.map (fn (row_id, var_u, var_l, cat, mtype, expl, ppage, use_links) =>
      let
        val var_a = trim_spaces (unicode_str_to_ansii var_u)
      in
      "          <tr id=\"" ^ row_id ^ "\" class=\"external-row\">\n" ^
      "            <td class=\"external-num formula-cell\">\n" ^
      "              <div class=\"formula-unicode\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\">" ^ html_escape var_u ^ "</a></div>\n" ^
      "              <div class=\"formula-latex\">\\(\\href{" ^ ppage ^ "}{" ^ var_l ^ "}\\)</div>\n" ^
      "              <div class=\"formula-ansii\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\"><code>" ^ html_escape var_a ^ "</code></a></div>\n" ^
      "            </td>\n" ^
      "            <td class=\"external-entity\"><span class=\"badge badge-thm\">" ^ cat ^ "</span></td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape mtype ^ "</code></td>\n" ^
      "            <td class=\"external-entity\">" ^ expl ^ " (<a href=\"" ^ ppage ^ "\" class=\"sym-link\">Symbol Page</a>)</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips use_links ^ "</td>\n" ^
      "          </tr>\n"
      end
    ) structured_variables_rows)
  in
    "  <section class=\"manual-section\" id=\"symbol-architecture\">\n" ^
    "    <div class=\"section-header\">\n" ^
    "      <h2>0. Formal Logic Architecture of Symbols: Functional Symbols, Predicate Symbols, Binders &amp; Syntactic Types</h2>\n" ^
    "      <p class=\"section-desc\">Standard mathematical logic (Mendelson, Enderton, Shoenfield, Rautenberg, Bourbaki) and logical framework (Edinburgh LF) classification of symbols in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>.</p>\n" ^
    "    </div>\n" ^
    "    <div class=\"note-box\" style=\"margin-bottom: 1.5rem; line-height: 1.65;\">\n" ^
    "      <ul style=\"margin: 0.25rem 0; padding-left: 1.35rem;\">\n" ^
    "        <li><strong>What a Symbol Is in Formal Logic (vs. Whitespace Lexemes)</strong>: In mathematical logic, a <em>symbol</em> of a formal language is an atomic syntactic constructor of the abstract syntax tree (AST) with a fixed arity and syntactic formation signature &mdash; <strong>not</strong> merely a whitespace-delimited English word. Consequently, multi-word postfix predicates such as <code>concentrated set values</code> (AST constructor <code>TpConcentrated</code>, Entry " ^ ref_entry "DefHasConcentratedValues" ^ ") and <code>flat proper values</code> (AST constructor <code>TpFlat</code>, Entry " ^ ref_entry "DefFlatValues" ^ "), which define <code>(F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values))</code> in Entry " ^ ref_entry "DefFamily" ^ ", are each <strong>one single indivisible unary predicate symbol</strong>, tokenized and hyperlinked as a single unit across Unicode, LaTeX, and ASCII.</li>\n" ^
    "        <li><strong>Syntactic Formation Types vs. Semantic Interpretation Types</strong>: Every symbol carries two complementary type signatures: (1) its <strong>Syntactic Formation Type (Arity / AST Sort Signature)</strong> specifying how it constructs a syntactic term or formula (e.g., <code>Class.Expression \226\134\146 Class.Expression</code> for a unary functional symbol, <code>Class.Expression \226\134\146 Fm</code> for a unary predicate symbol, <code>Fm \195\151 Fm \226\134\146 Fm</code> for a binary logical connective, and <code>Variable \195\151 Fm \226\134\146 Class.Expression</code> for the class comprehension binder <code>{x | \240\157\155\151}</code>), and (2) its <strong>Semantic Interpretation Type</strong> under Tarski valuation <code>\226\159\166\194\183\226\159\167</code> (e.g., <code>Class \226\134\146 Class</code> or <code>Class \226\134\146 Bool</code>).</li>\n" ^
    "        <li><strong>The Four Non-Variable Symbol Classes</strong>: (a) <strong>Functional Symbols</strong> (0-ary constants <code>\226\136\133, \240\157\146\177, On, \207\137 : Class.Expression</code>; unary/binary/mixfix term constructors <code>\240\157\146\171(X), \226\139\131X, \226\139\130X, Dom(F), A\226\136\170B, A\226\136\169B, F(x), f[A], {a}, {a,b}, (A,B), |C|, Restrict(F,A), TransfiniteRec(G)</code>); (b) <strong>Predicate Symbols</strong> (primitive <code>\226\136\136, =</code> and defined prefix/infix/postfix relation constructors <code>\226\138\134, \226\170\175, \226\137\186, set, proper, singleton, set-valued, concentrated set values, flat proper values, family, class-function, injective, function, Tr, Ord, Card, Ind, Hereditary, Powerful, Pairful, Tight, universe</code> producing formulas in <code>Fm</code>); (c) <strong>Logical Connectives</strong> (<code>\194\172, \226\136\167, \226\136\168, \226\128\148\226\134\146, \226\159\183, \226\138\164, \226\138\165</code> on <code>Fm</code>); and (d) <strong>Variable-Binding Operators (Binders)</strong> (quantifiers <code>\226\136\128, \226\136\131, \226\136\131!, !</code>, class comprehension <code>{x | \240\157\155\151}</code>, descriptors <code>\206\185, \206\181</code>, abstraction <code>\206\187, \206\160, \206\163</code>, and explicit substitution <code>let v = t in \240\157\155\151</code>).</li>\n" ^
    "      </ul>\n" ^
    "    </div>\n" ^
    "  </section>\n" ^
    "  <section class=\"manual-section\" id=\"symbols-table\">\n" ^
    "    <div class=\"section-header\">\n" ^
    "      <h2>1. Kernel &amp; Object Symbols Table (Constants, Functions, Predicates, Connectives &amp; Binders)</h2>\n" ^
    "      <p class=\"section-desc\">Structured by Symbol Kind, Metatype/Signature, Semantic Explanation in MKTD1-system and MKTD2-system, and Direct Hyperlinks to Defining Axioms &amp; Definitions.</p>\n" ^
    "    </div>\n" ^
    "    <div class=\"table-container\">\n" ^
    "      <table class=\"section-external-table\">\n" ^
    "        <thead>\n" ^
    "          <tr>\n" ^
    "            <th>Symbol</th>\n" ^
    "            <th>Symbol Kind</th>\n" ^
    "            <th>Metatype / Signature</th>\n" ^
    "            <th>Kernel Meaning &amp; Semantics</th>\n" ^
    "            <th>Defining Axioms, Rules &amp; Definitions</th>\n" ^
    "          </tr>\n" ^
    "        </thead>\n" ^
    "        <tbody>\n" ^
    sym_rows_html ^
    "        </tbody>\n" ^
    "      </table>\n" ^
    "    </div>\n" ^
    "  </section>\n" ^
    "  <section class=\"manual-section\" id=\"types-table\">\n" ^
    "    <div class=\"section-header\">\n" ^
    "      <h2>2. Types, Conglomerates &amp; Kernel Sorts Table (Formation, Intro, Elim, Computation &amp; Uniqueness Rules)</h2>\n" ^
    "      <p class=\"section-desc\">Structured type-theoretically: each conglomerate type or syntactic sort is indexed with hyperlinks to its Formation, Introduction, Elimination, Computation (&beta;), and Uniqueness (&eta;/Extensionality) rules.</p>\n" ^
    "    </div>\n" ^
    "    <div class=\"table-container\">\n" ^
    "      <table class=\"section-external-table\">\n" ^
    "        <thead>\n" ^
    "          <tr>\n" ^
    "            <th>Type / Sort</th>\n" ^
    "            <th>Metatype / Conglomerate Meaning</th>\n" ^
    "            <th>Formation</th>\n" ^
    "            <th>Introduction (Constructors)</th>\n" ^
    "            <th>Elimination (Destructors)</th>\n" ^
    "            <th>Computation (&beta;)</th>\n" ^
    "            <th>Uniqueness (&eta; / Ext)</th>\n" ^
    "          </tr>\n" ^
    "        </thead>\n" ^
    "        <tbody>\n" ^
    type_rows_html ^
    "        </tbody>\n" ^
    "      </table>\n" ^
    "    </div>\n" ^
    "  </section>\n" ^
    "  <section class=\"manual-section\" id=\"variables-table\">\n" ^
    "    <div class=\"section-header\">\n" ^
    "      <h2>3. Variables &amp; Metavariables Table (Sorts, Free-Variable Hygiene &amp; Scoping Conventions)</h2>\n" ^
    "      <p class=\"section-desc\">Structured by Variable Category, Default Type/Metatype (e.g., Greek letters strictly have type <code>Fm = Bool.Expression</code>, never <code>Bool</code>), Hygiene Rules (<code>FV</code>, <code>NFV</code>, <code>FFI</code>), and Canonical Entries.</p>\n" ^
    "    </div>\n" ^
    "    <div class=\"table-container\">\n" ^
    "      <table class=\"section-external-table\">\n" ^
    "        <thead>\n" ^
    "          <tr>\n" ^
    "            <th>Variables</th>\n" ^
    "            <th>Variable Category</th>\n" ^
    "            <th>Metatype / Default Type</th>\n" ^
    "            <th>Scoping &amp; Free-Variable (FV / FFI) Semantics</th>\n" ^
    "            <th>Canonical Entries</th>\n" ^
    "          </tr>\n" ^
    "        </thead>\n" ^
    "        <tbody>\n" ^
    var_rows_html ^
    "        </tbody>\n" ^
    "      </table>\n" ^
    "    </div>\n" ^
    "  </section>\n"
  end;

(* Explicit Formal Definition or Natural-Language Primitive Specification for every token *)
fun symbol_formal_or_natural_def (sym: string, href: string, desc: string) : string =
  case sym of
      "\226\136\136" =>
        "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> Binary class-membership relation (\226\128\156class <code>x</code> is an element/member of class <code>Y</code>\226\128\157). Undefinable primitive at the root of the class-theoretic ontology; governed by Class Comprehension (" ^ ref_entry "RulClassComprehension" ^ " / " ^ ref_entry "AxmMetaClassComprehension" ^ "), Sethood (" ^ ref_entry "DefIsSet" ^ "), and Extensionality (" ^ ref_entry "ThmExtensionality" ^ "). Never used for typing (use <code>:</code>)."
    | "\226\136\137" =>
        "<strong>[Defined Relation] Natural-Language &amp; Formal Definition:</strong> Negated class membership relation (\226\128\156class <code>x</code> is not an element of class <code>Y</code>\226\128\157), defined as <code>(x \226\136\137 Y) \226\159\183 \194\172(x \226\136\136 Y)</code>."
    | "=" =>
        "<strong>[Primitive / Extensional] Natural-Language Definition:</strong> Identity relation (\226\128\156<code>X</code> and <code>Y</code> denote the same object\226\128\157); on classes, characterized by Left/Right \226\136\136-Soundness (" ^ ref_entry "AxmLeftInSound" ^ ", " ^ ref_entry "AxmRightInSound" ^ "), Extensionality <code>(\226\136\128(z:Class)((z\226\136\136X)\226\159\183(z\226\136\136Y)))\226\134\146(X=Y)</code> (" ^ ref_entry "ThmExtensionality" ^ "), and Intensionality (" ^ ref_entry "ThmIntensionality" ^ ")."
    | "\226\137\160" =>
        "<strong>[Defined Relation] Natural-Language &amp; Formal Definition:</strong> Negated identity relation (\226\128\156<code>X</code> and <code>Y</code> denote distinct objects\226\128\157), defined as <code>(X \226\137\160 Y) \226\159\183 \194\172(X = Y)</code>."
    | ":" =>
        "<strong>[Primitive Kernel Judgment] Natural-Language Definition:</strong> Typing / conglomerate sort annotation (\226\128\156term or variable <code>t</code> has type/conglomerate <code>A</code>\226\128\157). Each type <code>A : Type</code> is a predicate on the conglomerate of all classes; <code>Class</code> is the constant-true predicate <code>\206\187(C:Class).\226\138\164</code>."
    | "\226\138\164" =>
        "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Verum / logical truth constant (\226\128\156the unconditionally true proposition / canonical truth value in <code>Bool</code>\226\128\157), postulated as a theorem by Axiom A13 (<code>" ^ ref_entry "AxmPropVerum" ^ ": \226\138\164</code>)."
    | "\226\138\165" =>
        "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Falsum / logical absurdity (\226\128\156the unconditionally false proposition / canonical false value in <code>Bool</code>\226\128\157), characterized by Axiom A11 (<code>" ^ ref_entry "AxmPropExFalso" ^ ": \226\138\165 \226\134\146 \240\157\155\130</code>, Ex Falso Quodlibet)."
    | "\226\134\146" =>
        "<strong>[Primitive Connective] Natural-Language Definition:</strong> Material implication (\226\128\156if \240\157\155\130 then \240\157\155\131\226\128\157) and function type arrow, characterized by A01 (Weakening), A02 (Frege distribution), and Rule " ^ ref_entry "RulModusPonens" ^ " (Modus Ponens)."
    | "\226\159\183" =>
        "<strong>[Defined Connective] Formal Definition:</strong> Logical equivalence (\226\128\156\240\157\155\130 if and only if \240\157\155\131\226\128\157): <code>(\240\157\155\130 \226\159\183 \240\157\155\131) \226\137\161 ((\240\157\155\130 \226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\134\146 \240\157\155\130))</code>."
    | "\226\136\167" =>
        "<strong>[Primitive / Axiomatic Connective] Natural-Language Definition:</strong> Logical conjunction (\226\128\156both \240\157\155\130 and \240\157\155\131 hold\226\128\157), characterized by A03 (left projection), A04 (right projection), and A05 (conjunction introduction)."
    | "\226\136\168" =>
        "<strong>[Primitive / Axiomatic Connective] Natural-Language Definition:</strong> Inclusive logical disjunction (\226\128\156at least one of \240\157\155\130 or \240\157\155\131 holds\226\128\157), characterized by A06, A07 (injections), and A08 (case analysis)."
    | "\194\172" =>
        "<strong>[Axiomatic / Defined Connective] Formal &amp; Natural-Language Definition:</strong> Logical negation (\226\128\156not \240\157\155\130\226\128\157), characterized by A09 <code>(\194\172\240\157\155\130)\226\134\146(\240\157\155\130\226\134\146\226\138\165)</code>, A10, and A12 <code>\240\157\155\130\226\136\168(\194\172\240\157\155\130)</code>."
    | "\226\136\128" =>
        "<strong>[Primitive Binder &amp; Defined Bounded Macro] Definition:</strong> Universal quantifier (\226\128\156for all <code>x:A</code>, <code>\240\157\155\151(x)</code> holds\226\128\157), governed by Rules " ^ ref_entry "RulForallInstantiation" ^ " (FI) and " ^ ref_entry "RulForallAbstraction" ^ " (FA). Bounded form is a defined macro: <code>\226\136\128(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\128(x:Class),((x\226\136\136Y)\226\134\146\240\157\155\151)</code>."
    | "\226\136\131" =>
        "<strong>[Primitive Binder &amp; Defined Bounded Macro] Definition:</strong> Existential quantifier (\226\128\156there exists at least one <code>x:A</code> such that <code>\240\157\155\151(x)</code> holds\226\128\157), governed by Rules " ^ ref_entry "RulExistsInstantiation" ^ " (EI) and " ^ ref_entry "RulExistsAbstraction" ^ " (EA). Bounded form is a defined macro: <code>\226\136\131(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\131(x:Class),((x\226\136\136Y)\226\136\167\240\157\155\151)</code>."
    | "!" =>
        "<strong>[Defined Binder] Formal Definition (" ^ ref_entry "DefAtMostOneBinder" ^ "):</strong> At-most-one binder: <code>(!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 \226\136\128(v\226\130\129:A)\226\136\128(v\226\130\130:A)((\240\157\155\151[v\226\130\129/v] \226\136\167 \240\157\155\151[v\226\130\130/v]) \226\134\146 (v\226\130\129 = v\226\130\130))</code>."
    | "\226\136\131!" =>
        "<strong>[Defined Binder] Formal Definition (" ^ ref_entry "DefExistsUniqueBinder" ^ "):</strong> Unique existence binder: <code>(\226\136\131!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 ((\226\136\131(v:A)\226\159\166\240\157\155\151\226\159\167) \226\136\167 (!(v:A)\226\159\166\240\157\155\151\226\159\167))</code>."
    | "set" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefIsSet" ^ "):</strong> <code>\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))</code> \226\128\148 a class is a set iff it is an element of some class."
    | "Set" =>
        "<strong>[Defined Predicate / Restricted Domain] Formal Definition (" ^ ref_entry "DefIsSet" ^ "):</strong> Denotes sethood <code>(X set) \226\159\183 \226\136\131(Y:Class)(X \226\136\136 Y)</code>; note that variables in binders always use the default type <code>Class</code>, never <code>Set</code>."
    | "proper" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefIsProperClass" ^ "):</strong> <code>\226\136\128(K:Class)((K proper) \226\159\183 (\194\172(K set)))</code> \226\128\148 a class is a proper class iff it is not a set."
    | "\226\136\133" =>
        "<strong>[Defined Constant] Formal Definition (" ^ ref_entry "DefEmptySet" ^ "):</strong> Empty set/class: <code>\226\136\133 = {x | \226\138\165}</code> \226\128\148 the unique class containing no elements."
    | "V" =>
        "<strong>[Defined Constant] Formal Definition (" ^ ref_entry "DefUniversalClass" ^ "):</strong> Universal class of all sets: <code>\240\157\146\177 = {x | \226\138\164}</code> \226\128\148 the proper class whose elements are all sets."
    | "\226\138\134" =>
        "<strong>[Defined Relation] Formal Definition (" ^ ref_entry "DefSubclass" ^ "):</strong> Subclass inclusion: <code>\226\136\128(X:Class)\226\136\128(Y:Class)((X \226\138\134 Y) \226\159\183 (\226\136\128(z:Class)((z\226\136\136X) \226\134\146 (z\226\136\136Y))))</code>."
    | "\240\157\146\171" =>
        "<strong>[Defined / Axiomatic Operator] Formal Specification (" ^ ref_entry "AxmExponent" ^ "):</strong> Powerclass / exponent operator: <code>\240\157\146\171(X) = {y | y \226\138\134 X}</code>; by Axiom " ^ ref_entry "AxmExponent" ^ ", if <code>x</code> is a set then <code>\240\157\146\171(x)</code> is a set."
    | "Tr" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefTransitiveClass" ^ "):</strong> Transitive class predicate: <code>\226\136\128(X:Class)(Tr(X) \226\159\183 (\226\136\128(y:Class)((y\226\136\136X) \226\134\146 (y \226\138\134 X))))</code>."
    | "Ord" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefOrdinalClass" ^ "):</strong> Ordinal class predicate: <code>\226\136\128(X:Class)(Ord(X) \226\159\183 (Tr(X) \226\136\167 (\226\136\128(y:Class)((y\226\136\136X) \226\134\146 Tr(y)))))</code>."
    | "On" =>
        "<strong>[Defined Constant] Formal Definition (" ^ ref_entry "DefClassOfOrdinals" ^ "):</strong> Class of all ordinal sets: <code>On = {x | Ord(x)}</code>."
    | "\226\139\131" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefUnaryUnion" ^ "):</strong> Unary union: <code>\226\136\128(X:Class)(\226\139\131X = {z | \226\136\131(y:Class)((z\226\136\136y) \226\136\167 (y\226\136\136X))})</code>."
    | "\226\139\130" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefUnaryIntersection" ^ "):</strong> Unary intersection: <code>\226\136\128(X:Class)(\226\139\130X = {z | \226\136\128(y:Class)((y\226\136\136X) \226\134\146 (z\226\136\136y))})</code>."
    | "\226\136\170" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefBinaryUnion" ^ "):</strong> Binary union: <code>\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\170 B) = {x | (x\226\136\136A) \226\136\168 (x\226\136\136B)})</code>."
    | "\226\136\169" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefBinaryIntersection" ^ "):</strong> Binary intersection: <code>\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\169 B) = {x | (x\226\136\136A) \226\136\167 (x\226\136\136B)})</code>."
    | "Ind" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefInductiveClass" ^ "):</strong> Narrowest Peano successor-inductive class predicate: <code>\226\136\128(X:Class)(Ind(X) \226\159\183 ((\226\136\133\226\136\136X) \226\136\167 (\226\136\128(a:Class)((a\226\136\136X) \226\134\146 ((a\226\136\170{a})\226\136\136X)))))</code>."
    | "\207\137" =>
        "<strong>[Defined Constant] Formal Definition (" ^ ref_entry "DefInductiveClass" ^ "):</strong> Smallest successor-inductive ordinal and \226\138\134-minimal successor-inductive class: <code>\226\136\128(x:Class)((x\226\136\136\207\137) \226\159\183 (\226\136\128(Q:Class)(Ind(Q) \226\134\146 (x\226\136\136Q))))</code>."
    | "Dom" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefBigDomain" ^ "):</strong> Domain of a class relation: <code>Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}</code>."
    | "valOf" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefDependentConditional" ^ "):</strong> Value / fiber evaluation of a class relation at argument <code>x</code>: <code>F(x) = \226\139\131{y | (x,y) \226\136\136 F}</code>."
    | "singleton" =>
        "<strong>[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm)] Formal Definition (" ^ ref_entry "DefIsSingleton" ^ "):</strong> <code>\226\136\128(s:Class)((s singleton) \226\159\183 \226\136\131(y:Class)((y set) \226\136\167 (s = {y})))</code>."
    | "set-valued" =>
        "<strong>[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm)] Formal Definition (" ^ ref_entry "DefIsSetValued" ^ "):</strong> <code>\226\136\128(F:Class)((F set-valued) \226\159\183 \226\136\128(x:Class)((x \226\136\136 Dom(F)) \226\128\148\226\134\146 (F(x) set)))</code>."
    | "concentrated set values" =>
        "<strong>[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpConcentrated)] Formal Definition (" ^ ref_entry "DefHasConcentratedValues" ^ "):</strong> Single indivisible multi-word predicate symbol: <code>\226\136\128(F:Class)((F concentrated set values) \226\159\183 \226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) set)) \226\128\148\226\134\146 ({y | (x,y) \226\136\136 F} singleton)))</code>."
    | "concentrated" =>
        "<strong>[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpConcentrated)] Formal Definition (" ^ ref_entry "DefHasConcentratedValues" ^ "):</strong> <code>\226\136\128(F:Class)((F concentrated set values) \226\159\183 \226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) set)) \226\128\148\226\134\146 ({y | (x,y) \226\136\136 F} singleton)))</code>."
    | "flat proper values" =>
        "<strong>[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpFlat)] Formal Definition (" ^ ref_entry "DefFlatValues" ^ "):</strong> Single indivisible multi-word predicate symbol: <code>\226\136\128(F:Class)((F flat proper values) \226\159\183 \226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) proper)) \226\128\148\226\134\146 \226\136\128(y:Class)(((x,y) \226\136\136 F) \226\159\183 (y \226\136\136 F(x)))))</code>."
    | "flat" =>
        "<strong>[Defined Multi-Word Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpFlat)] Formal Definition (" ^ ref_entry "DefFlatValues" ^ "):</strong> <code>\226\136\128(F:Class)((F flat proper values) \226\159\183 \226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) proper)) \226\128\148\226\134\146 \226\136\128(y:Class)(((x,y) \226\136\136 F) \226\159\183 (y \226\136\136 F(x)))))</code>."
    | "family" =>
        "<strong>[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpFamily)] Formal Definition (" ^ ref_entry "DefFamily" ^ "):</strong> Set-and-class-valued family defined via the two multi-word predicate symbols: <code>\226\136\128(F:Class)((F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values)))</code>."
    | "Family" =>
        "<strong>[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpFamily)] Formal Definition (" ^ ref_entry "DefFamily" ^ "):</strong> Set-and-class-valued family: <code>\226\136\128(F:Class)((F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values)))</code>."
    | "class-function" =>
        "<strong>[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpClassFunc)] Formal Definition (" ^ ref_entry "DefClassFunction" ^ "):</strong> <code>\226\136\128(F:Class)((F class-function) \226\159\183 ((F family) \226\136\167 (F set-valued)))</code>."
    | "injective" =>
        "<strong>[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpInjective)] Formal Definition (" ^ ref_entry "DefInjectiveClassFunction" ^ "):</strong> <code>\226\136\128(F:Class)((F injective) \226\159\183 ((F class-function) \226\136\167 \226\136\128(x:Class)\226\136\128(y:Class)(((x \226\136\136 Dom(F)) \226\136\167 ((y \226\136\136 Dom(F)) \226\136\167 (F(x) = F(y)))) \226\128\148\226\134\146 (x = y))))</code>."
    | "function" =>
        "<strong>[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpFunc)] Formal Definition (" ^ ref_entry "DefSetFunction" ^ "):</strong> Set-sized function: <code>\226\136\128(f:Class)((f function) \226\159\183 ((f class-function) \226\136\167 (f set)))</code>."
    | "Func" =>
        "<strong>[Defined Unary Postfix Predicate Symbol / Sort (Syntactic Type: Class.Expression \226\134\146 Fm, AST Constructor: TpFunc)] Formal Definition (" ^ ref_entry "DefSetFunction" ^ "):</strong> Set-sized function: <code>\226\136\128(f:Class)((f function) \226\159\183 ((f class-function) \226\136\167 (f set)))</code>."
    | "semi-singleton" =>
        "<strong>[Defined Unary Postfix Predicate Symbol (Syntactic Type: Class.Expression \226\134\146 Fm)] Formal Definition (" ^ ref_entry "DefSemiSingleton" ^ "):</strong> At-most-one-element class: <code>\226\136\128(s:Class)((s semi-singleton) \226\159\183 \226\136\128(u:Class)\226\136\128(v:Class)(((u \226\136\136 s) \226\136\167 (v \226\136\136 s)) \226\128\148\226\134\146 (u = v)))</code>."
    | "opairK" =>
        "<strong>[Defined Binary Functional Symbol (Syntactic Type: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)] Formal Definition (" ^ ref_entry "DefKuratowskiPair" ^ "):</strong> Kuratowski set-level ordered pair: <code>\226\136\128(a:Class)\226\136\128(b:Class)(opairK(a, b) = {{a, a}, {a, b}})</code>."
    | "sss" =>
        "<strong>[Defined Relation] Formal Definition (" ^ ref_entry "DefSemiSingletonSubclass" ^ "):</strong> Semi-singleton subclass relation: <code>(s sss A) \226\159\183 ((s semi-singleton) \226\136\167 (s \226\138\134 A))</code>."
    | "\206\163" =>
        "<strong>[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "ThmSigmaModel" ^ "):</strong> Dependent sum over a family <code>B</code>: <code>(x,y) \226\136\136 \206\163(B) \226\159\183 ((x\226\136\136Dom(B)) \226\136\167 (y\226\136\136B(x)))</code>."
    | "\206\160" =>
        "<strong>[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "ThmSigmaModel" ^ "):</strong> Dependent product over a family <code>B</code>: <code>(f : \206\160(B)) \226\159\183 ((f is a family) \226\136\167 (Dom(f)=Dom(B)) \226\136\167 \226\136\128(x\226\136\136Dom(B))(f(x)\226\136\136B(x)))</code>."
    | "\206\187" =>
        "<strong>[Defined / Primitive Binder] Formal Definition (" ^ ref_entry "ThmSigmaModel" ^ "):</strong> Function / family abstraction <code>(\206\187(x:A). t(x))</code>; on classes, <code>(\206\187x. t) = {(x,s) | s sss t}</code> satisfying <code>(\206\187x. t)(x) = t</code> (" ^ ref_entry "ThmFamilyEvaluation" ^ ")."
    | "\226\170\175" =>
        "<strong>[Defined Relation] Formal Definition (" ^ ref_entry "ThmPiPredicateModel" ^ "):</strong> Cardinality injection order: <code>(A \226\170\175 B) \226\159\183 \226\136\131(f:Class)((f is injective) \226\136\167 (A\226\138\134Dom(f)) \226\136\167 (f[A]\226\138\134B))</code>."
    | "\226\137\186" =>
        "<strong>[Defined Relation] Formal Definition (" ^ ref_entry "DefCardLess" ^ "):</strong> Strict cardinality order: <code>(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)</code>."
    | "Card" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "ThmOmegaInOrdinals" ^ "):</strong> Initial-ordinal cardinal predicate: <code>Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)</code> where <code>|C| = \226\139\130{w | (w\226\136\136On) \226\136\167 (C \226\170\175 w)}</code> (" ^ ref_entry "DefCardinality" ^ ")."
    | "Hereditary" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefHereditaryClass" ^ "):</strong> Subclass-closed class: <code>Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)</code>."
    | "Powerful" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefPowerfulClass" ^ "):</strong> Power-set-closed class: <code>Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)</code>."
    | "Pairful" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefPairfulClass" ^ "):</strong> Unordered-pair-closed class: <code>Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)</code>."
    | "Tight" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefTightClass" ^ "):</strong> Image/Replacement-closed class: <code>Tight(U) \226\159\183 \226\136\128(f:Class)((f is a class-function) \226\134\146 \226\136\128(x\226\136\136U)((x\226\138\134Dom(f)) \226\134\146 (f[x]\226\136\136U)))</code>."
    | "universe" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefGrothendieckUniverse" ^ "):</strong> Grothendieck-Tarski universe: <code>(U is a universe) \226\159\183 (Tr(U) \226\136\167 Hereditary(U) \226\136\167 Powerful(U) \226\136\167 Pairful(U) \226\136\167 Tight(U))</code>."
    | "mark" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> Dunaev class-list index tagging operator: <code>mark(A,n) = ({{0,n}} \226\136\170 {({{{a}},n}:Class) | a\226\136\136A})</code>, enabling lists and ordered pairs of arbitrary proper classes."
    | "pr1" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefDunaevOrderedPair" ^ "):</strong> First projection of a Dunaev class-pair: <code>pr1(L) = {a | ({{{a}},1} \226\136\136 L)}</code>, satisfying <code>pr1((A,B)) = A</code> for all classes <code>A,B:Class</code>."
    | "pr2" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "ThmDunaevFirstProjection" ^ "):</strong> Second projection of a Dunaev class-pair: <code>pr2(L) = {b | ({{{b}},2} \226\136\136 L)}</code>, satisfying <code>pr2((A,B)) = B</code> for all classes <code>A,B:Class</code>."
    | "Restrict" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefDomainRestriction" ^ "):</strong> Domain restriction of a class relation or function <code>F</code> to class <code>A</code>: <code>Restrict(F, A) = {z : Class | (z \226\136\136 F) \226\136\167 (pr1(z) \226\136\136 A)}</code>."
    | "TransfiniteApprox" =>
        "<strong>[Defined Predicate] Formal Definition (" ^ ref_entry "DefTransfiniteApproximation" ^ "):</strong> Transfinite recursion approximation predicate on ordinal domains: <code>TransfiniteApprox(G, g) \226\159\183 ((g function) \226\136\167 (Dom(g) \226\136\136 On) \226\136\167 \226\136\128(B:Class)\226\136\128(X:Class)(((B \226\136\136 Dom(g)) \226\136\167 (X = Restrict(g, B))) \226\134\146 (g(B) = G(X))))</code>."
    | "TransfiniteRec" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefTransfiniteRecursionGraph" ^ "):</strong> Canonical transfinite recursion class-function graph on <code>On</code>: <code>TransfiniteRec(G) = \226\139\131{g : Class | TransfiniteApprox(G, g)}</code>."
    | "VonNeumannStepG" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefVonNeumannStepGenerator" ^ "):</strong> Von Neumann cumulative hierarchy transfinite step generator: <code>VonNeumannStepG(f) = \226\139\131{Y : Class | \226\136\131(B:Class)((B \226\136\136 Dom(f)) \226\136\167 (Y = \240\157\146\171(f(B))))}</code>."
    | "IF" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefClassConditional" ^ "):</strong> Class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}</code> where <code>\194\172(Enc(\226\166\131v\226\166\132) \226\136\136 FV(\240\157\155\153:Fm))</code>."
    | "THEN" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefClassConditional" ^ "):</strong> Then-branch delimiter of class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167</code>."
    | "ELSE" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefClassConditional" ^ "):</strong> Else-branch delimiter of class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167</code>."
    | "FI" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefClassConditional" ^ "):</strong> Closing delimiter of class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167</code>."
    | "simple_if" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefSimpleConditional" ^ "):</strong> Polymorphic non-dependent conditional over <code>T\226\130\145:Type</code>: <code>simple_if(T\226\130\145,\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 simple_if(T\226\130\145,\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code>."
    | "if_dep" =>
        "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefDependentConditional" ^ "):</strong> Dependent conditional over type family <code>T\226\130\145:Bool\226\134\146Type</code>: <code>(" ^ sIfDep ^ "(b,t\226\130\129,t\226\130\130):\226\159\166T\226\130\145(b)\226\159\167) \226\136\167 (" ^ sIfDep ^ "(\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129) \226\136\167 (" ^ sIfDep ^ "(\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130)</code>."
    | "\226\128\185" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left syntactic quotation bracket <code>\226\128\185e\226\128\186</code> reifying an object-language formula or term <code>e:A</code> into its syntactic AST representation of sort <code>A.Expression</code> (e.g., <code>Fm = Bool.Expression</code>)."
    | "\226\128\186" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right syntactic quotation bracket <code>\226\128\185e\226\128\186</code> closing a quoted syntactic expression of sort <code>A.Expression</code>."
    | "\226\159\168" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left angle bracket: syntactic <em>quotation</em> <code>\226\159\168\207\134\226\159\169</code> (LaTeX <code>\\langle\\varphi\\rangle</code>; Unicode form <code>\226\128\185\207\134\226\128\186</code>, NOTATION.txt), constructor <code>HQuote : A \226\134\146 A.Expression</code>. With a comma, <code>\226\159\168a, b\226\159\169</code> is an ordered or dependent pair. Angle brackets are never antiquotation brackets; antiquotation is <code>\226\159\166u\226\159\167</code>."
    | "\226\159\169" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right angle bracket closing a quotation <code>\226\159\168\207\134\226\159\169</code> or a pair <code>\226\159\168a, b\226\159\169</code> (see the left bracket)."
    | "\226\159\166" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left antiquotation bracket <code>\226\159\166u\226\159\167</code> (constructor <code>EAnti</code>, NOTATION.txt): takes <code>u : A.Expression</code> one metalevel down to <code>A</code> by splicing it into the surrounding quotation. Evaluation is the separate constructor <code>EEval</code>, written <code>eval(u)</code>. Dual of quotation <code>\226\128\185 \226\128\186</code> / <code>\226\159\168 \226\159\169</code>."
    | "\226\159\167" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right antiquotation bracket closing <code>\226\159\166u\226\159\167</code>."
    | "\226\166\131" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left binder-variable splice bracket <code>\226\166\131v\226\166\132</code> injecting a metavariable <code>v:Variable</code> into a binding site or bound occurrence."
    | "\226\166\132" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right binder-variable splice bracket <code>\226\166\131v\226\166\132</code>."
    | "\226\166\135" =>
        "<strong>[Primitive Metalevel Delimiter] Natural-Language Definition:</strong> Left metalevel substitution / grouping delimiter <code>\226\166\135...\226\166\136</code>."
    | "\226\166\136" =>
        "<strong>[Primitive Metalevel Delimiter] Natural-Language Definition:</strong> Right metalevel substitution / grouping delimiter <code>\226\166\135...\226\166\136</code>."
    | "Enc" =>
        "<strong>[Primitive Metatheoretic Operator] Natural-Language Definition:</strong> Injective G\195\182del-Dunaev encoding mapping syntactic expressions <code>u:A.Expression</code> into MKTD1 classes <code>Enc(u):Class</code>."
    | "Dec" =>
        "<strong>[Primitive Metatheoretic Operator] Natural-Language Definition:</strong> Partial inverse decoding operator mapping class codes back into typed syntactic expressions <code>A.Expression</code>."
    | "Emb" =>
        "<strong>[Primitive Metatheoretic Operator] Natural-Language Definition:</strong> Structure-preserving syntactic/semantic embedding of a lower-level sort or subtheory into a richer sort or theory."
    | "\226\134\170" =>
        "<strong>[Primitive Metatheoretic Operator] Natural-Language Definition:</strong> Syntactic/semantic theory embedding arrow (<code>Emb</code>)."
    | "\206\188_A" =>
        "<strong>[Primitive Semantic Valuation] Natural-Language Definition:</strong> Explicit Tarski-Dunaev valuation / interpretation mapping a syntactic expression of sort <code>A.Expression</code> to its semantic denotation in <code>A</code>."
    | "mu_A" =>
        "<strong>[Primitive Semantic Valuation] Natural-Language Definition:</strong> Explicit Tarski-Dunaev valuation / interpretation mapping a syntactic expression of sort <code>A.Expression</code> to its semantic denotation in <code>A</code>."
    | "\206\188_Variable" =>
        "<strong>[Primitive Semantic Valuation] Natural-Language Definition:</strong> Explicit valuation for the syntactic <code>Variable</code> sort."
    | "\206\188_Nat" =>
        "<strong>[Primitive Semantic Valuation] Natural-Language Definition:</strong> Explicit valuation for the <code>Nat</code> sort."
    | "eval" =>
        "<strong>[Primitive Semantic Valuation] Natural-Language Definition:</strong> Type-expression and formula evaluation mapping <code>A:Type.Expression</code> to <code>eval(A):Type</code> and <code>\240\157\155\151:Fm</code> to <code>\226\159\166\240\157\155\151\226\159\167:Bool</code>."
    | "FV" =>
        "<strong>[Primitive Syntactic Hygiene Operator] Natural-Language Definition:</strong> Type-qualified operator (<code>Fm.FV</code>, <code>Ctx.FV</code>, <code>ClassTerm.FV</code>) returning the class of encoded free variables occurring unbound in a syntactic expression (note: the 2-argument predicate <code>Fm.IFV(x,\240\157\155\153)</code> is preferred over <code>x \226\136\136 Fm.FV(\240\157\155\153)</code>)."
    | "IFV" =>
        "<strong>[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:</strong> Type-qualified 2-argument predicate (<code>Fm.IFV(x,\240\157\155\153)</code>, <code>Ctx.IFV(v,\206\147)</code>, <code>ClassTerm.IFV(x,k)</code>) asserting that a variable occurs free in a formula, context, or class term."
    | "FFI" =>
        "<strong>[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:</strong> Type-qualified 3-argument predicate <code>Fm.FFI((t:X.Expression),x,\240\157\155\151)</code> (\226\128\156Free For Instantiation\226\128\157) holding iff no free variable of term expression <code>t</code> becomes bound when substituted for free occurrences of variable <code>x</code> in formula <code>\240\157\155\151</code>."
    | "NFV" =>
        "<strong>[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:</strong> <code>NFV(X,x,(\240\157\155\131:Fm))</code> asserts that variable <code>x</code> of sort <code>X</code> does not occur free in syntactic formula <code>\240\157\155\131:Fm</code>."
    | "Fresh" =>
        "<strong>[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:</strong> Variable freshness predicate asserting that a variable does not occur in a given syntactic expression or context."
    | "\226\138\162" =>
        "<strong>[Primitive Metatheoretic Judgment] Natural-Language Definition:</strong> Formal derivability turnstile <code>(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)</code> asserting that syntactic formula <code>\240\157\155\151:Fm</code> is formally derivable in theory <code>\240\157\152\158:Theory</code> from hypothesis context <code>\206\147:Ctx</code>."
    | "Class" =>
        "<strong>[Primitive Default Type / Conglomerate] Natural-Language Definition:</strong> The default object type of all classes (both sets and proper classes); in conglomerate semantics, the constant-true predicate <code>\206\187(C:Class).\226\138\164</code>."
    | "Bool" =>
        "<strong>[Primitive Semantic Type] Natural-Language Definition:</strong> The 2-element semantic truth-value conglomerate inhabited by truth values (<code>\226\138\164/true</code>, <code>\226\138\165/false</code>) and eliminated by <code>simple_if</code> (" ^ ref_entry "DefSimpleConditional" ^ ") and <code>" ^ sIfDep ^ "</code> (" ^ ref_entry "DefDependentConditional" ^ ")."
    | "Fm" =>
        "<strong>[Primitive Syntactic Sort] Formal &amp; Natural-Language Definition:</strong> <code>Fm \226\137\161 Bool.Expression</code> \226\128\148 the syntactic sort of object-language formula ASTs, inhabited by Greek formula variables (<code>\240\157\155\130,\240\157\155\131,\240\157\155\132,\240\157\155\151,\240\157\155\153,\240\157\155\152:Fm</code>) and quoted formulas <code>\226\128\185...\226\128\186</code>."
    | "Prop" =>
        "<strong>[Primitive Curry-Howard Universe] Natural-Language Definition:</strong> In MKTD2-system, the universe of propositions-as-types where each formula <code>A:Prop</code> is the type of its proof terms <code>p:A</code>."
    | "Type" =>
        "<strong>[Primitive Metasort] Natural-Language Definition:</strong> The universe of types / conglomerates (predicates on the conglomerate of all classes)."
    | _ =>
        if sym = sIfDep then
          "<strong>[Defined Operator] Formal Definition (" ^ ref_entry "DefDependentConditional" ^ "):</strong> Dependent conditional over type family <code>T\226\130\145:Bool\226\134\146Type</code>: <code>(" ^ sIfDep ^ "(b,t\226\130\129,t\226\130\130):\226\159\166T\226\130\145(b)\226\159\167) \226\136\167 (" ^ sIfDep ^ "(\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129) \226\136\167 (" ^ sIfDep ^ "(\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130)</code>."
        else if String.isSubstring "symbols/variables.html" href orelse String.isSubstring "symbols/formula-metavariables.html" href orelse String.isSubstring "symbols/variable-sort.html" href then
          "<strong>[Typed Variable / Metavariable] Natural-Language Definition:</strong> " ^ html_escape desc ^ " &mdash; bound or free schematic variable governed by capture-avoiding substitution (<code>FFI</code>) and free-variable hygiene (<code>FV</code>); see <a href=\"" ^ href ^ "\" class=\"sym-link\"><code>" ^ html_escape href ^ "</code></a>."
        else if String.isSubstring "symbols/" href then
          "<strong>[Primitive / Structural Kernel Symbol] Natural-Language Definition:</strong> " ^ html_escape desc ^ " &mdash; see linked <a href=\"" ^ href ^ "\" class=\"sym-link\">Symbol Page</a> for full typing rules and formal semantics."
        else
          "<strong>[Defined / Axiomatic Kernel Symbol] Formal Specification:</strong> " ^ html_escape desc ^ " &mdash; formally specified at <a href=\"manual.html" ^ href ^ "\" class=\"sym-link\"><code>manual.html" ^ href ^ "</code></a>."
;
