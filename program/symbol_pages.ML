(* ========================================================================= *)
(* symbol_pages.ML                                                           *)
(* Dedicated Personal Symbol Reference Pages (generated/symbols/*.html)      *)
(* Explains how each quotation/antiquotation, encoding/decoding, embedding,  *)
(* interpretation, type/sort, binder, conditional, and delimiter symbol      *)
(* should be understood in MKTD1-system (MKTD1-theory) and MKTD2-system (MKTD2-theory). *)
(* Uses shared HTML/text escaping and file I/O helpers from html_common.ML.  *)
(* ========================================================================= *)

use "html_common.ML";
open HtmlCommon;

val personal_symbol_pages : (string * string * string * string * string * string * string * string * string * (string * string) list) list = [
  ("quotation.html",
   "\226\128\185 ... \226\128\186",
   "\\lsaquo \\dots \\rsaquo",
   "Explicit Syntactic Quotation Brackets (Syntax Coding: A.Expression \226\134\146 Class)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "A.Expression \226\134\146 Class (or Fm \226\134\146 Class)",
   "Encodes an already formed finite syntactic formula or expression <code>e : A.Expression</code> into its canonical hereditary set code <code>Enc_A(e) \226\136\136 Code_A \226\138\134 V</code> inside <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong> (does not reify arbitrary unnameable semantic classes into syntax).",
   "<p>In the <strong>Morse-Kelley + Tarski + Dunaev</strong> foundational framework &mdash; <strong>MKTD1-system (MKTD1-theory, MKTD1-framework)</strong> and <strong>MKTD2-system (MKTD2-theory, MKTD2-framework)</strong> &mdash; <code>\226\128\185\240\157\155\130\226\128\186</code> denotes <strong>explicit syntactic quotation</strong> (Corner / Guillemet Quotation). Rather than confusing a formula <code>\240\157\155\130 : Fm</code> (or expression <code>e : A.Expression</code>) with its semantic denotation or its code inside the universe of classes, quotation explicitly maps finite syntax into the valid-code carrier <code>Code_A \226\138\134 V</code>:</p>" ^
   "<ul>" ^
   "<li><strong>Acts on Existing Syntax (Not Arbitrary Semantic Reification)</strong>: Quotation consumes an already represented finite syntactic expression <code>e : A.Expression</code> and produces its set code <code>Enc_A(e) : Class</code>. By the cardinal/diagonal obstruction in <code>130_classes_as_types.tex</code>, countable finite syntax cannot name every semantic class (e.g. every function <code>N \226\134\146 {0,1}</code>), nor is semantic valuation injective on syntax (<code>Enc(\226\128\1850+0\226\128\186) \226\137\160 Enc(\226\128\1850\226\128\186)</code> despite equal denotation).</li>" ^
   "<li><strong>Compositional Quasi-Quotation</strong>: Inside a quoted expression <code>\226\128\185 ... \226\128\186</code>, logical connectives and binders are quoted as AST constructors unless spliced at the syntactic level via angle-bracket antiquotation <code>\226\159\168 ... \226\159\169</code>.</li>" ^
   "<li><strong>Role in Reflection &amp; Incompleteness</strong>: Used throughout Section " ^ ref_entry "AxmSoundnessOfFullTheory" ^ "&ndash;" ^ ref_entry "ThmDunaevSecondProjection" ^ ", Section 4 (Metalogical Laws), and Section 5 (L\195\182b's Theorem " ^ ref_entry "ThmLoeb" ^ " and G\195\182del's Second Incompleteness Theorem " ^ ref_entry "ThmSecondIncompleteness" ^ ") to state provability <code>\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130\226\128\186</code> cleanly.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130\226\128\186) \226\136\167 (\240\157\146\175 \226\138\162 \226\128\185\240\157\155\131\226\128\186) \226\135\146 (\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130 \226\136\167 \240\157\155\131\226\128\186)",
   [rel_entry "DefMetaConecessitation",
    rel_entry "ThmLoeb",
    rel_entry "ThmSecondIncompleteness",
    ("antiquotation.html", "Explicit Antiquotation \226\159\168 ... \226\159\169"),
    ("enc.html", "Syntactic Encoding Enc")]),

  ("antiquotation.html",
   "\226\159\168 ... \226\159\169",
   "\\langle \\dots \\rangle",
   "Explicit Syntactic Antiquotation / Splicing Brackets &amp; Tuple Delimiters",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "A.Expression \226\134\146 A.Expression (inside \226\128\185...\226\128\186; or Class \226\134\146 A.Expression via Dec_A) | Pair Constructor",
   "Splices a meta-level syntactic expression <code>u : A.Expression</code> (such as <code>Dec_A(c)</code> for a valid code <code>c \226\136\136 Code_A</code>) into a quoted syntactic template <code>\226\128\185 ... \226\128\186</code>; kept distinct from semantic valuation <code>\226\159\166e\226\159\167_\207\129 = Val_\207\129(e)</code>.",
   "<p>In <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong>, the angle brackets <code>\226\159\168 ... \226\159\169</code> serve two documented syntactic roles and must not be conflated with semantic valuation <code>\226\159\166e\226\159\167_\207\129 = Val_\207\129(e)</code>:</p>" ^
   "<ol>" ^
   "<li><strong>Explicit Syntactic Antiquotation (Splicing) inside <code>\226\128\185 ... \226\128\186</code></strong>: When writing a quoted formula <code>\226\128\185 \226\136\128x:Class. \226\159\168Dec_Fm(c)\226\159\169 \226\128\186</code>, the sub-expression inside <code>\226\159\168 ... \226\159\169</code> is evaluated at the meta-level to an AST in <code>A.Expression</code> and spliced into the surrounding syntax tree. For any valid code <code>c \226\136\136 Code_A</code>, <code>\226\128\185 \226\159\168Dec_A(c)\226\159\169 \226\128\186 = Enc_A(Dec_A(c)) = c</code>. (By contrast, semantic valuation in a model under assignment <code>\207\129</code> is written with double white square brackets <code>\226\159\166e\226\159\167_\207\129 = Val_\207\129(e)</code>; see <a href=\"binder-brackets.html\"><code>symbols/binder-brackets.html</code></a>.)</li>" ^
   "<li><strong>Ordered Tuple / Pair Construction</strong>: Outside quotation contexts, <code>\226\159\168a, b\226\159\169</code> or <code>(x, y)</code> denotes ordered pairing (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " / dependent pair in Entry " ^ ref_entry "DefSigmaModel" ^ ").</li>" ^
   "</ol>",
   "\226\128\185(\240\157\146\175 \226\138\162 \226\159\168Enc(\240\157\155\130)\226\159\169) \226\135\146 \240\157\155\130\226\128\186",
   [("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    ("binder-brackets.html", "Semantic Valuation &amp; Scope Brackets \226\159\166 ... \226\159\167"),
    ("enc.html", "Syntactic Encoding Enc"),
    ("dec.html", "Syntactic Decoding Dec"),
    rel_entry "DefDunaevOrderedPair"]),

  ("binder-brackets.html",
   "\226\159\166 ... \226\159\167",
   "\\llbracket \\dots \\rrbracket",
   "White Square Brackets (Binder Scope, Explicit Substitution &amp; Semantic Valuation Val_\207\129)",
   "Binders, Scopes &amp; Substitution",
   "Binder Scope / Explicit Substitution / Semantic Valuation (A.Expression \226\134\146 A)",
   "Delimits bound variable scopes in class comprehension and binders (<code>\226\159\166x:Class | \240\157\155\130(x)\226\159\167</code>), explicit substitution <code>\240\157\155\130\226\159\166x \226\134\164 t\226\159\167</code>, and semantic valuation <code>\226\159\166e\226\159\167_\207\129 = Val_\207\129(e)</code> under assignment <code>\207\129</code>.",
   "<p>The double white square brackets <code>\226\159\166 ... \226\159\167</code> (Unicode U+27E6 / U+27E7) are used in the Obelisk Proof Assistant for two well-typed purposes:</p>" ^
   "<ul>" ^
   "<li><strong>Binder &amp; Comprehension Scopes</strong>: Delimiting the body of universal/existential quantifiers, class comprehensions, and operator bindings so nested parentheses inside terms never collide with binder boundaries.</li>" ^
   "<li><strong>Semantic Valuation (<code>\226\159\166e\226\159\167_\207\129 = Val_\207\129(e)</code>)</strong>: Evaluating a syntactic expression <code>e : Class.Expression</code> (or formula <code>\240\157\155\130 : Truth.Expression</code>) to its semantic denotation in <code>Class</code> (or <code>Bool</code>) under a variable assignment <code>\207\129 : Variable \226\134\146 Class</code> (distinct from syntactic splicing <code>\226\159\168 ... \226\159\169</code> inside quotation).</li>" ^
   "</ul>",
   "\226\159\166x:Class | \240\157\155\130(x)\226\159\167",
   [("metalevel-brackets.html", "Metalevel Braces \226\166\131 ... \226\166\132 and \226\159\170 ... \226\159\171"),
    ("mu-interpretation.html", "Expression Translation \206\188_A &amp; Valuation \206\188_\207\129"),
    rel_entry "RulClassComprehension",
    rel_entry "AxmMetaClassComprehension"]),

  ("metalevel-brackets.html",
   "\226\166\131 ... \226\166\132  /  \226\159\170 ... \226\159\171",
   "\\{\\!| \\dots |\\!\\} \\; / \\; \\llangle \\dots \\rrangle",
   "Metalevel Comprehension Braces &amp; Double Angle Brackets",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "Meta-Comprehension / Metatheoretic Structural Delimiters",
   "Distinguishes metatheoretic set/class comprehension and AST packaging (<code>\226\166\131 ... \226\166\132</code> and <code>\226\159\170 ... \226\159\171</code>) from object-level braces <code>{ ... }</code> and single angle brackets <code>\226\159\168 ... \226\159\169</code>.",
   "<p>In <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong>, object-level class comprehension uses <code>{x:Class | \240\157\155\130(x)}</code> (or the canonical binder <code>(\206\186(x:Class). \240\157\155\130(x))</code>). When reasoning in the metatheory about syntactic environments, AST node tuples, or conglomerate-level collections, we use:</p>" ^
   "<ul>" ^
   "<li><strong>White Curly Brackets <code>\226\166\131 ... \226\166\132</code> (U+2983 / U+2984)</strong>: Meta-level collection or comprehension over syntactic objects/classes.</li>" ^
   "<li><strong>Double Angle Brackets <code>\226\159\170 ... \226\159\171</code> (U+27EA / U+27EB)</strong>: Meta-level AST node packaging, telescope grouping, and deep quotation contexts.</li>" ^
   "</ul>",
   "\226\166\131 x:Class | \240\157\155\130(x) \226\166\132",
   [("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    ("binder-brackets.html", "White Square Brackets \226\159\166 ... \226\159\167"),
    ("parentheses.html", "Grouping Parentheses ( )")]),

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
   "<li><strong>Syntax Round-Trip Identity with <code>Dec_A</code></strong>: For every well-formed syntactic object <code>e : A.Expression</code>, <code>Dec_A(Enc_A(e)) = e</code>; conversely, for every class <code>c : Class</code>, <code>Enc_A(Dec_A(c)) = c</code> holds on the valid-code domain <code>c \226\136\136 Code_A</code> (see Entries " ^ ref_entry "DefMetaInstantiation" ^ "&ndash;" ^ ref_entry "DefMetaGeneralisation" ^ ").</li>" ^
   "<li><strong>Connection to Quotation</strong>: For a static formula <code>\240\157\155\130 : Fm</code>, its quotation <code>\226\128\185\240\157\155\130\226\128\186</code> evaluates to <code>Enc(\240\157\155\130)</code>; superscript <code>\240\157\155\130\225\182\156\225\181\146\225\181\136\225\181\137</code> is shorthand for <code>Enc(\240\157\155\130)</code>.</li>" ^
   "</ul>",
   "\226\136\128(e:A.Expression). (Dec_A(Enc_A(e)) = e)",
   [("dec.html", "Syntactic Decoding Operator Dec"),
    ("code.html", "G\195\182del Code Superscript \225\182\156\225\181\146\225\181\136\225\181\137"),
    ("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    rel_entry "AxmMetaClassComprehension",
    rel_entry "DefMetaGeneralisation"]),

  ("dec.html",
   "Dec",
   "\\mathsf{Dec}",
   "Syntactic Decoding / Reflection Operator (Class \226\134\146 A.Expression on Valid Codes Code_A)",
   "Encoding, Decoding &amp; Reflection",
   "Class \226\134\146 A.Expression  (or Class \226\134\146 Fm)",
   "Decodes a class-level syntactic code <code>c \226\136\136 Code_A \226\138\134 V</code> back into the corresponding syntactic expression or formula in <code>A.Expression</code>.",
   "<p><strong>How to Understand <code>Dec</code> (<code>Dec_A</code>):</strong></p>" ^
   "<p><code>Dec_A : Class \226\134\146 A.Expression</code> is the left-inverse of <code>Enc_A</code>. Given a class <code>c \226\136\136 Code_A</code> that encodes a syntactic expression or formula of sort <code>A</code>, <code>Dec_A(c)</code> recovers the syntactic AST object so that it can participate in meta-rules (such as Entry " ^ ref_entry "DefMetaInstantiation" ^ " Class Comprehension Schema and Entry " ^ ref_entry "DefMetaGeneralisation" ^ " Generalisation) or be translated and evaluated via <code>Eval_(A,\207\129)(c) = Val_\207\129(\206\188_A(Dec_A(c)))</code>:</p>" ^
   "<ul>" ^
   "<li><strong>Syntax Round-Trip Law</strong>: <code>Dec_A(Enc_A(e)) = e</code> for every syntactic object <code>e : A.Expression</code>, and <code>c \226\136\136 Code_A \226\135\146 Enc_A(Dec_A(c)) = c</code> (with a fixed fallback default expression for <code>c \226\136\137 Code_A</code>).</li>" ^
   "<li><strong>Semantic Bridge</strong>: Combining <code>Dec_A</code> with type-indexed expression translation <code>\206\188_A : A.Expression \226\134\146 Class.Expression</code> and semantic valuation <code>Val_\207\129 : Class.Expression \226\134\146 Class</code> yields <code>Eval_(A,\207\129)(c) = Val_\207\129(\206\188_A(Dec_A(c)))</code>.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 (\226\159\166\240\157\146\158\226\159\167 \226\138\166 Dec(Enc(\240\157\155\130)))) \226\135\146 (\240\157\146\175 \226\138\162 (\226\159\166\240\157\146\158\226\159\167 \226\138\166 (\226\136\128x:Class. \240\157\155\130)))",
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("mu-interpretation.html", "Expression Translation \206\188_A &amp; Valuation \206\188_\207\129"),
    rel_entry "AxmMetaClassComprehension",
    rel_entry "DefMetaGeneralisation"]),

  ("code.html",
   "\225\182\156\225\181\146\225\181\136\225\181\137",
   "{}^{\\mathsf{code}}",
   "G\195\182del / Syntactic Code Superscript Operator",
   "Encoding, Decoding &amp; Reflection",
   "Fm \226\134\146 Class  (Postfix Superscript for Enc)",
   "Postfix notation <code>\240\157\155\130\225\182\156\225\181\146\225\181\136\225\181\137</code> for the canonical syntactic encoding <code>Enc(\240\157\155\130)</code> of a formula or statement.",
   "<p>The superscript modifier <code>\225\182\156\225\181\146\225\181\136\225\181\137</code> (rendered in LaTeX as <code>{}^{\\mathsf{code}}</code>) is a concise postfix notation for <code>Enc(...)</code> used in metatheoretic deduction rules (Entries " ^ ref_entry "AxmSoundnessOfFullTheory" ^ "&ndash;" ^ ref_entry "AxmBaseSubtheoryOfFull" ^ "):</p>" ^
   "<ul>" ^
   "<li>For any formula or sequent statement <code>S</code>, <code>S\225\182\156\225\181\146\225\181\136\225\181\137 \226\137\161 Enc(S) : Class</code>.</li>" ^
   "<li>Allows object-level provability predicates and theory membership to apply directly to encoded statements while keeping formulas visually compact.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)\225\182\156\225\181\146\225\181\136\225\181\137)",
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    rel_entry "AxmSoundnessOfFullTheory",
    rel_entry "AxmBaseSubtheoryOfFull"]),

  ("emb.html",
   "Emb  /  \226\134\170",
   "\\mathsf{Emb} \\; / \\; \\hookrightarrow",
   "Canonical Embedding Operator (Deep-to-Shallow / Subsort / Universe Embedding)",
   "Embedding &amp; Interpretation",
   "Class \226\134\146 Expression  |  Sub-Universe \226\134\170 Ambient Class",
   "Canonically embeds a named or parameterized class into the syntactic expression layer or embeds a sub-conglomerate into a larger domain.",
   "<p><strong>How to Understand Embedding (<code>Emb</code> / <code>\226\134\170</code>) in MKTD1-system (MKTD1-theory) &amp; MKTD2-system (MKTD2-theory):</strong></p>" ^
   "<p>Whereas <code>Enc : A.Expression \226\134\146 Class</code> maps a syntactic expression to its set code, <strong>Embedding</strong> <code>Emb</code> (written symbolically with the hook arrow <code>\226\134\170</code>) injects a lower-level syntactic sort or named parameter into a target expression sort:</p>" ^
   "<ul>" ^
   "<li><strong>Semantic Evaluation Law</strong>: Evaluating an embedded constant/parameter expression under any assignment <code>\207\129</code> returns the corresponding semantic object: <code>Val_\207\129(Emb(X)) = X</code>.</li>" ^
   "<li><strong>Substitution into Quoted Formulas</strong>: Allows parameterizing quoted formulas by represented expressions via <code>\226\128\185 \240\157\155\130(\226\159\168Emb(X)\226\159\169) \226\128\186</code>.</li>" ^
   "<li><strong>MKTD1-system and MKTD2-system Bridge</strong>: Also denotes the structure-preserving embedding of MKTD1-system (MKTD1-theory) derivations into MKTD2-system (MKTD2-theory) Formulas-as-Types proof terms.</li>" ^
   "</ul>",
   "\226\136\128(X:Class). (Val_\207\129(Emb(X)) = X)",
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("mu-interpretation.html", "Expression Translation \206\188_A &amp; Valuation \206\188_\207\129"),
    ("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186")]),

  ("mu-interpretation.html",
   "\206\188_A  /  \206\188_\207\129",
   "\\mu_{A} \\; / \\; \\mu^{\\mathrm{val}}_{\\rho}",
   "Type-Indexed Expression Translation (\206\188_A) &amp; Assignment-Indexed Valuation (\206\188_\207\129)",
   "Embedding &amp; Interpretation",
   "\206\188_A : A.Expression \226\134\146 Class.Expression  |  \206\188_\207\129 : A.Expression \226\134\146 Class",
   "Distinguishes the type-indexed syntactic translation <code>\206\188_A : A.Expression \226\134\146 Class.Expression</code> (Entry <code>DefMetaGeneralisation</code> 4.02 &amp; <code>130_classes_as_types.tex</code>) from the assignment-indexed semantic valuation shorthand <code>\206\188_\207\129(e) = Val_\207\129(\206\188_A(e)) : Class</code>.",
   "<p><strong>Reconciling the Two Signatures of <code>\206\188</code> in Obelisk:</strong></p>" ^
   "<p>Across the book (<code>130_classes_as_types.tex</code>) and the catalog (Entries " ^ ref_entry "AxmMetaClassComprehension" ^ " and " ^ ref_entry "DefMetaGeneralisation" ^ "), the symbol <code>\206\188</code> is used in two distinct, compatible ways depending on whether the subscript is a <strong>type/conglomerate</strong> <code>A : Type</code> or a <strong>variable assignment</strong> <code>\207\129 : Variable \226\134\146 Class</code>:</p>" ^
   "<ul>" ^
   "<li><strong>1. Type-Indexed Expression Translation (<code>\206\188_A : A.Expression \226\134\146 Class.Expression</code>)</strong>: In <code>130_classes_as_types.tex</code> and Entry " ^ ref_entry "DefMetaGeneralisation" ^ " (<code>4.02</code>, where <code>\206\188_Variable : Variable.Expression \226\134\146 Class.Expression</code>), <code>\206\188_A</code> is a syntactic translation mapping expressions of sort <code>A</code> into class expressions.</li>" ^
   "<li><strong>2. Assignment-Indexed Semantic Valuation (<code>\206\188_\207\129 : A.Expression \226\134\146 Class</code>, often written <code>\206\188_A</code> when <code>A = \207\129</code> is an assignment)</strong>: Composing <code>\206\188_A</code> with Tarski semantic valuation <code>Val_\207\129 : Class.Expression \226\134\146 Class</code> yields the semantic denotation <code>\206\188^val_\207\129(e) = Val_\207\129(\206\188_A(e)) : Class</code> (so that in Entry " ^ ref_entry "AxmMetaClassComprehension" ^ ", <code>x \226\136\136 \206\188_\207\129(Dec_A(e)) \226\135\148 ((x set) \226\136\167 \240\157\155\130(x))</code> under hygiene condition <code>NFV(e, x)</code>).</li>" ^
   "</ul>",
   "\226\136\128x:Class. ((x \226\136\136 Val_\207\129(\206\188_A(Dec_A(e)))) \226\135\148 ((x set) \226\136\167 \240\157\155\130(x)))",
   [("eval.html", "Composite Code Evaluator Eval_(A,\207\129) / eval"),
    ("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("hygiene-ffi-fv.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    rel_entry "AxmMetaClassComprehension",
    rel_entry "DefMetaGeneralisation"]),

  ("eval.html",
   "eval  /  Eval_(A,\207\129)",
   "\\mathsf{eval} \\; / \\; \\mathsf{Eval}_{(A,\\rho)}",
   "Composite Code Evaluation Operator (Eval_(A,\207\129)(c) = Val_\207\129(\206\188_A(Dec_A(c))))",
   "Embedding &amp; Interpretation",
   "Class \226\134\146 Class  (or Class \226\134\146 Bool for Fm codes)",
   "Composes syntactic decoding <code>Dec_A : Class \226\134\146 A.Expression</code>, type-indexed expression translation <code>\206\188_A : A.Expression \226\134\146 Class.Expression</code>, and semantic valuation <code>Val_\207\129 : Class.Expression \226\134\146 Class</code>.",
   "<p><strong>How to Understand <code>eval</code> / <code>Eval_(A,\207\129)</code>:</strong></p>" ^
   "<p>With the type-indexed translation <code>\206\188_A</code> and assignment-indexed valuation <code>Val_\207\129</code> kept explicitly distinct, the semantic evaluation of a class code <code>c \226\136\136 Code_A \226\138\134 V</code> is the three-stage composite:</p>" ^
   "<p><code>Eval_(A,\207\129)(c) = Val_\207\129(\206\188_A(Dec_A(c))) = \206\188^val_\207\129(Dec_A(c))</code></p>" ^
   "<ul>" ^
   "<li><strong>Well-Typed Round-Trip on Coded Expressions</strong>: For any syntactic expression <code>e : A.Expression</code>, <code>Eval_(A,\207\129)(Enc_A(e)) = Val_\207\129(\206\188_A(e)) = \206\188^val_\207\129(e)</code> because <code>Dec_A(Enc_A(e)) = e</code>.</li>" ^
   "<li><strong>Stratification via Tarski Universes</strong>: By Tarski's Undefinability of Truth, a single unstratified truth/evaluation predicate for all formulas over the entire universe cannot be internal to the same level; in <strong>MKTD1-system (MKTD1-theory)</strong> and <strong>MKTD2-system (MKTD2-theory)</strong>, Tarski's Axiom of Universes (Entry " ^ ref_entry "AxmTarskiUniverses" ^ ") provides set-sized universes supporting internal model valuations.</li>" ^
   "</ul>",
   "Eval_(A,\207\129)(Enc_A(e)) = Val_\207\129(\206\188_A(e))",
   [("mu-interpretation.html", "Expression Translation \206\188_A &amp; Valuation \206\188_\207\129"),
    ("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    rel_entry "AxmTarskiUniverses"]),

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
   "<li><strong>Strict Avoidance of <code>Set</code> as a Type</strong>: We never use <code>Set</code> as a variable type annotation; class comprehension always binds <code>(x:Class)</code> and tests sethood via the predicate <code>Set(x)</code> (Entry " ^ ref_entry "RulClassComprehension" ^ ": <code>Set(x) \226\135\148 \226\136\131(u:Class). (x \226\136\136 u)</code>).</li>" ^
   "</ul>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [("typing-colon.html", "Type / Conglomerate Judgment Colon :"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    rel_entry "DefIsSet",
    rel_entry "RulClassComprehension"]),

  ("typing-colon.html",
   ":",
   ":",
   "Type / Conglomerate Judgment Colon (x : T) &amp; Stored-Type Operator (@)",
   "Foundational Types &amp; Sorts",
   "Judgment Separator (Term : Type)",
   "Asserts that term/variable <code>x</code> belongs to type (conglomerate predicate) <code>T</code>, such as <code>(x : Class)</code>, <code>(A : Prop)</code>, or <code>(\240\157\155\130 : Fm)</code>. In the Obelisk Scheme of Types, <code>@</code> is the stored-type variant of the typing judgment operator (as in <code>[x @ T]</code>). Never confused with set membership <code>\226\136\136</code>.",
   "<p><strong>Strict Distinction Between Typing <code>:</code> / <code>@</code> and Membership <code>\226\136\136</code>:</strong></p>" ^
   "<ul>" ^
   "<li><strong>Typing <code>(x : T)</code> and Stored-Type Judgment <code>[x @ T]</code></strong>: Indicates that <code>x</code> has type <code>T</code> (where <code>T</code> is a conglomerate / predicate on classes or a syntactic sort such as <code>Class</code>, <code>Prop</code>, <code>Bool</code>, <code>Type</code>, <code>Fm</code>). In SML kernel AST printing, stored types are annotated via <code>[x @ T]</code>. Writing <code>x \226\136\136 Class</code> or <code>A \226\136\136 Prop</code> is a grammatical and foundational error and is strictly forbidden.</li>" ^
   "<li><strong>Class Membership <code>(x \226\136\136 Y)</code></strong>: The binary MKTD1 relation between two classes <code>x : Class</code> and <code>Y : Class</code>. If <code>x \226\136\136 Y</code> holds, then <code>x</code> is necessarily a set (<code>Set(x)</code>, Entry " ^ ref_entry "RulClassComprehension" ^ ").</li>" ^
   "</ul>",
   "\226\136\128(x:Class)\226\136\128(Y:Class)((x \226\136\136 Y) \226\128\148\226\134\146 (x set))",
   [("class-type.html", "Default Domain Type Class"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    rel_entry "DefIsSet"]),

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
    ("prop-bool.html", "Propositions Prop and Booleans Bool"),
    rel_entry "DefSigmaModel",
    rel_entry "DefPiPredicateModel"]),

  ("prop-bool.html",
   "Prop  /  Bool",
   "\\mathsf{Prop} \\; / \\; \\mathsf{Bool}",
   "Propositions-as-Types Sort (Prop) &amp; Two-Point Boolean Type (Bool)",
   "Foundational Types &amp; Sorts",
   "Type",
   "<code>Prop</code> is the Curry-Howard sort of logical propositions in <strong>MKTD2-system (MKTD2-theory)</strong>; <code>Bool</code> is the two-element Boolean data type with canonical inhabitants <code>true</code> (<code>\\mathsf{true}</code>) and <code>false</code> (<code>\\mathsf{false}</code>) used in conditional branching (Entries " ^ ref_entry "DefClassConditional" ^ "&ndash;" ^ ref_entry "DefDependentConditional" ^ ").",
   "<p><strong>How to Understand <code>Prop</code> and <code>Bool</code> (Unambiguous 3-Layer Distinction):</strong></p>" ^
   "<ul>" ^
   "<li><strong><code>Fm</code> (Syntactic Formulas in MKTD1-system / MKTD1-theory)</strong>: Logical truth and falsity formulas are <code>\226\138\164 : Fm</code> (LaTeX <code>\\top</code>, ASCII <code>T</code>) and <code>\226\138\165 : Fm</code> (LaTeX <code>\\bot</code>, ASCII <code>F</code>), connected by formula implication <code>\226\128\148\226\134\146</code> (LaTeX <code>\\longrightarrow</code>, ASCII <code>--&gt;</code>) and bi-implication <code>\226\159\183</code> (LaTeX <code>\\longleftrightarrow</code>, ASCII <code>&lt;--&gt;</code>).</li>" ^
   "<li><strong><code>Prop</code> / <code>Type</code> (Constructive Types in MKTD2-system / MKTD2-theory)</strong>: Unit and Void types are <code>\240\157\159\153</code> (LaTeX <code>\\mathbf{1}</code> / <code>\\top</code>, ASCII <code>Unit</code>) and <code>\240\157\159\152</code> (LaTeX <code>\\mathbf{0}</code> / <code>\\bot</code>, ASCII <code>Void</code>), connected by function space arrow <code>\226\134\146</code> (LaTeX <code>\\rightarrow</code>, ASCII <code>-&gt;</code>) and type equivalence <code>\226\134\148</code> (LaTeX <code>\\leftrightarrow</code>, ASCII <code>&lt;-&gt;</code>).</li>" ^
   "<li><strong><code>Bool</code> (Two-Point Computation Type in Entries " ^ ref_entry "DefClassConditional" ^ "&ndash;" ^ ref_entry "DefDependentConditional" ^ ")</strong>: Inhabited by distinct boolean values <code>true : Bool</code> (LaTeX <code>\\mathsf{true}</code>) and <code>false : Bool</code> (LaTeX <code>\\mathsf{false}</code>), supporting both simple conditional branching (Entry " ^ ref_entry "DefSimpleConditional" ^ ") and dependent conditional branching <code>" ^ sIfDep ^ "</code> over type families <code>T_e : Bool \226\134\146 Type</code> (Entry " ^ ref_entry "DefDependentConditional" ^ ").</li>" ^
   "</ul>",
   "\226\136\128(b:Bool). ((b = true) \226\136\168 (b = false))",
   [("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep),
    ("bool-true.html", "Boolean Value true : Bool"),
    ("bool-false.html", "Boolean Value false : Bool"),
    rel_entry "DefClassConditional",
    rel_entry "DefDependentConditional"]),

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
   "<li>A theory <code>\240\157\146\175 : Theory</code> proving a statement is written <code>\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)</code> (Entries " ^ ref_entry "AxmSoundnessOfFullTheory" ^ "&ndash;" ^ ref_entry "AxmBaseSubtheoryOfFull" ^ ").</li>" ^
   "</ul>",
   "\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)",
   [("fm-sort.html", "Formula Sort Fm"),
    ("ctx-sort.html", "Context Sort Ctx (\240\157\146\158)"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    rel_entry "AxmSoundnessOfFullTheory"]),

  ("ctx-sort.html",
   "Ctx  /  \240\157\146\158",
   "\\mathsf{Ctx} \\; / \\; \\mathcal{C}",
   "Assumption Context Sort (\240\157\146\158 : Ctx)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (Finite List/Set of Assumption Formulas)",
   "Represents an assumption context <code>\240\157\146\158 : Ctx</code> (or <code>\206\147</code>) in sequent judgments <code>\240\157\146\158 \226\138\166 \240\157\155\130</code>.",
   "<p>In <strong>MKTD1-system (MKTD1-theory)</strong>, <code>\240\157\146\158 : Ctx</code> denotes the context of local hypotheses on the left of the sequent turnstile <code>\226\138\166</code>:</p>" ^
   "<ul>" ^
   "<li>Supports context extension <code>\240\157\146\158, \240\157\155\130</code>, context weakening (Entry " ^ ref_entry "AxmSoundnessOfFullTheory" ^ "), deduction theorem / implication introduction (Entry " ^ ref_entry "AxmSoundnessOfFullTheory" ^ "), and modus ponens (Entry " ^ ref_entry "AxmBaseSubtheoryOfFull" ^ ").</li>" ^
   "<li>Reflected at the class level via <code>\226\159\166\240\157\146\158\226\159\167</code> in metalogical laws (Entries " ^ ref_entry "DefMetaInstantiation" ^ "&ndash;" ^ ref_entry "DefMetaGeneralisation" ^ ").</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 ((\240\157\146\158, \240\157\155\130) \226\138\166 \240\157\155\131)) \226\135\148 (\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 (\240\157\155\130 \226\135\146 \240\157\155\131)))",
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    rel_entry "AxmSoundnessOfFullTheory"]),

  ("theory-sort.html",
   "Theory  /  \240\157\146\175  /  \226\132\176  /  MKTD1  /  MKTD2",
   "\\mathsf{Theory} \\; / \\; \\mathcal{T} \\; / \\; \\mathcal{E} \\; / \\; \\mathsf{MKTD1} \\; / \\; \\mathsf{MKTD2}",
   "Formal Axiomatic Theory Sort &amp; The 12+6 Canonical Theories (MKTD1-theory in MKTD1-system, MKTD2-theory in MKTD2-system)",
   "Metatheoretic AST Sorts &amp; Theory Systems",
   "Syntactic Sort of Formal Theories",
   "Represents an axiomatic theory <code>\240\157\146\175 : Theory</code> (including unspecified theories <code>\226\132\176</code> extending <code>I" ^ sSigma1 ^ "</code> such as PA, NBG, or MK, and the canonical default theories <strong>MKTD1-theory (MKTD1-system / MKTD1-framework)</strong> and <strong>MKTD2-theory (MKTD2-system / MKTD2-framework)</strong>).",
   "<p><strong>The 12+6 Canonical Theories &amp; Proof Assistant Systems (Directive 12 &amp; Fact 14):</strong></p>" ^
   "<p>Every <code>.nbg</code> file and formal development specifies its target theory and proof assistant system at the top of the file. The default theory is <strong>MKTD</strong> = <strong>Morse-Kelley + Tarski + Dunaev</strong> (Morse-Kelley impredicative class theory + Tarski's Axiom of Universes + Dunaev's refined axioms and explicit quotation/antiquotation, encoding/decoding, embedding, and conglomerate types):</p>" ^
   "<ul>" ^
   "<li><strong>MKTD1-system / MKTD1-prover (MKTD1-framework, suffix <code>1</code>)</strong>: <code>NBG1</code>, <code>NBGT1</code>, <code>NBGTD1</code>, <code>MK1</code>, <code>MKT1</code>, <strong><code>MKTD1</code> (Default MKTD1-theory)</strong>.</li>" ^
   "<li><strong>MKTD2-system / MKTD2-prover (MKTD2-framework Formulas-as-Types, suffix <code>2</code>)</strong>: <code>NBG2</code>, <code>NBGT2</code>, <code>NBGTD2</code>, <code>MK2</code>, <code>MKT2</code>, <strong><code>MKTD2</code> (Default MKTD2-theory)</strong>.</li>" ^
   "<li><strong>Shared / Dual-System Reserved Identifiers (suffix <code>*</code>)</strong>: <code>NBG*</code>, <code>NBGT*</code>, <code>NBGTD*</code>, <code>MK*</code>, <code>MKT*</code>, <code>MKTD*</code>.</li>" ^
   "<li><strong>Metatheoretic Theory Variables (<code>\240\157\146\175, \226\132\177, \226\132\176, \240\157\146\178</code>)</strong>: In Section 5 (Entries " ^ ref_entry "ThmLoeb" ^ "&ndash;" ^ ref_entry "ThmSecondIncompleteness" ^ "), <code>\226\132\176</code> ranges over any sufficiently strong formal theory extending <code>I" ^ sSigma1 ^ "</code> (such as PA, NBG, MK, or MKTD).</li>" ^
   "</ul>",
   "(I" ^ sSigma1 ^ " \226\138\134 \226\132\176) \226\135\146 (Consistent(\226\132\176) \226\135\146 \194\172(\226\132\176 \226\138\162 \226\128\185Consistent(\226\132\176)\226\128\186))",
   [rel_entry "AxmSemanticCompletenessOfFullTheory",
    rel_entry "ThmLoeb",
    rel_entry "ThmSecondIncompleteness"]),

  ("prf-sort.html",
   "Prf",
   "\\mathsf{Prf}",
   "Formal Proof / Derivation Tree Sort",
   "Metatheoretic AST Sorts",
   "Syntactic Sort of Proof Certificates",
   "Represents a formal derivation tree / proof certificate <code>p : Prf</code> witnessing that a theory <code>\240\157\146\175</code> derives a statement <code>S : Stmt</code>.",
   "<p>In <strong>MKTD1-system</strong> (<code>newchecker.ML</code>), every theorem entry is accompanied by an explicit derivation tree checked by the kernel. In metatheoretic reflection (Entries " ^ ref_entry "AxmSoundnessOfFullTheory" ^ "&ndash;" ^ ref_entry "ThmDunaevSecondProjection" ^ "), <code>Prf</code> is the sort of proof objects whose existence witnesses <code>\240\157\146\175 \226\138\162 S</code>.</p>",
   "\226\136\131(p:Prf). Proofs(p, Enc(\240\157\155\130))",
   [("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Theories"),
    ("stmt-sort.html", "Sequent Statement Sort Stmt"),
    rel_entry "AxmSemanticCompletenessOfFullTheory"]),

  ("variable-expression.html",
   "Variable  /  Expression  /  Name",
   "\\mathsf{Variable} \\; / \\; \\mathsf{Expression} \\; / \\; \\mathsf{Name}",
   "Syntactic Variable &amp; Class-Expression AST Sorts",
   "Metatheoretic AST Sorts",
   "Syntactic Sorts (Reflection Layer)",
   "<code>Variable</code> (or <code>Name</code>) is the sort of syntactic variable identifiers; <code>Expression</code> is the sort of syntactic class terms interpreted by <code>\206\188_A : Expression \226\134\146 Class</code>.",
   "<p>In Section 4 (Metalogical Laws, Entries " ^ ref_entry "DefMetaInstantiation" ^ "&ndash;" ^ ref_entry "AxmMetaClassComprehension" ^ "), meta-quantification distinguishes between object classes (<code>x : Class</code>), syntactic variable names (<code>v : Variable</code>), and syntactic class expressions (<code>e : Expression</code>):</p>" ^
   "<ul>" ^
   "<li>A syntactic variable <code>v : Variable</code> can be checked for freshness (<code>NFV(e, v)</code>) and bound in comprehension schemas.</li>" ^
   "<li>A syntactic expression <code>e : Expression</code> is evaluated into a semantic class via <code>\206\188_A(e) : Class</code> or coded into a class via <code>Enc(e) : Class</code>.</li>" ^
   "</ul>",
   "\226\136\128(v:Variable). \226\136\128(e:Expression). (\206\188_A(e) : Class)",
   [("mu-interpretation.html", "Term Interpretation / Valuation \206\188_A"),
    ("hygiene-ffi-fv.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    rel_entry "AxmMetaClassComprehension"]),

  ("hygiene-ffi-fv.html",
   "FFI  /  FV  /  NFV  /  Fresh",
   "\\mathsf{FFI} \\; / \\; \\mathsf{FV} \\; / \\; \\mathsf{NFV} \\; / \\; \\mathsf{Fresh}",
   "Syntactic Hygiene, Free-Variable &amp; Free-For-In Predicates",
   "Syntactic Hygiene &amp; Substitution",
   "Meta-Predicates on Variables, Terms, and Formulas",
   "Explicit side-condition predicates preventing variable capture during quantifier instantiation, class comprehension, and substitution.",
   "<p><strong>Meaning of Each Hygiene Predicate:</strong></p>" ^
   "<ul>" ^
   "<li><strong><code>FV(\240\157\155\130)</code> (Free Variables)</strong>: The set/collection of syntactic variables occurring free in formula or expression <code>\240\157\155\130</code>.</li>" ^
   "<li><strong><code>NFV(e, x)</code> / <code>Fresh(x, \240\157\155\130)</code> (Not Free Variable / Freshness)</strong>: Asserts that variable <code>x</code> does <em>not</em> occur free in <code>e</code> (or <code>\240\157\155\130</code>). Crucial in Class Comprehension (Entry " ^ ref_entry "DefIsSet" ^ " / " ^ ref_entry "DefMetaInstantiation" ^ ") to prevent circular Russell-style capture where the defined class variable occurs free in its own defining formula, and in Universal Generalisation (Entry " ^ ref_entry "RulExistsInstantiation" ^ " / " ^ ref_entry "DefMetaGeneralisation" ^ ") to verify <code>x \226\136\137 FV(\240\157\146\158)</code>.</li>" ^
   "<li><strong><code>FFI(t, x, \240\157\155\130)</code> (Free For In / Capture-Avoiding Substitutability)</strong>: Asserts that term <code>t</code> is free for variable <code>x</code> in formula <code>\240\157\155\130</code> (no free variable of <code>t</code> becomes captured by a binder in <code>\240\157\155\130</code> when substituting <code>t</code> for free occurrences of <code>x</code>). Used in Entries " ^ ref_entry "RulForallInstantiation" ^ ", " ^ ref_entry "RulExistsAbstraction" ^ ", and " ^ ref_entry "DefMetaConecessitation" ^ "&ndash;" ^ ref_entry "AxmMetaClassComprehension" ^ ".</li>" ^
   "</ul>",
   "FFI(t, x, \240\157\155\130) \226\135\146 ((\226\136\128x:Class. \240\157\155\130) \226\135\146 (let x \226\134\164 t in \240\157\155\130))",
   [("substitution-let.html", "Explicit Substitution let x \226\134\164 t in \240\157\155\130"),
    rel_entry "RulForallInstantiation",
    rel_entry "DefMetaInstantiation",
    rel_entry "DefExistsUniqueBinder"]),

  ("substitution-let.html",
   "let x \226\134\164 t in \240\157\155\130  /  [x/t]",
   "\\mathsf{let}\\; x \\leftarrow t \\;\\mathsf{in}\\; \\alpha \\; / \\; [x/t]",
   "Explicit Capture-Avoiding Substitution Operator",
   "Syntactic Hygiene &amp; Substitution",
   "Variable \226\134\146 Class \226\134\146 Fm \226\134\146 Fm",
   "Denotes the capture-avoiding substitution of term <code>t</code> for free occurrences of variable <code>x</code> inside formula or expression <code>\240\157\155\130</code>.",
   "<p>In Obelisk (Entries " ^ ref_entry "RulForallInstantiation" ^ ", " ^ ref_entry "RulExistsAbstraction" ^ ", " ^ ref_entry "AxmTarskiUniverses" ^ ", and Section 4 Entries " ^ ref_entry "DefMetaConecessitation" ^ "&ndash;" ^ ref_entry "AxmMetaClassComprehension" ^ "), substitution is represented explicitly in the AST as <code>let x \226\134\164 t in \240\157\155\130</code> (or <code>\240\157\155\130[x/t]</code>):</p>" ^
   "<ul>" ^
   "<li>Rather than silently mutating AST nodes in meta-code, the kernel tracks substitution explicitly and discharges it via the verified metalogical substitution laws (Entries " ^ ref_entry "DefMetaConecessitation" ^ "&ndash;" ^ ref_entry "AxmMetaClassComprehension" ^ ") subject to the <code>FFI</code> hygiene guard.</li>" ^
   "</ul>",
   "(let x \226\134\164 t in (\240\157\155\130 \226\135\146 \240\157\155\131)) \226\135\148 ((let x \226\134\164 t in \240\157\155\130) \226\135\146 (let x \226\134\164 t in \240\157\155\131))",
   [("hygiene-ffi-fv.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    rel_entry "DefMetaInstantiation",
    rel_entry "DefAtMostOneBinder",
    rel_entry "DefExistsUniqueBinder",
    rel_entry "AxmMetaClassComprehension"]),

  ("binders.html",
   "\226\136\128  \226\136\131  \226\136\131!  \206\186  \206\185  \207\132  \206\187  \206\160  \206\163",
   "\\forall, \\exists, \\exists!, \\kappa, \\iota, \\tau, \\lambda, \\Pi, \\Sigma",
   "Unified Variable-Binding Operators (Quantifiers, Class Comprehension &amp; Selection Operators)",
   "Binders, Scopes &amp; Substitution",
   "(Variable : Type) \226\134\146 Body \226\134\146 Term/Formula",
   "All quantifier-like variable-binding structures in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>: universal (<code>\226\136\128</code>), existential (<code>\226\136\131</code>), unique existential (<code>\226\136\131!</code>), class comprehension (<code>\206\186</code>), definite description (<code>\206\185</code>), Hilbert choice (<code>\207\132</code> / <code>\206\181</code>), lambda abstraction (<code>\206\187</code>), dependent product (<code>\206\160</code>), and dependent sum (<code>\206\163</code>).",
   "<p><strong>Unified Binder Architecture (Directives 1, 2, 8 &amp; 10):</strong></p>" ^
   "<p>In Obelisk, quantifiers are one specialization of the general family of <strong>variable-binding operators (binders)</strong>:</p>" ^
   "<ul>" ^
   "<li><strong>Universal &amp; Existential Quantifiers (<code>\226\136\128(x:Class). \240\157\155\130</code>, <code>\226\136\131(x:Class). \240\157\155\130</code>, <code>\226\136\131!(x:Class). \240\157\155\130</code>)</strong>: Logical binders over classes (Entries " ^ ref_entry "AxmDiscourseNonEmpty" ^ "&ndash;" ^ ref_entry "RulGeneralisation" ^ ", " ^ ref_entry "AxmExtensionality" ^ ").</li>" ^
   "<li><strong>Bound Quantifiers</strong>: <code>\226\136\128(x \226\136\136 Y), \240\157\155\130</code> is syntactic sugar for <code>\226\136\128(x:Class). ((x \226\136\136 Y) \226\135\146 \240\157\155\130)</code>, and <code>\226\136\131(x \226\136\136 Y), \240\157\155\130</code> is syntactic sugar for <code>\226\136\131(x:Class). ((x \226\136\136 Y) \226\136\167 \240\157\155\130)</code>.</li>" ^
   "<li><strong>Class Comprehension Binder (<code>\206\186(x:Class). \240\157\155\130(x)</code> / <code>{x:Class | \240\157\155\130(x)}</code>)</strong>: Forms the class of all sets <code>x : Class</code> satisfying <code>\240\157\155\130(x)</code> (Entry " ^ ref_entry "DefIsSet" ^ "). Always binds a <code>Class</code> variable!</li>" ^
   "<li><strong>Definite Description (<code>\206\185(x:Class). \240\157\155\130(x)</code>, Iota-Operator)</strong>: Selects the unique class satisfying <code>\240\157\155\130(x)</code> (or the default empty class when uniqueness fails).</li>" ^
   "<li><strong>Hilbert Epsilon / Bourbaki Tau Operator (<code>\207\132(x:Class). \240\157\155\130(x)</code> / <code>\206\181(x:Class). \240\157\155\130(x)</code>)</strong>: Canonical global choice binder selecting a witness if one exists.</li>" ^
   "<li><strong>Type-Theoretic Binders (<code>\206\187</code>, <code>\206\160</code>, <code>\206\163</code>)</strong>: Constructive function abstraction, dependent product, and dependent sum binders (Entries " ^ ref_entry "DefRelationalImage" ^ "&ndash;" ^ ref_entry "DefTightClass" ^ ").</li>" ^
   "</ul>",
   "\226\136\128(x:Class). ((x \226\136\136 (\206\186(y:Class). \240\157\155\130(y))) \226\135\148 ((x set) \226\136\167 \240\157\155\130(x)))",
   [("class-type.html", "Default Domain Type Class"),
    rel_entry "AxmDiscourseNonEmpty",
    rel_entry "RulClassComprehension",
    rel_entry "DefExistsUniqueBinder",
    rel_entry "DefSigmaModel",
    rel_entry "DefPiPredicateModel"]),

  ("conditionals-if-dep.html",
   sIfDep ^ "  /  simple_if  /  IF..FI",
   "\\mathsf{if}_{\\mathsf{dep}} \\; / \\; \\mathsf{if}",
   "Dependent Conditional Branching (" ^ sIfDep ^ ") &amp; Simple Conditional",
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
   [("prop-bool.html", "Propositions Prop and Booleans Bool"),
    ("bool-true.html", "Boolean Value true : Bool"),
    ("bool-false.html", "Boolean Value false : Bool"),
    rel_entry "DefSimpleConditional",
    rel_entry "DefDependentConditional"]),

  ("formula-metavariables.html",
   "\240\157\155\130  \240\157\155\131  \240\157\155\132  \240\157\155\133  \240\157\155\139  \240\157\155\146  \240\157\155\151  \240\157\155\153",
   "\\alpha, \\beta, \\gamma, \\delta, \\kappa, \\rho, \\varphi, \\chi",
   "Greek Formula &amp; Schema Metavariables",
   "Variables &amp; Metavariables",
   "Fm  (or Prop in MKTD2-system)",
   "Mathematical bold Greek metavariables ranging over arbitrary object formulas in logical axiom schemas and inference rules (Sections 1&ndash;5).",
   "<p>In <strong>MKTD1-system</strong>, bold mathematical Greek letters <code>\240\157\155\130, \240\157\155\131, \240\157\155\132, \240\157\155\133, \240\157\155\151, \240\157\155\153</code> represent schematic formula variables of sort <code>Fm</code>:</p>" ^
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
   "Stored-Type AST Annotation Brackets [ ... @ ... ]",
   "Type Annotations &amp; Kernel AST Scopes",
   "AST Type Annotation Delimiter (TyVariable / Stored AST Type)",
   "Encloses stored AST type annotations <code>[x @ T]</code> (such as <code>[\240\157\155\130@Fm.Expression]</code>, <code>[x@Class.Expression]</code>) in the Obelisk Scheme of Types, displaying the syntactic classification embedded directly within AST variable nodes.",
   "<p><strong>Stored-Type AST Annotations in Obelisk (Kernel Scheme of Types):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Kernel Invariant</strong>: In Obelisk's typed kernel (<code>typetheory.ML</code>), every variable node carries its declared sort/type annotation embedded directly in its AST node (constructor <code>TyVariable (name, sort)</code>).</li>" ^
   "<li><strong>Visual Distinction</strong>: The Scheme of Types notation displays this stored type using brackets <code>[variable @ Type]</code> with the <code>@</code> operator (analogous to object-level typing <code>x : T</code>).</li>" ^
   "<li><strong>Decoupled from Other Brackets</strong>: Stored-type brackets <code>[ ... @ ... ]</code> are syntactically and semantically distinct from structural square brackets <code>[ ... ]</code> (see <a href=\"square-brackets.html\"><code>square-brackets.html</code></a>) and relational image brackets <code>f[A]</code> (see <a href=\"image-op.html\"><code>image-op.html</code></a>).</li>" ^
   "</ul>",
   "(\226\159\166[\240\157\155\130@Fm.Expression]\226\159\167 \226\134\146 (\226\159\166[\240\157\155\131@Fm.Expression]\226\159\167 \226\134\146 \226\159\166[\240\157\155\130@Fm.Expression]\226\159\167))",
   [("typing-colon.html", "Type Judgment Colon : and Stored Operator @"),
    ("square-brackets.html", "Structural Square Brackets [ ]"),
    ("image-op.html", "Relational Image Brackets f[A]"),
    ("fm-sort.html", "Formula Sort Fm"),
    rel_entry "AxmPropWeakening"]),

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
   "<li><strong>Substitution Notation</strong>: Denotes capture-avoiding syntactic replacement <code>\240\157\155\151[x/t]</code> (see <a href=\"substitution-let.html\"><code>substitution-let.html</code></a> and <a href=\"subst-slash.html\"><code>subst-slash.html</code></a>).</li>" ^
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
   "<li><strong>White Square Brackets <code>\226\159\166 ... \226\159\167</code></strong>: Scope and evaluation &mdash; see <a href=\"binder-brackets.html\"><code>binder-brackets.html</code></a>.</li>" ^
   "<li><strong>Metalevel Braces <code>\226\166\131 ... \226\166\132</code></strong>: Meta-comprehension &mdash; see <a href=\"metalevel-brackets.html\"><code>metalevel-brackets.html</code></a>.</li>" ^
   "<li><strong>Quotation Brackets <code>\226\128\185 ... \226\128\186</code></strong>: Explicit syntax coding &mdash; see <a href=\"quotation.html\"><code>quotation.html</code></a>.</li>" ^
   "<li><strong>Antiquotation / Pair Brackets <code>\226\159\168 ... \226\159\169</code></strong>: Splicing and pairs &mdash; see <a href=\"antiquotation.html\"><code>antiquotation.html</code></a>.</li>" ^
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
    ("typing-colon.html", "Type Judgment Colon :"),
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

  ("func-arrow.html", "\226\134\146", "\\rightarrow", "Function Space Arrow", "Type Constructor (MKTD2-system Function Space)", "Type \195\151 Type \226\134\146 Type",
   "Function space / non-dependent arrow type constructor in MKTD2-system and type signatures (Unicode: <code>A \226\134\146 B</code>, LaTeX: <code>\\rightarrow</code>, Plain-text ASCII: <code>-&gt;</code>), distinct from MKTD1-system's formula implication <code>\226\128\148\226\134\146</code> (<code>\\longrightarrow</code> / <code>--&gt;</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>TArrow (A, B)</code> in <code>nbg_compiler.ML</code> and non-dependent <code>Pi (\"_\", A, B)</code> in <code>dependent_syntax.ML</code>, as well as type family signatures such as <code>Bool \226\134\146 Type</code> in <code>" ^ sIfDep ^ "</code>.</p>",
   "A \226\134\146 (B \226\134\146 A)",
   [("impl-conn.html", "Material Implication (MKTD1-system)"), ("pi-binder.html", "Dependent Product \206\160 (Pi)"), rel_entry "DefDependentConditional"]),

  ("iff-conn.html", "\226\159\183", "\\longleftrightarrow", "Logical Bi-Implication Connective", "Logical Connective (MKTD1-system Formula Equivalence)", "Fm \195\151 Fm \226\134\146 Fm",
   "Binary bi-implication connective on formulas in MKTD1-system (Unicode: <code>\240\157\155\130 \226\159\183 \240\157\155\131</code>, LaTeX: <code>\\longleftrightarrow</code>, Plain-text ASCII: <code>&lt;--&gt;</code>), asserting logical equivalence of two formulas.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpIff of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:652</code>). Semantically equivalent to <code>(\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\128\148\226\134\146 \240\157\155\130)</code>. Distinguished from MKTD2-system's type equivalence <code>\226\134\148</code> (<code>\\leftrightarrow</code> / <code>&lt;-&gt;</code>).</p>",
   "(\240\157\155\130 \226\159\183 \240\157\155\131) \226\159\183 ((\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\128\148\226\134\146 \240\157\155\130))",
   [rel_entry "AxmExtensionality", ("impl-conn.html", "Implication (TpImpl)"), ("type-iff.html", "Type Equivalence (MKTD2-system)")]),

  ("type-iff.html", "\226\134\148", "\\leftrightarrow", "Type Equivalence Bi-Arrow", "Type Constructor (MKTD2-system Type Equivalence)", "Type \195\151 Type \226\134\146 Type",
   "Type-level equivalence / logical isomorphism in MKTD2-system (Unicode: <code>A \226\134\148 B</code>, LaTeX: <code>\\leftrightarrow</code>, Plain-text ASCII: <code>&lt;-&gt;</code>), defined as the product of function spaces <code>(A \226\134\146 B) \195\151 (B \226\134\146 A)</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>TIff (A, B)</code> in <code>nbg_compiler.ML</code>. Distinguished from MKTD1-system's formula bi-implication <code>\226\159\183</code> (<code>\\longleftrightarrow</code> / <code>&lt;--&gt;</code>).</p>",
   "(A \226\134\148 B) \226\137\161 ((A \226\134\146 B) \195\151 (B \226\134\146 A))",
   [("iff-conn.html", "Formula Bi-Implication (MKTD1-system)"), ("func-arrow.html", "Function Space Type"), ("prod-type.html", "Product Type \195\151")]),

  ("prod-type.html", "\195\151", "\\times", "Binary Cartesian Product Type", "Type Constructor (MKTD2-system Product Type)", "Type \195\151 Type \226\134\146 Type",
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

  ("unit-type.html", "\240\157\159\153", "\\mathbf{1} \\; (\\mathsf{Unit} \\;/\\; \\top)", "Unit Type (Singleton Top Type)", "Constructive Type Constant (MKTD2-system Sort Type)", "Type",
   "Singleton / top type in MKTD2-system (Unicode: <code>\240\157\159\153</code>, LaTeX: <code>\\mathbf{1}</code> or <code>\\mathsf{Unit}</code> / <code>\\top</code>, Plain-text ASCII: <code>Unit</code>) with canonical inhabitant <code>()</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>UUnit</code> in <code>typetheory.ML</code> and <code>TTop</code> / <code>Const \"True\"</code> in MKTD2-system. Distinguished from MKTD1-system's formula Verum <code>\226\138\164 : Fm</code> (ASCII <code>T</code>) and from the Boolean value <code>true : Bool</code>.</p>",
   "() : \240\157\159\153",
   [("void-type.html", "Void Type \240\157\159\152 (MKTD2-system)"), ("top-const.html", "Formula Verum \226\138\164 (MKTD1-system)"), ("bool-true.html", "Boolean Value true : Bool")]),

  ("void-type.html", "\240\157\159\152", "\\mathbf{0} \\; (\\mathsf{Void} \\;/\\; \\bot)", "Void Type (Empty Bottom Type)", "Constructive Type Constant (MKTD2-system Sort Type)", "Type",
   "Uninhabited empty / bottom type in MKTD2-system (Unicode: <code>\240\157\159\152</code>, LaTeX: <code>\\mathbf{0}</code> or <code>\\mathsf{Void}</code> / <code>\\bot</code>, Plain-text ASCII: <code>Void</code>) with empty eliminator <code>abort</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>UVoid</code> in <code>typetheory.ML</code> and <code>TBottom</code> / <code>Const \"False\"</code> in MKTD2-system. Distinguished from MKTD1-system's formula Falsum <code>\226\138\165 : Fm</code> (ASCII <code>F</code>) and from the Boolean value <code>false : Bool</code>.</p>",
   "\206\160(A:Prop), (\240\157\159\152 \226\134\146 A)",
   [("unit-type.html", "Unit Type \240\157\159\153 (MKTD2-system)"), ("bot-const.html", "Formula Falsum \226\138\165 (MKTD1-system)"), ("bool-false.html", "Boolean Value false : Bool")]),

  ("bool-true.html", "true", "\\mathsf{true}", "Boolean Truth Value (true : Bool)", "Boolean Data Value (Inhabitant of Bool)", "Bool",
   "Canonical truth value <code>true : Bool</code> (LaTeX: <code>\\mathsf{true}</code>, Unicode/ASCII: <code>true</code>) inhabiting the two-element Boolean type <code>Bool</code>.",
   "<p>Used as the first branch selector in polymorphic conditional <code>simple_if(T_e, true, t_1, t_2) = t_1</code> (Entry " ^ ref_entry "DefSimpleConditional" ^ ") and dependent conditional <code>" ^ sIfDep ^ "(true, t_1, t_2) = t_1</code> over <code>T_e : Bool \226\134\146 Type</code> (Entry " ^ ref_entry "DefDependentConditional" ^ "). Strictly distinct from MKTD1-system's formula Verum <code>\226\138\164 : Fm</code> (ASCII <code>T</code>) and MKTD2-system's type <code>Unit</code> (<code>\240\157\159\153</code>).</p>",
   "simple_if(" ^ sTe ^ ", true, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1,
   [("bool-false.html", "Boolean Value false : Bool"), ("prop-bool.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep), rel_entry "DefSimpleConditional", rel_entry "DefDependentConditional"]),

  ("bool-false.html", "false", "\\mathsf{false}", "Boolean Falsity Value (false : Bool)", "Boolean Data Value (Inhabitant of Bool)", "Bool",
   "Canonical falsity value <code>false : Bool</code> (LaTeX: <code>\\mathsf{false}</code>, Unicode/ASCII: <code>false</code>) inhabiting the two-element Boolean type <code>Bool</code>.",
   "<p>Used as the second branch selector in polymorphic conditional <code>simple_if(T_e, false, t_1, t_2) = t_2</code> (Entry " ^ ref_entry "DefSimpleConditional" ^ ") and dependent conditional <code>" ^ sIfDep ^ "(false, t_1, t_2) = t_2</code> over <code>T_e : Bool \226\134\146 Type</code> (Entry " ^ ref_entry "DefDependentConditional" ^ "). Strictly distinct from MKTD1-system's formula Falsum <code>\226\138\165 : Fm</code> (ASCII <code>F</code>) and MKTD2-system's type <code>Void</code> (<code>\240\157\159\152</code>).</p>",
   "simple_if(" ^ sTe ^ ", false, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2,
   [("bool-true.html", "Boolean Value true : Bool"), ("prop-bool.html", "Boolean Type Bool"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep), rel_entry "DefSimpleConditional", rel_entry "DefDependentConditional"]),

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
   [("exists-uniq-binder.html", "Unique Existence \226\136\131! (TpExisUniq)"), ("eps-binder.html", "Hilbert Choice \207\132 / \206\181 (CpEps)")]),

  ("eps-binder.html", "\207\132  /  \206\181", "\\tau \\;/\\; \\varepsilon", "Hilbert Indefinite Choice Binder (\207\132 / \206\181, AST Constructor: CpEps)", "Binder (Indefinite Choice / Bourbaki Tau Operator)", "(Variable : Class) \195\151 Fm \226\134\146 Class.Expression   |   (Class \226\134\146 Bool) \226\134\146 Class",
   "Hilbert/Bourbaki indefinite choice binder <code>\207\132(x:Class), \240\157\155\151(x)</code> selecting a canonical witness when one exists.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpEps of 'Class_Truth_FUNEX)</code> in <code>Class_p</code> (<code>typetheory.ML:572</code>). <strong>Classification:</strong> Binder.</p>",
   "(\226\136\131(x:Class)\240\157\155\151(x)) \226\134\146 \240\157\155\151(\207\132(x:Class)\240\157\155\151(x))",
   [rel_entry "AxmSizeLimitation", ("iota-binder.html", "Definite Description \206\185 (CpIota)")]),

  ("lambda-binder.html", "\206\187", "\\lambda", "Function &amp; Family Abstraction Binder (\206\187, AST Constructor: EFun / Class Lambda)", "Binder (Function / Family Abstraction)", "(Variable : A) \195\151 B(x) \226\134\146 (\206\160(x:A), B(x))",
   "Variable-binding abstraction operator <code>\206\187(x:A). t(x)</code> constructing a class-family (" ^ ref_entry "ThmFamilyEvaluation" ^ ") or dependent function in <code>\206\160(x:A), B(x)</code> (" ^ ref_entry "DefSigmaModel" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>EFun of (UCol * 'a LBound_id)</code> and class-family comprehension <code>{(x,s) | s sss t}</code> (Entry " ^ ref_entry "ThmFamilyEvaluation" ^ "). <strong>Classification:</strong> Binder.</p>",
   "(\206\187(x:Class). t(x))(a) = t(a)",
   [rel_entry "ThmFamilyEvaluation", rel_entry "DefPiPredicateModel"]),

  ("sigma-binder.html", "\206\163", "\\Sigma", "Dependent Sum Type Binder (\206\163, Entry " ^ ref_entry "DefSigmaModel" ^ ")", "Binder / Type Constructor (Dependent Sum)", "(F : Family) \226\134\146 Class   |   (x : A) \195\151 B(x) \226\134\146 Type",
   "Dependent sum / disjoint union constructor <code>\206\163(B)</code> consisting of all Dunaev pairs <code>(x, y)</code> with <code>x \226\136\136 Dom(B)</code> and <code>y \226\136\136 B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Defined class/type binder in Entry " ^ ref_entry "DefSigmaModel" ^ " (<code>Sigma_def_entry</code>). <strong>Classification:</strong> Binder / Dependent Type Constructor.</p>",
   "((x,y) \226\136\136 \206\163(B)) \226\159\183 ((x \226\136\136 Dom(B)) \226\136\167 (y \226\136\136 B(x)))",
   [rel_entry "DefSigmaModel", ("pi-binder.html", "Dependent Product \206\160 (Entry " ^ ref_entry "DefSigmaModel" ^ ")")]),

  ("pi-binder.html", "\206\160", "\\Pi", "Dependent Product Type Binder (\206\160, Entry " ^ ref_entry "DefSigmaModel" ^ ")", "Binder / Type Constructor (Dependent Product)", "(F : Family) \226\134\146 Class   |   (x : A) \195\151 B(x) \226\134\146 Type",
   "Dependent product constructor <code>\206\160(B)</code> consisting of all families <code>f</code> with <code>Dom(f) = Dom(B)</code> and <code>\226\136\128(x\226\136\136Dom(B))(f(x) \226\136\136 B(x))</code>.",
   "<p><strong>SML AST Constructor:</strong> Defined class/type binder in Entry " ^ ref_entry "DefSigmaModel" ^ " (<code>Pi_def_entry</code>). <strong>Classification:</strong> Binder / Dependent Type Constructor.</p>",
   "(f \226\136\136 \206\160(B)) \226\159\183 ((f family) \226\136\167 (Dom(f)=Dom(B)) \226\136\167 \226\136\128(x\226\136\136Dom(B))(f(x)\226\136\136B(x)))",
   [rel_entry "DefPiPredicateModel", ("sigma-binder.html", "Dependent Sum \206\163 (Entry " ^ ref_entry "DefSigmaModel" ^ ")")]),

  ("in-pred.html", "\226\136\136", "\\in", "Primitive Class Membership Predicate (\226\136\136, AST Constructor: TpIn)", "Predicate Symbol (Binary Primitive Relation)", "Class \195\151 Class \226\134\146 Bool   |   Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "Undefinable primitive binary membership predicate <code>x \226\136\136 Y</code> asserting that class <code>x</code> is an element of class <code>Y</code> (which implies <code>x set</code> by Entry " ^ ref_entry "DefIsSet" ^ "). Never used for typing (use <code>:</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpIn of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:659</code>). Takes two class term arguments <code>(x : Class, Y : Class)</code>.</p>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [rel_entry "RulClassComprehension", rel_entry "DefIsSet", rel_entry "AxmExtensionality"]),

  ("notin-pred.html", "\226\136\137", "\\notin", "Defined Negated Class Membership Predicate (\226\136\137)", "Predicate Symbol (Binary Defined Relation)", "Class \195\151 Class \226\134\146 Bool   |   Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "Defined binary negated membership predicate <code>x \226\136\137 Y</code> asserting that class <code>x</code> is not an element of class <code>Y</code> (defined as <code>\194\172(x \226\136\136 Y)</code>).",
   "<p><strong>SML AST Representation:</strong> Formed by applying logical negation <code>HP (TpNeg ...)</code> to the primitive membership relation <code>HP (TpIn (x, Y))</code> in <code>Truth_p</code> (<code>typetheory.ML</code>). Asserts that class <code>x</code> is not a member of class <code>Y</code>.</p>" ^
   "<p>In <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>, <code>x \226\136\137 Y</code> is logically equivalent to <code>\194\172(x \226\136\136 Y)</code>. In particular, for the empty set <code>\226\136\133</code>, <code>\226\136\128(x:Class)(x \226\136\137 \226\136\133)</code> holds unconditionally by Entry " ^ ref_entry "DefEmptySet" ^ ".</p>",
   "\226\136\128(x:Class)(x \226\136\137 \226\136\133)",
   [("in-pred.html", "Membership Predicate \226\136\136 (TpIn)"), ("neg-conn.html", "Negation Connective \194\172 (TpNeg)"), rel_entry "DefEmptySet", rel_entry "DefIsSet"]),

  ("eq-pred.html", "=", "=", "Class &amp; Term Equality Predicate (=, AST Constructor: TpEq)", "Predicate Symbol (Binary Identity Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool   |   A \195\151 A \226\134\146 Bool",
   "Binary identity predicate <code>X = Y</code> on classes and typed terms, governed by Left/Right \226\136\136-Soundness (" ^ ref_entry "RulClassComprehension" ^ "), Extensionality (" ^ ref_entry "AxmExtensionality" ^ "), and Intensionality (" ^ ref_entry "AxmIntensionality" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpEq of (UCol * 'a * 'a))</code> in <code>Truth_p</code> (<code>typetheory.ML:660</code>). Takes conglomerate type <code>A : UCol</code> and two operands <code>(X : A, Y : A)</code>.</p>",
   "(\226\136\128(z:Class)((z \226\136\136 X) \226\159\183 (z \226\136\136 Y))) \226\134\146 (X = Y)",
   [rel_entry "AxmLeftInSound", rel_entry "AxmRightInSound", rel_entry "AxmExtensionality", rel_entry "AxmIntensionality"]),

  ("neq-pred.html", "\226\137\160", "\\neq", "Defined Class &amp; Term Inequality Predicate (\226\137\160)", "Predicate Symbol (Binary Defined Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool   |   A \195\151 A \226\134\146 Bool",
   "Defined binary inequality predicate <code>X \226\137\160 Y</code> asserting that <code>X</code> and <code>Y</code> are distinct objects (defined as <code>\194\172(X = Y)</code>).",
   "<p><strong>SML AST Representation:</strong> Formed by applying logical negation <code>HP (TpNeg ...)</code> to the identity relation <code>HP (TpEq (A, X, Y))</code> in <code>Truth_p</code> (<code>typetheory.ML</code>). Asserts that classes or typed terms <code>X</code> and <code>Y</code> do not denote the same object.</p>" ^
   "<p>In <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>, <code>X \226\137\160 Y</code> is logically equivalent to <code>\194\172(X = Y)</code>. In particular, the empty set and the universal class are provably distinct: <code>\226\136\133 \226\137\160 \240\157\146\177</code>.</p>",
   "\226\136\133 \226\137\160 \240\157\146\177",
   [("eq-pred.html", "Equality Predicate = (TpEq)"), ("neg-conn.html", "Negation Connective \194\172 (TpNeg)"), rel_entry "AxmExtensionality", rel_entry "DefUniversalClass"]),

  ("sub-pred.html", "\226\138\134", "\\subseteq", "Subclass Inclusion Predicate (\226\138\134, AST Constructor: TpSub)", "Predicate Symbol (Binary Class Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool",
   "Binary subclass inclusion predicate <code>X \226\138\134 Y</code> defined by <code>\226\136\128(z:Class)((z\226\136\136X) \226\134\146 (z\226\136\136Y))</code> (Entry " ^ ref_entry "DefSubclass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSub of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:679</code>). Takes two class arguments <code>(X : Class, Y : Class)</code>.</p>",
   "\226\136\128(X:Class)\226\136\128(Y:Class)((X \226\138\134 Y) \226\159\183 (\226\136\128(z:Class)((z \226\136\136 X) \226\134\146 (z \226\136\136 Y))))",
   [rel_entry "DefSubclass", ("in-pred.html", "Membership \226\136\136 (TpIn)")]),

  ("set-pred.html", "set  /  Set", "\\mathrm{set}", "Sethood Predicate (set, AST Constructor: TpSet)", "Predicate Symbol (Unary Postfix Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary sethood predicate <code>X set</code> asserting that class <code>X</code> is an element of some class <code>Y</code> (Entry " ^ ref_entry "DefIsSet" ^ "). Variables always keep default type <code>Class</code>; sethood is always a predicate on <code>Class</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSet of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:661</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [rel_entry "DefIsSet", ("proper-pred.html", "Proper Class Predicate proper (TpProper)")]),

  ("proper-pred.html", "proper", "\\mathrm{proper}", "Proper Class Predicate (proper, AST Constructor: TpProper)", "Predicate Symbol (Unary Postfix Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>K proper</code> asserting that class <code>K</code> is not a set: <code>\194\172(K set)</code> (Entry " ^ ref_entry "DefIsProperClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpProper of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:662</code>). Takes one class argument <code>K : Class</code>.</p>",
   "\226\136\128(K:Class)((K proper) \226\159\183 (\194\172(K set)))",
   [rel_entry "DefIsProperClass", ("set-pred.html", "Sethood Predicate set (TpSet)")]),

  ("emptyset-const.html", "\226\136\133  /  0", "\\emptyset", "Empty Set / Zero Ordinal Constant (\226\136\133, AST Constructor: CpEmptySet)", "Functional Symbol (0-ary Class Constant)", "Class.Expression (0-ary)   |   Class",
   "0-ary class constant <code>\226\136\133 = {x | \226\138\165}</code> denoting the unique empty class/set (Entry " ^ ref_entry "DefEmptySet" ^ ") and the ordinal <code>0</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpEmptySet</code> in <code>Class_p</code> (<code>typetheory.ML:555</code>). 0-ary constant taking no arguments.</p>",
   "\226\136\133 = {x | \226\138\165}",
   [rel_entry "DefEmptySet", rel_entry "ThmEmptySetIsSubclass"]),

  ("universal-class-const.html", "\240\157\146\177  /  V", "\\mathcal{V}", "Universal Class of All Sets (\240\157\146\177, AST Constructor: CpSets)", "Functional Symbol (0-ary Class Constant)", "Class.Expression (0-ary)   |   Class",
   "0-ary class constant <code>\240\157\146\177 = {x | \226\138\164}</code> denoting the proper class of all sets (Entry " ^ ref_entry "DefUniversalClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpSets</code> in <code>Class_p</code> (<code>typetheory.ML:556</code>). 0-ary constant taking no arguments.</p>",
   "\240\157\146\177 = {x | \226\138\164}",
   [rel_entry "DefUniversalClass", ("class-comprehension.html", "Class Comprehension {x|\240\157\155\151} (CpKappa)")]),

  ("power-op.html", "\240\157\146\171", "\\mathcal{P}", "Powerclass / Powerset Functional Symbol (\240\157\146\171, AST Constructor: CpPower)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary functional symbol <code>\240\157\146\171(X) = {y | y \226\138\134 X}</code> mapping any class <code>X</code> to the class of all its subsets (Entry " ^ ref_entry "RulClassComprehension" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpPower of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:559</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\240\157\146\171(X) = {y | y \226\138\134 X})",
   [rel_entry "AxmExponent", rel_entry "DefPowerfulClass"]),

  ("trans-pred.html", "Tr", "\\mathrm{Tr}", "Transitive Class Predicate (Tr, AST Constructor: TpTrans)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Tr(X)</code> asserting that every element of <code>X</code> is a subclass of <code>X</code> (Entry " ^ ref_entry "DefTransitiveClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpTrans of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:664</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(Tr(X) \226\159\183 (\226\136\128(y:Class)((y \226\136\136 X) \226\134\146 (y \226\138\134 X))))",
   [rel_entry "DefTransitiveClass", ("ord-pred.html", "Ordinal Predicate Ord (TpOrd)")]),

  ("ord-pred.html", "Ord", "\\mathrm{Ord}", "Ordinal Class Predicate (Ord, AST Constructor: TpOrd)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Ord(X)</code> asserting that <code>X</code> is transitive and all its elements are transitive (Entry " ^ ref_entry "DefOrdinalClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpOrd of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:670</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(Ord(X) \226\159\183 (Tr(X) \226\136\167 (\226\136\128(y:Class)((y \226\136\136 X) \226\134\146 Tr(y)))))",
   [rel_entry "DefOrdinalClass", ("on-const.html", "Ordinal Class On (CpOn)")]),

  ("on-const.html", "On", "\\mathrm{On}", "Class of All Ordinals Constant (On, AST Constructor: CpOn)", "Functional Symbol (0-ary Class Constant)", "Class.Expression (0-ary)   |   Class",
   "0-ary class constant <code>On = {x | Ord(x)}</code> denoting the proper class of all ordinal sets (Entry " ^ ref_entry "DefClassOfOrdinals" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpOn</code> in <code>Class_p</code> (<code>typetheory.ML:557</code>). 0-ary constant taking no arguments.</p>",
   "On = {x | Ord(x)}",
   [rel_entry "DefClassOfOrdinals", ("ord-pred.html", "Ordinal Predicate Ord (TpOrd)")]),

  ("bigunion-op.html", "\226\139\131", "\\bigcup", "Unary Class Union Functional Symbol (\226\139\131, AST Constructor: CpUnion)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary union functional symbol <code>\226\139\131X = {z | \226\136\131(y:Class)((z\226\136\136y) \226\136\167 (y\226\136\136X))}</code> (Entries " ^ ref_entry "RulClassComprehension" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpUnion of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:570</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\226\139\131X = {z | \226\136\131(y:Class)((z \226\136\136 y) \226\136\167 (y \226\136\136 X))})",
   [rel_entry "DefUnaryUnion", rel_entry "DefBinaryUnion"]),

  ("biginter-op.html", "\226\139\130", "\\bigcap", "Unary Class Intersection Functional Symbol (\226\139\130, AST Constructor: CpInter)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary intersection functional symbol <code>\226\139\130X = {z | \226\136\128(y:Class)((y\226\136\136X) \226\134\146 (z\226\136\136y))}</code> (Entry " ^ ref_entry "DefUnaryIntersection" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpInter of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:569</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\226\139\130X = {z | \226\136\128(y:Class)((y \226\136\136 X) \226\134\146 (z \226\136\136 y))})",
   [rel_entry "DefUnaryIntersection", ("bigunion-op.html", "Unary Union \226\139\131 (CpUnion)")]),

  ("binunion-op.html", "\226\136\170", "\\cup", "Binary Class Union Functional Symbol (\226\136\170, AST Constructor: CpBinUnion)", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary class union functional symbol <code>A \226\136\170 B = {x | (x\226\136\136A) \226\136\168 (x\226\136\136B)}</code> (Entry " ^ ref_entry "DefBinaryUnion" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpBinUnion of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:568</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\170 B) = {x | (x \226\136\136 A) \226\136\168 (x \226\136\136 B)})",
   [rel_entry "DefBinaryUnion", ("bininter-op.html", "Binary Intersection \226\136\169 (CpBinInter)")]),

  ("bininter-op.html", "\226\136\169", "\\cap", "Binary Class Intersection Functional Symbol (\226\136\169, AST Constructor: CpBinInter)", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary class intersection functional symbol <code>A \226\136\169 B = {x | (x\226\136\136A) \226\136\167 (x\226\136\136B)}</code> (Entry " ^ ref_entry "DefBinaryIntersection" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpBinInter of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:567</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\169 B) = {x | (x \226\136\136 A) \226\136\167 (x \226\136\136 B)})",
   [rel_entry "DefBinaryIntersection", ("binunion-op.html", "Binary Union \226\136\170 (CpBinUnion)")]),

  ("dom-op.html", "Dom", "\\mathrm{Dom}", "Domain Functional Symbol (Dom, AST Constructor: CpDom)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary functional symbol <code>Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}</code> returning the domain class of relation <code>F</code> (Entry " ^ ref_entry "DefBigDomain" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpDom of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:560</code>). Takes one class argument <code>F : Class</code>.</p>",
   "Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}",
   [rel_entry "DefBigDomain", ("valof-op.html", "Value Operator valOf (CpValOf)")]),

  ("valof-op.html", "valOf  /  F(x)", "\\mathrm{valOf}(F, x)", "Class Relation Evaluation Functional Symbol (valOf, AST Constructor: CpValOf)", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>F(x) = \226\139\131{y | (x,y) \226\136\136 F}</code> evaluating a class relation/family <code>F</code> at argument <code>x</code> (Entry " ^ ref_entry "DefDependentConditional" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpValOf of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:566</code>). Takes two class arguments <code>(F : Class, x : Class)</code>.</p>",
   "F(x) = \226\139\131{y | (x,y) \226\136\136 F}",
   [rel_entry "DefValueAtArg", ("dom-op.html", "Domain Dom (CpDom)")]),

  ("image-op.html", "f[A]", "f[A]", "Relational Image Functional Symbol (f[A], AST Constructor: CpImage)", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>f[A] = {y | \226\136\131(x\226\136\136A)(y = f(x))}</code> returning the image of class <code>A</code> under <code>f</code> (Entry " ^ ref_entry "DefValueAtArg" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpImage of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:563</code>). Takes two class arguments <code>(f : Class, A : Class)</code>.</p>",
   "f[A] = {y | \226\136\131(x \226\136\136 A)(y = f(x))}",
   [rel_entry "DefRelationalImage", ("valof-op.html", "Value Operator valOf (CpValOf)")]),

  ("singleton-op.html", "{a}", "\\{a\\}", "Singleton Class Functional Symbol ({a}, AST Constructor: CpSingleton)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary functional symbol <code>{a} = {x | (a set) \226\134\146 (x = a)}</code> (Entry " ^ ref_entry "DefSingletonSet" ^ "). Clicking <code>{</code> or <code>}</code> in a 1-element brace expression <code>{a}</code> navigates to this page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpSingleton of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:561</code>). Takes one class argument <code>a : Class</code>.</p>",
   "{a} = {x | (a set) \226\134\146 (x = a)}",
   [rel_entry "DefSingletonSet", ("singleton-pred.html", "Singleton Predicate singleton (TpSingleton)"), ("upair-op.html", "Unordered Pair {a,b} (CpUPair)")]),

  ("singleton-pred.html", "singleton", "\\mathrm{singleton}", "Singleton Class Predicate (singleton, AST Constructor: TpSingleton)", "Predicate Symbol (Unary Postfix Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary postfix predicate symbol <code>(s singleton) \226\159\183 \226\136\131(y:Class)((y set) \226\136\167 (s = {y}))</code> (Entry " ^ ref_entry "DefIsSingleton" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSingleton of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:672</code>). Printed in postfix notation <code>(s singleton)</code> by <code>03_printers.ML</code>. Takes one class term argument <code>s : Class.Expression</code> to form a formula <code>(s singleton) : Fm</code>.</p>",
   "\226\136\128(s:Class)((s singleton) \226\159\183 (\226\136\131(y:Class)((y set) \226\136\167 (s = {y}))))",
   [rel_entry "DefIsSingleton", ("singleton-op.html", "Singleton Operator {a} (CpSingleton)")]),

  ("upair-op.html", "{a, b}", "\\{a, b\\}", "Unordered Pair Functional Symbol ({a, b}, AST Constructor: CpUPair)", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>{a, b} = {a} \226\136\170 {b}</code> (Entry " ^ ref_entry "DefUnorderedPair" ^ "). Clicking <code>{</code> or <code>}</code> in a 2-element pair expression <code>{a, b}</code> navigates to this page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpUPair of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:564</code>). Takes two class arguments <code>(a : Class, b : Class)</code>.</p>",
   "{a, b} = {a} \226\136\170 {b}",
   [rel_entry "DefUnorderedPair", rel_entry "DefPairfulClass"]),

  ("opair-op.html", "(a, b)", "(a, b)", "Ordered Class-Pair Functional Symbol ((A, B), AST Constructors: CpOPair in 3.76 vs. CpKuratowskiPair in 3.52)", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary ordered pair notation: in Entry <code>DefDunaevOrderedPair</code> (3.76, <code>CpOPair</code>), denotes the 3-layer marker-tagged Dunaev class pair <code>D_mark(A, B) = M_3(A, 1) \226\136\170 M_3(B, 2)</code> supporting arbitrary proper classes; in Entry <code>DefKuratowskiPair</code> (3.52, <code>CpKuratowskiPair</code>), denotes the classical Kuratowski set pair <code>K(a, b) = {{a, a}, {a, b}}</code> (injective only when <code>Set(a) \226\136\167 Set(b)</code>).",
   "<p><strong>Distinguishing the Three Ordered-Pair Constructors in Obelisk:</strong></p>" ^
   "<ul>" ^
   "<li><strong>1. 3-Layer Marker-Tagged Dunaev Class Pair (<code>CpOPair</code>, Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>)</strong>: Defined for arbitrary classes <code>A, B : Class</code> using purely unordered set braces (<code>CpSingleton</code>, <code>CpUPair</code>) via <code>S_3(a) = {{{a}}}</code>, <code>M_3(A, n) = {{0, n}} \226\136\170 {{S_3(a), n} | a \226\136\136 A}</code>, and <code>D_mark(A, B) = M_3(A, 1) \226\136\170 M_3(B, 2)</code>. Its empty-pair value is nonempty: <code>D_mark(0, 0) = {{0, 1}, {0, 2}} \226\137\160 \226\136\133</code>, and for proper class <code>V</code> and <code>\226\136\133</code>, <code>pr1(D_mark(V, \226\136\133)) = V</code> and <code>pr2(D_mark(V, \226\136\133)) = \226\136\133</code> (Entries " ^ ref_entry "ThmDunaevFirstProjection" ^ ", " ^ ref_entry "ThmDunaevSecondProjection" ^ "). Used as the pair constructor in binary relations, <code>Dom</code>, <code>valOf</code>, and <code>\206\163/\206\160</code> models.</li>" ^
   "<li><strong>2. Kuratowski Set Pair (<code>CpKuratowskiPair</code>, Entry " ^ ref_entry "DefKuratowskiPair" ^ " <code>3.52</code>)</strong>: Defined by <code>K(a, b) = {{a, a}, {a, b}}</code>. Requires explicit sethood guards <code>Set(a) \226\136\167 Set(b)</code> to recover components injectively (collapses on proper classes since <code>{V} = \226\136\133</code>), and satisfies <code>K(0, 0) = {{0}} = {1} \226\137\160 \226\136\133</code>.</li>" ^
   "<li><strong>3. Book Recursive Class Pair (<code>070_ordered_pair.tex</code>, <code>P_rec</code>)</strong>: Satisfies <code>P_rec(A, B) = {P_rec(0, a) | a \226\136\136 A} \226\136\170 {P_rec(1, b) | b \226\136\136 B}</code> with empty-pair value <code>P_rec(0, 0) = \226\136\133</code>.</li>" ^
   "</ul>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A, B) = (mark(A, 1) \226\136\170 mark(B, 2)))",
   [rel_entry "DefDunaevOrderedPair", rel_entry "DefKuratowskiPair", ("mark-op.html", "List Tagging mark (Entries 3.51 &amp; 3.76)"), ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

  ("set-valued-pred.html", "set-valued", "\\text{set-valued}", "Set-Valued Relation Predicate (set-valued, AST Constructor: TpSetValued)", "Predicate Symbol (Unary Postfix Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary hyphenated postfix predicate symbol <code>(F set-valued) \226\159\183 \226\136\128(x:Class)(x \226\136\136 Dom(F) \226\128\148\226\134\146 (F(x) set))</code> (Entry " ^ ref_entry "DefIsSetValued" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSetValued of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:675</code>). Printed in postfix syntax <code>(F set-valued)</code> as a single hyphenated predicate symbol taking one class term <code>F : Class.Expression</code> and producing a formula in <code>Fm</code>.</p>",
   "\226\136\128(F:Class)((F set-valued) \226\159\183 (\226\136\128(x:Class)((x \226\136\136 Dom(F)) \226\128\148\226\134\146 (F(x) set))))",
   [rel_entry "DefIsSetValued", ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("concentrated-pred.html", "concentrated set values", "\\mathsf{concentrated\\ set\\ values}", "Concentrated Set Values Multi-Word Predicate Symbol (concentrated set values, AST Constructor: TpConcentrated)", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Single indivisible multi-word unary postfix predicate symbol <code>(F concentrated set values)</code> asserting that for every <code>x \226\136\136 Dom(F)</code>, if <code>F(x)</code> is a set then the fiber <code>{y | (x,y)\226\136\136F}</code> is a singleton (Entry " ^ ref_entry "DefHasConcentratedValues" ^ ").",
   "<p><strong>SML AST Constructor &amp; Multi-Word Symbol Architecture:</strong> <code>HP (TpConcentrated of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:673</code>), printed by <code>03_printers.ML:2501</code> as <code>(F concentrated set values)</code>. In formal mathematical logic, a <strong>predicate symbol</strong> of arity 1 is an atomic syntactic formation operator of syntactic type <code>Class.Expression \226\134\146 Fm</code>; even though its surface notation contains whitespace between three English words, <code>concentrated set values</code> is <strong>one single unary predicate symbol</strong> (NOT three separate symbols, and the word <code>set</code> inside it is part of this predicate symbol's name, not the standalone sethood predicate <code>TpSet</code>).</p>",
   "\226\136\128(F:Class)((F concentrated set values) \226\159\183 (\226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) set)) \226\128\148\226\134\146 ({y | (x,y) \226\136\136 F} singleton))))",
   [rel_entry "DefHasConcentratedValues", rel_entry "DefFamily", ("flat-pred.html", "Flat Proper Values Predicate flat proper values (TpFlat)"), ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("flat-pred.html", "flat proper values", "\\mathsf{flat\\ proper\\ values}", "Flat Proper Values Multi-Word Predicate Symbol (flat proper values, AST Constructor: TpFlat)", "Predicate Symbol (Unary Multi-Word Postfix Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Single indivisible multi-word unary postfix predicate symbol <code>(F flat proper values)</code> asserting that proper-class fibers of <code>F</code> are stored directly via their elements (Entry " ^ ref_entry "DefFlatValues" ^ ").",
   "<p><strong>SML AST Constructor &amp; Multi-Word Symbol Architecture:</strong> <code>HP (TpFlat of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:672</code>), printed by <code>03_printers.ML:2502</code> as <code>(F flat proper values)</code>. Just like <code>concentrated set values</code>, the three-word phrase <code>flat proper values</code> is <strong>one single unary postfix predicate symbol</strong> of syntactic signature <code>Class.Expression \226\134\146 Fm</code> (and semantic signature <code>Class \226\134\146 Bool</code>), not three separate tokens (the word <code>proper</code> inside it is part of this single symbol's name, not a separate invocation of <code>TpProper</code>).</p>",
   "\226\136\128(F:Class)((F flat proper values) \226\159\183 (\226\136\128(x:Class)(((x \226\136\136 Dom(F)) \226\136\167 (F(x) proper)) \226\128\148\226\134\146 (\226\136\128(y:Class)(((x,y) \226\136\136 F) \226\159\183 (y \226\136\136 F(x)))))))",
   [rel_entry "DefFlatValues", rel_entry "DefFamily", ("concentrated-pred.html", "Concentrated Set Values Predicate concentrated set values (TpConcentrated)"), ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("family-pred.html", "family  /  Family", "\\mathrm{family}", "Set-and-Class-Valued Family Predicate (family, AST Constructor: TpFamily)", "Predicate Symbol (Unary Postfix Class Predicate / Conglomerate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary postfix predicate symbol <code>(F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values))</code> (Entry " ^ ref_entry "DefFamily" ^ "), defining a unified set-and-class-valued family in terms of the two multi-word unary postfix predicate symbols <code>concentrated set values</code> (<code>TpConcentrated</code>) and <code>flat proper values</code> (<code>TpFlat</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFamily of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:674</code>), printed in postfix notation <code>(F family)</code>. Takes one class term argument <code>F : Class.Expression</code> to construct the formula <code>(F family) : Fm</code>.</p>",
   "\226\136\128(F:Class)((F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values)))",
   [rel_entry "DefFamily", ("class-func-pred.html", "Class-Function Predicate class-function (TpClassFunc)")]),

  ("class-func-pred.html", "class-function", "\\text{class-function}", "Class-Function Predicate (class-function, AST Constructor: TpClassFunc)", "Predicate Symbol (Unary Postfix Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary hyphenated postfix predicate symbol <code>(F class-function) \226\159\183 ((F family) \226\136\167 (F set-valued))</code> (Entry " ^ ref_entry "DefClassFunction" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpClassFunc of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:676</code>), printed in postfix syntax <code>(F class-function)</code>. Takes one class term argument <code>F : Class.Expression</code> to construct a formula in <code>Fm</code>.</p>",
   "\226\136\128(F:Class)((F class-function) \226\159\183 ((F family) \226\136\167 (F set-valued)))",
   [rel_entry "DefClassFunction", ("func-pred.html", "Set-Sized Function Predicate function (TpFunc)")]),

  ("injective-pred.html", "injective", "\\mathrm{injective}", "Injective Class-Function Predicate (injective, AST Constructor: TpInjective)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate asserting that <code>F</code> is a class-function that is one-to-one on <code>Dom(F)</code> (Entry " ^ ref_entry "DefInjectiveClassFunction" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpInjective of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:677</code>). Takes one class argument <code>F : Class</code>.</p>",
   "\226\136\128(F:Class)((F injective) \226\159\183 ((F class-function) \226\136\167 \226\136\128(x:Class)\226\136\128(y:Class)(((x \226\136\136 Dom(F)) \226\136\167 ((y \226\136\136 Dom(F)) \226\136\167 (F(x) = F(y)))) \226\128\148\226\134\146 (x = y))))",
   [rel_entry "DefInjectiveClassFunction", ("class-func-pred.html", "Class-Function class-function (TpClassFunc)"), ("card-leq-pred.html", "Cardinality Order \226\170\175 (TpLessEq)")]),

  ("func-pred.html", "function  /  Func", "\\mathrm{function}", "Set-Sized Function Predicate (function, AST Constructor: TpFunc)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary postfix predicate symbol <code>(f function) \226\159\183 ((f class-function) \226\136\167 (f set))</code> (Entry " ^ ref_entry "DefSetFunction" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFunc of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:678</code>), printed in postfix notation <code>(f function)</code>.</p>",
   "\226\136\128(f:Class)((f function) \226\159\183 ((f class-function) \226\136\167 (f set)))",
   [rel_entry "DefSetFunction", ("class-func-pred.html", "Class-Function class-function (TpClassFunc)")]),

  ("semi-singleton-pred.html", "semi-singleton", "\\text{semi-singleton}", "Semi-Singleton Class Predicate (semi-singleton, Entry " ^ ref_entry "DefSemiSingleton" ^ ")", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate asserting that class <code>X</code> has at most one element: <code>\226\136\128(u\226\136\136X)\226\136\128(v\226\136\136X)(u=v)</code> (Entry " ^ ref_entry "DefSemiSingleton" ^ ").",
   "<p><strong>SML AST Constructor:</strong> Defined unary class predicate in Entry " ^ ref_entry "DefSemiSingleton" ^ " (<code>SemiSingleton_def_entry</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(s:Class)((s semi-singleton) \226\159\183 \226\136\128(u:Class)\226\136\128(v:Class)(((u \226\136\136 s) \226\136\167 (v \226\136\136 s)) \226\128\148\226\134\146 (u = v)))",
   [rel_entry "DefSemiSingleton", ("sss-pred.html", "Semi-Singleton Subclass sss (Entry " ^ ref_entry "DefSemiSingletonSubclass" ^ ")")]),

  ("sss-pred.html", "sss", "\\mathrm{sss}", "Semi-Singleton Subclass Relation (sss, Entry " ^ ref_entry "DefSemiSingletonSubclass" ^ ")", "Predicate Symbol (Binary Class Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool",
   "Binary relation <code>s sss t</code> used to uniformly encode both set-valued and proper-class-valued fibers in lambda families (Entries " ^ ref_entry "RulClassComprehension" ^ ").",
   "<p><strong>SML AST Constructor:</strong> Defined binary class predicate in Entry " ^ ref_entry "DefSemiSingletonSubclass" ^ " (<code>Sss_def_entry</code>). Takes two class arguments <code>(s : Class, t : Class)</code>.</p>",
   "(s sss A) \226\159\183 ((s semi-singleton) \226\136\167 (s \226\138\134 A))",
   [rel_entry "DefSemiSingletonSubclass", rel_entry "ThmFamilyEvaluation"]),

  ("card-leq-pred.html", "\226\170\175", "\\preceq", "Cardinality Injection Order Predicate (\226\170\175, AST Constructor: TpLessEq)", "Predicate Symbol (Binary Class Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool",
   "Binary cardinality preorder <code>A \226\170\175 B</code> asserting existence of an injective class-function from <code>A</code> into <code>B</code> (Entry " ^ ref_entry "DefPiPredicateModel" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpLessEq of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:681</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\170\175 B) \226\159\183 \226\136\131(f:Class)((f injective) \226\136\167 ((A \226\138\134 Dom(f)) \226\136\167 (f[A] \226\138\134 B))))",
   [rel_entry "DefCardLessEq", ("card-lt-pred.html", "Strict Cardinality Order \226\137\186 (TpLess)"), ("card-op.html", "Cardinality Operator |C| (CpCard)")]),

  ("card-lt-pred.html", "\226\137\186", "\\prec", "Strict Cardinality Order Predicate (\226\137\186, AST Constructor: TpLess)", "Predicate Symbol (Binary Class Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool",
   "Binary strict cardinality relation <code>(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)</code> (Entry " ^ ref_entry "DefCardLess" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpLess of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:680</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)",
   [rel_entry "DefCardLess", ("card-leq-pred.html", "Cardinality Order \226\170\175 (TpLessEq)")]),

  ("card-op.html", "|C|", "|C|", "Cardinality Functional Symbol (|C|, AST Constructor: CpCard)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary functional symbol <code>|C| = \226\139\130{w | (w\226\136\136On) \226\136\167 (C \226\170\175 w)}</code> mapping a class <code>C</code> to its initial ordinal cardinal (Entry " ^ ref_entry "DefCardinality" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpCard of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:571</code>). Takes one class argument <code>C : Class</code>. Vertical bars <code>|C|</code> outside comprehension braces resolve to this functional symbol.</p>",
   "|C| = \226\139\130{w | (w \226\136\136 On) \226\136\167 (C \226\170\175 w)}",
   [rel_entry "DefCardinality", ("card-pred.html", "Cardinal Predicate Card (TpCard)")]),

  ("card-pred.html", "Card", "\\mathrm{Card}", "Cardinal Class Predicate (Card, AST Constructor: TpCard)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)</code> asserting that <code>K</code> is the cardinality of some class (Entry " ^ ref_entry "ThmOmegaInOrdinals" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpCard of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:671</code>). Takes one class argument <code>K : Class</code>.</p>",
   "Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)",
   [rel_entry "DefIsCardinal", ("card-op.html", "Cardinality Operator |C| (CpCard)")]),

  ("hereditary-pred.html", "Hereditary", "\\mathrm{Hereditary}", "Hereditary Class Predicate (Hereditary, AST Constructor: TpHereditary)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)</code> asserting closure under subsets (Entry " ^ ref_entry "DefHereditaryClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpHereditary of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:665</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)",
   [rel_entry "DefHereditaryClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("powerful-pred.html", "Powerful", "\\mathrm{Powerful}", "Power-Closed Class Predicate (Powerful, AST Constructor: TpPowerful)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)</code> asserting closure under power sets (Entry " ^ ref_entry "DefPowerfulClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpPowerful of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:666</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)",
   [rel_entry "DefPowerfulClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("pairful-pred.html", "Pairful", "\\mathrm{Pairful}", "Pair-Closed Class Predicate (Pairful, AST Constructor: TpPairful)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)</code> asserting closure under unordered pairs (Entry " ^ ref_entry "DefPairfulClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpPairful of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:667</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)",
   [rel_entry "DefPairfulClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("tight-pred.html", "Tight", "\\mathrm{Tight}", "Replacement-Closed Class Predicate (Tight, AST Constructor: TpTight)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Tight(U)</code> asserting closure of <code>U</code> under images of class-functions (Entry " ^ ref_entry "DefTightClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpTight of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:668</code>). Takes one class argument <code>U : Class</code>.</p>",
   "\226\136\128(U:Class)(Tight(U) \226\159\183 \226\136\128(f:Class)((f class-function) \226\128\148\226\134\146 \226\136\128(x:Class)(((x \226\136\136 U) \226\136\167 (x \226\138\134 Dom(f))) \226\128\148\226\134\146 (f[x] \226\136\136 U))))",
   [rel_entry "DefTightClass", ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("universe-pred.html", "universe", "\\mathrm{universe}", "Grothendieck-Tarski Universe Predicate (universe, AST Constructor: TpUniverse)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary postfix predicate symbol <code>(U universe) \226\159\183 (Tr(U) \226\136\167 Hereditary(U) \226\136\167 Powerful(U) \226\136\167 Pairful(U) \226\136\167 Tight(U))</code> (Entries " ^ ref_entry "DefGrothendieckUniverse" ^ ", " ^ ref_entry "AxmTarskiUniverses" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpUniverse of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:663</code>), printed in postfix notation <code>(U universe)</code>.</p>",
   "\226\136\128(U:Class)((U universe) \226\159\183 (Tr(U) \226\136\167 (Hereditary(U) \226\136\167 (Powerful(U) \226\136\167 (Pairful(U) \226\136\167 Tight(U))))))",
   [rel_entry "DefGrothendieckUniverse", rel_entry "AxmTarskiUniverses"]),

  ("mark-op.html", "mark", "\\mathrm{mark}", "Dunaev Class-List Tagging Functional Symbol (mark, Entries " ^ ref_entry "DefClassLists" ^ " &amp; " ^ ref_entry "DefDunaevOrderedPair" ^ ")", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary tagging operator tagging elements of an arbitrary class <code>A</code> with index <code>n</code> so proper classes can be paired: in canonical 3-layer unordered-set form (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>), <code>M_3(A, n) = {{0, n}} \226\136\170 {{{{{a}}}, n} | a \226\136\136 A}</code>; in schematic 2-layer list form (Entry " ^ ref_entry "DefClassLists" ^ " <code>3.51</code>), <code>mark(A, n) = {{0, n}} \226\136\170 {({{{a}}, n}:Class) | a \226\136\136 A}</code>.",
   "<p><strong>Canonical 3-Layer Unordered-Set Payload (<code>3.76</code>) vs. Schematic List Overview (<code>3.51</code>):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Canonical 3-Layer Unordered Payload (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>)</strong>: Uses only unordered set braces <code>S_3(a) = {{{a}}}</code> and <code>M_3(A, n) = {{0, n}} \226\136\170 {{S_3(a), n} | a \226\136\136 A}</code> so that the 3-layer singleton <code>S_3(a)</code> (rank \226\137\165 3) never collides with <code>0 = \226\136\133</code> or tags <code>1 = {0}</code>, <code>2 = {1}</code>.</li>" ^
   "<li><strong>Schematic List Entry (Entry " ^ ref_entry "DefClassLists" ^ " <code>3.51</code>)</strong>: Introduces <code>mark</code>, <code>pr1</code>, and <code>pr2</code> for finite lists of proper classes before <code>3.76</code>&ndash;<code>3.78</code> expand the primitive unordered-set encoding verified by the kernel.</li>" ^
   "</ul>",
   "\226\136\128(A:Class)\226\136\128(n:Class)(mark(A, n) = ({{0, n}} \226\136\170 {{{{{a}}}, n} | a \226\136\136 A}))",
   [rel_entry "DefClassLists", rel_entry "DefDunaevOrderedPair", ("opair-op.html", "Ordered Pair (A,B) (CpOPair vs. CpKuratowskiPair)"), ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

  ("pr1-op.html", "pr1", "\\mathrm{pr}_1", "First Class-Pair Projection Functional Symbol (pr1, Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " &amp; " ^ ref_entry "ThmDunaevFirstProjection" ^ ")", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary functional symbol <code>pr1(L) = {a | {{{{a}}}, 1} \226\136\136 L}</code> extracting the first component of a 3-layer marker-tagged Dunaev class-pair (Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>, " ^ ref_entry "ThmDunaevFirstProjection" ^ " <code>3.77</code>).",
   "<p><strong>SML AST Constructor &amp; Proper-Class Examples:</strong> Decodes the tag-<code>1</code> unordered payload sets <code>{S_3(a), 1} = {{{{a}}}, {\226\136\133}}</code> from <code>D_mark(A, B)</code>. Holds unconditionally for arbitrary classes <code>A, B : Class</code>, including proper-class and empty components: <code>pr1(D_mark(V, \226\136\133)) = V</code> and <code>pr1(D_mark(\226\136\133, V)) = \226\136\133</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)({a | {{{{a}}}, {\226\136\133}} \226\136\136 (A, B)} = A)",
   [rel_entry "ThmDunaevFirstProjection", rel_entry "DefDunaevOrderedPair", ("pr2-op.html", "Second Projection pr2 (Entry " ^ ref_entry "ThmDunaevSecondProjection" ^ ")")]),

  ("pr2-op.html", "pr2", "\\mathrm{pr}_2", "Second Class-Pair Projection Functional Symbol (pr2, Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " &amp; " ^ ref_entry "ThmDunaevSecondProjection" ^ ")", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Unary functional symbol <code>pr2(L) = {b | {{{{b}}}, 2} \226\136\136 L}</code> extracting the second component of a 3-layer marker-tagged Dunaev class-pair (Entries " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>, " ^ ref_entry "ThmDunaevSecondProjection" ^ " <code>3.78</code>).",
   "<p><strong>SML AST Constructor &amp; Proper-Class Examples:</strong> Decodes the tag-<code>2</code> unordered payload sets <code>{S_3(b), 2} = {{{{b}}}, {{\226\136\133}}}</code> from <code>D_mark(A, B)</code>. Holds unconditionally for arbitrary classes <code>A, B : Class</code>, including proper-class and empty components: <code>pr2(D_mark(V, \226\136\133)) = \226\136\133</code> and <code>pr2(D_mark(\226\136\133, V)) = V</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)({b | {{{{b}}}, {\226\136\133, {\226\136\133}}} \226\136\136 (A, B)} = B)",
   [rel_entry "ThmDunaevSecondProjection", rel_entry "DefDunaevOrderedPair", ("pr1-op.html", "First Projection pr1 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

   ("nat-model-pred.html", "NatModel", "\\mathsf{NatModel}", "Set-Theoretic Natural Number Model Predicate (NatModel, AST Constructor: TpSymbol (\"NatModel\", false, ...))", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
    "Unary predicate <code>NatModel(M) \226\159\183 ((\226\136\133\226\136\136M) \226\136\167 \226\136\128(n:Class)((n\226\136\136M)\226\134\146((n\226\136\170{n})\226\136\136M)))</code> characterizing a set-theoretic model of natural numbers (Entry " ^ ref_entry "DefNaturalNumberModels" ^ ").",
    "<p><strong>Formal Conservative Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>NatModel(M) \226\159\183 ((\226\136\133\226\136\136M) \226\136\167 \226\136\128(n:Class)((n\226\136\136M)\226\134\146((n\226\136\170{n})\226\136\136M)))</code>. Registered via <code>KernelDefinitions</code>.</p>",
    "NatModel(M) \226\159\183 ((\226\136\133 \226\136\136 M) \226\136\167 \226\136\128(n:Class)((n \226\136\136 M) \226\134\146 ((n \226\136\170 {n}) \226\136\136 M)))",
    [rel_entry "DefNaturalNumberModels", ("ind-pred.html", "Inductive Predicate Ind (TpInd)"), ("omega-const.html", "Smallest Inductive Ordinal \207\137 (CpOmega)")]),

  ("ind-pred.html", "Ind", "\\mathrm{Ind}", "Successor-Inductive Class Predicate (Ind, AST Constructor: TpInd)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Unary predicate <code>Ind(X) \226\159\183 ((\226\136\133\226\136\136X) \226\136\167 \226\136\128(a:Class)((a\226\136\136X)\226\134\146((a\226\136\170{a})\226\136\136X)))</code> expressing the narrowest Peano successor-inductive property (Entry " ^ ref_entry "DefInductiveClass" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpInd of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:669</code>). Takes one class argument <code>X : Class</code>.</p>",
   "Ind(X) \226\159\183 ((\226\136\133 \226\136\136 X) \226\136\167 \226\136\128(a:Class)((a \226\136\136 X) \226\134\146 ((a \226\136\170 {a}) \226\136\136 X)))",
   [rel_entry "DefInductiveClass", ("omega-const.html", "Smallest Inductive Ordinal \207\137 (CpOmega)")]),

  ("omega-const.html", "\207\137  /  Nat", "\\omega", "Smallest Successor-Inductive Ordinal Constant (\207\137, AST Constructor: CpOmega)", "Functional Symbol (0-ary Class Constant)", "Class.Expression (0-ary)   |   Class",
   "0-ary class constant <code>\207\137</code> defined as the intersection of all successor-inductive classes <code>Q</code> (Entry " ^ ref_entry "DefInductiveClass" ^ "), making <code>\207\137</code> both the smallest successor-inductive ordinal and the <code>\226\138\134</code>-minimal successor-inductive class.",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpOmega</code> in <code>Class_p</code> (<code>typetheory.ML:558</code>). 0-ary constant taking no arguments.</p>",
   "\226\136\128(x:Class)((x \226\136\136 \207\137) \226\159\183 \226\136\128(Q:Class)(Ind(Q) \226\134\146 (x \226\136\136 Q)))",
   [rel_entry "DefOmega", rel_entry "AxmOmegaIsSet", ("ind-pred.html", "Inductive Predicate Ind (TpInd)")]),

  ("class-if-then-else.html", "IF \240\157\155\153 THEN A ELSE B FI", "\\mathrm{IF}\\;\\psi\\;\\mathrm{THEN}\\;A\\;\\mathrm{ELSE}\\;B\\;\\mathrm{FI}", "Class Conditional Functional Symbol (IF..THEN..ELSE..FI, AST Constructor: CpIf)", "Functional Symbol (3-ary Mixfix Class Operator)", "Bool/Fm \195\151 Class \195\151 Class \226\134\146 Class",
   "3-ary mixfix class conditional <code>IF \240\157\155\153 THEN A ELSE B FI</code> defined by class comprehension (Entry " ^ ref_entry "DefClassConditional" ^ "). Clicking any of <code>IF</code>, <code>THEN</code>, <code>ELSE</code>, or <code>FI</code> navigates to this single symbol page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpIf of ('Truth_EXP * 'Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:562</code>). Takes 3 arguments: condition <code>\240\157\155\153 : Fm/Bool</code>, true-branch <code>A : Class</code>, and false-branch <code>B : Class</code>.</p>",
   "\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}",
   [rel_entry "DefClassConditional", ("simple-if.html", "Polymorphic Conditional simple_if (Entry " ^ ref_entry "DefSimpleConditional" ^ ")"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry " ^ ref_entry "DefDependentConditional" ^ ")")]),

  ("simple-if.html", "simple_if", "\\mathrm{simple\\_if}", "Polymorphic Non-Dependent Conditional Functional Symbol (simple_if, AST Constructor: EIf)", "Functional Symbol (Polymorphic Conditional Operator)", "(T : Type) \195\151 Bool \195\151 T \195\151 T \226\134\146 T",
   "Polymorphic non-dependent conditional <code>simple_if(T\226\130\145, b, t\226\130\129, t\226\130\130)</code> returning <code>t\226\130\129</code> when <code>b = \226\138\164</code> and <code>t\226\130\130</code> when <code>b = \226\138\165</code> (Entry " ^ ref_entry "DefSimpleConditional" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>EIf of (UCol * 'Truth_EXP * 'a * 'a)</code> in <code>typetheory.ML:806</code>. Takes target type <code>T\226\130\145 : Type</code>, boolean condition <code>b : Bool</code>, and branches <code>t\226\130\129, t\226\130\130 : T\226\130\145</code>.</p>",
   "(simple_if(T\226\130\145, \226\138\164, t\226\130\129, t\226\130\130) = t\226\130\129) \226\136\167 (simple_if(T\226\130\145, \226\138\165, t\226\130\129, t\226\130\130) = t\226\130\130)",
   [rel_entry "DefSimpleConditional", ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry " ^ ref_entry "DefDependentConditional" ^ ")")]),

  ("let-binder.html", "let v = t in \226\159\166\240\157\155\151\226\159\167", "\\mathbf{let}\\;v = t\\;\\mathbf{in}\\;\\varphi", "Explicit Substitution / Let-Binding Operator (let..in, AST Constructor: ELet)", "Binder (Explicit Substitution Operator)", "(v : Variable) \195\151 (t : A) \195\151 B \226\134\146 B",
   "Explicit substitution binder <code>let v = t in \226\159\166\240\157\155\151\226\159\167</code> binding variable <code>v</code> to value <code>t</code> inside <code>\240\157\155\151</code> (Entry " ^ ref_entry "DefMetaInstantiation" ^ ").",
   "<p><strong>SML AST Constructor:</strong> <code>ELet of (UCol * UCol * 'a * 'b LBound_id)</code> in <code>typetheory.ML:804</code>. <strong>Classification:</strong> Binder. Both <code>let</code> and <code>in</code> resolve to this explicit substitution binder.</p>",
   "\226\136\128(v:Variable)((\240\157\152\158, G \226\138\162 \226\128\185let \226\166\131v\226\166\132 = \226\159\166t\226\159\167 in \226\159\166\240\157\155\151\226\159\167\226\128\186) \226\159\183 (\240\157\152\158, G \226\138\162 \226\166\135\226\166\131v\226\166\132 \226\134\146 t\226\166\136\240\157\155\151))",
   [rel_entry "DefMetaInstantiation", ("hygiene-ffi-fv.html", "Free-For-Instantiation Guard FFI")]),

  ("in-let-kw.html", "in  (let v = t in e)", "\\mathbf{in}", "Body Delimiter of Explicit Substitution Binder (let v = t in e, AST Constructor: ELet)", "Binder Delimiter (Part of Explicit Substitution ELet)", "(v : Variable) \195\151 (t : A) \195\151 B \226\134\146 B",
   "Keyword <code>in</code> separating the variable binding <code>v = t</code> from the body expression in <code>let v = t in e</code> (Entry " ^ ref_entry "DefMetaInstantiation" ^ "). Note: set membership is always written with the Unicode symbol <code>\226\136\136</code> (<a href=\"in-pred.html\" class=\"sym-link\"><code>symbols/in-pred.html</code></a>).",
   "<p><strong>SML AST Constructor:</strong> Part of <code>ELet</code> in <code>typetheory.ML:804</code>. See <a href=\"let-binder.html\" class=\"sym-link\">Explicit Substitution Binder <code>let v = t in e</code></a>.</p>",
   "let v = t in \240\157\155\151",
   [("let-binder.html", "Explicit Substitution Binder let..in (ELet)"), rel_entry "DefMetaInstantiation"]),

  ("fst-op.html", "fst", "\\mathrm{fst}", "Dependent Pair First Projection Functional Symbol (fst, Entry " ^ ref_entry "DefSigmaModel" ^ ")", "Functional Symbol (Unary Projection Operator)", "\206\163(x:A), B(x) \226\134\146 A",
   "First projection functional symbol <code>fst(p)</code> for dependent pairs in <code>\206\163(x:A), B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Projection on dependent sum <code>\206\163</code> (Entry " ^ ref_entry "DefSigmaModel" ^ ") and Dunaev class-pair <code>pr1</code> (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ ").</p>",
   "fst((a, b)) = a",
   [("sigma-binder.html", "Dependent Sum \206\163 (Entry " ^ ref_entry "DefSigmaModel" ^ ")"), ("pr1-op.html", "Class-Pair First Projection pr1 (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ ")")]),

  ("snd-op.html", "snd", "\\mathrm{snd}", "Dependent Pair Second Projection Functional Symbol (snd, Entry " ^ ref_entry "DefSigmaModel" ^ ")", "Functional Symbol (Unary Projection Operator)", "p : \206\163(x:A), B(x) \226\134\146 B(fst(p))",
   "Second projection functional symbol <code>snd(p)</code> for dependent pairs in <code>\206\163(x:A), B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Projection on dependent sum <code>\206\163</code> (Entry " ^ ref_entry "DefSigmaModel" ^ ") and Dunaev class-pair <code>pr2</code> (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ").</p>",
   "snd((a, b)) = b",
   [("sigma-binder.html", "Dependent Sum \206\163 (Entry " ^ ref_entry "DefSigmaModel" ^ ")"), ("pr2-op.html", "Class-Pair Second Projection pr2 (Entry " ^ ref_entry "ThmDunaevFirstProjection" ^ ")")]),

  ("turnstile-derivability.html", "\226\138\162", "\\vdash", "Formal Derivability Turnstile Predicate Symbol (\226\138\162, AST Constructor: TpHolds)", "Predicate Symbol (Ternary Metatheoretic Derivability Judgment)", "Theory \195\151 Ctx \195\151 Fm \226\134\146 Bool",
   "Ternary metatheoretic derivability predicate <code>(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)</code> asserting that syntactic formula <code>\240\157\155\151 : Fm</code> is formally derivable in object theory <code>\240\157\152\158 : Theory</code> from hypothesis context <code>\206\147 : Ctx</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:682</code>). Takes 3 arguments: theory <code>\240\157\152\158 : Theory</code>, context <code>\206\147 : Ctx</code>, and formula <code>\240\157\155\151 : Fm</code>.</p>",
   "(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167",
   [rel_entry "AxmSoundnessOfFullTheory", rel_entry "DefMetaInstantiation", rel_entry "DefMetaGeneralisation", rel_entry "DefMetaConecessitation"]),

  ("fv-op.html", "FV", "\\mathrm{FV}", "Type-Qualified Free-Variables Metatheoretic Operator (Fm.FV, Ctx.FV, ClassTerm.FV, AST Constructor: CpFV / CpCtxFV)", "Functional Symbol (Metatheoretic Hygiene Operator)", "A.Expression \226\134\146 Class",
   "Type-qualified metatheoretic operator <code>Fm.FV(\240\157\155\153)</code>, <code>Ctx.FV(\206\147)</code>, <code>ClassTerm.FV(k)</code> returning the class of encoded variable names occurring free in a syntactic expression (note: the binary predicate <code>Fm.IFV(v, \240\157\155\153)</code> / <code>Ctx.IFV(v, \206\147)</code> is preferred over <code>x \226\136\136 Fm.FV(\240\157\155\153)</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpFV of 'Large_Obj_Term_EXPRESSION)</code> and <code>HC (CpCtxFV of 'Ctx_EXPRESSION)</code> in <code>Class_p</code> (<code>typetheory.ML:599-600</code>). Operates strictly on syntactic expressions (metalevel 1 side conditions), never on semantic <code>Class</code> or <code>Bool</code>.</p>",
   "Fm.FV(\240\157\155\153) , Ctx.FV(\206\147) , ClassTerm.FV(k)",
   [rel_entry "DefClassConditional", rel_entry "DefMetaGeneralisation", ("ifv-pred.html", "Binary Free-Variable Predicate IFV (Fm.IFV / Ctx.IFV)"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ifv-pred.html", "IFV", "\\mathrm{IFV}", "Binary Free-Variable Occurrence Predicate (Fm.IFV, Ctx.IFV, ClassTerm.IFV, AST Constructor: TpIFV / TpCtxIFV)", "Predicate Symbol (Metatheoretic Side-Condition Predicate)", "Variable \195\151 A.Expression \226\134\146 Fm (= Bool.Expression; evaluates to Bool)",
   "Metalevel-1 type-qualified binary syntactic hygiene predicate <code>Fm.IFV(v, \240\157\155\153)</code>, <code>Ctx.IFV(v, \206\147)</code>, <code>ClassTerm.IFV(v, k)</code> taking two arguments and asserting that variable <code>v</code> occurs free in the formula <code>\240\157\155\153</code>, context <code>\206\147</code>, or class term <code>k</code> (used instead of <code>x \226\136\136 Fm.FV(\240\157\155\153)</code>).",
   "<p><strong>SML AST Constructor:</strong> Stage 1a: <code>TpIFV of ('Variable_EXPRESSION * 'TERM)</code> and <code>TpCtxIFV of ('Variable_EXPRESSION * 'VALUE)</code> in <code>Truth_p</code> (<code>typetheory.ML:806-811</code>); Stage 1b: <code>HPIFV</code> / <code>HPCtxIFV</code>; Stage 1c: <code>FIFV</code> / <code>FCtxIFV : Variable.Expression * Large.Term.Expression ==&gt; Fm</code> (<code>02_globvars.ML:371-372</code>).</p>",
   "(\194\172Fm.IFV(v, \240\157\155\153)) , (\194\172Ctx.IFV(v, \206\147))",
   [rel_entry "DefClassConditional", rel_entry "DefMetaGeneralisation", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("ffi-pred.html", "FFI", "\\mathrm{FFI}", "Type-Qualified Free-For-Instantiation Hygiene Predicate (Fm.FFI, ClassTerm.FFI, AST Constructor: TpFFI)", "Predicate Symbol (Metatheoretic Side-Condition Predicate)", "X.Expression \195\151 Variable \195\151 Fm \226\134\146 Fm (= Bool.Expression; evaluates to Bool)",
   "Metalevel-1 type-qualified syntactic hygiene predicate <code>Fm.FFI((t:X.Expression), x, \240\157\155\151)</code> (qualified by <code>Fm.</code> when its 3rd surface argument is a formula, or <code>ClassTerm.FFI</code> when its 3rd surface argument is a class term) asserting that no free variable of term expression <code>t</code> becomes captured when substituted for free occurrences of variable <code>x</code> in <code>\240\157\155\151</code>.",
   "<p><strong>SML AST Constructor &amp; Argument Order:</strong> Stage 1a: <code>TpFFI of ('TERM * 'TERM * 'Variable_EXPRESSION)</code> in <code>Truth_p</code> (<code>typetheory.ML:798</code>); Stage 1b: <code>HPFFI = HP o TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Truth.Expre</code>; Stage 1c: <code>FFFI = Fm_id o EInject o HPFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==&gt; Fm</code> (<code>02_globvars.ML:278,370</code>), together with the surface-order wrapper <code>FFFI_Term_Variable_Term_Truth_Expression (t, x, \240\157\155\151) = FFFI (\240\157\155\151, t, x)</code> (<code>02_globvars.ML:414</code>). In the underlying constructor <code>TpFFI (\240\157\155\151, t, x)</code>, the 3 tuple slots are <code>(where_in = \240\157\155\151, with_what = t, instead_of = x)</code>, which the printer <code>dStr</code> (<code>03_printers.ML:2606</code>) projects to the 3-argument surface display <code>Fm.FFI((t:X.Expression), x, \240\157\155\151)</code>.</p>",
   "Fm.FFI((t:X.Expression), x, \240\157\155\151)",
   [rel_entry "RulForallInstantiation", rel_entry "RulExistsInstantiation", rel_entry "AxmMetaClassComprehension", ("ifv-pred.html", "Binary Free-Variable Predicate IFV")]),

  ("nfv-pred.html", "NFV", "\\mathrm{NFV}", "Non-Free-Variable Hygiene Predicate (NFV, AST Constructor: NFV)", "Predicate Symbol (Metatheoretic Side-Condition Predicate)", "Type \195\151 Variable \195\151 Fm \226\134\146 Fm (= Bool.Expression; evaluates to Bool)",
   "Metalevel-1 syntactic hygiene predicate <code>NFV(X, x, (\240\157\155\131:Fm))</code> asserting that variable <code>x</code> of sort <code>X</code> does not occur free in formula <code>\240\157\155\131 : Fm</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpNFV ...)</code> in <code>typetheory.ML</code>. Used as the +1 meta-theory side condition in quantifier abstraction rules (FI/FA/EI/EA).</p>",
   "NFV(X, x, (\240\157\155\131:Fm))",
   [rel_entry "RulForallAbstraction", rel_entry "RulExistsAbstraction", ("fv-op.html", "Free Variables Operator FV"), ("ffi-pred.html", "Free-For-Instantiation Predicate FFI")]),

  ("fresh-pred.html", "Fresh", "\\mathrm{Fresh}", "Variable Freshness Hygiene Predicate (Fresh)", "Predicate Symbol (Metatheoretic Side-Condition Predicate)", "Variable \195\151 A.Expression \226\134\146 Bool",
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
   "The propositions-as-types universe <code>Prop</code> in MKTD2-system, where each proposition <code>A : Prop</code> is a type whose inhabitants are constructive proof terms <code>p : A</code>.",
   "<p><strong>Semantics:</strong> In MKTD2-system (<code>nbg_compiler.ML</code>), logical connectives and quantifiers construct dependent types in <code>Prop</code>.</p>",
   "\206\160(A : Prop), A \226\134\146 A",
   [("bool-sort.html", "Semantic Truth-Value Type Bool"), ("fm-sort.html", "Syntactic Formula Sort Fm"), ("prf-sort.html", "Proof Sort Prf")]),

  ("lcewip-sort.html", "Term", "\\mathsf{Term}", "Polymorphic Term Sort (Term / Term.Expression, formerly LCEWIP)", "Metatheoretic AST Sorts", "Polymorphic Term Sort (Constructors: UTerm / TTerm_Expression / OpWoInPr)",
   "Polymorphic metatheoretic term sort <code>Term</code> (and its stored syntactic expression sort <code>Term.Expression</code>, formerly placeholder <code>LCEWIP</code>) for general large term expressions in <code>newchecker.ML</code> (such as <code>[t@Term.Expression]</code> in quantifier instantiation schemas).",
   "<p><strong>SML AST Representation:</strong> Represented by <code>UTerm</code> (<code>TTerm = hugf UTerm</code>, <code>TTerm_Expression = addexpr TTerm</code>) and <code>Large.Term.Expression</code> in <code>typetheory.ML</code> and <code>03_printers.ML</code>.</p>",
   "Term.Expression",
   [("expression-sort.html", "Parameterized Expression Sort .Expression"), ("type-sort.html", "Conglomerate Type Sort Type"), ("class-type.html", "Default Type Class")]),

  ("empty-list-const.html", "[]", "[\\,]", "Empty Hypothesis Context / Empty Class List Constant ([])", "Metatheoretic &amp; Structural Constant", "Ctx   |   Class",
   "Denotes the empty hypothesis context <code>[] : Ctx</code> in sequent judgments <code>(\240\157\152\158, [] \226\138\162 \240\157\155\151)</code> or the empty Dunaev class list <code>[] = \226\136\133</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>XCtx []</code> in <code>Ctx_p</code> (<code>typetheory.ML</code>) and empty list in Entry " ^ ref_entry "DefClassLists" ^ ".</p>",
   "(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167",
   [rel_entry "AxmSoundnessOfFullTheory", rel_entry "DefClassLists", ("ctx-sort.html", "Context Sort Ctx")]),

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

  ("model-const.html", "Model", "\\mathsf{Model}", "Inner Set Model Constant (Model)", "Functional Symbol (0-ary Class/Model Constant)", "Class",
   "Constant denoting a set model of the base theory constructed in metatheoretic consistency and reflection theorems.",
   "<p><strong>Semantics:</strong> Used in metatheoretic reflection and consistency entries.</p>",
   "Model",
   [rel_entry "AxmSoundnessOfFullTheory", ("theory-sort.html", "Theory Sort Theory")]),

  ("numeral-0.html", "0", "0", "Von Neumann Ordinal Numeral Zero (0 = \226\136\133)", "Functional Symbol (0-ary Ordinal Numeral Constant)", "Class",
   "The von Neumann ordinal zero <code>0 = \226\136\133</code>, base element of <code>\207\137</code> and initial index in Dunaev class-list marking (Entry " ^ ref_entry "DefNaturalNumberModels" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>0 = \226\136\133</code>.</p>",
   "0 = \226\136\133",
   [rel_entry "DefNaturalNumberModels", ("emptyset-const.html", "Empty Set \226\136\133"), ("numeral-1.html", "Ordinal Numeral 1")]),

  ("numeral-1.html", "1", "1", "Von Neumann Ordinal Numeral One (1 = 0 \226\136\170 {0})", "Functional Symbol (0-ary Ordinal Numeral Constant)", "Class",
   "The von Neumann ordinal one <code>1 = 0 \226\136\170 {0} = {\226\136\133}</code>, used as the first-component tag index in Dunaev ordered pairs <code>pr1</code> (Entries " ^ ref_entry "DefNaturalNumberModels" ^ ", " ^ ref_entry "DefDunaevOrderedPair" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>1 = 0 \226\136\170 {0}</code>.</p>",
   "1 = 0 \226\136\170 {0}",
   [rel_entry "DefNaturalNumberModels", rel_entry "DefDunaevOrderedPair", ("numeral-0.html", "Ordinal Numeral 0"), ("numeral-2.html", "Ordinal Numeral 2")]),

  ("numeral-2.html", "2", "2", "Von Neumann Ordinal Numeral Two (2 = 1 \226\136\170 {1})", "Functional Symbol (0-ary Ordinal Numeral Constant)", "Class",
   "The von Neumann ordinal two <code>2 = 1 \226\136\170 {1} = {0, 1}</code>, used as the second-component tag index in Dunaev ordered pairs <code>pr2</code> (Entries " ^ ref_entry "DefNaturalNumberModels" ^ ", " ^ ref_entry "DefDunaevOrderedPair" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>2 = 1 \226\136\170 {1}</code>.</p>",
   "2 = 1 \226\136\170 {1}",
   [rel_entry "DefNaturalNumberModels", rel_entry "DefDunaevOrderedPair", ("numeral-1.html", "Ordinal Numeral 1"), ("numeral-3.html", "Ordinal Numeral 3")]),

  ("numeral-3.html", "3", "3", "Von Neumann Ordinal Numeral Three (3 = 2 \226\136\170 {2})", "Functional Symbol (0-ary Ordinal Numeral Constant)", "Class",
   "The von Neumann ordinal three <code>3 = 2 \226\136\170 {2} = {0, 1, 2}</code> (Entry " ^ ref_entry "DefNaturalNumberModels" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefNaturalNumberModels" ^ "):</strong> <code>3 = 2 \226\136\170 {2}</code>.</p>",
   "3 = 2 \226\136\170 {2}",
   [rel_entry "DefNaturalNumberModels", ("numeral-2.html", "Ordinal Numeral 2"), ("omega-const.html", "Smallest Inductive Ordinal \207\137")]),

  ("theory-tau.html", "\240\157\152\171", "\\mathcal{T}", "Recursively Enumerable Base Object Theory Constant (\240\157\152\171, Tau)", "Metatheoretic Theory Constant", "Theory",
   "Constant <code>\240\157\152\171 : Theory</code> denoting the recursively enumerable base object theory, subtheory of the full Henkin completion <code>\240\157\152\141</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>Tau</code> in <code>Theory_p</code> (<code>typetheory.ML</code>). Governed by Entry " ^ ref_entry "AxmBaseSubtheoryOfFull" ^ ".</p>",
   "(\240\157\152\171, \206\147 \226\138\162 \240\157\155\151) \226\134\146 (\240\157\152\141, \206\147 \226\138\162 \240\157\155\151)",
   [rel_entry "AxmSoundnessOfFullTheory", rel_entry "AxmBaseSubtheoryOfFull", ("theory-fau.html", "Full Theory \240\157\152\141"), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-fau.html", "\240\157\152\141", "\\mathcal{F}", "Full Sound Henkin-Completed Object Theory Constant (\240\157\152\141, Fau)", "Metatheoretic Theory Constant", "Theory",
   "Constant <code>\240\157\152\141 : Theory</code> denoting the sound (non-r.e.) Henkin-completed full object theory satisfying reflection <code>(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>Fau</code> in <code>Theory_p</code> (<code>typetheory.ML</code>). Governed by Entry " ^ ref_entry "AxmSoundnessOfFullTheory" ^ ".</p>",
   "(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167",
   [rel_entry "AxmSoundnessOfFullTheory", rel_entry "DefMetaConecessitation", ("theory-tau.html", "Base Theory \240\157\152\171"), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-eau.html", "\240\157\152\140", "\\mathcal{E}", "Unspecified Elementary Metatheory Constant (\240\157\152\140, Eau)", "Metatheoretic Theory Constant", "Theory",
   "Constant <code>\240\157\152\140 : Theory</code> denoting the unspecified elementary metatheory ranging over <code>{I\206\163\226\130\129, PA, \240\157\152\171, NBG, MK}</code> in L\195\182b's theorem and G\195\182del's Second Incompleteness Theorem.",
   "<p><strong>SML AST Constructor:</strong> <code>Eau</code> in <code>Theory_p</code> (<code>typetheory.ML</code>). Governed by Entries " ^ ref_entry "ThmLoeb" ^ " and " ^ ref_entry "ThmSecondIncompleteness" ^ ".</p>",
   "\240\157\152\140 \226\136\136 {I\206\163\226\130\129, PA, \240\157\152\171, NBG, MK}",
   [rel_entry "ThmLoeb", rel_entry "ThmSecondIncompleteness", ("theory-tau.html", "Base Theory \240\157\152\171"), ("theory-sort.html", "Theory Sort Theory")]),

  ("theory-qau.html", "\240\157\152\152", "\\mathcal{Q}", "Auxiliary Formal Theory Constant (\240\157\152\152, Qau)", "Metatheoretic Theory Constant", "Theory",
   "Constant <code>\240\157\152\152 : Theory</code> denoting an auxiliary formal theory in metatheoretic derivations.",
   "<p><strong>SML AST Constructor:</strong> <code>Qau</code> in <code>Theory_p</code> (<code>typetheory.ML</code>).</p>",
   "\240\157\152\152 : Theory",
   [("theory-sort.html", "Theory Sort Theory"), ("theory-tau.html", "Base Theory \240\157\152\171")]),

  ("theory-wau.html", "\240\157\152\158", "\\mathcal{W}", "Schematic Formal Theory Variable (\240\157\152\158, Wau)", "Metatheoretic Theory Variable", "Theory",
   "Schematic variable <code>\240\157\152\158 : Theory</code> ranging over formal theories in metatheoretic inference rules and sequent judgments <code>(\240\157\152\158, G \226\138\162 \240\157\155\151)</code>.",
   "<p><strong>SML AST Representation:</strong> Theory metavariable <code>vW : Theory.Expression</code> in <code>foundations.ML</code>.</p>",
   "\226\136\128(\240\157\152\158 : Theory)\226\136\128(G : Ctx.Expression)\226\136\128(\240\157\155\151 : Fm)((\240\157\152\158, G \226\138\162 \240\157\155\151) \226\128\148\226\134\146 (\240\157\152\158, G \226\138\162 \240\157\155\151))",
   [rel_entry "DefMetaInstantiation", rel_entry "DefMetaGeneralisation", ("theory-sort.html", "Theory Sort Theory")]),

  ("ordered-pair.html", "opairK(a, b)", "\\mathrm{opairK}(a, b)", "Kuratowski Set-Level Ordered Pair Functional Symbol (opairK, Entry " ^ ref_entry "DefKuratowskiPair" ^ ")", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>opairK(a, b) = {{a, a}, {a, b}}</code> defining the classical Kuratowski set-level ordered pair (Entry " ^ ref_entry "DefKuratowskiPair" ^ " <code>3.52</code>), contrasted with the 3-layer marker-tagged Dunaev class pair <code>(A, B)</code> (Entry " ^ ref_entry "DefDunaevOrderedPair" ^ " <code>3.76</code>).",
   "<p><strong>SML AST Constructor &amp; Syntactic Type:</strong> Binary functional symbol of syntactic formation signature <code>Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression</code> (and semantic interpretation type <code>Class \195\151 Class \226\134\146 Class</code>) defined in Entry " ^ ref_entry "DefKuratowskiPair" ^ " (<code>3.52 DefKuratowskiPair</code>). While <code>opairK(a, b) = {{a, a}, {a, b}}</code> is injective when <code>(a set) \226\136\167 (b set)</code>, it collapses on proper classes (since <code>{V} = \226\136\133</code>); therefore Obelisk uses the 3-layer marker-tagged Dunaev ordered pair <code>(A, B)</code> (<a href=\"opair-op.html\" class=\"sym-link\"><code>symbols/opair-op.html</code></a>, Entry " ^ ref_entry "DefDunaevOrderedPair" ^ ") for general class pairs and relations.</p>",
   "\226\136\128(a:Class)\226\136\128(b:Class)(opairK(a, b) = {{a, a}, {a, b}})",
   [rel_entry "DefKuratowskiPair", rel_entry "DefDunaevOrderedPair", ("opair-op.html", "Dunaev Ordered Class-Pair (A, B) (CpOPair)"), ("upair-op.html", "Unordered Pair {a, b} (CpUPair)")]),

  ("tau-binder.html", "\207\132", "\\tau", "Bourbaki / Unspecified Choice Descriptor Binder (\207\132)", "Binder (Choice Descriptor Operator)", "(Variable \195\151 Fm) \226\134\146 Class",
   "Variable-binding choice descriptor <code>\207\132x. \240\157\155\151(x)</code> selecting a witness of <code>\240\157\155\151(x)</code> when one exists.",
   "<p><strong>Classification:</strong> Binder (variable-binding operator). Distinct symbol page from Hilbert's <code>\206\181</code> (<a href=\"eps-binder.html\" class=\"sym-link\"><code>symbols/eps-binder.html</code></a>) and definite description <code>\206\185</code> (<a href=\"iota-binder.html\" class=\"sym-link\"><code>symbols/iota-binder.html</code></a>).</p>",
   "(\226\136\131(x:Class)\240\157\155\151(x)) \226\134\146 \240\157\155\151(\207\132x. \240\157\155\151(x))",
   [("eps-binder.html", "Hilbert Choice Binder \206\181 (CpEps)"), ("iota-binder.html", "Definite Description Binder \206\185 (CpIota)")]),

  ("definitional-eq.html", "\226\137\161", "\\equiv", "Definitional / Syntactic Identity Symbol (\226\137\161)", "Metatheoretic Relation Symbol", "Syntactic / Definitional Equivalence",
   "Denotes definitional identity or syntactic abbreviation <code>M \226\137\161 N</code>, distinct from MKTD1 extensional equality <code>X = Y</code> (<a href=\"eq-pred.html\" class=\"sym-link\"><code>symbols/eq-pred.html</code></a>).",
   "<p><strong>Semantics:</strong> Asserts that two expressions are definitionally or syntactically identical.</p>",
   "Fm \226\137\161 Bool.Expression",
   [("eq-pred.html", "Extensional Equality = (TpEq)"), ("iff-conn.html", "Logical Equivalence \226\159\183 (TpIff)")]),

  ("limit-ord-pred.html", "LimitOrd", "\\mathrm{LimitOrd}", "Nonzero Limit Ordinal Predicate Symbol (LimitOrd)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Asserts that class <code>A</code> is a nonzero limit ordinal: <code>Ord(A) \226\136\167 (\226\136\133 \226\136\136 A) \226\136\167 \226\136\128(B:Class)((B \226\136\136 A) \226\128\148\226\134\146 ((B \226\136\170 {B}) \226\136\136 A))</code> (Entry " ^ ref_entry "DefLimitOrdinal" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefLimitOrdinal" ^ "):</strong> Certified via <code>def_limit_ord_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "LimitOrd(A) \226\159\183 (Ord(A) \226\136\167 ((\226\136\133 \226\136\136 A) \226\136\167 \226\136\128(B:Class)((B \226\136\136 A) \226\128\148\226\134\146 ((B \226\136\170 {B}) \226\136\136 A))))",
   [rel_entry "DefLimitOrdinal", rel_entry "ThmUniverseInterOnIsLimitOrdinal", ("ord-pred.html", "Ordinal Predicate Ord")]),

  ("indexed-union-closed-pred.html", "IndexedUnionClosed", "\\mathrm{IndexedUnionClosed}", "Indexed-Union Closure Predicate Symbol (IndexedUnionClosed)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Asserts that class <code>U</code> is closed under unions of families indexed by elements of <code>U</code> (Entry " ^ ref_entry "DefIndexedUnionClosed" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefIndexedUnionClosed" ^ "):</strong> Certified via <code>def_indexed_union_closed_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "IndexedUnionClosed(U) \226\134\146 \226\136\128(x:Class)((x \226\136\136 U) \226\134\146 (\226\139\131(x) \226\136\136 U))",
   [rel_entry "DefIndexedUnionClosed", rel_entry "ThmUniverseUnionClosedFromIndexedUnion", ("universe-pred.html", "Universe Predicate universe")]),

  ("v-stage-laws-pred.html", "VStageLaws", "\\mathrm{VStageLaws}", "Von Neumann Cumulative Hierarchy Stage Laws Predicate (VStageLaws)", "Predicate Symbol (Unary Class Predicate)", "Class.Expression \226\134\146 Fm   |   Class \226\134\146 Bool",
   "Characterizes class graphs <code>V</code> satisfying the base, successor, and limit recursion equations of the von Neumann cumulative hierarchy <code>V_\206\177</code> (Entry " ^ ref_entry "DefVonNeumannStageLaws" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefVonNeumannStageLaws" ^ "):</strong> Certified via <code>def_v_stage_laws_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "VStageLaws(V) \226\134\146 (V(\226\136\133) = \226\136\133)",
   [rel_entry "DefVonNeumannStageLaws", rel_entry "DefVonNeumannStageGraph", ("v-stage-graph-const.html", "Canonical Hierarchy Graph VStageGraph")]),

  ("v-stage-graph-const.html", "VStageGraph", "\\mathrm{VStageGraph}", "Canonical Von Neumann Cumulative Hierarchy Graph Constant (VStageGraph)", "Functional Symbol (0-ary Class Constant)", "Class.Expression (0-ary)   |   Class",
   "Canonical class graph of the von Neumann cumulative hierarchy <code>V_\206\177</code>, defined as <code>\226\139\130{V : Class | (V class-function) \226\136\167 VStageLaws(V)}</code> (Entry " ^ ref_entry "DefVonNeumannStageGraph" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefVonNeumannStageGraph" ^ "):</strong> Certified via <code>def_v_stage_graph_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "VStageGraph = \226\139\130{V : Class | (V class-function) \226\136\167 VStageLaws(V)}",
   [rel_entry "DefVonNeumannStageGraph", rel_entry "ThmUniverseEqVonNeumannStageInterOn", ("v-stage-laws-pred.html", "Stage Laws VStageLaws")]),

  ("set-rank-laws-pred.html", "SetRankLaws", "\\mathrm{SetRankLaws}", "Mirimanoff-Von Neumann Set Rank Laws Predicate (SetRankLaws)", "Predicate Symbol (Binary Class Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool",
   "Characterizes the Mirimanoff-von Neumann set rank operator graph <code>R</code> relative to cumulative hierarchy graph <code>V</code> (Entry " ^ ref_entry "DefSetRankLaws" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefSetRankLaws" ^ "):</strong> Certified via <code>def_rank_laws_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "SetRankLaws(R, V)",
   [rel_entry "DefSetRankLaws", rel_entry "DefSetRankGraph", ("set-rank-graph-const.html", "Canonical Rank Graph SetRankGraph")]),

  ("set-rank-graph-const.html", "SetRankGraph", "\\mathrm{SetRankGraph}", "Canonical Mirimanoff-Von Neumann Set Rank Graph Constant (SetRankGraph)", "Functional Symbol (0-ary Class Constant)", "Class.Expression (0-ary)   |   Class",
   "Canonical class graph of the Mirimanoff-von Neumann set rank operator, defined as <code>\226\139\130{R : Class | (R class-function) \226\136\167 SetRankLaws(R, VStageGraph)}</code> (Entry " ^ ref_entry "DefSetRankGraph" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefSetRankGraph" ^ "):</strong> Certified via <code>def_rank_graph_cert</code> in <code>universe_definitions.ML</code>.</p>",
   "SetRankGraph = \226\139\130{R : Class | (R class-function) \226\136\167 SetRankLaws(R, VStageGraph)}",
   [rel_entry "DefSetRankGraph", rel_entry "ThmUniverseSubVonNeumannStage", ("set-rank-laws-pred.html", "Rank Laws SetRankLaws")]),

  ("restrict-op.html", "Restrict", "\\mathrm{Restrict}", "Domain Restriction Operator on Class Relations and Functions (Restrict)", "Functional Symbol (Binary Class Operator)", "Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \226\134\146 Class",
   "Restricts a class relation or function <code>F</code> to pairs whose first Dunaev projection belongs to domain class <code>A</code>: <code>Restrict(F, A) = {z : Class | (z \226\136\136 F) \226\136\167 (pr1(z) \226\136\136 A)}</code> (Entry " ^ ref_entry "DefDomainRestriction" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefDomainRestriction" ^ "):</strong> Certified via <code>def_domain_restriction_cert</code> in <code>universe_definitions.ML</code>. In NBG / MKTD1-theory, when <code>F</code> is a class-function on <code>On</code> and <code>\206\177 \226\136\136 On</code>, <code>Restrict(F, \206\177) = F \226\134\190 \206\177</code> is a set by Replacement/Separation and equals <code>Restrict(g_\206\177, \206\177)</code> for the ordinal approximation <code>g_\206\177</code>.</p>",
   "Restrict(F, A) = {z : Class | (z \226\136\136 F) \226\136\167 (pr1(z) \226\136\136 A)}",
   [rel_entry "DefDomainRestriction", rel_entry "DefTransfiniteApproximation", rel_entry "ThmTransfiniteRecursionEquation", ("pr1-op.html", "First Projection pr1"), ("dom-op.html", "Domain Operator Dom")]),

  ("transfinite-approx-pred.html", "TransfiniteApprox", "\\mathrm{TransfiniteApprox}", "Transfinite Recursion Ordinal Approximation Predicate (TransfiniteApprox)", "Predicate Symbol (Binary Class Relation)", "Class.Expression \195\151 Class.Expression \226\134\146 Fm   |   Class \195\151 Class \226\134\146 Bool",
   "Asserts that <code>g</code> is a set-sized function with ordinal domain <code>Dom(g) \226\136\136 On</code> satisfying the transfinite step equation <code>g(B) = G(Restrict(g, B))</code> for all <code>B \226\136\136 Dom(g)</code> (Entry " ^ ref_entry "DefTransfiniteApproximation" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefTransfiniteApproximation" ^ "):</strong> Certified via <code>def_transfinite_approx_cert</code> in <code>universe_definitions.ML</code>. Because <code>(g function)</code> implies <code>(g set)</code> (Entry " ^ ref_entry "DefSetFunction" ^ "), predicative comprehension in NBG forms the class <code>\240\157\146\156(G) = {g : Class | TransfiniteApprox(G, g)}</code> of all approximations (proved in <code>thm_approx_is_set</code> and <code>thm_in_approx_class_iff</code>).</p>",
   "TransfiniteApprox(G, g) \226\159\183 ((g function) \226\136\167 ((Dom(g) \226\136\136 On) \226\136\167 \226\136\128(B:Class)\226\136\128(X:Class)(((B \226\136\136 Dom(g)) \226\136\167 (X = Restrict(g, B))) \226\134\146 (g(B) = G(X)))))",
   [rel_entry "DefTransfiniteApproximation", rel_entry "DefTransfiniteRecursionGraph", rel_entry "ThmTransfiniteApproxCoherence", ("restrict-op.html", "Domain Restriction Restrict"), ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec")]),

  ("transfinite-rec-op.html", "TransfiniteRec", "\\mathrm{TransfiniteRec}", "Canonical Transfinite Recursion Class-Function Graph Operator (TransfiniteRec)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Constructs the global transfinite recursion class-function <code>F = TransfiniteRec(G) = \226\139\131{g : Class | TransfiniteApprox(G, g)}</code> on <code>On</code> for generator class-function <code>G</code> (Entry " ^ ref_entry "DefTransfiniteRecursionGraph" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefTransfiniteRecursionGraph" ^ "):</strong> Certified via <code>def_transfinite_rec_graph_cert</code> in <code>universe_definitions.ML</code>. By Step 1 coherence (" ^ ref_entry "ThmTransfiniteApproxCoherence" ^ ") and Step 2/3 union inclusion (" ^ ref_entry "ThmTransfiniteRecursionEquation" ^ "), <code>F = TransfiniteRec(G)</code> is the unique class-function on <code>On</code> satisfying <code>F(A) = G(Restrict(F, A))</code> for all <code>A \226\136\136 On</code> (" ^ ref_entry "ThmTransfiniteRecursionUniqueness" ^ ").</p>",
   "TransfiniteRec(G) = \226\139\131{g : Class | TransfiniteApprox(G, g)}",
   [rel_entry "DefTransfiniteRecursionGraph", rel_entry "ThmTransfiniteRecursionEquation", rel_entry "ThmTransfiniteRecursionUniqueness", ("transfinite-approx-pred.html", "Approximation Predicate TransfiniteApprox"), ("restrict-op.html", "Domain Restriction Restrict")]),

  ("von-neumann-step-g-op.html", "VonNeumannStepG", "\\mathrm{VonNeumannStepG}", "Von Neumann Cumulative Hierarchy Transfinite Step Generator (VonNeumannStepG)", "Functional Symbol (Unary Class Operator)", "Class.Expression \226\134\146 Class.Expression   |   Class \226\134\146 Class",
   "Maps any set-sized function <code>f</code> to <code>VonNeumannStepG(f) = \226\139\131{Y : Class | \226\136\131(B:Class)((B \226\136\136 Dom(f)) \226\136\167 (Y = \240\157\146\171(f(B))))}</code>, generating the von Neumann cumulative hierarchy <code>V_A = \226\139\131_{B \226\136\136 A} \240\157\146\171(V_B)</code> via transfinite recursion on <code>On</code> (Entries " ^ ref_entry "DefVonNeumannStepGenerator" ^ " and " ^ ref_entry "ThmVonNeumannHierarchyByTransfiniteRecursion" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefVonNeumannStepGenerator" ^ "):</strong> Certified via <code>def_von_neumann_step_g_cert</code> in <code>universe_definitions.ML</code>. When <code>Dom(f) = \226\136\133</code>, <code>VonNeumannStepG(f) = \226\136\133</code> (proved in <code>thm_von_neumann_step_g_empty</code>), yielding base stage <code>V_0 = \226\136\133</code>, successor stage <code>V_{A+1} = \240\157\146\171(V_A)</code>, and limit stage <code>V_\206\187 = \226\139\131_{B \226\136\136 \206\187} V_B</code>.</p>",
   "VonNeumannStepG(f) = \226\139\131{Y : Class | \226\136\131(B:Class)((B \226\136\136 Dom(f)) \226\136\167 (Y = \240\157\146\171(f(B))))}",
   [rel_entry "DefVonNeumannStepGenerator", rel_entry "ThmVonNeumannHierarchyByTransfiniteRecursion", rel_entry "DefVonNeumannStageLaws", ("transfinite-rec-op.html", "Transfinite Recursion Graph TransfiniteRec"), ("power-op.html", "Powerclass Operator \240\157\146\171")]),

  ("subst-var-op.html", "SubstVar", "\\mathrm{SubstVar}", "Reduced 3-Argument Object-Level Variable Substitution Operator (SubstVar)", "Functional Symbol (Ternary Class Operator)", "Class.Expression \195\151 Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression   |   Class \195\151 Class \195\151 Class \226\134\146 Class",
   "Explicit 3-argument object-level substitution operator <code>SubstVar(t, x, v) = {u : Class | ((v = x \226\136\167 u \226\136\136 t) \226\136\168 (\194\172(v = x) \226\136\167 u \226\136\136 v))}</code> taking (1) what is being substituted (<code>t</code>), (2) instead of what (<code>x</code>), and (3) where (<code>v</code>) (Entries " ^ ref_entry "DefReducedVarSubst" ^ " and " ^ ref_entry "ThmReducedVarSubstLaws" ^ ").",
   "<p><strong>Formal Definition (" ^ ref_entry "DefReducedVarSubst" ^ "):</strong> Certified via <code>def_reduced_var_subst_cert</code> in <code>universe_definitions.ML</code>. Machine-checked hit and miss laws (<code>thm_reduced_var_subst_laws</code>) prove <code>(v = x) \226\134\146 (SubstVar(t, x, v) = t)</code> and <code>(\194\172(v = x)) \226\134\146 (SubstVar(t, x, v) = v)</code> inside <code>MKTD1-theory</code>.</p>",
   "SubstVar(t, x, v) = {u : Class | ((v = x) \226\136\167 (u \226\136\136 t)) \226\136\168 ((\194\172(v = x)) \226\136\167 (u \226\136\136 v))}",
   [rel_entry "DefReducedVarSubst", rel_entry "ThmReducedVarSubstLaws", ("ffi-pred.html", "Free-For-Instantiation Predicate FFI"), ("substitution-let.html", "Local Substitution let")])
];

(* Kernel AST Constructor, Arguments, Binder Classification, and Minimal Defining Law Entry Matchers for Personal Symbol Pages *)
fun symbol_page_kernel_metadata slug =
  case slug of
      "class-comprehension.html" =>
        ("HC (CpKappa of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:554]",
         "1. Bound variable x : Variable (default type Class, never Set); 2. Formula matrix \240\157\155\151 : Fm (= Bool.Expression)",
         "YES \226\128\148 Variable-Binding Class-Forming Functional Symbol (Binder, Syntactic Signature: Variable \195\151 Fm \226\134\146 Class.Expression). All three tokens '{', '|', and '}' in { x | \240\157\155\151 } link to this single symbol page.",
         ["RulClassComprehension"])
    | "impl-conn.html" =>
        ("HP (TpImpl of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:651]",
         "1. Antecedent formula \240\157\155\130 : Fm; 2. Consequent formula \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Formula-Forming Symbol, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["AxmPropWeakening", "AxmPropFrege", "RulModusPonens"])
    | "iff-conn.html" =>
        ("HP (TpIff of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:652]",
         "1. Left formula \240\157\155\130 : Fm; 2. Right formula \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Logical Equivalence, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["DefIff"])
    | "and-conn.html" =>
        ("HP (TpAnd of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:653]",
         "1. Left conjunct \240\157\155\130 : Fm; 2. Right conjunct \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Conjunction, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["AxmPropConjLeft", "AxmPropConjRight", "AxmPropConjIntro"])
    | "or-conn.html" =>
        ("HP (TpOr of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:654]",
         "1. Left disjunct \240\157\155\130 : Fm; 2. Right disjunct \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Disjunction, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["AxmPropDisjLeft", "AxmPropDisjRight", "AxmPropDisjElim"])
    | "neg-conn.html" =>
        ("HP (TpNeg of 'Truth_EXP)  [in datatype Truth_p, typetheory.ML:650]",
         "1. Negated formula \240\157\155\130 : Fm",
         "No \226\128\148 Unary Logical Connective (Negation, Syntactic Signature: Fm \226\134\146 Fm)",
         ["AxmPropNegElim", "AxmPropNegIntro", "AxmPropExcludedMiddle"])
    | "top-const.html" =>
        ("HP TpTop  [in datatype Truth_p, typetheory.ML:649]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Logical Formula Constant (Verum, Syntactic Signature: Fm)",
         ["AxmPropVerum"])
    | "bot-const.html" =>
        ("HP TpBot  [in datatype Truth_p, typetheory.ML:648]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Logical Formula Constant (Falsum, Syntactic Signature: Fm)",
         ["AxmPropExFalso"])
    | "forall-binder.html" =>
        ("HP (TpFora of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:655]",
         "1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Universal Quantifier Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm; and bounded macro \226\136\128(x\226\136\136Y),\240\157\155\151)",
         ["RulForallInstantiation", "RulForallAbstraction"])
    | "exists-binder.html" =>
        ("HP (TpExis of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:656]",
         "1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Existential Quantifier Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm; and bounded macro \226\136\131(x\226\136\136Y),\240\157\155\151)",
         ["RulExistsInstantiation", "RulExistsAbstraction"])
    | "uniq-binder.html" =>
        ("HP (TpUniq of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:657]",
         "1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 At-Most-One Uniqueness Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm)",
         ["DefAtMostOneBinder"])
    | "exists-uniq-binder.html" =>
        ("HP (TpExisUniq of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:658]",
         "1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Unique Existence Quantifier Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm)",
         ["DefExistsUniqueBinder"])
    | "iota-binder.html" =>
        ("HC (CpIota of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:573]",
         "1. Bound variable x : Variable (type Class); 2. Defining formula \240\157\155\151 : Fm",
         "YES \226\128\148 Definite Description Term-Forming Binder (Syntactic Signature: (Variable : Class) \195\151 Fm \226\134\146 Class.Expression)",
         ["DefExistsUniqueBinder"])
    | "eps-binder.html" =>
        ("HC (CpEps of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:572]",
         "1. Bound variable x : Variable (type Class); 2. Matrix formula \240\157\155\151 : Fm",
         "YES \226\128\148 Hilbert Indefinite Choice / Tau Term-Forming Binder (Syntactic Signature: (Variable : Class) \195\151 Fm \226\134\146 Class.Expression)",
         ["AxmSizeLimitation"])
    | "lambda-binder.html" =>
        ("EFun of (UCol * 'a LBound_id)  [in datatype EXP, typetheory.ML:802]",
         "1. Domain type A : UCol; 2. Bound variable x : Variable; 3. Body term t(x)",
         "YES \226\128\148 Function / Class-Family Abstraction Binder (Syntactic Signature: (Variable : A) \195\151 B.Expression \226\134\146 (\206\160(x:A),B(x)).Expression)",
         ["DefPiPredicateModel"])
    | "sigma-binder.html" =>
        ("Sigma_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML (3.38 DefSigmaModel)]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         "YES \226\128\148 Dependent Sum Binder / Conglomerate Type Constructor (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefSigmaModel"])
    | "pi-binder.html" =>
        ("Pi_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML (3.39 DefPiPredicateModel)]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         "YES \226\128\148 Dependent Product Binder / Conglomerate Type Constructor (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefPiPredicateModel"])
    | "in-pred.html" =>
        ("HP (TpIn of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:659]",
         "1. Element class term x : Class.Expression; 2. Container class term Y : Class.Expression",
         "No \226\128\148 Primitive Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["RulClassComprehension", "AxmExtensionality", "AxmHeredity", "AxmExponent", "AxmRegularity", "AxmSizeLimitation", "AxmOmegaIsSet", "AxmTarskiUniverses"])
    | "notin-pred.html" =>
        ("HP (TpNeg (HP (TpIn (x, Y))))  [in datatype Truth_p, typetheory.ML:650,659]",
         "1. Element class term x : Class.Expression; 2. Container class term Y : Class.Expression",
         "No \226\128\148 Defined Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefEmptySet"])
    | "eq-pred.html" =>
        ("HP (TpEq of (UCol * 'a * 'a))  [in datatype Truth_p, typetheory.ML:660]",
         "1. Sort A : UCol; 2. Left term X : A.Expression; 3. Right term Y : A.Expression",
         "No \226\128\148 Binary Infix Identity Predicate Symbol (Syntactic Signature: A.Expression \195\151 A.Expression \226\134\146 Fm)",
         ["AxmLeftInSound", "AxmRightInSound", "AxmExtensionality"])
    | "neq-pred.html" =>
        ("HP (TpNeg (HP (TpEq (A, X, Y))))  [in datatype Truth_p, typetheory.ML:650,660]",
         "1. Sort A : UCol; 2. Left term X : A.Expression; 3. Right term Y : A.Expression",
         "No \226\128\148 Defined Binary Infix Inequality Predicate Symbol (Syntactic Signature: A.Expression \195\151 A.Expression \226\134\146 Fm)",
         ["AxmExtensionality"])
    | "sub-pred.html" =>
        ("HP (TpSub of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:679]",
         "1. Subclass term X : Class.Expression; 2. Superclass term Y : Class.Expression",
         "No \226\128\148 Defined Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefSubclass"])
    | "set-pred.html" =>
        ("HP (TpSet of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:661]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Defined Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsSet"])
    | "proper-pred.html" =>
        ("HP (TpProper of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:662]",
         "1. Class term K : Class.Expression",
         "No \226\128\148 Defined Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsProperClass"])
    | "emptyset-const.html" =>
        ("HC CpEmptySet  [in datatype Class_p, typetheory.ML:555]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)",
         ["DefEmptySet"])
    | "universal-class-const.html" =>
        ("HC CpSets  [in datatype Class_p, typetheory.ML:556]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)",
         ["DefUniversalClass"])
    | "power-op.html" =>
        ("HC (CpPower of 'Class_EXP)  [in datatype Class_p, typetheory.ML:559]",
         "1. Class term K : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefPowerClass"])
    | "trans-pred.html" =>
        ("HP (TpTrans of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:664]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefTransitiveClass"])
    | "ord-pred.html" =>
        ("HP (TpOrd of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:670]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefOrdinalClass"])
    | "on-const.html" =>
        ("HC CpOn  [in datatype Class_p, typetheory.ML:557]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)",
         ["DefClassOfOrdinals"])
    | "bigunion-op.html" =>
        ("HC (CpUnion of 'Class_EXP)  [in datatype Class_p, typetheory.ML:570]",
         "1. Class family term X : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefUnaryUnion"])
    | "biginter-op.html" =>
        ("HC (CpInter of 'Class_EXP)  [in datatype Class_p, typetheory.ML:569]",
         "1. Class family term X : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefUnaryIntersection"])
    | "binunion-op.html" =>
        ("HC (CpBinUnion of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:568]",
         "1. Left class term A : Class.Expression; 2. Right class term B : Class.Expression",
         "No \226\128\148 Binary Infix Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefBinaryUnion"])
    | "bininter-op.html" =>
        ("HC (CpBinInter of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:567]",
         "1. Left class term A : Class.Expression; 2. Right class term B : Class.Expression",
         "No \226\128\148 Binary Infix Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefBinaryIntersection"])
    | "dom-op.html" =>
        ("HC (CpDom of 'Class_EXP)  [in datatype Class_p, typetheory.ML:560]",
         "1. Relation/family class term F : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefBigDomain"])
    | "valof-op.html" =>
        ("HC (CpValOf of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:566]",
         "1. Relation/function class term F : Class.Expression; 2. Argument class term x : Class.Expression",
         "No \226\128\148 Binary Application Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefValueAtArg"])
    | "image-op.html" =>
        ("HC (CpImage of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:563]",
         "1. Relation/function class term f : Class.Expression; 2. Subdomain class term A : Class.Expression",
         "No \226\128\148 Binary Mixfix Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefRelationalImage"])
    | "singleton-op.html" =>
        ("HC (CpSingleton of 'Class_EXP)  [in datatype Class_p, typetheory.ML:561]",
         "1. Element class term a : Class.Expression",
         "No \226\128\148 Unary Mixfix Functional Symbol {a} (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefSingletonSet"])
    | "singleton-pred.html" =>
        ("HP (TpSingleton of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:672]",
         "1. Class term s : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsSingleton"])
    | "upair-op.html" =>
        ("HC (CpUPair of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:564]",
         "1. First element term a : Class.Expression; 2. Second element term b : Class.Expression",
         "No \226\128\148 Binary Mixfix Functional Symbol {a, b} (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefUnorderedPair"])
    | "opair-op.html" =>
        ("HC (CpOPair of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:565]",
         "1. First component term A : Class.Expression; 2. Second component term B : Class.Expression",
         "No \226\128\148 Binary Mixfix Functional Symbol (A, B) (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefDunaevOrderedPair"])
    | "ordered-pair.html" =>
        ("opairK_def_entry  [Defined Binary Functional Symbol, entries.ML (3.52 DefKuratowskiPair)]",
         "1. First set term a : Class.Expression; 2. Second set term b : Class.Expression",
         "No \226\128\148 Binary Functional Symbol opairK(a, b) (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefKuratowskiPair"])
    | "set-valued-pred.html" =>
        ("HP (TpSetValued of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:675]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Unary Hyphenated Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsSetValued"])
    | "concentrated-pred.html" =>
        ("HP (TpConcentrated of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:673]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Single Multi-Word Unary Postfix Predicate Symbol 'concentrated set values' (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefHasConcentratedValues"])
    | "flat-pred.html" =>
        ("HP (TpFlat of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:672]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Single Multi-Word Unary Postfix Predicate Symbol 'flat proper values' (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefFlatValues"])
    | "family-pred.html" =>
        ("HP (TpFamily of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:674]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Set-and-Class-Valued Family, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefFamily"])
    | "class-func-pred.html" =>
        ("HP (TpClassFunc of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:676]",
         "1. Family class term F : Class.Expression",
         "No \226\128\148 Unary Hyphenated Postfix Predicate Symbol (Class-Function, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefClassFunction"])
    | "injective-pred.html" =>
        ("HP (TpInjective of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:677]",
         "1. Class-function term F : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Injectivity, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefInjectiveClassFunction"])
    | "func-pred.html" =>
        ("HP (TpFunc of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:678]",
         "1. Class-function term f : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Set-Sized Function, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefSetFunction"])
    | "semi-singleton-pred.html" =>
        ("SemiSingleton_def_entry  [Defined Unary Postfix Predicate Symbol, entries.ML (3.35 DefSemiSingleton)]",
         "1. Class term s : Class.Expression",
         "No \226\128\148 Unary Hyphenated Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefSemiSingleton"])
    | "sss-pred.html" =>
        ("Sss_def_entry  [Defined Binary Infix Predicate Symbol, entries.ML (3.36 DefSemiSingletonSubclass)]",
         "1. Subclass term s : Class.Expression; 2. Target class term A : Class.Expression",
         "No \226\128\148 Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefSemiSingletonSubclass"])
    | "card-leq-pred.html" =>
        ("HP (TpLessEq of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:681]",
         "1. Domain class term A : Class.Expression; 2. Codomain class term B : Class.Expression",
         "No \226\128\148 Binary Infix Predicate Symbol (Cardinality Injection Preorder, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefCardLessEq"])
    | "card-lt-pred.html" =>
        ("HP (TpLess of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:680]",
         "1. Smaller class term A : Class.Expression; 2. Larger class term B : Class.Expression",
         "No \226\128\148 Binary Infix Predicate Symbol (Strict Cardinality Order, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefCardLess"])
    | "card-op.html" =>
        ("HC (CpCard of 'Class_EXP)  [in datatype Class_p, typetheory.ML:571]",
         "1. Class term C : Class.Expression",
         "No \226\128\148 Unary Mixfix Functional Symbol |C| (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefCardinality"])
    | "card-pred.html" =>
        ("HP (TpCard of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:671]",
         "1. Class term K : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Cardinal Class, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsCardinal"])
    | "hereditary-pred.html" =>
        ("HP (TpHereditary of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:665]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefHereditaryClass"])
    | "powerful-pred.html" =>
        ("HP (TpPowerful of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:666]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefPowerfulClass"])
    | "pairful-pred.html" =>
        ("HP (TpPairful of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:667]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefPairfulClass"])
    | "tight-pred.html" =>
        ("HP (TpTight of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:668]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefTightClass"])
    | "universe-pred.html" =>
        ("HP (TpUniverse of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:663]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Grothendieck-Tarski Universe, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefGrothendieckUniverse"])
    | "mark-op.html" =>
        ("Mark_def_entry  [Defined Binary Functional Symbol, entries.ML (3.51 DefClassLists & 3.76 DefDunaevOrderedPair)]",
         "1. Class term A : Class.Expression; 2. Index ordinal term n : Class.Expression",
         "No \226\128\148 Binary Functional Symbol (Dunaev Class-List Tagging, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefClassLists"])
    | "pr1-op.html" =>
        ("Pr1_def_entry  [Defined Unary Functional Symbol, entries.ML (3.51 DefClassLists & 3.77 ThmDunaevFirstProjection)]",
         "1. Dunaev class-pair term L : Class.Expression",
         "No \226\128\148 Unary Functional Symbol (First Class-Pair Projection, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefClassLists"])
    | "pr2-op.html" =>
        ("Pr2_def_entry  [Defined Unary Functional Symbol, entries.ML (3.51 DefClassLists & 3.78 ThmDunaevSecondProjection)]",
         "1. Dunaev class-pair term L : Class.Expression",
         "No \226\128\148 Unary Functional Symbol (Second Class-Pair Projection, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefClassLists"])
    | "nat-model-pred.html" =>
        ("HP (TpSymbol (\"NatModel\", false, [EInject (HLO (VClass M))]))  [registered via KernelDefinitions in universe_definitions.ML]",
         "1. Class term M : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Set-Theoretic Model of Natural Numbers, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefNaturalNumberModels"])
    | "ind-pred.html" =>
        ("HP (TpInd of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:669]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Narrowest Peano Successor-Inductive Class, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefInductiveClass"])
    | "omega-const.html" =>
        ("HC CpOmega  [in datatype Class_p, typetheory.ML:558]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Functional Symbol / Class Constant (Smallest Successor-Inductive Ordinal \207\137, Syntactic Signature: Class.Expression)",
         ["DefOmega"])
    | "class-if-then-else.html" =>
        ("HC (CpIf of ('Truth_EXP * 'Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:562]",
         "1. Condition \240\157\155\153 : Fm/Bool; 2. Then-class A : Class.Expression; 3. Else-class B : Class.Expression",
         "No \226\128\148 3-ary Mixfix Functional Symbol (Syntactic Signature: Fm \195\151 Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression; all tokens IF, THEN, ELSE, FI link here)",
         ["DefClassConditional"])
    | "simple-if.html" =>
        ("EIf of (UCol * 'Truth_EXP * 'a * 'a)  [in datatype EXP, typetheory.ML:806]",
         "1. Target type T\226\130\145 : Type; 2. Condition b : Bool; 3. True branch t\226\130\129 : T\226\130\145; 4. False branch t\226\130\130 : T\226\130\145",
         "No \226\128\148 4-ary Polymorphic Functional Symbol",
         ["DefSimpleConditional"])
    | "conditionals-if-dep.html" =>
        ("EIfDep / ifDep_axm_entry  [Dependent Conditional, foundations.ML / entries.ML (3.24 DefDependentConditional)]",
         "1. Type family T\226\130\145 : Bool \226\134\146 Type; 2. Condition b : Bool; 3. True branch t\226\130\129 : \226\159\166T\226\130\145(\226\138\164)\226\159\167; 4. False branch t\226\130\130 : \226\159\166T\226\130\145(\226\138\165)\226\159\167",
         "No \226\128\148 Dependent Conditional Functional Symbol",
         ["DefDependentConditional"])
    | "let-binder.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "1. Bound variable v : Variable; 2. Substituend term t : A.Expression; 3. Body expression \240\157\155\151 : B.Expression",
         "YES \226\128\148 Explicit Substitution Binder (let v = t in \240\157\155\151, Syntactic Signature: Variable \195\151 A.Expression \195\151 B.Expression \226\134\146 B.Expression)",
         ["DefMetaInstantiation"])
    | "in-let-kw.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "Delimiter separating binding v = t from body \240\157\155\151 in let v = t in \240\157\155\151",
         "YES \226\128\148 Part of Explicit Substitution Binder (ELet)",
         ["DefMetaInstantiation"])
    | "enc.html" =>
        ("Stage 1a: CpEnc :: Class_p  |  Stage 1b: CHEnc :: Class.Expre  |  Stage 1c: CEnc / CEnc_LargeObj_Class_Expression :: Large.Obj.Expression ==> Class.Expression  [typetheory.ML:574]",
         "1. Syntactic sort A.Expression; 2. Syntactic term u : A.Expression",
         "No \226\128\148 Primitive Metatheoretic Functional Symbol (Goedel-Dunaev Encoding, Syntactic Signature: A.Expression \226\134\146 Class.Expression)",
         ["DefClassConditional", "DefMetaGeneralisation"])
    | "hygiene-ffi-fv.html" =>
        ("HC (CpFV of (UCol * 'a)), HC (CpCtxFV of 'Ctx_EXP), HP (TpIFV ...), HP (TpFFI ...)  [typetheory.ML:575-576, 683, 760-772]",
         "FV: 1. Expression e : A.Expression; IFV: 1. Variable v, 2. Expression e; FFI: 1. Term t : X.Expression, 2. Variable x : Variable, 3. Formula \240\157\155\151 : Fm",
         "No \226\128\148 Primitive Syntactic Hygiene Functional & Predicate Symbols",
         ["RulForallInstantiation", "RulForallAbstraction", "DefClassConditional"])
    | "fv-op.html" =>
        ("HC (CpFV of 'Large_Obj_Term_EXPRESSION), HC (CpCtxFV of 'Ctx_EXPRESSION)  [in datatype Class_p, typetheory.ML:599-600]",
         "1. Syntactic expression e : A.Expression (Fm, Ctx, or ClassTerm)",
         "No \226\128\148 Type-Qualified Metatheoretic Functional Symbol (Fm.FV, Ctx.FV, ClassTerm.FV, Syntactic Signature: A.Expression \226\134\146 Class.Expression)",
         ["DefClassConditional", "DefMetaGeneralisation"])
    | "ifv-pred.html" =>
        ("Stage 1a: TpIFV of ('Variable_EXPRESSION * 'TERM) :: Truth_p  |  Stage 1b: HPIFV :: Truth.Expre  |  Stage 1c: FIFV :: Variable.Expression * Large.Term.Expression ==> Fm  [typetheory.ML:806, 02_globvars.ML:371]",
         "1. Target variable v : Variable.Expression; 2. Syntactic expression e : Large.Term.Expression (Fm, Ctx, or ClassTerm)",
         "No \226\128\148 2-ary Type-Qualified Metatheoretic Free-Variable Predicate Symbol (Not a Binder)",
         ["DefClassConditional", "DefMetaGeneralisation"])
    | "ffi-pred.html" =>
        ("Stage 1a: TpFFI of ('TERM * 'TERM * 'Variable_EXPRESSION) :: Truth_p  |  Stage 1b: HPFFI :: Truth.Expre  |  Stage 1c: FFFI (\240\157\155\151, t, x) / FFFI_Term_Variable_Term_Truth_Expression (t, x, \240\157\155\151) :: Fm  [typetheory.ML:798, 02_globvars.ML:278,370,414]",
         "In SML AST TpFFI(\240\157\155\151, t, x): 1. Target expression \240\157\155\151 : Large.Term.Expression (where_in); 2. Replacement term t : Large.Term.Expression (with_what); 3. Target variable x : Variable.Expression (instead_of). Displayed by dStr (03_printers.ML:2606) in 3-argument surface order Fm.FFI((t:X.Expression), x, \240\157\155\151).",
         "No \226\128\148 3-ary Type-Qualified Metatheoretic Capture-Avoidance Predicate Symbol (Not a Binder)",
         ["RulForallInstantiation", "RulExistsInstantiation", "AxmMetaClassComprehension"])
    | "nfv-pred.html" =>
        ("NFV of (Huge.Col.Expression * Variable.Expression * Truth.Expression.Expression) :: SideCond  [08_tactics.ML:841]",
         "1. Sort X : Type; 2. Variable x : Variable; 3. Formula \240\157\155\131 : Fm",
         "No \226\128\148 3-ary Metatheoretic Hygiene Predicate Symbol (Not a Binder)",
         ["RulForallAbstraction", "RulExistsAbstraction"])
    | "turnstile-derivability.html" =>
        ("HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))  [in datatype Truth_p, typetheory.ML:682]",
         "1. Formal theory \240\157\146\178 : Theory; 2. Hypothesis context \206\147 : Ctx; 3. Formula \240\157\155\151 : Fm",
         "No \226\128\148 Ternary Metatheoretic Derivability Predicate Symbol (\240\157\146\178, \206\147 \226\138\162 \240\157\155\151, Syntactic Signature: Theory \195\151 Ctx \195\151 Fm \226\134\146 Fm)",
         ["AxmSoundnessOfFullTheory", "DefMetaInstantiation", "DefMetaGeneralisation", "DefMetaConecessitation"])
    | "limit-ord-pred.html" =>
        ("HP (TpSymbol (\"LimitOrd\", false, [EInject (HLO (VClass A))]))  [def_limit_ord_cert in universe_definitions.ML]",
         "1. Class term A : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Nonzero Limit Ordinal, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefLimitOrdinal"])
    | "indexed-union-closed-pred.html" =>
        ("HP (TpSymbol (\"IndexedUnionClosed\", false, [EInject (HLO (VClass U))]))  [def_indexed_union_closed_cert in universe_definitions.ML]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Indexed-Union Closure, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIndexedUnionClosed"])
    | "v-stage-laws-pred.html" =>
        ("HP (TpSymbol (\"VStageLaws\", false, [EInject (HLO (VClass V))]))  [def_v_stage_laws_cert in universe_definitions.ML]",
         "1. Class graph term V : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Von Neumann Cumulative Stage Laws, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefVonNeumannStageLaws"])
    | "v-stage-graph-const.html" =>
        ("HC (CpSymbol (\"VStageGraph\", false, []))  [def_v_stage_graph_cert in universe_definitions.ML]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol (Canonical Von Neumann Hierarchy Graph, Syntactic Signature: Class.Expression)",
         ["DefVonNeumannStageGraph"])
    | "set-rank-laws-pred.html" =>
        ("HP (TpSymbol (\"SetRankLaws\", false, [EInject (HLO (VClass R)), EInject (HLO (VClass V))]))  [def_rank_laws_cert in universe_definitions.ML]",
         "1. Rank graph term R : Class.Expression; 2. Hierarchy graph term V : Class.Expression",
         "No \226\128\148 Defined Binary Prefix Predicate Symbol (Mirimanoff-Von Neumann Set Rank Laws, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefSetRankLaws"])
    | "set-rank-graph-const.html" =>
        ("HC (CpSymbol (\"SetRankGraph\", false, []))  [def_rank_graph_cert in universe_definitions.ML]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol (Canonical Set Rank Graph, Syntactic Signature: Class.Expression)",
         ["DefSetRankGraph"])
    | "restrict-op.html" =>
        ("HC (CpSymbol (\"Restrict\", false, [EInject (HLO (VClass F)), EInject (HLO (VClass A))]))  [def_domain_restriction_cert in universe_definitions.ML]",
         "1. Class relation/function term F : Class.Expression; 2. Domain class term A : Class.Expression",
         "No \226\128\148 Defined Binary Prefix Functional Symbol (Domain Restriction Restrict(F, A), Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefDomainRestriction"])
    | "transfinite-approx-pred.html" =>
        ("HP (TpSymbol (\"TransfiniteApprox\", false, [EInject (HLO (VClass G)), EInject (HLO (VClass g))]))  [def_transfinite_approx_cert in universe_definitions.ML]",
         "1. Generator class-function term G : Class.Expression; 2. Set-sized ordinal approximation term g : Class.Expression",
         "No \226\128\148 Defined Binary Prefix Predicate Symbol (Transfinite Recursion Approximation, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefTransfiniteApproximation"])
    | "transfinite-rec-op.html" =>
        ("HC (CpSymbol (\"TransfiniteRec\", false, [EInject (HLO (VClass G))]))  [def_transfinite_rec_graph_cert in universe_definitions.ML]",
         "1. Generator class-function term G : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Functional Symbol (Transfinite Recursion Class-Function Graph, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefTransfiniteRecursionGraph"])
    | "von-neumann-step-g-op.html" =>
        ("HC (CpSymbol (\"VonNeumannStepG\", false, [EInject (HLO (VClass f))]))  [def_von_neumann_step_g_cert in universe_definitions.ML]",
         "1. Set-sized ordinal approximation function term f : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Functional Symbol (Von Neumann Hierarchy Step Generator, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefVonNeumannStepGenerator"])
    | "subst-var-op.html" =>
        ("HC (CpSymbol (\"SubstVar\", false, [EInject (HLO (VClass t)), EInject (HLO (VClass x)), EInject (HLO (VClass v))]))  [def_reduced_var_subst_cert in universe_definitions.ML]",
         "1. Replacement class term t : Class.Expression; 2. Target variable class x : Class.Expression; 3. Subject variable class v : Class.Expression",
         "No \226\128\148 Defined Ternary Prefix Functional Symbol (Reduced Object-Level Variable Substitution, Syntactic Signature: Class.Expression \195\151 Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefReducedVarSubst"])
    | "quotation.html" =>
        ("EQuote / Explicit Syntax Quotation \226\128\185e\226\128\186  [in datatype EXP, typetheory.ML]",
         "1. Object-level expression e : A (reified to its syntactic AST object \226\128\185e\226\128\186 : A.Expression)",
         "No \226\128\148 Reflection / Quotation Operator (Syntactic Signature: A \226\134\146 A.Expression)",
         ["DefMetaConecessitation"])
    | "antiquotation.html" =>
        ("EAntiquote / Syntactic Splice \226\159\168u\226\159\169  [in datatype EXP, typetheory.ML]",
         "1. Metalevel syntactic expression u : A.Expression spliced into a quotation \226\128\185...\226\159\169",
         "No \226\128\148 Reflection / Antiquotation Splicing Operator (Syntactic Signature: A.Expression \226\134\146 A)",
         ["DefMetaInstantiation"])
    | "binder-brackets.html" =>
        ("EEval / Semantic Valuation Brackets \226\159\166u\226\159\167  [in datatype EXP, typetheory.ML:805]",
         "1. Syntactic expression u : A.Expression evaluated into semantic domain A",
         "No \226\128\148 Semantic Valuation / Scope Delimiter (Syntactic Signature: A.Expression \226\134\146 A)",
         ["AxmSoundnessOfFullTheory"])
    | "metalevel-brackets.html" =>
        ("LBound_id / Binder-Variable Splice Braces \226\166\131v\226\166\132  [in typetheory.ML]",
         "1. Syntactic variable identifier v : Variable spliced into a binding occurrence",
         "No \226\128\148 Metalevel Binder-Variable Splice Delimiter (Syntactic Signature: Variable \226\134\146 BinderSite)",
         ["DefMetaInstantiation"])
    | "dec.html" =>
        ("Dec_A : Class \226\134\146 A.Expression  [Partial Left-Inverse of CpEnc, 130_classes_as_types.tex]",
         "1. Class code c : Class.Expression (valid on c \226\136\136 Code_A \226\138\134 V)",
         "No \226\128\148 Metatheoretic Syntactic Decoding Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 A.Expression)",
         ["DefMetaGeneralisation"])
    | "code.html" =>
        ("HC (CpEnc of (UCol * 'a))  [Postfix Superscript \225\182\156\225\181\146\225\181\136\225\181\137 for Enc, typetheory.ML:574]",
         "1. Formula or statement S : Fm / Stmt",
         "No \226\128\148 Postfix Syntactic Coding Functional Symbol (Syntactic Signature: Fm \226\134\146 Class.Expression)",
         ["AxmSoundnessOfFullTheory"])
    | "emb.html" =>
        ("Emb : Class \226\134\146 Class.Expression  [Structure-Preserving Subsort / Deep-to-Shallow Embedding]",
         "1. Semantic parameter or lower-sort term X : Class",
         "No \226\128\148 Metatheoretic Embedding Functional Symbol (Syntactic Signature: Class \226\134\146 Class.Expression)",
         ["DefMetaInstantiation"])
    | "mu-interpretation.html" =>
        ("\206\188_A : A.Expression \226\134\146 Class.Expression  [Type-Indexed Expression Translation, 4.02 DefMetaGeneralisation]",
         "1. Sort A : Type; 2. Syntactic expression e : A.Expression",
         "No \226\128\148 Type-Indexed Expression Translation & Semantic Valuation Functional Symbol",
         ["DefMetaGeneralisation"])
    | "eval.html" =>
        ("EEval of (UCol * 'a)  [in datatype EXP, typetheory.ML:805]",
         "1. Target sort A : UCol; 2. Syntactic expression u : A.Expression",
         "No \226\128\148 Primitive Semantic Evaluation Operator (Syntactic Signature: A.Expression \226\134\146 A)",
         ["AxmSoundnessOfFullTheory", "AxmSemanticCompletenessOfFullTheory"])
    | "class-type.html" =>
        ("OpConstructor UClass (TClass = hugf UClass)  [in datatype UCol, typetheory.ML]",
         "Default 0-ary object sort / constant-true conglomerate predicate \206\187(C:Class). \226\138\164",
         "No \226\128\148 Primitive Default Object Type / Conglomerate Sort (Class : Type)",
         ["RulClassComprehension", "DefIsSet"])
    | "typing-colon.html" =>
        ("Typing Judgment (x : A) and Stored-Type AST Annotation [x @ A]  [typetheory.ML]",
         "1. Term or variable x; 2. Conglomerate type or syntactic sort A : Type",
         "No \226\128\148 Primitive Kernel Typing Judgment Separator (never confused with membership \226\136\136)",
         ["RulForallInstantiation"])
    | "type-sort.html" =>
        ("OpConstructor UType (TType = hugf UType)  [in datatype UCol, typetheory.ML]",
         "0-ary super-sort of conglomerate types (predicates on Class)",
         "No \226\128\148 Primitive Universe of Conglomerate Types (Type)",
         ["DefSimpleConditional", "DefDependentConditional"])
    | "prop-bool.html" =>
        ("OpConstructor UTruth (TTruth = Bool) / TProp in MKTD2-system  [typetheory.ML / dependent_syntax.ML]",
         "0-ary two-element semantic truth-value type Bool (and Curry-Howard universe Prop in MKTD2-system)",
         "No \226\128\148 Foundational Truth-Value & Propositions-as-Types Sort",
         ["DefSimpleConditional", "DefDependentConditional"])
    | "bool-sort.html" =>
        ("OpConstructor UTruth (TTruth = Bool)  [in datatype UCol, typetheory.ML]",
         "0-ary two-element semantic truth-value conglomerate Bool = {\226\138\164, \226\138\165}",
         "No \226\128\148 Semantic Truth-Value Type (distinct from syntactic formula sort Fm = Bool.Expression)",
         ["DefSimpleConditional", "DefDependentConditional"])
    | "prop-sort.html" =>
        ("TProp  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         "0-ary propositions-as-types universe Prop in MKTD2-system",
         "No \226\128\148 Constructive Propositions-as-Types Sort (MKTD2-system)",
         ["AxmPropWeakening", "AxmPropFrege", "RulModusPonens"])
    | "bool-true.html" =>
        ("HP TpTop : Bool / true : Bool  [in datatype Truth_p, typetheory.ML:649]",
         "0-ary canonical true value of Bool",
         "No \226\128\148 0-ary Boolean Truth Constant (true : Bool)",
         ["DefSimpleConditional"])
    | "bool-false.html" =>
        ("HP TpBot : Bool / false : Bool  [in datatype Truth_p, typetheory.ML:648]",
         "0-ary canonical false value of Bool",
         "No \226\128\148 0-ary Boolean Falsity Constant (false : Bool)",
         ["DefSimpleConditional"])
    | "fm-sort.html" =>
        ("UExpression TTruth (Fm \226\137\161 Bool.Expression)  [in datatype UCol, typetheory.ML]",
         "0-ary syntactic sort of object-language formula ASTs",
         "No \226\128\148 Syntactic Formula Sort (Fm = Bool.Expression)",
         ["AxmPropWeakening", "RulClassComprehension"])
    | "stmt-sort.html" =>
        ("OpConstructor UStmt (TStmt)  [in datatype Stmt_p, typetheory.ML]",
         "Sequent judgment sort pairing context \206\147 : Ctx and formula \240\157\155\151 : Fm",
         "No \226\128\148 Syntactic Sequent Judgment Sort (Stmt)",
         ["AxmSoundnessOfFullTheory"])
    | "ctx-sort.html" =>
        ("OpConstructor UCtx (TCtx)  [in datatype Ctx_p, typetheory.ML]",
         "Syntactic sort of finite hypothesis contexts \206\147 : Ctx",
         "No \226\128\148 Syntactic Hypothesis Context Sort (Ctx)",
         ["DefMetaGeneralisation"])
    | "theory-sort.html" =>
        ("OpConstructor UTheory (TTheory)  [in datatype Theory_p, typetheory.ML]",
         "Syntactic sort of formal axiomatic theories (\240\157\146\175, \226\132\177, \226\132\176, \240\157\146\178 : Theory)",
         "No \226\128\148 Syntactic Formal Theory Sort (Theory)",
         ["AxmSoundnessOfFullTheory", "AxmSemanticCompletenessOfFullTheory"])
    | "prf-sort.html" =>
        ("datatype Prf_p  [Explicit Kernel Derivation Tree Sort, typetheory.ML / 05_rules.ML]",
         "Explicit kernel derivation tree / proof certificate p : Prf",
         "No \226\128\148 Syntactic Proof Certificate Sort (Prf)",
         ["RulModusPonens"])
    | "variable-expression.html" =>
        ("OpConstructor UVariable (Variable) & UExpression (A.Expression)  [typetheory.ML]",
         "Syntactic variable identifier sort Variable and parameterized AST expression sort A.Expression",
         "No \226\128\148 Metatheoretic Syntactic Variable & Expression Sorts",
         ["DefMetaInstantiation"])
    | "variable-sort.html" =>
        ("OpConstructor UVariable (TVariable)  [in datatype UCol, typetheory.ML]",
         "Syntactic sort Variable of variable identifiers (distinct from semantic Class)",
         "No \226\128\148 Syntactic Variable Identifier Sort (Variable)",
         ["DefMetaInstantiation"])
    | "expression-sort.html" =>
        ("UExpression of UCol (addexpr A = A.Expression)  [in datatype UCol, typetheory.ML]",
         "1. Base sort A : UCol mapped to its syntactic AST sort A.Expression",
         "No \226\128\148 Unary Postfix Sort Constructor (.Expression : Sort \226\134\146 Sort)",
         ["DefMetaInstantiation"])
    | "name-sort.html" =>
        ("TName / IName_Expre  [Syntactic Variable-Name Sort, typetheory.ML]",
         "Raw variable-name token lifted into Variable",
         "No \226\128\148 Syntactic Variable-Name Sort (Name)",
         ["RulClassComprehension"])
    | "lcewip-sort.html" =>
        ("OpConstructor UTerm (TTerm / Term.Expression)  [in datatype UCol, typetheory.ML]",
         "Polymorphic term sort Term and its syntactic expression sort Term.Expression",
         "No \226\128\148 Polymorphic Metatheoretic Term Sort (Term / Term.Expression)",
         ["RulForallInstantiation"])
    | "substitution-let.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "1. Bound variable x : Variable; 2. Replacement term t : A.Expression; 3. Body \240\157\155\151 : B.Expression",
         "YES \226\128\148 Explicit Capture-Avoiding Substitution Binder (Syntactic Signature: Variable \195\151 A.Expression \195\151 B.Expression \226\134\146 B.Expression)",
         ["DefMetaInstantiation"])
    | "binders.html" =>
        ("LBound_id (LVariable_id v, body)  [Unified Kernel Binder Abstraction Node, typetheory.ML]",
         "1. Bound variable v : Variable (default sort Class); 2. Body expression or formula",
         "YES \226\128\148 Unified Variable-Binding Operator Family (\226\136\128, \226\136\131, \226\136\131!, !, \206\186/{x|\240\157\155\151}, \206\185, \207\132, \206\181, \206\187, \206\160, \206\163, let..in)",
         ["RulClassComprehension", "RulForallInstantiation", "RulForallAbstraction", "RulExistsInstantiation", "RulExistsAbstraction"])
    | "formula-metavariables.html" =>
        ("TyVariable (name, TTruth_Expression)  [Formula Metavariables \240\157\155\130, \240\157\155\131, \240\157\155\132, \240\157\155\151, \240\157\155\153, \240\157\155\152 : Fm, typetheory.ML]",
         "Schematic formula variable ranging over syntactic sort Fm (= Bool.Expression)",
         "No \226\128\148 Syntactic Formula Metavariable (Sort: Fm)",
         ["AxmPropWeakening"])
    | "variables.html" =>
        ("VClass / TyVariable (name, sort)  [Typed Object & Metatheoretic Variables, typetheory.ML]",
         "1. Variable identifier name : string; 2. Declared sort : UCol (default Class)",
         "May occur as Binder (at binding site), Bound (in scope), or Free (unbound); note that a Class itself is never free or bound",
         ["DefIsSet"])
    | "parentheses.html" =>
        ("Syntactic Grouping, Operator Application f(x), and Dunaev Ordered Pair (A, B) Delimiters",
         "Encloses subformulas, operator argument lists, or ordered pair components (CpOPair)",
         "No \226\128\148 Structural Grouping & Application Delimiter (and Binary Mixfix Pair Token in (A, B))",
         ["DefDunaevOrderedPair"])
    | "stored-type-brackets.html" =>
        ("TyVariable (name, sort)  [Scheme of Types Stored-Type Brackets [v @ Type], 03_printers.ML]",
         "1. Variable or subterm v; 2. Stored kernel sort Type",
         "No \226\128\148 Scheme of Types AST Sort-Annotation Delimiter ([v @ Type])",
         ["AxmPropWeakening"])
    | "square-brackets.html" =>
        ("XCtx [...] / Substitution [t/x] / Class List [A, B]  [typetheory.ML / 03_printers.ML]",
         "Encloses sequent hypothesis lists, class lists, or schematic substitution [t/x]",
         "No \226\128\148 Structural List, Context & Substitution Delimiter ([ ... ])",
         ["DefClassLists"])
    | "delimiters-brackets.html" =>
        ("Disambiguated Kernel Bracket & Punctuation Architecture  [html_common.ML / html_generator.ML]",
         "Contextually disambiguates ( ), [ ], { }, |, \226\128\185 \226\128\186, \226\159\168 \226\159\169, \226\159\166 \226\159\167, \226\166\131 \226\166\132, ',', '.', and '/'",
         "Comprehension braces {x | \240\157\155\151} are part of the \206\186-binder; other delimiters are structural or mixfix tokens",
         ["RulClassComprehension"])
    | "empty-list-const.html" =>
        ("XCtx [] : Ctx  [Empty Sequent Context in Ctx_p, typetheory.ML]",
         "0-ary constant denoting the empty hypothesis context [] : Ctx (or empty class list)",
         "No \226\128\148 0-ary Context / List Constant (Syntactic Signature: Ctx)",
         ["DefClassLists"])
    | "comma-delim.html" =>
        ("Tuple, Sequent & Multi-Argument Separator Token ','  [03_printers.ML]",
         "Separates arguments in F(x, y), pair components in (A, B), and sequent components in (\240\157\146\178, \206\147 \226\138\162 \240\157\155\151)",
         "No \226\128\148 Structural Separator Token",
         ["DefDunaevOrderedPair"])
    | "dot-delim.html" =>
        ("Binder Matrix Separator '.' and Sort Qualification Dot 'A.Expression'  [03_printers.ML]",
         "Separates bound variable from body in \206\187x. t / \206\185x. \240\157\155\151 and qualifies syntactic sorts A.Expression",
         "Part of Binder / Sort Qualification Syntax",
         ["DefMetaInstantiation"])
    | "subst-slash.html" =>
        ("Schematic Substitution Separator '/' in \240\157\155\151[t/x]  [03_printers.ML]",
         "Separates replacement term t from target variable x in substitution notation [t/x]",
         "No \226\128\148 Substitution Notation Separator",
         ["DefMetaInstantiation"])
    | "func-arrow.html" =>
        ("TArrow (A, B) / Pi (\"_\", A, B)  [in dependent_syntax.ML (MKTD2-system)]",
         "1. Domain type A : Type; 2. Codomain type B : Type",
         "No \226\128\148 Binary Function-Space Type Constructor in MKTD2-system (Syntactic Signature: Type \195\151 Type \226\134\146 Type)",
         ["DefPiPredicateModel"])
    | "type-iff.html" =>
        ("TIff (A, B) \226\137\161 TProd (TArrow (A, B), TArrow (B, A))  [in dependent_syntax.ML (MKTD2-system)]",
         "1. Left type A : Type; 2. Right type B : Type",
         "No \226\128\148 Binary Type-Equivalence Constructor in MKTD2-system (Syntactic Signature: Type \195\151 Type \226\134\146 Type)",
         ["DefIff"])
    | "prod-type.html" =>
        ("UBinaryProduct (A, B) / TProd (A, B)  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         "1. Left factor type A : Type; 2. Right factor type B : Type",
         "No \226\128\148 Binary Cartesian Product Type Constructor in MKTD2-system (Syntactic Signature: Type \195\151 Type \226\134\146 Type)",
         ["DefSigmaModel"])
    | "unit-type.html" =>
        ("UUnit / Const \"True\"  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         "0-ary canonical singleton/top type \240\157\159\153 in MKTD2-system",
         "No \226\128\148 0-ary Constructive Unit Type Constant (\240\157\159\153 : Type)",
         ["AxmPropVerum"])
    | "void-type.html" =>
        ("UVoid / Const \"False\"  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         "0-ary uninhabited empty/bottom type \240\157\159\152 in MKTD2-system",
         "No \226\128\148 0-ary Constructive Void Type Constant (\240\157\159\152 : Type)",
         ["AxmPropExFalso"])
    | "fst-op.html" =>
        ("Fst of Term  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         "1. Dependent pair p : \206\163(x:A), B(x)",
         "No \226\128\148 Unary First-Projection Functional Symbol (Syntactic Signature: (\206\163(x:A),B(x)).Expression \226\134\146 A.Expression)",
         ["DefSigmaModel"])
    | "snd-op.html" =>
        ("Snd of Term  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         "1. Dependent pair p : \206\163(x:A), B(x)",
         "No \226\128\148 Unary Second-Projection Functional Symbol (Syntactic Signature: p : (\206\163(x:A),B(x)).Expression \226\134\146 B(fst(p)).Expression)",
         ["DefSigmaModel"])
    | "fresh-pred.html" =>
        ("HP (TpIFV / TpCtxIFV Negated Freshness Guard)  [in datatype Truth_p, typetheory.ML:767-772]",
         "1. Variable v : Variable; 2. Syntactic expression or context e : A.Expression",
         "No \226\128\148 Binary Metatheoretic Freshness Predicate Symbol (Syntactic Signature: Variable \195\151 A.Expression \226\134\146 Fm)",
         ["RulForallAbstraction", "RulExistsAbstraction"])
    | "model-const.html" =>
        ("Fixed Background Interpretation Model Constant  [Metatheoretic Reflection Layer]",
         "0-ary metatheoretic model constant",
         "No \226\128\148 0-ary Metatheoretic Constant",
         ["AxmSoundnessOfFullTheory"])
    | "numeral-0.html" =>
        ("HC CpEmptySet (0 \226\137\161 \226\136\133)  [in datatype Class_p, typetheory.ML:555]",
         "0-ary von Neumann ordinal numeral zero (0 = \226\136\133)",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefEmptySet"])
    | "numeral-1.html" =>
        ("HC (CpSingleton (HC CpEmptySet)) (1 \226\137\161 {0} = {\226\136\133})  [typetheory.ML:561]",
         "0-ary von Neumann ordinal numeral one (1 = 0 \226\136\170 {0} = {\226\136\133})",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefSingletonSet"])
    | "numeral-2.html" =>
        ("HC (CpUPair (0, 1)) (2 \226\137\161 1 \226\136\170 {1} = {0, 1})  [typetheory.ML:564]",
         "0-ary von Neumann ordinal numeral two (2 = 1 \226\136\170 {1} = {\226\136\133, {\226\136\133}})",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefUnorderedPair"])
    | "numeral-3.html" =>
        ("3 \226\137\161 2 \226\136\170 {2} = {0, 1, 2}  [Von Neumann Ordinal Numeral Three]",
         "0-ary von Neumann ordinal numeral three (3 = 2 \226\136\170 {2})",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefBinaryUnion"])
    | "theory-tau.html" =>
        ("IpTau (\240\157\146\175 : Theory)  [in datatype Theory_p, typetheory.ML]",
         "0-ary constant denoting the recursively enumerable (r.e.) base object theory \240\157\146\175",
         "No \226\128\148 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)",
         ["AxmBaseSubtheoryOfFull"])
    | "theory-fau.html" =>
        ("IpFau (\226\132\177 : Theory)  [in datatype Theory_p, typetheory.ML]",
         "0-ary constant denoting the non-r.e. sound Henkin completion \226\132\177",
         "No \226\128\148 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)",
         ["AxmSoundnessOfFullTheory", "AxmSemanticCompletenessOfFullTheory", "AxmNegationCompletenessOfFullTheory"])
    | "theory-eau.html" =>
        ("IpEau (\226\132\176 : Theory)  [in datatype Theory_p, typetheory.ML]",
         "0-ary constant denoting the unspecified elementary metatheory \226\132\176 \226\136\136 {I\206\163\226\130\129, PA, \240\157\146\175, NBG, MK}",
         "No \226\128\148 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)",
         ["ThmLoeb", "ThmSecondIncompleteness"])
    | "theory-qau.html" =>
        ("IpQau (\240\157\146\172 : Theory)  [in datatype Theory_p, typetheory.ML]",
         "0-ary constant denoting an auxiliary formal theory \240\157\146\172",
         "No \226\128\148 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)",
         ["AxmBaseSubtheoryOfFull"])
    | "theory-wau.html" =>
        ("VTheory (\240\157\146\178 : Theory)  [Schematic Formal Theory Variable, typetheory.ML]",
         "Schematic variable \240\157\146\178 : Theory ranging over formal theories in metatheoretic rules",
         "No \226\128\148 Metatheoretic Theory Variable (Sort: Theory)",
         ["DefMetaInstantiation", "DefMetaGeneralisation", "DefMetaConecessitation"])
    | "tau-binder.html" =>
        ("HC (CpEps of 'Class_Truth_FUNEX)  [Bourbaki Choice Descriptor \207\132x. \240\157\155\151(x), typetheory.ML:572]",
         "1. Bound variable x : Variable (type Class); 2. Formula matrix \240\157\155\151 : Fm",
         "YES \226\128\148 Variable-Binding Choice Descriptor (Binder, Syntactic Signature: (Variable : Class) \195\151 Fm \226\134\146 Class.Expression)",
         ["AxmSizeLimitation"])
    | "definitional-eq.html" =>
        ("Metatheoretic Definitional / Syntactic Identity Symbol (M \226\137\161 N)",
         "1. Left expression or sort M; 2. Right expression or sort N",
         "No \226\128\148 Binary Metatheoretic Definitional Identity Relation",
         ["DefIff"])
    | _ =>
        ("Kernel AST Symbol / Sort Constructor in typetheory.ML (Class_p / Truth_p / EXP / UCol)",
         "Typed arguments as specified by the Syntactic & Semantic Signature field above",
         if String.isSubstring "Binder" slug orelse slug = "binders.html" then
           "YES \226\128\148 Variable-Binding Operator (Binder)"
         else
           "See Category & Syntactic/Semantic Signature above",
         []);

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

fun symbol_page_theory_info (slug, title, category) =
  let
    val is_v1 =
      String.isSubstring "MKTD1" category orelse
      String.isSubstring "MKTD1" title andalso not (String.isSubstring "MKTD2" title) orelse
      List.exists (fn s => s = slug) [
        "fm-sort.html", "stmt-sort.html", "ctx-sort.html", "prf-sort.html",
        "lcewip-sort.html", "impl-conn.html", "iff-conn.html", "and-conn.html",
        "or-conn.html", "neg-conn.html", "top-const.html", "bot-const.html",
        "forall-binder.html", "exists-binder.html", "uniq-binder.html",
        "exists-uniq-binder.html", "turnstile-derivability.html",
        "formula-metavariables.html", "theory-tau.html", "theory-fau.html",
        "theory-eau.html", "theory-qau.html", "theory-wau.html"
      ]
    val is_v2 =
      String.isSubstring "MKTD2" category orelse
      String.isSubstring "MKTD2" title andalso not (String.isSubstring "MKTD1" title) orelse
      List.exists (fn s => s = slug) [
        "func-arrow.html", "type-iff.html", "prod-type.html",
        "unit-type.html", "void-type.html", "prop-sort.html",
        "fst-op.html", "snd-op.html"
      ]
  in
    if is_v1 andalso not is_v2 then
      ("Personal Symbol Reference Page in <strong>MKTD1-system</strong> (MKTD1-prover, MKTD1-theory)",
       "Mathematical &amp; Kernel Specification &mdash; MKTD1-system")
    else if is_v2 andalso not is_v1 then
      ("Personal Symbol Reference Page in <strong>MKTD2-system</strong> (MKTD2-prover, MKTD2-theory)",
       "Mathematical &amp; Kernel Specification &mdash; MKTD2-system")
    else
      ("Personal Symbol Reference Page in <strong>MKTD1-system</strong> &amp; <strong>MKTD2-system</strong>",
       "Mathematical &amp; Kernel Specification &mdash; MKTD1-system &amp; MKTD2-system")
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

val formation_rule_catalog : (string * string * string * string * string) list = [
  ("FormQuantifier", "F.01", "Quantifier Formula Formation Rule",
   "(((x \226\136\183 Variable), (A \226\136\183 Huge_Col.Expression), (\240\157\155\151 \226\136\183 Truth.Expression), (FFora_FmTyBound_Truth_Expression \226\136\183 (Fm_TyBound_t \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((Fora (TyVariable_id (x, A)) \240\157\155\151 \226\136\183 Fm) \226\134\166 (\226\136\128(x : A)\240\157\155\151)))",
   "Isabelle/HOL4-style higher-order binder formation rule at Metalevel 1: from a bound variable slot x \226\136\183 Variable, a domain conglomerate expression A \226\136\183 Huge_Col.Expression (default TClass = Class), and a formula body \240\157\155\151 \226\136\183 Truth.Expression (= Fm), form the typed abstraction node Fm_TyBound_id (TyBound_id (TyVariable_id (x, A), \240\157\155\151)) \226\136\183 Fm_TyBound_t and apply the constructor FFora_FmTyBound_Truth_Expression (= Fm_id \226\136\152 EInject \226\136\152 HP \226\136\152 TpFora), FExis_FmTyBound_Truth_Expression, FUniq_FmTyBound_Truth_Expression, or FExisUniq_FmTyBound_Truth_Expression to obtain an AST node of sort Fm whose display projection dStr is (\226\136\128(x : A)\240\157\155\151)."),
  ("FormClassComprehension", "F.02", "Class Comprehension Term Formation Rule",
   "(((x \226\136\183 Variable), (\240\157\155\151 \226\136\183 Truth.Expression), (CKappa_FmLBound_Class_Expression \226\136\183 (Fm_LBound_t \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CKappa (Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151))) \226\136\183 Class.Expression) \226\134\166 {x : Class | \240\157\155\151}))",
   "Higher-order class-comprehension binder formation rule at Metalevel 1: from a bound variable slot x \226\136\183 Variable (ranging over the default type Class, never Set) and an object-level formula \240\157\155\151 \226\136\183 Truth.Expression, form the bound abstraction Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151)) \226\136\183 Fm_LBound_t and apply CKappa_FmLBound_Class_Expression (= CEInject \226\136\152 HC \226\136\152 CpKappa) to construct {x : Class | \240\157\155\151} \226\136\183 Class.Expression."),
  ("FormDescriptionBinder", "F.03", "Description & Choice Term-Binder Formation Rule",
   "(((x \226\136\183 Variable), (\240\157\155\151 \226\136\183 Truth.Expression), (CIota_FmLBound_Class_Expression \226\136\183 (Fm_LBound_t \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CIota (Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151))) \226\136\183 Class.Expression) \226\134\166 (\206\185(x : Class)\240\157\155\151)))",
   "Higher-order description and choice binder formation rule at Metalevel 1: from a bound variable slot x \226\136\183 Variable (default type Class) and a formula \240\157\155\151 \226\136\183 Truth.Expression, form Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151)) \226\136\183 Fm_LBound_t and apply CIota_FmLBound_Class_Expression (= CEInject \226\136\152 HC \226\136\152 CpIota) or CEps_FmLBound_Class_Expression (= CEInject \226\136\152 HC \226\136\152 CpEps) to construct (\206\185(x : Class)\240\157\155\151) or (\207\132(x : Class)\240\157\155\151) / (\206\181(x : Class)\240\157\155\151) of sort Class.Expression."),
  ("FormDependentBinder", "F.04", "Lambda, Dependent Sum & Dependent Product Formation Rule",
   "(((B \226\136\183 Class.Expression), (CPi_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CPi B \226\136\183 Class.Expression) \226\134\166 \206\160(B)))",
   "From a class-family expression B \226\136\183 Class.Expression, apply CSigma_Class_Class_Expression (= CEInject \226\136\152 HC \226\136\152 CpSigma) or CPi_Class_Class_Expression (= CEInject \226\136\152 HC \226\136\152 CpPi) to construct the dependent sum model \206\163(B) or dependent product model \206\160(B) of sort Class.Expression (and in MKTD2-system, Lam / Sigma / Pi in dependent_syntax.ML)."),
  ("FormLetSubstitution", "F.05", "Explicit Local Substitution (let-in) Formation Rule",
   "(((v \226\136\183 Variable), (t \226\136\183 A.Expression), (\240\157\155\151 \226\136\183 Truth.Expression)) \226\148\128\226\148\128\226\148\128 ((ELet (A, TTruth, t, LBound_id (LVariable_id v, \240\157\155\151)) \226\136\183 Fm) \226\134\166 (let v = t in \240\157\155\151)))",
   "Functorial MAKE expression-builder formation rule at Metalevel 1: from a bound variable slot v \226\136\183 Variable, a replacement expression t \226\136\183 A.Expression, and a body expression \240\157\155\151 \226\136\183 B.Expression, apply ELet (and ESubst) in datatype EXP (typetheory.ML:804) to construct (let v = t in \240\157\155\151) \226\136\183 B.Expression."),
  ("FormNullaryFormulaConst", "F.06", "0-ary Propositional Formula Constant Formation Rule",
   "(((TpTop \226\136\183 Truth_p), (HPTop \226\136\183 Truth.Expre)) \226\148\128\226\148\128\226\148\128 ((FTop_Truth_Expression \226\136\183 Fm) \226\134\166 \226\138\164))",
   "0-ary formula constructor formation rule across Stages 1a\226\128\1471c: pattern constructors TpTop / TpBot \226\136\183 Truth_p inject via HP into HPTop / HPBot \226\136\183 Truth.Expre and via Fm_id \226\136\152 EInject into FTop_Truth_Expression / FBot_Truth_Expression \226\136\183 Fm (= Truth.Expression), displaying as \226\138\164 and \226\138\165."),
  ("FormUnaryConnective", "F.07", "Unary Logical Connective Formation Rule",
   "(((\240\157\155\130 \226\136\183 Truth.Expression), (FNeg_Truth_Truth_Expression \226\136\183 (Truth.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FNeg \240\157\155\130 \226\136\183 Fm) \226\134\166 (\194\172\240\157\155\130)))",
   "Unary formula constructor formation rule at Metalevel 1: from \240\157\155\130 \226\136\183 Truth.Expression (= Fm), apply FNeg_Truth_Truth_Expression (= Fm_id \226\136\152 EInject \226\136\152 HP \226\136\152 TpNeg) to construct FNeg \240\157\155\130 \226\136\183 Fm, displaying as (\194\172\240\157\155\130)."),
  ("FormBinaryConnective", "F.08", "Binary Logical Connective Formation Rule",
   "(((\240\157\155\130 \226\136\183 Truth.Expression), (\240\157\155\131 \226\136\183 Truth.Expression), (FImpl_Truth_Truth_Truth_Expression \226\136\183 ((Truth.Expression \195\151 Truth.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FImpl (\240\157\155\130, \240\157\155\131) \226\136\183 Fm) \226\134\166 (\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131)))",
   "Binary formula constructor formation rule at Metalevel 1: from \240\157\155\130 \226\136\183 Truth.Expression and \240\157\155\131 \226\136\183 Truth.Expression, apply FImpl_Truth_Truth_Truth_Expression, FIff_Truth_Truth_Truth_Expression, FAnd_Truth_Truth_Truth_Expression, or FOr_Truth_Truth_Truth_Expression (= Fm_id \226\136\152 EInject \226\136\152 HP \226\136\152 Tp*) to construct the compound formula of sort Fm."),
  ("FormNullaryClassConst", "F.09", "0-ary Class Constant Formation Rule",
   "(((CpEmptySet \226\136\183 Class_p), (CHEmptySet \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((CEmptySet_Class_Expression \226\136\183 Class.Expression) \226\134\166 \226\136\133))",
   "0-ary class-expression constructor formation rule across Stages 1a\226\128\1471c: pattern constructor Cp<Stem> \226\136\183 Class_p injects via HC into CH<Stem> \226\136\183 Class.Expre and via CEInject into C<Stem>_Class_Expression \226\136\183 Class.Expression (while semantic Class itself is Nonstored.t at Metalevel 0)."),
  ("FormUnaryClassOp", "F.10", "Unary Class Functional Symbol Formation Rule",
   "(((K \226\136\183 Class.Expression), (CPower_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CPower K \226\136\183 Class.Expression) \226\134\166 \240\157\146\171(K)))",
   "Unary class-expression constructor formation rule at Metalevel 1: from K \226\136\183 Class.Expression, apply C<Stem>_Class_Class_Expression (= CEInject \226\136\152 HC \226\136\152 Cp<Stem>, using the meta-level functional arrow \226\159\190 distinct from object-level set-function notation f : A \226\134\146 B) to construct the unary class expression of sort Class.Expression."),
  ("FormBinaryClassOp", "F.11", "Binary Class Functional Symbol Formation Rule",
   "(((A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (CBinUnion_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CBinUnion (A, B) \226\136\183 Class.Expression) \226\134\166 (A \226\136\170 B)))",
   "Binary class-expression constructor formation rule at Metalevel 1: from A \226\136\183 Class.Expression and B \226\136\183 Class.Expression, apply C<Stem>_Class_Class_Class_Expression (= CEInject \226\136\152 HC \226\136\152 Cp<Stem>) to construct the binary class expression of sort Class.Expression."),
  ("FormTernaryClassOp", "F.12", "Ternary & Conditional Functional Symbol Formation Rule",
   "(((\240\157\155\153 \226\136\183 Truth.Expression), (A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (CCond_Truth_Class_Class_Class_Expression \226\136\183 ((Truth.Expression \195\151 Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CCond (\240\157\155\153, A, B) \226\136\183 Class.Expression) \226\134\166 (IF \240\157\155\153 THEN A ELSE B FI)))",
   "Ternary class-expression constructor formation rule at Metalevel 1: apply CCond_Truth_Class_Class_Class_Expression (= CEInject \226\136\152 HC \226\136\152 CpCond) or CSubstVar_Class_Class_Class_Class_Expression (= CEInject \226\136\152 HC \226\136\152 CpSubstVar) to construct the conditional or variable-substitution class expression."),
  ("FormUnaryClassPred", "F.13", "Unary Class Predicate Symbol Formation Rule",
   "(((X \226\136\183 Class.Expression), (FIsSet_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIsSet X \226\136\183 Fm) \226\134\166 (X set)))",
   "Unary class-predicate constructor formation rule at Metalevel 1: from X \226\136\183 Class.Expression, apply F<Stem>_Class_Truth_Expression (= Fm_id \226\136\152 EInject \226\136\152 HP \226\136\152 Tp<Stem>) to construct the predicate formula of sort Fm (= Truth.Expression)."),
  ("FormBinaryClassPred", "F.14", "Binary Class Predicate Symbol Formation Rule",
   "(((X \226\136\183 Class.Expression), (Y \226\136\183 Class.Expression), (FIn_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIn (X, Y) \226\136\183 Fm) \226\134\166 (X \226\136\136 Y)))",
   "Binary class-predicate constructor formation rule at Metalevel 1: from X \226\136\183 Class.Expression and Y \226\136\183 Class.Expression, apply F<Stem>_Class_Class_Truth_Expression (= Fm_id \226\136\152 EInject \226\136\152 HP \226\136\152 Tp<Stem>) to construct the relational formula of sort Fm."),
  ("FormTypeConstructor", "F.15", "Conglomerate Type, Variable & Sort Formation Rule",
   "(((A \226\136\183 UCol), (UExpression \226\136\183 (UCol \226\159\190 UCol))) \226\148\128\226\148\128\226\148\128 ((addexpr A \226\136\183 UCol) \226\134\166 A.Expression))",
   "Metatheoretic sort and conglomerate type formation rule across UCol, Huge_Col (LPredicate : Class \226\134\146 Bool), and MKTD2-system type constructors (TArrow, TIff, TProd, UUnit, UVoid)."),
  ("FormMetaHygiene", "F.16", "Metatheoretic Reflection, Derivability & Hygiene Formation Rule",
   "(((\240\157\155\151 \226\136\183 Large.Term.Expression), (t \226\136\183 Large.Term.Expression), (x \226\136\183 Variable.Expression), (TpFFI \226\136\183 ((Large.Term.Expression \195\151 Large.Term.Expression \195\151 Variable.Expression) \226\159\190 Truth_p))) \226\148\128\226\148\128\226\148\128 ((FFFI (\240\157\155\151, t, x) \226\136\183 Fm) \226\134\166 Fm.FFI(t, x, \240\157\155\151)))",
   "Metalevel-1 reflection, derivability, and syntactic hygiene formation rule: operates on reified syntactic expressions (Large.Term.Expression / Variable.Expression via HQuote / HLT) to form FFFI (\240\157\155\151, t, x) = Fm_id (EInject (HP (TpFFI (\240\157\155\151, t, x)))) (displayed by dStr in 03_printers.ML:2606 as Fm.FFI(t, x, \240\157\155\151)), FIFV, FCtxIFV, NFV, FHolds (\240\157\152\158, \206\147 \226\138\162 \240\157\155\151), and Goedel coding operators (Enc, Dec, Emb).")
];

fun lookup_formation_catalog form_id =
  case List.find (fn (id, _, _, _, _) => id = form_id) formation_rule_catalog of
      SOME r => r
    | NONE => ("FormTypeConstructor", "F.15", "Conglomerate Type, Variable & Sort Formation Rule", "(((A \226\136\183 UCol), (UExpression \226\136\183 (UCol \226\159\190 UCol))) \226\148\128\226\148\128\226\148\128 ((addexpr A \226\136\183 UCol) \226\134\166 A.Expression))", "");

fun symbol_formation_rule_info slug =
  let
    val (form_id, custom_rule) =
      case slug of
          "forall-binder.html" =>
            ("FormQuantifier", "(((x \226\136\183 Variable), (A \226\136\183 Huge_Col.Expression), (\240\157\155\151 \226\136\183 Truth.Expression), (FFora_FmTyBound_Truth_Expression \226\136\183 (Fm_TyBound_t \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((Fora (TyVariable_id (x, A)) \240\157\155\151 \226\136\183 Fm) \226\134\166 (\226\136\128(x : A)\240\157\155\151)))")
        | "exists-binder.html" =>
            ("FormQuantifier", "(((x \226\136\183 Variable), (A \226\136\183 Huge_Col.Expression), (\240\157\155\151 \226\136\183 Truth.Expression), (FExis_FmTyBound_Truth_Expression \226\136\183 (Fm_TyBound_t \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((Exis (TyVariable_id (x, A)) \240\157\155\151 \226\136\183 Fm) \226\134\166 (\226\136\131(x : A)\240\157\155\151)))")
        | "uniq-binder.html" =>
            ("FormQuantifier", "(((v \226\136\183 Variable), (A \226\136\183 Huge_Col.Expression), (\240\157\155\151 \226\136\183 Truth.Expression), (FUniq_FmTyBound_Truth_Expression \226\136\183 (Fm_TyBound_t \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((Uniq (TyVariable_id (v, A)) \240\157\155\151 \226\136\183 Fm) \226\134\166 (!(v : A)\240\157\155\151)))")
        | "exists-uniq-binder.html" =>
            ("FormQuantifier", "(((v \226\136\183 Variable), (A \226\136\183 Huge_Col.Expression), (\240\157\155\151 \226\136\183 Truth.Expression), (FExisUniq_FmTyBound_Truth_Expression \226\136\183 (Fm_TyBound_t \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((ExisUniq (TyVariable_id (v, A)) \240\157\155\151 \226\136\183 Fm) \226\134\166 (\226\136\131!(v : A)\240\157\155\151)))")
        | "binders.html" =>
            ("FormQuantifier", "(((x \226\136\183 Variable), (A \226\136\183 Huge_Col.Expression), (\240\157\155\151 \226\136\183 Truth.Expression), (FFora_FmTyBound_Truth_Expression \226\136\183 (Fm_TyBound_t \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((Fora (TyVariable_id (x, A)) \240\157\155\151 \226\136\183 Fm) \226\134\166 (\226\136\128(x : A)\240\157\155\151)))")
        | "class-comprehension.html" =>
            ("FormClassComprehension", "(((x \226\136\183 Variable), (\240\157\155\151 \226\136\183 Truth.Expression), (CKappa_FmLBound_Class_Expression \226\136\183 (Fm_LBound_t \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CKappa (Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151))) \226\136\183 Class.Expression) \226\134\166 {x : Class | \240\157\155\151}))")
        | "iota-binder.html" =>
            ("FormDescriptionBinder", "(((x \226\136\183 Variable), (\240\157\155\151 \226\136\183 Truth.Expression), (CIota_FmLBound_Class_Expression \226\136\183 (Fm_LBound_t \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CIota (Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151))) \226\136\183 Class.Expression) \226\134\166 (\206\185(x : Class)\240\157\155\151)))")
        | "eps-binder.html" =>
            ("FormDescriptionBinder", "(((x \226\136\183 Variable), (\240\157\155\151 \226\136\183 Truth.Expression), (CEps_FmLBound_Class_Expression \226\136\183 (Fm_LBound_t \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CEps (Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151))) \226\136\183 Class.Expression) \226\134\166 (\206\181(x : Class)\240\157\155\151)))")
        | "tau-binder.html" =>
            ("FormDescriptionBinder", "(((x \226\136\183 Variable), (\240\157\155\151 \226\136\183 Truth.Expression), (CEps_FmLBound_Class_Expression \226\136\183 (Fm_LBound_t \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CEps (Fm_LBound_id (LBound_id (LVariable_id x, \240\157\155\151))) \226\136\183 Class.Expression) \226\134\166 (\207\132(x : Class)\240\157\155\151)))")
        | "lambda-binder.html" =>
            ("FormDependentBinder", "(((x \226\136\183 Variable), (A \226\136\183 Type), (t \226\136\183 Class.Expression)) \226\148\128\226\148\128\226\148\128 ((Lam (x, A, t) \226\136\183 Class.Expression) \226\134\166 (\206\187(x : A). t)))")
        | "sigma-binder.html" =>
            ("FormDependentBinder", "(((B \226\136\183 Class.Expression), (CSigma_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CSigma B \226\136\183 Class.Expression) \226\134\166 \206\163(B)))")
        | "pi-binder.html" =>
            ("FormDependentBinder", "(((B \226\136\183 Class.Expression), (CPi_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CPi B \226\136\183 Class.Expression) \226\134\166 \206\160(B)))")
        | "let-binder.html" =>
            ("FormLetSubstitution", "(((v \226\136\183 Variable), (t \226\136\183 A.Expression), (\240\157\155\151 \226\136\183 Truth.Expression)) \226\148\128\226\148\128\226\148\128 ((ELet (A, TTruth, t, LBound_id (LVariable_id v, \240\157\155\151)) \226\136\183 Fm) \226\134\166 (let v = t in \240\157\155\151)))")
        | "in-let-kw.html" =>
            ("FormLetSubstitution", "(((v \226\136\183 Variable), (t \226\136\183 A.Expression), (\240\157\155\151 \226\136\183 Truth.Expression)) \226\148\128\226\148\128\226\148\128 ((ELet (A, TTruth, t, LBound_id (LVariable_id v, \240\157\155\151)) \226\136\183 Fm) \226\134\166 (let v = t in \240\157\155\151)))")
        | "substitution-let.html" =>
            ("FormLetSubstitution", "(((v \226\136\183 Variable), (t \226\136\183 A.Expression), (\240\157\155\151 \226\136\183 Truth.Expression)) \226\148\128\226\148\128\226\148\128 ((ELet (A, TTruth, t, LBound_id (LVariable_id v, \240\157\155\151)) \226\136\183 Fm) \226\134\166 (let v = t in \240\157\155\151)))")
        | "top-const.html" =>
            ("FormNullaryFormulaConst", "(((TpTop \226\136\183 Truth_p), (HPTop \226\136\183 Truth.Expre)) \226\148\128\226\148\128\226\148\128 ((FTop_Truth_Expression \226\136\183 Fm) \226\134\166 \226\138\164))")
        | "bot-const.html" =>
            ("FormNullaryFormulaConst", "(((TpBot \226\136\183 Truth_p), (HPBot \226\136\183 Truth.Expre)) \226\148\128\226\148\128\226\148\128 ((FBot_Truth_Expression \226\136\183 Fm) \226\134\166 \226\138\165))")
        | "neg-conn.html" =>
            ("FormUnaryConnective", "(((\240\157\155\130 \226\136\183 Truth.Expression), (FNeg_Truth_Truth_Expression \226\136\183 (Truth.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FNeg \240\157\155\130 \226\136\183 Fm) \226\134\166 (\194\172\240\157\155\130)))")
        | "impl-conn.html" =>
            ("FormBinaryConnective", "(((\240\157\155\130 \226\136\183 Truth.Expression), (\240\157\155\131 \226\136\183 Truth.Expression), (FImpl_Truth_Truth_Truth_Expression \226\136\183 ((Truth.Expression \195\151 Truth.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FImpl (\240\157\155\130, \240\157\155\131) \226\136\183 Fm) \226\134\166 (\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131)))")
        | "iff-conn.html" =>
            ("FormBinaryConnective", "(((\240\157\155\130 \226\136\183 Truth.Expression), (\240\157\155\131 \226\136\183 Truth.Expression), (FIff_Truth_Truth_Truth_Expression \226\136\183 ((Truth.Expression \195\151 Truth.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIff (\240\157\155\130, \240\157\155\131) \226\136\183 Fm) \226\134\166 (\240\157\155\130 \226\159\183 \240\157\155\131)))")
        | "and-conn.html" =>
            ("FormBinaryConnective", "(((\240\157\155\130 \226\136\183 Truth.Expression), (\240\157\155\131 \226\136\183 Truth.Expression), (FAnd_Truth_Truth_Truth_Expression \226\136\183 ((Truth.Expression \195\151 Truth.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FAnd (\240\157\155\130, \240\157\155\131) \226\136\183 Fm) \226\134\166 (\240\157\155\130 \226\136\167 \240\157\155\131)))")
        | "or-conn.html" =>
            ("FormBinaryConnective", "(((\240\157\155\130 \226\136\183 Truth.Expression), (\240\157\155\131 \226\136\183 Truth.Expression), (FOr_Truth_Truth_Truth_Expression \226\136\183 ((Truth.Expression \195\151 Truth.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FOr (\240\157\155\130, \240\157\155\131) \226\136\183 Fm) \226\134\166 (\240\157\155\130 \226\136\168 \240\157\155\131)))")
        | "emptyset-const.html" =>
            ("FormNullaryClassConst", "(((CpEmptySet \226\136\183 Class_p), (CHEmptySet \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((CEmptySet_Class_Expression \226\136\183 Class.Expression) \226\134\166 \226\136\133))")
        | "universal-class-const.html" =>
            ("FormNullaryClassConst", "(((CpUnivClass \226\136\183 Class_p), (CHUnivClass \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((CUnivClass_Class_Expression \226\136\183 Class.Expression) \226\134\166 \240\157\146\177))")
        | "on-const.html" =>
            ("FormNullaryClassConst", "(((CpOrdinals \226\136\183 Class_p), (CHOrdinals \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((COrdinals_Class_Expression \226\136\183 Class.Expression) \226\134\166 On))")
        | "omega-const.html" =>
            ("FormNullaryClassConst", "(((CpOmega \226\136\183 Class_p), (CHOmega \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((COmega_Class_Expression \226\136\183 Class.Expression) \226\134\166 \207\137))")
        | "v-stage-graph-const.html" =>
            ("FormNullaryClassConst", "(((CpVStageGraph \226\136\183 Class_p), (CHVStageGraph \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((CVStageGraph_Class_Expression \226\136\183 Class.Expression) \226\134\166 VStageGraph))")
        | "set-rank-graph-const.html" =>
            ("FormNullaryClassConst", "(((CpSetRankGraph \226\136\183 Class_p), (CHSetRankGraph \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((CSetRankGraph_Class_Expression \226\136\183 Class.Expression) \226\134\166 SetRankGraph))")
        | "numeral-0.html" =>
            ("FormNullaryClassConst", "(((CpZero \226\136\183 Class_p), (CHZero \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((CZero_Class_Expression \226\136\183 Class.Expression) \226\134\166 0))")
        | "numeral-1.html" =>
            ("FormNullaryClassConst", "(((CpOne \226\136\183 Class_p), (CHOne \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((COne_Class_Expression \226\136\183 Class.Expression) \226\134\166 1))")
        | "numeral-2.html" =>
            ("FormNullaryClassConst", "(((CpTwo \226\136\183 Class_p), (CHTwo \226\136\183 Class.Expre)) \226\148\128\226\148\128\226\148\128 ((CTwo_Class_Expression \226\136\183 Class.Expression) \226\134\166 2))")
        | "numeral-3.html" =>
            ("FormNullaryClassConst", "(((CTwo_Class_Expression \226\136\183 Class.Expression), (CBinUnion_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CBinUnion (CTwo, CSingleton CTwo) \226\136\183 Class.Expression) \226\134\166 3))")
        | "empty-list-const.html" =>
            ("FormNullaryClassConst", "((XCtx \226\136\183 (Fm list \226\159\190 Ctx_p)) \226\148\128\226\148\128\226\148\128 ((XCtx [] \226\136\183 Ctx) \226\134\166 []))")
        | "power-op.html" =>
            ("FormUnaryClassOp", "(((K \226\136\183 Class.Expression), (CPower_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CPower K \226\136\183 Class.Expression) \226\134\166 \240\157\146\171(K)))")
        | "bigunion-op.html" =>
            ("FormUnaryClassOp", "(((X \226\136\183 Class.Expression), (CUnion_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CUnion X \226\136\183 Class.Expression) \226\134\166 (\226\139\131X)))")
        | "biginter-op.html" =>
            ("FormUnaryClassOp", "(((X \226\136\183 Class.Expression), (CInter_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CInter X \226\136\183 Class.Expression) \226\134\166 (\226\139\130X)))")
        | "dom-op.html" =>
            ("FormUnaryClassOp", "(((F \226\136\183 Class.Expression), (CDom_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CDom F \226\136\183 Class.Expression) \226\134\166 Dom(F)))")
        | "singleton-op.html" =>
            ("FormUnaryClassOp", "(((a \226\136\183 Class.Expression), (CSingleton_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CSingleton a \226\136\183 Class.Expression) \226\134\166 {a}))")
        | "card-op.html" =>
            ("FormUnaryClassOp", "(((K \226\136\183 Class.Expression), (CCard_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CCard K \226\136\183 Class.Expression) \226\134\166 |K|))")
        | "pr1-op.html" =>
            ("FormUnaryClassOp", "(((L \226\136\183 Class.Expression), (CPr1_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CPr1 L \226\136\183 Class.Expression) \226\134\166 pr1(L)))")
        | "pr2-op.html" =>
            ("FormUnaryClassOp", "(((L \226\136\183 Class.Expression), (CPr2_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CPr2 L \226\136\183 Class.Expression) \226\134\166 pr2(L)))")
        | "fst-op.html" =>
            ("FormUnaryClassOp", "(((p \226\136\183 \206\163(B)), (Fst \226\136\183 (Term \226\159\190 Term))) \226\148\128\226\148\128\226\148\128 ((Fst p \226\136\183 Dom(B)) \226\134\166 fst(p)))")
        | "snd-op.html" =>
            ("FormUnaryClassOp", "(((p \226\136\183 \206\163(B)), (Snd \226\136\183 (Term \226\159\190 Term))) \226\148\128\226\148\128\226\148\128 ((Snd p \226\136\183 B(fst(p))) \226\134\166 snd(p)))")
        | "transfinite-rec-op.html" =>
            ("FormUnaryClassOp", "(((G \226\136\183 Class.Expression), (CTransfiniteRec_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CTransfiniteRec G \226\136\183 Class.Expression) \226\134\166 TransfiniteRec(G)))")
        | "von-neumann-step-g-op.html" =>
            ("FormUnaryClassOp", "(((f \226\136\183 Class.Expression), (CVonNeumannStepG_Class_Class_Expression \226\136\183 (Class.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CVonNeumannStepG f \226\136\183 Class.Expression) \226\134\166 VonNeumannStepG(f)))")
        | "binunion-op.html" =>
            ("FormBinaryClassOp", "(((A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (CBinUnion_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CBinUnion (A, B) \226\136\183 Class.Expression) \226\134\166 (A \226\136\170 B)))")
        | "bininter-op.html" =>
            ("FormBinaryClassOp", "(((A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (CBinInter_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CBinInter (A, B) \226\136\183 Class.Expression) \226\134\166 (A \226\136\169 B)))")
        | "valof-op.html" =>
            ("FormBinaryClassOp", "(((F \226\136\183 Class.Expression), (x \226\136\183 Class.Expression), (CValOf_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CValOf (F, x) \226\136\183 Class.Expression) \226\134\166 F(x)))")
        | "image-op.html" =>
            ("FormBinaryClassOp", "(((f \226\136\183 Class.Expression), (A \226\136\183 Class.Expression), (CImage_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CImage (f, A) \226\136\183 Class.Expression) \226\134\166 f[A]))")
        | "upair-op.html" =>
            ("FormBinaryClassOp", "(((a \226\136\183 Class.Expression), (b \226\136\183 Class.Expression), (CUPair_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CUPair (a, b) \226\136\183 Class.Expression) \226\134\166 {a, b}))")
        | "opair-op.html" =>
            ("FormBinaryClassOp", "(((A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (COPair_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((COPair (A, B) \226\136\183 Class.Expression) \226\134\166 (A, B)))")
        | "ordered-pair.html" =>
            ("FormBinaryClassOp", "(((a \226\136\183 Class.Expression), (b \226\136\183 Class.Expression), (COPairKuratowski_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((COPairKuratowski (a, b) \226\136\183 Class.Expression) \226\134\166 opairK(a, b)))")
        | "mark-op.html" =>
            ("FormBinaryClassOp", "(((A \226\136\183 Class.Expression), (n \226\136\183 Class.Expression), (CMark_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CMark (A, n) \226\136\183 Class.Expression) \226\134\166 mark(A, n)))")
        | "restrict-op.html" =>
            ("FormBinaryClassOp", "(((F \226\136\183 Class.Expression), (A \226\136\183 Class.Expression), (CRestrict_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CRestrict (F, A) \226\136\183 Class.Expression) \226\134\166 Restrict(F, A)))")
        | "class-if-then-else.html" =>
            ("FormTernaryClassOp", "(((\240\157\155\153 \226\136\183 Truth.Expression), (A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (CCond_Truth_Class_Class_Class_Expression \226\136\183 ((Truth.Expression \195\151 Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CCond (\240\157\155\153, A, B) \226\136\183 Class.Expression) \226\134\166 (IF \240\157\155\153 THEN A ELSE B FI)))")
        | "simple-if.html" =>
            ("FormTernaryClassOp", "(((" ^ sTe ^ " \226\136\183 UCol), (b \226\136\183 Truth.Expression), (" ^ st1 ^ " \226\136\183 " ^ sTe ^ ".Expression), (" ^ st2 ^ " \226\136\183 " ^ sTe ^ ".Expression)) \226\148\128\226\148\128\226\148\128 ((EIf (b, " ^ st1 ^ ", " ^ st2 ^ ") \226\136\183 " ^ sTe ^ ".Expression) \226\134\166 simple_if(" ^ sTe ^ ", b, " ^ st1 ^ ", " ^ st2 ^ ")))")
        | "conditionals-if-dep.html" =>
            ("FormTernaryClassOp", "(((" ^ sTe ^ " \226\136\183 Bool \226\134\146 Type), (b \226\136\183 Bool), (" ^ st1 ^ " \226\136\183 " ^ sTe ^ "(true)), (" ^ st2 ^ " \226\136\183 " ^ sTe ^ "(false))) \226\148\128\226\148\128\226\148\128 ((" ^ sIfDep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ") \226\136\183 " ^ sTe ^ "(b))))")
        | "subst-var-op.html" =>
            ("FormTernaryClassOp", "(((t \226\136\183 Class.Expression), (x \226\136\183 Class.Expression), (v \226\136\183 Class.Expression), (CSubstVar_Class_Class_Class_Class_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression \195\151 Class.Expression) \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CSubstVar (t, x, v) \226\136\183 Class.Expression) \226\134\166 SubstVar(t, x, v)))")
        | "set-pred.html" =>
            ("FormUnaryClassPred", "(((X \226\136\183 Class.Expression), (FIsSet_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIsSet X \226\136\183 Fm) \226\134\166 (X set)))")
        | "proper-pred.html" =>
            ("FormUnaryClassPred", "(((K \226\136\183 Class.Expression), (FIsProper_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIsProper K \226\136\183 Fm) \226\134\166 (K proper)))")
        | "trans-pred.html" =>
            ("FormUnaryClassPred", "(((X \226\136\183 Class.Expression), (FTransitive_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FTransitive X \226\136\183 Fm) \226\134\166 Tr(X)))")
        | "ord-pred.html" =>
            ("FormUnaryClassPred", "(((X \226\136\183 Class.Expression), (FOrdinal_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FOrdinal X \226\136\183 Fm) \226\134\166 Ord(X)))")
        | "singleton-pred.html" =>
            ("FormUnaryClassPred", "(((s \226\136\183 Class.Expression), (FIsSingleton_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIsSingleton s \226\136\183 Fm) \226\134\166 (s singleton)))")
        | "set-valued-pred.html" =>
            ("FormUnaryClassPred", "(((F \226\136\183 Class.Expression), (FSetValued_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FSetValued F \226\136\183 Fm) \226\134\166 (F set-valued)))")
        | "concentrated-pred.html" =>
            ("FormUnaryClassPred", "(((F \226\136\183 Class.Expression), (FConcentrated_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FConcentrated F \226\136\183 Fm) \226\134\166 (F concentrated set values)))")
        | "flat-pred.html" =>
            ("FormUnaryClassPred", "(((F \226\136\183 Class.Expression), (FFlatProper_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FFlatProper F \226\136\183 Fm) \226\134\166 (F flat proper values)))")
        | "family-pred.html" =>
            ("FormUnaryClassPred", "(((F \226\136\183 Class.Expression), (FFamily_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FFamily F \226\136\183 Fm) \226\134\166 (F family)))")
        | "class-func-pred.html" =>
            ("FormUnaryClassPred", "(((F \226\136\183 Class.Expression), (FClassFunc_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FClassFunc F \226\136\183 Fm) \226\134\166 (F class-function)))")
        | "injective-pred.html" =>
            ("FormUnaryClassPred", "(((F \226\136\183 Class.Expression), (FInjective_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FInjective F \226\136\183 Fm) \226\134\166 (F injective)))")
        | "func-pred.html" =>
            ("FormUnaryClassPred", "(((f \226\136\183 Class.Expression), (FFunction_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FFunction f \226\136\183 Fm) \226\134\166 (f function)))")
        | "semi-singleton-pred.html" =>
            ("FormUnaryClassPred", "(((s \226\136\183 Class.Expression), (FSemiSingleton_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FSemiSingleton s \226\136\183 Fm) \226\134\166 (s semi-singleton)))")
        | "card-pred.html" =>
            ("FormUnaryClassPred", "(((C \226\136\183 Class.Expression), (FCardinal_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FCardinal C \226\136\183 Fm) \226\134\166 Card(C)))")
        | "hereditary-pred.html" =>
            ("FormUnaryClassPred", "(((U \226\136\183 Class.Expression), (FHereditary_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FHereditary U \226\136\183 Fm) \226\134\166 Hereditary(U)))")
        | "powerful-pred.html" =>
            ("FormUnaryClassPred", "(((U \226\136\183 Class.Expression), (FPowerful_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FPowerful U \226\136\183 Fm) \226\134\166 Powerful(U)))")
        | "pairful-pred.html" =>
            ("FormUnaryClassPred", "(((U \226\136\183 Class.Expression), (FPairful_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FPairful U \226\136\183 Fm) \226\134\166 Pairful(U)))")
        | "tight-pred.html" =>
            ("FormUnaryClassPred", "(((U \226\136\183 Class.Expression), (FTight_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FTight U \226\136\183 Fm) \226\134\166 Tight(U)))")
        | "universe-pred.html" =>
            ("FormUnaryClassPred", "(((U \226\136\183 Class.Expression), (FUniverse_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FUniverse U \226\136\183 Fm) \226\134\166 (U universe)))")
        | "nat-model-pred.html" =>
            ("FormUnaryClassPred", "(((M \226\136\183 Class.Expression), (FNatModel_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FNatModel M \226\136\183 Fm) \226\134\166 NatModel(M)))")
        | "ind-pred.html" =>
            ("FormUnaryClassPred", "(((X \226\136\183 Class.Expression), (FInductive_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FInductive X \226\136\183 Fm) \226\134\166 Ind(X)))")
        | "limit-ord-pred.html" =>
            ("FormUnaryClassPred", "(((A \226\136\183 Class.Expression), (FLimitOrd_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FLimitOrd A \226\136\183 Fm) \226\134\166 LimitOrd(A)))")
        | "indexed-union-closed-pred.html" =>
            ("FormUnaryClassPred", "(((U \226\136\183 Class.Expression), (FIndexedUnionClosed_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIndexedUnionClosed U \226\136\183 Fm) \226\134\166 IndexedUnionClosed(U)))")
        | "v-stage-laws-pred.html" =>
            ("FormUnaryClassPred", "(((V \226\136\183 Class.Expression), (FVStageLaws_Class_Truth_Expression \226\136\183 (Class.Expression \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FVStageLaws V \226\136\183 Fm) \226\134\166 VStageLaws(V)))")
        | "in-pred.html" =>
            ("FormBinaryClassPred", "(((x \226\136\183 Class.Expression), (Y \226\136\183 Class.Expression), (FIn_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FIn (x, Y) \226\136\183 Fm) \226\134\166 (x \226\136\136 Y)))")
        | "notin-pred.html" =>
            ("FormBinaryClassPred", "(((x \226\136\183 Class.Expression), (Y \226\136\183 Class.Expression), (FIn_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FNeg (FIn (x, Y)) \226\136\183 Fm) \226\134\166 (x \226\136\137 Y)))")
        | "eq-pred.html" =>
            ("FormBinaryClassPred", "(((X \226\136\183 Class.Expression), (Y \226\136\183 Class.Expression), (FEq_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FEq (X, Y) \226\136\183 Fm) \226\134\166 (X = Y)))")
        | "neq-pred.html" =>
            ("FormBinaryClassPred", "(((X \226\136\183 Class.Expression), (Y \226\136\183 Class.Expression), (FEq_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FNeg (FEq (X, Y)) \226\136\183 Fm) \226\134\166 (X \226\137\160 Y)))")
        | "sub-pred.html" =>
            ("FormBinaryClassPred", "(((X \226\136\183 Class.Expression), (Y \226\136\183 Class.Expression), (FSub_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FSub (X, Y) \226\136\183 Fm) \226\134\166 (X \226\138\134 Y)))")
        | "sss-pred.html" =>
            ("FormBinaryClassPred", "(((s \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (FSemiSub_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FSemiSub (s, B) \226\136\183 Fm) \226\134\166 (s sss B)))")
        | "card-leq-pred.html" =>
            ("FormBinaryClassPred", "(((A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (FCardLeq_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FCardLeq (A, B) \226\136\183 Fm) \226\134\166 (A \226\170\175 B)))")
        | "card-lt-pred.html" =>
            ("FormBinaryClassPred", "(((A \226\136\183 Class.Expression), (B \226\136\183 Class.Expression), (FCardLt_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FCardLt (A, B) \226\136\183 Fm) \226\134\166 (A \226\137\186 B)))")
        | "set-rank-laws-pred.html" =>
            ("FormBinaryClassPred", "(((R \226\136\183 Class.Expression), (V \226\136\183 Class.Expression), (FSetRankLaws_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FSetRankLaws (R, V) \226\136\183 Fm) \226\134\166 SetRankLaws(R, V)))")
        | "transfinite-approx-pred.html" =>
            ("FormBinaryClassPred", "(((G \226\136\183 Class.Expression), (g \226\136\183 Class.Expression), (FTransfiniteApprox_Class_Class_Truth_Expression \226\136\183 ((Class.Expression \195\151 Class.Expression) \226\159\190 Truth.Expression))) \226\148\128\226\148\128\226\148\128 ((FTransfiniteApprox (G, g) \226\136\183 Fm) \226\134\166 TransfiniteApprox(G, g)))")
        | "ffi-pred.html" =>
            ("FormMetaHygiene", "(((\240\157\155\151 \226\136\183 Large.Term.Expression), (t \226\136\183 Large.Term.Expression), (x \226\136\183 Variable.Expression), (TpFFI \226\136\183 ((Large.Term.Expression \195\151 Large.Term.Expression \195\151 Variable.Expression) \226\159\190 Truth_p))) \226\148\128\226\148\128\226\148\128 ((FFFI (\240\157\155\151, t, x) \226\136\183 Fm) \226\134\166 Fm.FFI(t, x, \240\157\155\151)))")
        | "ifv-pred.html" =>
            ("FormMetaHygiene", "(((v \226\136\183 Variable.Expression), (\240\157\155\151 \226\136\183 Large.Term.Expression), (TpIFV \226\136\183 ((Variable.Expression \195\151 Large.Term.Expression) \226\159\190 Truth_p))) \226\148\128\226\148\128\226\148\128 ((FIFV (v, \240\157\155\151) \226\136\183 Fm) \226\134\166 Fm.IFV(v, \240\157\155\151)))")
        | "fv-op.html" =>
            ("FormMetaHygiene", "(((\240\157\155\151 \226\136\183 Large.Term.Expression), (CpFV \226\136\183 (Large.Term.Expression \226\159\190 Class_p))) \226\148\128\226\148\128\226\148\128 ((CFV \240\157\155\151 \226\136\183 Class.Expression) \226\134\166 Fm.FV(\240\157\155\151)))")
        | "nfv-pred.html" =>
            ("FormMetaHygiene", "(((X \226\136\183 Huge.Col.Expression), (x \226\136\183 Variable.Expression), (\240\157\155\131 \226\136\183 Truth.Expression.Expression)) \226\148\128\226\148\128\226\148\128 ((NFV (X, x, \240\157\155\131) \226\136\183 SideCond) \226\134\166 NFV(X, x, (\240\157\155\131:Fm))))")
        | "fresh-pred.html" =>
            ("FormMetaHygiene", "(((x \226\136\183 Variable.Expression), (\240\157\155\131 \226\136\183 Large.Term.Expression)) \226\148\128\226\148\128\226\148\128 ((FNeg (FIFV (x, \240\157\155\131)) \226\136\183 Fm) \226\134\166 Fresh(x, \240\157\155\131)))")
        | "hygiene-ffi-fv.html" =>
            ("FormMetaHygiene", "(((\240\157\155\151 \226\136\183 Large.Term.Expression), (t \226\136\183 Large.Term.Expression), (x \226\136\183 Variable.Expression), (TpFFI \226\136\183 ((Large.Term.Expression \195\151 Large.Term.Expression \195\151 Variable.Expression) \226\159\190 Truth_p))) \226\148\128\226\148\128\226\148\128 ((FFFI (\240\157\155\151, t, x) \226\136\183 Fm) \226\134\166 Fm.FFI(t, x, \240\157\155\151)))")
        | "turnstile-derivability.html" =>
            ("FormMetaHygiene", "(((\240\157\152\158 \226\136\183 Theory.Expression), (\206\147 \226\136\183 Ctx.Expression), (\240\157\155\151 \226\136\183 Truth.Expression)) \226\148\128\226\148\128\226\148\128 ((FHolds (\240\157\152\158, EInject (HA (ApStmt (\206\147, \240\157\155\151)))) \226\136\183 Fm) \226\134\166 (\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)))")
        | "enc.html" =>
            ("FormMetaHygiene", "(((u \226\136\183 A.Expression), (CEnc \226\136\183 (A.Expression \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CEnc u \226\136\183 Class.Expression) \226\134\166 Enc(u)))")
        | "dec.html" =>
            ("FormMetaHygiene", "(((c \226\136\183 Class.Expression), (EDec \226\136\183 (Class.Expression \226\159\190 A.Expression))) \226\148\128\226\148\128\226\148\128 ((EDec c \226\136\183 A.Expression) \226\134\166 Dec(c)))")
        | "code.html" =>
            ("FormMetaHygiene", "(((\240\157\155\151 \226\136\183 Fm), (CEnc \226\136\183 (Fm \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CEnc \240\157\155\151 \226\136\183 Class.Expression) \226\134\166 Enc(\240\157\155\151)))")
        | "emb.html" =>
            ("FormMetaHygiene", "(((X \226\136\183 Class), (CEmb \226\136\183 (Class \226\159\190 Class.Expression))) \226\148\128\226\148\128\226\148\128 ((CEmb X \226\136\183 Class.Expression) \226\134\166 Emb(X)))")
        | "mu-interpretation.html" =>
            ("FormMetaHygiene", "(((A \226\136\183 UCol), (u \226\136\183 A.Expression)) \226\148\128\226\148\128\226\148\128 ((\206\188_A(u) \226\136\183 Class.Expression)))")
        | "eval.html" =>
            ("FormMetaHygiene", "(((e \226\136\183 Fm.Expression), (EEval \226\136\183 (Fm.Expression \226\159\190 Fm))) \226\148\128\226\148\128\226\148\128 ((EEval e \226\136\183 Fm) \226\134\166 eval(e)))")
        | "quotation.html" =>
            ("FormMetaHygiene", "(((\240\157\155\151 \226\136\183 Fm), (HQuote \226\136\183 (Fm \226\159\190 Fm.Expression))) \226\148\128\226\148\128\226\148\128 ((HQuote \240\157\155\151 \226\136\183 Fm.Expression) \226\134\166 \226\128\185\240\157\155\151\226\128\186))")
        | "antiquotation.html" =>
            ("FormMetaHygiene", "(((u \226\136\183 A.Expression), (EEval \226\136\183 (A.Expression \226\159\190 A))) \226\148\128\226\148\128\226\148\128 ((EEval u \226\136\183 A) \226\134\166 \226\159\168u\226\159\169))")
        | "binder-brackets.html" =>
            ("FormMetaHygiene", "(((\240\157\155\151 \226\136\183 Fm), (EEval \226\136\183 (Fm.Expression \226\159\190 Fm))) \226\148\128\226\148\128\226\148\128 ((\226\159\166\240\157\155\151\226\159\167 \226\136\183 Bool)))")
        | "metalevel-brackets.html" =>
            ("FormMetaHygiene", "(((v \226\136\183 Variable), (EVar \226\136\183 (Variable \226\159\190 A.Expression))) \226\148\128\226\148\128\226\148\128 ((EVar v \226\136\183 A.Expression) \226\134\166 \226\166\131v\226\166\132))")
        | "func-arrow.html" =>
            ("FormTypeConstructor", "(((A \226\136\183 Type), (B \226\136\183 Type), (TArrow \226\136\183 ((Type \195\151 Type) \226\159\190 Type))) \226\148\128\226\148\128\226\148\128 ((TArrow (A, B) \226\136\183 Type) \226\134\166 (A \226\134\146 B)))")
        | "type-iff.html" =>
            ("FormTypeConstructor", "(((A \226\136\183 Type), (B \226\136\183 Type), (TIff \226\136\183 ((Type \195\151 Type) \226\159\190 Type))) \226\148\128\226\148\128\226\148\128 ((TIff (A, B) \226\136\183 Type) \226\134\166 (A \226\134\148 B)))")
        | "prod-type.html" =>
            ("FormTypeConstructor", "(((A \226\136\183 Type), (B \226\136\183 Type), (UBinaryProduct \226\136\183 ((UCol \195\151 UCol) \226\159\190 UCol))) \226\148\128\226\148\128\226\148\128 ((UBinaryProduct (A, B) \226\136\183 Type) \226\134\166 (A \195\151 B)))")
        | "unit-type.html" =>
            ("FormTypeConstructor", "(((UUnit \226\136\183 UCol), (OpConstructor \226\136\183 (UCol \226\159\190 Large_O_p))) \226\148\128\226\148\128\226\148\128 ((TUnit \226\136\183 Type) \226\134\166 Unit))")
        | "void-type.html" =>
            ("FormTypeConstructor", "(((UVoid \226\136\183 UCol), (OpConstructor \226\136\183 (UCol \226\159\190 Large_O_p))) \226\148\128\226\148\128\226\148\128 ((TVoid \226\136\183 Type) \226\134\166 Void))")
        | "class-type.html" =>
            ("FormTypeConstructor", "(((UClass \226\136\183 UCol), (TClass \226\136\183 Huge_Col.Expre)) \226\148\128\226\148\128\226\148\128 ((TClass \226\136\183 Huge_Col) \226\134\166 Class))")
        | "bool-sort.html" =>
            ("FormTypeConstructor", "(((UTruth \226\136\183 UCol), (TTruth \226\136\183 UCol)) \226\148\128\226\148\128\226\148\128 ((TTruth \226\136\183 Type) \226\134\166 Bool))")
        | "prop-sort.html" =>
            ("FormTypeConstructor", "((TProp \226\136\183 Term) \226\148\128\226\148\128\226\148\128 ((TProp \226\136\183 Type) \226\134\166 Prop))")
        | "prop-bool.html" =>
            ("FormTypeConstructor", "(((UTruth \226\136\183 UCol), (TTruth \226\136\183 UCol)) \226\148\128\226\148\128\226\148\128 ((TTruth \226\136\183 Type) \226\134\166 Bool))")
        | "bool-true.html" =>
            ("FormTypeConstructor", "(((TpTop \226\136\183 Truth_p), (HPTop \226\136\183 Truth.Expre)) \226\148\128\226\148\128\226\148\128 ((FTop_Truth_Expression \226\136\183 Bool.Expression) \226\134\166 true))")
        | "bool-false.html" =>
            ("FormTypeConstructor", "(((TpBot \226\136\183 Truth_p), (HPBot \226\136\183 Truth.Expre)) \226\148\128\226\148\128\226\148\128 ((FBot_Truth_Expression \226\136\183 Bool.Expression) \226\134\166 false))")
        | "fm-sort.html" =>
            ("FormTypeConstructor", "(((UTruth \226\136\183 UCol), (UExpression \226\136\183 (UCol \226\159\190 UCol))) \226\148\128\226\148\128\226\148\128 ((UExpression UTruth \226\136\183 UCol) \226\134\166 Fm))")
        | "stmt-sort.html" =>
            ("FormTypeConstructor", "(((\206\147 \226\136\183 Ctx.Expression), (\240\157\155\151 \226\136\183 Truth.Expression), (ApStmt \226\136\183 ((Ctx.Expression \195\151 Truth.Expression) \226\159\190 Stmt_p))) \226\148\128\226\148\128\226\148\128 ((HA (ApStmt (\206\147, \240\157\155\151)) \226\136\183 Stmt.Expre) \226\134\166 (\206\147 \226\138\162 \240\157\155\151)))")
        | "ctx-sort.html" =>
            ("FormTypeConstructor", "(((\240\157\155\151 \226\136\183 Fm), (XCtx \226\136\183 (Fm list \226\159\190 Ctx_p))) \226\148\128\226\148\128\226\148\128 ((XCtx [\240\157\155\151] \226\136\183 Ctx) \226\134\166 [\240\157\155\151]))")
        | "theory-sort.html" =>
            ("FormTypeConstructor", "(((IpTau \226\136\183 Theory_p), (HI \226\136\183 (Theory_p \226\159\190 Theory.Expre))) \226\148\128\226\148\128\226\148\128 ((HI IpTau \226\136\183 Theory.Expre) \226\134\166 \240\157\152\155))")
        | "prf-sort.html" =>
            ("FormTypeConstructor", "(((s \226\136\183 Stmt.Expression), (PAssum_prf \226\136\183 (Truth.Expression \226\159\190 Prf_p))) \226\148\128\226\148\128\226\148\128 ((p \226\136\183 Prf)))")
        | "expression-sort.html" =>
            ("FormTypeConstructor", "(((A \226\136\183 UCol), (UExpression \226\136\183 (UCol \226\159\190 UCol))) \226\148\128\226\148\128\226\148\128 ((addexpr A \226\136\183 UCol) \226\134\166 A.Expression))")
        | "variable-sort.html" =>
            ("FormTypeConstructor", "(((v \226\136\183 string), (A \226\136\183 Huge_Col.Expression), (TyVariable_id \226\136\183 ((string \195\151 Huge_Col.Expression) \226\159\190 TyVariable_t))) \226\148\128\226\148\128\226\148\128 ((TyVariable_id (v, A) \226\136\183 Variable)))")
        | "name-sort.html" =>
            ("FormTypeConstructor", "(((x \226\136\183 string), (LVariable_id \226\136\183 (string \226\159\190 LVariable_t))) \226\148\128\226\148\128\226\148\128 ((LVariable_id x \226\136\183 Variable)))")
        | _ =>
            ("FormTypeConstructor", "(((x \226\136\183 Variable), (A \226\136\183 Huge_Col.Expression)) \226\148\128\226\148\128\226\148\128 ((TyVariable_id (x, A) \226\136\183 TyVariable_t) \226\134\166 (x : A)))")
    val (_, form_num, form_title, _, form_desc) = lookup_formation_catalog form_id
  in
    (form_id, form_num, form_title, custom_rule, form_desc)
  end;

fun formation_rule_metalevel_badge form_id =
  if form_id = "FormMetaHygiene" then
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
      "Standalone kernel syntactic formation rule record &mdash; <a href=\"../symbols/index.html\" style=\"color: #38bdf8;\">All Personal Symbol Pages</a> | <a href=\"../manual.html\" style=\"color: #38bdf8;\">Complete Entity Database</a>",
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
      "              <th class=\"field-name\">Formation Rule (ANSII)</th>\n" ^
      "              <td class=\"field-value formula-cell\"><div class=\"formula-ansii\">" ^ ansii_formula ^ "</div></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Kernel Grammar &amp; Arrow Disambiguation Note</th>\n" ^
      "              <td class=\"field-value proof-cell\">" ^ html_escape form_desc ^ " <br/><small style=\"color: #94a3b8;\"><strong>Notation Principle:</strong> Here <code>\226\136\183</code> (<code>::</code>) denotes meta-level SML sort/type classification, <code>\226\159\190</code> (<code>==&gt;</code>) denotes a genuine meta-level functional AST constructor arrow (distinct from object-level material implication <code>\226\128\148\226\134\146</code>, MKTD2-system function type <code>\226\134\146</code>, and relational set-function shorthand <code>f : A \226\134\146 B</code> meaning <code>(f function) \226\136\167 (Dom(f) = A) \226\136\167 (f[A] \226\138\134 B)</code>), and <code>\226\134\166</code> (<code>|-&gt;</code>) denotes the display projection <code>dStr</code>.</small></td>\n" ^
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
    hdr ^ body ^ html_footer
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
      sub_theory_label ^ " (Morse-Kelley + Tarski + Dunaev) &mdash; <a href=\"index.html\" style=\"color: #38bdf8;\">All Personal Symbol Pages</a> | <a href=\"../symbols.html\" style=\"color: #38bdf8;\">Full Symbol Registry</a>",
      "../",
      false
    )
    val (ast_ctor, ctor_args, binder_status, wanted_titles) = symbol_page_kernel_metadata slug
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
      case matching_entries of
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
      "            <td class=\"external-num\">Symbol (ANSII)</td>\n" ^
      "            <td class=\"external-entity formula-cell\">\n" ^
      "              <div class=\"formula-ansii\" style=\"font-size: 1.15rem; font-weight: 700;\"><code>" ^ html_escape sym_ansii ^ "</code></div>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Category</td>\n" ^
      "            <td class=\"external-entity\"><span class=\"badge badge-def\">" ^ category ^ "</span></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Metalevel</td>\n" ^
      "            <td class=\"external-entity\">" ^ (formation_rule_metalevel_badge form_id) ^ "</td>\n" ^
      "          </tr>\n" ^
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
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Defining &amp; Formation Laws (Personal Pages)</td>\n" ^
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
      "            <td class=\"external-num\">Formation Rule (ANSII)</td>\n" ^
      "            <td class=\"external-entity formula-cell\"><div class=\"formula-ansii\">" ^ form_ansii_linked ^ "</div></td>\n" ^
      "          </tr>\n" ^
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
    hdr ^ content ^ html_footer
  end;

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
        "              <th class=\"field-name\">Symbol (ANSII)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-ansii\"><a href=\"" ^ slug ^ "\" class=\"sym-link\"><code>" ^ html_escape sym_ansii ^ "</code></a></div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Personal Reference Page</th>\n" ^
        "              <td class=\"field-value entry-title-cell\"><a href=\"" ^ slug ^ "\" class=\"sym-link\"><strong>" ^ title ^ "</strong> (<code>symbols/" ^ slug ^ "</code>)</a></td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Category &amp; Signature</th>\n" ^
        "              <td class=\"field-value\"><span class=\"badge badge-def\">" ^ category ^ "</span> &nbsp; <code>" ^ html_escape sig_str ^ "</code></td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Defining &amp; Formation Laws</th>\n" ^
        "              <td class=\"field-value\">" ^ laws_summary_html ^ "</td>\n" ^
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
    val rows = List.map render_row (number_list 1 personal_symbol_pages)
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Personal Symbol Reference Pages (<code>generated/symbols/</code>)",
      "Dedicated reference pages explaining quotation/antiquotation (<code>\226\128\185...\226\128\186</code>, <code>\226\159\168...\226\159\169</code>), encoding/decoding (<code>Enc</code>, <code>Dec</code>), embedding (<code>Emb</code>), valuation (<code>\206\188_A</code>), conglomerate types (<code>Class</code>, <code>Type</code>), binders, and dependent conditionals (<code>" ^ sIfDep ^ "</code>) in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong>.",
      "../",
      false
    )
    val body =
      "  <section class=\"manual-section\" id=\"personal-symbols-index\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>Personal Symbol Reference Directory (" ^ Int.toString (List.length personal_symbol_pages) ^ " Dedicated Pages)</h2>\n" ^
      "      <p class=\"section-desc\">Every metatheoretic, reflection, type, binder, and structural symbol in <strong>MKTD1-system</strong> and <strong>MKTD2-system</strong> links directly to its corresponding personal page below rather than to an unrelated theorem.</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">ID</th>\n" ^
      "            <th class=\"col-entity\">Personal Symbol Page Record</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      String.concat rows ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n"
  in
    hdr ^ body ^ html_footer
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
   "symbols/prop-bool.html",
   [tbl_entry ("AxmPropConjLeft", "\226\136\167 Rules"), tbl_entry ("RulClassComprehension", "Extensionality \226\159\183")]),
  ("sym-and", "\226\136\167", "\\land", "Logical Connective (Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language Definition:</strong> Logical conjunction (\226\128\156both \240\157\155\130 and \240\157\155\131 hold simultaneously\226\128\157); in MKTD2-system, the non-dependent product proposition <code>A \195\151 B</code>. Characterized by A03 (left projection), A04 (right projection), and A05 (pairing introduction).",
   "symbols/prop-bool.html",
   [tbl_entry ("AxmPropConjLeft", "A03 \226\136\167-Elim 1"), tbl_entry ("AxmPropConjRight", "A04 \226\136\167-Elim 2"), tbl_entry ("AxmPropConjIntro", "A05 \226\136\167-Intro")]),
  ("sym-or", "\226\136\168", "\\lor", "Logical Connective (Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language Definition:</strong> Inclusive logical disjunction (\226\128\156at least one of \240\157\155\130 or \240\157\155\131 holds\226\128\157); in MKTD2-system, the sum / coproduct proposition. Characterized by A06 (left injection), A07 (right injection), and A08 (case analysis).",
   "symbols/prop-bool.html",
   [tbl_entry ("AxmPropDisjLeft", "A06 \226\136\168-Intro 1"), tbl_entry ("AxmPropDisjRight", "A07 \226\136\168-Intro 2"), tbl_entry ("AxmPropDisjElim", "A08 \226\136\168-Elim")]),
  ("sym-neg", "\194\172", "\\neg", "Logical Connective (Axiomatic / Defined)", "Fm \226\134\146 Fm  |  Bool \226\134\146 Bool",
   "<strong>[Axiomatic / Defined] Formal &amp; Natural-Language Definition:</strong> Logical negation (\226\128\156it is not the case that \240\157\155\130 holds\226\128\157), characterized by A09 <code>(\194\172\240\157\155\130) \226\134\146 (\240\157\155\130 \226\134\146 \226\138\165)</code>, A10 <code>(\240\157\155\130 \226\134\146 \240\157\155\131) \226\134\146 ((\240\157\155\130 \226\134\146 \194\172\240\157\155\131) \226\134\146 \194\172\240\157\155\130)</code>, and A12 <code>\240\157\155\130 \226\136\168 (\194\172\240\157\155\130)</code> (equivalent to <code>\194\172\240\157\155\130 \226\159\183 (\240\157\155\130 \226\134\146 \226\138\165)</code>).",
   "symbols/prop-bool.html",
   [tbl_entry ("AxmPropNegElim", "A09"), tbl_entry ("AxmPropNegIntro", "A10"), tbl_entry ("AxmPropExcludedMiddle", "A12 LEM")]),
  ("sym-top-bot", "\226\138\164 / \226\138\165", "\\top / \\bot", "Logical Constants (0-ary)", "Bool  |  Fm (when quoted \226\128\185\226\138\164\226\128\186, \226\128\185\226\138\165\226\128\186)",
   "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Verum <code>\226\138\164</code> is the unconditionally true proposition / canonical true value of <code>Bool</code>, postulated unconditionally by Axiom A13 (<code>" ^ ref_entry "AxmPropVerum" ^ ": \226\138\164</code>). Falsum <code>\226\138\165</code> is the absurd / unconditionally false proposition, governed by Axiom A11 (<code>" ^ ref_entry "AxmPropExFalso" ^ ": \226\138\165 \226\134\146 \240\157\155\130</code>, Ex Falso Quodlibet).",
   "symbols/prop-bool.html",
   [tbl_entry ("AxmPropExFalso", "A11 \226\138\165 \226\134\146 \240\157\155\130"), tbl_entry ("AxmPropVerum", "A13 \226\138\164 Verum Axiom"), tbl_entry ("AxmDiscourseNonEmpty", "(\226\136\131(K:Class)\226\138\164"), tbl_entry ("DefUniversalClass", "\240\157\146\177 = {x|\226\138\164}")]),
  ("sym-in", "\226\136\136", "\\in", "Binary Predicate Symbol (Kernel Primitive)", "Class \195\151 Class \226\134\146 Bool  |  Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> The fundamental undefinable binary relation of class theory, read \226\128\156class <code>x</code> is a member (element) of class <code>Y</code>\226\128\157. Because it is the primitive membership relation at the root of the ontology, it is not defined in terms of prior notions; instead, it is governed by Class Comprehension (" ^ ref_entry "RulClassComprehension" ^ " / " ^ ref_entry "AxmMetaClassComprehension" ^ "), Sethood (" ^ ref_entry "DefIsSet" ^ ": <code>x set \226\159\183 \226\136\131(Y:Class)(x \226\136\136 Y)</code>, i.e., only sets can be members of classes), and Extensionality (" ^ ref_entry "AxmExtensionality" ^ "). Never used for typing (use <code>:</code>).",
   "symbols/typing-colon.html",
   [tbl_entry ("RulClassComprehension", "Comprehension Rule"), tbl_entry ("DefIsSet", "Sethood Def"), tbl_entry ("AxmExtensionality", "Extensionality"), tbl_entry ("AxmMetaClassComprehension", "Comprehension Schema")]),
  ("sym-eq", "=", "=", "Binary Predicate Symbol (Primitive / Extensional)", "\206\160(A:Type). A \195\151 A \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Identity / equality of objects of the same type (\226\128\156<code>X</code> and <code>Y</code> denote the exact same mathematical entity\226\128\157). On classes, characterized by Left/Right Soundness of Membership (" ^ ref_entry "RulClassComprehension" ^ ": equal classes have the same elements and belong to the same classes), Class Extensionality (" ^ ref_entry "AxmExtensionality" ^ ": <code>(\226\136\128(z:Class)((z\226\136\136X)\226\159\183(z\226\136\136Y))) \226\134\146 (X=Y)</code>), and Intensionality (" ^ ref_entry "AxmIntensionality" ^ ").",
   "symbols/eq-pred.html",
   [tbl_entry ("AxmLeftInSound", "Left \226\136\136-Soundness"), tbl_entry ("AxmRightInSound", "Right \226\136\136-Soundness"), tbl_entry ("AxmExtensionality", "Extensionality"), tbl_entry ("AxmIntensionality", "Intensionality")]),
  ("sym-set-pred", "set / proper", "\\mathsf{set} / \\mathsf{proper}", "Unary Postfix Predicate Symbols (Defined)", "Class.Expression \226\134\146 Fm  |  Class \226\134\146 Bool",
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
  ("sym-family-multiword", "concentrated set values / flat proper values / family / set-valued / class-function / injective / function", "\\mathsf{concentrated\\ set\\ values} / \\mathsf{flat\\ proper\\ values} / \\mathsf{family} / \\mathsf{class\\text{-}function}", "Multi-Word &amp; Postfix Unary Predicate Symbols (Defined)", "Class.Expression \226\134\146 Fm  |  Class \226\134\146 Bool",
   "<strong>[Defined Indivisible Multi-Word &amp; Postfix Predicate Symbols] Formal Definitions:</strong> In mathematical logic, a 1-ary predicate symbol is a single syntactic operator of formation signature <code>Class.Expression \226\134\146 Fm</code> regardless of whether its surface notation contains spaces or hyphens. Specifically, <code>(F concentrated set values)</code> (<code>TpConcentrated</code>, " ^ ref_entry "DefHasConcentratedValues" ^ ") and <code>(F flat proper values)</code> (<code>TpFlat</code>, " ^ ref_entry "DefFlatValues" ^ ") are each <strong>one single indivisible multi-word unary postfix predicate symbol</strong> (NOT three separate word tokens), and Entry " ^ ref_entry "DefFamily" ^ " defines <code>(F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values))</code>. Likewise <code>(F set-valued)</code> (" ^ ref_entry "DefIsSetValued" ^ "), <code>(F class-function)</code> (" ^ ref_entry "DefClassFunction" ^ "), <code>(F injective)</code> (" ^ ref_entry "DefInjectiveClassFunction" ^ "), and <code>(f function)</code> (" ^ ref_entry "DefSetFunction" ^ ") are single unary postfix predicate symbols.",
   "symbols/family-pred.html",
   [tbl_entry ("DefHasConcentratedValues", "concentrated set values"), tbl_entry ("DefFlatValues", "flat proper values"), tbl_entry ("DefFamily", "family"), tbl_entry ("DefIsSetValued", "set-valued"), tbl_entry ("DefClassFunction", "class-function"), tbl_entry ("DefInjectiveClassFunction", "injective"), tbl_entry ("DefSetFunction", "function")]),
  ("sym-conditionals", "IF..FI / simple_if / " ^ sIfDep, "\\mathbf{IF..FI} / \\mathsf{simple\\_if} / \\mathsf{if}_{\\mathsf{dep}}", "Conditional Functional Symbols (Defined)", "Fm \195\151 Class \195\151 Class \226\134\146 Class  |  \206\160(b:Bool). T(b)",
   "<strong>[Defined] Formal Definitions:</strong> Class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}</code> where <code>\194\172(Enc(\226\166\131v\226\166\132) \226\136\136 FV(\240\157\155\153:Fm))</code> (" ^ ref_entry "DefClassConditional" ^ "); polymorphic <code>simple_if(T\226\130\145,\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 simple_if(T\226\130\145,\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code> (" ^ ref_entry "DefSimpleConditional" ^ "); dependent <code>" ^ sIfDep ^ "(\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 " ^ sIfDep ^ "(\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code> (" ^ ref_entry "DefDependentConditional" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("DefClassConditional", "IF-THEN-ELSE-FI"), tbl_entry ("DefSimpleConditional", "simple_if"), tbl_entry ("DefDependentConditional", "" ^ sIfDep ^ "")]),
  ("sym-quote-anti", "\226\128\185...\226\128\186 / \226\159\166...\226\159\167 / \226\166\131...\226\166\132", "\\lsaquo\\dots\\rsaquo / \\llbracket\\dots\\rrbracket / \\{\\!|\\dots|\\!\\}", "Kernel Quotation &amp; Antiquotation Operators (Primitive)", "A \226\134\146 A.Expression  |  A.Expression \226\134\146 A",
   "<strong>[Primitive / Undefinable Reflection Operators] Natural-Language Definition:</strong> Explicit syntax quotation <code>\226\128\185e\226\128\186</code> suspends evaluation of an expression <code>e:A</code> and returns its syntactic AST object of type <code>A.Expression</code> (e.g., <code>\226\128\185\240\157\155\151\226\128\186 : Fm = Bool.Expression</code>). Antiquotation / evaluation <code>\226\159\166u\226\159\167</code> splices or evaluates a syntactic expression <code>u:A.Expression</code> back into semantic level <code>A</code>. Binder-variable splice <code>\226\166\131v\226\166\132</code> injects a metavariable <code>v:Variable</code> into a binding site.",
   "symbols/quotation.html",
   [tbl_entry ("DefClassConditional", "Quotation in Class Conditional"), tbl_entry ("DefMetaInstantiation", "Meta-Instantiation"), tbl_entry ("AxmMetaClassComprehension", "Comprehension Schema"), tbl_entry ("ThmLoeb", "L\195\182b's Theorem")]),
  ("sym-enc-dec", "Enc / Dec / Emb / \206\188_A / eval", "\\mathsf{Enc} / \\mathsf{Dec} / \\mathsf{Emb} / \\mu_A / \\mathsf{eval}", "Kernel Reflection &amp; Coding Symbols (Primitive)", "A.Expression \226\134\146 Class  |  Type.Expression \226\134\146 Type",
   "<strong>[Primitive / Undefinable Metatheoretic Operators] Natural-Language Definition:</strong> <code>Enc</code> is the injective G\195\182del-Dunaev coding mapping syntactic AST objects into MKTD1 classes; <code>Dec</code> is its partial inverse decoding class codes back into syntax; <code>Emb</code> embeds lower-level objects into higher sorts; <code>\206\188_A</code> / <code>eval</code> interprets syntactic expressions into their semantic denotation in model/conglomerate <code>A</code>.",
   "symbols/enc.html",
   [tbl_entry ("DefClassConditional", "Enc in FV guard"), tbl_entry ("AxmSoundnessOfFullTheory", "Soundness of \240\157\152\141"), tbl_entry ("DefMetaInstantiation", "eval(A).Expression"), tbl_entry ("DefMetaGeneralisation", "Generalisation")]),
  ("sym-fv-ffi", "FV / Ctx.FV / FFI / NFV", "\\mathsf{FV} / \\mathsf{Ctx.FV} / \\mathsf{FFI} / \\mathsf{NFV}", "Kernel Syntactic Hygiene Symbols (Primitive)", "A.Expression \226\134\146 Class  |  A.Expression \195\151 Variable \195\151 Fm \226\134\146 Bool",
   "<strong>[Primitive Syntactic Hygiene Operators] Natural-Language Definition:</strong> <code>FV(e:A.Expression)</code> returns the class of encoded free variables occurring unbound in syntactic expression <code>e</code> (strictly requiring <code>.Expression</code> sort such as <code>Fm</code> or <code>Class.Expression</code>, never semantic <code>Bool</code>). <code>FFI((t:X.Expression),x,(\240\157\155\151:Fm))</code> holds iff no free variable of <code>t</code> becomes captured when substituted for free occurrences of <code>x</code> in <code>\240\157\155\151</code>. <code>NFV(X,x,(\240\157\155\131:Fm))</code> asserts that <code>x:X</code> does not occur free in <code>\240\157\155\131:Fm</code>.",
   "symbols/hygiene-ffi-fv.html",
   [tbl_entry ("RulForallInstantiation", "Forall Instantiation"), tbl_entry ("RulForallAbstraction", "Forall Abstraction"), tbl_entry ("DefClassConditional", "FV(\240\157\155\153:Fm"), tbl_entry ("DefMetaGeneralisation", "Ctx.FV(\206\147"), tbl_entry ("AxmMetaClassComprehension", "FFI((k:Class.Expression),\226\128\185x\226\128\186,(\240\157\155\151:Fm)")]),
  ("sym-binders", "\226\136\128 / \226\136\131 / \226\136\131! / ! / {x|\240\157\155\151} / \206\187 / \206\160 / \206\163", "\\forall / \\exists / \\exists! / ! / \\{x\\mid\\varphi\\} / \\lambda / \\Pi / \\Sigma", "Variable-Binding Operators (Binders)", "(Variable : Type) \195\151 Body \226\134\146 Term/Fm",
   "<strong>[Primitive &amp; Defined Binders] Formal &amp; Natural-Language Definitions:</strong> Universal <code>\226\136\128(x:A),\240\157\155\151</code> and Existential <code>\226\136\131(x:A),\240\157\155\151</code> are primitive quantifiers governed by FI/FA/EI/EA (" ^ ref_entry "RulClassComprehension" ^ "); Bounded quantifiers are defined macros: <code>\226\136\128(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\128(x:Class),((x\226\136\136Y)\226\134\146\240\157\155\151)</code> and <code>\226\136\131(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\131(x:Class),((x\226\136\136Y)\226\136\167\240\157\155\151)</code>; At-most-one <code>!(x:A),\240\157\155\151</code> (" ^ ref_entry "DefAtMostOneBinder" ^ ") and Unique existence <code>\226\136\131!(x:A),\240\157\155\151 \226\159\183 (\226\136\131(x:A),\240\157\155\151)\226\136\167(!(x:A),\240\157\155\151)</code> (" ^ ref_entry "DefExistsUniqueBinder" ^ ") are defined; Class comprehension <code>{x|\240\157\155\151}</code> (\206\186-binder) is the primitive class-forming binder governed by " ^ ref_entry "RulClassComprehension" ^ " / " ^ ref_entry "AxmMetaClassComprehension" ^ "; <code>\206\163</code> (" ^ ref_entry "DefSigmaModel" ^ ") and <code>\206\160 / \206\187</code> (" ^ ref_entry "DefSigmaModel" ^ ") are defined over set-valued families.",
   "symbols/binders.html",
   [tbl_entry ("RulForallInstantiation", "\226\136\128 Rules"), tbl_entry ("RulExistsInstantiation", "\226\136\131 Rules"), tbl_entry ("DefSigmaModel", "\206\163 Type"), tbl_entry ("DefSigmaModel", "\206\160 &amp; \206\187"), tbl_entry ("DefAtMostOneBinder", "! Def"), tbl_entry ("DefExistsUniqueBinder", "\226\136\131! Def"), tbl_entry ("AxmMetaClassComprehension", "{x|\240\157\155\151} Schema")])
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
   "symbols/prop-bool.html",
   [tbl_entry ("AxmPropWeakening", "Propositional Basis"), tbl_entry ("DefClassConditional", "Bool Formation")],
   [tbl_entry ("AxmPropExFalso", "\226\138\164 / true"), tbl_entry ("AxmPropNegIntro", "\226\138\165 / false")],
   [tbl_entry ("DefDependentConditional", "simple_if"), tbl_entry ("DefDependentConditional", "" ^ sIfDep ^ " Dependent Elim")],
   [tbl_entry ("DefDependentConditional", "simple_if(\226\138\164)=t\226\130\129, simple_if(\226\138\165)=t\226\130\130"), ("manual.html#" ^ "DefDependentConditional", "" ^ ref_entry "DefDependentConditional" ^ " (" ^ sIfDep ^ "(\226\138\164)=t\226\130\129, " ^ sIfDep ^ "(\226\138\165)=t\226\130\130)")],
   [tbl_entry ("AxmPropNegIntro", "Two-Valued Exhaustiveness / DNE")]),
  ("type-fm", "Fm  (= Bool.Expression)", "\\mathsf{Fm}", "Huge_Col (Syntactic Formula Expression Type; UExpression TTruth)",
   "symbols/fm-sort.html",
   [tbl_entry ("AxmSoundnessOfFullTheory", "Syntactic Formula Sort"), tbl_entry ("DefMetaInstantiation", "Fm Quantification")],
   [tbl_entry ("DefSimpleConditional", "Quotation \226\128\185...\226\128\186 : Fm"), tbl_entry ("DefMetaGeneralisation", "\226\128\185\226\136\128(v:A)\226\159\166\240\157\155\151\226\159\167\226\128\186")],
   [tbl_entry ("DefSimpleConditional", "Antiquotation \226\159\166\240\157\155\153\226\159\167 &amp; FV(\240\157\155\153:Fm"), tbl_entry ("AxmSoundnessOfFullTheory", "Soundness \226\159\166\207\136\226\159\167")],
   [tbl_entry ("DefMetaInstantiation", "let v = t in \226\159\166\240\157\155\151\226\159\167"), tbl_entry ("AxmMetaClassComprehension", "Substitution under FFI")],
   [tbl_entry ("AxmBaseSubtheoryOfFull", "Injectivity of Enc on Fm")]),
  ("type-sigma", "\206\163(a:A), B(a)", "\\Sigma(a:A), B(a)", "Dependent Sum Conglomerate / Pair Type (" ^ ref_entry "DefSigmaModel" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("DefSigmaModel", "\206\163 Formation over Family B")],
   [tbl_entry ("DefSigmaModel", "Dependent Pair \226\159\168a, b\226\159\169 : \206\163(a:A), B(a")],
   [tbl_entry ("DefSigmaModel", "Projections fst(p) : A, snd(p) : B(fst(p)")],
   [tbl_entry ("DefSigmaModel", "\206\163-Beta: fst(\226\159\168a,b\226\159\169)=a \226\136\167 snd(\226\159\168a,b\226\159\169)=b")],
   [tbl_entry ("DefSigmaModel", "\206\163-Eta: \226\159\168fst(p), snd(p)\226\159\169 = p")]),
  ("type-pi", "\206\160(a:A), B(a)", "\\Pi(a:A), B(a)", "Dependent Product Conglomerate / Function Type (" ^ ref_entry "DefPiPredicateModel" ^ ")",
   "symbols/binders.html",
   [tbl_entry ("DefPiPredicateModel", "\206\160 Formation over Family B")],
   [tbl_entry ("DefPiPredicateModel", "Lambda \206\187(a:A). t(a) : \206\160(a:A), B(a")],
   [tbl_entry ("DefValueAtArg", "Evaluation valOf(f, a"), tbl_entry ("DefPiPredicateModel", "Application f(a) : B(a")],
   [tbl_entry ("DefPiPredicateModel", "\206\160-Beta: (\206\187(a:A). t(a))(x) = t(x")],
   [tbl_entry ("DefPiPredicateModel", "\206\160-Eta: (\206\187(a:A). f(a)) = f")]),
  ("type-nat-omega", "Nat  /  \207\137", "\\mathsf{Nat} / \\omega", "Peano Natural Numbers / Smallest Successor-Inductive Ordinal (" ^ ref_entry "DefNaturalNumberModels" ^ ", " ^ ref_entry "DefOmega" ^ ")",
   "symbols/class-type.html",
   [tbl_entry ("DefInductiveClass", "Ind Predicate"), tbl_entry ("DefOmega", "\207\137 Def"), tbl_entry ("AxmOmegaIsSet", "Axiom of Infinity: \207\137 set")],
   [tbl_entry ("DefNaturalNumberModels", "0 = \226\136\133, n+1 = n \226\136\170 {n}"), tbl_entry ("ThmOmegaInductive", "Ind(\207\137")],
   [tbl_entry ("DefOmega", "\226\138\134-Minimality / Peano Induction: Ind(Q) \226\134\146 \207\137 \226\138\134 Q")],
   [tbl_entry ("DefNaturalNumberModels", "Peano Recursion Base &amp; Step")],
   [tbl_entry ("ThmOmegaInOrdinals", "\207\137 \226\136\136 On: Ordinal Extensionality")]),
  ("type-meta-sorts", "Ctx / Theory / Stmt / Prf / Variable / Type", "\\mathsf{Ctx}, \\mathsf{Theory}, \\mathsf{Stmt}, \\mathsf{Prf}, \\mathsf{Variable}, \\mathsf{Type}", "Kernel Metatheoretic &amp; Reflection Sorts",
   "symbols/theory-sort.html",
   [tbl_entry ("AxmSoundnessOfFullTheory", "Sequent &amp; Theory Sorts"), tbl_entry ("DefMetaInstantiation", "Type, Ctx, Variable Sorts")],
   [tbl_entry ("AxmBaseSubtheoryOfFull", "Sequent (\240\157\152\158, \206\147 \226\138\162 \240\157\155\151")],
   [tbl_entry ("AxmSoundnessOfFullTheory", "Soundness of \240\157\152\141"), tbl_entry ("DefMetaConecessitation", "CoNecessitation")],
   [tbl_entry ("DefMetaInstantiation", "eval(A) Type Evaluation")],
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
   "Variables ranging over arbitrary classes (including proper classes such as V, On), successor-inductive classes Q (" ^ ref_entry "DefOmega" ^ "), or conglomerate types A : Type (" ^ ref_entry "DefMetaInstantiation" ^ ").",
   "symbols/variables.html",
   [tbl_entry ("DefSubclass", "Subclass A \226\138\134 B"), tbl_entry ("DefSimpleConditional", "Branches A, B : Class"), tbl_entry ("DefOmega", "Ind(Q"), tbl_entry ("DefMetaInstantiation", "A : Type")]),
  ("var-func-family", "F, R, f, g, s", "F, R, f, g, s",
   "Relation, Family &amp; Class-Function Variables", "Class  |  Family  |  \206\160(a:A), B(a)",
   "Variables denoting relations, set-valued families, class-functions, or dependent functions.",
   "symbols/variables.html",
   [tbl_entry ("DefValueAtArg", "valOf(F, x"), tbl_entry ("DefClassFunction", "family(F"), tbl_entry ("DefInjectiveClassFunction", "class-function(F")]),
  ("var-meta-syntax", "v, k, t", "v, k, t",
   "Syntactic Variable-Name &amp; Term-Expression Variables", "Variable  |  Name  |  Class.Expression  |  eval(A).Expression",
   "Metatheoretic variables ranging over syntactic variable identifiers (v : Variable, x : Name) and object-language term expressions (k : Class.Expression, t : eval(A).Expression).",
   "symbols/variable-expression.html",
   [tbl_entry ("DefSimpleConditional", "v : Variable"), tbl_entry ("DefMetaInstantiation", "t : eval(A).Expression"), tbl_entry ("AxmMetaClassComprehension", "k : Class.Expression")]),
  ("var-dep-branches", sTe ^ ", " ^ st1 ^ ", " ^ st2, "T_{e}, t_{1}, t_{2}",
   "Subscripted Type-Family &amp; Conditional Branch Variables", "Type  |  (Bool \226\134\146 Type)  |  \226\159\166" ^ sTe ^ "\226\159\167",
   "Type-expression / family parameter " ^ sTe ^ " and true/false branch witnesses " ^ st1 ^ ", " ^ st2 ^ " in simple_if (" ^ ref_entry "DefDependentConditional" ^ ") and " ^ sIfDep ^ " (" ^ ref_entry "DefDependentConditional" ^ ").",
   "symbols/conditionals-if-dep.html",
   [tbl_entry ("DefDependentConditional", "simple_if"), tbl_entry ("DefDependentConditional", "" ^ sIfDep ^ "")]),
  ("var-ctx-theory", "\206\147, G, \240\157\152\171, \240\157\152\141, \240\157\152\140, \240\157\152\158", "\\Gamma, G, \\mathcal{T}, \\mathcal{F}, \\mathcal{E}, \\mathcal{W}",
   "Sequent Context &amp; Formal Theory Variables/Constants", "Ctx  |  Ctx.Expression  |  Theory",
   "Context variables (\206\147 : Ctx, G : Ctx.Expression) and formal theories: r.e. base theory \240\157\152\171, non-r.e. sound Henkin completion \240\157\152\141, unspecified elementary metatheory \240\157\152\140 \226\136\136 {I" ^ sSigma1 ^ ", PA, \240\157\152\171, NBG, MK}, and arbitrary theory \240\157\152\158.",
   "symbols/theory-sort.html",
   [tbl_entry ("AxmSoundnessOfFullTheory", "\240\157\152\171, \240\157\152\141"), tbl_entry ("DefMetaInstantiation", "\240\157\152\158, G:Ctx.Expression"), tbl_entry ("ThmLoeb", "\240\157\152\140, \240\157\152\171 in L\195\182b"), tbl_entry ("ThmSecondIncompleteness", "2nd Incompleteness")])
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
      "            <td class=\"external-entity\">" ^ expl ^ " (<a href=\"" ^ ppage ^ "\" class=\"sym-link\">Personal Page</a>)</td>\n" ^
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
    "        <li><strong>What a Symbol Is in Formal Logic (vs. Whitespace Lexemes)</strong>: In mathematical logic, a <em>symbol</em> of a formal language is an atomic syntactic constructor of the abstract syntax tree (AST) with a fixed arity and syntactic formation signature &mdash; <strong>not</strong> merely a whitespace-delimited English word. Consequently, multi-word postfix predicates such as <code>concentrated set values</code> (AST constructor <code>TpConcentrated</code>, Entry " ^ ref_entry "DefHasConcentratedValues" ^ ") and <code>flat proper values</code> (AST constructor <code>TpFlat</code>, Entry " ^ ref_entry "DefFlatValues" ^ "), which define <code>(F family) \226\159\183 ((F concentrated set values) \226\136\167 (F flat proper values))</code> in Entry " ^ ref_entry "DefFamily" ^ ", are each <strong>one single indivisible unary predicate symbol</strong>, tokenized and hyperlinked as a single unit across Unicode, LaTeX, and ANSII.</li>\n" ^
    "        <li><strong>Syntactic Formation Types vs. Semantic Interpretation Types</strong>: Every symbol carries two complementary type signatures: (1) its <strong>Syntactic Formation Type (Arity / AST Sort Signature)</strong> specifying how it constructs a syntactic term or formula (e.g., <code>Class.Expression \226\134\146 Class.Expression</code> for a unary functional symbol, <code>Class.Expression \226\134\146 Fm</code> for a unary predicate symbol, <code>Fm \195\151 Fm \226\134\146 Fm</code> for a binary logical connective, and <code>Variable \195\151 Fm \226\134\146 Class.Expression</code> for the class comprehension binder <code>{x | \240\157\155\151}</code>), and (2) its <strong>Semantic Interpretation Type</strong> under Tarski valuation <code>\226\159\166\194\183\226\159\167</code> (e.g., <code>Class \226\134\146 Class</code> or <code>Class \226\134\146 Bool</code>).</li>\n" ^
    "        <li><strong>The Four Non-Variable Symbol Classes</strong>: (a) <strong>Functional Symbols</strong> (0-ary constants <code>\226\136\133, \240\157\146\177, On, \207\137 : Class.Expression</code>; unary/binary/mixfix term constructors <code>\240\157\146\171(X), \226\139\131X, \226\139\130X, Dom(F), A\226\136\170B, A\226\136\169B, F(x), f[A], {a}, {a,b}, (A,B), |C|, Restrict(F,A), TransfiniteRec(G)</code>); (b) <strong>Predicate Symbols</strong> (primitive <code>\226\136\136, =</code> and defined prefix/infix/postfix relation constructors <code>\226\138\134, \226\170\175, \226\137\186, set, proper, singleton, set-valued, concentrated set values, flat proper values, family, class-function, injective, function, Tr, Ord, Card, Ind, Hereditary, Powerful, Pairful, Tight, universe</code> producing formulas in <code>Fm</code>); (c) <strong>Logical Connectives</strong> (<code>\194\172, \226\136\167, \226\136\168, \226\128\148\226\134\146, \226\159\183, \226\138\164, \226\138\165</code> on <code>Fm</code>); and (d) <strong>Variable-Binding Operators (Binders)</strong> (quantifiers <code>\226\136\128, \226\136\131, \226\136\131!, !</code>, class comprehension <code>{x | \240\157\155\151}</code>, descriptors <code>\206\185, \207\132, \206\181</code>, abstraction <code>\206\187, \206\160, \206\163</code>, and explicit substitution <code>let v = t in \240\157\155\151</code>).</li>\n" ^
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
        "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> Binary class-membership relation (\226\128\156class <code>x</code> is an element/member of class <code>Y</code>\226\128\157). Undefinable primitive at the root of the class-theoretic ontology; governed by Class Comprehension (" ^ ref_entry "RulClassComprehension" ^ " / " ^ ref_entry "AxmMetaClassComprehension" ^ "), Sethood (" ^ ref_entry "DefIsSet" ^ "), and Extensionality (" ^ ref_entry "AxmExtensionality" ^ "). Never used for typing (use <code>:</code>)."
    | "\226\136\137" =>
        "<strong>[Defined Relation] Natural-Language &amp; Formal Definition:</strong> Negated class membership relation (\226\128\156class <code>x</code> is not an element of class <code>Y</code>\226\128\157), defined as <code>(x \226\136\137 Y) \226\159\183 \194\172(x \226\136\136 Y)</code>."
    | "=" =>
        "<strong>[Primitive / Extensional] Natural-Language Definition:</strong> Identity relation (\226\128\156<code>X</code> and <code>Y</code> denote the same object\226\128\157); on classes, characterized by Left/Right \226\136\136-Soundness (" ^ ref_entry "RulClassComprehension" ^ "), Extensionality <code>(\226\136\128(z:Class)((z\226\136\136X)\226\159\183(z\226\136\136Y)))\226\134\146(X=Y)</code> (" ^ ref_entry "AxmExtensionality" ^ "), and Intensionality (" ^ ref_entry "AxmIntensionality" ^ ")."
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
        "<strong>[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "DefSigmaModel" ^ "):</strong> Dependent sum over a family <code>B</code>: <code>(x,y) \226\136\136 \206\163(B) \226\159\183 ((x\226\136\136Dom(B)) \226\136\167 (y\226\136\136B(x)))</code>."
    | "\206\160" =>
        "<strong>[Defined Binder / Type Constructor] Formal Definition (" ^ ref_entry "DefSigmaModel" ^ "):</strong> Dependent product over a family <code>B</code>: <code>(f : \206\160(B)) \226\159\183 ((f is a family) \226\136\167 (Dom(f)=Dom(B)) \226\136\167 \226\136\128(x\226\136\136Dom(B))(f(x)\226\136\136B(x)))</code>."
    | "\206\187" =>
        "<strong>[Defined / Primitive Binder] Formal Definition (" ^ ref_entry "DefSigmaModel" ^ "):</strong> Function / family abstraction <code>(\206\187(x:A). t(x))</code>; on classes, <code>(\206\187x. t) = {(x,s) | s sss t}</code> satisfying <code>(\206\187x. t)(x) = t</code> (" ^ ref_entry "ThmFamilyEvaluation" ^ ")."
    | "\226\170\175" =>
        "<strong>[Defined Relation] Formal Definition (" ^ ref_entry "DefPiPredicateModel" ^ "):</strong> Cardinality injection order: <code>(A \226\170\175 B) \226\159\183 \226\136\131(f:Class)((f is injective) \226\136\167 (A\226\138\134Dom(f)) \226\136\167 (f[A]\226\138\134B))</code>."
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
        "<strong>[Primitive / Defined Bracket] Natural-Language Definition:</strong> Left mathematical angle bracket: metatheoretic <em>antiquotation</em> (splicing) <code>\226\159\168u\226\159\169</code> of a syntactic expression into a quoted template <code>\226\128\185 ... \226\128\186</code>. It is NOT a quotation bracket (quotation is <code>\226\128\185 \226\128\186</code>) and NOT the valuation bracket <code>\226\159\166 \226\159\167</code>. (Open question: legacy use for dependent pairs <code>\226\159\168a,b\226\159\169 : \206\163(x:A),B(x)</code> is pending a notation decision.)"
    | "\226\159\169" =>
        "<strong>[Primitive / Defined Bracket] Natural-Language Definition:</strong> Right mathematical angle bracket closing an antiquotation <code>\226\159\168u\226\159\169</code> (see the left bracket). Not a quotation bracket and not a valuation bracket."
    | "\226\159\166" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left valuation (semantic evaluation) bracket <code>\226\159\166u\226\159\167</code> evaluating a syntactic expression <code>u:A.Expression</code> into the semantic sort <code>A</code> under the current assignment (not splicing; splicing into quotations is the antiquotation <code>\226\159\168 \226\159\169</code>)."
    | "\226\159\167" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right valuation (semantic evaluation) bracket closing <code>\226\159\166u\226\159\167</code>."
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
        else if String.isSubstring "symbols/variables.html" href orelse String.isSubstring "symbols/formula-metavariables.html" href orelse String.isSubstring "symbols/variable-expression.html" href then
          "<strong>[Typed Variable / Metavariable] Natural-Language Definition:</strong> " ^ html_escape desc ^ " &mdash; bound or free schematic variable governed by capture-avoiding substitution (<code>FFI</code>) and free-variable hygiene (<code>FV</code>); see <a href=\"" ^ href ^ "\" class=\"sym-link\"><code>" ^ html_escape href ^ "</code></a>."
        else if String.isSubstring "symbols/" href then
          "<strong>[Primitive / Structural Kernel Symbol] Natural-Language Definition:</strong> " ^ html_escape desc ^ " &mdash; see linked <a href=\"" ^ href ^ "\" class=\"sym-link\">Personal Symbol Reference Page</a> for full typing rules and formal semantics."
        else
          "<strong>[Defined / Axiomatic Kernel Symbol] Formal Specification:</strong> " ^ html_escape desc ^ " &mdash; formally specified at <a href=\"manual.html" ^ href ^ "\" class=\"sym-link\"><code>manual.html" ^ href ^ "</code></a>."
;
