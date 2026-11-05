(* ========================================================================= *)
(* symbol_pages.ML                                                           *)
(* Dedicated Personal Symbol Reference Pages (generated/symbols/*.html)      *)
(* Explains how each quotation/antiquotation, encoding/decoding, embedding,  *)
(* interpretation, type/sort, binder, conditional, and delimiter symbol      *)
(* should be understood in MKTD1 and MKTD2.                                  *)
(* ========================================================================= *)

val personal_symbol_pages : (string * string * string * string * string * string * string * string * string * (string * string) list) list = [
  ("quotation.html",
   "\226\128\185 ... \226\128\186",
   "\\lsaquo \\dots \\rsaquo",
   "Explicit Syntactic Quotation Brackets (Syntax Reflection)",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "Expression \226\134\146 Class (or Fm \226\134\146 Class)",
   "Reifies a syntactic formula or expression <code>e</code> into its canonical class-level AST / G\195\182del representation inside <strong>MKTD1</strong> and <strong>MKTD2</strong>.",
   "<p>In the <strong>Morse-Kelley + Tarski + Dunaev (MKTD1 / MKTD2)</strong> foundational framework, <code>\226\128\185\240\157\155\130\226\128\186</code> denotes <strong>explicit syntactic quotation</strong> (Corner / Guillemet Quotation). Rather than confusing a formula <code>\240\157\155\130 : Fm</code> (or proposition <code>P : Prop</code>) with its syntactic code inside the universe of classes, quotation explicitly bridges the syntactic level and the object-class level:</p>" ^
   "<ul>" ^
   "<li><strong>No Implicit Confusion of Syntax and Semantics</strong>: A bare formula <code>\240\157\155\130</code> asserts truth when proved as a theorem, whereas <code>\226\128\185\240\157\155\130\226\128\186</code> denotes the structured syntactic object (or class code via <code>Enc(\240\157\155\130)</code>) representing the AST of <code>\240\157\155\130</code>.</li>" ^
   "<li><strong>Compositional Quasi-Quotation</strong>: Inside a quoted expression <code>\226\128\185 ... \226\128\186</code>, logical connectives and binders are quoted as AST constructors unless spliced via antiquotation <code>\226\159\168 ... \226\159\169</code>.</li>" ^
   "<li><strong>Role in Reflection &amp; Incompleteness</strong>: Used throughout Section 3.72&ndash;3.78, Section 4 (Metalogical Laws), and Section 5 (L\195\182b's Theorem 5.01 and G\195\182del's Second Incompleteness Theorem 5.02) to state provability <code>\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130\226\128\186</code> cleanly.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130\226\128\186) \226\136\167 (\240\157\146\175 \226\138\162 \226\128\185\240\157\155\131\226\128\186) \226\135\146 (\240\157\146\175 \226\138\162 \226\128\185\240\157\155\130 \226\136\167 \240\157\155\131\226\128\186)",
   [("../manual.html#item-3.77", "Entry 3.77: Conjunction introduction under provability"),
    ("../manual.html#item-5.01", "Entry 5.01: L\195\182b's Theorem"),
    ("../manual.html#item-5.02", "Entry 5.02: G\195\182del's Second Incompleteness Theorem"),
    ("antiquotation.html", "Explicit Antiquotation \226\159\168 ... \226\159\169"),
    ("enc.html", "Syntactic Encoding Enc")]),

  ("antiquotation.html",
   "\226\159\168 ... \226\159\169",
   "\\langle \\dots \\rangle",
   "Explicit Syntactic Antiquotation / Splicing Brackets &amp; Tuple Delimiters",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "Class \226\134\146 Expression (inside \226\128\185...\226\128\186) | Dependent Pair Constructor",
   "Splices an evaluated meta-expression or class code into a quoted syntactic template <code>\226\128\185 ... \226\128\186</code>; also used as structural angle brackets for pairs/tuples.",
   "<p>In <strong>MKTD1</strong> and <strong>MKTD2</strong>, the angle brackets <code>\226\159\168 ... \226\159\169</code> serve two closely documented roles:</p>" ^
   "<ol>" ^
   "<li><strong>Explicit Antiquotation (Unquotation / Splicing) inside <code>\226\128\185 ... \226\128\186</code></strong>: When writing a quoted formula <code>\226\128\185 \226\136\128x:Class. \226\159\168\240\157\155\130(x)\226\159\169 \226\128\186</code>, the sub-expression inside <code>\226\159\168 ... \226\159\169</code> is evaluated at the outer level and spliced into the AST being constructed. Specifically, <code>\226\128\185 \226\159\168Dec(c)\226\159\169 \226\128\186</code> reconstructs the syntax tree coded by <code>c</code>.</li>" ^
   "<li><strong>Ordered Tuple / Pair Construction</strong>: Outside quotation contexts, <code>\226\159\168a, b\226\159\169</code> or <code>(x, y)</code> denotes ordered pairing (Entry 3.04 / dependent pair in Entry 3.27).</li>" ^
   "</ol>",
   "\226\128\185(\240\157\146\175 \226\138\162 \226\159\168Enc(\240\157\155\130)\226\159\169) \226\135\146 \240\157\155\130\226\128\186",
   [("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    ("enc.html", "Syntactic Encoding Enc"),
    ("dec.html", "Syntactic Decoding Dec"),
    ("../manual.html#item-3.04", "Entry 3.04: Ordered pair (x,y)")]),

  ("binder-brackets.html",
   "\226\159\166 ... \226\159\167",
   "\\llbracket \\dots \\rrbracket",
   "White Square Brackets (Binder Scope, Denotation &amp; Explicit Substitution)",
   "Binders, Scopes &amp; Substitution",
   "Binder Scope / Explicit Substitution / Semantic Denotation Bracket",
   "Delimits bound variable scopes in class comprehension and binders (<code>\226\159\166x:Class | \240\157\155\130(x)\226\159\167</code>), explicit substitution <code>\240\157\155\130\226\159\166x \226\134\164 t\226\159\167</code>, and semantic evaluation.",
   "<p>The double white square brackets <code>\226\159\166 ... \226\159\167</code> (Unicode U+27E6 / U+27E7) are used in the Obelisk Proof Assistant whenever a syntactic construct needs unambiguous meta-level grouping distinct from ordinary term parentheses <code>( ... )</code>:</p>" ^
   "<ul>" ^
   "<li><strong>Binder &amp; Comprehension Scopes</strong>: Delimiting the body of universal/existential quantifiers, class comprehensions, and operator bindings so nested parentheses inside terms never collide with binder boundaries.</li>" ^
   "<li><strong>Semantic Denotation / Evaluation</strong>: Representing the semantic interpretation <code>\226\159\166e\226\159\167_A = \206\188_A(e)</code> of a syntactic expression <code>e</code> under valuation <code>A</code>.</li>" ^
   "</ul>",
   "\226\159\166x:Class | \240\157\155\130(x)\226\159\167",
   [("metalevel-brackets.html", "Metalevel Braces \226\166\131 ... \226\166\132 and \226\159\170 ... \226\159\171"),
    ("mu-interpretation.html", "Term Interpretation / Valuation \206\188_A"),
    ("../manual.html#item-3.02", "Entry 3.02: Class Comprehension Schema"),
    ("../manual.html#item-4.01", "Entry 4.01: Class Comprehension Axiom Schema (Meta)")]),

  ("metalevel-brackets.html",
   "\226\166\131 ... \226\166\132  /  \226\159\170 ... \226\159\171",
   "\\{\\!| \\dots |\\!\\} \\; / \\; \\llangle \\dots \\rrangle",
   "Metalevel Comprehension Braces &amp; Double Angle Brackets",
   "Quotation &amp; Antiquotation (Reflection Layer)",
   "Meta-Comprehension / Metatheoretic Structural Delimiters",
   "Distinguishes metatheoretic set/class comprehension and AST packaging (<code>\226\166\131 ... \226\166\132</code> and <code>\226\159\170 ... \226\159\171</code>) from object-level braces <code>{ ... }</code> and single angle brackets <code>\226\159\168 ... \226\159\169</code>.",
   "<p>In <strong>MKTD1</strong> and <strong>MKTD2</strong>, object-level class comprehension uses <code>{x:Class | \240\157\155\130(x)}</code> (or the canonical binder <code>(\206\186(x:Class). \240\157\155\130(x))</code>). When reasoning in the metatheory about syntactic environments, AST node tuples, or conglomerate-level collections, we use:</p>" ^
   "<ul>" ^
   "<li><strong>White Curly Brackets <code>\226\166\131 ... \226\166\132</code> (U+2983 / U+2984)</strong>: Meta-level collection or comprehension over syntactic objects/classes.</li>" ^
   "<li><strong>Double Angle Brackets <code>\226\159\170 ... \226\159\171</code> (U+27EA / U+27EB)</strong>: Meta-level AST node packaging, telescope grouping, and deep quotation contexts.</li>" ^
   "</ul>",
   "\226\166\131 x:Class | \240\157\155\130(x) \226\166\132",
   [("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    ("binder-brackets.html", "White Square Brackets \226\159\166 ... \226\159\167"),
    ("delimiters-brackets.html", "Structural Parentheses &amp; Braces")]),

  ("enc.html",
   "Enc",
   "\\mathsf{Enc}",
   "Syntactic Encoding Operator (AST \226\134\146 Class Code)",
   "Encoding, Decoding &amp; Reflection",
   "Expression \226\134\146 Class  (and Fm \226\134\146 Class, Prf \226\134\146 Class)",
   "Injectively encodes any syntactic expression, formula, context, or proof tree into a first-order set/class code in <strong>MKTD1</strong> / <strong>MKTD2</strong>.",
   "<p><strong>How to Understand <code>Enc</code>:</strong></p>" ^
   "<p>In Dunaev's refinement of Morse-Kelley + Tarski (<strong>MKTD1</strong> and <strong>MKTD2</strong>), syntax is reflected directly inside the universe of classes rather than only in natural numbers via ad-hoc prime powers. <code>Enc(e)</code> maps a syntactic entity <code>e</code> (such as a variable, class expression, formula <code>\240\157\155\130 : Fm</code>, or proof <code>p : Prf</code>) to its canonical hereditary set/class tree representation:</p>" ^
   "<ul>" ^
   "<li><strong>Injectivity &amp; Structural Recursion</strong>: Each AST constructor has a distinct tag, so <code>Enc(e_1) = Enc(e_2) \226\135\146 e_1 = e_2</code>.</li>" ^
   "<li><strong>Round-Trip Inversion with <code>Dec</code></strong>: For every well-formed syntactic object <code>e</code>, <code>Dec(Enc(e)) = e</code> (see Entries 4.01&ndash;4.02).</li>" ^
   "<li><strong>Connection to Quotation</strong>: For a static formula <code>\240\157\155\130</code>, its quotation <code>\226\128\185\240\157\155\130\226\128\186</code> evaluates to <code>Enc(\240\157\155\130)</code>; superscript <code>\240\157\155\130\225\182\156\225\181\146\225\181\136\225\181\137</code> is shorthand for <code>Enc(\240\157\155\130)</code>.</li>" ^
   "</ul>",
   "\226\136\128(e:Expression). (Dec(Enc(e)) = e)",
   [("dec.html", "Syntactic Decoding Operator Dec"),
    ("code.html", "G\195\182del Code Superscript \225\182\156\225\181\146\225\181\136\225\181\137"),
    ("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186"),
    ("../manual.html#item-4.01", "Entry 4.01: Class Comprehension Axiom Schema (Meta)"),
    ("../manual.html#item-4.02", "Entry 4.02: Generalisation (Meta)")]),

  ("dec.html",
   "Dec",
   "\\mathsf{Dec}",
   "Syntactic Decoding / Reflection Operator (Class Code \226\134\146 AST)",
   "Encoding, Decoding &amp; Reflection",
   "Class \226\134\146 Expression  (or Class \226\134\146 Fm)",
   "Decodes a class-level syntactic code back into the corresponding syntactic expression or formula in the reflection layer.",
   "<p><strong>How to Understand <code>Dec</code>:</strong></p>" ^
   "<p><code>Dec</code> is the left-inverse of <code>Enc</code>. Given a class <code>c : Class</code> that encodes a syntactic expression or formula, <code>Dec(c)</code> recovers the syntactic AST object so that it can participate in meta-rules (such as Entry 4.01 Class Comprehension Schema and Entry 4.02 Generalisation) or be interpreted via <code>\206\188_A(Dec(c))</code>:</p>" ^
   "<ul>" ^
   "<li><strong>Cancellation Law</strong>: <code>Dec(Enc(e)) = e</code> for every syntactic object <code>e</code>.</li>" ^
   "<li><strong>Semantic Bridge</strong>: Combining <code>Dec</code> with valuation <code>\206\188_A</code> yields truth/denotation of coded syntax: <code>\206\188_A(Dec(c))</code> evaluates the class-coded expression <code>c</code> under assignment <code>A</code>.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 (\226\159\166\240\157\146\158\226\159\167 \226\138\166 Dec(Enc(\240\157\155\130)))) \226\135\146 (\240\157\146\175 \226\138\162 (\226\159\166\240\157\146\158\226\159\167 \226\138\166 (\226\136\128x:Class. \240\157\155\130)))",
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("mu-interpretation.html", "Term Interpretation / Valuation \206\188_A"),
    ("../manual.html#item-4.01", "Entry 4.01: Class Comprehension Axiom Schema (Meta)"),
    ("../manual.html#item-4.02", "Entry 4.02: Generalisation (Meta)")]),

  ("code.html",
   "\225\182\156\225\181\146\225\181\136\225\181\137",
   "{}^{\\mathsf{code}}",
   "G\195\182del / Syntactic Code Superscript Operator",
   "Encoding, Decoding &amp; Reflection",
   "Fm \226\134\146 Class  (Postfix Superscript for Enc)",
   "Postfix notation <code>\240\157\155\130\225\182\156\225\181\146\225\181\136\225\181\137</code> for the canonical syntactic encoding <code>Enc(\240\157\155\130)</code> of a formula or statement.",
   "<p>The superscript modifier <code>\225\182\156\225\181\146\225\181\136\225\181\137</code> (rendered in LaTeX as <code>{}^{\\mathsf{code}}</code>) is a concise postfix notation for <code>Enc(...)</code> used in metatheoretic deduction rules (Entries 3.72&ndash;3.75):</p>" ^
   "<ul>" ^
   "<li>For any formula or sequent statement <code>S</code>, <code>S\225\182\156\225\181\146\225\181\136\225\181\137 \226\137\161 Enc(S) : Class</code>.</li>" ^
   "<li>Allows object-level provability predicates and theory membership to apply directly to encoded statements while keeping formulas visually compact.</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)\225\182\156\225\181\146\225\181\136\225\181\137)",
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("../manual.html#item-3.72", "Entry 3.72: Context weakening (meta)"),
    ("../manual.html#item-3.75", "Entry 3.75: Modus Ponens (meta)")]),

  ("emb.html",
   "Emb  /  \226\134\170",
   "\\mathsf{Emb} \\; / \\; \\hookrightarrow",
   "Canonical Embedding Operator (Deep-to-Shallow / Subsort / Universe Embedding)",
   "Embedding &amp; Interpretation",
   "Class \226\134\146 Expression  |  Sub-Universe \226\134\170 Ambient Class",
   "Canonically embeds a semantic class or lower-level object into the syntactic expression layer (numeral/constant injection) or embeds a sub-conglomerate into a larger domain.",
   "<p><strong>How to Understand Embedding (<code>Emb</code> / <code>\226\134\170</code>) in MKTD1 &amp; MKTD2:</strong></p>" ^
   "<p>Whereas <code>Enc : Expression \226\134\146 Class</code> maps a syntactic expression to its code, <strong>Embedding</strong> <code>Emb : Class \226\134\146 Expression</code> (written symbolically with the hook arrow <code>\226\134\170</code>) maps an object-level class <code>X : Class</code> to the canonical syntactic expression denoting <code>X</code> (analogous to Feferman's dot/numeral operator <code>x \226\134\166 \226\128\185x\226\128\186</code> in modal/provability logic):</p>" ^
   "<ul>" ^
   "<li><strong>Semantic Evaluation Law</strong>: Evaluating the embedded expression <code>Emb(X)</code> under any valuation <code>A</code> returns the class <code>X</code> itself: <code>\206\188_A(Emb(X)) = X</code>.</li>" ^
   "<li><strong>Substitution into Quoted Formulas</strong>: Allows parameterizing quoted formulas by actual classes via <code>\226\128\185 \240\157\155\130(\226\159\168Emb(X)\226\159\169) \226\128\186</code>.</li>" ^
   "<li><strong>Variant 1 \226\134\170 Variant 2 Bridge</strong>: Also denotes the structure-preserving embedding of Variant 1 first-order derivations into Variant 2 higher-order proof terms.</li>" ^
   "</ul>",
   "\226\136\128(X:Class). (\206\188_A(Emb(X)) = X)",
   [("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("mu-interpretation.html", "Term Interpretation / Valuation \206\188_A"),
    ("quotation.html", "Explicit Quotation \226\128\185 ... \226\128\186")]),

  ("mu-interpretation.html",
   "\206\188_A",
   "\\mu_{A}",
   "Explicit Term Interpretation / Semantic Valuation Map",
   "Embedding &amp; Interpretation",
   "(Variable \226\134\146 Class) \226\134\146 Expression \226\134\146 Class",
   "Evaluates a syntactic expression <code>e : Expression</code> into the semantic class it denotes under variable assignment <code>A : Variable \226\134\146 Class</code>.",
   "<p><strong>How to Understand <code>\206\188_A</code> (Semantic Interpretation / Valuation):</strong></p>" ^
   "<p>In <strong>MKTD1</strong> (specifically Entry 4.01 Class Comprehension Schema and Entry 4.02 Generalisation), syntactic expressions <code>e : Expression</code> are carefully distinguished from the semantic classes they denote. Given a variable assignment <code>A</code> mapping syntactic variables to classes:</p>" ^
   "<ul>" ^
   "<li><strong>Variable Lookup</strong>: For a syntactic variable <code>v : Variable</code>, <code>\206\188_A(v) = A(v) : Class</code>.</li>" ^
   "<li><strong>Compositional Tarski Semantics</strong>: <code>\206\188_A</code> commutes with syntactic constructors and class comprehension so that <code>x \226\136\136 \206\188_A(\226\159\166v | \240\157\155\130\226\159\167)</code> holds iff <code>\240\157\155\130</code> holds when <code>v</code> is assigned <code>x</code> (provided hygiene condition <code>NFV(e, x)</code> holds).</li>" ^
   "<li><strong>Bridge Between Syntax and Semantics</strong>: While <code>Enc</code> and <code>Dec</code> translate between ASTs and their class codes, <code>\206\188_A</code> computes the <em>meaning</em> (denotation as a class) of an AST.</li>" ^
   "</ul>",
   "\226\136\128x:Class. ((x \226\136\136 \206\188_A(Dec(e))) \226\135\148 (Set(x) \226\136\167 \240\157\155\130(x)))",
   [("eval.html", "Computational / Semantic Evaluator eval"),
    ("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("hygiene-ffi-fv.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    ("../manual.html#item-4.01", "Entry 4.01: Class Comprehension Axiom Schema (Meta)")]),

  ("eval.html",
   "eval",
   "\\mathsf{eval}",
   "Semantic Evaluation &amp; Reflection Unquoting Operator",
   "Embedding &amp; Interpretation",
   "Class \226\134\146 Class  (or Fm \226\134\146 Prop)",
   "Composes syntactic decoding <code>Dec</code> with semantic valuation <code>\206\188_A</code>: evaluates a class-encoded syntactic expression or formula into its semantic denotation.",
   "<p><strong>How to Understand <code>eval</code>:</strong></p>" ^
   "<p><code>eval</code> is the composite reflection map <code>eval_A(c) = \206\188_A(Dec(c))</code>:</p>" ^
   "<ul>" ^
   "<li>Given the code <code>c = Enc(e) : Class</code> of an expression <code>e</code>, <code>eval_A(c)</code> decodes <code>c</code> back to <code>e</code> and interprets it under assignment <code>A</code>.</li>" ^
   "<li>By Tarski's Undefinability of Truth, a total truth/evaluation predicate for arbitrary formulas over the entire universe cannot exist within the same universe level; in <strong>MKTD1 / MKTD2</strong>, Tarski's Axiom of Universes (Entry 3.70 <code> Grothendieck / Tarski Universe U</code>) provides the hierarchy of set-sized universes enabling stratified truth and evaluation maps.</li>" ^
   "</ul>",
   "eval_A(Enc(e)) = \206\188_A(e)",
   [("mu-interpretation.html", "Term Interpretation / Valuation \206\188_A"),
    ("enc.html", "Syntactic Encoding Operator Enc"),
    ("dec.html", "Syntactic Decoding Operator Dec"),
    ("../manual.html#item-3.70", "Entry 3.70: Tarski's Axiom (Grothendieck Universe)")]),

  ("class-type.html",
   "Class",
   "\\mathsf{Class}",
   "Default Universe Type of Classes (Constant True Predicate on Classes)",
   "Foundational Types &amp; Sorts",
   "Type  (Conglomerate / Predicate on Classes)",
   "The default domain type in <strong>MKTD1</strong> and <strong>MKTD2</strong>: every first-order object term is interpreted as a <code>Class</code>, and <code>Class</code> as a type is the constant-true conglomerate predicate.",
   "<p><strong>Core Foundational Semantics of <code>Class</code> (Directives 1&ndash;3 &amp; 8):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Terms are Classes; Conglomerates are Types</strong>: Unlike standard set-theoretic type theories where terms are sets and classes are types, in Obelisk (<strong>MKTD1</strong> and <strong>MKTD2</strong>) <em>terms are interpreted as classes</em>, and <em>types are interpreted as conglomerates</em> (predicates on the conglomerate of all classes).</li>" ^
   "<li><strong><code>Class</code> as a Conglomerate</strong>: Each type <code>T : Type</code> represents a predicate on classes (informally, a conglomerate-function <code>Class \226\134\146 Bool</code>). The type <code>Class</code> itself is the constant predicate on classes that is always true.</li>" ^
   "<li><strong>Default Type</strong>: <code>Class</code> is the default type for all untyped binders and bound quantifiers: <code>\226\136\128(x \226\136\136 Y), \240\157\155\130(x)</code> expands to <code>\226\136\128(x:Class). ((x \226\136\136 Y) \226\135\146 \240\157\155\130(x))</code>, and <code>\226\136\131(x \226\136\136 Y), \240\157\155\130(x)</code> expands to <code>\226\136\131(x:Class). ((x \226\136\136 Y) \226\136\167 \240\157\155\130(x))</code>.</li>" ^
   "<li><strong>Strict Avoidance of <code>Set</code> as a Type</strong>: We never use <code>Set</code> as a variable type annotation; class comprehension always binds <code>(x:Class)</code> and tests sethood via the predicate <code>Set(x)</code> (Entry 3.01: <code>Set(x) \226\135\148 \226\136\131(u:Class). (x \226\136\136 u)</code>).</li>" ^
   "</ul>",
   "Set(x) \226\135\148 (\226\136\131(u:Class). (x \226\136\136 u))",
   [("typing-colon.html", "Type / Conglomerate Judgment Colon :"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    ("../manual.html#item-3.01", "Entry 3.01: Being a Set Predicate Set(x)"),
    ("../manual.html#item-3.02", "Entry 3.02: Class Comprehension Schema")]),

  ("typing-colon.html",
   ":",
   ":",
   "Type / Conglomerate Judgment Colon (x : T)",
   "Foundational Types &amp; Sorts",
   "Judgment Separator (Term : Type)",
   "Asserts that term/variable <code>x</code> belongs to type (conglomerate predicate) <code>T</code>, such as <code>(x : Class)</code>, <code>(A : Prop)</code>, or <code>(\240\157\155\130 : Fm)</code>. Never confused with set membership <code>\226\136\136</code>.",
   "<p><strong>Strict Distinction Between Typing <code>:</code> and Membership <code>\226\136\136</code>:</strong></p>" ^
   "<ul>" ^
   "<li><strong>Typing <code>(x : T)</code></strong>: Indicates that <code>x</code> has type <code>T</code> (where <code>T</code> is a conglomerate / predicate on classes or a syntactic sort such as <code>Class</code>, <code>Prop</code>, <code>Bool</code>, <code>Type</code>, <code>Fm</code>). Writing <code>x \226\136\136 Class</code> or <code>A \226\136\136 Prop</code> is a grammatical and foundational error and is strictly forbidden.</li>" ^
   "<li><strong>Class Membership <code>(x \226\136\136 Y)</code></strong>: The binary first-order relation between two classes <code>x : Class</code> and <code>Y : Class</code>. If <code>x \226\136\136 Y</code> holds, then <code>x</code> is necessarily a set (<code>Set(x)</code>, Entry 3.01).</li>" ^
   "</ul>",
   "\226\136\128(x:Class). \226\136\128(Y:Class). ((x \226\136\136 Y) \226\135\146 Set(x))",
   [("class-type.html", "Default Domain Type Class"),
    ("type-sort.html", "Universe of Types / Conglomerates Type"),
    ("../manual.html#item-3.01", "Entry 3.01: Being a Set Predicate Set(x)")]),

  ("type-sort.html",
   "Type",
   "\\mathsf{Type}",
   "Kind of Types / Conglomerates (Predicates on Classes)",
   "Foundational Types &amp; Sorts",
   "Super-Kind of Types",
   "The kind of all types <code>T : Type</code>. Semantically, each type in <code>Type</code> corresponds to a conglomerate (a predicate on the conglomerate of all classes).",
   "<p><strong>How to Understand <code>Type</code> in MKTD1 &amp; MKTD2:</strong></p>" ^
   "<p>In our foundational setting, terms are classes and types are conglomerates (predicates on classes). When an entry quantifies over <code>(A : Type)</code> or a type family <code>(B : A \226\134\146 Type)</code> (Entries 3.21&ndash;3.46):</p>" ^
   "<ul>" ^
   "<li><code>A : Type</code> ranges over conglomerate predicates on classes (including <code>Class</code>, <code>Bool</code>, <code>Prop</code>, dependent product types <code>\206\160(x:A). B(x)</code>, and dependent sum types <code>\206\163(x:A). B(x)</code>).</li>" ^
   "<li><code>B : A \226\134\146 Type</code> is an <code>A</code>-indexed family of conglomerates (dependent type family).</li>" ^
   "</ul>",
   "\226\136\128(A:Type). \226\136\128(B:(A \226\134\146 Type)). Type",
   [("class-type.html", "Default Domain Type Class"),
    ("prop-bool.html", "Propositions Prop and Booleans Bool"),
    ("../manual.html#item-3.25", "Entry 3.25: Dependent Sum Type \206\163"),
    ("../manual.html#item-3.30", "Entry 3.30: Dependent Function Type \206\160")]),

  ("prop-bool.html",
   "Prop  /  Bool",
   "\\mathsf{Prop} \\; / \\; \\mathsf{Bool}",
   "Propositions-as-Types Sort (Prop) &amp; Two-Point Boolean Type (Bool)",
   "Foundational Types &amp; Sorts",
   "Type",
   "<code>Prop</code> is the Curry-Howard sort of logical propositions in Variant 2 (<strong>MKTD2</strong>); <code>Bool</code> is the two-element Boolean type with canonical inhabitants <code>\226\138\164</code> (True) and <code>\226\138\165</code> (False) used in conditional branching (Entries 3.21&ndash;3.24).",
   "<p><strong>How to Understand <code>Prop</code> and <code>Bool</code>:</strong></p>" ^
   "<ul>" ^
   "<li><strong><code>Prop</code> (Formulas-as-Types in MKTD2)</strong>: In Variant 2, every logical formula <code>\240\157\155\130</code> is a type of kind <code>Prop</code>, and a proof of <code>\240\157\155\130</code> is a constructive lambda term <code>p : \240\157\155\130</code> checked by the bidirectional kernel <code>nbg_typechecker.ML</code>.</li>" ^
   "<li><strong><code>Bool</code> (Two-Point Type in Entries 3.21&ndash;3.24)</strong>: Inhabited by <code>\226\138\164 : Bool</code> and <code>\226\138\165 : Bool</code>, supporting both simple conditional branching (Entry 3.23) and dependent conditional branching <code>" ^ sIfDep ^ "</code> over type families <code>T : Bool \226\134\146 Type</code> (Entry 3.24).</li>" ^
   "</ul>",
   "\226\136\128(b:Bool). ((b = \226\138\164) \226\136\168 (b = \226\138\165))",
   [("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep),
    ("../manual.html#item-3.21", "Entry 3.21: Boolean Type Bool"),
    ("../manual.html#item-3.24", "Entry 3.24: Dependent Conditional " ^ sIfDep)]),

  ("fm-sort.html",
   "Fm",
   "\\mathsf{Fm}",
   "Syntactic Formula AST Sort (Variant 1 Kernel)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (Variant 1 AST)",
   "The ML and metatheoretic sort of first-order object formulas (<code>\240\157\155\130, \240\157\155\131, \240\157\155\132 : Fm</code>) manipulated by the Variant 1 kernel (<code>newchecker.ML</code>).",
   "<p>In Variant 1 (<strong>MKTD1</strong>), object-level formulas belong to the explicit syntactic sort <code>Fm</code>:</p>" ^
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
   "Syntactic Sort (Variant 1 Sequent Judgment)",
   "Represents a hypothetical sequent judgment <code>\240\157\146\158 \226\138\166 \240\157\155\130</code> pairing a finite context of assumption formulas <code>\240\157\146\158 : Ctx</code> with a conclusion formula <code>\240\157\155\130 : Fm</code>.",
   "<p>In the Variant 1 kernel (<code>program/types/foundations.ML</code> and <code>newchecker.ML</code>), theorems are proved about sequent statements of sort <code>Stmt</code>:</p>" ^
   "<ul>" ^
   "<li>Written <code>\240\157\146\158 \226\138\166 \240\157\155\130</code>, where <code>\226\138\166</code> is the syntactic consequence turnstile within a theory.</li>" ^
   "<li>A theory <code>\240\157\146\175 : Theory</code> proving a statement is written <code>\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)</code> (Entries 3.72&ndash;3.75).</li>" ^
   "</ul>",
   "\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 \240\157\155\130)",
   [("fm-sort.html", "Formula Sort Fm"),
    ("ctx-sort.html", "Context Sort Ctx (\240\157\146\158)"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Variants"),
    ("../manual.html#item-3.72", "Entry 3.72: Context weakening (meta)")]),

  ("ctx-sort.html",
   "Ctx  /  \240\157\146\158",
   "\\mathsf{Ctx} \\; / \\; \\mathcal{C}",
   "Assumption Context Sort (\240\157\146\158 : Ctx)",
   "Metatheoretic AST Sorts",
   "Syntactic Sort (Finite List/Set of Assumption Formulas)",
   "Represents an assumption context <code>\240\157\146\158 : Ctx</code> (or <code>\206\147</code>) in sequent judgments <code>\240\157\146\158 \226\138\166 \240\157\155\130</code>.",
   "<p>In Variant 1 (<strong>MKTD1</strong>), <code>\240\157\146\158 : Ctx</code> denotes the context of local hypotheses on the left of the sequent turnstile <code>\226\138\166</code>:</p>" ^
   "<ul>" ^
   "<li>Supports context extension <code>\240\157\146\158, \240\157\155\130</code>, context weakening (Entry 3.72), deduction theorem / implication introduction (Entry 3.73), and modus ponens (Entry 3.75).</li>" ^
   "<li>Reflected at the class level via <code>\226\159\166\240\157\146\158\226\159\167</code> in metalogical laws (Entries 4.01&ndash;4.02).</li>" ^
   "</ul>",
   "(\240\157\146\175 \226\138\162 ((\240\157\146\158, \240\157\155\130) \226\138\166 \240\157\155\131)) \226\135\148 (\240\157\146\175 \226\138\162 (\240\157\146\158 \226\138\166 (\240\157\155\130 \226\135\146 \240\157\155\131)))",
   [("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Variants"),
    ("../manual.html#item-3.73", "Entry 3.73: Deduction Theorem (meta)")]),

  ("theory-sort.html",
   "Theory  /  \240\157\146\175  /  \226\132\176  /  MKTD1  /  MKTD2",
   "\\mathsf{Theory} \\; / \\; \\mathcal{T} \\; / \\; \\mathcal{E} \\; / \\; \\mathsf{MKTD1} \\; / \\; \\mathsf{MKTD2}",
   "Formal Axiomatic Theory Sort &amp; The 12+6 Canonical Theory Variants (Default: MKTD1 &amp; MKTD2)",
   "Metatheoretic AST Sorts &amp; Theory Variants",
   "Syntactic Sort of Formal Theories",
   "Represents an axiomatic theory <code>\240\157\146\175 : Theory</code> (including unspecified theories <code>\226\132\176</code> extending <code>I" ^ sSigma1 ^ "</code> such as PA, NBG, or MK, and the canonical default theories <strong>MKTD1</strong> and <strong>MKTD2</strong>).",
   "<p><strong>The 12+6 Canonical Theory &amp; Proof Assistant Variants (Directive 12):</strong></p>" ^
   "<p>Every <code>.nbg</code> file and formal development specifies its target theory and proof assistant variant at the top of the file. The default theory is <strong>MKTD</strong> = <strong>Morse-Kelley + Tarski + Dunaev</strong> (Morse-Kelley impredicative class theory + Tarski's Axiom of Universes + Dunaev's refined axioms and explicit quotation/antiquotation, encoding/decoding, embedding, and conglomerate types):</p>" ^
   "<ul>" ^
   "<li><strong>Variant 1 (1st-Order Syntactical Proof Assistant, suffix <code>1</code>)</strong>: <code>NBG1</code>, <code>NBGT1</code>, <code>NBGTD1</code>, <code>MK1</code>, <code>MKT1</code>, <strong><code>MKTD1</code> (Default Variant 1)</strong>.</li>" ^
   "<li><strong>Variant 2 (Higher-Order Formulas-as-Types Proof Assistant, suffix <code>2</code>)</strong>: <code>NBG2</code>, <code>NBGT2</code>, <code>NBGTD2</code>, <code>MK2</code>, <code>MKT2</code>, <strong><code>MKTD2</code> (Default Variant 2)</strong>.</li>" ^
   "<li><strong>Shared / Dual-Variant Reserved Identifiers (suffix <code>*</code>)</strong>: <code>NBG*</code>, <code>NBGT*</code>, <code>NBGTD*</code>, <code>MK*</code>, <code>MKT*</code>, <code>MKTD*</code>.</li>" ^
   "<li><strong>Metatheoretic Theory Variables (<code>\240\157\146\175, \226\132\177, \226\132\176, \240\157\146\178</code>)</strong>: In Section 5 (Entries 5.01&ndash;5.02), <code>\226\132\176</code> ranges over any sufficiently strong formal theory extending <code>I" ^ sSigma1 ^ "</code> (such as PA, NBG, MK, or MKTD).</li>" ^
   "</ul>",
   "(I" ^ sSigma1 ^ " \226\138\134 \226\132\176) \226\135\146 (Consistent(\226\132\176) \226\135\146 \194\172(\226\132\176 \226\138\162 \226\128\185Consistent(\226\132\176)\226\128\186))",
   [("../manual.html#item-3.76", "Entry 3.76: Provability and Consistency in a Theory"),
    ("../manual.html#item-5.01", "Entry 5.01: L\195\182b's Theorem"),
    ("../manual.html#item-5.02", "Entry 5.02: G\195\182del's Second Incompleteness Theorem")]),

  ("prf-sort.html",
   "Prf",
   "\\mathsf{Prf}",
   "Formal Proof / Derivation Tree Sort",
   "Metatheoretic AST Sorts",
   "Syntactic Sort of Proof Certificates",
   "Represents a formal derivation tree / proof certificate <code>p : Prf</code> witnessing that a theory <code>\240\157\146\175</code> derives a statement <code>S : Stmt</code>.",
   "<p>In Variant 1 (<code>newchecker.ML</code>), every theorem entry is accompanied by an explicit derivation tree checked by the kernel. In metatheoretic reflection (Entries 3.72&ndash;3.78), <code>Prf</code> is the sort of proof objects whose existence witnesses <code>\240\157\146\175 \226\138\162 S</code>.</p>",
   "\226\136\131(p:Prf). Proofs(p, Enc(\240\157\155\130))",
   [("theory-sort.html", "Theory Sort &amp; 12+6 MKTD Variants"),
    ("stmt-sort.html", "Sequent Statement Sort Stmt"),
    ("../manual.html#item-3.76", "Entry 3.76: Provability in a Theory")]),

  ("variable-expression.html",
   "Variable  /  Expression  /  Name",
   "\\mathsf{Variable} \\; / \\; \\mathsf{Expression} \\; / \\; \\mathsf{Name}",
   "Syntactic Variable &amp; Class-Expression AST Sorts",
   "Metatheoretic AST Sorts",
   "Syntactic Sorts (Reflection Layer)",
   "<code>Variable</code> (or <code>Name</code>) is the sort of syntactic variable identifiers; <code>Expression</code> is the sort of syntactic class terms interpreted by <code>\206\188_A : Expression \226\134\146 Class</code>.",
   "<p>In Section 4 (Metalogical Laws, Entries 4.01&ndash;4.06), meta-quantification distinguishes between object classes (<code>x : Class</code>), syntactic variable names (<code>v : Variable</code>), and syntactic class expressions (<code>e : Expression</code>):</p>" ^
   "<ul>" ^
   "<li>A syntactic variable <code>v : Variable</code> can be checked for freshness (<code>NFV(e, v)</code>) and bound in comprehension schemas.</li>" ^
   "<li>A syntactic expression <code>e : Expression</code> is evaluated into a semantic class via <code>\206\188_A(e) : Class</code> or coded into a class via <code>Enc(e) : Class</code>.</li>" ^
   "</ul>",
   "\226\136\128(v:Variable). \226\136\128(e:Expression). (\206\188_A(e) : Class)",
   [("mu-interpretation.html", "Term Interpretation / Valuation \206\188_A"),
    ("hygiene-ffi-fv.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    ("../manual.html#item-4.01", "Entry 4.01: Class Comprehension Axiom Schema (Meta)")]),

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
   "<li><strong><code>NFV(e, x)</code> / <code>Fresh(x, \240\157\155\130)</code> (Not Free Variable / Freshness)</strong>: Asserts that variable <code>x</code> does <em>not</em> occur free in <code>e</code> (or <code>\240\157\155\130</code>). Crucial in Class Comprehension (Entry 3.02 / 4.01) to prevent circular Russell-style capture where the defined class variable occurs free in its own defining formula, and in Universal Generalisation (Entry 2.03 / 4.02) to verify <code>x \226\136\137 FV(\240\157\146\158)</code>.</li>" ^
   "<li><strong><code>FFI(t, x, \240\157\155\130)</code> (Free For In / Capture-Avoiding Substitutability)</strong>: Asserts that term <code>t</code> is free for variable <code>x</code> in formula <code>\240\157\155\130</code> (no free variable of <code>t</code> becomes captured by a binder in <code>\240\157\155\130</code> when substituting <code>t</code> for free occurrences of <code>x</code>). Used in Entries 2.02, 2.05, and 4.03&ndash;4.06.</li>" ^
   "</ul>",
   "FFI(t, x, \240\157\155\130) \226\135\146 ((\226\136\128x:Class. \240\157\155\130) \226\135\146 (let x \226\134\164 t in \240\157\155\130))",
   [("substitution-let.html", "Explicit Substitution let x \226\134\164 t in \240\157\155\130"),
    ("../manual.html#item-2.02", "Entry 2.02: Forall Instantiation"),
    ("../manual.html#item-4.03", "Entry 4.03: Substitution Law for Implication"),
    ("../manual.html#item-4.05", "Entry 4.05: Substitution Law for Forall")]),

  ("substitution-let.html",
   "let x \226\134\164 t in \240\157\155\130  /  [x/t]",
   "\\mathsf{let}\\; x \\leftarrow t \\;\\mathsf{in}\\; \\alpha \\; / \\; [x/t]",
   "Explicit Capture-Avoiding Substitution Operator",
   "Syntactic Hygiene &amp; Substitution",
   "Variable \226\134\146 Class \226\134\146 Fm \226\134\146 Fm",
   "Denotes the capture-avoiding substitution of term <code>t</code> for free occurrences of variable <code>x</code> inside formula or expression <code>\240\157\155\130</code>.",
   "<p>In Obelisk (Entries 2.02, 2.05, 3.68, and Section 4 Entries 4.03&ndash;4.06), substitution is represented explicitly in the AST as <code>let x \226\134\164 t in \240\157\155\130</code> (or <code>\240\157\155\130[x/t]</code>):</p>" ^
   "<ul>" ^
   "<li>Rather than silently mutating AST nodes in meta-code, the kernel tracks substitution explicitly and discharges it via the verified metalogical substitution laws (Entries 4.03&ndash;4.06) subject to the <code>FFI</code> hygiene guard.</li>" ^
   "</ul>",
   "(let x \226\134\164 t in (\240\157\155\130 \226\135\146 \240\157\155\131)) \226\135\148 ((let x \226\134\164 t in \240\157\155\130) \226\135\146 (let x \226\134\164 t in \240\157\155\131))",
   [("hygiene-ffi-fv.html", "Syntactic Hygiene Predicates FFI, FV, NFV"),
    ("../manual.html#item-4.03", "Entry 4.03: Substitution Law for Implication"),
    ("../manual.html#item-4.04", "Entry 4.04: Substitution Law for Negation"),
    ("../manual.html#item-4.05", "Entry 4.05: Substitution Law for Forall"),
    ("../manual.html#item-4.06", "Entry 4.06: Substitution Law for Exists")]),

  ("binders.html",
   "\226\136\128  \226\136\131  \226\136\131!  \206\186  \206\185  \207\132  \206\187  \206\160  \206\163",
   "\\forall, \\exists, \\exists!, \\kappa, \\iota, \\tau, \\lambda, \\Pi, \\Sigma",
   "Unified Variable-Binding Operators (Quantifiers, Class Comprehension &amp; Selection Operators)",
   "Binders, Scopes &amp; Substitution",
   "(Variable : Type) \226\134\146 Body \226\134\146 Term/Formula",
   "All quantifier-like variable-binding structures in <strong>MKTD1</strong> and <strong>MKTD2</strong>: universal (<code>\226\136\128</code>), existential (<code>\226\136\131</code>), unique existential (<code>\226\136\131!</code>), class comprehension (<code>\206\186</code>), definite description (<code>\206\185</code>), Hilbert choice (<code>\207\132</code> / <code>\206\181</code>), lambda abstraction (<code>\206\187</code>), dependent product (<code>\206\160</code>), and dependent sum (<code>\206\163</code>).",
   "<p><strong>Unified Binder Architecture (Directives 1, 2, 8 &amp; 10):</strong></p>" ^
   "<p>In Obelisk, quantifiers are one specialization of the general family of <strong>variable-binding operators (binders)</strong>:</p>" ^
   "<ul>" ^
   "<li><strong>Universal &amp; Existential Quantifiers (<code>\226\136\128(x:Class). \240\157\155\130</code>, <code>\226\136\131(x:Class). \240\157\155\130</code>, <code>\226\136\131!(x:Class). \240\157\155\130</code>)</strong>: Logical binders over classes (Entries 2.01&ndash;2.06, 3.09).</li>" ^
   "<li><strong>Bound Quantifiers</strong>: <code>\226\136\128(x \226\136\136 Y), \240\157\155\130</code> is syntactic sugar for <code>\226\136\128(x:Class). ((x \226\136\136 Y) \226\135\146 \240\157\155\130)</code>, and <code>\226\136\131(x \226\136\136 Y), \240\157\155\130</code> is syntactic sugar for <code>\226\136\131(x:Class). ((x \226\136\136 Y) \226\136\167 \240\157\155\130)</code>.</li>" ^
   "<li><strong>Class Comprehension Binder (<code>\206\186(x:Class). \240\157\155\130(x)</code> / <code>{x:Class | \240\157\155\130(x)}</code>)</strong>: Forms the class of all sets <code>x : Class</code> satisfying <code>\240\157\155\130(x)</code> (Entry 3.02). Always binds a <code>Class</code> variable!</li>" ^
   "<li><strong>Definite Description (<code>\206\185(x:Class). \240\157\155\130(x)</code>, Iota-Operator)</strong>: Selects the unique class satisfying <code>\240\157\155\130(x)</code> (or the default empty class when uniqueness fails).</li>" ^
   "<li><strong>Hilbert Epsilon / Bourbaki Tau Operator (<code>\207\132(x:Class). \240\157\155\130(x)</code> / <code>\206\181(x:Class). \240\157\155\130(x)</code>)</strong>: Canonical global choice binder selecting a witness if one exists.</li>" ^
   "<li><strong>Type-Theoretic Binders (<code>\206\187</code>, <code>\206\160</code>, <code>\206\163</code>)</strong>: Constructive function abstraction, dependent product, and dependent sum binders (Entries 3.25&ndash;3.46).</li>" ^
   "</ul>",
   "\226\136\128(x:Class). ((x \226\136\136 (\206\186(y:Class). \240\157\155\130(y))) \226\135\148 (Set(x) \226\136\167 \240\157\155\130(x)))",
   [("class-type.html", "Default Domain Type Class"),
    ("../manual.html#item-2.01", "Entry 2.01: Existential Quantifier Definition"),
    ("../manual.html#item-3.02", "Entry 3.02: Class Comprehension Schema"),
    ("../manual.html#item-3.09", "Entry 3.09: Unique Existence \226\136\131!"),
    ("../manual.html#item-3.25", "Entry 3.25: Dependent Sum \206\163"),
    ("../manual.html#item-3.30", "Entry 3.30: Dependent Function \206\160")]),

  ("conditionals-if-dep.html",
   sIfDep ^ "  /  simple_if  /  IF..FI",
   "\\mathsf{if}_{\\mathsf{dep}} \\; / \\; \\mathsf{if}",
   "Dependent Conditional Branching (" ^ sIfDep ^ ") &amp; Simple Conditional",
   "Conditionals &amp; Dependent Elimination",
   "\226\136\128(" ^ sTe ^ " : Bool \226\134\146 Type). \226\136\128(b : Bool). " ^ sTe ^ "(\226\138\164) \226\134\146 " ^ sTe ^ "(\226\138\165) \226\134\146 " ^ sTe ^ "(b)",
   "Eliminates a Boolean condition <code>b : Bool</code> into a dependent type family <code>" ^ sTe ^ " : Bool \226\134\146 Type</code> (Entry 3.24), where the true branch has type <code>" ^ sTe ^ "(\226\138\164)</code> and the false branch has type <code>" ^ sTe ^ "(\226\138\165)</code>.",
   "<p><strong>Notation &amp; Semantics of <code>" ^ sIfDep ^ "</code> (Directive 13 &amp; Entries 3.23&ndash;3.24):</strong></p>" ^
   "<ul>" ^
   "<li><strong>Unicode Subscript Rendering</strong>: In Unicode formula mode, the dependent conditional is rendered with true Unicode subscript/modifier letters as <code>" ^ sIfDep ^ "</code>, and its branch parameters use Unicode subscripts <code>" ^ sTe ^ "</code>, <code>" ^ st1 ^ "</code>, <code>" ^ st2 ^ "</code>.</li>" ^
   "<li><strong>LaTeX Rendering</strong>: In LaTeX mode, it renders via MathJax as <code>\\mathsf{if}_{\\mathsf{dep}}</code> with branch parameters <code>T_e, t_1, t_2</code>.</li>" ^
   "<li><strong>Dependent Typing Rule (Entry 3.24)</strong>: Given a family of types <code>" ^ sTe ^ " : Bool \226\134\146 Type</code>, a Boolean <code>b : Bool</code>, a true-branch witness <code>" ^ st1 ^ " : " ^ sTe ^ "(\226\138\164)</code>, and a false-branch witness <code>" ^ st2 ^ " : " ^ sTe ^ "(\226\138\165)</code>, the term <code>" ^ sIfDep ^ "(" ^ sTe ^ ", b, " ^ st1 ^ ", " ^ st2 ^ ")</code> has type <code>" ^ sTe ^ "(b)</code> and satisfies the beta-reduction laws <code>" ^ sIfDep ^ "(" ^ sTe ^ ", \226\138\164, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ "</code> and <code>" ^ sIfDep ^ "(" ^ sTe ^ ", \226\138\165, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ "</code> (verified in Variant 2 as <code>thm_85_if_dep_true_branch</code> and <code>thm_86_if_dep_false_branch</code>).</li>" ^
   "</ul>",
   "(" ^ sIfDep ^ "(" ^ sTe ^ ", \226\138\164, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st1 ^ ") \226\136\167 (" ^ sIfDep ^ "(" ^ sTe ^ ", \226\138\165, " ^ st1 ^ ", " ^ st2 ^ ") = " ^ st2 ^ ")",
   [("prop-bool.html", "Propositions Prop and Booleans Bool"),
    ("../manual.html#item-3.23", "Entry 3.23: Simple If-Then-Else over Type"),
    ("../manual.html#item-3.24", "Entry 3.24: Dependent Conditional " ^ sIfDep)]),

  ("formula-metavariables.html",
   "\240\157\155\130  \240\157\155\131  \240\157\155\132  \240\157\155\133  \240\157\155\139  \240\157\155\146  \240\157\155\151  \240\157\155\153",
   "\\alpha, \\beta, \\gamma, \\delta, \\kappa, \\rho, \\varphi, \\chi",
   "Greek Formula &amp; Schema Metavariables",
   "Variables &amp; Metavariables",
   "Fm  (or Prop in Variant 2)",
   "Mathematical bold Greek metavariables ranging over arbitrary object formulas in logical axiom schemas and inference rules (Sections 1&ndash;5).",
   "<p>In Variant 1 (<strong>MKTD1</strong>), bold mathematical Greek letters <code>\240\157\155\130, \240\157\155\131, \240\157\155\132, \240\157\155\133, \240\157\155\151, \240\157\155\153</code> represent schematic formula variables of sort <code>Fm</code>:</p>" ^
   "<ul>" ^
   "<li>In propositional logic (Entries 1.01&ndash;1.13), they stand for any well-formed formula instantiated into an axiom schema (such as Frege's Axiom 1.02 <code>(\240\157\155\130 \226\135\146 (\240\157\155\131 \226\135\146 \240\157\155\132)) \226\135\146 ((\240\157\155\130 \226\135\146 \240\157\155\131) \226\135\146 (\240\157\155\130 \226\135\146 \240\157\155\132))</code>).</li>" ^
   "<li>In Variant 2 (<strong>MKTD2</strong>), these correspond to explicitly quantified propositional type variables <code>\226\136\128(A:Prop). \226\136\128(B:Prop). ...</code>.</li>" ^
   "</ul>",
   "(\240\157\155\130 \226\135\146 (\240\157\155\131 \226\135\146 \240\157\155\130))",
   [("fm-sort.html", "Syntactic Formula Sort Fm"),
    ("../manual.html#item-1.01", "Entry 1.01: Axiom 1 (Simplification)"),
    ("../manual.html#item-1.02", "Entry 1.02: Axiom 2 (Frege)")]),

  ("delimiters-brackets.html",
   "( )  { }  [ ]  |  ,  .",
   "( \\dots ) \\; \\{ \\dots \\} \\; [ \\dots ] \\; | \\; , \\; .",
   "Structural Delimiters, Grouping Parentheses, Comprehension Bars &amp; Binder Dots",
   "Delimiters &amp; Structural Punctuation",
   "Syntactic Punctuation",
   "Every parenthesis, brace, bracket, comprehension separator bar <code>|</code>, tuple comma <code>,</code>, and binder scope dot <code>.</code> in Obelisk formulas is individually tokenized and clickable.",
   "<p><strong>Meaning of Structural Punctuation in Obelisk Formulas:</strong></p>" ^
   "<ul>" ^
   "<li><strong>Parentheses <code>( ... )</code></strong>: Explicit operator precedence grouping, function/predicate application <code>f(x)</code>, and ordered pair notation <code>(x, y)</code> (Entry 3.04).</li>" ^
   "<li><strong>Curly Braces <code>{ ... }</code> and Separator Bar <code>|</code></strong>: Object-level class comprehension <code>{x:Class | \240\157\155\130(x)}</code> (Entry 3.02), singleton <code>{x}</code>, and unordered pair <code>{x, y}</code> (Entry 3.03).</li>" ^
   "<li><strong>Square Brackets <code>[ ... ]</code></strong>: Substitution notation <code>\240\157\155\130[x/t]</code> and equivalence classes (Entries 3.17&ndash;3.20).</li>" ^
   "<li><strong>Binder Dot <code>.</code> and Comma <code>,</code></strong>: Separates a typed variable binding <code>\226\136\128(x:Class). \240\157\155\130</code> (or bound quantifier header <code>\226\136\128(x \226\136\136 Y), \240\157\155\130</code>) from the matrix formula, or separates tuple arguments.</li>" ^
   "</ul>",
   "{x:Class | (x \226\136\136 A) \226\136\167 (x \226\136\136 B)}",
   [("binder-brackets.html", "White Square Brackets \226\159\166 ... \226\159\167"),
    ("metalevel-brackets.html", "Metalevel Braces \226\166\131 ... \226\166\132"),
    ("../manual.html#item-3.02", "Entry 3.02: Class Comprehension Schema"),
    ("../manual.html#item-3.03", "Entry 3.03: Unordered Pair {x, y}")]),

  ("variables.html",
   "x, y, z, u, v, w, A, B, C, X, Y, Z, f, g, p, " ^ sTe ^ ", " ^ st1 ^ ", " ^ st2,
   "x, y, z, A, B, C, f, g, p, T_e, t_1, t_2",
   "Bound &amp; Free Object-Class, Function, Proof, and Type-Family Variables",
   "Variables &amp; Metavariables",
   "Class | Prop | Type | (A \226\134\146 B)",
   "Bound and free variables ranging over classes (<code>x, y, z, A, B, C, X, Y : Class</code>), functions/relations (<code>f, g, R : Class</code>), propositions/types (<code>A, B : Prop</code> or <code>Type</code>), dependent type families (<code>" ^ sTe ^ " : Bool \226\134\146 Type</code>), and branch terms (<code>" ^ st1 ^ ", " ^ st2 ^ "</code>).",
   "<p><strong>Variable Conventions in MKTD1 &amp; MKTD2:</strong></p>" ^
   "<ul>" ^
   "<li><strong>Class Variables (<code>x, y, z, u, v, w, A, B, C, X, Y, Z : Class</code>)</strong>: By default, all object variables range over <code>Class</code>. Whether a class <code>x</code> is a set is expressed by the predicate <code>Set(x)</code> (Entry 3.01), never by changing its type away from <code>Class</code>.</li>" ^
   "<li><strong>Type &amp; Proposition Variables (<code>A, B, C : Type</code> or <code>Prop</code>)</strong>: In dependent type entries (Entries 3.21&ndash;3.46) and Variant 2 (<strong>MKTD2</strong>), uppercase identifiers explicitly bound with <code>(A:Prop)</code> or <code>(A:Type)</code> range over propositions or conglomerates.</li>" ^
   "<li><strong>Subscripted Dependent-Branch Variables (<code>" ^ sTe ^ ", " ^ st1 ^ ", " ^ st2 ^ "</code>)</strong>: Used in Entry 3.23 and Entry 3.24 (<code>" ^ sIfDep ^ "</code>) for the target type family <code>" ^ sTe ^ "</code> and the true/false branch witnesses <code>" ^ st1 ^ "</code> and <code>" ^ st2 ^ "</code>.</li>" ^
   "</ul>",
   "\226\136\128(x:Class). \226\136\128(Y:Class). ((x \226\136\136 Y) \226\135\146 Set(x))",
   [("class-type.html", "Default Domain Type Class"),
    ("typing-colon.html", "Type Judgment Colon :"),
    ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep)])
];

fun render_personal_symbol_page (slug, sym_uni, sym_ltx, title, category, sig_str, summary, body_html, example_uni, related_links) =
  let
    val hdr = make_html_header (
      "Symbol Reference: " ^ html_escape sym_uni ^ " &mdash; " ^ title,
      "Personal Symbol Reference Page in <strong>MKTD1</strong> &amp; <strong>MKTD2</strong> (Morse-Kelley + Tarski + Dunaev) &mdash; <a href=\"index.html\" style=\"color: #38bdf8;\">All Personal Symbol Pages &rarr;</a> | <a href=\"../symbols.html\" style=\"color: #38bdf8;\">Full Symbol Registry &rarr;</a>",
      "../",
      false
    )
    val rel_items = String.concat (List.map (fn (rhref, rlabel) =>
      "<li><a href=\"" ^ rhref ^ "\" class=\"sym-link\">" ^ rlabel ^ "</a></li>\n"
    ) related_links)
    val content =
      "  <section class=\"manual-section\" id=\"symbol-personal-page\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2><span class=\"formula-unicode\">" ^ html_escape sym_uni ^ "</span> <span class=\"formula-latex\">\\(" ^ sym_ltx ^ "\\)</span> &mdash; " ^ title ^ "</h2>\n" ^
      "      <p class=\"section-desc\">" ^ summary ^ "</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">Field</th>\n" ^
      "            <th class=\"col-entity\">Mathematical &amp; Kernel Specification (MKTD1 / MKTD2)</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Symbol</td>\n" ^
      "            <td class=\"external-entity formula-cell\">\n" ^
      "              <div class=\"formula-unicode\" style=\"font-size: 1.25rem; font-weight: 700;\">" ^ html_escape sym_uni ^ "</div>\n" ^
      "              <div class=\"formula-latex\" style=\"font-size: 1.25rem;\">\\(" ^ sym_ltx ^ "\\)</div>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Category</td>\n" ^
      "            <td class=\"external-entity\"><span class=\"badge badge-def\">" ^ category ^ "</span></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Signature / Sort</td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape sig_str ^ "</code></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">LaTeX Form</td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape sym_ltx ^ "</code></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">How to Understand It</td>\n" ^
      "            <td class=\"external-entity\" style=\"line-height: 1.65;\">" ^ body_html ^ "</td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Canonical Law / Usage</td>\n" ^
      "            <td class=\"external-entity formula-cell\"><code>" ^ html_escape example_uni ^ "</code></td>\n" ^
      "          </tr>\n" ^
      "          <tr class=\"external-row\">\n" ^
      "            <td class=\"external-num\">Related Symbols &amp; Kernel Entries</td>\n" ^
      "            <td class=\"external-entity\"><ul style=\"margin: 0; padding-left: 1.25rem;\">\n" ^ rel_items ^ "</ul></td>\n" ^
      "          </tr>\n" ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n"
  in
    hdr ^ content ^ html_footer
  end;

fun render_personal_symbols_index () =
  let
    fun number_list _ [] = []
      | number_list i (x :: xs) = (i, x) :: number_list (i + 1) xs
    fun render_row (idx, (slug, sym_uni, sym_ltx, title, category, sig_str, summary, _, _, _)) =
      let
        val num_str = if idx < 10 then "0" ^ Int.toString idx else Int.toString idx
      in
        "      <tr id=\"psym-" ^ num_str ^ "\" class=\"external-row\">\n" ^
        "        <td class=\"external-num\"><a href=\"" ^ slug ^ "\" class=\"num-anchor\">" ^ num_str ^ "</a></td>\n" ^
        "        <td class=\"external-entity\">\n" ^
        "          <table class=\"internal-entity-table\">\n" ^
        "            <tbody>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Symbol</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-unicode\"><a href=\"" ^ slug ^ "\" class=\"sym-link\">" ^ html_escape sym_uni ^ "</a></div>\n" ^
        "                <div class=\"formula-latex\">\\(\\href{" ^ slug ^ "}{" ^ sym_ltx ^ "}\\)</div>\n" ^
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
      "Dedicated reference pages explaining quotation/antiquotation (<code>\226\128\185...\226\128\186</code>, <code>\226\159\168...\226\159\169</code>), encoding/decoding (<code>Enc</code>, <code>Dec</code>), embedding (<code>Emb</code>), valuation (<code>\206\188_A</code>), conglomerate types (<code>Class</code>, <code>Type</code>), binders, and dependent conditionals (<code>" ^ sIfDep ^ "</code>) in <strong>MKTD1</strong> &amp; <strong>MKTD2</strong>.",
      "../",
      false
    )
    val body =
      "  <section class=\"manual-section\" id=\"personal-symbols-index\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>Personal Symbol Reference Directory (" ^ Int.toString (List.length personal_symbol_pages) ^ " Dedicated Pages)</h2>\n" ^
      "      <p class=\"section-desc\">Every metatheoretic, reflection, type, binder, and structural symbol in <strong>MKTD1</strong> and <strong>MKTD2</strong> links directly to its corresponding personal page below rather than to an unrelated theorem.</p>\n" ^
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
    val _ = (OS.FileSys.mkDir "../../obeliskproofassistant.github.io/generated/symbols" handle _ => ())
    val _ = (OS.FileSys.mkDir "/botworkspace/obeliskproofassistant.github.io/generated/symbols" handle _ => ())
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
  ("sym-impl", "\226\134\146", "\\rightarrow", "Logical Connective (Primitive)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool  |  Type \195\151 Type \226\134\146 Type",
   "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> Material implication (\226\128\156if \240\157\155\130 then \240\157\155\131\226\128\157) asserting that truth of the antecedent \240\157\155\130 entails truth of the consequent \240\157\155\131; in Variant 2 (MKTD2), the non-dependent function type constructor <code>A \226\134\146 B \226\137\161 \206\160(_:A), B</code>. Characterized axiomatically by A01 (Weakening), A02 (Frege's distribution), and Rule 1.14 (Modus Ponens).",
   "symbols/binders.html",
   [("manual.html#item-1.01", "1.01 (A01 Weakening)"), ("manual.html#item-1.02", "1.02 (A02 Frege)"), ("manual.html#item-1.14", "1.14 (Modus Ponens)")]),
  ("sym-iff", "\226\159\183", "\\longleftrightarrow", "Logical Connective (Defined / Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Defined] Formal &amp; Natural-Language Definition:</strong> Logical bi-implication (equivalence, \226\128\156\240\157\155\130 if and only if \240\157\155\131\226\128\157), formally defined as mutual implication: <code>(\240\157\155\130 \226\159\183 \240\157\155\131) \226\137\161 ((\240\157\155\130 \226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\134\146 \240\157\155\130))</code>.",
   "symbols/prop-bool.html",
   [("manual.html#item-1.03", "1.03\226\128\1471.05 (\226\136\167 Rules)"), ("manual.html#item-3.01", "3.01 (Extensionality \226\159\183)")]),
  ("sym-and", "\226\136\167", "\\land", "Logical Connective (Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language Definition:</strong> Logical conjunction (\226\128\156both \240\157\155\130 and \240\157\155\131 hold simultaneously\226\128\157); in Variant 2 (MKTD2), the non-dependent product proposition <code>A \195\151 B</code>. Characterized by A03 (left projection), A04 (right projection), and A05 (pairing introduction).",
   "symbols/prop-bool.html",
   [("manual.html#item-1.03", "1.03 (A03 \226\136\167-Elim 1)"), ("manual.html#item-1.04", "1.04 (A04 \226\136\167-Elim 2)"), ("manual.html#item-1.05", "1.05 (A05 \226\136\167-Intro)")]),
  ("sym-or", "\226\136\168", "\\lor", "Logical Connective (Axiomatic)", "Fm \195\151 Fm \226\134\146 Fm  |  Bool \195\151 Bool \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language Definition:</strong> Inclusive logical disjunction (\226\128\156at least one of \240\157\155\130 or \240\157\155\131 holds\226\128\157); in Variant 2 (MKTD2), the sum / coproduct proposition. Characterized by A06 (left injection), A07 (right injection), and A08 (case analysis).",
   "symbols/prop-bool.html",
   [("manual.html#item-1.06", "1.06 (A06 \226\136\168-Intro 1)"), ("manual.html#item-1.07", "1.07 (A07 \226\136\168-Intro 2)"), ("manual.html#item-1.08", "1.08 (A08 \226\136\168-Elim)")]),
  ("sym-neg", "\194\172", "\\neg", "Logical Connective (Axiomatic / Defined)", "Fm \226\134\146 Fm  |  Bool \226\134\146 Bool",
   "<strong>[Axiomatic / Defined] Formal &amp; Natural-Language Definition:</strong> Logical negation (\226\128\156it is not the case that \240\157\155\130 holds\226\128\157), characterized by A09 <code>(\194\172\240\157\155\130) \226\134\146 (\240\157\155\130 \226\134\146 \226\138\165)</code>, A10 <code>(\240\157\155\130 \226\134\146 \240\157\155\131) \226\134\146 ((\240\157\155\130 \226\134\146 \194\172\240\157\155\131) \226\134\146 \194\172\240\157\155\130)</code>, and A12 <code>\240\157\155\130 \226\136\168 (\194\172\240\157\155\130)</code> (equivalent to <code>\194\172\240\157\155\130 \226\159\183 (\240\157\155\130 \226\134\146 \226\138\165)</code>).",
   "symbols/prop-bool.html",
   [("manual.html#item-1.09", "1.09 (A09)"), ("manual.html#item-1.10", "1.10 (A10)"), ("manual.html#item-1.12", "1.12 (A12 LEM)")]),
  ("sym-top-bot", "\226\138\164 / \226\138\165", "\\top / \\bot", "Logical Constants (0-ary)", "Bool  |  Fm (when quoted \226\128\185\226\138\164\226\128\186, \226\128\185\226\138\165\226\128\186)",
   "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Verum <code>\226\138\164</code> is the unconditionally true proposition / canonical true value of <code>Bool</code>, postulated unconditionally by Axiom A13 (<code>1.13: \226\138\164</code>). Falsum <code>\226\138\165</code> is the absurd / unconditionally false proposition, governed by Axiom A11 (<code>1.11: \226\138\165 \226\134\146 \240\157\155\130</code>, Ex Falso Quodlibet).",
   "symbols/prop-bool.html",
   [("manual.html#item-1.11", "1.11 (A11 \226\138\165 \226\134\146 \240\157\155\130)"), ("manual.html#item-1.13", "1.13 (A13 \226\138\164 Verum Axiom)"), ("manual.html#item-2.01", "2.01 ((\226\136\131(K:Class)\226\138\164))"), ("manual.html#item-3.05", "3.05 (\240\157\146\177 = {x|\226\138\164})")]),
  ("sym-in", "\226\136\136", "\\in", "Binary Predicate Symbol (Kernel Primitive)", "Class \195\151 Class \226\134\146 Bool  |  Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> The fundamental undefinable binary relation of class theory, read \226\128\156class <code>x</code> is a member (element) of class <code>Y</code>\226\128\157. Because it is the primitive membership relation at the root of the ontology, it is not defined in terms of prior notions; instead, it is governed by Class Comprehension (3.01 / 4.06), Sethood (3.02: <code>x set \226\159\183 \226\136\131(Y:Class)(x \226\136\136 Y)</code>, i.e., only sets can be members of classes), and Extensionality (3.09). Never used for typing (use <code>:</code>).",
   "symbols/typing-colon.html",
   [("manual.html#item-3.01", "3.01 (Comprehension Rule)"), ("manual.html#item-3.02", "3.02 (Sethood Def)"), ("manual.html#item-3.09", "3.09 (Extensionality)"), ("manual.html#item-4.06", "4.06 (Comprehension Schema)")]),
  ("sym-eq", "=", "=", "Binary Predicate Symbol (Primitive / Extensional)", "\206\160(A:Type). A \195\151 A \226\134\146 Bool",
   "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Identity / equality of objects of the same type (\226\128\156<code>X</code> and <code>Y</code> denote the exact same mathematical entity\226\128\157). On classes, characterized by Left/Right Soundness of Membership (3.07\226\128\1473.08: equal classes have the same elements and belong to the same classes), Class Extensionality (3.09: <code>(\226\136\128(z:Class)((z\226\136\136X)\226\159\183(z\226\136\136Y))) \226\134\146 (X=Y)</code>), and Intensionality (3.10).",
   "symbols/delimiters-brackets.html",
   [("manual.html#item-3.07", "3.07 (Left \226\136\136-Soundness)"), ("manual.html#item-3.08", "3.08 (Right \226\136\136-Soundness)"), ("manual.html#item-3.09", "3.09 (Extensionality)"), ("manual.html#item-3.10", "3.10 (Intensionality)")]),
  ("sym-set-pred", "set / proper", "\\mathsf{set} / \\mathsf{proper}", "Unary Predicate Symbols (Defined)", "Class \226\134\146 Bool",
   "<strong>[Defined] Formal Definition:</strong> <code>\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))</code> (3.02: a class is a set iff it belongs to some class) and <code>\226\136\128(K:Class)((K proper) \226\159\183 (\194\172(K set)))</code> (3.03: a class is a proper class iff it is not a set).",
   "symbols/class-type.html",
   [("manual.html#item-3.02", "3.02 (Set Predicate Def)"), ("manual.html#item-3.03", "3.03 (Proper Class Def)")]),
  ("sym-emptyset-v", "\226\136\133 / \240\157\146\177 / On / \207\137", "\\emptyset / \\mathcal{V} / \\mathbf{On} / \\omega", "Class Constants (Defined 0-ary)", "Class",
   "<strong>[Defined] Formal Definitions:</strong> Empty set <code>\226\136\133 = {x | \226\138\165}</code> (3.04); Universal class of all sets <code>\240\157\146\177 = {x | \226\138\164}</code> (3.05); Class of all ordinals <code>On = {x | Ord(x)}</code> (3.16); Smallest successor-inductive class/ordinal <code>\226\136\128(x:Class)((x \226\136\136 \207\137) \226\159\183 (\226\136\128(Q:Class)(Ind(Q) \226\134\146 (x \226\136\136 Q))))</code> (3.55).",
   "symbols/class-type.html",
   [("manual.html#item-3.04", "3.04 (\226\136\133 Def)"), ("manual.html#item-3.05", "3.05 (\240\157\146\177 Def)"), ("manual.html#item-3.16", "3.16 (On Def)"), ("manual.html#item-3.55", "3.55 (\207\137 Def)")]),
  ("sym-class-ops", "\226\138\134 / \226\136\170 / \226\136\169 / \226\139\131 / \226\139\130 / \240\157\146\171", "\\subseteq / \\cup / \\cap / \\bigcup / \\bigcap / \\mathcal{P}", "Class Functional &amp; Relational Symbols (Defined)", "Class \226\134\146 Class  |  Class \195\151 Class \226\134\146 Bool/Class",
   "<strong>[Defined] Formal Definitions:</strong> Subclass <code>(X \226\138\134 Y) \226\159\183 \226\136\128(z:Class)((z\226\136\136X)\226\134\146(z\226\136\136Y))</code> (3.06); Unary union <code>\226\139\131X = {z | \226\136\131(y:Class)((z\226\136\136y)\226\136\167(y\226\136\136X))}</code> (3.18); Unary intersection <code>\226\139\130X = {z | \226\136\128(y:Class)((y\226\136\136X)\226\134\146(z\226\136\136y))}</code> (3.19); Binary union <code>A \226\136\170 B = {x | (x\226\136\136A)\226\136\168(x\226\136\136B)}</code> (3.52); Binary intersection <code>A \226\136\169 B = {x | (x\226\136\136A)\226\136\167(x\226\136\136B)}</code> (3.53); Powerclass <code>\240\157\146\171(X) = {y | y \226\138\134 X}</code> (3.12).",
   "symbols/class-type.html",
   [("manual.html#item-3.06", "3.06 (\226\138\134 Def)"), ("manual.html#item-3.12", "3.12 (\240\157\146\171 Axiom)"), ("manual.html#item-3.18", "3.18 (\226\139\131 Def)"), ("manual.html#item-3.19", "3.19 (\226\139\130 Def)"), ("manual.html#item-3.52", "3.52 (\226\136\170 Def)"), ("manual.html#item-3.53", "3.53 (\226\136\169 Def)")]),
  ("sym-conditionals", "IF..FI / simple_if / " ^ sIfDep, "\\mathbf{IF..FI} / \\mathsf{simple\\_if} / \\mathsf{if}_{\\mathsf{dep}}", "Conditional Functional Symbols (Defined)", "Fm \195\151 Class \195\151 Class \226\134\146 Class  |  \206\160(b:Bool). T(b)",
   "<strong>[Defined] Formal Definitions:</strong> Class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}</code> where <code>\194\172(Enc(\226\166\131v\226\166\132) \226\136\136 FV(\240\157\155\153:Fm))</code> (3.21); polymorphic <code>simple_if(T\226\130\145,\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 simple_if(T\226\130\145,\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code> (3.22); dependent <code>" ^ sIfDep ^ "(\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 " ^ sIfDep ^ "(\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code> (3.23).",
   "symbols/conditionals-if-dep.html",
   [("manual.html#item-3.21", "3.21 (IF-THEN-ELSE-FI)"), ("manual.html#item-3.22", "3.22 (simple_if)"), ("manual.html#item-3.23", "3.23 (" ^ sIfDep ^ ")")]),
  ("sym-quote-anti", "\226\128\185...\226\128\186 / \226\159\166...\226\159\167 / \226\166\131...\226\166\132", "\\lsaquo\\dots\\rsaquo / \\llbracket\\dots\\rrbracket / \\{\\!|\\dots|\\!\\}", "Kernel Quotation &amp; Antiquotation Operators (Primitive)", "A \226\134\146 A.Expression  |  A.Expression \226\134\146 A",
   "<strong>[Primitive / Undefinable Reflection Operators] Natural-Language Definition:</strong> Explicit syntax quotation <code>\226\128\185e\226\128\186</code> suspends evaluation of an expression <code>e:A</code> and returns its syntactic AST object of type <code>A.Expression</code> (e.g., <code>\226\128\185\240\157\155\151\226\128\186 : Fm = Bool.Expression</code>). Antiquotation / evaluation <code>\226\159\166u\226\159\167</code> splices or evaluates a syntactic expression <code>u:A.Expression</code> back into semantic level <code>A</code>. Binder-variable splice <code>\226\166\131v\226\166\132</code> injects a metavariable <code>v:Variable</code> into a binding site.",
   "symbols/quotation.html",
   [("manual.html#item-3.21", "3.21 (Quotation in Class Conditional)"), ("manual.html#item-4.01", "4.01 (Meta-Instantiation)"), ("manual.html#item-4.06", "4.06 (Comprehension Schema)"), ("manual.html#item-5.01", "5.01 (L\195\182b's Theorem)")]),
  ("sym-enc-dec", "Enc / Dec / Emb / \206\188_A / eval", "\\mathsf{Enc} / \\mathsf{Dec} / \\mathsf{Emb} / \\mu_A / \\mathsf{eval}", "Kernel Reflection &amp; Coding Symbols (Primitive)", "A.Expression \226\134\146 Class  |  Type.Expression \226\134\146 Type",
   "<strong>[Primitive / Undefinable Metatheoretic Operators] Natural-Language Definition:</strong> <code>Enc</code> is the injective G\195\182del-Dunaev coding mapping syntactic AST objects into first-order classes; <code>Dec</code> is its partial inverse decoding class codes back into syntax; <code>Emb</code> embeds lower-level objects into higher sorts; <code>\206\188_A</code> / <code>eval</code> interprets syntactic expressions into their semantic denotation in model/conglomerate <code>A</code>.",
   "symbols/enc.html",
   [("manual.html#item-3.21", "3.21 (Enc in FV guard)"), ("manual.html#item-3.71", "3.71 (Soundness of \240\157\152\155)"), ("manual.html#item-4.01", "4.01 (eval(A).Expression)"), ("manual.html#item-4.02", "4.02 (Generalisation)")]),
  ("sym-fv-ffi", "FV / Ctx.FV / FFI / NFV", "\\mathsf{FV} / \\mathsf{Ctx.FV} / \\mathsf{FFI} / \\mathsf{NFV}", "Kernel Syntactic Hygiene Symbols (Primitive)", "A.Expression \226\134\146 Class  |  A.Expression \195\151 Variable \195\151 Fm \226\134\146 Bool",
   "<strong>[Primitive Syntactic Hygiene Operators] Natural-Language Definition:</strong> <code>FV(e:A.Expression)</code> returns the class of encoded free variables occurring unbound in syntactic expression <code>e</code> (strictly requiring <code>.Expression</code> sort such as <code>Fm</code> or <code>Class.Expression</code>, never semantic <code>Bool</code>). <code>FFI((t:X.Expression),x,(\240\157\155\151:Fm))</code> holds iff no free variable of <code>t</code> becomes captured when substituted for free occurrences of <code>x</code> in <code>\240\157\155\151</code>. <code>NFV(X,x,(\240\157\155\131:Fm))</code> asserts that <code>x:X</code> does not occur free in <code>\240\157\155\131:Fm</code>.",
   "symbols/hygiene-ffi-fv.html",
   [("manual.html#item-2.02", "2.02 (Forall Instantiation)"), ("manual.html#item-2.04", "2.04 (Forall Abstraction)"), ("manual.html#item-3.21", "3.21 (FV(\240\157\155\153:Fm))"), ("manual.html#item-4.02", "4.02 (Ctx.FV(\206\147))"), ("manual.html#item-4.06", "4.06 (FFI((k:Class.Expression),\226\128\185x\226\128\186,(\240\157\155\151:Fm)))")]),
  ("sym-binders", "\226\136\128 / \226\136\131 / \226\136\131! / ! / {x|\240\157\155\151} / \206\187 / \206\160 / \206\163", "\\forall / \\exists / \\exists! / ! / \\{x\\mid\\varphi\\} / \\lambda / \\Pi / \\Sigma", "Variable-Binding Operators (Binders)", "(Variable : Type) \195\151 Body \226\134\146 Term/Fm",
   "<strong>[Primitive &amp; Defined Binders] Formal &amp; Natural-Language Definitions:</strong> Universal <code>\226\136\128(x:A),\240\157\155\151</code> and Existential <code>\226\136\131(x:A),\240\157\155\151</code> are primitive quantifiers governed by FI/FA/EI/EA (2.02\226\128\1472.05); Bounded quantifiers are defined macros: <code>\226\136\128(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\128(x:Class),((x\226\136\136Y)\226\134\146\240\157\155\151)</code> and <code>\226\136\131(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\131(x:Class),((x\226\136\136Y)\226\136\167\240\157\155\151)</code>; At-most-one <code>!(x:A),\240\157\155\151</code> (4.04) and Unique existence <code>\226\136\131!(x:A),\240\157\155\151 \226\159\183 (\226\136\131(x:A),\240\157\155\151)\226\136\167(!(x:A),\240\157\155\151)</code> (4.05) are defined; Class comprehension <code>{x|\240\157\155\151}</code> (\206\186-binder) is the primitive class-forming binder governed by 3.01 / 4.06; <code>\206\163</code> (3.37) and <code>\206\160 / \206\187</code> (3.38) are defined over set-valued families.",
   "symbols/binders.html",
   [("manual.html#item-2.02", "2.02 (\226\136\128 Rules)"), ("manual.html#item-2.03", "2.03 (\226\136\131 Rules)"), ("manual.html#item-3.37", "3.37 (\206\163 Type)"), ("manual.html#item-3.38", "3.38 (\206\160 &amp; \206\187)"), ("manual.html#item-4.04", "4.04 (! Def)"), ("manual.html#item-4.05", "4.05 (\226\136\131! Def)"), ("manual.html#item-4.06", "4.06 ({x|\240\157\155\151} Schema)")])
];

val structured_types_rows : (string * string * string * string * string * (string * string) list * (string * string) list * (string * string) list * (string * string) list * (string * string) list) list = [
  ("type-class", "Class", "\\mathsf{Class}", "Huge_Col (Default Object Type; Constant-True Conglomerate \206\187(C:Class). \226\138\164)",
   "symbols/class-type.html",
   [("manual.html#item-2.01", "2.01 (Non-emptiness)"), ("manual.html#item-3.01", "3.01 (Class Equality)")],
   [("manual.html#item-3.04", "3.04 (\226\136\133)"), ("manual.html#item-3.05", "3.05 (V)"), ("manual.html#item-4.06", "4.06 (Comprehension {x|\240\157\155\151})")],
   [("manual.html#item-3.01", "3.01 (Membership x \226\136\136 Y)"), ("manual.html#item-3.66", "3.66 (Global Choice)")],
   [("manual.html#item-4.06", "4.06 (\206\186-Beta: k \226\136\136 {x|\240\157\155\151} \226\135\148 (k set) \226\136\167 \240\157\155\151[k/x])")],
   [("manual.html#item-3.01", "3.01 (Extensionality: \226\136\128z(z\226\136\136X \226\135\148 z\226\136\136Y) \226\134\146 X=Y)")]),
  ("type-bool", "Bool  (Truth)", "\\mathsf{Bool}", "Small_Col / Huge_Col (Two-Element Truth Value Type)",
   "symbols/prop-bool.html",
   [("manual.html#item-1.01", "1.01 (Propositional Basis)"), ("manual.html#item-3.21", "3.21 (Bool Formation)")],
   [("manual.html#item-1.11", "1.11 (\226\138\164 / true)"), ("manual.html#item-1.10", "1.10 (\226\138\165 / false)")],
   [("manual.html#item-3.23", "3.23 (simple_if)"), ("manual.html#item-3.24", "3.24 (" ^ sIfDep ^ " Dependent Elim)")],
   [("manual.html#item-3.23", "3.23 (simple_if(\226\138\164)=t\226\130\129, simple_if(\226\138\165)=t\226\130\130)"), ("manual.html#item-3.24", "3.24 (" ^ sIfDep ^ "(\226\138\164)=t\226\130\129, " ^ sIfDep ^ "(\226\138\165)=t\226\130\130)")],
   [("manual.html#item-1.10", "1.10 (Two-Valued Exhaustiveness / DNE)")]),
  ("type-fm", "Fm  (= Bool.Expression)", "\\mathsf{Fm}", "Huge_Col (Syntactic Formula Expression Type; UExpression TTruth)",
   "symbols/fm-sort.html",
   [("manual.html#item-3.72", "3.72 (Syntactic Formula Sort)"), ("manual.html#item-4.01", "4.01 (Fm Quantification)")],
   [("manual.html#item-3.22", "3.22 (Quotation \226\128\185...\226\128\186 : Fm)"), ("manual.html#item-4.02", "4.02 (\226\128\185\226\136\128(v:A)\226\159\166\240\157\155\151\226\159\167\226\128\186)")],
   [("manual.html#item-3.22", "3.22 (Antiquotation \226\159\166\240\157\155\153\226\159\167 &amp; FV(\240\157\155\153:Fm))"), ("manual.html#item-3.73", "3.73 (Soundness \226\159\166\207\136\226\159\167)")],
   [("manual.html#item-4.01", "4.01 (let v = t in \226\159\166\240\157\155\151\226\159\167)"), ("manual.html#item-4.06", "4.06 (Substitution under FFI)")],
   [("manual.html#item-3.72", "3.72 (Injectivity of Enc on Fm)")]),
  ("type-sigma", "\206\163(a:A), B(a)", "\\Sigma(a:A), B(a)", "Dependent Sum Conglomerate / Pair Type (3.38)",
   "symbols/binders.html",
   [("manual.html#item-3.38", "3.38 (\206\163 Formation over Family B)")],
   [("manual.html#item-3.38", "3.38 (Dependent Pair \226\159\168a, b\226\159\169 : \206\163(a:A), B(a))")],
   [("manual.html#item-3.38", "3.38 (Projections fst(p) : A, snd(p) : B(fst(p)))")],
   [("manual.html#item-3.38", "3.38 (\206\163-Beta: fst(\226\159\168a,b\226\159\169)=a \226\136\167 snd(\226\159\168a,b\226\159\169)=b)")],
   [("manual.html#item-3.38", "3.38 (\206\163-Eta: \226\159\168fst(p), snd(p)\226\159\169 = p)")]),
  ("type-pi", "\206\160(a:A), B(a)", "\\Pi(a:A), B(a)", "Dependent Product Conglomerate / Function Type (3.39)",
   "symbols/binders.html",
   [("manual.html#item-3.39", "3.39 (\206\160 Formation over Family B)")],
   [("manual.html#item-3.39", "3.39 (Lambda \206\187(a:A). t(a) : \206\160(a:A), B(a))")],
   [("manual.html#item-3.25", "3.25 (Evaluation valOf(f, a))"), ("manual.html#item-3.39", "3.39 (Application f(a) : B(a))")],
   [("manual.html#item-3.39", "3.39 (\206\160-Beta: (\206\187(a:A). t(a))(x) = t(x))")],
   [("manual.html#item-3.39", "3.39 (\206\160-Eta: (\206\187(a:A). f(a)) = f)")]),
  ("type-nat-omega", "Nat  /  \207\137", "\\mathsf{Nat} / \\omega", "Peano Natural Numbers / Smallest Successor-Inductive Ordinal (3.50, 3.56)",
   "symbols/class-type.html",
   [("manual.html#item-3.55", "3.55 (Ind Predicate)"), ("manual.html#item-3.56", "3.56 (\207\137 Def)"), ("manual.html#item-3.57", "3.57 (Axiom of Infinity: \207\137 set)")],
   [("manual.html#item-3.50", "3.50 (0 = \226\136\133, n+1 = n \226\136\170 {n})"), ("manual.html#item-3.59", "3.59 (Ind(\207\137))")],
   [("manual.html#item-3.56", "3.56 (\226\138\134-Minimality / Peano Induction: Ind(Q) \226\134\146 \207\137 \226\138\134 Q)")],
   [("manual.html#item-3.50", "3.50 (Peano Recursion Base &amp; Step)")],
   [("manual.html#item-3.63", "3.63 (\207\137 \226\136\136 On: Ordinal Extensionality)")]),
  ("type-meta-sorts", "Ctx / Theory / Stmt / Prf / Variable / Type", "\\mathsf{Ctx}, \\mathsf{Theory}, \\mathsf{Stmt}, \\mathsf{Prf}, \\mathsf{Variable}, \\mathsf{Type}", "Kernel Metatheoretic &amp; Reflection Sorts",
   "symbols/theory-sort.html",
   [("manual.html#item-3.72", "3.72 (Sequent &amp; Theory Sorts)"), ("manual.html#item-4.01", "4.01 (Type, Ctx, Variable Sorts)")],
   [("manual.html#item-3.75", "3.75 (Sequent (\240\157\152\158, \206\147 \226\138\162 \240\157\155\151))")],
   [("manual.html#item-3.73", "3.73 (Soundness of \240\157\152\141)"), ("manual.html#item-4.03", "4.03 (CoNecessitation)")],
   [("manual.html#item-4.01", "4.01 (eval(A) Type Evaluation)")],
   [("manual.html#item-5.01", "5.01 (L\195\182b)"), ("manual.html#item-5.02", "5.02 (G\195\182del 2nd Incompleteness)")])
];

val structured_variables_rows : (string * string * string * string * string * string * string * (string * string) list) list = [
  ("var-formula-greek", "\240\157\155\130, \240\157\155\131, \240\157\155\132, \240\157\155\151, \240\157\155\153, \240\157\155\152", "\\boldsymbol{\\alpha}, \\boldsymbol{\\beta}, \\boldsymbol{\\gamma}, \\boldsymbol{\\varphi}, \\boldsymbol{\\psi}, \\boldsymbol{\\chi}",
   "Syntactic Formula Variables (Greek Letters)", "Fm  (= Bool.Expression)",
   "Greek letters are strictly reserved for syntactic formulas of type Fm (= Bool.Expression), NEVER semantic Bool. Because they have type Fm, free-variable operators FV(\240\157\155\153:Fm) and substitution guards FFI((t:X.Expression), x, (\240\157\155\151:Fm)) are well-typed on them.",
   "symbols/formula-metavariables.html",
   [("manual.html#item-1.01", "1.01 (\240\157\155\130, \240\157\155\131)"), ("manual.html#item-2.02", "2.02 (\240\157\155\151:Fm)"), ("manual.html#item-3.22", "3.22 (\240\157\155\153:Fm in FV(\240\157\155\153:Fm))"), ("manual.html#item-4.06", "4.06 (\240\157\155\151:Fm in FFI)")]),
  ("var-set-lowercase", "x, y, z, a, b, c, u, w", "x, y, z, a, b, c, u, w",
   "Lowercase Object Variables (Set-Intended Class Variables)", "Class  (or Class.Expression when quoted)",
   "Bound or free variables of default type Class that typically range over elements of classes (and hence sets by 3.02). Always typed as ': Class', never ': Set'.",
   "symbols/variables.html",
   [("manual.html#item-3.01", "3.01 (Extensionality)"), ("manual.html#item-3.02", "3.02 (Sethood)"), ("manual.html#item-4.06", "4.06 (Comprehension Bound Variable)")]),
  ("var-class-uppercase", "A, B, C, K, Q, X, Y, Z", "A, B, C, K, Q, X, Y, Z",
   "Uppercase Object Variables (General Class / Conglomerate Variables)", "Class  |  Type  |  Prop",
   "Variables ranging over arbitrary classes (including proper classes such as V, On), successor-inductive classes Q (3.56), or conglomerate types A : Type (4.01).",
   "symbols/variables.html",
   [("manual.html#item-3.06", "3.06 (Subclass A \226\138\134 B)"), ("manual.html#item-3.22", "3.22 (Branches A, B : Class)"), ("manual.html#item-3.56", "3.56 (Ind(Q))"), ("manual.html#item-4.01", "4.01 (A : Type)")]),
  ("var-func-family", "F, R, f, g, s", "F, R, f, g, s",
   "Relation, Family &amp; Class-Function Variables", "Class  |  Family  |  \206\160(a:A), B(a)",
   "Variables denoting relations, set-valued families, class-functions, or dependent functions.",
   "symbols/variables.html",
   [("manual.html#item-3.25", "3.25 (valOf(F, x))"), ("manual.html#item-3.31", "3.31 (family(F))"), ("manual.html#item-3.32", "3.32 (class-function(F))")]),
  ("var-meta-syntax", "v, k, t", "v, k, t",
   "Syntactic Variable-Name &amp; Term-Expression Variables", "Variable  |  Name  |  Class.Expression  |  eval(A).Expression",
   "Metatheoretic variables ranging over syntactic variable identifiers (v : Variable, x : Name) and object-language term expressions (k : Class.Expression, t : eval(A).Expression).",
   "symbols/variable-expression.html",
   [("manual.html#item-3.22", "3.22 (v : Variable)"), ("manual.html#item-4.01", "4.01 (t : eval(A).Expression)"), ("manual.html#item-4.06", "4.06 (k : Class.Expression)")]),
  ("var-dep-branches", sTe ^ ", " ^ st1 ^ ", " ^ st2, "T_{e}, t_{1}, t_{2}",
   "Subscripted Type-Family &amp; Conditional Branch Variables", "Type  |  (Bool \226\134\146 Type)  |  \226\159\166" ^ sTe ^ "\226\159\167",
   "Type-expression / family parameter " ^ sTe ^ " and true/false branch witnesses " ^ st1 ^ ", " ^ st2 ^ " in simple_if (3.23) and " ^ sIfDep ^ " (3.24).",
   "symbols/conditionals-if-dep.html",
   [("manual.html#item-3.23", "3.23 (simple_if)"), ("manual.html#item-3.24", "3.24 (" ^ sIfDep ^ ")")]),
  ("var-ctx-theory", "\206\147, G, \240\157\152\171, \240\157\152\141, \240\157\152\140, \240\157\152\158", "\\Gamma, G, \\mathcal{T}, \\mathcal{F}, \\mathcal{E}, \\mathcal{W}",
   "Sequent Context &amp; Formal Theory Variables/Constants", "Ctx  |  Ctx.Expression  |  Theory",
   "Context variables (\206\147 : Ctx, G : Ctx.Expression) and formal theories: r.e. base theory \240\157\152\171, non-r.e. sound Henkin completion \240\157\152\141, unspecified elementary metatheory \240\157\152\140 \226\136\136 {I" ^ sSigma1 ^ ", PA, \240\157\152\171, NBG, MK}, and arbitrary theory \240\157\152\158.",
   "symbols/theory-sort.html",
   [("manual.html#item-3.72", "3.72 (\240\157\152\171, \240\157\152\141)"), ("manual.html#item-4.01", "4.01 (\240\157\152\158, G:Ctx.Expression)"), ("manual.html#item-5.01", "5.01 (\240\157\152\140, \240\157\152\171 in L\195\182b)"), ("manual.html#item-5.02", "5.02 (2nd Incompleteness)")])
];

fun render_link_chips links =
  String.concatWith " &middot; " (List.map (fn (h, lbl) =>
    "<a href=\"" ^ h ^ "\" class=\"sym-link\">" ^ lbl ^ "</a>"
  ) links);

fun render_three_structured_tables () =
  let
    val sym_rows_html = String.concat (List.map (fn (row_id, sym_u, sym_l, kind, mtype, expl, ppage, def_links) =>
      "          <tr id=\"" ^ row_id ^ "\" class=\"external-row\">\n" ^
      "            <td class=\"external-num formula-cell\">\n" ^
      "              <div class=\"formula-unicode\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\">" ^ html_escape sym_u ^ "</a></div>\n" ^
      "              <div class=\"formula-latex\">\\(\\href{" ^ ppage ^ "}{" ^ sym_l ^ "}\\)</div>\n" ^
      "            </td>\n" ^
      "            <td class=\"external-entity\"><span class=\"badge badge-def\">" ^ kind ^ "</span></td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape mtype ^ "</code></td>\n" ^
      "            <td class=\"external-entity\">" ^ expl ^ " (<a href=\"" ^ ppage ^ "\" class=\"sym-link\">Personal Page &rarr;</a>)</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips def_links ^ "</td>\n" ^
      "          </tr>\n"
    ) structured_symbols_rows)

    val type_rows_html = String.concat (List.map (fn (row_id, ty_u, ty_l, mtype, ppage, form_l, intro_l, elim_l, comp_l, uniq_l) =>
      "          <tr id=\"" ^ row_id ^ "\" class=\"external-row\">\n" ^
      "            <td class=\"external-num formula-cell\">\n" ^
      "              <div class=\"formula-unicode\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\">" ^ html_escape ty_u ^ "</a></div>\n" ^
      "              <div class=\"formula-latex\">\\(\\href{" ^ ppage ^ "}{" ^ ty_l ^ "}\\)</div>\n" ^
      "            </td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape mtype ^ "</code> (<a href=\"" ^ ppage ^ "\" class=\"sym-link\">Page &rarr;</a>)</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips form_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips intro_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips elim_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips comp_l ^ "</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips uniq_l ^ "</td>\n" ^
      "          </tr>\n"
    ) structured_types_rows)

    val var_rows_html = String.concat (List.map (fn (row_id, var_u, var_l, cat, mtype, expl, ppage, use_links) =>
      "          <tr id=\"" ^ row_id ^ "\" class=\"external-row\">\n" ^
      "            <td class=\"external-num formula-cell\">\n" ^
      "              <div class=\"formula-unicode\"><a href=\"" ^ ppage ^ "\" class=\"sym-link\">" ^ html_escape var_u ^ "</a></div>\n" ^
      "              <div class=\"formula-latex\">\\(\\href{" ^ ppage ^ "}{" ^ var_l ^ "}\\)</div>\n" ^
      "            </td>\n" ^
      "            <td class=\"external-entity\"><span class=\"badge badge-thm\">" ^ cat ^ "</span></td>\n" ^
      "            <td class=\"external-entity\"><code>" ^ html_escape mtype ^ "</code></td>\n" ^
      "            <td class=\"external-entity\">" ^ expl ^ " (<a href=\"" ^ ppage ^ "\" class=\"sym-link\">Page &rarr;</a>)</td>\n" ^
      "            <td class=\"external-entity\">" ^ render_link_chips use_links ^ "</td>\n" ^
      "          </tr>\n"
    ) structured_variables_rows)
  in
    "  <section class=\"manual-section\" id=\"symbols-table\">\n" ^
    "    <div class=\"section-header\">\n" ^
    "      <h2>1. Kernel &amp; Object Symbols Table (Constants, Functions, Predicates, Connectives &amp; Binders)</h2>\n" ^
    "      <p class=\"section-desc\">Structured by Symbol Kind, Metatype/Signature, Semantic Explanation in MKTD1/MKTD2, and Direct Hyperlinks to Defining Axioms &amp; Definitions.</p>\n" ^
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
        "<strong>[Primitive / Undefinable] Natural-Language Definition:</strong> Binary class-membership relation (\226\128\156class <code>x</code> is an element/member of class <code>Y</code>\226\128\157). Undefinable primitive at the root of the class-theoretic ontology; governed by Class Comprehension (3.01 / 4.06), Sethood (3.02), and Extensionality (3.09). Never used for typing (use <code>:</code>)."
    | "=" =>
        "<strong>[Primitive / Extensional] Natural-Language Definition:</strong> Identity relation (\226\128\156<code>X</code> and <code>Y</code> denote the same object\226\128\157); on classes, characterized by Left/Right \226\136\136-Soundness (3.07\226\128\1473.08), Extensionality <code>(\226\136\128(z:Class)((z\226\136\136X)\226\159\183(z\226\136\136Y)))\226\134\146(X=Y)</code> (3.09), and Intensionality (3.10)."
    | ":" =>
        "<strong>[Primitive Kernel Judgment] Natural-Language Definition:</strong> Typing / conglomerate sort annotation (\226\128\156term or variable <code>t</code> has type/conglomerate <code>A</code>\226\128\157). Each type <code>A : Type</code> is a predicate on the conglomerate of all classes; <code>Class</code> is the constant-true predicate <code>\206\187(C:Class).\226\138\164</code>."
    | "\226\138\164" =>
        "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Verum / logical truth constant (\226\128\156the unconditionally true proposition / canonical truth value in <code>Bool</code>\226\128\157), postulated as a theorem by Axiom A13 (<code>1.13: \226\138\164</code>)."
    | "\226\138\165" =>
        "<strong>[Primitive / Axiomatic] Natural-Language &amp; Axiomatic Definition:</strong> Falsum / logical absurdity (\226\128\156the unconditionally false proposition / canonical false value in <code>Bool</code>\226\128\157), characterized by Axiom A11 (<code>1.11: \226\138\165 \226\134\146 \240\157\155\130</code>, Ex Falso Quodlibet)."
    | "\226\134\146" =>
        "<strong>[Primitive Connective] Natural-Language Definition:</strong> Material implication (\226\128\156if \240\157\155\130 then \240\157\155\131\226\128\157) and function type arrow, characterized by A01 (Weakening), A02 (Frege distribution), and Rule 1.14 (Modus Ponens)."
    | "\226\159\183" =>
        "<strong>[Defined Connective] Formal Definition:</strong> Logical equivalence (\226\128\156\240\157\155\130 if and only if \240\157\155\131\226\128\157): <code>(\240\157\155\130 \226\159\183 \240\157\155\131) \226\137\161 ((\240\157\155\130 \226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\134\146 \240\157\155\130))</code>."
    | "\226\136\167" =>
        "<strong>[Primitive / Axiomatic Connective] Natural-Language Definition:</strong> Logical conjunction (\226\128\156both \240\157\155\130 and \240\157\155\131 hold\226\128\157), characterized by A03 (left projection), A04 (right projection), and A05 (conjunction introduction)."
    | "\226\136\168" =>
        "<strong>[Primitive / Axiomatic Connective] Natural-Language Definition:</strong> Inclusive logical disjunction (\226\128\156at least one of \240\157\155\130 or \240\157\155\131 holds\226\128\157), characterized by A06, A07 (injections), and A08 (case analysis)."
    | "\194\172" =>
        "<strong>[Axiomatic / Defined Connective] Formal &amp; Natural-Language Definition:</strong> Logical negation (\226\128\156not \240\157\155\130\226\128\157), characterized by A09 <code>(\194\172\240\157\155\130)\226\134\146(\240\157\155\130\226\134\146\226\138\165)</code>, A10, and A12 <code>\240\157\155\130\226\136\168(\194\172\240\157\155\130)</code>."
    | "\226\136\128" =>
        "<strong>[Primitive Binder &amp; Defined Bounded Macro] Definition:</strong> Universal quantifier (\226\128\156for all <code>x:A</code>, <code>\240\157\155\151(x)</code> holds\226\128\157), governed by Rules 2.02 (FI) and 2.04 (FA). Bounded form is a defined macro: <code>\226\136\128(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\128(x:Class),((x\226\136\136Y)\226\134\146\240\157\155\151)</code>."
    | "\226\136\131" =>
        "<strong>[Primitive Binder &amp; Defined Bounded Macro] Definition:</strong> Existential quantifier (\226\128\156there exists at least one <code>x:A</code> such that <code>\240\157\155\151(x)</code> holds\226\128\157), governed by Rules 2.03 (EI) and 2.05 (EA). Bounded form is a defined macro: <code>\226\136\131(x\226\136\136Y),\240\157\155\151 \226\137\161 \226\136\131(x:Class),((x\226\136\136Y)\226\136\167\240\157\155\151)</code>."
    | "!" =>
        "<strong>[Defined Binder] Formal Definition (4.04):</strong> At-most-one binder: <code>(!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 \226\136\128(v\226\130\129:A)\226\136\128(v\226\130\130:A)((\240\157\155\151[v\226\130\129/v] \226\136\167 \240\157\155\151[v\226\130\130/v]) \226\134\146 (v\226\130\129 = v\226\130\130))</code>."
    | "\226\136\131!" =>
        "<strong>[Defined Binder] Formal Definition (4.05):</strong> Unique existence binder: <code>(\226\136\131!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 ((\226\136\131(v:A)\226\159\166\240\157\155\151\226\159\167) \226\136\167 (!(v:A)\226\159\166\240\157\155\151\226\159\167))</code>."
    | "set" =>
        "<strong>[Defined Predicate] Formal Definition (3.02):</strong> <code>\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))</code> \226\128\148 a class is a set iff it is an element of some class."
    | "Set" =>
        "<strong>[Defined Predicate / Restricted Domain] Formal Definition (3.02):</strong> Denotes sethood <code>(X set) \226\159\183 \226\136\131(Y:Class)(X \226\136\136 Y)</code>; note that variables in binders always use the default type <code>Class</code>, never <code>Set</code>."
    | "proper" =>
        "<strong>[Defined Predicate] Formal Definition (3.03):</strong> <code>\226\136\128(K:Class)((K proper) \226\159\183 (\194\172(K set)))</code> \226\128\148 a class is a proper class iff it is not a set."
    | "\226\136\133" =>
        "<strong>[Defined Constant] Formal Definition (3.04):</strong> Empty set/class: <code>\226\136\133 = {x | \226\138\165}</code> \226\128\148 the unique class containing no elements."
    | "V" =>
        "<strong>[Defined Constant] Formal Definition (3.05):</strong> Universal class of all sets: <code>\240\157\146\177 = {x | \226\138\164}</code> \226\128\148 the proper class whose elements are all sets."
    | "\226\138\134" =>
        "<strong>[Defined Relation] Formal Definition (3.06):</strong> Subclass inclusion: <code>\226\136\128(X:Class)\226\136\128(Y:Class)((X \226\138\134 Y) \226\159\183 (\226\136\128(z:Class)((z\226\136\136X) \226\134\146 (z\226\136\136Y))))</code>."
    | "\240\157\146\171" =>
        "<strong>[Defined / Axiomatic Operator] Formal Specification (3.12):</strong> Powerclass / exponent operator: <code>\240\157\146\171(X) = {y | y \226\138\134 X}</code>; by Axiom 3.12, if <code>x</code> is a set then <code>\240\157\146\171(x)</code> is a set."
    | "Tr" =>
        "<strong>[Defined Predicate] Formal Definition (3.14):</strong> Transitive class predicate: <code>\226\136\128(X:Class)(Tr(X) \226\159\183 (\226\136\128(y:Class)((y\226\136\136X) \226\134\146 (y \226\138\134 X))))</code>."
    | "Ord" =>
        "<strong>[Defined Predicate] Formal Definition (3.15):</strong> Ordinal class predicate: <code>\226\136\128(X:Class)(Ord(X) \226\159\183 (Tr(X) \226\136\167 (\226\136\128(y:Class)((y\226\136\136X) \226\134\146 Tr(y)))))</code>."
    | "On" =>
        "<strong>[Defined Constant] Formal Definition (3.16):</strong> Class of all ordinal sets: <code>On = {x | Ord(x)}</code>."
    | "\226\139\131" =>
        "<strong>[Defined Operator] Formal Definition (3.18):</strong> Unary union: <code>\226\136\128(X:Class)(\226\139\131X = {z | \226\136\131(y:Class)((z\226\136\136y) \226\136\167 (y\226\136\136X))})</code>."
    | "\226\139\130" =>
        "<strong>[Defined Operator] Formal Definition (3.19):</strong> Unary intersection: <code>\226\136\128(X:Class)(\226\139\130X = {z | \226\136\128(y:Class)((y\226\136\136X) \226\134\146 (z\226\136\136y))})</code>."
    | "\226\136\170" =>
        "<strong>[Defined Operator] Formal Definition (3.52):</strong> Binary union: <code>\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\170 B) = {x | (x\226\136\136A) \226\136\168 (x\226\136\136B)})</code>."
    | "\226\136\169" =>
        "<strong>[Defined Operator] Formal Definition (3.53):</strong> Binary intersection: <code>\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\169 B) = {x | (x\226\136\136A) \226\136\167 (x\226\136\136B)})</code>."
    | "Ind" =>
        "<strong>[Defined Predicate] Formal Definition (3.54):</strong> Narrowest Peano successor-inductive class predicate: <code>\226\136\128(X:Class)(Ind(X) \226\159\183 ((\226\136\133\226\136\136X) \226\136\167 (\226\136\128(a:Class)((a\226\136\136X) \226\134\146 ((a\226\136\170{a})\226\136\136X)))))</code>."
    | "\207\137" =>
        "<strong>[Defined Constant] Formal Definition (3.55):</strong> Smallest successor-inductive ordinal and \226\138\134-minimal successor-inductive class: <code>\226\136\128(x:Class)((x\226\136\136\207\137) \226\159\183 (\226\136\128(Q:Class)(Ind(Q) \226\134\146 (x\226\136\136Q))))</code>."
    | "Dom" =>
        "<strong>[Defined Operator] Formal Definition (3.20):</strong> Domain of a class relation: <code>Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}</code>."
    | "valOf" =>
        "<strong>[Defined Operator] Formal Definition (3.24):</strong> Value / fiber evaluation of a class relation at argument <code>x</code>: <code>F(x) = \226\139\131{y | (x,y) \226\136\136 F}</code>."
    | "singleton" =>
        "<strong>[Defined Predicate] Formal Definition (3.26):</strong> <code>(X is a singleton) \226\159\183 \226\136\131(a:Class)(X = {a})</code>."
    | "set-valued" =>
        "<strong>[Defined Predicate] Formal Definition (3.27):</strong> <code>(F is set-valued) \226\159\183 \226\136\128(x:Class)(F(x) set)</code>."
    | "concentrated" =>
        "<strong>[Defined Predicate] Formal Definition (3.28):</strong> <code>(F has concentrated set values) \226\159\183 \226\136\128(x\226\136\136Dom(F))(({y|(x,y)\226\136\136F}) is a singleton)</code>."
    | "flat" =>
        "<strong>[Defined Predicate] Formal Definition (3.29):</strong> <code>(F has flat proper values) \226\159\183 \226\136\128(x\226\136\136Dom(F))((F(x) proper) \226\134\146 (\226\136\128(y:Class)(((x,y)\226\136\136F)\226\159\183(y\226\136\136F(x)))))</code>."
    | "family" =>
        "<strong>[Defined Predicate / Sort] Formal Definition (3.30):</strong> Set-and-class-valued family: <code>(F is a family) \226\159\183 ((F has concentrated set values) \226\136\167 (F has flat proper values))</code>."
    | "Family" =>
        "<strong>[Defined Predicate / Sort] Formal Definition (3.30):</strong> Set-and-class-valued family: <code>(F is a family) \226\159\183 ((F has concentrated set values) \226\136\167 (F has flat proper values))</code>."
    | "class-function" =>
        "<strong>[Defined Predicate] Formal Definition (3.31):</strong> <code>(F is a class-function) \226\159\183 ((F is a family) \226\136\167 (F is set-valued))</code>."
    | "injective" =>
        "<strong>[Defined Predicate] Formal Definition (3.32):</strong> <code>(f is injective) \226\159\183 ((f is a class-function) \226\136\167 \226\136\128(x\226\136\136Dom(f))\226\136\128(y\226\136\136Dom(f))((f(x)=f(y))\226\134\146(x=y)))</code>."
    | "function" =>
        "<strong>[Defined Predicate / Sort] Formal Definition (3.33):</strong> Set-sized function: <code>(f is a function) \226\159\183 ((f is a class-function) \226\136\167 (f set))</code>."
    | "Func" =>
        "<strong>[Defined Predicate / Sort] Formal Definition (3.33):</strong> Set-sized function: <code>(f is a function) \226\159\183 ((f is a class-function) \226\136\167 (f set))</code>."
    | "semi-singleton" =>
        "<strong>[Defined Predicate] Formal Definition (3.34):</strong> At-most-one-element class: <code>(X is a semi-singleton) \226\159\183 \226\136\128(u\226\136\136X)\226\136\128(v\226\136\136X)(u=v)</code>."
    | "sss" =>
        "<strong>[Defined Relation] Formal Definition (3.35):</strong> Semi-singleton subclass relation used to encode families: <code>(s sss t) \226\159\183 (((t set) \226\136\167 (s={t})) \226\136\168 ((t proper) \226\136\167 (s\226\138\134t) \226\136\167 (s is a semi-singleton)))</code>."
    | "\206\163" =>
        "<strong>[Defined Binder / Type Constructor] Formal Definition (3.37):</strong> Dependent sum over a family <code>B</code>: <code>(x,y) \226\136\136 \206\163(B) \226\159\183 ((x\226\136\136Dom(B)) \226\136\167 (y\226\136\136B(x)))</code>."
    | "\206\160" =>
        "<strong>[Defined Binder / Type Constructor] Formal Definition (3.38):</strong> Dependent product over a family <code>B</code>: <code>(f : \206\160(B)) \226\159\183 ((f is a family) \226\136\167 (Dom(f)=Dom(B)) \226\136\167 \226\136\128(x\226\136\136Dom(B))(f(x)\226\136\136B(x)))</code>."
    | "\206\187" =>
        "<strong>[Defined / Primitive Binder] Formal Definition (3.38):</strong> Function / family abstraction <code>(\206\187(x:A). t(x))</code>; on classes, <code>(\206\187x. t) = {(x,s) | s sss t}</code> satisfying <code>(\206\187x. t)(x) = t</code> (3.36)."
    | "\226\170\175" =>
        "<strong>[Defined Relation] Formal Definition (3.39):</strong> Cardinality injection order: <code>(A \226\170\175 B) \226\159\183 \226\136\131(f:Class)((f is injective) \226\136\167 (A\226\138\134Dom(f)) \226\136\167 (f[A]\226\138\134B))</code>."
    | "\226\137\186" =>
        "<strong>[Defined Relation] Formal Definition (3.41):</strong> Strict cardinality order: <code>(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)</code>."
    | "Card" =>
        "<strong>[Defined Predicate] Formal Definition (3.63):</strong> Initial-ordinal cardinal predicate: <code>Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)</code> where <code>|C| = \226\139\130{w | (w\226\136\136On) \226\136\167 (C \226\170\175 w)}</code> (3.40)."
    | "Hereditary" =>
        "<strong>[Defined Predicate] Formal Definition (3.43):</strong> Subclass-closed class: <code>Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)</code>."
    | "Powerful" =>
        "<strong>[Defined Predicate] Formal Definition (3.44):</strong> Power-set-closed class: <code>Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)</code>."
    | "Pairful" =>
        "<strong>[Defined Predicate] Formal Definition (3.45):</strong> Unordered-pair-closed class: <code>Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)</code>."
    | "Tight" =>
        "<strong>[Defined Predicate] Formal Definition (3.46):</strong> Image/Replacement-closed class: <code>Tight(U) \226\159\183 \226\136\128(f:Class)((f is a class-function) \226\134\146 \226\136\128(x\226\136\136U)((x\226\138\134Dom(f)) \226\134\146 (f[x]\226\136\136U)))</code>."
    | "universe" =>
        "<strong>[Defined Predicate] Formal Definition (3.67):</strong> Grothendieck-Tarski universe: <code>(U is a universe) \226\159\183 (Tr(U) \226\136\167 Hereditary(U) \226\136\167 Powerful(U) \226\136\167 Pairful(U) \226\136\167 Tight(U))</code>."
    | "mark" =>
        "<strong>[Defined Operator] Formal Definition (3.50):</strong> Dunaev class-list index tagging operator: <code>mark(A,n) = ({{0,n}} \226\136\170 {({{{a}},n}:Class) | a\226\136\136A})</code>, enabling lists and ordered pairs of arbitrary proper classes."
    | "pr1" =>
        "<strong>[Defined Operator] Formal Definition (3.76):</strong> First projection of a Dunaev class-pair: <code>pr1(L) = {a | ({{{a}},1} \226\136\136 L)}</code>, satisfying <code>pr1((A,B)) = A</code> for all classes <code>A,B:Class</code>."
    | "pr2" =>
        "<strong>[Defined Operator] Formal Definition (3.77):</strong> Second projection of a Dunaev class-pair: <code>pr2(L) = {b | ({{{b}},2} \226\136\136 L)}</code>, satisfying <code>pr2((A,B)) = B</code> for all classes <code>A,B:Class</code>."
    | "IF" =>
        "<strong>[Defined Operator] Formal Definition (3.21):</strong> Class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}</code> where <code>\194\172(Enc(\226\166\131v\226\166\132) \226\136\136 FV(\240\157\155\153:Fm))</code>."
    | "THEN" =>
        "<strong>[Defined Operator] Formal Definition (3.21):</strong> Then-branch delimiter of class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167</code>."
    | "ELSE" =>
        "<strong>[Defined Operator] Formal Definition (3.21):</strong> Else-branch delimiter of class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167</code>."
    | "FI" =>
        "<strong>[Defined Operator] Formal Definition (3.21):</strong> Closing delimiter of class conditional <code>\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167</code>."
    | "simple_if" =>
        "<strong>[Defined Operator] Formal Definition (3.22):</strong> Polymorphic non-dependent conditional over <code>T\226\130\145:Type</code>: <code>simple_if(T\226\130\145,\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129 \226\136\167 simple_if(T\226\130\145,\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130</code>."
    | "if_dep" =>
        "<strong>[Defined Operator] Formal Definition (3.23):</strong> Dependent conditional over type family <code>T\226\130\145:Bool\226\134\146Type</code>: <code>(" ^ sIfDep ^ "(b,t\226\130\129,t\226\130\130):\226\159\166T\226\130\145(b)\226\159\167) \226\136\167 (" ^ sIfDep ^ "(\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129) \226\136\167 (" ^ sIfDep ^ "(\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130)</code>."
    | "\226\128\185" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left syntactic quotation bracket <code>\226\128\185e\226\128\186</code> reifying an object-language formula or term <code>e:A</code> into its syntactic AST representation of sort <code>A.Expression</code> (e.g., <code>Fm = Bool.Expression</code>)."
    | "\226\128\186" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right syntactic quotation bracket <code>\226\128\185e\226\128\186</code> closing a quoted syntactic expression of sort <code>A.Expression</code>."
    | "\226\159\168" =>
        "<strong>[Primitive / Defined Bracket] Natural-Language Definition:</strong> Left angle bracket for dependent pairs <code>\226\159\168a,b\226\159\169 : \206\163(x:A),B(x)</code> or syntactic quotation."
    | "\226\159\169" =>
        "<strong>[Primitive / Defined Bracket] Natural-Language Definition:</strong> Right angle bracket for dependent pairs <code>\226\159\168a,b\226\159\169 : \206\163(x:A),B(x)</code> or syntactic quotation."
    | "\226\159\166" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left antiquotation / semantic evaluation bracket <code>\226\159\166u\226\159\167</code> splicing a syntactic expression <code>u:A.Expression</code> into a quoted template or evaluating it into semantic sort <code>A</code>."
    | "\226\159\167" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right antiquotation / semantic evaluation bracket <code>\226\159\166u\226\159\167</code>."
    | "\226\166\131" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Left binder-variable splice bracket <code>\226\166\131v\226\166\132</code> injecting a metavariable <code>v:Variable</code> into a binding site or bound occurrence."
    | "\226\166\132" =>
        "<strong>[Primitive Reflection Operator] Natural-Language Definition:</strong> Right binder-variable splice bracket <code>\226\166\131v\226\166\132</code>."
    | "\226\166\135" =>
        "<strong>[Primitive Metalevel Delimiter] Natural-Language Definition:</strong> Left metalevel substitution / grouping delimiter <code>\226\166\135...\226\166\136</code>."
    | "\226\166\136" =>
        "<strong>[Primitive Metalevel Delimiter] Natural-Language Definition:</strong> Right metalevel substitution / grouping delimiter <code>\226\166\135...\226\166\136</code>."
    | "Enc" =>
        "<strong>[Primitive Metatheoretic Operator] Natural-Language Definition:</strong> Injective G\195\182del-Dunaev encoding mapping syntactic expressions <code>u:A.Expression</code> into first-order classes <code>Enc(u):Class</code>."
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
        "<strong>[Primitive Syntactic Hygiene Operator] Natural-Language Definition:</strong> Returns the class of encoded free variables occurring unbound in a syntactic expression <code>e:A.Expression</code> (such as <code>Fm</code> or <code>Class.Expression</code>; never semantic <code>Bool</code>)."
    | "FFI" =>
        "<strong>[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:</strong> <code>FFI((t:X.Expression),x,(\240\157\155\151:Fm))</code> (\226\128\156Free For Instantiation\226\128\157) holds iff no free variable of term expression <code>t</code> becomes bound when substituted for free occurrences of variable <code>x</code> in formula <code>\240\157\155\151:Fm</code>."
    | "NFV" =>
        "<strong>[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:</strong> <code>NFV(X,x,(\240\157\155\131:Fm))</code> asserts that variable <code>x</code> of sort <code>X</code> does not occur free in syntactic formula <code>\240\157\155\131:Fm</code>."
    | "Fresh" =>
        "<strong>[Primitive Syntactic Hygiene Predicate] Natural-Language Definition:</strong> Variable freshness predicate asserting that a variable does not occur in a given syntactic expression or context."
    | "\226\138\162" =>
        "<strong>[Primitive Metatheoretic Judgment] Natural-Language Definition:</strong> Formal derivability turnstile <code>(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)</code> asserting that syntactic formula <code>\240\157\155\151:Fm</code> is formally derivable in theory <code>\240\157\152\158:Theory</code> from hypothesis context <code>\206\147:Ctx</code>."
    | "Class" =>
        "<strong>[Primitive Default Type / Conglomerate] Natural-Language Definition:</strong> The default object type of all classes (both sets and proper classes); in conglomerate semantics, the constant-true predicate <code>\206\187(C:Class).\226\138\164</code>."
    | "Bool" =>
        "<strong>[Primitive Semantic Type] Natural-Language Definition:</strong> The 2-element semantic truth-value conglomerate inhabited by truth values (<code>\226\138\164/true</code>, <code>\226\138\165/false</code>) and eliminated by <code>simple_if</code> (3.22) and <code>" ^ sIfDep ^ "</code> (3.23)."
    | "Fm" =>
        "<strong>[Primitive Syntactic Sort] Formal &amp; Natural-Language Definition:</strong> <code>Fm \226\137\161 Bool.Expression</code> \226\128\148 the syntactic sort of object-language formula ASTs, inhabited by Greek formula variables (<code>\240\157\155\130,\240\157\155\131,\240\157\155\132,\240\157\155\151,\240\157\155\153,\240\157\155\152:Fm</code>) and quoted formulas <code>\226\128\185...\226\128\186</code>."
    | "Prop" =>
        "<strong>[Primitive Curry-Howard Universe] Natural-Language Definition:</strong> In Variant 2 (MKTD2), the universe of propositions-as-types where each formula <code>A:Prop</code> is the type of its proof terms <code>p:A</code>."
    | "Type" =>
        "<strong>[Primitive Metasort] Natural-Language Definition:</strong> The universe of types / conglomerates (predicates on the conglomerate of all classes)."
    | _ =>
        if sym = sIfDep then
          "<strong>[Defined Operator] Formal Definition (3.23):</strong> Dependent conditional over type family <code>T\226\130\145:Bool\226\134\146Type</code>: <code>(" ^ sIfDep ^ "(b,t\226\130\129,t\226\130\130):\226\159\166T\226\130\145(b)\226\159\167) \226\136\167 (" ^ sIfDep ^ "(\226\138\164,t\226\130\129,t\226\130\130)=t\226\130\129) \226\136\167 (" ^ sIfDep ^ "(\226\138\165,t\226\130\129,t\226\130\130)=t\226\130\130)</code>."
        else if String.isSubstring "symbols/variables.html" href orelse String.isSubstring "symbols/formula-metavariables.html" href orelse String.isSubstring "symbols/variable-expression.html" href then
          "<strong>[Typed Variable / Metavariable] Natural-Language Definition:</strong> " ^ html_escape desc ^ " &mdash; bound or free schematic variable governed by capture-avoiding substitution (<code>FFI</code>) and free-variable hygiene (<code>FV</code>); see <a href=\"" ^ href ^ "\" class=\"sym-link\"><code>" ^ html_escape href ^ "</code></a>."
        else if String.isSubstring "symbols/" href then
          "<strong>[Primitive / Structural Kernel Symbol] Natural-Language Definition:</strong> " ^ html_escape desc ^ " &mdash; see linked <a href=\"" ^ href ^ "\" class=\"sym-link\">Personal Symbol Reference Page</a> for full typing rules and formal semantics."
        else
          "<strong>[Defined / Axiomatic Kernel Symbol] Formal Specification:</strong> " ^ html_escape desc ^ " &mdash; formally specified at <a href=\"manual.html" ^ href ^ "\" class=\"sym-link\"><code>manual.html" ^ href ^ "</code></a>."
;
