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
   "<li><strong>Constructor Arguments (Arity 1 higher-order binder / 2 syntactic components)</strong>: <ol><li>Bound variable <code>x : Variable</code> (ranging over default object type <code>Class</code>; never <code>Set</code>),</li><li>Comprehension matrix / formula body <code>\240\157\155\151 : Fm</code> (<code>= Bool.Expression</code>).</li></ol></li>" ^
   "<li><strong>Metatype / Signature</strong>: <code>(Variable \195\151 Fm) \226\134\146 Class.Expression</code> (or higher-order binder signature <code>(Class \226\134\146 Bool) \226\134\146 Class</code>).</li>" ^
   "<li><strong>Symbol Classification</strong>: <strong>Binder</strong> (variable-binding class-forming functional symbol). Clicking <code>{</code>, <code>|</code>, or <code>}</code> in <code>{x | \240\157\155\151}</code> always navigates to this single symbol page.</li>" ^
   "<li><strong>Defining Axiom &amp; Rule</strong>: Governed by <a href=\"../manual.html#label-class-comprehension\" class=\"sym-link\">Rule 3.01 (<code>#label-class-comprehension</code>)</a> and <a href=\"../manual.html#label-class-comprehension-4-06\" class=\"sym-link\">Axiom Schema 4.06 (<code>#label-class-comprehension-4-06</code>)</a>, printed in full below.</li>" ^
   "</ul>",
   "\226\136\128(k:Class.Expression)\226\136\128(x:Name)\226\136\128(\240\157\155\151:Fm)(FFI(k,\226\128\185x\226\128\186,\240\157\155\151) \226\134\146 ((\226\159\166k\226\159\167 \226\136\136 {\226\166\131x\226\166\132|\226\159\166\240\157\155\151\226\159\167}) \226\159\183 ((\226\159\166k\226\159\167 set) \226\136\167 (let \226\128\185x\226\128\186 = \226\159\166k\226\159\167 in \226\159\166\240\157\155\151\226\159\167))))",
   [("../manual.html#label-class-comprehension", "Rule 3.01: Class comprehension (#label-class-comprehension)"),
    ("../manual.html#label-class-comprehension-4-06", "Axiom 4.06: Class comprehension (#label-class-comprehension-4-06)"),
    ("in-pred.html", "Membership Predicate \226\136\136 (TpIn)"),
    ("set-pred.html", "Sethood Predicate set (TpSet)")]),

  ("impl-conn.html", "\226\134\146", "\\to", "Material Implication Connective (\226\134\146, AST Constructor: TpImpl)", "Logical Connective (Binary Truth-Functional Symbol)", "Fm \195\151 Fm \226\134\146 Fm   |   Bool \195\151 Bool \226\134\146 Bool",
   "Primitive binary logical connective of material implication (<code>\240\157\155\130 \226\134\146 \240\157\155\131</code>), governed by Hilbert axioms A01, A02 and Modus Ponens (Rule 1.14).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpImpl of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:651</code>). Takes two formula arguments <code>(\240\157\155\130 : Fm, \240\157\155\131 : Fm)</code>.</p>",
   "\240\157\155\130 \226\134\146 (\240\157\155\131 \226\134\146 \240\157\155\130)",
   [("../manual.html#label-a01", "Axiom 1.01: A01 (#label-a01)"), ("../manual.html#label-a02", "Axiom 1.02: A02 (#label-a02)"), ("../manual.html#label-modus-ponens", "Rule 1.14: Modus Ponens (#label-modus-ponens)")]),

  ("iff-conn.html", "\226\159\183", "\\leftrightarrow", "Logical Equivalence Connective (\226\159\183, AST Constructor: TpIff)", "Logical Connective (Binary Truth-Functional Symbol)", "Fm \195\151 Fm \226\134\146 Fm   |   Bool \195\151 Bool \226\134\146 Bool",
   "Binary bi-implication connective <code>\240\157\155\130 \226\159\183 \240\157\155\131</code> asserting logical equivalence of two propositions.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpIff of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:652</code>). Semantically equivalent to <code>(\240\157\155\130 \226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\134\146 \240\157\155\130)</code>.</p>",
   "(\240\157\155\130 \226\159\183 \240\157\155\131) \226\159\183 ((\240\157\155\130 \226\134\146 \240\157\155\131) \226\136\167 (\240\157\155\131 \226\134\146 \240\157\155\130))",
   [("../manual.html#label-extensionality", "Axiom 3.09: Extensionality (#label-extensionality)"), ("impl-conn.html", "Implication \226\134\146 (TpImpl)"), ("and-conn.html", "Conjunction \226\136\167 (TpAnd)")]),

  ("and-conn.html", "\226\136\167", "\\land", "Logical Conjunction Connective (\226\136\167, AST Constructor: TpAnd)", "Logical Connective (Binary Truth-Functional Symbol)", "Fm \195\151 Fm \226\134\146 Fm   |   Bool \195\151 Bool \226\134\146 Bool",
   "Binary logical conjunction connective <code>\240\157\155\130 \226\136\167 \240\157\155\131</code>, governed by axioms A03, A04, and A05.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpAnd of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:653</code>). Takes left conjunct <code>\240\157\155\130 : Fm</code> and right conjunct <code>\240\157\155\131 : Fm</code>.</p>",
   "(\240\157\155\130 \226\136\167 \240\157\155\131) \226\134\146 \240\157\155\130",
   [("../manual.html#label-a03", "Axiom 1.03: A03 (#label-a03)"), ("../manual.html#label-a04", "Axiom 1.04: A04 (#label-a04)"), ("../manual.html#label-a05", "Axiom 1.05: A05 (#label-a05)")]),

  ("or-conn.html", "\226\136\168", "\\lor", "Logical Disjunction Connective (\226\136\168, AST Constructor: TpOr)", "Logical Connective (Binary Truth-Functional Symbol)", "Fm \195\151 Fm \226\134\146 Fm   |   Bool \195\151 Bool \226\134\146 Bool",
   "Binary inclusive logical disjunction connective <code>\240\157\155\130 \226\136\168 \240\157\155\131</code>, governed by axioms A06, A07, and A08.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpOr of ('Truth_EXP * 'Truth_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:654</code>). Takes left disjunct <code>\240\157\155\130 : Fm</code> and right disjunct <code>\240\157\155\131 : Fm</code>.</p>",
   "\240\157\155\130 \226\134\146 (\240\157\155\130 \226\136\168 \240\157\155\131)",
   [("../manual.html#label-a06", "Axiom 1.06: A06 (#label-a06)"), ("../manual.html#label-a07", "Axiom 1.07: A07 (#label-a07)"), ("../manual.html#label-a08", "Axiom 1.08: A08 (#label-a08)")]),

  ("neg-conn.html", "\194\172", "\\neg", "Logical Negation Connective (\194\172, AST Constructor: TpNeg)", "Logical Connective (Unary Truth-Functional Symbol)", "Fm \226\134\146 Fm   |   Bool \226\134\146 Bool",
   "Unary logical negation connective <code>\194\172\240\157\155\130</code>, governed by axioms A09, A10, and Law of Excluded Middle A12.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpNeg of 'Truth_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:650</code>). Takes one formula argument <code>\240\157\155\130 : Fm</code>.</p>",
   "\240\157\155\130 \226\136\168 (\194\172\240\157\155\130)",
   [("../manual.html#label-a09", "Axiom 1.09: A09 (#label-a09)"), ("../manual.html#label-a10", "Axiom 1.10: A10 (#label-a10)"), ("../manual.html#label-a12", "Axiom 1.12: A12 (#label-a12)")]),

  ("top-const.html", "\226\138\164  /  true", "\\top", "Verum / Truth Constant (\226\138\164, AST Constructor: TpTop)", "Logical Constant (0-ary Truth Symbol)", "Fm   |   Bool",
   "0-ary logical truth constant <code>\226\138\164</code> (Verum), postulated directly by Axiom A13 (<code>1.13: \226\138\164</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP TpTop</code> in <code>Truth_p</code> (<code>typetheory.ML:649</code>). 0-ary constructor taking no arguments. Postulated as a theorem by Axiom A13.</p>",
   "\226\138\164",
   [("../manual.html#label-a13", "Axiom 1.13: A13 (#label-a13)"), ("bot-const.html", "Falsum Constant \226\138\165 (TpBot)"), ("prop-bool.html", "Boolean Type Bool")]),

  ("bot-const.html", "\226\138\165  /  false", "\\bot", "Falsum / Absurdity Constant (\226\138\165, AST Constructor: TpBot)", "Logical Constant (0-ary Truth Symbol)", "Fm   |   Bool",
   "0-ary logical absurdity constant <code>\226\138\165</code> (Falsum), governed by Ex Falso Quodlibet A11 (<code>\226\138\165 \226\134\146 \240\157\155\130</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP TpBot</code> in <code>Truth_p</code> (<code>typetheory.ML:648</code>). 0-ary constructor taking no arguments.</p>",
   "\226\138\165 \226\134\146 \240\157\155\130",
   [("../manual.html#label-a11", "Axiom 1.11: A11 (#label-a11)"), ("top-const.html", "Verum Constant \226\138\164 (TpTop)"), ("neg-conn.html", "Negation \194\172 (TpNeg)")]),

  ("forall-binder.html", "\226\136\128", "\\forall", "Universal Quantifier Binder (\226\136\128, AST Constructor: TpFora)", "Binder (Universal Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Primitive universal quantifier binder <code>\226\136\128(x:A), \240\157\155\151</code> (and bounded macro <code>\226\136\128(x\226\136\136Y), \240\157\155\151 \226\137\161 \226\136\128(x:Class), ((x\226\136\136Y)\226\134\146\240\157\155\151)</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFora of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:655</code>). <strong>Classification:</strong> Binder. Takes domain conglomerate type <code>A : UCol</code> (default <code>Class</code>) and bound formula abstraction <code>(x, \240\157\155\151)</code>.</p>",
   "(\226\136\128(x:X)\240\157\155\151) \226\134\146 (let x = t in \240\157\155\151)",
   [("../manual.html#label-forall-instantiation", "Axiom 2.02: Forall Instantiation (#label-forall-instantiation)"), ("../manual.html#label-forall-abstraction", "Rule 2.04: Forall Abstraction (#label-forall-abstraction)")]),

  ("exists-binder.html", "\226\136\131", "\\exists", "Existential Quantifier Binder (\226\136\131, AST Constructor: TpExis)", "Binder (Existential Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Primitive existential quantifier binder <code>\226\136\131(x:A), \240\157\155\151</code> (and bounded macro <code>\226\136\131(x\226\136\136Y), \240\157\155\151 \226\137\161 \226\136\131(x:Class), ((x\226\136\136Y)\226\136\167\240\157\155\151)</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpExis of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:656</code>). <strong>Classification:</strong> Binder. Governed by Non-emptiness of Class (2.01), Exists Introduction (2.03), and Exists Elimination/Abstraction (2.05).</p>",
   "(let x = t in \240\157\155\151) \226\134\146 (\226\136\131(x:X)\240\157\155\151)",
   [("../manual.html#label-non-emptiness-of-a-type", "Axiom 2.01: Non-emptiness (#label-non-emptiness-of-a-type)"), ("../manual.html#label-exists-instantiation", "Axiom 2.03: Exists Instantiation (#label-exists-instantiation)"), ("../manual.html#label-exists-abstraction", "Rule 2.05: Exists Abstraction (#label-exists-abstraction)")]),

  ("uniq-binder.html", "!", "!", "At-Most-One Uniqueness Binder (!, AST Constructor: TpUniq)", "Binder (Uniqueness Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Defined uniqueness binder <code>!(v:A), \240\157\155\151</code> asserting that at most one element of type <code>A</code> satisfies <code>\240\157\155\151</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpUniq of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:657</code>). <strong>Classification:</strong> Binder. Defined by Entry 4.04.</p>",
   "(!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 \226\136\128(v\226\130\129:A)\226\136\128(v\226\130\130:A)((\240\157\155\151[v\226\130\129/v] \226\136\167 \240\157\155\151[v\226\130\130/v]) \226\134\146 (v\226\130\129 = v\226\130\130))",
   [("../manual.html#label-definition-of-uniqueness-quantifier", "Axiom 4.04: Definition of uniqueness quantifier (#label-definition-of-uniqueness-quantifier)"), ("exists-uniq-binder.html", "Unique Existence \226\136\131! (TpExisUniq)")]),

  ("exists-uniq-binder.html", "\226\136\131!", "\\exists!", "Unique Existence Binder (\226\136\131!, AST Constructor: TpExisUniq)", "Binder (Unique Existence Quantifier)", "(Variable : Type) \195\151 Fm \226\134\146 Fm",
   "Defined unique-existence quantifier binder <code>\226\136\131!(v:A), \240\157\155\151</code> combining existence (<code>\226\136\131</code>) and uniqueness (<code>!</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpExisUniq of (UCol * 'Truth_AFUNEX))</code> in <code>Truth_p</code> (<code>typetheory.ML:658</code>). <strong>Classification:</strong> Binder. Defined by Entry 4.05.</p>",
   "(\226\136\131!(v:A)\226\159\166\240\157\155\151\226\159\167) \226\159\183 ((\226\136\131(v:A)\226\159\166\240\157\155\151\226\159\167) \226\136\167 (!(v:A)\226\159\166\240\157\155\151\226\159\167))",
   [("../manual.html#label-definition-of-unique-existence-quantifier", "Axiom 4.05: Definition of unique existence quantifier (#label-definition-of-unique-existence-quantifier)"), ("uniq-binder.html", "Uniqueness Binder ! (TpUniq)")]),

  ("iota-binder.html", "\206\185", "\\iota", "Definite Description Binder (\206\185, AST Constructor: CpIota)", "Binder (Definite Description Operator)", "(Variable : Class) \195\151 Fm \226\134\146 Class",
   "Definite description binder <code>\206\185(x:Class), \240\157\155\151(x)</code> denoting the unique class satisfying <code>\240\157\155\151</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpIota of 'Class_Truth_FUNEX)</code> in <code>Class_p</code> (<code>typetheory.ML:573</code>). <strong>Classification:</strong> Binder.</p>",
   "(\226\136\131!(x:Class)\240\157\155\151(x)) \226\134\146 \240\157\155\151(\206\185(x:Class)\240\157\155\151(x))",
   [("exists-uniq-binder.html", "Unique Existence \226\136\131! (TpExisUniq)"), ("eps-binder.html", "Hilbert Choice \207\132 / \206\181 (CpEps)")]),

  ("eps-binder.html", "\207\132  /  \206\181", "\\tau \\;/\\; \\varepsilon", "Hilbert Indefinite Choice Binder (\207\132 / \206\181, AST Constructor: CpEps)", "Binder (Indefinite Choice / Bourbaki Tau Operator)", "(Variable : Class) \195\151 Fm \226\134\146 Class",
   "Hilbert/Bourbaki indefinite choice binder <code>\207\132(x:Class), \240\157\155\151(x)</code> selecting a canonical witness when one exists.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpEps of 'Class_Truth_FUNEX)</code> in <code>Class_p</code> (<code>typetheory.ML:572</code>). <strong>Classification:</strong> Binder.</p>",
   "(\226\136\131(x:Class)\240\157\155\151(x)) \226\134\146 \240\157\155\151(\207\132(x:Class)\240\157\155\151(x))",
   [("../manual.html#label-global-choice", "Axiom 3.65: Global choice (#label-global-choice)"), ("iota-binder.html", "Definite Description \206\185 (CpIota)")]),

  ("lambda-binder.html", "\206\187", "\\lambda", "Function &amp; Family Abstraction Binder (\206\187, AST Constructor: EFun / Class Lambda)", "Binder (Function / Family Abstraction)", "(Variable : A) \195\151 B(x) \226\134\146 (\206\160(x:A), B(x))",
   "Variable-binding abstraction operator <code>\206\187(x:A). t(x)</code> constructing a class-family (3.36) or dependent function in <code>\206\160(x:A), B(x)</code> (3.38).",
   "<p><strong>SML AST Constructor:</strong> <code>EFun of (UCol * 'a LBound_id)</code> and class-family comprehension <code>{(x,s) | s sss t}</code> (Entry 3.36). <strong>Classification:</strong> Binder.</p>",
   "(\206\187(x:Class). t(x))(a) = t(a)",
   [("../manual.html#label-value-of-a-lambda-function", "Theorem 3.36: Value of a lambda-function (#label-value-of-a-lambda-function)"), ("../manual.html#label-dependent-product", "Axiom 3.38: Dependent product (#label-dependent-product)")]),

  ("sigma-binder.html", "\206\163", "\\Sigma", "Dependent Sum Type Binder (\206\163, Entry 3.37)", "Binder / Type Constructor (Dependent Sum)", "(F : Family) \226\134\146 Class   |   (x : A) \195\151 B(x) \226\134\146 Type",
   "Dependent sum / disjoint union constructor <code>\206\163(B)</code> consisting of all Dunaev pairs <code>(x, y)</code> with <code>x \226\136\136 Dom(B)</code> and <code>y \226\136\136 B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Defined class/type binder in Entry 3.37 (<code>Sigma_def_entry</code>). <strong>Classification:</strong> Binder / Dependent Type Constructor.</p>",
   "((x,y) \226\136\136 \206\163(B)) \226\159\183 ((x \226\136\136 Dom(B)) \226\136\167 (y \226\136\136 B(x)))",
   [("../manual.html#label-dependent-sum", "Definition 3.37: Dependent sum (#label-dependent-sum)"), ("pi-binder.html", "Dependent Product \206\160 (Entry 3.38)")]),

  ("pi-binder.html", "\206\160", "\\Pi", "Dependent Product Type Binder (\206\160, Entry 3.38)", "Binder / Type Constructor (Dependent Product)", "(F : Family) \226\134\146 Class   |   (x : A) \195\151 B(x) \226\134\146 Type",
   "Dependent product constructor <code>\206\160(B)</code> consisting of all families <code>f</code> with <code>Dom(f) = Dom(B)</code> and <code>\226\136\128(x\226\136\136Dom(B))(f(x) \226\136\136 B(x))</code>.",
   "<p><strong>SML AST Constructor:</strong> Defined class/type binder in Entry 3.38 (<code>Pi_def_entry</code>). <strong>Classification:</strong> Binder / Dependent Type Constructor.</p>",
   "(f \226\136\136 \206\160(B)) \226\159\183 ((f is a family) \226\136\167 (Dom(f)=Dom(B)) \226\136\167 \226\136\128(x\226\136\136Dom(B))(f(x)\226\136\136B(x)))",
   [("../manual.html#label-dependent-product", "Definition 3.38: Dependent product (#label-dependent-product)"), ("sigma-binder.html", "Dependent Sum \206\163 (Entry 3.37)")]),

  ("in-pred.html", "\226\136\136", "\\in", "Primitive Class Membership Predicate (\226\136\136, AST Constructor: TpIn)", "Predicate Symbol (Binary Primitive Relation)", "Class \195\151 Class \226\134\146 Bool   |   Class.Expression \195\151 Class.Expression \226\134\146 Fm",
   "Undefinable primitive binary membership predicate <code>x \226\136\136 Y</code> asserting that class <code>x</code> is an element of class <code>Y</code> (which implies <code>x set</code> by Entry 3.02). Never used for typing (use <code>:</code>).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpIn of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:659</code>). Takes two class term arguments <code>(x : Class, Y : Class)</code>.</p>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [("../manual.html#label-class-comprehension", "Rule 3.01: Class comprehension (#label-class-comprehension)"), ("../manual.html#label-definition-of-a-set", "Definition 3.02: Definition of a set (#label-definition-of-a-set)"), ("../manual.html#label-extensionality", "Axiom 3.09: Extensionality (#label-extensionality)")]),

  ("eq-pred.html", "=", "=", "Class &amp; Term Equality Predicate (=, AST Constructor: TpEq)", "Predicate Symbol (Binary Identity Relation)", "Class \195\151 Class \226\134\146 Bool   |   A \195\151 A \226\134\146 Bool",
   "Binary identity predicate <code>X = Y</code> on classes and typed terms, governed by Left/Right \226\136\136-Soundness (3.07\226\128\1473.08), Extensionality (3.09), and Intensionality (3.10).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpEq of (UCol * 'a * 'a))</code> in <code>Truth_p</code> (<code>typetheory.ML:660</code>). Takes conglomerate type <code>A : UCol</code> and two operands <code>(X : A, Y : A)</code>.</p>",
   "(\226\136\128(z:Class)((z \226\136\136 X) \226\159\183 (z \226\136\136 Y))) \226\134\146 (X = Y)",
   [("../manual.html#label-left-soundness-of", "Axiom 3.07: Left soundness (#label-left-soundness-of)"), ("../manual.html#label-right-soundness-of", "Axiom 3.08: Right soundness (#label-right-soundness-of)"), ("../manual.html#label-extensionality", "Axiom 3.09: Extensionality (#label-extensionality)"), ("../manual.html#label-intensionality", "Rule 3.10: Intensionality (#label-intensionality)")]),

  ("sub-pred.html", "\226\138\134", "\\subseteq", "Subclass Inclusion Predicate (\226\138\134, AST Constructor: TpSub)", "Predicate Symbol (Binary Class Relation)", "Class \195\151 Class \226\134\146 Bool",
   "Binary subclass inclusion predicate <code>X \226\138\134 Y</code> defined by <code>\226\136\128(z:Class)((z\226\136\136X) \226\134\146 (z\226\136\136Y))</code> (Entry 3.06).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSub of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:679</code>). Takes two class arguments <code>(X : Class, Y : Class)</code>.</p>",
   "\226\136\128(X:Class)\226\136\128(Y:Class)((X \226\138\134 Y) \226\159\183 (\226\136\128(z:Class)((z \226\136\136 X) \226\134\146 (z \226\136\136 Y))))",
   [("../manual.html#label-definition-of-subset", "Definition 3.06: Definition of subset (#label-definition-of-subset)"), ("in-pred.html", "Membership \226\136\136 (TpIn)")]),

  ("set-pred.html", "set  /  Set", "\\mathrm{set}", "Sethood Predicate (set, AST Constructor: TpSet)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary sethood predicate <code>X set</code> asserting that class <code>X</code> is an element of some class <code>Y</code> (Entry 3.02). Variables always keep default type <code>Class</code>; sethood is always a predicate on <code>Class</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSet of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:661</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)((X set) \226\159\183 (\226\136\131(Y:Class)(X \226\136\136 Y)))",
   [("../manual.html#label-definition-of-a-set", "Definition 3.02: Definition of a set (#label-definition-of-a-set)"), ("proper-pred.html", "Proper Class Predicate proper (TpProper)")]),

  ("proper-pred.html", "proper", "\\mathrm{proper}", "Proper Class Predicate (proper, AST Constructor: TpProper)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>K proper</code> asserting that class <code>K</code> is not a set: <code>\194\172(K set)</code> (Entry 3.03).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpProper of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:662</code>). Takes one class argument <code>K : Class</code>.</p>",
   "\226\136\128(K:Class)((K proper) \226\159\183 (\194\172(K set)))",
   [("../manual.html#label-definition-of-a-proper-class", "Definition 3.03: Definition of a proper class (#label-definition-of-a-proper-class)"), ("set-pred.html", "Sethood Predicate set (TpSet)")]),

  ("emptyset-const.html", "\226\136\133  /  0", "\\emptyset", "Empty Set / Zero Ordinal Constant (\226\136\133, AST Constructor: CpEmptySet)", "Functional Symbol (0-ary Class Constant)", "Class",
   "0-ary class constant <code>\226\136\133 = {x | \226\138\165}</code> denoting the unique empty class/set (Entry 3.04) and the ordinal <code>0</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpEmptySet</code> in <code>Class_p</code> (<code>typetheory.ML:555</code>). 0-ary constant taking no arguments.</p>",
   "\226\136\133 = {x | \226\138\165}",
   [("../manual.html#label-definition-of-the-empty-set", "Definition 3.04: Definition of the empty set (#label-definition-of-the-empty-set)"), ("../manual.html#label-axiom-of-empty-set", "Axiom 3.11: Axiom of empty set (#label-axiom-of-empty-set)")]),

  ("universal-class-const.html", "\240\157\146\177  /  V", "\\mathcal{V}", "Universal Class of All Sets (\240\157\146\177, AST Constructor: CpSets)", "Functional Symbol (0-ary Class Constant)", "Class",
   "0-ary class constant <code>\240\157\146\177 = {x | \226\138\164}</code> denoting the proper class of all sets (Entry 3.05).",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpSets</code> in <code>Class_p</code> (<code>typetheory.ML:556</code>). 0-ary constant taking no arguments.</p>",
   "\240\157\146\177 = {x | \226\138\164}",
   [("../manual.html#label-definition-of-the-class-of-all-sets", "Definition 3.05: Definition of the class of all sets (#label-definition-of-the-class-of-all-sets)"), ("class-comprehension.html", "Class Comprehension {x|\240\157\155\151} (CpKappa)")]),

  ("power-op.html", "\240\157\146\171", "\\mathcal{P}", "Powerclass / Powerset Functional Symbol (\240\157\146\171, AST Constructor: CpPower)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary functional symbol <code>\240\157\146\171(X) = {y | y \226\138\134 X}</code> mapping any class <code>X</code> to the class of all its subsets (Entry 3.12\226\128\1473.13).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpPower of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:559</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\240\157\146\171(X) = {y | y \226\138\134 X})",
   [("../manual.html#label-axiom-of-power-set", "Axiom 3.12: Axiom of power set (#label-axiom-of-power-set)"), ("../manual.html#label-definition-of-the-exponent-of-a-class", "Definition 3.13: Exponent of a class (#label-definition-of-the-exponent-of-a-class)")]),

  ("trans-pred.html", "Tr", "\\mathrm{Tr}", "Transitive Class Predicate (Tr, AST Constructor: TpTrans)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Tr(X)</code> asserting that every element of <code>X</code> is a subclass of <code>X</code> (Entry 3.14).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpTrans of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:664</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(Tr(X) \226\159\183 (\226\136\128(y:Class)((y \226\136\136 X) \226\134\146 (y \226\138\134 X))))",
   [("../manual.html#label-definition-of-transitive-class", "Definition 3.14: Transitive class (#label-definition-of-transitive-class)"), ("ord-pred.html", "Ordinal Predicate Ord (TpOrd)")]),

  ("ord-pred.html", "Ord", "\\mathrm{Ord}", "Ordinal Class Predicate (Ord, AST Constructor: TpOrd)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Ord(X)</code> asserting that <code>X</code> is transitive and all its elements are transitive (Entry 3.15).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpOrd of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:670</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(Ord(X) \226\159\183 (Tr(X) \226\136\167 (\226\136\128(y:Class)((y \226\136\136 X) \226\134\146 Tr(y)))))",
   [("../manual.html#label-definition-of-ordinal", "Definition 3.15: Definition of ordinal (#label-definition-of-ordinal)"), ("on-const.html", "Ordinal Class On (CpOn)")]),

  ("on-const.html", "On", "\\mathrm{On}", "Class of All Ordinals Constant (On, AST Constructor: CpOn)", "Functional Symbol (0-ary Class Constant)", "Class",
   "0-ary class constant <code>On = {x | Ord(x)}</code> denoting the proper class of all ordinal sets (Entry 3.16).",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpOn</code> in <code>Class_p</code> (<code>typetheory.ML:557</code>). 0-ary constant taking no arguments.</p>",
   "On = {x | Ord(x)}",
   [("../manual.html#label-definition-of-on", "Definition 3.16: Definition of On (#label-definition-of-on)"), ("ord-pred.html", "Ordinal Predicate Ord (TpOrd)")]),

  ("bigunion-op.html", "\226\139\131", "\\bigcup", "Unary Class Union Functional Symbol (\226\139\131, AST Constructor: CpUnion)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary union functional symbol <code>\226\139\131X = {z | \226\136\131(y:Class)((z\226\136\136y) \226\136\167 (y\226\136\136X))}</code> (Entries 3.17\226\128\1473.18).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpUnion of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:570</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\226\139\131X = {z | \226\136\131(y:Class)((z \226\136\136 y) \226\136\167 (y \226\136\136 X))})",
   [("../manual.html#label-axiom-of-union", "Axiom 3.17: Axiom of union (#label-axiom-of-union)"), ("../manual.html#label-definition-of-union", "Definition 3.18: Definition of union (#label-definition-of-union)")]),

  ("biginter-op.html", "\226\139\130", "\\bigcap", "Unary Class Intersection Functional Symbol (\226\139\130, AST Constructor: CpInter)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary intersection functional symbol <code>\226\139\130X = {z | \226\136\128(y:Class)((y\226\136\136X) \226\134\146 (z\226\136\136y))}</code> (Entry 3.19).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpInter of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:569</code>). Takes one class argument <code>X : Class</code>.</p>",
   "\226\136\128(X:Class)(\226\139\130X = {z | \226\136\128(y:Class)((y \226\136\136 X) \226\134\146 (z \226\136\136 y))})",
   [("../manual.html#label-definition-of-intersection", "Definition 3.19: Definition of intersection (#label-definition-of-intersection)"), ("bigunion-op.html", "Unary Union \226\139\131 (CpUnion)")]),

  ("binunion-op.html", "\226\136\170", "\\cup", "Binary Class Union Functional Symbol (\226\136\170, AST Constructor: CpBinUnion)", "Functional Symbol (Binary Class Operator)", "Class \195\151 Class \226\134\146 Class",
   "Binary class union functional symbol <code>A \226\136\170 B = {x | (x\226\136\136A) \226\136\168 (x\226\136\136B)}</code> (Entry 3.52).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpBinUnion of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:568</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\170 B) = {x | (x \226\136\136 A) \226\136\168 (x \226\136\136 B)})",
   [("../manual.html#label-binary-union", "Definition 3.52: Binary union (#label-binary-union)"), ("bininter-op.html", "Binary Intersection \226\136\169 (CpBinInter)")]),

  ("bininter-op.html", "\226\136\169", "\\cap", "Binary Class Intersection Functional Symbol (\226\136\169, AST Constructor: CpBinInter)", "Functional Symbol (Binary Class Operator)", "Class \195\151 Class \226\134\146 Class",
   "Binary class intersection functional symbol <code>A \226\136\169 B = {x | (x\226\136\136A) \226\136\167 (x\226\136\136B)}</code> (Entry 3.53).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpBinInter of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:567</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "\226\136\128(A:Class)\226\136\128(B:Class)((A \226\136\169 B) = {x | (x \226\136\136 A) \226\136\167 (x \226\136\136 B)})",
   [("../manual.html#label-binary-intersection", "Definition 3.53: Binary intersection (#label-binary-intersection)"), ("binunion-op.html", "Binary Union \226\136\170 (CpBinUnion)")]),

  ("dom-op.html", "Dom", "\\mathrm{Dom}", "Domain Functional Symbol (Dom, AST Constructor: CpDom)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary functional symbol <code>Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}</code> returning the domain class of relation <code>F</code> (Entry 3.20).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpDom of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:560</code>). Takes one class argument <code>F : Class</code>.</p>",
   "Dom(F) = {x | \226\136\131(y:Class)((x,y) \226\136\136 F)}",
   [("../manual.html#label-definition-of-domain", "Definition 3.20: Definition of domain (#label-definition-of-domain)"), ("valof-op.html", "Value Operator valOf (CpValOf)")]),

  ("valof-op.html", "valOf  /  F(x)", "\\mathrm{valOf}(F, x)", "Class Relation Evaluation Functional Symbol (valOf, AST Constructor: CpValOf)", "Functional Symbol (Binary Class Operator)", "Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>F(x) = \226\139\131{y | (x,y) \226\136\136 F}</code> evaluating a class relation/family <code>F</code> at argument <code>x</code> (Entry 3.24).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpValOf of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:566</code>). Takes two class arguments <code>(F : Class, x : Class)</code>.</p>",
   "F(x) = \226\139\131{y | (x,y) \226\136\136 F}",
   [("../manual.html#label-value-of-a-function-at-a-point", "Definition 3.24: Value of a function at a point (#label-value-of-a-function-at-a-point)"), ("dom-op.html", "Domain Dom (CpDom)")]),

  ("image-op.html", "f[A]", "f[A]", "Relational Image Functional Symbol (f[A], AST Constructor: CpImage)", "Functional Symbol (Binary Class Operator)", "Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>f[A] = {y | \226\136\131(x\226\136\136A)(y = f(x))}</code> returning the image of class <code>A</code> under <code>f</code> (Entry 3.25).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpImage of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:563</code>). Takes two class arguments <code>(f : Class, A : Class)</code>.</p>",
   "f[A] = {y | \226\136\131(x \226\136\136 A)(y = f(x))}",
   [("../manual.html#label-image-of-a-class", "Definition 3.25: Image of a class (#label-image-of-a-class)"), ("valof-op.html", "Value Operator valOf (CpValOf)")]),

  ("singleton-op.html", "{a}", "\\{a\\}", "Singleton Class Functional Symbol ({a}, AST Constructor: CpSingleton)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary functional symbol <code>{a} = {x | (a set) \226\134\146 (x = a)}</code> (Entry 3.47). Clicking <code>{</code> or <code>}</code> in a 1-element brace expression <code>{a}</code> navigates to this page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpSingleton of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:561</code>). Takes one class argument <code>a : Class</code>.</p>",
   "{a} = {x | (a set) \226\134\146 (x = a)}",
   [("../manual.html#label-singleton", "Definition 3.47: Singleton (#label-singleton)"), ("singleton-pred.html", "Singleton Predicate singleton (TpSingleton)"), ("upair-op.html", "Unordered Pair {a,b} (CpUPair)")]),

  ("singleton-pred.html", "singleton", "\\mathrm{singleton}", "Singleton Class Predicate (singleton, AST Constructor: TpSingleton)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>X is a singleton \226\159\183 \226\136\131(a:Class)(X = {a})</code> (Entry 3.26).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSingleton of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:672</code>). Takes one class argument <code>X : Class</code>.</p>",
   "(X is a singleton) \226\159\183 \226\136\131(a:Class)(X = {a})",
   [("../manual.html#label-definition-of-a-singleton", "Definition 3.26: Definition of a singleton (#label-definition-of-a-singleton)"), ("singleton-op.html", "Singleton Operator {a} (CpSingleton)")]),

  ("upair-op.html", "{a, b}", "\\{a, b\\}", "Unordered Pair Functional Symbol ({a, b}, AST Constructor: CpUPair)", "Functional Symbol (Binary Class Operator)", "Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>{a, b} = {a} \226\136\170 {b}</code> (Entry 3.49). Clicking <code>{</code> or <code>}</code> in a 2-element pair expression <code>{a, b}</code> navigates to this page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpUPair of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:564</code>). Takes two class arguments <code>(a : Class, b : Class)</code>.</p>",
   "{a, b} = {a} \226\136\170 {b}",
   [("../manual.html#label-unordered-pair", "Definition 3.49: Unordered pair (#label-unordered-pair)"), ("../manual.html#label-axiom-of-pairing", "Axiom 3.48: Axiom of pairing (#label-axiom-of-pairing)")]),

  ("opair-op.html", "(a, b)", "(a, b)", "Ordered Class-Pair Functional Symbol ((a, b), AST Constructor: CpOPair)", "Functional Symbol (Binary Class Operator)", "Class \195\151 Class \226\134\146 Class",
   "Binary Dunaev ordered class-pair functional symbol <code>(A, B) = mark(A, 1) \226\136\170 mark(B, 2)</code> supporting arbitrary proper classes (Entry 3.51).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpOPair of ('Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:565</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "(A, B) = mark(A, 1) \226\136\170 mark(B, 2)",
   [("../manual.html#label-ordered-pair-of-classes", "Definition 3.51: Ordered pair of classes (#label-ordered-pair-of-classes)"), ("mark-op.html", "List Tagging mark (Entry 3.50)"), ("pr1-op.html", "First Projection pr1 (Entry 3.76)")]),

  ("set-valued-pred.html", "set-valued", "\\text{set-valued}", "Set-Valued Relation Predicate (set-valued, AST Constructor: TpSetValued)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>(F is set-valued) \226\159\183 \226\136\128(x:Class)(F(x) set)</code> (Entry 3.27).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpSetValued of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:675</code>). Takes one class argument <code>F : Class</code>.</p>",
   "(F is set-valued) \226\159\183 \226\136\128(x:Class)(F(x) set)",
   [("../manual.html#label-set-valued-relation", "Definition 3.27: Set-valued relation (#label-set-valued-relation)"), ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("concentrated-pred.html", "concentrated", "\\mathrm{concentrated}", "Concentrated Set Values Predicate (concentrated, AST Constructor: TpConcentrated)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate asserting that for every <code>x \226\136\136 Dom(F)</code>, if <code>F(x)</code> is a set then the fiber <code>{y | (x,y)\226\136\136F}</code> is a singleton (Entry 3.28).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpConcentrated of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:673</code>). Takes one class argument <code>F : Class</code>.</p>",
   "(F has concentrated set values) \226\159\183 \226\136\128(x\226\136\136Dom(F))((F(x) set) \226\134\146 ({y|(x,y)\226\136\136F} is a singleton))",
   [("../manual.html#label-concentrated-set-values", "Definition 3.28: Concentrated set values (#label-concentrated-set-values)"), ("flat-pred.html", "Flat Proper Values flat (TpFlat)")]),

  ("flat-pred.html", "flat", "\\mathrm{flat}", "Flat Proper Values Predicate (flat, AST Constructor: TpFlat)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate asserting that proper-class fibers of <code>F</code> are stored directly via their elements (Entry 3.29).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFlat of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:672</code>). Takes one class argument <code>F : Class</code>.</p>",
   "(F has flat proper values) \226\159\183 \226\136\128(x\226\136\136Dom(F))((F(x) proper) \226\134\146 \226\136\128(y:Class)(((x,y)\226\136\136F) \226\159\183 (y\226\136\136F(x))))",
   [("../manual.html#label-flat-proper-values", "Definition 3.29: Flat proper values (#label-flat-proper-values)"), ("family-pred.html", "Family Predicate family (TpFamily)")]),

  ("family-pred.html", "family  /  Family", "\\mathrm{family}", "Set-and-Class-Valued Family Predicate (family, AST Constructor: TpFamily)", "Predicate Symbol (Unary Class Predicate / Conglomerate)", "Class \226\134\146 Bool",
   "Unary predicate <code>(F is a family) \226\159\183 ((F has concentrated set values) \226\136\167 (F has flat proper values))</code> (Entry 3.30).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFamily of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:674</code>). Takes one class argument <code>F : Class</code>.</p>",
   "(F is a family) \226\159\183 ((F has concentrated set values) \226\136\167 (F has flat proper values))",
   [("../manual.html#label-definition-of-a-family", "Definition 3.30: Definition of a family (#label-definition-of-a-family)"), ("class-func-pred.html", "Class-Function Predicate class-function (TpClassFunc)")]),

  ("class-func-pred.html", "class-function", "\\text{class-function}", "Class-Function Predicate (class-function, AST Constructor: TpClassFunc)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>(F is a class-function) \226\159\183 ((F is a family) \226\136\167 (F is set-valued))</code> (Entry 3.31).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpClassFunc of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:676</code>). Takes one class argument <code>F : Class</code>.</p>",
   "(F is a class-function) \226\159\183 ((F is a family) \226\136\167 (F is set-valued))",
   [("../manual.html#label-definition-of-a-class-function", "Definition 3.31: Definition of a class-function (#label-definition-of-a-class-function)"), ("func-pred.html", "Set-Sized Function Predicate function (TpFunc)")]),

  ("injective-pred.html", "injective", "\\mathrm{injective}", "Injective Class-Function Predicate (injective, AST Constructor: TpInjective)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate asserting that <code>f</code> is a class-function that is one-to-one on <code>Dom(f)</code> (Entry 3.32).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpInjective of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:677</code>). Takes one class argument <code>f : Class</code>.</p>",
   "(f is injective) \226\159\183 ((f is a class-function) \226\136\167 \226\136\128(x\226\136\136Dom(f))\226\136\128(y\226\136\136Dom(f))((f(x)=f(y))\226\134\146(x=y)))",
   [("../manual.html#label-injective-class-function", "Definition 3.32: Injective class-function (#label-injective-class-function)"), ("card-leq-pred.html", "Cardinality Order \226\170\175 (TpLessEq)")]),

  ("func-pred.html", "function  /  Func", "\\mathrm{function}", "Set-Sized Function Predicate (function, AST Constructor: TpFunc)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>(f is a function) \226\159\183 ((f is a class-function) \226\136\167 (f set))</code> (Entry 3.33).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpFunc of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:678</code>). Takes one class argument <code>f : Class</code>.</p>",
   "(f is a function) \226\159\183 ((f is a class-function) \226\136\167 (f set))",
   [("../manual.html#label-definition-of-a-function", "Definition 3.33: Definition of a function (#label-definition-of-a-function)"), ("class-func-pred.html", "Class-Function class-function (TpClassFunc)")]),

  ("semi-singleton-pred.html", "semi-singleton", "\\text{semi-singleton}", "Semi-Singleton Class Predicate (semi-singleton, Entry 3.34)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate asserting that class <code>X</code> has at most one element: <code>\226\136\128(u\226\136\136X)\226\136\128(v\226\136\136X)(u=v)</code> (Entry 3.34).",
   "<p><strong>SML AST Constructor:</strong> Defined unary class predicate in Entry 3.34 (<code>SemiSingleton_def_entry</code>). Takes one class argument <code>X : Class</code>.</p>",
   "(X is a semi-singleton) \226\159\183 \226\136\128(u\226\136\136X)\226\136\128(v\226\136\136X)(u=v)",
   [("../manual.html#label-semi-singleton", "Definition 3.34: Semi-singleton (#label-semi-singleton)"), ("sss-pred.html", "Semi-Singleton Subclass sss (Entry 3.35)")]),

  ("sss-pred.html", "sss", "\\mathrm{sss}", "Semi-Singleton Subclass Relation (sss, Entry 3.35)", "Predicate Symbol (Binary Class Relation)", "Class \195\151 Class \226\134\146 Bool",
   "Binary relation <code>s sss t</code> used to uniformly encode both set-valued and proper-class-valued fibers in lambda families (Entries 3.35\226\128\1473.36).",
   "<p><strong>SML AST Constructor:</strong> Defined binary class predicate in Entry 3.35 (<code>Sss_def_entry</code>). Takes two class arguments <code>(s : Class, t : Class)</code>.</p>",
   "(s sss t) \226\159\183 (((t set) \226\136\167 (s={t})) \226\136\168 ((t proper) \226\136\167 (s\226\138\134t) \226\136\167 (s is a semi-singleton)))",
   [("../manual.html#label-semi-singleton-subclass", "Definition 3.35: Semi-singleton subclass (#label-semi-singleton-subclass)"), ("../manual.html#label-value-of-a-lambda-function", "Theorem 3.36: Value of a lambda-function (#label-value-of-a-lambda-function)")]),

  ("card-leq-pred.html", "\226\170\175", "\\preceq", "Cardinality Injection Order Predicate (\226\170\175, AST Constructor: TpLessEq)", "Predicate Symbol (Binary Class Relation)", "Class \195\151 Class \226\134\146 Bool",
   "Binary cardinality preorder <code>A \226\170\175 B</code> asserting existence of an injective class-function from <code>A</code> into <code>B</code> (Entry 3.39).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpLessEq of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:681</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "(A \226\170\175 B) \226\159\183 \226\136\131(f:Class)((f is injective) \226\136\167 (A\226\138\134Dom(f)) \226\136\167 (f[A]\226\138\134B))",
   [("../manual.html#label-cardinality-comparison", "Definition 3.39: Cardinality comparison (#label-cardinality-comparison)"), ("card-lt-pred.html", "Strict Cardinality Order \226\137\186 (TpLess)"), ("card-op.html", "Cardinality Operator |C| (CpCard)")]),

  ("card-lt-pred.html", "\226\137\186", "\\prec", "Strict Cardinality Order Predicate (\226\137\186, AST Constructor: TpLess)", "Predicate Symbol (Binary Class Relation)", "Class \195\151 Class \226\134\146 Bool",
   "Binary strict cardinality relation <code>(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)</code> (Entry 3.41).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpLess of ('Class_EXP * 'Class_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:680</code>). Takes two class arguments <code>(A : Class, B : Class)</code>.</p>",
   "(A \226\137\186 B) \226\159\183 \194\172(B \226\170\175 A)",
   [("../manual.html#label-strict-cardinality-comparison", "Definition 3.41: Strict cardinality comparison (#label-strict-cardinality-comparison)"), ("card-leq-pred.html", "Cardinality Order \226\170\175 (TpLessEq)")]),

  ("card-op.html", "|C|", "|C|", "Cardinality Functional Symbol (|C|, AST Constructor: CpCard)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary functional symbol <code>|C| = \226\139\130{w | (w\226\136\136On) \226\136\167 (C \226\170\175 w)}</code> mapping a class <code>C</code> to its initial ordinal cardinal (Entry 3.40).",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpCard of 'Class_EXP)</code> in <code>Class_p</code> (<code>typetheory.ML:571</code>). Takes one class argument <code>C : Class</code>. Vertical bars <code>|C|</code> outside comprehension braces resolve to this functional symbol.</p>",
   "|C| = \226\139\130{w | (w \226\136\136 On) \226\136\167 (C \226\170\175 w)}",
   [("../manual.html#label-cardinality-of-a-class", "Definition 3.40: Cardinality of a class (#label-cardinality-of-a-class)"), ("card-pred.html", "Cardinal Predicate Card (TpCard)")]),

  ("card-pred.html", "Card", "\\mathrm{Card}", "Cardinal Class Predicate (Card, AST Constructor: TpCard)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)</code> asserting that <code>K</code> is the cardinality of some class (Entry 3.63).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpCard of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:671</code>). Takes one class argument <code>K : Class</code>.</p>",
   "Card(K) \226\159\183 \226\136\131(C:Class)(|C| = K)",
   [("../manual.html#label-definition-of-a-cardinal", "Definition 3.63: Definition of a cardinal (#label-definition-of-a-cardinal)"), ("card-op.html", "Cardinality Operator |C| (CpCard)")]),

  ("hereditary-pred.html", "Hereditary", "\\mathrm{Hereditary}", "Hereditary Class Predicate (Hereditary, AST Constructor: TpHereditary)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)</code> asserting closure under subsets (Entry 3.43).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpHereditary of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:665</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Hereditary(U) \226\159\183 \226\136\128(x\226\136\136U)((\240\157\146\171(x) \226\136\169 \240\157\146\177) \226\138\134 U)",
   [("../manual.html#label-hereditary-class", "Definition 3.43: Hereditary class (#label-hereditary-class)"), ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("powerful-pred.html", "Powerful", "\\mathrm{Powerful}", "Power-Closed Class Predicate (Powerful, AST Constructor: TpPowerful)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)</code> asserting closure under power sets (Entry 3.44).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpPowerful of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:666</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Powerful(U) \226\159\183 \226\136\128(x\226\136\136U)(\240\157\146\171(x) \226\136\136 U)",
   [("../manual.html#label-powerful-class", "Definition 3.44: Powerful class (#label-powerful-class)"), ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("pairful-pred.html", "Pairful", "\\mathrm{Pairful}", "Pair-Closed Class Predicate (Pairful, AST Constructor: TpPairful)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)</code> asserting closure under unordered pairs (Entry 3.45).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpPairful of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:667</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Pairful(U) \226\159\183 \226\136\128(x\226\136\136U)\226\136\128(y\226\136\136U)({x,y} \226\136\136 U)",
   [("../manual.html#label-pairful-class", "Definition 3.45: Pairful class (#label-pairful-class)"), ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("tight-pred.html", "Tight", "\\mathrm{Tight}", "Replacement-Closed Class Predicate (Tight, AST Constructor: TpTight)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Tight(U)</code> asserting closure of <code>U</code> under images of class-functions (Entry 3.46).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpTight of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:668</code>). Takes one class argument <code>U : Class</code>.</p>",
   "Tight(U) \226\159\183 \226\136\128(f:Class)((f is a class-function) \226\134\146 \226\136\128(x\226\136\136U)((x\226\138\134Dom(f)) \226\134\146 (f[x]\226\136\136U)))",
   [("../manual.html#label-tight-class", "Definition 3.46: Tight class (#label-tight-class)"), ("universe-pred.html", "Universe Predicate universe (TpUniverse)")]),

  ("universe-pred.html", "universe", "\\mathrm{universe}", "Grothendieck-Tarski Universe Predicate (universe, AST Constructor: TpUniverse)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>(U is a universe) \226\159\183 (Tr(U) \226\136\167 Hereditary(U) \226\136\167 Powerful(U) \226\136\167 Pairful(U) \226\136\167 Tight(U))</code> (Entries 3.67\226\128\1473.68).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpUniverse of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:663</code>). Takes one class argument <code>U : Class</code>.</p>",
   "(U is a universe) \226\159\183 (Tr(U) \226\136\167 Hereditary(U) \226\136\167 Powerful(U) \226\136\167 Pairful(U) \226\136\167 Tight(U))",
   [("../manual.html#label-definition-of-a-universe", "Definition 3.67: Definition of a universe (#label-definition-of-a-universe)"), ("../manual.html#label-axiom-of-universes", "Axiom 3.68: Axiom of universes (#label-axiom-of-universes)")]),

  ("mark-op.html", "mark", "\\mathrm{mark}", "Dunaev Class-List Tagging Functional Symbol (mark, Entry 3.50)", "Functional Symbol (Binary Class Operator)", "Class \195\151 Class \226\134\146 Class",
   "Binary functional symbol <code>mark(A, n) = ({{0, n}} \226\136\170 {({{{a}}, n}:Class) | a \226\136\136 A})</code> tagging elements of arbitrary class <code>A</code> with index <code>n</code> so proper classes can be paired (Entry 3.50).",
   "<p><strong>SML AST Constructor:</strong> Defined binary class operator in Entry 3.50 (<code>Mark_def_entry</code>). Takes two class arguments <code>(A : Class, n : Class)</code>.</p>",
   "mark(A, n) = ({{0, n}} \226\136\170 {({{{a}}, n}:Class) | a \226\136\136 A})",
   [("../manual.html#label-marking-a-class", "Definition 3.50: Marking a class (#label-marking-a-class)"), ("opair-op.html", "Ordered Pair (A,B) (CpOPair)"), ("pr1-op.html", "First Projection pr1 (Entry 3.76)")]),

  ("pr1-op.html", "pr1", "\\mathrm{pr}_1", "First Class-Pair Projection Functional Symbol (pr1, Entry 3.76)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary functional symbol <code>pr1(L) = {a | ({{{a}}, 1} \226\136\136 L)}</code> extracting the first component of a Dunaev class-pair (Entries 3.76, 3.78).",
   "<p><strong>SML AST Constructor:</strong> Defined unary class operator in Entry 3.76 (<code>Pr1_def_entry</code>). Takes one class argument <code>L : Class</code>.</p>",
   "pr1((A, B)) = A",
   [("../manual.html#label-first-projection-of-a-class-pair", "Definition 3.76: First projection (#label-first-projection-of-a-class-pair)"), ("../manual.html#label-first-projection-correctness", "Theorem 3.78: First projection correctness (#label-first-projection-correctness)"), ("pr2-op.html", "Second Projection pr2 (Entry 3.77)")]),

  ("pr2-op.html", "pr2", "\\mathrm{pr}_2", "Second Class-Pair Projection Functional Symbol (pr2, Entry 3.77)", "Functional Symbol (Unary Class Operator)", "Class \226\134\146 Class",
   "Unary functional symbol <code>pr2(L) = {b | ({{{b}}, 2} \226\136\136 L)}</code> extracting the second component of a Dunaev class-pair (Entries 3.77, 3.79).",
   "<p><strong>SML AST Constructor:</strong> Defined unary class operator in Entry 3.77 (<code>Pr2_def_entry</code>). Takes one class argument <code>L : Class</code>.</p>",
   "pr2((A, B)) = B",
   [("../manual.html#label-second-projection-of-a-class-pair", "Definition 3.77: Second projection (#label-second-projection-of-a-class-pair)"), ("../manual.html#label-second-projection-correctness", "Theorem 3.79: Second projection correctness (#label-second-projection-correctness)"), ("pr1-op.html", "First Projection pr1 (Entry 3.76)")]),

  ("ind-pred.html", "Ind", "\\mathrm{Ind}", "Successor-Inductive Class Predicate (Ind, AST Constructor: TpInd)", "Predicate Symbol (Unary Class Predicate)", "Class \226\134\146 Bool",
   "Unary predicate <code>Ind(X) \226\159\183 ((\226\136\133\226\136\136X) \226\136\167 \226\136\128(a:Class)((a\226\136\136X)\226\134\146((a\226\136\170{a})\226\136\136X)))</code> expressing the narrowest Peano successor-inductive property (Entry 3.54).",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpInd of 'Class_EXP)</code> in <code>Truth_p</code> (<code>typetheory.ML:669</code>). Takes one class argument <code>X : Class</code>.</p>",
   "Ind(X) \226\159\183 ((\226\136\133 \226\136\136 X) \226\136\167 \226\136\128(a:Class)((a \226\136\136 X) \226\134\146 ((a \226\136\170 {a}) \226\136\136 X)))",
   [("../manual.html#label-definition-of-inductive-class", "Definition 3.54: Definition of inductive class (#label-definition-of-inductive-class)"), ("omega-const.html", "Smallest Inductive Ordinal \207\137 (CpOmega)")]),

  ("omega-const.html", "\207\137  /  Nat", "\\omega", "Smallest Successor-Inductive Ordinal Constant (\207\137, AST Constructor: CpOmega)", "Functional Symbol (0-ary Class Constant)", "Class",
   "0-ary class constant <code>\207\137</code> defined as the intersection of all successor-inductive classes <code>Q</code> (Entry 3.55), making <code>\207\137</code> both the smallest successor-inductive ordinal and the <code>\226\138\134</code>-minimal successor-inductive class.",
   "<p><strong>SML AST Constructor:</strong> <code>HC CpOmega</code> in <code>Class_p</code> (<code>typetheory.ML:558</code>). 0-ary constant taking no arguments.</p>",
   "\226\136\128(x:Class)((x \226\136\136 \207\137) \226\159\183 \226\136\128(Q:Class)(Ind(Q) \226\134\146 (x \226\136\136 Q)))",
   [("../manual.html#label-definition-of-omega", "Definition 3.55: Definition of omega (#label-definition-of-omega)"), ("../manual.html#label-axiom-of-infinity", "Axiom 3.56: Axiom of infinity (#label-axiom-of-infinity)"), ("ind-pred.html", "Inductive Predicate Ind (TpInd)")]),

  ("class-if-then-else.html", "IF \240\157\155\153 THEN A ELSE B FI", "\\mathrm{IF}\\;\\psi\\;\\mathrm{THEN}\\;A\\;\\mathrm{ELSE}\\;B\\;\\mathrm{FI}", "Class Conditional Functional Symbol (IF..THEN..ELSE..FI, AST Constructor: CpIf)", "Functional Symbol (3-ary Mixfix Class Operator)", "Bool/Fm \195\151 Class \195\151 Class \226\134\146 Class",
   "3-ary mixfix class conditional <code>IF \240\157\155\153 THEN A ELSE B FI</code> defined by class comprehension (Entry 3.21). Clicking any of <code>IF</code>, <code>THEN</code>, <code>ELSE</code>, or <code>FI</code> navigates to this single symbol page.",
   "<p><strong>SML AST Constructor:</strong> <code>HC (CpIf of ('Truth_EXP * 'Class_EXP * 'Class_EXP))</code> in <code>Class_p</code> (<code>typetheory.ML:562</code>). Takes 3 arguments: condition <code>\240\157\155\153 : Fm/Bool</code>, true-branch <code>A : Class</code>, and false-branch <code>B : Class</code>.</p>",
   "\226\159\166IF \226\159\166\240\157\155\153\226\159\167 THEN A ELSE B FI\226\159\167 = {\226\166\131v\226\166\132 | (\226\159\166\240\157\155\153\226\159\167 \226\136\167 (\226\166\131v\226\166\132\226\136\136A)) \226\136\168 ((\194\172\226\159\166\240\157\155\153\226\159\167) \226\136\167 (\226\166\131v\226\166\132\226\136\136B))}",
   [("../manual.html#label-conditional-operator", "Definition 3.21: Conditional operator (#label-conditional-operator)"), ("simple-if.html", "Polymorphic Conditional simple_if (Entry 3.22)"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry 3.23)")]),

  ("simple-if.html", "simple_if", "\\mathrm{simple\\_if}", "Polymorphic Non-Dependent Conditional Functional Symbol (simple_if, AST Constructor: EIf)", "Functional Symbol (Polymorphic Conditional Operator)", "(T : Type) \195\151 Bool \195\151 T \195\151 T \226\134\146 T",
   "Polymorphic non-dependent conditional <code>simple_if(T\226\130\145, b, t\226\130\129, t\226\130\130)</code> returning <code>t\226\130\129</code> when <code>b = \226\138\164</code> and <code>t\226\130\130</code> when <code>b = \226\138\165</code> (Entry 3.22).",
   "<p><strong>SML AST Constructor:</strong> <code>EIf of (UCol * 'Truth_EXP * 'a * 'a)</code> in <code>typetheory.ML:806</code>. Takes target type <code>T\226\130\145 : Type</code>, boolean condition <code>b : Bool</code>, and branches <code>t\226\130\129, t\226\130\130 : T\226\130\145</code>.</p>",
   "(simple_if(T\226\130\145, \226\138\164, t\226\130\129, t\226\130\130) = t\226\130\129) \226\136\167 (simple_if(T\226\130\145, \226\138\165, t\226\130\129, t\226\130\130) = t\226\130\130)",
   [("../manual.html#label-simple-conditional", "Axiom 3.22: Simple conditional (#label-simple-conditional)"), ("conditionals-if-dep.html", "Dependent Conditional " ^ sIfDep ^ " (Entry 3.23)")]),

  ("let-binder.html", "let v = t in \226\159\166\240\157\155\151\226\159\167", "\\mathbf{let}\\;v = t\\;\\mathbf{in}\\;\\varphi", "Explicit Substitution / Let-Binding Operator (let..in, AST Constructor: ELet)", "Binder (Explicit Substitution Operator)", "(v : Variable) \195\151 (t : A) \195\151 B \226\134\146 B",
   "Explicit substitution binder <code>let v = t in \226\159\166\240\157\155\151\226\159\167</code> binding variable <code>v</code> to value <code>t</code> inside <code>\240\157\155\151</code> (Entry 4.01).",
   "<p><strong>SML AST Constructor:</strong> <code>ELet of (UCol * UCol * 'a * 'b LBound_id)</code> in <code>typetheory.ML:804</code>. <strong>Classification:</strong> Binder. Both <code>let</code> and <code>in</code> resolve to this explicit substitution binder.</p>",
   "\226\136\128(v:Variable)((\240\157\152\158, G \226\138\162 \226\128\185let \226\166\131v\226\166\132 = \226\159\166t\226\159\167 in \226\159\166\240\157\155\151\226\159\167\226\128\186) \226\159\183 (\240\157\152\158, G \226\138\162 \226\166\135\226\166\131v\226\166\132 \226\134\146 t\226\166\136\240\157\155\151))",
   [("../manual.html#label-explicit-substitution", "Axiom 4.01: Explicit substitution (#label-explicit-substitution)"), ("hygiene-ffi-fv.html", "Free-For-Instantiation Guard FFI")]),

  ("in-let-kw.html", "in  (let v = t in e)", "\\mathbf{in}", "Body Delimiter of Explicit Substitution Binder (let v = t in e, AST Constructor: ELet)", "Binder Delimiter (Part of Explicit Substitution ELet)", "(v : Variable) \195\151 (t : A) \195\151 B \226\134\146 B",
   "Keyword <code>in</code> separating the variable binding <code>v = t</code> from the body expression in <code>let v = t in e</code> (Entry 4.01). Note: set membership is always written with the Unicode symbol <code>\226\136\136</code> (<a href=\"in-pred.html\" class=\"sym-link\"><code>symbols/in-pred.html</code></a>).",
   "<p><strong>SML AST Constructor:</strong> Part of <code>ELet</code> in <code>typetheory.ML:804</code>. See <a href=\"let-binder.html\" class=\"sym-link\">Explicit Substitution Binder <code>let v = t in e</code></a>.</p>",
   "let v = t in \240\157\155\151",
   [("let-binder.html", "Explicit Substitution Binder let..in (ELet)"), ("../manual.html#label-explicit-substitution", "Axiom 4.01: Explicit substitution (#label-explicit-substitution)")]),

  ("fst-op.html", "fst", "\\mathrm{fst}", "Dependent Pair First Projection Functional Symbol (fst, Entry 3.37)", "Functional Symbol (Unary Projection Operator)", "\206\163(x:A), B(x) \226\134\146 A",
   "First projection functional symbol <code>fst(p)</code> for dependent pairs in <code>\206\163(x:A), B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Projection on dependent sum <code>\206\163</code> (Entry 3.37) and Dunaev class-pair <code>pr1</code> (Entry 3.76).</p>",
   "fst((a, b)) = a",
   [("sigma-binder.html", "Dependent Sum \206\163 (Entry 3.37)"), ("pr1-op.html", "Class-Pair First Projection pr1 (Entry 3.76)")]),

  ("snd-op.html", "snd", "\\mathrm{snd}", "Dependent Pair Second Projection Functional Symbol (snd, Entry 3.37)", "Functional Symbol (Unary Projection Operator)", "p : \206\163(x:A), B(x) \226\134\146 B(fst(p))",
   "Second projection functional symbol <code>snd(p)</code> for dependent pairs in <code>\206\163(x:A), B(x)</code>.",
   "<p><strong>SML AST Constructor:</strong> Projection on dependent sum <code>\206\163</code> (Entry 3.37) and Dunaev class-pair <code>pr2</code> (Entry 3.77).</p>",
   "snd((a, b)) = b",
   [("sigma-binder.html", "Dependent Sum \206\163 (Entry 3.37)"), ("pr2-op.html", "Class-Pair Second Projection pr2 (Entry 3.77)")]),

  ("turnstile-derivability.html", "\226\138\162", "\\vdash", "Formal Derivability Turnstile Predicate Symbol (\226\138\162, AST Constructor: TpHolds)", "Predicate Symbol (Ternary Metatheoretic Derivability Judgment)", "Theory \195\151 Ctx \195\151 Fm \226\134\146 Bool",
   "Ternary metatheoretic derivability predicate <code>(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)</code> asserting that syntactic formula <code>\240\157\155\151 : Fm</code> is formally derivable in object theory <code>\240\157\152\158 : Theory</code> from hypothesis context <code>\206\147 : Ctx</code>.",
   "<p><strong>SML AST Constructor:</strong> <code>HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))</code> in <code>Truth_p</code> (<code>typetheory.ML:682</code>). Takes 3 arguments: theory <code>\240\157\152\158 : Theory</code>, context <code>\206\147 : Ctx</code>, and formula <code>\240\157\155\151 : Fm</code>.</p>",
   "(\240\157\152\141, [] \226\138\162 \240\157\155\153) \226\134\146 \226\159\166\240\157\155\153\226\159\167",
   [("../manual.html#label-soundness-of", "Axiom 3.71: Soundness (#label-soundness-of)"), ("../manual.html#label-explicit-substitution", "Axiom 4.01: Explicit substitution (#label-explicit-substitution)"), ("../manual.html#label-generalisation", "Rule 4.02: Generalisation (#label-generalisation)"), ("../manual.html#label-conecessitation", "Rule 4.03: CoNecessitation (#label-conecessitation)")])
];

(* Kernel AST Constructor, Arguments, Binder Classification, and Defining Entry Title Matchers for Personal Symbol Pages *)
fun symbol_page_kernel_metadata slug =
  case slug of
      "class-comprehension.html" =>
        ("HC (CpKappa of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:554]",
         "1. Bound variable x : Variable (default type Class, never Set); 2. Formula matrix \240\157\155\151 : Fm (= Bool.Expression)",
         "YES \226\128\148 Variable-Binding Class-Forming Functional Symbol (Binder). All three tokens '{', '|', and '}' in { x | \240\157\155\151 } link to this single symbol page.",
         ["Class comprehension"])
    | "impl-conn.html" =>
        ("HP (TpImpl of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:651]",
         "1. Antecedent formula \240\157\155\130 : Fm; 2. Consequent formula \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Truth-Functional Symbol)",
         ["A01", "A02", "Modus Ponens"])
    | "iff-conn.html" =>
        ("HP (TpIff of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:652]",
         "1. Left formula \240\157\155\130 : Fm; 2. Right formula \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Logical Equivalence)",
         ["Extensionality", "Intensionality"])
    | "and-conn.html" =>
        ("HP (TpAnd of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:653]",
         "1. Left conjunct \240\157\155\130 : Fm; 2. Right conjunct \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Conjunction)",
         ["A03", "A04", "A05"])
    | "or-conn.html" =>
        ("HP (TpOr of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:654]",
         "1. Left disjunct \240\157\155\130 : Fm; 2. Right disjunct \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Disjunction)",
         ["A06", "A07", "A08"])
    | "neg-conn.html" =>
        ("HP (TpNeg of 'Truth_EXP)  [in datatype Truth_p, typetheory.ML:650]",
         "1. Negated formula \240\157\155\130 : Fm",
         "No \226\128\148 Unary Logical Connective (Negation)",
         ["A09", "A10", "A12"])
    | "top-const.html" =>
        ("HP TpTop  [in datatype Truth_p, typetheory.ML:649]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Logical Constant (Verum / Truth)",
         ["A13"])
    | "bot-const.html" =>
        ("HP TpBot  [in datatype Truth_p, typetheory.ML:648]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Logical Constant (Falsum / Absurdity)",
         ["A11"])
    | "forall-binder.html" =>
        ("HP (TpFora of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:655]",
         "1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Universal Quantifier Binder (and bounded macro \226\136\128(x\226\136\136Y),\240\157\155\151)",
         ["Forall instantiation", "Forall abstraction"])
    | "exists-binder.html" =>
        ("HP (TpExis of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:656]",
         "1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Existential Quantifier Binder (and bounded macro \226\136\131(x\226\136\136Y),\240\157\155\151)",
         ["Non-emptiness of a type", "Exists instantiation", "Exists abstraction"])
    | "uniq-binder.html" =>
        ("HP (TpUniq of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:657]",
         "1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 At-Most-One Uniqueness Binder",
         ["Definition of uniqueness quantifier"])
    | "exists-uniq-binder.html" =>
        ("HP (TpExisUniq of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:658]",
         "1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Unique Existence Quantifier Binder",
         ["Definition of unique existence quantifier"])
    | "iota-binder.html" =>
        ("HC (CpIota of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:573]",
         "1. Bound variable x : Variable (type Class); 2. Defining formula \240\157\155\151 : Fm",
         "YES \226\128\148 Definite Description Binder",
         ["Definition of unique existence quantifier"])
    | "eps-binder.html" =>
        ("HC (CpEps of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:572]",
         "1. Bound variable x : Variable (type Class); 2. Matrix formula \240\157\155\151 : Fm",
         "YES \226\128\148 Hilbert Indefinite Choice / Tau Binder",
         ["Global choice"])
    | "lambda-binder.html" =>
        ("EFun of (UCol * 'a LBound_id)  [in datatype EXP, typetheory.ML:802]",
         "1. Domain type A : UCol; 2. Bound variable x : Variable; 3. Body term t(x)",
         "YES \226\128\148 Function / Class-Family Abstraction Binder",
         ["Value of a lambda-function", "Dependent product"])
    | "sigma-binder.html" =>
        ("Sigma_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML:3.37]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         "YES \226\128\148 Dependent Sum Binder / Conglomerate Type Constructor",
         ["Dependent sum"])
    | "pi-binder.html" =>
        ("Pi_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML:3.38]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         "YES \226\128\148 Dependent Product Binder / Conglomerate Type Constructor",
         ["Dependent product"])
    | "in-pred.html" =>
        ("HP (TpIn of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:659]",
         "1. Element class term x : Class; 2. Container class term Y : Class",
         "No \226\128\148 Primitive Binary Predicate Symbol (Undefinable Set/Class Membership)",
         ["Class comprehension", "Definition of a set", "Extensionality"])
    | "eq-pred.html" =>
        ("HP (TpEq of (UCol * 'a * 'a))  [in datatype Truth_p, typetheory.ML:660]",
         "1. Sort A : UCol; 2. Left term X : A; 3. Right term Y : A",
         "No \226\128\148 Binary Identity Predicate Symbol",
         ["Left soundness of =", "Right soundness of =", "Extensionality", "Intensionality"])
    | "sub-pred.html" =>
        ("HP (TpSub of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:679]",
         "1. Subclass X : Class; 2. Superclass Y : Class",
         "No \226\128\148 Defined Binary Predicate Symbol (Subclass Inclusion)",
         ["Definition of subset"])
    | "set-pred.html" =>
        ("HP (TpSet of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:661]",
         "1. Class term X : Class",
         "No \226\128\148 Defined Unary Predicate Symbol (Sethood)",
         ["Definition of a set"])
    | "proper-pred.html" =>
        ("HP (TpProper of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:662]",
         "1. Class term K : Class",
         "No \226\128\148 Defined Unary Predicate Symbol (Proper Class)",
         ["Definition of a proper class"])
    | "emptyset-const.html" =>
        ("HC CpEmptySet  [in datatype Class_p, typetheory.ML:555]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol (Empty Set Constant)",
         ["Definition of the empty set", "Axiom of empty set"])
    | "universal-class-const.html" =>
        ("HC CpSets  [in datatype Class_p, typetheory.ML:556]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol (Universal Class of All Sets)",
         ["Definition of the class of all sets"])
    | "power-op.html" =>
        ("HC (CpPower of 'Class_EXP)  [in datatype Class_p, typetheory.ML:559]",
         "1. Class term X : Class",
         "No \226\128\148 Unary Functional Symbol (Powerclass / Powerset Operator)",
         ["Axiom of power set", "Definition of the exponent of a class"])
    | "trans-pred.html" =>
        ("HP (TpTrans of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:664]",
         "1. Class term X : Class",
         "No \226\128\148 Defined Unary Predicate Symbol (Transitive Class)",
         ["Definition of transitive class"])
    | "ord-pred.html" =>
        ("HP (TpOrd of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:670]",
         "1. Class term X : Class",
         "No \226\128\148 Defined Unary Predicate Symbol (Ordinal Class)",
         ["Definition of ordinal"])
    | "on-const.html" =>
        ("HC CpOn  [in datatype Class_p, typetheory.ML:557]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol (Class of All Ordinals)",
         ["Definition of On"])
    | "bigunion-op.html" =>
        ("HC (CpUnion of 'Class_EXP)  [in datatype Class_p, typetheory.ML:570]",
         "1. Class family X : Class",
         "No \226\128\148 Unary Functional Symbol (Unary Union)",
         ["Axiom of union", "Definition of union"])
    | "biginter-op.html" =>
        ("HC (CpInter of 'Class_EXP)  [in datatype Class_p, typetheory.ML:569]",
         "1. Class family X : Class",
         "No \226\128\148 Unary Functional Symbol (Unary Intersection)",
         ["Definition of intersection"])
    | "binunion-op.html" =>
        ("HC (CpBinUnion of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:568]",
         "1. Left class A : Class; 2. Right class B : Class",
         "No \226\128\148 Binary Functional Symbol (Binary Union)",
         ["Binary union"])
    | "bininter-op.html" =>
        ("HC (CpBinInter of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:567]",
         "1. Left class A : Class; 2. Right class B : Class",
         "No \226\128\148 Binary Functional Symbol (Binary Intersection)",
         ["Binary intersection"])
    | "dom-op.html" =>
        ("HC (CpDom of 'Class_EXP)  [in datatype Class_p, typetheory.ML:560]",
         "1. Relation/family class F : Class",
         "No \226\128\148 Unary Functional Symbol (Domain Operator)",
         ["Definition of domain"])
    | "valof-op.html" =>
        ("HC (CpValOf of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:566]",
         "1. Relation/function class F : Class; 2. Argument class x : Class",
         "No \226\128\148 Binary Functional Symbol (Function/Relation Evaluation)",
         ["Value of a function at a point"])
    | "image-op.html" =>
        ("HC (CpImage of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:563]",
         "1. Relation/function class f : Class; 2. Subdomain class A : Class",
         "No \226\128\148 Binary Functional Symbol (Class Image Operator)",
         ["Image of a class"])
    | "singleton-op.html" =>
        ("HC (CpSingleton of 'Class_EXP)  [in datatype Class_p, typetheory.ML:561]",
         "1. Element class a : Class",
         "No \226\128\148 Unary Mixfix Functional Symbol (Singleton {a})",
         ["Singleton"])
    | "singleton-pred.html" =>
        ("HP (TpSingleton of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:672]",
         "1. Class term X : Class",
         "No \226\128\148 Unary Predicate Symbol (Singleton Property)",
         ["Definition of a singleton"])
    | "upair-op.html" =>
        ("HC (CpUPair of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:564]",
         "1. First element a : Class; 2. Second element b : Class",
         "No \226\128\148 Binary Mixfix Functional Symbol (Unordered Pair {a, b})",
         ["Axiom of pairing", "Unordered pair"])
    | "opair-op.html" =>
        ("HC (CpOPair of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:565]",
         "1. First component A : Class; 2. Second component B : Class",
         "No \226\128\148 Binary Mixfix Functional Symbol (Dunaev Ordered Class-Pair (A, B))",
         ["Ordered pair of classes"])
    | "set-valued-pred.html" =>
        ("HP (TpSetValued of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:675]",
         "1. Relation class F : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Set-valued relation"])
    | "concentrated-pred.html" =>
        ("HP (TpConcentrated of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:673]",
         "1. Relation class F : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Concentrated set values"])
    | "flat-pred.html" =>
        ("HP (TpFlat of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:672]",
         "1. Relation class F : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Flat proper values"])
    | "family-pred.html" =>
        ("HP (TpFamily of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:674]",
         "1. Relation class F : Class",
         "No \226\128\148 Unary Predicate Symbol (Set-and-Class-Valued Family)",
         ["Definition of a family"])
    | "class-func-pred.html" =>
        ("HP (TpClassFunc of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:676]",
         "1. Family class F : Class",
         "No \226\128\148 Unary Predicate Symbol (Class-Function)",
         ["Definition of a class-function"])
    | "injective-pred.html" =>
        ("HP (TpInjective of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:677]",
         "1. Class-function f : Class",
         "No \226\128\148 Unary Predicate Symbol (Injectivity)",
         ["Injective class-function"])
    | "func-pred.html" =>
        ("HP (TpFunc of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:678]",
         "1. Class-function f : Class",
         "No \226\128\148 Unary Predicate Symbol (Set-Sized Function)",
         ["Definition of a function"])
    | "semi-singleton-pred.html" =>
        ("SemiSingleton_def_entry  [Defined Unary Predicate, entries.ML:3.34]",
         "1. Class X : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Semi-singleton"])
    | "sss-pred.html" =>
        ("Sss_def_entry  [Defined Binary Predicate, entries.ML:3.35]",
         "1. Subclass s : Class; 2. Target class t : Class",
         "No \226\128\148 Binary Predicate Symbol",
         ["Semi-singleton subclass", "Value of a lambda-function"])
    | "card-leq-pred.html" =>
        ("HP (TpLessEq of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:681]",
         "1. Domain class A : Class; 2. Codomain class B : Class",
         "No \226\128\148 Binary Predicate Symbol (Cardinality Injection Preorder)",
         ["Cardinality comparison"])
    | "card-lt-pred.html" =>
        ("HP (TpLess of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:680]",
         "1. Smaller class A : Class; 2. Larger class B : Class",
         "No \226\128\148 Binary Predicate Symbol (Strict Cardinality Order)",
         ["Strict cardinality comparison"])
    | "card-op.html" =>
        ("HC (CpCard of 'Class_EXP)  [in datatype Class_p, typetheory.ML:571]",
         "1. Class C : Class",
         "No \226\128\148 Unary Mixfix Functional Symbol (Initial Ordinal Cardinality |C|)",
         ["Cardinality of a class"])
    | "card-pred.html" =>
        ("HP (TpCard of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:671]",
         "1. Class K : Class",
         "No \226\128\148 Unary Predicate Symbol (Cardinal Class)",
         ["Definition of a cardinal"])
    | "hereditary-pred.html" =>
        ("HP (TpHereditary of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:665]",
         "1. Class U : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Hereditary class"])
    | "powerful-pred.html" =>
        ("HP (TpPowerful of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:666]",
         "1. Class U : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Powerful class"])
    | "pairful-pred.html" =>
        ("HP (TpPairful of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:667]",
         "1. Class U : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Pairful class"])
    | "tight-pred.html" =>
        ("HP (TpTight of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:668]",
         "1. Class U : Class",
         "No \226\128\148 Unary Predicate Symbol",
         ["Tight class"])
    | "universe-pred.html" =>
        ("HP (TpUniverse of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:663]",
         "1. Class U : Class",
         "No \226\128\148 Unary Predicate Symbol (Grothendieck-Tarski Universe)",
         ["Definition of a universe", "Axiom of universes"])
    | "mark-op.html" =>
        ("Mark_def_entry  [Defined Binary Functional Symbol, entries.ML:3.50]",
         "1. Class A : Class; 2. Index ordinal n : Class",
         "No \226\128\148 Binary Functional Symbol (Dunaev Class-List Tagging)",
         ["Marking a class"])
    | "pr1-op.html" =>
        ("Pr1_def_entry  [Defined Unary Functional Symbol, entries.ML:3.76]",
         "1. Dunaev class-pair L : Class",
         "No \226\128\148 Unary Functional Symbol (First Class-Pair Projection)",
         ["First projection of a class-pair", "First projection correctness"])
    | "pr2-op.html" =>
        ("Pr2_def_entry  [Defined Unary Functional Symbol, entries.ML:3.77]",
         "1. Dunaev class-pair L : Class",
         "No \226\128\148 Unary Functional Symbol (Second Class-Pair Projection)",
         ["Second projection of a class-pair", "Second projection correctness"])
    | "ind-pred.html" =>
        ("HP (TpInd of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:669]",
         "1. Class X : Class",
         "No \226\128\148 Unary Predicate Symbol (Narrowest Peano Successor-Inductive Class)",
         ["Definition of inductive class"])
    | "omega-const.html" =>
        ("HC CpOmega  [in datatype Class_p, typetheory.ML:558]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Functional Symbol (Smallest Successor-Inductive Ordinal \207\137)",
         ["Definition of omega", "Axiom of infinity", "Omega is inductive"])
    | "class-if-then-else.html" =>
        ("HC (CpIf of ('Truth_EXP * 'Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:562]",
         "1. Condition \240\157\155\153 : Fm/Bool; 2. Then-class A : Class; 3. Else-class B : Class",
         "No \226\128\148 3-ary Mixfix Functional Symbol (All tokens IF, THEN, ELSE, FI link here)",
         ["Conditional operator"])
    | "simple-if.html" =>
        ("EIf of (UCol * 'Truth_EXP * 'a * 'a)  [in datatype EXP, typetheory.ML:806]",
         "1. Target type T\226\130\145 : Type; 2. Condition b : Bool; 3. True branch t\226\130\129 : T\226\130\145; 4. False branch t\226\130\130 : T\226\130\145",
         "No \226\128\148 4-ary Polymorphic Functional Symbol",
         ["Simple conditional"])
    | "conditionals-if-dep.html" =>
        ("EIfDep / ifDep_axm_entry  [Dependent Conditional, foundations.ML / entries.ML:3.23]",
         "1. Type family T\226\130\145 : Bool \226\134\146 Type; 2. Condition b : Bool; 3. True branch t\226\130\129 : \226\159\166T\226\130\145(\226\138\164)\226\159\167; 4. False branch t\226\130\130 : \226\159\166T\226\130\145(\226\138\165)\226\159\167",
         "No \226\128\148 Dependent Conditional Functional Symbol",
         ["Dependent conditional", "Simple conditional", "Conditional operator"])
    | "let-binder.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "1. Bound variable v : Variable; 2. Substituend term t : A; 3. Body expression \240\157\155\151 : B",
         "YES \226\128\148 Explicit Substitution Binder (let v = t in \240\157\155\151)",
         ["Explicit substitution"])
    | "in-let-kw.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "Delimiter separating binding v = t from body \240\157\155\151 in let v = t in \240\157\155\151",
         "YES \226\128\148 Part of Explicit Substitution Binder (ELet)",
         ["Explicit substitution"])
    | "enc.html" =>
        ("HC (CpEnc of (UCol * 'a))  [in datatype Class_p, typetheory.ML:574]",
         "1. Syntactic sort A.Expression; 2. Syntactic term u : A.Expression",
         "No \226\128\148 Primitive Metatheoretic Functional Symbol (G\195\182del-Dunaev Encoding)",
         ["Conditional operator", "Generalisation"])
    | "hygiene-ffi-fv.html" =>
        ("HC (CpFV of (UCol * 'a)), HC (CpCtxFV of 'Ctx_EXP), HP (TpFFI of (UCol * 'a * 'Variable_EXP * 'Truth_Expression_EXP))  [typetheory.ML:575-576, 683]",
         "FV: 1. Expression e : A.Expression; FFI: 1. Term t : X.Expression, 2. Variable x : Variable, 3. Formula \240\157\155\151 : Fm",
         "No \226\128\148 Primitive Syntactic Hygiene Functional & Predicate Symbols",
         ["Forall instantiation", "Conditional operator", "Class comprehension"])
    | "turnstile-derivability.html" =>
        ("HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))  [in datatype Truth_p, typetheory.ML:682]",
         "1. Formal theory \240\157\152\158 : Theory; 2. Hypothesis context \206\147 : Ctx; 3. Formula \240\157\155\151 : Fm",
         "No \226\128\148 Ternary Metatheoretic Derivability Predicate Symbol (\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)",
         ["Soundness of F", "Explicit substitution", "Generalisation", "CoNecessitation"])
    | _ =>
        ("Kernel AST Symbol / Sort Constructor in typetheory.ML (Class_p / Truth_p / EXP / UCol)",
         "Typed arguments as specified by the Signature / Sort field above",
         if String.isSubstring "Binder" slug orelse slug = "binders.html" then
           "YES \226\128\148 Variable-Binding Operator (Binder)"
         else
           "See Category & Signature above",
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

fun render_personal_symbol_page (slug, sym_uni, sym_ltx, title, category, sig_str, summary, body_html, example_uni, related_links) =
  let
    val hdr = make_html_header (
      "Symbol Reference: " ^ html_escape sym_uni ^ " &mdash; " ^ title,
      "Personal Symbol Reference Page in <strong>MKTD1</strong> &amp; <strong>MKTD2</strong> (Morse-Kelley + Tarski + Dunaev) &mdash; <a href=\"index.html\" style=\"color: #38bdf8;\">All Personal Symbol Pages &rarr;</a> | <a href=\"../symbols.html\" style=\"color: #38bdf8;\">Full Symbol Registry &rarr;</a>",
      "../",
      false
    )
    val (ast_ctor, ctor_args, binder_status, wanted_titles) = symbol_page_kernel_metadata slug
    val matching_entries = find_matching_kernel_entries wanted_titles
    val ml_label_links_html =
      case matching_entries of
          [] => "<em>See Related Symbols &amp; Kernel Entries below.</em>"
        | es =>
            String.concatWith " &middot; " (List.map (fn ((num, etitle, estatus, _, _, _), _) =>
              let
                val cnum = clean_plain_text num
                val ename = lookup_entry_name cnum
                val ctitle = clean_plain_text etitle
                val cstatus = clean_plain_text estatus
                val lbl = title_to_ml_label etitle
              in
                "<a href=\"../manual.html#" ^ ename ^ "\" class=\"sym-link\"><strong>" ^ html_escape cstatus ^ " " ^ html_escape ename ^ " (" ^ cnum ^ "): " ^ html_escape ctitle ^ "</strong> (<code>#" ^ ename ^ "</code> / <code>#" ^ lbl ^ "</code>)</a>"
              end
            ) es)
    val rendered_defining_entries_section =
      case matching_entries of
          [] => ""
        | es =>
            "  <section class=\"manual-section\" id=\"symbol-defining-axioms\">\n" ^
            "    <div class=\"section-header\">\n" ^
            "      <h2>Defining Axioms, Rules &amp; Formal Definitions (Rendered Directly from Kernel Entries)</h2>\n" ^
            "      <p class=\"section-desc\">Generated without code duplication by invoking <code>render_entry_row_base \"../manual.html\"</code> on the corresponding kernel <code>Entry</code> records.</p>\n" ^
            "    </div>\n" ^
            "    <div class=\"table-container\">\n" ^
            "      <table class=\"section-external-table\">\n" ^
            "        <thead>\n" ^
            "          <tr>\n" ^
            "            <th class=\"col-num\">#</th>\n" ^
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
      "            <td class=\"external-num\">Defining Kernel Entries (ML Labels)</td>\n" ^
      "            <td class=\"external-entity\">" ^ ml_label_links_html ^ "</td>\n" ^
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
      "  </section>\n" ^
      rendered_defining_entries_section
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
    val _ = (OS.FileSys.mkDir "../../obeliskproofassistant.github.io/frozen/symbols" handle _ => ())
    val _ = (OS.FileSys.mkDir "/botworkspace/obeliskproofassistant.github.io/frozen/symbols" handle _ => ())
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
