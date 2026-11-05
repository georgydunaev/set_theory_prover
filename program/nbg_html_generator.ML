(**
  set_theory_prover/program/nbg_html_generator.ML
  Direct SML HTML, Unicode & JSON Generator for Obelisk Variant 2:
  Higher-Order / Formulas-as-Types NBG Library (`verified_theorems.ML`).

  IMPORTANT POLICY (CAPSLOCK RULE):
    - LaTeX and Unicode formula texts MUST NEVER be changed by AI processes directly!
    - Everything inside `obeliskproofassistant.github.io/generated/` is produced
      exclusively by running `.ML` scripts in `set_theory_prover`.
    - All symbols and types inside both Unicode and LaTeX formulas are made
      clickable ALGORITHMICALLY in this `.ML` file, linking directly to their
      canonical definitions/axioms in `manual.html#item-X.YY`.
    - Tables are organized as "a table inside of a table":
      * External section table: 2 columns (`num` of the entity | vertical entity table).
      * Internal entity table: organized vertically (Column 1 = field name, Column 2 = field value).
    - Unicode formula view is the default across all generated pages.
**)

use "dependent_syntax.ML";
use "dependent_eval.ML";
use "dependent_typechecker.ML";
use "verified_theorems.ML";

fun str_replace target replacement s =
  let
    val tlen = String.size target
    val slen = String.size s
    fun loop i acc =
      if i > slen - tlen then
        String.concat (List.rev (String.extract(s, i, NONE) :: acc))
      else if String.substring(s, i, tlen) = target then
        loop (i + tlen) (replacement :: acc)
      else
        loop (i + 1) (String.str (String.sub(s, i)) :: acc)
  in
    if tlen = 0 then s else loop 0 []
  end;

fun html_escape s =
  let
    fun esc #"&" = "&amp;"
      | esc #"<" = "&lt;"
      | esc #">" = "&gt;"
      | esc #"\"" = "&quot;"
      | esc c = String.str c
  in
    String.translate esc s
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

val sIfDep = "if\225\181\136\226\130\145\226\130\154";
val sTe = "T\226\130\145";
val st1 = "t\226\130\129";
val st2 = "t\226\130\130";

val word_symbols : (string * string * string * string) list = [
  ("valOf",          "#item-3.11", "3.11: Evaluation of a function/family (valOf)", "\\mathsf{valOf}"),
  ("ValOf",          "#item-3.11", "3.11: Evaluation of a function/family (ValOf)", "\\mathsf{ValOf}"),
  ("mu_A",           "symbols/mu-interpretation.html", "Explicit Term Interpretation / Valuation map (mu_A : Expression -> Class)", "\\mu_A"),
  ("Enc",            "symbols/enc.html", "Syntactic Encoding operator (Enc : Expression -> Class)", "\\mathsf{Enc}"),
  ("Dec",            "symbols/dec.html", "Syntactic Decoding operator (Dec : Class -> Expression)", "\\mathsf{Dec}"),
  ("Emb",            "symbols/emb.html", "Canonical Embedding operator (Emb : Class -> Expression)", "\\mathsf{Emb}"),
  ("eval",           "symbols/eval.html", "Semantic Evaluation / Reflection Unquoting operator (eval)", "\\mathsf{eval}"),
  ("FFI",            "symbols/hygiene-ffi-fv.html", "Syntactic Hygiene: Free-For-In (FFI) capture-avoidance predicate", "\\mathsf{FFI}"),
  ("FV",             "symbols/hygiene-ffi-fv.html", "Syntactic Hygiene: Free Variables (FV) operator", "\\mathsf{FV}"),
  ("NFV",            "symbols/hygiene-ffi-fv.html", "Syntactic Hygiene: Not-Free-Variable (NFV) freshness predicate", "\\mathsf{NFV}"),
  ("Fresh",          "symbols/hygiene-ffi-fv.html", "Syntactic Hygiene: Fresh variable side condition", "\\mathsf{Fresh}"),
  ("Model",          "#item-3.47", "3.47: Models of natural numbers (0, 1, 2, 3)", "\\mathsf{Model}"),
  ("Class",          "symbols/class-type.html", "Default Domain Type Class (constant-true conglomerate predicate on classes)", "\\mathsf{Class}"),
  ("Set",            "#item-3.01", "3.01: Being a set predicate Set(x)", "\\mathsf{Set}"),
  ("IsSet",          "#item-3.01", "3.01: Being a set predicate IsSet(x)", "\\mathsf{IsSet}"),
  ("set",            "#item-3.01", "3.01: Being a set predicate Set(x)", "\\mathsf{set}"),
  ("proper",         "#item-3.49", "3.49: Is a proper class predicate", "\\mathsf{proper}"),
  ("IsProper",       "#item-3.49", "3.49: Is a proper class predicate IsProper(x)", "\\mathsf{IsProper}"),
  ("V",              "#item-3.51", "3.51: Universal class V", "\\mathbf{V}"),
  ("UnivV",          "#item-3.51", "3.51: Universal class V", "\\mathbf{V}"),
  ("EmptySet",       "#item-3.50", "3.50: Empty set / class", "\\emptyset"),
  ("UPair",          "#item-3.03", "3.03: Unordered pair {x, y}", "\\mathsf{UPair}"),
  ("Singleton",      "#item-3.03", "3.03: Singleton class {x}", "\\mathsf{Singleton}"),
  ("Subset",         "#item-3.05", "3.05: Subclass relation (Subset)", "\\subseteq"),
  ("BinUnion",       "#item-3.06", "3.06: Binary union of classes", "\\cup"),
  ("BinInter",       "#item-3.07", "3.07: Binary intersection of classes", "\\cap"),
  ("UnaryUnion",     "#item-3.06", "3.06: Unary union of a class", "\\bigcup"),
  ("UnaryInter",     "#item-3.07", "3.07: Unary intersection of a class", "\\bigcap"),
  ("DunaevPair",     "#item-3.04", "3.04 / 3.71: Dunaev ordered pair / class-list cons", "\\mathsf{DunaevPair}"),
  ("DunaevPr1",      "#item-3.71", "3.71: First projection of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("DunaevPr2",      "#item-3.71", "3.71: Second projection of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("Omega",          "#item-3.61", "3.61: Smallest successor-inductive ordinal and subseteq-minimal successor-inductive class (omega)", "\\omega"),
  ("Tr",             "#item-3.55", "3.55: Transitivity predicate (Tr)", "\\mathrm{Tr}"),
  ("Ord",            "#item-3.57", "3.57: Ordinality predicate (Ord)", "\\mathrm{Ord}"),
  ("On",             "#item-3.58", "3.58: Class of all ordinal sets (On)", "\\mathbf{On}"),
  ("Dom",            "#item-3.10", "3.10: Domain of a class (Dom)", "\\mathrm{Dom}"),
  ("IF",             "symbols/conditionals-if-dep.html", "Conditional class IF-THEN-ELSE-FI", "\\mathbf{IF}"),
  ("THEN",           "symbols/conditionals-if-dep.html", "Conditional class IF-THEN-ELSE-FI", "\\mathbf{THEN}"),
  ("ELSE",           "symbols/conditionals-if-dep.html", "Conditional class IF-THEN-ELSE-FI", "\\mathbf{ELSE}"),
  ("FI",             "symbols/conditionals-if-dep.html", "Conditional class IF-THEN-ELSE-FI", "\\mathbf{FI}"),
  ("simple_if",      "symbols/conditionals-if-dep.html", "3.23: Simple conditional branching (simple_if)", "\\mathsf{simple\\_if}"),
  ("if_dep",         "symbols/conditionals-if-dep.html", "3.24: Dependent conditional branching (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  (sIfDep,           "symbols/conditionals-if-dep.html", "3.24: Dependent conditional branching (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("singleton",      "#item-3.14", "3.14: Has exactly one element predicate", "\\mathsf{singleton}"),
  ("set-valued",     "#item-3.16", "3.16: Is set-valued predicate", "\\mathsf{set\\text{-}valued}"),
  ("concentrated",   "#item-3.16", "3.16: Has concentrated set values predicate", "\\mathsf{concentrated}"),
  ("flat",           "#item-3.16", "3.16: Has flat proper values predicate", "\\mathsf{flat}"),
  ("family",         "#item-3.16", "3.16: Is a family predicate", "\\mathsf{family}"),
  ("Family",         "#item-3.16", "3.16: Family sort", "\\mathsf{Family}"),
  ("class-function", "#item-3.12", "3.12: Is a class-function predicate", "\\mathsf{class\\text{-}function}"),
  ("injective",      "#item-3.13", "3.13: Is injective predicate", "\\mathsf{injective}"),
  ("function",       "#item-3.12", "3.12: Is a function predicate", "\\mathsf{function}"),
  ("Func",           "#item-3.12", "3.12: Function sort", "\\mathsf{Func}"),
  ("semi-singleton", "#item-3.15", "3.15: Has at most one element predicate", "\\mathsf{semi\\text{-}singleton}"),
  ("sss",            "#item-3.15", "3.15: Is a semi-singleton subclass relation", "\\mathsf{sss}"),
  ("Hereditary",     "#item-3.55", "3.55: Is hereditary / transitive predicate", "\\mathsf{Hereditary}"),
  ("Powerful",       "#item-3.08", "3.08: Is power-closed (powerful) predicate", "\\mathsf{Powerful}"),
  ("Pairful",        "#item-3.03", "3.03: Is pair-closed (pairful) predicate", "\\mathsf{Pairful}"),
  ("Tight",          "#item-3.70", "3.70: Is union-closed / tight universe predicate", "\\mathsf{Tight}"),
  ("mark",           "#item-3.71", "3.71: Dunaev class-list mark operator (mark)", "\\mathrm{mark}"),
  ("pr1",            "#item-3.71", "3.71: First projection of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("pr2",            "#item-3.71", "3.71: Second projection of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("fst",            "#item-3.28", "3.28: First projection of Sigma pair (fst)", "\\mathsf{fst}"),
  ("snd",            "#item-3.29", "3.29: Second projection of Sigma pair (snd)", "\\mathsf{snd}"),
  ("refl",           "#item-3.42", "3.42: Reflexivity witness of identity type (refl)", "\\mathsf{refl}"),
  ("choice",         "#item-3.69", "3.69: Global choice operator (choice)", "\\mathsf{choice}"),
  ("SuccOrd",        "#item-3.59", "3.59: Ordinal successor x U {x} (SuccOrd)", "\\mathsf{SuccOrd}"),
  ("succ",           "#item-3.47", "3.47: Peano successor operator (succ)", "\\mathsf{succ}"),
  ("nat_rec",        "#item-3.47", "3.47: Peano natural number recursor (nat_rec)", "\\mathsf{nat\\_rec}"),
  ("CardOf",         "#item-3.64", "3.64: Cardinality assignment operator (CardOf)", "\\mathsf{CardOf}"),
  ("Ind",            "#item-3.59", "3.59: Is successor-inductive (Peano 0-successor-inductive) predicate (Ind)", "\\mathrm{Ind}"),
  ("Card",           "#item-3.64", "3.64: Is cardinal predicate (Card)", "\\mathrm{Card}"),
  ("universe",       "#item-3.70", "3.70: Is a Grothendieck/Tarski universe predicate", "\\mathsf{universe}"),
  ("Universe",       "#item-3.70", "3.70: Is a Grothendieck/Tarski universe predicate", "\\mathsf{Universe}"),
  ("Prop",           "symbols/prop-bool.html", "Propositions-as-Types sort (Prop)", "\\mathsf{Prop}"),
  ("Bool",           "symbols/prop-bool.html", "Two-Point Boolean Type (Bool)", "\\mathsf{Bool}"),
  ("True",           "#item-1.08", "1.08: Logical Truth (True)", "\\top"),
  ("False",          "#item-1.07", "1.07: Logical Falsity (False)", "\\bot"),
  ("Nat",            "#item-3.47", "3.47: Natural numbers sort (Nat)", "\\mathsf{Nat}"),
  ("Type",           "symbols/type-sort.html", "Kind of Types / Conglomerates (predicates on classes)", "\\mathsf{Type}"),
  ("Fm",             "symbols/fm-sort.html", "Syntactic Formula AST sort (Fm)", "\\mathsf{Fm}"),
  ("Stmt",           "symbols/stmt-sort.html", "Sequent Statement AST sort (Stmt)", "\\mathsf{Stmt}"),
  ("Ctx",            "symbols/ctx-sort.html", "Assumption Context AST sort (Ctx)", "\\mathsf{Ctx}"),
  ("Theory",         "symbols/theory-sort.html", "Formal Axiomatic Theory sort & 12+6 MKTD variants", "\\mathsf{Theory}"),
  ("MKTD1",          "symbols/theory-sort.html", "Default Variant 1 Theory: Morse-Kelley + Tarski + Dunaev (MKTD1)", "\\mathsf{MKTD1}"),
  ("MKTD2",          "symbols/theory-sort.html", "Default Variant 2 Theory: Morse-Kelley + Tarski + Dunaev (MKTD2)", "\\mathsf{MKTD2}"),
  ("Prf",            "symbols/prf-sort.html", "Formal Proof Certificate AST sort (Prf)", "\\mathsf{Prf}"),
  ("Variable",       "symbols/variable-expression.html", "Syntactic Variable AST sort (Variable)", "\\mathsf{Variable}"),
  ("Expression",     "symbols/variable-expression.html", "Syntactic Class-Expression AST sort (Expression)", "\\mathsf{Expression}"),
  ("let",            "symbols/substitution-let.html", "Explicit capture-avoiding substitution binder (let)", "\\mathbf{let}"),
  ("in",             "symbols/substitution-let.html", "Explicit capture-avoiding substitution scope (in)", "\\mathbf{in}"),
  (sTe,              "symbols/variables.html", "3.24: Dependent branch type family variable T_e", "T_{e}"),
  (st1,              "symbols/variables.html", "3.24: True-branch witness variable t_1", "t_{1}"),
  (st2,              "symbols/variables.html", "3.24: False-branch witness variable t_2", "t_{2}"),
  ("A",              "symbols/variables.html", "Bound or free Class / Proposition / Type variable A", "A"),
  ("B",              "symbols/variables.html", "Bound or free Class / Family / Proposition variable B", "B"),
  ("C",              "symbols/variables.html", "Bound or free Class / Proposition variable C", "C"),
  ("D",              "symbols/variables.html", "Bound or free Class / Proposition variable D", "D"),
  ("E",              "symbols/variables.html", "Bound or free Class / Theory variable E", "E"),
  ("F",              "symbols/variables.html", "Bound or free Relation / Family / Class-function variable F", "F"),
  ("K",              "symbols/variables.html", "Bound or free Class variable K", "K"),
  ("P",              "symbols/variables.html", "Bound or free Predicate / Family variable P", "P"),
  ("Q",              "symbols/variables.html", "Bound or free Successor-inductive Class variable Q", "Q"),
  ("R",              "symbols/variables.html", "Bound or free Relation Class variable R", "R"),
  ("S",              "symbols/variables.html", "Bound or free Class variable S", "S"),
  ("T",              "symbols/variables.html", "Bound or free Class / Type-family variable T", "T"),
  ("U",              "symbols/variables.html", "Bound or free Grothendieck/Tarski Universe Class variable U", "U"),
  ("W",              "symbols/variables.html", "Bound or free Class variable W", "W"),
  ("X",              "symbols/variables.html", "Bound or free Class variable X", "X"),
  ("Y",              "symbols/variables.html", "Bound or free Class variable Y", "Y"),
  ("Z",              "symbols/variables.html", "Bound or free Class variable Z", "Z"),
  ("a",              "symbols/variables.html", "Bound or free Class / proof witness variable a", "a"),
  ("b",              "symbols/variables.html", "Bound or free Boolean / Class / proof witness variable b", "b"),
  ("c",              "symbols/variables.html", "Bound or free Class variable c", "c"),
  ("f",              "symbols/variables.html", "Bound or free Function / proof witness variable f", "f"),
  ("g",              "symbols/variables.html", "Bound or free Function / proof witness variable g", "g"),
  ("h",              "symbols/variables.html", "Bound or free Hypothesis proof variable h", "h"),
  ("m",              "symbols/variables.html", "Bound or free Natural number variable m", "m"),
  ("n",              "symbols/variables.html", "Bound or free Natural number variable n", "n"),
  ("p",              "symbols/variables.html", "Bound or free Pair / conjunction witness variable p", "p"),
  ("q",              "symbols/variables.html", "Bound or free Class variable q", "q"),
  ("r",              "symbols/variables.html", "Bound or free Class variable r", "r"),
  ("s",              "symbols/variables.html", "Bound or free Class variable s", "s"),
  ("t",              "symbols/variables.html", "Bound or free Term / Class variable t", "t"),
  ("u",              "symbols/variables.html", "Bound or free Universe / Class variable u", "u"),
  ("v",              "symbols/variables.html", "Bound or free Class variable v", "v"),
  ("w",              "symbols/variables.html", "Bound or free Ordinal / Class variable w", "w"),
  ("x",              "symbols/variables.html", "Bound or free Class variable x", "x"),
  ("y",              "symbols/variables.html", "Bound or free Class variable y", "y"),
  ("z",              "symbols/variables.html", "Bound or free Class variable z", "z")
];

fun lookup_word_symbol w =
  let
    fun find [] = SOME ("symbols/variables.html", "Bound variable or kernel identifier (" ^ w ^ ")", "\\mathsf{" ^ str_replace "_" "\\_" w ^ "}")
      | find ((sym, href, title, ltx) :: rest) =
          if sym = w then SOME (href, title, ltx)
          else find rest
  in
    find word_symbols
  end;

val utf8_operators : (string * string * string * string) list = [
  ("\226\136\131!",     "symbols/binders.html", "3.09: Unique Existential Binder (exists!)", "\\exists!"),
  ("\240\157\146\171",  "#item-3.08", "3.08: Powerclass / Exponent operator", "\\mathcal{P}"),
  ("\240\157\155\130",  "symbols/formula-metavariables.html", "Propositional / Formula metavariable alpha", "\\boldsymbol{\\alpha}"),
  ("\240\157\155\131",  "symbols/formula-metavariables.html", "Propositional / Formula metavariable beta", "\\boldsymbol{\\beta}"),
  ("\240\157\155\132",  "symbols/formula-metavariables.html", "Propositional / Formula metavariable gamma", "\\boldsymbol{\\gamma}"),
  ("\240\157\155\151",  "symbols/formula-metavariables.html", "Object Formula metavariable phi (Fm)", "\\boldsymbol{\\varphi}"),
  ("\240\157\155\153",  "symbols/formula-metavariables.html", "Object Formula metavariable psi (Fm)", "\\boldsymbol{\\psi}"),
  ("\240\157\155\152",  "symbols/formula-metavariables.html", "Object Formula metavariable chi (Fm)", "\\boldsymbol{\\chi}"),
  ("\226\159\166",      "symbols/binder-brackets.html", "Left white square bracket (binder scope / semantic evaluation)", "[\\![ "),
  ("\226\159\167",      "symbols/binder-brackets.html", "Right white square bracket (binder scope / semantic evaluation)", " ]\\!]"),
  ("\226\166\131",      "symbols/metalevel-brackets.html", "Left metalevel comprehension brace", "\\{\\!\\lvert "),
  ("\226\166\132",      "symbols/metalevel-brackets.html", "Right metalevel comprehension brace", "\\rvert\\!\\}"),
  ("\226\159\170",      "symbols/metalevel-brackets.html", "Left double angle bracket (metalevel AST tuple)", "\\llangle "),
  ("\226\159\171",      "symbols/metalevel-brackets.html", "Right double angle bracket (metalevel AST tuple)", " \\rrangle"),
  ("\226\128\185",      "symbols/quotation.html", "Left explicit syntactic quotation bracket", "\\lsaquo "),
  ("\226\128\186",      "symbols/quotation.html", "Right explicit syntactic quotation bracket", " \\rsaquo"),
  ("\226\159\168",      "symbols/antiquotation.html", "Left explicit antiquotation / dependent pair angle bracket", "\\langle "),
  ("\226\159\169",      "symbols/antiquotation.html", "Right explicit antiquotation / dependent pair angle bracket", "\\rangle "),
  ("\226\134\170",      "symbols/emb.html", "Canonical Embedding hook-arrow", "\\hookrightarrow"),
  ("\226\159\183",      "#item-1.06", "1.06: Logical equivalence", "\\longleftrightarrow"),
  ("\226\134\146",      "#item-1.01", "1.01: Logical implication / function type arrow", "\\rightarrow"),
  ("\226\136\167",      "#item-1.04", "1.04: Logical conjunction", "\\land"),
  ("\226\136\168",      "#item-1.05", "1.05: Logical disjunction", "\\lor"),
  ("\226\138\165",      "#item-1.07", "1.07: Logical falsity (bottom)", "\\bot"),
  ("\226\138\164",      "#item-1.08", "1.08: Logical truth (top)", "\\top"),
  ("\226\136\128",      "symbols/binders.html", "2.02: Universal Binder / Quantifier (forall)", "\\forall"),
  ("\226\136\131",      "symbols/binders.html", "2.01: Existential Binder / Quantifier (exists)", "\\exists"),
  ("\226\136\136",      "#item-3.01", "3.01: Class membership relation", "\\in"),
  ("\226\138\134",      "#item-3.05", "3.05: Subclass relation", "\\subseteq"),
  ("\226\136\133",      "#item-3.50", "3.50: Empty set / empty class", "\\emptyset"),
  ("\226\139\131",      "#item-3.06", "3.06: Unary union of a class", "\\bigcup"),
  ("\226\139\130",      "#item-3.07", "3.07: Unary intersection of a class", "\\bigcap"),
  ("\226\136\170",      "#item-3.06", "3.06: Binary union", "\\cup"),
  ("\226\136\169",      "#item-3.07", "3.07: Binary intersection", "\\cap"),
  ("\206\186",          "symbols/binders.html", "3.02: Class Comprehension Binder (kappa)", "\\kappa"),
  ("\206\185",          "symbols/binders.html", "3.09: Definite Description Binder (iota)", "\\iota"),
  ("\207\132",          "symbols/binders.html", "3.69: Hilbert Choice / Tau Binder (tau)", "\\tau"),
  ("\206\163",          "symbols/binders.html", "3.25: Dependent Sum Binder (Sigma)", "\\Sigma"),
  ("\206\160",          "symbols/binders.html", "3.30: Dependent Product Binder (Pi)", "\\Pi"),
  ("\206\187",          "symbols/binders.html", "3.26: Lambda Abstraction Binder (lambda)", "\\lambda"),
  ("\207\137",          "#item-3.61", "3.61: Smallest successor-inductive ordinal and subseteq-minimal successor-inductive class (omega)", "\\omega"),
  ("\194\172",          "#item-1.03", "1.03: Logical negation", "\\neg"),
  ("\226\137\161",      "#item-3.42", "3.42: Definitional / Eta Equivalence", "\\equiv"),
  ("[]",                "#item-3.71", "3.71: Empty Dunaev class-list []", "[\\,]"),
  ("{",                 "symbols/delimiters-brackets.html", "Left class comprehension / pair / singleton brace", "\\{"),
  ("}",                 "symbols/delimiters-brackets.html", "Right class comprehension / pair / singleton brace", "\\}"),
  ("|",                 "symbols/delimiters-brackets.html", "Class comprehension separator / cardinality bar", "\\mid"),
  ("(",                 "symbols/delimiters-brackets.html", "Left grouping / ordered pair / application parenthesis", "("),
  (")",                 "symbols/delimiters-brackets.html", "Right grouping / ordered pair / application parenthesis", ")"),
  ("[",                 "symbols/delimiters-brackets.html", "Left square bracket", "["),
  ("]",                 "symbols/delimiters-brackets.html", "Right square bracket", "]"),
  (":",                 "symbols/typing-colon.html", "Type / Conglomerate Judgment Colon (:)", ":"),
  (",",                 "symbols/delimiters-brackets.html", "Pair / binder separator comma (,)", ","),
  (".",                 "symbols/delimiters-brackets.html", "Binder scope separator dot (.)", "."),
  ("!",                 "symbols/binders.html", "Uniqueness binder modifier (!)", "!"),
  ("/",                 "symbols/substitution-let.html", "Substitution slash (/)", "/"),
  ("0",                 "#item-3.47", "3.47: Natural number 0", "0"),
  ("1",                 "#item-3.47", "3.47: Natural number 1", "1"),
  ("2",                 "#item-3.47", "3.47: Natural number 2", "2"),
  ("3",                 "#item-3.47", "3.47: Natural number 3", "3"),
  ("=",                 "#item-3.02", "3.02 / 3.42: Extensional / Identity equality", "=")
];

val hyphenated_words = [
  sIfDep,
  sTe,
  st1,
  st2,
  "semi-singleton",
  "class-function",
  "set-valued"
];

fun match_hyphenated s i [] = NONE
  | match_hyphenated s i (hw :: rest) =
      let
        val hlen = String.size hw
        val slen = String.size s
      in
        if i + hlen <= slen andalso String.substring(s, i, hlen) = hw then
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
      "<a href=\"" ^ resolve_sym_href base_href href ^ "\" class=\"sym-link\" title=\"" ^ title ^ "\">" ^ txt ^ "</a>"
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
            let
              val (next_i, word) =
                case match_hyphenated s i hyphenated_words of
                    SOME (ni, hw) => (ni, hw)
                  | NONE =>
                      let val ni = read_ident (i + 1)
                      in (ni, String.substring(s, i, ni - i)) end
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

val utf8_non_link_latex : (string * string) list = [];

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
    fun loop i acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if Char.isAlpha c orelse c = #"_" then
            let
              val (next_i, word) =
                case match_hyphenated s i hyphenated_words of
                    SOME (ni, hw) => (ni, hw)
                  | NONE =>
                      let val ni = read_ident (i + 1)
                      in (ni, String.substring(s, i, ni - i)) end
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

(* Pretty-print DependentSyntax.Term into mathematical Unicode notation *)
local
  open DependentSyntax
in
  fun term_to_unicode (t: Term) : string =
    case t of
        Universe i => "Type_" ^ Int.toString i
      | TProp => "Prop"
      | TSet => "Set"
      | TClass => "Class"
      | TNat => "Nat"
      | Var x => x
      | Const "EmptySet" => "\226\136\133"
      | Const "omega" => "\207\137"
      | Const "False" => "\226\138\165"
      | Const "false" => "\226\138\165"
      | Const "True" => "\226\138\164"
      | Const "true" => "\226\138\164"
      | Const c => c
      | NatLit n => Int.toString n
      | Succ n => "succ(" ^ term_to_unicode n ^ ")"
      | Id (TProp, App (App (Const "In", x), y), Const "true") =>
          "(" ^ term_to_unicode x ^ " \226\136\136 " ^ term_to_unicode y ^ ")"
      | Id (TProp, App (App (Const "Subset", x), y), Const "true") =>
          "(" ^ term_to_unicode x ^ " \226\138\134 " ^ term_to_unicode y ^ ")"
      | Id (TProp, App (Const "Set", x), Const "true") =>
          "set(" ^ term_to_unicode x ^ ")"
      | Id (TProp, App (Const "Proper", x), Const "true") =>
          "proper(" ^ term_to_unicode x ^ ")"
      | Id (TProp, App (Const "Ord", x), Const "true") =>
          "Ord(" ^ term_to_unicode x ^ ")"
      | Id (TProp, App (Const "Trans", x), Const "true") =>
          "Tr(" ^ term_to_unicode x ^ ")"
      | Id (TProp, App (Const "Ind", x), Const "true") =>
          "Ind(" ^ term_to_unicode x ^ ")"
      | Id (TProp, App (Const "Func", x), Const "true") =>
          "function(" ^ term_to_unicode x ^ ")"
      | Id (_, x, y) =>
          "(" ^ term_to_unicode x ^ " = " ^ term_to_unicode y ^ ")"
      | Pi ("_", a, Const "False") =>
          "\194\172" ^ term_to_unicode a
      | Pi ("_", a, b) =>
          "(" ^ term_to_unicode a ^ " \226\134\146 " ^ term_to_unicode b ^ ")"
      | Pi (x, a, b) =>
          "\226\136\128(" ^ x ^ ":" ^ term_to_unicode a ^ "), " ^ term_to_unicode b
      | Sigma ("_", a, b) =>
          "(" ^ term_to_unicode a ^ " \226\136\167 " ^ term_to_unicode b ^ ")"
      | Sigma (x, a, b) =>
          "\226\136\131(" ^ x ^ ":" ^ term_to_unicode a ^ "), " ^ term_to_unicode b
      | Refine (x, a, p) =>
          "{" ^ x ^ ":" ^ term_to_unicode a ^ " | " ^ term_to_unicode p ^ "}"
      | Lam (x, a, body) =>
          "(\206\187(" ^ x ^ ":" ^ term_to_unicode a ^ "). " ^ term_to_unicode body ^ ")"
      | Pair (e1, e2) =>
          "\226\159\168" ^ term_to_unicode e1 ^ ", " ^ term_to_unicode e2 ^ "\226\159\169"
      | Fst e => "fst(" ^ term_to_unicode e ^ ")"
      | Snd e => "snd(" ^ term_to_unicode e ^ ")"
      | Refl x => "refl(" ^ term_to_unicode x ^ ")"
      | NatRec (p, b, s, tr) =>
          "nat_rec(" ^ term_to_unicode p ^ ", " ^ term_to_unicode b ^ ", " ^ term_to_unicode s ^ ", " ^ term_to_unicode tr ^ ")"
      | Let (x, ty, e1, e2) =>
          "let " ^ x ^ ":" ^ term_to_unicode ty ^ " = " ^ term_to_unicode e1 ^ " in " ^ term_to_unicode e2
      | App (Const "Power", x) => "\240\157\146\171(" ^ term_to_unicode x ^ ")"
      | App (Const "Union", x) => "\226\139\131(" ^ term_to_unicode x ^ ")"
      | App (Const "Inter", x) => "\226\139\130(" ^ term_to_unicode x ^ ")"
      | App (Const "Singleton", x) => "{" ^ term_to_unicode x ^ "}"
      | App (Const "DunaevPr1", x) => "pr1(" ^ term_to_unicode x ^ ")"
      | App (Const "DunaevPr2", x) => "pr2(" ^ term_to_unicode x ^ ")"
      | App (Const "Card", x) => "Card(" ^ term_to_unicode x ^ ")"
      | App (Const "CardOf", x) => "CardOf(" ^ term_to_unicode x ^ ")"
      | App (Const "Universe", x) => "universe(" ^ term_to_unicode x ^ ")"
      | App (Const "SuccOrd", x) => "SuccOrd(" ^ term_to_unicode x ^ ")"
      | App (Const "choice", x) => "choice(" ^ term_to_unicode x ^ ")"
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_unicode a ^ " \226\136\170 " ^ term_to_unicode b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_unicode a ^ " \226\136\169 " ^ term_to_unicode b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ "}"
      | App (App (Const "DunaevPair", a), b) => "(" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ ")"
      | App (App (Const "Pair", a), b) => "(" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ ")"
      | App (e1, e2) => "(" ^ term_to_unicode e1 ^ " " ^ term_to_unicode e2 ^ ")"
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
     "Constructive lambda-term proofs of propositional axiom schemas and foundational combinators.")
  else if id <= 30 then
    ("nbg-sec-2", "2. First-Order Quantification &amp; Identity Types (NBG-020&ndash;NBG-030)",
     "Dependent product (Pi), dependent sum (Sigma), and Martin-L\195\182f identity type theorems.")
  else if id <= 64 then
    ("nbg-sec-3", "3. NBG/MK Set &amp; Class Foundations, Ordinals &amp; Dunaev Pairs (NBG-031&ndash;NBG-064)",
     "Sethood, proper classes, Russell's paradox, ordinals, omega, Dunaev tagged pairs, cardinals, and Tarski universes.")
  else
    ("nbg-sec-4", "4. Extended Set-Theoretic Algebra, Families &amp; Dependent Projections (NBG-065&ndash;NBG-100)",
     "Derived theorems for unions, intersections, singletons, unordered pairs, Sigma/Pi projections, and Dunaev beta-laws.");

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
          VerifiedTheorems.Derived => ("Derived Theorem (Constructive \206\187-Proof)", "badge-theorem")
        | VerifiedTheorems.Definitional => ("Conservative Definition", "badge-def")
        | VerifiedTheorems.Axiomatic => ("Irreducible MK/NBG Axiom", "badge-axiom")
    val ver_status =
      case VerifiedTheorems.verifyTheorem th of
          VerifiedTheorems.Verified _ =>
            (if id = 3 then
               case (VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta,
                     VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta_equiv) of
                   (VerifiedTheorems.Verified _, VerifiedTheorems.Verified _) =>
                     "<span class=\"ansi-bold-green\">\226\156\148 Mechanically Type-Checked (DependentTypeChecker.check; both expanded &amp; \206\183-reduced fst forms verified equal via refl)</span>"
                 | _ => "<span class=\"ansi-bold-red\">FAILED: thm_A03 eta equivalence check</span>"
             else
               "<span class=\"ansi-bold-green\">\226\156\148 Mechanically Type-Checked (DependentTypeChecker.check)</span>")
        | VerifiedTheorems.VerificationFailed {error, ...} => "<span class=\"ansi-bold-red\">FAILED: " ^ html_escape error ^ "</span>"
    val stmt_uni = term_to_unicode stmt
    val prog_uni =
      if id = 3 then
        term_to_unicode prog ^ " \226\137\161 " ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_unicode prog
    val stmt_html = linkify_unicode_html_base "manual.html" (wrap_dual_colons (html_escape stmt_uni))
    val stmt_latex = to_latex_linked_base "manual.html" stmt_uni
    val prog_html = linkify_unicode_html_base "manual.html" (wrap_dual_colons (html_escape prog_uni))
    val prog_latex = to_latex_linked_base "manual.html" prog_uni
    val raw_ast = html_escape (DependentSyntax.termToString stmt)
  in
    "      <tr id=\"item-" ^ num_str ^ "\" class=\"external-row\">\n" ^
    "        <td class=\"external-num\"><a href=\"#item-" ^ num_str ^ "\" class=\"num-anchor\">" ^ num_str ^ "</a></td>\n" ^
    "        <td class=\"external-entity\">\n" ^
    "          <table class=\"internal-entity-table\">\n" ^
    "            <tbody>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Identifier</th>\n" ^
    "              <td class=\"field-value entry-title-cell\"><code>" ^ html_escape name ^ "</code></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Classification</th>\n" ^
    "              <td class=\"field-value\"><span class=\"badge " ^ b_class ^ "\">" ^ kind_label ^ "</span></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Statement (Type)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-unicode\">" ^ stmt_html ^ "</div>\n" ^
    "                <div class=\"formula-latex\">\\(" ^ stmt_latex ^ "\\)</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Proof Program</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-unicode\">" ^ prog_html ^ "</div>\n" ^
    "                <div class=\"formula-latex\">\\(" ^ prog_latex ^ "\\)</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">SML Kernel AST</th>\n" ^
    "              <td class=\"field-value proof-cell\"><code>" ^ raw_ast ^ "</code></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Verification</th>\n" ^
    "              <td class=\"field-value proof-cell\">" ^ ver_status ^ "</td>\n" ^
    "            </tr>\n" ^
    "            </tbody>\n" ^
    "          </table>\n" ^
    "        </td>\n" ^
    "      </tr>\n"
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
      "            <th class=\"col-entity\">NBG Formulas-as-Types Record (Vertical Field Table)</th>\n" ^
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

fun thm_to_json (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt_uni = term_to_unicode (#statement th)
    val prog_uni =
      if id = 3 then
        term_to_unicode (#proofProgram th) ^ " \226\137\161 " ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
  in
    "    {\n" ^
    "      \"id\": " ^ Int.toString id ^ ",\n" ^
    "      \"num\": \"" ^ json_escape num_str ^ "\",\n" ^
    "      \"name\": \"" ^ json_escape name ^ "\",\n" ^
    "      \"kind\": \"" ^ json_escape kind_str ^ "\",\n" ^
    "      \"statement_unicode\": \"" ^ json_escape stmt_uni ^ "\",\n" ^
    "      \"proof_unicode\": \"" ^ json_escape prog_uni ^ "\",\n" ^
    "      \"statement_ast\": \"" ^ json_escape (DependentSyntax.termToString (#statement th)) ^ "\"\n" ^
    "    }"
  end;

fun write_file path content =
  let
    val out = TextIO.openOut path
    val _ = TextIO.output (out, content)
    val _ = TextIO.closeOut out
  in
    ()
  end;

fun write_both rel_path content =
  let
    val _ = write_file ("../../obeliskproofassistant.github.io/generated/" ^ rel_path) content
    val _ = (write_file ("/botworkspace/obeliskproofassistant.github.io/generated/" ^ rel_path) content handle _ => ())
  in
    ()
  end;

val _ =
  let
    val counts = VerifiedTheorems.countProofKinds ()
    val (verified_cnt, total_cnt) = VerifiedTheorems.countVerified ()
    val stats_summary =
      Int.toString verified_cnt ^ "/" ^ Int.toString total_cnt ^ " Mechanically Type-Checked Records (" ^
      Int.toString (#derived counts) ^ " Derived Constructive Theorems, " ^
      Int.toString (#definitional counts) ^ " Conservative Definitions, " ^
      Int.toString (#axiomatic counts) ^ " Irreducible MK/NBG Axioms)."

    val grouped = group_nbg_theorems VerifiedTheorems.allTheorems
    val body_html = render_nbg_sections grouped

    fun make_page (title_str, sub_str) =
      "<!-- AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "     Source files: set_theory_prover/program/dependent_syntax.ML,\n" ^
      "                   set_theory_prover/program/dependent_eval.ML,\n" ^
      "                   set_theory_prover/program/dependent_typechecker.ML,\n" ^
      "                   set_theory_prover/program/verified_theorems.ML\n" ^
      "     Generator:    set_theory_prover/program/nbg_html_generator.ML\n" ^
      "     Regenerate:   cd /ramdisk/set_theory_prover/program && poly -q --use nbg_html_generator.ML\n" ^
      "-->\n" ^
      "<!DOCTYPE html>\n" ^
      "<html lang=\"en\">\n" ^
      "<head>\n" ^
      "  <meta charset=\"UTF-8\">\n" ^
      "  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\">\n" ^
      "  <title>" ^ title_str ^ "</title>\n" ^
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
      "      --text-primary: #f8fafc;\n" ^
      "      --text-secondary: #94a3b8;\n" ^
      "      --accent-blue: #38bdf8;\n" ^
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
      "    .header-inner { max-width: 100%; margin: 0 auto; }\n" ^
      "    .nav-bar { display: flex; gap: 0.65rem; flex-wrap: wrap; margin-bottom: 1rem; }\n" ^
      "    .nav-link {\n" ^
      "      color: var(--accent-blue);\n" ^
      "      text-decoration: none;\n" ^
      "      font-size: 0.88rem;\n" ^
      "      font-weight: 600;\n" ^
      "      padding: 0.35rem 0.75rem;\n" ^
      "      border: 1px solid rgba(56, 189, 248, 0.35);\n" ^
      "      border-radius: 6px;\n" ^
      "      background: rgba(56, 189, 248, 0.08);\n" ^
      "    }\n" ^
      "    .nav-link:hover { background: rgba(56, 189, 248, 0.2); }\n" ^
      "    h1 { margin: 0 0 0.5rem 0; font-size: 1.85rem; color: #f8fafc; }\n" ^
      "    .subtitle { color: var(--text-secondary); margin: 0 0 1.25rem 0; font-size: 0.98rem; }\n" ^
      "    .controls-bar {\n" ^
      "      display: flex; flex-wrap: wrap; gap: 1.25rem; align-items: center;\n" ^
      "      background: var(--bg-secondary); border: 1px solid var(--border-color);\n" ^
      "      padding: 0.9rem 1.25rem; border-radius: 0.75rem;\n" ^
      "    }\n" ^
      "    .control-group { display: flex; align-items: center; gap: 0.5rem; flex-wrap: wrap; }\n" ^
      "    .control-label {\n" ^
      "      font-size: 0.82rem; font-weight: 700; text-transform: uppercase;\n" ^
      "      letter-spacing: 0.05em; color: var(--text-secondary); margin-right: 0.25rem;\n" ^
      "    }\n" ^
      "    .toggle-btn {\n" ^
      "      background: var(--bg-card); color: var(--text-secondary);\n" ^
      "      border: 1px solid var(--border-color); padding: 0.45rem 0.9rem;\n" ^
      "      border-radius: 0.5rem; cursor: pointer; font-size: 0.88rem; font-weight: 600;\n" ^
      "    }\n" ^
      "    .toggle-btn.active {\n" ^
      "      background: rgba(56, 189, 248, 0.15); color: var(--accent-blue); border-color: var(--accent-blue);\n" ^
      "    }\n" ^
      "    main { max-width: 100%; margin: 1.5rem auto; padding: 0 2rem; }\n" ^
      "    .manual-section { margin-bottom: 3rem; }\n" ^
      "    .section-header h2 { font-size: 1.45rem; margin: 0 0 0.25rem 0; color: var(--accent-blue); }\n" ^
      "    .section-desc { color: var(--text-secondary); margin: 0 0 1rem 0; font-size: 0.92rem; }\n" ^
      "    .table-container {\n" ^
      "      background: var(--bg-secondary); border: 1px solid var(--border-color);\n" ^
      "      border-radius: 0.75rem; overflow-x: auto;\n" ^
      "    }\n" ^
      "    .section-external-table { width: 100%; border-collapse: collapse; text-align: left; }\n" ^
      "    .section-external-table > thead > tr > th {\n" ^
      "      background: var(--bg-card); color: var(--text-secondary); font-weight: 700;\n" ^
      "      font-size: 0.8rem; text-transform: uppercase; letter-spacing: 0.05em;\n" ^
      "      padding: 0.85rem 1rem; border-bottom: 2px solid var(--border-color);\n" ^
      "    }\n" ^
      "    .col-num { width: 110px; text-align: center; }\n" ^
      "    .external-row { border-bottom: 2px solid var(--border-color); }\n" ^
      "    .external-num {\n" ^
      "      width: 110px; vertical-align: top; text-align: center; padding: 1rem 0.75rem;\n" ^
      "      background: rgba(15, 23, 42, 0.6); border-right: 1px solid var(--border-color);\n" ^
      "      font-family: 'JetBrains Mono', monospace; font-size: 0.95rem; font-weight: 700;\n" ^
      "    }\n" ^
      "    .num-anchor {\n" ^
      "      color: var(--accent-blue); text-decoration: none; padding: 0.25rem 0.5rem;\n" ^
      "      border-radius: 4px; background: rgba(56, 189, 248, 0.1); border: 1px solid rgba(56, 189, 248, 0.25);\n" ^
      "    }\n" ^
      "    .external-entity { padding: 0; vertical-align: top; }\n" ^
      "    .internal-entity-table { width: 100%; border-collapse: collapse; }\n" ^
      "    .internal-entity-table tr { border-bottom: 1px solid rgba(51, 65, 85, 0.6); }\n" ^
      "    .internal-entity-table tr:last-child { border-bottom: none; }\n" ^
      "    .internal-entity-table th.field-name {\n" ^
      "      width: 165px; padding: 0.6rem 1rem; background: rgba(30, 41, 59, 0.45);\n" ^
      "      color: var(--text-secondary); font-size: 0.78rem; font-weight: 700;\n" ^
      "      text-transform: uppercase; letter-spacing: 0.04em;\n" ^
      "      border-right: 1px solid rgba(51, 65, 85, 0.6); vertical-align: middle;\n" ^
      "    }\n" ^
      "    .internal-entity-table td.field-value { padding: 0.65rem 1rem; vertical-align: middle; }\n" ^
      "    .entry-title-cell { font-weight: 600; color: #f8fafc; font-size: 0.98rem; }\n" ^
      "    .formula-cell { font-family: 'JetBrains Mono', monospace; font-size: 0.95rem; overflow-x: auto; }\n" ^
      "    .proof-cell { font-family: 'JetBrains Mono', monospace; font-size: 0.84rem; color: #cbd5e1; }\n" ^
      "    .badge {\n" ^
      "      display: inline-block; padding: 0.2rem 0.6rem; border-radius: 9999px;\n" ^
      "      font-size: 0.75rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em;\n" ^
      "    }\n" ^
      "    .badge-axiom { background: rgba(239, 68, 68, 0.15); color: #f87171; border: 1px solid rgba(239, 68, 68, 0.3); }\n" ^
      "    .badge-def { background: rgba(56, 189, 248, 0.15); color: #38bdf8; border: 1px solid rgba(56, 189, 248, 0.3); }\n" ^
      "    .badge-theorem { background: rgba(34, 197, 94, 0.15); color: #4ade80; border: 1px solid rgba(34, 197, 94, 0.3); }\n" ^
      "    .ansi-bold-green { color: #4ade80; font-weight: 700; }\n" ^
      "    .ansi-bold-red { color: #f87171; font-weight: 700; }\n" ^
      "    a.sym-link {\n" ^
      "      color: inherit; text-decoration: underline; text-decoration-style: dotted;\n" ^
      "      text-decoration-color: rgba(56, 189, 248, 0.55); text-underline-offset: 3px;\n" ^
      "    }\n" ^
      "    a.sym-link:hover {\n" ^
      "      background: rgba(56, 189, 248, 0.22); text-decoration-style: solid; text-decoration-color: #38bdf8;\n" ^
      "    }\n" ^
      "    .formula-unicode { display: block; }\n" ^
      "    .formula-latex { display: none; }\n" ^
      "    body.mode-unicode .formula-unicode { display: block; }\n" ^
      "    body.mode-unicode .formula-latex { display: none; }\n" ^
      "    body.mode-latex .formula-unicode { display: none; }\n" ^
      "    body.mode-latex .formula-latex { display: block; font-size: 1.05rem; }\n" ^
      "  </style>\n" ^
      "</head>\n" ^
      "<body class=\"mode-unicode\">\n" ^
      "  <header>\n" ^
      "    <div class=\"header-inner\">\n" ^
      "      <nav class=\"nav-bar\">\n" ^
      "        <a class=\"nav-link\" href=\"../index.html\">&larr; Obelisk Portal</a>\n" ^
      "        <a class=\"nav-link\" href=\"manual.html\">Complete Entity Database (1.01&ndash;5.02)</a>\n" ^
      "        <a class=\"nav-link\" href=\"variant1.html\">Variant 1 (1st-Order Kernel)</a>\n" ^
      "        <a class=\"nav-link\" href=\"variant2.html\">Variant 2 (Higher-Order NBG)</a>\n" ^
      "        <a class=\"nav-link\" href=\"proofs.html\">Verified Theorems &amp; Rules</a>\n" ^
      "        <a class=\"nav-link\" href=\"symbols.html\">Symbol &amp; Type Index</a>\n" ^
      "        <a class=\"nav-link\" href=\"nbg_library.json\">NBG JSON DB</a>\n" ^
      "        <a class=\"nav-link\" href=\"../repl.html\">Interactive REPL</a>\n" ^
      "      </nav>\n" ^
      "      <h1>" ^ title_str ^ "</h1>\n" ^
      "      <p class=\"subtitle\">" ^ sub_str ^ "<br><strong>Live Kernel Audit:</strong> " ^ stats_summary ^ "</p>\n" ^
      "      <div class=\"controls-bar\">\n" ^
      "        <div class=\"control-group\">\n" ^
      "          <span class=\"control-label\">Formula Display:</span>\n" ^
      "          <button id=\"btn-unicode\" class=\"toggle-btn active\" onclick=\"setFormatMode('unicode')\">Unicode (Default)</button>\n" ^
      "          <button id=\"btn-latex\" class=\"toggle-btn\" onclick=\"setFormatMode('latex')\">LaTeX (MathJax)</button>\n" ^
      "        </div>\n" ^
      "      </div>\n" ^
      "    </div>\n" ^
      "  </header>\n" ^
      "  <main>\n" ^
      body_html ^
      "  </main>\n" ^
      "  <script>\n" ^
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
      "</html>\n"

    val nbg_html = make_page (
      "Obelisk NBG Formulas-as-Types Library (Variant 2)",
      "Generated directly from <code>set_theory_prover/program/verified_theorems.ML</code> via <code>nbg_html_generator.ML</code>."
    )
    val v2_html = make_page (
      "Variant 2: Higher-Order / Formulas-as-Types Proof Assistant (RoqC / Dependent NBG)",
      "Formulas-as-types architecture where implications are function spaces, quantifiers are dependent products/sums (Pi/Sigma), and proofs are constructive lambda-terms checked by <code>DependentTypeChecker.check</code>."
    )
    val json_str =
      "{\n" ^
      "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/nbg_html_generator.ML from verified_theorems.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
      "  \"generator\": \"set_theory_prover/program/nbg_html_generator.ML\",\n" ^
      "  \"source\": \"set_theory_prover/program/verified_theorems.ML\",\n" ^
      "  \"total_count\": " ^ Int.toString total_cnt ^ ",\n" ^
      "  \"verified_count\": " ^ Int.toString verified_cnt ^ ",\n" ^
      "  \"derived_count\": " ^ Int.toString (#derived counts) ^ ",\n" ^
      "  \"definitional_count\": " ^ Int.toString (#definitional counts) ^ ",\n" ^
      "  \"axiomatic_count\": " ^ Int.toString (#axiomatic counts) ^ ",\n" ^
      "  \"theorems\": [\n" ^
      String.concatWith ",\n" (List.map thm_to_json VerifiedTheorems.allTheorems) ^ "\n" ^
      "  ]\n" ^
      "}\n"

    val _ = write_both "nbg_library.html" nbg_html
    val _ = write_both "variant2.html" v2_html
    val _ = write_both "nbg_library.json" json_str
    val _ = print ("Successfully generated obeliskproofassistant.github.io/generated/{nbg_library.html,variant2.html,nbg_library.json} (" ^ stats_summary ^ ")\n")
  in
    ()
  end;

val _ = OS.Process.exit(OS.Process.success);
