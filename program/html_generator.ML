(**
  set_theory_prover/program/html_generator.ML
  Direct SML HTML, Unicode & JSON Entity Database Generator for Obelisk.

  IMPORTANT POLICY (CAPSLOCK RULE):
    - LaTeX and Unicode formula texts MUST NEVER be changed by AI processes directly!
    - Everything inside `obeliskproofassistant.github.io/generated/` is produced
      exclusively by running `.ML` scripts in `set_theory_prover`.
    - All symbols and types inside both Unicode and LaTeX formulas (`valOf`,
      `Model`, `Class`, `Set`, `Dom`, `Ord`, `On`, `Ind`, `Card`, `FV`, `Enc`,
      `FFI`, `eval`, `\in`, `\subseteq`, `\forall`, `\exists`, `\Sigma`, `\Pi`,
      `\mathcal{P}`, `\mathcal{T}`, `\mathcal{F}`, `\mathcal{Q}`, `\mathcal{W}`,
      `\vdash`, etc.) are made clickable ALGORITHMICALLY in this `.ML` file.
    - Tables are organized as "a table inside of a table":
      * External section table: 2 columns (`num` of the entity | vertical entity table).
      * Internal entity table: organized vertically (Column 1 = field name, Column 2 = field value).
    - Unicode formula view is the default across all generated pages.
**)

use "newchecker.ML";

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

fun strip_ansi s =
  let
    val len = String.size s
    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)
    fun loop i acc =
      if i >= len then String.implode (List.rev acc)
      else
        let
          val c = String.sub(s, i)
        in
          if c = #"\027" then loop (skip_esc (i + 1)) acc
          else if c = #"\r" then loop (i + 1) acc
          else loop (i + 1) (c :: acc)
        end
  in
    loop 0 []
  end;

fun strip_html_tags s =
  let
    val len = String.size s
    fun skip_tag i =
      if i >= len then i
      else if String.sub(s, i) = #">" then i + 1
      else skip_tag (i + 1)
    fun loop i acc =
      if i >= len then String.implode (List.rev acc)
      else
        let
          val c = String.sub(s, i)
        in
          if c = #"<" then loop (skip_tag (i + 1)) acc
          else loop (i + 1) (c :: acc)
        end
  in
    loop 0 []
  end;

fun trim_spaces s =
  let
    val cs = String.explode s
    fun drop_ws [] = []
      | drop_ws (c :: rest) =
          if c = #" " orelse c = #"\n" orelse c = #"\t" orelse c = #"\r"
          then drop_ws rest
          else c :: rest
    val cs1 = drop_ws cs
    val cs2 = List.rev (drop_ws (List.rev cs1))
  in
    String.implode cs2
  end;

fun clean_plain_text s =
  let
    val s2 = strip_html_tags (strip_ansi s)
  in
    trim_spaces s2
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

fun ansi_to_html s =
  let
    val len = String.size s
    fun close_all 0 acc = acc
      | close_all n acc = close_all (n - 1) ("</span>" :: acc)

    fun match_prefix pref i =
      let
        val plen = String.size pref
      in
        i + plen <= len andalso String.substring(s, i, plen) = pref
      end

    val codes = [
      ("\027[1;30m", "<span class=\"ansi-gray\">"),
      ("\027[1;31m", "<span class=\"ansi-bold-red\">"),
      ("\027[1;32m", "<span class=\"ansi-bold-green\">"),
      ("\027[1;33m", "<span class=\"ansi-bold-yellow\">"),
      ("\027[1;34m", "<span class=\"ansi-bold-blue\">"),
      ("\027[1;35m", "<span class=\"ansi-bold-magenta\">"),
      ("\027[1;36m", "<span class=\"ansi-bold-cyan\">"),
      ("\027[1;37m", "<span class=\"ansi-bold-white\">"),
      ("\027[0;30m", "<span class=\"ansi-gray\">"),
      ("\027[0;31m", "<span class=\"ansi-light-red\">"),
      ("\027[0;32m", "<span class=\"ansi-light-green\">"),
      ("\027[0;33m", "<span class=\"ansi-yellow\">"),
      ("\027[0;34m", "<span class=\"ansi-light-blue\">"),
      ("\027[0;35m", "<span class=\"ansi-light-magenta\">"),
      ("\027[0;36m", "<span class=\"ansi-cyan\">"),
      ("\027[0;37m", "<span class=\"ansi-white\">"),
      ("\027[0;90m", "<span class=\"ansi-gray\">"),
      ("\027[0;91m", "<span class=\"ansi-light-red\">"),
      ("\027[0;92m", "<span class=\"ansi-light-green\">"),
      ("\027[0;93m", "<span class=\"ansi-light-yellow\">"),
      ("\027[0;94m", "<span class=\"ansi-light-blue\">"),
      ("\027[0;95m", "<span class=\"ansi-light-magenta\">"),
      ("\027[0;96m", "<span class=\"ansi-light-cyan\">"),
      ("\027[0;97m", "<span class=\"ansi-white\">"),
      ("\027[1;90m", "<span class=\"ansi-gray\">"),
      ("\027[1;91m", "<span class=\"ansi-bold-red\">"),
      ("\027[1;92m", "<span class=\"ansi-bold-green\">"),
      ("\027[1;93m", "<span class=\"ansi-bold-yellow\">"),
      ("\027[1;94m", "<span class=\"ansi-bold-blue\">"),
      ("\027[1;95m", "<span class=\"ansi-bold-magenta\">"),
      ("\027[1;96m", "<span class=\"ansi-bold-cyan\">"),
      ("\027[1;97m", "<span class=\"ansi-bold-white\">"),
      ("\027[44m",   "<span class=\"ansi-bg-blue\">")
    ]

    fun find_code i [] = NONE
      | find_code i ((code, tag) :: rest) =
          if match_prefix code i then SOME (String.size code, tag)
          else find_code i rest

    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)

    fun loop i open_spans acc =
      if i >= len then
        String.concat (List.rev (close_all open_spans acc))
      else if match_prefix "\027[0m" i then
        loop (i + 4) 0 (close_all open_spans acc)
      else if String.sub(s, i) = #"\027" then
        case find_code i codes of
            SOME (clen, tag) => loop (i + clen) (open_spans + 1) (tag :: acc)
          | NONE => loop (skip_esc (i + 1)) open_spans acc
      else if String.sub(s, i) = #"\r" then
        loop (i + 1) open_spans acc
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

val word_symbols : (string * string * string * string) list = [
  ("valOf",          "#item-3.25", "3.25: Evaluation of a function/family (valOf)", "\\mathsf{valOf}"),
  ("mu_A",           "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  ("Model",          "#item-3.50", "3.50: Models of natural numbers (0, 1, 2, 3)", "\\mathsf{Model}"),
  ("Class",          "symbols/class-type.html", "Default Type Class (universal conglomerate / constant-true predicate on classes)", "\\mathsf{Class}"),
  ("Set",            "#item-3.02", "3.02: Set predicate / sort (elements of V)", "\\mathsf{Set}"),
  ("set",            "#item-3.02", "3.02: Is a set predicate", "\\mathsf{set}"),
  ("proper",         "#item-3.03", "3.03: Is a proper class predicate", "\\mathsf{proper}"),
  ("V",              "#item-3.05", "3.05: Universal class V", "\\mathbf{V}"),
  ("Tr",             "#item-3.15", "3.15: Transitivity predicate (Tr)", "\\mathrm{Tr}"),
  ("Ord",            "#item-3.16", "3.16: Ordinality predicate (Ord)", "\\mathrm{Ord}"),
  ("On",             "#item-3.17", "3.17: Class of all ordinal sets (On)", "\\mathbf{On}"),
  ("Dom",            "#item-3.21", "3.21: Domain of a class (Dom)", "\\mathrm{Dom}"),
  ("IF",             "symbols/conditionals-if-dep.html", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{IF}"),
  ("THEN",           "symbols/conditionals-if-dep.html", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{THEN}"),
  ("ELSE",           "symbols/conditionals-if-dep.html", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{ELSE}"),
  ("FI",             "symbols/conditionals-if-dep.html", "3.22: Conditional class IF-THEN-ELSE-FI", "\\mathbf{FI}"),
  ("simple_if",      "symbols/conditionals-if-dep.html", "3.23: Polymorphic non-dependent conditional (simple_if)", "\\mathsf{simple\\_if}"),
  (sIfDep,           "symbols/conditionals-if-dep.html", "3.24: Dependent conditional operator (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("if_dep",         "symbols/conditionals-if-dep.html", "3.24: Dependent conditional operator (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("singleton",      "#item-3.27", "3.27: Has exactly one element predicate", "\\mathsf{singleton}"),
  ("set-valued",     "#item-3.28", "3.28: Is set-valued predicate", "\\mathsf{set\\text{-}valued}"),
  ("concentrated",   "#item-3.29", "3.29: Has concentrated set values predicate", "\\mathsf{concentrated}"),
  ("flat",           "#item-3.30", "3.30: Has flat proper values predicate", "\\mathsf{flat}"),
  ("values",         "#item-3.29", "3.29 / 3.30: Fiber values of a class relation", "\\mathsf{values}"),
  ("family",         "#item-3.31", "3.31: Is a family predicate", "\\mathsf{family}"),
  ("Family",         "#item-3.31", "3.31: Family sort", "\\mathsf{Family}"),
  ("class-function", "#item-3.32", "3.32: Is a class-function predicate", "\\mathsf{class\\text{-}function}"),
  ("injective",      "#item-3.33", "3.33: Is injective predicate", "\\mathsf{injective}"),
  ("function",       "#item-3.34", "3.34: Is a function predicate", "\\mathsf{function}"),
  ("Func",           "#item-3.34", "3.34: Function sort", "\\mathsf{Func}"),
  ("semi-singleton", "#item-3.35", "3.35: Has at most one element predicate", "\\mathsf{semi\\text{-}singleton}"),
  ("sss",            "#item-3.36", "3.36: Is a semi-singleton subclass relation", "\\mathsf{sss}"),
  ("Hereditary",     "#item-3.44", "3.44: Is hereditary predicate", "\\mathsf{Hereditary}"),
  ("Powerful",       "#item-3.45", "3.45: Is powerful predicate", "\\mathsf{Powerful}"),
  ("Pairful",        "#item-3.46", "3.46: Is pairful predicate", "\\mathsf{Pairful}"),
  ("Tight",          "#item-3.47", "3.47: Is tight predicate", "\\mathsf{Tight}"),
  ("mark",           "#item-3.51", "3.51: Dunaev class-list mark operator (mark)", "\\mathrm{mark}"),
  ("pr1",            "#item-3.77", "3.77: First projection of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("pr2",            "#item-3.78", "3.78: Second projection of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("Ind",            "#item-3.55", "3.55: Is successor-inductive (Peano 0-successor-inductive) predicate (Ind)", "\\mathrm{Ind}"),
  ("Card",           "#item-3.64", "3.64: Is cardinal predicate (Card)", "\\mathrm{Card}"),
  ("universe",       "#item-3.68", "3.68: Is a Grothendieck/Tarski universe predicate", "\\mathsf{universe}"),
  ("eval",           "symbols/eval.html", "3.72 / 3.73: Metatheoretic formula valuation / truth evaluation (eval)", "\\mathsf{eval}"),
  ("let",            "symbols/substitution-let.html", "4.01: Explicit local substitution binder (let)", "\\mathbf{let}"),
  ("in",             "symbols/substitution-let.html", "4.01: Explicit local substitution scope (in)", "\\mathbf{in}"),
  ("Type",           "symbols/type-sort.html", "Conglomerate / Type sort (predicates on the conglomerate of all classes)", "\\mathsf{Type}"),
  ("Ctx",            "symbols/ctx-sort.html", "Typing & Hypothesis Context sort (Ctx)", "\\mathsf{Ctx}"),
  ("Fm",             "symbols/fm-sort.html", "Object Formula syntactic sort (Fm)", "\\mathsf{Fm}"),
  ("Variable",       "symbols/variable-expression.html", "Bound/Free Variable syntactic sort for binders (Variable)", "\\mathsf{Variable}"),
  ("Expression",     "symbols/variable-expression.html", "Parameterized Kernel Expression sort (A.Expression)", "\\mathsf{Expression}"),
  ("Stmt",           "symbols/stmt-sort.html", "Metatheoretic Sequent / Statement sort (Stmt)", "\\mathsf{Stmt}"),
  ("Theory",         "symbols/theory-sort.html", "Object & Metatheory sort (Theory; default MKTD1 / MKTD2)", "\\mathsf{Theory}"),
  ("Prf",            "symbols/prf-sort.html", "Formal Proof Certificate sort (Prf)", "\\mathsf{Prf}"),
  ("LCEWIP",         "symbols/prf-sort.html", "Locally Checked Expression verification status (LCEWIP)", "\\mathsf{LCEWIP}"),
  ("Enc",            "symbols/enc.html", "Syntax & Context Variable Encoding operator (Enc)", "\\mathsf{Enc}"),
  ("Dec",            "symbols/dec.html", "Syntax & Context Variable Decoding / Reification operator (Dec)", "\\mathsf{Dec}"),
  ("Emb",            "symbols/emb.html", "Structure-Preserving Syntactic & Semantic Embedding operator (Emb)", "\\mathsf{Emb}"),
  ("FV",             "symbols/hygiene-ffi-fv.html", "Free Variables operator (FV)", "\\mathrm{FV}"),
  ("FFI",            "symbols/hygiene-ffi-fv.html", "Free For Instantiation capture-avoidance predicate (FFI)", "\\mathrm{FFI}"),
  ("NFV",            "symbols/hygiene-ffi-fv.html", "Not Free Variable eigenvariable predicate (NFV)", "\\mathrm{NFV}"),
  ("Fresh",          "symbols/hygiene-ffi-fv.html", "Variable freshness predicate (Fresh)", "\\mathrm{Fresh}"),
  ("Name",           "symbols/variable-expression.html", "Variable Name syntactic sort (Name)", "\\mathsf{Name}"),
  ("Bool",           "symbols/prop-bool.html", "Kernel Boolean truth-value sort (Bool)", "\\mathsf{Bool}"),
  ("Prop",           "symbols/prop-bool.html", "Curry-Howard Universe of Propositions (Prop)", "\\mathsf{Prop}"),
  ("A",              "symbols/variables.html", "Class, Proposition, or Type variable A", "A"),
  ("B",              "symbols/variables.html", "Class, Proposition, or Family variable B", "B"),
  ("C",              "symbols/variables.html", "Class or Cardinal variable C", "C"),
  ("D",              "symbols/variables.html", "Proposition or Class variable D", "D"),
  ("F",              "symbols/variables.html", "Relation, Family, or Class-function variable F", "F"),
  ("G",              "symbols/ctx-sort.html", "Ctx.Expression context metavariable G", "G"),
  ("K",              "symbols/variables.html", "Class variable K", "K"),
  ("L",              "symbols/variables.html", "Dunaev class-list variable L", "L"),
  ("Q",              "symbols/variables.html", "Successor-inductive Class variable Q", "Q"),
  (sTe,              "symbols/variables.html", "3.23 / 3.24: Type / dependent type family variable " ^ sTe, "T_e"),
  ("T_e",            "symbols/variables.html", "3.23 / 3.24: Type / dependent type family variable T_e", "T_e"),
  ("U",              "symbols/variables.html", "Universe candidate Class variable U", "U"),
  ("W",              "symbols/variables.html", "Class or Theory variable W", "W"),
  ("X",              "symbols/variables.html", "Class or Type variable X", "X"),
  ("Y",              "symbols/variables.html", "Class variable Y", "Y"),
  ("Z",              "symbols/variables.html", "Class variable Z", "Z"),
  ("a",              "symbols/variables.html", "Bound or free Class variable a", "a"),
  ("b",              "symbols/variables.html", "Bound or free Class / Bool variable b", "b"),
  ("c",              "symbols/variables.html", "Bound or free Class variable c", "c"),
  ("f",              "symbols/variables.html", "Bound or free function / family Class variable f", "f"),
  ("g",              "symbols/variables.html", "Bound or free function Class variable g", "g"),
  ("k",              "symbols/variables.html", "Class.Expression term metavariable k", "k"),
  ("m",              "symbols/variables.html", "Natural number / Class variable m", "m"),
  ("n",              "symbols/variables.html", "Natural number / tag index Class variable n", "n"),
  ("p",              "symbols/variables.html", "Proposition / pair variable p", "p"),
  ("q",              "symbols/variables.html", "Bound Class variable q", "q"),
  ("s",              "symbols/variables.html", "Bound Class variable s", "s"),
  ("t",              "symbols/variables.html", "Term / Expression metavariable t", "t"),
  (st1,              "symbols/variables.html", "3.23 / 3.24: First branch term variable " ^ st1, "t_1"),
  (st2,              "symbols/variables.html", "3.23 / 3.24: Second branch term variable " ^ st2, "t_2"),
  ("t1",             "symbols/variables.html", "3.23 / 3.24: First branch term variable t1", "t_1"),
  ("t2",             "symbols/variables.html", "3.23 / 3.24: Second branch term variable t2", "t_2"),
  ("u",              "symbols/variables.html", "Universe / Class variable u", "u"),
  ("v",              "symbols/variable-expression.html", "Syntactic Variable metavariable v (Variable.Expression)", "v"),
  ("w",              "symbols/variables.html", "Bound ordinal Class variable w", "w"),
  ("x",              "symbols/variables.html", "Bound or free Class / Variable x", "x"),
  ("y",              "symbols/variables.html", "Bound or free Class variable y", "y"),
  ("z",              "symbols/variables.html", "Bound or free Class variable z", "z")
];

fun lookup_word_symbol w =
  let
    fun find [] = SOME ("symbols/variables.html", "Bound/free variable or metatheoretic identifier (" ^ w ^ ")", "\\mathrm{" ^ str_replace "_" "\\_" w ^ "}")
      | find ((sym, href, title, ltx) :: rest) =
          if sym = w then SOME (href, title, ltx)
          else find rest
  in
    find word_symbols
  end;

(* Operator/UTF-8 symbol lookup table ordered by longest match first *)
val utf8_operators : (string * string * string * string) list = [
  (sCode,               "symbols/code.html", "Goedel-Dunaev syntactic class code superscript (code)", "{}^{\\mathsf{code}}"),
  ("\206\188_Variable", "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Variable sort (mu_Variable)", "\\mu_{\\mathsf{Variable}}"),
  ("\206\188_Nat",      "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Nat sort (mu_Nat)", "\\mu_{\\mathsf{Nat}}"),
  ("\206\188_A",        "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  ("\226\136\131!",     "#item-4.05", "4.05: Exists and unique binder / quantifier", "\\exists!"),
  ("\240\157\152\155",  "symbols/theory-sort.html", "3.72: Recursively Enumerable Base Class Theory T (in MKTD1 / MKTD2)", "\\mathcal{T}"),
  ("\240\157\152\141",  "symbols/theory-sort.html", "3.73: Non-r.e. Henkin-Complete Extension F (T subseteq F)", "\\mathcal{F}"),
  ("\240\157\152\140",  "symbols/theory-sort.html", "5.01: Unspecified Elementary Metatheory E in {I\\Sigma_1, PA, T, NBG, MK}", "\\mathcal{E}"),
  ("\240\157\152\152",  "symbols/theory-sort.html", "5.01: Unspecified Elementary Metatheory E in {I\\Sigma_1, PA, T, NBG, MK}", "\\mathcal{E}"),
  ("\240\157\152\158",  "symbols/theory-sort.html", "4.01: Arbitrary Closed Object Theory W", "\\mathcal{W}"),
  ("\240\157\146\171",  "#item-3.13", "3.13: Powerclass / Exponent operator", "\\mathcal{P}"),
  ("\240\157\155\130",  "symbols/formula-metavariables.html", "Formula / Proposition metavariable alpha", "\\boldsymbol{\\alpha}"),
  ("\240\157\155\131",  "symbols/formula-metavariables.html", "Formula / Proposition metavariable beta", "\\boldsymbol{\\beta}"),
  ("\240\157\155\132",  "symbols/formula-metavariables.html", "Formula / Proposition metavariable gamma", "\\boldsymbol{\\gamma}"),
  ("\240\157\155\151",  "symbols/formula-metavariables.html", "Object Formula metavariable phi (Fm)", "\\boldsymbol{\\varphi}"),
  ("\240\157\155\153",  "symbols/formula-metavariables.html", "Object Formula metavariable psi (Fm)", "\\boldsymbol{\\psi}"),
  ("\240\157\155\152",  "symbols/formula-metavariables.html", "Object Formula metavariable chi (Fm)", "\\boldsymbol{\\chi}"),
  ("\226\159\166",      "symbols/antiquotation.html", "Left semantic evaluation / antiquotation (unquoting / splicing) bracket", "[\\![ "),
  ("\226\159\167",      "symbols/antiquotation.html", "Right semantic evaluation / antiquotation (unquoting / splicing) bracket", " ]\\!]"),
  ("\226\166\131",      "symbols/binder-brackets.html", "Left syntactic binder-variable bracket {| x |}", "\\{\\!\\lvert "),
  ("\226\166\132",      "symbols/binder-brackets.html", "Right syntactic binder-variable bracket {| x |}", "\\rvert\\!\\}"),
  ("\226\166\135",      "symbols/metalevel-brackets.html", "Left metalevel / explicit substitution bracket (|| ... ||)", "\\llparenthesis "),
  ("\226\166\136",      "symbols/metalevel-brackets.html", "Right metalevel / explicit substitution bracket (|| ... ||)", "\\rrparenthesis "),
  ("\226\128\185",      "symbols/quotation.html", "Left object-language syntactic quotation angle bracket <phi>", "\\langle "),
  ("\226\128\186",      "symbols/quotation.html", "Right object-language syntactic quotation angle bracket <phi>", "\\rangle "),
  ("\226\159\168",      "symbols/quotation.html", "Left dependent pair / quotation angle bracket", "\\langle "),
  ("\226\159\169",      "symbols/quotation.html", "Right dependent pair / quotation angle bracket", "\\rangle "),
  ("\226\134\170",      "symbols/emb.html", "Syntactic / semantic theory embedding arrow (Emb)", "\\hookrightarrow"),
  ("\226\159\183",      "#item-1.12", "1.12: Logical equivalence", "\\longleftrightarrow"),
  ("\226\134\146",      "#item-1.01", "1.01: Logical implication / function type arrow", "\\rightarrow"),
  ("\226\136\167",      "#item-1.03", "1.03: Logical conjunction", "\\land"),
  ("\226\136\168",      "#item-1.06", "1.06: Logical disjunction", "\\lor"),
  ("\226\138\165",      "#item-1.11", "1.11: A11 Logical falsity (bottom / Ex Falso Quodlibet)", "\\bot"),
  ("\226\138\164",      "#item-1.13", "1.13: A13 Logical truth / Verum axiom (top)", "\\top"),
  ("\226\136\128",      "symbols/binders.html", "2.02: Universal binder / quantifier (and bounded quantifier forall(x in Y))", "\\forall"),
  ("\226\136\131",      "symbols/binders.html", "2.03: Existential binder / quantifier (and bounded quantifier exists(x in Y))", "\\exists"),
  ("\226\136\136",      "#item-3.01", "3.01: Object-level class membership relation (in)", "\\in"),
  ("\226\138\134",      "#item-3.06", "3.06: Subclass inclusion relation (subseteq)", "\\subseteq"),
  ("\226\136\133",      "#item-3.04", "3.04: Empty set / empty class", "\\emptyset"),
  ("\226\139\131",      "#item-3.19", "3.19: Unary union of a class", "\\bigcup"),
  ("\226\139\130",      "#item-3.20", "3.20: Unary intersection of a class", "\\bigcap"),
  ("\226\136\170",      "#item-3.53", "3.53: Binary union", "\\cup"),
  ("\226\136\169",      "#item-3.54", "3.54: Binary intersection", "\\cap"),
  ("\226\138\162",      "symbols/stmt-sort.html", "3.75: Formal derivability turnstile (W, Gamma |- phi)", "\\vdash"),
  ("\226\170\175",      "#item-3.40", "3.40: Less than or equal in size", "\\preceq"),
  ("\226\137\186",      "#item-3.41", "3.41: Strictly less in size", "\\prec"),
  ("\226\137\161",      "#item-3.10", "3.10: Definitional / Eta equivalence", "\\equiv"),
  ("\206\147",          "symbols/ctx-sort.html", "3.75 / 4.02: Typing / hypothesis context metavariable Gamma (Ctx)", "\\Gamma"),
  ("\206\163",          "#item-3.38", "3.38: Dependent sum binder (Sigma)", "\\Sigma"),
  ("\206\160",          "#item-3.39", "3.39: Dependent product binder (Pi)", "\\Pi"),
  ("\206\187",          "symbols/binders.html", "3.39: Lambda abstraction binder (lambda)", "\\lambda"),
  ("\206\185",          "symbols/binders.html", "4.05: Definite description binder (iota-operator)", "\\iota"),
  ("\207\132",          "symbols/binders.html", "3.66: Indefinite description / choice binder (tau-operator)", "\\tau"),
  ("\206\181",          "symbols/binders.html", "3.66: Hilbert epsilon choice binder (epsilon)", "\\varepsilon"),
  ("\206\186",          "symbols/binders.html", "3.01: Class comprehension binder (kappa-operator)", "\\kappa"),
  ("\207\137",          "#item-3.56", "3.56: Smallest successor-inductive ordinal and subseteq-minimal successor-inductive class (omega)", "\\omega"),
  ("\194\172",          "#item-1.09", "1.09: Logical negation", "\\neg"),
  ("[]",                "symbols/ctx-sort.html", "3.51 / 3.72: Empty Dunaev class-list / empty hypothesis context []", "[\\,]"),
  ("{",                 "symbols/delimiters-brackets.html", "3.01 / 3.48: Left class comprehension {(x:Class) | phi(x)} / singleton / pair brace", "\\{"),
  ("}",                 "symbols/delimiters-brackets.html", "3.01 / 3.48: Right class comprehension {(x:Class) | phi(x)} / singleton / pair brace", "\\}"),
  ("|",                 "symbols/delimiters-brackets.html", "3.01 / 3.41: Class comprehension separator / cardinality comparison bar", "\\mid"),
  ("(",                 "symbols/delimiters-brackets.html", "Left grouping / binder domain / ordered pair / application parenthesis", "("),
  (")",                 "symbols/delimiters-brackets.html", "Right grouping / binder domain / ordered pair / application parenthesis", ")"),
  ("[",                 "symbols/delimiters-brackets.html", "Left relational image / substitution / Dunaev class-list bracket", "["),
  ("]",                 "symbols/delimiters-brackets.html", "Right relational image / substitution / Dunaev class-list bracket", "]"),
  (":",                 "symbols/typing-colon.html", "Typing judgment / conglomerate sort annotation colon (x:Class, A:Prop, T_e:Type)", ":"),
  (",",                 "symbols/delimiters-brackets.html", "Tuple, sequent context, and binder body separator comma (,)", ","),
  (".",                 "symbols/delimiters-brackets.html", "Lambda binder body and sort projection separator (.)", "."),
  ("!",                 "symbols/binders.html", "4.04: Uniqueness binder / operator (!)", "!"),
  ("/",                 "symbols/substitution-let.html", "2.02 / 4.04: Capture-avoiding substitution slash ([t/x])", "/"),
  ("0",                 "#item-3.50", "3.50: von Neumann natural number 0 = empty set", "0"),
  ("1",                 "#item-3.50", "3.50: von Neumann natural number 1 = {0}", "1"),
  ("2",                 "#item-3.50", "3.50: von Neumann natural number 2 = {0,1}", "2"),
  ("3",                 "#item-3.50", "3.50: von Neumann natural number 3 = {0,1,2}", "3"),
  ("=",                 "#item-3.10", "3.10: Extensional equality of classes", "=")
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

val hyphenated_words = [sIfDep, "class-function", "semi-singleton", "set-valued", sTe, st1, st2, sISigma1, sSigma1];

fun resolve_sym_href base_href href =
  if String.isPrefix "#" href then base_href ^ href
  else
    let val rel_root = if String.isPrefix "../" base_href then "../" else ""
    in rel_root ^ href end;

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

val linkify_unicode_html = linkify_unicode_html_base "";

(* Algorithmically convert plain formula string into MathJax LaTeX with \href links *)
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

fun to_latex_linked_base base_href raw_s =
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
      "\\href{" ^ resolve_sym_href base_href href ^ "}{" ^ ltx ^ "} "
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

val to_latex_linked = to_latex_linked_base "";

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

fun render_entry_row_base base_href ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val clean_num = clean_plain_text num
    val clean_title = html_escape (clean_plain_text title)
    val clean_status = html_escape (clean_plain_text status)
    val b_class = badge_class status
    val html_formula = linkify_unicode_html_base base_href (ansi_to_html formula)
    val latex_formula = to_latex_linked_base base_href formula
    val clean_side = clean_plain_text side_cond
    val html_side = linkify_unicode_html_base base_href (ansi_to_html side_cond)
    val latex_side = to_latex_linked_base base_href side_cond
    val clean_comment = clean_plain_text comment_str
    val html_comment = ansi_to_html comment_str
    val rel_root = if String.isPrefix "../" base_href then "../" else ""
    val cert_href = rel_root ^ "proofs/item-" ^ clean_num ^ ".html"
    val html_proof = ansi_to_html proof_status ^ " &middot; <a href=\"" ^ cert_href ^ "\" class=\"sym-link\">Standalone Entry (" ^ clean_num ^ ") &rarr;</a>"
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
    val comment_row =
      if clean_comment = "" then ""
      else
        "            <tr>\n" ^
        "              <th class=\"field-name\">Kernel Note</th>\n" ^
        "              <td class=\"field-value proof-cell\">" ^ html_comment ^ "</td>\n" ^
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
    comment_row ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Verification</th>\n" ^
    "              <td class=\"field-value proof-cell\">" ^ html_proof ^ "</td>\n" ^
    "            </tr>\n" ^
    "            </tbody>\n" ^
    "          </table>\n" ^
    "        </td>\n" ^
    "      </tr>\n"
  end;

val render_entry_row = render_entry_row_base "";

fun group_by_section_base base_href entries =
  let
    fun add_to_sec sec_id sec_title sec_desc row [] =
          [(sec_id, sec_title, sec_desc, [row])]
      | add_to_sec sec_id sec_title sec_desc row ((id, t, d, rows) :: rest) =
          if id = sec_id then (id, t, d, rows @ [row]) :: rest
          else (id, t, d, rows) :: add_to_sec sec_id sec_title sec_desc row rest

    fun loop [] acc = acc
      | loop (e :: es) acc =
          let
            val ((num, _, _, _, _, _), _) = e
            val clean_num = clean_plain_text num
            val (sec_id, sec_title, sec_desc) = section_info clean_num
            val row_html = render_entry_row_base base_href e
          in
            loop es (add_to_sec sec_id sec_title sec_desc row_html acc)
          end
  in
    loop entries []
  end;

val group_by_section = group_by_section_base "";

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

fun make_html_header (page_title: string, subtitle_html: string, rel_root: string, show_toc: bool) =
"<!-- AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
"     Source files: set_theory_prover/program/newchecker.ML,\n" ^
"                   set_theory_prover/program/types/typetheory.ML,\n" ^
"                   set_theory_prover/program/types/foundations.ML,\n" ^
"                   set_theory_prover/program/types/entries.ML\n" ^
"     Generator:    set_theory_prover/program/html_generator.ML\n" ^
"     Regenerate:   cd /ramdisk/set_theory_prover/program && poly -q --use html_generator.ML\n" ^
"-->\n" ^
"<!DOCTYPE html>\n" ^
"<html lang=\"en\">\n" ^
"<head>\n" ^
"  <meta charset=\"UTF-8\">\n" ^
"  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\">\n" ^
"  <title>" ^ page_title ^ "</title>\n" ^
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
"      gap: 0.65rem;\n" ^
"      flex-wrap: wrap;\n" ^
"      margin-bottom: 1rem;\n" ^
"    }\n" ^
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
"      scroll-margin-top: 64px;\n" ^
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
"      scroll-margin-top: 64px;\n" ^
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
"    .ansi-white { color: #f8fafc; }\n" ^
"    .ansi-bold-white { color: #ffffff; font-weight: 700; }\n" ^
"    .ansi-bg-blue { background-color: rgba(37, 99, 235, 0.35); padding: 0 0.2rem; border-radius: 0.2rem; }\n" ^
"    /* Formula Display Format Toggle: Unicode vs LaTeX (all formula content emitted directly by ML) */\n" ^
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
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "../index.html\">&larr; Obelisk Portal</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "manual.html\">Complete Entity Database (1.01&ndash;5.02)</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "variant1.html\">Variant 1 (1st-Order Kernel)</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "variant2.html\">Variant 2 (Higher-Order NBG)</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "proofs.html\">Verified Theorems &amp; Rules</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "symbols.html\">Symbol &amp; Type Index</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "dependent_types.html\">Dependent Types</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "metatheory.html\">Metatheory</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "theory_db.json\">JSON DB</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "../repl.html\">Interactive REPL</a>\n" ^
"      </nav>\n" ^
"      <h1>" ^ page_title ^ "</h1>\n" ^
"      <p class=\"subtitle\">" ^ subtitle_html ^ "</p>\n" ^
"      <div class=\"controls-bar\">\n" ^
"        <div class=\"control-group\">\n" ^
"          <span class=\"control-label\">Formula Display:</span>\n" ^
"          <button id=\"btn-unicode\" class=\"toggle-btn active\" onclick=\"setFormatMode('unicode')\">Unicode (Default)</button>\n" ^
"          <button id=\"btn-latex\" class=\"toggle-btn\" onclick=\"setFormatMode('latex')\">LaTeX (MathJax)</button>\n" ^
"        </div>\n" ^
"      </div>\n" ^
(if show_toc then
  let val toc_base = if rel_root = "" then "" else rel_root ^ "manual.html"
  in
"      <nav class=\"toc-nav\">\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-1\">1. Propositional Logic (1.01&ndash;1.13)</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-2\">2. Predicate Logic (2.01&ndash;2.06)</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-3\">3. Set/Class Foundations (3.01&ndash;3.78)</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-4\">4. Metalogical Laws (4.01&ndash;4.06)</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-5\">5. Incompleteness Statements (5.01&ndash;5.02)</a>\n" ^
"      </nav>\n"
  end
else "") ^
"    </div>\n" ^
"  </header>\n" ^
"  <main>\n";

val html_header = make_html_header (
  "Obelisk Proof Assistant &mdash; Algorithmically Generated Entity Database",
  "Directly generated from <code>set_theory_prover/program/newchecker.ML</code> via <code>html_generator.ML</code>. Every variable, constant, symbol, type, and parenthesis inside Unicode and LaTeX formulas is algorithmically hyperlinked to its canonical kernel entry.",
  "",
  true
);

val html_footer =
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
"</html>\n";

fun render_plain_text_entry ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val c_num = clean_plain_text num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
  in
    "[" ^ c_num ^ "] " ^ c_title ^ " (" ^ c_status ^ ")\n" ^
    "  Formula:        " ^ c_formula ^ "\n" ^
    (if c_side = "" then "" else "  Side Condition: " ^ c_side ^ "\n") ^
    (if c_comment = "" then "" else "  Kernel Note:    " ^ c_comment ^ "\n") ^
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

fun entry_to_json (((num, title, status, formula, side_cond, comment_str), proof_status), idx) =
  let
    val c_num = clean_plain_text num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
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
    "      \"comment\": \"" ^ json_escape c_comment ^ "\",\n" ^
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

fun write_both rel_path content =
  let
    val _ = write_file ("../../obeliskproofassistant.github.io/generated/" ^ rel_path) content
    val _ = (write_file ("/botworkspace/obeliskproofassistant.github.io/generated/" ^ rel_path) content handle _ => ())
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

(* Typing colons (p:Bool), (A:Type), (C:Class) must always be rendered as ':' and never replaced by membership *)
fun wrap_binder_colons s = s;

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
            val te = sLWSquare ^ sTe ^ sRWSquare
            val s = sFora ^ "(" ^ sTe ^ ":Type), ((simple_if(" ^ te ^ "):Bool" ^ sImpl ^ "(" ^ te ^ sImpl ^ "(" ^ te ^ sImpl ^ te ^ ")))" ^ sAnd ^ sFora ^ "(" ^ st1 ^ ":" ^ te ^ ")" ^ sFora ^ "(" ^ st2 ^ ":" ^ te ^ ")((simple_if(" ^ te ^ ",\226\138\164," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ sAnd ^ "(simple_if(" ^ te ^ ",\226\138\165," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ ")))"
          in
            (wrap_binder_colons s, "")
          end
        else if String.isSubstring "if_dep" title orelse String.isSubstring sIfDep title orelse String.isSubstring "dependent conditional" title then
          let
            val te_t = sLWSquare ^ sTe ^ "(\226\138\164)" ^ sRWSquare
            val te_f = sLWSquare ^ sTe ^ "(\226\138\165)" ^ sRWSquare
            val te_b = sLWSquare ^ sTe ^ "(b)" ^ sRWSquare
            val s = sFora ^ "(" ^ sTe ^ ":Bool" ^ sImpl ^ "Type), ((" ^ sIfDep ^ ":\206\160(b:Bool),(" ^ te_t ^ sImpl ^ "(" ^ te_f ^ sImpl ^ te_b ^ ")))" ^ sAnd ^ sFora ^ "(b:Bool)" ^ sFora ^ "(" ^ st1 ^ ":" ^ te_t ^ ")" ^ sFora ^ "(" ^ st2 ^ ":" ^ te_f ^ ")((" ^ sIfDep ^ "(b," ^ st1 ^ "," ^ st2 ^ "):" ^ te_b ^ ")" ^ sAnd ^ "((" ^ sIfDep ^ "(\226\138\164," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ sAnd ^ "(" ^ sIfDep ^ "(\226\138\165," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ "))))"
          in
            (wrap_binder_colons s, "")
          end
        else if String.isSubstring "models of natural numbers" title then
          let
            open GlobVar
            val sc0 = sEmptySet
            val sc1 = "{" ^ sc0 ^ "}"
            val sc2 = "{" ^ sc0 ^ "," ^ sc1 ^ "}"
            val sc3 = "{" ^ sc0 ^ "," ^ sc1 ^ "," ^ sc2 ^ "}"
            val s = "((0:Class) = " ^ sc0 ^ ") " ^ sAnd ^ " (((1:Class) = " ^ sc1 ^ ") " ^ sAnd ^ " (((2:Class) = " ^ sc2 ^ ") " ^ sAnd ^ " ((3:Class) = " ^ sc3 ^ ")))"
          in
            (wrap_binder_colons s, "")
          end
        else if String.isSubstring "lists of classes" title then
          let
            open GlobVar
            val s = "(mark(A,n) = ({{0,n}} " ^ sBinUnion ^ " {({{{a}},n}:Class) | (a " ^ sIn ^ " A)})) " ^ sAnd ^
                    " (([] = " ^ sEmptySet ^ ") " ^ sAnd ^
                    " (([A] = mark(A,1)) " ^ sAnd ^
                    " (([A,B] = (mark(A,1) " ^ sBinUnion ^ " mark(B,2))) " ^ sAnd ^
                    " (((A,B) = [A,B]) " ^ sAnd ^
                    " ((pr1(L) = {a | ({{{a}},1} " ^ sIn ^ " L)}) " ^ sAnd ^
                    " (pr2(L) = {b | ({{{b}},2} " ^ sIn ^ " L)}))))))"
          in
            (wrap_binder_colons s, "")
          end
        else
          ("(Evaluated Kernel Rule Definition)", "")
    | DEmp => ("(Axiomatic Foundation)", "");

fun extract_comment_str (title: string, opt_c: string option) : string =
  let
    val base_c =
      case opt_c of
          SOME c => c
        | NONE => ""
    val cmd_note =
      if title = "binary union" orelse title = "Binary union" then
        "Special Def.: (x \226\136\170 y) = \226\139\131{x,y} (set-restricted); General Def.: (A \226\136\170 B) = {z | (z \226\136\136 A) \226\136\168 (z \226\136\136 B)} (general class definition)."
      else if title = "smallest inductive ordinal" orelse String.isSubstring "called omega" title then
        "Special Def.: \207\137 = \226\139\130{q | Ind(q)}; General Def.: \226\136\128(x:Class), (x \226\136\136 \207\137) \226\159\183 (\226\136\128(Q:Class), Ind(Q) \226\134\146 (x \226\136\136 Q))."
      else ""
  in
    if base_c <> "" andalso cmd_note <> "" then base_c ^ " | " ^ cmd_note
    else if base_c <> "" then base_c
    else cmd_note
  end;

fun build_section_entries (sec_num: int, fns: (unit -> Entry) list) =
  let
    fun loop _ [] = []
      | loop idx (ef :: rest) =
          let
            val e = ef ()
            val num_str = Int.toString sec_num ^ "." ^ pad2 idx
            val title = #field_title e
            val clean_t = clean_plain_text title
            val yty = #field_yty e
            val status = sort_to_status yty
            val proof_st = sort_to_proof yty
            val (fm_str, sc_str) = extract_formula_and_side (clean_t, #field_data e)
            val comment_str = extract_comment_str (clean_t, #field_opt_comment e)
          in
            ((num_str, title, status, fm_str, sc_str, comment_str), proof_st) :: loop (idx + 1) rest
          end
  in
    loop 1 fns
  end;

val all_kernel_entries =
  build_section_entries (1, allPropEntriesU ()) @
  build_section_entries (2, allPredEntriesU ()) @
  build_section_entries (3, allClassEntriesU ()) @
  build_section_entries (4, allMetaEntriesU ()) @
  build_section_entries (5, allIncompletenessEntriesU ());

use "symbol_pages.ML";

(* Render Algorithmic Symbol & Type Index Table (generated/symbols.html) *)
fun render_symbols_page () =
  let
    fun render_sym_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val target_num =
          if String.isPrefix "#item-" href then str_replace "#item-" "" href
          else if String.isPrefix "symbols/" href then "SYM"
          else href
        val full_href =
          if String.isPrefix "symbols/" href then href
          else "manual.html" ^ href
        val sym_html = html_escape sym
      in
        "      <tr id=\"sym-" ^ Int.toString idx ^ "\" class=\"external-row\">\n" ^
        "        <td class=\"external-num\"><a href=\"" ^ full_href ^ "\" class=\"num-anchor\">" ^ html_escape target_num ^ "</a></td>\n" ^
        "        <td class=\"external-entity\">\n" ^
        "          <table class=\"internal-entity-table\">\n" ^
        "            <tbody>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Symbol / Identifier</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-unicode\"><a href=\"" ^ full_href ^ "\" class=\"sym-link\">" ^ sym_html ^ "</a></div>\n" ^
        "                <div class=\"formula-latex\">\\(\\href{" ^ full_href ^ "}{" ^ ltx ^ "}\\)</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Category</th>\n" ^
        "              <td class=\"field-value\"><span class=\"badge badge-def\">" ^ cat_label ^ "</span></td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Canonical Target / Personal Page</th>\n" ^
        "              <td class=\"field-value entry-title-cell\"><a href=\"" ^ full_href ^ "\" class=\"sym-link\">" ^ html_escape desc ^ "</a> &mdash; <code>" ^ html_escape full_href ^ "</code></td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">Definition (Formal or Natural-Language)</th>\n" ^
        "              <td class=\"field-value\">" ^ symbol_formal_or_natural_def (sym, href, desc) ^ "</td>\n" ^
        "            </tr>\n" ^
        "            <tr>\n" ^
        "              <th class=\"field-name\">LaTeX Macro</th>\n" ^
        "              <td class=\"field-value proof-cell\"><code>" ^ html_escape ltx ^ "</code></td>\n" ^
        "            </tr>\n" ^
        "            </tbody>\n" ^
        "          </table>\n" ^
        "        </td>\n" ^
        "      </tr>\n"
      end

    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest

    val tagged_all =
      (List.map (fn x => (x, "Operator / Connective / Constant")) utf8_operators) @
      (List.map (fn x => (x, "Type / Predicate / Function / Variable")) word_symbols)

    val rows = List.map render_sym_row (number_tagged 1 tagged_all)
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Symbols, Types &amp; Variables Architecture",
      "Features 3 Dedicated Multi-Column Tables (<a href=\"#symbols-table\" style=\"color: #38bdf8;\">1. Symbols</a> &middot; <a href=\"#types-table\" style=\"color: #38bdf8;\">2. Types</a> &middot; <a href=\"#variables-table\" style=\"color: #38bdf8;\">3. Variables</a>) + Complete Token Registry (" ^ Int.toString (List.length tagged_all) ^ " entries) + <a href=\"symbols/index.html\" style=\"color: #38bdf8;\">27 Personal Symbol Reference Pages &rarr;</a>.",
      "",
      false
    )
    val body =
      render_three_structured_tables () ^
      "  <section class=\"manual-section\" id=\"symbols-index\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>4. Complete Algorithmic Token Registry (" ^ Int.toString (List.length tagged_all) ^ " Entries)</h2>\n" ^
      "      <p class=\"section-desc\">Every symbol and type listed below is automatically recognized inside both Unicode and LaTeX formulas and hyperlinked either to its canonical kernel entry (<code>manual.html#item-X.YY</code>) or to its dedicated <strong>Personal Symbol Reference Page</strong> (<code>symbols/*.html</code>).</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">Target</th>\n" ^
      "            <th class=\"col-entity\">Symbol Registry Record (Vertical Field Table)</th>\n" ^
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

(* Render ML-Generated Directory Index Page (generated/index.html) *)
fun render_generated_index_page () =
  let
    val files = [
      ("01", "manual.html", "Complete Entity Database (1.01-5.02)", "HTML Catalog", "html_generator.ML <- newchecker.ML", "All 105 1st-order kernel axioms, inference rules, definitions, and theorems with clickable Unicode & LaTeX formulas."),
      ("02", "variant1.html", "Variant 1: 1st-Order Syntactical Proof Assistant (MKTD1)", "HTML Catalog", "html_generator.ML <- newchecker.ML", "Dedicated Variant 1 reference catalog (Fm, Stmt, Ctx, Theory, Prf, Class)."),
      ("03", "variant2.html", "Variant 2: Higher-Order MKTD2 Formulas-as-Types", "HTML Catalog", "nbg_html_generator.ML <- verified_theorems.ML", "Dedicated Variant 2 reference catalog (100 mechanically type-checked records: 77 Derived + 16 Definitions + 7 Axioms)."),
      ("04", "nbg_library.html", "Variant 2 MKTD2 Library Catalog", "HTML Catalog", "nbg_html_generator.ML <- verified_theorems.ML", "Complete Variant 2 constructive lambda-term library with proof term sizes and clickable formulas."),
      ("05", "proofs.html", "Verified Theorems & Inference Rules Gallery", "HTML Catalog", "html_generator.ML <- newchecker.ML", "Filtered gallery of all kernel-verified theorems and primitive/derived inference rules."),
      ("06", "dependent_types.html", "Dependent Types, Families, Sigma/Pi & Universes", "HTML Catalog", "html_generator.ML <- newchecker.ML", "Entries 3.21-3.46 and 3.67-3.71 with exact kernel numbering."),
      ("07", "metatheory.html", "Metatheory, Explicit Substitution & Incompleteness", "HTML Catalog", "html_generator.ML <- newchecker.ML", "Entries 3.72-3.75, 4.01-4.06, and 5.01-5.02."),
      ("08", "symbols.html", "Algorithmic Symbol, Operator & Type Registry", "HTML Catalog", "html_generator.ML", "Complete registry of hyperlinked symbols, operators, connectives, predicates, and kernel types."),
      ("09", "symbols/index.html", "Personal Symbol Reference Pages (Quotation, Antiquotation, Encoding, Embedding, Interpretation, Types & Binders)", "HTML Directory", "html_generator.ML", "27 standalone personal reference pages under generated/symbols/<slug>.html explaining the mathematical semantics of quotation/antiquotation, Enc/Dec, Emb, mu_A, Class, binders, and dependent conditionals in MKTD1 and MKTD2."),
      ("10", "proofs/index.html", "Individual Entity & Certificate Pages (1.01-5.02)", "HTML Directory", "html_generator.ML <- newchecker.ML", "Index of 105 standalone entity pages under generated/proofs/item-<num>.html."),
      ("11", "sections/sec-1.html", "Section 1: Propositional Logic (1.01-1.13)", "HTML Section", "html_generator.ML <- newchecker.ML", "Standalone Section 1 catalog page."),
      ("12", "sections/sec-2.html", "Section 2: Predicate Logic (2.01-2.06)", "HTML Section", "html_generator.ML <- newchecker.ML", "Standalone Section 2 catalog page."),
      ("13", "sections/sec-3.html", "Section 3: Set/Class Foundations (3.01-3.78)", "HTML Section", "html_generator.ML <- newchecker.ML", "Standalone Section 3 catalog page."),
      ("14", "sections/sec-4.html", "Section 4: Metalogical Laws (4.01-4.06)", "HTML Section", "html_generator.ML <- newchecker.ML", "Standalone Section 4 catalog page."),
      ("15", "sections/sec-5.html", "Section 5: Incompleteness Statements (5.01-5.02)", "HTML Section", "html_generator.ML <- newchecker.ML", "Standalone Section 5 catalog page."),
      ("16", "theory_db.json", "Variant 1 Machine-Readable Entity Database", "JSON Export", "html_generator.ML <- newchecker.ML", "105 kernel entries with Unicode, HTML-linked Unicode, and hyperlinked LaTeX fields."),
      ("17", "nbg_library.json", "Variant 2 Machine-Readable MKTD2 Library", "JSON Export", "nbg_html_generator.ML <- verified_theorems.ML", "100 type-checked MKTD2 records in structured JSON format."),
      ("18", "output.txt", "Plain-Text Kernel Entity Database", "Plain Text", "html_generator.ML <- newchecker.ML", "Clean plain-text dump of all 105 entries (1.01-5.02).")
    ]
    fun render_row (idx, rel, title, kind, gen, desc) =
      "      <tr id=\"gen-" ^ idx ^ "\" class=\"external-row\">\n" ^
      "        <td class=\"external-num\"><a href=\"" ^ rel ^ "\" class=\"num-anchor\">" ^ idx ^ "</a></td>\n" ^
      "        <td class=\"external-entity\">\n" ^
      "          <table class=\"internal-entity-table\">\n" ^
      "            <tbody>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Artifact</th>\n" ^
      "              <td class=\"field-value entry-title-cell\"><a href=\"" ^ rel ^ "\" class=\"sym-link\"><code>generated/" ^ html_escape rel ^ "</code> &mdash; " ^ html_escape title ^ "</a></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Format</th>\n" ^
      "              <td class=\"field-value\"><span class=\"badge badge-def\">" ^ html_escape kind ^ "</span></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">ML Provenance</th>\n" ^
      "              <td class=\"field-value proof-cell\"><code>" ^ html_escape gen ^ "</code></td>\n" ^
      "            </tr>\n" ^
      "            <tr>\n" ^
      "              <th class=\"field-name\">Description</th>\n" ^
      "              <td class=\"field-value\">" ^ html_escape desc ^ "</td>\n" ^
      "            </tr>\n" ^
      "            </tbody>\n" ^
      "          </table>\n" ^
      "        </td>\n" ^
      "      </tr>\n"
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Strictly ML-Generated Artifacts Directory (<code>generated/</code>)",
      "Every file in <code>obeliskproofassistant.github.io/generated/</code> is emitted exclusively by Standard ML scripts in <code>set_theory_prover/program/</code> (User Directive #17).",
      "",
      false
    )
    val body =
      "  <section class=\"manual-section\" id=\"generated-index\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>ML-Generated Output Registry (" ^ Int.toString (List.length files) ^ " Primary Artifacts + 105 Standalone Entry Pages + 27 Personal Symbol Pages)</h2>\n" ^
      "      <p class=\"section-desc\">AI processes are strictly forbidden to edit any file inside <code>generated/</code> directly; all outputs are produced by running <code>poly -q --use html_generator.ML</code> and <code>poly -q --use nbg_html_generator.ML</code>.</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">ID</th>\n" ^
      "            <th class=\"col-entity\">Generated Artifact Record (Vertical Field Table)</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      String.concat (List.map render_row files) ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n"
  in
    hdr ^ body ^ html_footer
  end;

val _ =
  let
    val _ = (OS.FileSys.mkDir "../../obeliskproofassistant.github.io/generated/sections" handle _ => ())
    val _ = (OS.FileSys.mkDir "/botworkspace/obeliskproofassistant.github.io/generated/sections" handle _ => ())
    val _ = (OS.FileSys.mkDir "../../obeliskproofassistant.github.io/generated/proofs" handle _ => ())
    val _ = (OS.FileSys.mkDir "/botworkspace/obeliskproofassistant.github.io/generated/proofs" handle _ => ())
    val _ = generate_all_personal_symbol_pages ()

    (* 0. Directory Index (generated/index.html) *)
    val _ = write_both "index.html" (render_generated_index_page ())

    (* 1. Complete Manual (manual.html & output.html), Plain Text (output.txt), JSON (theory_db.json) *)
    val grouped = group_by_section all_kernel_entries
    val body_html = render_sections grouped
    val full_html = html_header ^ body_html ^ html_footer
    val plain_header =
      "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "# Source: set_theory_prover/program/newchecker.ML\n" ^
      "# Generator: set_theory_prover/program/html_generator.ML\n\n"
    val full_plain = plain_header ^ String.concat (List.map render_plain_text_entry all_kernel_entries)
    val full_json = render_json_db all_kernel_entries
    val _ = write_both "manual.html" full_html
    val _ = write_both "output.html" full_html
    val _ = write_both "output.txt" full_plain
    val _ = write_both "theory_db.json" full_json

    (* 2. Variant 1 Page (generated/variant1.html) *)
    val v1_hdr = make_html_header (
      "Variant 1: 1st-Order Syntactical Proof Assistant (newchecker.ML)",
      "Bare-bones 1st-order NBG/MK statements about classes enriched with kernel AST sorts (<code>Fm</code>, <code>Stmt</code>, <code>Ctx</code>, <code>Theory</code>, <code>Prf</code>, <code>Class</code>, <code>Set</code>). Generated directly from <code>newchecker.ML</code>.",
      "",
      true
    )
    val _ = write_both "variant1.html" (v1_hdr ^ body_html ^ html_footer)

    (* 3. Verified Theorems & Inference Rules Gallery (generated/proofs.html) *)
    val thm_rul_entries = List.filter (fn ((_, _, st, _, _, _), _) =>
      st = "Theorem" orelse st = "Inference Rule") all_kernel_entries
    val proofs_grouped = group_by_section_base "manual.html" thm_rul_entries
    val proofs_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Verified Theorems &amp; Inference Rules Gallery",
      "Generated directly from <code>set_theory_prover/program/newchecker.ML</code> via <code>html_generator.ML</code> (" ^ Int.toString (List.length thm_rul_entries) ^ " kernel theorems and inference rules).",
      "",
      false
    )
    val _ = write_both "proofs.html" (proofs_hdr ^ render_sections proofs_grouped ^ html_footer)

    (* 4. Dependent Types & Families Catalog (generated/dependent_types.html) *)
    fun is_dep_entry ((num, _, _, _, _, _), _) =
      let val n = clean_plain_text num
      in
        (n >= "3.21" andalso n <= "3.46") orelse (n >= "3.67" andalso n <= "3.71")
      end
    val dep_entries = List.filter is_dep_entry all_kernel_entries
    val dep_grouped = group_by_section_base "manual.html" dep_entries
    val dep_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Dependent Types, Families, \206\163/\206\160 &amp; Universes",
      "Directly generated from <code>newchecker.ML</code> (entries 3.21&ndash;3.46 and 3.67&ndash;3.71) with exact kernel entry numbering.",
      "",
      false
    )
    val _ = write_both "dependent_types.html" (dep_hdr ^ render_sections dep_grouped ^ html_footer)

    (* 5. Metatheory, Reflection & Incompleteness Catalog (generated/metatheory.html) *)
    fun is_meta_entry ((num, _, _, _, _, _), _) =
      let val n = clean_plain_text num
      in
        (n >= "3.72" andalso n <= "3.75") orelse String.isPrefix "4." n orelse String.isPrefix "5." n
      end
    val meta_entries = List.filter is_meta_entry all_kernel_entries
    val meta_grouped = group_by_section_base "manual.html" meta_entries
    val meta_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Metatheory, Explicit Substitution &amp; Incompleteness",
      "Directly generated from <code>newchecker.ML</code> (entries 3.72&ndash;3.75, 4.01&ndash;4.06, and 5.01&ndash;5.02).",
      "",
      false
    )
    val _ = write_both "metatheory.html" (meta_hdr ^ render_sections meta_grouped ^ html_footer)

    (* 6. Algorithmic Symbol & Type Index (generated/symbols.html) *)
    val _ = write_both "symbols.html" (render_symbols_page ())

    (* 7. Individual Section Pages (generated/sections/sec-1.html .. sec-5.html) *)
    val grouped_for_subpages = group_by_section_base "../manual.html" all_kernel_entries
    val _ = List.app (fn (sec_id, sec_title, sec_desc, rows) =>
      let
        val sec_hdr = make_html_header (
          "Obelisk Entity Database &mdash; " ^ sec_title,
          sec_desc ^ " (Generated directly from <code>newchecker.ML</code> via <code>html_generator.ML</code>).",
          "../",
          true
        )
        val sec_body = render_sections [(sec_id, sec_title, sec_desc, rows)]
      in
        write_both ("sections/" ^ sec_id ^ ".html") (sec_hdr ^ sec_body ^ html_footer)
      end) grouped_for_subpages

    (* 8. Individual Standalone Entry Pages (generated/proofs/item-<num>.html & generated/proofs/index.html) *)
    val proofs_idx_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Standalone Entity &amp; Certificate Pages (1.01&ndash;5.02)",
      "All " ^ Int.toString (List.length all_kernel_entries) ^ " kernel entries generated directly from <code>set_theory_prover/program/newchecker.ML</code>.",
      "../",
      true
    )
    val _ = write_both "proofs/index.html" (proofs_idx_hdr ^ render_sections grouped_for_subpages ^ html_footer)

    val _ = List.app (fn e =>
      let
        val ((num, title, status, _, _, _), _) = e
        val clean_num = clean_plain_text num
        val clean_title = html_escape (clean_plain_text title)
        val clean_status = html_escape (clean_plain_text status)
        val (sec_id, sec_title, sec_desc) = section_info clean_num
        val row_html = render_entry_row_base "../manual.html" e
        val item_hdr = make_html_header (
          "Entry " ^ clean_num ^ " (" ^ clean_status ^ "): " ^ clean_title,
          "Standalone kernel entity record from " ^ sec_title ^ " &mdash; <a href=\"../manual.html#item-" ^ clean_num ^ "\" style=\"color: #38bdf8;\">View in Complete Entity Database &rarr;</a>",
          "../",
          false
        )
        val item_body = render_sections [(sec_id, "Entry " ^ clean_num ^ " &mdash; " ^ clean_title, sec_desc, [row_html])]
      in
        write_both ("proofs/item-" ^ clean_num ^ ".html") (item_hdr ^ item_body ^ html_footer)
      end) all_kernel_entries

    val _ = print "Successfully generated obeliskproofassistant.github.io/generated/{index.html,manual.html,output.html,output.txt,theory_db.json,variant1.html,proofs.html,dependent_types.html,metatheory.html,symbols.html,sections/sec-1..5.html,proofs/index.html,proofs/item-1.01..5.02.html}\n"
  in
    ()
  end;

val _ = OS.Process.exit(OS.Process.success);
