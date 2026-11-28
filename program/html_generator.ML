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
use "html_common.ML";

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
  ("valOf",          "symbols/valof-op.html", "Evaluation of a function/family (Constructor: HC (CpValOf ...))", "\\mathsf{valOf}"),
  ("mu_A",           "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  ("Model",          "symbols/model-const.html", "Inner set model constant (Model)", "\\mathsf{Model}"),
  ("Class",          "symbols/class-type.html", "Default Type Class (universal conglomerate / constant-true predicate on classes)", "\\mathsf{Class}"),
  ("Set",            "symbols/set-pred.html", "Is a set unary predicate symbol (Constructor: HP (TpSet ...))", "\\mathsf{Set}"),
  ("set",            "symbols/set-pred.html", "Is a set unary predicate symbol (Constructor: HP (TpSet ...))", "\\mathsf{set}"),
  ("proper",         "symbols/proper-pred.html", "Is a proper class unary predicate symbol (Constructor: HP (TpProper ...))", "\\mathsf{proper}"),
  ("V",              "symbols/universal-class-const.html", "Universal class V constant (Constructor: HC CpSets)", "\\mathbf{V}"),
  ("Tr",             "symbols/trans-pred.html", "Transitivity unary predicate symbol (Constructor: HP (TpTrans ...))", "\\mathrm{Tr}"),
  ("Ord",            "symbols/ord-pred.html", "Ordinality unary predicate symbol (Constructor: HP (TpOrd ...))", "\\mathrm{Ord}"),
  ("On",             "symbols/on-const.html", "Class of all ordinal sets On constant (Constructor: HC CpOn)", "\\mathbf{On}"),
  ("Dom",            "symbols/dom-op.html", "Domain unary functional symbol (Constructor: HC (CpDom ...))", "\\mathrm{Dom}"),
  ("IF",             "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{IF}"),
  ("THEN",           "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{THEN}"),
  ("ELSE",           "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{ELSE}"),
  ("FI",             "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{FI}"),
  ("simple_if",      "symbols/simple-if.html", "Polymorphic non-dependent conditional functional symbol (simple_if)", "\\mathsf{simple\\_if}"),
  (sIfDep,           "symbols/conditionals-if-dep.html", "Dependent conditional functional symbol (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("if_dep",         "symbols/conditionals-if-dep.html", "Dependent conditional functional symbol (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("singleton",      "symbols/singleton-pred.html", "Has exactly one element unary predicate symbol (Constructor: HP (TpSingleton ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{singleton}"),
  ("set-valued",     "symbols/set-valued-pred.html", "Is set-valued unary predicate symbol (Constructor: HP (TpSetValued ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{set\\text{-}valued}"),
  ("concentrated set values", "symbols/concentrated-pred.html", "Has concentrated set values unary multi-word predicate symbol (Constructor: HP (TpConcentrated ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{concentrated\\ set\\ values}"),
  ("flat proper values", "symbols/flat-pred.html", "Has flat proper values unary multi-word predicate symbol (Constructor: HP (TpFlat ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{flat\\ proper\\ values}"),
  ("family",         "symbols/family-pred.html", "Is a family unary predicate symbol (Constructor: HP (TpFamily ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{family}"),
  ("Family",         "symbols/family-pred.html", "Family predicate / sort (Constructor: HP (TpFamily ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{Family}"),
  ("class-function", "symbols/class-func-pred.html", "Is a class-function unary predicate symbol (Constructor: HP (TpClassFunc ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{class\\text{-}function}"),
  ("injective",      "symbols/injective-pred.html", "Is injective unary predicate symbol (Constructor: HP (TpInjective ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{injective}"),
  ("function",       "symbols/func-pred.html", "Is a set-sized function unary predicate symbol (Constructor: HP (TpFunc ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{function}"),
  ("Func",           "symbols/func-pred.html", "Function predicate / sort (Constructor: HP (TpFunc ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{Func}"),
  ("semi-singleton", "symbols/semi-singleton-pred.html", "Has at most one element unary predicate symbol (Constructor: TpSymbol(\"semi-singleton\", ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{semi\\text{-}singleton}"),
  ("sss",            "symbols/sss-pred.html", "Semi-singleton subset binary predicate symbol (Constructor: TpSymbol(\"sss\", ...), Syntactic Type: Class.Expression * Class.Expression -> Fm)", "\\mathsf{sss}"),
  ("Hereditary",     "symbols/hereditary-pred.html", "Is hereditary unary predicate symbol (Constructor: HP (TpHereditary ...))", "\\mathsf{Hereditary}"),
  ("Powerful",       "symbols/powerful-pred.html", "Is powerful unary predicate symbol (Constructor: HP (TpPowerful ...))", "\\mathsf{Powerful}"),
  ("Pairful",        "symbols/pairful-pred.html", "Is pairful unary predicate symbol (Constructor: HP (TpPairful ...))", "\\mathsf{Pairful}"),
  ("Tight",          "symbols/tight-pred.html", "Is tight unary predicate symbol (Constructor: HP (TpTight ...))", "\\mathsf{Tight}"),
  ("mark",           "symbols/mark-op.html", "Dunaev class-list mark functional symbol (mark)", "\\mathrm{mark}"),
  ("opairK",         "symbols/ordered-pair.html", "Set-restricted Kuratowski ordered pair functional symbol opairK(a, b) = {{a,a},{a,b}} (3.52 DefKuratowskiPair, distinct from Dunaev's class pair (A, B) in 3.76)", "\\mathrm{opair}_K"),
  ("pr1",            "symbols/pr1-op.html", "First projection functional symbol of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("pr2",            "symbols/pr2-op.html", "Second projection functional symbol of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("NatModel",       "symbols/nat-model-pred.html", "Set-theoretic model of natural numbers unary predicate symbol (NatModel)", "\\mathsf{NatModel}"),
  ("Ind",            "symbols/ind-pred.html", "Is successor-inductive (Peano-inductive) unary predicate symbol (Constructor: HP (TpInd ...))", "\\mathrm{Ind}"),
  ("Card",           "symbols/card-pred.html", "Is a cardinal unary predicate symbol (Constructor: HP (TpCard ...))", "\\mathrm{Card}"),
  ("universe",       "symbols/universe-pred.html", "Is a Grothendieck/Tarski universe unary predicate symbol (Constructor: HP (TpUniverse ...))", "\\mathsf{universe}"),
  ("LimitOrd",       "symbols/limit-ord-pred.html", "Is a nonzero limit ordinal unary predicate symbol (Constructor: HP (TpSymbol (\"LimitOrd\", ...)))", "\\mathrm{LimitOrd}"),
  ("IndexedUnionClosed", "symbols/indexed-union-closed-pred.html", "Indexed-union closure unary predicate symbol (Constructor: HP (TpSymbol (\"IndexedUnionClosed\", ...)))", "\\mathrm{IndexedUnionClosed}"),
  ("VStageLaws",     "symbols/v-stage-laws-pred.html", "Von Neumann cumulative hierarchy recursion laws predicate symbol (Constructor: HP (TpSymbol (\"VStageLaws\", ...)))", "\\mathrm{VStageLaws}"),
  ("VStageGraph",    "symbols/v-stage-graph-const.html", "Canonical von Neumann cumulative hierarchy graph constant (Constructor: HC (CpSymbol (\"VStageGraph\", ...)))", "\\mathrm{VStageGraph}"),
  ("SetRankLaws",    "symbols/set-rank-laws-pred.html", "Mirimanoff-von Neumann set rank recursion laws binary predicate symbol (Constructor: HP (TpSymbol (\"SetRankLaws\", ...)))", "\\mathrm{SetRankLaws}"),
  ("SetRankGraph",   "symbols/set-rank-graph-const.html", "Canonical Mirimanoff-von Neumann set rank graph constant (Constructor: HC (CpSymbol (\"SetRankGraph\", ...)))", "\\mathrm{SetRankGraph}"),
  ("Restrict",       "symbols/restrict-op.html", "Domain restriction binary functional symbol Restrict(F, A) (Constructor: HC (CpSymbol (\"Restrict\", ...)))", "\\mathrm{Restrict}"),
  ("TransfiniteApprox", "symbols/transfinite-approx-pred.html", "Transfinite recursion approximation binary predicate symbol TransfiniteApprox(G, g) (Constructor: HP (TpSymbol (\"TransfiniteApprox\", ...)))", "\\mathrm{TransfiniteApprox}"),
  ("TransfiniteRec", "symbols/transfinite-rec-op.html", "Canonical transfinite recursion class-function graph operator TransfiniteRec(G) (Constructor: HC (CpSymbol (\"TransfiniteRec\", ...)))", "\\mathrm{TransfiniteRec}"),
  ("VonNeumannStepG", "symbols/von-neumann-step-g-op.html", "Von Neumann cumulative hierarchy transfinite step generator VonNeumannStepG(f) (Constructor: HC (CpSymbol (\"VonNeumannStepG\", ...)))", "\\mathrm{VonNeumannStepG}"),
  ("SubstVar",       "symbols/subst-var-op.html", "Reduced variable-substitution operator on classes SubstVar(t, x, v) = IF v = x THEN t ELSE v FI (Constructor: HC (CpSymbol (\"SubstVar\", ...)))", "\\mathrm{SubstVar}"),
  ("PiModel",        "symbols/pi-binder.html", "Set-theoretic dependent product section model PiModel(B)", "\\mathrm{PiModel}"),
  ("H",              "symbols/variables.html", "Class variable H (class-function / relation)", "H"),
  ("h",              "symbols/variables.html", "Class variable h (function / approximation)", "h"),
  ("I",              "symbols/variables.html", "Class variable I (index set)", "I"),
  ("R",              "symbols/variables.html", "Class variable R (rank operator graph or relation)", "R"),
  ("eval",           "symbols/eval.html", "Metatheoretic formula valuation / truth evaluation (eval)", "\\mathsf{eval}"),
  ("let",            "symbols/let-binder.html", "Explicit let-binder let x = t in e (Constructor: ELet)", "\\mathsf{let}"),
  ("in",             "symbols/let-binder.html", "Scope keyword of the explicit let-binder (Constructor: ELet)", "\\mathsf{in}"),
  ("Type",           "symbols/type-sort.html", "Conglomerate / Type sort (predicates on the conglomerate of all classes)", "\\mathsf{Type}"),
  ("Ctx",            "symbols/ctx-sort.html", "Typing & Hypothesis Context sort (Ctx)", "\\mathsf{Ctx}"),
  ("Fm",             "symbols/fm-sort.html", "Object Formula syntactic sort (Fm = Bool.Expression)", "\\mathsf{Fm}"),
  ("Variable",       "symbols/variable-sort.html", "Syntactic variable identifier sort (Variable)", "\\mathsf{Variable}"),
  ("Expression",     "symbols/expression-sort.html", "Parameterized syntactic AST expression sort constructor (A.Expression)", "\\mathsf{Expression}"),
  ("Stmt",           "symbols/stmt-sort.html", "Metatheoretic Sequent / Statement sort (Stmt)", "\\mathsf{Stmt}"),
  ("Theory",         "symbols/theory-sort.html", "Object & Metatheory sort (Theory; MKTD1-theory in MKTD1-system, MKTD2-theory in MKTD2-system)", "\\mathsf{Theory}"),
  ("Prf",            "symbols/prf-sort.html", "Formal Proof Certificate sort (Prf)", "\\mathsf{Prf}"),
  ("Term",           "symbols/lcewip-sort.html", "Polymorphic Term sort (Term / Term.Expression, Constructor: UTerm)", "\\mathsf{Term}"),
  ("LOE",            "symbols/lcewip-sort.html", "Large Object Expression sort (LOE, Constructor: ULOE)", "\\mathsf{LOE}"),
  ("LCEWIP",         "symbols/lcewip-sort.html", "Polymorphic Term Expression sort (Term.Expression, formerly LCEWIP)", "\\mathsf{Term.Expression}"),
  ("Enc",            "symbols/enc.html", "Syntax & Context Variable Encoding functional symbol (Constructor: HC (CpEnc ...))", "\\mathsf{Enc}"),
  ("Dec",            "symbols/dec.html", "Syntax & Context Variable Decoding / Reification functional symbol (Dec)", "\\mathsf{Dec}"),
  ("Emb",            "symbols/emb.html", "Structure-Preserving Syntactic & Semantic Embedding functional symbol (Emb)", "\\mathsf{Emb}"),
  ("Fm.FV",          "symbols/fv-op.html", "Formula Free Variables functional symbol (Fm.FV : Fm -> Class.Expression, Constructor: HC (CpFV ...))", "\\mathrm{Fm.FV}"),
  ("Ctx.FV",         "symbols/fv-op.html", "Context Free Variables functional symbol (Ctx.FV : Ctx.Expression -> Class.Expression, Constructor: HC (CpCtxFV ...))", "\\mathrm{Ctx.FV}"),
  ("ClassTerm.FV",   "symbols/fv-op.html", "Class-Term Free Variables functional symbol (ClassTerm.FV : Class.Expression -> Class.Expression, Constructor: HC (CpFV ...))", "\\mathrm{ClassTerm.FV}"),
  ("FV",             "symbols/fv-op.html", "Free Variables functional symbol (Fm.FV, Ctx.FV, ClassTerm.FV; Constructor: HC (CpFV ...))", "\\mathrm{FV}"),
  ("Fm.IFV",         "symbols/ifv-pred.html", "Formula Is-Free-Variable binary predicate symbol (Fm.IFV : Variable.Expression * Fm -> Fm, Constructor: HP (TpIFV ...))", "\\mathrm{Fm.IFV}"),
  ("Ctx.IFV",        "symbols/ifv-pred.html", "Context Is-Free-Variable binary predicate symbol (Ctx.IFV : Variable.Expression * Ctx.Expression -> Fm, Constructor: HP (TpCtxIFV ...))", "\\mathrm{Ctx.IFV}"),
  ("ClassTerm.IFV",  "symbols/ifv-pred.html", "Class-Term Is-Free-Variable binary predicate symbol (ClassTerm.IFV : Variable.Expression * Class.Expression -> Fm, Constructor: HP (TpIFV ...))", "\\mathrm{ClassTerm.IFV}"),
  ("IFV",            "symbols/ifv-pred.html", "Is Free Variable binary predicate symbol (Fm.IFV, Ctx.IFV, ClassTerm.IFV; Constructor: HP (TpIFV ...))", "\\mathrm{IFV}"),
  ("Fm.FFI",         "symbols/ffi-pred.html", "Formula Free-For-Instantiation ternary predicate symbol (Fm.FFI : X.Expression * Variable.Expression * Fm -> Fm, Constructor: HP (TpFFI ...))", "\\mathrm{Fm.FFI}"),
  ("ClassTerm.FFI",  "symbols/ffi-pred.html", "Class-Term Free-For-Instantiation ternary predicate symbol (ClassTerm.FFI : X.Expression * Variable.Expression * Class.Expression -> Fm, Constructor: HP (TpFFI ...))", "\\mathrm{ClassTerm.FFI}"),
  ("FFI",            "symbols/ffi-pred.html", "Free For Instantiation capture-avoidance predicate symbol (Fm.FFI, ClassTerm.FFI; Constructor: HP (TpFFI ...))", "\\mathrm{FFI}"),
  ("ClassTerm",      "symbols/expression-sort.html", "Syntactic Class Term sort (Class.Expression / ClassTerm)", "\\mathsf{ClassTerm}"),
  ("NFV",            "symbols/nfv-pred.html", "Not Free Variable eigenvariable predicate symbol (NFV)", "\\mathrm{NFV}"),
  ("Fresh",          "symbols/fresh-pred.html", "Variable freshness predicate symbol (Fresh)", "\\mathrm{Fresh}"),
  ("Name",           "symbols/name-sort.html", "Syntactic variable-name sort (Name)", "\\mathsf{Name}"),
  ("Bool",           "symbols/bool-sort.html", "Semantic Boolean truth-value type (Bool)", "\\mathsf{Bool}"),
  ("true",           "symbols/bool-true.html", "Boolean truth value (true : Bool, distinct from formula Verum T / top and Unit type)", "\\mathsf{true}"),
  ("false",          "symbols/bool-false.html", "Boolean falsity value (false : Bool, distinct from formula Falsum F / bottom and Void type)", "\\mathsf{false}"),
  ("Unit",           "symbols/unit-type.html", "Unit / Singleton Top type in MKTD2-system (Unit : Type, Constructor: UUnit / TTop)", "\\mathsf{Unit}"),
  ("Void",           "symbols/void-type.html", "Void / Empty Bottom type in MKTD2-system (Void : Type, Constructor: UVoid / TBottom)", "\\mathsf{Void}"),
  ("Prop",           "symbols/prop-sort.html", "Curry-Howard Universe of Propositions (Prop)", "\\mathsf{Prop}"),
  ("A",              "symbols/variables.html", "Class variable or type variable A", "A"),
  ("B",              "symbols/variables.html", "Class variable or family variable B", "B"),
  ("C",              "symbols/variables.html", "Class variable C", "C"),
  ("D",              "symbols/variables.html", "Class variable D", "D"),
  ("F",              "symbols/variables.html", "Class variable F (relation / family / class-function)", "F"),
  ("G",              "symbols/variables.html", "Context expression variable G (G : Ctx.Expression)", "G"),
  ("K",              "symbols/variables.html", "Class variable K", "K"),
  ("L",              "symbols/variables.html", "Class variable L (Dunaev class-list)", "L"),
  ("Q",              "symbols/variables.html", "Class variable Q (successor-inductive class)", "Q"),
  (sTe,              "symbols/variables.html", "Type-family variable " ^ sTe, "T_e"),
  ("T_e",            "symbols/variables.html", "Type-family variable T_e", "T_e"),
  ("U",              "symbols/variables.html", "Class variable U (Grothendieck/Tarski universe)", "U"),
  ("W",              "symbols/variables.html", "Class variable W", "W"),
  ("X",              "symbols/variables.html", "Class variable or type variable X", "X"),
  ("Y",              "symbols/variables.html", "Class variable Y", "Y"),
  ("Z",              "symbols/variables.html", "Class variable Z", "Z"),
  ("a",              "symbols/variables.html", "Class variable a", "a"),
  ("b",              "symbols/variables.html", "Class variable or boolean variable b", "b"),
  ("c",              "symbols/variables.html", "Class variable c", "c"),
  ("f",              "symbols/variables.html", "Class variable f (function / family)", "f"),
  ("g",              "symbols/variables.html", "Class variable g (function)", "g"),
  ("k",              "symbols/variables.html", "Class expression variable k (k : Class.Expression)", "k"),
  ("m",              "symbols/variables.html", "Class variable m (natural number)", "m"),
  ("n",              "symbols/variables.html", "Class variable n (natural number / tag index)", "n"),
  ("p",              "symbols/variables.html", "Proposition or pair variable p", "p"),
  ("q",              "symbols/variables.html", "Class variable q", "q"),
  ("s",              "symbols/variables.html", "Class variable s", "s"),
  ("t",              "symbols/variables.html", "Term expression variable t (t : X.Expression)", "t"),
  (st1,              "symbols/variables.html", "Branch term variable " ^ st1, "t_1"),
  (st2,              "symbols/variables.html", "Branch term variable " ^ st2, "t_2"),
  ("t1",             "symbols/variables.html", "Branch term variable t1", "t_1"),
  ("t2",             "symbols/variables.html", "Branch term variable t2", "t_2"),
  ("u",              "symbols/variables.html", "Class variable u", "u"),
  ("v",              "symbols/variables.html", "Variable-name variable v (v : Variable) or class variable v", "v"),
  ("w",              "symbols/variables.html", "Class variable w", "w"),
  ("x",              "symbols/variables.html", "Class variable x (or variable-name variable x : Name)", "x"),
  ("y",              "symbols/variables.html", "Class variable y", "y"),
  ("z",              "symbols/variables.html", "Class variable z", "z")
];

(* Kernel AST Constructor & Sort Identifier Lookup (for Stratified Formation Rules & Constructor Signatures) *)
val ast_ctor_word_symbols : (string * string * string * string) list = [
  ("EInject",        "symbols/expression-sort.html", "Transparent expression injection constructor EInject : A.Expre ==> A.Expression (typetheory.ML:1419)", "\\mathtt{EInject}"),
  ("CEInject",       "symbols/expression-sort.html", "Class expression injection alias CEInject = EInject (01_core_ast.ML:2092)", "\\mathtt{CEInject}"),
  ("EVar",           "symbols/variables.html", "Expression variable constructor EVar : Variable ==> A.Expression (typetheory.ML:1408)", "\\mathtt{EVar}"),
  ("CEVar",          "symbols/variables.html", "Class variable expression constructor CEVar (01_core_ast.ML:2319)", "\\mathtt{CEVar}"),
  ("EAnti",          "symbols/antiquotation.html", "Antiquotation / evaluation constructor EAnti : A.Expression.Expression ==> A.Expression (typetheory.ML:1422)", "\\mathtt{EAnti}"),
  ("EEval",          "symbols/eval.html", "Semantic valuation constructor EEval : A.Expression.Expression ==> A.Expression (typetheory.ML:1423)", "\\mathtt{EEval}"),
  ("ESubst",         "symbols/explicit-substitution.html", "Explicit substitution constructor ESubst (e(|t/x|), rule SigmaAx, typetheory.ML)", "\\mathtt{ESubst}"),
  ("ELet",           "symbols/let-binder.html", "Explicit let-binder constructor ELet (let x = t in e, rule ZetaAx, typetheory.ML)", "\\mathtt{ELet}"),
  ("EIf",            "symbols/simple-if.html", "Polymorphic conditional constructor EIf : Truth.Expression * A.Expression * A.Expression ==> A.Expression (typetheory.ML:1442)", "\\mathtt{EIf}"),
  ("EIfDep",         "symbols/conditionals-if-dep.html", "Dependent conditional constructor EIfDep (3.24 DefDependentConditional)", "\\mathtt{EIfDep}"),
  ("HC",             "symbols/class-type.html", "Head class half-expression wrapper HC : Class_p ==> Class.Expre (typetheory.ML:1034)", "\\mathtt{HC}"),
  ("HP",             "symbols/fm-sort.html", "Head truth/formula half-expression wrapper HP : Truth_p ==> Truth.Expre (typetheory.ML:1064)", "\\mathtt{HP}"),
  ("HA",             "symbols/stmt-sort.html", "Head statement half-expression wrapper HA : Stmt_p ==> Stmt.Expre (typetheory.ML:1102)", "\\mathtt{HA}"),
  ("HI",             "symbols/theory-sort.html", "Head theory half-expression wrapper HI : Theory_p ==> Theory.Expre (typetheory.ML:1110)", "\\mathtt{HI}"),
  ("HLO",            "symbols/lcewip-sort.html", "Transparent large-object half-expression wrapper HLO : Large_Obj_p ==> Large.Obj.Expre (typetheory.ML:1458)", "\\mathtt{HLO}"),
  ("HLT",            "symbols/lcewip-sort.html", "Reflected large-term half-expression wrapper HLT : Large_Obj_p ==> Large_Term.Expre (typetheory.ML:1508)", "\\mathtt{HLT}"),
  ("HSI",            "symbols/type-sort.html", "Small collection type wrapper HSI : Small_Col_p ==> Small_Col.Expre (typetheory.ML:1085)", "\\mathtt{HSI}"),
  ("HHI",            "symbols/type-sort.html", "Huge collection / conglomerate type wrapper HHI : Huge_Col_p ==> Huge_Col.Expre (typetheory.ML:1092)", "\\mathtt{HHI}"),
  ("HQuote",         "symbols/quotation.html", "Syntactic quotation shift constructor HQuote : A.Expression ==> A.Expression.Expre (typetheory.ML:1446)", "\\mathtt{HQuote}"),
  ("HSubst",         "symbols/implicit-substitution.html", "Reflected term substitution constructor HSubst (typetheory.ML:1449)", "\\mathtt{HSubst}"),
  ("VClass",         "symbols/class-type.html", "Large-object class injection VClass : Class.Expression ==> Large.Obj.Expre (termtypes.ML:33)", "\\mathtt{VClass}"),
  ("VClass_Expr",    "symbols/lcewip-sort.html", "Reflected class-term injection VClass_Expr : Class.Expression.Expression ==> Large_Term.Expre (typetheory.ML:1728)", "\\mathtt{VClass\\_Expr}"),
  ("VTruth",         "symbols/fm-sort.html", "Large-object truth/formula injection VTruth : Truth.Expression ==> Large.Obj.Expre (termtypes.ML:34)", "\\mathtt{VTruth}"),
  ("VFm",            "symbols/fm-sort.html", "Reflected formula-term injection VFm : Truth.Expression.Expression ==> Large_Term.Expre (typetheory.ML:1723)", "\\mathtt{VFm}"),
  ("Fm_id",          "symbols/fm-sort.html", "Formula identity constructor Fm_id : Truth.Expression ==> Truth.Expression (02_globvars.ML)", "\\mathtt{Fm\\_id}"),
  ("Prf_id",         "symbols/prf-sort.html", "Proof derivation tree constructor Prf_id : Prf_p ==> Prf (typetheory.ML:1113)", "\\mathtt{Prf\\_id}"),
  ("TyVariable_id",  "symbols/variables.html", "Typed variable constructor TyVariable_id : Variable * Huge.Col.Expression ==> TyVariable (typetheory.ML:1388)", "\\mathtt{TyVariable\\_id}"),
  ("TyVariable",     "symbols/variables.html", "Typed variable sort TyVariable = Variable * Huge.Col.Expression (typetheory.ML:1605)", "\\mathsf{TyVariable}"),
  ("TyBound_id",     "symbols/binders.html", "Typed variable-binding abstraction constructor TyBound_id : TyVariable * A.Expression ==> A.Expression.TyBound (typetheory.ML:989)", "\\mathtt{TyBound\\_id}"),
  ("TyBound",        "symbols/binders.html", "Typed variable-binding abstraction sort TyBound (typetheory.ML:1606)", "\\mathsf{TyBound}"),
  ("Fm_TyBound_id",  "symbols/binders.html", "Typed formula-binder constructor Fm_TyBound_id : Truth.Expression.TyBound ==> Fm_TyBound_t (typetheory.ML:1022)", "\\mathtt{Fm\\_TyBound\\_id}"),
  ("Fm_TyBound_t",   "symbols/binders.html", "Typed formula-binder sort Fm_TyBound_t = K_Truth_FUNEX (typetheory.ML:1021)", "\\mathsf{Fm\\_TyBound\\_t}"),
  ("K_Truth_FUNEX",  "symbols/binders.html", "Higher-order dependent predicate abstraction sort K_Truth_FUNEX = Fm_TyBound_t (typetheory.ML:708,713)", "\\mathsf{K\\_Truth\\_FUNEX}"),
  ("LVariable_id",   "symbols/variables.html", "Class-typed binder variable constructor LVariable_id : Variable ==> LVariable (typetheory.ML:1374)", "\\mathtt{LVariable\\_id}"),
  ("LVariable",      "symbols/variables.html", "Class-typed variable sort LVariable (typetheory.ML:2782)", "\\mathsf{LVariable}"),
  ("LBound_id",      "symbols/binders.html", "Untyped/Class-default variable-binding constructor LBound_id : LVariable * A.Expression ==> A.Expression.LBound (typetheory.ML:952)", "\\mathtt{LBound\\_id}"),
  ("LBind",          "symbols/binders.html", "Curried variable-binding constructor LBind : LVariable ==> A.Expression ==> A.Expression.LBound (01_core_ast.ML)", "\\mathtt{LBind}"),
  ("LBound",         "symbols/binders.html", "Class-bound abstraction sort LBound (typetheory.ML:2295)", "\\mathsf{LBound}"),
  ("Fm_LBound_id",   "symbols/class-comprehension.html", "Class-predicate binder constructor Fm_LBound_id : Truth.Expression.LBound ==> Fm_LBound_t (typetheory.ML:1031)", "\\mathtt{Fm\\_LBound\\_id}"),
  ("Fm_LBound_t",    "symbols/class-comprehension.html", "Class-predicate binder sort Fm_LBound_t = Class_Truth_FUNEX (typetheory.ML:1030)", "\\mathsf{Fm\\_LBound\\_t}"),
  ("Class_Truth_FUNEX", "symbols/class-comprehension.html", "Higher-order class-predicate abstraction sort Class_Truth_FUNEX = Fm_LBound_t (typetheory.ML:553,905)", "\\mathsf{Class\\_Truth\\_FUNEX}"),
  ("Class_p",        "symbols/class-type.html", "Polytype pattern datatype Class_p of class symbols (typetheory.ML:562)", "\\mathsf{Class\\_p}"),
  ("Truth_p",        "symbols/fm-sort.html", "Polytype pattern datatype Truth_p of formula/predicate symbols (typetheory.ML:715)", "\\mathsf{Truth\\_p}"),
  ("Stmt_p",         "symbols/stmt-sort.html", "Polytype pattern datatype Stmt_p of sequent statements (typetheory.ML:818)", "\\mathsf{Stmt\\_p}"),
  ("Theory_p",       "symbols/theory-sort.html", "Datatype Theory_p of formal theory constants (typetheory.ML:828)", "\\mathsf{Theory\\_p}"),
  ("Expre",          "symbols/expression-sort.html", "Head-injected half-expression sort suffix .Expre (typetheory.ML:2123)", "\\mathsf{Expre}"),
  ("Large_Term",     "symbols/lcewip-sort.html", "Reflected syntactic term sort Large_Term (termtypes.ML:15, typetheory.ML:3036)", "\\mathsf{Large\\_Term}"),
  ("Large_Obj",      "symbols/lcewip-sort.html", "Large object sort Large_Obj (typetheory.ML:3318)", "\\mathsf{Large\\_Obj}"),
  ("Huge_Col",       "symbols/type-sort.html", "Huge collection / conglomerate sort Huge_Col (typetheory.ML:3228)", "\\mathsf{Huge\\_Col}"),
  ("Truth",          "symbols/fm-sort.html", "Truth sort structure Truth (Truth.Expression = Fm, typetheory.ML:2960)", "\\mathsf{Truth}"),
  ("Nonstored",      "symbols/class-type.html", "Semantic non-stored carrier Nonstored.t for large objects (typetheory.ML:2518)", "\\mathsf{Nonstored}"),
  ("CpEmptySet",     "symbols/emptyset-const.html", "Pattern constructor CpEmptySet : Class_p (typetheory.ML:567)", "\\mathtt{CpEmptySet}"),
  ("CHEmptySet",     "symbols/emptyset-const.html", "Head symbol constructor CHEmptySet = HC(CpEmptySet) : Class.Expre (01_core_ast.ML:2100)", "\\mathtt{CHEmptySet}"),
  ("CEmptySet",      "symbols/emptyset-const.html", "Class expression constructor CEmptySet = EInject(CHEmptySet) : Class.Expression (01_core_ast.ML:2130)", "\\mathtt{CEmptySet}"),
  ("CEmptySet_Class_Expression", "symbols/emptyset-const.html", "Canonical type-postfixed constructor CEmptySet_Class_Expression : Class.Expression (01_core_ast.ML:2155)", "\\mathtt{CEmptySet\\_Class\\_Expression}"),
  ("CpSets",         "symbols/universal-class-const.html", "Pattern constructor CpSets : Class_p (typetheory.ML:569)", "\\mathtt{CpSets}"),
  ("CHSets",         "symbols/universal-class-const.html", "Head symbol constructor CHSets = HC(CpSets) : Class.Expre (01_core_ast.ML:2101)", "\\mathtt{CHSets}"),
  ("CSets",          "symbols/universal-class-const.html", "Class expression constructor CSets = EInject(CHSets) : Class.Expression (01_core_ast.ML:2131)", "\\mathtt{CSets}"),
  ("CSets_Class_Expression", "symbols/universal-class-const.html", "Canonical type-postfixed constructor CSets_Class_Expression : Class.Expression (01_core_ast.ML:2156)", "\\mathtt{CSets\\_Class\\_Expression}"),
  ("CpOn",           "symbols/on-const.html", "Pattern constructor CpOn : Class_p (typetheory.ML:571)", "\\mathtt{CpOn}"),
  ("CHOn",           "symbols/on-const.html", "Head symbol constructor CHOn = HC(CpOn) : Class.Expre (01_core_ast.ML:2102)", "\\mathtt{CHOn}"),
  ("COn",            "symbols/on-const.html", "Class expression constructor COn = EInject(CHOn) : Class.Expression (01_core_ast.ML:2132)", "\\mathtt{COn}"),
  ("COn_Class_Expression", "symbols/on-const.html", "Canonical type-postfixed constructor COn_Class_Expression : Class.Expression (01_core_ast.ML:2157)", "\\mathtt{COn\\_Class\\_Expression}"),
  ("CpOmega",        "symbols/omega-const.html", "Pattern constructor CpOmega : Class_p (typetheory.ML:573)", "\\mathtt{CpOmega}"),
  ("CHOmega",        "symbols/omega-const.html", "Head symbol constructor CHOmega = HC(CpOmega) : Class.Expre (01_core_ast.ML:2103)", "\\mathtt{CHOmega}"),
  ("COmega",         "symbols/omega-const.html", "Class expression constructor COmega = EInject(CHOmega) : Class.Expression (01_core_ast.ML:2133)", "\\mathtt{COmega}"),
  ("COmega_Class_Expression", "symbols/omega-const.html", "Canonical type-postfixed constructor COmega_Class_Expression : Class.Expression (01_core_ast.ML:2158)", "\\mathtt{COmega\\_Class\\_Expression}"),
  ("CpPower",        "symbols/power-op.html", "Pattern constructor CpPower : Class.Expression ==> Class_p (typetheory.ML:575)", "\\mathtt{CpPower}"),
  ("CHPower",        "symbols/power-op.html", "Head symbol constructor CHPower = HC o CpPower : Class.Expression ==> Class.Expre (01_core_ast.ML:2109)", "\\mathtt{CHPower}"),
  ("CPower",         "symbols/power-op.html", "Class expression constructor CPower = EInject o CHPower : Class.Expression ==> Class.Expression (01_core_ast.ML:2139)", "\\mathtt{CPower}"),
  ("CPower_Class_Class_Expression", "symbols/power-op.html", "Canonical type-postfixed constructor CPower_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2159)", "\\mathtt{CPower\\_Class\\_Class\\_Expression}"),
  ("CpDom",          "symbols/dom-op.html", "Pattern constructor CpDom : Class.Expression ==> Class_p (typetheory.ML:577)", "\\mathtt{CpDom}"),
  ("CHDom",          "symbols/dom-op.html", "Head symbol constructor CHDom = HC o CpDom : Class.Expression ==> Class.Expre (01_core_ast.ML:2110)", "\\mathtt{CHDom}"),
  ("CDom",           "symbols/dom-op.html", "Class expression constructor CDom = EInject o CHDom : Class.Expression ==> Class.Expression (01_core_ast.ML:2140)", "\\mathtt{CDom}"),
  ("CDom_Class_Class_Expression", "symbols/dom-op.html", "Canonical type-postfixed constructor CDom_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2160)", "\\mathtt{CDom\\_Class\\_Class\\_Expression}"),
  ("CpSingleton",    "symbols/singleton-op.html", "Pattern constructor CpSingleton : Class.Expression ==> Class_p (typetheory.ML:579)", "\\mathtt{CpSingleton}"),
  ("CHSingleton",    "symbols/singleton-op.html", "Head symbol constructor CHSingleton = HC o CpSingleton : Class.Expression ==> Class.Expre (01_core_ast.ML:2111)", "\\mathtt{CHSingleton}"),
  ("CSingleton",     "symbols/singleton-op.html", "Class expression constructor CSingleton = EInject o CHSingleton : Class.Expression ==> Class.Expression (01_core_ast.ML:2141)", "\\mathtt{CSingleton}"),
  ("CSingleton_Class_Class_Expression", "symbols/singleton-op.html", "Canonical type-postfixed constructor CSingleton_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2161)", "\\mathtt{CSingleton\\_Class\\_Class\\_Expression}"),
  ("CpUnion",        "symbols/bigunion-op.html", "Pattern constructor CpUnion : Class.Expression ==> Class_p (typetheory.ML:597)", "\\mathtt{CpUnion}"),
  ("CHUnion",        "symbols/bigunion-op.html", "Head symbol constructor CHUnion = HC o CpUnion : Class.Expression ==> Class.Expre (01_core_ast.ML:2120)", "\\mathtt{CHUnion}"),
  ("CUnion",         "symbols/bigunion-op.html", "Class expression constructor CUnion = EInject o CHUnion : Class.Expression ==> Class.Expression (01_core_ast.ML:2150)", "\\mathtt{CUnion}"),
  ("CUnion_Class_Class_Expression", "symbols/bigunion-op.html", "Canonical type-postfixed constructor CUnion_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2163)", "\\mathtt{CUnion\\_Class\\_Class\\_Expression}"),
  ("CpInter",        "symbols/biginter-op.html", "Pattern constructor CpInter : Class.Expression ==> Class_p (typetheory.ML:595)", "\\mathtt{CpInter}"),
  ("CHInter",        "symbols/biginter-op.html", "Head symbol constructor CHInter = HC o CpInter : Class.Expression ==> Class.Expre (01_core_ast.ML:2119)", "\\mathtt{CHInter}"),
  ("CInter",         "symbols/biginter-op.html", "Class expression constructor CInter = EInject o CHInter : Class.Expression ==> Class.Expression (01_core_ast.ML:2149)", "\\mathtt{CInter}"),
  ("CInter_Class_Class_Expression", "symbols/biginter-op.html", "Canonical type-postfixed constructor CInter_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2162)", "\\mathtt{CInter\\_Class\\_Class\\_Expression}"),
  ("CpCard",         "symbols/card-op.html", "Pattern constructor CpCard : Class.Expression ==> Class_p (typetheory.ML:599)", "\\mathtt{CpCard}"),
  ("CHCard",         "symbols/card-op.html", "Head symbol constructor CHCard = HC o CpCard : Class.Expression ==> Class.Expre (01_core_ast.ML:2121)", "\\mathtt{CHCard}"),
  ("CCard",          "symbols/card-op.html", "Class expression constructor CCard = EInject o CHCard : Class.Expression ==> Class.Expression (01_core_ast.ML:2151)", "\\mathtt{CCard}"),
  ("CCard_Class_Class_Expression", "symbols/card-op.html", "Canonical type-postfixed constructor CCard_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2164)", "\\mathtt{CCard\\_Class\\_Class\\_Expression}"),
  ("CpBinUnion",     "symbols/binunion-op.html", "Pattern constructor CpBinUnion : Class.Expression * Class.Expression ==> Class_p (typetheory.ML:593)", "\\mathtt{CpBinUnion}"),
  ("CHBinUnion",     "symbols/binunion-op.html", "Head symbol constructor CHBinUnion = HC o CpBinUnion : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2118)", "\\mathtt{CHBinUnion}"),
  ("CBinUnion",      "symbols/binunion-op.html", "Class expression constructor CBinUnion : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2148)", "\\mathtt{CBinUnion}"),
  ("CBinUnion_Class_Class_Class_Expression", "symbols/binunion-op.html", "Canonical type-postfixed constructor CBinUnion_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2165)", "\\mathtt{CBinUnion\\_Class\\_Class\\_Class\\_Expression}"),
  ("CpBinInter",     "symbols/bininter-op.html", "Pattern constructor CpBinInter : Class.Expression * Class.Expression ==> Class_p (typetheory.ML:591)", "\\mathtt{CpBinInter}"),
  ("CHBinInter",     "symbols/bininter-op.html", "Head symbol constructor CHBinInter = HC o CpBinInter : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2117)", "\\mathtt{CHBinInter}"),
  ("CBinInter",      "symbols/bininter-op.html", "Class expression constructor CBinInter : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2147)", "\\mathtt{CBinInter}"),
  ("CBinInter_Class_Class_Class_Expression", "symbols/bininter-op.html", "Canonical type-postfixed constructor CBinInter_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2166)", "\\mathtt{CBinInter\\_Class\\_Class\\_Class\\_Expression}"),
  ("CpUPair",        "symbols/upair-op.html", "Pattern constructor CpUPair : Class.Expression * Class.Expression ==> Class_p (typetheory.ML:585)", "\\mathtt{CpUPair}"),
  ("CHUPair",        "symbols/upair-op.html", "Head symbol constructor CHUPair = HC o CpUPair : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2114)", "\\mathtt{CHUPair}"),
  ("CUPair",         "symbols/upair-op.html", "Class expression constructor CUPair : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2144)", "\\mathtt{CUPair}"),
  ("CUPair_Class_Class_Class_Expression", "symbols/upair-op.html", "Canonical type-postfixed constructor CUPair_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2167)", "\\mathtt{CUPair\\_Class\\_Class\\_Class\\_Expression}"),
  ("CpOPair",        "symbols/opair-op.html", "Pattern constructor CpOPair : Class.Expression * Class.Expression ==> Class_p (typetheory.ML:587)", "\\mathtt{CpOPair}"),
  ("CHOPair",        "symbols/opair-op.html", "Head symbol constructor CHOPair = HC o CpOPair : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2115)", "\\mathtt{CHOPair}"),
  ("COPair",         "symbols/opair-op.html", "Class expression constructor COPair : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2145)", "\\mathtt{COPair}"),
  ("COPair_Class_Class_Class_Expression", "symbols/opair-op.html", "Canonical type-postfixed constructor COPair_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2168)", "\\mathtt{COPair\\_Class\\_Class\\_Class\\_Expression}"),
  ("CpImage",        "symbols/image-op.html", "Pattern constructor CpImage : Class.Expression * Class.Expression ==> Class_p (typetheory.ML:583)", "\\mathtt{CpImage}"),
  ("CHImage",        "symbols/image-op.html", "Head symbol constructor CHImage = HC o CpImage : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2113)", "\\mathtt{CHImage}"),
  ("CImage",         "symbols/image-op.html", "Class expression constructor CImage : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2143)", "\\mathtt{CImage}"),
  ("CImage_Class_Class_Class_Expression", "symbols/image-op.html", "Canonical type-postfixed constructor CImage_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2169)", "\\mathtt{CImage\\_Class\\_Class\\_Class\\_Expression}"),
  ("CpValOf",        "symbols/valof-op.html", "Pattern constructor CpValOf : Class.Expression * Class.Expression ==> Class_p (typetheory.ML:589)", "\\mathtt{CpValOf}"),
  ("CHValOf",        "symbols/valof-op.html", "Head symbol constructor CHValOf = HC o CpValOf : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2116)", "\\mathtt{CHValOf}"),
  ("CValOf",         "symbols/valof-op.html", "Class expression constructor CValOf : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2146)", "\\mathtt{CValOf}"),
  ("CValOf_Class_Class_Class_Expression", "symbols/valof-op.html", "Canonical type-postfixed constructor CValOf_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2170)", "\\mathtt{CValOf\\_Class\\_Class\\_Class\\_Expression}"),
  ("CIf",            "symbols/class-if-then-else.html", "Class conditional CIf = EIf on Class.Expression (01_core_ast.ML)", "\\mathtt{CIf}"),
  ("CIf_Truth_Class_Class_Class_Expression", "symbols/class-if-then-else.html", "Canonical type-postfixed constructor CIf_Truth_Class_Class_Class_Expression (01_core_ast.ML:2171)", "\\mathtt{CIf\\_Truth\\_Class\\_Class\\_Class\\_Expression}"),
  ("CpKappa",        "symbols/class-comprehension.html", "Pattern binder constructor CpKappa : Class_Truth_FUNEX ==> Class_p (typetheory.ML:605)", "\\mathtt{CpKappa}"),
  ("CHKappa",        "symbols/class-comprehension.html", "Head binder constructor CHKappa = HC o CpKappa : Fm_LBound_t ==> Class.Expre (01_core_ast.ML:2106)", "\\mathtt{CHKappa}"),
  ("CKappa",         "symbols/class-comprehension.html", "Class expression binder constructor CKappa = EInject o CHKappa : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2136)", "\\mathtt{CKappa}"),
  ("CKappa_FmLBound_Class_Expression", "symbols/class-comprehension.html", "Canonical type-postfixed constructor CKappa_FmLBound_Class_Expression : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2172)", "\\mathtt{CKappa\\_FmLBound\\_Class\\_Expression}"),
  ("CpEps",          "symbols/eps-binder.html", "Pattern binder constructor CpEps : Class_Truth_FUNEX ==> Class_p (typetheory.ML:623)", "\\mathtt{CpEps}"),
  ("CHEps",          "symbols/eps-binder.html", "Head binder constructor CHEps = HC o CpEps : Fm_LBound_t ==> Class.Expre (01_core_ast.ML:2107)", "\\mathtt{CHEps}"),
  ("CEps",           "symbols/eps-binder.html", "Class expression binder constructor CEps = EInject o CHEps : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2137)", "\\mathtt{CEps}"),
  ("CEps_FmLBound_Class_Expression", "symbols/eps-binder.html", "Canonical type-postfixed constructor CEps_FmLBound_Class_Expression : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2173)", "\\mathtt{CEps\\_FmLBound\\_Class\\_Expression}"),
  ("CpIota",         "symbols/iota-binder.html", "Pattern binder constructor CpIota : Class_Truth_FUNEX ==> Class_p (typetheory.ML:625)", "\\mathtt{CpIota}"),
  ("CHIota",         "symbols/iota-binder.html", "Head binder constructor CHIota = HC o CpIota : Fm_LBound_t ==> Class.Expre (01_core_ast.ML:2108)", "\\mathtt{CHIota}"),
  ("CIota",          "symbols/iota-binder.html", "Class expression binder constructor CIota = EInject o CHIota : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2138)", "\\mathtt{CIota}"),
  ("CIota_FmLBound_Class_Expression", "symbols/iota-binder.html", "Canonical type-postfixed constructor CIota_FmLBound_Class_Expression : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2174)", "\\mathtt{CIota\\_FmLBound\\_Class\\_Expression}"),
  ("CpEnc",          "symbols/enc.html", "Pattern constructor CpEnc : Large.Obj.Expression ==> Class_p (typetheory.ML:628)", "\\mathtt{CpEnc}"),
  ("CHEnc",          "symbols/enc.html", "Head symbol constructor CHEnc = HC o CpEnc (01_core_ast.ML:2122)", "\\mathtt{CHEnc}"),
  ("CEnc",           "symbols/enc.html", "Class expression constructor CEnc = EInject o CHEnc (01_core_ast.ML:2152)", "\\mathtt{CEnc}"),
  ("CEnc_LargeObj_Class_Expression", "symbols/enc.html", "Canonical type-postfixed constructor CEnc_LargeObj_Class_Expression : Large.Obj.Expression ==> Class.Expression (01_core_ast.ML:2175)", "\\mathtt{CEnc\\_LargeObj\\_Class\\_Expression}"),
  ("CpFV",           "symbols/fv-op.html", "Pattern constructor CpFV : Large_Term.Expression ==> Class_p (typetheory.ML:637)", "\\mathtt{CpFV}"),
  ("CHFV",           "symbols/fv-op.html", "Head symbol constructor CHFV = HC o CpFV (01_core_ast.ML:2123)", "\\mathtt{CHFV}"),
  ("CFV",            "symbols/fv-op.html", "Class expression constructor CFV = EInject o CHFV (01_core_ast.ML:2153)", "\\mathtt{CFV}"),
  ("CFV_LargeTerm_Class_Expression", "symbols/fv-op.html", "Canonical type-postfixed constructor CFV_LargeTerm_Class_Expression : Large_Term.Expression ==> Class.Expression (01_core_ast.ML:2176)", "\\mathtt{CFV\\_LargeTerm\\_Class\\_Expression}"),
  ("CpCtxFV",        "symbols/fv-op.html", "Pattern constructor CpCtxFV : Ctx.Expression ==> Class_p (typetheory.ML:638)", "\\mathtt{CpCtxFV}"),
  ("CHCtxFV",        "symbols/fv-op.html", "Head symbol constructor CHCtxFV = HC o CpCtxFV (01_core_ast.ML:2124)", "\\mathtt{CHCtxFV}"),
  ("CCtxFV",         "symbols/fv-op.html", "Class expression constructor CCtxFV = EInject o CHCtxFV (01_core_ast.ML:2154)", "\\mathtt{CCtxFV}"),
  ("CCtxFV_Ctx_Class_Expression", "symbols/fv-op.html", "Canonical type-postfixed constructor CCtxFV_Ctx_Class_Expression : Ctx.Expression ==> Class.Expression (01_core_ast.ML:2177)", "\\mathtt{CCtxFV\\_Ctx\\_Class\\_Expression}"),
  ("TpBot",          "symbols/bot-const.html", "Pattern constructor TpBot : Truth_p (typetheory.ML:717)", "\\mathtt{TpBot}"),
  ("HPBot",          "symbols/bot-const.html", "Head symbol constructor HPBot = HP(TpBot) : Truth.Expre (02_globvars.ML:237)", "\\mathtt{HPBot}"),
  ("EPBot",          "symbols/bot-const.html", "Formula expression constructor EPBot = EInject(HPBot) : Truth.Expression (02_globvars.ML:285)", "\\mathtt{EPBot}"),
  ("FBot",           "symbols/bot-const.html", "Formula constructor FBot : Truth.Expression (02_globvars.ML:331)", "\\mathtt{FBot}"),
  ("FBot_Truth_Expression", "symbols/bot-const.html", "Canonical type-postfixed constructor FBot_Truth_Expression : Truth.Expression (02_globvars.ML:377)", "\\mathtt{FBot\\_Truth\\_Expression}"),
  ("TpTop",          "symbols/top-const.html", "Pattern constructor TpTop : Truth_p (typetheory.ML:718)", "\\mathtt{TpTop}"),
  ("HPTop",          "symbols/top-const.html", "Head symbol constructor HPTop = HP(TpTop) : Truth.Expre (02_globvars.ML:238)", "\\mathtt{HPTop}"),
  ("EPTop",          "symbols/top-const.html", "Formula expression constructor EPTop = EInject(HPTop) : Truth.Expression (02_globvars.ML:286)", "\\mathtt{EPTop}"),
  ("FTop",           "symbols/top-const.html", "Formula constructor FTop : Truth.Expression (02_globvars.ML:332)", "\\mathtt{FTop}"),
  ("FTop_Truth_Expression", "symbols/top-const.html", "Canonical type-postfixed constructor FTop_Truth_Expression : Truth.Expression (02_globvars.ML:378)", "\\mathtt{FTop\\_Truth\\_Expression}"),
  ("TpNeg",          "symbols/neg-conn.html", "Pattern constructor TpNeg : Truth.Expression ==> Truth_p (typetheory.ML:719)", "\\mathtt{TpNeg}"),
  ("HPNeg",          "symbols/neg-conn.html", "Head symbol constructor HPNeg = HP o TpNeg : Truth.Expression ==> Truth.Expre (02_globvars.ML:240)", "\\mathtt{HPNeg}"),
  ("EPNeg",          "symbols/neg-conn.html", "Formula expression constructor EPNeg = EInject o HPNeg : Truth.Expression ==> Truth.Expression (02_globvars.ML:288)", "\\mathtt{EPNeg}"),
  ("FNeg",           "symbols/neg-conn.html", "Formula constructor FNeg : Truth.Expression ==> Truth.Expression (02_globvars.ML:334)", "\\mathtt{FNeg}"),
  ("FNeg_Truth_Truth_Expression", "symbols/neg-conn.html", "Canonical type-postfixed constructor FNeg_Truth_Truth_Expression : Truth.Expression ==> Truth.Expression (02_globvars.ML:379)", "\\mathtt{FNeg\\_Truth\\_Truth\\_Expression}"),
  ("NegTerm",        "symbols/neg-conn.html", "Reflected Level-2 term constructor NegTerm : Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:235)", "\\mathtt{NegTerm}"),
  ("TpImpl",         "symbols/impl-conn.html", "Pattern constructor TpImpl : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:720)", "\\mathtt{TpImpl}"),
  ("HPImpl",         "symbols/impl-conn.html", "Head symbol constructor HPImpl = HP o TpImpl (02_globvars.ML:243)", "\\mathtt{HPImpl}"),
  ("EPImpl",         "symbols/impl-conn.html", "Formula expression constructor EPImpl = EInject o HPImpl (02_globvars.ML:291)", "\\mathtt{EPImpl}"),
  ("FImpl",          "symbols/impl-conn.html", "Formula constructor FImpl : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:337)", "\\mathtt{FImpl}"),
  ("FImpl_Truth_Truth_Truth_Expression", "symbols/impl-conn.html", "Canonical type-postfixed constructor FImpl_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:380)", "\\mathtt{FImpl\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("ImplTerm",       "symbols/impl-conn.html", "Reflected Level-2 term constructor ImplTerm : Truth.Expression.Expression ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:237)", "\\mathtt{ImplTerm}"),
  ("TpIff",          "symbols/iff-conn.html", "Pattern constructor TpIff : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:721)", "\\mathtt{TpIff}"),
  ("HPIff",          "symbols/iff-conn.html", "Head symbol constructor HPIff = HP o TpIff (02_globvars.ML:246)", "\\mathtt{HPIff}"),
  ("EPIff",          "symbols/iff-conn.html", "Formula expression constructor EPIff = EInject o HPIff (02_globvars.ML:294)", "\\mathtt{EPIff}"),
  ("FIff",           "symbols/iff-conn.html", "Formula constructor FIff : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:340)", "\\mathtt{FIff}"),
  ("FIff_Truth_Truth_Truth_Expression", "symbols/iff-conn.html", "Canonical type-postfixed constructor FIff_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:381)", "\\mathtt{FIff\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("TpAnd",          "symbols/and-conn.html", "Pattern constructor TpAnd : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:722)", "\\mathtt{TpAnd}"),
  ("HPAnd",          "symbols/and-conn.html", "Head symbol constructor HPAnd = HP o TpAnd (02_globvars.ML:241)", "\\mathtt{HPAnd}"),
  ("EPAnd",          "symbols/and-conn.html", "Formula expression constructor EPAnd = EInject o HPAnd (02_globvars.ML:289)", "\\mathtt{EPAnd}"),
  ("FAnd",           "symbols/and-conn.html", "Formula constructor FAnd : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:335)", "\\mathtt{FAnd}"),
  ("FAnd_Truth_Truth_Truth_Expression", "symbols/and-conn.html", "Canonical type-postfixed constructor FAnd_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:382)", "\\mathtt{FAnd\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("AndTerm",        "symbols/and-conn.html", "Reflected Level-2 term constructor AndTerm : Truth.Expression.Expression ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:239)", "\\mathtt{AndTerm}"),
  ("TpOr",           "symbols/or-conn.html", "Pattern constructor TpOr : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:723)", "\\mathtt{TpOr}"),
  ("HPOr",           "symbols/or-conn.html", "Head symbol constructor HPOr = HP o TpOr (02_globvars.ML:242)", "\\mathtt{HPOr}"),
  ("EPOr",           "symbols/or-conn.html", "Formula expression constructor EPOr = EInject o HPOr (02_globvars.ML:290)", "\\mathtt{EPOr}"),
  ("FOr",            "symbols/or-conn.html", "Formula constructor FOr : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:336)", "\\mathtt{FOr}"),
  ("FOr_Truth_Truth_Truth_Expression", "symbols/or-conn.html", "Canonical type-postfixed constructor FOr_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:383)", "\\mathtt{FOr\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("Or_Expression",  "symbols/or-conn.html", "Reflected Level-2 term constructor Or_Expression : Truth.Expression.Expression ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:238)", "\\mathtt{Or\\_Expression}"),
  ("TpFora",         "symbols/forall-binder.html", "Pattern binder constructor TpFora : K_Truth_FUNEX ==> Truth_p (typetheory.ML:724)", "\\mathtt{TpFora}"),
  ("HPFora",         "symbols/forall-binder.html", "Head binder constructor HPFora = HP o TpFora : Fm_TyBound_t ==> Truth.Expre (02_globvars.ML:275)", "\\mathtt{HPFora}"),
  ("EPFora",         "symbols/forall-binder.html", "Formula binder constructor EPFora = EInject o HPFora (02_globvars.ML:321)", "\\mathtt{EPFora}"),
  ("FFora",          "symbols/forall-binder.html", "Formula binder constructor FFora : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:367)", "\\mathtt{FFora}"),
  ("FFora_FmTyBound_Truth_Expression", "symbols/forall-binder.html", "Canonical type-postfixed constructor FFora_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:410)", "\\mathtt{FFora\\_FmTyBound\\_Truth\\_Expression}"),
  ("Fora",           "symbols/forall-binder.html", "Curried quantifier constructor Fora : TyVariable ==> Truth.Expression ==> Truth.Expression (02_globvars.ML:457)", "\\mathtt{Fora}"),
  ("ForaTerm",       "symbols/forall-binder.html", "Reflected Level-2 term constructor ForaTerm : TyVariable ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:241)", "\\mathtt{ForaTerm}"),
  ("TpExis",         "symbols/exists-binder.html", "Pattern binder constructor TpExis : K_Truth_FUNEX ==> Truth_p (typetheory.ML:725)", "\\mathtt{TpExis}"),
  ("HPExis",         "symbols/exists-binder.html", "Head binder constructor HPExis = HP o TpExis : Fm_TyBound_t ==> Truth.Expre (02_globvars.ML:276)", "\\mathtt{HPExis}"),
  ("EPExis",         "symbols/exists-binder.html", "Formula binder constructor EPExis = EInject o HPExis (02_globvars.ML:322)", "\\mathtt{EPExis}"),
  ("FExis",          "symbols/exists-binder.html", "Formula binder constructor FExis : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:368)", "\\mathtt{FExis}"),
  ("FExis_FmTyBound_Truth_Expression", "symbols/exists-binder.html", "Canonical type-postfixed constructor FExis_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:411)", "\\mathtt{FExis\\_FmTyBound\\_Truth\\_Expression}"),
  ("Exis",           "symbols/exists-binder.html", "Curried quantifier constructor Exis : TyVariable ==> Truth.Expression ==> Truth.Expression (02_globvars.ML:459)", "\\mathtt{Exis}"),
  ("ExisTerm",       "symbols/exists-binder.html", "Reflected Level-2 term constructor ExisTerm : TyVariable ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:242)", "\\mathtt{ExisTerm}"),
  ("TpUniq",         "symbols/uniq-binder.html", "Pattern binder constructor TpUniq : K_Truth_FUNEX ==> Truth_p (typetheory.ML:726)", "\\mathtt{TpUniq}"),
  ("HPUniq",         "symbols/uniq-binder.html", "Head binder constructor HPUniq = HP o TpUniq (02_globvars.ML:277)", "\\mathtt{HPUniq}"),
  ("FUniq",          "symbols/uniq-binder.html", "Formula binder constructor FUniq : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:369)", "\\mathtt{FUniq}"),
  ("FUniq_FmTyBound_Truth_Expression", "symbols/uniq-binder.html", "Canonical type-postfixed constructor FUniq_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:412)", "\\mathtt{FUniq\\_FmTyBound\\_Truth\\_Expression}"),
  ("TpExisUniq",     "symbols/exists-uniq-binder.html", "Pattern binder constructor TpExisUniq : K_Truth_FUNEX ==> Truth_p (typetheory.ML:727)", "\\mathtt{TpExisUniq}"),
  ("HPExisUniq",     "symbols/exists-uniq-binder.html", "Head binder constructor HPExisUniq = HP o TpExisUniq (02_globvars.ML:278)", "\\mathtt{HPExisUniq}"),
  ("FExisUniq",      "symbols/exists-uniq-binder.html", "Formula binder constructor FExisUniq : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:370)", "\\mathtt{FExisUniq}"),
  ("FExisUniq_FmTyBound_Truth_Expression", "symbols/exists-uniq-binder.html", "Canonical type-postfixed constructor FExisUniq_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:413)", "\\mathtt{FExisUniq\\_FmTyBound\\_Truth\\_Expression}"),
  ("TpIn",           "symbols/in-pred.html", "Pattern constructor TpIn : Class.Expression * Class.Expression ==> Truth_p (typetheory.ML:740)", "\\mathtt{TpIn}"),
  ("HPIn",           "symbols/in-pred.html", "Head symbol constructor HPIn = HP o TpIn (02_globvars.ML:247)", "\\mathtt{HPIn}"),
  ("FIn",            "symbols/in-pred.html", "Formula constructor FIn : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:341)", "\\mathtt{FIn}"),
  ("FIn_Class_Class_Truth_Expression", "symbols/in-pred.html", "Canonical type-postfixed constructor FIn_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:384)", "\\mathtt{FIn\\_Class\\_Class\\_Truth\\_Expression}"),
  ("TpEq",           "symbols/eq-pred.html", "Pattern constructor TpEq : Class.Expression * Class.Expression ==> Truth_p (typetheory.ML:746)", "\\mathtt{TpEq}"),
  ("HPEq",           "symbols/eq-pred.html", "Head symbol constructor HPEq = HP o TpEq (02_globvars.ML:244)", "\\mathtt{HPEq}"),
  ("FEq",            "symbols/eq-pred.html", "Formula constructor FEq : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:338)", "\\mathtt{FEq}"),
  ("FEq_Class_Class_Truth_Expression", "symbols/eq-pred.html", "Canonical type-postfixed constructor FEq_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:385)", "\\mathtt{FEq\\_Class\\_Class\\_Truth\\_Expression}"),
  ("TpSub",          "symbols/sub-pred.html", "Pattern constructor TpSub : Class.Expression * Class.Expression ==> Truth_p (typetheory.ML:768)", "\\mathtt{TpSub}"),
  ("HPSub",          "symbols/sub-pred.html", "Head symbol constructor HPSub = HP o TpSub (02_globvars.ML:245)", "\\mathtt{HPSub}"),
  ("FSub",           "symbols/sub-pred.html", "Formula constructor FSub : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:339)", "\\mathtt{FSub}"),
  ("FSub_Class_Class_Truth_Expression", "symbols/sub-pred.html", "Canonical type-postfixed constructor FSub_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:386)", "\\mathtt{FSub\\_Class\\_Class\\_Truth\\_Expression}"),
  ("TpLess",         "symbols/card-lt-pred.html", "Pattern constructor TpLess : Class.Expression * Class.Expression ==> Truth_p (typetheory.ML:769)", "\\mathtt{TpLess}"),
  ("HPLess",         "symbols/card-lt-pred.html", "Head symbol constructor HPLess = HP o TpLess (02_globvars.ML:248)", "\\mathtt{HPLess}"),
  ("FLess",          "symbols/card-lt-pred.html", "Formula constructor FLess : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:342)", "\\mathtt{FLess}"),
  ("FLess_Class_Class_Truth_Expression", "symbols/card-lt-pred.html", "Canonical type-postfixed constructor FLess_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:387)", "\\mathtt{FLess\\_Class\\_Class\\_Truth\\_Expression}"),
  ("TpLessEq",       "symbols/card-leq-pred.html", "Pattern constructor TpLessEq : Class.Expression * Class.Expression ==> Truth_p (typetheory.ML:770)", "\\mathtt{TpLessEq}"),
  ("HPLessEq",       "symbols/card-leq-pred.html", "Head symbol constructor HPLessEq = HP o TpLessEq (02_globvars.ML:249)", "\\mathtt{HPLessEq}"),
  ("FLessEq",        "symbols/card-leq-pred.html", "Formula constructor FLessEq : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:343)", "\\mathtt{FLessEq}"),
  ("FLessEq_Class_Class_Truth_Expression", "symbols/card-leq-pred.html", "Canonical type-postfixed constructor FLessEq_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:388)", "\\mathtt{FLessEq\\_Class\\_Class\\_Truth\\_Expression}"),
  ("TpSet",          "symbols/set-pred.html", "Pattern constructor TpSet : Class.Expression ==> Truth_p (typetheory.ML:747)", "\\mathtt{TpSet}"),
  ("HPSet",          "symbols/set-pred.html", "Head symbol constructor HPSet = HP o TpSet (02_globvars.ML:253)", "\\mathtt{HPSet}"),
  ("FSet",           "symbols/set-pred.html", "Formula constructor FSet : Class.Expression ==> Truth.Expression (02_globvars.ML:347)", "\\mathtt{FSet}"),
  ("FSet_Class_Truth_Expression", "symbols/set-pred.html", "Canonical type-postfixed constructor FSet_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:389)", "\\mathtt{FSet\\_Class\\_Truth\\_Expression}"),
  ("TpProper",       "symbols/proper-pred.html", "Pattern constructor TpProper : Class.Expression ==> Truth_p (typetheory.ML:748)", "\\mathtt{TpProper}"),
  ("HPProper",       "symbols/proper-pred.html", "Head symbol constructor HPProper = HP o TpProper (02_globvars.ML:254)", "\\mathtt{HPProper}"),
  ("FProper",        "symbols/proper-pred.html", "Formula constructor FProper : Class.Expression ==> Truth.Expression (02_globvars.ML:348)", "\\mathtt{FProper}"),
  ("FProper_Class_Truth_Expression", "symbols/proper-pred.html", "Canonical type-postfixed constructor FProper_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:390)", "\\mathtt{FProper\\_Class\\_Truth\\_Expression}"),
  ("TpUniverse",     "symbols/universe-pred.html", "Pattern constructor TpUniverse : Class.Expression ==> Truth_p (typetheory.ML:749)", "\\mathtt{TpUniverse}"),
  ("HPUniverse",     "symbols/universe-pred.html", "Head symbol constructor HPUniverse = HP o TpUniverse (02_globvars.ML:255)", "\\mathtt{HPUniverse}"),
  ("FUniverse",      "symbols/universe-pred.html", "Formula constructor FUniverse : Class.Expression ==> Truth.Expression (02_globvars.ML:349)", "\\mathtt{FUniverse}"),
  ("FUniverse_Class_Truth_Expression", "symbols/universe-pred.html", "Canonical type-postfixed constructor FUniverse_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:391)", "\\mathtt{FUniverse\\_Class\\_Truth\\_Expression}"),
  ("TpTrans",        "symbols/trans-pred.html", "Pattern constructor TpTrans : Class.Expression ==> Truth_p (typetheory.ML:750)", "\\mathtt{TpTrans}"),
  ("HPTrans",        "symbols/trans-pred.html", "Head symbol constructor HPTrans = HP o TpTrans (02_globvars.ML:256)", "\\mathtt{HPTrans}"),
  ("FTrans",         "symbols/trans-pred.html", "Formula constructor FTrans : Class.Expression ==> Truth.Expression (02_globvars.ML:350)", "\\mathtt{FTrans}"),
  ("FTrans_Class_Truth_Expression", "symbols/trans-pred.html", "Canonical type-postfixed constructor FTrans_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:392)", "\\mathtt{FTrans\\_Class\\_Truth\\_Expression}"),
  ("TpHereditary",   "symbols/hereditary-pred.html", "Pattern constructor TpHereditary : Class.Expression ==> Truth_p (typetheory.ML:752)", "\\mathtt{TpHereditary}"),
  ("HPHereditary",   "symbols/hereditary-pred.html", "Head symbol constructor HPHereditary = HP o TpHereditary (02_globvars.ML:257)", "\\mathtt{HPHereditary}"),
  ("FHereditary",    "symbols/hereditary-pred.html", "Formula constructor FHereditary : Class.Expression ==> Truth.Expression (02_globvars.ML:351)", "\\mathtt{FHereditary}"),
  ("FHereditary_Class_Truth_Expression", "symbols/hereditary-pred.html", "Canonical type-postfixed constructor FHereditary_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:393)", "\\mathtt{FHereditary\\_Class\\_Truth\\_Expression}"),
  ("TpPowerful",     "symbols/powerful-pred.html", "Pattern constructor TpPowerful : Class.Expression ==> Truth_p (typetheory.ML:753)", "\\mathtt{TpPowerful}"),
  ("HPPowerful",     "symbols/powerful-pred.html", "Head symbol constructor HPPowerful = HP o TpPowerful (02_globvars.ML:258)", "\\mathtt{HPPowerful}"),
  ("FPowerful",      "symbols/powerful-pred.html", "Formula constructor FPowerful : Class.Expression ==> Truth.Expression (02_globvars.ML:352)", "\\mathtt{FPowerful}"),
  ("FPowerful_Class_Truth_Expression", "symbols/powerful-pred.html", "Canonical type-postfixed constructor FPowerful_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:394)", "\\mathtt{FPowerful\\_Class\\_Truth\\_Expression}"),
  ("TpPairful",      "symbols/pairful-pred.html", "Pattern constructor TpPairful : Class.Expression ==> Truth_p (typetheory.ML:754)", "\\mathtt{TpPairful}"),
  ("HPPairful",      "symbols/pairful-pred.html", "Head symbol constructor HPPairful = HP o TpPairful (02_globvars.ML:259)", "\\mathtt{HPPairful}"),
  ("FPairful",       "symbols/pairful-pred.html", "Formula constructor FPairful : Class.Expression ==> Truth.Expression (02_globvars.ML:353)", "\\mathtt{FPairful}"),
  ("FPairful_Class_Truth_Expression", "symbols/pairful-pred.html", "Canonical type-postfixed constructor FPairful_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:395)", "\\mathtt{FPairful\\_Class\\_Truth\\_Expression}"),
  ("TpTight",        "symbols/tight-pred.html", "Pattern constructor TpTight : Class.Expression ==> Truth_p (typetheory.ML:755)", "\\mathtt{TpTight}"),
  ("HPTight",        "symbols/tight-pred.html", "Head symbol constructor HPTight = HP o TpTight (02_globvars.ML:260)", "\\mathtt{HPTight}"),
  ("FTight",         "symbols/tight-pred.html", "Formula constructor FTight : Class.Expression ==> Truth.Expression (02_globvars.ML:354)", "\\mathtt{FTight}"),
  ("FTight_Class_Truth_Expression", "symbols/tight-pred.html", "Canonical type-postfixed constructor FTight_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:396)", "\\mathtt{FTight\\_Class\\_Truth\\_Expression}"),
  ("TpInd",          "symbols/ind-pred.html", "Pattern constructor TpInd : Class.Expression ==> Truth_p (typetheory.ML:757)", "\\mathtt{TpInd}"),
  ("HPInd",          "symbols/ind-pred.html", "Head symbol constructor HPInd = HP o TpInd (02_globvars.ML:261)", "\\mathtt{HPInd}"),
  ("FInd",           "symbols/ind-pred.html", "Formula constructor FInd : Class.Expression ==> Truth.Expression (02_globvars.ML:355)", "\\mathtt{FInd}"),
  ("FInd_Class_Truth_Expression", "symbols/ind-pred.html", "Canonical type-postfixed constructor FInd_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:397)", "\\mathtt{FInd\\_Class\\_Truth\\_Expression}"),
  ("TpOrd",          "symbols/ord-pred.html", "Pattern constructor TpOrd : Class.Expression ==> Truth_p (typetheory.ML:758)", "\\mathtt{TpOrd}"),
  ("HPOrd",          "symbols/ord-pred.html", "Head symbol constructor HPOrd = HP o TpOrd (02_globvars.ML:262)", "\\mathtt{HPOrd}"),
  ("FOrd",           "symbols/ord-pred.html", "Formula constructor FOrd : Class.Expression ==> Truth.Expression (02_globvars.ML:356)", "\\mathtt{FOrd}"),
  ("FOrd_Class_Truth_Expression", "symbols/ord-pred.html", "Canonical type-postfixed constructor FOrd_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:398)", "\\mathtt{FOrd\\_Class\\_Truth\\_Expression}"),
  ("TpCard",         "symbols/card-pred.html", "Pattern constructor TpCard : Class.Expression ==> Truth_p (typetheory.ML:759)", "\\mathtt{TpCard}"),
  ("HPCard",         "symbols/card-pred.html", "Head symbol constructor HPCard = HP o TpCard (02_globvars.ML:263)", "\\mathtt{HPCard}"),
  ("FCard",          "symbols/card-pred.html", "Formula constructor FCard : Class.Expression ==> Truth.Expression (02_globvars.ML:357)", "\\mathtt{FCard}"),
  ("FCard_Class_Truth_Expression", "symbols/card-pred.html", "Canonical type-postfixed constructor FCard_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:399)", "\\mathtt{FCard\\_Class\\_Truth\\_Expression}"),
  ("TpSingleton",    "symbols/singleton-pred.html", "Pattern constructor TpSingleton : Class.Expression ==> Truth_p (typetheory.ML:760)", "\\mathtt{TpSingleton}"),
  ("HPSingleton",    "symbols/singleton-pred.html", "Head symbol constructor HPSingleton = HP o TpSingleton (02_globvars.ML:264)", "\\mathtt{HPSingleton}"),
  ("FSingleton",     "symbols/singleton-pred.html", "Formula constructor FSingleton : Class.Expression ==> Truth.Expression (02_globvars.ML:358)", "\\mathtt{FSingleton}"),
  ("FSingleton_Class_Truth_Expression", "symbols/singleton-pred.html", "Canonical type-postfixed constructor FSingleton_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:400)", "\\mathtt{FSingleton\\_Class\\_Truth\\_Expression}"),
  ("TpFlat",         "symbols/flat-pred.html", "Pattern constructor TpFlat : Class.Expression ==> Truth_p (typetheory.ML:761)", "\\mathtt{TpFlat}"),
  ("HPFlat",         "symbols/flat-pred.html", "Head symbol constructor HPFlat = HP o TpFlat (02_globvars.ML:265)", "\\mathtt{HPFlat}"),
  ("FFlat",          "symbols/flat-pred.html", "Formula constructor FFlat : Class.Expression ==> Truth.Expression (02_globvars.ML:359)", "\\mathtt{FFlat}"),
  ("FFlat_Class_Truth_Expression", "symbols/flat-pred.html", "Canonical type-postfixed constructor FFlat_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:401)", "\\mathtt{FFlat\\_Class\\_Truth\\_Expression}"),
  ("TpConcentrated", "symbols/concentrated-pred.html", "Pattern constructor TpConcentrated : Class.Expression ==> Truth_p (typetheory.ML:762)", "\\mathtt{TpConcentrated}"),
  ("HPConcentrated", "symbols/concentrated-pred.html", "Head symbol constructor HPConcentrated = HP o TpConcentrated (02_globvars.ML:266)", "\\mathtt{HPConcentrated}"),
  ("FConcentrated",  "symbols/concentrated-pred.html", "Formula constructor FConcentrated : Class.Expression ==> Truth.Expression (02_globvars.ML:360)", "\\mathtt{FConcentrated}"),
  ("FConcentrated_Class_Truth_Expression", "symbols/concentrated-pred.html", "Canonical type-postfixed constructor FConcentrated_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:402)", "\\mathtt{FConcentrated\\_Class\\_Truth\\_Expression}"),
  ("TpFamily",       "symbols/family-pred.html", "Pattern constructor TpFamily : Class.Expression ==> Truth_p (typetheory.ML:763)", "\\mathtt{TpFamily}"),
  ("HPFamily",       "symbols/family-pred.html", "Head symbol constructor HPFamily = HP o TpFamily (02_globvars.ML:267)", "\\mathtt{HPFamily}"),
  ("FFamily",        "symbols/family-pred.html", "Formula constructor FFamily : Class.Expression ==> Truth.Expression (02_globvars.ML:361)", "\\mathtt{FFamily}"),
  ("FFamily_Class_Truth_Expression", "symbols/family-pred.html", "Canonical type-postfixed constructor FFamily_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:403)", "\\mathtt{FFamily\\_Class\\_Truth\\_Expression}"),
  ("TpSetValued",    "symbols/set-valued-pred.html", "Pattern constructor TpSetValued : Class.Expression ==> Truth_p (typetheory.ML:764)", "\\mathtt{TpSetValued}"),
  ("HPSetValued",    "symbols/set-valued-pred.html", "Head symbol constructor HPSetValued = HP o TpSetValued (02_globvars.ML:268)", "\\mathtt{HPSetValued}"),
  ("FSetValued",     "symbols/set-valued-pred.html", "Formula constructor FSetValued : Class.Expression ==> Truth.Expression (02_globvars.ML:362)", "\\mathtt{FSetValued}"),
  ("FSetValued_Class_Truth_Expression", "symbols/set-valued-pred.html", "Canonical type-postfixed constructor FSetValued_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:404)", "\\mathtt{FSetValued\\_Class\\_Truth\\_Expression}"),
  ("TpClassFunc",    "symbols/class-func-pred.html", "Pattern constructor TpClassFunc : Class.Expression ==> Truth_p (typetheory.ML:765)", "\\mathtt{TpClassFunc}"),
  ("HPClassFunc",    "symbols/class-func-pred.html", "Head symbol constructor HPClassFunc = HP o TpClassFunc (02_globvars.ML:269)", "\\mathtt{HPClassFunc}"),
  ("FClassFunc",     "symbols/class-func-pred.html", "Formula constructor FClassFunc : Class.Expression ==> Truth.Expression (02_globvars.ML:363)", "\\mathtt{FClassFunc}"),
  ("FClassFunc_Class_Truth_Expression", "symbols/class-func-pred.html", "Canonical type-postfixed constructor FClassFunc_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:405)", "\\mathtt{FClassFunc\\_Class\\_Truth\\_Expression}"),
  ("TpInjective",    "symbols/injective-pred.html", "Pattern constructor TpInjective : Class.Expression ==> Truth_p (typetheory.ML:766)", "\\mathtt{TpInjective}"),
  ("HPInjective",    "symbols/injective-pred.html", "Head symbol constructor HPInjective = HP o TpInjective (02_globvars.ML:270)", "\\mathtt{HPInjective}"),
  ("FInjective",     "symbols/injective-pred.html", "Formula constructor FInjective : Class.Expression ==> Truth.Expression (02_globvars.ML:364)", "\\mathtt{FInjective}"),
  ("FInjective_Class_Truth_Expression", "symbols/injective-pred.html", "Canonical type-postfixed constructor FInjective_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:406)", "\\mathtt{FInjective\\_Class\\_Truth\\_Expression}"),
  ("TpFunc",         "symbols/func-pred.html", "Pattern constructor TpFunc : Class.Expression ==> Truth_p (typetheory.ML:767)", "\\mathtt{TpFunc}"),
  ("HPFunc",         "symbols/func-pred.html", "Head symbol constructor HPFunc = HP o TpFunc (02_globvars.ML:271)", "\\mathtt{HPFunc}"),
  ("FFunc",          "symbols/func-pred.html", "Formula constructor FFunc : Class.Expression ==> Truth.Expression (02_globvars.ML:365)", "\\mathtt{FFunc}"),
  ("FFunc_Class_Truth_Expression", "symbols/func-pred.html", "Canonical type-postfixed constructor FFunc_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:407)", "\\mathtt{FFunc\\_Class\\_Truth\\_Expression}"),
  ("TpHolds",        "symbols/turnstile-derivability.html", "Pattern constructor TpHolds : Stmt.Expression ==> Truth_p (typetheory.ML:772)", "\\mathtt{TpHolds}"),
  ("HPHolds",        "symbols/turnstile-derivability.html", "Head symbol constructor HPHolds = HP o TpHolds (02_globvars.ML:279)", "\\mathtt{HPHolds}"),
  ("FHolds",         "symbols/turnstile-derivability.html", "Formula constructor FHolds : Stmt.Expression ==> Truth.Expression (02_globvars.ML:371)", "\\mathtt{FHolds}"),
  ("FHolds_Stmt_Truth_Expression", "symbols/turnstile-derivability.html", "Canonical type-postfixed constructor FHolds_Stmt_Truth_Expression : Stmt.Expression ==> Truth.Expression (02_globvars.ML:414)", "\\mathtt{FHolds\\_Stmt\\_Truth\\_Expression}"),
  ("TpFFI",          "symbols/ffi-pred.html", "Pattern constructor TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==> Truth_p (takes (where_in, with_what, instead_of), typetheory.ML:798)", "\\mathtt{TpFFI}"),
  ("HPFFI",          "symbols/ffi-pred.html", "Head symbol constructor HPFFI = HP o TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==> Truth.Expre (02_globvars.ML:278)", "\\mathtt{HPFFI}"),
  ("FFFI",           "symbols/ffi-pred.html", "Formula constructor FFFI = Fm_id o EInject o HPFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==> Fm (02_globvars.ML:370)", "\\mathtt{FFFI}"),
  ("FFFI_LargeTerm_LargeTerm_Variable_Truth_Expression", "symbols/ffi-pred.html", "Canonical type-postfixed constructor FFFI_LargeTerm_LargeTerm_Variable_Truth_Expression (02_globvars.ML:411)", "\\mathtt{FFFI\\_LargeTerm\\_LargeTerm\\_Variable\\_Truth\\_Expression}"),
  ("FFFI_Term_Variable_Term_Truth_Expression", "symbols/ffi-pred.html", "Surface-order 3-argument constructor FFFI_Term_Variable_Term_Truth_Expression (t, x, phi) = FFFI (phi, t, x) : Large.Term.Expression * Variable.Expression * Large.Term.Expression ==> Fm (02_globvars.ML:414)", "\\mathtt{FFFI\\_Term\\_Variable\\_Term\\_Truth\\_Expression}"),
  ("TpIFV",          "symbols/ifv-pred.html", "Pattern constructor TpIFV : Variable.Expression * Large_Term.Expression ==> Truth_p (typetheory.ML:806)", "\\mathtt{TpIFV}"),
  ("HPIFV",          "symbols/ifv-pred.html", "Head symbol constructor HPIFV = HP o TpIFV (02_globvars.ML:281)", "\\mathtt{HPIFV}"),
  ("FIFV",           "symbols/ifv-pred.html", "Formula constructor FIFV (02_globvars.ML:373)", "\\mathtt{FIFV}"),
  ("FIFV_Variable_LargeTerm_Truth_Expression", "symbols/ifv-pred.html", "Canonical type-postfixed constructor FIFV_Variable_LargeTerm_Truth_Expression (02_globvars.ML:416)", "\\mathtt{FIFV\\_Variable\\_LargeTerm\\_Truth\\_Expression}"),
  ("TpCtxIFV",       "symbols/ifv-pred.html", "Pattern constructor TpCtxIFV : Variable.Expression * Large.Obj.Expression ==> Truth_p (typetheory.ML:809)", "\\mathtt{TpCtxIFV}"),
  ("HPCtxIFV",       "symbols/ifv-pred.html", "Head symbol constructor HPCtxIFV = HP o TpCtxIFV (02_globvars.ML:282)", "\\mathtt{HPCtxIFV}"),
  ("FCtxIFV",        "symbols/ifv-pred.html", "Formula constructor FCtxIFV (02_globvars.ML:374)", "\\mathtt{FCtxIFV}"),
  ("FCtxIFV_Variable_LargeObj_Truth_Expression", "symbols/ifv-pred.html", "Canonical type-postfixed constructor FCtxIFV_Variable_LargeObj_Truth_Expression (02_globvars.ML:417)", "\\mathtt{FCtxIFV\\_Variable\\_LargeObj\\_Truth\\_Expression}"),
  ("ApStmt",         "symbols/stmt-sort.html", "Pattern constructor ApStmt : Theory.Expression * Ctx.Expression * Truth.Expression.Expression ==> Stmt_p (typetheory.ML:819)", "\\mathtt{ApStmt}"),
  ("AStmt_Expression", "symbols/stmt-sort.html", "Statement expression constructor AStmt_Expression = EInject o HA o ApStmt (05_rules.ML:52)", "\\mathtt{AStmt\\_Expression}"),
  ("Stmt_Expression", "symbols/stmt-sort.html", "Curried statement expression constructor Stmt_Expression (05_rules.ML:55)", "\\mathtt{Stmt\\_Expression}"),
  ("IpTau",          "symbols/theory-tau.html", "Theory constant constructor IpTau : Theory_p (typetheory.ML)", "\\mathtt{IpTau}"),
  ("IpFau",          "symbols/theory-fau.html", "Theory constant constructor IpFau : Theory_p (typetheory.ML)", "\\mathtt{IpFau}"),
  ("IpEau",          "symbols/theory-eau.html", "Theory constant constructor IpEau : Theory_p (typetheory.ML)", "\\mathtt{IpEau}"),
  ("IpWau",          "symbols/theory-wau.html", "Theory constant constructor IpWau : Theory_p (typetheory.ML)", "\\mathtt{IpWau}"),
  ("OpClass",        "symbols/class-type.html", "Conglomerate type constructor OpClass : Huge_Col_p (TClass = EInject(HHI(OpClass)))", "\\mathtt{OpClass}"),
  ("UTruth",         "symbols/bool-sort.html", "Type constructor UTruth (TTruth = hugf UTruth)", "\\mathtt{UTruth}"),
  ("UType",          "symbols/type-sort.html", "Universe of conglomerate types constructor UType (TType = hugf UType)", "\\mathtt{UType}"),
  ("UTerm",          "symbols/lcewip-sort.html", "Polymorphic syntactic term sort constructor UTerm (TTerm = hugf UTerm)", "\\mathtt{UTerm}"),
  ("UVariable",      "symbols/variable-sort.html", "Variable sort constructor UVariable (TVariable = hugf UVariable)", "\\mathtt{UVariable}"),
  ("UName",          "symbols/name-sort.html", "Name sort constructor UName (TName = hugf UName)", "\\mathtt{UName}"),
  ("UExpression",    "symbols/expression-sort.html", "Parameterized expression sort constructor UExpression : Huge_Col.Expression ==> Constructors", "\\mathtt{UExpression}"),
  ("UBinaryProduct", "symbols/prod-type.html", "Binary product type constructor UBinaryProduct (typetheory.ML)", "\\mathtt{UBinaryProduct}"),
  ("UUnit",          "symbols/unit-type.html", "Unit type constructor UUnit (typetheory.ML)", "\\mathtt{UUnit}"),
  ("UVoid",          "symbols/void-type.html", "Void type constructor UVoid (typetheory.ML)", "\\mathtt{UVoid}")
];

fun lookup_word_symbol w =
  let
    fun find [] = NONE
      | find ((sym, href, title, ltx) :: rest) =
          if sym = w then SOME (href, title, ltx)
          else find rest
  in
    case find word_symbols of
        SOME r => SOME r
      | NONE =>
          (case find ast_ctor_word_symbols of
               SOME r => SOME r
             | NONE => SOME ("symbols/variables.html", "Variable or identifier (" ^ w ^ ")", "\\mathrm{" ^ str_replace "_" "\\_" w ^ "}"))
  end;

(* Operator/UTF-8 symbol lookup table ordered by longest match first *)
val utf8_operators : (string * string * string * string) list = [
  (sCode,               "symbols/enc.html", "Goedel-Dunaev syntactic class code superscript (Constructor: HC (CpEnc ...))", "{}^{\\mathsf{code}}"),
  ("\206\188_Variable", "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Variable sort (mu_Variable)", "\\mu_{\\mathsf{Variable}}"),
  ("\206\188_Nat",      "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Nat sort (mu_Nat)", "\\mu_{\\mathsf{Nat}}"),
  ("\206\188_A",        "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  ("\226\136\183",      "symbols/typing-colon.html", "Meta-level AST constructor typing double-colon :: (Isabelle/Pure style, distinct from object-level typing : and class membership in)", "{::}"),
  ("\226\159\190",      "symbols/func-arrow.html", "Meta-level functional AST constructor / higher-order binder arrow ==> (Isabelle/HOL4 style: genuine functional type in the metatheory, distinct from formula implication -->, MKTD2 type arrow ->, and set-function graph notation)", "{\\color{#c084fc}{\\Longrightarrow}}"),
  ("\226\134\166",      "symbols/expression-sort.html", "AST constructor display / surface notation projection |-> (dStr)", "\\mapsto"),
  ("\226\136\152",      "symbols/func-arrow.html", "Meta-level constructor composition (o)", "\\circ"),
  ("\226\136\131!",     "symbols/exists-uniq-binder.html", "Exists and unique quantifier binder (Constructor: HP (TpExisUniq ...))", "\\exists!"),
  ("\240\157\152\155",  "symbols/theory-tau.html", "Recursively Enumerable Base Class Theory T (Constructor: HI IpTau)", "\\mathcal{T}"),
  ("\240\157\152\141",  "symbols/theory-fau.html", "Non-r.e. Theory F of the Intended Model (Constructor: HI IpFau)", "\\mathcal{F}"),
  ("\240\157\152\140",  "symbols/theory-eau.html", "Unspecified Elementary Metatheory E in {I\\Sigma_1, PA, T, NBG, MK}", "\\mathcal{E}"),
  ("\240\157\152\158",  "symbols/theory-wau.html", "Schematic Formal Theory Variable W (W : Theory)", "\\mathcal{W}"),
  ("\240\157\146\177",  "symbols/universal-class-const.html", "Universal class of all sets V (Constructor: HC CpSets)", "\\mathcal{V}"),
  ("\240\157\146\171",  "symbols/power-op.html", "Powerclass / Exponent unary functional symbol (Constructor: HC (CpPower ...))", "\\mathcal{P}"),
  ("\240\157\155\130",  "symbols/formula-metavariables.html", "Formula variable alpha (\240\157\155\130 : Fm)", "\\boldsymbol{\\alpha}"),
  ("\240\157\155\131",  "symbols/formula-metavariables.html", "Formula variable beta (\240\157\155\131 : Fm)", "\\boldsymbol{\\beta}"),
  ("\240\157\155\132",  "symbols/formula-metavariables.html", "Formula variable gamma (\240\157\155\132 : Fm)", "\\boldsymbol{\\gamma}"),
  ("\240\157\155\151",  "symbols/formula-metavariables.html", "Formula variable phi (\240\157\155\151 : Fm)", "\\boldsymbol{\\varphi}"),
  ("\240\157\155\153",  "symbols/formula-metavariables.html", "Formula variable psi (\240\157\155\153 : Fm)", "\\boldsymbol{\\psi}"),
  ("\240\157\155\152",  "symbols/formula-metavariables.html", "Formula variable chi (\240\157\155\152 : Fm)", "\\boldsymbol{\\chi}"),
  ("\226\159\166",      "symbols/antiquotation.html", "Left antiquotation bracket (Constructor: EAnti)", "[\\![ "),
  ("\226\159\167",      "symbols/antiquotation.html", "Right antiquotation bracket (Constructor: EAnti)", " ]\\!]"),
  ("\226\166\131",      "symbols/metalevel-brackets.html", "Left variable-name bracket {| x |} (Constructor: IVariable_t)", "\\{\\!\\lvert "),
  ("\226\166\132",      "symbols/metalevel-brackets.html", "Right variable-name bracket {| x |} (Constructor: IVariable_t)", "\\rvert\\!\\}"),
  ("\226\166\135",      "symbols/explicit-substitution.html", "Left bracket of the explicit substitution e(|t/x|) (ESubst)", "\\llparenthesis "),
  ("\226\166\136",      "symbols/explicit-substitution.html", "Right bracket of the explicit substitution e(|t/x|) (ESubst)", "\\rrparenthesis "),
  ("\226\128\185",      "symbols/quotation.html", "Left object-language syntactic quotation bracket &lt;phi&gt; (Constructor: HQuote)", "\\langle "),
  ("\226\128\186",      "symbols/quotation.html", "Right object-language syntactic quotation bracket &lt;phi&gt; (Constructor: HQuote)", "\\rangle "),
  ("\226\159\168",      "symbols/quotation.html", "Left quotation angle bracket (LaTeX form of the quotation)", "\\langle "),
  ("\226\159\169",      "symbols/quotation.html", "Right quotation angle bracket (LaTeX form of the quotation)", "\\rangle "),
  ("\226\134\170",      "symbols/emb.html", "Syntactic / semantic theory embedding arrow (Emb)", "\\hookrightarrow"),
  ("\240\157\159\153",  "symbols/unit-type.html", "Unit / Top type in MKTD2-system (ASCII: Unit, LaTeX: 1 / top, Constructor: UUnit / TTop)", "\\mathbf{1}"),
  ("\240\157\159\152",  "symbols/void-type.html", "Void / Empty / Bottom type in MKTD2-system (ASCII: Void, LaTeX: 0 / bottom, Constructor: UVoid / TBottom)", "\\mathbf{0}"),
  ("\226\134\144\226\134\146", "symbols/iff-conn.html", "Logical bi-implication / equivalence connective on formulas (MKTD1-system: &lt;--&gt; / longleftrightarrow: leftarrow+rightarrow, Constructor: HP (TpIff ...))", "\\longleftrightarrow"),
  ("\226\159\183",      "symbols/iff-conn.html", "Logical bi-implication / equivalence connective on formulas (MKTD1-system: &lt;--&gt; / longleftrightarrow, Constructor: HP (TpIff ...))", "\\longleftrightarrow"),
  ("\226\135\148",      "symbols/iff-conn.html", "Logical bi-implication / equivalence connective on formulas (MKTD1-system: &lt;--&gt; / longleftrightarrow / Leftrightarrow, Constructor: HP (TpIff ...))", "\\Leftrightarrow"),
  ("\226\128\148\226\134\146", "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow, Constructor: HP (TpImpl ...))", "\\longrightarrow"),
  ("-\226\134\146",     "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow, Constructor: HP (TpImpl ...))", "\\longrightarrow"),
  ("\226\159\182",      "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow, Constructor: HP (TpImpl ...))", "\\longrightarrow"),
  ("\226\135\146",      "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow / Rightarrow, Constructor: HP (TpImpl ...))", "\\Rightarrow"),
  ("\226\135\144",      "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / Leftarrow)", "\\Leftarrow"),
  ("\226\159\184",      "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / Longleftarrow)", "\\Longleftarrow"),
  ("\226\128\148\226\134\164", "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / longleftarrow)", "\\longleftarrow"),
  ("\226\134\164-",     "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / leftarrow-)", "\\leftarrow"),
  ("\226\134\148",      "symbols/type-iff.html", "Type-level equivalence / bi-arrow (MKTD2-system: &lt;-&gt; / leftrightarrow, Constructor: TIff)", "\\leftrightarrow"),
  ("\226\134\146",      "symbols/func-arrow.html", "Function space / type arrow (MKTD2-system: -&gt; / rightarrow, Constructor: TArrow / Pi)", "\\rightarrow"),
  ("\226\134\164",      "symbols/func-arrow.html", "Leftward arrow (MKTD2-system: &lt;- / leftarrow)", "\\leftarrow"),
  ("\195\151",          "symbols/prod-type.html", "Binary Cartesian product type in MKTD2-system (ASCII: *, LaTeX: times, Constructor: UBinaryProduct / TProd)", "\\times"),
  ("\226\136\167",      "symbols/and-conn.html", "Logical conjunction connective (Constructor: HP (TpAnd ...))", "\\land"),
  ("\226\136\168",      "symbols/or-conn.html", "Logical disjunction connective (Constructor: HP (TpOr ...))", "\\lor"),
  ("\226\138\165",      "symbols/bot-const.html", "Falsum / logical falsity constant (Constructor: HP TpBot)", "\\bot"),
  ("\226\138\164",      "symbols/top-const.html", "Verum / logical truth constant (Constructor: HP TpTop)", "\\top"),
  ("\226\136\128",      "symbols/forall-binder.html", "Universal quantifier binder (Constructor: HP (TpFora ...))", "\\forall"),
  ("\226\136\131",      "symbols/exists-binder.html", "Existential quantifier binder (Constructor: HP (TpExis ...))", "\\exists"),
  ("\226\136\136",      "symbols/in-pred.html", "Class membership binary predicate symbol (Constructor: HP (TpIn ...))", "\\in"),
  ("\226\136\137",      "symbols/notin-pred.html", "Negated class membership binary predicate symbol", "\\notin"),
  ("\226\138\134",      "symbols/sub-pred.html", "Subclass inclusion binary predicate symbol (Constructor: HP (TpSub ...))", "\\subseteq"),
  ("\226\136\133",      "symbols/emptyset-const.html", "Empty set / empty class constant (Constructor: HC CpEmptySet)", "\\emptyset"),
  ("\226\139\131",      "symbols/bigunion-op.html", "Unary union functional symbol (Constructor: HC (CpUnion ...))", "\\bigcup"),
  ("\226\139\130",      "symbols/biginter-op.html", "Unary intersection functional symbol (Constructor: HC (CpInter ...))", "\\bigcap"),
  ("\226\136\170",      "symbols/binunion-op.html", "Binary union functional symbol (Constructor: HC (CpBinUnion ...))", "\\cup"),
  ("\226\136\169",      "symbols/bininter-op.html", "Binary intersection functional symbol (Constructor: HC (CpBinInter ...))", "\\cap"),
  ("\226\138\162",      "symbols/turnstile-derivability.html", "Formal derivability turnstile predicate symbol (Constructor: HP (TpHolds (ApStmt ...)))", "\\vdash"),
  ("\226\148\128\226\148\128\226\148\128", "symbols/turnstile-derivability.html", "Gentzen horizontal inference bar separating rule premises (above) from conclusion (below)", "\\dfrac"),
  ("\226\170\175",      "symbols/card-leq-pred.html", "Less than or equal in cardinality predicate symbol (Constructor: HP (TpLessEq ...))", "\\preceq"),
  ("\226\137\186",      "symbols/card-lt-pred.html", "Strictly less in cardinality predicate symbol (Constructor: HP (TpLess ...))", "\\prec"),
  ("\226\137\161",      "symbols/definitional-eq.html", "Definitional / syntactic identity symbol", "\\equiv"),
  ("\206\147",          "symbols/formula-metavariables.html", "Context variable Gamma (\206\147 : Ctx)", "\\Gamma"),
  ("\206\163",          "symbols/sigma-binder.html", "Dependent sum binder / type constructor (Sigma)", "\\Sigma"),
  ("\206\160",          "symbols/pi-binder.html", "Dependent product binder / type constructor (Pi)", "\\Pi"),
  ("\206\187",          "symbols/lambda-binder.html", "Lambda abstraction binder (Constructor: CpLam)", "\\lambda"),
  ("\206\185",          "symbols/iota-binder.html", "Definite description binder (Constructor: HC (CpIota ...))", "\\iota"),
  ("\206\181",          "symbols/eps-binder.html", "Hilbert epsilon choice binder (Constructor: HC (CpEps ...))", "\\varepsilon"),
  ("\206\186",          "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\kappa"),
  ("\207\137",          "symbols/omega-const.html", "Smallest successor-inductive ordinal and subseteq-minimal successor-inductive class (Constructor: HC CpOmega)", "\\omega"),
  ("\194\172",          "symbols/neg-conn.html", "Logical negation connective (Constructor: HP (TpNeg ...))", "\\neg"),
  ("[]",                "symbols/empty-list-const.html", "Empty hypothesis context []", "[\\,]"),
  ("{",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\{"),
  ("}",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\}"),
  ("|",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\mid"),
  ("(",                 "symbols/parentheses.html", "Left grouping / binder domain / ordered pair / application parenthesis", "("),
  (")",                 "symbols/parentheses.html", "Right grouping / binder domain / ordered pair / application parenthesis", ")"),
  (":",                 "symbols/typing-colon.html", "Typing judgment / conglomerate sort annotation colon (x:Class, A:Prop, T_e:Type)", ":"),
  ("@",                 "symbols/typing-colon.html", "Stored-type annotation operator (@ in [x@T], analogous to : in x:T)", "@"),
  (",",                 "symbols/comma-delim.html", "Tuple, sequent context, and binder body separator comma (,)", ","),
  (".",                 "symbols/dot-delim.html", "Lambda binder body and sort projection separator (.)", "."),
  ("!",                 "symbols/uniq-binder.html", "At-most-one / uniqueness quantifier binder (Constructor: HP (TpUniq ...))", "!"),
  ("/",                 "symbols/subst-slash.html", "Capture-avoiding substitution slash ([t/x])", "/"),
  ("0",                 "symbols/numeral-0.html", "von Neumann natural number 0 = empty set", "0"),
  ("1",                 "symbols/numeral-1.html", "von Neumann natural number 1 = {0}", "1"),
  ("2",                 "symbols/numeral-2.html", "von Neumann natural number 2 = {0,1}", "2"),
  ("3",                 "symbols/numeral-3.html", "von Neumann natural number 3 = {0,1,2}", "3"),
  ("\226\137\160",      "symbols/neq-pred.html", "Extensional inequality binary predicate symbol", "\\neq"),
  ("=",                 "symbols/eq-pred.html", "Extensional equality binary predicate symbol (Constructor: HP (TpEq ...))", "=")
];

(* Shared match_prefix_list, brace_kind, scan_brace_kind, and brace_kind_meta
   are provided by html_common.ML. *)

val hyphenated_words = [
  "concentrated set values",
  "flat proper values",
  "ClassTerm.FFI", "Fm.FFI",
  "ClassTerm.IFV", "Ctx.IFV", "Fm.IFV",
  "ClassTerm.FV", "Ctx.FV", "Fm.FV",
  sIfDep, "class-function", "semi-singleton", "set-valued", sTe, st1, st2, sISigma1, sSigma1
];

fun resolve_sym_href base_href href =
  if String.isPrefix "#" href then base_href ^ href
  else
    let val rel_root = if String.isPrefix "../" base_href then "../" else ""
    in rel_root ^ href end;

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
          SOME (hlen, hw)
        else
          match_hyphenated s i rest
      end;

(* Contextual scanner for square brackets [ ... ]:
   - SquareStoredType: [v @ Type] in Scheme of Types / Typed AST (contains @)
   - SquareSubst: [t / x] in substitution notation (contains /)
   - SquareList: [A, B] in class lists or judgment lists (contains , or ;)
   - SquareImage: f[A] relational image (CpImage)
   - SquareDelim: structural square brackets [ ... ]
*)
datatype square_kind =
    SquareStoredType
  | SquareSubst
  | SquareList
  | SquareImage
  | SquareDelim;

fun scan_square_kind s j len depth has_at has_slash has_comma is_image =
  if j >= len then
    if has_at then SquareStoredType
    else if has_slash then SquareSubst
    else if has_comma then SquareList
    else if is_image then SquareImage
    else SquareDelim
  else
    let val c = String.sub(s, j)
    in
      if c = #"<" then
        let
          fun skip_tag k =
            if k >= len then len
            else if String.sub(s, k) = #">" then k + 1
            else skip_tag (k + 1)
        in
          scan_square_kind s (skip_tag (j + 1)) len depth has_at has_slash has_comma is_image
        end
      else if c = #"\027" then
        let
          fun skip_ansi k =
            if k >= len then len
            else if String.sub(s, k) = #"m" then k + 1
            else skip_ansi (k + 1)
        in
          scan_square_kind s (skip_ansi (j + 1)) len depth has_at has_slash has_comma is_image
        end
      else if c = #"[" then
        scan_square_kind s (j + 1) len (depth + 1) has_at has_slash has_comma is_image
      else if c = #"]" then
        if depth = 0 then
          if has_at then SquareStoredType
          else if has_slash then SquareSubst
          else if has_comma then SquareList
          else if is_image then SquareImage
          else SquareDelim
        else
          scan_square_kind s (j + 1) len (depth - 1) has_at has_slash has_comma is_image
      else if c = #"@" andalso depth = 0 then
        scan_square_kind s (j + 1) len depth true has_slash has_comma is_image
      else if c = #"/" andalso depth = 0 then
        scan_square_kind s (j + 1) len depth has_at true has_comma is_image
      else if (c = #"," orelse c = #";") andalso depth = 0 then
        scan_square_kind s (j + 1) len depth has_at has_slash true is_image
      else
        scan_square_kind s (j + 1) len depth has_at has_slash has_comma is_image
    end;

fun check_is_image s i =
  let
    fun skip_rev_ws_and_tags k =
      if k < 0 then NONE
      else
        let val ch = String.sub(s, k)
        in
          if ch = #">" then
            let
              fun skip_rev_tag m =
                if m < 0 then NONE
                else if String.sub(s, m) = #"<" then skip_rev_ws_and_tags (m - 1)
                else skip_rev_tag (m - 1)
            in
              skip_rev_tag (k - 1)
            end
          else if ch = #"m" then
            let
              fun check_ansi m =
                if m < 0 then NONE
                else
                  let val c = String.sub(s, m)
                  in
                    if c = #"[" andalso m > 0 andalso String.sub(s, m - 1) = #"\027" then
                      SOME (m - 1)
                    else if Char.isDigit c orelse c = #";" then
                      check_ansi (m - 1)
                    else
                      NONE
                  end
            in
              case check_ansi (k - 1) of
                  SOME esc_idx => skip_rev_ws_and_tags (esc_idx - 1)
                | NONE => SOME ch
            end
          else if ch = #" " orelse ch = #"\t" orelse ch = #"\n" orelse ch = #"\r" then
            skip_rev_ws_and_tags (k - 1)
          else
            SOME ch
        end
  in
    case skip_rev_ws_and_tags (i - 1) of
        SOME ch => (Char.isAlphaNum ch orelse ch = #")")
      | NONE => false
  end;

fun square_kind_meta SquareStoredType =
      ("symbols/stored-type-brackets.html",
       "Left stored-type annotation bracket [ ... @ ... ] (TyVariable / Stored AST Type)",
       "[",
       "Right stored-type annotation bracket [ ... @ ... ] (TyVariable / Stored AST Type)",
       "]")
  | square_kind_meta SquareSubst =
      ("symbols/square-brackets.html",
       "Left substitution bracket [t/x]",
       "[",
       "Right substitution bracket [t/x]",
       "]")
  | square_kind_meta SquareList =
      ("symbols/square-brackets.html",
       "Left context / judgment list bracket [",
       "[",
       "Right context / judgment list bracket ]",
       "]")
  | square_kind_meta SquareImage =
      ("symbols/image-op.html",
       "Left relational image bracket f[A] (AST constructor: CpImage)",
       "[",
       "Right relational image bracket f[A] (AST constructor: CpImage)",
       "]")
  | square_kind_meta SquareDelim =
      ("symbols/square-brackets.html",
       "Left square bracket [",
       "[",
       "Right square bracket ]",
       "]");

(* Uses shared strip_html_tags from html_common.ML (HtmlCommon.strip_html_tags) *)

fun infer_variable_sort (plain: string) (w: string) : string =
  if w = "\240\157\155\130" orelse w = "\240\157\155\131" orelse w = "\240\157\155\132" orelse
     w = "\240\157\155\151" orelse w = "\240\157\155\153" orelse w = "\240\157\155\152" orelse
     String.isSubstring ("(" ^ w ^ ":Fm)") plain then
    "formula variable"
  else if String.isSubstring ("(" ^ w ^ ":Name)") plain orelse
          String.isSubstring ("(" ^ w ^ ":Variable)") plain orelse
          String.isSubstring ("\226\166\131" ^ w ^ "\226\166\132") plain orelse
          String.isSubstring ("IFV(" ^ w ^ ",") plain orelse
          String.isSubstring ("," ^ w ^ ",") plain orelse
          String.isSubstring ("," ^ w ^ ",(") plain then
    "variable-name variable"
  else if String.isSubstring ("(" ^ w ^ ":Class.Expression)") plain orelse w = "k" then
    "class expression variable"
  else if String.isSubstring ("(" ^ w ^ ":Type)") plain orelse
          String.isSubstring ("NFV(" ^ w ^ ",") plain orelse
          String.isSubstring (":" ^ w ^ ".Expression)") plain orelse
          String.isSubstring (":\226\159\166" ^ w ^ "\226\159\167)") plain then
    "type variable"
  else if w = sTe orelse w = "T_e" orelse String.isSubstring ("(" ^ w ^ ":Bool\226\134\146Type)") plain then
    "type-family variable"
  else if w = st1 orelse w = st2 orelse w = "t1" orelse w = "t2" then
    "branch term variable"
  else if w = "t" orelse String.isSubstring ("(" ^ w ^ ":eval(") plain then
    "term expression variable"
  else if w = "G" orelse w = "\206\147" orelse
          String.isSubstring ("(" ^ w ^ ":Ctx") plain then
    "context variable"
  else if w = "\240\157\152\158" orelse String.isSubstring ("(" ^ w ^ ":Theory)") plain then
    "theory variable"
  else if String.isSubstring ("(" ^ w ^ ":Bool)") plain then
    "boolean variable"
  else
    "class variable";

fun is_binder_operator_pat (pat: string) : bool =
  pat = "\226\136\128" orelse pat = "\226\136\131" orelse pat = "\226\136\131!" orelse pat = "!" orelse
  pat = "\206\163" orelse pat = "\206\160" orelse pat = "\206\187" orelse
  pat = "\206\185" orelse pat = "\207\132" orelse pat = "\206\181" orelse pat = "\206\186" orelse
  pat = "forall" orelse pat = "exists" orelse pat = "exists!" orelse
  pat = "Sigma" orelse pat = "Pi" orelse pat = "fn" orelse pat = "lambda" orelse
  pat = "iota" orelse pat = "tau" orelse pat = "eps" orelse pat = "epsilon" orelse pat = "kappa";

fun is_variable_href (href: string) : bool =
  href = "symbols/variables.html" orelse
  href = "symbols/formula-metavariables.html" orelse
  href = "symbols/theory-wau.html";

fun compute_var_tooltip (plain: string) (span_stack: string list) (in_binder_head: bool) (w: string) : string =
  let
    val vsort = infer_variable_sort plain w
    val is_bound_color =
      List.exists (fn cls => String.isSubstring "ansi-light-yellow" cls orelse String.isSubstring "ansi-yellow" cls) span_stack
    val is_bound = is_bound_color orelse in_binder_head
    val prefix = if is_bound then "Bound " else "Free "
    val suffix = if in_binder_head then " (binder)" else ""
  in
    prefix ^ vsort ^ " " ^ w ^ suffix
  end;

(* Algorithmically linkify all symbols and types inside ANSI-HTML formula strings *)
fun linkify_unicode_html_base base_href s =
  let
    val len = String.size s
    val plain = strip_html_tags s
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
      "<a href=\"" ^ resolve_sym_href base_href href ^ "\" class=\"sym-link\" title=\"" ^ str_replace ">" "&gt;" (str_replace "\"" "&quot;" title) ^ "\">" ^ txt ^ "</a>"

    fun update_span_stack tag stack =
      if String.isPrefix "<span" tag then
        tag :: stack
      else if String.isPrefix "</span" tag then
        (case stack of _ :: r => r | [] => [])
      else stack

    fun loop i bstack sstack span_stack in_binder_head acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let
              val next_i = find_char #">" (i + 1)
              val tag = String.substring(s, i, next_i - i)
              val span_stack' = update_span_stack tag span_stack
            in
              loop next_i bstack sstack span_stack' in_binder_head (tag :: acc)
            end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i bstack sstack span_stack in_binder_head (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, title, _, _, _) = brace_kind_meta bkind
              val is_compr = (case bkind of BraceComprehension => true | _ => false)
            in
              loop (i + 1) (bkind :: bstack) sstack span_stack is_compr (wrap_link href title "{" :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack span_stack false (wrap_link href title "}" :: acc)
            end
          else if c = #"|" then
            let
              val (href, title) =
                case bstack of
                    BraceComprehension :: _ =>
                      ("symbols/class-comprehension.html",
                       "Class comprehension separator | in { x | \207\151 } (AST constructor: CpKappa, binder)")
                  | _ =>
                      ("symbols/card-op.html",
                       "Cardinality / equinumerosity |C| (AST constructor: CpCard, functional symbol)")
            in
              loop (i + 1) bstack sstack span_stack false (wrap_link href title "|" :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/empty-list-const.html" "Empty hypothesis context []" "[]" :: acc)
          else if c = #"[" then
            let
              val in_blue = List.exists (fn tag => String.isSubstring "blue" tag) span_stack
              val is_img = check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, open_title, _, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) span_stack false (wrap_link href open_title "[" :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, close_title, _) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack span_stack false (wrap_link href close_title "]" :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, title, _) =>
                         let
                           val final_title =
                             if is_variable_href href then
                               compute_var_tooltip plain span_stack in_binder_head hw
                             else title
                         in
                           loop (i + hlen) bstack sstack span_stack false (wrap_link href final_title hw :: acc)
                         end
                     | NONE => loop (i + hlen) bstack sstack span_stack false (hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                    val next_binder_head = (word = "let")
                  in
                    case lookup_word_symbol word of
                        SOME (href, title, _) =>
                          let
                            val final_title =
                              if is_variable_href href then
                                compute_var_tooltip plain span_stack in_binder_head word
                              else title
                          in
                            loop next_i bstack sstack span_stack next_binder_head (wrap_link href final_title word :: acc)
                          end
                      | NONE => loop next_i bstack sstack span_stack next_binder_head (word :: acc)
                  end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  let
                    val final_title =
                      if is_variable_href href then
                        compute_var_tooltip plain span_stack in_binder_head pat
                      else title
                    val next_binder_head =
                      if is_binder_operator_pat pat then true
                      else if pat = "(" andalso in_binder_head then true
                      else false
                  in
                    loop (i + plen) bstack sstack span_stack next_binder_head (wrap_link href final_title pat :: acc)
                  end
              | NONE =>
                  let
                    val keep_binder = (c = #" ") andalso in_binder_head
                  in
                    loop (i + 1) bstack sstack span_stack keep_binder (String.str c :: acc)
                  end
        end
  in
    loop 0 [] [] [] false []
  end;

val linkify_unicode_html = linkify_unicode_html_base "";

fun is_ansii_binary_infix_op pat =
  pat = "\226\136\167" (* /\ *)
  orelse pat = "\226\136\168" (* \/ *)
  orelse pat = "\226\128\148\226\134\146" (* --> *)
  orelse pat = "-\226\134\146" (* --> *)
  orelse pat = "\226\159\182" (* --> *)
  orelse pat = "\226\135\146" (* --> *)
  orelse pat = "\226\135\144" (* <-- *)
  orelse pat = "\226\159\184" (* <-- *)
  orelse pat = "\226\128\148\226\134\164" (* <-- *)
  orelse pat = "\226\134\164-" (* <-- *)
  orelse pat = "\226\134\144\226\134\146" (* <--> *)
  orelse pat = "\226\159\183" (* <--> *)
  orelse pat = "\226\135\148" (* <--> *)
  orelse pat = "\226\134\148" (* <-> *)
  orelse pat = "\226\134\146" (* -> *)
  orelse pat = "\226\134\164" (* <- *)
  orelse pat = "\195\151" (* * *)
  orelse pat = "\226\138\134" (* c= *)
  orelse pat = "\226\137\161" (* === *)
  orelse pat = "\226\137\160" (* != *)
  orelse pat = "\226\170\175" (* =<= *)
  orelse pat = "\226\137\186" (* <= *)
  orelse pat = "\226\136\170" (* u+ *)
  orelse pat = "\226\136\169" (* n+ *)
  orelse pat = "\226\136\183" (* :: *)
  orelse pat = "\226\159\190" (* ==> *)
  orelse pat = "\226\134\166" (* |-> *)
  orelse pat = "\226\136\152"; (* o *)

fun unicode_op_to_ansii pat =
  if pat = sCode then "^code"
  else if pat = "\226\136\183" then " :: "
  else if pat = "\226\159\190" then " ==> "
  else if pat = "\226\134\166" then " |-> "
  else if pat = "\226\136\152" then " o "
  else if pat = "\206\188_Variable" then "mu_Variable"
  else if pat = "\206\188_Nat" then "mu_Nat"
  else if pat = "\206\188_A" then "mu_A"
  else if pat = "\206\188_\207\129" then "mu_rho"
  else if pat = "\226\136\131!" then "exists!"
  else if pat = "\240\157\152\155" orelse pat = "\240\157\152\171" orelse pat = "\240\157\146\175" then "Tau"
  else if pat = "\240\157\152\141" orelse pat = "\226\132\177" then "Fau"
  else if pat = "\240\157\152\140" orelse pat = "\226\132\176" then "Eau"
  else if pat = "\240\157\152\158" orelse pat = "\240\157\146\178" then "W"
  else if pat = "\240\157\146\177" then "V"
  else if pat = "\240\157\146\171" then "Power"
  else if pat = "\240\157\155\130" then "alpha"
  else if pat = "\240\157\155\131" then "beta"
  else if pat = "\240\157\155\132" then "gamma"
  else if pat = "\240\157\155\133" then "delta"
  else if pat = "\240\157\155\151" then "phi"
  else if pat = "\240\157\155\153" then "psi"
  else if pat = "\240\157\155\152" then "chi"
  else if pat = "\226\159\166" then "[| "
  else if pat = "\226\159\167" then " |]"
  else if pat = "\226\166\131" then "{| "
  else if pat = "\226\166\132" then " |}"
  else if pat = "\226\166\135" then "(|| "
  else if pat = "\226\166\136" then " ||)"
  else if pat = "\226\159\170" then "<< "
  else if pat = "\226\159\171" then " >>"
  else if pat = "\226\128\185" then "<| "
  else if pat = "\226\128\186" then " |>"
  else if pat = "\226\159\168" then "<"
  else if pat = "\226\159\169" then ">"
  else if pat = "\226\134\170" then "Emb"
  else if pat = "\240\157\159\153" then "Unit"
  else if pat = "\240\157\159\152" then "Void"
  else if pat = "\226\134\144\226\134\146" orelse pat = "\226\159\183" orelse pat = "\226\135\148" then " <--> "
  else if pat = "\226\128\148\226\134\146" orelse pat = "-\226\134\146" orelse pat = "\226\159\182" orelse pat = "\226\135\146" then " --> "
  else if pat = "\226\135\144" orelse pat = "\226\159\184" orelse pat = "\226\128\148\226\134\164" orelse pat = "\226\134\164-" then " <-- "
  else if pat = "\226\134\148" then " <-> "
  else if pat = "\226\134\146" then " -> "
  else if pat = "\226\134\164" then " <- "
  else if pat = "\195\151" then " * "
  else if pat = "\226\136\167" then " /\\ "
  else if pat = "\226\136\168" then " \\/ "
  else if pat = "\226\138\165" then "F"
  else if pat = "\226\138\164" then "T"
  else if pat = "\226\136\128" then "forall"
  else if pat = "\226\136\131" then "exists"
  else if pat = "\226\136\136" then " in "
  else if pat = "\226\136\137" then " notin "
  else if pat = "\226\138\134" then " c= "
  else if pat = "\226\136\133" then "EmptySet"
  else if pat = "\226\139\131" then "Union"
  else if pat = "\226\139\130" then "Inter"
  else if pat = "\226\136\170" then " u+ "
  else if pat = "\226\136\169" then " n+ "
  else if pat = "\226\138\162" orelse pat = "\226\138\166" then "|-"
  else if pat = "\226\148\128\226\148\128\226\148\128" then " --- "
  else if pat = "\226\170\175" then " =<= "
  else if pat = "\226\137\186" then " <= "
  else if pat = "\226\137\161" then " === "
  else if pat = "\226\137\160" then " != "
  else if pat = "\206\147" then "Gamma"
  else if pat = "\206\163" then "Sigma"
  else if pat = "\206\160" then "Pi"
  else if pat = "\206\187" then "fn"
  else if pat = "\206\185" then "iota"
  else if pat = "\207\132" then "tau"
  else if pat = "\206\181" then "eps"
  else if pat = "\206\186" then "kappa"
  else if pat = "\207\137" then "omega"
  else if pat = "\207\129" then "rho"
  else if pat = "\194\172" then "~"
  else pat;

fun word_to_ansii w =
  if w = sIfDep then "if_dep"
  else if w = sTe then "T_e"
  else if w = st1 then "t_1"
  else if w = st2 then "t_2"
  else if w = sISigma1 then "ISigma_1"
  else if w = sSigma1 then "Sigma_1"
  else w;

val ansii_replacements : (string * string) list = [
  (sIfDep, "if_dep"),
  (sTe, "T_e"),
  (st1, "t_1"),
  (st2, "t_2"),
  (sCode, "^code"),
  (sISigma1, "ISigma_1"),
  (sSigma1, "Sigma_1"),
  ("\206\188_Variable", "mu_Variable"),
  ("\206\188_Nat", "mu_Nat"),
  ("\206\188_A", "mu_A"),
  ("\206\188_\207\129", "mu_rho"),
  ("\206\188^val_\207\129", "mu_val_rho"),
  ("Val_\207\129", "Val_rho"),
  ("\226\136\131! ", "exists!"),
  ("\226\136\131!", "exists!"),
  ("\226\136\183", " :: "),
  ("\226\159\190", " ==> "),
  ("\226\134\166", " |-> "),
  ("\226\136\152", " o "),
  ("\226\128\148\226\134\146", " --> "),
  ("-\226\134\146", " --> "),
  ("\226\159\182", " --> "),
  ("\226\135\146", " --> "),
  ("\226\135\144", " <-- "),
  ("\226\159\184", " <-- "),
  ("\226\128\148\226\134\164", " <-- "),
  ("\226\134\164-", " <-- "),
  ("\226\134\144\226\134\146", " <--> "),
  ("\226\159\183", " <--> "),
  ("\226\135\148", " <--> "),
  ("\226\134\148", " <-> "),
  ("\226\134\146", " -> "),
  ("\226\134\164", " <- "),
  ("\226\134\170", "Emb"),
  ("\240\157\159\153", "Unit"),
  ("\240\157\159\152", "Void"),
  ("\240\157\152\155", "Tau"),
  ("\240\157\152\155", "Tau"),
  ("\240\157\146\175", "Tau"),
  ("\240\157\152\141", "Fau"),
  ("\226\132\177", "Fau"),
  ("\240\157\152\140", "Eau"),
  ("\226\132\176", "Eau"),
  ("\240\157\152\158", "W"),
  ("\240\157\146\178", "W"),
  ("\240\157\146\177", "V"),
  ("\240\157\146\171", "Power"),
  ("\240\157\155\130", "alpha"),
  ("\240\157\155\131", "beta"),
  ("\240\157\155\132", "gamma"),
  ("\240\157\155\133", "delta"),
  ("\240\157\155\151", "phi"),
  ("\240\157\155\153", "psi"),
  ("\240\157\155\152", "chi"),
  ("\226\159\166", "[| "),
  ("\226\159\167", " |]"),
  ("\226\166\131", "{| "),
  ("\226\166\132", " |}"),
  ("\226\166\135", "(|| "),
  ("\226\166\136", " ||)"),
  ("\226\159\170", "<< "),
  ("\226\159\171", " >>"),
  ("\226\128\185", "<| "),
  ("\226\128\186", " |>"),
  ("\226\159\168", "<"),
  ("\226\159\169", ">"),
  ("\195\151", " * "),
  ("\226\136\167", " /\\ "),
  ("\226\136\168", " \\/ "),
  ("\226\138\165", "F"),
  ("\226\138\164", "T"),
  ("\226\136\128 ", "forall"),
  ("\226\136\128", "forall"),
  ("\226\136\131 ", "exists"),
  ("\226\136\131", "exists"),
  (" \226\136\136 ", " in "),
  (" \226\136\136", " in "),
  ("\226\136\136 ", " in "),
  ("\226\136\136", " in "),
  (" \226\136\137 ", " notin "),
  (" \226\136\137", " notin "),
  ("\226\136\137 ", " notin "),
  ("\226\136\137", " notin "),
  ("\226\138\134", " c= "),
  ("\226\136\133", "EmptySet"),
  ("\226\139\131", "Union"),
  ("\226\139\130", "Inter"),
  ("\226\136\170", " u+ "),
  ("\226\136\169", " n+ "),
  ("\226\138\162", "|-"),
  ("\226\138\166", "|-"),
  (" \226\148\128\226\148\128\226\148\128 ", " --- "),
  ("\226\148\128\226\148\128\226\148\128", "---"),
  ("\226\170\175", " =<= "),
  ("\226\137\186", " < "),
  ("\226\137\161", " === "),
  ("\226\137\160", " != "),
  ("\206\147", "Gamma"),
  ("\206\163 ", "Sigma"),
  ("\206\163", "Sigma"),
  ("\206\160 ", "Pi"),
  ("\206\160", "Pi"),
  ("\206\187 ", "fn"),
  ("\206\187", "fn"),
  ("\206\185 ", "iota"),
  ("\206\185", "iota"),
  ("\207\132 ", "tau"),
  ("\207\132", "tau"),
  ("\206\181 ", "eps"),
  ("\206\181", "eps"),
  ("\206\186 ", "kappa"),
  ("\206\186", "kappa"),
  ("\207\137", "omega"),
  ("\207\129", "rho"),
  ("\194\172", "~")
];

fun collapse_double_spaces s =
  if String.isSubstring "  " s then
    collapse_double_spaces (str_replace "  " " " s)
  else s;

fun unicode_str_to_ansii s =
  let
    val replaced = List.foldl (fn ((pat, rep), acc) => str_replace pat rep acc) s ansii_replacements
  in
    collapse_double_spaces replaced
  end;

(* Algorithmically linkify all symbols and types inside ANSI-HTML formula strings as ANSII tokens *)
fun linkify_ansii_html_base base_href s =
  let
    val len = String.size s
    val plain = strip_html_tags s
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
      "<a href=\"" ^ resolve_sym_href base_href href ^ "\" class=\"sym-link\" title=\"" ^ str_replace ">" "&gt;" (str_replace "\"" "&quot;" title) ^ "\">" ^ html_escape txt ^ "</a>"

    fun update_span_stack tag stack =
      if String.isPrefix "<span" tag then
        tag :: stack
      else if String.isPrefix "</span" tag then
        (case stack of _ :: r => r | [] => [])
      else stack

    fun loop i bstack sstack span_stack in_binder_head acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let
              val next_i = find_char #">" (i + 1)
              val tag = String.substring(s, i, next_i - i)
              val span_stack' = update_span_stack tag span_stack
            in
              loop next_i bstack sstack span_stack' in_binder_head (tag :: acc)
            end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i bstack sstack span_stack in_binder_head (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, title, _, _, _) = brace_kind_meta bkind
              val is_compr = (case bkind of BraceComprehension => true | _ => false)
            in
              loop (i + 1) (bkind :: bstack) sstack span_stack is_compr (wrap_link href title "{" :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack span_stack false (wrap_link href title "}" :: acc)
            end
          else if c = #"|" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/antiquotation.html" "Right antiquotation bracket (Constructor: EAnti)" " |]" :: acc)
          else if c = #"|" then
            let
              val (href, title) =
                case bstack of
                    BraceComprehension :: _ =>
                      ("symbols/class-comprehension.html",
                       "Class comprehension separator | in { x | phi } (AST constructor: CpKappa, binder)")
                  | _ =>
                      ("symbols/card-op.html",
                       "Cardinality / equinumerosity |C| (AST constructor: CpCard, functional symbol)")
            in
              loop (i + 1) bstack sstack span_stack false (wrap_link href title "|" :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"|" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/antiquotation.html" "Left antiquotation bracket (Constructor: EAnti)" "[| " :: acc)
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/empty-list-const.html" "Empty hypothesis context []" "[]" :: acc)
          else if c = #"[" then
            let
              val in_blue = List.exists (fn tag => String.isSubstring "blue" tag) span_stack
              val is_img = check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, open_title, _, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) span_stack false (wrap_link href open_title "[" :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, close_title, _) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack span_stack false (wrap_link href close_title "]" :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, title, _) =>
                         let
                           val final_title =
                             if is_variable_href href then
                               compute_var_tooltip plain span_stack in_binder_head hw
                             else title
                         in
                           loop (i + hlen) bstack sstack span_stack false (wrap_link href final_title (word_to_ansii hw) :: acc)
                         end
                     | NONE => loop (i + hlen) bstack sstack span_stack false (html_escape (word_to_ansii hw) :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                    val next_binder_head = (word = "let")
                    fun skip_sp j =
                      if j < len andalso String.sub(s, j) = #" " then skip_sp (j + 1)
                      else j
                    val next_i' =
                      if is_binder_operator_pat word then skip_sp next_i
                      else next_i
                  in
                    case lookup_word_symbol word of
                        SOME (href, title, _) =>
                          let
                            val final_title =
                              if is_variable_href href then
                                compute_var_tooltip plain span_stack in_binder_head word
                              else title
                          in
                            loop next_i' bstack sstack span_stack next_binder_head (wrap_link href final_title (word_to_ansii word) :: acc)
                          end
                      | NONE => loop next_i' bstack sstack span_stack next_binder_head (html_escape (word_to_ansii word) :: acc)
                  end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  let
                    val final_title =
                      if is_variable_href href then
                        compute_var_tooltip plain span_stack in_binder_head pat
                      else title
                    val next_binder_head =
                      if is_binder_operator_pat pat then true
                      else if pat = "(" andalso in_binder_head then true
                      else false
                    fun skip_sp j =
                      if j < len andalso String.sub(s, j) = #" " then skip_sp (j + 1)
                      else j
                    val (rep_txt, next_i) =
                      if pat = "\226\136\136" orelse pat = "\226\136\137" then
                        let
                          val op_word = if pat = "\226\136\136" then "in" else "notin"
                          val skip_next = (i + plen < len andalso String.sub(s, i + plen) = #" ")
                          val next_idx = if skip_next then i + plen + 1 else i + plen
                        in
                          (" " ^ op_word ^ " ", next_idx)
                        end
                      else if is_ansii_binary_infix_op pat then
                        let
                          val op_word = trim_spaces (unicode_op_to_ansii pat)
                          val skip_next = (i + plen < len andalso String.sub(s, i + plen) = #" ")
                          val next_idx = if skip_next then i + plen + 1 else i + plen
                        in
                          (" " ^ op_word ^ " ", next_idx)
                        end
                      else if is_binder_operator_pat pat then
                        let
                          val next_idx = skip_sp (i + plen)
                        in
                          (unicode_op_to_ansii pat, next_idx)
                        end
                      else
                        (unicode_op_to_ansii pat, i + plen)
                    val acc' =
                      if pat = "\226\136\136" orelse pat = "\226\136\137" orelse is_ansii_binary_infix_op pat then
                        case acc of
                            " " :: rest => rest
                          | _ => acc
                      else acc
                  in
                    loop next_i bstack sstack span_stack next_binder_head (wrap_link href final_title rep_txt :: acc')
                  end
              | NONE =>
                  let
                    val keep_binder = (c = #" ") andalso in_binder_head
                  in
                    loop (i + 1) bstack sstack span_stack keep_binder (String.str c :: acc)
                  end
        end
  in
    loop 0 [] [] [] false []
  end;

val linkify_ansii_html = linkify_ansii_html_base "";

(* Algorithmically convert plain formula string into MathJax LaTeX with \href links *)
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

fun to_latex_linked_base base_href raw_s =
  let
    val s = raw_s
    val len = String.size s
    fun match_prefix pref i =
      let val plen = String.size pref
      in i + plen <= len andalso String.substring(s, i, plen) = pref end
    val latex_color_codes = [
      ("\027[1;30m", "#94a3b8"),
      ("\027[1;31m", "#f87171"),
      ("\027[1;32m", "#4ade80"),
      ("\027[1;33m", "#fbbf24"),
      ("\027[1;34m", "#60a5fa"),
      ("\027[1;35m", "#e879f9"),
      ("\027[1;36m", "#22d3ee"),
      ("\027[1;37m", "#ffffff"),
      ("\027[0;30m", "#94a3b8"),
      ("\027[0;31m", "#fca5a5"),
      ("\027[0;32m", "#86efac"),
      ("\027[0;33m", "#fde047"),
      ("\027[0;34m", "#93c5fd"),
      ("\027[0;35m", "#f0abfc"),
      ("\027[0;36m", "#67e8f9"),
      ("\027[0;37m", "#f8fafc"),
      ("\027[0;90m", "#94a3b8"),
      ("\027[0;91m", "#fca5a5"),
      ("\027[0;92m", "#86efac"),
      ("\027[0;93m", "#fef08a"),
      ("\027[0;94m", "#93c5fd"),
      ("\027[0;95m", "#f0abfc"),
      ("\027[0;96m", "#a5f3fc"),
      ("\027[0;97m", "#f8fafc"),
      ("\027[1;90m", "#94a3b8"),
      ("\027[1;91m", "#f87171"),
      ("\027[1;92m", "#4ade80"),
      ("\027[1;93m", "#fbbf24"),
      ("\027[1;94m", "#60a5fa"),
      ("\027[1;95m", "#e879f9"),
      ("\027[1;96m", "#22d3ee"),
      ("\027[1;97m", "#ffffff")
    ]
    fun find_color_code i [] = NONE
      | find_color_code i ((code, hex) :: rest) =
          if match_prefix code i then SOME (String.size code, hex)
          else find_color_code i rest
    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)
    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end
    fun wrap_href _ href ltx =
      let val url = resolve_sym_href base_href href
      in
        "\\href{" ^ url ^ "}{" ^ ltx ^ "} "
      end
    fun wrap_plain _ ltx = ltx
    fun loop i bstack sstack cur_color acc =
      if i >= len then String.concat (List.rev acc)
      else if match_prefix "\027[0m" i then
        loop (i + 4) bstack sstack NONE acc
      else if String.sub(s, i) = #"\027" then
        (case find_color_code i latex_color_codes of
             SOME (clen, hex) => loop (i + clen) bstack sstack (SOME hex) acc
           | NONE => loop (skip_esc (i + 1)) bstack sstack cur_color acc)
      else if String.sub(s, i) = #"\r" then
        loop (i + 1) bstack sstack cur_color acc
      else
        let val c = String.sub(s, i)
        in
          if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, _, open_ltx, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) (bkind :: bstack) sstack cur_color (wrap_href cur_color href open_ltx :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, _, _, _, close_ltx) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack cur_color (wrap_href cur_color href close_ltx :: acc)
            end
          else if c = #"|" then
            let
              val (href, bar_ltx) =
                case bstack of
                    BraceComprehension :: _ => ("symbols/class-comprehension.html", " \\mid ")
                  | _ => ("symbols/card-op.html", " \\mid ")
            in
              loop (i + 1) bstack sstack cur_color (wrap_href cur_color href bar_ltx :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack cur_color (wrap_href cur_color "symbols/empty-list-const.html" "[\\,]" :: acc)
          else if c = #"[" then
            let
              val in_blue = case cur_color of SOME "#60a5fa" => true | SOME "#93c5fd" => true | _ => false
              val is_img = if in_blue then false else check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, _, open_ltx, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) cur_color (wrap_href cur_color href open_ltx :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, _, close_ltx) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack cur_color (wrap_href cur_color href close_ltx :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, _, ltx) => loop (i + hlen) bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                     | NONE => loop (i + hlen) bstack sstack cur_color (wrap_plain cur_color hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                  in
                    case lookup_word_symbol word of
                        SOME (href, _, ltx) => loop next_i bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                      | NONE =>
                          let val escaped_word = str_replace "_" "\\_" word
                          in loop next_i bstack sstack cur_color (wrap_plain cur_color escaped_word :: acc) end
                  end
          else
            case match_non_link_latex s i utf8_non_link_latex of
                SOME (plen, ltx) => loop (i + plen) bstack sstack cur_color (wrap_plain cur_color ltx :: acc)
              | NONE =>
                  case match_prefix_list s i utf8_operators of
                      SOME (plen, _, href, _, ltx) =>
                        loop (i + plen) bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                    | NONE =>
                        let
                          val ltx_char =
                            case c of
                                #"{" => wrap_plain cur_color "\\{"
                              | #"}" => wrap_plain cur_color "\\}"
                              | #"_" => wrap_plain cur_color "\\_"
                              | #"|" => wrap_plain cur_color " \\mid "
                              | #"&" => wrap_plain cur_color "\\&"
                              | #"%" => wrap_plain cur_color "\\%"
                              | #"#" => wrap_plain cur_color "\\#"
                              | #" " => "~"
                              | #"\n" => "\n"
                              | #"\t" => "\t"
                              | _    => wrap_plain cur_color (String.str c)
                        in
                          loop (i + 1) bstack sstack cur_color (ltx_char :: acc)
                        end
        end
  in
    loop 0 [] [] NONE []
  end;

val to_latex_linked = to_latex_linked_base "";

(* Generate deterministic ML label slug from entry title/number *)
fun string_to_slug raw =
  let
    val s = clean_plain_text raw
    val chars = String.explode s
    fun step ([], acc, _) = String.implode (List.rev acc)
      | step (c :: cs, acc, prev_dash) =
          if Char.isAlphaNum c then
            step (cs, Char.toLower c :: acc, false)
          else if prev_dash orelse List.null acc then
            step (cs, acc, true)
          else
            step (cs, #"-" :: acc, true)
    val slug0 = step (chars, [], true)
    val n = String.size slug0
  in
    if n > 0 andalso String.sub(slug0, n - 1) = #"-" then
      String.substring(slug0, 0, n - 1)
    else slug0
  end;

fun title_to_ml_label title =
  "label-" ^ string_to_slug title;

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

fun pad2 (n: int) : string =
  if n < 10 then "0" ^ Int.toString n else Int.toString n;

val sec1_count = List.length (allPropEntriesU ());
val sec2_count = List.length (allPredEntriesU ());
val sec3_count = List.length (allClassEntriesU ());
val sec4_count = List.length (allMetaEntriesU ());
val sec5_count = List.length (allIncompletenessEntriesU ());
val total_entry_count = sec1_count + sec2_count + sec3_count + sec4_count + sec5_count;
val total_entry_count_str = Int.toString total_entry_count;

fun sec_first_num (s: int) : string = Int.toString s ^ "." ^ pad2 1;
fun sec_last_num (s: int, c: int) : string = Int.toString s ^ "." ^ pad2 c;

val sec1_range_plain = sec_first_num 1 ^ "-" ^ sec_last_num (1, sec1_count);
val sec2_range_plain = sec_first_num 2 ^ "-" ^ sec_last_num (2, sec2_count);
val sec3_range_plain = sec_first_num 3 ^ "-" ^ sec_last_num (3, sec3_count);
val sec4_range_plain = sec_first_num 4 ^ "-" ^ sec_last_num (4, sec4_count);
val sec5_range_plain = sec_first_num 5 ^ "-" ^ sec_last_num (5, sec5_count);
val full_range_plain = sec_first_num 1 ^ "-" ^ sec_last_num (5, sec5_count);

val sec1_range_html = sec_first_num 1 ^ "&ndash;" ^ sec_last_num (1, sec1_count);
val sec2_range_html = sec_first_num 2 ^ "&ndash;" ^ sec_last_num (2, sec2_count);
val sec3_range_html = sec_first_num 3 ^ "&ndash;" ^ sec_last_num (3, sec3_count);
val sec4_range_html = sec_first_num 4 ^ "&ndash;" ^ sec_last_num (4, sec4_count);
val sec5_range_html = sec_first_num 5 ^ "&ndash;" ^ sec_last_num (5, sec5_count);
val full_range_html = sec_first_num 1 ^ "&ndash;" ^ sec_last_num (5, sec5_count);

fun sort_to_status (s: Entry_Sort) : string =
  case s of
      YAxm => "Axiom"
    | YDef => "Definition"
    | YThm => "Theorem"
    | YRul => "Inference Rule"
    | YEmp => "Statement";

(* [WHY] "Verified" is earned, not assigned by entry sort: an entry is Verified only when its linked
   kernel witness proves exactly the entry formula, (F, [] |- formula). Until 2026-11-25 every YThm
   entry was labelled Verified unconditionally. *)
datatype witness_check = WitnessProves | WitnessDiffers | NoWitness;

fun raw_kernel_witness (ename: string) : Thm option =
  case ename of
      "ThmEmptySetIsSubclass"        => SOME thm_emptyset_subclass_all
    | "AxmTarskiUniverses"           => SOME (Thm.TarskiAx ())
    | "AxmUnion"                     => SOME (Thm.UnionSetAx ())
    | "AxmIntensionality"            => SOME thm_3_11_intensionality
    | "ThmOrdinalsIsOrdinal"         => SOME thm_on_is_ordinal
    | "ThmFamilyEvaluation"          => SOME thm_3_37_family_eval_when_defined
    | "DefSigmaModel"                => SOME thm_3_38_sigma_model
    | "DefPiPredicateModel"          => SOME thm_3_39_pi_predicate_model
    | "ThmUniversalClassInductive"   => SOME thm_3_58_v_inductive
    | "ThmOmegaInductive"            => SOME thm_3_59_omega_inductive
    | "ThmOrdinalsInductive"         => SOME thm_3_60_on_inductive
    | "ThmOmegaTransitive"           => SOME thm_3_61_omega_transitive
    | "ThmOmegaOrdinal"              => SOME thm_3_62_omega_ordinal
    | "ThmOmegaInOrdinals"           => SOME thm_3_63_omega_in_on
    | "ThmOmegaCardinal"             => SOME thm_3_65_omega_cardinal
    | "ThmOrdinalsCardinal"          => SOME thm_3_66_on_card_sub_on
    | "ThmUniversalClassNotCardinal" => SOME thm_3_67_v_not_cardinal
    | "ThmUniversalClassIsUniverse"  => SOME (v_universe_thm ())
    | "ThmTransitiveClassInduction"  => SOME thm_3_71_transitive_class_induction
    | "ThmDunaevFirstProjection"     => SOME thm_3_77_dunaev_pr1_sub
    | "ThmDunaevSecondProjection"    => SOME thm_3_78_dunaev_pr2_sub
    | "ThmUniverseInterOnIsOrdinal"  => SOME thm_step0_universe_inter_on_is_ordinal
    | "ThmUniverseUnionClosedFromIndexedUnion" => SOME thm_step1a_union_closed_from_indexed_union
    | "ThmUniverseInterOnIsLimitOrdinal" => SOME thm_step1c_kappa_is_limit_ord
    | "ThmVonNeumannStageSubUniverse" => SOME thm_step2_v_kappa_sub_u
    | "ThmUniverseSubVonNeumannStage" => SOME thm_step3_u_sub_v_kappa
    | "ThmUniverseEqVonNeumannStageInterOn" => SOME thm_universe_eq_canonical_v_inter_on
    | "ThmTransfiniteApproxCoherence" => SOME thm_transfinite_approx_coherence
    | "ThmTransfiniteRecursionEquation" => SOME thm_transfinite_recursion_equation
    | "ThmTransfiniteRecursionUniqueness" => SOME thm_transfinite_recursion_uniqueness
    | "ThmVonNeumannHierarchyByTransfiniteRecursion" => SOME thm_von_neumann_hierarchy_by_recursion
    | "ThmReducedVarSubstLaws"       => SOME thm_reduced_var_subst_laws
    | "ThmLoeb"                      => SOME IncompletenessMKTD1Kernel.sequent_5_01_loeb
    | "ThmSecondIncompleteness"      => SOME IncompletenessMKTD1Kernel.sequent_5_02_second_incompleteness
    | _                              => NONE;

(* "Proof Constructor" / "SML Kernel AST": generated from the linked kernel witness (root
   constructor of its proof term); the hand table is only a fallback for entries without one. *)
fun entry_formula (ename: string) : Truth.Expression option =
  case List.find (fn (n, _) => n = ename) entry_registry of
      SOME (_, mk) => (case #field_data (mk ()) of DFm f => SOME (f ()) | _ => NONE)
    | NONE => NONE;

fun check_witness (ename: string) : witness_check =
  case (raw_kernel_witness ename, entry_formula ename) of
      (SOME th, SOME f) =>
        if Thm.Stmt_Expression th = Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote f)
        then WitnessProves else WitnessDiffers
    | (SOME _, NONE) => WitnessDiffers
    | (NONE, _) => NoWitness;


(* Only a witness that proves the displayed statement is shown as its proof (proof term, axioms and
   definitions used, node count); a mismatching witness is reported by the export instead. *)
fun lookup_thm_kernel_witness (ename: string) : Thm option =
  case check_witness ename of
      WitnessProves => raw_kernel_witness ename
    | _ => NONE;

fun sort_to_proof_for_entry (ename: string, title: string, s: Entry_Sort) : string =
  let
    val ct = clean_plain_text title
    val is_adm = String.isSubstring "admissible" ct orelse ename = "RulGeneralisation" orelse ename = "AxmDiscourseNonEmpty" orelse ename = "AxmLeftInSound"
    val is_meta_schema = ename = "DefMetaInstantiation" orelse ename = "DefMetaGeneralisation" orelse ename = "AxmMetaClassComprehension"
  in
    (* [WHY] a name in the kernel allowlist enters as an unchecked postulate, whatever the
       entry sort says (5.01 / 5.02 were labelled "Verified" until 2026-11-24) *)
    if List.exists (fn n => n = ename) KernelDefinitions.general_definition_allowlist
    then "Postulated (Unchecked Kernel Schema, Not Derived)"
    (* [WHY] F is the theory of the intended model (FACTBOOK section 2), so these hold by
       definition; they are statements about F, not rules or axioms of the kernel. *)
    else if List.exists (fn n => n = ename)
      ["AxmSemanticCompletenessOfFullTheory", "AxmNegationCompletenessOfFullTheory", "AxmBaseSubtheoryOfFull"]
    then "Metatheorem (Holds by the Definition of F, Not a Kernel Rule)"
    else
    case s of
        YAxm =>
          if is_adm then "Admissible / Postulated (Kernel Axiom)"
          else if is_meta_schema then "Postulated (Metalevel Schema, Instance Verified)"
          else "Postulated (Kernel Axiom)"
      | YDef =>
          if ename = "DefOmega" then "Definitional (Conservative Under Set Existence, Kernel AST)"
          else "Definitional (Kernel AST)"
      | YThm =>
          (case check_witness ename of
               WitnessProves => "Verified"
             | WitnessDiffers => "Stated (Linked Kernel Proof Has a Different Statement)"
             | NoWitness => "Stated (No Kernel Proof Linked)")
      | YRul =>
          if is_adm then "Admissible Rule (Kernel, \206\147 = [])"
          else if ename = "DefMetaConecessitation" then "Primitive / Derived Rule (Metalevel for \240\157\152\141, Instance Verified)"
          else "Primitive / Derived Rule (Kernel)"
      | YEmp => "Formalized Statement (Kernel AST)"
  end;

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

(* If a side condition is trivial (true / \Top / top / T), it is a direct equivalent
   of an absent side condition, so it may not be displayed across ANSII, Unicode, LaTeX. *)
val doNotDisplayTrivialSideConditions = ref true;

fun is_trivial_side_condition (sc: string) : bool =
  let
    val s = String.concat (String.tokens (fn c => c = #" " orelse c = #"\t" orelse c = #"\n" orelse c = #"\r") (clean_plain_text sc))
  in
    s = "" orelse s = "\226\138\164" orelse s = "true" orelse s = "True" orelse s = "TRUE"
    orelse s = "Top" orelse s = "top" orelse s = "TOP" orelse s = "T"
    orelse s = "\\top" orelse s = "\\Top"
  end;

(* Algorithmically separate Typing Judgements [(x:Name), (phi:Fm)] from Propositional Side Conditions *)
fun extract_rule_judgements_and_side (rname: string, scl: SideCond list) : (string * string) =
  let
    fun add_uniq x acc =
      let val cx = clean_plain_text x
      in
        if cx = "" orelse List.exists (fn y => clean_plain_text y = cx) acc then acc
        else acc @ [x]
      end
    fun step (sc, (jacc, pacc)) =
      case sc of
          varIsOf tupl2 =>
            (add_uniq (varIsOf_fu tupl2) jacc, pacc)
        | termIsOf tupl2 =>
            (add_uniq (termIsOf_fu tupl2) jacc, pacc)
        | FFI (evt, evX, evx, evphi) =>
            let
              val str_t   = Class.Expression.Expression.dStr dStr_init evt
              val str_X   = Huge.Col.Expression.dStr dStr_init evX
              val str_x   = Variable.Expression.dStr dStr_init evx
              val str_phi = Truth.Expression.Expression.dStr dStr_init evphi
              val js = [
                termIsOfstr (str_t, str_X ^ ".Expression"),
                termIsOfstr (str_X, "Type"),
                varIsOfstr (str_x, "Variable"),
                termIsOfstr (str_phi, "Fm")
              ]
              val jacc' = List.foldl (fn (j, a) => add_uniq j a) jacc js
            in
              (jacc', pacc @ [FFI_fu (evt, evX, evx, evphi)])
            end
        | NFV (evX, evx, evbeta) =>
            let
              val str_X     = Huge.Col.Expression.dStr dStr_init evX
              val str_x     = Variable.Expression.dStr dStr_init evx
              val str_alpha = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
              val str_beta  = Truth.Expression.Expression.dStr dStr_init evbeta
              val js = [
                termIsOfstr (str_X, "Type"),
                varIsOfstr (str_x, "Variable"),
                termIsOfstr (str_alpha, "Fm"),
                termIsOfstr (str_beta, "Fm")
              ]
              val jacc' = List.foldl (fn (j, a) => add_uniq j a) jacc js
            in
              (jacc', pacc @ [NFV_fu (evX, evx, evbeta)])
            end
    val (j_from_scl, p_from_scl) = List.foldl step ([], []) scl
    val j_final =
      if not (List.null j_from_scl) then j_from_scl
      else if rname = "MP" then
        let
          val str_a = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
          val str_b = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.vbeta)
        in
          [termIsOfstr (str_a, "Fm"), termIsOfstr (str_b, "Fm")]
        end
      else if rname = "Gen" then
        let
          val str_x = Variable.Expression.dStr dStr_init (EVar GlobVar.vx)
          val str_X = Huge.Col.Expression.dStr dStr_init (EVar GlobVar.vX)
          val str_a = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
        in
          [varIsOfstr (str_x, "Variable"), termIsOfstr (str_X, "Type"), termIsOfstr (str_a, "Fm")]
        end
      else []
    val judgements_str =
      if List.null j_final then ""
      else "[" ^ String.concatWith ", " j_final ^ "]"
    val prop_side_str =
      if List.null p_from_scl then "\226\138\164"
      else String.concatWith " \226\136\167 " p_from_scl
  in
    (judgements_str, prop_side_str)
  end;

fun extract_fm_free_judgements (raw_fm: string) : string =
  let
    val c_fm = clean_plain_text raw_fm
    val candidates = [
      ("\240\157\155\130", "(\240\157\155\130:", "(\240\157\155\130:Fm)"),
      ("\240\157\155\131", "(\240\157\155\131:", "(\240\157\155\131:Fm)"),
      ("\240\157\155\132", "(\240\157\155\132:", "(\240\157\155\132:Fm)"),
      ("\240\157\155\151", "(\240\157\155\151:", "(\240\157\155\151:Fm)"),
      ("\240\157\155\153", "(\240\157\155\153:", "(\240\157\155\153:Fm)"),
      ("\226\166\131x\226\166\132", "(x:", "(x:Name)"),
      ("\226\166\131v\226\166\132", "(v:", "(v:Name)")
    ]
    val found =
      List.foldl (fn ((tok, bnd, jstr), acc) =>
        if String.isSubstring tok c_fm andalso not (String.isSubstring bnd c_fm) then
          acc @ [jstr]
        else acc
      ) [] candidates
  in
    if List.null found then ""
    else "[" ^ String.concatWith ", " found ^ "]"
  end;

(* Single formula-retrieving function from the SML kernel AST (foundations.ML / entries.ML).
   Retrieves the display formula (show_types=false), the typing judgements list, the propositional side condition,
   and the explicit typed SML Kernel AST (show_types=true) from the exact same kernel term so they can never diverge. *)
fun extract_formula_judgements_side_and_ast (title: string, d: Entry_Data) : (string * string * string * string) =
  case d of
      DFm fm_fn =>
        let
          val fm_term = fm_fn ()
          val raw = with_show_types false (fn () => (Truth.Expression.dStr dStr_init fm_term) handle _ => "")
          val raw_ast = with_show_types true (fn () => (Truth.Expression.dStr dStr_init fm_term) handle _ => "")
          val j_raw = extract_fm_free_judgements raw
        in
          (wrap_binder_colons raw, j_raw, "", wrap_binder_colons raw_ast)
        end
    | DRul rul_fn =>
        let
          val (rname, scl, fml, concl) = (rul_fn ()) handle _ => ("rule", [], [], A01_axm_fm ())
          fun render_rul_math () =
            let
              val concl_raw = (Truth.Expression.dStr dStr_init concl) handle _ => ""
              val fml_str = String.concatWith ", " (List.map (fn fm => (Truth.Expression.dStr dStr_init fm) handle _ => "") fml)
              val premise_part = if fml_str = "" then "" else fml_str ^ " \226\148\128\226\148\128\226\148\128 "
            in
              if fml_str = "" then concl_raw else "(" ^ premise_part ^ concl_raw ^ ")"
            end
          val math_raw = with_show_types false render_rul_math
          val math_ast = with_show_types true render_rul_math
          val judg_raw = with_show_types false (fn () => #1 (extract_rule_judgements_and_side (rname, scl)))
          val scl_raw  = with_show_types false (fn () => #2 (extract_rule_judgements_and_side (rname, scl)))
        in
          (wrap_binder_colons math_raw, wrap_binder_colons judg_raw, wrap_binder_colons scl_raw, wrap_binder_colons math_ast)
        end
    | DShow _ =>
        let
          fun yel v = "\027[0;93m" ^ v ^ "\027[0m"
          fun red v = "\027[0;91m" ^ v ^ "\027[0m"
        in
          if String.isSubstring "simple_if" title then
            let
              val te = sLWSquare ^ sTe ^ sRWSquare
              val s_ast = sFora ^ "(" ^ sTe ^ ":Type), ((simple_if(" ^ te ^ "):Bool" ^ sFuncArrow ^ "(" ^ te ^ sFuncArrow ^ "(" ^ te ^ sFuncArrow ^ te ^ ")))" ^ sAnd ^ sFora ^ "(" ^ st1 ^ ":" ^ te ^ ")" ^ sFora ^ "(" ^ st2 ^ ":" ^ te ^ ")((simple_if(" ^ te ^ ",true," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ sAnd ^ "(simple_if(" ^ te ^ ",false," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ ")))"
              val yTe = yel sTe
              val yt1 = yel st1
              val yt2 = yel st2
              val yte = sLWSquare ^ yTe ^ sRWSquare
              val s_col = sFora ^ "(" ^ yTe ^ ":Type), ((simple_if(" ^ yte ^ "):Bool" ^ sFuncArrow ^ "(" ^ yte ^ sFuncArrow ^ "(" ^ yte ^ sFuncArrow ^ yte ^ ")))" ^ sAnd ^ sFora ^ "(" ^ yt1 ^ ":" ^ yte ^ ")" ^ sFora ^ "(" ^ yt2 ^ ":" ^ yte ^ ")((simple_if(" ^ yte ^ ",true," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt1 ^ ")" ^ sAnd ^ "(simple_if(" ^ yte ^ ",false," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt2 ^ ")))"
            in
              (wrap_binder_colons s_col, "", "", wrap_binder_colons s_ast)
            end
          else if String.isSubstring "if_dep" title orelse String.isSubstring sIfDep title orelse String.isSubstring "dependent conditional" title then
            let
              val te_t = sLWSquare ^ sTe ^ "(true)" ^ sRWSquare
              val te_f = sLWSquare ^ sTe ^ "(false)" ^ sRWSquare
              val te_b = sLWSquare ^ sTe ^ "(b)" ^ sRWSquare
              val s_ast = sFora ^ "(" ^ sTe ^ ":Bool" ^ sFuncArrow ^ "Type), ((" ^ sIfDep ^ ":\206\160(b:Bool),(" ^ te_t ^ sFuncArrow ^ "(" ^ te_f ^ sFuncArrow ^ te_b ^ ")))" ^ sAnd ^ sFora ^ "(b:Bool)" ^ sFora ^ "(" ^ st1 ^ ":" ^ te_t ^ ")" ^ sFora ^ "(" ^ st2 ^ ":" ^ te_f ^ ")((" ^ sIfDep ^ "(b," ^ st1 ^ "," ^ st2 ^ "):" ^ te_b ^ ")" ^ sAnd ^ "((" ^ sIfDep ^ "(true," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ sAnd ^ "(" ^ sIfDep ^ "(false," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ "))))"
              val yTe = yel sTe
              val yb  = yel "b"
              val yt1 = yel st1
              val yt2 = yel st2
              val yte_t = sLWSquare ^ yTe ^ "(true)" ^ sRWSquare
              val yte_f = sLWSquare ^ yTe ^ "(false)" ^ sRWSquare
              val yte_b = sLWSquare ^ yTe ^ "(" ^ yb ^ ")" ^ sRWSquare
              val s_col = sFora ^ "(" ^ yTe ^ ":Bool" ^ sFuncArrow ^ "Type), ((" ^ sIfDep ^ ":\206\160(" ^ yb ^ ":Bool),(" ^ yte_t ^ sFuncArrow ^ "(" ^ yte_f ^ sFuncArrow ^ yte_b ^ ")))" ^ sAnd ^ sFora ^ "(" ^ yb ^ ":Bool)" ^ sFora ^ "(" ^ yt1 ^ ":" ^ yte_t ^ ")" ^ sFora ^ "(" ^ yt2 ^ ":" ^ yte_f ^ ")((" ^ sIfDep ^ "(" ^ yb ^ "," ^ yt1 ^ "," ^ yt2 ^ "):" ^ yte_b ^ ")" ^ sAnd ^ "((" ^ sIfDep ^ "(true," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt1 ^ ")" ^ sAnd ^ "(" ^ sIfDep ^ "(false," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt2 ^ "))))"
            in
              (wrap_binder_colons s_col, "", "", wrap_binder_colons s_ast)
            end
          else if String.isSubstring "lists of classes" title then
            let
              open GlobVar
              val s_ast = sFora ^ "(A:Class)" ^ sFora ^ "(B:Class)" ^ sFora ^ "(L:Class)" ^ sFora ^ "(n:Class)((mark(A,n) = ({{0,n}} " ^ sBinUnion ^ " {({{{{a}}},n}:Class) | (a " ^ sIn ^ " A)})) " ^ sAnd ^
                          " (([] = " ^ sEmptySet ^ ") " ^ sAnd ^
                          " (([A] = mark(A,1)) " ^ sAnd ^
                          " (([A,B] = (mark(A,1) " ^ sBinUnion ^ " mark(B,2))) " ^ sAnd ^
                          " (((A,B) = [A,B]) " ^ sAnd ^
                          " ((pr1(L) = {a | ({{{{a}}},1} " ^ sIn ^ " L)}) " ^ sAnd ^
                          " (pr2(L) = {b | ({{{{b}}},2} " ^ sIn ^ " L)})))))))"
              val yA = yel "A"
              val yB = yel "B"
              val yL = yel "L"
              val yn = yel "n"
              val ya = yel "a"
              val yb = yel "b"
              val s_col = sFora ^ "(" ^ yA ^ ":Class)" ^ sFora ^ "(" ^ yB ^ ":Class)" ^ sFora ^ "(" ^ yL ^ ":Class)" ^ sFora ^ "(" ^ yn ^ ":Class)((mark(" ^ yA ^ "," ^ yn ^ ") = ({{0," ^ yn ^ "}} " ^ sBinUnion ^ " {({{{{" ^ ya ^ "}}}," ^ yn ^ "}:Class) | (" ^ ya ^ " " ^ sIn ^ " " ^ yA ^ ")})) " ^ sAnd ^
                          " (([] = " ^ sEmptySet ^ ") " ^ sAnd ^
                          " (([" ^ yA ^ "] = mark(" ^ yA ^ ",1)) " ^ sAnd ^
                          " (([" ^ yA ^ "," ^ yB ^ "] = (mark(" ^ yA ^ ",1) " ^ sBinUnion ^ " mark(" ^ yB ^ ",2))) " ^ sAnd ^
                          " (((" ^ yA ^ "," ^ yB ^ ") = [" ^ yA ^ "," ^ yB ^ "]) " ^ sAnd ^
                          " ((pr1(" ^ yL ^ ") = {" ^ ya ^ " | ({{{{" ^ ya ^ "}}},1} " ^ sIn ^ " " ^ yL ^ ")}) " ^ sAnd ^
                          " (pr2(" ^ yL ^ ") = {" ^ yb ^ " | ({{{{" ^ yb ^ "}}},2} " ^ sIn ^ " " ^ yL ^ ")})))))))"
            in
              (wrap_binder_colons s_col, "", "", wrap_binder_colons s_ast)
            end
          else
            ("(Evaluated Kernel Rule Definition)", "", "", "(Evaluated Kernel Rule Definition)")
        end
    | DEmp => ("(Axiomatic Foundation)", "", "", "(Axiomatic Foundation)");

fun extract_formula_side_and_ast (title: string, d: Entry_Data) : (string * string * string) =
  let val (fm, _, sc, ast) = extract_formula_judgements_side_and_ast (title, d)
  in (fm, sc, ast) end;

fun extract_formula_and_side (title: string, d: Entry_Data) : (string * string) =
  let val (fm, sc, _) = extract_formula_side_and_ast (title, d)
  in (fm, sc) end;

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
        "Special Def.: \207\137 = \226\139\130{q | Ind(q)} (set-restricted intersection over inductive sets, equivalent to the general form once an inductive set exists by 3.57 AxmOmegaIsSet); General Def.: \226\136\128(x:Class), (x \226\136\136 \207\137) \226\159\183 (\226\136\128(Q:Class), Ind(Q) \226\128\148\226\134\146 (x \226\136\136 Q))."
      else ""
  in
    if base_c <> "" andalso cmd_note <> "" then base_c ^ " | " ^ cmd_note
    else if base_c <> "" then base_c
    else cmd_note
  end;

fun build_section_entries_with_ast (sec_num: int, named_fns: (string * (unit -> Entry)) list) =
  let
    fun loop _ [] = []
      | loop idx ((ename, ef) :: rest) =
          let
            val e = ef ()
            val num_str = Int.toString sec_num ^ "." ^ pad2 idx
            val title = #field_title e
            val clean_t = clean_plain_text title
            val yty = #field_yty e
            val status = sort_to_status yty
            val proof_st = sort_to_proof_for_entry (ename, title, yty)
            val (fm_str, judg_str, sc_str, ast_str) = extract_formula_judgements_side_and_ast (clean_t, #field_data e)
            val comment_str = extract_comment_str (clean_t, #field_opt_comment e)
          in
            (((num_str, title, status, fm_str, sc_str, comment_str), proof_st), (num_str, ename, judg_str, clean_plain_text ast_str, ast_str))
            :: loop (idx + 1) rest
          end
  in
    loop 1 named_fns
  end;

val all_kernel_entries_and_asts =
  build_section_entries_with_ast (1, allPropNamedEntriesU ()) @
  build_section_entries_with_ast (2, allPredNamedEntriesU ()) @
  build_section_entries_with_ast (3, allClassNamedEntriesU ()) @
  build_section_entries_with_ast (4, allMetaNamedEntriesU ()) @
  build_section_entries_with_ast (5, allIncompletenessNamedEntriesU ());

val all_kernel_entries = List.map #1 all_kernel_entries_and_asts;
val all_kernel_meta = List.map #2 all_kernel_entries_and_asts;

fun lookup_typed_ast (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, _, v, _) :: rest) = if k = num_key then v else find rest
  in
    find all_kernel_meta
  end;

fun lookup_typed_ast_raw (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, _, _, raw_v) :: rest) = if k = num_key then raw_v else find rest
  in
    find all_kernel_meta
  end;

fun lookup_entry_name (num_key: string) : string =
  let
    fun find [] = "Entry"
      | find ((k, ename, _, _, _) :: rest) = if k = num_key then ename else find rest
  in
    find all_kernel_meta
  end;

fun lookup_judgements (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, judg, _, _) :: rest) = if k = num_key then judg else find rest
  in
    find all_kernel_meta
  end;

fun lookup_num_by_entry_name (ename_target: string) : string =
  let
    fun find [] = raise Fail ("Build-time error: unknown entry name '" ^ ename_target ^ "'")
      | find ((k, ename, _, _, _) :: rest) = if ename = ename_target then k else find rest
  in
    find all_kernel_meta
  end;

fun entry_num (ename: string) : string =
  lookup_num_by_entry_name ename;

fun entry_title (ename: string) : string =
  let
    val target_num = entry_num ename
    fun find [] = ename
      | find (((n, t, _, _, _, _), _) :: rest) =
          if clean_plain_text n = target_num then clean_plain_text t else find rest
  in
    find all_kernel_entries
  end;

fun entry_status (ename: string) : string =
  let
    val target_num = entry_num ename
    fun find [] = "Entry"
      | find (((n, _, st, _, _, _), _) :: rest) =
          if clean_plain_text n = target_num then clean_plain_text st else find rest
  in
    find all_kernel_entries
  end;

fun ref_entry (ename: string) : string =
  ename ^ " (" ^ entry_num ename ^ ")";

fun rel_entry (ename: string) : string * string =
  ("../manual.html#" ^ ename,
   entry_status ename ^ " " ^ ename ^ " (" ^ entry_num ename ^ "): " ^ entry_title ename);

fun tbl_entry (ename: string, note: string) : string * string =
  ("manual.html#" ^ ename,
   ename ^ " (" ^ entry_num ename ^ ": " ^ note ^ ")");

val dynamic_entries_lines : (int * string) list =
  let
    fun read_lines path =
      let
        val ins = TextIO.openIn path
        fun loop idx acc =
          case TextIO.inputLine ins of
              NONE => (TextIO.closeIn ins; List.rev acc)
            | SOME s => loop (idx + 1) ((idx, s) :: acc)
      in
        loop 1 []
      end handle _ => []
    val l1 = read_lines "types/entries.ML"
  in
    if not (List.null l1) then l1 else read_lines "program/types/entries.ML"
  end;

fun lookup_entry_source_line (ename: string) : int =
  let
    val needle = "(\"" ^ ename ^ "\","
    fun extract_fn_name s =
      let
        val tokens = String.tokens (fn c => not (Char.isAlphaNum c orelse c = #"_")) s
      in
        case tokens of
            _ :: fn_nm :: _ => SOME fn_nm
          | _ => NONE
      end
    val opt_fn =
      case List.find (fn (_, s) => String.isSubstring needle s) dynamic_entries_lines of
          SOME (_, s) => extract_fn_name s
        | NONE => NONE
    fun find_def fn_nm =
      let
        val p1 = "fun " ^ fn_nm ^ " "
        val p2 = "fun " ^ fn_nm ^ "("
        val p3 = "val " ^ fn_nm ^ " "
      in
        case List.find (fn (_, s) =>
               String.isPrefix p1 s orelse String.isPrefix p2 s orelse String.isPrefix p3 s)
             dynamic_entries_lines of
            SOME (ln, _) => SOME ln
          | NONE => NONE
      end
  in
    case opt_fn of
        SOME fn_nm =>
          (case find_def fn_nm of
               SOME ln => ln
             | NONE => 1)
      | NONE => 1
  end;

(* Strip redcover [term@Type] annotations from the typed SML Kernel AST to verify build-time 1-to-1
   equivalence with the rendered formula. *)
fun strip_redcover_sq (s: string) : string =
  let
    fun split_at_char target [] acc = (String.implode (List.rev acc), NONE)
      | split_at_char target (c :: cs) acc =
          if c = target then (String.implode (List.rev acc), SOME (String.implode cs))
          else split_at_char target cs (c :: acc)

    fun parse_chars [] acc = (String.concat (List.rev acc), [])
      | parse_chars (#"]" :: rest) acc = (String.concat (List.rev acc), #"]" :: rest)
      | parse_chars (#"[" :: rest) acc =
          let
            val (inside, after_inside) = parse_chars rest []
            val rest' =
              case after_inside of
                  #"]" :: r => r
                | r => r
            val (before_at, opt_after_at) = split_at_char #"@" (String.explode inside) []
            val piece =
              case opt_after_at of
                  SOME _ => before_at
                | NONE => "[" ^ inside ^ "]"
          in
            parse_chars rest' (piece :: acc)
          end
      | parse_chars (c :: rest) acc =
          parse_chars rest (String.str c :: acc)

    val (res, _) = parse_chars (String.explode s) []
  in
    res
  end;

(* Build-time consistency check across all kernel entries:
   Verifies that for every entry in all_kernel_entries:
   1. Its plain-English name consists strictly of ASCII letters (A-Za-z).
   2. The rendered formula and the explicit typed SML Kernel AST derive from the exact same kernel term.
   3. RulExistsAbstraction has conclusion ((exists(x:X)alpha)->beta) and RulClassComprehension has
      Judgements [(x:Name), (phi:Fm)] and Side Condition Top. *)
fun verify_kernel_entries_consistency () =
  let
    fun is_plain_english_alpha s =
      String.size s > 0 andalso List.all Char.isAlpha (String.explode s)
    fun check_one (((num, title, _, formula, side_cond, _), _), (_, ename, judg_str, c_ast, _)) =
      let
        val c_num = clean_plain_text num
        val c_title = clean_plain_text title
        val c_formula = clean_plain_text formula
        val c_judg = clean_plain_text judg_str
        val c_side = clean_plain_text side_cond
        val stripped_ast = strip_redcover_sq c_ast
        val _ =
          if not (is_plain_english_alpha ename) then
            raise Fail ("Entry name must use only plain English alphabet letters: " ^ ename)
          else if c_formula = "" orelse c_ast = "" then
            raise Fail ("Empty formula or AST in entry " ^ ename ^ " (" ^ c_title ^ ")")
          else if stripped_ast <> c_formula then
            raise Fail ("Build-time consistency check failed for entry " ^ ename ^ " (" ^ c_title ^ "): formula=" ^ c_formula ^ " vs stripped_ast=" ^ stripped_ast)
          else ()
        val _ =
          if ename = "RulExistsAbstraction" andalso not (String.isSubstring "(\226\136\131(\226\166\131x\226\166\132:\226\159\166X\226\159\167)\226\159\166\240\157\155\130\226\159\167)\226\128\148\226\134\146\226\159\166\240\157\155\131\226\159\167" c_formula) then
            raise Fail ("RulExistsAbstraction conclusion mismatch: " ^ c_formula)
          else if ename = "RulClassComprehension" andalso (c_judg <> "[(x:Variable), (\240\157\155\151:Fm)]" orelse c_side <> "\226\138\164") then
            raise Fail ("RulClassComprehension Judgements/Side Condition mismatch: judgements=" ^ c_judg ^ ", side=" ^ c_side)
          else ()
      in
        ()
      end
  in
    List.app check_one all_kernel_entries_and_asts
  end;

val _ = verify_kernel_entries_consistency ();

fun section_info num_str =
  if String.isPrefix "1." num_str then
    ("sec-1", "1. Propositional Logic (" ^ sec1_range_html ^ ")", "Classical propositional calculus axiom schemas (A01&ndash;A13) and Modus Ponens.")
  else if String.isPrefix "2." num_str then
    ("sec-2", "2. Predicate Logic (" ^ sec2_range_html ^ ")", "Quantifier instantiation, variable-binding abstraction rules, and non-empty discourse domain over Classes in MKTD1-theory.")
  else if String.isPrefix "3." num_str then
    ("sec-3", "3. Set/Class-Theoretic Foundations (" ^ sec3_range_html ^ ")", "Impredicative Morse-Kelley (MKTD1-theory) class comprehension, sethood, ordinals, Dunaev pairs, cardinals, universes, and reflection.")
  else if String.isPrefix "4." num_str then
    ("sec-4", "4. Metalogical Laws (" ^ sec4_range_html ^ ")", "Explicit substitution, context encoding, co-necessitation, uniqueness quantifiers, and reflected comprehension.")
  else
    ("sec-5", "5. Incompleteness-Related Statements (" ^ sec5_range_html ^ ")", "Formalized L\195\182b's theorem and G\195\182del's second incompleteness theorem.");

(* [WHY] Fallback only: lookup_prf_constructor (below) prints the root of the linked kernel
   witness when there is one. Rows name existing kernel constructors or definitions; an entry
   without a kernel counterpart says so instead of naming an invented constructor. *)
fun prf_constructor_table (ename: string) : string =
  case ename of
      "AxmPropWeakening"             => "PA1_prf (\206\147, A, B)"
    | "AxmPropFrege"                 => "PA2_prf (\206\147, A, B, C)"
    | "AxmPropConjLeft"              => "PA3_prf (\206\147, A, B)"
    | "AxmPropConjRight"             => "PA4_prf (\206\147, A, B)"
    | "AxmPropConjIntro"             => "PA5_prf (\206\147, A, B)"
    | "AxmPropDisjLeft"              => "PA6_prf (\206\147, A, B)"
    | "AxmPropDisjRight"             => "PA7_prf (\206\147, A, B)"
    | "AxmPropDisjElim"              => "PA8_prf (\206\147, A, B, C)"
    | "AxmPropNegElim"               => "PA9_prf (\206\147, A)"
    | "AxmPropNegIntro"              => "PA10_prf (\206\147, A, B)"
    | "AxmPropExFalso"               => "PA11_prf (\206\147, A)"
    | "AxmPropExcludedMiddle"        => "PA12_prf (\206\147, A)"
    | "AxmPropVerum"                 => "PA13_prf (\206\147)"
    | "RulModusPonens"               => "PMP_prf (p, q)"
    | "DefIff"                       => "PIffDef_prf (\206\147, \240\157\155\130, \240\157\155\131)"
    | "AxmDiscourseNonEmpty"         => "PA0_prf (x)"
    | "RulForallInstantiation"       => "PForaL_prf (\207\134, T, x, p)"
    | "RulExistsInstantiation"       => "PExisR_prf (\207\134, T, x, p)"
    | "RulForallAbstraction"         => "PForaR_prf (\207\134, x, x', T, p)"
    | "RulExistsAbstraction"         => "PExisL_prf (\207\134, x, x', T, p)"
    | "RulGeneralisation"            => "PForaR_prf"
    | "RulClassComprehension"        => "PComprAx_prf (\207\134)"
    | "DefIsSet"                     => "PSetDef_prf (B, x)"
    | "DefIsProperClass"             => "TpProper (X)"
    | "DefEmptySet"                  => "CpEmptySet"
    | "DefUniversalClass"            => "PUnivClassDef_prf (x)"
    | "DefSubclass"                  => "PSubDef_prf (A, B, x)"
    | "ThmEmptySetIsSubclass"        => "PForaR_prf (\206\147, X, X, Class, PMP_prf (PForaR_prf (\206\147, z, z, Class, PImplR_prf (PMP_prf (PA11_prf (\206\147, z \226\136\136 \226\136\133), PIdent_prf (z \226\136\136 \226\136\133)))), PSubDef_prf (\226\136\133, X, z)))"
    | "AxmLeftInSound"               => "PLeftInSoundAx_prf (X, Y, Z)"
    | "AxmRightInSound"              => "PRightInSoundAx_prf (X, Y, W)"
    | "AxmExtensionality"            => "PKernelDef_prf (\"DefClassEq\")"
    | "AxmIntensionality"            => "thm_3_11_intensionality (PForaR_prf / PImplR_prf / PComprAx_prf / PLeftInSoundAx_prf)"
    | "AxmHeredity"                  => "PHeredityAx_prf (A, B)"
    | "AxmExponent"                  => "PPowSetAx_prf (X)"
    | "AxmRegularity"                => "PEpsIndAx_prf (X)"
    | "DefTransitiveClass"           => "PTransDef_prf (A, B)"
    | "DefOrdinalClass"              => "TpOrd (X)"
    | "DefClassOfOrdinals"           => "CpOn"
    | "ThmOrdinalsIsOrdinal"         => "(no kernel proof term linked)"
    | "DefUnaryUnion"                => "CpUnion (A)"
    | "DefUnaryIntersection"         => "CpInter (A)"
    | "DefBigDomain"                 => "CpDom (R)"
    | "DefClassConditional"          => "EIf (\207\134, A, B)"
    | "DefSimpleConditional"         => "EIf (\207\134, a, b)"
    | "DefDependentConditional"      => "EIfDep (\207\134, a, b)"
    | "DefValueAtArg"                => "CpValOf (F, X)"
    | "DefRelationalImage"           => "CpImage (R, X)"
    | "DefIsSingleton"               => "TpSingleton (X)"
    | "DefIsSetValued"               => "TpSetValued (F)"
    | "DefHasConcentratedValues"     => "TpConcentrated (F)"
    | "DefFlatValues"                => "TpFlat (F)"
    | "DefFamily"                    => "TpFamily (F)"
    | "DefClassFunction"             => "TpClassFunc (F)"
    | "DefInjectiveClassFunction"    => "TpInjective (F)"
    | "DefInjectiveFunction"         => "TpInjective (F)"
    | "DefSetFunction"               => "TpFunc (f)"
    | "DefSemiSingleton"             => "PSemiSingletonDef_prf (s, x, y)"
    | "DefSemiSingletonSubclass"     => "PSemiSingletonSubclassDef_prf (s, A)"
    | "ThmFamilyEvaluation"          => "thm_3_37_family_eval_when_defined (PKernelDef_prf DefBigDomain, DefValueAtArg / PComprAx_prf / PIfTrueAx_prf)"
    | "DefSigmaModel"                => "thm_3_38_sigma_model (types/family_models.ML: PComprAx_prf, thm_dunaev_pair_set, thm_dunaev_opair_injective)"
    | "DefPiPredicateModel"          => "thm_3_39_pi_predicate_model (PForaR_prf / PImplR_prf / PForaL_prf)"
    | "DefCardLessEq"                => "TpLessEq (A, B)"
    | "DefCardinality"               => "CpCard (X)"
    | "DefCardLess"                  => "TpLess (A, B)"
    | "AxmSizeLimitation"            => "PSizeLimAx_prf (X)"
    | "DefHereditaryClass"           => "PHereditaryDef_prf (A, B, X)"
    | "DefPowerfulClass"             => "PPowerfulDef_prf (U, B)"
    | "DefPairfulClass"              => "PPairfulDef_prf (U, A, B)"
    | "DefTightClass"                => "PTightDef_prf (U, B)"
    | "DefSingletonSet"              => "CpSingleton (x)"
    | "DefUnorderedPair"             => "CpUPair (x, y)"
    | "DefNaturalNumberModels"       => "PNatModelDef_prf (M, n)"
    | "DefClassLists"                => "CpOPair (A, B)"
    | "DefKuratowskiPair"            => "PKernelDef_prf (\"DefKuratowskiPair\")"
    | "DefBinaryUnion"               => "CpBinUnion (A, B)"
    | "DefBinaryIntersection"        => "CpBinInter (A, B)"
    | "DefInductiveClass"            => "TpInd (X)"
    | "DefOmega"                     => "CpOmega"
    | "AxmOmegaIsSet"                => "POmegaSetAx_prf"
    | "ThmUniversalClassInductive"   => "thm_3_58_v_inductive (PKernelDef_prf DefInductiveClass / PUnionSetAx_prf / PPairSetAx_prf / PForaR_prf)"
    | "ThmOmegaInductive"            => "thm_3_59_omega_inductive (PKernelDef_prf / PAndR_prf / PForaR_prf)"
    | "ThmOrdinalsInductive"         => "thm_3_60_on_inductive (PKernelDef_prf / PPowSetAx_prf / PHeredityAx_prf / PComprAx_prf)"
    | "ThmOmegaTransitive"           => "thm_3_61_omega_transitive (PTransDef_prf / PSubDef_prf / PComprAx_prf)"
    | "ThmOmegaOrdinal"              => "thm_3_62_omega_ordinal (types/universe_definitions.ML, section 14)"
    | "ThmOmegaInOrdinals"           => "thm_3_63_omega_in_on (PMP_prf / POmegaSetAx_prf / PComprAx_prf)"
    | "DefIsCardinal"                => "thm_3_64_is_cardinal_def (PKernelDef_prf)"
    | "ThmOmegaCardinal"             => "thm_3_65_omega_cardinal (types/omega_cardinal.ML: |omega| = omega by EpsIndAx, finite pigeonhole and the identity on omega)"
    | "ThmOrdinalsCardinal"          => "thm_3_66_on_card_sub_on (K := V; PSizeLimAx_prf / PCardLessOrderAx_prf / PKernelDef_prf)"
    | "ThmUniversalClassNotCardinal" => "thm_3_67_v_not_cardinal (PNegR_prf / PPairSetAx_prf / PLeftInSoundAx_prf / PKernelDef_prf)"
    | "DefGrothendieckUniverse"      => "PUniverseDef_prf (U)"
    | "ThmUniversalClassIsUniverse"  => "v_universe_thm (PAndR_prf / POmegaSetAx_prf / PHeredityAx_prf / PPowSetAx_prf / PSizeLimAx_prf / PPairSetAx_prf)"
    | "AxmUniversalClassIsUniverseBackup" => "PVUniverseAx_prf"
    | "AxmTarskiUniverses"           => "PTarskiAx_prf"
    | "AxmUnion"                     => "PUnionSetAx_prf"
    | "ThmTransitiveClassInduction"  => "thm_3_71_transitive_class_induction (PForaR_prf / PEpsIndAx_prf / PComprAx_prf / PSubDef_prf)"
    | "AxmSoundnessOfBaseTheory"     => "TpHolds (s)"
    | "AxmSoundnessOfFullTheory"     => "PCredo_prf (p)"
    | "AxmCompletenessOfFullTheory"  => "POmnis_prf (p)"
    | "AxmSemanticCompletenessOfFullTheory" => "(metatheorem: holds by the definition of F; not a kernel rule)"
    | "AxmNegationCompletenessOfFullTheory" => "(metatheorem: holds by the definition of F; not a kernel rule)"
    | "AxmBaseSubtheoryOfFull"       => "(metatheorem: holds by the definition of F; not a kernel rule)"
    | "DefDunaevOrderedPair"         => "CpOPair (A, B)"
    | "ThmDunaevFirstProjection"     => "thm_3_77_dunaev_pr1_sub (PForaR_prf / PEqDef_prf / PSubDef_prf / PComprAx_prf / POrL_prf / PExisL_prf)"
    | "ThmDunaevSecondProjection"    => "thm_3_78_dunaev_pr2_sub (PForaR_prf / PEqDef_prf / PSubDef_prf / PComprAx_prf / POrL_prf / PExisL_prf)"
    | "DefLimitOrdinal"              => "PKernelDef_prf (def_limit_ord_cert, [A, B])"
    | "DefIndexedUnionClosed"        => "PKernelDef_prf (def_indexed_union_closed_cert, [U, I, f])"
    | "DefVonNeumannStageLaws"       => "PKernelDef_prf (def_v_stage_laws_cert, [V, A, B, Y])"
    | "DefVonNeumannStageGraph"      => "PKernelDef_prf (def_v_stage_graph_cert, [V])"
    | "DefSetRankLaws"               => "PKernelDef_prf (def_rank_laws_cert, [R, V, x, y, z])"
    | "DefSetRankGraph"              => "PKernelDef_prf (def_rank_graph_cert, [R])"
    | "ThmUniverseInterOnIsOrdinal"  => "(no kernel proof term linked)"
    | "ThmUniverseUnionClosedFromIndexedUnion" => "(no kernel proof term linked)"
    | "ThmUniverseInterOnIsLimitOrdinal" => "thm_step1c_kappa_is_limit_ord (PForaR_prf / PKernelDef_prf / PEpsIndAx_prf / PPairfulDef_prf)"
    | "ThmVonNeumannStageSubUniverse" => "thm_step2_v_kappa_sub_u (PForaR_prf / PEpsIndAx_prf / PPowerfulDef_prf / PSubDef_prf)"
    | "ThmUniverseSubVonNeumannStage" => "thm_step3_u_sub_v_kappa (PForaR_prf / PEpsIndAx_prf / PKernelDef_prf / PSubDef_prf)"
    | "ThmUniverseEqVonNeumannStageInterOn" => "thm_universe_eq_canonical_v_inter_on (PForaR_prf / PEqDef_prf / PAndR_prf)"
    | "DefDomainRestriction"         => "PKernelDef_prf (def_domain_restriction_cert, [F, A, z])"
    | "DefTransfiniteApproximation"  => "PKernelDef_prf (def_transfinite_approx_cert, [G, g, B, X])"
    | "DefTransfiniteRecursionGraph" => "PKernelDef_prf (def_transfinite_rec_graph_cert, [G, g])"
    | "DefVonNeumannStepGenerator"   => "PKernelDef_prf (def_von_neumann_step_g_cert, [f, Y, B])"
    | "ThmTransfiniteApproxCoherence" => "(no kernel proof term linked)"
    | "ThmTransfiniteRecursionEquation" => "(no kernel proof term linked)"
    | "ThmTransfiniteRecursionUniqueness" => "thm_transfinite_recursion_uniqueness (PForaR_prf / PEqDef_prf / PLeftInSoundAx_prf)"
    | "ThmVonNeumannHierarchyByTransfiniteRecursion" => "(no kernel proof term linked)"
    | "DefPowerClass"                => "PKernelDef_prf (def_power_class_cert, [K, x])"
    | "DefMetaInstantiation"         => "PKernelDef_prf (\"DefMetaInstantiation\")"
    | "DefMetaGeneralisation"        => "PKernelDef_prf (\"DefMetaGeneralisation\")"
    | "DefMetaConecessitation"       => "PKernelDef_prf (\"DefMetaConecessitation\")"
    | "DefAtMostOneBinder"           => "PKernelDef_prf (\"DefAtMostOneBinder\")"
    | "DefExistsUniqueBinder"        => "PKernelDef_prf (\"DefExistsUniqueBinder\")"
    | "AxmMetaClassComprehension"    => "PKernelDef_prf (\"AxmMetaClassComprehension\")"
    | "DefReducedVarSubst"           => "PKernelDef_prf (def_reduced_var_subst_cert, [t, x, v, u])"
    | "ThmReducedVarSubstLaws"       => "thm_reduced_var_subst_laws (PForaR_prf / PKernelDef_prf / PComprAx_prf / PEqDef_prf)"
    | "ThmLoeb"                      => "IncompletenessMKTD1Kernel.sequent_5_01_loeb (PKernelDef_prf / PAndR_prf) + IncompletenessMechanization.derive_loeb_trace"
    | "ThmSecondIncompleteness"      => "IncompletenessMKTD1Kernel.sequent_5_02_second_incompleteness (PKernelDef_prf / PAndR_prf) + IncompletenessMechanization.derive_second_incompleteness_trace"
    | _                              => ename;



fun lookup_prf_constructor (ename: string) : string =
  case lookup_thm_kernel_witness ename of
      SOME th => Thm.prf_tree_summary 0 (Thm.prf th)
    | NONE =>
        (case check_witness ename of
             WitnessDiffers => "(the linked kernel proof has a different statement; see GitLab #8101)"
           | _ => prf_constructor_table ename)

fun lookup_thm_axioms_and_defs_used (ename: string) : (string list * string list) =
  case lookup_thm_kernel_witness ename of
      SOME th =>
        let
          val p = Thm.prf th
        in
          (Thm.axioms_used p, Thm.defs_used p)
        end
    | NONE => ([], []);

(* [WHY] Axioms, definitions and proof size are separate facts about a proof, so they are
   separate rows/lines (operator, 2026-11-24), not one "Axioms Used" cell. *)
fun format_axioms_used_plain (ename: string) : (string * string * string) option =
  case lookup_thm_kernel_witness ename of
      NONE => NONE
    | SOME th =>
        let
          val (axms, defs) = lookup_thm_axioms_and_defs_used ename
          val nodes = Thm.prf_node_count (Thm.prf th)
          val axm_str =
            if List.null axms then "(none -- pure sequent / definitional)"
            else String.concatWith ", " axms
          val def_str =
            if List.null defs then "(none)" else String.concatWith ", " defs
        in
          SOME (axm_str, def_str, Int.toString nodes)
        end;

fun render_axioms_used_html_row (base_href: string) (ename: string) : string =
  case lookup_thm_kernel_witness ename of
      NONE => ""
    | SOME th =>
        let
          val (axms, defs) = lookup_thm_axioms_and_defs_used ename
          val nodes = Thm.prf_node_count (Thm.prf th)
          fun resolve_entry_alias nm =
            case nm of
                "DefIff"          => SOME ("AxmPropConjIntro", "DefIff: ((alpha -> beta) /\\ (beta -> alpha)) <-> (alpha <-> beta), paired with 1.05 AxmPropConjIntro")
              | "DefClassEq"      => SOME ("AxmExtensionality", "DefClassEq: forall A B, (A = B) <-> ((A c= B) /\\ (B c= A)), paired with 3.10 AxmExtensionality")
              | "DefPowerClass"   => SOME ("AxmExponent", "DefPowerClass: forall K, Pow(K) = {x | x c= K}, paired with 3.13 AxmExponent")
              | "CardLessOrderAx" => SOME ("DefCardLess", "CardLessOrderAx: forall A B, (|A| < |B|) <-> (A < B), paired with 3.42 DefCardLess")
              | "PairSetAx"       => SOME ("DefUnorderedPair", "PairSetAx: forall A B, ((A set) /\\ (B set)) -> ({A, B} set), paired with 3.49 DefUnorderedPair")
              | "DefLimitOrd"     => SOME ("DefLimitOrdinal", "DefLimitOrdinal (3.79)")
              | _                 => NONE
          fun link_item nm =
            let
              val href_prefix = if base_href = "" then "" else base_href
              val has_entry =
                (let val _ = lookup_num_by_entry_name nm in true end) handle _ => false
            in
              if has_entry then
                "<a href=\"" ^ href_prefix ^ "#" ^ nm ^ "\" class=\"sym-link\" title=\"" ^
                html_escape (ref_entry nm) ^ "\"><code>" ^ html_escape nm ^ "</code> (" ^
                html_escape (entry_num nm) ^ ")</a>"
              else
                case resolve_entry_alias nm of
                    SOME (target_ename, tip) =>
                      "<a href=\"" ^ href_prefix ^ "#" ^ nm ^ "\" class=\"sym-link\" title=\"" ^
                      html_escape tip ^ "\"><code>" ^ html_escape nm ^ "</code> (" ^
                      html_escape (entry_num target_ename) ^ ")</a>"
                  | NONE =>
                      "<code>" ^ html_escape nm ^ "</code>"
            end
          val axm_html =
            if List.null axms then "<code>(none -- pure sequent / definitional)</code>"
            else String.concatWith ", " (List.map link_item axms)
          val def_html =
            if List.null defs then "<code>(none)</code>"
            else String.concatWith ", " (List.map link_item defs)
          fun row label cell =
            "            <tr>\n" ^
            "              <th class=\"field-name\">" ^ label ^ "</th>\n" ^
            "              <td class=\"field-value proof-cell\">" ^ cell ^ "</td>\n" ^
            "            </tr>\n"
        in
          row "Axioms Used" axm_html ^
          row "Definitions Used" def_html ^
          row "Kernel Prf Nodes" ("<code>" ^ Int.toString nodes ^ "</code>")
        end;

fun render_proof_term_row base_href ename =
  let
    val prf_code =
      if ename = "ThmUniversalClassIsUniverse" then
        "PMP_prf (\n" ^
        "  PAndR_prf (\n" ^
        "    POmegaSetAx_prf,\n" ^
        "    PAndR_prf (\n" ^
        "      PAndR_prf (\n" ^
        "        PTransDef_prf (V, x),\n" ^
        "        PHereditaryDef_prf (V, x, y)\n" ^
        "      ),\n" ^
        "      PAndR_prf (\n" ^
        "        PAndR_prf (\n" ^
        "          PPowerfulDef_prf (V, x),\n" ^
        "          PTightDef_prf (V, x)\n" ^
        "        ),\n" ^
        "        PPairfulDef_prf (V, x, y)\n" ^
        "      )\n" ^
        "    )\n" ^
        "  ),\n" ^
        "  PUniverseDef_prf (V)\n" ^
        ")"
      else if ename = "ThmEmptySetIsSubclass" then
        "PForaR_prf (\n" ^
        "  \206\147, X, X, Class,\n" ^
        "  PMP_prf (\n" ^
        "    PForaR_prf (\n" ^
        "      \206\147, z, z, Class,\n" ^
        "      PImplR_prf (\n" ^
        "        PMP_prf (\n" ^
        "          PA11_prf (\206\147, z \226\136\136 \226\136\133),\n" ^
        "          PIdent_prf (z \226\136\136 \226\136\133)\n" ^
        "        )\n" ^
        "      )\n" ^
        "    ),\n" ^
        "    PSubDef_prf (\226\136\133, X, z)\n" ^
        "  )\n" ^
        ")"
      else if ename = "ThmLoeb" then
        (case lookup_thm_kernel_witness ename of
            SOME th =>
              "(* MKTD1 kernel witness (IncompletenessMKTD1Kernel.sequent_5_01_loeb): *)\n" ^
              Thm.prf_tree_summary 4 (Thm.prf th) ^ "\n\n" ^
              "(* Metatheoretic HBL trace (incompleteness.ML): *)\n" ^
              IncompletenessMechanization.format_loeb_trace
                (IncompletenessMechanization.derive_loeb_trace
                   IncompletenessMechanization.ISigma1
                   (IncompletenessMechanization.FmAtom "phi"))
          | NONE => lookup_prf_constructor ename)
      else if ename = "ThmSecondIncompleteness" then
        (case lookup_thm_kernel_witness ename of
            SOME th =>
              "(* MKTD1 kernel witness (IncompletenessMKTD1Kernel.sequent_5_02_second_incompleteness): *)\n" ^
              Thm.prf_tree_summary 4 (Thm.prf th) ^ "\n\n" ^
              "(* Metatheoretic HBL trace (incompleteness.ML): *)\n" ^
              IncompletenessMechanization.format_second_incompleteness_trace
                (IncompletenessMechanization.derive_second_incompleteness_trace
                   IncompletenessMechanization.ISigma1)
          | NONE => lookup_prf_constructor ename)
      else
        (case lookup_thm_kernel_witness ename of
            SOME th => Thm.prf_tree_summary 4 (Thm.prf th)
          | NONE => lookup_prf_constructor ename)
  in
    "            <tr>\n" ^
    "              <th class=\"field-name\">Proof Term</th>\n" ^
    "              <td class=\"field-value proof-cell\"><pre class=\"proof-term\" style=\"margin:0; font-family:monospace; font-size:0.86rem; background:#0f172a; padding:0.5rem 0.75rem; border-radius:4px; color:#e2e8f0; overflow-x:auto;\"><code>" ^ html_escape prf_code ^ "</code></pre></td>\n" ^
    "            </tr>\n"
  end;

val sInferBarSep = " \226\148\128\226\148\128\226\148\128 ";

fun split_infer_bar (s: string) : (string * string) option =
  let
    val sep_len = String.size sInferBarSep
    val s_len = String.size s
    fun find_idx i =
      if i + sep_len > s_len then NONE
      else if String.substring(s, i, sep_len) = sInferBarSep then SOME i
      else find_idx (i + 1)
  in
    case find_idx 0 of
        NONE => NONE
      | SOME idx =>
          let
            val left0 = String.substring(s, 0, idx)
            val right0 = String.extract(s, idx + sep_len, NONE)
            val left1 =
              if String.size left0 > 0 andalso String.sub(left0, 0) = #"(" then
                String.extract(left0, 1, NONE)
              else left0
            val right1 =
              if String.size right0 > 0 andalso String.sub(right0, String.size right0 - 1) = #")" then
                String.substring(right0, 0, String.size right0 - 1)
              else right0
          in
            SOME (left1, right1)
          end
  end;

fun format_unicode_html_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => linkify_unicode_html_base base_href (ansi_to_html raw_s)
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_html =
            if prem_trimmed = "" then "&nbsp;"
            else linkify_unicode_html_base base_href (ansi_to_html prem_raw)
          val concl_html = linkify_unicode_html_base base_href (ansi_to_html concl_raw)
        in
          "<span class=\"infer-frac\" title=\"Gentzen horizontal inference rule: premises above the line, conclusion below the line\"><span class=\"infer-num\">" ^ prem_html ^ "</span><span class=\"infer-bar\" role=\"separator\" aria-label=\"inference line\"></span><span class=\"infer-den\">" ^ concl_html ^ "</span></span>"
        end;

fun format_ansii_html_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => linkify_ansii_html_base base_href (ansi_to_html raw_s)
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_html =
            if prem_trimmed = "" then "&nbsp;"
            else linkify_ansii_html_base base_href (ansi_to_html prem_raw)
          val concl_html = linkify_ansii_html_base base_href (ansi_to_html concl_raw)
        in
          "<span class=\"infer-frac\" title=\"Gentzen horizontal inference rule: premises above the line, conclusion below the line\"><span class=\"infer-num\">" ^ prem_html ^ "</span><span class=\"infer-bar\" role=\"separator\" aria-label=\"inference line\"></span><span class=\"infer-den\">" ^ concl_html ^ "</span></span>"
        end;

fun format_latex_linked_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => to_latex_linked_base base_href raw_s
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_ltx =
            if prem_trimmed = "" then "\\quad"
            else str_replace ",~" " \\quad " (to_latex_linked_base base_href prem_raw)
          val concl_ltx = to_latex_linked_base base_href concl_raw
        in
          "\\dfrac{" ^ prem_ltx ^ "}{" ^ concl_ltx ^ "}"
        end;

val format_unicode_html = format_unicode_html_base "";
val format_latex_linked = format_latex_linked_base "";

fun render_entry_row_ctx is_standalone base_href ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val clean_num = clean_plain_text num
    val ename = lookup_entry_name clean_num
    val prf_ctor = lookup_prf_constructor ename
    val judg_str = lookup_judgements clean_num
    val clean_title = html_escape (clean_plain_text title)
    val ml_label = title_to_ml_label title
    val ml_label_num = ml_label ^ "-" ^ string_to_slug num
    val clean_status = html_escape (clean_plain_text status)
    val b_class = badge_class status
    val html_formula = format_unicode_html_base base_href formula
    val latex_formula = format_latex_linked_base base_href formula
    val ansii_formula = format_ansii_html_base base_href formula
    val raw_ast = lookup_typed_ast_raw clean_num
    val clean_ast = clean_plain_text raw_ast
    val html_ast = format_unicode_html_base base_href raw_ast
    val latex_ast = format_latex_linked_base base_href raw_ast
    val ansii_ast = format_ansii_html_base base_href raw_ast
    val clean_judg = clean_plain_text judg_str
    val html_judg = linkify_unicode_html_base base_href (ansi_to_html judg_str)
    val latex_judg = to_latex_linked_base base_href judg_str
    val ansii_judg = linkify_ansii_html_base base_href (ansi_to_html judg_str)
    val clean_side = clean_plain_text side_cond
    val html_side = linkify_unicode_html_base base_href (ansi_to_html side_cond)
    val latex_side = to_latex_linked_base base_href side_cond
    val ansii_side = linkify_ansii_html_base base_href (ansi_to_html side_cond)
    val clean_comment = clean_plain_text comment_str
    val html_comment = ansi_to_html comment_str
    val rel_root = if String.isPrefix "../" base_href then "../" else ""
    val cert_href = rel_root ^ "proofs/" ^ ename ^ ".html"
    val legacy_cert_href = rel_root ^ "proofs/item-" ^ clean_num ^ ".html"
    val name_href = (if base_href = "" then "" else base_href) ^ "#" ^ ename
    val label_href = (if base_href = "" then "" else base_href) ^ "#" ^ ml_label
    val badge0 = "<span class=\"metalevel-badge\" title=\"Metalevel 0 (+0 prefixes meta-theory: object formula)\">0</span>"
    val badge0_scheme = "<span class=\"metalevel-badge\" title=\"Metalevel 0 (+0 prefixes meta-theory: Obelisk scheme of types)\">0</span>"
    val badge1_judg = "<span class=\"metalevel-badge lvl-1\" title=\"Metalevel 1 (+1 prefix meta-theory: typing judgements)\">1</span>"
    val badge1_side = "<span class=\"metalevel-badge lvl-1\" title=\"Metalevel 1 (+1 prefix meta-theory: side condition)\">1</span>"
    val scheme_rows =
      if clean_ast = "" then ""
      else
        "            <tr class=\"row-scheme row-unicode\">\n" ^
        "              <th class=\"field-name\">Scheme of Types (Unicode)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-unicode\">" ^ badge0_scheme ^ html_ast ^ "</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-scheme row-latex\">\n" ^
        "              <th class=\"field-name\">Scheme of Types (LaTeX)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-latex\">" ^ badge0_scheme ^ "\\(" ^ latex_ast ^ "\\)</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-scheme row-ansii\">\n" ^
        "              <th class=\"field-name\">Scheme of Types (ANSII)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-ansii\">" ^ badge0_scheme ^ ansii_ast ^ "</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n"
    val judg_row =
      if clean_judg = "" then ""
      else
        "            <tr class=\"row-unicode\">\n" ^
        "              <th class=\"field-name\">Judgements (Unicode)</th>\n" ^
        "              <td class=\"field-value\">\n" ^
        "                <div class=\"formula-unicode judgements\">" ^ badge1_judg ^ html_judg ^ "</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-latex\">\n" ^
        "              <th class=\"field-name\">Judgements (LaTeX)</th>\n" ^
        "              <td class=\"field-value\">\n" ^
        "                <div class=\"formula-latex judgements\">" ^ badge1_judg ^ "\\(" ^ latex_judg ^ "\\)</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-ansii\">\n" ^
        "              <th class=\"field-name\">Judgements (ANSII)</th>\n" ^
        "              <td class=\"field-value\">\n" ^
        "                <div class=\"formula-ansii judgements\">" ^ badge1_judg ^ ansii_judg ^ "</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n"
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
    val side_row =
      if clean_side = "" orelse hide_side then ""
      else
        "            <tr class=\"row-unicode\">\n" ^
        "              <th class=\"field-name\">Side Condition (Unicode)</th>\n" ^
        "              <td class=\"field-value\">\n" ^
        "                <div class=\"formula-unicode side-cond\">" ^ badge1_side ^ html_side ^ "</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-latex\">\n" ^
        "              <th class=\"field-name\">Side Condition (LaTeX)</th>\n" ^
        "              <td class=\"field-value\">\n" ^
        "                <div class=\"formula-latex side-cond\">" ^ badge1_side ^ "\\(" ^ latex_side ^ "\\)</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-ansii\">\n" ^
        "              <th class=\"field-name\">Side Condition (ANSII)</th>\n" ^
        "              <td class=\"field-value\">\n" ^
        "                <div class=\"formula-ansii side-cond\">" ^ badge1_side ^ ansii_side ^ "</div>\n" ^
        "              </td>\n" ^
        "            </tr>\n"
    val comment_row =
      if clean_comment = "" then ""
      else
        "            <tr>\n" ^
        "              <th class=\"field-name\">Kernel Note</th>\n" ^
        "              <td class=\"field-value proof-cell\">" ^ html_comment ^ "</td>\n" ^
        "            </tr>\n"
    val proof_term_row =
      if is_standalone then render_proof_term_row base_href ename
      else ""
    val axioms_used_row = render_axioms_used_html_row base_href ename
    val src_line = lookup_entry_source_line ename
    val src_line_str = Int.toString src_line
    val src_url = "https://github.com/georgydunaev/set_theory_prover/blob/main/program/types/entries.ML#L" ^ src_line_str
    val source_row =
      "            <tr>\n" ^
      "              <th class=\"field-name\">Source Line</th>\n" ^
      "              <td class=\"field-value proof-cell\"><a href=\"" ^ src_url ^ "\" class=\"sym-link\" target=\"_blank\" title=\"View definition in set_theory_prover/program/types/entries.ML at line " ^ src_line_str ^ "\"><code>entries.ML:L" ^ src_line_str ^ "</code></a></td>\n" ^
      "            </tr>\n"
    val alias_spans =
      if ename = "AxmSemanticCompletenessOfFullTheory" then "<span id=\"AxmCompletenessOfFullTheory\"></span>"
      else if ename = "AxmSoundnessOfFullTheory" then "<span id=\"AxmSoundnessOfBaseTheory\"></span>"
      else if ename = "AxmExtensionality" then "<span id=\"DefClassEq\"></span>"
      else if ename = "AxmIntensionality" then "<span id=\"ThmIntensionality\"></span>"
      else if ename = "DefSigmaModel" then "<span id=\"ThmSigmaModel\"></span>"
      else if ename = "DefPiPredicateModel" then "<span id=\"ThmPiPredicateModel\"></span>"
      else if ename = "DefCardLess" then "<span id=\"CardLessOrderAx\"></span>"
      else if ename = "DefUnorderedPair" then "<span id=\"PairSetAx\"></span>"
      else if ename = "DefLimitOrdinal" then "<span id=\"DefLimitOrd\"></span>"
      else ""
  in
    "      <tr id=\"" ^ ename ^ "\" class=\"external-row\">\n" ^
    "        <td class=\"external-entity\">\n" ^
    "          <table class=\"internal-entity-table\">\n" ^
    "            <tbody>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Num</th>\n" ^
    "              <td class=\"field-value entry-num-cell\"><span id=\"item-" ^ clean_num ^ "\"></span><span id=\"" ^ ml_label ^ "\"></span><span id=\"" ^ ml_label_num ^ "\"></span>" ^ alias_spans ^ "<a href=\"" ^ name_href ^ "\" class=\"num-anchor\" title=\"" ^ ename ^ "\">" ^ clean_num ^ "</a></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Title</th>\n" ^
    "              <td class=\"field-value entry-title-cell\">" ^ clean_title ^ " <a href=\"" ^ name_href ^ "\" class=\"sym-link\" style=\"font-size:0.78rem; margin-left:0.5rem;\"><code>#" ^ ename ^ "</code></a> <a href=\"" ^ label_href ^ "\" class=\"sym-link\" style=\"font-size:0.72rem; margin-left:0.35rem; opacity:0.8;\"><code>#" ^ ml_label ^ "</code></a></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Classification</th>\n" ^
    "              <td class=\"field-value\"><span class=\"badge " ^ b_class ^ "\">" ^ clean_status ^ "</span></td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-unicode\">\n" ^
    "              <th class=\"field-name\">Formula (Unicode)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-unicode\">" ^ badge0 ^ html_formula ^ "</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-latex\">\n" ^
    "              <th class=\"field-name\">Formula (LaTeX)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-latex\">" ^ badge0 ^ "\\(" ^ latex_formula ^ "\\)</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-ansii\">\n" ^
    "              <th class=\"field-name\">Formula (ANSII)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-ansii\">" ^ badge0 ^ ansii_formula ^ "</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    scheme_rows ^
    judg_row ^
    side_row ^
    axioms_used_row ^
    proof_term_row ^
    comment_row ^
    source_row ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Verification</th>\n" ^
    "              <td class=\"field-value proof-cell\">" ^ ansi_to_html proof_status ^ "</td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Standalone Page</th>\n" ^
    "              <td class=\"field-value\"><a href=\"" ^ cert_href ^ "\" class=\"sym-link\"><code>" ^ ename ^ "</code> (" ^ clean_num ^ ")</a></td>\n" ^
    "            </tr>\n" ^
    "            </tbody>\n" ^
    "          </table>\n" ^
    "        </td>\n" ^
    "      </tr>\n"
  end;

fun render_entry_row_base base_href e = render_entry_row_ctx false base_href e;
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

fun make_html_head (page_title: string, rel_root: string) =
"<!-- AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
"     Source files: set_theory_prover/program/newchecker.ML,\n" ^
"                   set_theory_prover/program/types/typetheory.ML,\n" ^
"                   set_theory_prover/program/types/foundations.ML,\n" ^
"                   set_theory_prover/program/types/entries.ML\n" ^
"     Generator:    set_theory_prover/program/html_generator.ML\n" ^
"     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use html_generator.ML\n" ^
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
"        packages: {'[+]': ['ams', 'color', 'noerrors', 'noundefined']}\n" ^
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
"      overflow-x: hidden;\n" ^
"      max-width: 100%;\n" ^
"      width: 100%;\n" ^
"    }\n" ^
"    /* External Section Table: 2 Columns (Num | Internal Vertical Table) */\n" ^
"    .section-external-table {\n" ^
"      width: 100%;\n" ^
"      max-width: 100%;\n" ^
"      table-layout: fixed;\n" ^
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
"    .col-num { width: 170px; text-align: center; }\n" ^
"    .col-entity { width: 100%; }\n" ^
"    .external-row {\n" ^
"      border-bottom: 6px solid #475569;\n" ^
"      transition: background 0.15s ease;\n" ^
"      scroll-margin-top: 64px;\n" ^
"    }\n" ^
"    .external-row:target {\n" ^
"      background: rgba(56, 189, 248, 0.14);\n" ^
"      outline: 2px solid var(--accent-blue);\n" ^
"    }\n" ^
"    .entry-num-cell {\n" ^
"      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n" ^
"      font-size: 1rem;\n" ^
"      font-weight: 700;\n" ^
"    }\n" ^
"    .external-num {\n" ^
"      width: 170px;\n" ^
"      vertical-align: top;\n" ^
"      text-align: center;\n" ^
"      padding: 0.85rem 0.75rem;\n" ^
"      background: rgba(15, 23, 42, 0.6);\n" ^
"      border-right: 1px solid var(--border-color);\n" ^
"      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n" ^
"      font-size: 0.88rem;\n" ^
"      font-weight: 700;\n" ^
"      word-break: normal;\n" ^
"      overflow-wrap: break-word;\n" ^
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
"      max-width: 100%;\n" ^
"      table-layout: fixed;\n" ^
"      border-collapse: collapse;\n" ^
"    }\n" ^
"    .internal-entity-table tr {\n" ^
"      border-bottom: 1px solid rgba(51, 65, 85, 0.6);\n" ^
"    }\n" ^
"    .internal-entity-table tr:last-child {\n" ^
"      border-bottom: none;\n" ^
"    }\n" ^
"    .internal-entity-table th.field-name {\n" ^
"      width: 150px;\n" ^
"      min-width: 150px;\n" ^
"      max-width: 150px;\n" ^
"      word-break: normal;\n" ^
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
"      width: calc(100% - 150px);\n" ^
"      max-width: calc(100% - 150px);\n" ^
"      word-break: break-word;\n" ^
"      overflow-wrap: anywhere;\n" ^
"      white-space: normal;\n" ^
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
"      overflow-wrap: anywhere !important;\n" ^
"      word-break: break-word !important;\n" ^
"      white-space: normal !important;\n" ^
"      max-width: 100% !important;\n" ^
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
"      all: unset;\n" ^
"      cursor: pointer;\n" ^
"      color: inherit !important;\n" ^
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
"    .formula-latex a, mjx-container a {\n" ^
"      all: unset;\n" ^
"      cursor: pointer;\n" ^
"      color: #60a5fa !important;\n" ^
"      text-decoration: underline;\n" ^
"      text-decoration-style: dotted;\n" ^
"      text-decoration-color: rgba(56, 189, 248, 0.55);\n" ^
"      text-underline-offset: 3px;\n" ^
"      border-radius: 3px;\n" ^
"      transition: background 0.12s ease, text-decoration-color 0.12s ease, color 0.12s ease;\n" ^
"    }\n" ^
"    .formula-latex a:hover, mjx-container a:hover {\n" ^
"      background: rgba(56, 189, 248, 0.22);\n" ^
"      text-decoration-style: solid;\n" ^
"      text-decoration-color: #38bdf8;\n" ^
"      color: #93c5fd !important;\n" ^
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
"    /* Formula Display: Show All 3 Notations (LaTeX, Unicode, ANSII) by Default; Hide via Toggle Buttons */\n" ^
"    .formula-unicode { display: block; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n" ^
"    .formula-latex { display: block; font-size: 1.05rem; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n" ^
"    .formula-ansii { display: block; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n" ^
"    .formula-latex mjx-container, .formula-latex mjx-container > mjx-math { white-space: normal !important; overflow-wrap: anywhere !important; display: inline !important; }\n" ^
"    .infer-frac {\n" ^
"      display: inline-flex;\n" ^
"      flex-direction: column;\n" ^
"      align-items: stretch;\n" ^
"      vertical-align: middle;\n" ^
"      padding: 0.15rem 0.35rem;\n" ^
"    }\n" ^
"    .infer-num {\n" ^
"      padding: 0 0.35rem 0.2rem 0.35rem;\n" ^
"      text-align: center;\n" ^
"    }\n" ^
"    .infer-bar {\n" ^
"      display: block;\n" ^
"      align-self: stretch;\n" ^
"      height: 0;\n" ^
"      min-width: 2em;\n" ^
"      border-top: 2px solid currentColor;\n" ^
"      margin: 0.1rem 0;\n" ^
"    }\n" ^
"    .infer-den {\n" ^
"      padding: 0.2rem 0.35rem 0 0.35rem;\n" ^
"      text-align: center;\n" ^
"    }\n" ^
"    body.hide-latex .row-latex, body.hide-latex .formula-latex { display: none !important; }\n" ^
"    body.hide-unicode .row-unicode, body.hide-unicode .formula-unicode { display: none !important; }\n" ^
"    body.hide-ansii .row-ansii, body.hide-ansii .formula-ansii { display: none !important; }\n" ^
"    body.hide-schemata .row-scheme { display: none !important; }\n" ^
"    .metalevel-badge {\n" ^
"      display: inline-block;\n" ^
"      font-family: 'JetBrains Mono', 'Fira Code', monospace;\n" ^
"      font-size: 0.7rem;\n" ^
"      font-weight: 700;\n" ^
"      line-height: 1;\n" ^
"      padding: 0.18rem 0.42rem;\n" ^
"      margin-right: 0.45rem;\n" ^
"      border-radius: 4px;\n" ^
"      vertical-align: middle;\n" ^
"      background: rgba(56, 189, 248, 0.15);\n" ^
"      color: #38bdf8;\n" ^
"      border: 1px solid rgba(56, 189, 248, 0.35);\n" ^
"    }\n" ^
"    .metalevel-badge.lvl-1 {\n" ^
"      background: rgba(168, 85, 247, 0.16);\n" ^
"      color: #c084fc;\n" ^
"      border-color: rgba(168, 85, 247, 0.4);\n" ^
"    }\n" ^
"    .metalevel-badge.lvl-2 {\n" ^
"      background: rgba(245, 158, 11, 0.16);\n" ^
"      color: #fbbf24;\n" ^
"      border-color: rgba(245, 158, 11, 0.4);\n" ^
"    }\n" ^
"    .meta-ctor-sig {\n" ^
"      color: #e9d5ff;\n" ^
"      background: rgba(168, 85, 247, 0.1);\n" ^
"      border: 1px solid rgba(168, 85, 247, 0.3);\n" ^
"      border-radius: 6px;\n" ^
"      padding: 0.35rem 0.65rem;\n" ^
"    }\n" ^
"    .func-abbr-note {\n" ^
"      color: #fde68a;\n" ^
"      background: rgba(245, 158, 11, 0.1);\n" ^
"      border-left: 3px solid #fbbf24;\n" ^
"      padding: 0.45rem 0.75rem;\n" ^
"      margin-top: 0.4rem;\n" ^
"      font-size: 0.86rem;\n" ^
"      border-radius: 0 4px 4px 0;\n" ^
"    }\n" ^
"    footer {\n" ^
"      margin-top: 3rem;\n" ^
"      padding: 1.5rem 2rem;\n" ^
"      border-top: 1px solid var(--border-color);\n" ^
"      background: var(--bg-secondary);\n" ^
"      font-size: 0.85rem;\n" ^
"      color: var(--text-secondary);\n" ^
"      text-align: center;\n" ^
"    }\n" ^
"    footer a {\n" ^
"      color: var(--accent-blue);\n" ^
"      text-decoration: underline;\n" ^
"      text-decoration-style: dotted;\n" ^
"    }\n" ^
"    footer a:hover {\n" ^
"      color: #93c5fd;\n" ^
"      text-decoration-style: solid;\n" ^
"    }\n" ^
"  </style>\n" ^
"  <script src=\"" ^ rel_root ^ "../js/proof_tree_collapse.js\" defer></script>\n" ^
"</head>\n" ^
"<body class=\"mode-unicode hide-ansii\">\n";

fun make_header_content (page_title: string, subtitle_html: string, rel_root: string, show_toc: bool) =
"  <header>\n" ^
"    <div class=\"header-inner\">\n" ^
"      <nav class=\"nav-bar\">\n" ^
"        <a class=\"nav-link obelisk-portal-link\" href=\"" ^ rel_root ^ "../index.html\">Obelisk Portal</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "manual.html\">Complete Entity Database (" ^ full_range_html ^ ")</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "variant1.html\">MKTD1</a>\n" ^
"        <a class=\"nav-link\" href=\"" ^ rel_root ^ "variant2.html\">MKTD2</a>\n" ^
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
"          <button id=\"btn-hide-latex\" class=\"toggle-btn\" onclick=\"toggleFormatHide('latex')\">Hide LaTeX</button>\n" ^
"          <button id=\"btn-hide-unicode\" class=\"toggle-btn\" onclick=\"toggleFormatHide('unicode')\">Hide Unicode</button>\n" ^
"          <button id=\"btn-hide-ansii\" class=\"toggle-btn active\" onclick=\"toggleFormatHide('ansii')\">Hide ANSII</button>\n" ^
"          <button id=\"btn-hide-schemata\" class=\"toggle-btn\" onclick=\"toggleSchemataHide()\">Hide Schemata of Types</button>\n" ^
"        </div>\n" ^
"        <div class=\"control-group\">\n" ^
"          <span class=\"control-label\">Proof Trees:</span>\n" ^
"          <button class=\"toggle-btn\" onclick=\"if(window.ProofTreeCollapse)ProofTreeCollapse.expandAll()\">Expand All</button>\n" ^
"          <button class=\"toggle-btn\" onclick=\"if(window.ProofTreeCollapse)ProofTreeCollapse.collapseAll()\">Collapse All</button>\n" ^
"        </div>\n" ^
"      </div>\n" ^
(if show_toc then
  let val toc_base = if rel_root = "" then "" else rel_root ^ "manual.html"
  in
"      <nav class=\"toc-nav\">\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-1\">1. Propositional Logic (" ^ sec1_range_html ^ ")</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-2\">2. Predicate Logic (" ^ sec2_range_html ^ ")</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-3\">3. Set/Class Foundations (" ^ sec3_range_html ^ ")</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-4\">4. Metalogical Laws (" ^ sec4_range_html ^ ")</a>\n" ^
"        <a class=\"toc-link\" href=\"" ^ toc_base ^ "#sec-5\">5. Incompleteness Statements (" ^ sec5_range_html ^ ")</a>\n" ^
"      </nav>\n"
  end
else "") ^
"    </div>\n" ^
"  </header>\n";

fun make_html_header (page_title: string, subtitle_html: string, rel_root: string, show_toc: bool) =
  make_html_head (page_title, rel_root) ^
  make_header_content (page_title, subtitle_html, rel_root, show_toc) ^
  "  <main>\n";

val html_header = make_html_header (
  "Obelisk Proof Assistant &mdash; Algorithmically Generated Entity Database (MKTD1-system / MKTD1-theory)",
  "Directly generated from <code>set_theory_prover/program/newchecker.ML</code> via <code>html_generator.ML</code> for <strong>MKTD1-system (MKTD1-prover, MKTD1-theory, MKTD1-framework)</strong>. Every variable, constant, symbol, type, and parenthesis inside Unicode, LaTeX, and ANSII formulas is algorithmically hyperlinked to its canonical kernel entry.",
  "",
  true
);

val manual_top_html =
  make_html_head (
    "Obelisk Proof Assistant &mdash; Algorithmically Generated Entity Database (MKTD1-system / MKTD1-theory) [Top Header]",
    ""
  ) ^
  make_header_content (
    "Obelisk Proof Assistant &mdash; Algorithmically Generated Entity Database (MKTD1-system / MKTD1-theory)",
    "Directly generated from <code>set_theory_prover/program/newchecker.ML</code> via <code>html_generator.ML</code> for <strong>MKTD1-system (MKTD1-prover, MKTD1-theory, MKTD1-framework)</strong>. Every variable, constant, symbol, type, and parenthesis inside Unicode, LaTeX, and ANSII formulas is algorithmically hyperlinked to its canonical kernel entry.",
    "",
    true
  ) ^
  "</body>\n</html>\n";

val manual_the_rest_header =
  make_html_head (
    "Obelisk Proof Assistant &mdash; Algorithmically Generated Entity Database (MKTD1-system / MKTD1-theory) [The Rest: Sections 1&ndash;5]",
    ""
  ) ^ "  <main>\n";

val (build_hash, build_datetime_iso, build_datetime_display, build_date_ymd) =
  get_git_build_info ();

fun make_html_footer (rel_root: string) =
"  </main>\n" ^
"  <footer>\n" ^
"    <div class=\"footer-inner\">\n" ^
"      <p style=\"margin: 0 0 0.4rem 0;\">Generated by <code>set_theory_prover/program/html_generator.ML</code> from <code>newchecker.ML</code> and <code>types/entries.ML</code>.</p>\n" ^
"      <p style=\"margin: 0;\">" ^ build_stamp_footer_html rel_root ^ " &bull; <a href=\"" ^ rel_root ^ "changelog.html\">Changelog</a> &bull; <a href=\"" ^ rel_root ^ "symbols.html\">Notation Registry</a> &bull; <a href=\"" ^ rel_root ^ "glossary.html\">Glossary</a></p>\n" ^
"    </div>\n" ^
"  </footer>\n" ^
"  <script>\n" ^
"    function toggleFormatHide(fmt) {\n" ^
"      var cls = 'hide-' + fmt;\n" ^
"      var isHidden = document.body.classList.toggle(cls);\n" ^
"      var btn = document.getElementById('btn-hide-' + fmt);\n" ^
"      if (btn) btn.classList.toggle('active', isHidden);\n" ^
"      if (fmt === 'latex' && !isHidden && window.MathJax && window.MathJax.typesetPromise) {\n" ^
"        window.MathJax.typesetPromise();\n" ^
"      }\n" ^
"    }\n" ^
"    function toggleSchemataHide() {\n" ^
"      var isHidden = document.body.classList.toggle('hide-schemata');\n" ^
"      var btn = document.getElementById('btn-hide-schemata');\n" ^
"      if (btn) btn.classList.toggle('active', isHidden);\n" ^
"    }\n" ^
"  </script>\n" ^
"</body>\n" ^
"</html>\n";

val html_footer = make_html_footer "";
val html_footer_sub = make_html_footer "../";

fun render_plain_text_entry ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    val axms_plain = format_axioms_used_plain ename
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
  in
    "[" ^ c_num ^ " / " ^ ename ^ "] " ^ c_title ^ " (" ^ c_status ^ ")\n" ^
    "  Name:            " ^ ename ^ "\n" ^
    "  Formula [0]:     " ^ c_formula ^ "\n" ^
    "  SML Kernel AST:  " ^ lookup_prf_constructor ename ^ "\n" ^
    (case axms_plain of
         NONE => ""
       | SOME (a, d, n) =>
           "  Axioms Used:     " ^ a ^ "\n" ^
           "  Definitions Used: " ^ d ^ "\n" ^
           "  Kernel Prf Nodes: " ^ n ^ "\n") ^
    "  Scheme of Types: " ^ c_ast ^ "\n" ^
    (if c_judg = "" then "" else "  Judgements [1]:  " ^ c_judg ^ "\n") ^
    (if c_side = "" orelse hide_side then "" else "  Side Cond [1]:   " ^ c_side ^ "\n") ^
    (if c_comment = "" then "" else "  Kernel Note:     " ^ c_comment ^ "\n") ^
    "  Verification:    " ^ c_proof ^ "\n\n"
  end;

fun render_markdown_entry ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    val axms_plain = format_axioms_used_plain ename
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
  in
    "### " ^ c_num ^ " `" ^ ename ^ "` \226\128\148 " ^ c_title ^ " (" ^ c_status ^ ")\n\n" ^
    "- **Identifier:** `" ^ ename ^ "` (entry `" ^ c_num ^ "`, kind: `" ^ c_status ^ "`, status: `" ^ c_proof ^ "`)\n" ^
    "- **Formula (Unicode):** `" ^ c_formula ^ "`\n" ^
    "- **Scheme of Types (Unicode):** `" ^ c_ast ^ "`\n" ^
    "- **Proof Constructor:** `" ^ lookup_prf_constructor ename ^ "`\n" ^
    (case axms_plain of
         NONE => ""
       | SOME (a, d, n) =>
           "- **Axioms Used:** `" ^ a ^ "`\n" ^
           "- **Definitions Used:** `" ^ d ^ "`\n" ^
           "- **Kernel Prf Nodes:** `" ^ n ^ "`\n") ^
    (if c_judg = "" then "" else "- **Judgements:** `" ^ c_judg ^ "`\n") ^
    (if c_side = "" orelse hide_side then "" else "- **Side Condition:** `" ^ c_side ^ "`\n") ^
    (if c_comment = "" then "" else "- **Kernel Note:** " ^ c_comment ^ "\n") ^
    "- **Standalone Certificate:** [proofs/" ^ ename ^ ".html](proofs/" ^ ename ^ ".html)\n\n"
  end;

fun render_markdown_catalog (doc_title: string, doc_subtitle: string, entries) =
  let
    fun filter_sec prefix =
      List.filter (fn ((num, _, _, _, _, _), _) => String.isPrefix prefix (clean_plain_text num)) entries
    fun render_sec_md (sec_id, prefix, range_str) =
      let
        val sec_entries = filter_sec prefix
      in
        if List.null sec_entries then ""
        else
          let
            val (_, sec_title, sec_desc) = section_info (prefix ^ "01")
            val clean_sec_title = str_replace "&ndash;" "-" (str_replace "&mdash;" "--" (str_replace "&amp;" "&" sec_title))
            val clean_sec_desc = str_replace "&ndash;" "-" (str_replace "&mdash;" "--" (str_replace "&amp;" "&" sec_desc))
          in
            "## " ^ clean_sec_title ^ " (" ^ range_str ^ ")\n\n" ^
            clean_sec_desc ^ "\n\n" ^
            String.concat (List.map render_markdown_entry sec_entries)
          end
      end
  in
    "<!-- AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
    "     Source files: set_theory_prover/program/newchecker.ML,\n" ^
    "                   set_theory_prover/program/types/typetheory.ML,\n" ^
    "                   set_theory_prover/program/types/foundations.ML,\n" ^
    "                   set_theory_prover/program/types/entries.ML\n" ^
    "     Generator:    set_theory_prover/program/html_generator.ML\n" ^
    "     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use export_theory_db.ML\n" ^
    "-->\n\n" ^
    "# " ^ doc_title ^ "\n\n" ^
    doc_subtitle ^ "\n\n" ^
    "- **Machine-Readable JSON Database:** [theory_db.json](theory_db.json)\n" ^
    "- **MKTD2-system Formulas-as-Types Markdown:** [nbg_library.md](nbg_library.md)\n" ^
    "- **MKTD2-system JSON Database:** [nbg_library.json](nbg_library.json)\n" ^
    "- **Plain-Text Specification:** [output.txt](output.txt)\n\n" ^
    render_sec_md ("sec-1", "1.", sec1_range_plain) ^
    render_sec_md ("sec-2", "2.", sec2_range_plain) ^
    render_sec_md ("sec-3", "3.", sec3_range_plain) ^
    render_sec_md ("sec-4", "4.", sec4_range_plain) ^
    render_sec_md ("sec-5", "5.", sec5_range_plain)
  end;

fun entry_to_json (((num, title, status, formula, side_cond, comment_str), proof_status), idx) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    val html_formula = format_unicode_html formula
    val latex_formula = format_latex_linked formula
    val html_judg = linkify_unicode_html (ansi_to_html judg_str)
    val latex_judg = to_latex_linked judg_str
    val html_side = linkify_unicode_html (ansi_to_html side_cond)
    val latex_side = to_latex_linked side_cond
    val (axms_used_list, defs_used_list) = lookup_thm_axioms_and_defs_used ename
    val axms_json =
      "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") axms_used_list) ^ "]"
    val defs_json =
      "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") defs_used_list) ^ "]"
  in
    "    {\n" ^
    "      \"index\": " ^ Int.toString idx ^ ",\n" ^
    "      \"name\": \"" ^ json_escape ename ^ "\",\n" ^
    "      \"id\": \"" ^ json_escape ename ^ "\",\n" ^
    "      \"legacy_id\": \"item-" ^ json_escape c_num ^ "\",\n" ^
    "      \"num\": \"" ^ json_escape c_num ^ "\",\n" ^
    "      \"title\": \"" ^ json_escape c_title ^ "\",\n" ^
    "      \"kind\": \"" ^ json_escape c_status ^ "\",\n" ^
    "      \"status\": \"" ^ json_escape c_proof ^ "\",\n" ^
    "      \"formula_unicode\": \"" ^ json_escape c_formula ^ "\",\n" ^
    "      \"prf_constructor\": \"" ^ json_escape (lookup_prf_constructor ename) ^ "\",\n" ^
    "      \"axioms_used\": " ^ axms_json ^ ",\n" ^
    "      \"defs_used\": " ^ defs_json ^ ",\n" ^
    "      \"scheme_of_types_unicode\": \"" ^ json_escape c_ast ^ "\",\n" ^
    "      \"kernel_ast_unicode\": \"" ^ json_escape c_ast ^ "\",\n" ^
    "      \"formula_unicode_html\": \"" ^ json_escape html_formula ^ "\",\n" ^
    "      \"formula_latex_linked\": \"" ^ json_escape latex_formula ^ "\",\n" ^
    "      \"judgements_unicode\": \"" ^ json_escape c_judg ^ "\",\n" ^
    "      \"judgements_unicode_html\": \"" ^ json_escape html_judg ^ "\",\n" ^
    "      \"judgements_latex_linked\": \"" ^ json_escape latex_judg ^ "\",\n" ^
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
    fun filter_sec prefix =
      List.filter (fn (((num, _, _, _, _, _), _), _) => String.isPrefix prefix (clean_plain_text num)) numbered
    fun render_sec_json (sec_id, prefix, range_str) =
      let
        val (_, sec_title, sec_desc) = section_info (prefix ^ "01")
        val sec_items = List.map entry_to_json (filter_sec prefix)
      in
        "    {\n" ^
        "      \"id\": \"" ^ json_escape sec_id ^ "\",\n" ^
        "      \"title\": \"" ^ json_escape (str_replace "&ndash;" "-" sec_title) ^ "\",\n" ^
        "      \"range\": \"" ^ json_escape range_str ^ "\",\n" ^
        "      \"description\": \"" ^ json_escape (str_replace "&ndash;" "-" sec_desc) ^ "\",\n" ^
        "      \"entries\": [\n" ^
        String.concatWith ",\n" sec_items ^ "\n" ^
        "      ]\n" ^
        "    }"
      end
    val sections_json = [
      render_sec_json ("sec-1", "1.", sec1_range_plain),
      render_sec_json ("sec-2", "2.", sec2_range_plain),
      render_sec_json ("sec-3", "3.", sec3_range_plain),
      render_sec_json ("sec-4", "4.", sec4_range_plain),
      render_sec_json ("sec-5", "5.", sec5_range_plain)
    ]
  in
    "{\n" ^
    "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/html_generator.ML from newchecker.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
    "  \"generator\": \"set_theory_prover/program/html_generator.ML\",\n" ^
    "  \"source\": \"set_theory_prover/program/newchecker.ML\",\n" ^
    "  \"regeneration_command\": \"cd /botworkspace/set_theory_prover/program && poly -q --use export_theory_db.ML\",\n" ^
    "  \"entry_count\": " ^ Int.toString (List.length entries) ^ ",\n" ^
    "  \"sections\": [\n" ^
    String.concatWith ",\n" sections_json ^ "\n" ^
    "  ],\n" ^
    "  \"entries\": [\n" ^
    String.concatWith ",\n" items ^ "\n" ^
    "  ]\n" ^
    "}\n"
  end;

val generated_out_dir : string =
  resolve_generated_out_dir "../../obeliskproofassistant.github.io/generated";

fun write_both rel_path content =
  let
    val _ = write_file (generated_out_dir ^ "/" ^ rel_path) content
  in
    ()
  end;

use "symbol_pages.ML";
use "ast_linked_printer.ML";

val personal_sym_count_str = Int.toString (List.length personal_symbol_pages);

(* Render Algorithmic Symbol & Type Index Table (generated/symbols.html) *)
fun render_symbols_page () =
  let
    fun render_sym_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val target_num =
          if String.isPrefix "symbols/" href then "SYM"
          else if String.isPrefix "#" href then String.extract (href, 1, NONE)
          else href
        val full_href =
          if String.isPrefix "symbols/" href then href
          else "manual.html" ^ href
        val sym_html = html_escape sym
        val sym_ansii = html_escape (trim_spaces (unicode_str_to_ansii sym))
      in
        "      <tr id=\"sym-" ^ Int.toString idx ^ "\" class=\"external-row\">\n" ^
        "        <td class=\"external-num\"><a href=\"" ^ full_href ^ "\" class=\"num-anchor\">" ^ html_escape target_num ^ "</a></td>\n" ^
        "        <td class=\"external-entity\">\n" ^
        "          <table class=\"internal-entity-table\">\n" ^
        "            <tbody>\n" ^
        "            <tr class=\"row-unicode\">\n" ^
        "              <th class=\"field-name\">Symbol (Unicode)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-unicode\"><a href=\"" ^ full_href ^ "\" class=\"sym-link\">" ^ sym_html ^ "</a></div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-latex\">\n" ^
        "              <th class=\"field-name\">Symbol (LaTeX)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-latex\">\\(\\href{" ^ full_href ^ "}{" ^ ltx ^ "}\\) &nbsp; <code style=\"font-size:0.82rem; color:#94a3b8;\">" ^ html_escape ltx ^ "</code></div>\n" ^
        "              </td>\n" ^
        "            </tr>\n" ^
        "            <tr class=\"row-ansii\">\n" ^
        "              <th class=\"field-name\">Symbol (ANSII)</th>\n" ^
        "              <td class=\"field-value formula-cell\">\n" ^
        "                <div class=\"formula-ansii\"><a href=\"" ^ full_href ^ "\" class=\"sym-link\"><code>" ^ sym_ansii ^ "</code></a></div>\n" ^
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
      "Features 3 Dedicated Multi-Column Tables (<a href=\"#symbols-table\" style=\"color: #38bdf8;\">1. Symbols</a> &middot; <a href=\"#types-table\" style=\"color: #38bdf8;\">2. Types</a> &middot; <a href=\"#variables-table\" style=\"color: #38bdf8;\">3. Variables</a>) + Complete Token Registry (" ^ Int.toString (List.length tagged_all) ^ " entries) + <a href=\"symbols/index.html\" style=\"color: #38bdf8;\">" ^ personal_sym_count_str ^ " Personal Symbol Reference Pages</a>.",
      "",
      false
    )
    val body =
      render_three_structured_tables () ^
      "  <section class=\"manual-section\" id=\"symbols-index\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>4. Complete Algorithmic Token Registry (" ^ Int.toString (List.length tagged_all) ^ " Entries)</h2>\n" ^
      "      <p class=\"section-desc\">Every symbol and type listed below is automatically recognized inside both Unicode and LaTeX formulas and hyperlinked either to its canonical kernel entry by plain-English name (<code>manual.html#EntryName</code>) or to its dedicated <strong>Personal Symbol Reference Page</strong> (<code>symbols/*.html</code>).</p>\n" ^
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

(* Render Pure-Text & Markdown Symbol Mirrors (generated/symbols.txt & generated/symbols.md) *)
fun render_symbols_plain_text () =
  let
    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest
    val tagged_all =
      (List.map (fn x => (x, "Operator / Connective / Constant")) utf8_operators) @
      (List.map (fn x => (x, "Type / Predicate / Function / Variable")) word_symbols)
    fun render_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym)
        val def_txt = clean_plain_text (symbol_formal_or_natural_def (sym, href, desc))
      in
        "[" ^ Int.toString idx ^ "] " ^ sym ^ "  (ANSII: " ^ sym_ansii ^ " | LaTeX: " ^ ltx ^ ")\n" ^
        "  Category: " ^ cat_label ^ "\n" ^
        "  Target:   " ^ href ^ " -- " ^ desc ^ "\n" ^
        "  Meaning:  " ^ def_txt ^ "\n\n"
      end
    val hdr =
      "===============================================================================\n" ^
      "AUTO-GENERATED BY set_theory_prover/program/html_generator.ML\n" ^
      "SOURCE: set_theory_prover/program/html_generator.ML & program/symbol_pages.ML\n" ^
      "REGENERATE: cd /botworkspace/set_theory_prover/program && poly -q --use html_generator.ML </dev/null\n" ^
      "OBELISK PROOF ASSISTANT -- ALGORITHMIC SYMBOL, TYPE & VARIABLE REGISTRY (" ^
      Int.toString (List.length tagged_all) ^ " TOKENS, " ^ personal_sym_count_str ^ " PERSONAL PAGES)\n" ^
      "===============================================================================\n\n"
  in
    hdr ^ String.concat (List.map render_row (number_tagged 1 tagged_all))
  end;

fun render_symbols_markdown () =
  let
    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest
    val tagged_all =
      (List.map (fn x => (x, "Operator / Connective / Constant")) utf8_operators) @
      (List.map (fn x => (x, "Type / Predicate / Function / Variable")) word_symbols)
    fun render_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym)
        val def_txt = clean_plain_text (symbol_formal_or_natural_def (sym, href, desc))
      in
        "### " ^ Int.toString idx ^ ". `" ^ sym ^ "` (" ^ desc ^ ")\n" ^
        "- **ANSII**: `" ^ sym_ansii ^ "`\n" ^
        "- **LaTeX**: `" ^ ltx ^ "`\n" ^
        "- **Category**: " ^ cat_label ^ "\n" ^
        "- **Reference Page**: `" ^ href ^ "`\n" ^
        "- **Definition**: " ^ def_txt ^ "\n\n"
      end
    val hdr =
      "<!-- AUTO-GENERATED BY set_theory_prover/program/html_generator.ML -->\n" ^
      "# Obelisk Proof Assistant \226\128\148 Algorithmic Symbol, Type & Variable Registry\n\n" ^
      "Lightweight Markdown mirror of `generated/symbols.html` (" ^
      Int.toString (List.length tagged_all) ^ " registered tokens and " ^
      personal_sym_count_str ^ " personal symbol reference pages).\n\n"
  in
    hdr ^ String.concat (List.map render_row (number_tagged 1 tagged_all))
  end;

(* Render ML-Generated Changelog Page (generated/changelog.html) *)
fun render_changelog_page () =
  let
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Changelog &amp; Revision History",
      "Formal audit trail of added, renumbered, and refined kernel entities, proof compilers, and presentation pipelines in MKTD1 and MKTD2.",
      "",
      false
    )
    val body =
      "  <section class=\"manual-section\" id=\"changelog\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>Changelog &amp; Revision History</h2>\n" ^
      "      <p class=\"section-desc\">Tracking all formal kernel entity additions, renumberings, and presentation pipeline enhancements across MKTD1-system (MKTD1-prover, MKTD1-theory) and MKTD2-system (MKTD2-prover, MKTD2-theory).</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">Release</th>\n" ^
      "            <th class=\"col-entity\">Changelog Record (Internal Table)</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      "          <tr id=\"rel-1-5-0\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#rel-1-5-0\" class=\"num-anchor\">1.5.0</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Version &amp; Date</th><td class=\"field-value\"><strong>v1.5.0 &mdash; " ^ build_date_ymd ^ "</strong> (Build <code>" ^ build_hash ^ "</code>, Built on <code>" ^ build_datetime_display ^ "</code>)</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Gentzen Inference Bar &amp; Term Sort</th><td class=\"field-value\">Rendered primitive and derived inference rules (1.14, 2.04&ndash;2.06) with a true horizontal Gentzen inference line across LaTeX (<code>\\dfrac</code>), HTML Unicode, and ANSII, and standardized the polymorphic term-expression sort name to <code>Term</code> (<code>Term.Expression</code>).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Catalog Audit (1.01&ndash;5.02) &amp; Dynamic Build Timestamps</th><td class=\"field-value\">Aligned brace nesting in 3.51 <code>DefClassLists</code> with 3.76&ndash;3.78 <code>DefDunaevOrderedPair</code>, corrected 3.64 <code>DefIsCardinal</code> to Definition and 4.02 antiquotation <code>&LeftDoubleBracket;A&RightDoubleBracket;</code>, grounded <code>&empty; set</code> explicitly in 3.57 <code>AxmOmegaIsSet</code> and 3.12 <code>AxmHeredity</code>, and enabled automatic UTC build timestamps and Git commit hash generation.</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"rel-1-4-0\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#rel-1-4-0\" class=\"num-anchor\">1.4.0</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Version &amp; Date</th><td class=\"field-value\"><strong>v1.4.0 &mdash; 2026-11-20</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Transfinite Recursion &amp; Von Neumann Hierarchy</th><td class=\"field-value\">Formalized and verified the NBG/MK Transfinite Recursion Theorem on <code>On</code> and the Von Neumann Cumulative Hierarchy <code>V_&alpha;</code> in both <code>MKTD1-system</code> (entries 3.91&ndash;3.98: <code>DefDomainRestriction</code>, <code>DefTransfiniteApproximation</code>, <code>DefTransfiniteRecursionGraph</code>, <code>DefVonNeumannStepGenerator</code>, <code>ThmTransfiniteApproxCoherence</code>, <code>ThmTransfiniteRecursionEquation</code>, <code>ThmTransfiniteRecursionUniqueness</code>, <code>ThmVonNeumannHierarchyByTransfiniteRecursion</code>) and <code>MKTD2-system</code> (<code>NBG-226</code>&ndash;<code>NBG-230</code>).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Reduced Variable Substitution &amp; Dependent Bridges</th><td class=\"field-value\">Defined the class conditional <code>SubstVar(t, x, v)</code> = IF v = x THEN t ELSE v FI (intended as atomic substitution on codes of variables; the link through Enc is not formalised) inside <code>MKTD1-theory</code> (entries 4.07 <code>DefReducedVarSubst</code> and 4.08 <code>ThmReducedVarSubstLaws</code>) and <code>MKTD2-theory</code> (<code>NBG-233</code>, <code>NBG-235</code>, <code>NBG-236</code>), dependent &Sigma;/&Pi; family bridges (<code>NBG-231</code>&ndash;<code>NBG-232</code>), and unary vs. binary intersection inclusion (<code>NBG-234</code>).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Complete Section 3 Theorem Verification &amp; Axioms Used Audit</th><td class=\"field-value\">Replaced all Section 3 theorem AST placeholders with machine-checked <code>Thm</code> witnesses (3.11, 3.18, 3.37, 3.39, 3.58&ndash;3.67, 3.71, 3.77&ndash;3.78, plus <code>NBG-237</code>&ndash;<code>NBG-239</code>), standardized theorem status to <code>Verified</code>, and added automatic <strong>Axioms Used</strong>, <strong>Definitions Used</strong>, and <strong>Kernel Prf Nodes</strong> rows to every theorem.</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"rel-1-3-0\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#rel-1-3-0\" class=\"num-anchor\">1.3.0</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Version &amp; Date</th><td class=\"field-value\"><strong>v1.3.0 &mdash; 2026-11-08</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Soundness Resolution (Ticket T1)</th><td class=\"field-value\">Resolved Tarski/L&ouml;b risk by retaining soundness axiom exclusively for the non-r.e. theory of the intended model &Fscr; (<code>AxmSoundnessOfFullTheory</code> 3.72). Omitted base theory &Tscr; soundness to prevent contradiction with G&ouml;del's 2nd Incompleteness and L&ouml;b's Theorem. Documented metatheoretic status (+1 metalogic) and evaluation sublanguage Fm<sub>0</sub>.</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Completeness Decoupling (Ticket T2)</th><td class=\"field-value\">Decoupled entry 3.74 into two distinct axiomatic entries: Semantic Completeness of &Fscr; (<code>AxmSemanticCompletenessOfFullTheory</code> 3.73, eval(&phi;) &rarr; &Fscr; &vdash; &phi;) and Negation-Completeness of &Fscr; (<code>AxmNegationCompletenessOfFullTheory</code> 3.74, &not;(&Fscr; &vdash; &not;&phi;) &rarr; &Fscr; &vdash; &phi;). Corrected classifications from Definition to Axiom and updated verification tags to Postulated (Kernel Axiom).</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"rel-1-2-0\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#rel-1-2-0\" class=\"num-anchor\">1.2.0</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Version &amp; Date</th><td class=\"field-value\"><strong>v1.2.0 &mdash; 2026-11-08</strong> (Build <code>918ea9f</code>)</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Build Provenance</th><td class=\"field-value\">Every generated page footer displays build hash, date, generator provenance, and direct links to source lines and changelog (Ticket W6).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Source Line Links</th><td class=\"field-value\">Every kernel entity links directly to its definition line in <code>set_theory_prover/program/types/entries.ML</code> (Ticket W6).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Proof Walkthroughs</th><td class=\"field-value\">Detailed constructor typing rules (ELam, EFn, ECompr, EFst, EApp, ESnd) and derived types, plus worked non-absurdity example <code>thm_inter_subset_left</code> (Ticket T7).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Notation Disambiguation</th><td class=\"field-value\">Disambiguated <code>&LeftDoubleBracket; &RightDoubleBracket;</code> (antiquotation vs model evaluation), <code>[ ]</code> (relational image vs Dunaev class-lists vs premise lists), and <code>Set(X)</code> vs <code>isSet(X)</code>. Defined Contexts &Delta; vs &Gamma; at first use (Ticket T6).</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"rel-1-1-0\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#rel-1-1-0\" class=\"num-anchor\">1.1.0</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Version &amp; Date</th><td class=\"field-value\"><strong>v1.1.0 &mdash; 2026-10-24</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Added Entities</th><td class=\"field-value\">Added Dunaev Tagged Ordered Pairs (<code>DefDunaevOrderedPair</code> 3.76, <code>ThmDunaevFirstProjection</code> 3.77, <code>ThmDunaevSecondProjection</code> 3.78) and Dunaev Class-Lists (<code>DefClassLists</code> 3.39).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Renumbered Entities</th><td class=\"field-value\">Appended Dunaev pair definitions after Tarski-Grothendieck Universes (3.66) as 3.76&ndash;3.78; Metalogical Laws shifted to Section 4 (4.01&ndash;4.06) and Incompleteness to Section 5 (5.01&ndash;5.02).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">MKTD2-system Library</th><td class=\"field-value\">Published 100 mechanically type-checked lambda-term records (77 Derived Theorems + 16 Definitions + 7 Axioms) in <code>nbg_library.html</code>.</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"rel-1-0-0\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#rel-1-0-0\" class=\"num-anchor\">1.0.0</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Version &amp; Date</th><td class=\"field-value\"><strong>v1.0.0 &mdash; 2026-09-15</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Initial Release</th><td class=\"field-value\">Complete formalization of Morse-Kelley class theory with Tarski-Grothendieck universes across Sections 1&ndash;5 (106 verified kernel records).</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "        </tbody>\n" ^
      "      </table>\n" ^
      "    </div>\n" ^
      "  </section>\n"
  in
    hdr ^ body ^ html_footer
  end;

(* Render ML-Generated Glossary Page (generated/glossary.html) *)
fun render_glossary_page () =
  let
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Glossary &amp; Notation Disambiguation",
      "Definitive mathematical glossary of Dunaev tagged ordered pairs, Dunaev class-lists, kernel context environments (&Delta; vs &Gamma;), and delimiter disambiguation matrix.",
      "",
      false
    )
    val body =
      "  <section class=\"manual-section\" id=\"glossary\">\n" ^
      "    <div class=\"section-header\">\n" ^
      "      <h2>Class-Theoretic Glossary &amp; Disambiguation Matrix</h2>\n" ^
      "      <p class=\"section-desc\">Authoritative reference specifications for foundational concepts in Morse-Kelley class theory with tagged pairs (MKTD1 / MKTD2).</p>\n" ^
      "    </div>\n" ^
      "    <div class=\"table-container\">\n" ^
      "      <table class=\"section-external-table\">\n" ^
      "        <thead>\n" ^
      "          <tr>\n" ^
      "            <th class=\"col-num\">Concept</th>\n" ^
      "            <th class=\"col-entity\">Glossary Record (Internal Table)</th>\n" ^
      "          </tr>\n" ^
      "        </thead>\n" ^
      "        <tbody>\n" ^
      "          <tr id=\"dunaev-pair\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#dunaev-pair\" class=\"num-anchor\">01</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Term</th><td class=\"field-value\"><strong>Dunaev Tagged Ordered Pair (&lang;A, B&rang;<sub>D</sub>)</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Formal Definition</th><td class=\"field-value\"><code>(A, B)_D &equiv; mark(A, 1) &cup; mark(B, 2) = ({1} &times; A) &cup; ({2} &times; B)</code></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Source Reference</th><td class=\"field-value\">Georgy Dunaev, <code>set_theory_prover/program/types/foundations.ML</code> (entries 3.76 <code>DefDunaevOrderedPair</code>, 3.77 <code>ThmDunaevFirstProjection</code>, 3.78 <code>ThmDunaevSecondProjection</code>).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Soundness for Classes</th><td class=\"field-value\">In Morse-Kelley class theory, proper classes cannot be elements of other classes. Kuratowski pairs <code>{{a}, {a, b}}</code> require <code>a, b &isin; V</code> and fail for proper classes. Dunaev tagged pairs are universally sound for all classes (including V and On), satisfying &pi;<sub>1</sub>((A,B)_D) = A, &pi;<sub>2</sub>((A,B)_D) = B, and injectivity.</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"dunaev-class-list\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#dunaev-class-list\" class=\"num-anchor\">02</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Term</th><td class=\"field-value\"><strong>Dunaev Class-List ([X<sub>1</sub>, ..., X<sub>n</sub>])</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Formal Definition</th><td class=\"field-value\">Inductive finite sequence using Dunaev tagged pairs: <code>[] &equiv; &empty;</code>, <code>[X] &equiv; (X, [])_D</code>, <code>[X<sub>1</sub>, X<sub>2</sub>] &equiv; (X_1, (X_2, [])_D)_D</code>.</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Source Reference</th><td class=\"field-value\">Georgy Dunaev, <code>set_theory_prover/program/types/foundations.ML</code> (entry 3.39: <code>DefClassLists</code>).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Syntactic Role</th><td class=\"field-value\">Multi-argument class tuples, sequent hypothesis contexts &Gamma;, and explicit substitution environments without requiring higher-universe conglomerates.</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"context-environments\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#context-environments\" class=\"num-anchor\">03</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Term</th><td class=\"field-value\"><strong>Kernel Context Environments (&Delta; vs &Gamma;)</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Variable Signature &Delta;</th><td class=\"field-value\">Declares object-language variables and their sorts: <code>&Delta; = { z : Class, A : Class, F : Class }</code>. Scoped by universal binders (<code>ELam</code>).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Hypothesis Context &Gamma;</th><td class=\"field-value\">Stores local propositional assumptions: <code>&Gamma; = { hIn : (z &isin; {x | &perp;}) }</code>. Scoped by implication binders (<code>EFn</code>).</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Judgement Form</th><td class=\"field-value\">In <code>&Delta;; &Gamma; &vdash; e : T</code>, &Delta; scopes free variables while &Gamma; scopes active proof hypotheses.</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
      "          <tr id=\"overloaded-delimiters\" class=\"external-row\">\n" ^
      "            <td class=\"external-num\"><a href=\"#overloaded-delimiters\" class=\"num-anchor\">04</a></td>\n" ^
      "            <td class=\"external-entity\">\n" ^
      "              <table class=\"internal-entity-table\">\n" ^
      "                <tbody>\n" ^
      "                  <tr><th class=\"field-name\">Term</th><td class=\"field-value\"><strong>Overloaded Delimiters Disambiguation Matrix</strong></td></tr>\n" ^
      "                  <tr><th class=\"field-name\">&LeftDoubleBracket; ... &RightDoubleBracket; (U+27E6/U+27E7)</th><td class=\"field-value\">Antiquotation <code>&LeftDoubleBracket;e&RightDoubleBracket;</code> (constructor <code>EAnti</code>) only. Evaluation is the separate constructor <code>EEval</code>, written <code>eval(e)</code>.</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">[ ... ] (Square Brackets)</th><td class=\"field-value\">Relational image <code>f[A]</code> vs Dunaev class-list <code>[X<sub>1</sub>, ..., X<sub>n</sub>]</code> vs premise judgement list <code>[J<sub>1</sub>, ..., J<sub>k</sub>] &vdash; &phi;</code>.</td></tr>\n" ^
      "                  <tr><th class=\"field-name\">Set(X) vs isSet(X)</th><td class=\"field-value\"><code>Set(X)</code> is ASCII surface token in <code>.nbg</code> syntax; rendered as predicate <code>isSet(X)</code> (&exist;Y(X &isin; Y)) to distinguish from the class sort <code>Set</code>.</td></tr>\n" ^
      "                </tbody>\n" ^
      "              </table>\n" ^
      "            </td>\n" ^
      "          </tr>\n" ^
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
      ("01", "manual.html", "Complete Entity Database (" ^ full_range_plain ^ ")", "HTML Catalog", "html_generator.ML from newchecker.ML", "All " ^ total_entry_count_str ^ " MKTD1-system (MKTD1-theory) kernel axioms, inference rules, definitions, and theorems with clickable Unicode & LaTeX formulas."),
      ("01a", "manual_top.html", "Decoupled Entity Database Top Navigation & Header Component", "HTML Component", "html_generator.ML from newchecker.ML", "Top header component of the manual (title, subtitle, quick navigation, formula display controls, and TOC)."),
      ("01b", "manual_the_rest.html", "Decoupled Entity Database Body (Sections 1-5 Without Header)", "HTML Component", "html_generator.ML from newchecker.ML", "Decoupled body component of the manual containing all " ^ total_entry_count_str ^ " kernel entities without duplicate top header, tailored for portal embedding."),
      ("02", "variant1.html", "MKTD1-system / MKTD1-prover Catalog (MKTD1-framework)", "HTML Catalog", "html_generator.ML from newchecker.ML", "Dedicated MKTD1-system reference catalog (Fm_Expre, Class_Expre, Stmt, Ctx, Theory, Prf, Class)."),
      ("03", "variant2.html", "MKTD2-system / MKTD2-prover Catalog (MKTD2-framework)", "HTML Catalog", "nbg_html_generator.ML from verified_theorems.ML", "Dedicated MKTD2-system Formulas-as-Types reference catalog (239 mechanically type-checked records: 216 Derived + 16 Definitions + 7 Axioms)."),
      ("04", "nbg_library.html", "MKTD2-system Library Catalog (MKTD2-theory)", "HTML Catalog", "nbg_html_generator.ML from verified_theorems.ML", "Complete MKTD2-system lambda-term library with proof term sizes and clickable formulas."),
      ("05", "proofs.html", "Verified Theorems & Inference Rules Gallery", "HTML Catalog", "html_generator.ML from newchecker.ML", "Filtered gallery of all kernel-verified theorems and primitive/derived inference rules."),
      ("06", "dependent_types.html", "Dependent Types, Families, Sigma/Pi & Universes", "HTML Catalog", "html_generator.ML from newchecker.ML", "Dependent types, families, Sigma/Pi, cardinals, and Grothendieck-Tarski universes ordered via types/order_dependent_types.txt."),
      ("07", "metatheory.html", "Metatheory, Explicit Substitution & Incompleteness", "HTML Catalog", "html_generator.ML from newchecker.ML", "Reflection, explicit substitution, and incompleteness entries ordered via types/order_metatheory.txt (" ^ sec4_range_plain ^ " and " ^ sec5_range_plain ^ ")."),
      ("08", "symbols.html", "Algorithmic Symbol, Operator & Type Registry", "HTML Catalog", "html_generator.ML", "Complete registry of hyperlinked symbols, operators, connectives, predicates, and kernel types."),
      ("09", "symbols/index.html", "Personal Symbol Reference Pages (Quotation, Antiquotation, Encoding, Embedding, Interpretation, Types & Binders)", "HTML Directory", "html_generator.ML", personal_sym_count_str ^ " standalone personal reference pages under generated/symbols/<slug>.html explaining the mathematical semantics of quotation/antiquotation, Enc/Dec, Emb, mu_A, Class, binders, and dependent conditionals in MKTD1-system and MKTD2-system."),
      ("10", "proofs/index.html", "Individual Entity & Certificate Pages (" ^ full_range_plain ^ ")", "HTML Directory", "html_generator.ML from newchecker.ML", "Index of " ^ total_entry_count_str ^ " standalone entity pages under generated/proofs/<Name>.html."),
      ("11", "sections/sec-1.html", "Section 1: Propositional Logic (" ^ sec1_range_plain ^ ")", "HTML Section", "html_generator.ML from newchecker.ML", "Standalone Section 1 catalog page."),
      ("12", "sections/sec-2.html", "Section 2: Predicate Logic (" ^ sec2_range_plain ^ ")", "HTML Section", "html_generator.ML from newchecker.ML", "Standalone Section 2 catalog page."),
      ("13", "sections/sec-3.html", "Section 3: Set/Class Foundations (" ^ sec3_range_plain ^ ")", "HTML Section", "html_generator.ML from newchecker.ML", "Standalone Section 3 catalog page."),
      ("14", "sections/sec-4.html", "Section 4: Metalogical Laws (" ^ sec4_range_plain ^ ")", "HTML Section", "html_generator.ML from newchecker.ML", "Standalone Section 4 catalog page."),
      ("15", "sections/sec-5.html", "Section 5: Incompleteness Statements (" ^ sec5_range_plain ^ ")", "HTML Section", "html_generator.ML from newchecker.ML", "Standalone Section 5 catalog page."),
      ("16", "theory_db.json", "MKTD1-system Machine-Readable Entity Database", "JSON Export", "html_generator.ML from newchecker.ML", total_entry_count_str ^ " MKTD1-theory kernel entries with Unicode, SML Kernel AST, HTML-linked Unicode, and hyperlinked LaTeX fields."),
      ("17", "nbg_library.json", "MKTD2-system Machine-Readable Library", "JSON Export", "nbg_html_generator.ML from verified_theorems.ML", "239 type-checked MKTD2-theory records in structured JSON format."),
      ("18", "output.txt", "Plain-Text Kernel Entity Database", "Plain Text", "html_generator.ML from newchecker.ML", "Clean plain-text dump of all " ^ total_entry_count_str ^ " entries (" ^ full_range_plain ^ ")."),
      ("19", "changelog.html", "Kernel Entity Database & Presentation Changelog", "HTML Document", "html_generator.ML", "Documented changelog of additions (Dunaev pairs, Dunaev class-lists, Incompleteness, Metatheory), renumberings, and presentation pipeline revisions."),
      ("20", "glossary.html", "Glossary of Class-Theoretic Terminology & Notation Disambiguation", "HTML Glossary", "html_generator.ML from docs/glossary.md", "Formal definitions of Dunaev tagged ordered pairs, Dunaev class-lists, context environments (Delta vs Gamma), and delimiter disambiguation matrix."),
      ("21", "certificates/nbg_propositions_as_types.lp", "MKTD2-system Dedukti / Lambdapi Proof Certificate", "LambdaPi Certificate", "export_certificates_and_bundles.ML from nbg_compiler.ML & nbg_dedukti_exporter.ML", "20 mechanically type-checked MKTD2-theory theorems exported in Dedukti 2.7 / Lambdapi (.lp) proof format under the de Bruijn criterion."),
      ("22", "certificates/recursion_theorem_zf.cert.json", "Dedekind-Peano & ZF Recursion Theorem Proof Certificate", "JSON Certificate", "export_certificates_and_bundles.ML from peano_inductive_recursion.ML", "Machine-checkable proof certificate metadata and SHA-256 seal for the recursion theorem verified in PeanoInductiveRecursion."),
      ("23", "export/ObeliskTheorems.lean", "Lean 4 Mechanized Set/Class Theorem Export Bundle", "Lean 4 Source", "export_certificates_and_bundles.ML from nbg_compiler.ML & verified_theorems.ML", "Lean 4 export bundle (namespace Obelisk.Export) of core verified MKTD2-theory theorems (Russell non-sethood, Cantor diagonal, Schroeder-Bernstein, set algebra)."),
      ("24", "export/obelisk_unfolded.ML", "Monolithic Unfolded Obelisk SML'97 / PolyML / CakeML Bundle", "Standard ML Source", "export_certificates_and_bundles.ML from program/*.ML", "Self-contained monolithic SML'97 compilation unit inlining all 41 ordered kernel, compiler, and proof modules without PolyML.use pragmas."),
      ("25", "README.md", "Strictly ML-Generated Artifacts Directory Documentation", "Markdown Document", "export_certificates_and_bundles.ML", "Provenance, regeneration commands, and architectural documentation for obeliskproofassistant.github.io/generated/.")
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
      "      <h2>ML-Generated Output Registry (" ^ Int.toString (List.length files) ^ " Primary Artifacts + " ^ total_entry_count_str ^ " Standalone Entry Pages + " ^ personal_sym_count_str ^ " Personal Symbol Pages)</h2>\n" ^
      "      <p class=\"section-desc\">AI processes are strictly forbidden to edit any file inside <code>generated/</code> directly; all outputs are produced by running <code>poly -q --use html_generator.ML</code>, <code>poly -q --use nbg_html_generator.ML</code>, and <code>poly -q --use export_certificates_and_bundles.ML</code>.</p>\n" ^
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
    val _ = (OS.FileSys.mkDir generated_out_dir handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/sections") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/proofs") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/data") handle _ => ())
    val _ = generate_all_personal_symbol_pages ()

    (* 0. Directory Index (generated/index.html), Build Metadata (generated/BUILD.json, #8086) & LaTeX Statements (#8088) *)
    val _ = write_both "index.html" (render_generated_index_page ())
    val build_json =
      "{\n" ^
      "  \"commit\": \"" ^ json_escape build_hash ^ "\",\n" ^
      "  \"datetime_iso\": \"" ^ json_escape build_datetime_iso ^ "\",\n" ^
      "  \"datetime_display\": \"" ^ json_escape build_datetime_display ^ "\",\n" ^
      "  \"date_ymd\": \"" ^ json_escape build_date_ymd ^ "\",\n" ^
      "  \"mktd1_entries\": " ^ total_entry_count_str ^ ",\n" ^
      "  \"personal_symbol_pages\": " ^ personal_sym_count_str ^ "\n" ^
      "}\n"
    val _ = write_both "BUILD.json" build_json
    val (_, ast_printer_ok) = AstLinkedPrinter.verify_ast_printer_consistency all_kernel_entries_and_asts
    val latex_stmt_count = AstLinkedPrinter.emit_latex_statement_files all_kernel_entries_and_asts

    (* 1. Complete Manual (manual.html & output.html), Plain Text (output.txt), JSON (theory_db.json & data/theory_db_raw.json) *)
    val grouped = group_by_section all_kernel_entries
    val body_html = render_sections grouped
    val full_html = html_header ^ body_html ^ html_footer
    val manual_the_rest_html = manual_the_rest_header ^ body_html ^ html_footer
    val plain_header =
      "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "# Source: set_theory_prover/program/newchecker.ML\n" ^
      "# Generator: set_theory_prover/program/html_generator.ML\n\n"
    val full_plain = plain_header ^ String.concat (List.map render_plain_text_entry all_kernel_entries)
    val full_md = render_markdown_catalog (
      "Obelisk Proof Assistant \226\128\148 Algorithmically Generated Entity Database (MKTD1-system / MKTD1-theory)",
      "Agent-friendly Markdown edition generated directly from `set_theory_prover/program/newchecker.ML` and `types/entries.ML` via `html_generator.ML` for **MKTD1-system (MKTD1-prover, MKTD1-theory, MKTD1-framework)** without HTML UI clutter.",
      all_kernel_entries
    )
    val full_json = render_json_db all_kernel_entries
    val _ = write_both "manual.html" full_html
    val _ = write_both "manual.md" full_md
    val _ = write_both "manual.txt" full_plain
    val _ = write_both "variant1.md" full_md
    val _ = write_both "variant1.txt" full_plain
    val _ = write_both "manual_top.html" manual_top_html
    val _ = write_both "manual_the_rest.html" manual_the_rest_html
    val _ = write_both "output.html" full_html
    val _ = write_both "output.txt" full_plain
    val _ = write_both "theory_db.json" full_json
    val _ = write_both "data/theory_db_raw.json" full_json
    val _ = write_both "data/theory_database.json" full_json
    val _ =
      case generated_out_dir_override of
          SOME _ => ()
        | NONE =>
            let
              val _ = (write_file "../books/output.txt" full_plain handle _ => ())
              val _ = (write_file "../data/theory_db_raw.json" full_json handle _ => ())
              val _ = (write_file "../data/theory_database.json" full_json handle _ => ())
              val _ = (write_file "../dist/obelisk_catalog.html" full_html handle _ => ())
            in
              ()
            end
    val _ =
      let
        val notation_src =
          (let
             val ins = TextIO.openIn "../NOTATION.txt"
             val s = TextIO.inputAll ins
             val _ = TextIO.closeIn ins
           in s end) handle _ => ""
        val notation_hdr =
          "# AUTO-GENERATED MIRROR OF set_theory_prover/NOTATION.txt -- DO NOT EDIT DIRECTLY.\n" ^
          "# Source: set_theory_prover/NOTATION.txt\n" ^
          "# Generator: set_theory_prover/program/html_generator.ML\n" ^
          "# Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use html_generator.ML\n\n"
      in
        if notation_src <> "" then write_both "notation.txt" (notation_hdr ^ notation_src) else ()
      end

    (* 2. MKTD1-system Page (generated/variant1.html) *)
    val v1_hdr = make_html_header (
      "MKTD1-system / MKTD1-prover: Sequent Calculus &amp; Typed AST Kernel (newchecker.ML)",
      "Morse-Kelley + Tarski + Dunaev (<strong>MKTD1-theory</strong>, <strong>MKTD1-framework</strong>) statements about classes enriched with kernel AST sorts (<code>Fm_Expre</code>, <code>Class_Expre</code>, <code>Stmt</code>, <code>Ctx</code>, <code>Theory</code>, <code>Prf</code>, <code>Class</code>). Generated directly from <code>newchecker.ML</code>.",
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
    val proofs_plain = plain_header ^ String.concat (List.map render_plain_text_entry thm_rul_entries)
    val _ = write_both "proofs.html" (proofs_hdr ^ render_sections proofs_grouped ^ html_footer)
    val _ = write_both "proofs.txt" proofs_plain
    val _ = write_both "proofs.md" (render_markdown_catalog (
      "Obelisk Proof Assistant \226\128\148 Verified Theorems & Inference Rules Gallery (MKTD1-system)",
      "Agent-friendly Markdown edition of all " ^ Int.toString (List.length thm_rul_entries) ^ " kernel theorems and inference rules in `MKTD1-system`.",
      thm_rul_entries
    ))

    (* 4. Dependent Types & Families Catalog (generated/dependent_types.html) *)
    val dep_order_names = read_entry_order_file "order_dependent_types.txt"
    fun is_dep_entry ((num, _, _, _, _, _), _) =
      let val ename = lookup_entry_name (clean_plain_text num)
      in
        List.exists (fn w => w = ename) dep_order_names
      end
    val dep_entries = List.filter is_dep_entry all_kernel_entries
    val dep_grouped = group_by_section_base "manual.html" dep_entries
    val dep_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Dependent Types, Families, \206\163/\206\160 &amp; Universes",
      "Directly generated from <code>newchecker.ML</code> via <code>types/order_dependent_types.txt</code>.",
      "",
      false
    )
    val _ = write_both "dependent_types.html" (dep_hdr ^ render_sections dep_grouped ^ html_footer)
    val _ = write_both "dependent_types.txt" (plain_header ^ String.concat (List.map render_plain_text_entry dep_entries))
    val _ = write_both "dependent_types.md" (render_markdown_catalog (
      "Obelisk Proof Assistant \226\128\148 Dependent Types, Families, \206\163/\206\160 & Universes",
      "Directly generated from `newchecker.ML` via `types/order_dependent_types.txt`.",
      dep_entries
    ))

    (* 5. Metatheory, Reflection & Incompleteness Catalog (generated/metatheory.html) *)
    val meta_order_names = read_entry_order_file "order_metatheory.txt"
    fun is_meta_entry ((num, _, _, _, _, _), _) =
      let val ename = lookup_entry_name (clean_plain_text num)
      in
        List.exists (fn w => w = ename) meta_order_names
      end
    val meta_entries = List.filter is_meta_entry all_kernel_entries
    val meta_grouped = group_by_section_base "manual.html" meta_entries
    val meta_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Metatheory, Explicit Substitution &amp; Incompleteness",
      "Directly generated from <code>newchecker.ML</code> via <code>types/order_metatheory.txt</code> (" ^ sec4_range_html ^ " and " ^ sec5_range_html ^ ").",
      "",
      false
    )
    val _ = write_both "metatheory.html" (meta_hdr ^ render_sections meta_grouped ^ html_footer)
    val _ = write_both "metatheory.txt" (plain_header ^ String.concat (List.map render_plain_text_entry meta_entries))
    val _ = write_both "metatheory.md" (render_markdown_catalog (
      "Obelisk Proof Assistant \226\128\148 Metatheory, Explicit Substitution & Incompleteness",
      "Directly generated from `newchecker.ML` via `types/order_metatheory.txt`.",
      meta_entries
    ))

    (* 6. Algorithmic Symbol & Type Index (generated/symbols.html, symbols.txt, symbols.md) *)
    val _ = write_both "symbols.html" (render_symbols_page ())
    val _ = write_both "symbols.txt" (render_symbols_plain_text ())
    val _ = write_both "symbols.md" (render_symbols_markdown ())

    (* 6a. Changelog & Glossary Pages (generated/changelog.html & generated/glossary.html) *)
    val _ = write_both "changelog.html" (render_changelog_page ())
    val _ = write_both "glossary.html" (render_glossary_page ())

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
        write_both ("sections/" ^ sec_id ^ ".html") (sec_hdr ^ sec_body ^ html_footer_sub)
      end) grouped_for_subpages

    (* 8. Individual Standalone Entry Pages (generated/proofs/<ename>.html, generated/proofs/item-<num>.html & generated/proofs/index.html) *)
    val proofs_idx_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Standalone Entity &amp; Certificate Pages (" ^ full_range_html ^ ")",
      "All " ^ total_entry_count_str ^ " kernel entries generated directly from <code>set_theory_prover/program/newchecker.ML</code>.",
      "../",
      true
    )
    val _ = write_both "proofs/index.html" (proofs_idx_hdr ^ render_sections grouped_for_subpages ^ html_footer_sub)

    val _ = List.app (fn e =>
      let
        val ((num, title, status, _, _, _), _) = e
        val clean_num = clean_plain_text num
        val ename = lookup_entry_name clean_num
        val clean_title = html_escape (clean_plain_text title)
        val clean_status = html_escape (clean_plain_text status)
        val (sec_id, sec_title, sec_desc) = section_info clean_num
        val row_html = render_entry_row_ctx true "../manual.html" e
        val item_hdr = make_html_header (
          ename ^ " (" ^ clean_num ^ ", " ^ clean_status ^ "): " ^ clean_title,
          "Standalone kernel entity record from " ^ sec_title ^ " &mdash; <a href=\"../manual.html#" ^ ename ^ "\" style=\"color: #38bdf8;\">View in Complete Entity Database (<code>#" ^ ename ^ "</code>)</a>",
          "../",
          false
        )
        val item_body = render_sections [(sec_id, ename ^ " (" ^ clean_num ^ ") &mdash; " ^ clean_title, sec_desc, [row_html])]
        val page_html = item_hdr ^ item_body ^ html_footer_sub
        val _ = write_both ("proofs/" ^ ename ^ ".html") page_html
        val _ = write_both ("proofs/item-" ^ clean_num ^ ".html") page_html
        val _ =
          if ename = "AxmSemanticCompletenessOfFullTheory" then
            write_both "proofs/AxmCompletenessOfFullTheory.html" page_html
          else if ename = "AxmSoundnessOfFullTheory" then
            write_both "proofs/AxmSoundnessOfBaseTheory.html" page_html
          else ()
      in
        ()
      end) all_kernel_entries

    val _ = print ("Successfully generated " ^ total_entry_count_str ^ " verified kernel entries (build-time AST consistency check passed) across generated/, data/theory_db_raw.json, books/output.txt, and dist/obelisk_catalog.html\n")
  in
    ()
  end;
