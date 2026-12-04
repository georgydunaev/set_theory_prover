(* ========================================================================= *)
(* set_theory_prover/program/html_common.ML                                  *)
(* Shared SML HTML, Plain-Text, JSON Escaping & File I/O Helpers             *)
(* Used across html_generator.ML (MKTD1-system / MKTD1-prover / MKTD1-theory), *)
(* symbol_pages.ML, nbg_html_generator.ML (MKTD2-system / MKTD2-prover /     *)
(* MKTD2-theory), and export_theory_db.ML.                                   *)
(*                                                                           *)
(* [WHY] De-duplicates string replacement, ANSI/HTML stripping, whitespace   *)
(* normalization, HTML/JSON escaping, and output file writers across the     *)
(* Pure SML documentation and theory database generators (Ticket #8068).     *)
(* [SEE: docs/PURE_SML_GENERATOR_ARCHITECTURE.md]                            *)
(* ========================================================================= *)

(* [WHY] Glyph names (gEsc, cEsc, ...) and HTML functions (htCode, ...) for the strings below. This file is loaded before the
   kernel libraries, so it loads them itself; libs/unicodedefs.ML is pure constants. *)
use "libs/unicodedefs.ML";
use "htmltags.ML";  (* the only place that spells HTML tags *)

(* [WHY] The list of all MKTD1 entries is named here once; every link and file name uses these. *)
val entries_stem = "mktd1_entries";
val entries_page = entries_stem ^ ".html";
val entries_header_page = entries_stem ^ "_header.html";
val entries_body_page = entries_stem ^ "_body.html";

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
          if c = cEsc then loop (skip_esc (i + 1)) acc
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

fun write_file path content =
  let
    val out = TextIO.openOut path
    val _ = TextIO.output (out, content)
    val _ = TextIO.closeOut out
  in
    ()
  end;

val generated_out_dir_override : string option =
  case OS.Process.getEnv "OBELISK_GEN_DIR" of
      SOME s => if s = "" then NONE else SOME s
    | NONE => NONE;

fun resolve_generated_out_dir default_dir =
  case generated_out_dir_override of
      SOME s => s
    | NONE => default_dir;

(* Names used in the tables below; the same values as libs/unicodedefs.ML, repeated because
   this file is loaded before the kernel. *)
val sIfDep = "if_dep";
val sTe = ("T" ^ gLatinSubscriptSmallE);
val st1 = ("t" ^ gSubscriptOne);
val st2 = ("t" ^ gSubscriptTwo);
val sCode = (gModifierSmallC ^ gModifierSmallO ^ gModifierSmallD ^ gModifierSmallE);

(* Symbol tables shared by html_generator.ML and nbg_html_generator.ML (#8097): one entry per
   symbol: (text, link, hover title, LaTeX).  Lookups take the first match, so order matters for
   the prefix-matched operators (longer patterns first). *)
val shared_word_symbols : (string * string * string * string) list = [
  ("valOf",          "symbols/valof-op.html", "Evaluation of a function/family (Constructor: HC (CpSymbol (\"ValOf\", ...)))", "\\mathsf{valOf}"),
  ("mu_A",           "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  ("Model",          "symbols/model-const.html", "Inner set model constant (Model)", "\\mathsf{Model}"),
  ("Class",          "symbols/class-type.html", "Default Type Class (universal conglomerate / constant-true predicate on classes)", "\\mathsf{Class}"),
  ("Set",            "symbols/set-pred.html", "Is a set unary predicate symbol (Constructor: HP (TpSymbol (\"set\", ...)))", "\\mathsf{Set}"),
  ("set",            "symbols/set-pred.html", "Is a set unary predicate symbol (Constructor: HP (TpSymbol (\"set\", ...)))", "\\mathsf{set}"),
  ("proper",         "symbols/proper-pred.html", "Is a proper class unary predicate symbol (Constructor: HP (TpSymbol (\"proper\", ...)))", "\\mathsf{proper}"),
  ("V",              "symbols/universal-class-const.html", "Universal class V constant (Constructor: HC (CpSymbol (\"Sets\", ...)))", "\\mathbf{V}"),
  ("Tr",             "symbols/trans-pred.html", "Transitivity unary predicate symbol (Constructor: HP (TpSymbol (\"Tr\", ...)))", "\\mathrm{Tr}"),
  ("Ord",            "symbols/ord-pred.html", "Ordinality unary predicate symbol (Constructor: HP (TpSymbol (\"Ord\", ...)))", "\\mathrm{Ord}"),
  ("On",             "symbols/on-const.html", "Class of all ordinal sets On constant (Constructor: HC (CpSymbol (\"On\", ...)))", "\\mathbf{On}"),
  ("Dom",            "symbols/dom-op.html", "Domain unary functional symbol (Constructor: HC (CpSymbol (\"Dom\", ...)))", "\\mathrm{Dom}"),
  ("IF",             "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{IF}"),
  ("THEN",           "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{THEN}"),
  ("ELSE",           "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{ELSE}"),
  ("FI",             "symbols/class-if-then-else.html", "Class conditional IF-THEN-ELSE-FI functional symbol (Constructor: EIf)", "\\mathbf{FI}"),
  ("simple_if",      "symbols/simple-if.html", "Polymorphic non-dependent conditional functional symbol (simple_if)", "\\mathsf{simple\\_if}"),
  (sIfDep,           "symbols/conditionals-if-dep.html", "Dependent conditional functional symbol (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("if_dep",         "symbols/conditionals-if-dep.html", "Dependent conditional functional symbol (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("singleton",      "symbols/singleton-pred.html", "Has exactly one element unary predicate symbol (Constructor: HPSingleton ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{singleton}"),
  ("set-valued",     "symbols/set-valued-pred.html", "Is set-valued unary predicate symbol (Constructor: HPSetValued ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{set\\text{-}valued}"),
  ("concentrated set values", "symbols/concentrated-pred.html", "Has concentrated set values unary multi-word predicate symbol (Constructor: HPConcentrated ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{concentrated\\ set\\ values}"),
  ("flat proper values", "symbols/flat-pred.html", "Has flat proper values unary multi-word predicate symbol (Constructor: HPFlat ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{flat\\ proper\\ values}"),
  ("family",         "symbols/family-pred.html", "Is a family unary predicate symbol (Constructor: HPFamily ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{family}"),
  ("Family",         "symbols/family-pred.html", "Family predicate / sort (Constructor: HPFamily ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{Family}"),
  ("class-function", "symbols/class-func-pred.html", "Is a class-function unary predicate symbol (Constructor: HPClassFunc ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{class\\text{-}function}"),
  ("injective",      "symbols/injective-pred.html", "Is injective unary predicate symbol (Constructor: HPInjective ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{injective}"),
  ("function",       "symbols/func-pred.html", "Is a set-sized function unary predicate symbol (Constructor: HPFunc ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{function}"),
  ("Func",           "symbols/func-pred.html", "Function predicate / sort (Constructor: HPFunc ..., Syntactic Type: Class.Expression -> Fm)", "\\mathsf{Func}"),
  ("semi-singleton", "symbols/semi-singleton-pred.html", "Has at most one element unary predicate symbol (Constructor: TpSymbol(\"semi-singleton\", ...), Syntactic Type: Class.Expression -> Fm)", "\\mathsf{semi\\text{-}singleton}"),
  ("sss",            "symbols/sss-pred.html", "Semi-singleton subset binary predicate symbol (Constructor: TpSymbol(\"sss\", ...), Syntactic Type: Class.Expression * Class.Expression -> Fm)", "\\mathsf{sss}"),
  ("Hereditary",     "symbols/hereditary-pred.html", "Is hereditary unary predicate symbol (Constructor: HP (TpSymbol (\"Hereditary\", ...)))", "\\mathsf{Hereditary}"),
  ("Powerful",       "symbols/powerful-pred.html", "Is powerful unary predicate symbol (Constructor: HP (TpSymbol (\"Powerful\", ...)))", "\\mathsf{Powerful}"),
  ("Pairful",        "symbols/pairful-pred.html", "Is pairful unary predicate symbol (Constructor: HP (TpSymbol (\"Pairful\", ...)))", "\\mathsf{Pairful}"),
  ("Tight",          "symbols/tight-pred.html", "Is tight unary predicate symbol (Constructor: HP (TpSymbol (\"Tight\", ...)), Entry DefTightClass)", "\\mathsf{Tight}"),
  ("mark",           "symbols/mark-op.html", "Dunaev class-list mark functional symbol (mark)", "\\mathrm{mark}"),
  ("opairK",         "symbols/ordered-pair.html", "Set-restricted Kuratowski ordered pair functional symbol opairK(a, b) = {{a,a},{a,b}} (3.52 DefKuratowskiPair, distinct from Dunaev's class pair (A, B) in 3.76)", "\\mathrm{opair}_K"),
  ("pr1",            "symbols/pr1-op.html", "First projection functional symbol of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("pr2",            "symbols/pr2-op.html", "Second projection functional symbol of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("Sigma",          "symbols/sigma-binder.html", "Dependent sum class Sigma(B) (Constructor: HC (CpSymbol (\"Sigma\", ...)), Entry DefDependentSum)", "\\Sigma"),
  ("Pi",             "symbols/pi-binder.html", "Dependent product class Pi(B) (Constructor: HC (CpSymbol (\"Pi\", ...)), Entry DefDependentProduct)", "\\Pi"),
  ("Arrow",          "symbols/arrow-op.html", "Function space Arrow(A, X) of set functions from A to X (Constructor: HC (CpSymbol (\"Arrow\", ...)), Entry DefFunctionSpace)", "\\mathrm{Arrow}"),
  ("WClosed",        "symbols/w-closed-pred.html", "Tree-closure predicate WClosed(B, X) (Constructor: HP (TpSymbol (\"WClosed\", ...)), Entry DefWClosed)", "\\mathrm{WClosed}"),
  ("WType",          "symbols/w-type-op.html", "W-type WType(B) of well-founded trees (Constructor: HC (CpSymbol (\"WType\", ...)), Entry DefWType)", "\\mathrm{W}"),
  ("NatModel",       "symbols/nat-model-pred.html", "Set-theoretic model of natural numbers unary predicate symbol (NatModel)", "\\mathsf{NatModel}"),
  ("Ind",            "symbols/ind-pred.html", "Is successor-inductive (Peano-inductive) unary predicate symbol (Constructor: HP (TpSymbol (\"Ind\", ...)))", "\\mathrm{Ind}"),
  ("Card",           "symbols/card-pred.html", "Is a cardinal unary predicate symbol (Constructor: HP (TpSymbol (\"Card\", ...)))", "\\mathrm{Card}"),
  ("universe",       "symbols/universe-pred.html", "Is a Grothendieck/Tarski universe unary predicate symbol (Constructor: HP (TpSymbol (\"universe\", ...)))", "\\mathsf{universe}"),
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

val shared_utf8_operators : (string * string * string * string) list = [
  (sCode,               "symbols/enc.html", "Goedel-Dunaev syntactic class code superscript (Constructor: HC (CpEnc ...))", "{}^{\\mathsf{code}}"),
  ((gGreekSmallMu ^ "_Variable"), "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Variable sort (mu_Variable)", "\\mu_{\\mathsf{Variable}}"),
  ((gGreekSmallMu ^ "_Nat"),      "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation for Nat sort (mu_Nat)", "\\mu_{\\mathsf{Nat}}"),
  ((gGreekSmallMu ^ "_A"),        "symbols/mu-interpretation.html", "Explicit Typed Term Interpretation / Valuation (mu_A : A.Expression -> Class.Expression)", "\\mu_A"),
  (gProportion,      "symbols/typing-colon.html", "Meta-level AST constructor typing double-colon :: (Isabelle/Pure style, distinct from object-level typing : and class membership in)", "{::}"),
  (gLongRightwardsDoubleArrowFromBar,      "symbols/func-arrow.html", "Meta-level functional AST constructor / higher-order binder arrow ==> (Isabelle/HOL4 style: genuine functional type in the metatheory, distinct from formula implication -->, MKTD2 type arrow ->, and set-function graph notation)", "{\\color{#c084fc}{\\Longrightarrow}}"),
  (gRightwardsArrowFromBar,      "symbols/expression-sort.html", "AST constructor display / surface notation projection |-> (dStr)", "\\mapsto"),
  (gRingOperator,      "symbols/func-arrow.html", "Meta-level constructor composition (o)", "\\circ"),
  ((gThereExists ^ "!"),     "symbols/exists-uniq-binder.html", "Exists and unique quantifier binder (Constructor: HP (TpBinder (ExistsUnique, ...)))", "\\exists!"),
  (gMathSansSerifItalicCapT,  "symbols/theory-tau.html", "Recursively Enumerable Base Class Theory T (Constructor: HI IpTau)", "\\mathcal{T}"),
  (gMathSansSerifItalicCapF,  "symbols/theory-fau.html", "Non-r.e. Theory F of the Intended Model (Constructor: HI IpFau)", "\\mathcal{F}"),
  (gMathSansSerifItalicCapE,  "symbols/theory-eau.html", "Unspecified Elementary Metatheory E in {I\\Sigma_1, PA, T, NBG, MK}", "\\mathcal{E}"),
  (gMathSansSerifItalicCapW,  "symbols/theory-wau.html", "Schematic Formal Theory Variable W (W : Theory)", "\\mathcal{W}"),
  (gMathScriptCapV,  "symbols/universal-class-const.html", "Universal class of all sets V (Constructor: HC (CpSymbol (\"Sets\", ...)))", "\\mathcal{V}"),
  (gMathScriptCapP,  "symbols/power-op.html", "Powerclass / Exponent unary functional symbol (Constructor: HC (CpSymbol (\"Power\", ...)))", "\\mathcal{P}"),
  (gMathBoldSmallAlpha,  "symbols/formula-metavariables.html", ("Formula variable alpha (" ^ gMathBoldSmallAlpha ^ " : Fm)"), "\\boldsymbol{\\alpha}"),
  (gMathBoldSmallBeta,  "symbols/formula-metavariables.html", ("Formula variable beta (" ^ gMathBoldSmallBeta ^ " : Fm)"), "\\boldsymbol{\\beta}"),
  (gMathBoldSmallGamma,  "symbols/formula-metavariables.html", ("Formula variable gamma (" ^ gMathBoldSmallGamma ^ " : Fm)"), "\\boldsymbol{\\gamma}"),
  (gMathBoldSmallPhi,  "symbols/formula-metavariables.html", ("Formula variable phi (" ^ gMathBoldSmallPhi ^ " : Fm)"), "\\boldsymbol{\\varphi}"),
  (gMathBoldSmallPsi,  "symbols/formula-metavariables.html", ("Formula variable psi (" ^ gMathBoldSmallPsi ^ " : Fm)"), "\\boldsymbol{\\psi}"),
  (gMathBoldSmallChi,  "symbols/formula-metavariables.html", ("Formula variable chi (" ^ gMathBoldSmallChi ^ " : Fm)"), "\\boldsymbol{\\chi}"),
  (gMathLeftWhiteSquareBracket,      "symbols/antiquotation.html", "Left antiquotation bracket (Constructor: EAnti)", "[\\![ "),
  (gMathRightWhiteSquareBracket,      "symbols/antiquotation.html", "Right antiquotation bracket (Constructor: EAnti)", " ]\\!]"),
  (gLeftWhiteCurlyBracket,      "symbols/metalevel-brackets.html", "Left variable-name bracket {| x |} (Constructor: IVariable_t)", "\\{\\!\\lvert "),
  (gRightWhiteCurlyBracket,      "symbols/metalevel-brackets.html", "Right variable-name bracket {| x |} (Constructor: IVariable_t)", "\\rvert\\!\\}"),
  (gZNotationLeftImageBracket,      "symbols/explicit-substitution.html", "Left bracket of the explicit substitution e(|t/x|) (ESubst)", "\\llparenthesis "),
  (gZNotationRightImageBracket,      "symbols/explicit-substitution.html", "Right bracket of the explicit substitution e(|t/x|) (ESubst)", "\\rrparenthesis "),
  (gSingleLeftPointingAngleQuotationMark,      "symbols/quotation.html", "Left object-language syntactic quotation bracket &lt;phi&gt; (Constructor: HQuote)", "\\langle "),
  (gSingleRightPointingAngleQuotationMark,      "symbols/quotation.html", "Right object-language syntactic quotation bracket &lt;phi&gt; (Constructor: HQuote)", "\\rangle "),
  (gMathLeftAngleBracket,      "symbols/quotation.html", "Left quotation angle bracket (LaTeX form of the quotation)", "\\langle "),
  (gMathRightAngleBracket,      "symbols/quotation.html", "Right quotation angle bracket (LaTeX form of the quotation)", "\\rangle "),
  (gRightwardsArrowWithHook,      "symbols/emb.html", "Syntactic / semantic theory embedding arrow (Emb)", "\\hookrightarrow"),
  (gMathDoubleStruckDigitOne,  "symbols/unit-type.html", "Unit / Top type in MKTD2-system (ASCII: Unit, LaTeX: 1 / top, Constructor: UUnit / TTop)", "\\mathbf{1}"),
  (gMathDoubleStruckDigitZero,  "symbols/void-type.html", "Void / Empty / Bottom type in MKTD2-system (ASCII: Void, LaTeX: 0 / bottom, Constructor: UVoid / TBottom)", "\\mathbf{0}"),
  ((gLeftwardsArrow ^ gRightwardsArrow), "symbols/iff-conn.html", "Logical bi-implication / equivalence connective on formulas (MKTD1-system: &lt;--&gt; / longleftrightarrow: leftarrow+rightarrow, Constructor: HP (TpIff ...))", "\\longleftrightarrow"),
  (gLongLeftRightArrow,      "symbols/iff-conn.html", "Logical bi-implication / equivalence connective on formulas (MKTD1-system: &lt;--&gt; / longleftrightarrow, Constructor: HP (TpIff ...))", "\\longleftrightarrow"),
  (gLeftRightDoubleArrow,      "symbols/iff-conn.html", "Logical bi-implication / equivalence connective on formulas (MKTD1-system: &lt;--&gt; / longleftrightarrow / Leftrightarrow, Constructor: HP (TpIff ...))", "\\Leftrightarrow"),
  ((gEmDash ^ gRightwardsArrow), "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow, Constructor: HP (TpImpl ...))", "\\longrightarrow"),
  (("-" ^ gRightwardsArrow),     "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow, Constructor: HP (TpImpl ...))", "\\longrightarrow"),
  (gLongRightwardsArrow,      "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow, Constructor: HP (TpImpl ...))", "\\longrightarrow"),
  (gRightwardsDoubleArrow,      "symbols/impl-conn.html", "Material implication connective on formulas (MKTD1-system: --&gt; / longrightarrow / Rightarrow, Constructor: HP (TpImpl ...))", "\\Rightarrow"),
  (gLeftwardsDoubleArrow,      "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / Leftarrow)", "\\Leftarrow"),
  (gLongLeftwardsDoubleArrow,      "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / Longleftarrow)", "\\Longleftarrow"),
  ((gEmDash ^ gLeftwardsArrowFromBar), "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / longleftarrow)", "\\longleftarrow"),
  ((gLeftwardsArrowFromBar ^ "-"),     "symbols/impl-conn.html", "Converse implication connective on formulas (MKTD1-system: &lt;-- / leftarrow-)", "\\leftarrow"),
  (gLeftRightArrow,      "symbols/type-iff.html", "Type-level equivalence / bi-arrow (MKTD2-system: &lt;-&gt; / leftrightarrow, Constructor: TIff)", "\\leftrightarrow"),
  (gRightwardsArrow,      "symbols/func-arrow.html", "Function space / type arrow (MKTD2-system: -&gt; / rightarrow, Constructor: TArrow / Pi)", "\\rightarrow"),
  (gLeftwardsArrowFromBar,      "symbols/func-arrow.html", "Leftward arrow (MKTD2-system: &lt;- / leftarrow)", "\\leftarrow"),
  (gMultiplicationSign,          "symbols/prod-type.html", "Binary Cartesian product type in MKTD2-system (ASCII: *, LaTeX: times, Constructor: UBinaryProduct / TProd)", "\\times"),
  (gLogicalAnd,      "symbols/and-conn.html", "Logical conjunction connective (Constructor: HP (TpAnd ...))", "\\land"),
  (gLogicalOr,      "symbols/or-conn.html", "Logical disjunction connective (Constructor: HP (TpOr ...))", "\\lor"),
  (gUpTack,      "symbols/bot-const.html", "Falsum / logical falsity constant (Constructor: HP TpBot)", "\\bot"),
  (gDownTack,      "symbols/top-const.html", "Verum / logical truth constant (Constructor: HP TpTop)", "\\top"),
  (gForAll,      "symbols/forall-binder.html", "Universal quantifier binder (Constructor: HP (TpFora ...))", "\\forall"),
  (gThereExists,      "symbols/exists-binder.html", "Existential quantifier binder (Constructor: HP (TpExis ...))", "\\exists"),
  (gElementOf,      "symbols/in-pred.html", "Class membership binary predicate symbol (Constructor: HP (TpIn ...))", "\\in"),
  (gNotAnElementOf,      "symbols/notin-pred.html", "Negated class membership binary predicate symbol", "\\notin"),
  (gSubsetOfOrEqualTo,      "symbols/sub-pred.html", "Subclass inclusion binary predicate symbol (Constructor: HP (TpSymbol (\"Sub\", ...)))", "\\subseteq"),
  (gEmptySet,      "symbols/emptyset-const.html", "Empty set / empty class constant (Constructor: HC (CpSymbol (\"EmptySet\", ...)))", "\\emptyset"),
  (gNAryUnion,      "symbols/bigunion-op.html", "Unary union functional symbol (Constructor: HC (CpSymbol (\"Union\", ...)))", "\\bigcup"),
  (gNAryIntersection,      "symbols/biginter-op.html", "Unary intersection functional symbol (Constructor: HC (CpSymbol (\"Inter\", ...)))", "\\bigcap"),
  (gUnion,      "symbols/binunion-op.html", "Binary union functional symbol (Constructor: HC (CpSymbol (\"BinUnion\", ...)))", "\\cup"),
  (gIntersection,      "symbols/bininter-op.html", "Binary intersection functional symbol (Constructor: HC (CpSymbol (\"BinInter\", ...)))", "\\cap"),
  (gRightTack,      "symbols/turnstile-derivability.html", "Formal derivability turnstile predicate symbol (Constructor: HP (TpHolds (ApStmt ...)))", "\\vdash"),
  ((gBoxDrawingsLightHorizontal ^ gBoxDrawingsLightHorizontal ^ gBoxDrawingsLightHorizontal), "symbols/turnstile-derivability.html", "Gentzen horizontal inference bar separating rule premises (above) from conclusion (below)", "\\dfrac"),
  (* [WHY] must be the glyph of sLessEq in libs/notation.ML (not loaded yet here), otherwise the
     LaTeX export passes the raw character through and pdflatex fails (#8123). *)
  (gPrecedesOrEqualTo,      "symbols/card-leq-pred.html", "Less than or equal in cardinality predicate symbol (Constructor: HP (TpSymbol (\"LessEq\", ...)))", "\\preccurlyeq"),
  (gPrecedes,      "symbols/card-lt-pred.html", "Strictly less in cardinality predicate symbol (Constructor: HP (TpSymbol (\"Less\", ...)))", "\\prec"),
  (gIdenticalTo,      "symbols/definitional-eq.html", "Definitional / syntactic identity symbol", "\\equiv"),
  (gGreekCapGamma,          "symbols/formula-metavariables.html", ("Context variable Gamma (" ^ gGreekCapGamma ^ " : Ctx)"), "\\Gamma"),
  (gGreekCapSigma,          "symbols/sigma-binder.html", "Dependent sum binder / type constructor (Sigma)", "\\Sigma"),
  (gGreekCapPi,          "symbols/pi-binder.html", "Dependent product binder / type constructor (Pi)", "\\Pi"),
  (gGreekSmallLamda,          "symbols/lambda-binder.html", "Lambda abstraction binder (Constructor: CpLam)", "\\lambda"),
  (gGreekSmallIota,          "symbols/iota-binder.html", "Definite description binder (Constructor: HC (CpBinder (Description, ...)))", "\\iota"),
  (gGreekSmallEpsilon,          "symbols/eps-binder.html", "Hilbert epsilon choice binder (Constructor: HC (CpEps ...))", "\\varepsilon"),
  (gGreekSmallKappa,          "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\kappa"),
  (gGreekSmallOmega,          "symbols/omega-const.html", "Smallest successor-inductive ordinal and subseteq-minimal successor-inductive class (Constructor: HC (CpSymbol (\"Omega\", ...)))", "\\omega"),
  (gNotSign,          "symbols/neg-conn.html", "Logical negation connective (Constructor: HP (TpNeg ...))", "\\neg"),
  ("[]",                "symbols/empty-list-const.html", "Empty hypothesis context []", "[\\,]"),
  ("{",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\{"),
  ("}",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\}"),
  ("|",                 "symbols/class-comprehension.html", "Class comprehension binder { x | phi } (Constructor: HC (CpKappa ...))", "\\mid"),
  ("(",                 "symbols/parentheses.html", "Left grouping / binder domain / ordered pair / application parenthesis", "("),
  (")",                 "symbols/parentheses.html", "Right grouping / binder domain / ordered pair / application parenthesis", ")"),
  (":",                 "symbols/typing-colon.html", "Typing colon: typed variable (x : A) in a binder, or judgement (e : S); not a symbol of the theory", ":"),
  ("@",                 "symbols/stored-type-brackets.html", "Printer annotation: [x @ S] shows the sort S of the written symbol x (not the typing colon)", "@"),
  (",",                 "symbols/comma-delim.html", "Tuple, sequent context, and binder body separator comma (,)", ","),
  (".",                 "symbols/dot-delim.html", "Lambda binder body and sort projection separator (.)", "."),
  ("!",                 "symbols/uniq-binder.html", "At-most-one / uniqueness quantifier binder (Constructor: HP (TpBinder (AtMostOne, ...)))", "!"),
  ("/",                 "symbols/subst-slash.html", "Capture-avoiding substitution slash ([t/x])", "/"),
  ("0",                 "symbols/numeral-0.html", "von Neumann natural number 0 = empty set", "0"),
  ("1",                 "symbols/numeral-1.html", "von Neumann natural number 1 = {0}", "1"),
  ("2",                 "symbols/numeral-2.html", "von Neumann natural number 2 = {0,1}", "2"),
  ("3",                 "symbols/numeral-3.html", "von Neumann natural number 3 = {0,1,2}", "3"),
  (gNotEqualTo,      "symbols/neq-pred.html", "Extensional inequality binary predicate symbol", "\\neq"),
  ("=",                 "symbols/eq-pred.html", "Extensional equality binary predicate symbol (Constructor: HP (TpSymbol (\"Eq\", ...)))", "=")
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

(* Contextual mixfix scanner for { ... | ... } (CpKappa), {a, b} (CpSymbol UPair), {a} (CpSymbol Singleton) *)
datatype brace_kind = BraceComprehension | BraceUPair | BraceSingleton;

fun scan_brace_kind s j len depth has_bar has_comma =
  if j >= len then
    if has_bar then BraceComprehension
    else if has_comma then BraceUPair
    else BraceSingleton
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
          scan_brace_kind s (skip_tag (j + 1)) len depth has_bar has_comma
        end
      else if c = cEsc then
        let
          fun skip_ansi k =
            if k >= len then len
            else if String.sub(s, k) = #"m" then k + 1
            else skip_ansi (k + 1)
        in
          scan_brace_kind s (skip_ansi (j + 1)) len depth has_bar has_comma
        end
      else if c = #"{" then
        scan_brace_kind s (j + 1) len (depth + 1) has_bar has_comma
      else if c = #"}" then
        if depth = 0 then
          if has_bar then BraceComprehension
          else if has_comma then BraceUPair
          else BraceSingleton
        else
          scan_brace_kind s (j + 1) len (depth - 1) has_bar has_comma
      else if c = #"|" andalso depth = 0 then
        scan_brace_kind s (j + 1) len depth true has_comma
      else if c = #"," andalso depth = 0 then
        scan_brace_kind s (j + 1) len depth has_bar true
      else
        scan_brace_kind s (j + 1) len depth has_bar has_comma
    end;

fun brace_kind_meta BraceComprehension =
      ("symbols/class-comprehension.html",
       ("Class comprehension { x | " ^ gGreekKaiSymbol ^ " } (AST constructor: CpKappa, binder)"),
       "\\{", " \\mid ", "\\}")
  | brace_kind_meta BraceUPair =
      ("symbols/upair-op.html",
       "Unordered pair {a, b} (AST constructor: CpSymbol UPair, functional symbol)",
       "\\{", " \\mid ", "\\}")
  | brace_kind_meta BraceSingleton =
      ("symbols/singleton-op.html",
       "Singleton set {a} (AST constructor: CpSymbol Singleton, functional symbol)",
       "\\{", " \\mid ", "\\}");

(* Deterministic Git Commit Hash & Commit Timestamp Helpers (#8082, #8086) *)
fun read_first_line_trimmed path =
  let
    val ins = TextIO.openIn path
    val ln = (case TextIO.inputLine ins of SOME s => trim_spaces s | NONE => "")
    val _ = TextIO.closeIn ins
  in
    ln
  end handle _ => "";

fun read_last_line_trimmed path =
  let
    val ins = TextIO.openIn path
    fun loop last =
      case TextIO.inputLine ins of
          NONE => (TextIO.closeIn ins; last)
        | SOME s =>
            let val t = trim_spaces s
            in loop (if t = "" then last else t) end
  in
    loop ""
  end handle _ => "";

fun get_git_build_hash () : string =
  let
    val h1 = read_first_line_trimmed "../.git/refs/heads/main"
    val raw_head =
      if String.size h1 >= 7 then h1
      else
        let val h2 = read_first_line_trimmed ".git/refs/heads/main"
        in
          if String.size h2 >= 7 then h2
          else
            let val head_ref = read_first_line_trimmed "../.git/HEAD"
            in
              if String.isPrefix "ref:" head_ref then
                read_first_line_trimmed ("../.git/" ^ trim_spaces (String.extract (head_ref, 4, NONE)))
              else head_ref
            end
        end
  in
    if String.size raw_head >= 7 then String.substring (raw_head, 0, 7)
    else "HEAD"
  end;

fun get_git_commit_time_utc () : Date.date =
  let
    val l1 = read_last_line_trimmed "../.git/logs/HEAD"
    val log_line = if l1 <> "" then l1 else read_last_line_trimmed ".git/logs/HEAD"
    (* Format of .git/logs/HEAD before tab: `<old> <new> <name> <email> <epoch_sec> <tz>\t<msg>` *)
    val before_tab =
      case String.fields (fn c => c = #"\t") log_line of
          h :: _ => h
        | [] => ""
    val toks = List.rev (String.tokens Char.isSpace before_tab)
    val opt_epoch =
      case toks of
          _ :: sec_str :: _ => LargeInt.fromString sec_str
        | _ => NONE
    val t =
      case opt_epoch of
          SOME sec => (Time.fromSeconds sec handle _ => Time.now ())
        | NONE => Time.now ()
  in
    Date.fromTimeUniv t
  end;

fun get_git_build_info () : string * string * string * string =
  let
    val short_hash = get_git_build_hash ()
    val d_utc = get_git_commit_time_utc ()
    val iso_str = Date.fmt "%Y-%m-%dT%H:%M:%SZ" d_utc
    val disp_str = Date.fmt "%Y-%m-%d %H:%M:%S UTC" d_utc
    val ymd_str = Date.fmt "%Y-%m-%d" d_utc
  in
    (short_hash, iso_str, disp_str, ymd_str)
  end;

(* [WHY] #8086: the build commit and date live only in generated/BUILD.json.  Writing them into
   every page made each regeneration rewrite ~460 otherwise unchanged pages (repository
   churn).  The stamp links to BUILD.json; a small script replaces the link text with the
   commit and date when the page is served over HTTP.  The page bytes stay build-independent.
   [rel_root] is the path from the page to generated/ ("" or "../"). *)
fun build_stamp_html (rel_root : string) : string =
  "Build: " ^ htAA [htAttr "href" (rel_root ^ "BUILD.json"), htFlag "data-build-json"] "BUILD.json" ^ htScript ("(function(){var a=document.querySelector('a[data-build-json]');if(!a||!window.fetch)return;fetch(a.getAttribute('href')).then(function(r){return r.json();}).then(function(b){if(b&&b.commit){a.textContent=b.commit+' \\u2022 '+b.datetime_display;}}).catch(function(){});})();");

(* [WHY] operator 2026-12-03: pages are very long, so nothing goes at the end of a page.  The
   provenance line (generator, sources, build, changelog, notation registry, glossary) is shown
   at the top of every generated page; this is the one place that spells it.  Its look is the
   CSS class "page-provenance" of each generator's stylesheet.
   [generator] is the generator path, [sources_html] the already formatted source list. *)
fun page_provenance_html {generator : string, sources_html : string, rel_root : string} : string =
  htDivA [htAttr "class" "page-provenance"]
    ("Generated by " ^ htCode generator ^ " from " ^ sources_html ^ ". " ^ htBr ^
     build_stamp_html rel_root ^
     " &bull; " ^ htAA [htAttr "href" (rel_root ^ "changelog.html")] "Changelog" ^
     " &bull; " ^ htAA [htAttr "href" (rel_root ^ "symbols.html")] "Notation Registry" ^
     " &bull; " ^ htAA [htAttr "href" (rel_root ^ "glossary.html")] "Glossary");

structure HtmlCommon =
struct
  datatype brace_kind = datatype brace_kind
  val str_replace = str_replace
  val strip_ansi = strip_ansi
  val strip_html_tags = strip_html_tags
  val trim_spaces = trim_spaces
  val clean_plain_text = clean_plain_text
  val html_escape = html_escape
  val json_escape = json_escape
  val write_file = write_file
  val generated_out_dir_override = generated_out_dir_override
  val resolve_generated_out_dir = resolve_generated_out_dir
  val match_prefix_list = match_prefix_list
  val scan_brace_kind = scan_brace_kind
  val brace_kind_meta = brace_kind_meta
  val get_git_build_hash = get_git_build_hash
  val build_stamp_html = build_stamp_html
  val page_provenance_html = page_provenance_html
  val get_git_commit_time_utc = get_git_commit_time_utc
  val get_git_build_info = get_git_build_info
end;
