(**
  set_theory_prover/program/nbg_html_generator.ML
  Direct SML HTML, Unicode & JSON Generator for Obelisk MKTD2-system:
  MKTD2-framework Formulas-as-Types Library (`verified_theorems.ML`).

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
use "html_common.ML";

val sIfDep = "if_dep";
val sTe = "T\226\130\145";
val st1 = "t\226\130\129";
val st2 = "t\226\130\130";

val word_symbols : (string * string * string * string) list = [
  ("valOf",          "symbols/valof-op.html", "Evaluation of a function/family (valOf, AST constructor: CpValOf)", "\\mathsf{valOf}"),
  ("ValOf",          "symbols/valof-op.html", "Evaluation of a function/family (ValOf, AST constructor: CpValOf)", "\\mathsf{ValOf}"),
  ("Image",          "symbols/image-op.html", "Relational image f[A] (Image, AST constructor: CpImage)", "\\mathsf{Image}"),
  ("mu_A",           "symbols/mu-interpretation.html", "Explicit Term Interpretation / Valuation map (mu_A from Expression to Class)", "\\mu_A"),
  ("Enc",            "symbols/enc.html", "Syntactic Encoding operator (Enc from Expression to Class, AST constructor: CpEnc)", "\\mathsf{Enc}"),
  ("Dec",            "symbols/dec.html", "Syntactic Decoding operator (Dec from Class to Expression)", "\\mathsf{Dec}"),
  ("Emb",            "symbols/emb.html", "Canonical Embedding operator (Emb from Class to Expression)", "\\mathsf{Emb}"),
  ("eval",           "symbols/eval.html", "Semantic Evaluation / Reflection Unquoting operator (eval)", "\\mathsf{eval}"),
  ("Fm.FFI",         "symbols/ffi-pred.html", "Formula Free-For-In ternary predicate symbol (Fm.FFI, AST constructor: TpFFI)", "\\mathrm{Fm.FFI}"),
  ("ClassTerm.FFI",  "symbols/ffi-pred.html", "Class-Term Free-For-In ternary predicate symbol (ClassTerm.FFI, AST constructor: TpFFI)", "\\mathrm{ClassTerm.FFI}"),
  ("FFI",            "symbols/ffi-pred.html", "Syntactic Hygiene: Free-For-In (Fm.FFI, AST constructor: TpFFI)", "\\mathsf{FFI}"),
  ("Fm.FV",          "symbols/fv-op.html", "Formula Free Variables functional symbol (Fm.FV, AST constructor: CpFV)", "\\mathrm{Fm.FV}"),
  ("Ctx.FV",         "symbols/fv-op.html", "Context Free Variables functional symbol (Ctx.FV, AST constructor: CpCtxFV)", "\\mathrm{Ctx.FV}"),
  ("ClassTerm.FV",   "symbols/fv-op.html", "Class-Term Free Variables functional symbol (ClassTerm.FV, AST constructor: CpFV)", "\\mathrm{ClassTerm.FV}"),
  ("FV",             "symbols/fv-op.html", "Syntactic Hygiene: Free Variables (Fm.FV, Ctx.FV, ClassTerm.FV, AST constructor: CpFV)", "\\mathsf{FV}"),
  ("Fm.IFV",         "symbols/ifv-pred.html", "Formula Is-Free-Variable binary predicate symbol (Fm.IFV, AST constructor: TpIFV)", "\\mathrm{Fm.IFV}"),
  ("Ctx.IFV",        "symbols/ifv-pred.html", "Context Is-Free-Variable binary predicate symbol (Ctx.IFV, AST constructor: TpCtxIFV)", "\\mathrm{Ctx.IFV}"),
  ("ClassTerm.IFV",  "symbols/ifv-pred.html", "Class-Term Is-Free-Variable binary predicate symbol (ClassTerm.IFV, AST constructor: TpIFV)", "\\mathrm{ClassTerm.IFV}"),
  ("IFV",            "symbols/ifv-pred.html", "Syntactic Hygiene: Is-Free-Variable binary predicate (Fm.IFV, Ctx.IFV, AST constructor: TpIFV)", "\\mathsf{IFV}"),
  ("ClassTerm",      "symbols/expression-sort.html", "Syntactic Class Term sort (Class.Expression / ClassTerm)", "\\mathsf{ClassTerm}"),
  ("NFV",            "symbols/hygiene-ffi-fv.html", "Syntactic Hygiene: Not-Free-Variable (NFV) freshness predicate", "\\mathsf{NFV}"),
  ("Fresh",          "symbols/hygiene-ffi-fv.html", "Syntactic Hygiene: Fresh variable side condition", "\\mathsf{Fresh}"),
  ("Model",          "symbols/omega-const.html", "Models of natural numbers (0, 1, 2, 3)", "\\mathsf{Model}"),
  ("Class",          "symbols/class-type.html", "Default Domain Type Class (constant-true conglomerate predicate on classes)", "\\mathsf{Class}"),
  ("Set",            "symbols/set-pred.html", "Sethood predicate Set(x) (AST constructor: TpSet)", "\\mathsf{Set}"),
  ("IsSet",          "symbols/set-pred.html", "Sethood predicate IsSet(x) (AST constructor: TpSet)", "\\mathsf{IsSet}"),
  ("set",            "symbols/set-pred.html", "Sethood predicate set(x) (AST constructor: TpSet)", "\\mathsf{set}"),
  ("proper",         "symbols/proper-pred.html", "Proper class predicate proper (AST constructor: TpProper)", "\\mathsf{proper}"),
  ("IsProper",       "symbols/proper-pred.html", "Proper class predicate IsProper (AST constructor: TpProper)", "\\mathsf{IsProper}"),
  ("V",              "symbols/universal-class-const.html", "Universal class V (AST constructor: CpSets)", "\\mathbf{V}"),
  ("UnivV",          "symbols/universal-class-const.html", "Universal class V (AST constructor: CpSets)", "\\mathbf{V}"),
  ("EmptySet",       "symbols/emptyset-const.html", "Empty set / class (AST constructor: CpEmptySet)", "\\emptyset"),
  ("UPair",          "symbols/upair-op.html", "Unordered pair {x, y} (AST constructor: CpUPair)", "\\mathsf{UPair}"),
  ("Singleton",      "symbols/singleton-op.html", "Singleton class {x} (AST constructor: CpSingleton)", "\\mathsf{Singleton}"),
  ("Subset",         "symbols/sub-pred.html", "Subclass relation (AST constructor: TpSub)", "\\subseteq"),
  ("BinUnion",       "symbols/binunion-op.html", "Binary union of classes (AST constructor: CpBinUnion)", "\\cup"),
  ("BinInter",       "symbols/bininter-op.html", "Binary intersection of classes (AST constructor: CpBinInter)", "\\cap"),
  ("UnaryUnion",     "symbols/bigunion-op.html", "Unary union of a class (AST constructor: CpUnion)", "\\bigcup"),
  ("UnaryInter",     "symbols/biginter-op.html", "Unary intersection of a class (AST constructor: CpInter)", "\\bigcap"),
  ("DunaevPair",     "symbols/opair-op.html", "Dunaev ordered pair / class-list cons (AST constructor: CpOPair)", "\\mathsf{DunaevPair}"),
  ("DunaevPr1",      "symbols/pr1-op.html", "First projection of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("DunaevPr2",      "symbols/pr2-op.html", "Second projection of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("Omega",          "symbols/omega-const.html", "Smallest successor-inductive ordinal (omega, AST constructor: CpOmega)", "\\omega"),
  ("Tr",             "symbols/trans-pred.html", "Transitivity predicate (Tr, AST constructor: TpTrans)", "\\mathrm{Tr}"),
  ("Ord",            "symbols/ord-pred.html", "Ordinality predicate (Ord, AST constructor: TpOrd)", "\\mathrm{Ord}"),
  ("On",             "symbols/on-const.html", "Class of all ordinal sets (On, AST constructor: CpOn)", "\\mathbf{On}"),
  ("Dom",            "symbols/dom-op.html", "Domain of a class (Dom, AST constructor: CpDom)", "\\mathrm{Dom}"),
  ("IF",             "symbols/class-if-then-else.html", "Conditional class IF-THEN-ELSE-FI (AST constructor: CpIf)", "\\mathbf{IF}"),
  ("THEN",           "symbols/class-if-then-else.html", "Conditional class IF-THEN-ELSE-FI (AST constructor: CpIf)", "\\mathbf{THEN}"),
  ("ELSE",           "symbols/class-if-then-else.html", "Conditional class IF-THEN-ELSE-FI (AST constructor: CpIf)", "\\mathbf{ELSE}"),
  ("FI",             "symbols/class-if-then-else.html", "Conditional class IF-THEN-ELSE-FI (AST constructor: CpIf)", "\\mathbf{FI}"),
  ("simple_if",      "symbols/simple-if.html", "Polymorphic non-dependent conditional branching (simple_if, AST constructor: EIf)", "\\mathsf{simple\\_if}"),
  ("if_dep",         "symbols/conditionals-if-dep.html", "Dependent conditional branching (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  (sIfDep,           "symbols/conditionals-if-dep.html", "Dependent conditional branching (" ^ sIfDep ^ ")", "\\mathsf{if}_{\\mathsf{dep}}"),
  ("singleton",      "symbols/singleton-pred.html", "Singleton class predicate symbol (AST constructor: TpSingleton, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{singleton}"),
  ("set-valued",     "symbols/set-valued-pred.html", "Set-valued relation predicate symbol (AST constructor: TpSetValued, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{set\\text{-}valued}"),
  ("concentrated set values", "symbols/concentrated-pred.html", "Has concentrated set values multi-word predicate symbol (AST constructor: TpConcentrated, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{concentrated\\ set\\ values}"),
  ("flat proper values", "symbols/flat-pred.html", "Has flat proper values multi-word predicate symbol (AST constructor: TpFlat, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{flat\\ proper\\ values}"),
  ("family",         "symbols/family-pred.html", "Family predicate symbol (AST constructor: TpFamily, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{family}"),
  ("Family",         "symbols/family-pred.html", "Family sort / predicate symbol (AST constructor: TpFamily)", "\\mathsf{Family}"),
  ("class-function", "symbols/class-func-pred.html", "Class-function predicate symbol (AST constructor: TpClassFunc, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{class\\text{-}function}"),
  ("injective",      "symbols/injective-pred.html", "Injective class-function predicate symbol (AST constructor: TpInjective, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{injective}"),
  ("function",       "symbols/func-pred.html", "Set-sized function predicate symbol (AST constructor: TpFunc, Syntactic Type: Class.Expression -> Fm)", "\\mathsf{function}"),
  ("Func",           "symbols/func-pred.html", "Set-sized function sort (AST constructor: TpFunc)", "\\mathsf{Func}"),
  ("semi-singleton", "symbols/semi-singleton-pred.html", "Semi-singleton class predicate symbol (Syntactic Type: Class.Expression -> Fm)", "\\mathsf{semi\\text{-}singleton}"),
  ("sss",            "symbols/sss-pred.html", "Semi-singleton subclass binary predicate symbol (Syntactic Type: Class.Expression * Class.Expression -> Fm)", "\\mathsf{sss}"),
  ("Hereditary",     "symbols/hereditary-pred.html", "Hereditary class predicate symbol (AST constructor: TpHereditary)", "\\mathsf{Hereditary}"),
  ("Powerful",       "symbols/powerful-pred.html", "Powerful class predicate symbol (AST constructor: TpPowerful)", "\\mathsf{Powerful}"),
  ("Pairful",        "symbols/pairful-pred.html", "Pairful class predicate symbol (AST constructor: TpPairful)", "\\mathsf{Pairful}"),
  ("Tight",          "symbols/tight-pred.html", "Tight class predicate symbol (AST constructor: TpTight)", "\\mathsf{Tight}"),
  ("mark",           "symbols/mark-op.html", "Dunaev class-list mark functional symbol (mark)", "\\mathrm{mark}"),
  ("opairK",         "symbols/ordered-pair.html", "Set-restricted Kuratowski ordered pair functional symbol opairK(a, b) = {{a,a},{a,b}} (3.52 DefKuratowskiPair)", "\\mathrm{opair}_K"),
  ("pr1",            "symbols/pr1-op.html", "First projection of Dunaev pair (pr1)", "\\mathrm{pr}_1"),
  ("pr2",            "symbols/pr2-op.html", "Second projection of Dunaev pair (pr2)", "\\mathrm{pr}_2"),
  ("fst",            "symbols/fst-op.html", "First projection of Sigma pair (fst)", "\\mathsf{fst}"),
  ("snd",            "symbols/snd-op.html", "Second projection of Sigma pair (snd)", "\\mathsf{snd}"),
  ("refl",           "symbols/eq-pred.html", "Reflexivity witness of identity type (refl)", "\\mathsf{refl}"),
  ("choice",         "symbols/eps-binder.html", "Global choice operator (choice, AST constructor: CpEps)", "\\mathsf{choice}"),
  ("SuccOrd",        "symbols/binunion-op.html", "Ordinal successor x U {x} (SuccOrd)", "\\mathsf{SuccOrd}"),
  ("succ",           "symbols/omega-const.html", "Peano successor operator (succ)", "\\mathsf{succ}"),
  ("nat_rec",        "symbols/omega-const.html", "Peano natural number recursor (nat_rec)", "\\mathsf{nat\\_rec}"),
  ("CardOf",         "symbols/card-op.html", "Cardinality assignment operator (CardOf, AST constructor: CpCard)", "\\mathsf{CardOf}"),
  ("ValOf",          "symbols/valof-op.html", "Function evaluation operator Val(F, X) (ValOf, AST constructor: CpValOf)", "\\mathrm{Val}"),
  ("SymDiff",        "symbols/binunion-op.html", "Symmetric difference operator A \\triangle B (SymDiff)", "\\mathrm{SymDiff}"),
  ("CoprodTag0",     "symbols/numeral-0.html", "Canonical left coproduct tag constant 0 (CoprodTag0)", "\\mathsf{CoprodTag0}"),
  ("CoprodTag1",     "symbols/numeral-1.html", "Canonical right coproduct tag constant 1 (CoprodTag1)", "\\mathsf{CoprodTag1}"),
  ("TrueVal",        "symbols/top-const.html", "Subobject classifier truth value constant (TrueVal)", "\\mathsf{TrueVal}"),
  ("IdMor",          "symbols/func-pred.html", "Identity morphism operator id_A (IdMor)", "\\mathrm{IdMor}"),
  ("CompMorOp",      "symbols/func-pred.html", "Morphism composition operator g \\circ f (CompMorOp)", "\\mathrm{CompMorOp}"),
  ("ExpEval",        "symbols/valof-op.html", "Exponential evaluation operator ev(f, x) (ExpEval)", "\\mathrm{ExpEval}"),
  ("CurryOp",        "symbols/lambda-binder.html", "Exponential transpose / currying operator (CurryOp)", "\\mathrm{CurryOp}"),
  ("UncurryOp",      "symbols/valof-op.html", "Exponential uncurrying / evaluation transpose operator (UncurryOp)", "\\mathrm{UncurryOp}"),
  ("MonadT",         "symbols/func-pred.html", "Monad endofunctor operator T(X) (MonadT)", "\\mathrm{MonadT}"),
  ("MonadEta",       "symbols/func-pred.html", "Monad unit natural transformation operator \\eta(X) (MonadEta)", "\\mathrm{MonadEta}"),
  ("MonadMu",        "symbols/func-pred.html", "Monad multiplication natural transformation operator \\mu(X) (MonadMu)", "\\mathrm{MonadMu}"),
  ("YonedaMap",      "symbols/func-pred.html", "Yoneda embedding / representation operator \\mathcal{Y}(u) (YonedaMap)", "\\mathrm{YonedaMap}"),
  ("BraidMor",       "symbols/func-pred.html", "Symmetric monoidal braiding morphism operator \\beta_{A,B} (BraidMor)", "\\mathrm{BraidMor}"),
  ("AssocMorL",      "symbols/func-pred.html", "Monoidal associator left-path operator (AssocMorL)", "\\mathrm{AssocMorL}"),
  ("AssocMorR",      "symbols/func-pred.html", "Monoidal associator right-path operator (AssocMorR)", "\\mathrm{AssocMorR}"),
  ("DayFactor",      "symbols/func-pred.html", "Day convolution universal coend factorization operator (DayFactor)", "\\mathrm{DayFactor}"),
  ("EndFactor",      "symbols/func-pred.html", "Categorical end universal wedge factorization operator (EndFactor)", "\\mathrm{EndFactor}"),
  ("CoendFactor",    "symbols/func-pred.html", "Categorical coend universal cowedge factorization operator (CoendFactor)", "\\mathrm{CoendFactor}"),
  ("FubiniAB",       "symbols/func-pred.html", "Fubini iterated end forward interchange operator (FubiniAB)", "\\mathrm{FubiniAB}"),
  ("FubiniBA",       "symbols/func-pred.html", "Fubini iterated end inverse interchange operator (FubiniBA)", "\\mathrm{FubiniBA}"),
  ("WeightedRep",    "symbols/func-pred.html", "Weighted limit enriched end representation operator (WeightedRep)", "\\mathrm{WeightedRep}"),
  ("WeightedInv",    "symbols/func-pred.html", "Weighted limit enriched end inverse representation operator (WeightedInv)", "\\mathrm{WeightedInv}"),
  ("TwoCellHV",      "symbols/func-pred.html", "Bicategory 2-cell horizontal-then-vertical composite operator (TwoCellHV)", "\\mathrm{TwoCellHV}"),
  ("TwoCellVH",      "symbols/func-pred.html", "Bicategory 2-cell vertical-then-horizontal composite operator (TwoCellVH)", "\\mathrm{TwoCellVH}"),
  ("TwoCellVComp",   "symbols/func-pred.html", "Bicategory 2-cell vertical composition operator (TwoCellVComp)", "\\mathrm{TwoCellVComp}"),
  ("TwoCellHComp",   "symbols/func-pred.html", "Bicategory 2-cell horizontal composition operator (TwoCellHComp)", "\\mathrm{TwoCellHComp}"),
  ("ZigZagCompL",    "symbols/func-pred.html", "Internal adjunction left zig-zag triangle composite operator (ZigZagCompL)", "\\mathrm{ZigZagCompL}"),
  ("ZigZagCompR",    "symbols/func-pred.html", "Internal adjunction right zig-zag triangle composite operator (ZigZagCompR)", "\\mathrm{ZigZagCompR}"),
  ("PasteEval1",     "symbols/func-pred.html", "Benabou bicategory pasting diagram primary evaluation operator (PasteEval1)", "\\mathrm{PasteEval1}"),
  ("PasteEval2",     "symbols/func-pred.html", "Benabou bicategory pasting diagram secondary evaluation operator (PasteEval2)", "\\mathrm{PasteEval2}"),
  ("PasteCanon",     "symbols/func-pred.html", "Benabou bicategory pasting diagram canonical strictification operator (PasteCanon)", "\\mathrm{PasteCanon}"),
  ("Restrict",       "symbols/restrict-op.html", "Domain restriction binary functional symbol Restrict(F, A) (Restrict)", "\\mathrm{Restrict}"),
  ("TransfiniteApprox", "symbols/transfinite-approx-pred.html", "Transfinite recursion approximation predicate symbol TransfiniteApprox(G, g)", "\\mathrm{TransfiniteApprox}"),
  ("TransfiniteRec", "symbols/transfinite-rec-op.html", "Canonical transfinite recursion class-function graph operator TransfiniteRec(G)", "\\mathrm{TransfiniteRec}"),
  ("VonNeumannStepG", "symbols/von-neumann-step-g-op.html", "Von Neumann cumulative hierarchy transfinite step generator VonNeumannStepG(f)", "\\mathrm{VonNeumannStepG}"),
  ("SubstVar",       "symbols/subst-var-op.html", "Reduced 3-argument object-level variable substitution operator SubstVar(t, x, v)", "\\mathrm{SubstVar}"),
  ("PiModel",        "symbols/pi-binder.html", "Set-theoretic dependent product section model PiModel(B)", "\\mathrm{PiModel}"),
  ("H",              "symbols/variables.html", "Bound class variable H (class-function / relation)", "H"),
  ("Ind",            "symbols/ind-pred.html", "Successor-inductive class predicate (Ind, AST constructor: TpInd)", "\\mathrm{Ind}"),
  ("Card",           "symbols/card-pred.html", "Cardinal predicate (Card, AST constructor: TpCard)", "\\mathrm{Card}"),
  ("universe",       "symbols/universe-pred.html", "Grothendieck/Tarski universe predicate (AST constructor: TpUniverse)", "\\mathsf{universe}"),
  ("Universe",       "symbols/universe-pred.html", "Grothendieck/Tarski universe predicate (AST constructor: TpUniverse)", "\\mathsf{Universe}"),
  ("Prop",           "symbols/prop-bool.html", "Propositions-as-Types sort (Prop)", "\\mathsf{Prop}"),
  ("Bool",           "symbols/prop-bool.html", "Two-Point Boolean Type (Bool)", "\\mathsf{Bool}"),
  ("true",           "symbols/bool-true.html", "Boolean truth value (true : Bool)", "\\mathsf{true}"),
  ("false",          "symbols/bool-false.html", "Boolean falsity value (false : Bool)", "\\mathsf{false}"),
  ("Unit",           "symbols/unit-type.html", "MKTD2-theory Unit Type (Unit, Unicode: \240\157\159\153)", "\\mathbf{1}"),
  ("Void",           "symbols/void-type.html", "MKTD2-theory Empty / Void Type (Void, Unicode: \240\157\159\152)", "\\mathbf{0}"),
  ("True",           "symbols/top-const.html", "Logical Truth (True, AST constructor: TpTop)", "\\top"),
  ("False",          "symbols/bot-const.html", "Logical Falsity (False, AST constructor: TpBot)", "\\bot"),
  ("Nat",            "symbols/omega-const.html", "Natural numbers sort (Nat / omega)", "\\mathsf{Nat}"),
  ("Type",           "symbols/type-sort.html", "Kind of Types / Conglomerates (predicates on classes)", "\\mathsf{Type}"),
  ("Fm",             "symbols/fm-sort.html", "Syntactic Formula AST sort (Fm)", "\\mathsf{Fm}"),
  ("Stmt",           "symbols/stmt-sort.html", "Sequent Statement AST sort (Stmt)", "\\mathsf{Stmt}"),
  ("Ctx",            "symbols/ctx-sort.html", "Assumption Context AST sort (Ctx)", "\\mathsf{Ctx}"),
  ("Theory",         "symbols/theory-sort.html", "Formal Axiomatic Theory sort & 12+6 MKTD variants", "\\mathsf{Theory}"),
  ("MKTD1",          "symbols/theory-sort.html", "Default MKTD1-theory: Morse-Kelley + Tarski + Dunaev (MKTD1)", "\\mathsf{MKTD1}"),
  ("MKTD2",          "symbols/theory-sort.html", "Default MKTD2-theory: Morse-Kelley + Tarski + Dunaev (MKTD2)", "\\mathsf{MKTD2}"),
  ("Prf",            "symbols/prf-sort.html", "Formal Proof Certificate AST sort (Prf)", "\\mathsf{Prf}"),
  ("Variable",       "symbols/variable-sort.html", "Syntactic Variable AST sort (Variable)", "\\mathsf{Variable}"),
  ("Expression",     "symbols/expression-sort.html", "Syntactic Class-Expression AST sort (Expression)", "\\mathsf{Expression}"),
  ("let",            "symbols/let-binder.html", "Explicit capture-avoiding substitution binder (let, AST constructor: ELet)", "\\mathbf{let}"),
  ("in",             "symbols/in-pred.html", "Class membership relation / let scope (in)", "\\in"),
  ("Pi",             "symbols/pi-binder.html", "Dependent Product Binder (Pi)", "\\Pi"),
  ("Sigma",          "symbols/sigma-binder.html", "Dependent Sum Binder (Sigma)", "\\Sigma"),
  ("fun",            "symbols/lambda-binder.html", "Lambda Abstraction Binder (fun / lambda)", "\\lambda"),
  ("Power",          "symbols/power-op.html", "Powerclass / Exponent operator (Power)", "\\mathcal{P}"),
  ("Union",          "symbols/bigunion-op.html", "Unary union of a class (Union)", "\\bigcup"),
  ("Inter",          "symbols/biginter-op.html", "Unary intersection of a class (Inter)", "\\bigcap"),
  ("omega",          "symbols/omega-const.html", "Smallest successor-inductive ordinal (omega)", "\\omega"),
  (sTe,              "symbols/variables.html", "Bound type-family variable T_e", "T_{e}"),
  (st1,              "symbols/variables.html", "Bound branch term variable t_1", "t_{1}"),
  (st2,              "symbols/variables.html", "Bound branch term variable t_2", "t_{2}"),
  ("A",              "symbols/variables.html", "Bound class variable or proposition/type variable A", "A"),
  ("B",              "symbols/variables.html", "Bound class variable or proposition/family variable B", "B"),
  ("C",              "symbols/variables.html", "Bound class variable or proposition variable C", "C"),
  ("D",              "symbols/variables.html", "Bound class variable or proposition variable D", "D"),
  ("E",              "symbols/variables.html", "Bound class variable E", "E"),
  ("F",              "symbols/variables.html", "Bound class variable F (relation / family / class-function)", "F"),
  ("G",              "symbols/variables.html", "Bound class variable G (graph / family)", "G"),
  ("I",              "symbols/variables.html", "Bound class variable I (index class)", "I"),
  ("K",              "symbols/variables.html", "Bound class variable K", "K"),
  ("L",              "symbols/variables.html", "Bound class variable L (class-list closure)", "L"),
  ("P",              "symbols/variables.html", "Bound predicate / family variable P", "P"),
  ("Q",              "symbols/variables.html", "Bound class variable Q (successor-inductive class)", "Q"),
  ("R",              "symbols/variables.html", "Bound class variable R (relation)", "R"),
  ("S",              "symbols/variables.html", "Bound class variable S", "S"),
  ("T",              "symbols/variables.html", "Bound class variable or type-family variable T", "T"),
  ("U",              "symbols/variables.html", "Bound class variable U (Grothendieck/Tarski universe)", "U"),
  ("W",              "symbols/variables.html", "Bound class variable W", "W"),
  ("X",              "symbols/variables.html", "Bound class variable X", "X"),
  ("Y",              "symbols/variables.html", "Bound class variable Y", "Y"),
  ("Z",              "symbols/variables.html", "Bound class variable Z", "Z"),
  ("a",              "symbols/variables.html", "Bound class variable or proof witness variable a", "a"),
  ("b",              "symbols/variables.html", "Bound class variable or boolean/proof witness variable b", "b"),
  ("c",              "symbols/variables.html", "Bound class variable c", "c"),
  ("f",              "symbols/variables.html", "Bound function / proof witness variable f", "f"),
  ("g",              "symbols/variables.html", "Bound function / proof witness variable g", "g"),
  ("h",              "symbols/variables.html", "Bound hypothesis proof variable h", "h"),
  ("m",              "symbols/variables.html", "Bound natural number class variable m", "m"),
  ("n",              "symbols/variables.html", "Bound natural number class variable n", "n"),
  ("p",              "symbols/variables.html", "Bound pair / proof witness variable p", "p"),
  ("q",              "symbols/variables.html", "Bound class variable q", "q"),
  ("r",              "symbols/variables.html", "Bound class variable r", "r"),
  ("s",              "symbols/variables.html", "Bound class variable s", "s"),
  ("t",              "symbols/variables.html", "Bound class variable t", "t"),
  ("u",              "symbols/variables.html", "Bound class variable u", "u"),
  ("v",              "symbols/variables.html", "Bound class variable v", "v"),
  ("w",              "symbols/variables.html", "Bound class variable w", "w"),
  ("x",              "symbols/variables.html", "Bound class variable x", "x"),
  ("y",              "symbols/variables.html", "Bound class variable y", "y"),
  ("z",              "symbols/variables.html", "Bound class variable z", "z")
];

fun lookup_word_symbol w =
  let
    fun find [] = SOME ("symbols/variables.html", "Bound variable (" ^ w ^ ")", "\\mathsf{" ^ str_replace "_" "\\_" w ^ "}")
      | find ((sym, href, title, ltx) :: rest) =
          if sym = w then SOME (href, title, ltx)
          else find rest
  in
    find word_symbols
  end;

val utf8_operators : (string * string * string * string) list = [
  ("\226\136\131!",     "symbols/exists-uniq-binder.html", "Unique Existential Binder (exists!, AST constructor: TpExisUniq)", "\\exists!"),
  ("\240\157\146\171",  "symbols/power-op.html", "Powerclass / Exponent operator (AST constructor: CpPower)", "\\mathcal{P}"),
  ("\240\157\159\153",  "symbols/unit-type.html", "MKTD2-theory Unit Type (Unit, ASCII: Unit)", "\\mathbf{1}"),
  ("\240\157\159\152",  "symbols/void-type.html", "MKTD2-theory Empty / Void Type (Void, ASCII: Void)", "\\mathbf{0}"),
  ("\240\157\155\130",  "symbols/formula-metavariables.html", "Bound formula variable alpha", "\\boldsymbol{\\alpha}"),
  ("\240\157\155\131",  "symbols/formula-metavariables.html", "Bound formula variable beta", "\\boldsymbol{\\beta}"),
  ("\240\157\155\132",  "symbols/formula-metavariables.html", "Bound formula variable gamma", "\\boldsymbol{\\gamma}"),
  ("\240\157\155\151",  "symbols/formula-metavariables.html", "Bound formula variable phi (Fm)", "\\boldsymbol{\\varphi}"),
  ("\240\157\155\153",  "symbols/formula-metavariables.html", "Bound formula variable psi (Fm)", "\\boldsymbol{\\psi}"),
  ("\240\157\155\152",  "symbols/formula-metavariables.html", "Bound formula variable chi (Fm)", "\\boldsymbol{\\chi}"),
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
  ("\226\134\170",      "symbols/emb.html", "Canonical Embedding hook operator", "\\hookrightarrow"),
  ("\226\134\144\226\134\146", "symbols/iff-conn.html", "MKTD1-theory Formula bi-implication (AST constructor: TpIff)", "\\longleftrightarrow"),
  ("\226\159\183",      "symbols/iff-conn.html", "MKTD1-theory Formula bi-implication (AST constructor: TpIff)", "\\longleftrightarrow"),
  ("\226\128\148\226\134\146", "symbols/impl-conn.html", "MKTD1-theory Formula material implication (AST constructor: TpImpl)", "\\longrightarrow"),
  ("-\226\134\146",     "symbols/impl-conn.html", "MKTD1-theory Formula material implication (AST constructor: TpImpl)", "\\longrightarrow"),
  ("\226\159\182",      "symbols/impl-conn.html", "MKTD1-theory Formula material implication (AST constructor: TpImpl)", "\\longrightarrow"),
  ("\226\134\148",      "symbols/type-iff.html", "MKTD2-theory Type / Logical Equivalence", "\\leftrightarrow"),
  ("\226\134\146",      "symbols/func-arrow.html", "MKTD2-theory Function / Type Space Operator", "\\rightarrow"),
  ("\195\151",          "symbols/prod-type.html", "MKTD2-theory Non-Dependent Product Type (ASCII: *)", "\\times"),
  ("\226\136\167",      "symbols/and-conn.html", "MKTD1-theory Formula conjunction (AST constructor: TpAnd, ASCII: /\\)", "\\land"),
  ("\226\136\168",      "symbols/or-conn.html", "MKTD1-theory Formula disjunction (AST constructor: TpOr, ASCII: \\/)", "\\lor"),
  ("\226\138\165",      "symbols/bot-const.html", "MKTD1-theory Formula falsity / bottom (AST constructor: TpBot, ASCII: F)", "\\bot"),
  ("\226\138\164",      "symbols/top-const.html", "MKTD1-theory Formula truth / top (AST constructor: TpTop, ASCII: T)", "\\top"),
  ("\226\136\128",      "symbols/forall-binder.html", "Universal Binder / Quantifier (forall, AST constructor: TpFora)", "\\forall"),
  ("\226\136\131",      "symbols/exists-binder.html", "Existential Binder / Quantifier (exists, AST constructor: TpExis)", "\\exists"),
  ("\226\136\136",      "symbols/in-pred.html", "Class membership relation (AST constructor: TpIn)", "\\in"),
  ("\226\136\137",      "symbols/notin-pred.html", "Negated class membership relation", "\\notin"),
  ("\226\138\134",      "symbols/sub-pred.html", "Subclass relation (AST constructor: TpSub)", "\\subseteq"),
  ("\226\138\162",      "symbols/turnstile-derivability.html", "Formal derivability turnstile predicate symbol", "\\vdash"),
  ("\226\170\175",      "symbols/card-leq-pred.html", "Less than or equal in cardinality predicate symbol", "\\preceq"),
  ("\226\137\186",      "symbols/card-lt-pred.html", "Strictly less in cardinality predicate symbol", "\\prec"),
  ("\226\136\133",      "symbols/emptyset-const.html", "Empty set / empty class (AST constructor: CpEmptySet)", "\\emptyset"),
  ("\226\139\131",      "symbols/bigunion-op.html", "Unary union of a class (AST constructor: CpUnion)", "\\bigcup"),
  ("\226\139\130",      "symbols/biginter-op.html", "Unary intersection of a class (AST constructor: CpInter)", "\\bigcap"),
  ("\226\136\170",      "symbols/binunion-op.html", "Binary union (AST constructor: CpBinUnion)", "\\cup"),
  ("\226\136\169",      "symbols/bininter-op.html", "Binary intersection (AST constructor: CpBinInter)", "\\cap"),
  ("\206\186",          "symbols/class-comprehension.html", "Class Comprehension Binder (kappa, AST constructor: CpKappa)", "\\kappa"),
  ("\206\185",          "symbols/iota-binder.html", "Definite Description Binder (iota, AST constructor: CpIota)", "\\iota"),
  ("\207\132",          "symbols/tau-binder.html", "Choice Descriptor Binder (tau)", "\\tau"),
  ("\206\181",          "symbols/eps-binder.html", "Hilbert Choice Descriptor Binder (epsilon)", "\\varepsilon"),
  ("\206\163",          "symbols/sigma-binder.html", "Dependent Sum Binder (Sigma)", "\\Sigma"),
  ("\206\160",          "symbols/pi-binder.html", "Dependent Product Binder (Pi)", "\\Pi"),
  ("\206\187",          "symbols/lambda-binder.html", "Lambda Abstraction Binder (lambda)", "\\lambda"),
  ("\207\137",          "symbols/omega-const.html", "Smallest successor-inductive ordinal (omega, AST constructor: CpOmega)", "\\omega"),
  ("\194\172",          "symbols/neg-conn.html", "Logical negation (AST constructor: TpNeg)", "\\neg"),
  ("\226\137\161",      "symbols/definitional-eq.html", "Definitional / Eta Equivalence", "\\equiv"),
  ("===",               "symbols/definitional-eq.html", "Definitional / Eta Equivalence (===)", "\\equiv"),
  ("->",                "symbols/func-arrow.html", "MKTD2-theory Function Space Operator", "\\rightarrow"),
  ("<->",               "symbols/type-iff.html", "MKTD2-theory Type Equivalence", "\\leftrightarrow"),
  ("c=",                "symbols/sub-pred.html", "Subclass relation (c=)", "\\subseteq"),
  ("u+",                "symbols/binunion-op.html", "Binary union (u+)", "\\cup"),
  ("n*",                "symbols/bininter-op.html", "Binary intersection (n*)", "\\cap"),
  ("*",                 "symbols/prod-type.html", "MKTD2-theory Non-Dependent Product Type (*)", "\\times"),
  ("[]",                "symbols/empty-list-const.html", "Empty Dunaev class-list []", "[\\,]"),
  ("{",                 "symbols/class-comprehension.html", "Left class comprehension brace {x | phi} (AST constructor: CpKappa)", "\\{"),
  ("}",                 "symbols/class-comprehension.html", "Right class comprehension brace {x | phi} (AST constructor: CpKappa)", "\\}"),
  ("|",                 "symbols/class-comprehension.html", "Class comprehension separator | in {x | phi} (AST constructor: CpKappa)", "\\mid"),
  ("(",                 "symbols/parentheses.html", "Left grouping / ordered pair / application parenthesis", "("),
  (")",                 "symbols/parentheses.html", "Right grouping / ordered pair / application parenthesis", ")"),
  ("[",                 "symbols/square-brackets.html", "Left square bracket [", "["),
  ("]",                 "symbols/square-brackets.html", "Right square bracket ]", "]"),
  ("@",                 "symbols/typing-colon.html", "Type annotation operator (@)", "@"),
  (":",                 "symbols/typing-colon.html", "Type / Conglomerate Judgment Colon (:)", ":"),
  (",",                 "symbols/comma-delim.html", "Pair / binder separator comma (,)", ","),
  (".",                 "symbols/dot-delim.html", "Binder scope separator dot (.)", "."),
  ("!",                 "symbols/uniq-binder.html", "Uniqueness binder (!, AST constructor: TpUniq)", "!"),
  ("/",                 "symbols/subst-slash.html", "Substitution slash (/)", "/"),
  ("0",                 "symbols/numeral-0.html", "Natural number 0 (= empty set, AST constructor: CpEmptySet)", "0"),
  ("1",                 "symbols/numeral-1.html", "Natural number 1", "1"),
  ("2",                 "symbols/numeral-2.html", "Natural number 2", "2"),
  ("3",                 "symbols/numeral-3.html", "Natural number 3", "3"),
  ("\226\137\160",      "symbols/neq-pred.html", "Extensional inequality predicate symbol", "\\neq"),
  ("=",                 "symbols/eq-pred.html", "Extensional / Identity equality (AST constructor: TpEq)", "=")
];

val hyphenated_words = [
  "concentrated set values",
  "flat proper values",
  "ClassTerm.FFI", "Fm.FFI",
  "ClassTerm.IFV", "Ctx.IFV", "Fm.IFV",
  "ClassTerm.FV", "Ctx.FV", "Fm.FV",
  sIfDep,
  sTe,
  st1,
  st2,
  "semi-singleton",
  "class-function",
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
  if String.isPrefix "symbols/" href then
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
      "<a href=\"" ^ resolve_sym_href base_href href ^ "\" class=\"sym-link\" title=\"" ^ title ^ "\">" ^ txt ^ "</a>"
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
                       "Class comprehension separator | in { x | \207\151 } (AST constructor: CpKappa, binder)")
                  | _ =>
                      ("symbols/card-op.html",
                       "Cardinality / equinumerosity |C| (AST constructor: CpCard, functional symbol)")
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

(* Pretty-print DependentSyntax.Term into mathematical Unicode notation *)
local
  open DependentSyntax
in
  fun is_quantified (Pi (x, _, _)) = (x <> "_")
    | is_quantified (Sigma (x, _, _)) = (x <> "_")
    | is_quantified _ = false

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
      | Const "False" => "\240\157\159\152"
      | Const "false" => "false"
      | Const "True" => "\240\157\159\153"
      | Const "true" => "true"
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
          "(" ^ paren_quant a ^ " \226\134\146 \240\157\159\152)"
      | Pi ("_", a, b) =>
          "(" ^ paren_quant a ^ " \226\134\146 " ^ term_to_unicode b ^ ")"
      | Pi (x, a, b) =>
          "\206\160(" ^ x ^ ":" ^ term_to_unicode a ^ "), " ^ term_to_unicode b
      | Sigma ("_", a, b) =>
          "(" ^ paren_quant a ^ " \195\151 " ^ paren_quant b ^ ")"
      | Sigma (x, a, b) =>
          "\206\163(" ^ x ^ ":" ^ term_to_unicode a ^ "), " ^ term_to_unicode b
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
      | App (App (Const c, a), b) => c ^ "(" ^ term_to_unicode a ^ ", " ^ term_to_unicode b ^ ")"
      | App (Const c, x) => c ^ "(" ^ term_to_unicode x ^ ")"
      | App (e1, e2) => "(" ^ term_to_unicode e1 ^ " " ^ term_to_unicode e2 ^ ")"

  and paren_quant (t: Term) : string =
    if is_quantified t then "(" ^ term_to_unicode t ^ ")"
    else term_to_unicode t

  fun term_to_ansii (t: Term) : string =
    case t of
        Universe i => "Type_" ^ Int.toString i
      | TProp => "Prop"
      | TSet => "Set"
      | TClass => "Class"
      | TNat => "Nat"
      | Var x => x
      | Const "EmptySet" => "EmptySet"
      | Const "omega" => "omega"
      | Const "False" => "Void"
      | Const "false" => "false"
      | Const "True" => "Unit"
      | Const "true" => "true"
      | Const c => c
      | NatLit n => Int.toString n
      | Succ n => "succ(" ^ term_to_ansii n ^ ")"
      | Id (TProp, App (App (Const "In", x), y), Const "true") =>
          "(" ^ term_to_ansii x ^ " in " ^ term_to_ansii y ^ ")"
      | Id (TProp, App (App (Const "Subset", x), y), Const "true") =>
          "(" ^ term_to_ansii x ^ " c= " ^ term_to_ansii y ^ ")"
      | Id (TProp, App (Const "Set", x), Const "true") =>
          "set(" ^ term_to_ansii x ^ ")"
      | Id (TProp, App (Const "Proper", x), Const "true") =>
          "proper(" ^ term_to_ansii x ^ ")"
      | Id (TProp, App (Const "Ord", x), Const "true") =>
          "Ord(" ^ term_to_ansii x ^ ")"
      | Id (TProp, App (Const "Trans", x), Const "true") =>
          "Tr(" ^ term_to_ansii x ^ ")"
      | Id (TProp, App (Const "Ind", x), Const "true") =>
          "Ind(" ^ term_to_ansii x ^ ")"
      | Id (TProp, App (Const "Func", x), Const "true") =>
          "function(" ^ term_to_ansii x ^ ")"
      | Id (_, x, y) =>
          "(" ^ term_to_ansii x ^ " = " ^ term_to_ansii y ^ ")"
      | Pi ("_", a, Const "False") =>
          "(" ^ paren_quant_ansii a ^ " -> Void)"
      | Pi ("_", a, b) =>
          "(" ^ paren_quant_ansii a ^ " -> " ^ term_to_ansii b ^ ")"
      | Pi (x, a, b) =>
          "Pi(" ^ x ^ ":" ^ term_to_ansii a ^ "), " ^ term_to_ansii b
      | Sigma ("_", a, b) =>
          "(" ^ paren_quant_ansii a ^ " * " ^ paren_quant_ansii b ^ ")"
      | Sigma (x, a, b) =>
          "Sigma(" ^ x ^ ":" ^ term_to_ansii a ^ "), " ^ term_to_ansii b
      | Refine (x, a, p) =>
          "{" ^ x ^ ":" ^ term_to_ansii a ^ " | " ^ term_to_ansii p ^ "}"
      | Lam (x, a, body) =>
          "(fun (" ^ x ^ ":" ^ term_to_ansii a ^ "). " ^ term_to_ansii body ^ ")"
      | Pair (e1, e2) =>
          "<" ^ term_to_ansii e1 ^ ", " ^ term_to_ansii e2 ^ ">"
      | Fst e => "fst(" ^ term_to_ansii e ^ ")"
      | Snd e => "snd(" ^ term_to_ansii e ^ ")"
      | Refl x => "refl(" ^ term_to_ansii x ^ ")"
      | NatRec (p, b, s, tr) =>
          "nat_rec(" ^ term_to_ansii p ^ ", " ^ term_to_ansii b ^ ", " ^ term_to_ansii s ^ ", " ^ term_to_ansii tr ^ ")"
      | Let (x, ty, e1, e2) =>
          "let " ^ x ^ ":" ^ term_to_ansii ty ^ " = " ^ term_to_ansii e1 ^ " in " ^ term_to_ansii e2
      | App (Const "Power", x) => "Power(" ^ term_to_ansii x ^ ")"
      | App (Const "Union", x) => "Union(" ^ term_to_ansii x ^ ")"
      | App (Const "Inter", x) => "Inter(" ^ term_to_ansii x ^ ")"
      | App (Const "Singleton", x) => "{" ^ term_to_ansii x ^ "}"
      | App (Const "DunaevPr1", x) => "pr1(" ^ term_to_ansii x ^ ")"
      | App (Const "DunaevPr2", x) => "pr2(" ^ term_to_ansii x ^ ")"
      | App (Const "Card", x) => "Card(" ^ term_to_ansii x ^ ")"
      | App (Const "CardOf", x) => "CardOf(" ^ term_to_ansii x ^ ")"
      | App (Const "Universe", x) => "universe(" ^ term_to_ansii x ^ ")"
      | App (Const "SuccOrd", x) => "SuccOrd(" ^ term_to_ansii x ^ ")"
      | App (Const "choice", x) => "choice(" ^ term_to_ansii x ^ ")"
      | App (App (Const "BinUnion", a), b) => "(" ^ term_to_ansii a ^ " u+ " ^ term_to_ansii b ^ ")"
      | App (App (Const "BinInter", a), b) => "(" ^ term_to_ansii a ^ " n* " ^ term_to_ansii b ^ ")"
      | App (App (Const "UPair", a), b) => "{" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ "}"
      | App (App (Const "DunaevPair", a), b) => "(" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ ")"
      | App (App (Const "Pair", a), b) => "(" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ ")"
      | App (App (Const c, a), b) => c ^ "(" ^ term_to_ansii a ^ ", " ^ term_to_ansii b ^ ")"
      | App (Const c, x) => c ^ "(" ^ term_to_ansii x ^ ")"
      | App (e1, e2) => "(" ^ term_to_ansii e1 ^ " " ^ term_to_ansii e2 ^ ")"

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
     "Dependent product (Pi), dependent sum (Sigma), and Martin-L\195\182f identity type theorems in MKTD2-theory.")
  else if id <= 64 then
    ("nbg-sec-3", "3. NBG/MK Set &amp; Class Foundations, Ordinals &amp; Dunaev Pairs (NBG-031&ndash;NBG-064)",
     "Sethood, proper classes, Russell's paradox, ordinals, omega, Dunaev tagged pairs, cardinals, and Tarski universes.")
  else
    ("nbg-sec-4", "4. Extended Set-Theoretic Algebra, Families &amp; Dependent Projections (NBG-065&ndash;NBG-239)",
     "Derived theorems for unions, intersections, singletons, unordered pairs, Sigma/Pi projections, and Dunaev beta-laws.");

fun render_nbg_axioms_used (th: VerifiedTheorems.TheoremRecord) =
  let
    val axms = VerifiedTheorems.axiomsUsed th
  in
    case axms of
        [] => "<span class=\"text-muted\">(none &mdash; pure constructive &lambda;-term)</span>"
      | _ => String.concatWith ", " (List.map (fn a => "<code>" ^ html_escape a ^ "</code>") axms)
  end;

fun render_nbg_axioms_used_plain (th: VerifiedTheorems.TheoremRecord) =
  let
    val axms = VerifiedTheorems.axiomsUsed th
  in
    case axms of
        [] => "(none -- pure lambda-term)"
      | _ => String.concatWith ", " axms
  end;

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
          VerifiedTheorems.Derived => ("Derived Theorem (\206\187-Proof)", "badge-theorem")
        | VerifiedTheorems.Definitional => ("Conservative Definition", "badge-def")
        | VerifiedTheorems.Axiomatic => ("Irreducible MK/NBG Axiom", "badge-axiom")
    val ver_status =
      case VerifiedTheorems.verifyTheorem th of
          VerifiedTheorems.Verified _ =>
            (if id = 3 then
               case (VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta,
                     VerifiedTheorems.verifyTheorem VerifiedTheorems.thm_03_A03_eta_equiv) of
                   (VerifiedTheorems.Verified _, VerifiedTheorems.Verified _) =>
                     "<span class=\"ansi-bold-green\">Mechanically Type-Checked (DependentTypeChecker.check; both expanded &amp; \206\183-reduced fst forms verified equal via refl)</span>"
                 | _ => "<span class=\"ansi-bold-red\">FAILED: thm_A03 eta equivalence check</span>"
             else
               "<span class=\"ansi-bold-green\">Mechanically Type-Checked (DependentTypeChecker.check)</span>")
        | VerifiedTheorems.VerificationFailed {error, ...} => "<span class=\"ansi-bold-red\">FAILED: " ^ html_escape error ^ "</span>"
    val stmt_uni = term_to_unicode stmt
    val stmt_ansii = term_to_ansii stmt
    val prog_uni =
      if id = 3 then
        term_to_unicode prog ^ " \226\137\161 " ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_unicode prog
    val prog_ansii =
      if id = 3 then
        term_to_ansii prog ^ " === " ^ term_to_ansii VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_ansii prog
    val stmt_html = linkify_unicode_html_base "manual.html" (wrap_dual_colons (html_escape stmt_uni))
    val stmt_latex = to_latex_linked_base "manual.html" stmt_uni
    val stmt_ansii_html = linkify_unicode_html_base "manual.html" (html_escape stmt_ansii)
    val prog_html = linkify_unicode_html_base "manual.html" (wrap_dual_colons (html_escape prog_uni))
    val prog_latex = to_latex_linked_base "manual.html" prog_uni
    val prog_ansii_html = linkify_unicode_html_base "manual.html" (html_escape prog_ansii)
    val raw_ast = html_escape (DependentSyntax.termToString stmt)
    val badge0 = "<span class=\"metalevel-badge\" title=\"Metalevel 0 (+0 prefixes meta-theory: formula / type)\">0</span>"
  in
    "      <tr id=\"item-" ^ num_str ^ "\" class=\"external-row\">\n" ^
    "        <td class=\"external-entity\">\n" ^
    "          <table class=\"internal-entity-table\">\n" ^
    "            <tbody>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Num</th>\n" ^
    "              <td class=\"field-value entry-num-cell\"><a href=\"#item-" ^ num_str ^ "\" class=\"num-anchor\">" ^ num_str ^ "</a></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Identifier</th>\n" ^
    "              <td class=\"field-value entry-title-cell\"><code>" ^ html_escape name ^ "</code></td>\n" ^
    "            </tr>\n" ^
    "            <tr>\n" ^
    "              <th class=\"field-name\">Classification</th>\n" ^
    "              <td class=\"field-value\"><span class=\"badge " ^ b_class ^ "\">" ^ kind_label ^ "</span></td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-unicode\">\n" ^
    "              <th class=\"field-name\">Statement (Unicode)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-unicode\">" ^ badge0 ^ stmt_html ^ "</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-latex\">\n" ^
    "              <th class=\"field-name\">Statement (LaTeX)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-latex\">" ^ badge0 ^ "\\(" ^ stmt_latex ^ "\\)</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-ansii\">\n" ^
    "              <th class=\"field-name\">Statement (ANSII)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-ansii\">" ^ badge0 ^ "<code>" ^ stmt_ansii_html ^ "</code></div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-unicode\">\n" ^
    "              <th class=\"field-name\">Proof Program (Unicode)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-unicode\">" ^ badge0 ^ prog_html ^ "</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-latex\">\n" ^
    "              <th class=\"field-name\">Proof Program (LaTeX)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-latex\">" ^ badge0 ^ "\\(" ^ prog_latex ^ "\\)</div>\n" ^
    "              </td>\n" ^
    "            </tr>\n" ^
    "            <tr class=\"row-ansii\">\n" ^
    "              <th class=\"field-name\">Proof Program (ANSII)</th>\n" ^
    "              <td class=\"field-value formula-cell\">\n" ^
    "                <div class=\"formula-ansii\">" ^ badge0 ^ "<code>" ^ prog_ansii_html ^ "</code></div>\n" ^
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
    "            <tr>\n" ^
    "              <th class=\"field-name\">Axioms Used</th>\n" ^
    "              <td class=\"field-value proof-cell\">" ^ render_nbg_axioms_used th ^ "</td>\n" ^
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
      if id = 3 then
        term_to_unicode (#proofProgram th) ^ " \226\137\161 " ^ term_to_unicode VerifiedTheorems.thm_03_A03_eta_prog
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
  in
    "### " ^ num_str ^ " `" ^ name ^ "` (" ^ kind_str ^ ")\n\n" ^
    "- **Identifier:** `" ^ name ^ "` (`" ^ num_str ^ "`, kind: `" ^ kind_str ^ "`)\n" ^
    "- **Statement (Unicode):** `" ^ stmt_uni ^ "`\n" ^
    "- **Statement (ANSII):** `" ^ stmt_ansii ^ "`\n" ^
    "- **Proof Term:** `" ^ prog_uni ^ "`\n" ^
    "- **Axioms Used:** `" ^ render_nbg_axioms_used_plain th ^ "`\n\n"
  end;

fun thm_to_plain_text (th: VerifiedTheorems.TheoremRecord) =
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
    "[" ^ num_str ^ " / " ^ name ^ "] (" ^ kind_str ^ ")\n" ^
    "  Name:        " ^ name ^ "\n" ^
    "  Statement:   " ^ stmt_uni ^ "\n" ^
    "  Proof Term:  " ^ prog_uni ^ "\n" ^
    "  Axioms Used: " ^ render_nbg_axioms_used_plain th ^ "\n\n"
  end;

val nbg_generated_out_dir : string =
  resolve_generated_out_dir "../../obeliskproofassistant.github.io/generated";

val (nbg_build_hash, nbg_build_datetime_iso, nbg_build_datetime_display) =
  let
    fun trim_ws s =
      String.implode (List.filter (fn c => not (Char.isSpace c)) (String.explode s))
    fun read_first_line path =
      let
        val ins = TextIO.openIn path
        val ln = (case TextIO.inputLine ins of SOME s => trim_ws s | NONE => "")
        val _ = TextIO.closeIn ins
      in
        ln
      end handle _ => ""
    val raw_head =
      let
        val h1 = read_first_line "../.git/refs/heads/main"
      in
        if String.size h1 >= 7 then h1
        else
          let
            val h2 = read_first_line ".git/refs/heads/main"
          in
            if String.size h2 >= 7 then h2
            else
              let
                val head_ref = read_first_line "../.git/HEAD"
              in
                if String.isPrefix "ref:" head_ref then
                  read_first_line ("../.git/" ^ trim_ws (String.extract (head_ref, 4, NONE)))
                else head_ref
              end
          end
      end
    val short_hash =
      if String.size raw_head >= 7 then String.substring (raw_head, 0, 7)
      else "HEAD"
    val d_utc = Date.fromTimeUniv (Time.now ())
  in
    (short_hash,
     Date.fmt "%Y-%m-%dT%H:%M:%SZ" d_utc,
     Date.fmt "%Y-%m-%d %H:%M:%S UTC" d_utc)
  end;

fun write_both rel_path content =
  let
    val _ = write_file (nbg_generated_out_dir ^ "/" ^ rel_path) content
  in
    ()
  end;

val _ =
  let
    val counts = VerifiedTheorems.countProofKinds ()
    val (verified_cnt, total_cnt) = VerifiedTheorems.countVerified ()
    val stats_summary =
      Int.toString verified_cnt ^ "/" ^ Int.toString total_cnt ^ " Mechanically Type-Checked Records (" ^
      Int.toString (#derived counts) ^ " Derived Theorems, " ^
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
      "     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use nbg_html_generator.ML\n" ^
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
      "      border-radius: 0.75rem; overflow-x: hidden; max-width: 100%; width: 100%;\n" ^
      "    }\n" ^
      "    .section-external-table { width: 100%; max-width: 100%; table-layout: fixed; border-collapse: collapse; text-align: left; }\n" ^
      "    .section-external-table > thead > tr > th {\n" ^
      "      background: var(--bg-card); color: var(--text-secondary); font-weight: 700;\n" ^
      "      font-size: 0.8rem; text-transform: uppercase; letter-spacing: 0.05em;\n" ^
      "      padding: 0.85rem 1rem; border-bottom: 2px solid var(--border-color);\n" ^
      "    }\n" ^
      "    .col-num { width: 110px; text-align: center; }\n" ^
      "    .col-entity { width: 100%; }\n" ^
      "    .external-row { border-bottom: 6px solid #475569; }\n" ^
      "    .entry-num-cell {\n" ^
      "      font-family: 'JetBrains Mono', monospace;\n" ^
      "      font-size: 0.95rem;\n" ^
      "      font-weight: 700;\n" ^
      "    }\n" ^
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
      "    .internal-entity-table { width: 100%; max-width: 100%; table-layout: fixed; border-collapse: collapse; }\n" ^
      "    .internal-entity-table tr { border-bottom: 1px solid rgba(51, 65, 85, 0.6); }\n" ^
      "    .internal-entity-table tr:last-child { border-bottom: none; }\n" ^
      "    .internal-entity-table th.field-name {\n" ^
      "      width: 150px; min-width: 150px; max-width: 150px; word-break: normal;\n" ^
      "      padding: 0.6rem 1rem; background: rgba(30, 41, 59, 0.45);\n" ^
      "      color: var(--text-secondary); font-size: 0.78rem; font-weight: 700;\n" ^
      "      text-transform: uppercase; letter-spacing: 0.04em;\n" ^
      "      border-right: 1px solid rgba(51, 65, 85, 0.6); vertical-align: middle;\n" ^
      "    }\n" ^
      "    .internal-entity-table td.field-value {\n" ^
      "      width: calc(100% - 150px); max-width: calc(100% - 150px);\n" ^
      "      word-break: break-word; overflow-wrap: anywhere; white-space: normal;\n" ^
      "      padding: 0.65rem 1rem; vertical-align: middle;\n" ^
      "    }\n" ^
      "    .entry-title-cell { font-weight: 600; color: #f8fafc; font-size: 0.98rem; }\n" ^
      "    .formula-cell {\n" ^
      "      font-family: 'JetBrains Mono', monospace; font-size: 0.95rem;\n" ^
      "      overflow-wrap: anywhere !important; word-break: break-word !important;\n" ^
      "      white-space: normal !important; max-width: 100% !important;\n" ^
      "    }\n" ^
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
      "    a.sym-link, .formula-latex a, mjx-container a {\n" ^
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
      "    a.sym-link:hover, .formula-latex a:hover, mjx-container a:hover {\n" ^
      "      background: rgba(56, 189, 248, 0.22); text-decoration-style: solid; text-decoration-color: #38bdf8;\n" ^
      "    }\n" ^
      "    .formula-unicode { display: block; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n" ^
      "    .formula-latex { display: block; font-size: 1.05rem; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n" ^
      "    .formula-ansii { display: block; font-family: 'JetBrains Mono', 'Fira Code', monospace; font-size: 0.92rem; color: #cbd5e1; overflow-wrap: anywhere !important; word-break: break-word !important; white-space: normal !important; max-width: 100% !important; }\n" ^
      "    .formula-latex mjx-container, .formula-latex mjx-container > mjx-math { white-space: normal !important; overflow-wrap: anywhere !important; display: inline !important; }\n" ^
      "    body.hide-latex .row-latex, body.hide-latex .formula-latex { display: none !important; }\n" ^
      "    body.hide-unicode .row-unicode, body.hide-unicode .formula-unicode { display: none !important; }\n" ^
      "    body.hide-ansii .row-ansii, body.hide-ansii .formula-ansii { display: none !important; }\n" ^
      "    body.mode-unicode .formula-unicode { display: block; }\n" ^
      "    body.mode-latex .formula-latex { display: block; font-size: 1.05rem; }\n" ^
      "    .metalevel-badge { display: none !important; }\n" ^
      "  </style>\n" ^
      "</head>\n" ^
      "<body class=\"mode-unicode hide-ansii\">\n" ^
      "  <header>\n" ^
      "    <div class=\"header-inner\">\n" ^
      "      <nav class=\"nav-bar\">\n" ^
      "        <a class=\"nav-link obelisk-portal-link\" href=\"../index.html\">Obelisk Portal</a>\n" ^
      "        <a class=\"nav-link\" href=\"manual.html\">Complete Entity Database (1.01&ndash;5.02)</a>\n" ^
      "        <a class=\"nav-link\" href=\"variant1.html\">MKTD1</a>\n" ^
      "        <a class=\"nav-link\" href=\"variant2.html\">MKTD2</a>\n" ^
      "        <a class=\"nav-link\" href=\"proofs.html\">Verified Theorems &amp; Rules</a>\n" ^
      "        <a class=\"nav-link\" href=\"symbols.html\">Symbol &amp; Type Index</a>\n" ^
      "        <a class=\"nav-link\" href=\"nbg_library.json\">NBG JSON DB</a>\n" ^
      "        <a class=\"nav-link\" href=\"../repl.html\">Interactive REPL</a>\n" ^
      "      </nav>\n" ^
      "      <h1>" ^ title_str ^ "</h1>\n" ^
      "      <p class=\"subtitle\">" ^ sub_str ^ "<br><strong>Live Kernel Audit:</strong> " ^ stats_summary ^ "</p>\n" ^
      "      <div class=\"controls-bar\">\n" ^
      "        <div class=\"control-group\">\n" ^
      "          <span class=\"control-label\">Visibility Controls (all 3 notations shown by default):</span>\n" ^
      "          <button id=\"btn-hide-latex\" class=\"toggle-btn\" onclick=\"toggleFormatHide('latex')\">Hide LaTeX</button>\n" ^
      "          <button id=\"btn-hide-unicode\" class=\"toggle-btn\" onclick=\"toggleFormatHide('unicode')\">Hide Unicode</button>\n" ^
      "          <button id=\"btn-hide-ansii\" class=\"toggle-btn active\" onclick=\"toggleFormatHide('ansii')\">Hide ANSII</button>\n" ^
      "        </div>\n" ^
      "      </div>\n" ^
      "    </div>\n" ^
      "  </header>\n" ^
      "  <main>\n" ^
      body_html ^
      "  </main>\n" ^
      "  <footer style=\"max-width: 100%; width: 100%; margin: 2rem auto 0 auto; padding: 1.5rem 24px; border-top: 1px solid var(--border-color); color: var(--text-secondary); font-size: 0.85rem; text-align: center;\">\n" ^
      "    <div class=\"footer-inner\">\n" ^
      "      <p style=\"margin: 0 0 0.4rem 0;\">Generated by <code>set_theory_prover/program/nbg_html_generator.ML</code> from <code>verified_theorems.ML</code>.</p>\n" ^
      "      <p style=\"margin: 0;\">Build Hash: <code style=\"color: #38bdf8;\">" ^ nbg_build_hash ^ "</code> &bull; Built on: <time datetime=\"" ^ nbg_build_datetime_iso ^ "\">" ^ nbg_build_datetime_display ^ "</time> &bull; <a href=\"changelog.html\" style=\"color: #38bdf8; text-decoration: none;\">Changelog</a> &bull; <a href=\"symbols.html\" style=\"color: #38bdf8; text-decoration: none;\">Notation Registry</a> &bull; <a href=\"glossary.html\" style=\"color: #38bdf8; text-decoration: none;\">Glossary</a></p>\n" ^
      "    </div>\n" ^
      "  </footer>\n" ^
      "  <script>\n" ^
      "    function toggleFormatHide(fmt) {\n" ^
      "      var cls = 'hide-' + fmt;\n" ^
      "      var isHidden = document.body.classList.toggle(cls);\n" ^
      "      var btn = document.getElementById('btn-hide-' + fmt);\n" ^
      "      if (btn) btn.classList.toggle('active', isHidden);\n" ^
      "      if (!isHidden && fmt === 'latex' && window.MathJax && window.MathJax.typesetPromise) {\n" ^
      "        window.MathJax.typesetPromise();\n" ^
      "      }\n" ^
      "    }\n" ^
      "    function setFormatMode(mode) {\n" ^
      "      if (mode === 'latex' && window.MathJax && window.MathJax.typesetPromise) {\n" ^
      "        window.MathJax.typesetPromise();\n" ^
      "      }\n" ^
      "    }\n" ^
      "  </script>\n" ^
      "</body>\n" ^
      "</html>\n"

    val nbg_html = make_page (
      "Obelisk MKTD2-system Formulas-as-Types Library (MKTD2-theory)",
      "Generated directly from <code>set_theory_prover/program/verified_theorems.ML</code> via <code>nbg_html_generator.ML</code> for <strong>MKTD2-system / MKTD2-prover</strong>. Each record in this catalog is checked by <code>DependentTypeChecker.check</code> (<code>program/dependent_typechecker.ML</code>); <code>.nbg</code> surface files and <code>VariantBridge</code> proof programs are checked by <code>NBGCompiler.typeCheck</code> (<code>program/nbg_compiler.ML</code>)."
    )
    val v2_html = make_page (
      "MKTD2-system / MKTD2-prover: Formulas-as-Types Proof Assistant (MKTD2-framework, MKTD2-theory)",
      "Formulas-as-types architecture (<strong>MKTD2-framework</strong>, <strong>MKTD2-theory</strong>) where implications are function spaces, quantifiers are dependent products/sums (Pi/Sigma), and proofs in <code>verified_theorems.ML</code> are lambda-terms checked by <code>DependentTypeChecker.check</code> (while <code>.nbg</code> surface files and <code>VariantBridge</code> programs are checked by <code>NBGCompiler.typeCheck</code> and cross-checked as well-formed <code>TProp</code> types in <code>DependentTypeChecker</code>)."
    )
    val json_str =
      "{\n" ^
      "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/nbg_html_generator.ML from verified_theorems.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
      "  \"generator\": \"set_theory_prover/program/nbg_html_generator.ML\",\n" ^
      "  \"source\": \"set_theory_prover/program/verified_theorems.ML\",\n" ^
      "  \"checker\": \"DependentTypeChecker.check (program/dependent_typechecker.ML)\",\n" ^
      "  \"regeneration_command\": \"cd /botworkspace/set_theory_prover/program && poly -q --use export_theory_db.ML\",\n" ^
      "  \"total_count\": " ^ Int.toString total_cnt ^ ",\n" ^
      "  \"verified_count\": " ^ Int.toString verified_cnt ^ ",\n" ^
      "  \"derived_count\": " ^ Int.toString (#derived counts) ^ ",\n" ^
      "  \"definitional_count\": " ^ Int.toString (#definitional counts) ^ ",\n" ^
      "  \"axiomatic_count\": " ^ Int.toString (#axiomatic counts) ^ ",\n" ^
      "  \"theorems\": [\n" ^
      String.concatWith ",\n" (List.map thm_to_json VerifiedTheorems.allTheorems) ^ "\n" ^
      "  ]\n" ^
      "}\n"

    val _ = (OS.FileSys.mkDir nbg_generated_out_dir handle _ => ())
    val _ = (OS.FileSys.mkDir (nbg_generated_out_dir ^ "/data") handle _ => ())
    val md_str =
      "<!-- AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "     Source files: set_theory_prover/program/dependent_syntax.ML,\n" ^
      "                   set_theory_prover/program/dependent_eval.ML,\n" ^
      "                   set_theory_prover/program/dependent_typechecker.ML,\n" ^
      "                   set_theory_prover/program/verified_theorems.ML\n" ^
      "     Generator:    set_theory_prover/program/nbg_html_generator.ML\n" ^
      "     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use nbg_html_generator.ML\n" ^
      "-->\n\n" ^
      "# Obelisk MKTD2-system Formulas-as-Types Library (MKTD2-theory)\n\n" ^
      "Agent-friendly Markdown edition generated directly from `set_theory_prover/program/verified_theorems.ML` via `nbg_html_generator.ML` for **MKTD2-system / MKTD2-prover (MKTD2-framework, MKTD2-theory)**.\n\n" ^
      "- **Live Kernel Audit:** " ^ stats_summary ^ "\n" ^
      "- **Machine-Readable JSON Database:** [nbg_library.json](nbg_library.json)\n" ^
      "- **MKTD1-system Complete Entity Database (Markdown):** [manual.md](manual.md)\n\n" ^
      String.concat (List.map thm_to_markdown VerifiedTheorems.allTheorems)
    val plain_str =
      "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "# Source: set_theory_prover/program/verified_theorems.ML\n" ^
      "# Generator: set_theory_prover/program/nbg_html_generator.ML\n" ^
      "# Summary: " ^ stats_summary ^ "\n\n" ^
      String.concat (List.map thm_to_plain_text VerifiedTheorems.allTheorems)
    val _ = write_both "nbg_library.html" nbg_html
    val _ = write_both "variant2.html" v2_html
    val _ = write_both "nbg_library.md" md_str
    val _ = write_both "variant2.md" md_str
    val _ = write_both "nbg_library.txt" plain_str
    val _ = write_both "variant2.txt" plain_str
    val _ = write_both "nbg_library.json" json_str
    val _ = (write_both "data/nbg_library.json" json_str handle _ => ())
    val _ = print ("Successfully generated obeliskproofassistant.github.io/generated/{nbg_library.html,nbg_library.md,nbg_library.txt,variant2.html,variant2.md,variant2.txt,nbg_library.json} (" ^ stats_summary ^ ")\n")
  in
    ()
  end;
