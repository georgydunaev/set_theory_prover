(**
  set_theory_prover/program/mktd3/surface/proof_expressions.ML
  The Obelisk NBG Propositions-as-Types Compiler & Type Checker (Stages I & II).
  Architected & Implemented by Gemini 4 Argon.

  ARCHITECTURAL PRINCIPLE:
  Standard ML is the foundational language of Obelisk, targeting verified CakeML.
  The compiler takes expressions in a rich type theory where:
    - Types correspond 1-to-1 with mathematical formulas of NBG / MK Class Theory.
    - Terms of the programming language (`Expr`) are formal proof objects witnessing
      the truth of NBG theorems.
    - Class/Set object terms (`Term`) include comprehension `{x | phi(x)}`, choice
      `eps x. phi(x)`, definite description `iota x. phi(x)`, Dunaev tagged pairs
      `[A, B]_D`, and standard class constructors.
    - MANDATORY RULE ON CLASS VS SET AND CLASS COMPREHENSION:
      We fiercely avoid using the type `Set` (`SetSort`). Use the type `Class`
      (`ClassSort`) everywhere as the default type of terms and bound variables.
      ANY KIND OF CLASS COMPREHENSION `{x | phi(x)}` MUST NOT BE ALTERED WITH
      NBG PREDICATIVITY OR `Set`-TYPE MOTIVATION -- IT MUST USE `Class` VARIABLES!
    - Successful compilation = Machine-Verified Mathematical Theorem.
**)

structure ProofExpressions =
struct

  datatype TheoryLevel =
      NBG_Predicative
    | MK_Impredicative
    | MK_TarskiUniverses
    | StageIII_MetaQuotation

  datatype Sort =
      SetSort
    | ClassSort

  datatype FamilyRelation = FamilyEqual | FamilyMember

  fun familyName (relation, domain) =
    (case relation of FamilyEqual => "FamEq" | FamilyMember => "FamIn") ^
    (case domain of NONE => "" | SOME _ => "Over")
  fun familyArgs f g NONE = [f,g] | familyArgs f g (SOME a) = [f,g,a]
  fun showFamily show (r,f,g,d) =
    familyName (r,d) ^ "(" ^ String.concatWith ", " (List.map show (familyArgs f g d)) ^ ")"

  datatype Term =
      Const of string
    | BVar of int
    | FVar of string
    | Fn of string * Term list
    | CKappa of string * Type                (* { x | phi(x) } class comprehension *)
    | CEps of string * Type                  (* eps x. phi(x) Hilbert global choice *)
    | CIota of string * Type                 (* iota x. phi(x) definite description *)
    | CEmpty                                 (* Empty set/class {} *)
    | CUniv                                  (* Universal class V *)
    | CSingleton of Term                     (* {a} *)
    | CUPair of Term * Term                  (* {a, b} *)
    | COPair of Term * Term                  (* <a, b>_K Kuratowski pair (for sets) *)
    | CDOPair of Term * Term             (* [A, B]_D Dunaev tagged pair (for all classes) *)
    | CPr1 of Term                           (* pr1(P) Dunaev first projection *)
    | CPr2 of Term                           (* pr2(P) Dunaev second projection *)
    | CBinUnion of Term * Term               (* A u B *)
    | CBinInter of Term * Term               (* A n B *)
    | CDiff of Term * Term                   (* A \ B *)
    | CUnion of Term                         (* U A *)
    | CInter of Term                         (* () A *)
    | CPower of Term                         (* P(A) *)
    | CSucc of Term                          (* Succ(x) = x u {x} *)
    | COmega                                 
    | COn                                    (* ON (Class of all ordinals) *)

  and Type =
      TProp                                  (* Universe of propositions *)
    | TIn of Term * Term                     (* x in Y *)
    | TEq of Term * Term                     (* X = Y *)
    | TSet of Term                           (* isSet(x) <-> exists Y. x in Y *)
    | TSub of Term * Term                    (* X c= Y *)
    | TProper of Term                        (* isProper(X) <-> ~isSet(X) *)
    | TTrans of Term                         (* isTransClass(X) <-> forall y:Set. y in X -> y c= X *)
    | TOrd of Term                           (* isOrdClass(X) *)
    | TLimitOrd of Term
    | TNonemptyLimitOrd of Term
    | TClassPreuniverse of Term
    | TFamily of FamilyRelation * Term * Term * Term option
    | TInd of Term                           (* isIndClass(X) *)
    | THereditary of Term                    (* isHereditary(A) <-> forall B:Class. forall X:Class. ((B c= X /\ X in A) -> B in A) *)
    | TPowerful of Term                      (* isPowerful(U) <-> forall B:Class. (B in U -> P(B) in U) *)
    | TPairful of Term                       (* isPairful(U) <-> forall A:Class. forall B:Class. ((A in U /\ B in U) -> {A, B} in U) *)
    | TTight of Term                         (* isTight(U) <-> forall B:Class. (B c= U -> ((B notin U) <-> (|U| <= |B|))) *)
    | TCardLess of Term * Term               (* |A| < |B| *)
    | TCardLessEq of Term * Term             (* |A| <= |B| *)
    | TClassUniverse of Term                      (* (U class-universe) <-> (omega in U) /\ (U class-preuniverse) *)
    | TUniverse of Term                      (* (U class-universe) /\ (U set) *)
    | TFunc of Term * Term * Term            (* Func(F, A, B) *)
    | TInjective of Term * Term * Term       (* Injective(F, A, B) *)
    | TArrow of Type * Type                  (* A -> B (Implication) *)
    | TProd of Type * Type                   (* A * B (Conjunction) *)
    | TOr of Type * Type                    (* A + B (Disjunction) *)
    | TBottom                                (* False / Contradiction *)
    | TTop                                   (* True *)       
    | TNeg of Type                           (* ~A (Negation) *)
    | TIff of Type * Type                    (* A <-> B (Biconditional) *)
    | TPi of string * Sort * Type            (* forall (x: Sort). P(x) *)
    | TSigma of string * Sort * Type         (* exists (x: Sort). P(x) *)

  (* Proof expressions (programs whose types are NBG theorems) *)
  datatype Expr =
      EVar of string                         (* Hypothesis reference *)
    | EAxiom of string * Type                (* Verified context/NBG axiom reference *)
    | EUnit                                  (* Top introduction *)
    | ELam of string * Type * Expr           (* Implication introduction *)
    | EApp of Expr * Expr                    (* Modus Ponens / Implication elimination *)
    | EPair of Expr * Expr                   (* Conjunction introduction *)
    | EFst of Expr                           (* Conjunction elimination left *)
    | ESnd of Expr                           (* Conjunction elimination right *)
    | EInl of Expr * Type                    (* Disjunction introduction left *)
    | EInr of Expr * Type                    (* Disjunction introduction right *)
    | ECase of Expr * string * Expr * string * Expr (* Disjunction elimination *)
    | EAbort of Expr * Type                  (* Ex falso quodlibet *)
    | EDNE of Expr * Type                    (* Classical Double Negation Elimination *)
    | ELEM of Type                           (* Classical Law of Excluded Middle: A \/ (A -> _|_) *)
    | EIffIntro of Expr * Expr               (* Biconditional introduction *)
    | EIffElimL of Expr                      (* Biconditional elimination left (A -> B) *)
    | EIffElimR of Expr                      (* Biconditional elimination right (B -> A) *)
    | ETLam of string * Sort * Expr          (* Universal introduction: /\(x:Sort). e *)
    | ETApp of Expr * Term                   (* Universal elimination: e [t] *)
    | EPack of Term * Expr * Type            (* Existential introduction: pack <t, e> as exists x. P(x) *)
    | EUnpack of Expr * string * string * Expr (* Existential elimination: unpack e1 as <x, h> in e2 *)
    | ERefl of Term                          (* Equality reflexivity: t = t *)
    | ESym of Expr                           (* Equality symmetry: t1 = t2 -> t2 = t1 *)
    | ETrans of Expr * Expr                  (* Equality transitivity: t1 = t2 -> t2 = t3 -> t1 = t3 *)
    | ERewrite of Expr * string * Type * Expr (* Leibniz substitution: t1 = t2 -> P[x:=t1] -> P[x:=t2] *)
    | EUnfold of Expr * Type                 (* Definitional unfolding / conversion *)
    | EFold of Expr * Type                   (* Definitional folding / conversion *)
    | EAxCompr of string * Type * Term       (* NBG Comprehension schema: z in {x | phi(x)} <-> isSet(z) /\ phi(z) *)
    | EAxExt of Term * Term                  (* Extensionality axiom instance for classes A, B *)
    | EAxSetDef of Term                      (* isSet(x) <-> exists Y:Class. x in Y *)
    | EAxHeredity of Term * Term             (* x in Y -> isSet(x) *)
    | EAxPairing of Term * Term              (* isSet(a) /\ isSet(b) -> isSet({a,b}) /\ forall z. z in {a,b} <-> z=a \/ z=b *)
    | EAxUnion of Term                       (* isSet(a) -> isSet(U a) *)
    | EAxPower of Term                       (* isSet(a) -> isSet(P(a)) *)
    | EAxInfinity                            (* isSet(omega) /\ isIndClass(omega) *)
    | EAxFoundation of Term                  (* Foundation axiom instance for class X *)
    | EAxLimitationOfSize of Term            (* isProper(X) <-> exists F:Class. Injective(F, V, X) *)
    | EAxGlobalChoice of string * Type       (* (exists x:Set. phi(x)) -> isSet(eps x. phi) /\ phi[x := eps x. phi] *)
    | EAxGlobalChoiceExt of string * Type * Type (* (forall x:Set. phi(x) <-> psi(x)) -> eps x. phi = eps x. psi *)
    | EAxDOPairProj of Term * Term       (* pr1([A, B]_D) = A /\ pr2([A, B]_D) = B *)

  type Context = (string * Type) list

  exception TypeError of string

  (* ========================================================================= *)
  (* Pretty-Printing                                                           *)
  (* ========================================================================= *)

  fun theoryLevelToString lvl =
    case lvl of
      NBG_Predicative => "NBG_Predicative"
    | MK_Impredicative => "MK_Impredicative"
    | MK_TarskiUniverses => "MK_TarskiUniverses"
    | StageIII_MetaQuotation => "StageIII_MetaQuotation"

  fun sortToString s =
    case s of
      SetSort => "Set"
    | ClassSort => "Class"

  fun termToString t =
    case t of
      Const c => c
    | BVar i => "#" ^ Int.toString i
    | FVar x => x
    | Fn ("pr", [tag, graph]) => "pr(" ^ termToString tag ^ ")(" ^ termToString graph ^ ")"
    | Fn (f, args) => f ^ "(" ^ String.concatWith ", " (List.map termToString args) ^ ")"
    | CKappa (x, phi) => "{ " ^ x ^ " | " ^ typeToString phi ^ " }"
    | CEps (x, phi) => "(eps " ^ x ^ ". " ^ typeToString phi ^ ")"
    | CIota (x, phi) => "(iota " ^ x ^ ". " ^ typeToString phi ^ ")"
    | CEmpty => "0"
    | CUniv => "V"
    | CSingleton a => "{" ^ termToString a ^ "}"
    | CUPair (a, b) => "{" ^ termToString a ^ ", " ^ termToString b ^ "}"
    | COPair (a, b) => "<" ^ termToString a ^ ", " ^ termToString b ^ ">_K"
    | CDOPair (a, b) => "[" ^ termToString a ^ ", " ^ termToString b ^ "]_D"
    | CPr1 p => "pr1(" ^ termToString p ^ ")"
    | CPr2 p => "pr2(" ^ termToString p ^ ")"
    | CBinUnion (a, b) => "(" ^ termToString a ^ " u " ^ termToString b ^ ")"
    | CBinInter (a, b) => "(" ^ termToString a ^ " n " ^ termToString b ^ ")"
    | CDiff (a, b) => "(" ^ termToString a ^ " \\ " ^ termToString b ^ ")"
    | CUnion a => "U(" ^ termToString a ^ ")"
    | CInter a => "Inter(" ^ termToString a ^ ")"
    | CPower a => "P(" ^ termToString a ^ ")"
    | CSucc a => "Succ(" ^ termToString a ^ ")"
    | COmega => "omega"
    | COn => "ON"

  and typeToString ty =
    case ty of
      TProp => "Prop"
    | TIn (x, y) => "(" ^ termToString x ^ " in " ^ termToString y ^ ")"
    | TEq (x, y) => "(" ^ termToString x ^ " = " ^ termToString y ^ ")"
    | TSet x => "isSet(" ^ termToString x ^ ")"
    | TSub (x, y) => "(" ^ termToString x ^ " c= " ^ termToString y ^ ")"
    | TProper x => "isProper(" ^ termToString x ^ ")"
    | TTrans x => "isTransClass(" ^ termToString x ^ ")"
    | TOrd x => "isOrdClass(" ^ termToString x ^ ")"
    | TLimitOrd x => "isLimitOrd(" ^ termToString x ^ ")"
    | TNonemptyLimitOrd x => "isNonemptyLimitOrd(" ^ termToString x ^ ")"
    | TClassPreuniverse x => "(" ^ termToString x ^ " class-preuniverse)"
    | TFamily parts => showFamily termToString parts
    | TInd x => "isIndClass(" ^ termToString x ^ ")"
    | THereditary x => "isHereditary(" ^ termToString x ^ ")"
    | TPowerful x => "isPowerful(" ^ termToString x ^ ")"
    | TPairful x => "isPairful(" ^ termToString x ^ ")"
    | TTight x => "isTight(" ^ termToString x ^ ")"
    | TCardLess (a, b) => "(|" ^ termToString a ^ "| < |" ^ termToString b ^ "|)"
    | TCardLessEq (a, b) => "(|" ^ termToString a ^ "| <= |" ^ termToString b ^ "|)"
    | TClassUniverse x => "(" ^ termToString x ^ " class-universe)"
    | TUniverse x => "(" ^ termToString x ^ " universe)"
    | TFunc (f, a, b) => "Func(" ^ termToString f ^ ", " ^ termToString a ^ ", " ^ termToString b ^ ")"
    | TInjective (f, a, b) => "Injective(" ^ termToString f ^ ", " ^ termToString a ^ ", " ^ termToString b ^ ")"
    | TArrow (t1, t2) => "(" ^ typeToString t1 ^ " -> " ^ typeToString t2 ^ ")"
    | TProd (t1, t2) => "(" ^ typeToString t1 ^ " /\\ " ^ typeToString t2 ^ ")"
    | TOr (t1, t2) => "(" ^ typeToString t1 ^ " \\/ " ^ typeToString t2 ^ ")"
    | TBottom => "_|_"
    | TTop => "Top"
    | TNeg a => "(~" ^ typeToString a ^ ")"
    | TIff (a, b) => "(" ^ typeToString a ^ " <-> " ^ typeToString b ^ ")"
    | TPi (x, s, body) => "(forall " ^ x ^ ":" ^ sortToString s ^ ". " ^ typeToString body ^ ")"
    | TSigma (x, s, body) => "(exists " ^ x ^ ":" ^ sortToString s ^ ". " ^ typeToString body ^ ")"

  (* ========================================================================= *)
  (* 3-Strategy Notation Printers for MKTD3 ("for types"):                 *)
  (*   2.1 LaTeX     : \mathbf{1} / \top, \mathbf{0} / \bot, \rightarrow,      *)
  (*                   \leftrightarrow, \times, +, \Pi, \Sigma                 *)
  (*   2.2 Unicode   : U+1D7D9, U+1D7D8, U+2192, U+2194, U+00D7, +, Pi, Sigma  *)
  (*   2.3 ASCII-only: True, False, ->, <->, *, +, Pi, Sigma                   *)
  (* ========================================================================= *)

  datatype PrintStrategy = StratLatex | StratUnicode | StratAscii

  fun termToStrategy (st: PrintStrategy) (t: Term) : string =
    case (st, t) of
      (StratLatex, Const "0") => "\\emptyset"
    | (StratUnicode, Const "0") => g_empty_set
    | (StratAscii, Const "0") => "0"
    | (StratLatex, Const "omega") => "\\omega"
    | (StratUnicode, Const "omega") => g_greek_small_omega
    | (StratAscii, Const "omega") => "omega"
    | (_, Const c) => c
    | (_, BVar i) => "#" ^ Int.toString i
    | (_, FVar x) => x
    | (StratLatex, Fn ("P", [a])) => "\\mathcal{P}(" ^ termToStrategy st a ^ ")"
    | (StratUnicode, Fn ("P", [a])) => (g_math_script_cap_p ^ "(") ^ termToStrategy st a ^ ")"
    | (StratAscii, Fn ("P", [a])) => "P(" ^ termToStrategy st a ^ ")"
    | (StratLatex, Fn ("U", [a])) => "\\bigcup(" ^ termToStrategy st a ^ ")"
    | (StratUnicode, Fn ("U", [a])) => (g_n_ary_union ^ "(") ^ termToStrategy st a ^ ")"
    | (StratAscii, Fn ("U", [a])) => "U(" ^ termToStrategy st a ^ ")"
    | (StratLatex, Fn ("u", [a, b])) => "(" ^ termToStrategy st a ^ " \\cup " ^ termToStrategy st b ^ ")"
    | (StratUnicode, Fn ("u", [a, b])) => "(" ^ termToStrategy st a ^ (" " ^ g_union ^ " ") ^ termToStrategy st b ^ ")"
    | (StratAscii, Fn ("u", [a, b])) => "(" ^ termToStrategy st a ^ " cup " ^ termToStrategy st b ^ ")"
    | (StratLatex, Fn ("n", [a, b])) => "(" ^ termToStrategy st a ^ " \\cap " ^ termToStrategy st b ^ ")"
    | (StratUnicode, Fn ("n", [a, b])) => "(" ^ termToStrategy st a ^ (" " ^ g_intersection ^ " ") ^ termToStrategy st b ^ ")"
    | (StratAscii, Fn ("n", [a, b])) => "(" ^ termToStrategy st a ^ " cap " ^ termToStrategy st b ^ ")"
    | (_, Fn ("pr", [tag, graph])) => "pr(" ^ termToStrategy st tag ^ ")(" ^ termToStrategy st graph ^ ")"
    | (_, Fn (f, args)) =>
        f ^ "(" ^ String.concatWith ", " (List.map (termToStrategy st) args) ^ ")"
    | (StratLatex, CKappa (x, phi)) => "\\{ " ^ x ^ " \\mid " ^ typeToStrategy st phi ^ " \\}"
    | (StratUnicode, CKappa (x, phi)) => "{ " ^ x ^ " | " ^ typeToStrategy st phi ^ " }"
    | (StratAscii, CKappa (x, phi)) => "{ " ^ x ^ " | " ^ typeToStrategy st phi ^ " }"
    | (StratLatex, CEps (x, phi)) => "(\\varepsilon " ^ x ^ ". " ^ typeToStrategy st phi ^ ")"
    | (StratUnicode, CEps (x, phi)) => ("(" ^ g_greek_small_epsilon ^ " ") ^ x ^ ". " ^ typeToStrategy st phi ^ ")"
    | (StratAscii, CEps (x, phi)) => "(eps " ^ x ^ ". " ^ typeToStrategy st phi ^ ")"
    | (StratLatex, CIota (x, phi)) => "(\\iota " ^ x ^ ". " ^ typeToStrategy st phi ^ ")"
    | (StratUnicode, CIota (x, phi)) => ("(" ^ g_greek_small_iota ^ " ") ^ x ^ ". " ^ typeToStrategy st phi ^ ")"
    | (StratAscii, CIota (x, phi)) => "(iota " ^ x ^ ". " ^ typeToStrategy st phi ^ ")"
    | (StratLatex, CEmpty) => "\\emptyset"
    | (StratUnicode, CEmpty) => g_empty_set
    | (StratAscii, CEmpty) => "0"
    | (_, CUniv) => "V"
    | (StratLatex, CSingleton a) => "\\{ " ^ termToStrategy st a ^ " \\}"
    | (_, CSingleton a) => "{" ^ termToStrategy st a ^ "}"
    | (StratLatex, CUPair (a, b)) => "\\{ " ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ " \\}"
    | (_, CUPair (a, b)) => "{" ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ "}"
    (* [WHY] Display strategies use the index notation (FACTBOOK section 7): the Dunaev pair is
       (a, b), the Kuratowski pair opairK(a, b); angle brackets are reserved for quotation. The
       ASCII strategy keeps the .mktd3 surface forms <a, b>_K and [a, b]_D, which the parser reads. *)
    | (StratLatex, COPair (a, b)) => "\\mathrm{opairK}(" ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ ")"
    | (StratUnicode, COPair (a, b)) => "opairK(" ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ ")"
    | (StratAscii, COPair (a, b)) => "<" ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ ">_K"
    | (StratAscii, CDOPair (a, b)) => "[" ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ "]_D"
    | (_, CDOPair (a, b)) => "(" ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ ")"
    | (_, CPr1 p) => "pr1(" ^ termToStrategy st p ^ ")"
    | (_, CPr2 p) => "pr2(" ^ termToStrategy st p ^ ")"
    | (StratLatex, CBinUnion (a, b)) => "(" ^ termToStrategy st a ^ " \\cup " ^ termToStrategy st b ^ ")"
    | (StratUnicode, CBinUnion (a, b)) => "(" ^ termToStrategy st a ^ (" " ^ g_union ^ " ") ^ termToStrategy st b ^ ")"
    | (StratAscii, CBinUnion (a, b)) => "(" ^ termToStrategy st a ^ " u " ^ termToStrategy st b ^ ")"
    | (StratLatex, CBinInter (a, b)) => "(" ^ termToStrategy st a ^ " \\cap " ^ termToStrategy st b ^ ")"
    | (StratUnicode, CBinInter (a, b)) => "(" ^ termToStrategy st a ^ (" " ^ g_intersection ^ " ") ^ termToStrategy st b ^ ")"
    | (StratAscii, CBinInter (a, b)) => "(" ^ termToStrategy st a ^ " n " ^ termToStrategy st b ^ ")"
    | (StratLatex, CDiff (a, b)) => "(" ^ termToStrategy st a ^ " \\setminus " ^ termToStrategy st b ^ ")"
    | (_, CDiff (a, b)) => "(" ^ termToStrategy st a ^ " \\ " ^ termToStrategy st b ^ ")"
    | (StratLatex, CUnion a) => "\\bigcup(" ^ termToStrategy st a ^ ")"
    | (StratUnicode, CUnion a) => (g_n_ary_union ^ "(") ^ termToStrategy st a ^ ")"
    | (StratAscii, CUnion a) => "U(" ^ termToStrategy st a ^ ")"
    | (StratLatex, CInter a) => "\\bigcap(" ^ termToStrategy st a ^ ")"
    | (StratUnicode, CInter a) => (g_n_ary_intersection ^ "(") ^ termToStrategy st a ^ ")"
    | (StratAscii, CInter a) => "Inter(" ^ termToStrategy st a ^ ")"
    | (StratLatex, CPower a) => "\\mathcal{P}(" ^ termToStrategy st a ^ ")"
    | (StratUnicode, CPower a) => (g_math_script_cap_p ^ "(") ^ termToStrategy st a ^ ")"
    | (StratAscii, CPower a) => "P(" ^ termToStrategy st a ^ ")"
    | (StratLatex, CSucc a) => "\\mathrm{Succ}(" ^ termToStrategy st a ^ ")"
    | (_, CSucc a) => "Succ(" ^ termToStrategy st a ^ ")"
    | (StratLatex, COmega) => "\\omega"
    | (StratUnicode, COmega) => g_greek_small_omega
    | (StratAscii, COmega) => "omega"
    | (StratLatex, COn) => "\\mathrm{ON}"
    | (_, COn) => "ON"

  and typeToStrategy (st: PrintStrategy) (ty: Type) : string =
    case (st, ty) of
      (StratLatex, TProp) => "\\mathsf{Prop}"
    | (StratUnicode, TProp) => "Prop"
    | (StratAscii, TProp) => "Prop"
    | (StratLatex, TTop) => "\\mathbf{1}"
    | (StratUnicode, TTop) => g_math_double_struck_digit_one
    | (StratAscii, TTop) => "True"
    | (StratLatex, TBottom) => "\\mathbf{0}"
    | (StratUnicode, TBottom) => g_math_double_struck_digit_zero
    | (StratAscii, TBottom) => "False"
    | (StratLatex, TIn (x, y)) => "(" ^ termToStrategy st x ^ " \\in " ^ termToStrategy st y ^ ")"
    | (StratUnicode, TIn (x, y)) => "(" ^ termToStrategy st x ^ (" " ^ g_element_of ^ " ") ^ termToStrategy st y ^ ")"
    | (StratAscii, TIn (x, y)) => "(" ^ termToStrategy st x ^ " in " ^ termToStrategy st y ^ ")"
    | (_, TEq (x, y)) => "(" ^ termToStrategy st x ^ " = " ^ termToStrategy st y ^ ")"
    | (_, TSet x) => "isSet(" ^ termToStrategy st x ^ ")"
    | (StratLatex, TSub (x, y)) => "(" ^ termToStrategy st x ^ " \\subseteq " ^ termToStrategy st y ^ ")"
    | (StratUnicode, TSub (x, y)) => "(" ^ termToStrategy st x ^ (" " ^ g_subset_of_or_equal_to ^ " ") ^ termToStrategy st y ^ ")"
    | (StratAscii, TSub (x, y)) => "(" ^ termToStrategy st x ^ " c= " ^ termToStrategy st y ^ ")"
    | (_, TProper x) => "isProper(" ^ termToStrategy st x ^ ")"
    | (_, TTrans x) => "isTransClass(" ^ termToStrategy st x ^ ")"
    | (_, TOrd x) => "isOrdClass(" ^ termToStrategy st x ^ ")"
    | (_, TLimitOrd x) => "isLimitOrd(" ^ termToStrategy st x ^ ")"
    | (_, TNonemptyLimitOrd x) => "isNonemptyLimitOrd(" ^ termToStrategy st x ^ ")"
    | (_, TClassPreuniverse x) => "(" ^ termToStrategy st x ^ " class-preuniverse)"
    | (_, TFamily parts) => showFamily (termToStrategy st) parts
    | (_, TInd x) => "isIndClass(" ^ termToStrategy st x ^ ")"
    | (_, THereditary x) => "isHereditary(" ^ termToStrategy st x ^ ")"
    | (_, TPowerful x) => "isPowerful(" ^ termToStrategy st x ^ ")"
    | (_, TPairful x) => "isPairful(" ^ termToStrategy st x ^ ")"
    | (_, TTight x) => "isTight(" ^ termToStrategy st x ^ ")"
    | (_, TCardLess (a, b)) => "(|" ^ termToStrategy st a ^ "| < |" ^ termToStrategy st b ^ "|)"
    | (StratLatex, TCardLessEq (a, b)) => "(|" ^ termToStrategy st a ^ "| \\le |" ^ termToStrategy st b ^ "|)"
    | (StratUnicode, TCardLessEq (a, b)) => "(|" ^ termToStrategy st a ^ ("| " ^ g_less_than_or_equal_to ^ " |") ^ termToStrategy st b ^ "|)"
    | (StratAscii, TCardLessEq (a, b)) => "(|" ^ termToStrategy st a ^ "| <= |" ^ termToStrategy st b ^ "|)"
    | (_, TClassUniverse x) => "(" ^ termToStrategy st x ^ " class-universe)"
    | (_, TUniverse x) => "(" ^ termToStrategy st x ^ " universe)"
    | (_, TFunc (f, a, b)) => "Func(" ^ termToStrategy st f ^ ", " ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ ")"
    | (_, TInjective (f, a, b)) => "Injective(" ^ termToStrategy st f ^ ", " ^ termToStrategy st a ^ ", " ^ termToStrategy st b ^ ")"
    | (StratLatex, TArrow (t1, t2)) => "(" ^ typeToStrategy st t1 ^ " \\rightarrow " ^ typeToStrategy st t2 ^ ")"
    | (StratUnicode, TArrow (t1, t2)) => "(" ^ typeToStrategy st t1 ^ (" " ^ g_rightwards_arrow ^ " ") ^ typeToStrategy st t2 ^ ")"
    | (StratAscii, TArrow (t1, t2)) => "(" ^ typeToStrategy st t1 ^ " -> " ^ typeToStrategy st t2 ^ ")"
    | (StratLatex, TProd (t1, t2)) => "(" ^ typeToStrategy st t1 ^ " \\times " ^ typeToStrategy st t2 ^ ")"
    | (StratUnicode, TProd (t1, t2)) => "(" ^ typeToStrategy st t1 ^ (" " ^ g_multiplication_sign ^ " ") ^ typeToStrategy st t2 ^ ")"
    | (StratAscii, TProd (t1, t2)) => "(" ^ typeToStrategy st t1 ^ " * " ^ typeToStrategy st t2 ^ ")"
    | (_, TOr (t1, t2)) => "(" ^ typeToStrategy st t1 ^ " + " ^ typeToStrategy st t2 ^ ")"
    | (StratLatex, TNeg a) => "(" ^ typeToStrategy st a ^ " \\rightarrow \\mathbf{0})"
    | (StratUnicode, TNeg a) => "(" ^ typeToStrategy st a ^ (" " ^ g_rightwards_arrow ^ " " ^ g_math_double_struck_digit_zero ^ ")")
    | (StratAscii, TNeg a) => "(" ^ typeToStrategy st a ^ " -> False)"
    | (StratLatex, TIff (a, b)) => "(" ^ typeToStrategy st a ^ " \\leftrightarrow " ^ typeToStrategy st b ^ ")"
    | (StratUnicode, TIff (a, b)) => "(" ^ typeToStrategy st a ^ (" " ^ g_left_right_arrow ^ " ") ^ typeToStrategy st b ^ ")"
    | (StratAscii, TIff (a, b)) => "(" ^ typeToStrategy st a ^ " <-> " ^ typeToStrategy st b ^ ")"
    | (StratLatex, TPi (x, s, body)) => "(\\Pi (" ^ x ^ ":" ^ sortToString s ^ "), " ^ typeToStrategy st body ^ ")"
    | (StratUnicode, TPi (x, s, body)) => ("(" ^ g_greek_cap_pi ^ "(") ^ x ^ ":" ^ sortToString s ^ "), " ^ typeToStrategy st body ^ ")"
    | (StratAscii, TPi (x, s, body)) => "(Pi (" ^ x ^ ":" ^ sortToString s ^ "), " ^ typeToStrategy st body ^ ")"
    | (StratLatex, TSigma (x, s, body)) => "(\\Sigma (" ^ x ^ ":" ^ sortToString s ^ "), " ^ typeToStrategy st body ^ ")"
    | (StratUnicode, TSigma (x, s, body)) => ("(" ^ g_greek_cap_sigma ^ "(") ^ x ^ ":" ^ sortToString s ^ "), " ^ typeToStrategy st body ^ ")"
    | (StratAscii, TSigma (x, s, body)) => "(Sigma (" ^ x ^ ":" ^ sortToString s ^ "), " ^ typeToStrategy st body ^ ")"

  val typeToLatex   = typeToStrategy StratLatex
  val typeToUnicode = typeToStrategy StratUnicode
  val typeToAscii   = typeToStrategy StratAscii

  fun exprToString (e: Expr) : string =
    case e of
      EVar x => x
    | EAxiom (n, _) => "axiom(" ^ n ^ ")"
    | EUnit => "unit"
    | ELam (x, ty, b) => "(fn (" ^ x ^ " : " ^ typeToString ty ^ ") => " ^ exprToString b ^ ")"
    | EApp (f, a) => "(" ^ exprToString f ^ " " ^ exprToString a ^ ")"
    | EPair (a, b) => "pair(" ^ exprToString a ^ ", " ^ exprToString b ^ ")"
    | EFst a => "fst(" ^ exprToString a ^ ")"
    | ESnd a => "snd(" ^ exprToString a ^ ")"
    | EInl (a, ty) => "inl(" ^ exprToString a ^ ", " ^ typeToString ty ^ ")"
    | EInr (a, ty) => "inr(" ^ exprToString a ^ ", " ^ typeToString ty ^ ")"
    | ECase (s, x1, e1, x2, e2) =>
        "(case " ^ exprToString s ^ " of inl " ^ x1 ^ " => " ^ exprToString e1 ^
        " | inr " ^ x2 ^ " => " ^ exprToString e2 ^ ")"
    | EAbort (a, ty) => "abort(" ^ exprToString a ^ ", " ^ typeToString ty ^ ")"
    | EDNE (a, ty) => "dne(" ^ exprToString a ^ ", " ^ typeToString ty ^ ")"
    | ELEM ty => "lem(" ^ typeToString ty ^ ")"
    | EIffIntro (a, b) => "iff_intro(" ^ exprToString a ^ ", " ^ exprToString b ^ ")"
    | EIffElimL a => "iff_elim_l(" ^ exprToString a ^ ")"
    | EIffElimR a => "iff_elim_r(" ^ exprToString a ^ ")"
    | ETLam (x, s, b) => "(Lam (" ^ x ^ ":" ^ sortToString s ^ ") => " ^ exprToString b ^ ")"
    | ETApp (f, t) => "tapp(" ^ exprToString f ^ ", " ^ termToString t ^ ")"
    | EPack (w, a, ty) => "pack(" ^ termToString w ^ ", " ^ exprToString a ^ ", " ^ typeToString ty ^ ")"
    | EUnpack (e1, v, h, e2) =>
        "(unpack " ^ exprToString e1 ^ " as (" ^ v ^ ", " ^ h ^ ") in " ^ exprToString e2 ^ ")"
    | ERefl t => "refl(" ^ termToString t ^ ")"
    | ESym a => "sym(" ^ exprToString a ^ ")"
    | ETrans (a, b) => "trans(" ^ exprToString a ^ ", " ^ exprToString b ^ ")"
    | ERewrite (eqP, u, ty, baseP) =>
        "rewrite(" ^ exprToString eqP ^ ", " ^ u ^ ". " ^ typeToString ty ^ ", " ^ exprToString baseP ^ ")"
    | EUnfold (a, ty) => "unfold(" ^ exprToString a ^ ", " ^ typeToString ty ^ ")"
    | EFold (a, ty) => "fold(" ^ exprToString a ^ ", " ^ typeToString ty ^ ")"
    | EAxCompr (x, phi, z) => "compr(" ^ x ^ ". " ^ typeToString phi ^ ", " ^ termToString z ^ ")"
    | EAxExt (a, b) => "ext(" ^ termToString a ^ ", " ^ termToString b ^ ")"
    | EAxSetDef a => "set_def(" ^ termToString a ^ ")"
    | EAxHeredity (a, b) => "heredity(" ^ termToString a ^ ", " ^ termToString b ^ ")"
    | EAxPairing (a, b) => "pairing(" ^ termToString a ^ ", " ^ termToString b ^ ")"
    | EAxUnion a => "union_ax(" ^ termToString a ^ ")"
    | EAxPower a => "power_ax(" ^ termToString a ^ ")"
    | EAxInfinity => "infinity_ax"
    | EAxFoundation a => "foundation_ax(" ^ termToString a ^ ")"
    | EAxLimitationOfSize a => "limitation_of_size(" ^ termToString a ^ ")"
    | EAxGlobalChoice (x, phi) => "global_choice(" ^ x ^ ". " ^ typeToString phi ^ ")"
    | EAxGlobalChoiceExt (x, phi, psi) =>
        "global_choice_ext(" ^ x ^ ". " ^ typeToString phi ^ ", " ^ typeToString psi ^ ")"
    | EAxDOPairProj (a, b) => "dunaev_proj(" ^ termToString a ^ ", " ^ termToString b ^ ")"

  (* ========================================================================= *)
  (* Free Variables, Fresh Name Generation & Capture-Avoiding Substitution     *)
  (* ========================================================================= *)

  fun member (x: string) (xs: string list) : bool =
    List.exists (fn y => x = y) xs

  fun unionVars (xs: string list) (ys: string list) : string list =
    List.foldl (fn (x, acc) => if member x acc then acc else x :: acc) ys xs

  fun removeVar (x: string) (xs: string list) : string list =
    List.filter (fn y => y <> x) xs

  fun freeVarsTerm (t: Term) : string list =
    case t of
      Const _ => []
    | BVar _ => []
    | FVar x => [x]
    | Fn (_, args) => List.foldl (fn (a, acc) => unionVars (freeVarsTerm a) acc) [] args
    | CKappa (x, phi) => removeVar x (freeVarsType phi)
    | CEps (x, phi) => removeVar x (freeVarsType phi)
    | CIota (x, phi) => removeVar x (freeVarsType phi)
    | CEmpty => []
    | CUniv => []
    | CSingleton a => freeVarsTerm a
    | CUPair (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | COPair (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | CDOPair (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | CPr1 p => freeVarsTerm p
    | CPr2 p => freeVarsTerm p
    | CBinUnion (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | CBinInter (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | CDiff (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | CUnion a => freeVarsTerm a
    | CInter a => freeVarsTerm a
    | CPower a => freeVarsTerm a
    | CSucc a => freeVarsTerm a
    | COmega => []
    | COn => []

  and freeVarsType (ty: Type) : string list =
    case ty of
      TProp => []
    | TIn (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | TEq (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | TSet a => freeVarsTerm a
    | TSub (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | TProper a => freeVarsTerm a
    | TTrans a => freeVarsTerm a
    | TOrd a => freeVarsTerm a
    | TLimitOrd a => freeVarsTerm a
    | TNonemptyLimitOrd a => freeVarsTerm a
    | TClassPreuniverse a => freeVarsTerm a
    | TFamily (_,f,g,d) => List.foldl (fn (t,acc) => unionVars (freeVarsTerm t) acc) [] (familyArgs f g d)
    | TInd a => freeVarsTerm a
    | THereditary a => freeVarsTerm a
    | TPowerful a => freeVarsTerm a
    | TPairful a => freeVarsTerm a
    | TTight a => freeVarsTerm a
    | TCardLess (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | TCardLessEq (a, b) => unionVars (freeVarsTerm a) (freeVarsTerm b)
    | TClassUniverse a => freeVarsTerm a
    | TUniverse a => freeVarsTerm a
    | TFunc (f, a, b) => unionVars (freeVarsTerm f) (unionVars (freeVarsTerm a) (freeVarsTerm b))
    | TInjective (f, a, b) => unionVars (freeVarsTerm f) (unionVars (freeVarsTerm a) (freeVarsTerm b))
    | TArrow (a, b) => unionVars (freeVarsType a) (freeVarsType b)
    | TProd (a, b) => unionVars (freeVarsType a) (freeVarsType b)
    | TOr (a, b) => unionVars (freeVarsType a) (freeVarsType b)
    | TBottom => []
    | TTop => []
    | TNeg a => freeVarsType a
    | TIff (a, b) => unionVars (freeVarsType a) (freeVarsType b)
    | TPi (x, _, body) => removeVar x (freeVarsType body)
    | TSigma (x, _, body) => removeVar x (freeVarsType body)

  fun freeVarsContext (ctx: Context) : string list =
    List.foldl (fn ((_, ty), acc) => unionVars (freeVarsType ty) acc) [] ctx

  fun freeExprVars (e: Expr) : string list =
    case e of
      EVar x => [x]
    | EAxiom _ => []
    | EUnit => []
    | ELam (x, _, b) => removeVar x (freeExprVars b)
    | EApp (f, a) => unionVars (freeExprVars f) (freeExprVars a)
    | EPair (a, b) => unionVars (freeExprVars a) (freeExprVars b)
    | EFst a => freeExprVars a
    | ESnd a => freeExprVars a
    | EInl (a, _) => freeExprVars a
    | EInr (a, _) => freeExprVars a
    | ECase (s, x1, e1, x2, e2) =>
        unionVars (freeExprVars s)
          (unionVars (removeVar x1 (freeExprVars e1)) (removeVar x2 (freeExprVars e2)))
    | EAbort (a, _) => freeExprVars a
    | EDNE (a, _) => freeExprVars a
    | ELEM _ => []
    | EIffIntro (a, b) => unionVars (freeExprVars a) (freeExprVars b)
    | EIffElimL a => freeExprVars a
    | EIffElimR a => freeExprVars a
    | ETLam (_, _, b) => freeExprVars b
    | ETApp (f, _) => freeExprVars f
    | EPack (_, a, _) => freeExprVars a
    | EUnpack (e1, _, h, e2) => unionVars (freeExprVars e1) (removeVar h (freeExprVars e2))
    | ERefl _ => []
    | ESym a => freeExprVars a
    | ETrans (a, b) => unionVars (freeExprVars a) (freeExprVars b)
    | ERewrite (a, _, _, b) => unionVars (freeExprVars a) (freeExprVars b)
    | EUnfold (a, _) => freeExprVars a
    | EFold (a, _) => freeExprVars a
    | _ => []

  fun activeContextVars (ctx: Context) (usedHyps: string list) : string list =
    List.foldl
      (fn ((h, ty), acc) => if member h usedHyps then unionVars (freeVarsType ty) acc else acc)
      []
      ctx

  (* ========================================================================= *)
  (* Decidable Side-Condition Boolean Functions (NFV & FFI)                    *)
  (* ========================================================================= *)

  (* check_nfv_term x t: true iff variable x has NO free occurrences in term t *)
  fun check_nfv_term (x: string) (t: Term) : bool =
    not (member x (freeVarsTerm t))

  (* check_nfv x phi: true iff variable x has NO free occurrences in formula phi *)
  fun check_nfv (x: string) (phi: Type) : bool =
    not (member x (freeVarsType phi))

  (* check_ffi_term t x target: true iff term t is free for x in term target *)
  fun check_ffi_term (t: Term) (x: string) (target: Term) : bool =
    let
      val fvsT = freeVarsTerm t
      fun okTerm bound tm =
        case tm of
          Const _ => true
        | BVar _ => true
        | FVar y =>
            if x = y andalso not (member x bound) then
              not (List.exists (fn fv => member fv bound) fvsT)
            else true
        | Fn (_, args) => List.all (okTerm bound) args
        | CKappa (v, body) =>
            if x = v then true else okType (v :: bound) body
        | CEps (v, body) =>
            if x = v then true else okType (v :: bound) body
        | CIota (v, body) =>
            if x = v then true else okType (v :: bound) body
        | CEmpty => true
        | CUniv => true
        | CSingleton a => okTerm bound a
        | CUPair (a, b) => okTerm bound a andalso okTerm bound b
        | COPair (a, b) => okTerm bound a andalso okTerm bound b
        | CDOPair (a, b) => okTerm bound a andalso okTerm bound b
        | CPr1 p => okTerm bound p
        | CPr2 p => okTerm bound p
        | CBinUnion (a, b) => okTerm bound a andalso okTerm bound b
        | CBinInter (a, b) => okTerm bound a andalso okTerm bound b
        | CDiff (a, b) => okTerm bound a andalso okTerm bound b
        | CUnion a => okTerm bound a
        | CInter a => okTerm bound a
        | CPower a => okTerm bound a
        | CSucc a => okTerm bound a
        | COmega => true
        | COn => true
      and okType bound ty =
        case ty of
          TProp => true
        | TIn (a, b) => okTerm bound a andalso okTerm bound b
        | TEq (a, b) => okTerm bound a andalso okTerm bound b
        | TSet a => okTerm bound a
        | TSub (a, b) => okTerm bound a andalso okTerm bound b
        | TProper a => okTerm bound a
        | TTrans a => okTerm bound a
        | TOrd a => okTerm bound a
        | TLimitOrd a => okTerm bound a
        | TNonemptyLimitOrd a => okTerm bound a
        | TClassPreuniverse a => okTerm bound a
        | TFamily (_,f,g,d) => List.all (okTerm bound) (familyArgs f g d)
        | TInd a => okTerm bound a
        | THereditary a => okTerm bound a
        | TPowerful a => okTerm bound a
        | TPairful a => okTerm bound a
        | TTight a => okTerm bound a
        | TCardLess (a, b) => okTerm bound a andalso okTerm bound b
        | TCardLessEq (a, b) => okTerm bound a andalso okTerm bound b
        | TClassUniverse a => okTerm bound a
        | TUniverse a => okTerm bound a
        | TFunc (f, a, b) => okTerm bound f andalso okTerm bound a andalso okTerm bound b
        | TInjective (f, a, b) => okTerm bound f andalso okTerm bound a andalso okTerm bound b
        | TArrow (a, b) => okType bound a andalso okType bound b
        | TProd (a, b) => okType bound a andalso okType bound b
        | TOr (a, b) => okType bound a andalso okType bound b
        | TBottom => true
        | TTop => true
        | TNeg a => okType bound a
        | TIff (a, b) => okType bound a andalso okType bound b
        | TPi (v, _, body) =>
            if x = v then true else okType (v :: bound) body
        | TSigma (v, _, body) =>
            if x = v then true else okType (v :: bound) body
    in
      okTerm [] target
    end

  (* check_ffi t x phi: true iff term t is free for x in formula phi (no free var of t captured) *)
  fun check_ffi (t: Term) (x: string) (phi: Type) : bool =
    let
      val fvsT = freeVarsTerm t
      fun okTerm bound tm =
        case tm of
          Const _ => true
        | BVar _ => true
        | FVar y =>
            if x = y andalso not (member x bound) then
              not (List.exists (fn fv => member fv bound) fvsT)
            else true
        | Fn (_, args) => List.all (okTerm bound) args
        | CKappa (v, body) =>
            if x = v then true else okType (v :: bound) body
        | CEps (v, body) =>
            if x = v then true else okType (v :: bound) body
        | CIota (v, body) =>
            if x = v then true else okType (v :: bound) body
        | CEmpty => true
        | CUniv => true
        | CSingleton a => okTerm bound a
        | CUPair (a, b) => okTerm bound a andalso okTerm bound b
        | COPair (a, b) => okTerm bound a andalso okTerm bound b
        | CDOPair (a, b) => okTerm bound a andalso okTerm bound b
        | CPr1 p => okTerm bound p
        | CPr2 p => okTerm bound p
        | CBinUnion (a, b) => okTerm bound a andalso okTerm bound b
        | CBinInter (a, b) => okTerm bound a andalso okTerm bound b
        | CDiff (a, b) => okTerm bound a andalso okTerm bound b
        | CUnion a => okTerm bound a
        | CInter a => okTerm bound a
        | CPower a => okTerm bound a
        | CSucc a => okTerm bound a
        | COmega => true
        | COn => true
      and okType bound ty =
        case ty of
          TProp => true
        | TIn (a, b) => okTerm bound a andalso okTerm bound b
        | TEq (a, b) => okTerm bound a andalso okTerm bound b
        | TSet a => okTerm bound a
        | TSub (a, b) => okTerm bound a andalso okTerm bound b
        | TProper a => okTerm bound a
        | TTrans a => okTerm bound a
        | TOrd a => okTerm bound a
        | TLimitOrd a => okTerm bound a
        | TNonemptyLimitOrd a => okTerm bound a
        | TClassPreuniverse a => okTerm bound a
        | TFamily (_,f,g,d) => List.all (okTerm bound) (familyArgs f g d)
        | TInd a => okTerm bound a
        | THereditary a => okTerm bound a
        | TPowerful a => okTerm bound a
        | TPairful a => okTerm bound a
        | TTight a => okTerm bound a
        | TCardLess (a, b) => okTerm bound a andalso okTerm bound b
        | TCardLessEq (a, b) => okTerm bound a andalso okTerm bound b
        | TClassUniverse a => okTerm bound a
        | TUniverse a => okTerm bound a
        | TFunc (f, a, b) => okTerm bound f andalso okTerm bound a andalso okTerm bound b
        | TInjective (f, a, b) => okTerm bound f andalso okTerm bound a andalso okTerm bound b
        | TArrow (a, b) => okType bound a andalso okType bound b
        | TProd (a, b) => okType bound a andalso okType bound b
        | TOr (a, b) => okType bound a andalso okType bound b
        | TBottom => true
        | TTop => true
        | TNeg a => okType bound a
        | TIff (a, b) => okType bound a andalso okType bound b
        | TPi (v, _, body) =>
            if x = v then true else okType (v :: bound) body
        | TSigma (v, _, body) =>
            if x = v then true else okType (v :: bound) body
    in
      okType [] phi
    end

  datatype SideCondition =
      SC_NotFreeInFormula of string * Type
    | SC_NotFreeInTerm of string * Term
    | SC_NotFreeInContext of string * Context
    | SC_FreeForInFormula of Term * string * Type
    | SC_FreeForInTerm of Term * string * Term
    | SC_Predicative of Type

  fun eval_side_condition (sc: SideCondition) : bool =
    case sc of
      SC_NotFreeInFormula (x, phi) => check_nfv x phi
    | SC_NotFreeInTerm (x, t) => check_nfv_term x t
    | SC_NotFreeInContext (x, ctx) => not (member x (freeVarsContext ctx))
    | SC_FreeForInFormula (t, x, phi) => check_ffi t x phi
    | SC_FreeForInTerm (t, x, target) => check_ffi_term t x target
    | SC_Predicative phi => isPredicativeFormula phi

  and isPredicativeTerm (t: Term) : bool =
    case t of
      Const _ => true
    | BVar _ => true
    | FVar _ => true
    | Fn (_, args) => List.all isPredicativeTerm args
    | CKappa (_, phi) => isPredicativeFormula phi
    | CEps (_, phi) => isPredicativeFormula phi
    | CIota (_, phi) => isPredicativeFormula phi
    | CEmpty => true
    | CUniv => true
    | CSingleton a => isPredicativeTerm a
    | CUPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | COPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CDOPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CPr1 p => isPredicativeTerm p
    | CPr2 p => isPredicativeTerm p
    | CBinUnion (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CBinInter (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CDiff (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CUnion a => isPredicativeTerm a
    | CInter a => isPredicativeTerm a
    | CPower a => isPredicativeTerm a
    | CSucc a => isPredicativeTerm a
    | COmega => true
    | COn => true

  and isPredicativeFormula (ty: Type) : bool =
    case ty of
      TProp => true
    | TIn (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TEq (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TSet a => isPredicativeTerm a
    | TSub (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TProper _ => false
    | TTrans a => isPredicativeTerm a
    | TOrd a => isPredicativeTerm a
    | TLimitOrd a => isPredicativeTerm a
    | TNonemptyLimitOrd a => isPredicativeTerm a
    | TClassPreuniverse _ => false
    | TFamily (_,f,g,d) => List.all isPredicativeTerm (familyArgs f g d)
    | TInd a => isPredicativeTerm a
    | THereditary _ => false
    | TPowerful _ => false
    | TPairful _ => false
    | TTight _ => false
    | TCardLess _ => false
    | TCardLessEq _ => false
    | TClassUniverse _ => false
    | TUniverse _ => false
    | TFunc (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | TInjective (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | TArrow (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TProd (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TOr (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TBottom => true
    | TTop => true
    | TNeg a => isPredicativeFormula a
    | TIff (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TPi (_, SetSort, body) => isPredicativeFormula body
    | TPi (_, ClassSort, _) => false
    | TSigma (_, SetSort, body) => isPredicativeFormula body
    | TSigma (_, ClassSort, _) => false

  fun freshVar (base: string) (avoid: string list) : string =
    let
      fun loop n =
        let
          val cand = base ^ "_" ^ Int.toString n
        in
          if member cand avoid then loop (n + 1) else cand
        end
    in
      if not (member base avoid) then base else loop 1
    end

  fun substTermInTerm (x: string) (rep: Term) (target: Term) : Term =
    case target of
      Const c => Const c
    | BVar i => BVar i
    | FVar y => if x = y then rep else FVar y
    | Fn (f, args) => Fn (f, List.map (substTermInTerm x rep) args)
    | CKappa (y, phi) =>
        if x = y then CKappa (y, phi)
        else if member y (freeVarsTerm rep) then
          let
            val avoid = unionVars [x] (unionVars (freeVarsTerm rep) (freeVarsType phi))
            val z = freshVar y avoid
            val phiRenamed = substTermInType y (FVar z) phi
          in
            CKappa (z, substTermInType x rep phiRenamed)
          end
        else CKappa (y, substTermInType x rep phi)
    | CEps (y, phi) =>
        if x = y then CEps (y, phi)
        else if member y (freeVarsTerm rep) then
          let
            val avoid = unionVars [x] (unionVars (freeVarsTerm rep) (freeVarsType phi))
            val z = freshVar y avoid
            val phiRenamed = substTermInType y (FVar z) phi
          in
            CEps (z, substTermInType x rep phiRenamed)
          end
        else CEps (y, substTermInType x rep phi)
    | CIota (y, phi) =>
        if x = y then CIota (y, phi)
        else if member y (freeVarsTerm rep) then
          let
            val avoid = unionVars [x] (unionVars (freeVarsTerm rep) (freeVarsType phi))
            val z = freshVar y avoid
            val phiRenamed = substTermInType y (FVar z) phi
          in
            CIota (z, substTermInType x rep phiRenamed)
          end
        else CIota (y, substTermInType x rep phi)
    | CEmpty => CEmpty
    | CUniv => CUniv
    | CSingleton a => CSingleton (substTermInTerm x rep a)
    | CUPair (a, b) => CUPair (substTermInTerm x rep a, substTermInTerm x rep b)
    | COPair (a, b) => COPair (substTermInTerm x rep a, substTermInTerm x rep b)
    | CDOPair (a, b) => CDOPair (substTermInTerm x rep a, substTermInTerm x rep b)
    | CPr1 p => CPr1 (substTermInTerm x rep p)
    | CPr2 p => CPr2 (substTermInTerm x rep p)
    | CBinUnion (a, b) => CBinUnion (substTermInTerm x rep a, substTermInTerm x rep b)
    | CBinInter (a, b) => CBinInter (substTermInTerm x rep a, substTermInTerm x rep b)
    | CDiff (a, b) => CDiff (substTermInTerm x rep a, substTermInTerm x rep b)
    | CUnion a => CUnion (substTermInTerm x rep a)
    | CInter a => CInter (substTermInTerm x rep a)
    | CPower a => CPower (substTermInTerm x rep a)
    | CSucc a => CSucc (substTermInTerm x rep a)
    | COmega => COmega
    | COn => COn

  and substTermInType (x: string) (rep: Term) (ty: Type) : Type =
    case ty of
      TProp => TProp
    | TIn (a, b) => TIn (substTermInTerm x rep a, substTermInTerm x rep b)
    | TEq (a, b) => TEq (substTermInTerm x rep a, substTermInTerm x rep b)
    | TSet a => TSet (substTermInTerm x rep a)
    | TSub (a, b) => TSub (substTermInTerm x rep a, substTermInTerm x rep b)
    | TProper a => TProper (substTermInTerm x rep a)
    | TTrans a => TTrans (substTermInTerm x rep a)
    | TOrd a => TOrd (substTermInTerm x rep a)
    | TLimitOrd a => TLimitOrd (substTermInTerm x rep a)
    | TNonemptyLimitOrd a => TNonemptyLimitOrd (substTermInTerm x rep a)
    | TClassPreuniverse a => TClassPreuniverse (substTermInTerm x rep a)
    | TFamily (r,f,g,d) =>
        let val sub = substTermInTerm x rep in TFamily (r,sub f,sub g,Option.map sub d) end
    | TInd a => TInd (substTermInTerm x rep a)
    | THereditary a => THereditary (substTermInTerm x rep a)
    | TPowerful a => TPowerful (substTermInTerm x rep a)
    | TPairful a => TPairful (substTermInTerm x rep a)
    | TTight a => TTight (substTermInTerm x rep a)
    | TCardLess (a, b) => TCardLess (substTermInTerm x rep a, substTermInTerm x rep b)
    | TCardLessEq (a, b) => TCardLessEq (substTermInTerm x rep a, substTermInTerm x rep b)
    | TClassUniverse a => TClassUniverse (substTermInTerm x rep a)
    | TUniverse a => TUniverse (substTermInTerm x rep a)
    | TFunc (f, a, b) =>
        TFunc (substTermInTerm x rep f, substTermInTerm x rep a, substTermInTerm x rep b)
    | TInjective (f, a, b) =>
        TInjective (substTermInTerm x rep f, substTermInTerm x rep a, substTermInTerm x rep b)
    | TArrow (a, b) => TArrow (substTermInType x rep a, substTermInType x rep b)
    | TProd (a, b) => TProd (substTermInType x rep a, substTermInType x rep b)
    | TOr (a, b) => TOr (substTermInType x rep a, substTermInType x rep b)
    | TBottom => TBottom
    | TTop => TTop
    | TNeg a => TNeg (substTermInType x rep a)
    | TIff (a, b) => TIff (substTermInType x rep a, substTermInType x rep b)
    | TPi (y, s, body) =>
        if x = y then TPi (y, s, body)
        else if member y (freeVarsTerm rep) then
          let
            val avoid = unionVars [x] (unionVars (freeVarsTerm rep) (freeVarsType body))
            val z = freshVar y avoid
            val bodyRenamed = substTermInType y (FVar z) body
          in
            TPi (z, s, substTermInType x rep bodyRenamed)
          end
        else TPi (y, s, substTermInType x rep body)
    | TSigma (y, s, body) =>
        if x = y then TSigma (y, s, body)
        else if member y (freeVarsTerm rep) then
          let
            val avoid = unionVars [x] (unionVars (freeVarsTerm rep) (freeVarsType body))
            val z = freshVar y avoid
            val bodyRenamed = substTermInType y (FVar z) body
          in
            TSigma (z, s, substTermInType x rep bodyRenamed)
          end
        else TSigma (y, s, substTermInType x rep body)

  (* ========================================================================= *)
  (* Definitional Unfolding & Alpha-Equivalence                                *)
  (* ========================================================================= *)

  fun successorClosure a =
    let val b = freshVar "b" (freeVarsTerm a)
    in TPi (b, ClassSort, TArrow (TIn (FVar b, a), TIn (CSucc (FVar b), a))) end

  (* [WHY] #8509: the conversion of proof expressions is the one of the MKTD3 pedestal, or weaker.
     The pedestal (dependent_definitions.ML and the theory files) defines some classes as terms, which
     unfoldTerm unfolds, and the others by their members, which memberFormula lists: such a class
     is no comprehension, and only a membership in it unfolds. The members of {x | phi} are
     reached by EAxCompr alone, because unfolding them does not terminate for Russell's class.
     tests/sml_slices/slice_ar_mktd3_unfolding.ML compares each unfolding with the pedestal. *)
  fun unfoldTerm (t: Term) : Term =
    case t of
      Const "set1" => unfoldTerm (CSingleton CEmpty)
    | Const "set2" => unfoldTerm (CUPair (CEmpty, CSingleton CEmpty))
    | CEmpty => CKappa ("_u", TBottom)
    | CUniv => CKappa ("_u", TTop)
    | COPair (a, b) => unfoldTerm (CUPair (CSingleton a, CUPair (a, b)))
    | CSucc a => unfoldTerm (CBinUnion (a, CSingleton a))
    | CDiff (a, b) =>
        let val d = freshVar "_d" (unionVars (freeVarsTerm a) (freeVarsTerm b))
        in CKappa (d, unfoldType (TProd (TIn (FVar d, a), TNeg (TIn (FVar d, b))))) end
    | CPr1 p => unfoldTerm (Fn ("pr", [Const "set1", p]))
    | CPr2 p => unfoldTerm (Fn ("pr", [Const "set2", p]))
    | Fn ("Image", [f, domain]) =>
        let val avoid = unionVars (freeVarsTerm f) (freeVarsTerm domain)
            val x = freshVar "x" avoid
            val y = freshVar "y" (x :: avoid)
        in CKappa (y, unfoldType (TSigma (x, ClassSort, TProd (TIn (FVar x, domain),
             TEq (Fn ("ValOf", [f, FVar x]), FVar y))))) end
    | Fn ("pr", [tag, graph]) =>
        let val a = freshVar "_a" (unionVars (freeVarsTerm tag) (freeVarsTerm graph))
        in CKappa (a, unfoldType (TIn (Fn ("TaggedElement", [FVar a, tag]), graph))) end
    | Fn (f, args) => Fn (f, List.map unfoldTerm args)
    | CKappa (x, phi) => CKappa (x, unfoldType phi)
    | CEps (x, phi) => CEps (x, unfoldType phi)
    | CIota (x, phi) => CIota (x, unfoldType phi)
    | CSingleton a => CSingleton (unfoldTerm a)
    | CUPair (a, b) => CUPair (unfoldTerm a, unfoldTerm b)
    | CDOPair (a, b) => CDOPair (unfoldTerm a, unfoldTerm b)
    | CBinUnion (a, b) => CBinUnion (unfoldTerm a, unfoldTerm b)
    | CBinInter (a, b) => CBinInter (unfoldTerm a, unfoldTerm b)
    | CUnion a => CUnion (unfoldTerm a)
    | CInter a => CInter (unfoldTerm a)
    | CPower a => CPower (unfoldTerm a)
    | Const _ => t
    | BVar _ => t
    | FVar _ => t
    | COmega => t
    | COn => t

  (* The formula that z in K stands for, if K is defined by its members. The memberships in it are
     memberships in smaller terms, so unfolding them ends. *)
  and memberFormula (z: Term, class: Term) : Type option =
    let val y = freshVar "_y" (unionVars (freeVarsTerm z) (freeVarsTerm class))
    in
      case class of
        CBinUnion (a, b) => SOME (TOr (TIn (z, a), TIn (z, b)))
      | CBinInter (a, b) => SOME (TProd (TIn (z, a), TIn (z, b)))
      | CSingleton a => SOME (TProd (TSet a, TEq (z, a)))
      | CUPair (a, b) => SOME (TProd (TSet z, TOr (TEq (z, a), TEq (z, b))))
      | CUnion a => SOME (TSigma (y, ClassSort, TProd (TIn (FVar y, a), TIn (z, FVar y))))
      | CInter a => SOME (TProd (TSet z, TPi (y, ClassSort, TArrow (TIn (FVar y, a), TIn (z, FVar y)))))
      | CPower a => SOME (TProd (TSet z, TSub (z, a)))
      | _ => NONE
    end

  (* What a predicate is defined as, one step; NONE for the connectives and the primitive formulas.
     The formulas are those of the theory files, with their order of conjuncts and quantifiers. *)
  and predicateDefinition (ty: Type) : Type option =
    let
      fun class (x, body) = TPi (x, ClassSort, body)
      fun some (x, body) = TSigma (x, ClassSort, body)
      fun away base terms = freshVar base (List.concat (List.map freeVarsTerm terms))
      fun edge f x y = TIn (CDOPair (FVar x, FVar y), f)
      fun injective f =
        let val x = away "_x" [f] and u = away "_u" [f] and y = away "_y" [f]
        in class (y, class (x, class (u, TArrow (edge f x y, TArrow (edge f u y, TEq (FVar x, FVar u)))))) end
    in
      case ty of
        TNeg a => SOME (TArrow (a, TBottom))
      | TIff (a, b) => SOME (TProd (TArrow (a, b), TArrow (b, a)))
      | TProper a => SOME (TNeg (TSet a))
      | TSub (a, b) =>
          let val z = away "_z" [a, b] in SOME (class (z, TArrow (TIn (FVar z, a), TIn (FVar z, b)))) end
      | TTrans a =>
          let val y = away "_y" [a] in SOME (class (y, TArrow (TIn (FVar y, a), TSub (FVar y, a)))) end
      | TOrd a =>
          let val y = away "_y" [a]
          in SOME (TProd (TTrans a, class (y, TArrow (TIn (FVar y, a), TTrans (FVar y))))) end
      | TInd a => SOME (TProd (TIn (CEmpty, a), successorClosure a))
      | TLimitOrd a => SOME (TProd (TOrd a, successorClosure a))
      | TNonemptyLimitOrd a => SOME (TProd (TLimitOrd a, TNeg (TEq (a, CEmpty))))
      | TFamily (r, f, g, NONE) =>
          let val df = Fn ("Dom", [f]) and dg = Fn ("Dom", [g])
          in SOME (TProd (TEq (df, dg), TFamily (r, f, g, SOME (CBinInter (df, dg))))) end
      | TFamily (r, f, g, SOME domain) =>
          let val i = away "x" [f, g, domain]
              val fi = Fn ("ValOf", [f, FVar i]) and gi = Fn ("ValOf", [g, FVar i])
              val compare = case r of FamilyEqual => TEq (fi, gi) | FamilyMember => TIn (fi, gi)
          in SOME (class (i, TArrow (TIn (FVar i, domain), compare))) end
      | THereditary u =>
          let val b = away "_B" [u] and x = away "_X" [u]
          in SOME (class (b, class (x,
               TArrow (TProd (TSub (FVar b, FVar x), TIn (FVar x, u)), TIn (FVar b, u))))) end
      | TPowerful u =>
          let val b = away "_B" [u]
          in SOME (class (b, TArrow (TIn (FVar b, u), TIn (CPower (FVar b), u)))) end
      | TPairful u =>
          let val a = away "_A" [u] and b = away "_B" [u]
          in SOME (class (a, class (b,
               TArrow (TProd (TIn (FVar a, u), TIn (FVar b, u)), TIn (CUPair (FVar a, FVar b), u))))) end
      | TTight u =>
          let val b = away "_B" [u]
          in SOME (class (b, TArrow (TSub (FVar b, u),
               TIff (TNeg (TIn (FVar b, u)), TNeg (TCardLess (FVar b, u)))))) end
      | TClassPreuniverse u =>
          SOME (TProd (TTrans u, TProd (THereditary u, TProd (TPowerful u, TProd (TPairful u, TTight u)))))
      | TClassUniverse u => SOME (TProd (TIn (COmega, u), TClassPreuniverse u))
      | TUniverse u => SOME (TProd (TClassUniverse u, TSet u))
      | TFunc (f, a, b) =>
          let
            val avoid = [f, a, b]
            val x = away "_x" avoid and y = away "_y" avoid and z = away "_z" avoid and p = away "_p" avoid
            val single = class (x, class (y, class (z,
              TArrow (TProd (edge f x y, edge f x z), TEq (FVar y, FVar z)))))
            val pairs = class (p, TArrow (TIn (FVar p, f),
              some (x, TProd (TIn (FVar x, a),
                some (y, TProd (TIn (FVar y, b), TEq (FVar p, CDOPair (FVar x, FVar y))))))))
            val total = class (x, TArrow (TIn (FVar x, a), some (y, TProd (TIn (FVar y, b), edge f x y))))
          in SOME (TProd (single, TProd (pairs, total))) end
      | TInjective (f, a, b) =>
          SOME (TProd (TFunc (f, a, b), TProd (TFunc (f, Fn ("Dom", [f]), CUniv), injective f)))
      | TCardLessEq (a, b) =>
          let val g = away "_g" [a, b]
          in SOME (some (g, TProd (TFunc (FVar g, a, b), injective (FVar g)))) end
      | TCardLess (a, b) => SOME (TNeg (TCardLessEq (b, a)))
      | _ => NONE
    end

  and unfoldType (ty: Type) : Type =
    case predicateDefinition ty of
      SOME definition => unfoldType definition
    | NONE =>
        case ty of
          TIn (z, class) =>
            let val class' = unfoldTerm class
            in case memberFormula (z, class') of
                 SOME phi => unfoldType phi
               | NONE => TIn (unfoldTerm z, class')
            end
        | TEq (a, b) => TEq (unfoldTerm a, unfoldTerm b)
        | TSet a => TSet (unfoldTerm a)
        | TArrow (a, b) => TArrow (unfoldType a, unfoldType b)
        | TProd (a, b) => TProd (unfoldType a, unfoldType b)
        | TOr (a, b) => TOr (unfoldType a, unfoldType b)
        | TPi (x, s, body) => TPi (x, s, unfoldType body)
        | TSigma (x, s, body) => TSigma (x, s, unfoldType body)
        | _ => ty   (* TProp, TBottom, TTop *)

  (* Sound Alpha-Equivalence on Terms and Types *)
  fun alphaEqTerm (t1: Term, t2: Term) : bool =
    case (t1, t2) of
      (Const c1, Const c2) => c1 = c2
    | (BVar i1, BVar i2) => i1 = i2
    | (FVar x1, FVar x2) => x1 = x2
    | (Fn (f1, a1), Fn (f2, a2)) =>
        f1 = f2 andalso List.length a1 = List.length a2 andalso
        ListPair.all alphaEqTerm (a1, a2)
    | (CKappa (x1, p1), CKappa (x2, p2)) =>
        let val z = freshVar "_alpha" (unionVars [x1, x2] (unionVars (freeVarsType p1) (freeVarsType p2)))
        in alphaEqType (substTermInType x1 (FVar z) p1, substTermInType x2 (FVar z) p2) end
    | (CEps (x1, p1), CEps (x2, p2)) =>
        let val z = freshVar "_alpha" (unionVars [x1, x2] (unionVars (freeVarsType p1) (freeVarsType p2)))
        in alphaEqType (substTermInType x1 (FVar z) p1, substTermInType x2 (FVar z) p2) end
    | (CIota (x1, p1), CIota (x2, p2)) =>
        let val z = freshVar "_alpha" (unionVars [x1, x2] (unionVars (freeVarsType p1) (freeVarsType p2)))
        in alphaEqType (substTermInType x1 (FVar z) p1, substTermInType x2 (FVar z) p2) end
    | (CEmpty, CEmpty) => true
    | (CUniv, CUniv) => true
    | (CSingleton a1, CSingleton a2) => alphaEqTerm (a1, a2)
    | (CUPair (a1, b1), CUPair (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (COPair (a1, b1), COPair (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (CDOPair (a1, b1), CDOPair (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (CPr1 p1, CPr1 p2) => alphaEqTerm (p1, p2)
    | (CPr2 p1, CPr2 p2) => alphaEqTerm (p1, p2)
    | (CBinUnion (a1, b1), CBinUnion (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (CBinInter (a1, b1), CBinInter (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (CDiff (a1, b1), CDiff (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (CUnion a1, CUnion a2) => alphaEqTerm (a1, a2)
    | (CInter a1, CInter a2) => alphaEqTerm (a1, a2)
    | (CPower a1, CPower a2) => alphaEqTerm (a1, a2)
    | (CSucc a1, CSucc a2) => alphaEqTerm (a1, a2)
    | (COmega, COmega) => true
    | (COn, COn) => true
    | _ => false

  and alphaEqType (t1: Type, t2: Type) : bool =
    case (t1, t2) of
      (TProp, TProp) => true
    | (TIn (x1, y1), TIn (x2, y2)) => alphaEqTerm (x1, x2) andalso alphaEqTerm (y1, y2)
    | (TEq (x1, y1), TEq (x2, y2)) => alphaEqTerm (x1, x2) andalso alphaEqTerm (y1, y2)
    | (TSet x1, TSet x2) => alphaEqTerm (x1, x2)
    | (TSub (x1, y1), TSub (x2, y2)) => alphaEqTerm (x1, x2) andalso alphaEqTerm (y1, y2)
    | (TProper x1, TProper x2) => alphaEqTerm (x1, x2)
    | (TTrans x1, TTrans x2) => alphaEqTerm (x1, x2)
    | (TOrd x1, TOrd x2) => alphaEqTerm (x1, x2)
    | (TLimitOrd x1, TLimitOrd x2) => alphaEqTerm (x1, x2)
    | (TNonemptyLimitOrd x1, TNonemptyLimitOrd x2) => alphaEqTerm (x1, x2)
    | (TClassPreuniverse x1, TClassPreuniverse x2) => alphaEqTerm (x1, x2)
    | (TFamily (r,f,g,d), TFamily (s,h,k,e)) =>
        r = s andalso ListPair.allEq alphaEqTerm (familyArgs f g d, familyArgs h k e)
    | (TInd x1, TInd x2) => alphaEqTerm (x1, x2)
    | (THereditary x1, THereditary x2) => alphaEqTerm (x1, x2)
    | (TPowerful x1, TPowerful x2) => alphaEqTerm (x1, x2)
    | (TPairful x1, TPairful x2) => alphaEqTerm (x1, x2)
    | (TTight x1, TTight x2) => alphaEqTerm (x1, x2)
    | (TCardLess (a1, b1), TCardLess (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (TCardLessEq (a1, b1), TCardLessEq (a2, b2)) => alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (TClassUniverse x1, TClassUniverse x2) => alphaEqTerm (x1, x2)
    | (TUniverse x1, TUniverse x2) => alphaEqTerm (x1, x2)
    | (TFunc (f1, a1, b1), TFunc (f2, a2, b2)) =>
        alphaEqTerm (f1, f2) andalso alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (TInjective (f1, a1, b1), TInjective (f2, a2, b2)) =>
        alphaEqTerm (f1, f2) andalso alphaEqTerm (a1, a2) andalso alphaEqTerm (b1, b2)
    | (TArrow (a1, b1), TArrow (a2, b2)) => alphaEqType (a1, a2) andalso alphaEqType (b1, b2)
    | (TProd (a1, b1), TProd (a2, b2)) => alphaEqType (a1, a2) andalso alphaEqType (b1, b2)
    | (TOr (a1, b1), TOr (a2, b2)) => alphaEqType (a1, a2) andalso alphaEqType (b1, b2)
    | (TBottom, TBottom) => true
    | (TTop, TTop) => true
    | (TNeg a1, TNeg a2) => alphaEqType (a1, a2)
    | (TIff (a1, b1), TIff (a2, b2)) => alphaEqType (a1, a2) andalso alphaEqType (b1, b2)
    | (TPi (x1, s1, b1), TPi (x2, s2, b2)) =>
        s1 = s2 andalso
        let val z = freshVar "_alpha" (unionVars [x1, x2] (unionVars (freeVarsType b1) (freeVarsType b2)))
        in alphaEqType (substTermInType x1 (FVar z) b1, substTermInType x2 (FVar z) b2) end
    | (TSigma (x1, s1, b1), TSigma (x2, s2, b2)) =>
        s1 = s2 andalso
        let val z = freshVar "_alpha" (unionVars [x1, x2] (unionVars (freeVarsType b1) (freeVarsType b2)))
        in alphaEqType (substTermInType x1 (FVar z) b1, substTermInType x2 (FVar z) b2) end
    | _ => false

  (* Definitional + Alpha Equivalence *)
  fun convType (t1: Type, t2: Type) : bool =
    alphaEqType (t1, t2) orelse alphaEqType (unfoldType t1, unfoldType t2)

  (* Syntactic / Alpha equality for types (fixing the bound-variable bug) *)
  fun eqType (t1: Type, t2: Type) : bool =
    alphaEqType (t1, t2)

  (* ========================================================================= *)
  (* NBG Predicativity Checker (Stage I vs Stage II)                           *)
  (* ========================================================================= *)

  (* In pure NBG (Stage I), a comprehension formula phi(x) is predicative iff  *)
  (* all quantified variables inside phi(x) have type SetSort (no ClassSort).  *)
  fun isPredicativeTerm (t: Term) : bool =
    case t of
      Const _ => true
    | BVar _ => true
    | FVar _ => true
    | Fn (_, args) => List.all isPredicativeTerm args
    | CKappa (_, phi) => isPredicativeFormula phi
    | CEps (_, phi) => isPredicativeFormula phi
    | CIota (_, phi) => isPredicativeFormula phi
    | CEmpty => true
    | CUniv => true
    | CSingleton a => isPredicativeTerm a
    | CUPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | COPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CDOPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CPr1 p => isPredicativeTerm p
    | CPr2 p => isPredicativeTerm p
    | CBinUnion (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CBinInter (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CDiff (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | CUnion a => isPredicativeTerm a
    | CInter a => isPredicativeTerm a
    | CPower a => isPredicativeTerm a
    | CSucc a => isPredicativeTerm a
    | COmega => true
    | COn => true

  and isPredicativeFormula (ty: Type) : bool =
    case ty of
      TProp => true
    | TIn (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TEq (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TSet a => isPredicativeTerm a
    | TSub (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TProper _ => false (* isProper(X) unfolds to ~isSet(X) which quantifies over ClassSort *)
    | TTrans a => isPredicativeTerm a
    | TOrd a => isPredicativeTerm a
    | TLimitOrd a => isPredicativeTerm a
    | TNonemptyLimitOrd a => isPredicativeTerm a
    | TClassPreuniverse _ => false
    | TFamily (_,f,g,d) => List.all isPredicativeTerm (familyArgs f g d)
    | TInd a => isPredicativeTerm a
    | THereditary _ => false
    | TPowerful _ => false
    | TPairful _ => false
    | TTight _ => false
    | TCardLess (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TCardLessEq (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | TClassUniverse _ => false
    | TUniverse _ => false
    | TFunc (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | TInjective (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | TArrow (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TProd (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TOr (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TBottom => true
    | TTop => true
    | TNeg a => isPredicativeFormula a
    | TIff (a, b) => isPredicativeFormula a andalso isPredicativeFormula b
    | TPi (_, SetSort, body) => isPredicativeFormula body
    | TPi (_, ClassSort, _) => false
    | TSigma (_, SetSort, body) => isPredicativeFormula body
    | TSigma (_, ClassSort, _) => false

  (* Context lookup *)
  fun lookup (ctx: Context, x: string) : Type option =
    case List.find (fn (k, _) => k = x) ctx of
      SOME (_, ty) => SOME ty
    | NONE => NONE

  (* ========================================================================= *)
  (* NBG Axiomatic Basis                                                       *)
  (* ========================================================================= *)

  val axExtensionality : Type =
    TPi ("X", ClassSort,
      TPi ("Y", ClassSort,
        TArrow (
          TPi ("z", SetSort,
            TProd (
              TArrow (TIn (FVar "z", FVar "X"), TIn (FVar "z", FVar "Y")),
              TArrow (TIn (FVar "z", FVar "Y"), TIn (FVar "z", FVar "X"))
            )
          ),
          TEq (FVar "X", FVar "Y")
        )
      )
    )

  val axFoundation : Type =
    TPi ("X", ClassSort,
      TArrow (
        TSigma ("x", SetSort, TIn (FVar "x", FVar "X")),
        TSigma ("y", SetSort,
          TProd (
            TIn (FVar "y", FVar "X"),
            TPi ("z", SetSort,
              TArrow (
                TProd (TIn (FVar "z", FVar "y"), TIn (FVar "z", FVar "X")),
                TBottom
              )
            )
          )
        )
      )
    )

  val axUnion : Type =
    TPi ("x", SetSort,
      TArrow (TSet (FVar "x"), TSet (CUnion (FVar "x")))
    )

  val axPower : Type =
    TPi ("x", SetSort,
      TArrow (TSet (FVar "x"), TSet (CPower (FVar "x")))
    )

  val axInfinity : Type =
    TProd (TSet COmega, TInd COmega)

  val axDOPairSet : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TProd (TSet (FVar "x"), TSet (FVar "y")),
          TSet (CDOPair (FVar "x", FVar "y"))
        )
      )
    )

  val axDOPairSwapSet : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TSet (CDOPair (FVar "x", FVar "y")),
          TSet (CDOPair (FVar "y", FVar "x"))
        )
      )
    )

  (* The postulates a proof expression may cite. Each stands for a theorem of the MKTD3 library:
     proof_expression_to_pedestal.ML gives its proof and checks it when it is loaded. *)
  val initialNBGContext : Context = [
    ("axm_extensionality", axExtensionality),
    ("pst_foundation", axFoundation),
    ("pst_union", axUnion),
    ("pst_power", axPower),
    ("pst_infinity", axInfinity),
    ("pst_dunaev_pair_set", axDOPairSet),
    ("pst_dunaev_pair_swap_set", axDOPairSwapSet)
  ]

  (* Extensible axiom registry for subsequent foundational modules *)
  val dynamicNBGAxioms : Context ref = ref []
  fun registerAxiom (name: string, ty: Type) : unit =
    dynamicNBGAxioms := (name, ty) :: (!dynamicNBGAxioms)

  (* ========================================================================= *)
  (* Sort Verification: SetSort vs ClassSort Guard for Quantifiers             *)
  (* ========================================================================= *)

  type SortContext = (string * Sort) list

  fun lookupSort (sctx: SortContext, x: string) : Sort option =
    case List.find (fn (k, _) => k = x) sctx of
      SOME (_, s) => SOME s
    | NONE => NONE

  fun hypProvesSet (hypTy: Type) (t: Term) : bool =
    let
      val ut = unfoldTerm t
    in
      case hypTy of
        TSet s => alphaEqTerm (t, s) orelse alphaEqTerm (ut, unfoldTerm s)
      | TIn (s, _) => alphaEqTerm (t, s) orelse alphaEqTerm (ut, unfoldTerm s)
      | TSub (s, CEmpty) => alphaEqTerm (t, s) orelse alphaEqTerm (ut, unfoldTerm s)
      | TSub (s, COmega) => alphaEqTerm (t, s) orelse alphaEqTerm (ut, unfoldTerm s)
      | TProd (a, b) => hypProvesSet a t orelse hypProvesSet b t
      | _ => false
    end

  fun ctxProvesSet (ctx: Context) (t: Term) : bool =
    List.exists (fn (_, hTy) => hypProvesSet hTy t orelse hypProvesSet (unfoldType hTy) t) ctx

  (* Dunaev tagged ordered pairs [A, B]_D = mark(A, 1) u mark(B, 2) are
     well-formed class expressions for arbitrary classes A, B : ClassSort.
     Wait: [a, b]_D is guaranteed to be a set (isKnownSetTerm) when both
     components a and b are known sets; use isWellFormedClassDOPair
     when checking general class-level tagged pair well-formedness. *)
  fun isWellFormedClassDOPair (_: Term, _: Term) : bool = true

  fun isKnownSetTerm (sctx: SortContext) (ctx: Context) (t: Term) : bool =
    if ctxProvesSet ctx t then true
    else
      case t of
        CEmpty => true
      | COmega => true
      | CUniv => false
      | COn => false
      | CKappa _ => false
      | FVar v =>
          (case lookupSort (sctx, v) of
            SOME SetSort => true
          | SOME ClassSort => false
          | NONE => false)
      | CSingleton a => isKnownSetTerm sctx ctx a
      | CUPair (a, b) => isKnownSetTerm sctx ctx a andalso isKnownSetTerm sctx ctx b
      | COPair (a, b) => isKnownSetTerm sctx ctx a andalso isKnownSetTerm sctx ctx b
      | CDOPair (a, b) => isKnownSetTerm sctx ctx a andalso isKnownSetTerm sctx ctx b
      | CPower a => isKnownSetTerm sctx ctx a
      | CUnion a => isKnownSetTerm sctx ctx a
      | CSucc a => isKnownSetTerm sctx ctx a
      | CBinInter (a, b) => isKnownSetTerm sctx ctx a orelse isKnownSetTerm sctx ctx b
      | CBinUnion (a, b) => isKnownSetTerm sctx ctx a andalso isKnownSetTerm sctx ctx b
      | CDiff (a, _) => isKnownSetTerm sctx ctx a
      | _ => false

  (* ========================================================================= *)
  (* Type Checker (Parameterized by TheoryLevel: Stage I NBG vs Stage II MK)   *)
  (* ========================================================================= *)

  fun typeCheckWithSortAndTheory (theory: TheoryLevel) (sctx: SortContext) (ctx: Context) (e: Expr) : Type =
    let
      fun tc curSctx curCtx expr = typeCheckWithSortAndTheory theory curSctx curCtx expr
    in
    case e of
      EVar x =>
        (case lookup (ctx, x) of
          SOME ty => ty
        | NONE => raise TypeError ("Unbound hypothesis/variable: " ^ x))

    | EAxiom (name, ty) =>
        (case lookup (ctx, name) of
          SOME expected =>
            if convType (ty, expected) then ty
            else raise TypeError ("Axiom '" ^ name ^ "' type mismatch with context:\n  Expected: " ^
                                  typeToString expected ^ "\n  Claimed:  " ^ typeToString ty)
        | NONE =>
            (case lookup (initialNBGContext @ (!dynamicNBGAxioms), name) of
              SOME expected =>
                if convType (ty, expected) then ty
                else raise TypeError ("Axiom '" ^ name ^ "' type mismatch with initialNBGContext:\n  Expected: " ^
                                      typeToString expected ^ "\n  Claimed:  " ^ typeToString ty)
            | NONE =>
                raise TypeError ("Unverified axiom '" ^ name ^ "' is not present in context or initialNBGContext")))

    | EUnit => TTop

    | ELam (x, argTy, body) =>
        let
          val bodyTy = tc sctx ((x, argTy) :: ctx) body
        in
          TArrow (argTy, bodyTy)
        end

    | EApp (f, arg) =>
        let
          val fTy = tc sctx ctx f
          val argTy = tc sctx ctx arg
        in
          case fTy of
            TArrow (expected, res) =>
              if convType (expected, argTy) then res
              else raise TypeError ("Type mismatch in application:\n  Expected: " ^
                                   typeToString expected ^ "\n  Actual:   " ^
                                   typeToString argTy)
          | TNeg expected =>
              if convType (expected, argTy) then TBottom
              else raise TypeError ("Type mismatch in negation application:\n  Expected: " ^
                                   typeToString expected ^ "\n  Actual:   " ^
                                   typeToString argTy)
          | _ => raise TypeError ("Attempt to apply non-function/implication: " ^ typeToString fTy)
        end

    | EPair (e1, e2) =>
        let
          val t1 = tc sctx ctx e1
          val t2 = tc sctx ctx e2
        in
          TProd (t1, t2)
        end

    | EFst e1 =>
        (case tc sctx ctx e1 of
          TProd (t1, _) => t1
        | TIff (t1, t2) => TArrow (t1, t2)
        | ty => raise TypeError ("EFst expects product/conjunction type, got: " ^ typeToString ty))

    | ESnd e1 =>
        (case tc sctx ctx e1 of
          TProd (_, t2) => t2
        | TIff (t1, t2) => TArrow (t2, t1)
        | ty => raise TypeError ("ESnd expects product/conjunction type, got: " ^ typeToString ty))

    | EInl (e1, rightTy) =>
        let
          val leftTy = tc sctx ctx e1
        in
          TOr (leftTy, rightTy)
        end

    | EInr (e1, leftTy) =>
        let
          val rightTy = tc sctx ctx e1
        in
          TOr (leftTy, rightTy)
        end

    | ECase (scrut, x1, e1, x2, e2) =>
        (case tc sctx ctx scrut of
          TOr (t1, t2) =>
            let
              val res1 = tc sctx ((x1, t1) :: ctx) e1
              val res2 = tc sctx ((x2, t2) :: ctx) e2
            in
              if convType (res1, res2) then res1
              else raise TypeError ("Branch type mismatch in case analysis:\n  Left:  " ^
                                   typeToString res1 ^ "\n  Right: " ^ typeToString res2)
            end
        | ty => raise TypeError ("ECase expects sum/disjunction type, got: " ^ typeToString ty))

    | EAbort (e1, targetTy) =>
        (case tc sctx ctx e1 of
          TBottom => targetTy
        | ty => raise TypeError ("EAbort expects contradiction (_|_), got: " ^ typeToString ty))

    | EDNE (e1, targetTy) =>
        let
          val ty = tc sctx ctx e1
          val expected1 = TArrow (TArrow (targetTy, TBottom), TBottom)
          val expected2 = TNeg (TNeg targetTy)
        in
          if convType (ty, expected1) orelse convType (ty, expected2) then targetTy
          else raise TypeError ("EDNE expects double negation of " ^ typeToString targetTy ^
                                ", got: " ^ typeToString ty)
        end

    | ELEM targetTy =>
        TOr (targetTy, TArrow (targetTy, TBottom))

    | EIffIntro (eLR, eRL) =>
        let
          val tLR = tc sctx ctx eLR
          val tRL = tc sctx ctx eRL
        in
          case (tLR, tRL) of
            (TArrow (a1, b1), TArrow (b2, a2)) =>
              if convType (a1, a2) andalso convType (b1, b2) then TIff (a1, b1)
              else raise TypeError ("EIffIntro directional mismatch: " ^
                                    typeToString tLR ^ " vs " ^ typeToString tRL)
          | _ => raise TypeError ("EIffIntro expects two implications, got: " ^
                                  typeToString tLR ^ " and " ^ typeToString tRL)
        end

    | EIffElimL e1 =>
        (case tc sctx ctx e1 of
          TIff (a, b) => TArrow (a, b)
        | TProd (TArrow (a, b), _) => TArrow (a, b)
        | ty => raise TypeError ("EIffElimL expects biconditional, got: " ^ typeToString ty))

    | EIffElimR e1 =>
        (case tc sctx ctx e1 of
          TIff (a, b) => TArrow (b, a)
        | TProd (_, TArrow (b, a)) => TArrow (b, a)
        | ty => raise TypeError ("EIffElimR expects biconditional, got: " ^ typeToString ty))

    (* Universal Introduction: /\(x:Sort). body *)
    (* Eigenvariable condition: x must NOT occur free in any active hypothesis of body *)
    | ETLam (x, s, body) =>
        let
          val activeFVs = activeContextVars ctx (freeExprVars body)
        in
          if member x activeFVs then
            raise TypeError ("Eigenvariable freshness violation in ETLam: variable '" ^ x ^
                             "' occurs free in open hypotheses")
          else
            let
              val bodyTy = tc ((x, s) :: sctx) ctx body
            in
              TPi (x, s, bodyTy)
            end
        end

    (* Universal Elimination: f [t] *)
    | ETApp (f, t) =>
        (case tc sctx ctx f of
          TPi (x, s, bodyTy) =>
            let
              val _ =
                case s of
                  SetSort =>
                    if isKnownSetTerm sctx ctx t then ()
                    else raise TypeError ("Sort violation in ETApp: cannot instantiate SetSort quantifier 'forall " ^
                                          x ^ ":Set' with ClassSort term '" ^ termToString t ^
                                          "' without isSet(" ^ termToString t ^ ") proof in context")
                | ClassSort => ()
            in
              substTermInType x t bodyTy
            end
        | ty => raise TypeError ("ETApp expects universal (TPi) type, got: " ^ typeToString ty))

    (* Existential Introduction: pack <witnessTerm, proofExpr> as TSigma(x, s, bodyTy) *)
    | EPack (witness, prf, targetSigma) =>
        (case targetSigma of
          TSigma (x, s, bodyTy) =>
            let
              val _ =
                case s of
                  SetSort =>
                    if isKnownSetTerm sctx ctx witness then ()
                    else raise TypeError ("Sort violation in EPack: cannot pack ClassSort witness '" ^
                                          termToString witness ^ "' into SetSort existential 'exists " ^
                                          x ^ ":Set' without isSet(" ^ termToString witness ^ ") proof in context")
                | ClassSort => ()
              val expected = substTermInType x witness bodyTy
              val actual = tc sctx ctx prf
            in
              if convType (expected, actual) then targetSigma
              else raise TypeError ("EPack witness proof mismatch:\n  Expected: " ^
                                    typeToString expected ^ "\n  Actual:   " ^
                                    typeToString actual)
            end
        | _ => raise TypeError ("EPack target annotation must be TSigma, got: " ^ typeToString targetSigma))

    (* Existential Elimination: unpack e1 as <witnessVar, hypName> in e2 *)
    (* Eigenvariable condition: witnessVar must not occur free in active ctx of e2 or in result type *)
    | EUnpack (e1, witnessVar, hypName, e2) =>
        (case tc sctx ctx e1 of
          TSigma (x, s, bodyTy) =>
            let
              val activeFVs = activeContextVars ctx (removeVar hypName (freeExprVars e2))
            in
              if member witnessVar activeFVs then
                raise TypeError ("Eigenvariable violation in EUnpack: '" ^ witnessVar ^
                                 "' is free in open hypotheses")
              else
                let
                  val openedTy = substTermInType x (FVar witnessVar) bodyTy
                  val resTy = tc ((witnessVar, s) :: sctx) ((hypName, openedTy) :: ctx) e2
                in
                  if member witnessVar (freeVarsType resTy) then
                    raise TypeError ("Eigenvariable escape in EUnpack: witness variable '" ^
                                     witnessVar ^ "' escapes into result type " ^ typeToString resTy)
                  else resTy
                end
            end
        | ty => raise TypeError ("EUnpack expects existential (TSigma) type, got: " ^ typeToString ty))

    (* Equality Rules *)
    | ERefl t => TEq (t, t)

    | ESym e1 =>
        (case tc sctx ctx e1 of
          TEq (t1, t2) => TEq (t2, t1)
        | ty => raise TypeError ("ESym expects equality TEq, got: " ^ typeToString ty))

    | ETrans (e1, e2) =>
        (case (tc sctx ctx e1, tc sctx ctx e2) of
          (TEq (t1, t2), TEq (t2', t3)) =>
            if alphaEqTerm (t2, t2') orelse alphaEqTerm (unfoldTerm t2, unfoldTerm t2') then
              TEq (t1, t3)
            else raise TypeError ("ETrans middle term mismatch: " ^
                                  termToString t2 ^ " vs " ^ termToString t2')
        | (ty1, ty2) => raise TypeError ("ETrans expects two equalities, got: " ^
                                         typeToString ty1 ^ " and " ^ typeToString ty2))

    | ERewrite (eqPrf, x, templateTy, basePrf) =>
        (case tc sctx ctx eqPrf of
          TEq (t1, t2) =>
            let
              val expectedBase = substTermInType x t1 templateTy
              val actualBase = tc sctx ctx basePrf
            in
              if convType (expectedBase, actualBase) then
                substTermInType x t2 templateTy
              else
                raise TypeError ("ERewrite base proof mismatch:\n  Expected: " ^
                                 typeToString expectedBase ^ "\n  Actual:   " ^
                                 typeToString actualBase)
            end
        | ty => raise TypeError ("ERewrite expects equality proof as first argument, got: " ^ typeToString ty))

    | EUnfold (e1, targetTy) =>
        let
          val actualTy = tc sctx ctx e1
        in
          if convType (actualTy, targetTy) then targetTy
          else raise TypeError ("EUnfold conversion failed:\n  From: " ^
                                typeToString actualTy ^ "\n  To:   " ^ typeToString targetTy)
        end

    | EFold (e1, targetTy) =>
        let
          val actualTy = tc sctx ctx e1
        in
          if convType (actualTy, targetTy) then targetTy
          else raise TypeError ("EFold conversion failed:\n  From: " ^
                                typeToString actualTy ^ "\n  To:   " ^ typeToString targetTy)
        end

    (* Pedestal-Checked NBG Comprehension Axiom Schema:                          *)
    (*   z in { x | phi(x) } <-> (isSet(z) /\ phi[x := z])                       *)
    | EAxCompr (x, phi, z) =>
        let
          val _ =
            case theory of
              NBG_Predicative =>
                if isPredicativeFormula phi then ()
                else raise TypeError ("NBG Predicative Comprehension violation: formula '" ^
                                      typeToString phi ^
                                      "' quantifies over ClassSort (requires MK_Impredicative mode)")
            | _ => ()
          val kappa = CKappa (x, phi)
          val lhs = TIn (z, kappa)
          val rhs = TProd (TSet z, substTermInType x z phi)
        in
          TProd (TArrow (lhs, rhs), TArrow (rhs, lhs))
        end

    | EAxExt (a, b) =>
        let
          val z = freshVar "_z" (unionVars (freeVarsTerm a) (freeVarsTerm b))
        in
          TArrow (
            TPi (z, SetSort,
              TProd (
                TArrow (TIn (FVar z, a), TIn (FVar z, b)),
                TArrow (TIn (FVar z, b), TIn (FVar z, a))
              )
            ),
            TEq (a, b)
          )
        end

    | EAxSetDef t =>
        let
          val y = freshVar "_Y" (freeVarsTerm t)
          val lhs = TSet t
          val rhs = TSigma (y, ClassSort, TIn (t, FVar y))
        in
          TProd (TArrow (lhs, rhs), TArrow (rhs, lhs))
        end

    | EAxHeredity (x, y) =>
        TArrow (TIn (x, y), TSet x)

    | EAxPairing (a, b) =>
        let
          val z = freshVar "_z" (unionVars (freeVarsTerm a) (freeVarsTerm b))
          val up = CUPair (a, b)
          val memEqv =
            TPi (z, SetSort,
              TProd (
                TArrow (TIn (FVar z, up), TOr (TEq (FVar z, a), TEq (FVar z, b))),
                TArrow (TOr (TEq (FVar z, a), TEq (FVar z, b)), TIn (FVar z, up))
              )
            )
        in
          TArrow (TProd (TSet a, TSet b), TProd (TSet up, memEqv))
        end

    | EAxUnion a =>
        TArrow (TSet a, TSet (CUnion a))

    | EAxPower a =>
        TArrow (TSet a, TSet (CPower a))

    | EAxInfinity =>
        axInfinity

    | EAxFoundation x =>
        substTermInType "X" x
          (TArrow (
            TSigma ("x", SetSort, TIn (FVar "x", FVar "X")),
            TSigma ("y", SetSort,
              TProd (
                TIn (FVar "y", FVar "X"),
                TPi ("z", SetSort,
                  TArrow (
                    TProd (TIn (FVar "z", FVar "y"), TIn (FVar "z", FVar "X")),
                    TBottom
                  )
                )
              )
            )
          ))

    | EAxLimitationOfSize x =>
        let
          val f = freshVar "_F" (freeVarsTerm x)
        in
          TIff (
            TProper x,
            TSigma (f, ClassSort, TInjective (FVar f, CUniv, x))
          )
        end

    | EAxGlobalChoice (x, phi) =>
        let
          val epsTerm = CEps (x, phi)
        in
          TArrow (
            TSigma (x, SetSort, phi),
            TProd (TSet epsTerm, substTermInType x epsTerm phi)
          )
        end

    | EAxGlobalChoiceExt (x, phi, psi) =>
        TArrow (
          TPi (x, SetSort, TIff (phi, psi)),
          TEq (CEps (x, phi), CEps (x, psi))
        )

    | EAxDOPairProj (a, b) =>
        let
          val p = CDOPair (a, b)
        in
          TProd (TEq (CPr1 p, a), TEq (CPr2 p, b))
        end
    end

  fun typeCheckWithTheory (theory: TheoryLevel) (ctx: Context) (e: Expr) : Type =
    typeCheckWithSortAndTheory theory [] ctx e

  (* Default typeCheck uses Stage I pure NBG predicative comprehension *)
  fun typeCheck (ctx: Context) (e: Expr) : Type =
    typeCheckWithTheory NBG_Predicative ctx e

  (* ========================================================================= *)
  (* Proof Size & Cut-Elimination / Proof Normalization                        *)
  (* ========================================================================= *)

  fun proofSize (e: Expr) : int =
    case e of
      EVar _ => 1
    | EAxiom _ => 1
    | EUnit => 1
    | ELam (_, _, b) => 1 + proofSize b
    | EApp (f, a) => 1 + proofSize f + proofSize a
    | EPair (a, b) => 1 + proofSize a + proofSize b
    | EFst a => 1 + proofSize a
    | ESnd a => 1 + proofSize a
    | EInl (a, _) => 1 + proofSize a
    | EInr (a, _) => 1 + proofSize a
    | ECase (s, _, e1, _, e2) => 1 + proofSize s + proofSize e1 + proofSize e2
    | EAbort (a, _) => 1 + proofSize a
    | EDNE (a, _) => 1 + proofSize a
    | ELEM _ => 1
    | EIffIntro (a, b) => 1 + proofSize a + proofSize b
    | EIffElimL a => 1 + proofSize a
    | EIffElimR a => 1 + proofSize a
    | ETLam (_, _, b) => 1 + proofSize b
    | ETApp (f, _) => 1 + proofSize f
    | EPack (_, a, _) => 1 + proofSize a
    | EUnpack (a, _, _, b) => 1 + proofSize a + proofSize b
    | ERefl _ => 1
    | ESym a => 1 + proofSize a
    | ETrans (a, b) => 1 + proofSize a + proofSize b
    | ERewrite (a, _, _, b) => 1 + proofSize a + proofSize b
    | EUnfold (a, _) => 1 + proofSize a
    | EFold (a, _) => 1 + proofSize a
    | EAxCompr _ => 1
    | EAxExt _ => 1
    | EAxSetDef _ => 1
    | EAxHeredity _ => 1
    | EAxPairing _ => 1
    | EAxUnion _ => 1
    | EAxPower _ => 1
    | EAxInfinity => 1
    | EAxFoundation _ => 1
    | EAxLimitationOfSize _ => 1
    | EAxGlobalChoice _ => 1
    | EAxGlobalChoiceExt _ => 1
    | EAxDOPairProj _ => 1

  fun substExpr (x: string) (rep: Expr) (target: Expr) : Expr =
    case target of
      EVar y => if x = y then rep else EVar y
    | EAxiom (n, ty) => EAxiom (n, ty)
    | EUnit => EUnit
    (* [WHY] Hypothesis binders are renamed when they would capture a free hypothesis of
       rep (the previous version captured).  substExpr is used only by normalizeExpr, whose
       result is re-checked, so a capture caused a false "subject reduction failure", never
       an unsound acceptance.  Term-variable binders (ETLam, EUnpack's witness) are not
       renamed: rep's free term variables would need a traversal of every constructor. *)
    | ELam (y, ty, b) =>
        if x = y then ELam (y, ty, b)
        else if member y (freeExprVars rep) andalso member x (freeExprVars b) then
          let val y' = freshVar y (freeExprVars rep @ freeExprVars b)
          in ELam (y', ty, substExpr x rep (substExpr y (EVar y') b)) end
        else ELam (y, ty, substExpr x rep b)
    | EApp (f, a) => EApp (substExpr x rep f, substExpr x rep a)
    | EPair (a, b) => EPair (substExpr x rep a, substExpr x rep b)
    | EFst a => EFst (substExpr x rep a)
    | ESnd a => ESnd (substExpr x rep a)
    | EInl (a, ty) => EInl (substExpr x rep a, ty)
    | EInr (a, ty) => EInr (substExpr x rep a, ty)
    | ECase (s, x1, e1, x2, e2) =>
        let
          fun branch (xi, ei) =
            if x = xi then (xi, ei)
            else if member xi (freeExprVars rep) andalso member x (freeExprVars ei) then
              let val xi' = freshVar xi (freeExprVars rep @ freeExprVars ei)
              in (xi', substExpr x rep (substExpr xi (EVar xi') ei)) end
            else (xi, substExpr x rep ei)
          val (x1', e1') = branch (x1, e1)
          val (x2', e2') = branch (x2, e2)
        in
          ECase (substExpr x rep s, x1', e1', x2', e2')
        end
    | EAbort (a, ty) => EAbort (substExpr x rep a, ty)
    | EDNE (a, ty) => EDNE (substExpr x rep a, ty)
    | ELEM ty => ELEM ty
    | EIffIntro (a, b) => EIffIntro (substExpr x rep a, substExpr x rep b)
    | EIffElimL a => EIffElimL (substExpr x rep a)
    | EIffElimR a => EIffElimR (substExpr x rep a)
    | ETLam (y, s, b) => ETLam (y, s, substExpr x rep b)
    | ETApp (f, t) => ETApp (substExpr x rep f, t)
    | EPack (t, a, ty) => EPack (t, substExpr x rep a, ty)
    | EUnpack (e1, v, h, e2) =>
        if x = h then EUnpack (substExpr x rep e1, v, h, e2)
        else if member h (freeExprVars rep) andalso member x (freeExprVars e2) then
          let val h' = freshVar h (freeExprVars rep @ freeExprVars e2)
          in EUnpack (substExpr x rep e1, v, h', substExpr x rep (substExpr h (EVar h') e2)) end
        else EUnpack (substExpr x rep e1, v, h, substExpr x rep e2)
    | ERefl t => ERefl t
    | ESym a => ESym (substExpr x rep a)
    | ETrans (a, b) => ETrans (substExpr x rep a, substExpr x rep b)
    | ERewrite (a, v, ty, b) => ERewrite (substExpr x rep a, v, ty, substExpr x rep b)
    | EUnfold (a, ty) => EUnfold (substExpr x rep a, ty)
    | EFold (a, ty) => EFold (substExpr x rep a, ty)
    | other => other

  fun substTermInExpr (x: string) (t: Term) (e: Expr) : Expr =
    case e of
      EVar y => EVar y
    | EAxiom (n, ty) => EAxiom (n, substTermInType x t ty)
    | EUnit => EUnit
    | ELam (y, ty, b) => ELam (y, substTermInType x t ty, substTermInExpr x t b)
    | EApp (f, a) => EApp (substTermInExpr x t f, substTermInExpr x t a)
    | EPair (a, b) => EPair (substTermInExpr x t a, substTermInExpr x t b)
    | EFst a => EFst (substTermInExpr x t a)
    | ESnd a => ESnd (substTermInExpr x t a)
    | EInl (a, ty) => EInl (substTermInExpr x t a, substTermInType x t ty)
    | EInr (a, ty) => EInr (substTermInExpr x t a, substTermInType x t ty)
    | ECase (s, x1, e1, x2, e2) =>
        ECase (substTermInExpr x t s, x1, substTermInExpr x t e1, x2, substTermInExpr x t e2)
    | EAbort (a, ty) => EAbort (substTermInExpr x t a, substTermInType x t ty)
    | EDNE (a, ty) => EDNE (substTermInExpr x t a, substTermInType x t ty)
    | ELEM ty => ELEM (substTermInType x t ty)
    | EIffIntro (a, b) => EIffIntro (substTermInExpr x t a, substTermInExpr x t b)
    | EIffElimL a => EIffElimL (substTermInExpr x t a)
    | EIffElimR a => EIffElimR (substTermInExpr x t a)
    | ETLam (y, s, b) => if x = y then ETLam (y, s, b) else ETLam (y, s, substTermInExpr x t b)
    | ETApp (f, argT) => ETApp (substTermInExpr x t f, substTermInTerm x t argT)
    | EPack (w, a, ty) => EPack (substTermInTerm x t w, substTermInExpr x t a, substTermInType x t ty)
    | EUnpack (e1, v, h, e2) =>
        EUnpack (
          substTermInExpr x t e1,
          v, h,
          if x = v then e2 else substTermInExpr x t e2
        )
    | ERefl argT => ERefl (substTermInTerm x t argT)
    | ESym a => ESym (substTermInExpr x t a)
    | ETrans (a, b) => ETrans (substTermInExpr x t a, substTermInExpr x t b)
    | ERewrite (a, v, ty, b) =>
        ERewrite (
          substTermInExpr x t a,
          v,
          (if x = v then ty else substTermInType x t ty),
          substTermInExpr x t b
        )
    | EUnfold (a, ty) => EUnfold (substTermInExpr x t a, substTermInType x t ty)
    | EFold (a, ty) => EFold (substTermInExpr x t a, substTermInType x t ty)
    | EAxCompr (v, phi, z) =>
        EAxCompr (v, (if x = v then phi else substTermInType x t phi), substTermInTerm x t z)
    | EAxExt (a, b) => EAxExt (substTermInTerm x t a, substTermInTerm x t b)
    | EAxSetDef a => EAxSetDef (substTermInTerm x t a)
    | EAxHeredity (a, b) => EAxHeredity (substTermInTerm x t a, substTermInTerm x t b)
    | EAxPairing (a, b) => EAxPairing (substTermInTerm x t a, substTermInTerm x t b)
    | EAxUnion a => EAxUnion (substTermInTerm x t a)
    | EAxPower a => EAxPower (substTermInTerm x t a)
    | EAxInfinity => EAxInfinity
    | EAxFoundation a => EAxFoundation (substTermInTerm x t a)
    | EAxLimitationOfSize a => EAxLimitationOfSize (substTermInTerm x t a)
    | EAxGlobalChoice (v, phi) =>
        EAxGlobalChoice (v, if x = v then phi else substTermInType x t phi)
    | EAxGlobalChoiceExt (v, phi, psi) =>
        EAxGlobalChoiceExt (
          v,
          (if x = v then phi else substTermInType x t phi),
          (if x = v then psi else substTermInType x t psi)
        )
    | EAxDOPairProj (a, b) =>
        EAxDOPairProj (substTermInTerm x t a, substTermInTerm x t b)

  fun normalizeExpr (e: Expr) : Expr =
    case e of
      ELam (x, ty, b) => ELam (x, ty, normalizeExpr b)
    | EApp (f, a) =>
        let
          val f' = normalizeExpr f
          val a' = normalizeExpr a
        in
          case f' of
            ELam (x, _, body) => normalizeExpr (substExpr x a' body)
          | _ => EApp (f', a')
        end
    | EPair (a, b) => EPair (normalizeExpr a, normalizeExpr b)
    | EFst a =>
        (case normalizeExpr a of
          EPair (x, _) => x
        | a' => EFst a')
    | ESnd a =>
        (case normalizeExpr a of
          EPair (_, y) => y
        | a' => ESnd a')
    | EInl (a, ty) => EInl (normalizeExpr a, ty)
    | EInr (a, ty) => EInr (normalizeExpr a, ty)
    | ECase (s, x1, e1, x2, e2) =>
        (case normalizeExpr s of
          EInl (v, _) => normalizeExpr (substExpr x1 v e1)
        | EInr (v, _) => normalizeExpr (substExpr x2 v e2)
        | s' => ECase (s', x1, normalizeExpr e1, x2, normalizeExpr e2))
    | EIffIntro (a, b) => EIffIntro (normalizeExpr a, normalizeExpr b)
    | EIffElimL a =>
        (case normalizeExpr a of
          EIffIntro (lr, _) => lr
        | EPair (lr, _) => lr
        | a' => EIffElimL a')
    | EIffElimR a =>
        (case normalizeExpr a of
          EIffIntro (_, rl) => rl
        | EPair (_, rl) => rl
        | a' => EIffElimR a')
    | ETLam (x, s, b) => ETLam (x, s, normalizeExpr b)
    | ETApp (f, t) =>
        (case normalizeExpr f of
          ETLam (x, _, body) => normalizeExpr (substTermInExpr x t body)
        | f' => ETApp (f', t))
    | EPack (t, a, ty) => EPack (t, normalizeExpr a, ty)
    | EUnpack (e1, x, h, e2) =>
        (case normalizeExpr e1 of
          EPack (t, v, _) => normalizeExpr (substExpr h v (substTermInExpr x t e2))
        | e1' => EUnpack (e1', x, h, normalizeExpr e2))
    | other => other

  (* Compile function: compiles NOT to produce machine code, but to verify correctness *)
  datatype CompilationResult =
      CompiledTheorem of { theorem: Type, proofSize: int }
    | CompilationFailure of string

  fun compileWithTheory (theory: TheoryLevel) (ctx: Context) (proof: Expr) : CompilationResult =
    let
      val thm = typeCheckWithTheory theory ctx proof
    in
      CompiledTheorem { theorem = thm, proofSize = proofSize proof }
    end
    handle TypeError msg => CompilationFailure msg

  fun compile (ctx: Context) (proof: Expr) : CompilationResult =
    compileWithTheory NBG_Predicative ctx proof

  (* ========================================================================= *)
  (* Machine-Checked Mathematical Theorems in NBG Propositions-as-Types        *)
  (* ========================================================================= *)

  (* 1. Propositional / Combinator Basis *)

  (* Theorem: Identity Tautology: A -> A *)
  fun proofIdentity (tyA: Type) : Expr =
    ELam ("h", tyA, EVar "h")

  (* Theorem: Modus Ponens: (A -> B) -> A -> B *)
  fun proofModusPonens (tyA: Type) (tyB: Type) : Expr =
    ELam ("f", TArrow (tyA, tyB),
      ELam ("x", tyA,
        EApp (EVar "f", EVar "x")))

  (* Theorem: Conjunction Commutativity: (A /\ B) -> (B /\ A) *)
  fun proofAndComm (tyA: Type) (tyB: Type) : Expr =
    ELam ("p", TProd (tyA, tyB),
      EPair (ESnd (EVar "p"), EFst (EVar "p")))

  (* Theorem: Disjunction Commutativity: (A \/ B) -> (B \/ A) *)
  fun proofOrComm (tyA: Type) (tyB: Type) : Expr =
    ELam ("s", TOr (tyA, tyB),
      ECase (EVar "s",
        "a", EInr (EVar "a", tyB),
        "b", EInl (EVar "b", tyA)))

  (* Theorem: Currying: ((A /\ B) -> C) -> A -> B -> C *)
  fun proofCurry (tyA: Type) (tyB: Type) (tyC: Type) : Expr =
    ELam ("f", TArrow (TProd (tyA, tyB), tyC),
      ELam ("a", tyA,
        ELam ("b", tyB,
          EApp (EVar "f", EPair (EVar "a", EVar "b")))))

  (* Theorem: Uncurrying: (A -> B -> C) -> (A /\ B) -> C *)
  fun proofUncurry (tyA: Type) (tyB: Type) (tyC: Type) : Expr =
    ELam ("f", TArrow (tyA, TArrow (tyB, tyC)),
      ELam ("p", TProd (tyA, tyB),
        EApp (EApp (EVar "f", EFst (EVar "p")), ESnd (EVar "p"))))

  (* Theorem: Double Negation Introduction: A -> ((A -> _|_) -> _|_) *)
  fun proofDoubleNegIntro (tyA: Type) : Expr =
    ELam ("a", tyA,
      ELam ("notA", TArrow (tyA, TBottom),
        EApp (EVar "notA", EVar "a")))

  (* Theorem: Principle of Explosion (Ex Falso Quodlibet): _|_ -> A *)
  fun proofExFalso (tyA: Type) : Expr =
    ELam ("bot", TBottom, EAbort (EVar "bot", tyA))

  (* Theorem: No-Fixed-Point Combinator for Negation: ((P -> (P -> _|_)) /\ ((P -> _|_) -> P)) -> _|_ *)
  fun proofNoFixedPointNegIff (tyP: Type) : Expr =
    let
      val notP = TArrow (tyP, TBottom)
      val iffTy = TProd (TArrow (tyP, notP), TArrow (notP, tyP))
      (* Given h : (P -> ~P) /\ (~P -> P), build np : ~P = \p:P. (fst h) p p *)
      val npProof =
        ELam ("p", tyP,
          EApp (EApp (EFst (EVar "h"), EVar "p"), EVar "p"))
    in
      ELam ("h", iffTy,
        EApp (
          npProof,
          EApp (ESnd (EVar "h"), npProof)
        ))
    end

  (* ========================================================================= *)
  (* 2. Genuine MKTD1A & NBG Set/Class-Theoretic Theorems                 *)
  (*    (Derived from Comprehension, Equality, and Quantifier Rules!)          *)
  (* ========================================================================= *)

  (* Theorem (Russell's Theorem in Pure NBG):                                  *)
  (*   Let R = { x | x in x -> _|_ }.                                          *)
  (*   Then isSet(R) -> _|_  (i.e. Russell's class R is a Proper Class!)         *)
  (*   Derived purely from `EAxCompr` instantiated at z := R, with ZERO        *)
  (*   ad-hoc diagonal axiom!                                                  *)
  val russellFormula : Type = TArrow (TIn (FVar "x", FVar "x"), TBottom)
  val russellClass : Term = CKappa ("x", russellFormula)

  val proofRussellClassNotSet : Expr =
    let
      val rInR = TIn (russellClass, russellClass)
      val notRInR = TArrow (rInR, TBottom)
      (* Comprehension instance at z := R:                                     *)
      (* compr : (R in R -> isSet(R) /\ (R in R -> _|_)) /\                      *)
      (*         ((isSet(R) /\ (R in R -> _|_)) -> R in R)                       *)
      val compr = EAxCompr ("x", russellFormula, russellClass)
      (* Under hypothesis hSetR : isSet(R):                                      *)
      (* 1. Forward direction: rInR -> notRInR                                 *)
      val fwd =
        ELam ("hIn", rInR,
          ESnd (EApp (EFst compr, EVar "hIn")))
      (* 2. Backward direction: notRInR -> rInR                                *)
      val bwd =
        ELam ("hNotIn", notRInR,
          EApp (ESnd compr, EPair (EVar "hSetR", EVar "hNotIn")))
    in
      ELam ("hSetR", TSet russellClass,
        EApp (proofNoFixedPointNegIff rInR, EPair (fwd, bwd)))
    end

  (* Theorem: Empty Class Characterization:                                    *)
  (*   forall z:Class. z in { x | _|_ } -> _|_                                 *)
  val emptyComprehension : Term = CKappa ("x", TBottom)

  val proofEmptyClassNoElements : Expr =
    ETLam ("z", ClassSort,
      ELam ("hIn", TIn (FVar "z", emptyComprehension),
        ESnd (EApp (EFst (EAxCompr ("x", TBottom, FVar "z")), EVar "hIn"))))

  (* Theorem: Empty Class is Subclass of Every Class:                          *)
  (*   forall X:Class. forall z:Class. z in { x | _|_ } -> z in X              *)
  val proofEmptySetSubclass : Expr =
    ETLam ("X", ClassSort,
      ETLam ("z", ClassSort,
        ELam ("hIn", TIn (FVar "z", emptyComprehension),
          EAbort (
            EApp (ETApp (proofEmptyClassNoElements, FVar "z"), EVar "hIn"),
            TIn (FVar "z", FVar "X")
          ))))

  (* Theorem: Universal Class Characterization:                                *)
  (*   forall z:Class. (z in { x | Top } -> isSet(z)) /\ (isSet(z) -> z in { x | Top }) *)
  val univComprehension : Term = CKappa ("x", TTop)

  val proofUniversalClassChar : Expr =
    ETLam ("z", ClassSort,
      let
        val compr = EAxCompr ("x", TTop, FVar "z")
      in
        EPair (
          ELam ("hIn", TIn (FVar "z", univComprehension),
            EFst (EApp (EFst compr, EVar "hIn"))),
          ELam ("hSet", TSet (FVar "z"),
            EApp (ESnd compr, EPair (EVar "hSet", EUnit)))
        )
      end)

  (* Theorem: Binary Intersection Commutativity via Comprehension:             *)
  (*   forall A:Class. forall B:Class. forall z:Class.                         *)
  (*     z in { x | x in A /\ x in B } -> z in { x | x in B /\ x in A }        *)
  val proofBinInterComm : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("z", ClassSort,
          let
            val phiAB = TProd (TIn (FVar "x", FVar "A"), TIn (FVar "x", FVar "B"))
            val phiBA = TProd (TIn (FVar "x", FVar "B"), TIn (FVar "x", FVar "A"))
            val interAB = CKappa ("x", phiAB)
            val comprAB = EAxCompr ("x", phiAB, FVar "z")
            val comprBA = EAxCompr ("x", phiBA, FVar "z")
          in
            ELam ("hInAB", TIn (FVar "z", interAB),
              let
                val unpacked = EApp (EFst comprAB, EVar "hInAB")
                val hSetZ = EFst unpacked
                val hConj = ESnd unpacked
                val hSwapped = EPair (ESnd hConj, EFst hConj)
              in
                EApp (ESnd comprBA, EPair (hSetZ, hSwapped))
              end)
          end)))

  (* Theorem: Binary Union Commutativity via Comprehension:                    *)
  (*   forall A:Class. forall B:Class. forall z:Class.                         *)
  (*     z in { x | x in A \/ x in B } -> z in { x | x in B \/ x in A }        *)
  val proofBinUnionComm : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("z", ClassSort,
          let
            val phiAB = TOr (TIn (FVar "x", FVar "A"), TIn (FVar "x", FVar "B"))
            val phiBA = TOr (TIn (FVar "x", FVar "B"), TIn (FVar "x", FVar "A"))
            val unionAB = CKappa ("x", phiAB)
            val comprAB = EAxCompr ("x", phiAB, FVar "z")
            val comprBA = EAxCompr ("x", phiBA, FVar "z")
          in
            ELam ("hInAB", TIn (FVar "z", unionAB),
              let
                val unpacked = EApp (EFst comprAB, EVar "hInAB")
                val hSetZ = EFst unpacked
                val hDisj = ESnd unpacked
                val hSwapped =
                  ECase (hDisj,
                    "hA", EInr (EVar "hA", TIn (FVar "z", FVar "B")),
                    "hB", EInl (EVar "hB", TIn (FVar "z", FVar "A")))
              in
                EApp (ESnd comprBA, EPair (hSetZ, hSwapped))
              end)
          end)))

  (* Theorem: Equality Symmetry derived from Reflexivity + Leibniz Rewrite:    *)
  (*   forall X:Class. forall Y:Class. X = Y -> Y = X                          *)
  val proofEqSym : Expr =
    ETLam ("X", ClassSort,
      ETLam ("Y", ClassSort,
        ELam ("hEq", TEq (FVar "X", FVar "Y"),
          ERewrite (
            EVar "hEq",
            "u",
            TEq (FVar "u", FVar "X"),
            ERefl (FVar "X")
          ))))

  (* Theorem: Equality Transitivity derived from Leibniz Rewrite:              *)
  (*   forall X:Class. forall Y:Class. forall Z:Class. (X = Y /\ Y = Z) -> X = Z *)
  val proofEqTrans : Expr =
    ETLam ("X", ClassSort,
      ETLam ("Y", ClassSort,
        ETLam ("Z", ClassSort,
          ELam ("hConj", TProd (TEq (FVar "X", FVar "Y"), TEq (FVar "Y", FVar "Z")),
            ERewrite (
              ESnd (EVar "hConj"),
              "u",
              TEq (FVar "X", FVar "u"),
              EFst (EVar "hConj")
            )))))

  (* Theorem: MKTD1A Quantifier Swap:                                     *)
  (*   (exists y:Set. forall x:Set. x in y) -> (forall x:Set. exists y:Set. x in y) *)
  val proofQuantifierSwap : Expr =
    let
      val premTy = TSigma ("y", SetSort, TPi ("x", SetSort, TIn (FVar "x", FVar "y")))
      val targetEx = TSigma ("y", SetSort, TIn (FVar "x", FVar "y"))
    in
      ELam ("hEx", premTy,
        ETLam ("x", SetSort,
          EUnpack (
            EVar "hEx",
            "y0",
            "hAllX",
            EPack (
              FVar "y0",
              ETApp (EVar "hAllX", FVar "x"),
              targetEx
            ))))
    end

  (* Theorem: Dunaev Tagged Pair First & Second Projections:                   *)
  (*   forall A:Class. forall B:Class. pr1([A, B]_D) = A /\ pr2([A, B]_D) = B  *)
  val proofDOPairProjections : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        EAxDOPairProj (FVar "A", FVar "B")))

  (* Theorem (Cantor's Diagonal Theorem in Pure NBG with Dunaev Pairs):        *)
  (*   For any relation R:Class and any index c:Set with isSet(c),               *)
  (*   let D_R = { x | [x, x]_D in R -> _|_ }.                                 *)
  (*   Then D_R cannot be coextensional with the fiber R[c] at c:              *)
  (*     ((c in D_R -> [c, c]_D in R) /\ ([c, c]_D in R -> c in D_R)) -> _|_   *)
  val proofCantorDiagonal : Expr =
    ETLam ("R", ClassSort,
      ETLam ("c", SetSort,
        let
          val diagPhi = TArrow (TIn (CDOPair (FVar "x", FVar "x"), FVar "R"), TBottom)
          val diagClass = CKappa ("x", diagPhi)
          val cInD = TIn (FVar "c", diagClass)
          val ccInR = TIn (CDOPair (FVar "c", FVar "c"), FVar "R")
          val notCCInR = TArrow (ccInR, TBottom)
          val equivTy = TProd (TArrow (cInD, ccInR), TArrow (ccInR, cInD))
          val compr = EAxCompr ("x", diagPhi, FVar "c")
          val prfNotCCInR =
            ELam ("hCC", ccInR,
              let
                val hCInD = EApp (ESnd (EVar "hEqv"), EVar "hCC")
                val hUnpack = EApp (EFst compr, hCInD)
              in
                EApp (ESnd hUnpack, EVar "hCC")
              end)
          val prfCInD =
            EApp (ESnd compr, EPair (EVar "hSetC", prfNotCCInR))
          val prfCCInR =
            EApp (EFst (EVar "hEqv"), prfCInD)
        in
          ELam ("hSetC", TSet (FVar "c"),
            ELam ("hEqv", equivTy,
              EApp (prfNotCCInR, prfCCInR)))
        end))

  (* Theorem: Self-Membership in Singleton Class:                              *)
  (*   forall x:Class. isSet(x) -> x in { u | u = x }                            *)
  val proofSelfInSingleton : Expr =
    ETLam ("x", ClassSort,
      ELam ("hSetX", TSet (FVar "x"),
        let
          val phi = TEq (FVar "u", FVar "x")
          val compr = EAxCompr ("u", phi, FVar "x")
        in
          EApp (ESnd compr, EPair (EVar "hSetX", ERefl (FVar "x")))
        end))

  (* Theorem: Self-Membership in Ordinal Successor Class:                      *)
  (*   forall x:Class. isSet(x) -> x in { u | u in x \/ u = x }                  *)
  val proofSelfInSucc : Expr =
    ETLam ("x", ClassSort,
      ELam ("hSetX", TSet (FVar "x"),
        let
          val phi = TOr (TIn (FVar "u", FVar "x"), TEq (FVar "u", FVar "x"))
          val compr = EAxCompr ("u", phi, FVar "x")
          val disj = EInr (ERefl (FVar "x"), TIn (FVar "x", FVar "x"))
        in
          EApp (ESnd compr, EPair (EVar "hSetX", disj))
        end))

  (* Theorem: Every Class is a Subclass of its Successor (via Heredity!):      *)
  (*   forall x:Class. forall z:Class. z in x -> z in { u | u in x \/ u = x }  *)
  val proofSubSucc : Expr =
    ETLam ("x", ClassSort,
      ETLam ("z", ClassSort,
        ELam ("hInX", TIn (FVar "z", FVar "x"),
          let
            val phi = TOr (TIn (FVar "u", FVar "x"), TEq (FVar "u", FVar "x"))
            val compr = EAxCompr ("u", phi, FVar "z")
            val hSetZ = EApp (EAxHeredity (FVar "z", FVar "x"), EVar "hInX")
            val disj = EInl (EVar "hInX", TEq (FVar "z", FVar "x"))
          in
            EApp (ESnd compr, EPair (hSetZ, disj))
          end)))

  (* Theorem (Russell's Paradox -- Non-Set-hood of the Russell Class):          *)
  (*   forall r:Class. r = { x | x in x -> _|_ } -> isSet(r) -> _|_              *)
  (*   Deduces in pure NBG that the Russell class is strictly a proper class.  *)
  val proofRussellProper : Expr =
    let
      val phi = TArrow (TIn (FVar "x", FVar "x"), TBottom)
      val russellClass = CKappa ("x", phi)
      val r = FVar "r"
      val rInR = TIn (r, r)
      val compr = EAxCompr ("x", phi, r)
    in
      ETLam ("r", ClassSort,
        ELam ("hDef", TEq (r, russellClass),
          ELam ("hSetR", TSet r,
            let
              val prfNotRInR =
                ELam ("hIn", rInR,
                  let
                    val hInKappa =
                      ERewrite (EVar "hDef", "c", TIn (r, FVar "c"), EVar "hIn")
                    val unpacked = EApp (EFst compr, hInKappa)
                    val notSelf = ESnd unpacked
                  in
                    EApp (notSelf, EVar "hIn")
                  end)
              val prfInKappa =
                EApp (ESnd compr, EPair (EVar "hSetR", prfNotRInR))
              val prfInR =
                ERewrite (ESym (EVar "hDef"), "c", TIn (r, FVar "c"), prfInKappa)
            in
              EApp (prfNotRInR, prfInR)
            end)))
    end

  (* Theorem (Subclass Antisymmetry via Extensionality):                       *)
  (*   forall X:Class. forall Y:Class.                                         *)
  (*     (forall z:Set. z in X -> z in Y) ->                                   *)
  (*     (forall z:Set. z in Y -> z in X) -> X = Y                             *)
  val proofSubclassAntisym : Expr =
    ETLam ("X", ClassSort,
      ETLam ("Y", ClassSort,
        ELam ("hSubXY", TPi ("z", SetSort, TArrow (TIn (FVar "z", FVar "X"), TIn (FVar "z", FVar "Y"))),
          ELam ("hSubYX", TPi ("z", SetSort, TArrow (TIn (FVar "z", FVar "Y"), TIn (FVar "z", FVar "X"))),
            let
              val axExt = EAxiom ("axm_extensionality", axExtensionality)
              val extXY = ETApp (ETApp (axExt, FVar "X"), FVar "Y")
              val prem =
                ETLam ("z", SetSort,
                  EPair (
                    ETApp (EVar "hSubXY", FVar "z"),
                    ETApp (EVar "hSubYX", FVar "z")
                  ))
            in
              EApp (extXY, prem)
            end))))

  (* Theorem (Empty Set Uniqueness via Extensionality):                        *)
  (*   forall e1:Class. forall e2:Class.                                       *)
  (*     (forall z:Set. z in e1 -> _|_) ->                                     *)
  (*     (forall z:Set. z in e2 -> _|_) -> e1 = e2                             *)
  val proofEmptySetUnique : Expr =
    ETLam ("e1", ClassSort,
      ETLam ("e2", ClassSort,
        ELam ("hEmp1", TPi ("z", SetSort, TArrow (TIn (FVar "z", FVar "e1"), TBottom)),
          ELam ("hEmp2", TPi ("z", SetSort, TArrow (TIn (FVar "z", FVar "e2"), TBottom)),
            let
              val axExt = EAxiom ("axm_extensionality", axExtensionality)
              val extE1E2 = ETApp (ETApp (axExt, FVar "e1"), FVar "e2")
              val prem =
                ETLam ("z", SetSort,
                  EPair (
                    ELam ("hIn1", TIn (FVar "z", FVar "e1"),
                      EAbort (EApp (ETApp (EVar "hEmp1", FVar "z"), EVar "hIn1"), TIn (FVar "z", FVar "e2"))),
                    ELam ("hIn2", TIn (FVar "z", FVar "e2"),
                      EAbort (EApp (ETApp (EVar "hEmp2", FVar "z"), EVar "hIn2"), TIn (FVar "z", FVar "e1")))
                  ))
            in
              EApp (extE1E2, prem)
            end))))

  (* Theorem (Binary Intersection Left Inclusion via Comprehension):           *)
  (*   forall A:Class. forall B:Class. forall z:Class.                         *)
  (*     z in { u | u in A /\ u in B } -> z in A                               *)
  val proofBinInterSubLeft : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("z", ClassSort,
          let
            val phiAB = TProd (TIn (FVar "u", FVar "A"), TIn (FVar "u", FVar "B"))
            val interAB = CKappa ("u", phiAB)
            val comprAB = EAxCompr ("u", phiAB, FVar "z")
          in
            ELam ("hInAB", TIn (FVar "z", interAB),
              EFst (ESnd (EApp (EFst comprAB, EVar "hInAB"))))
          end)))

  (* Theorem (Binary Intersection Right Inclusion via Comprehension):          *)
  (*   forall A:Class. forall B:Class. forall z:Class.                         *)
  (*     z in { u | u in A /\ u in B } -> z in B                               *)
  val proofBinInterSubRight : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("z", ClassSort,
          let
            val phiAB = TProd (TIn (FVar "u", FVar "A"), TIn (FVar "u", FVar "B"))
            val interAB = CKappa ("u", phiAB)
            val comprAB = EAxCompr ("u", phiAB, FVar "z")
          in
            ELam ("hInAB", TIn (FVar "z", interAB),
              ESnd (ESnd (EApp (EFst comprAB, EVar "hInAB"))))
          end)))

  (* Theorem (Binary Union Left Inclusion via Heredity + Comprehension):       *)
  (*   forall A:Class. forall B:Class. forall z:Class.                         *)
  (*     z in A -> z in { u | u in A \/ u in B }                               *)
  val proofBinUnionSubLeft : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("z", ClassSort,
          let
            val phiAB = TOr (TIn (FVar "u", FVar "A"), TIn (FVar "u", FVar "B"))
            val comprAB = EAxCompr ("u", phiAB, FVar "z")
          in
            ELam ("hInA", TIn (FVar "z", FVar "A"),
              let
                val hSetZ = EApp (EAxHeredity (FVar "z", FVar "A"), EVar "hInA")
                val disj = EInl (EVar "hInA", TIn (FVar "z", FVar "B"))
              in
                EApp (ESnd comprAB, EPair (hSetZ, disj))
              end)
          end)))

end;
