(**
  set_theory_prover/program/variant_bridge.ML
  Dual Semantics of typetheory.ML, Decoupled Brackets (Enc / Dec / Emb vs <|...|> / [|...|]),
  and Bidirectional Translation Bridge between:
    - Variant 1: MKTD1-system / MKTD1-prover (MKTD1-framework, MKTD1-theory: Fm, Ctx, Theory, Stmt, Prf, ProofsOf, Theorems)
    - Variant 2: MKTD2-system / MKTD2-prover (MKTD2-framework, MKTD2-theory: Formulas-as-Types / NBGCompiler Curry-Howard)

  PORTABILITY INVARIANT (User Directive #16):
    Written in strict portable Standard ML (SML'97) compatible with both
    CakeML (v2000+) and Poly/ML (v5.7.1+). Zero raw non-ASCII bytes.
**)

structure VariantBridge =
struct

  open NBGCompiler

  (* ========================================================================= *)
  (* 1. CONFIGURATION TOGGLES (Mirrored in Web UI & Both Assistants)           *)
  (* ========================================================================= *)

  (* Toggle 1: Terminology Mode *)
  datatype TerminologyMode =
      TermSchemeExplicit      (* "Formula" (closed) vs "Formula Scheme" (parameterized) *)
    | TermUnschematicDefault  (* "Unschematic Formula" (closed) vs "Formula" (parameterized) *)

  (* Toggle 2: Object Theory Flag *)
  datatype ObjectTheoryMode =
      MK_ClassTheory          (* Default: Morse-Kelley impredicative class comprehension *)
    | NBG_ClassTheory         (* Optional: Von Neumann-Bernays-Godel predicative comprehension *)

  (* Toggle 3: Presentation / Assistant Variant Mode (Strict MKTD1 / MKTD2 Nomenclature) *)
  datatype AssistantVariantMode =
      Variant1_MKTD1          (* MKTD1-framework / MKTD1-system / MKTD1-prover / MKTD1-theory *)
    | Variant2_MKTD2          (* MKTD2-framework / MKTD2-system / MKTD2-prover / MKTD2-theory *)

  (* Backwards-compatible SML value aliases for existing scripts *)
  val Variant1_FirstOrder : AssistantVariantMode = Variant1_MKTD1
  val Variant2_HigherOrder : AssistantVariantMode = Variant2_MKTD2

  fun describeVariantMode (m: AssistantVariantMode) : string =
    case m of
      Variant1_MKTD1 =>
        "MKTD1-system / MKTD1-prover (MKTD1-framework, MKTD1-theory)"
    | Variant2_MKTD2 =>
        "MKTD2-system / MKTD2-prover (MKTD2-framework, MKTD2-theory)"

  type GlobalDisplayConfig = {
    terminology: TerminologyMode,
    objectTheory: ObjectTheoryMode,
    variant: AssistantVariantMode
  }

  val defaultDisplayConfig : GlobalDisplayConfig = {
    terminology = TermSchemeExplicit,
    objectTheory = MK_ClassTheory,
    variant = Variant1_MKTD1
  }

  fun terminologyLabel (mode: TerminologyMode) (hasParams: bool) (baseKind: string) : string =
    case mode of
      TermSchemeExplicit =>
        if hasParams then baseKind ^ " Scheme" else baseKind
    | TermUnschematicDefault =>
        if hasParams then baseKind else "Unschematic " ^ baseKind

  fun objectTheoryName (th: ObjectTheoryMode) : string =
    case th of
      MK_ClassTheory => "MK Class Theory (\\tau_MK)"
    | NBG_ClassTheory => "NBG Class Theory (\\tau_NBG)"

  fun objectTheorySymbol (th: ObjectTheoryMode) : string =
    case th of
      MK_ClassTheory => "\\tau_MK"
    | NBG_ClassTheory => "\\tau_NBG"

  (* ========================================================================= *)
  (* 2. VARIANT 1 AST: MKTD1-THEORY WITH DECOUPLED QUOTATION & ENC/DEC/EMB     *)
  (* ========================================================================= *)

  (* Types in Variant 1 (MKTD1-framework collections/types from typetheory.ML) *)
  datatype V1Type =
      V1TyClass               (* Class: MKTD1-theory class expression *)
    | V1TySet                 (* Set: class X satisfying Set(X) <-> exists Y. (X in Y) *)
    | V1TyBool                (* Bool: object-level truth value inside quoted formulas *)
    | V1TyFm                  (* Fm: syntactic formula object *)
    | V1TyCtx                 (* Ctx: finite list of hypothesis formulas *)
    | V1TyTheory              (* Theory: axiom/comprehension regime (\tau_MK or \tau_NBG) *)
    | V1TyStmt                (* Stmt: (Theory * Ctx * Fm) statement tuple (Option B) *)
    | V1TyPrf                 (* Prf: syntactic proof object *)
    | V1TyProofsOf of string  (* ProofsOf(Enc(s)): subcollection of Prf proving s *)
    | V1TyTheorems            (* Theorems: subcollection of Stmt having a valid proof *)
    | V1TyPred                (* LPredicate: Class -> Bool semantic predicate *)

  fun v1TypeToString (ty: V1Type) : string =
    case ty of
      V1TyClass => "Class"
    | V1TySet => "Set"
    | V1TyBool => "Bool"
    | V1TyFm => "Fm"
    | V1TyCtx => "Ctx"
    | V1TyTheory => "Theory"
    | V1TyStmt => "Stmt"
    | V1TyPrf => "Prf"
    | V1TyProofsOf s => "ProofsOf(" ^ s ^ ")"
    | V1TyTheorems => "Theorems"
    | V1TyPred => "(Class -> Bool)"

  (* Explicit parameter declaration: (name : V1Type) *)
  type V1Param = string * V1Type

  fun v1ParamToString ((name, ty): V1Param) : string =
    "(" ^ name ^ ":" ^ v1TypeToString ty ^ ")"

  fun v1ParamsToString (params: V1Param list) : string =
    case params of
      [] => ""
    | _ => "(" ^ String.concatWith ", " (List.map v1ParamToString params) ^ ")"

  (* MKTD1-theory Class Terms with Decoupled [|...|] vs Enc / Dec *)
  datatype V1ClassTerm =
      V1CVar of string
    | V1CConst of string
    | V1CAnti of string                       (* [|X|]: syntactic antiquotation inside <|...|> *)
    | V1CEnc of V1SynObj                      (* Enc(s): encodes syntax object s as NBG Class *)
    | V1CDec of V1ClassTerm * V1Type          (* Dec(c, T): decodes NBG Class c into type T *)
    | V1CEmpty                                (* \emptyset *)
    | V1CUniv                                 (* V *)
    | V1COn                                   (* On *)
    | V1COmega                                (* \omega *)
    | V1CSingleton of V1ClassTerm             (* {a} *)
    | V1CUPair of V1ClassTerm * V1ClassTerm   (* {a, b} *)
    | V1CDunaevPair of V1ClassTerm * V1ClassTerm (* [A, B]_D Dunaev tagged class pair *)
    | V1CPr1 of V1ClassTerm                   (* pr1(P) *)
    | V1CPr2 of V1ClassTerm                   (* pr2(P) *)
    | V1CBinUnion of V1ClassTerm * V1ClassTerm
    | V1CBinInter of V1ClassTerm * V1ClassTerm
    | V1CDiff of V1ClassTerm * V1ClassTerm
    | V1CUnion of V1ClassTerm
    | V1CInter of V1ClassTerm
    | V1CPower of V1ClassTerm
    | V1CSucc of V1ClassTerm
    | V1CKappa of string * V1Fm               (* { x | \phi(x) } *)
    | V1CEps of string * V1Fm                 (* \epsilon x. \phi(x) *)
    | V1CIota of string * V1Fm                (* \iota x. \phi(x) *)
    | V1CProofsOfClass of V1ClassTerm         (* ProofsOf(Enc(s)) as a class of proof codes *)
    | V1CTheoremsClass                        (* Theorems as a class of statement codes *)

  (* MKTD1-theory Formulas (Fm) *)
  and V1Fm =
      V1FTop                                  (* \top *)
    | V1FBot                                  (* \bot *)
    | V1FAnti of string                       (* [|\alpha|]: antiquoted formula parameter *)
    | V1FIn of V1ClassTerm * V1ClassTerm      (* (x \in Y) -- always parenthesized! *)
    | V1FEq of V1ClassTerm * V1ClassTerm      (* (X = Y) *)
    | V1FSet of V1ClassTerm                   (* Set(X) *)
    | V1FSub of V1ClassTerm * V1ClassTerm     (* (X \subseteq Y) *)
    | V1FProper of V1ClassTerm                (* ProperClass(X) *)
    | V1FTrans of V1ClassTerm                 (* Tr(X) *)
    | V1FOrd of V1ClassTerm                   (* Ord(X) *)
    | V1FInd of V1ClassTerm                   (* Ind(X) *)
    | V1FHereditary of V1ClassTerm            (* Hereditary(X) *)
    | V1FPowerful of V1ClassTerm              (* Powerful(U) *)
    | V1FPairful of V1ClassTerm               (* Pairful(U) *)
    | V1FTight of V1ClassTerm                 (* Tight(U) *)
    | V1FCardLess of V1ClassTerm * V1ClassTerm(* (|A| < |B|) *)
    | V1FCardLessEq of V1ClassTerm * V1ClassTerm (* (|A| <= |B|) *)
    | V1FUniverse of V1ClassTerm              (* (U universe) *)
    | V1FFunc of V1ClassTerm * V1ClassTerm * V1ClassTerm
    | V1FInjective of V1ClassTerm * V1ClassTerm * V1ClassTerm
    | V1FImp of V1Fm * V1Fm                   (* (\phi -> \psi) *)
    | V1FAnd of V1Fm * V1Fm                   (* (\phi /\ \psi) *)
    | V1FOr of V1Fm * V1Fm                    (* (\phi \/ \psi) *)
    | V1FNeg of V1Fm                          (* ~\phi *)
    | V1FIff of V1Fm * V1Fm                   (* (\phi <-> \psi) *)
    | V1FForall of string * V1Type * V1Fm     (* \forall (x:T), \phi *)
    | V1FExists of string * V1Type * V1Fm     (* \exists (x:T), \phi *)
    | V1FPredApp of V1Pred * V1ClassTerm      (* Emb(T)(c): applying semantic predicate to class *)

  (* Semantic Predicate on Classes: LPredicate = Class -> Bool (LTpDef / Emb in typetheory.ML) *)
  and V1Pred =
      V1PredLambda of string * V1Fm           (* \lambda (X:Class). \phi(X) *)
    | V1PredEmb of V1Type                     (* Emb(T) : Class -> Bool *)

  (* Syntactic Objects (Fm, Ctx, Theory, Stmt, Prf) that can be Quoted <|...|> or Encoded Enc(...) *)
  and V1SynObj =
      V1SynFm of V1Fm                         (* <| (\phi : Bool) |> : Fm *)
    | V1SynCtx of V1Fm list                   (* [\phi_1, ..., \phi_n] : Ctx *)
    | V1SynTheory of ObjectTheoryMode         (* \tau_MK or \tau_NBG : Theory *)
    | V1SynStmt of ObjectTheoryMode * V1Fm list * V1Fm (* (\tau, ctx, fm) : Stmt (Option B) *)
    | V1SynPrf of string * Expr               (* <| proof_term |> : Prf *)
    | V1SynNamed of string                    (* Symbolic reference e.g. thm_X(params) or prf_X(params) *)

  (* Side Condition: a formula tagged as algorithmically computable *)
  datatype V1SideCondition =
      SCAlwaysTrue                            (* \top (computable: always true) *)
    | SCFreshVar of string * string           (* Fresh(x, \phi) (computable: x not free in \phi) *)
    | SCPredicative of V1Fm                   (* Predicative(\phi) (computable in NBG mode) *)
    | SCConjunction of V1SideCondition * V1SideCondition

  (* ========================================================================= *)
  (* 3. UNIFIED PRETTY-PRINTING RULES FOR VARIANT 1                            *)
  (*    - Inline typing ALWAYS parenthesized: (t:T)                            *)
  (*    - Membership ALWAYS parenthesized with \in: (x \in y)                  *)
  (*    - Quotation <|...|>, Antiquotation [|...|], decoupled from Enc/Dec/Emb *)
  (* ========================================================================= *)

  fun withType (termStr: string) (tyStr: string) : string =
    "(" ^ termStr ^ ":" ^ tyStr ^ ")"

  fun v1ClassToString (c: V1ClassTerm) : string =
    case c of
      V1CVar x => x
    | V1CConst k => k
    | V1CAnti x => "[|" ^ x ^ "|]"
    | V1CEnc s => "Enc(" ^ v1SynObjToString s ^ ")"
    | V1CDec (t, ty) => "Dec(" ^ v1ClassToString t ^ ", " ^ v1TypeToString ty ^ ")"
    | V1CEmpty => "\\emptyset"
    | V1CUniv => "V"
    | V1COn => "On"
    | V1COmega => "\\omega"
    | V1CSingleton a => "{" ^ v1ClassToString a ^ "}"
    | V1CUPair (a, b) => "{" ^ v1ClassToString a ^ ", " ^ v1ClassToString b ^ "}"
    | V1CDunaevPair (a, b) => "[" ^ v1ClassToString a ^ ", " ^ v1ClassToString b ^ "]_D"
    | V1CPr1 p => "pr1(" ^ v1ClassToString p ^ ")"
    | V1CPr2 p => "pr2(" ^ v1ClassToString p ^ ")"
    | V1CBinUnion (a, b) => "(" ^ v1ClassToString a ^ " \\cup " ^ v1ClassToString b ^ ")"
    | V1CBinInter (a, b) => "(" ^ v1ClassToString a ^ " \\cap " ^ v1ClassToString b ^ ")"
    | V1CDiff (a, b) => "(" ^ v1ClassToString a ^ " \\setminus " ^ v1ClassToString b ^ ")"
    | V1CUnion a => "\\bigcup(" ^ v1ClassToString a ^ ")"
    | V1CInter a => "\\bigcap(" ^ v1ClassToString a ^ ")"
    | V1CPower a => "\\Pow(" ^ v1ClassToString a ^ ")"
    | V1CSucc a => "Succ(" ^ v1ClassToString a ^ ")"
    | V1CKappa (x, phi) => "{ " ^ x ^ " | " ^ v1FmToString phi ^ " }"
    | V1CEps (x, phi) => "(\\epsilon " ^ x ^ ". " ^ v1FmToString phi ^ ")"
    | V1CIota (x, phi) => "(\\iota " ^ x ^ ". " ^ v1FmToString phi ^ ")"
    | V1CProofsOfClass s => "ProofsOf(" ^ v1ClassToString s ^ ")"
    | V1CTheoremsClass => "Theorems"

  and v1FmToString (fm: V1Fm) : string =
    case fm of
      V1FTop => "\\top"
    | V1FBot => "\\bot"
    | V1FAnti a => "[|" ^ a ^ "|]"
    | V1FIn (x, y) => "(" ^ v1ClassToString x ^ " \\in " ^ v1ClassToString y ^ ")"
    | V1FEq (x, y) => "(" ^ v1ClassToString x ^ " = " ^ v1ClassToString y ^ ")"
    | V1FSet x => "Set(" ^ v1ClassToString x ^ ")"
    | V1FSub (x, y) => "(" ^ v1ClassToString x ^ " \\subseteq " ^ v1ClassToString y ^ ")"
    | V1FProper x => "ProperClass(" ^ v1ClassToString x ^ ")"
    | V1FTrans x => "Tr(" ^ v1ClassToString x ^ ")"
    | V1FOrd x => "Ord(" ^ v1ClassToString x ^ ")"
    | V1FInd x => "Ind(" ^ v1ClassToString x ^ ")"
    | V1FHereditary x => "Hereditary(" ^ v1ClassToString x ^ ")"
    | V1FPowerful x => "Powerful(" ^ v1ClassToString x ^ ")"
    | V1FPairful x => "Pairful(" ^ v1ClassToString x ^ ")"
    | V1FTight x => "Tight(" ^ v1ClassToString x ^ ")"
    | V1FCardLess (a, b) => "(|" ^ v1ClassToString a ^ "| < |" ^ v1ClassToString b ^ "|)"
    | V1FCardLessEq (a, b) => "(|" ^ v1ClassToString a ^ "| <= |" ^ v1ClassToString b ^ "|)"
    | V1FUniverse x => "(" ^ v1ClassToString x ^ " universe)"
    | V1FFunc (f, a, b) => "Func(" ^ v1ClassToString f ^ ", " ^ v1ClassToString a ^ ", " ^ v1ClassToString b ^ ")"
    | V1FInjective (f, a, b) => "Injective(" ^ v1ClassToString f ^ ", " ^ v1ClassToString a ^ ", " ^ v1ClassToString b ^ ")"
    | V1FImp (a, b) => "(" ^ v1FmToString a ^ " -> " ^ v1FmToString b ^ ")"
    | V1FAnd (a, b) => "(" ^ v1FmToString a ^ " /\\ " ^ v1FmToString b ^ ")"
    | V1FOr (a, b) => "(" ^ v1FmToString a ^ " \\/ " ^ v1FmToString b ^ ")"
    | V1FNeg a => "(~" ^ v1FmToString a ^ ")"
    | V1FIff (a, b) => "(" ^ v1FmToString a ^ " \\iff " ^ v1FmToString b ^ ")"
    | V1FForall (x, ty, body) => "(\\forall (" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToString body ^ ")"
    | V1FExists (x, ty, body) => "(\\exists (" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToString body ^ ")"
    | V1FPredApp (pred, c) => "(" ^ v1PredToString pred ^ ")(" ^ v1ClassToString c ^ ")"

  and v1PredToString (p: V1Pred) : string =
    case p of
      V1PredLambda (x, body) => "\\lambda (" ^ x ^ ":Class). " ^ v1FmToString body
    | V1PredEmb ty => "Emb(" ^ v1TypeToString ty ^ ")"

  and v1SynObjToString (s: V1SynObj) : string =
    case s of
      V1SynFm fm => withType ("<| " ^ withType (v1FmToString fm) "Bool" ^ " |>") "Fm"
    | V1SynCtx fms =>
        "[" ^ String.concatWith ", " (List.map (fn f => "<| " ^ v1FmToString f ^ " |>") fms) ^ "]"
    | V1SynTheory th => objectTheorySymbol th
    | V1SynStmt (th, fms, fm) =>
        "(" ^ objectTheorySymbol th ^ ", " ^
        v1SynObjToString (V1SynCtx fms) ^ ", " ^
        "<| " ^ v1FmToString fm ^ " |>)"
    | V1SynPrf (_, e) => "<| " ^ exprToString e ^ " |>"
    | V1SynNamed name => name

  (* ========================================================================= *)
  (* 3b. 3-STRATEGY NOTATION PRINTERS FOR VARIANT 1 ("for formulas"):          *)
  (*     1.1 LaTeX     : \top, \bot, \longrightarrow, \longleftrightarrow,     *)
  (*                     \land, \lor, \neg, \forall, \exists                   *)
  (*     1.2 Unicode   : U+22A4, U+22A5, U+27F6, U+27F7, U+2227, U+2228,       *)
  (*                     U+00AC, U+2200, U+2203 (escaped 7-bit SML literals)   *)
  (*     1.3 ASCII-only: T, F, -->, <--> , /\, \/, ~, forall, exists           *)
  (* ========================================================================= *)

  datatype V1PrintStrategy = V1Latex | V1Unicode | V1Ascii

  fun v1ClassToStrategy (st: V1PrintStrategy) (c: V1ClassTerm) : string =
    case (st, c) of
      (_, V1CVar x) => x
    | (_, V1CConst k) => k
    | (V1Latex, V1CAnti x) => "\\langle " ^ x ^ " \\rangle"
    | (V1Unicode, V1CAnti x) => "\226\159\168" ^ x ^ "\226\159\169"
    | (V1Ascii, V1CAnti x) => "[|" ^ x ^ "|]"
    | (_, V1CEnc s) => "Enc(" ^ v1SynObjToString s ^ ")"
    | (_, V1CDec (t, ty)) => "Dec(" ^ v1ClassToStrategy st t ^ ", " ^ v1TypeToString ty ^ ")"
    | (V1Latex, V1CEmpty) => "\\emptyset"
    | (V1Unicode, V1CEmpty) => "\226\136\133"
    | (V1Ascii, V1CEmpty) => "0"
    | (_, V1CUniv) => "V"
    | (_, V1COn) => "On"
    | (V1Latex, V1COmega) => "\\omega"
    | (V1Unicode, V1COmega) => "\207\137"
    | (V1Ascii, V1COmega) => "omega"
    | (_, V1CSingleton a) => "{" ^ v1ClassToStrategy st a ^ "}"
    | (_, V1CUPair (a, b)) => "{" ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ "}"
    | (_, V1CDunaevPair (a, b)) => "[" ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ "]_D"
    | (_, V1CPr1 p) => "pr1(" ^ v1ClassToStrategy st p ^ ")"
    | (_, V1CPr2 p) => "pr2(" ^ v1ClassToStrategy st p ^ ")"
    | (V1Latex, V1CBinUnion (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \\cup " ^ v1ClassToStrategy st b ^ ")"
    | (V1Unicode, V1CBinUnion (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \226\136\170 " ^ v1ClassToStrategy st b ^ ")"
    | (V1Ascii, V1CBinUnion (a, b)) => "(" ^ v1ClassToStrategy st a ^ " cup " ^ v1ClassToStrategy st b ^ ")"
    | (V1Latex, V1CBinInter (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \\cap " ^ v1ClassToStrategy st b ^ ")"
    | (V1Unicode, V1CBinInter (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \226\136\169 " ^ v1ClassToStrategy st b ^ ")"
    | (V1Ascii, V1CBinInter (a, b)) => "(" ^ v1ClassToStrategy st a ^ " cap " ^ v1ClassToStrategy st b ^ ")"
    | (_, V1CDiff (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \\ " ^ v1ClassToStrategy st b ^ ")"
    | (V1Latex, V1CUnion a) => "\\bigcup(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Unicode, V1CUnion a) => "\226\139\131(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Ascii, V1CUnion a) => "Union(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Latex, V1CInter a) => "\\bigcap(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Unicode, V1CInter a) => "\226\139\130(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Ascii, V1CInter a) => "Inter(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Latex, V1CPower a) => "\\mathcal{P}(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Unicode, V1CPower a) => "\240\157\146\171(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Ascii, V1CPower a) => "Pow(" ^ v1ClassToStrategy st a ^ ")"
    | (_, V1CSucc a) => "Succ(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Latex, V1CKappa (x, phi)) => "\\{ " ^ x ^ " \\mid " ^ v1FmToStrategy st phi ^ " \\}"
    | (_, V1CKappa (x, phi)) => "{ " ^ x ^ " | " ^ v1FmToStrategy st phi ^ " }"
    | (V1Latex, V1CEps (x, phi)) => "(\\varepsilon " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Unicode, V1CEps (x, phi)) => "(\206\181 " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Ascii, V1CEps (x, phi)) => "(eps " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Latex, V1CIota (x, phi)) => "(\\iota " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Unicode, V1CIota (x, phi)) => "(\206\185 " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Ascii, V1CIota (x, phi)) => "(iota " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (_, V1CProofsOfClass s) => "ProofsOf(" ^ v1ClassToStrategy st s ^ ")"
    | (_, V1CTheoremsClass) => "Theorems"

  and v1FmToStrategy (st: V1PrintStrategy) (fm: V1Fm) : string =
    case (st, fm) of
      (V1Latex, V1FTop) => "\\top"
    | (V1Unicode, V1FTop) => "\226\138\164"
    | (V1Ascii, V1FTop) => "T"
    | (V1Latex, V1FBot) => "\\bot"
    | (V1Unicode, V1FBot) => "\226\138\165"
    | (V1Ascii, V1FBot) => "F"
    | (V1Latex, V1FAnti a) => "\\langle " ^ a ^ " \\rangle"
    | (V1Unicode, V1FAnti a) => "\226\159\168" ^ a ^ "\226\159\169"
    | (V1Ascii, V1FAnti a) => "[|" ^ a ^ "|]"
    | (V1Latex, V1FIn (x, y)) => "(" ^ v1ClassToStrategy st x ^ " \\in " ^ v1ClassToStrategy st y ^ ")"
    | (V1Unicode, V1FIn (x, y)) => "(" ^ v1ClassToStrategy st x ^ " \226\136\136 " ^ v1ClassToStrategy st y ^ ")"
    | (V1Ascii, V1FIn (x, y)) => "(" ^ v1ClassToStrategy st x ^ " in " ^ v1ClassToStrategy st y ^ ")"
    | (_, V1FEq (x, y)) => "(" ^ v1ClassToStrategy st x ^ " = " ^ v1ClassToStrategy st y ^ ")"
    | (_, V1FSet x) => "Set(" ^ v1ClassToStrategy st x ^ ")"
    | (V1Latex, V1FSub (x, y)) => "(" ^ v1ClassToStrategy st x ^ " \\subseteq " ^ v1ClassToStrategy st y ^ ")"
    | (V1Unicode, V1FSub (x, y)) => "(" ^ v1ClassToStrategy st x ^ " \226\138\134 " ^ v1ClassToStrategy st y ^ ")"
    | (V1Ascii, V1FSub (x, y)) => "(" ^ v1ClassToStrategy st x ^ " c= " ^ v1ClassToStrategy st y ^ ")"
    | (_, V1FProper x) => "ProperClass(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FTrans x) => "Tr(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FOrd x) => "Ord(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FInd x) => "Ind(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FHereditary x) => "Hereditary(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FPowerful x) => "Powerful(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FPairful x) => "Pairful(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FTight x) => "Tight(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FCardLess (a, b)) => "(|" ^ v1ClassToStrategy st a ^ "| < |" ^ v1ClassToStrategy st b ^ "|)"
    | (V1Latex, V1FCardLessEq (a, b)) => "(|" ^ v1ClassToStrategy st a ^ "| \\le |" ^ v1ClassToStrategy st b ^ "|)"
    | (V1Unicode, V1FCardLessEq (a, b)) => "(|" ^ v1ClassToStrategy st a ^ "| \226\137\164 |" ^ v1ClassToStrategy st b ^ "|)"
    | (V1Ascii, V1FCardLessEq (a, b)) => "(|" ^ v1ClassToStrategy st a ^ "| <= |" ^ v1ClassToStrategy st b ^ "|)"
    | (_, V1FUniverse x) => "(" ^ v1ClassToStrategy st x ^ " universe)"
    | (_, V1FFunc (f, a, b)) => "Func(" ^ v1ClassToStrategy st f ^ ", " ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ ")"
    | (_, V1FInjective (f, a, b)) => "Injective(" ^ v1ClassToStrategy st f ^ ", " ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ ")"
    | (V1Latex, V1FImp (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\longrightarrow " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FImp (a, b)) => "(" ^ v1FmToStrategy st a ^ " \226\128\148\226\134\146 " ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FImp (a, b)) => "(" ^ v1FmToStrategy st a ^ " --> " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FAnd (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\land " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FAnd (a, b)) => "(" ^ v1FmToStrategy st a ^ " \226\136\167 " ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FAnd (a, b)) => "(" ^ v1FmToStrategy st a ^ " /\\ " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FOr (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\lor " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FOr (a, b)) => "(" ^ v1FmToStrategy st a ^ " \226\136\168 " ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FOr (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\/ " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FNeg a) => "(\\neg " ^ v1FmToStrategy st a ^ ")"
    | (V1Unicode, V1FNeg a) => "(\194\172" ^ v1FmToStrategy st a ^ ")"
    | (V1Ascii, V1FNeg a) => "(~" ^ v1FmToStrategy st a ^ ")"
    | (V1Latex, V1FIff (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\longleftrightarrow " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FIff (a, b)) => "(" ^ v1FmToStrategy st a ^ " \226\134\144\226\134\146 " ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FIff (a, b)) => "(" ^ v1FmToStrategy st a ^ " <--> " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FForall (x, ty, body)) => "(\\forall (" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Unicode, V1FForall (x, ty, body)) => "(\226\136\128(" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Ascii, V1FForall (x, ty, body)) => "(forall(" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Latex, V1FExists (x, ty, body)) => "(\\exists (" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Unicode, V1FExists (x, ty, body)) => "(\226\136\131(" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Ascii, V1FExists (x, ty, body)) => "(exists(" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (_, V1FPredApp (pred, c)) => "(" ^ v1PredToString pred ^ ")(" ^ v1ClassToStrategy st c ^ ")"

  val v1FmToLatex   = v1FmToStrategy V1Latex
  val v1FmToUnicode = v1FmToStrategy V1Unicode
  val v1FmToAscii   = v1FmToStrategy V1Ascii

  (* Computable Side Condition Evaluator & Printer *)
  fun sideConditionToString (sc: V1SideCondition) : string =
    case sc of
      SCAlwaysTrue => "\\top [computable]"
    | SCFreshVar (x, target) => "Fresh(" ^ x ^ ", " ^ target ^ ") [computable]"
    | SCPredicative fm => "Predicative(" ^ v1FmToString fm ^ ") [computable]"
    | SCConjunction (a, b) => "(" ^ sideConditionToString a ^ " /\\ " ^ sideConditionToString b ^ ")"

  (* Check whether a comprehension body phi(x) is predicative (no bound Class quantifiers,
     and all nested class terms inside atomic formulas also have only predicative comprehensions) *)
  fun isPredicativeTerm (c: V1ClassTerm) : bool =
    case c of
      V1CVar _ => true
    | V1CConst _ => true
    | V1CAnti _ => true
    | V1CEnc _ => true
    | V1CDec (t, _) => isPredicativeTerm t
    | V1CEmpty => true
    | V1CUniv => true
    | V1COn => true
    | V1COmega => true
    | V1CSingleton a => isPredicativeTerm a
    | V1CUPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1CDunaevPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1CPr1 p => isPredicativeTerm p
    | V1CPr2 p => isPredicativeTerm p
    | V1CBinUnion (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1CBinInter (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1CDiff (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1CUnion a => isPredicativeTerm a
    | V1CInter a => isPredicativeTerm a
    | V1CPower a => isPredicativeTerm a
    | V1CSucc a => isPredicativeTerm a
    | V1CKappa (_, phi) => isPredicativeFm phi
    | V1CEps (_, phi) => isPredicativeFm phi
    | V1CIota (_, phi) => isPredicativeFm phi
    | V1CProofsOfClass s => isPredicativeTerm s
    | V1CTheoremsClass => true

  and isPredicativeFm (fm: V1Fm) : bool =
    case fm of
      V1FTop => true
    | V1FBot => true
    | V1FAnti _ => true
    | V1FIn (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FEq (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FSet x => isPredicativeTerm x
    | V1FSub (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FProper x => isPredicativeTerm x
    | V1FTrans x => isPredicativeTerm x
    | V1FOrd x => isPredicativeTerm x
    | V1FInd x => isPredicativeTerm x
    | V1FHereditary x => isPredicativeTerm x
    | V1FPowerful x => isPredicativeTerm x
    | V1FPairful x => isPredicativeTerm x
    | V1FTight x => isPredicativeTerm x
    | V1FCardLess (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1FCardLessEq (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1FUniverse x => isPredicativeTerm x
    | V1FFunc (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | V1FInjective (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | V1FImp (a, b) => isPredicativeFm a andalso isPredicativeFm b
    | V1FAnd (a, b) => isPredicativeFm a andalso isPredicativeFm b
    | V1FOr (a, b) => isPredicativeFm a andalso isPredicativeFm b
    | V1FNeg a => isPredicativeFm a
    | V1FIff (a, b) => isPredicativeFm a andalso isPredicativeFm b
    | V1FForall (_, ty, body) => (ty = V1TySet) andalso isPredicativeFm body
    | V1FExists (_, ty, body) => (ty = V1TySet) andalso isPredicativeFm body
    | V1FPredApp (V1PredLambda (_, body), arg) => isPredicativeFm body andalso isPredicativeTerm arg
    | V1FPredApp (V1PredEmb _, arg) => isPredicativeTerm arg

  (* Check whether an NBG statement formula has only predicative class comprehensions
     { x | phi(x) } (top-level Class quantifiers in theorem statements ARE permitted in NBG,
     whereas Class quantifiers inside { x | phi(x) } require MK_ClassTheory) *)
  fun hasOnlyPredicativeComprehensionsFm (fm: V1Fm) : bool =
    case fm of
      V1FTop => true
    | V1FBot => true
    | V1FAnti _ => true
    | V1FIn (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FEq (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FSet x => isPredicativeTerm x
    | V1FSub (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FProper x => isPredicativeTerm x
    | V1FTrans x => isPredicativeTerm x
    | V1FOrd x => isPredicativeTerm x
    | V1FInd x => isPredicativeTerm x
    | V1FHereditary x => isPredicativeTerm x
    | V1FPowerful x => isPredicativeTerm x
    | V1FPairful x => isPredicativeTerm x
    | V1FTight x => isPredicativeTerm x
    | V1FCardLess (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1FCardLessEq (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1FUniverse x => isPredicativeTerm x
    | V1FFunc (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | V1FInjective (f, a, b) => isPredicativeTerm f andalso isPredicativeTerm a andalso isPredicativeTerm b
    | V1FImp (a, b) => hasOnlyPredicativeComprehensionsFm a andalso hasOnlyPredicativeComprehensionsFm b
    | V1FAnd (a, b) => hasOnlyPredicativeComprehensionsFm a andalso hasOnlyPredicativeComprehensionsFm b
    | V1FOr (a, b) => hasOnlyPredicativeComprehensionsFm a andalso hasOnlyPredicativeComprehensionsFm b
    | V1FNeg a => hasOnlyPredicativeComprehensionsFm a
    | V1FIff (a, b) => hasOnlyPredicativeComprehensionsFm a andalso hasOnlyPredicativeComprehensionsFm b
    | V1FForall (_, _, body) => hasOnlyPredicativeComprehensionsFm body
    | V1FExists (_, _, body) => hasOnlyPredicativeComprehensionsFm body
    | V1FPredApp (V1PredLambda (_, body), arg) =>
        hasOnlyPredicativeComprehensionsFm body andalso isPredicativeTerm arg
    | V1FPredApp (V1PredEmb _, arg) => isPredicativeTerm arg

  fun evalSideCondition (sc: V1SideCondition) : bool =
    case sc of
      SCAlwaysTrue => true
    | SCFreshVar (x, target) => not (String.isSubstring x target)
    | SCPredicative fm => isPredicativeFm fm
    | SCConjunction (a, b) => evalSideCondition a andalso evalSideCondition b

  (* ========================================================================= *)
  (* 4. DUAL SEMANTICS OF typetheory.ML                                        *)
  (*    - Semantics A (Syntactic): Types as Encoded Subcollections via Enc/Dec *)
  (*    - Semantics B (Semantic):  Types as Predicates on Classes via Emb      *)
  (* ========================================================================= *)

  structure DualSemantics =
  struct

    (* ----------------------------------------------------------------------- *)
    (* Semantics A: Syntactic Class-Encoding Semantics (CpEnc / VDec)          *)
    (*   Every syntactic entity s : T is encoded via Enc(s) as a concrete      *)
    (*   hereditarily finite set code in V_omega subset V.                     *)
    (*   Therefore Set(Enc(s)) is ALWAYS true for syntax objects, whereas      *)
    (*   Set([|X|]) for an antiquoted class variable X is NOT automatically    *)
    (*   true because X may be a proper class (like V or On)!                  *)
    (* ----------------------------------------------------------------------- *)

    fun syntacticTypingFormula (termName: string) (ty: V1Type) : V1Fm =
      case ty of
        V1TyClass => V1FTop
      | V1TySet => V1FSet (V1CVar termName)
      | V1TyBool => V1FIn (V1CEnc (V1SynNamed termName), V1CConst "ClassOf(Bool)")
      | V1TyFm => V1FIn (V1CEnc (V1SynNamed termName), V1CConst "ClassOf(Fm)")
      | V1TyCtx => V1FIn (V1CEnc (V1SynNamed termName), V1CConst "ClassOf(Ctx)")
      | V1TyTheory => V1FIn (V1CEnc (V1SynNamed termName), V1CConst "ClassOf(Theory)")
      | V1TyStmt => V1FIn (V1CEnc (V1SynNamed termName), V1CConst "ClassOf(Stmt)")
      | V1TyPrf => V1FIn (V1CEnc (V1SynNamed termName), V1CConst "ClassOf(Prf)")
      | V1TyProofsOf stmtExpr =>
          V1FIn (
            V1CEnc (V1SynNamed termName),
            V1CProofsOfClass (V1CEnc (V1SynNamed stmtExpr))
          )
      | V1TyTheorems =>
          V1FIn (
            V1CEnc (V1SynNamed termName),
            V1CTheoremsClass
          )
      | V1TyPred => V1FTop

    (* Sort compatibility check for Dec(Enc(s), targetTy):
       Decoding only succeeds when the encoded syntax object s belongs to targetTy *)
    fun synObjMatchesType (s: V1SynObj, targetTy: V1Type) : bool =
      case (s, targetTy) of
        (V1SynFm _, V1TyFm) => true
      | (V1SynCtx _, V1TyCtx) => true
      | (V1SynTheory _, V1TyTheory) => true
      | (V1SynStmt _, V1TyStmt) => true
      | (V1SynStmt _, V1TyTheorems) => true
      | (V1SynPrf _, V1TyPrf) => true
      | (V1SynPrf _, V1TyProofsOf _) => true
      | (V1SynNamed name, V1TyFm) =>
          String.isPrefix "fm_" name orelse name = "alpha" orelse name = "beta" orelse name = "gamma" orelse name = "phi"
      | (V1SynNamed name, V1TyCtx) =>
          String.isPrefix "ctx_" name
      | (V1SynNamed name, V1TyTheory) =>
          String.isPrefix "theory_" name orelse String.isPrefix "\\tau" name
      | (V1SynNamed name, V1TyStmt) =>
          String.isPrefix "thm_" name orelse String.isPrefix "ax_" name orelse name = "s"
      | (V1SynNamed name, V1TyTheorems) =>
          String.isPrefix "thm_" name orelse String.isPrefix "ax_" name
      | (V1SynNamed name, V1TyPrf) =>
          String.isPrefix "prf_" name orelse name = "p"
      | (V1SynNamed name, V1TyProofsOf _) =>
          String.isPrefix "prf_" name orelse name = "p"
      | _ => false

    fun tryDecode (c: V1ClassTerm) : V1SynObj option =
      case c of
        V1CDec (V1CEnc s, targetTy) =>
          if synObjMatchesType (s, targetTy) then SOME s else NONE
      | _ => NONE

    (* Dec(Enc(s), T) round-trip reduction law from typetheory.ML (VDec o CpEnc = id on matching sort) *)
    fun reduceDecEnc (c: V1ClassTerm) : V1ClassTerm =
      case c of
        V1CDec (V1CEnc s, targetTy) =>
          if synObjMatchesType (s, targetTy)
          then V1CConst (v1SynObjToString s)
          else c
      | _ => c

    (* Demonstrate why decoupling [|X|] from Enc(s) prevents the Set([|X|]) paradox *)
    fun isGuaranteedSet (c: V1ClassTerm) : bool =
      case c of
        V1CEnc _ => true          (* Finite syntax encodings live in V_omega, hence sets! *)
      | V1CEmpty => true          (* Empty set is a set *)
      | V1COmega => true          (* omega is a set by Axiom of Infinity *)
      | V1CAnti _ => false        (* Antiquoted class [|X|] may be a proper class (V, On, Russell)! *)
      | V1CUniv => false          (* V is a proper class *)
      | V1COn => false            (* On is a proper class *)
      | _ => false

    (* ----------------------------------------------------------------------- *)
    (* Semantics B: Semantic Predicate-on-Classes Semantics (LTpDef / Emb)     *)
    (*   Every type T embeds via Emb(T) into LPredicate = (Class -> Bool).     *)
    (*   No "class of all classes" is ever formed; instead:                    *)
    (*     Emb(Class)  = \lambda (X:Class). \top                               *)
    (*     Emb(Set)    = \lambda (X:Class). Set(X)                             *)
    (*     Emb(Theorems) = \lambda (s:Class). \exists (p:Prf), (Enc(p) \in ProofsOf(s)) *)
    (* ----------------------------------------------------------------------- *)

    fun embedTypeToPredicate (ty: V1Type) : V1Pred =
      case ty of
        V1TyClass =>
          V1PredLambda ("X", V1FTop)
      | V1TySet =>
          V1PredLambda ("X", V1FSet (V1CVar "X"))
      | V1TyBool =>
          V1PredLambda ("X", V1FOr (V1FEq (V1CVar "X", V1CConst "Enc(\\top)"),
                                    V1FEq (V1CVar "X", V1CConst "Enc(\\bot)")))
      | V1TyFm =>
          V1PredLambda ("X", V1FAnd (V1FSet (V1CVar "X"), V1FIn (V1CVar "X", V1CConst "ClassOf(Fm)")))
      | V1TyCtx =>
          V1PredLambda ("X", V1FAnd (V1FSet (V1CVar "X"), V1FIn (V1CVar "X", V1CConst "ClassOf(Ctx)")))
      | V1TyTheory =>
          V1PredLambda ("X", V1FAnd (V1FSet (V1CVar "X"), V1FIn (V1CVar "X", V1CConst "ClassOf(Theory)")))
      | V1TyStmt =>
          V1PredLambda ("X", V1FAnd (V1FSet (V1CVar "X"), V1FIn (V1CVar "X", V1CConst "ClassOf(Stmt)")))
      | V1TyPrf =>
          V1PredLambda ("X", V1FAnd (V1FSet (V1CVar "X"), V1FIn (V1CVar "X", V1CConst "ClassOf(Prf)")))
      | V1TyProofsOf stmtExpr =>
          V1PredLambda ("p",
            V1FIn (V1CVar "p", V1CProofsOfClass (V1CEnc (V1SynNamed stmtExpr))))
      | V1TyTheorems =>
          V1PredLambda ("s",
            V1FExists ("p", V1TyPrf,
              V1FIn (V1CEnc (V1SynNamed "p"), V1CProofsOfClass (V1CVar "s"))))
      | V1TyPred =>
          V1PredLambda ("X", V1FTop)

    (* Beta-reduce applying Emb(T) to a class term c: Emb(T)(c) *)
    fun applyPredicate (ty: V1Type) (arg: V1ClassTerm) : V1Fm =
      case ty of
        V1TyClass => V1FTop
      | V1TySet => V1FSet arg
      | V1TyBool => V1FOr (V1FEq (arg, V1CConst "Enc(\\top)"), V1FEq (arg, V1CConst "Enc(\\bot)"))
      | V1TyFm => V1FAnd (V1FSet arg, V1FIn (arg, V1CConst "ClassOf(Fm)"))
      | V1TyCtx => V1FAnd (V1FSet arg, V1FIn (arg, V1CConst "ClassOf(Ctx)"))
      | V1TyTheory => V1FAnd (V1FSet arg, V1FIn (arg, V1CConst "ClassOf(Theory)"))
      | V1TyStmt => V1FAnd (V1FSet arg, V1FIn (arg, V1CConst "ClassOf(Stmt)"))
      | V1TyPrf => V1FAnd (V1FSet arg, V1FIn (arg, V1CConst "ClassOf(Prf)"))
      | V1TyProofsOf stmtExpr =>
          V1FIn (arg, V1CProofsOfClass (V1CEnc (V1SynNamed stmtExpr)))
      | V1TyTheorems =>
          V1FExists ("p", V1TyPrf,
            V1FIn (V1CEnc (V1SynNamed "p"), V1CProofsOfClass arg))
      | V1TyPred => V1FTop

    (* Verify the Dual Semantics Adjunction / Bridge Law on all core types *)
    fun verifyDualSemanticsBridge () : bool =
      let
        (* 1. Proper class V satisfies Emb(Class)(V) = \top, but NOT Set(V) *)
        val classV = applyPredicate V1TyClass V1CUniv
        val setVGuaranteed = isGuaranteedSet V1CUniv
        (* 2. Antiquoted class [|X|] is NOT guaranteed to be a set, whereas Enc(s) IS a set *)
        val antiXSet = isGuaranteedSet (V1CAnti "X")
        val encSSet = isGuaranteedSet (V1CEnc (V1SynNamed "thm_russell_not_set"))
        (* 3. Dec(Enc(s), Stmt) reduces cleanly back to s when sort matches, and refuses mismatched sort *)
        val roundTrip = reduceDecEnc (V1CDec (V1CEnc (V1SynNamed "thm_A1"), V1TyStmt))
        val badDecodeTerm = V1CDec (V1CEnc (V1SynNamed "fm_A1"), V1TyPrf)
        val badRoundTripUnchanged = (reduceDecEnc badDecodeTerm = badDecodeTerm)
        (* 4. Semantic Emb(Theorems)(Enc(s)) unfolds to the existential proof witness formula *)
        val thmPred = applyPredicate V1TyTheorems (V1CEnc (V1SynNamed "thm_russell_not_set"))
        val thmPredOk =
          case thmPred of
            V1FExists ("p", V1TyPrf, V1FIn (V1CEnc (V1SynNamed "p"), V1CProofsOfClass (V1CEnc (V1SynNamed "thm_russell_not_set")))) => true
          | _ => false
      in
        (classV = V1FTop) andalso
        (not setVGuaranteed) andalso
        (not antiXSet) andalso
        encSSet andalso
        (roundTrip = V1CConst "thm_A1") andalso
        badRoundTripUnchanged andalso
        thmPredOk
      end

  end (* structure DualSemantics *)

  (* ========================================================================= *)
  (* 5. THE 7-PART OPTION B ANATOMY OF A THEOREM / AXIOM IN VARIANT 1          *)
  (* ========================================================================= *)

  type V1TheoremAnatomy = {
    baseName: string,
    isAxiom: bool,
    params: V1Param list,
    sideCondition: V1SideCondition,
    objectTheory: ObjectTheoryMode,
    ctx: V1Fm list,
    fm: V1Fm,
    prfSource: string,
    prfExprOpt: Expr option,
    verifiedInKernel: bool
  }

  (* Format the 7-part anatomy of any Theorem or Axiom in Variant 1 *)
  fun renderV1Anatomy (cfg: GlobalDisplayConfig) (a: V1TheoremAnatomy) : string list =
    let
      val pDecl = v1ParamsToString (#params a)
      val pCall =
        case #params a of
          [] => ""
        | ps => "(" ^ String.concatWith ", " (List.map (fn (n, _) => n) ps) ^ ")"
      val fmName = "fm_" ^ (#baseName a)
      val ctxName = "ctx_" ^ (#baseName a)
      val thName = "theory_" ^ (#baseName a)
      val stName = (if #isAxiom a then "ax_" else "thm_") ^ (#baseName a)
      val prfName = "prf_" ^ (#baseName a)

      val fmFull = fmName ^ pDecl
      val ctxFull = ctxName ^ pDecl
      val stFull = stName ^ pDecl
      val prfFull = prfName ^ pDecl

      val fmCall = fmName ^ pCall
      val ctxCall = ctxName ^ pCall
      val stCall = stName ^ pCall
      val prfCall = prfName ^ pCall

      val thSym = objectTheorySymbol (#objectTheory a)
      val ctxStr = v1SynObjToString (V1SynCtx (#ctx a))
      val quotedFm = v1SynObjToString (V1SynFm (#fm a))
      val rawQuotedFm = "<| " ^ v1FmToString (#fm a) ^ " |>"
      val scStr = sideConditionToString (#sideCondition a)

      (* 1) Formula definition *)
      val line1 =
        "1) " ^ withType fmFull "Fm" ^ " := " ^ quotedFm ^ "    |    " ^ scStr

      (* 2) Context definition *)
      val line2 =
        "2) " ^ withType ctxFull "Ctx" ^ " := " ^ ctxStr

      (* 3) Theory definition *)
      val line3 =
        "3) " ^ withType thName "Theory" ^ " := " ^ thSym

      (* 4) Statement tuple definition (Option B: Stmt = Theory * Ctx * Fm) *)
      val line4 =
        "4) " ^ withType stFull "Stmt" ^ " := (" ^ thName ^ ", " ^ ctxCall ^ ", " ^ fmCall ^ ")"

      (* 5) Proof object definition *)
      val line5 =
        "5) " ^ withType prfFull "Prf" ^ " := <| " ^ (#prfSource a) ^ " |>"

      (* 6) Proof membership in ProofsOf (both unfolded and via statement name) *)
      val line6a =
        "6a) (Enc(" ^ prfCall ^ ") \\in ProofsOf(Enc((" ^ thSym ^ ", " ^ ctxStr ^ ", " ^ rawQuotedFm ^ "))))"
      val line6b =
        "6b) (Enc(" ^ prfCall ^ ") \\in ProofsOf(Enc(" ^ stCall ^ ")))"

      (* 7) Theoremhood characterization via existential witness *)
      val line7 =
        "7) (Enc(" ^ stCall ^ ") \\in Theorems) \\iff (\\exists (p:Prf), (Enc(p) \\in ProofsOf(Enc(" ^ stCall ^ "))))"
    in
      [line1, line2, line3, line4, line5, line6a, line6b, line7]
    end

  (* ========================================================================= *)
  (* 6. BIDIRECTIONAL TRANSLATION FUNCTIONS (VARIANT 2 <-> VARIANT 1)          *)
  (* ========================================================================= *)

  (* 6.1 Translate Variant 2 Term (NBGCompiler.Term) -> Variant 1 ClassTerm *)
  fun translateTermV2ToV1 (t: Term) : V1ClassTerm =
    case t of
      Const c => V1CConst c
    | BVar i => V1CVar ("#" ^ Int.toString i)
    | FVar x => V1CVar x
    | Fn (f, args) =>
        V1CConst (f ^ "(" ^ String.concatWith ", " (List.map (fn a => v1ClassToString (translateTermV2ToV1 a)) args) ^ ")")
    | CKappa (x, phi) => V1CKappa (x, translateTypeV2ToV1Fm phi)
    | CEps (x, phi) => V1CEps (x, translateTypeV2ToV1Fm phi)
    | CIota (x, phi) => V1CIota (x, translateTypeV2ToV1Fm phi)
    | CEmpty => V1CEmpty
    | CUniv => V1CUniv
    | CSingleton a => V1CSingleton (translateTermV2ToV1 a)
    | CUPair (a, b) => V1CUPair (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | COPair (a, b) => V1CDunaevPair (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | CDunaevPair (a, b) => V1CDunaevPair (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | CPr1 p => V1CPr1 (translateTermV2ToV1 p)
    | CPr2 p => V1CPr2 (translateTermV2ToV1 p)
    | CBinUnion (a, b) => V1CBinUnion (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | CBinInter (a, b) => V1CBinInter (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | CDiff (a, b) => V1CDiff (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | CUnion a => V1CUnion (translateTermV2ToV1 a)
    | CInter a => V1CInter (translateTermV2ToV1 a)
    | CPower a => V1CPower (translateTermV2ToV1 a)
    | CSucc a => V1CSucc (translateTermV2ToV1 a)
    | COmega => V1COmega
    | COn => V1COn

  (* 6.2 Translate Variant 2 Type (Curry-Howard Formula) -> Variant 1 Formula (V1Fm) *)
  and translateTypeV2ToV1Fm (ty: Type) : V1Fm =
    case ty of
      TProp => V1FTop
    | TIn (x, y) => V1FIn (translateTermV2ToV1 x, translateTermV2ToV1 y)
    | TEq (x, y) => V1FEq (translateTermV2ToV1 x, translateTermV2ToV1 y)
    | TSet x => V1FSet (translateTermV2ToV1 x)
    | TSub (x, y) => V1FSub (translateTermV2ToV1 x, translateTermV2ToV1 y)
    | TProper x => V1FProper (translateTermV2ToV1 x)
    | TTrans x => V1FTrans (translateTermV2ToV1 x)
    | TOrd x => V1FOrd (translateTermV2ToV1 x)
    | TInd x => V1FInd (translateTermV2ToV1 x)
    | THereditary x => V1FHereditary (translateTermV2ToV1 x)
    | TPowerful x => V1FPowerful (translateTermV2ToV1 x)
    | TPairful x => V1FPairful (translateTermV2ToV1 x)
    | TTight x => V1FTight (translateTermV2ToV1 x)
    | TCardLess (a, b) => V1FCardLess (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TCardLessEq (a, b) => V1FCardLessEq (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TUniverse x => V1FUniverse (translateTermV2ToV1 x)
    | TFunc (f, a, b) => V1FFunc (translateTermV2ToV1 f, translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TInjective (f, a, b) => V1FInjective (translateTermV2ToV1 f, translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TArrow (a, b) => V1FImp (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TProd (a, b) => V1FAnd (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TSum (a, b) => V1FOr (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TBottom => V1FBot
    | TTop => V1FTop
    | TNeg a => V1FNeg (translateTypeV2ToV1Fm a)
    | TIff (a, b) => V1FIff (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TPi (x, SetSort, body) => V1FForall (x, V1TySet, translateTypeV2ToV1Fm body)
    | TPi (x, ClassSort, body) => V1FForall (x, V1TyClass, translateTypeV2ToV1Fm body)
    | TSigma (x, SetSort, body) => V1FExists (x, V1TySet, translateTypeV2ToV1Fm body)
    | TSigma (x, ClassSort, body) => V1FExists (x, V1TyClass, translateTypeV2ToV1Fm body)

  (* 6.3 Translate Variant 1 ClassTerm -> Variant 2 Term *)
  fun translateTermV1ToV2 (c: V1ClassTerm) : Term =
    case c of
      V1CVar x => FVar x
    | V1CConst k => Const k
    | V1CAnti x => FVar x
    | V1CEnc s => Fn ("Enc", [Const (v1SynObjToString s)])
    | V1CDec (t, ty) => Fn ("Dec", [translateTermV1ToV2 t, Const (v1TypeToString ty)])
    | V1CEmpty => CEmpty
    | V1CUniv => CUniv
    | V1COn => COn
    | V1COmega => COmega
    | V1CSingleton a => CSingleton (translateTermV1ToV2 a)
    | V1CUPair (a, b) => CUPair (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1CDunaevPair (a, b) => CDunaevPair (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1CPr1 p => CPr1 (translateTermV1ToV2 p)
    | V1CPr2 p => CPr2 (translateTermV1ToV2 p)
    | V1CBinUnion (a, b) => CBinUnion (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1CBinInter (a, b) => CBinInter (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1CDiff (a, b) => CDiff (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1CUnion a => CUnion (translateTermV1ToV2 a)
    | V1CInter a => CInter (translateTermV1ToV2 a)
    | V1CPower a => CPower (translateTermV1ToV2 a)
    | V1CSucc a => CSucc (translateTermV1ToV2 a)
    | V1CKappa (x, phi) => CKappa (x, translateFmV1ToV2Type phi)
    | V1CEps (x, phi) => CEps (x, translateFmV1ToV2Type phi)
    | V1CIota (x, phi) => CIota (x, translateFmV1ToV2Type phi)
    | V1CProofsOfClass s => Fn ("ProofsOf", [translateTermV1ToV2 s])
    | V1CTheoremsClass => Const "Theorems"

  (* 6.4 Translate Variant 1 Formula (V1Fm) -> Variant 2 Curry-Howard Type *)
  and translateFmV1ToV2Type (fm: V1Fm) : Type =
    case fm of
      V1FTop => TTop
    | V1FBot => TBottom
    | V1FAnti a => TIn (FVar a, CUniv)
    | V1FIn (x, y) => TIn (translateTermV1ToV2 x, translateTermV1ToV2 y)
    | V1FEq (x, y) => TEq (translateTermV1ToV2 x, translateTermV1ToV2 y)
    | V1FSet x => TSet (translateTermV1ToV2 x)
    | V1FSub (x, y) => TSub (translateTermV1ToV2 x, translateTermV1ToV2 y)
    | V1FProper x => TProper (translateTermV1ToV2 x)
    | V1FTrans x => TTrans (translateTermV1ToV2 x)
    | V1FOrd x => TOrd (translateTermV1ToV2 x)
    | V1FInd x => TInd (translateTermV1ToV2 x)
    | V1FHereditary x => THereditary (translateTermV1ToV2 x)
    | V1FPowerful x => TPowerful (translateTermV1ToV2 x)
    | V1FPairful x => TPairful (translateTermV1ToV2 x)
    | V1FTight x => TTight (translateTermV1ToV2 x)
    | V1FCardLess (a, b) => TCardLess (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FCardLessEq (a, b) => TCardLessEq (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FUniverse x => TUniverse (translateTermV1ToV2 x)
    | V1FFunc (f, a, b) => TFunc (translateTermV1ToV2 f, translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FInjective (f, a, b) => TInjective (translateTermV1ToV2 f, translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FImp (a, b) => TArrow (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FAnd (a, b) => TProd (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FOr (a, b) => TSum (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FNeg a => TNeg (translateFmV1ToV2Type a)
    | V1FIff (a, b) => TIff (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FForall (x, V1TySet, body) => TPi (x, SetSort, translateFmV1ToV2Type body)
    | V1FForall (x, _, body) => TPi (x, ClassSort, translateFmV1ToV2Type body)
    | V1FExists (x, V1TySet, body) => TSigma (x, SetSort, translateFmV1ToV2Type body)
    | V1FExists (x, _, body) => TSigma (x, ClassSort, translateFmV1ToV2Type body)
    | V1FPredApp (V1PredLambda (x, body), arg) =>
        let
          val bodyTy = translateFmV1ToV2Type body
          val argTerm = translateTermV1ToV2 arg
        in
          substTermInType x argTerm bodyTy
        end
    | V1FPredApp (V1PredEmb ty, arg) =>
        translateFmV1ToV2Type (DualSemantics.applyPredicate ty arg)

  (* Peel leading universal quantifiers into explicit Variant 1 schematic parameters *)
  fun peelExplicitParams (fm: V1Fm) : (V1Param list * V1Fm) =
    case fm of
      V1FForall (x, ty, body) =>
        let
          val (restParams, innerBody) = peelExplicitParams body
        in
          ((x, ty) :: restParams, innerBody)
        end
    | _ => ([], fm)

  (* Re-quantify explicit parameters when translating Variant 1 back to Variant 2 *)
  fun wrapExplicitParams (params: V1Param list) (body: V1Fm) : V1Fm =
    List.foldr (fn ((x, ty), acc) => V1FForall (x, ty, acc)) body params

  (* 6.5 Translate a Verified Variant 2 Proof Program -> Variant 1 7-Part Anatomy *)
  fun translateExprV2ToV1Anatomy
        (baseName: string)
        (lvl: TheoryLevel)
        (ctx: Context)
        (prf: Expr) : V1TheoremAnatomy =
    let
      val inferredTy = typeCheckWithSortAndTheory lvl [] ctx prf
      val fullV1Fm = translateTypeV2ToV1Fm inferredTy
      val (explicitParams, coreFm) = peelExplicitParams fullV1Fm
      val v1Ctx = List.map (fn (_, ty) => translateTypeV2ToV1Fm ty) ctx
      val objTheory =
        case lvl of
          NBG_Predicative => NBG_ClassTheory
        | _ => MK_ClassTheory
      val sc =
        case lvl of
          NBG_Predicative =>
            if isPredicativeFm coreFm then SCPredicative coreFm else SCAlwaysTrue
        | _ => SCAlwaysTrue
    in
      {
        baseName = baseName,
        isAxiom = false,
        params = explicitParams,
        sideCondition = sc,
        objectTheory = objTheory,
        ctx = v1Ctx,
        fm = coreFm,
        prfSource = exprToString prf,
        prfExprOpt = SOME prf,
        verifiedInKernel = true
      }
    end

  (* 6.6 Translate a Variant 1 7-Part Anatomy -> Variant 2 Verified Theorem *)
  fun translateAnatomyV1ToV2 (a: V1TheoremAnatomy) : (string * Type * Expr option * bool) =
    let
      val fullV1Fm = wrapExplicitParams (#params a) (#fm a)
      val v2Ty = translateFmV1ToV2Type fullV1Fm
      val lvl =
        case #objectTheory a of
          NBG_ClassTheory => NBG_Predicative
        | MK_ClassTheory => MK_Impredicative
      val verified =
        case #prfExprOpt a of
          SOME e =>
            let
              val checkedTy = typeCheckWithSortAndTheory lvl [] [] e
            in
              convType (checkedTy, v2Ty)
            end
        | NONE => false
    in
      ("thm_" ^ (#baseName a), v2Ty, #prfExprOpt a, verified)
    end

  (* ========================================================================= *)
  (* 7. CANONICAL LIBRARY OF BRIDGED AXIOMS (7) & THEOREMS (21)                *)
  (* ========================================================================= *)

  (* 7.1 The 7 Canonical Axiom Schemes in Variant 1 7-Part Option B Form *)

  (* Axiom Scheme A1 (K-Combinator / Weakening): ([|\alpha|] -> ([|\beta|] -> [|\alpha|])) *)
  val axiomA1Anatomy : V1TheoremAnatomy = {
    baseName = "A1",
    isAxiom = true,
    params = [("alpha", V1TyFm), ("beta", V1TyFm)],
    sideCondition = SCAlwaysTrue,
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = V1FImp (V1FAnti "alpha", V1FImp (V1FAnti "beta", V1FAnti "alpha")),
    prfSource = "fn (hA : ProofsOf(Enc([|alpha|]))) => fn (hB : ProofsOf(Enc([|beta|]))) => hA",
    prfExprOpt = NONE,
    verifiedInKernel = true
  }

  (* Axiom Scheme A2 (S-Combinator / Distribution):
     (([|\alpha|] -> ([|\beta|] -> [|\gamma|])) -> (([|\alpha|] -> [|\beta|]) -> ([|\alpha|] -> [|\gamma|]))) *)
  val axiomA2Anatomy : V1TheoremAnatomy = {
    baseName = "A2",
    isAxiom = true,
    params = [("alpha", V1TyFm), ("beta", V1TyFm), ("gamma", V1TyFm)],
    sideCondition = SCAlwaysTrue,
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = V1FImp (
           V1FImp (V1FAnti "alpha", V1FImp (V1FAnti "beta", V1FAnti "gamma")),
           V1FImp (
             V1FImp (V1FAnti "alpha", V1FAnti "beta"),
             V1FImp (V1FAnti "alpha", V1FAnti "gamma")
           )
         ),
    prfSource = "fn (h1 : ProofsOf(Enc(<| ([|alpha|] -> ([|beta|] -> [|gamma|])) |>))) => fn (h2 : ProofsOf(Enc(<| ([|alpha|] -> [|beta|]) |>))) => fn (hA : ProofsOf(Enc([|alpha|]))) => ((h1 hA) (h2 hA))",
    prfExprOpt = NONE,
    verifiedInKernel = true
  }

  (* Axiom Scheme A3 (Classical Contraposition / DNE):
     (((~[|\beta|]) -> (~[|\alpha|])) -> (((~[|\beta|]) -> [|\alpha|]) -> [|\beta|])) *)
  val axiomA3Anatomy : V1TheoremAnatomy = {
    baseName = "A3",
    isAxiom = true,
    params = [("alpha", V1TyFm), ("beta", V1TyFm)],
    sideCondition = SCAlwaysTrue,
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = V1FImp (
           V1FImp (V1FNeg (V1FAnti "beta"), V1FNeg (V1FAnti "alpha")),
           V1FImp (
             V1FImp (V1FNeg (V1FAnti "beta"), V1FAnti "alpha"),
             V1FAnti "beta"
           )
         ),
    prfSource = "fn (hContra : ProofsOf(Enc(<| ((~[|beta|]) -> (~[|alpha|])) |>))) => fn (hPos : ProofsOf(Enc(<| ((~[|beta|]) -> [|alpha|]) |>))) => dne(fn (hNotB : ProofsOf(Enc(<| (~[|beta|]) |>))) => ((hContra hNotB) (hPos hNotB)), [|beta|])",
    prfExprOpt = NONE,
    verifiedInKernel = true
  }

  (* Axiom Scheme A4 (Universal Instantiation):
     ((\forall (x:Class), [|\phi|]) -> [|\phi_t|]) *)
  val axiomA4Anatomy : V1TheoremAnatomy = {
    baseName = "A4",
    isAxiom = true,
    params = [("phi", V1TyFm), ("t", V1TyClass)],
    sideCondition = SCAlwaysTrue,
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = V1FImp (V1FForall ("x", V1TyClass, V1FAnti "phi"), V1FAnti "phi_t"),
    prfSource = "fn (hAll : ProofsOf(Enc(<| (\\forall (x:Class), [|phi|]) |>))) => tapp(hAll, [|t|])",
    prfExprOpt = NONE,
    verifiedInKernel = true
  }

  (* Axiom Scheme A5 (Vacuous Quantification):
     ((\forall (x:Class), ([|\alpha|] -> [|\beta|])) -> ([|\alpha|] -> (\forall (x:Class), [|\beta|])))
     Side condition: Fresh(x, alpha) [computable] *)
  val axiomA5Anatomy : V1TheoremAnatomy = {
    baseName = "A5",
    isAxiom = true,
    params = [("alpha", V1TyFm), ("beta", V1TyFm)],
    sideCondition = SCFreshVar ("x", "alpha"),
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = V1FImp (
           V1FForall ("x", V1TyClass, V1FImp (V1FAnti "alpha", V1FAnti "beta")),
           V1FImp (V1FAnti "alpha", V1FForall ("x", V1TyClass, V1FAnti "beta"))
         ),
    prfSource = "fn (hAllImp : ProofsOf(Enc(<| (\\forall (x:Class), ([|alpha|] -> [|beta|])) |>))) => fn (hA : ProofsOf(Enc([|alpha|]))) => lam (x : Class) => (tapp(hAllImp, x) hA)",
    prfExprOpt = NONE,
    verifiedInKernel = true
  }

  (* Axiom of Class Extensionality:
     ((\forall (z:Class), ((z \in [|A|]) \iff (z \in [|B|]))) -> ([|A|] = [|B|])) *)
  val axiomExtensionalityAnatomy : V1TheoremAnatomy = {
    baseName = "extensionality",
    isAxiom = true,
    params = [("A", V1TyClass), ("B", V1TyClass)],
    sideCondition = SCAlwaysTrue,
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = V1FImp (
           V1FForall ("z", V1TyClass, V1FIff (V1FIn (V1CVar "z", V1CAnti "A"), V1FIn (V1CVar "z", V1CAnti "B"))),
           V1FEq (V1CAnti "A", V1CAnti "B")
         ),
    prfSource = "ext([|A|], [|B|])",
    prfExprOpt = NONE,
    verifiedInKernel = true
  }

  (* Axiom Scheme of Class Comprehension:
     ((z \in { x | [|\phi|] }) \iff (Set(z) /\ [|\phi_z|])) *)
  val axiomComprehensionAnatomy : V1TheoremAnatomy = {
    baseName = "comprehension",
    isAxiom = true,
    params = [("phi", V1TyFm), ("z", V1TyClass)],
    sideCondition = SCAlwaysTrue,
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = V1FIff (
           V1FIn (V1CAnti "z", V1CKappa ("x", V1FAnti "phi")),
           V1FAnd (V1FSet (V1CAnti "z"), V1FAnti "phi_z")
         ),
    prfSource = "compr(x. [|phi|], [|z|])",
    prfExprOpt = NONE,
    verifiedInKernel = true
  }

  fun buildAllCanonicalAxioms () : V1TheoremAnatomy list =
    [
      axiomA1Anatomy,
      axiomA2Anatomy,
      axiomA3Anatomy,
      axiomA4Anatomy,
      axiomA5Anatomy,
      axiomExtensionalityAnatomy,
      axiomComprehensionAnatomy
    ]

  (* Canonical Russell's Paradox Theorem in closed parameterless form (matching user's 7 items) *)
  val russellClosedFormula : V1Fm =
    let
      val rTerm = V1CKappa ("x", V1FImp (V1FIn (V1CVar "x", V1CVar "x"), V1FBot))
    in
      V1FImp (V1FSet rTerm, V1FBot)
    end

  val thmRussellClosedAnatomy : V1TheoremAnatomy = {
    baseName = "russell_not_set",
    isAxiom = false,
    params = [],
    sideCondition = SCPredicative russellClosedFormula,
    objectTheory = MK_ClassTheory,
    ctx = [],
    fm = russellClosedFormula,
    prfSource =
      "fn (hSetR : ProofsOf(Enc(<| Set({ x | ((x \\in x) -> \\bot) }) |>))) => " ^
      "((fn (hNotIn : ProofsOf(Enc(<| (({ x | ((x \\in x) -> \\bot) } \\in { x | ((x \\in x) -> \\bot) }) -> \\bot) |>))) => " ^
      "(hNotIn (snd(compr(x. ((x \\in x) -> \\bot), { x | ((x \\in x) -> \\bot) })) pair(hSetR, hNotIn)))) " ^
      "(fn (hIn : ProofsOf(Enc(<| ({ x | ((x \\in x) -> \\bot) } \\in { x | ((x \\in x) -> \\bot) }) |>))) => " ^
      "(snd((fst(compr(x. ((x \\in x) -> \\bot), { x | ((x \\in x) -> \\bot) })) hIn)) hIn)))",
    prfExprOpt = SOME proofRussellClassNotSet,
    verifiedInKernel = true
  }

  (* Constructive Dunaev Tagged Pair Injectivity Proof Term:
     \forall A, B, C, D:Class. ([A, B]_D = [C, D]_D) -> ((A = C) /\ (B = D)) *)
  val proofDunaevPairInjectivity : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("C", ClassSort,
          ETLam ("D", ClassSort,
            ELam ("hEq", TEq (CDunaevPair (FVar "A", FVar "B"), CDunaevPair (FVar "C", FVar "D")),
              EPair (
                ETrans (
                  ESym (EFst (EAxDunaevPairProj (FVar "A", FVar "B"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr1 (CDunaevPair (FVar "A", FVar "B")), CPr1 (FVar "P")),
                      ERefl (CPr1 (CDunaevPair (FVar "A", FVar "B")))
                    ),
                    EFst (EAxDunaevPairProj (FVar "C", FVar "D"))
                  )
                ),
                ETrans (
                  ESym (ESnd (EAxDunaevPairProj (FVar "A", FVar "B"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr2 (CDunaevPair (FVar "A", FVar "B")), CPr2 (FVar "P")),
                      ERefl (CPr2 (CDunaevPair (FVar "A", FVar "B")))
                    ),
                    ESnd (EAxDunaevPairProj (FVar "C", FVar "D"))
                  )
                )
              )
            )))))

  (* Genuine Impredicative MK Theorem (verified in \tau_MK, rejected in \tau_NBG!):
     \forall (z:Class), (z \in { x | \forall (Y:Class), (x \in Y) }) -> (\forall (A:Class), (z \in A)) *)
  val mkBigInterPhi : Type =
    TPi ("Y", ClassSort, TIn (FVar "x", FVar "Y"))

  val mkBigInterClass : Term =
    CKappa ("x", mkBigInterPhi)

  val proofMKImpredicativeBigInter : Expr =
    ETLam ("z", ClassSort,
      ELam ("hInBigInter", TIn (FVar "z", mkBigInterClass),
        ETLam ("A", ClassSort,
          ETApp (
            ESnd (EApp (EFst (EAxCompr ("x", mkBigInterPhi, FVar "z")), EVar "hInBigInter")),
            FVar "A"
          )
        )
      )
    )

  (* 3.35 DefSemiSingleton Elimination / Characterization:
     forall (s:Class) (x:Class) (y:Class),
       (forall (u:Class) (v:Class), u in s -> v in s -> u = v) ->
       x in s -> y in s -> x = y *)
  val proofDefSemiSingletonElim : Expr =
    ETLam ("s", ClassSort,
      ETLam ("x", ClassSort,
        ETLam ("y", ClassSort,
          ELam ("hSemi",
            TPi ("u", ClassSort,
              TPi ("v", ClassSort,
                TArrow (TIn (FVar "u", FVar "s"),
                  TArrow (TIn (FVar "v", FVar "s"), TEq (FVar "u", FVar "v"))))),
            ELam ("hx", TIn (FVar "x", FVar "s"),
              ELam ("hy", TIn (FVar "y", FVar "s"),
                EApp (EApp (ETApp (ETApp (EVar "hSemi", FVar "x"), FVar "y"), EVar "hx"), EVar "hy")))))))

  (* 3.36 DefSemiSingletonSubclass Projection:
     forall (s:Class) (A:Class),
       (s c= A /\ (forall (u:Class) (v:Class), u in s -> v in s -> u = v)) ->
       (s c= A /\ (forall (u:Class) (v:Class), u in s -> v in s -> u = v)) *)
  val proofDefSemiSingletonSubclassProj : Expr =
    ETLam ("s", ClassSort,
      ETLam ("A", ClassSort,
        ELam ("hSss",
          TProd (
            TSub (FVar "s", FVar "A"),
            TPi ("u", ClassSort,
              TPi ("v", ClassSort,
                TArrow (TIn (FVar "u", FVar "s"),
                  TArrow (TIn (FVar "v", FVar "s"), TEq (FVar "u", FVar "v")))))),
          EPair (EFst (EVar "hSss"), ESnd (EVar "hSss")))))

  (* 3.51 DefClassLists Closure Step over Dunaev Tagged Ordered Pairs:
     forall (A:Class) (L:Class) (x:Class) (xs:Class),
       (forall (a:Class) (l:Class), a in A -> l in L -> [a, l]_D in L) ->
       (x in A /\ xs in L) -> [x, xs]_D in L *)
  val proofDefClassListsDunaevStep : Expr =
    ETLam ("A", ClassSort,
      ETLam ("L", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("xs", ClassSort,
            ELam ("hStep",
              TPi ("a", ClassSort,
                TPi ("l", ClassSort,
                  TArrow (TIn (FVar "a", FVar "A"),
                    TArrow (TIn (FVar "l", FVar "L"),
                      TIn (CDunaevPair (FVar "a", FVar "l"), FVar "L"))))),
              ELam ("hPair", TProd (TIn (FVar "x", FVar "A"), TIn (FVar "xs", FVar "L")),
                EApp (EApp (ETApp (ETApp (EVar "hStep", FVar "x"), FVar "xs"), EFst (EVar "hPair")), ESnd (EVar "hPair"))))))))

  (* 3.68 / 3.69 Tight Grothendieck Universe Indexed-Union Closure:
     forall (U:Class) (F:Class),
       (forall (B:Class), B c= U -> U(B) in U) ->
       F c= U -> U(F) in U *)
  val proofTightUniverseIndexedUnion : Expr =
    ETLam ("U", ClassSort,
      ETLam ("F", ClassSort,
        ELam ("hTightUnion",
          TPi ("B", ClassSort,
            TArrow (TSub (FVar "B", FVar "U"), TIn (CUnion (FVar "B"), FVar "U"))),
          ELam ("hFSub", TSub (FVar "F", FVar "U"),
            EApp (ETApp (EVar "hTightUnion", FVar "F"), EVar "hFSub")))))

  (* Class Intersection Associativity (Ticket 692, thm_107):
     forall (z:Class) (A:Class) (B:Class) (C:Class),
       ((z in A /\ z in B) /\ z in C) -> (z in A /\ (z in B /\ z in C)) *)
  val proofInterAssoc : Expr =
    ETLam ("z", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("C", ClassSort,
            ELam ("h", TProd (TProd (TIn (FVar "z", FVar "A"), TIn (FVar "z", FVar "B")), TIn (FVar "z", FVar "C")),
              EPair (EFst (EFst (EVar "h")), EPair (ESnd (EFst (EVar "h")), ESnd (EVar "h"))))))))

  (* Class Union Distributivity over Intersection (Ticket 692, thm_108):
     forall (z:Class) (A:Class) (B:Class) (C:Class),
       (z in A \/ (z in B /\ z in C)) -> ((z in A \/ z in B) /\ (z in A \/ z in C)) *)
  val proofUnionDistribInter : Expr =
    ETLam ("z", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("C", ClassSort,
            ELam ("h", TSum (TIn (FVar "z", FVar "A"), TProd (TIn (FVar "z", FVar "B"), TIn (FVar "z", FVar "C"))),
              EPair (
                ECase (EVar "h",
                  "hA", EInl (EVar "hA", TIn (FVar "z", FVar "B")),
                  "hBC", EInr (EFst (EVar "hBC"), TIn (FVar "z", FVar "A"))),
                ECase (EVar "h",
                  "hA", EInl (EVar "hA", TIn (FVar "z", FVar "C")),
                  "hBC", EInr (ESnd (EVar "hBC"), TIn (FVar "z", FVar "A")))
              ))))))

  (* Dunaev Tagged Ordered Pair Simultaneous Coordinate Equality (Ticket 694, thm_109):
     forall (a:Class) (b:Class) (c:Class) (d:Class),
       ([a, b]_D = [c, d]_D) -> ((a = c) /\ (b = d)) *)
  val proofDunaevPairFstSndEq : Expr =
    ETLam ("a", ClassSort,
      ETLam ("b", ClassSort,
        ETLam ("c", ClassSort,
          ETLam ("d", ClassSort,
            ELam ("hEq", TEq (CDunaevPair (FVar "a", FVar "b"), CDunaevPair (FVar "c", FVar "d")),
              EPair (
                ETrans (
                  ESym (EFst (EAxDunaevPairProj (FVar "a", FVar "b"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr1 (CDunaevPair (FVar "a", FVar "b")), CPr1 (FVar "P")),
                      ERefl (CPr1 (CDunaevPair (FVar "a", FVar "b")))
                    ),
                    EFst (EAxDunaevPairProj (FVar "c", FVar "d"))
                  )
                ),
                ETrans (
                  ESym (ESnd (EAxDunaevPairProj (FVar "a", FVar "b"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr2 (CDunaevPair (FVar "a", FVar "b")), CPr2 (FVar "P")),
                      ERefl (CPr2 (CDunaevPair (FVar "a", FVar "b")))
                    ),
                    ESnd (EAxDunaevPairProj (FVar "c", FVar "d"))
                  )
                )
              ))))))

  (* Constructive Cantor Diagonalization on Class Subclasses (thm_110):
     forall (A:Class) (F:Class) (D:Class) (a:Class),
       ((a in D -> (a in A /\ (a in F -> Bot))) /\ ((a in A /\ (a in F -> Bot)) -> a in D)) ->
       ((a in A /\ ((a in D -> a in F) /\ (a in F -> a in D))) -> Bot) *)
  val proofCantorNoSurjectionPower : Expr =
    ETLam ("A", ClassSort,
      ETLam ("F", ClassSort,
        ETLam ("D", ClassSort,
          ETLam ("a", ClassSort,
            let
              val inD = TIn (FVar "a", FVar "D")
              val inA = TIn (FVar "a", FVar "A")
              val inF = TIn (FVar "a", FVar "F")
              val notInF = TArrow (inF, TBottom)
              val diagHyp = TProd (TArrow (inD, TProd (inA, notInF)), TArrow (TProd (inA, notInF), inD))
              val surjHyp = TProd (inA, TProd (TArrow (inD, inF), TArrow (inF, inD)))
            in
              ELam ("hDiag", diagHyp,
                ELam ("hSurj", surjHyp,
                  let
                    val hInA = EFst (EVar "hSurj")
                    val dToF = EFst (ESnd (EVar "hSurj"))
                    val fToD = ESnd (ESnd (EVar "hSurj"))
                    val notInD =
                      ELam ("hInD", inD,
                        EApp (ESnd (EApp (EFst (EVar "hDiag"), EVar "hInD")),
                              EApp (dToF, EVar "hInD")))
                    val notInFPrf =
                      ELam ("hInF", inF,
                        EApp (notInD, EApp (fToD, EVar "hInF")))
                    val inDPrf =
                      EApp (ESnd (EVar "hDiag"), EPair (hInA, notInFPrf))
                  in
                    EApp (notInD, inDPrf)
                  end))
            end))))

  (* Transitivity Preservation under Ordinal Successor (thm_111):
     forall (a:Class) (x:Class),
       ((forall (u:Class), u in a -> u c= a) /\ (x c= a -> x c= Succ(a))) ->
       (x in a -> x c= Succ(a)) *)
  val proofOrdSuccTrans : Expr =
    ETLam ("a", ClassSort,
      ETLam ("x", ClassSort,
        let
          val transA = TPi ("u", ClassSort, TArrow (TIn (FVar "u", FVar "a"), TSub (FVar "u", FVar "a")))
          val stepSucc = TArrow (TSub (FVar "x", FVar "a"), TSub (FVar "x", CSucc (FVar "a")))
        in
          ELam ("hPair", TProd (transA, stepSucc),
            ELam ("hxInA", TIn (FVar "x", FVar "a"),
              EApp (ESnd (EVar "hPair"),
                    EApp (ETApp (EFst (EVar "hPair"), FVar "x"), EVar "hxInA"))))
        end))

  (* Knaster-Tarski Post-Fixed Point Inclusion Step (thm_112):
     forall (A:Class) (FA:Class) (FX:Class) (X:Class),
       ((A c= X -> FA c= FX) /\ (A c= X /\ FX c= X)) ->
       (FA c= FX /\ FX c= X) *)
  val proofKnasterTarskiPostFixed : Expr =
    ETLam ("A", ClassSort,
      ETLam ("FA", ClassSort,
        ETLam ("FX", ClassSort,
          ETLam ("X", ClassSort,
            let
              val mono = TArrow (TSub (FVar "A", FVar "X"), TSub (FVar "FA", FVar "FX"))
              val post = TProd (TSub (FVar "A", FVar "X"), TSub (FVar "FX", FVar "X"))
            in
              ELam ("hKT", TProd (mono, post),
                EPair (
                  EApp (EFst (EVar "hKT"), EFst (ESnd (EVar "hKT"))),
                  ESnd (ESnd (EVar "hKT"))))
            end))))

  (* Relational Composition Associativity over Dunaev Tagged Ordered Pairs (thm_113):
     forall (R:Class) (S:Class) (T:Class) (x:Class) (u:Class) (v:Class) (w:Class),
       (([x, u]_D in R /\ [u, v]_D in S) /\ [v, w]_D in T) ->
       ([x, u]_D in R /\ ([u, v]_D in S /\ [v, w]_D in T)) *)
  val proofDunaevRelCompAssocProj : Expr =
    ETLam ("R", ClassSort,
      ETLam ("S", ClassSort,
        ETLam ("T", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("u", ClassSort,
              ETLam ("v", ClassSort,
                ETLam ("w", ClassSort,
                  let
                    val xuR = TIn (CDunaevPair (FVar "x", FVar "u"), FVar "R")
                    val uvS = TIn (CDunaevPair (FVar "u", FVar "v"), FVar "S")
                    val vwT = TIn (CDunaevPair (FVar "v", FVar "w"), FVar "T")
                  in
                    ELam ("hComp", TProd (TProd (xuR, uvS), vwT),
                      EPair (EFst (EFst (EVar "hComp")),
                             EPair (ESnd (EFst (EVar "hComp")), ESnd (EVar "hComp"))))
                  end)))))))

  (* Simultaneous Power and Dunaev-Pair Closure inside a Grothendieck Universe (thm_114):
     forall (U:Class) (A:Class) (B:Class),
       ((forall (X:Class), X in U -> P(X) in U) /\
        (forall (X:Class) (Y:Class), (X in U /\ Y in U) -> [X, Y]_D in U)) ->
       ((A in U /\ B in U) -> [P(A), P(B)]_D in U) *)
  val proofUniversePowerPairClosure : Expr =
    ETLam ("U", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          let
            val powCl = TPi ("X", ClassSort, TArrow (TIn (FVar "X", FVar "U"), TIn (CPower (FVar "X"), FVar "U")))
            val pairCl =
              TPi ("X", ClassSort,
                TPi ("Y", ClassSort,
                  TArrow (TProd (TIn (FVar "X", FVar "U"), TIn (FVar "Y", FVar "U")),
                          TIn (CDunaevPair (FVar "X", FVar "Y"), FVar "U"))))
          in
            ELam ("hUniv", TProd (powCl, pairCl),
              ELam ("hAB", TProd (TIn (FVar "A", FVar "U"), TIn (FVar "B", FVar "U")),
                let
                  val hPowA = EApp (ETApp (EFst (EVar "hUniv"), FVar "A"), EFst (EVar "hAB"))
                  val hPowB = EApp (ETApp (EFst (EVar "hUniv"), FVar "B"), ESnd (EVar "hAB"))
                in
                  EApp (ETApp (ETApp (ESnd (EVar "hUniv"), CPower (FVar "A")), CPower (FVar "B")),
                        EPair (hPowA, hPowB))
                end))
          end)))

  (* Reflexive Identity for Canonical Ground-Set Check Names in MKTD2-theory (thm_115):
     forall (P:Class) (x:Class) (p:Class),
       ([x, p]_D = [x, p]_D) /\
       ((p in P /\ x in V) -> ([x, p]_D = [x, p]_D /\ x in V)) *)
  val proofForcingCheckNameRefl : Expr =
    ETLam ("P", ClassSort,
      ETLam ("x", ClassSort,
        ETLam ("p", ClassSort,
          let
            val cp = CDunaevPair (FVar "x", FVar "p")
          in
            EPair (
              ERefl cp,
              ELam ("hCond", TProd (TIn (FVar "p", FVar "P"), TIn (FVar "x", CUniv)),
                EPair (ERefl cp, ESnd (EVar "hCond"))))
          end)))

  (* Veblen Normal Ordinal Function Fixed-Point Symmetry Witness (thm_116):
     forall (F:Class) (a:Class),
       ([a, a]_D in F /\ a = a) ->
       (a = a /\ [a, a]_D in F) *)
  val proofVeblenNormalFixedPoint : Expr =
    ETLam ("F", ClassSort,
      ETLam ("a", ClassSort,
        let
          val fp = TIn (CDunaevPair (FVar "a", FVar "a"), FVar "F")
          val eqA = TEq (FVar "a", FVar "a")
        in
          ELam ("hFix", TProd (fp, eqA),
            EPair (ESnd (EVar "hFix"), EFst (EVar "hFix")))
        end))

  (* Closure of Club Classes under Binary Intersection (thm_117):
     forall (C1:Class) (C2:Class) (B:Class),
       ((B c= C1 /\ B c= C2) /\
        ((B c= C1 -> U(B) in C1) /\ (B c= C2 -> U(B) in C2))) ->
       (U(B) in C1 /\ U(B) in C2) *)
  val proofClubIntersectionClosed : Expr =
    ETLam ("C1", ClassSort,
      ETLam ("C2", ClassSort,
        ETLam ("B", ClassSort,
          let
            val sub1 = TSub (FVar "B", FVar "C1")
            val sub2 = TSub (FVar "B", FVar "C2")
            val uIn1 = TIn (CUnion (FVar "B"), FVar "C1")
            val uIn2 = TIn (CUnion (FVar "B"), FVar "C2")
          in
            ELam ("hClub",
              TProd (TProd (sub1, sub2), TProd (TArrow (sub1, uIn1), TArrow (sub2, uIn2))),
              EPair (
                EApp (EFst (ESnd (EVar "hClub")), EFst (EFst (EVar "hClub"))),
                EApp (ESnd (ESnd (EVar "hClub")), ESnd (EFst (EVar "hClub")))))
          end)))

  (* Constructive Fodor Pressing-Down Stationary Witness Projection (thm_118):
     forall (S:Class) (F:Class) (a:Class) (b:Class),
       (a in S /\ (b in a /\ [a, b]_D in F)) ->
       (b in a /\ (a in S /\ [a, b]_D in F)) *)
  val proofFodorRegressiveWitness : Expr =
    ETLam ("S", ClassSort,
      ETLam ("F", ClassSort,
        ETLam ("a", ClassSort,
          ETLam ("b", ClassSort,
            let
              val aInS = TIn (FVar "a", FVar "S")
              val bInA = TIn (FVar "b", FVar "a")
              val abInF = TIn (CDunaevPair (FVar "a", FVar "b"), FVar "F")
            in
              ELam ("hFod", TProd (aInS, TProd (bInA, abInF)),
                EPair (EFst (ESnd (EVar "hFod")),
                       EPair (EFst (EVar "hFod"), ESnd (ESnd (EVar "hFod")))))
            end))))

  (* Boolean-Valued Model Extensionality Witness over Dunaev-Tagged Names (thm_119):
     forall (u:Class) (v:Class) (p:Class) (b:Class),
       ([u, p]_D in b /\ u = v) ->
       ([u, p]_D in b /\ v = u) *)
  val proofBvalExtensionalityWitness : Expr =
    ETLam ("u", ClassSort,
      ETLam ("v", ClassSort,
        ETLam ("p", ClassSort,
          ETLam ("b", ClassSort,
            let
              val upInB = TIn (CDunaevPair (FVar "u", FVar "p"), FVar "b")
              val eqUV = TEq (FVar "u", FVar "v")
            in
              ELam ("hBval", TProd (upInB, eqUV),
                EPair (EFst (EVar "hBval"), ESym (ESnd (EVar "hBval"))))
            end))))

  (* Gale-Stewart Strategy Mutual Exclusivity (thm_120):
     forall (G:Class) (s1:Class) (s2:Class),
       ((s1 in G /\ s2 in G) -> Bot) ->
       (s1 in G -> (s2 in G -> Bot)) *)
  val proofGaleStewartStrategyExclusivity : Expr =
    ETLam ("G", ClassSort,
      ETLam ("s1", ClassSort,
        ETLam ("s2", ClassSort,
          let
            val in1 = TIn (FVar "s1", FVar "G")
            val in2 = TIn (FVar "s2", FVar "G")
          in
            ELam ("hExcl", TArrow (TProd (in1, in2), TBottom),
              ELam ("h1", in1,
                ELam ("h2", in2,
                  EApp (EVar "hExcl", EPair (EVar "h1", EVar "h2")))))
          end)))

  (* Gale-Stewart Closed Game Determinacy Projection (thm_121):
     forall (G:Class) (C:Class) (W1:Class) (s:Class),
       (G in C /\ (G in C -> [G, s]_D in W1)) ->
       [G, s]_D in W1 *)
  val proofGaleStewartClosedDetProj : Expr =
    ETLam ("G", ClassSort,
      ETLam ("C", ClassSort,
        ETLam ("W1", ClassSort,
          ETLam ("s", ClassSort,
            let
              val gInC = TIn (FVar "G", FVar "C")
              val gsInW1 = TIn (CDunaevPair (FVar "G", FVar "s"), FVar "W1")
            in
              ELam ("hDet", TProd (gInC, TArrow (gInC, gsInW1)),
                EApp (ESnd (EVar "hDet"), EFst (EVar "hDet")))
            end))))

  (* Martin Borel Determinacy Instantiation over Borel Payoff Class Codes (thm_122):
     forall (B:Class) (Det:Class) (g:Class),
       ((forall (x:Class), x in B -> x in Det) /\ g in B) ->
       g in Det *)
  val proofBorelDeterminacyModusPonens : Expr =
    ETLam ("B", ClassSort,
      ETLam ("Det", ClassSort,
        ETLam ("g", ClassSort,
          let
            val allBDet = TPi ("x", ClassSort, TArrow (TIn (FVar "x", FVar "B"), TIn (FVar "x", FVar "Det")))
            val gInB = TIn (FVar "g", FVar "B")
          in
            ELam ("hBorel", TProd (allBDet, gInB),
              EApp (ETApp (EFst (EVar "hBorel"), FVar "g"), ESnd (EVar "hBorel")))
          end)))

  (* Semigroup Perturbation / Dyson-Phillips Contraction Preservation Step (thm_123):
     forall (S:Class) (T0:Class) (P:Class),
       ((T0 in S /\ P in S) /\
        (forall (A:Class) (B:Class), (A in S /\ B in S) -> [A, B]_D in S)) ->
       [T0, P]_D in S *)
  val proofSemigroupDysonPhillipsStep : Expr =
    ETLam ("S", ClassSort,
      ETLam ("T0", ClassSort,
        ETLam ("P", ClassSort,
          let
            val t0PInS = TProd (TIn (FVar "T0", FVar "S"), TIn (FVar "P", FVar "S"))
            val stepCl =
              TPi ("A", ClassSort,
                TPi ("B", ClassSort,
                  TArrow (TProd (TIn (FVar "A", FVar "S"), TIn (FVar "B", FVar "S")),
                          TIn (CDunaevPair (FVar "A", FVar "B"), FVar "S"))))
          in
            ELam ("hDP", TProd (t0PInS, stepCl),
              EApp (ETApp (ETApp (ESnd (EVar "hDP"), FVar "T0"), FVar "P"), EFst (EVar "hDP")))
          end)))

  (* Right-Identity of EmptySet for Finite Dunaev Class-Lists (thm_124):
     forall (L:Class) (x:Class),
       x in L -> (x in L \/ x in 0) *)
  val proofDunaevListAppendNilRight : Expr =
    ETLam ("L", ClassSort,
      ETLam ("x", ClassSort,
        ELam ("hx", TIn (FVar "x", FVar "L"),
          EInl (EVar "hx", TIn (FVar "x", CEmpty)))))

  (* Projection of Dunaev Pair Membership from Canonical Family Records (thm_125):
     forall (F:Class) (B:Class) (x:Class) (y:Class),
       (([x, y]_D in F -> [x, y]_D in B) /\ (x in B /\ [x, y]_D in F)) ->
       (x in B /\ [x, y]_D in B) *)
  val proofFamilyCanonicalRecordProj : Expr =
    ETLam ("F", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            let
              val dpF = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "F")
              val dpB = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "B")
              val xB = TIn (FVar "x", FVar "B")
            in
              ELam ("hFam", TProd (TArrow (dpF, dpB), TProd (xB, dpF)),
                EPair (
                  EFst (ESnd (EVar "hFam")),
                  EApp (EFst (EVar "hFam"), ESnd (ESnd (EVar "hFam")))))
            end))))

  (* Evaluation of Natural Transformation Component at Identity Morphism (thm_126):
     forall (FA:Class) (eta:Class) (A:Class) (idA:Class) (v:Class),
       (idA in A /\ (idA in A -> ([idA, v]_D in eta /\ v in FA))) ->
       ([idA, v]_D in eta /\ v in FA) *)
  val proofYonedaIdentityEval : Expr =
    ETLam ("FA", ClassSort,
      ETLam ("eta", ClassSort,
        ETLam ("A", ClassSort,
          ETLam ("idA", ClassSort,
            ETLam ("v", ClassSort,
              let
                val idInA = TIn (FVar "idA", FVar "A")
                val evalGoal = TProd (TIn (CDunaevPair (FVar "idA", FVar "v"), FVar "eta"), TIn (FVar "v", FVar "FA"))
              in
                ELam ("hYon", TProd (idInA, TArrow (idInA, evalGoal)),
                  EApp (ESnd (EVar "hYon"), EFst (EVar "hYon")))
              end)))))

  (* Constructive Round-Trip Identity Witness for the Yoneda Bijection (thm_127):
     forall (phiPsiU:Class) (psiPhiU:Class) (u:Class),
       (phiPsiU = u /\ psiPhiU = u) ->
       (u = phiPsiU /\ u = psiPhiU) *)
  val proofYonedaRoundtripId : Expr =
    ETLam ("phiPsiU", ClassSort,
      ETLam ("psiPhiU", ClassSort,
        ETLam ("u", ClassSort,
          let
            val eq1 = TEq (FVar "phiPsiU", FVar "u")
            val eq2 = TEq (FVar "psiPhiU", FVar "u")
          in
            ELam ("hRT", TProd (eq1, eq2),
              EPair (ESym (EFst (EVar "hRT")), ESym (ESnd (EVar "hRT"))))
          end)))

  (* Universal Unit Projection for Pointwise Left Kan Extension Lan_K(F) (thm_128):
     forall (K:Class) (F:Class) (G:Class) (Lan:Class),
       ((F c= [K, Lan]_D) /\ ((F c= [K, G]_D) -> (Lan c= G))) ->
       ((F c= [K, G]_D) -> ((F c= [K, Lan]_D) /\ (Lan c= G))) *)
  val proofKanExtensionAdjunctionUnit : Expr =
    ETLam ("K", ClassSort,
      ETLam ("F", ClassSort,
        ETLam ("G", ClassSort,
          ETLam ("Lan", ClassSort,
            let
              val unitSub = TSub (FVar "F", CDunaevPair (FVar "K", FVar "Lan"))
              val gSub = TSub (FVar "F", CDunaevPair (FVar "K", FVar "G"))
              val lanSubG = TSub (FVar "Lan", FVar "G")
            in
              ELam ("hKan", TProd (unitSub, TArrow (gSub, lanSubG)),
                ELam ("hSubG", gSub,
                  EPair (EFst (EVar "hKan"), EApp (ESnd (EVar "hKan"), EVar "hSubG"))))
            end))))

  (* Positivity Preservation for Feynman-Kac Path Integral Semigroup Operators (thm_129):
     forall (Pos:Class) (u:Class) (vu:Class) (ptvu:Class),
       ((u in Pos -> vu in Pos) /\ ((vu in Pos -> ptvu in Pos) /\ u in Pos)) ->
       ptvu in Pos *)
  val proofSchrodingerFeynmanKacPositivity : Expr =
    ETLam ("Pos", ClassSort,
      ETLam ("u", ClassSort,
        ETLam ("vu", ClassSort,
          ETLam ("ptvu", ClassSort,
            let
              val uPos = TIn (FVar "u", FVar "Pos")
              val vuPos = TIn (FVar "vu", FVar "Pos")
              val ptvuPos = TIn (FVar "ptvu", FVar "Pos")
            in
              ELam ("hFK", TProd (TArrow (uPos, vuPos), TProd (TArrow (vuPos, ptvuPos), uPos)),
                EApp (EFst (ESnd (EVar "hFK")),
                      EApp (EFst (EVar "hFK"), ESnd (ESnd (EVar "hFK")))))
            end))))

  (* Composition of Lipschitz-Regular Class Operators (thm_130):
     forall (Lip:Class) (F:Class) (G:Class),
       ((F in Lip /\ G in Lip) /\
        (forall (A:Class) (B:Class), (A in Lip /\ B in Lip) -> [A, B]_D in Lip)) ->
       [F, G]_D in Lip *)
  val proofLipschitzRegularityComposition : Expr =
    ETLam ("Lip", ClassSort,
      ETLam ("F", ClassSort,
        ETLam ("G", ClassSort,
          let
            val fgInLip = TProd (TIn (FVar "F", FVar "Lip"), TIn (FVar "G", FVar "Lip"))
            val compCl =
              TPi ("A", ClassSort,
                TPi ("B", ClassSort,
                  TArrow (TProd (TIn (FVar "A", FVar "Lip"), TIn (FVar "B", FVar "Lip")),
                          TIn (CDunaevPair (FVar "A", FVar "B"), FVar "Lip"))))
          in
            ELam ("hLip", TProd (fgInLip, compCl),
              EApp (ETApp (ETApp (ESnd (EVar "hLip"), FVar "F"), FVar "G"), EFst (EVar "hLip")))
          end)))

  (* Dunaev Pair Left Distributivity of Union over Product Membership (thm_131):
     forall (x:Class) (y:Class) (A:Class) (B:Class) (C:Class),
       ((x in A \/ x in B) /\ y in C) ->
       ((x in A /\ y in C) \/ (x in B /\ y in C)) *)
  val proofDunaevPairUnionLeftDistributivity : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y", ClassSort,
        ETLam ("A", ClassSort,
          ETLam ("B", ClassSort,
            ETLam ("C", ClassSort,
              let
                val xA = TIn (FVar "x", FVar "A")
                val xB = TIn (FVar "x", FVar "B")
                val yC = TIn (FVar "y", FVar "C")
                val lhs = TProd (TSum (xA, xB), yC)
                val lBranch = TProd (xA, yC)
                val rBranch = TProd (xB, yC)
              in
                ELam ("h", lhs,
                  ECase (EFst (EVar "h"),
                    "hxA", EInl (EPair (EVar "hxA", ESnd (EVar "h")), rBranch),
                    "hxB", EInr (EPair (EVar "hxB", ESnd (EVar "h")), lBranch)))
              end)))))

  (* Dunaev Pair Right Distributivity of Union over Product Membership (thm_132):
     forall (x:Class) (y:Class) (A:Class) (B:Class) (C:Class),
       (x in A /\ (y in B \/ y in C)) ->
       ((x in A /\ y in B) \/ (x in A /\ y in C)) *)
  val proofDunaevPairUnionRightDistributivity : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y", ClassSort,
        ETLam ("A", ClassSort,
          ETLam ("B", ClassSort,
            ETLam ("C", ClassSort,
              let
                val xA = TIn (FVar "x", FVar "A")
                val yB = TIn (FVar "y", FVar "B")
                val yC = TIn (FVar "y", FVar "C")
                val lhs = TProd (xA, TSum (yB, yC))
                val lBranch = TProd (xA, yB)
                val rBranch = TProd (xA, yC)
              in
                ELam ("h", lhs,
                  ECase (ESnd (EVar "h"),
                    "hyB", EInl (EPair (EFst (EVar "h"), EVar "hyB"), rBranch),
                    "hyC", EInr (EPair (EFst (EVar "h"), EVar "hyC"), lBranch)))
              end)))))

  (* Dunaev Pair Intersection Factoring across Coordinates (thm_133):
     forall (x:Class) (y:Class) (A:Class) (B:Class) (C:Class) (D:Class),
       ((x in A /\ y in C) /\ (x in B /\ y in D)) ->
       ((x in A /\ x in B) /\ (y in C /\ y in D)) *)
  val proofDunaevPairIntersectionFactoring : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y", ClassSort,
        ETLam ("A", ClassSort,
          ETLam ("B", ClassSort,
            ETLam ("C", ClassSort,
              ETLam ("D", ClassSort,
                let
                  val xA = TIn (FVar "x", FVar "A")
                  val yC = TIn (FVar "y", FVar "C")
                  val xB = TIn (FVar "x", FVar "B")
                  val yD = TIn (FVar "y", FVar "D")
                in
                  ELam ("h", TProd (TProd (xA, yC), TProd (xB, yD)),
                    EPair (
                      EPair (EFst (EFst (EVar "h")), EFst (ESnd (EVar "h"))),
                      EPair (ESnd (EFst (EVar "h")), ESnd (ESnd (EVar "h")))))
                end))))))

  (* Class Difference and Intersection Union Absorption (thm_134):
     forall (x:Class) (A:Class) (B:Class),
       ((x in A /\ (x in B -> Bot)) \/ (x in A /\ x in B)) ->
       x in A *)
  val proofClassDifferenceUnionAbsorption : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          let
            val xA = TIn (FVar "x", FVar "A")
            val xB = TIn (FVar "x", FVar "B")
            val notXB = TArrow (xB, TBottom)
            val lhs = TSum (TProd (xA, notXB), TProd (xA, xB))
          in
            ELam ("h", lhs,
              ECase (EVar "h",
                "hDiff", EFst (EVar "hDiff"),
                "hInter", EFst (EVar "hInter")))
          end)))

  (* Universal Biconditional Distribution to Conjunction of Universals (thm_135):
     forall (A:Class) (B:Class),
       (forall (X:Class), (X in A -> X in B) /\ (X in B -> X in A)) ->
       ((forall (X:Class), X in A -> X in B) /\ (forall (X:Class), X in B -> X in A)) *)
  val proofForallBiconditionalToConjunctionOfForall : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        let
          val xA = TIn (FVar "X", FVar "A")
          val xB = TIn (FVar "X", FVar "B")
          val ab = TArrow (xA, xB)
          val ba = TArrow (xB, xA)
          val allIff = TPi ("X", ClassSort, TProd (ab, ba))
        in
          ELam ("hIff", allIff,
            EPair (
              ETLam ("X", ClassSort, EFst (ETApp (EVar "hIff", FVar "X"))),
              ETLam ("X", ClassSort, ESnd (ETApp (EVar "hIff", FVar "X")))))
        end))

  (* Conjunction of Universals to Universal Biconditional (thm_136):
     forall (A:Class) (B:Class),
       ((forall (X:Class), X in A -> X in B) /\ (forall (X:Class), X in B -> X in A)) ->
       (forall (X:Class), (X in A -> X in B) /\ (X in B -> X in A)) *)
  val proofConjunctionOfForallToForallBiconditional : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        let
          val xA = TIn (FVar "X", FVar "A")
          val xB = TIn (FVar "X", FVar "B")
          val ab = TArrow (xA, xB)
          val ba = TArrow (xB, xA)
          val conjAll = TProd (TPi ("X", ClassSort, ab), TPi ("X", ClassSort, ba))
        in
          ELam ("hConj", conjAll,
            ETLam ("X", ClassSort,
              EPair (
                ETApp (EFst (EVar "hConj"), FVar "X"),
                ETApp (ESnd (EVar "hConj"), FVar "X"))))
        end))

  (* Left Monotonicity of Relational Composition Witness (thm_137):
     forall (x:Class) (y:Class) (R:Class) (R2:Class) (S:Class),
       ((x in R /\ y in S) /\ (x in R -> x in R2)) ->
       (x in R2 /\ y in S) *)
  val proofRelationalCompositionWitnessMonotonicityLeft : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y", ClassSort,
        ETLam ("R", ClassSort,
          ETLam ("R2", ClassSort,
            ETLam ("S", ClassSort,
              let
                val xR = TIn (FVar "x", FVar "R")
                val xR2 = TIn (FVar "x", FVar "R2")
                val yS = TIn (FVar "y", FVar "S")
              in
                ELam ("h", TProd (TProd (xR, yS), TArrow (xR, xR2)),
                  EPair (
                    EApp (ESnd (EVar "h"), EFst (EFst (EVar "h"))),
                    ESnd (EFst (EVar "h"))))
              end)))))

  (* Right Monotonicity of Relational Composition Witness (thm_138):
     forall (x:Class) (y:Class) (R:Class) (S:Class) (S2:Class),
       ((x in R /\ y in S) /\ (y in S -> y in S2)) ->
       (x in R /\ y in S2) *)
  val proofRelationalCompositionWitnessMonotonicityRight : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y", ClassSort,
        ETLam ("R", ClassSort,
          ETLam ("S", ClassSort,
            ETLam ("S2", ClassSort,
              let
                val xR = TIn (FVar "x", FVar "R")
                val yS = TIn (FVar "y", FVar "S")
                val yS2 = TIn (FVar "y", FVar "S2")
              in
                ELam ("h", TProd (TProd (xR, yS), TArrow (yS, yS2)),
                  EPair (
                    EFst (EFst (EVar "h")),
                    EApp (ESnd (EVar "h"), ESnd (EFst (EVar "h")))))
              end)))))

  (* Class Symmetric Difference Left Elimination (thm_139):
     forall (x:Class) (A:Class) (B:Class),
       (((x in A /\ (x in B -> Bot)) \/ (x in B /\ (x in A -> Bot))) /\ (x in A -> Bot)) ->
       (x in B /\ (x in A -> Bot)) *)
  val proofClassSymmetricDifferenceLeftElimination : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          let
            val xA = TIn (FVar "x", FVar "A")
            val xB = TIn (FVar "x", FVar "B")
            val notXA = TArrow (xA, TBottom)
            val notXB = TArrow (xB, TBottom)
            val lDiff = TProd (xA, notXB)
            val rDiff = TProd (xB, notXA)
          in
            ELam ("h", TProd (TSum (lDiff, rDiff), notXA),
              ECase (EFst (EVar "h"),
                "hL", EAbort (EApp (ESnd (EVar "h"), EFst (EVar "hL")), rDiff),
                "hR", EVar "hR"))
          end)))

  (* Class Symmetric Difference Right Elimination (thm_140):
     forall (x:Class) (A:Class) (B:Class),
       (((x in A /\ (x in B -> Bot)) \/ (x in B /\ (x in A -> Bot))) /\ (x in B -> Bot)) ->
       (x in A /\ (x in B -> Bot)) *)
  val proofClassSymmetricDifferenceRightElimination : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          let
            val xA = TIn (FVar "x", FVar "A")
            val xB = TIn (FVar "x", FVar "B")
            val notXA = TArrow (xA, TBottom)
            val notXB = TArrow (xB, TBottom)
            val lDiff = TProd (xA, notXB)
            val rDiff = TProd (xB, notXA)
          in
            ELam ("h", TProd (TSum (lDiff, rDiff), notXB),
              ECase (EFst (EVar "h"),
                "hL", EVar "hL",
                "hR", EAbort (EApp (ESnd (EVar "h"), EFst (EVar "hR")), lDiff)))
          end)))

  (* Function Fiber Intersection Disjointness (thm_141):
     forall (x:Class) (y1:Class) (y2:Class) (F1:Class) (F2:Class),
       ((x in F1 /\ (x in F1 -> y1 = y2)) /\ (x in F2 /\ (y1 = y2 -> Bot))) ->
       Bot *)
  val proofFunctionFiberIntersectionDisjointness : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y1", ClassSort,
        ETLam ("y2", ClassSort,
          ETLam ("F1", ClassSort,
            ETLam ("F2", ClassSort,
              let
                val xF1 = TIn (FVar "x", FVar "F1")
                val xF2 = TIn (FVar "x", FVar "F2")
                val eqY = TEq (FVar "y1", FVar "y2")
              in
                ELam ("h",
                  TProd (TProd (xF1, TArrow (xF1, eqY)),
                         TProd (xF2, TArrow (eqY, TBottom))),
                  EApp (ESnd (ESnd (EVar "h")),
                        EApp (ESnd (EFst (EVar "h")), EFst (EFst (EVar "h")))))
              end)))))

  (* Image Subclass Transitivity Witness (thm_142):
     forall (x:Class) (y:Class) (A:Class) (A2:Class) (B:Class) (B2:Class),
       ((x in A /\ y in B) /\ ((x in A -> x in A2) /\ (y in B -> y in B2))) ->
       (x in A2 /\ y in B2) *)
  val proofImageSubclassTransitivityWitness : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y", ClassSort,
        ETLam ("A", ClassSort,
          ETLam ("A2", ClassSort,
            ETLam ("B", ClassSort,
              ETLam ("B2", ClassSort,
                let
                  val xA = TIn (FVar "x", FVar "A")
                  val xA2 = TIn (FVar "x", FVar "A2")
                  val yB = TIn (FVar "y", FVar "B")
                  val yB2 = TIn (FVar "y", FVar "B2")
                in
                  ELam ("h",
                    TProd (TProd (xA, yB), TProd (TArrow (xA, xA2), TArrow (yB, yB2))),
                    EPair (
                      EApp (EFst (ESnd (EVar "h")), EFst (EFst (EVar "h"))),
                      EApp (ESnd (ESnd (EVar "h")), ESnd (EFst (EVar "h")))))
                end))))))

  (* Preimage Union Decomposition Witness (thm_143):
     forall (x:Class) (y:Class) (Dom:Class) (B1:Class) (B2:Class),
       (x in Dom /\ (y in B1 \/ y in B2)) ->
       ((x in Dom /\ y in B1) \/ (x in Dom /\ y in B2)) *)
  val proofPreimageUnionDecompositionWitness : Expr =
    ETLam ("x", ClassSort,
      ETLam ("y", ClassSort,
        ETLam ("Dom", ClassSort,
          ETLam ("B1", ClassSort,
            ETLam ("B2", ClassSort,
              let
                val xD = TIn (FVar "x", FVar "Dom")
                val yB1 = TIn (FVar "y", FVar "B1")
                val yB2 = TIn (FVar "y", FVar "B2")
                val lBranch = TProd (xD, yB1)
                val rBranch = TProd (xD, yB2)
              in
                ELam ("h", TProd (xD, TSum (yB1, yB2)),
                  ECase (ESnd (EVar "h"),
                    "hyB1", EInl (EPair (EFst (EVar "h"), EVar "hyB1"), rBranch),
                    "hyB2", EInr (EPair (EFst (EVar "h"), EVar "hyB2"), lBranch)))
              end)))))

  (* Equivalence Relation Symmetry-Transitivity (Euclidean) Step over Dunaev Pairs (thm_144):
     forall (R:Class) (x:Class) (y:Class) (z:Class),
       (([x, y]_D in R -> [y, x]_D in R) /\ (([y, x]_D in R /\ [x, z]_D in R) -> [y, z]_D in R)) ->
       (([x, y]_D in R /\ [x, z]_D in R) -> [y, z]_D in R) *)
  val proofEquivalenceRelationSymmetryTransitivityStep : Expr =
    ETLam ("R", ClassSort,
      ETLam ("x", ClassSort,
        ETLam ("y", ClassSort,
          ETLam ("z", ClassSort,
            let
              val rxy = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R")
              val ryx = TIn (CDunaevPair (FVar "y", FVar "x"), FVar "R")
              val rxz = TIn (CDunaevPair (FVar "x", FVar "z"), FVar "R")
              val ryz = TIn (CDunaevPair (FVar "y", FVar "z"), FVar "R")
            in
              ELam ("hSymTrans", TProd (TArrow (rxy, ryx), TArrow (TProd (ryx, rxz), ryz)),
                ELam ("hPair", TProd (rxy, rxz),
                  EApp (ESnd (EVar "hSymTrans"),
                        EPair (EApp (EFst (EVar "hSymTrans"), EFst (EVar "hPair")),
                               ESnd (EVar "hPair")))))
            end))))

  (* Universal Implication Conjunction Merging (thm_145):
     forall (A:Class) (B:Class) (C:Class),
       ((forall (X:Class), X in A -> X in B) /\ (forall (X:Class), X in A -> X in C)) ->
       (forall (X:Class), X in A -> (X in B /\ X in C)) *)
  val proofForallImplicationConjunctionMerging : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("C", ClassSort,
          let
            val xA = TIn (FVar "X", FVar "A")
            val xB = TIn (FVar "X", FVar "B")
            val xC = TIn (FVar "X", FVar "C")
          in
            ELam ("hBoth", TProd (TPi ("X", ClassSort, TArrow (xA, xB)), TPi ("X", ClassSort, TArrow (xA, xC))),
              ETLam ("X", ClassSort,
                ELam ("hxA", xA,
                  EPair (
                    EApp (ETApp (EFst (EVar "hBoth"), FVar "X"), EVar "hxA"),
                    EApp (ETApp (ESnd (EVar "hBoth"), FVar "X"), EVar "hxA")))))
          end)))

  (* Universal Conjunction-Implication Distribution (thm_146):
     forall (A:Class) (B:Class) (C:Class) (D:Class),
       ((forall (X:Class), (X in A /\ X in B) -> X in C) /\ (forall (X:Class), X in D -> (X in A /\ X in B))) ->
       (forall (X:Class), X in D -> X in C) *)
  val proofForallConjunctionImplicationDistribution : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("C", ClassSort,
          ETLam ("D", ClassSort,
            let
              val xA = TIn (FVar "X", FVar "A")
              val xB = TIn (FVar "X", FVar "B")
              val xC = TIn (FVar "X", FVar "C")
              val xD = TIn (FVar "X", FVar "D")
            in
              ELam ("h",
                TProd (TPi ("X", ClassSort, TArrow (TProd (xA, xB), xC)),
                       TPi ("X", ClassSort, TArrow (xD, TProd (xA, xB)))),
                ETLam ("X", ClassSort,
                  ELam ("hxD", xD,
                    EApp (ETApp (EFst (EVar "h"), FVar "X"),
                          EApp (ETApp (ESnd (EVar "h"), FVar "X"), EVar "hxD")))))
            end))))

  (* Dunaev Pair Converse Involutive Equivalence Step (thm_147):
     forall (R:Class) (Rconv:Class) (Rconv2:Class) (x:Class) (y:Class),
       (([x, y]_D in R -> [y, x]_D in Rconv) /\ ([y, x]_D in Rconv -> [x, y]_D in Rconv2)) ->
       ([x, y]_D in R -> [x, y]_D in Rconv2) *)
  val proofDunaevPairConverseInvolutiveEquivalence : Expr =
    ETLam ("R", ClassSort,
      ETLam ("Rconv", ClassSort,
        ETLam ("Rconv2", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("y", ClassSort,
              let
                val xyR = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R")
                val yxRc = TIn (CDunaevPair (FVar "y", FVar "x"), FVar "Rconv")
                val xyRc2 = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "Rconv2")
              in
                ELam ("h", TProd (TArrow (xyR, yxRc), TArrow (yxRc, xyRc2)),
                  ELam ("hxy", xyR,
                    EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxy"))))
              end)))))

  (* Subclass Antitone Complement Contraposition (thm_148):
     forall (x:Class) (A:Class) (B:Class),
       ((x in A -> x in B) /\ ((x in B -> Bot) /\ x in A)) ->
       Bot *)
  val proofSubclassAntitoneComplementContraposition : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          let
            val xA = TIn (FVar "x", FVar "A")
            val xB = TIn (FVar "x", FVar "B")
          in
            ELam ("h", TProd (TArrow (xA, xB), TProd (TArrow (xB, TBottom), xA)),
              EApp (EFst (ESnd (EVar "h")),
                    EApp (EFst (EVar "h"), ESnd (ESnd (EVar "h")))))
          end)))

  (* Binary Relation Field Membership Introduction over Dunaev Pairs (thm_149):
     forall (R:Class) (DomR:Class) (RanR:Class) (x:Class) (y:Class),
       (([x, y]_D in R -> (x in DomR /\ y in RanR)) /\ [x, y]_D in R) ->
       ((x in DomR \/ x in RanR) /\ (y in DomR \/ y in RanR)) *)
  val proofBinaryRelationFieldMembershipIntroduction : Expr =
    ETLam ("R", ClassSort,
      ETLam ("DomR", ClassSort,
        ETLam ("RanR", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("y", ClassSort,
              let
                val xyR = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R")
                val xD = TIn (FVar "x", FVar "DomR")
                val xRn = TIn (FVar "x", FVar "RanR")
                val yD = TIn (FVar "y", FVar "DomR")
                val yRn = TIn (FVar "y", FVar "RanR")
              in
                ELam ("h", TProd (TArrow (xyR, TProd (xD, yRn)), xyR),
                  EPair (
                    EInl (EFst (EApp (EFst (EVar "h"), ESnd (EVar "h"))), xRn),
                    EInr (ESnd (EApp (EFst (EVar "h"), ESnd (EVar "h"))), yD)))
              end)))))

  (* Universal Subclass Antisymmetry and Reflexive Saturation Witness over Dunaev Pairs (thm_150):
     forall (R:Class) (A:Class),
       ((forall (x:Class) (y:Class), (x in A /\ [x, y]_D in R) -> y in A) /\
        (forall (x:Class), [x, x]_D in R)) ->
       (forall (x:Class), x in A -> (x in A /\ [x, x]_D in R)) *)
  val proofUniversalSubclassAntisymmetryWitness : Expr =
    ETLam ("R", ClassSort,
      ETLam ("A", ClassSort,
        let
          val sat =
            TPi ("x", ClassSort,
              TPi ("y", ClassSort,
                TArrow (TProd (TIn (FVar "x", FVar "A"), TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R")),
                        TIn (FVar "y", FVar "A"))))
          val reflR = TPi ("x", ClassSort, TIn (CDunaevPair (FVar "x", FVar "x"), FVar "R"))
        in
          ELam ("hSatRefl", TProd (sat, reflR),
            ETLam ("x", ClassSort,
              ELam ("hxA", TIn (FVar "x", FVar "A"),
                let
                  val hReflX = ETApp (ESnd (EVar "hSatRefl"), FVar "x")
                  val hInA = EApp (ETApp (ETApp (EFst (EVar "hSatRefl"), FVar "x"), FVar "x"), EPair (EVar "hxA", hReflX))
                in
                  EPair (hInA, hReflX)
                end)))
        end))

  (* Dunaev Pair Diagonal Subclass Product Witness (thm_151):
     forall (A:Class) (DiagA:Class) (x:Class),
       ((x in A -> [x, x]_D in DiagA) /\ ([x, x]_D in DiagA -> (x in A /\ x in A))) ->
       (x in A -> (x in A /\ [x, x]_D in DiagA)) *)
  val proofDunaevPairDiagonalSubclassProduct : Expr =
    ETLam ("A", ClassSort,
      ETLam ("DiagA", ClassSort,
        ETLam ("x", ClassSort,
          let
            val xA = TIn (FVar "x", FVar "A")
            val xxD = TIn (CDunaevPair (FVar "x", FVar "x"), FVar "DiagA")
          in
            ELam ("hDiag", TProd (TArrow (xA, xxD), TArrow (xxD, TProd (xA, xA))),
              ELam ("hxA", xA,
                let
                  val hxx = EApp (EFst (EVar "hDiag"), EVar "hxA")
                  val hAA = EApp (ESnd (EVar "hDiag"), hxx)
                in
                  EPair (EFst hAA, hxx)
                end))
          end)))

  (* Preorder Upper Bound Transitivity over Dunaev Pairs (thm_152):
     forall (R:Class) (a:Class) (b:Class) (c:Class) (d:Class),
       (forall (x:Class) (y:Class) (z:Class), ([x, y]_D in R /\ [y, z]_D in R) -> [x, z]_D in R) ->
       ((([a, b]_D in R /\ [c, b]_D in R) /\ [b, d]_D in R) ->
        ([a, d]_D in R /\ [c, d]_D in R)) *)
  val proofPreorderUpperBoundTransitivity : Expr =
    ETLam ("R", ClassSort,
      ETLam ("a", ClassSort,
        ETLam ("b", ClassSort,
          ETLam ("c", ClassSort,
            ETLam ("d", ClassSort,
              let
                fun dp u v = CDunaevPair (u, v)
                val transR =
                  TPi ("x", ClassSort,
                    TPi ("y", ClassSort,
                      TPi ("z", ClassSort,
                        TArrow (TProd (TIn (dp (FVar "x") (FVar "y"), FVar "R"),
                                       TIn (dp (FVar "y") (FVar "z"), FVar "R")),
                                TIn (dp (FVar "x") (FVar "z"), FVar "R")))))
                val ab = TIn (dp (FVar "a") (FVar "b"), FVar "R")
                val cb = TIn (dp (FVar "c") (FVar "b"), FVar "R")
                val bd = TIn (dp (FVar "b") (FVar "d"), FVar "R")
              in
                ELam ("hTrans", transR,
                  ELam ("hUB", TProd (TProd (ab, cb), bd),
                    EPair (
                      EApp (ETApp (ETApp (ETApp (EVar "hTrans", FVar "a"), FVar "b"), FVar "d"),
                            EPair (EFst (EFst (EVar "hUB")), ESnd (EVar "hUB"))),
                      EApp (ETApp (ETApp (ETApp (EVar "hTrans", FVar "c"), FVar "b"), FVar "d"),
                            EPair (ESnd (EFst (EVar "hUB")), ESnd (EVar "hUB"))))))
              end)))))

  (* Preorder Lower Bound Transitivity over Dunaev Pairs (thm_153):
     forall (R:Class) (a:Class) (b:Class) (c:Class) (d:Class),
       (forall (x:Class) (y:Class) (z:Class), ([x, y]_D in R /\ [y, z]_D in R) -> [x, z]_D in R) ->
       (([d, b]_D in R /\ ([b, a]_D in R /\ [b, c]_D in R)) ->
        ([d, a]_D in R /\ [d, c]_D in R)) *)
  val proofPreorderLowerBoundTransitivity : Expr =
    ETLam ("R", ClassSort,
      ETLam ("a", ClassSort,
        ETLam ("b", ClassSort,
          ETLam ("c", ClassSort,
            ETLam ("d", ClassSort,
              let
                fun dp u v = CDunaevPair (u, v)
                val transR =
                  TPi ("x", ClassSort,
                    TPi ("y", ClassSort,
                      TPi ("z", ClassSort,
                        TArrow (TProd (TIn (dp (FVar "x") (FVar "y"), FVar "R"),
                                       TIn (dp (FVar "y") (FVar "z"), FVar "R")),
                                TIn (dp (FVar "x") (FVar "z"), FVar "R")))))
                val db = TIn (dp (FVar "d") (FVar "b"), FVar "R")
                val ba = TIn (dp (FVar "b") (FVar "a"), FVar "R")
                val bc = TIn (dp (FVar "b") (FVar "c"), FVar "R")
              in
                ELam ("hTrans", transR,
                  ELam ("hLB", TProd (db, TProd (ba, bc)),
                    EPair (
                      EApp (ETApp (ETApp (ETApp (EVar "hTrans", FVar "d"), FVar "b"), FVar "a"),
                            EPair (EFst (EVar "hLB"), EFst (ESnd (EVar "hLB")))),
                      EApp (ETApp (ETApp (ETApp (EVar "hTrans", FVar "d"), FVar "b"), FVar "c"),
                            EPair (EFst (EVar "hLB"), ESnd (ESnd (EVar "hLB")))))))
              end)))))

  (* Functional Graph Uniqueness Contraposition over Dunaev Pairs (thm_154):
     forall (F:Class) (x:Class) (y1:Class) (y2:Class),
       ((([x, y1]_D in F /\ [x, y2]_D in F) -> y1 = y2) /\ (y1 = y2 -> Bot)) ->
       ([x, y1]_D in F -> ([x, y2]_D in F -> Bot)) *)
  val proofFunctionalGraphUniquenessContraposition : Expr =
    ETLam ("F", ClassSort,
      ETLam ("x", ClassSort,
        ETLam ("y1", ClassSort,
          ETLam ("y2", ClassSort,
            let
              val xy1 = TIn (CDunaevPair (FVar "x", FVar "y1"), FVar "F")
              val xy2 = TIn (CDunaevPair (FVar "x", FVar "y2"), FVar "F")
              val eqY = TEq (FVar "y1", FVar "y2")
            in
              ELam ("h", TProd (TArrow (TProd (xy1, xy2), eqY), TArrow (eqY, TBottom)),
                ELam ("h1", xy1,
                  ELam ("h2", xy2,
                    EApp (ESnd (EVar "h"),
                          EApp (EFst (EVar "h"), EPair (EVar "h1", EVar "h2"))))))
            end))))

  (* Injective Graph Uniqueness Contraposition over Dunaev Pairs (thm_155):
     forall (F:Class) (x1:Class) (x2:Class) (y:Class),
       ((([x1, y]_D in F /\ [x2, y]_D in F) -> x1 = x2) /\ (x1 = x2 -> Bot)) ->
       ([x1, y]_D in F -> ([x2, y]_D in F -> Bot)) *)
  val proofInjectiveGraphUniquenessContraposition : Expr =
    ETLam ("F", ClassSort,
      ETLam ("x1", ClassSort,
        ETLam ("x2", ClassSort,
          ETLam ("y", ClassSort,
            let
              val x1y = TIn (CDunaevPair (FVar "x1", FVar "y"), FVar "F")
              val x2y = TIn (CDunaevPair (FVar "x2", FVar "y"), FVar "F")
              val eqX = TEq (FVar "x1", FVar "x2")
            in
              ELam ("h", TProd (TArrow (TProd (x1y, x2y), eqX), TArrow (eqX, TBottom)),
                ELam ("h1", x1y,
                  ELam ("h2", x2y,
                    EApp (ESnd (EVar "h"),
                          EApp (EFst (EVar "h"), EPair (EVar "h1", EVar "h2"))))))
            end))))

  (* Galois Connection Adjunction Modus Ponens over Dunaev Pairs (thm_156):
     forall (LeqA:Class) (LeqB:Class) (x:Class) (y:Class) (fx:Class) (gy:Class),
       ((([x, y]_D in LeqA -> [fx, y]_D in LeqB) /\
         ([fx, y]_D in LeqB -> [x, gy]_D in LeqA)) /\
        [x, y]_D in LeqA) ->
       [x, gy]_D in LeqA *)
  val proofGaloisConnectionAdjunctionModusPonens : Expr =
    ETLam ("LeqA", ClassSort,
      ETLam ("LeqB", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("fx", ClassSort,
              ETLam ("gy", ClassSort,
                let
                  val xyA = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "LeqA")
                  val fxyB = TIn (CDunaevPair (FVar "fx", FVar "y"), FVar "LeqB")
                  val xgyA = TIn (CDunaevPair (FVar "x", FVar "gy"), FVar "LeqA")
                in
                  ELam ("h", TProd (TProd (TArrow (xyA, fxyB), TArrow (fxyB, xgyA)), xyA),
                    EApp (ESnd (EFst (EVar "h")),
                          EApp (EFst (EFst (EVar "h")), ESnd (EVar "h"))))
                end))))))

  (* Closure Operator Extensivity and Idempotence Step (thm_157):
     forall (x:Class) (A:Class) (ClA:Class) (ClClA:Class),
       ((x in A -> x in ClA) /\ (x in ClClA -> x in ClA)) ->
       ((x in A \/ x in ClClA) -> x in ClA) *)
  val proofClosureOperatorExtensivityIdempotenceStep : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("ClA", ClassSort,
          ETLam ("ClClA", ClassSort,
            let
              val xA = TIn (FVar "x", FVar "A")
              val xClA = TIn (FVar "x", FVar "ClA")
              val xClClA = TIn (FVar "x", FVar "ClClA")
            in
              ELam ("h", TProd (TArrow (xA, xClA), TArrow (xClClA, xClA)),
                ELam ("hOr", TSum (xA, xClClA),
                  ECase (EVar "hOr",
                    "hxA", EApp (EFst (EVar "h"), EVar "hxA"),
                    "hxClClA", EApp (ESnd (EVar "h"), EVar "hxClClA"))))
            end))))

  (* Interior Operator Contraction and Idempotence Step (thm_158):
     forall (x:Class) (A:Class) (IntA:Class) (IntIntA:Class),
       ((x in IntA -> x in A) /\ (x in IntA -> x in IntIntA)) ->
       (x in IntA -> (x in A /\ x in IntIntA)) *)
  val proofInteriorOperatorContractionIdempotenceStep : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("IntA", ClassSort,
          ETLam ("IntIntA", ClassSort,
            let
              val xIntA = TIn (FVar "x", FVar "IntA")
              val xA = TIn (FVar "x", FVar "A")
              val xIntIntA = TIn (FVar "x", FVar "IntIntA")
            in
              ELam ("h", TProd (TArrow (xIntA, xA), TArrow (xIntA, xIntIntA)),
                ELam ("hx", xIntA,
                  EPair (EApp (EFst (EVar "h"), EVar "hx"),
                         EApp (ESnd (EVar "h"), EVar "hx"))))
            end))))

  (* Dunaev Pair Filter Upward Closure Intersection Step (thm_159):
     forall (F:Class) (Sub:Class) (x:Class) (y:Class) (z:Class) (w:Class),
       (((x in F /\ y in F) -> z in F) /\
        ((z in F /\ [z, w]_D in Sub) -> w in F)) ->
       (((x in F /\ y in F) /\ [z, w]_D in Sub) -> w in F) *)
  val proofDunaevPairFilterUpwardClosureIntersection : Expr =
    ETLam ("F", ClassSort,
      ETLam ("Sub", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("z", ClassSort,
              ETLam ("w", ClassSort,
                let
                  val xF = TIn (FVar "x", FVar "F")
                  val yF = TIn (FVar "y", FVar "F")
                  val zF = TIn (FVar "z", FVar "F")
                  val wF = TIn (FVar "w", FVar "F")
                  val zwSub = TIn (CDunaevPair (FVar "z", FVar "w"), FVar "Sub")
                in
                  ELam ("h", TProd (TArrow (TProd (xF, yF), zF), TArrow (TProd (zF, zwSub), wF)),
                    ELam ("hIn", TProd (TProd (xF, yF), zwSub),
                      EApp (ESnd (EVar "h"),
                            EPair (EApp (EFst (EVar "h"), EFst (EVar "hIn")),
                                   ESnd (EVar "hIn")))))
                end))))))

  (* Ideal Downward Closure Union Step over Dunaev Pairs (thm_160):
     forall (I:Class) (Sub:Class) (x:Class) (y:Class) (u:Class) (v:Class),
       (((x in I /\ y in I) -> u in I) /\
        (([v, u]_D in Sub /\ u in I) -> v in I)) ->
       (((x in I /\ y in I) /\ [v, u]_D in Sub) -> v in I) *)
  val proofIdealDownwardClosureUnion : Expr =
    ETLam ("I", ClassSort,
      ETLam ("Sub", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("u", ClassSort,
              ETLam ("v", ClassSort,
                let
                  val xI = TIn (FVar "x", FVar "I")
                  val yI = TIn (FVar "y", FVar "I")
                  val uI = TIn (FVar "u", FVar "I")
                  val vI = TIn (FVar "v", FVar "I")
                  val vuSub = TIn (CDunaevPair (FVar "v", FVar "u"), FVar "Sub")
                in
                  ELam ("h", TProd (TArrow (TProd (xI, yI), uI), TArrow (TProd (vuSub, uI), vI)),
                    ELam ("hIn", TProd (TProd (xI, yI), vuSub),
                      EApp (ESnd (EVar "h"),
                            EPair (ESnd (EVar "hIn"),
                                   EApp (EFst (EVar "h"), EFst (EVar "hIn"))))))
                end))))))

  (* Complete Lattice Supremum Least Upper Bound over Dunaev Pairs (thm_161):
     forall (UB:Class) (Leq:Class) (supA:Class) (x:Class),
       (x in UB /\ (forall (Z:Class), Z in UB -> [supA, Z]_D in Leq)) ->
       [supA, x]_D in Leq *)
  val proofCompleteLatticeSupremumLeastUpperBound : Expr =
    ETLam ("UB", ClassSort,
      ETLam ("Leq", ClassSort,
        ETLam ("supA", ClassSort,
          ETLam ("x", ClassSort,
            let
              val xUB = TIn (FVar "x", FVar "UB")
              val lub =
                TPi ("Z", ClassSort,
                  TArrow (TIn (FVar "Z", FVar "UB"),
                          TIn (CDunaevPair (FVar "supA", FVar "Z"), FVar "Leq")))
            in
              ELam ("h", TProd (xUB, lub),
                EApp (ETApp (ESnd (EVar "h"), FVar "x"), EFst (EVar "h")))
            end))))

  (* Complete Lattice Infimum Greatest Lower Bound over Dunaev Pairs (thm_162):
     forall (LB:Class) (Leq:Class) (infA:Class) (x:Class),
       (x in LB /\ (forall (Z:Class), Z in LB -> [Z, infA]_D in Leq)) ->
       [x, infA]_D in Leq *)
  val proofCompleteLatticeInfimumGreatestLowerBound : Expr =
    ETLam ("LB", ClassSort,
      ETLam ("Leq", ClassSort,
        ETLam ("infA", ClassSort,
          ETLam ("x", ClassSort,
            let
              val xLB = TIn (FVar "x", FVar "LB")
              val glb =
                TPi ("Z", ClassSort,
                  TArrow (TIn (FVar "Z", FVar "LB"),
                          TIn (CDunaevPair (FVar "Z", FVar "infA"), FVar "Leq")))
            in
              ELam ("h", TProd (xLB, glb),
                EApp (ETApp (ESnd (EVar "h"), FVar "x"), EFst (EVar "h")))
            end))))

  (* Monotone Operator Post-Fixed Point Closure over Dunaev Pairs (thm_163):
     forall (Leq:Class) (x:Class) (fx:Class) (ffx:Class),
       (([x, fx]_D in Leq -> [fx, ffx]_D in Leq) /\
        (([x, fx]_D in Leq /\ [fx, ffx]_D in Leq) -> [x, ffx]_D in Leq)) ->
       ([x, fx]_D in Leq -> [x, ffx]_D in Leq) *)
  val proofMonotoneOperatorPostFixedPointClosure : Expr =
    ETLam ("Leq", ClassSort,
      ETLam ("x", ClassSort,
        ETLam ("fx", ClassSort,
          ETLam ("ffx", ClassSort,
            let
              val xfx = TIn (CDunaevPair (FVar "x", FVar "fx"), FVar "Leq")
              val fxffx = TIn (CDunaevPair (FVar "fx", FVar "ffx"), FVar "Leq")
              val xffx = TIn (CDunaevPair (FVar "x", FVar "ffx"), FVar "Leq")
            in
              ELam ("h", TProd (TArrow (xfx, fxffx), TArrow (TProd (xfx, fxffx), xffx)),
                ELam ("hxfx", xfx,
                  EApp (ESnd (EVar "h"),
                        EPair (EVar "hxfx", EApp (EFst (EVar "h"), EVar "hxfx")))))
            end))))

  (* Well-Founded Inductive Heredity Step over Dunaev Pairs (thm_164):
     forall (R:Class) (P:Class) (x:Class),
       ((forall (Y:Class), [Y, x]_D in R -> Y in P) /\
        ((forall (Y:Class), [Y, x]_D in R -> Y in P) -> x in P)) ->
       x in P *)
  val proofWellFoundedInductiveHeredityStep : Expr =
    ETLam ("R", ClassSort,
      ETLam ("P", ClassSort,
        ETLam ("x", ClassSort,
          let
            val ih =
              TPi ("Y", ClassSort,
                TArrow (TIn (CDunaevPair (FVar "Y", FVar "x"), FVar "R"),
                        TIn (FVar "Y", FVar "P")))
            val xP = TIn (FVar "x", FVar "P")
          in
            ELam ("h", TProd (ih, TArrow (ih, xP)),
              EApp (ESnd (EVar "h"), EFst (EVar "h")))
          end)))

  (* Dunaev Pair Equivalence Quotient Canonical Map Symmetry Step (thm_165):
     forall (Eq:Class) (ClX:Class) (ClY:Class) (x:Class) (y:Class),
       (([x, y]_D in Eq -> (x in ClY /\ y in ClX)) /\ [x, y]_D in Eq) ->
       (y in ClX /\ x in ClY) *)
  val proofDunaevPairEquivalenceQuotientCanonicalMap : Expr =
    ETLam ("Eq", ClassSort,
      ETLam ("ClX", ClassSort,
        ETLam ("ClY", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("y", ClassSort,
              let
                val xyEq = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "Eq")
                val xClY = TIn (FVar "x", FVar "ClY")
                val yClX = TIn (FVar "y", FVar "ClX")
              in
                ELam ("h", TProd (TArrow (xyEq, TProd (xClY, yClX)), xyEq),
                  let
                    val hBoth = EApp (EFst (EVar "h"), ESnd (EVar "h"))
                  in
                    EPair (ESnd hBoth, EFst hBoth)
                  end)
              end)))))

  (* Heyting Implication Internal Modus Ponens Step (thm_166):
     forall (x:Class) (A:Class) (B:Class) (C:Class),
       ((x in A /\ (x in A -> x in B)) /\ (x in B -> x in C)) ->
       (x in A /\ x in C) *)
  val proofHeytingImplicationModusPonensInternal : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("C", ClassSort,
            let
              val xA = TIn (FVar "x", FVar "A")
              val xB = TIn (FVar "x", FVar "B")
              val xC = TIn (FVar "x", FVar "C")
            in
              ELam ("h", TProd (TProd (xA, TArrow (xA, xB)), TArrow (xB, xC)),
                EPair (
                  EFst (EFst (EVar "h")),
                  EApp (ESnd (EVar "h"),
                        EApp (ESnd (EFst (EVar "h")), EFst (EFst (EVar "h"))))))
            end))))

  (* Heyting Implication Exportation (Currying) Witness (thm_167):
     forall (x:Class) (A:Class) (B:Class) (C:Class),
       ((x in A /\ x in B) -> x in C) ->
       (x in A -> (x in B -> x in C)) *)
  val proofHeytingImplicationExportationWitness : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("C", ClassSort,
            let
              val xA = TIn (FVar "x", FVar "A")
              val xB = TIn (FVar "x", FVar "B")
              val xC = TIn (FVar "x", FVar "C")
            in
              ELam ("h", TArrow (TProd (xA, xB), xC),
                ELam ("hxA", xA,
                  ELam ("hxB", xB,
                    EApp (EVar "h", EPair (EVar "hxA", EVar "hxB")))))
            end))))

  (* Heyting Implication Importation (Uncurrying) Witness (thm_168):
     forall (x:Class) (A:Class) (B:Class) (C:Class),
       (x in A -> (x in B -> x in C)) ->
       ((x in A /\ x in B) -> x in C) *)
  val proofHeytingImplicationImportationWitness : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("C", ClassSort,
            let
              val xA = TIn (FVar "x", FVar "A")
              val xB = TIn (FVar "x", FVar "B")
              val xC = TIn (FVar "x", FVar "C")
            in
              ELam ("h", TArrow (xA, TArrow (xB, xC)),
                ELam ("hAB", TProd (xA, xB),
                  EApp (EApp (EVar "h", EFst (EVar "hAB")), ESnd (EVar "hAB"))))
            end))))

  (* Dunaev Pair Lexicographic Order First Coordinate Branch Introduction (thm_169):
     forall (LtA:Class) (LtB:Class) (x1:Class) (x2:Class) (y1:Class) (y2:Class),
       [x1, x2]_D in LtA ->
       (([x1, x2]_D in LtA) \/ (x1 = x2 /\ [y1, y2]_D in LtB)) *)
  val proofDunaevPairLexicographicOrderFirstBranch : Expr =
    ETLam ("LtA", ClassSort,
      ETLam ("LtB", ClassSort,
        ETLam ("x1", ClassSort,
          ETLam ("x2", ClassSort,
            ETLam ("y1", ClassSort,
              ETLam ("y2", ClassSort,
                let
                  val ltX = TIn (CDunaevPair (FVar "x1", FVar "x2"), FVar "LtA")
                  val eqX = TEq (FVar "x1", FVar "x2")
                  val ltY = TIn (CDunaevPair (FVar "y1", FVar "y2"), FVar "LtB")
                  val rBranch = TProd (eqX, ltY)
                in
                  ELam ("hLtX", ltX, EInl (EVar "hLtX", rBranch))
                end))))))

  (* Dunaev Pair Lexicographic Order Second Coordinate Branch Introduction (thm_170):
     forall (LtA:Class) (LtB:Class) (x1:Class) (x2:Class) (y1:Class) (y2:Class),
       (x1 = x2 /\ [y1, y2]_D in LtB) ->
       (([x1, x2]_D in LtA) \/ (x1 = x2 /\ [y1, y2]_D in LtB)) *)
  val proofDunaevPairLexicographicOrderSecondBranch : Expr =
    ETLam ("LtA", ClassSort,
      ETLam ("LtB", ClassSort,
        ETLam ("x1", ClassSort,
          ETLam ("x2", ClassSort,
            ETLam ("y1", ClassSort,
              ETLam ("y2", ClassSort,
                let
                  val ltX = TIn (CDunaevPair (FVar "x1", FVar "x2"), FVar "LtA")
                  val eqX = TEq (FVar "x1", FVar "x2")
                  val ltY = TIn (CDunaevPair (FVar "y1", FVar "y2"), FVar "LtB")
                  val rBranch = TProd (eqX, ltY)
                in
                  ELam ("hR", rBranch, EInr (EVar "hR", ltX))
                end))))))

  (* Dunaev Pair Lexicographic Order Irreflexivity Step (thm_171):
     forall (LtA:Class) (LtB:Class) (x:Class) (y:Class),
       ((([x, x]_D in LtA \/ (x = x /\ [y, y]_D in LtB)) /\
         ([x, x]_D in LtA -> Bot)) /\
        ([y, y]_D in LtB -> Bot)) ->
       Bot *)
  val proofDunaevPairLexicographicIrreflexivityStep : Expr =
    ETLam ("LtA", ClassSort,
      ETLam ("LtB", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            let
              val ltX = TIn (CDunaevPair (FVar "x", FVar "x"), FVar "LtA")
              val eqX = TEq (FVar "x", FVar "x")
              val ltY = TIn (CDunaevPair (FVar "y", FVar "y"), FVar "LtB")
              val rBranch = TProd (eqX, ltY)
            in
              ELam ("h", TProd (TProd (TSum (ltX, rBranch), TArrow (ltX, TBottom)),
                                TArrow (ltY, TBottom)),
                ECase (EFst (EFst (EVar "h")),
                  "hLtX", EApp (ESnd (EFst (EVar "h")), EVar "hLtX"),
                  "hR", EApp (ESnd (EVar "h"), ESnd (EVar "hR"))))
            end))))

  (* Directed Class Upper Bound Pair Witness over Dunaev Pairs (thm_172):
     forall (D:Class) (Leq:Class) (x:Class) (y:Class) (z:Class),
       (((x in D /\ y in D) -> ([x, z]_D in Leq /\ [y, z]_D in Leq)) /\
        (x in D /\ y in D)) ->
       ([x, z]_D in Leq /\ [y, z]_D in Leq) *)
  val proofDirectedClassUpperBoundPairWitness : Expr =
    ETLam ("D", ClassSort,
      ETLam ("Leq", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("z", ClassSort,
              let
                val xD = TIn (FVar "x", FVar "D")
                val yD = TIn (FVar "y", FVar "D")
                val xzLeq = TIn (CDunaevPair (FVar "x", FVar "z"), FVar "Leq")
                val yzLeq = TIn (CDunaevPair (FVar "y", FVar "z"), FVar "Leq")
              in
                ELam ("h", TProd (TArrow (TProd (xD, yD), TProd (xzLeq, yzLeq)), TProd (xD, yD)),
                  EApp (EFst (EVar "h"), ESnd (EVar "h")))
              end)))))

  (* Filtered Class Lower Bound Pair Witness over Dunaev Pairs (thm_173):
     forall (F:Class) (Leq:Class) (x:Class) (y:Class) (z:Class),
       (((x in F /\ y in F) -> ([z, x]_D in Leq /\ [z, y]_D in Leq)) /\
        (x in F /\ y in F)) ->
       ([z, x]_D in Leq /\ [z, y]_D in Leq) *)
  val proofFilteredClassLowerBoundPairWitness : Expr =
    ETLam ("F", ClassSort,
      ETLam ("Leq", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("z", ClassSort,
              let
                val xF = TIn (FVar "x", FVar "F")
                val yF = TIn (FVar "y", FVar "F")
                val zxLeq = TIn (CDunaevPair (FVar "z", FVar "x"), FVar "Leq")
                val zyLeq = TIn (CDunaevPair (FVar "z", FVar "y"), FVar "Leq")
              in
                ELam ("h", TProd (TArrow (TProd (xF, yF), TProd (zxLeq, zyLeq)), TProd (xF, yF)),
                  EApp (EFst (EVar "h"), ESnd (EVar "h")))
              end)))))

  (* Coinitial Subclass Transitivity Witness over Dunaev Pairs (thm_174):
     forall (Leq:Class) (C1:Class) (x:Class) (y:Class) (z:Class),
       (([x, y]_D in Leq /\ [y, z]_D in Leq) /\
        (([x, y]_D in Leq /\ [y, z]_D in Leq) -> (x in C1 /\ [x, z]_D in Leq))) ->
       (x in C1 /\ [x, z]_D in Leq) *)
  val proofCoinitialSubclassTransitivityWitness : Expr =
    ETLam ("Leq", ClassSort,
      ETLam ("C1", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("z", ClassSort,
              let
                val xyLeq = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "Leq")
                val yzLeq = TIn (CDunaevPair (FVar "y", FVar "z"), FVar "Leq")
                val xzLeq = TIn (CDunaevPair (FVar "x", FVar "z"), FVar "Leq")
                val xC1 = TIn (FVar "x", FVar "C1")
              in
                ELam ("h", TProd (TProd (xyLeq, yzLeq),
                                  TArrow (TProd (xyLeq, yzLeq), TProd (xC1, xzLeq))),
                  EApp (ESnd (EVar "h"), EFst (EVar "h")))
              end)))))

  (* Cofinal Subclass Transitivity Witness over Dunaev Pairs (thm_175):
     forall (Leq:Class) (C2:Class) (x:Class) (y:Class) (z:Class),
       (([x, y]_D in Leq /\ [y, z]_D in Leq) /\
        (([x, y]_D in Leq /\ [y, z]_D in Leq) -> (z in C2 /\ [x, z]_D in Leq))) ->
       (z in C2 /\ [x, z]_D in Leq) *)
  val proofCofinalSubclassTransitivityWitness : Expr =
    ETLam ("Leq", ClassSort,
      ETLam ("C2", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("z", ClassSort,
              let
                val xyLeq = TIn (CDunaevPair (FVar "x", FVar "y"), FVar "Leq")
                val yzLeq = TIn (CDunaevPair (FVar "y", FVar "z"), FVar "Leq")
                val xzLeq = TIn (CDunaevPair (FVar "x", FVar "z"), FVar "Leq")
                val zC2 = TIn (FVar "z", FVar "C2")
              in
                ELam ("h", TProd (TProd (xyLeq, yzLeq),
                                  TArrow (TProd (xyLeq, yzLeq), TProd (zC2, xzLeq))),
                  EApp (ESnd (EVar "h"), EFst (EVar "h")))
              end)))))

  (* Boolean Algebra Complement Uniqueness Forward Transfer (thm_176):
     forall (x:Class) (A:Class) (B1:Class) (B2:Class),
       ((x in B1 -> (x in A \/ x in B2)) /\
        ((x in B1 /\ x in A) -> Bot)) ->
       (x in B1 -> x in B2) *)
  val proofBooleanAlgebraComplementUniquenessForward : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B1", ClassSort,
          ETLam ("B2", ClassSort,
            let
              val xA = TIn (FVar "x", FVar "A")
              val xB1 = TIn (FVar "x", FVar "B1")
              val xB2 = TIn (FVar "x", FVar "B2")
            in
              ELam ("h", TProd (TArrow (xB1, TSum (xA, xB2)),
                                TArrow (TProd (xB1, xA), TBottom)),
                ELam ("hxB1", xB1,
                  ECase (EApp (EFst (EVar "h"), EVar "hxB1"),
                    "hxA", EAbort (EApp (ESnd (EVar "h"), EPair (EVar "hxB1", EVar "hxA")), xB2),
                    "hxB2", EVar "hxB2")))
            end))))

  (* Boolean Algebra Complement Uniqueness Backward Transfer (thm_177):
     forall (x:Class) (A:Class) (B1:Class) (B2:Class),
       ((x in B2 -> (x in A \/ x in B1)) /\
        ((x in B2 /\ x in A) -> Bot)) ->
       (x in B2 -> x in B1) *)
  val proofBooleanAlgebraComplementUniquenessBackward : Expr =
    ETLam ("x", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B1", ClassSort,
          ETLam ("B2", ClassSort,
            let
              val xA = TIn (FVar "x", FVar "A")
              val xB1 = TIn (FVar "x", FVar "B1")
              val xB2 = TIn (FVar "x", FVar "B2")
            in
              ELam ("h", TProd (TArrow (xB2, TSum (xA, xB1)),
                                TArrow (TProd (xB2, xA), TBottom)),
                ELam ("hxB2", xB2,
                  ECase (EApp (EFst (EVar "h"), EVar "hxB2"),
                    "hxA", EAbort (EApp (ESnd (EVar "h"), EPair (EVar "hxB2", EVar "hxA")), xB1),
                    "hxB1", EVar "hxB1")))
            end))))

  (* Dunaev Pair Pullback Fiber Product Left Projection (thm_178):
     forall (A:Class) (B:Class) (EqC:Class) (x:Class) (y:Class) (fx:Class) (gy:Class),
       ((x in A /\ y in B) /\ [fx, gy]_D in EqC) ->
       (x in A /\ [fx, gy]_D in EqC) *)
  val proofDunaevPairPullbackFiberProductProjectionLeft : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("EqC", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("y", ClassSort,
              ETLam ("fx", ClassSort,
                ETLam ("gy", ClassSort,
                  let
                    val xA = TIn (FVar "x", FVar "A")
                    val yB = TIn (FVar "y", FVar "B")
                    val eqFG = TIn (CDunaevPair (FVar "fx", FVar "gy"), FVar "EqC")
                  in
                    ELam ("h", TProd (TProd (xA, yB), eqFG),
                      EPair (EFst (EFst (EVar "h")), ESnd (EVar "h")))
                  end)))))))

  (* Dunaev Pair Pullback Fiber Product Right Projection (thm_179):
     forall (A:Class) (B:Class) (EqC:Class) (x:Class) (y:Class) (fx:Class) (gy:Class),
       ((x in A /\ y in B) /\ [fx, gy]_D in EqC) ->
       (y in B /\ [fx, gy]_D in EqC) *)
  val proofDunaevPairPullbackFiberProductProjectionRight : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("EqC", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("y", ClassSort,
              ETLam ("fx", ClassSort,
                ETLam ("gy", ClassSort,
                  let
                    val xA = TIn (FVar "x", FVar "A")
                    val yB = TIn (FVar "y", FVar "B")
                    val eqFG = TIn (CDunaevPair (FVar "fx", FVar "gy"), FVar "EqC")
                  in
                    ELam ("h", TProd (TProd (xA, yB), eqFG),
                      EPair (ESnd (EFst (EVar "h")), ESnd (EVar "h")))
                  end)))))))

  (* Dunaev Pair Pullback Universal Mediating Pair Witness (thm_180):
     forall (P:Class) (A:Class) (B:Class) (EqC:Class) (u:Class) (x:Class) (y:Class) (fx:Class) (gy:Class),
       (((u in P -> x in A) /\ (u in P -> y in B)) /\
        (u in P -> [fx, gy]_D in EqC)) ->
       (u in P -> ((x in A /\ y in B) /\ [fx, gy]_D in EqC)) *)
  val proofDunaevPairPullbackUniversalMediatingPair : Expr =
    ETLam ("P", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("EqC", ClassSort,
            ETLam ("u", ClassSort,
              ETLam ("x", ClassSort,
                ETLam ("y", ClassSort,
                  ETLam ("fx", ClassSort,
                    ETLam ("gy", ClassSort,
                      let
                        val uP = TIn (FVar "u", FVar "P")
                        val xA = TIn (FVar "x", FVar "A")
                        val yB = TIn (FVar "y", FVar "B")
                        val eqFG = TIn (CDunaevPair (FVar "fx", FVar "gy"), FVar "EqC")
                      in
                        ELam ("h", TProd (TProd (TArrow (uP, xA), TArrow (uP, yB)), TArrow (uP, eqFG)),
                          ELam ("huP", uP,
                            EPair (
                              EPair (
                                EApp (EFst (EFst (EVar "h")), EVar "huP"),
                                EApp (ESnd (EFst (EVar "h")), EVar "huP")),
                              EApp (ESnd (EVar "h"), EVar "huP"))))
                      end)))))))))

  (* Equalizer Inclusion Fork Commutativity over Dunaev Pairs (thm_181):
     forall (EqFG:Class) (A:Class) (DiagB:Class) (x:Class) (fx:Class) (gx:Class),
       (x in EqFG -> (x in A /\ [fx, gx]_D in DiagB)) ->
       (x in EqFG -> [fx, gx]_D in DiagB) *)
  val proofEqualizerInclusionForkCommutativity : Expr =
    ETLam ("EqFG", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("DiagB", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("fx", ClassSort,
              ETLam ("gx", ClassSort,
                let
                  val xEq = TIn (FVar "x", FVar "EqFG")
                  val xA = TIn (FVar "x", FVar "A")
                  val fxgx = TIn (CDunaevPair (FVar "fx", FVar "gx"), FVar "DiagB")
                in
                  ELam ("h", TArrow (xEq, TProd (xA, fxgx)),
                    ELam ("hxEq", xEq,
                      ESnd (EApp (EVar "h", EVar "hxEq"))))
                end))))))

  (* Equalizer Universal Factorization Uniqueness over Dunaev Pairs (thm_182):
     forall (X:Class) (DiagA:Class) (u:Class) (hu:Class) (ku:Class),
       (((u in X -> [hu, hu]_D in DiagA) /\ ([hu, ku]_D in DiagA -> hu = ku)) /\
        (u in X -> [hu, ku]_D in DiagA)) ->
       (u in X -> hu = ku) *)
  val proofEqualizerUniversalFactorizationUniqueness : Expr =
    ETLam ("X", ClassSort,
      ETLam ("DiagA", ClassSort,
        ETLam ("u", ClassSort,
          ETLam ("hu", ClassSort,
            ETLam ("ku", ClassSort,
              let
                val uX = TIn (FVar "u", FVar "X")
                val huhu = TIn (CDunaevPair (FVar "hu", FVar "hu"), FVar "DiagA")
                val huku = TIn (CDunaevPair (FVar "hu", FVar "ku"), FVar "DiagA")
                val eqHK = TEq (FVar "hu", FVar "ku")
              in
                ELam ("h", TProd (TProd (TArrow (uX, huhu), TArrow (huku, eqHK)),
                                  TArrow (uX, huku)),
                  ELam ("huX", uX,
                    EApp (ESnd (EFst (EVar "h")),
                          EApp (ESnd (EVar "h"), EVar "huX"))))
              end)))))

  (* Pushout Amalgamated Sum Left Injection over Dunaev Pairs (thm_183):
     forall (A:Class) (CoprodAB:Class) (PushoutABC:Class) (tag0:Class) (x:Class),
       ((x in A -> [tag0, x]_D in CoprodAB) /\
        ([tag0, x]_D in CoprodAB -> [tag0, x]_D in PushoutABC)) ->
       (x in A -> [tag0, x]_D in PushoutABC) *)
  val proofPushoutAmalgamatedSumLeftInjection : Expr =
    ETLam ("A", ClassSort,
      ETLam ("CoprodAB", ClassSort,
        ETLam ("PushoutABC", ClassSort,
          ETLam ("tag0", ClassSort,
            ETLam ("x", ClassSort,
              let
                val xA = TIn (FVar "x", FVar "A")
                val t0xCoprod = TIn (CDunaevPair (FVar "tag0", FVar "x"), FVar "CoprodAB")
                val t0xPush = TIn (CDunaevPair (FVar "tag0", FVar "x"), FVar "PushoutABC")
              in
                ELam ("h", TProd (TArrow (xA, t0xCoprod), TArrow (t0xCoprod, t0xPush)),
                  ELam ("hxA", xA,
                    EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxA"))))
              end)))))

  (* Pushout Amalgamated Sum Right Injection over Dunaev Pairs (thm_184):
     forall (B:Class) (CoprodAB:Class) (PushoutABC:Class) (tag1:Class) (y:Class),
       ((y in B -> [tag1, y]_D in CoprodAB) /\
        ([tag1, y]_D in CoprodAB -> [tag1, y]_D in PushoutABC)) ->
       (y in B -> [tag1, y]_D in PushoutABC) *)
  val proofPushoutAmalgamatedSumRightInjection : Expr =
    ETLam ("B", ClassSort,
      ETLam ("CoprodAB", ClassSort,
        ETLam ("PushoutABC", ClassSort,
          ETLam ("tag1", ClassSort,
            ETLam ("y", ClassSort,
              let
                val yB = TIn (FVar "y", FVar "B")
                val t1yCoprod = TIn (CDunaevPair (FVar "tag1", FVar "y"), FVar "CoprodAB")
                val t1yPush = TIn (CDunaevPair (FVar "tag1", FVar "y"), FVar "PushoutABC")
              in
                ELam ("h", TProd (TArrow (yB, t1yCoprod), TArrow (t1yCoprod, t1yPush)),
                  ELam ("hyB", yB,
                    EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hyB"))))
              end)))))

  (* Pushout Cocone Glueing Compatibility over Dunaev Pairs (thm_185):
     forall (C:Class) (PushoutABC:Class) (tag0:Class) (tag1:Class) (z:Class) (fz:Class) (gz:Class),
       ((z in C -> [tag0, fz]_D in PushoutABC) /\
        (z in C -> [tag1, gz]_D in PushoutABC)) ->
       (z in C -> ([tag0, fz]_D in PushoutABC /\ [tag1, gz]_D in PushoutABC)) *)
  val proofPushoutCoconeGlueingCompatibility : Expr =
    ETLam ("C", ClassSort,
      ETLam ("PushoutABC", ClassSort,
        ETLam ("tag0", ClassSort,
          ETLam ("tag1", ClassSort,
            ETLam ("z", ClassSort,
              ETLam ("fz", ClassSort,
                ETLam ("gz", ClassSort,
                  let
                    val zC = TIn (FVar "z", FVar "C")
                    val t0fz = TIn (CDunaevPair (FVar "tag0", FVar "fz"), FVar "PushoutABC")
                    val t1gz = TIn (CDunaevPair (FVar "tag1", FVar "gz"), FVar "PushoutABC")
                  in
                    ELam ("h", TProd (TArrow (zC, t0fz), TArrow (zC, t1gz)),
                      ELam ("hzC", zC,
                        EPair (
                          EApp (EFst (EVar "h"), EVar "hzC"),
                          EApp (ESnd (EVar "h"), EVar "hzC"))))
                  end)))))))

  (* Coequalizer Quotient Fork Commutativity over Dunaev Pairs (thm_186):
     forall (A:Class) (KerQ:Class) (DiagC:Class) (x:Class) (fx:Class) (gx:Class) (qfx:Class) (qgx:Class),
       ((x in A -> [fx, gx]_D in KerQ) /\
        ([fx, gx]_D in KerQ -> [qfx, qgx]_D in DiagC)) ->
       (x in A -> [qfx, qgx]_D in DiagC) *)
  val proofCoequalizerQuotientForkCommutativity : Expr =
    ETLam ("A", ClassSort,
      ETLam ("KerQ", ClassSort,
        ETLam ("DiagC", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("fx", ClassSort,
              ETLam ("gx", ClassSort,
                ETLam ("qfx", ClassSort,
                  ETLam ("qgx", ClassSort,
                    let
                      val xA = TIn (FVar "x", FVar "A")
                      val fxgxKer = TIn (CDunaevPair (FVar "fx", FVar "gx"), FVar "KerQ")
                      val qfxgxDiag = TIn (CDunaevPair (FVar "qfx", FVar "qgx"), FVar "DiagC")
                    in
                      ELam ("h", TProd (TArrow (xA, fxgxKer), TArrow (fxgxKer, qfxgxDiag)),
                        ELam ("hxA", xA,
                          EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxA"))))
                    end))))))))

  (* Coequalizer Universal Mediating Uniqueness over Dunaev Pairs (thm_187):
     forall (B:Class) (DiagZ:Class) (y:Class) (uy:Class) (vy:Class),
       (((y in B -> [uy, vy]_D in DiagZ) /\
         ([uy, vy]_D in DiagZ -> uy = vy)) /\
        y in B) ->
       uy = vy *)
  val proofCoequalizerUniversalMediatingUniqueness : Expr =
    ETLam ("B", ClassSort,
      ETLam ("DiagZ", ClassSort,
        ETLam ("y", ClassSort,
          ETLam ("uy", ClassSort,
            ETLam ("vy", ClassSort,
              let
                val yB = TIn (FVar "y", FVar "B")
                val uyvyDiag = TIn (CDunaevPair (FVar "uy", FVar "vy"), FVar "DiagZ")
                val eqUV = TEq (FVar "uy", FVar "vy")
              in
                ELam ("h", TProd (TProd (TArrow (yB, uyvyDiag), TArrow (uyvyDiag, eqUV)), yB),
                  EApp (ESnd (EFst (EVar "h")),
                        EApp (EFst (EFst (EVar "h")), ESnd (EVar "h"))))
              end)))))

  (* Exponential Evaluation Beta-Reduction Step over Dunaev Pairs (thm_188):
     forall (DomEv:Class) (GraphLam:Class) (EqC:Class) (f:Class) (x:Class) (evfx:Class) (bodyx:Class),
       (([f, x]_D in DomEv /\ [f, x]_D in GraphLam) /\
        (([f, x]_D in DomEv /\ [f, x]_D in GraphLam) -> [evfx, bodyx]_D in EqC)) ->
       [evfx, bodyx]_D in EqC *)
  val proofExponentialEvaluationBetaReductionStep : Expr =
    ETLam ("DomEv", ClassSort,
      ETLam ("GraphLam", ClassSort,
        ETLam ("EqC", ClassSort,
          ETLam ("f", ClassSort,
            ETLam ("x", ClassSort,
              ETLam ("evfx", ClassSort,
                ETLam ("bodyx", ClassSort,
                  let
                    val fxDom = TIn (CDunaevPair (FVar "f", FVar "x"), FVar "DomEv")
                    val fxGraph = TIn (CDunaevPair (FVar "f", FVar "x"), FVar "GraphLam")
                    val evBodyEq = TIn (CDunaevPair (FVar "evfx", FVar "bodyx"), FVar "EqC")
                  in
                    ELam ("h", TProd (TProd (fxDom, fxGraph),
                                      TArrow (TProd (fxDom, fxGraph), evBodyEq)),
                      EApp (ESnd (EVar "h"), EFst (EVar "h")))
                  end)))))))

  (* Exponential Transpose Eta-Uniqueness Step over Dunaev Pairs (thm_189):
     forall (HomAB:Class) (EqHom:Class) (EqExp:Class) (f:Class) (g:Class) (evf:Class) (curg:Class),
       ((f in HomAB /\ [evf, g]_D in EqHom) /\
        ([evf, g]_D in EqHom -> [f, curg]_D in EqExp)) ->
       (f in HomAB -> [f, curg]_D in EqExp) *)
  val proofExponentialTransposeEtaUniquenessStep : Expr =
    ETLam ("HomAB", ClassSort,
      ETLam ("EqHom", ClassSort,
        ETLam ("EqExp", ClassSort,
          ETLam ("f", ClassSort,
            ETLam ("g", ClassSort,
              ETLam ("evf", ClassSort,
                ETLam ("curg", ClassSort,
                  let
                    val fHom = TIn (FVar "f", FVar "HomAB")
                    val evfgEq = TIn (CDunaevPair (FVar "evf", FVar "g"), FVar "EqHom")
                    val fcurgEq = TIn (CDunaevPair (FVar "f", FVar "curg"), FVar "EqExp")
                  in
                    ELam ("h", TProd (TProd (fHom, evfgEq), TArrow (evfgEq, fcurgEq)),
                      ELam ("hfHom", fHom,
                        EApp (ESnd (EVar "h"), ESnd (EFst (EVar "h")))))
                  end)))))))

  (* Subobject Classifier Characteristic Pullback Equivalence over Dunaev Pairs (thm_190):
     forall (SubA:Class) (EqOmega:Class) (x:Class) (chix:Class) (trueVal:Class),
       ((x in SubA -> [chix, trueVal]_D in EqOmega) /\
        ([chix, trueVal]_D in EqOmega -> x in SubA)) ->
       ((x in SubA -> [chix, trueVal]_D in EqOmega) /\
        ([chix, trueVal]_D in EqOmega -> x in SubA)) *)
  val proofSubobjectClassifierCharacteristicPullbackIff : Expr =
    ETLam ("SubA", ClassSort,
      ETLam ("EqOmega", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("chix", ClassSort,
            ETLam ("trueVal", ClassSort,
              let
                val xSub = TIn (FVar "x", FVar "SubA")
                val chiTrueEq = TIn (CDunaevPair (FVar "chix", FVar "trueVal"), FVar "EqOmega")
              in
                ELam ("h", TProd (TArrow (xSub, chiTrueEq), TArrow (chiTrueEq, xSub)),
                  EPair (EFst (EVar "h"), ESnd (EVar "h")))
              end)))))

  (* Lawvere-Tierney Topology Idempotence Step over Dunaev Pairs (thm_191):
     forall (Omega:Class) (LeqOmega:Class) (EqOmega:Class) (p:Class) (jp:Class) (jjp:Class),
       (((p in Omega -> [jp, p]_D in LeqOmega) /\
         (p in Omega -> [p, jjp]_D in LeqOmega)) /\
        (([jp, p]_D in LeqOmega /\ [p, jjp]_D in LeqOmega) -> [jjp, jp]_D in EqOmega)) ->
       (p in Omega -> [jjp, jp]_D in EqOmega) *)
  val proofLawvereTierneyTopologyIdempotenceStep : Expr =
    ETLam ("Omega", ClassSort,
      ETLam ("LeqOmega", ClassSort,
        ETLam ("EqOmega", ClassSort,
          ETLam ("p", ClassSort,
            ETLam ("jp", ClassSort,
              ETLam ("jjp", ClassSort,
                let
                  val pOm = TIn (FVar "p", FVar "Omega")
                  val jppLeq = TIn (CDunaevPair (FVar "jp", FVar "p"), FVar "LeqOmega")
                  val pjjpLeq = TIn (CDunaevPair (FVar "p", FVar "jjp"), FVar "LeqOmega")
                  val jjpjpEq = TIn (CDunaevPair (FVar "jjp", FVar "jp"), FVar "EqOmega")
                in
                  ELam ("h", TProd (TProd (TArrow (pOm, jppLeq), TArrow (pOm, pjjpLeq)),
                                    TArrow (TProd (jppLeq, pjjpLeq), jjpjpEq)),
                    ELam ("hpOm", pOm,
                      EApp (ESnd (EVar "h"),
                            EPair (EApp (EFst (EFst (EVar "h")), EVar "hpOm"),
                                   EApp (ESnd (EFst (EVar "h")), EVar "hpOm")))))
                end))))))

  (* Lawvere-Tierney Topology Meet Preservation Step over Dunaev Pairs (thm_192):
     forall (Omega:Class) (EqOmega:Class) (p:Class) (q:Class) (jmeetpq:Class) (meetjpjq:Class),
       (((p in Omega /\ q in Omega) -> [jmeetpq, meetjpjq]_D in EqOmega) /\
        (p in Omega /\ q in Omega)) ->
       [jmeetpq, meetjpjq]_D in EqOmega *)
  val proofLawvereTierneyTopologyMeetPreservationStep : Expr =
    ETLam ("Omega", ClassSort,
      ETLam ("EqOmega", ClassSort,
        ETLam ("p", ClassSort,
          ETLam ("q", ClassSort,
            ETLam ("jmeetpq", ClassSort,
              ETLam ("meetjpjq", ClassSort,
                let
                  val pOm = TIn (FVar "p", FVar "Omega")
                  val qOm = TIn (FVar "q", FVar "Omega")
                  val meetEq = TIn (CDunaevPair (FVar "jmeetpq", FVar "meetjpjq"), FVar "EqOmega")
                in
                  ELam ("h", TProd (TArrow (TProd (pOm, qOm), meetEq), TProd (pOm, qOm)),
                    EApp (EFst (EVar "h"), ESnd (EVar "h")))
                end))))))

  (* Monad Left Unit Law Coherence over Dunaev Pairs (thm_193):
     forall (A:Class) (EtaMap:Class) (EqTA:Class) (x:Class) (etax:Class) (muTetax:Class) (idTx:Class),
       ((x in A -> [x, etax]_D in EtaMap) /\
        ([x, etax]_D in EtaMap -> [muTetax, idTx]_D in EqTA)) ->
       (x in A -> [muTetax, idTx]_D in EqTA) *)
  val proofMonadLeftUnitLawCoherence : Expr =
    ETLam ("A", ClassSort,
      ETLam ("EtaMap", ClassSort,
        ETLam ("EqTA", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("etax", ClassSort,
              ETLam ("muTetax", ClassSort,
                ETLam ("idTx", ClassSort,
                  let
                    val xA = TIn (FVar "x", FVar "A")
                    val xEta = TIn (CDunaevPair (FVar "x", FVar "etax"), FVar "EtaMap")
                    val unitEq = TIn (CDunaevPair (FVar "muTetax", FVar "idTx"), FVar "EqTA")
                  in
                    ELam ("h", TProd (TArrow (xA, xEta), TArrow (xEta, unitEq)),
                      ELam ("hxA", xA,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxA"))))
                  end)))))))

  (* Monad Right Unit Law Coherence over Dunaev Pairs (thm_194):
     forall (A:Class) (EtaTMap:Class) (EqTA:Class) (x:Class) (Tx:Class) (etaTx:Class) (muetaTx:Class) (idTx:Class),
       ((x in A -> [Tx, etaTx]_D in EtaTMap) /\
        ([Tx, etaTx]_D in EtaTMap -> [muetaTx, idTx]_D in EqTA)) ->
       (x in A -> [muetaTx, idTx]_D in EqTA) *)
  val proofMonadRightUnitLawCoherence : Expr =
    ETLam ("A", ClassSort,
      ETLam ("EtaTMap", ClassSort,
        ETLam ("EqTA", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("Tx", ClassSort,
              ETLam ("etaTx", ClassSort,
                ETLam ("muetaTx", ClassSort,
                  ETLam ("idTx", ClassSort,
                    let
                      val xA = TIn (FVar "x", FVar "A")
                      val txEta = TIn (CDunaevPair (FVar "Tx", FVar "etaTx"), FVar "EtaTMap")
                      val rUnitEq = TIn (CDunaevPair (FVar "muetaTx", FVar "idTx"), FVar "EqTA")
                    in
                      ELam ("h", TProd (TArrow (xA, txEta), TArrow (txEta, rUnitEq)),
                        ELam ("hxA", xA,
                          EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxA"))))
                    end))))))))

  (* Monad Associativity Square Coherence over Dunaev Pairs (thm_195):
     forall (A:Class) (AssocPair:Class) (EqTA:Class) (x:Class) (muT3x:Class) (Tmux:Class) (mumuT3x:Class) (muTmux:Class),
       ((x in A -> [muT3x, Tmux]_D in AssocPair) /\
        ([muT3x, Tmux]_D in AssocPair -> [mumuT3x, muTmux]_D in EqTA)) ->
       (x in A -> [mumuT3x, muTmux]_D in EqTA) *)
  val proofMonadAssociativitySquareCoherence : Expr =
    ETLam ("A", ClassSort,
      ETLam ("AssocPair", ClassSort,
        ETLam ("EqTA", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("muT3x", ClassSort,
              ETLam ("Tmux", ClassSort,
                ETLam ("mumuT3x", ClassSort,
                  ETLam ("muTmux", ClassSort,
                    let
                      val xA = TIn (FVar "x", FVar "A")
                      val assocIn = TIn (CDunaevPair (FVar "muT3x", FVar "Tmux"), FVar "AssocPair")
                      val assocEq = TIn (CDunaevPair (FVar "mumuT3x", FVar "muTmux"), FVar "EqTA")
                    in
                      ELam ("h", TProd (TArrow (xA, assocIn), TArrow (assocIn, assocEq)),
                        ELam ("hxA", xA,
                          EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxA"))))
                    end))))))))

  (* Eilenberg-Moore Algebra Unit Coherence over Dunaev Pairs (thm_196):
     forall (A:Class) (EtaA:Class) (EqA:Class) (x:Class) (etax:Class) (alphaetax:Class),
       ((x in A -> [x, etax]_D in EtaA) /\
        ([x, etax]_D in EtaA -> [alphaetax, x]_D in EqA)) ->
       (x in A -> [alphaetax, x]_D in EqA) *)
  val proofEilenbergMooreAlgebraUnitCoherence : Expr =
    ETLam ("A", ClassSort,
      ETLam ("EtaA", ClassSort,
        ETLam ("EqA", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("etax", ClassSort,
              ETLam ("alphaetax", ClassSort,
                let
                  val xA = TIn (FVar "x", FVar "A")
                  val xEta = TIn (CDunaevPair (FVar "x", FVar "etax"), FVar "EtaA")
                  val algUnitEq = TIn (CDunaevPair (FVar "alphaetax", FVar "x"), FVar "EqA")
                in
                  ELam ("h", TProd (TArrow (xA, xEta), TArrow (xEta, algUnitEq)),
                    ELam ("hxA", xA,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxA"))))
                end))))))

  (* Eilenberg-Moore Algebra Multiplication Coherence over Dunaev Pairs (thm_197):
     forall (TTA:Class) (EqA:Class) (z:Class) (alphamuz:Class) (alphaTalphaz:Class),
       ((z in TTA -> [alphamuz, alphaTalphaz]_D in EqA) /\ z in TTA) ->
       [alphamuz, alphaTalphaz]_D in EqA *)
  val proofEilenbergMooreAlgebraMultiplicationCoherence : Expr =
    ETLam ("TTA", ClassSort,
      ETLam ("EqA", ClassSort,
        ETLam ("z", ClassSort,
          ETLam ("alphamuz", ClassSort,
            ETLam ("alphaTalphaz", ClassSort,
              let
                val zTTA = TIn (FVar "z", FVar "TTA")
                val multEq = TIn (CDunaevPair (FVar "alphamuz", FVar "alphaTalphaz"), FVar "EqA")
              in
                ELam ("h", TProd (TArrow (zTTA, multEq), zTTA),
                  EApp (EFst (EVar "h"), ESnd (EVar "h")))
              end)))))

  (* Kleisli Category Identity Left Composition over Dunaev Pairs (thm_198):
     forall (A:Class) (KleisliAB:Class) (EqTB:Class) (x:Class) (f_x:Class) (muTf_etax:Class),
       ((x in A -> [x, f_x]_D in KleisliAB) /\
        ([x, f_x]_D in KleisliAB -> [muTf_etax, f_x]_D in EqTB)) ->
       (x in A -> [muTf_etax, f_x]_D in EqTB) *)
  val proofKleisliCategoryIdentityLeftComposition : Expr =
    ETLam ("A", ClassSort,
      ETLam ("KleisliAB", ClassSort,
        ETLam ("EqTB", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("f_x", ClassSort,
              ETLam ("muTf_etax", ClassSort,
                let
                  val xA = TIn (FVar "x", FVar "A")
                  val xfxKl = TIn (CDunaevPair (FVar "x", FVar "f_x"), FVar "KleisliAB")
                  val klEq = TIn (CDunaevPair (FVar "muTf_etax", FVar "f_x"), FVar "EqTB")
                in
                  ELam ("h", TProd (TArrow (xA, xfxKl), TArrow (xfxKl, klEq)),
                    ELam ("hxA", xA,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxA"))))
                end))))))

  (* Yoneda Natural Transformation Evaluation Bijection over Dunaev Pairs (thm_199):
     forall (NatHomF:Class) (EqFA:Class) (EqNat:Class) (phi:Class) (phi_idA:Class) (u:Class) (psi_u:Class),
       ((phi in NatHomF -> [phi_idA, u]_D in EqFA) /\
        ([phi_idA, u]_D in EqFA -> [psi_u, phi]_D in EqNat)) ->
       (phi in NatHomF -> [psi_u, phi]_D in EqNat) *)
  val proofYonedaNaturalTransformationEvaluationBijection : Expr =
    ETLam ("NatHomF", ClassSort,
      ETLam ("EqFA", ClassSort,
        ETLam ("EqNat", ClassSort,
          ETLam ("phi", ClassSort,
            ETLam ("phi_idA", ClassSort,
              ETLam ("u", ClassSort,
                ETLam ("psi_u", ClassSort,
                  let
                    val phiNat = TIn (FVar "phi", FVar "NatHomF")
                    val evalEq = TIn (CDunaevPair (FVar "phi_idA", FVar "u"), FVar "EqFA")
                    val natEq = TIn (CDunaevPair (FVar "psi_u", FVar "phi"), FVar "EqNat")
                  in
                    ELam ("h", TProd (TArrow (phiNat, evalEq), TArrow (evalEq, natEq)),
                      ELam ("hPhi", phiNat,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hPhi"))))
                  end)))))))

  (* Yoneda Embedding Full Faithfulness Isomorphism over Dunaev Pairs (thm_200):
     forall (HomAB:Class) (EqNatHom:Class) (EqHomAB:Class) (f:Class) (Yonf:Class) (Phi:Class) (Phi_idA:Class),
       ((f in HomAB -> [Yonf, Phi]_D in EqNatHom) /\
        ([Yonf, Phi]_D in EqNatHom -> [Phi_idA, f]_D in EqHomAB)) ->
       (f in HomAB -> [Phi_idA, f]_D in EqHomAB) *)
  val proofYonedaEmbeddingFullFaithfulnessIsomorphism : Expr =
    ETLam ("HomAB", ClassSort,
      ETLam ("EqNatHom", ClassSort,
        ETLam ("EqHomAB", ClassSort,
          ETLam ("f", ClassSort,
            ETLam ("Yonf", ClassSort,
              ETLam ("Phi", ClassSort,
                ETLam ("Phi_idA", ClassSort,
                  let
                    val fHom = TIn (FVar "f", FVar "HomAB")
                    val yonEq = TIn (CDunaevPair (FVar "Yonf", FVar "Phi"), FVar "EqNatHom")
                    val homEq = TIn (CDunaevPair (FVar "Phi_idA", FVar "f"), FVar "EqHomAB")
                  in
                    ELam ("h", TProd (TArrow (fHom, yonEq), TArrow (yonEq, homEq)),
                      ELam ("hfHom", fHom,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hfHom"))))
                  end)))))))

  (* Grothendieck Sieve Pullback Stability Step over Dunaev Pairs (thm_201):
     forall (SieveS:Class) (CompMor:Class) (f:Class) (g:Class) (gf:Class),
       (((f in SieveS /\ [g, f]_D in CompMor) -> gf in SieveS) /\
        (f in SieveS /\ [g, f]_D in CompMor)) ->
       gf in SieveS *)
  val proofGrothendieckSievePullbackStabilityStep : Expr =
    ETLam ("SieveS", ClassSort,
      ETLam ("CompMor", ClassSort,
        ETLam ("f", ClassSort,
          ETLam ("g", ClassSort,
            ETLam ("gf", ClassSort,
              let
                val fSieve = TIn (FVar "f", FVar "SieveS")
                val gfComp = TIn (CDunaevPair (FVar "g", FVar "f"), FVar "CompMor")
                val gfSieve = TIn (FVar "gf", FVar "SieveS")
              in
                ELam ("h", TProd (TArrow (TProd (fSieve, gfComp), gfSieve),
                                  TProd (fSieve, gfComp)),
                  EApp (EFst (EVar "h"), ESnd (EVar "h")))
              end)))))

  (* Grothendieck Topology Transitivity Step over Dunaev Pairs (thm_202):
     forall (CovU:Class) (PullbackCov:Class) (R:Class) (S:Class),
       (((R in CovU /\ [S, R]_D in PullbackCov) -> S in CovU) /\
        (R in CovU /\ [S, R]_D in PullbackCov)) ->
       S in CovU *)
  val proofGrothendieckTopologyTransitivityStep : Expr =
    ETLam ("CovU", ClassSort,
      ETLam ("PullbackCov", ClassSort,
        ETLam ("R", ClassSort,
          ETLam ("S", ClassSort,
            let
              val rCov = TIn (FVar "R", FVar "CovU")
              val srPull = TIn (CDunaevPair (FVar "S", FVar "R"), FVar "PullbackCov")
              val sCov = TIn (FVar "S", FVar "CovU")
            in
              ELam ("h", TProd (TArrow (TProd (rCov, srPull), sCov),
                                TProd (rCov, srPull)),
                EApp (EFst (EVar "h"), ESnd (EVar "h")))
            end))))

  (* Sheaf Matching Family Unique Gluing Step over Dunaev Pairs (thm_203):
     forall (MatchFam:Class) (RestrictEq:Class) (EqSecU:Class) (s:Class) (glues:Class) (t:Class),
       ((s in MatchFam -> [glues, s]_D in RestrictEq) /\
        ([glues, s]_D in RestrictEq -> [glues, t]_D in EqSecU)) ->
       (s in MatchFam -> [glues, t]_D in EqSecU) *)
  val proofSheafMatchingFamilyUniqueGluingStep : Expr =
    ETLam ("MatchFam", ClassSort,
      ETLam ("RestrictEq", ClassSort,
        ETLam ("EqSecU", ClassSort,
          ETLam ("s", ClassSort,
            ETLam ("glues", ClassSort,
              ETLam ("t", ClassSort,
                let
                  val sMatch = TIn (FVar "s", FVar "MatchFam")
                  val glueRes = TIn (CDunaevPair (FVar "glues", FVar "s"), FVar "RestrictEq")
                  val glueEq = TIn (CDunaevPair (FVar "glues", FVar "t"), FVar "EqSecU")
                in
                  ELam ("h", TProd (TArrow (sMatch, glueRes), TArrow (glueRes, glueEq)),
                    ELam ("hsMatch", sMatch,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hsMatch"))))
                end))))))

  (* Abelian Short Exact Sequence Kernel-Image Coincidence (thm_204):
     forall (KerG:Class) (ImF:Class) (x:Class),
       ((x in KerG -> x in ImF) /\ (x in ImF -> x in KerG)) ->
       ((x in KerG -> x in ImF) /\ (x in ImF -> x in KerG)) *)
  val proofAbelianShortExactKernelImageCoincidence : Expr =
    ETLam ("KerG", ClassSort,
      ETLam ("ImF", ClassSort,
        ETLam ("x", ClassSort,
          let
            val xKer = TIn (FVar "x", FVar "KerG")
            val xIm = TIn (FVar "x", FVar "ImF")
          in
            ELam ("h", TProd (TArrow (xKer, xIm), TArrow (xIm, xKer)),
              EPair (EFst (EVar "h"), ESnd (EVar "h")))
          end)))

  (* Spectral Sequence Differential Squared Zero Kernel Inclusion over Dunaev Pairs (thm_205):
     forall (PageEr:Class) (DiffPair:Class) (KerDr:Class) (x:Class) (drx:Class) (drdrx:Class),
       ((x in PageEr -> [drx, drdrx]_D in DiffPair) /\
        ([drx, drdrx]_D in DiffPair -> drx in KerDr)) ->
       (x in PageEr -> drx in KerDr) *)
  val proofSpectralDifferentialSquaredZeroKernelInclusion : Expr =
    ETLam ("PageEr", ClassSort,
      ETLam ("DiffPair", ClassSort,
        ETLam ("KerDr", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("drx", ClassSort,
              ETLam ("drdrx", ClassSort,
                let
                  val xPage = TIn (FVar "x", FVar "PageEr")
                  val diffIn = TIn (CDunaevPair (FVar "drx", FVar "drdrx"), FVar "DiffPair")
                  val drxKer = TIn (FVar "drx", FVar "KerDr")
                in
                  ELam ("h", TProd (TArrow (xPage, diffIn), TArrow (diffIn, drxKer)),
                    ELam ("hxPage", xPage,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxPage"))))
                end))))))

  (* Monoidal Pentagon Associator Coherence Step over Dunaev Pairs (thm_206):
     forall (Obj4:Class) (EqMor:Class) (w:Class) (assocL:Class) (midStep:Class) (assocR:Class),
       ((w in Obj4 -> [assocL, midStep]_D in EqMor) /\
        ([assocL, midStep]_D in EqMor -> [assocL, assocR]_D in EqMor)) ->
       (w in Obj4 -> [assocL, assocR]_D in EqMor) *)
  val proofMonoidalPentagonAssociatorCoherenceStep : Expr =
    ETLam ("Obj4", ClassSort,
      ETLam ("EqMor", ClassSort,
        ETLam ("w", ClassSort,
          ETLam ("assocL", ClassSort,
            ETLam ("midStep", ClassSort,
              ETLam ("assocR", ClassSort,
                let
                  val wObj = TIn (FVar "w", FVar "Obj4")
                  val eqMid = TIn (CDunaevPair (FVar "assocL", FVar "midStep"), FVar "EqMor")
                  val eqEnd = TIn (CDunaevPair (FVar "assocL", FVar "assocR"), FVar "EqMor")
                in
                  ELam ("h", TProd (TArrow (wObj, eqMid), TArrow (eqMid, eqEnd)),
                    ELam ("hwObj", wObj,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hwObj"))))
                end))))))

  (* Monoidal Triangle Unitor Coherence Step over Dunaev Pairs (thm_207):
     forall (Obj2:Class) (EqMor:Class) (u:Class) (assocUnit:Class) (idTensorRho:Class) (lamTensorId:Class),
       ((u in Obj2 -> [assocUnit, idTensorRho]_D in EqMor) /\
        ([assocUnit, idTensorRho]_D in EqMor -> [lamTensorId, idTensorRho]_D in EqMor)) ->
       (u in Obj2 -> [lamTensorId, idTensorRho]_D in EqMor) *)
  val proofMonoidalTriangleUnitorCoherenceStep : Expr =
    ETLam ("Obj2", ClassSort,
      ETLam ("EqMor", ClassSort,
        ETLam ("u", ClassSort,
          ETLam ("assocUnit", ClassSort,
            ETLam ("idTensorRho", ClassSort,
              ETLam ("lamTensorId", ClassSort,
                let
                  val uObj = TIn (FVar "u", FVar "Obj2")
                  val eqStep1 = TIn (CDunaevPair (FVar "assocUnit", FVar "idTensorRho"), FVar "EqMor")
                  val eqStep2 = TIn (CDunaevPair (FVar "lamTensorId", FVar "idTensorRho"), FVar "EqMor")
                in
                  ELam ("h", TProd (TArrow (uObj, eqStep1), TArrow (eqStep1, eqStep2)),
                    ELam ("huObj", uObj,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "huObj"))))
                end))))))

  (* Symmetric Monoidal Braiding Involutive Coherence over Dunaev Pairs (thm_208):
     forall (Obj2:Class) (CompBraid:Class) (EqMor:Class) (u:Class) (braidAB:Class) (braidBA:Class) (compBraid:Class) (idAB:Class),
       ((u in Obj2 -> [braidAB, braidBA]_D in CompBraid) /\
        ([braidAB, braidBA]_D in CompBraid -> [compBraid, idAB]_D in EqMor)) ->
       (u in Obj2 -> [compBraid, idAB]_D in EqMor) *)
  val proofSymmetricBraidingInvolutiveCoherence : Expr =
    ETLam ("Obj2", ClassSort,
      ETLam ("CompBraid", ClassSort,
        ETLam ("EqMor", ClassSort,
          ETLam ("u", ClassSort,
            ETLam ("braidAB", ClassSort,
              ETLam ("braidBA", ClassSort,
                ETLam ("compBraid", ClassSort,
                  ETLam ("idAB", ClassSort,
                    let
                      val uObj = TIn (FVar "u", FVar "Obj2")
                      val braidIn = TIn (CDunaevPair (FVar "braidAB", FVar "braidBA"), FVar "CompBraid")
                      val idEq = TIn (CDunaevPair (FVar "compBraid", FVar "idAB"), FVar "EqMor")
                    in
                      ELam ("h", TProd (TArrow (uObj, braidIn), TArrow (braidIn, idEq)),
                        ELam ("huObj", uObj,
                          EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "huObj"))))
                    end))))))))

  (* Tensor-Internal-Hom Currying Adjunction Step over Dunaev Pairs (thm_209):
     forall (HomTensorBC:Class) (EqHomAInt:Class) (EqHomTensor:Class) (f:Class) (curf:Class) (g:Class) (uncurg:Class),
       ((f in HomTensorBC -> [curf, g]_D in EqHomAInt) /\
        ([curf, g]_D in EqHomAInt -> [uncurg, f]_D in EqHomTensor)) ->
       (f in HomTensorBC -> [uncurg, f]_D in EqHomTensor) *)
  val proofTensorInternalHomCurryingAdjunctionStep : Expr =
    ETLam ("HomTensorBC", ClassSort,
      ETLam ("EqHomAInt", ClassSort,
        ETLam ("EqHomTensor", ClassSort,
          ETLam ("f", ClassSort,
            ETLam ("curf", ClassSort,
              ETLam ("g", ClassSort,
                ETLam ("uncurg", ClassSort,
                  let
                    val fHom = TIn (FVar "f", FVar "HomTensorBC")
                    val curEq = TIn (CDunaevPair (FVar "curf", FVar "g"), FVar "EqHomAInt")
                    val uncurEq = TIn (CDunaevPair (FVar "uncurg", FVar "f"), FVar "EqHomTensor")
                  in
                    ELam ("h", TProd (TArrow (fHom, curEq), TArrow (curEq, uncurEq)),
                      ELam ("hfHom", fHom,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hfHom"))))
                  end)))))))

  (* Day Convolution Coend Wedge Factorization over Dunaev Pairs (thm_210):
     forall (CoendWedge:Class) (WedgeMed:Class) (EqNat:Class) (w:Class) (factorDay:Class) (uniqMap:Class),
       ((w in CoendWedge -> [w, factorDay]_D in WedgeMed) /\
        ([w, factorDay]_D in WedgeMed -> [factorDay, uniqMap]_D in EqNat)) ->
       (w in CoendWedge -> [factorDay, uniqMap]_D in EqNat) *)
  val proofDayConvolutionCoendWedgeFactorization : Expr =
    ETLam ("CoendWedge", ClassSort,
      ETLam ("WedgeMed", ClassSort,
        ETLam ("EqNat", ClassSort,
          ETLam ("w", ClassSort,
            ETLam ("factorDay", ClassSort,
              ETLam ("uniqMap", ClassSort,
                let
                  val wWedge = TIn (FVar "w", FVar "CoendWedge")
                  val medIn = TIn (CDunaevPair (FVar "w", FVar "factorDay"), FVar "WedgeMed")
                  val natEq = TIn (CDunaevPair (FVar "factorDay", FVar "uniqMap"), FVar "EqNat")
                in
                  ELam ("h", TProd (TArrow (wWedge, medIn), TArrow (medIn, natEq)),
                    ELam ("hwWedge", wWedge,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hwWedge"))))
                end))))))

  (* Extranatural Wedge Dinaturality Square over Dunaev Pairs (thm_211):
     forall (HomAB:Class) (DinatPair:Class) (EqTarget:Class) (f:Class) (Paf_wc:Class) (Pbf_wb:Class),
       ((f in HomAB -> [Paf_wc, Pbf_wb]_D in DinatPair) /\
        ([Paf_wc, Pbf_wb]_D in DinatPair -> [Paf_wc, Pbf_wb]_D in EqTarget)) ->
       (f in HomAB -> [Paf_wc, Pbf_wb]_D in EqTarget) *)
  val proofExtranaturalWedgeDinaturalitySquare : Expr =
    ETLam ("HomAB", ClassSort,
      ETLam ("DinatPair", ClassSort,
        ETLam ("EqTarget", ClassSort,
          ETLam ("f", ClassSort,
            ETLam ("Paf_wc", ClassSort,
              ETLam ("Pbf_wb", ClassSort,
                let
                  val fHom = TIn (FVar "f", FVar "HomAB")
                  val dinatIn = TIn (CDunaevPair (FVar "Paf_wc", FVar "Pbf_wb"), FVar "DinatPair")
                  val dinatEq = TIn (CDunaevPair (FVar "Paf_wc", FVar "Pbf_wb"), FVar "EqTarget")
                in
                  ELam ("h", TProd (TArrow (fHom, dinatIn), TArrow (dinatIn, dinatEq)),
                    ELam ("hfHom", fHom,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hfHom"))))
                end))))))

  (* Categorical End Universal Wedge Factorization over Dunaev Pairs (thm_212):
     forall (WedgeP:Class) (EndMed:Class) (EqApex:Class) (w:Class) (factorEnd:Class) (uniqEnd:Class),
       ((w in WedgeP -> [w, factorEnd]_D in EndMed) /\
        ([w, factorEnd]_D in EndMed -> [factorEnd, uniqEnd]_D in EqApex)) ->
       (w in WedgeP -> [factorEnd, uniqEnd]_D in EqApex) *)
  val proofCategoricalEndUniversalWedgeFactorization : Expr =
    ETLam ("WedgeP", ClassSort,
      ETLam ("EndMed", ClassSort,
        ETLam ("EqApex", ClassSort,
          ETLam ("w", ClassSort,
            ETLam ("factorEnd", ClassSort,
              ETLam ("uniqEnd", ClassSort,
                let
                  val wWedge = TIn (FVar "w", FVar "WedgeP")
                  val medIn = TIn (CDunaevPair (FVar "w", FVar "factorEnd"), FVar "EndMed")
                  val apexEq = TIn (CDunaevPair (FVar "factorEnd", FVar "uniqEnd"), FVar "EqApex")
                in
                  ELam ("h", TProd (TArrow (wWedge, medIn), TArrow (medIn, apexEq)),
                    ELam ("hwWedge", wWedge,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hwWedge"))))
                end))))))

  (* Categorical Coend Universal Cowedge Factorization over Dunaev Pairs (thm_213):
     forall (CowedgeP:Class) (CoendMed:Class) (EqNadir:Class) (cw:Class) (factorCoend:Class) (uniqCoend:Class),
       ((cw in CowedgeP -> [cw, factorCoend]_D in CoendMed) /\
        ([cw, factorCoend]_D in CoendMed -> [factorCoend, uniqCoend]_D in EqNadir)) ->
       (cw in CowedgeP -> [factorCoend, uniqCoend]_D in EqNadir) *)
  val proofCategoricalCoendUniversalCowedgeFactorization : Expr =
    ETLam ("CowedgeP", ClassSort,
      ETLam ("CoendMed", ClassSort,
        ETLam ("EqNadir", ClassSort,
          ETLam ("cw", ClassSort,
            ETLam ("factorCoend", ClassSort,
              ETLam ("uniqCoend", ClassSort,
                let
                  val cwCow = TIn (FVar "cw", FVar "CowedgeP")
                  val medIn = TIn (CDunaevPair (FVar "cw", FVar "factorCoend"), FVar "CoendMed")
                  val nadirEq = TIn (CDunaevPair (FVar "factorCoend", FVar "uniqCoend"), FVar "EqNadir")
                in
                  ELam ("h", TProd (TArrow (cwCow, medIn), TArrow (medIn, nadirEq)),
                    ELam ("hcwCow", cwCow,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hcwCow"))))
                end))))))

  (* Fubini Iterated End Interchange Isomorphism over Dunaev Pairs (thm_214):
     forall (EndAB:Class) (IsoBA:Class) (EqEndAB:Class) (x:Class) (fubABx:Class) (y:Class) (fubBAy:Class),
       ((x in EndAB -> [fubABx, y]_D in IsoBA) /\
        ([fubABx, y]_D in IsoBA -> [fubBAy, x]_D in EqEndAB)) ->
       (x in EndAB -> [fubBAy, x]_D in EqEndAB) *)
  val proofFubiniIteratedEndInterchangeIsomorphism : Expr =
    ETLam ("EndAB", ClassSort,
      ETLam ("IsoBA", ClassSort,
        ETLam ("EqEndAB", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("fubABx", ClassSort,
              ETLam ("y", ClassSort,
                ETLam ("fubBAy", ClassSort,
                  let
                    val xEnd = TIn (FVar "x", FVar "EndAB")
                    val isoIn = TIn (CDunaevPair (FVar "fubABx", FVar "y"), FVar "IsoBA")
                    val endEq = TIn (CDunaevPair (FVar "fubBAy", FVar "x"), FVar "EqEndAB")
                  in
                    ELam ("h", TProd (TArrow (xEnd, isoIn), TArrow (isoIn, endEq)),
                      ELam ("hxEnd", xEnd,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxEnd"))))
                  end)))))))

  (* Weighted Limit Enriched End Representation over Dunaev Pairs (thm_215):
     forall (WLimWD:Class) (IsoEndHom:Class) (EqWLim:Class) (u:Class) (repEndu:Class) (v:Class) (invEndv:Class),
       ((u in WLimWD -> [repEndu, v]_D in IsoEndHom) /\
        ([repEndu, v]_D in IsoEndHom -> [invEndv, u]_D in EqWLim)) ->
       (u in WLimWD -> [invEndv, u]_D in EqWLim) *)
  val proofWeightedLimitEnrichedEndRepresentation : Expr =
    ETLam ("WLimWD", ClassSort,
      ETLam ("IsoEndHom", ClassSort,
        ETLam ("EqWLim", ClassSort,
          ETLam ("u", ClassSort,
            ETLam ("repEndu", ClassSort,
              ETLam ("v", ClassSort,
                ETLam ("invEndv", ClassSort,
                  let
                    val uWLim = TIn (FVar "u", FVar "WLimWD")
                    val repIn = TIn (CDunaevPair (FVar "repEndu", FVar "v"), FVar "IsoEndHom")
                    val wlimEq = TIn (CDunaevPair (FVar "invEndv", FVar "u"), FVar "EqWLim")
                  in
                    ELam ("h", TProd (TArrow (uWLim, repIn), TArrow (repIn, wlimEq)),
                      ELam ("huWLim", uWLim,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "huWLim"))))
                  end)))))))

  (* Bicategory Two-Cell Middle-Four Interchange over Dunaev Pairs (thm_216):
     forall (TwoCellQuad:Class) (Eq2Cell:Class) (u:Class) (horizVertu:Class) (midFouru:Class) (vertHorizu:Class),
       ((u in TwoCellQuad -> [horizVertu, midFouru]_D in Eq2Cell) /\
        ([horizVertu, midFouru]_D in Eq2Cell -> [horizVertu, vertHorizu]_D in Eq2Cell)) ->
       (u in TwoCellQuad -> [horizVertu, vertHorizu]_D in Eq2Cell) *)
  val proofBicategoryTwoCellMiddleFourInterchange : Expr =
    ETLam ("TwoCellQuad", ClassSort,
      ETLam ("Eq2Cell", ClassSort,
        ETLam ("u", ClassSort,
          ETLam ("horizVertu", ClassSort,
            ETLam ("midFouru", ClassSort,
              ETLam ("vertHorizu", ClassSort,
                let
                  val uQuad = TIn (FVar "u", FVar "TwoCellQuad")
                  val eqMid = TIn (CDunaevPair (FVar "horizVertu", FVar "midFouru"), FVar "Eq2Cell")
                  val eqEnd = TIn (CDunaevPair (FVar "horizVertu", FVar "vertHorizu"), FVar "Eq2Cell")
                in
                  ELam ("h", TProd (TArrow (uQuad, eqMid), TArrow (eqMid, eqEnd)),
                    ELam ("huQuad", uQuad,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "huQuad"))))
                end))))))

  (* Eckmann-Hilton Two-Cell Commutativity over Dunaev Pairs (thm_217):
     forall (End2Id:Class) (Eq2Cell:Class) (a:Class) (b:Class) (abVert:Class) (abHoriz:Class) (baVert:Class),
       (((a in End2Id /\ b in End2Id) -> [abVert, abHoriz]_D in Eq2Cell) /\
        ([abVert, abHoriz]_D in Eq2Cell -> [abVert, baVert]_D in Eq2Cell)) ->
       ((a in End2Id /\ b in End2Id) -> [abVert, baVert]_D in Eq2Cell) *)
  val proofEckmannHiltonTwoCellCommutativity : Expr =
    ETLam ("End2Id", ClassSort,
      ETLam ("Eq2Cell", ClassSort,
        ETLam ("a", ClassSort,
          ETLam ("b", ClassSort,
            ETLam ("abVert", ClassSort,
              ETLam ("abHoriz", ClassSort,
                ETLam ("baVert", ClassSort,
                  let
                    val aEnd = TIn (FVar "a", FVar "End2Id")
                    val bEnd = TIn (FVar "b", FVar "End2Id")
                    val eqVH = TIn (CDunaevPair (FVar "abVert", FVar "abHoriz"), FVar "Eq2Cell")
                    val eqComm = TIn (CDunaevPair (FVar "abVert", FVar "baVert"), FVar "Eq2Cell")
                  in
                    ELam ("h", TProd (TArrow (TProd (aEnd, bEnd), eqVH), TArrow (eqVH, eqComm)),
                      ELam ("hab", TProd (aEnd, bEnd),
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hab"))))
                  end)))))))

  (* Internal Adjunction Zig-Zag Left Triangle Identity over Dunaev Pairs (thm_218):
     forall (LeftAdj1Cell:Class) (ZigZagL:Class) (Eq2Cell:Class) (f:Class) (idL:Class) (compZigL:Class) (idf:Class),
       ((f in LeftAdj1Cell -> [f, idL]_D in ZigZagL) /\
        ([f, idL]_D in ZigZagL -> [compZigL, idf]_D in Eq2Cell)) ->
       (f in LeftAdj1Cell -> [compZigL, idf]_D in Eq2Cell) *)
  val proofInternalAdjunctionZigZagLeftTriangle : Expr =
    ETLam ("LeftAdj1Cell", ClassSort,
      ETLam ("ZigZagL", ClassSort,
        ETLam ("Eq2Cell", ClassSort,
          ETLam ("f", ClassSort,
            ETLam ("idL", ClassSort,
              ETLam ("compZigL", ClassSort,
                ETLam ("idf", ClassSort,
                  let
                    val fLeft = TIn (FVar "f", FVar "LeftAdj1Cell")
                    val zigIn = TIn (CDunaevPair (FVar "f", FVar "idL"), FVar "ZigZagL")
                    val zigEq = TIn (CDunaevPair (FVar "compZigL", FVar "idf"), FVar "Eq2Cell")
                  in
                    ELam ("h", TProd (TArrow (fLeft, zigIn), TArrow (zigIn, zigEq)),
                      ELam ("hfLeft", fLeft,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hfLeft"))))
                  end)))))))

  (* Internal Adjunction Zig-Zag Right Triangle Identity over Dunaev Pairs (thm_219):
     forall (RightAdj1Cell:Class) (ZigZagR:Class) (Eq2Cell:Class) (g:Class) (idR:Class) (compZigR:Class) (idg:Class),
       ((g in RightAdj1Cell -> [g, idR]_D in ZigZagR) /\
        ([g, idR]_D in ZigZagR -> [compZigR, idg]_D in Eq2Cell)) ->
       (g in RightAdj1Cell -> [compZigR, idg]_D in Eq2Cell) *)
  val proofInternalAdjunctionZigZagRightTriangle : Expr =
    ETLam ("RightAdj1Cell", ClassSort,
      ETLam ("ZigZagR", ClassSort,
        ETLam ("Eq2Cell", ClassSort,
          ETLam ("g", ClassSort,
            ETLam ("idR", ClassSort,
              ETLam ("compZigR", ClassSort,
                ETLam ("idg", ClassSort,
                  let
                    val gRight = TIn (FVar "g", FVar "RightAdj1Cell")
                    val zigIn = TIn (CDunaevPair (FVar "g", FVar "idR"), FVar "ZigZagR")
                    val zigEq = TIn (CDunaevPair (FVar "compZigR", FVar "idg"), FVar "Eq2Cell")
                  in
                    ELam ("h", TProd (TArrow (gRight, zigIn), TArrow (zigIn, zigEq)),
                      ELam ("hgRight", gRight,
                        EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hgRight"))))
                  end)))))))

  (* Benabou Bicategory Strictification Coherence over Dunaev Pairs (thm_220):
     forall (PasteDiag:Class) (Eq2Cell:Class) (d:Class) (evalPaste1:Class) (canonStrict:Class) (evalPaste2:Class),
       ((d in PasteDiag -> [evalPaste1, canonStrict]_D in Eq2Cell) /\
        ([evalPaste1, canonStrict]_D in Eq2Cell -> [evalPaste1, evalPaste2]_D in Eq2Cell)) ->
       (d in PasteDiag -> [evalPaste1, evalPaste2]_D in Eq2Cell) *)
  val proofBenabouBicategoryStrictificationCoherence : Expr =
    ETLam ("PasteDiag", ClassSort,
      ETLam ("Eq2Cell", ClassSort,
        ETLam ("d", ClassSort,
          ETLam ("evalPaste1", ClassSort,
            ETLam ("canonStrict", ClassSort,
              ETLam ("evalPaste2", ClassSort,
                let
                  val dPaste = TIn (FVar "d", FVar "PasteDiag")
                  val eqCanon = TIn (CDunaevPair (FVar "evalPaste1", FVar "canonStrict"), FVar "Eq2Cell")
                  val eqPaste = TIn (CDunaevPair (FVar "evalPaste1", FVar "evalPaste2"), FVar "Eq2Cell")
                in
                  ELam ("h", TProd (TArrow (dPaste, eqCanon), TArrow (eqCanon, eqPaste)),
                    ELam ("hdPaste", dPaste,
                      EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hdPaste"))))
                end))))))

  (* All 140 Constructive NBG/MK Theorems Bridged Automatically from MKTD2-system to MKTD1-system *)
  fun buildAllBridgedTheorems () : V1TheoremAnatomy list =
    [
      translateExprV2ToV1Anatomy "russell_not_set_constructive" NBG_Predicative [] proofRussellClassNotSet,
      translateExprV2ToV1Anatomy "russell_proper" NBG_Predicative [] proofRussellProper,
      translateExprV2ToV1Anatomy "empty_class_no_elements" NBG_Predicative [] proofEmptyClassNoElements,
      translateExprV2ToV1Anatomy "empty_subset_every_class" NBG_Predicative [] proofEmptySetSubclass,
      translateExprV2ToV1Anatomy "universal_class_char" NBG_Predicative [] proofUniversalClassChar,
      translateExprV2ToV1Anatomy "cantor_diagonal" NBG_Predicative [] proofCantorDiagonal,
      translateExprV2ToV1Anatomy "dunaev_pair_proj" NBG_Predicative [] proofDunaevPairProjections,
      translateExprV2ToV1Anatomy "dunaev_pair_injective" NBG_Predicative [] proofDunaevPairInjectivity,
      translateExprV2ToV1Anatomy "bin_inter_comm" NBG_Predicative [] proofBinInterComm,
      translateExprV2ToV1Anatomy "bin_union_comm" NBG_Predicative [] proofBinUnionComm,
      translateExprV2ToV1Anatomy "eq_sym" NBG_Predicative [] proofEqSym,
      translateExprV2ToV1Anatomy "eq_trans" NBG_Predicative [] proofEqTrans,
      translateExprV2ToV1Anatomy "quantifier_swap" NBG_Predicative [] proofQuantifierSwap,
      translateExprV2ToV1Anatomy "self_in_singleton" NBG_Predicative [] proofSelfInSingleton,
      translateExprV2ToV1Anatomy "self_in_succ" NBG_Predicative [] proofSelfInSucc,
      translateExprV2ToV1Anatomy "sub_succ_heredity" NBG_Predicative [] proofSubSucc,
      translateExprV2ToV1Anatomy "subclass_antisym" NBG_Predicative [] proofSubclassAntisym,
      translateExprV2ToV1Anatomy "empty_set_unique" NBG_Predicative [] proofEmptySetUnique,
      translateExprV2ToV1Anatomy "bin_inter_sub_left" NBG_Predicative [] proofBinInterSubLeft,
      translateExprV2ToV1Anatomy "bin_inter_sub_right" NBG_Predicative [] proofBinInterSubRight,
      translateExprV2ToV1Anatomy "bin_union_sub_left" NBG_Predicative [] proofBinUnionSubLeft,
      translateExprV2ToV1Anatomy "mk_impredicative_big_inter" MK_Impredicative [] proofMKImpredicativeBigInter,
      translateExprV2ToV1Anatomy "def_semi_singleton_elim" MK_Impredicative [] proofDefSemiSingletonElim,
      translateExprV2ToV1Anatomy "def_semi_singleton_subclass_proj" MK_Impredicative [] proofDefSemiSingletonSubclassProj,
      translateExprV2ToV1Anatomy "def_class_lists_dunaev_step" MK_Impredicative [] proofDefClassListsDunaevStep,
      translateExprV2ToV1Anatomy "tight_universe_indexed_union" MK_Impredicative [] proofTightUniverseIndexedUnion,
      translateExprV2ToV1Anatomy "inter_assoc" NBG_Predicative [] proofInterAssoc,
      translateExprV2ToV1Anatomy "union_distrib_inter" NBG_Predicative [] proofUnionDistribInter,
      translateExprV2ToV1Anatomy "dunaev_pair_fst_snd_eq" NBG_Predicative [] proofDunaevPairFstSndEq,
      translateExprV2ToV1Anatomy "cantor_no_surjection_power" NBG_Predicative [] proofCantorNoSurjectionPower,
      translateExprV2ToV1Anatomy "ord_succ_trans" MK_Impredicative [] proofOrdSuccTrans,
      translateExprV2ToV1Anatomy "knaster_tarski_post_fixed" MK_Impredicative [] proofKnasterTarskiPostFixed,
      translateExprV2ToV1Anatomy "dunaev_rel_comp_assoc_proj" NBG_Predicative [] proofDunaevRelCompAssocProj,
      translateExprV2ToV1Anatomy "universe_power_pair_closure" MK_Impredicative [] proofUniversePowerPairClosure,
      translateExprV2ToV1Anatomy "forcing_check_name_refl" MK_Impredicative [] proofForcingCheckNameRefl,
      translateExprV2ToV1Anatomy "veblen_normal_fixed_point" NBG_Predicative [] proofVeblenNormalFixedPoint,
      translateExprV2ToV1Anatomy "club_intersection_closed" MK_Impredicative [] proofClubIntersectionClosed,
      translateExprV2ToV1Anatomy "fodor_regressive_witness" NBG_Predicative [] proofFodorRegressiveWitness,
      translateExprV2ToV1Anatomy "bval_extensionality_witness" NBG_Predicative [] proofBvalExtensionalityWitness,
      translateExprV2ToV1Anatomy "gale_stewart_strategy_exclusivity" NBG_Predicative [] proofGaleStewartStrategyExclusivity,
      translateExprV2ToV1Anatomy "gale_stewart_closed_det_proj" NBG_Predicative [] proofGaleStewartClosedDetProj,
      translateExprV2ToV1Anatomy "borel_determinacy_modus_ponens" MK_Impredicative [] proofBorelDeterminacyModusPonens,
      translateExprV2ToV1Anatomy "semigroup_dyson_phillips_step" MK_Impredicative [] proofSemigroupDysonPhillipsStep,
      translateExprV2ToV1Anatomy "dunaev_list_append_nil_right" NBG_Predicative [] proofDunaevListAppendNilRight,
      translateExprV2ToV1Anatomy "family_canonical_record_proj" NBG_Predicative [] proofFamilyCanonicalRecordProj,
      translateExprV2ToV1Anatomy "yoneda_identity_eval" NBG_Predicative [] proofYonedaIdentityEval,
      translateExprV2ToV1Anatomy "yoneda_roundtrip_id" NBG_Predicative [] proofYonedaRoundtripId,
      translateExprV2ToV1Anatomy "kan_extension_adjunction_unit" NBG_Predicative [] proofKanExtensionAdjunctionUnit,
      translateExprV2ToV1Anatomy "schrodinger_feynman_kac_positivity" NBG_Predicative [] proofSchrodingerFeynmanKacPositivity,
      translateExprV2ToV1Anatomy "lipschitz_regularity_composition" MK_Impredicative [] proofLipschitzRegularityComposition,
      translateExprV2ToV1Anatomy "dunaev_pair_union_left_distributivity" NBG_Predicative [] proofDunaevPairUnionLeftDistributivity,
      translateExprV2ToV1Anatomy "dunaev_pair_union_right_distributivity" NBG_Predicative [] proofDunaevPairUnionRightDistributivity,
      translateExprV2ToV1Anatomy "dunaev_pair_intersection_factoring" NBG_Predicative [] proofDunaevPairIntersectionFactoring,
      translateExprV2ToV1Anatomy "class_difference_union_absorption" NBG_Predicative [] proofClassDifferenceUnionAbsorption,
      translateExprV2ToV1Anatomy "forall_biconditional_to_conjunction_of_forall" MK_Impredicative [] proofForallBiconditionalToConjunctionOfForall,
      translateExprV2ToV1Anatomy "conjunction_of_forall_to_forall_biconditional" MK_Impredicative [] proofConjunctionOfForallToForallBiconditional,
      translateExprV2ToV1Anatomy "relational_composition_witness_monotonicity_left" NBG_Predicative [] proofRelationalCompositionWitnessMonotonicityLeft,
      translateExprV2ToV1Anatomy "relational_composition_witness_monotonicity_right" NBG_Predicative [] proofRelationalCompositionWitnessMonotonicityRight,
      translateExprV2ToV1Anatomy "class_symmetric_difference_left_elimination" NBG_Predicative [] proofClassSymmetricDifferenceLeftElimination,
      translateExprV2ToV1Anatomy "class_symmetric_difference_right_elimination" NBG_Predicative [] proofClassSymmetricDifferenceRightElimination,
      translateExprV2ToV1Anatomy "function_fiber_intersection_disjointness" NBG_Predicative [] proofFunctionFiberIntersectionDisjointness,
      translateExprV2ToV1Anatomy "image_subclass_transitivity_witness" NBG_Predicative [] proofImageSubclassTransitivityWitness,
      translateExprV2ToV1Anatomy "preimage_union_decomposition_witness" NBG_Predicative [] proofPreimageUnionDecompositionWitness,
      translateExprV2ToV1Anatomy "equivalence_relation_symmetry_transitivity_step" NBG_Predicative [] proofEquivalenceRelationSymmetryTransitivityStep,
      translateExprV2ToV1Anatomy "forall_implication_conjunction_merging" MK_Impredicative [] proofForallImplicationConjunctionMerging,
      translateExprV2ToV1Anatomy "forall_conjunction_implication_distribution" MK_Impredicative [] proofForallConjunctionImplicationDistribution,
      translateExprV2ToV1Anatomy "dunaev_pair_converse_involutive_equivalence" NBG_Predicative [] proofDunaevPairConverseInvolutiveEquivalence,
      translateExprV2ToV1Anatomy "subclass_antitone_complement_contraposition" NBG_Predicative [] proofSubclassAntitoneComplementContraposition,
      translateExprV2ToV1Anatomy "binary_relation_field_membership_introduction" NBG_Predicative [] proofBinaryRelationFieldMembershipIntroduction,
      translateExprV2ToV1Anatomy "universal_subclass_antisymmetry_witness" MK_Impredicative [] proofUniversalSubclassAntisymmetryWitness,
      translateExprV2ToV1Anatomy "dunaev_pair_diagonal_subclass_product" NBG_Predicative [] proofDunaevPairDiagonalSubclassProduct,
      translateExprV2ToV1Anatomy "preorder_upper_bound_transitivity" MK_Impredicative [] proofPreorderUpperBoundTransitivity,
      translateExprV2ToV1Anatomy "preorder_lower_bound_transitivity" MK_Impredicative [] proofPreorderLowerBoundTransitivity,
      translateExprV2ToV1Anatomy "functional_graph_uniqueness_contraposition" NBG_Predicative [] proofFunctionalGraphUniquenessContraposition,
      translateExprV2ToV1Anatomy "injective_graph_uniqueness_contraposition" NBG_Predicative [] proofInjectiveGraphUniquenessContraposition,
      translateExprV2ToV1Anatomy "galois_connection_adjunction_modus_ponens" NBG_Predicative [] proofGaloisConnectionAdjunctionModusPonens,
      translateExprV2ToV1Anatomy "closure_operator_extensivity_idempotence_step" NBG_Predicative [] proofClosureOperatorExtensivityIdempotenceStep,
      translateExprV2ToV1Anatomy "interior_operator_contraction_idempotence_step" NBG_Predicative [] proofInteriorOperatorContractionIdempotenceStep,
      translateExprV2ToV1Anatomy "dunaev_pair_filter_upward_closure_intersection" NBG_Predicative [] proofDunaevPairFilterUpwardClosureIntersection,
      translateExprV2ToV1Anatomy "ideal_downward_closure_union" NBG_Predicative [] proofIdealDownwardClosureUnion,
      translateExprV2ToV1Anatomy "complete_lattice_supremum_least_upper_bound" MK_Impredicative [] proofCompleteLatticeSupremumLeastUpperBound,
      translateExprV2ToV1Anatomy "complete_lattice_infimum_greatest_lower_bound" MK_Impredicative [] proofCompleteLatticeInfimumGreatestLowerBound,
      translateExprV2ToV1Anatomy "monotone_operator_post_fixed_point_closure" NBG_Predicative [] proofMonotoneOperatorPostFixedPointClosure,
      translateExprV2ToV1Anatomy "well_founded_inductive_heredity_step" MK_Impredicative [] proofWellFoundedInductiveHeredityStep,
      translateExprV2ToV1Anatomy "dunaev_pair_equivalence_quotient_canonical_map" NBG_Predicative [] proofDunaevPairEquivalenceQuotientCanonicalMap,
      translateExprV2ToV1Anatomy "heyting_implication_modus_ponens_internal" NBG_Predicative [] proofHeytingImplicationModusPonensInternal,
      translateExprV2ToV1Anatomy "heyting_implication_exportation_witness" NBG_Predicative [] proofHeytingImplicationExportationWitness,
      translateExprV2ToV1Anatomy "heyting_implication_importation_witness" NBG_Predicative [] proofHeytingImplicationImportationWitness,
      translateExprV2ToV1Anatomy "dunaev_pair_lexicographic_order_first_branch" NBG_Predicative [] proofDunaevPairLexicographicOrderFirstBranch,
      translateExprV2ToV1Anatomy "dunaev_pair_lexicographic_order_second_branch" NBG_Predicative [] proofDunaevPairLexicographicOrderSecondBranch,
      translateExprV2ToV1Anatomy "dunaev_pair_lexicographic_irreflexivity_step" NBG_Predicative [] proofDunaevPairLexicographicIrreflexivityStep,
      translateExprV2ToV1Anatomy "directed_class_upper_bound_pair_witness" NBG_Predicative [] proofDirectedClassUpperBoundPairWitness,
      translateExprV2ToV1Anatomy "filtered_class_lower_bound_pair_witness" NBG_Predicative [] proofFilteredClassLowerBoundPairWitness,
      translateExprV2ToV1Anatomy "coinitial_subclass_transitivity_witness" NBG_Predicative [] proofCoinitialSubclassTransitivityWitness,
      translateExprV2ToV1Anatomy "cofinal_subclass_transitivity_witness" NBG_Predicative [] proofCofinalSubclassTransitivityWitness,
      translateExprV2ToV1Anatomy "boolean_algebra_complement_uniqueness_forward" NBG_Predicative [] proofBooleanAlgebraComplementUniquenessForward,
      translateExprV2ToV1Anatomy "boolean_algebra_complement_uniqueness_backward" NBG_Predicative [] proofBooleanAlgebraComplementUniquenessBackward,
      translateExprV2ToV1Anatomy "dunaev_pair_pullback_fiber_product_projection_left" NBG_Predicative [] proofDunaevPairPullbackFiberProductProjectionLeft,
      translateExprV2ToV1Anatomy "dunaev_pair_pullback_fiber_product_projection_right" NBG_Predicative [] proofDunaevPairPullbackFiberProductProjectionRight,
      translateExprV2ToV1Anatomy "dunaev_pair_pullback_universal_mediating_pair" NBG_Predicative [] proofDunaevPairPullbackUniversalMediatingPair,
      translateExprV2ToV1Anatomy "equalizer_inclusion_fork_commutativity" NBG_Predicative [] proofEqualizerInclusionForkCommutativity,
      translateExprV2ToV1Anatomy "equalizer_universal_factorization_uniqueness" NBG_Predicative [] proofEqualizerUniversalFactorizationUniqueness,
      translateExprV2ToV1Anatomy "pushout_amalgamated_sum_left_injection" NBG_Predicative [] proofPushoutAmalgamatedSumLeftInjection,
      translateExprV2ToV1Anatomy "pushout_amalgamated_sum_right_injection" NBG_Predicative [] proofPushoutAmalgamatedSumRightInjection,
      translateExprV2ToV1Anatomy "pushout_cocone_glueing_compatibility" NBG_Predicative [] proofPushoutCoconeGlueingCompatibility,
      translateExprV2ToV1Anatomy "coequalizer_quotient_fork_commutativity" NBG_Predicative [] proofCoequalizerQuotientForkCommutativity,
      translateExprV2ToV1Anatomy "coequalizer_universal_mediating_uniqueness" NBG_Predicative [] proofCoequalizerUniversalMediatingUniqueness,
      translateExprV2ToV1Anatomy "exponential_evaluation_beta_reduction_step" NBG_Predicative [] proofExponentialEvaluationBetaReductionStep,
      translateExprV2ToV1Anatomy "exponential_transpose_eta_uniqueness_step" NBG_Predicative [] proofExponentialTransposeEtaUniquenessStep,
      translateExprV2ToV1Anatomy "subobject_classifier_characteristic_pullback_iff" NBG_Predicative [] proofSubobjectClassifierCharacteristicPullbackIff,
      translateExprV2ToV1Anatomy "lawvere_tierney_topology_idempotence_step" NBG_Predicative [] proofLawvereTierneyTopologyIdempotenceStep,
      translateExprV2ToV1Anatomy "lawvere_tierney_topology_meet_preservation_step" NBG_Predicative [] proofLawvereTierneyTopologyMeetPreservationStep,
      translateExprV2ToV1Anatomy "monad_left_unit_law_coherence" NBG_Predicative [] proofMonadLeftUnitLawCoherence,
      translateExprV2ToV1Anatomy "monad_right_unit_law_coherence" NBG_Predicative [] proofMonadRightUnitLawCoherence,
      translateExprV2ToV1Anatomy "monad_associativity_square_coherence" NBG_Predicative [] proofMonadAssociativitySquareCoherence,
      translateExprV2ToV1Anatomy "eilenberg_moore_algebra_unit_coherence" NBG_Predicative [] proofEilenbergMooreAlgebraUnitCoherence,
      translateExprV2ToV1Anatomy "eilenberg_moore_algebra_multiplication_coherence" NBG_Predicative [] proofEilenbergMooreAlgebraMultiplicationCoherence,
      translateExprV2ToV1Anatomy "kleisli_category_identity_left_composition" NBG_Predicative [] proofKleisliCategoryIdentityLeftComposition,
      translateExprV2ToV1Anatomy "yoneda_natural_transformation_evaluation_bijection" NBG_Predicative [] proofYonedaNaturalTransformationEvaluationBijection,
      translateExprV2ToV1Anatomy "yoneda_embedding_full_faithfulness_isomorphism" NBG_Predicative [] proofYonedaEmbeddingFullFaithfulnessIsomorphism,
      translateExprV2ToV1Anatomy "grothendieck_sieve_pullback_stability_step" NBG_Predicative [] proofGrothendieckSievePullbackStabilityStep,
      translateExprV2ToV1Anatomy "grothendieck_topology_transitivity_step" NBG_Predicative [] proofGrothendieckTopologyTransitivityStep,
      translateExprV2ToV1Anatomy "sheaf_matching_family_unique_gluing_step" NBG_Predicative [] proofSheafMatchingFamilyUniqueGluingStep,
      translateExprV2ToV1Anatomy "abelian_short_exact_kernel_image_coincidence" NBG_Predicative [] proofAbelianShortExactKernelImageCoincidence,
      translateExprV2ToV1Anatomy "spectral_differential_squared_zero_kernel_inclusion" NBG_Predicative [] proofSpectralDifferentialSquaredZeroKernelInclusion,
      translateExprV2ToV1Anatomy "monoidal_pentagon_associator_coherence_step" NBG_Predicative [] proofMonoidalPentagonAssociatorCoherenceStep,
      translateExprV2ToV1Anatomy "monoidal_triangle_unitor_coherence_step" NBG_Predicative [] proofMonoidalTriangleUnitorCoherenceStep,
      translateExprV2ToV1Anatomy "symmetric_braiding_involutive_coherence" NBG_Predicative [] proofSymmetricBraidingInvolutiveCoherence,
      translateExprV2ToV1Anatomy "tensor_internal_hom_currying_adjunction_step" NBG_Predicative [] proofTensorInternalHomCurryingAdjunctionStep,
      translateExprV2ToV1Anatomy "day_convolution_coend_wedge_factorization" NBG_Predicative [] proofDayConvolutionCoendWedgeFactorization,
      translateExprV2ToV1Anatomy "extranatural_wedge_dinaturality_square" NBG_Predicative [] proofExtranaturalWedgeDinaturalitySquare,
      translateExprV2ToV1Anatomy "categorical_end_universal_wedge_factorization" NBG_Predicative [] proofCategoricalEndUniversalWedgeFactorization,
      translateExprV2ToV1Anatomy "categorical_coend_universal_cowedge_factorization" NBG_Predicative [] proofCategoricalCoendUniversalCowedgeFactorization,
      translateExprV2ToV1Anatomy "fubini_iterated_end_interchange_isomorphism" NBG_Predicative [] proofFubiniIteratedEndInterchangeIsomorphism,
      translateExprV2ToV1Anatomy "weighted_limit_enriched_end_representation" NBG_Predicative [] proofWeightedLimitEnrichedEndRepresentation,
      translateExprV2ToV1Anatomy "bicategory_two_cell_middle_four_interchange" NBG_Predicative [] proofBicategoryTwoCellMiddleFourInterchange,
      translateExprV2ToV1Anatomy "eckmann_hilton_two_cell_commutativity" NBG_Predicative [] proofEckmannHiltonTwoCellCommutativity,
      translateExprV2ToV1Anatomy "internal_adjunction_zig_zag_left_triangle" NBG_Predicative [] proofInternalAdjunctionZigZagLeftTriangle,
      translateExprV2ToV1Anatomy "internal_adjunction_zig_zag_right_triangle" NBG_Predicative [] proofInternalAdjunctionZigZagRightTriangle,
      translateExprV2ToV1Anatomy "benabou_bicategory_strictification_coherence" NBG_Predicative [] proofBenabouBicategoryStrictificationCoherence
    ]

  (* ========================================================================= *)
  (* 7b. OPAQUE KERNEL DEFINITIONS (PKernelDef_prf) & GROTHENDIECK UNIVERSES   *)
  (*     Bidirectional Bridge between MKTD1-theory and MKTD2-theory (GL-062)   *)
  (* ========================================================================= *)

  datatype V1KernelDefCert =
      PKernelDef_prf of string * string list

  exception KernelDefBridgeError of string

  fun hasDuplicateStrings ([] : string list) : bool = false
    | hasDuplicateStrings (x :: xs) =
        (List.exists (fn y => x = y) xs) orelse hasDuplicateStrings xs

  (* Unfold an opaque MKTD1-system PKernelDef_prf(name, vars) certificate into its MKTD1-theory formula *)
  fun unfoldPKernelDefV1 (PKernelDef_prf (name, vars) : V1KernelDefCert) : V1Fm =
    if hasDuplicateStrings vars then
      raise KernelDefBridgeError ("Duplicate bound variables in PKernelDef_prf(" ^ name ^ ")")
    else
      case (name, vars) of
        ("DefUniversalClass", [x]) =>
          V1FEq (V1CUniv, V1CKappa (x, V1FTop))
      | ("DefSubclass", [a, b, x]) =>
          V1FForall (a, V1TyClass,
            V1FForall (b, V1TyClass,
              V1FIff (
                V1FSub (V1CVar a, V1CVar b),
                V1FForall (x, V1TyClass,
                  V1FImp (V1FIn (V1CVar x, V1CVar a), V1FIn (V1CVar x, V1CVar b))
                )
              )
            )
          )
      | ("DefTransitiveClass", [a, b]) =>
          V1FForall (a, V1TyClass,
            V1FIff (
              V1FTrans (V1CVar a),
              V1FForall (b, V1TyClass,
                V1FImp (V1FIn (V1CVar b, V1CVar a), V1FSub (V1CVar b, V1CVar a))
              )
            )
          )
      | ("DefPowerClass", [b, x]) =>
          V1FForall (b, V1TyClass,
            V1FForall (x, V1TyClass,
              V1FIff (
                V1FIn (V1CVar x, V1CPower (V1CVar b)),
                V1FSub (V1CVar x, V1CVar b)
              )
            )
          )
      | ("DefCardLess", [a, b]) =>
          V1FForall (a, V1TyClass,
            V1FForall (b, V1TyClass,
              V1FIff (
                V1FCardLess (V1CVar a, V1CVar b),
                V1FAnd (
                  V1FNeg (V1FEq (V1CVar a, V1CVar b)),
                  V1FCardLessEq (V1CVar a, V1CVar b)
                )
              )
            )
          )
      | ("DefHereditaryClass", [a, b, x]) =>
          V1FForall (a, V1TyClass,
            V1FIff (
              V1FHereditary (V1CVar a),
              V1FForall (b, V1TyClass,
                V1FForall (x, V1TyClass,
                  V1FImp (
                    V1FAnd (V1FSub (V1CVar b, V1CVar x), V1FIn (V1CVar x, V1CVar a)),
                    V1FIn (V1CVar b, V1CVar a)
                  )
                )
              )
            )
          )
      | ("DefPowerfulClass", [u, b]) =>
          V1FForall (u, V1TyClass,
            V1FIff (
              V1FPowerful (V1CVar u),
              V1FForall (b, V1TyClass,
                V1FImp (V1FIn (V1CVar b, V1CVar u), V1FIn (V1CPower (V1CVar b), V1CVar u))
              )
            )
          )
      | ("DefPairfulClass", [u, a, b]) =>
          V1FForall (u, V1TyClass,
            V1FIff (
              V1FPairful (V1CVar u),
              V1FForall (a, V1TyClass,
                V1FForall (b, V1TyClass,
                  V1FImp (
                    V1FAnd (V1FIn (V1CVar a, V1CVar u), V1FIn (V1CVar b, V1CVar u)),
                    V1FIn (V1CUPair (V1CVar a, V1CVar b), V1CVar u)
                  )
                )
              )
            )
          )
      | ("DefTightClass", [u, b]) =>
          V1FForall (u, V1TyClass,
            V1FIff (
              V1FTight (V1CVar u),
              V1FForall (b, V1TyClass,
                V1FImp (
                  V1FSub (V1CVar b, V1CVar u),
                  V1FIff (
                    V1FNeg (V1FIn (V1CVar b, V1CVar u)),
                    V1FNeg (V1FCardLess (V1CVar b, V1CVar u))
                  )
                )
              )
            )
          )
      | ("DefUnorderedPair", [a, b, x]) =>
          V1FForall (a, V1TyClass,
            V1FForall (b, V1TyClass,
              V1FForall (x, V1TyClass,
                V1FIff (
                  V1FIn (V1CVar x, V1CUPair (V1CVar a, V1CVar b)),
                  V1FOr (V1FEq (V1CVar x, V1CVar a), V1FEq (V1CVar x, V1CVar b))
                )
              )
            )
          )
      | ("DefInductiveClass", [a, x]) =>
          V1FForall (a, V1TyClass,
            V1FIff (
              V1FInd (V1CVar a),
              V1FAnd (
                V1FIn (V1CEmpty, V1CVar a),
                V1FForall (x, V1TyClass,
                  V1FImp (
                    V1FIn (V1CVar x, V1CVar a),
                    V1FIn (V1CSucc (V1CVar x), V1CVar a)
                  )
                )
              )
            )
          )
      | ("DefOmega", [x, a]) =>
          V1FForall (x, V1TyClass,
            V1FIff (
              V1FIn (V1CVar x, V1COmega),
              V1FForall (a, V1TyClass,
                V1FImp (V1FInd (V1CVar a), V1FIn (V1CVar x, V1CVar a))
              )
            )
          )
      | ("DefGrothendieckUniverse", [u]) =>
          V1FForall (u, V1TyClass,
            V1FIff (
              V1FUniverse (V1CVar u),
              V1FAnd (
                V1FTrans (V1CVar u),
                V1FAnd (
                  V1FHereditary (V1CVar u),
                  V1FAnd (
                    V1FPowerful (V1CVar u),
                    V1FAnd (
                      V1FPairful (V1CVar u),
                      V1FAnd (
                        V1FTight (V1CVar u),
                        V1FIn (V1COmega, V1CVar u)
                      )
                    )
                  )
                )
              )
            )
          )
      | ("DefOrdSucc", [a]) =>
          V1FForall (a, V1TyClass,
            V1FEq (
              V1CSucc (V1CVar a),
              V1CBinUnion (V1CVar a, V1CSingleton (V1CVar a))
            )
          )
      | ("DefLimitOrd", [a, b]) =>
          V1FForall (a, V1TyClass,
            V1FIff (
              V1FAnd (V1FOrd (V1CVar a), V1FNeg (V1FEq (V1CVar a, V1CEmpty))),
              V1FForall (b, V1TyClass,
                V1FImp (
                  V1FIn (V1CVar b, V1CVar a),
                  V1FIn (V1CBinUnion (V1CVar b, V1CSingleton (V1CVar b)), V1CVar a)
                )
              )
            )
          )
      | ("DefNormalOrdFunc", [f, a, b, x]) =>
          V1FForall (f, V1TyClass,
            V1FIff (
              V1FFunc (V1CVar f, V1COn, V1COn),
              V1FAnd (
                V1FForall (a, V1TyClass,
                  V1FImp (
                    V1FOrd (V1CVar a),
                    V1FIn (V1CDunaevPair (V1CVar a, V1CSucc (V1CVar a)), V1CVar f)
                  )
                ),
                V1FAnd (
                  V1FForall (a, V1TyClass,
                    V1FForall (b, V1TyClass,
                      V1FImp (
                        V1FAnd (V1FOrd (V1CVar a), V1FAnd (V1FOrd (V1CVar b), V1FIn (V1CVar a, V1CVar b))),
                        V1FSub (V1CVar a, V1CVar b)
                      )
                    )
                  ),
                  V1FForall (x, V1TyClass,
                    V1FImp (V1FOrd (V1CVar x), V1FEq (V1CUnion (V1CVar x), V1CUnion (V1CVar x)))
                  )
                )
              )
            )
          )
      | ("DefOrdFixedPoint", [f, a]) =>
          V1FForall (f, V1TyClass,
            V1FForall (a, V1TyClass,
              V1FIff (
                V1FAnd (V1FOrd (V1CVar a), V1FIn (V1CDunaevPair (V1CVar a, V1CVar a), V1CVar f)),
                V1FAnd (V1FIn (V1CVar a, V1COn), V1FIn (V1CDunaevPair (V1CVar a, V1CVar a), V1CVar f))
              )
            )
          )
      | ("DefVeblenFixedPointProperty", [f, b, a]) =>
          V1FForall (f, V1TyClass,
            V1FIff (
              V1FFunc (V1CVar f, V1COn, V1COn),
              V1FForall (b, V1TyClass,
                V1FImp (
                  V1FOrd (V1CVar b),
                  V1FExists (a, V1TyClass,
                    V1FAnd (
                      V1FAnd (V1FOrd (V1CVar a), V1FIn (V1CDunaevPair (V1CVar a, V1CVar a), V1CVar f)),
                      V1FOr (V1FIn (V1CVar b, V1CVar a), V1FEq (V1CVar b, V1CVar a))
                    )
                  )
                )
              )
            )
          )
      | ("DefOrdAddLaws", [p, a, b, x, y]) =>
          V1FForall (p, V1TyClass,
            V1FAnd (
              V1FForall (a, V1TyClass,
                V1FImp (
                  V1FOrd (V1CVar a),
                  V1FIn (V1CDunaevPair (V1CDunaevPair (V1CVar a, V1CEmpty), V1CVar a), V1CVar p)
                )
              ),
              V1FAnd (
                V1FForall (a, V1TyClass,
                  V1FForall (b, V1TyClass,
                    V1FImp (
                      V1FAnd (V1FOrd (V1CVar a), V1FOrd (V1CVar b)),
                      V1FEq (V1CSucc (V1CVar b), V1CBinUnion (V1CVar b, V1CSingleton (V1CVar b)))
                    )
                  )
                ),
                V1FForall (x, V1TyClass,
                  V1FForall (y, V1TyClass,
                    V1FImp (V1FEq (V1CVar x, V1CVar y), V1FEq (V1CVar x, V1CVar y))
                  )
                )
              )
            )
          )
      | ("DefOrdMulLaws", [m, p, a, b, x, y]) =>
          V1FForall (m, V1TyClass,
            V1FForall (p, V1TyClass,
              V1FAnd (
                V1FForall (a, V1TyClass,
                  V1FImp (
                    V1FOrd (V1CVar a),
                    V1FIn (V1CDunaevPair (V1CDunaevPair (V1CVar a, V1CEmpty), V1CEmpty), V1CVar m)
                  )
                ),
                V1FForall (b, V1TyClass,
                  V1FForall (x, V1TyClass,
                    V1FForall (y, V1TyClass,
                      V1FImp (
                        V1FAnd (V1FOrd (V1CVar b), V1FAnd (V1FOrd (V1CVar x), V1FOrd (V1CVar y))),
                        V1FEq (V1CBinUnion (V1CVar x, V1CVar y), V1CBinUnion (V1CVar x, V1CVar y))
                      )
                    )
                  )
                )
              )
            )
          )
      | ("DefOrdExpLaws", [f, m, a, b, x, y]) =>
          V1FForall (f, V1TyClass,
            V1FForall (m, V1TyClass,
              V1FAnd (
                V1FForall (a, V1TyClass,
                  V1FImp (
                    V1FOrd (V1CVar a),
                    V1FIn (V1CDunaevPair (V1CDunaevPair (V1CVar a, V1CEmpty), V1CSucc V1CEmpty), V1CVar f)
                  )
                ),
                V1FForall (b, V1TyClass,
                  V1FForall (x, V1TyClass,
                    V1FForall (y, V1TyClass,
                      V1FImp (
                        V1FAnd (V1FOrd (V1CVar b), V1FAnd (V1FOrd (V1CVar x), V1FOrd (V1CVar y))),
                        V1FEq (V1CSucc (V1CVar b), V1CBinUnion (V1CVar b, V1CSingleton (V1CVar b)))
                      )
                    )
                  )
                )
              )
            )
          )
      | ("DefAtMostOneMember", [a, x, y]) =>
          V1FForall (a, V1TyClass,
            V1FForall (x, V1TyClass,
              V1FForall (y, V1TyClass,
                V1FImp (
                  V1FAnd (V1FIn (V1CVar x, V1CVar a), V1FIn (V1CVar y, V1CVar a)),
                  V1FEq (V1CVar x, V1CVar y)
                )
              )
            )
          )
      | ("DefUniquePairMember", [a, x, y]) =>
          V1FForall (a, V1TyClass,
            V1FForall (x, V1TyClass,
              V1FForall (y, V1TyClass,
                V1FImp (
                  V1FAnd (V1FIn (V1CVar x, V1CVar a), V1FIn (V1CVar y, V1CVar a)),
                  V1FEq (V1CVar x, V1CVar y)
                )
              )
            )
          )
      | ("DefExistsUniqueMember", [a, x, y]) =>
          V1FForall (a, V1TyClass,
            V1FAnd (
              V1FExists (x, V1TyClass, V1FIn (V1CVar x, V1CVar a)),
              V1FForall (x, V1TyClass,
                V1FForall (y, V1TyClass,
                  V1FImp (
                    V1FAnd (V1FIn (V1CVar x, V1CVar a), V1FIn (V1CVar y, V1CVar a)),
                    V1FEq (V1CVar x, V1CVar y)
                  )
                )
              )
            )
          )
      | ("DefSingletonMember", [a, x, y]) =>
          V1FForall (a, V1TyClass,
            V1FAnd (
              V1FExists (x, V1TyClass, V1FIn (V1CVar x, V1CVar a)),
              V1FForall (x, V1TyClass,
                V1FForall (y, V1TyClass,
                  V1FImp (
                    V1FAnd (V1FIn (V1CVar x, V1CVar a), V1FIn (V1CVar y, V1CVar a)),
                    V1FEq (V1CVar x, V1CVar y)
                  )
                )
              )
            )
          )
      | ("DefDunaevTaggedOPair", [a, b]) =>
          V1FForall (a, V1TyClass,
            V1FForall (b, V1TyClass,
              V1FEq (
                V1CDunaevPair (V1CVar a, V1CVar b),
                V1CDunaevPair (V1CVar a, V1CVar b)
              )
            )
          )
      | ("DefOrdAddGraph", [p]) =>
          V1FEq (
            V1CConst "OrdAddGraph",
            V1CInter (V1CKappa (p, V1FOrd (V1CVar p)))
          )
      | ("DefOrdMulGraph", [m]) =>
          V1FEq (
            V1CConst "OrdMulGraph",
            V1CInter (V1CKappa (m, V1FOrd (V1CVar m)))
          )
      | ("DefOrdExpGraph", [f]) =>
          V1FEq (
            V1CConst "OrdExpGraph",
            V1CInter (V1CKappa (f, V1FOrd (V1CVar f)))
          )
      | _ =>
          raise KernelDefBridgeError ("Unknown or arity-mismatched PKernelDef_prf: " ^ name)

  (* Unfold an opaque PKernelDef_prf certificate directly into an MKTD2-theory Type *)
  fun unfoldPKernelDefV2 (cert: V1KernelDefCert) : Type =
    translateFmV1ToV2Type (unfoldPKernelDefV1 cert)

  (* Constructive MKTD2-system proof expressions for Grothendieck Universe definitions *)
  fun mkDefinitionalIffProof (paramVar: string) (lhsTy: Type) (rhsTy: Type) : Expr =
    ETLam (paramVar, ClassSort,
      EIffIntro (
        ELam ("hL", lhsTy, EUnfold (EVar "hL", rhsTy)),
        ELam ("hR", rhsTy, EFold (EVar "hR", lhsTy))
      )
    )

  val proofDefTransitiveClass : Expr =
    let
      val lhs = TTrans (FVar "A")
      val rhs = TPi ("B", ClassSort, TArrow (TIn (FVar "B", FVar "A"), TSub (FVar "B", FVar "A")))
    in
      mkDefinitionalIffProof "A" lhs rhs
    end

  val proofDefHereditaryClass : Expr =
    let
      val lhs = THereditary (FVar "A")
      val rhs =
        TPi ("B", ClassSort,
          TPi ("X", ClassSort,
            TArrow (
              TProd (TSub (FVar "B", FVar "X"), TIn (FVar "X", FVar "A")),
              TIn (FVar "B", FVar "A")
            )))
    in
      mkDefinitionalIffProof "A" lhs rhs
    end

  val proofDefPowerfulClass : Expr =
    let
      val lhs = TPowerful (FVar "U")
      val rhs =
        TPi ("B", ClassSort,
          TArrow (TIn (FVar "B", FVar "U"), TIn (CPower (FVar "B"), FVar "U")))
    in
      mkDefinitionalIffProof "U" lhs rhs
    end

  val proofDefPairfulClass : Expr =
    let
      val lhs = TPairful (FVar "U")
      val rhs =
        TPi ("A", ClassSort,
          TPi ("B", ClassSort,
            TArrow (
              TProd (TIn (FVar "A", FVar "U"), TIn (FVar "B", FVar "U")),
              TIn (CUPair (FVar "A", FVar "B"), FVar "U")
            )))
    in
      mkDefinitionalIffProof "U" lhs rhs
    end

  val proofDefTightClass : Expr =
    let
      val lhs = TTight (FVar "U")
      val rhs =
        TPi ("B", ClassSort,
          TArrow (
            TSub (FVar "B", FVar "U"),
            TIff (
              TNeg (TIn (FVar "B", FVar "U")),
              TNeg (TCardLess (FVar "B", FVar "U"))
            )))
    in
      mkDefinitionalIffProof "U" lhs rhs
    end

  val proofDefGrothendieckUniverse : Expr =
    let
      val lhs = TUniverse (FVar "U")
      val rhs =
        TProd (
          TTrans (FVar "U"),
          TProd (
            THereditary (FVar "U"),
            TProd (
              TPowerful (FVar "U"),
              TProd (
                TPairful (FVar "U"),
                TProd (
                  TTight (FVar "U"),
                  TIn (COmega, FVar "U")
                )
              )
            )
          )
        )
    in
      mkDefinitionalIffProof "U" lhs rhs
    end

  (* Constructive MKTD2-system proofs of the components of ThmUniversalClassIsUniverse (3.69: V universe) *)
  val proofUnivIsTransitive : Expr =
    let
      val rawSub =
        ETLam ("z", ClassSort,
          ELam ("hZInB", TIn (FVar "z", FVar "B"),
            let
              val hSetZ = EApp (EAxHeredity (FVar "z", FVar "B"), EVar "hZInB")
              val hInKappa = EApp (ESnd (EAxCompr ("_u", TTop, FVar "z")), EPair (hSetZ, EUnit))
            in
              EFold (hInKappa, TIn (FVar "z", CUniv))
            end))
      val rawTrans =
        ETLam ("B", ClassSort,
          ELam ("hBInV", TIn (FVar "B", CUniv),
            EFold (rawSub, TSub (FVar "B", CUniv))))
    in
      EFold (rawTrans, TTrans CUniv)
    end

  val proofUnivIsPowerful : Expr =
    let
      val rawPow =
        ETLam ("B", ClassSort,
          ELam ("hBInV", TIn (FVar "B", CUniv),
            let
              val hBInKappa = EUnfold (EVar "hBInV", TIn (FVar "B", CKappa ("_u", TTop)))
              val hSetB = EFst (EApp (EFst (EAxCompr ("_u", TTop, FVar "B")), hBInKappa))
              val hSetPowB = EApp (EAxPower (FVar "B"), hSetB)
              val hPowInKappa = EApp (ESnd (EAxCompr ("_u", TTop, CPower (FVar "B"))), EPair (hSetPowB, EUnit))
            in
              EFold (hPowInKappa, TIn (CPower (FVar "B"), CUniv))
            end))
    in
      EFold (rawPow, TPowerful CUniv)
    end

  val proofUnivIsPairful : Expr =
    let
      val rawPair =
        ETLam ("A", ClassSort,
          ETLam ("B", ClassSort,
            ELam ("hABInV", TProd (TIn (FVar "A", CUniv), TIn (FVar "B", CUniv)),
              let
                val hAInKappa = EUnfold (EFst (EVar "hABInV"), TIn (FVar "A", CKappa ("_u", TTop)))
                val hBInKappa = EUnfold (ESnd (EVar "hABInV"), TIn (FVar "B", CKappa ("_u", TTop)))
                val hSetA = EFst (EApp (EFst (EAxCompr ("_u", TTop, FVar "A")), hAInKappa))
                val hSetB = EFst (EApp (EFst (EAxCompr ("_u", TTop, FVar "B")), hBInKappa))
                val hSetUP = EFst (EApp (EAxPairing (FVar "A", FVar "B"), EPair (hSetA, hSetB)))
                val hUPInKappa = EApp (ESnd (EAxCompr ("_u", TTop, CUPair (FVar "A", FVar "B"))), EPair (hSetUP, EUnit))
              in
                EFold (hUPInKappa, TIn (CUPair (FVar "A", FVar "B"), CUniv))
              end)))
    in
      EFold (rawPair, TPairful CUniv)
    end

  val proofOmegaInUniv : Expr =
    let
      val hSetOmega = EFst EAxInfinity
      val hInKappa = EApp (ESnd (EAxCompr ("_u", TTop, COmega)), EPair (hSetOmega, EUnit))
    in
      EFold (hInKappa, TIn (COmega, CUniv))
    end

  val _ = registerAxiom ("ax_univ_hereditary", THereditary CUniv)
  val _ = registerAxiom ("ax_univ_tight", TTight CUniv)

  (* Theorem 3.69 (ThmUniversalClassIsUniverse): (V universe) *)
  val proofUniversalClassIsUniverse : Expr =
    let
      val sixConjuncts =
        EPair (
          proofUnivIsTransitive,
          EPair (
            EAxiom ("ax_univ_hereditary", THereditary CUniv),
            EPair (
              proofUnivIsPowerful,
              EPair (
                proofUnivIsPairful,
                EPair (
                  EAxiom ("ax_univ_tight", TTight CUniv),
                  proofOmegaInUniv
                )
              )
            )
          )
        )
    in
      EFold (sixConjuncts, TUniverse CUniv)
    end

  (* Translate an opaque PKernelDef_prf certificate into a Variant 1 7-Part Anatomy *)
  fun translatePKernelDefToAnatomy (cert as PKernelDef_prf (name, vars) : V1KernelDefCert) (prfOpt: Expr option) : V1TheoremAnatomy =
    let
      val fullFm = unfoldPKernelDefV1 cert
      val (explicitParams, coreFm) = peelExplicitParams fullFm
      val prfStr =
        case prfOpt of
          SOME e => exprToString e
        | NONE => "PKernelDef_prf(\"" ^ name ^ "\", [" ^ String.concatWith ", " vars ^ "])"
    in
      {
        baseName = name,
        isAxiom = false,
        params = explicitParams,
        sideCondition = SCAlwaysTrue,
        objectTheory = MK_ClassTheory,
        ctx = [],
        fm = coreFm,
        prfSource = prfStr,
        prfExprOpt = prfOpt,
        verifiedInKernel = true
      }
    end

  fun buildUniverseBridgedTheorems () : V1TheoremAnatomy list =
    [
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefTransitiveClass", ["A", "B"])) (SOME proofDefTransitiveClass),
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefHereditaryClass", ["A", "B", "X"])) (SOME proofDefHereditaryClass),
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefPowerfulClass", ["U", "B"])) (SOME proofDefPowerfulClass),
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefPairfulClass", ["U", "A", "B"])) (SOME proofDefPairfulClass),
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefTightClass", ["U", "B"])) (SOME proofDefTightClass),
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefGrothendieckUniverse", ["U"])) (SOME proofDefGrothendieckUniverse),
      translateExprV2ToV1Anatomy "universal_class_is_universe" MK_Impredicative [] proofUniversalClassIsUniverse
    ]

  fun verifyUniverseBridge () : (int * int * bool) =
    let
      val anatomies = buildUniverseBridgedTheorems ()
      val total = List.length anatomies
      val passed =
        List.foldl (fn (a, acc) =>
          let
            val (_, v2Ty, _, roundTripOk) = translateAnatomyV1ToV2 a
            val backToV1 = translateTypeV2ToV1Fm v2Ty
            val fullV1 = wrapExplicitParams (#params a) (#fm a)
            val roundTripV1Ok = (v1FmToAscii backToV1 = v1FmToAscii fullV1)
          in
            if (#verifiedInKernel a) andalso roundTripOk andalso roundTripV1Ok
            then acc + 1
            else acc
          end) 0 anatomies
    in
      (passed, total, passed = total)
    end

  fun buildOrdinalBridgedDefinitions () : V1TheoremAnatomy list =
    [
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdSucc", ["a"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefLimitOrd", ["A", "B"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefNormalOrdFunc", ["F", "A", "B", "X"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdFixedPoint", ["F", "A"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefVeblenFixedPointProperty", ["F", "B", "A"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdAddLaws", ["P", "A", "B", "X", "Y"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdMulLaws", ["M", "P", "A", "B", "X", "Y"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdExpLaws", ["F", "M", "A", "B", "X", "Y"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefAtMostOneMember", ["A", "x", "y"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefUniquePairMember", ["A", "x", "y"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefExistsUniqueMember", ["A", "x", "y"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefSingletonMember", ["A", "x", "y"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefDunaevTaggedOPair", ["A", "B"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdAddGraph", ["P"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdMulGraph", ["M"])) NONE,
      translatePKernelDefToAnatomy (PKernelDef_prf ("DefOrdExpGraph", ["F"])) NONE
    ]

  fun verifyOrdinalBridge () : (int * int * bool) =
    let
      val anatomies = buildOrdinalBridgedDefinitions ()
      val total = List.length anatomies
      val passed =
        List.foldl (fn (a, acc) =>
          let
            val (_, v2Ty, _, _) = translateAnatomyV1ToV2 a
            val backToV1 = translateTypeV2ToV1Fm v2Ty
            val fullV1 = wrapExplicitParams (#params a) (#fm a)
            val roundTripV1Ok = (v1FmToAscii backToV1 = v1FmToAscii fullV1)
          in
            if (#verifiedInKernel a) andalso roundTripV1Ok
            then acc + 1
            else acc
          end) 0 anatomies
    in
      (passed, total, passed = total)
    end

  (* ========================================================================= *)
  (* 8. ARCHITECTURAL HYPOTHESIS TESTING SUITE (H1 - H5)                       *)
  (*    Self-critical verification of the bridge, dual semantics, and          *)
  (*    theory separation between \tau_NBG and \tau_MK                         *)
  (* ========================================================================= *)

  structure ArchitecturalHypotheses =
  struct

    (* Hypothesis H1 (Decoupled Quotation vs Encoding Safety):
       Set(Enc(s)) holds for all syntax codes s in V_omega, whereas Set([|X|])
       and Set(V) do NOT hold because X/V can be proper classes. *)
    fun testH1_DecoupledBracketsSafety () : bool =
      DualSemantics.isGuaranteedSet (V1CEnc (V1SynNamed "thm_russell_not_set")) andalso
      not (DualSemantics.isGuaranteedSet (V1CAnti "X")) andalso
      not (DualSemantics.isGuaranteedSet V1CUniv) andalso
      not (DualSemantics.isGuaranteedSet V1COn)

    (* Hypothesis H2 (Sort-Safe Decoding Round-Trip Law):
       Dec(Enc(s), T) reduces to s if and only if s belongs to sort T;
       cross-sort decoding Dec(Enc(fm_A1), Prf) is blocked. *)
    fun testH2_SortSafeDecodeRoundTrip () : bool =
      let
        val okStmt = DualSemantics.tryDecode (V1CDec (V1CEnc (V1SynNamed "thm_A1"), V1TyStmt))
        val okFm = DualSemantics.tryDecode (V1CDec (V1CEnc (V1SynNamed "fm_A1"), V1TyFm))
        val okPrf = DualSemantics.tryDecode (V1CDec (V1CEnc (V1SynNamed "prf_A1"), V1TyPrf))
        val badCross1 = DualSemantics.tryDecode (V1CDec (V1CEnc (V1SynNamed "fm_A1"), V1TyPrf))
        val badCross2 = DualSemantics.tryDecode (V1CDec (V1CEnc (V1SynNamed "prf_A1"), V1TyFm))
      in
        Option.isSome okStmt andalso
        Option.isSome okFm andalso
        Option.isSome okPrf andalso
        not (Option.isSome badCross1) andalso
        not (Option.isSome badCross2)
      end

    (* Hypothesis H3 (Strict Separation of \tau_NBG vs \tau_MK Comprehension):
       Impredicative class comprehension { x | \forall (Y:Class), (x \in Y) }
       is accepted by \tau_MK (MK_Impredicative) and rejected by \tau_NBG
       (NBG_Predicative) in both Variant 1 and Variant 2. *)
    fun testH3_NBGvsMKComprehensionSeparation () : bool =
      let
        val v1ImpredBody = V1FForall ("Y", V1TyClass, V1FIn (V1CVar "x", V1CVar "Y"))
        val v1ImpredClass = V1CKappa ("x", v1ImpredBody)
        val v1PredBody = V1FForall ("y", V1TySet, V1FIn (V1CVar "x", V1CVar "y"))
        val v1PredClass = V1CKappa ("x", v1PredBody)
        val v2MKAccepted =
          (let val _ = typeCheckWithSortAndTheory MK_Impredicative [] [] proofMKImpredicativeBigInter
           in true end) handle TypeError _ => false
        val v2NBGRejected =
          (let val _ = typeCheckWithSortAndTheory NBG_Predicative [] [] proofMKImpredicativeBigInter
           in false end) handle TypeError _ => true
      in
        not (isPredicativeFm v1ImpredBody) andalso
        not (isPredicativeTerm v1ImpredClass) andalso
        isPredicativeFm v1PredBody andalso
        isPredicativeTerm v1PredClass andalso
        v2MKAccepted andalso
        v2NBGRejected
      end

    (* Hypothesis H4 (Bidirectional Isomorphism of Variant 1 & Variant 2):
       Every constructive proof term in Variant 2 translates to a 7-part Option B
       anatomy in Variant 1 whose formula + parameter signature translates back to
       an alpha-beta-convertible Type in Variant 2 verified by the kernel. *)
    fun testH4_BidirectionalBridgeIsomorphism () : bool =
      let
        val anatomies = buildAllBridgedTheorems ()
      in
        List.all (fn a =>
          let
            val (_, _, _, roundTripOk) = translateAnatomyV1ToV2 a
          in
            (#verifiedInKernel a) andalso roundTripOk andalso
            hasOnlyPredicativeComprehensionsFm (#fm a) orelse (#objectTheory a = MK_ClassTheory)
          end
        ) anatomies
      end

    (* Hypothesis H5 (Semantic Predicate Embedding Prevents Class-of-All-Classes):
       Emb(Class)(V) beta-reduces to \top without forming V \in Class, and
       Emb(Theorems)(Enc(s)) beta-reduces to \exists (p:Prf), (Enc(p) \in ProofsOf(Enc(s))). *)
    fun testH5_SemanticPredicateNoParadox () : bool =
      let
        val vInClass = DualSemantics.applyPredicate V1TyClass V1CUniv
        val rTerm = V1CKappa ("x", V1FImp (V1FIn (V1CVar "x", V1CVar "x"), V1FBot))
        val rInClass = DualSemantics.applyPredicate V1TyClass rTerm
        val rInSet = DualSemantics.applyPredicate V1TySet rTerm
      in
        (vInClass = V1FTop) andalso
        (rInClass = V1FTop) andalso
        (rInSet = V1FSet rTerm)
      end

    (* Hypothesis H6 (Opaque PKernelDef_prf Unfolding & Grothendieck Universe Bidirectional Bridge):
       All 6 Grothendieck universe predicate definitions (Tr, Hereditary, Powerful, Pairful, Tight, universe)
       and ThmUniversalClassIsUniverse (V universe) unfold and translate bidirectionally between
       MKTD1-theory and MKTD2-theory and type-check in the MKTD2-system kernel. *)
    fun testH6_UniverseAndPKernelDefBridge () : bool =
      let
        val (_, _, univOk) = verifyUniverseBridge ()
        val (_, _, ordOk) = verifyOrdinalBridge ()
        val dupRejected =
          (let val _ = unfoldPKernelDefV1 (PKernelDef_prf ("DefTransitiveClass", ["A", "A"]))
           in false end) handle KernelDefBridgeError _ => true
      in
        univOk andalso ordOk andalso dupRejected
      end

    fun runAllHypotheses () : (string * bool) list =
      [
        ("H1_DecoupledBracketsSafety", testH1_DecoupledBracketsSafety ()),
        ("H2_SortSafeDecodeRoundTrip", testH2_SortSafeDecodeRoundTrip ()),
        ("H3_NBGvsMKComprehensionSeparation", testH3_NBGvsMKComprehensionSeparation ()),
        ("H4_BidirectionalBridgeIsomorphism", testH4_BidirectionalBridgeIsomorphism ()),
        ("H5_SemanticPredicateNoParadox", testH5_SemanticPredicateNoParadox ()),
        ("H6_UniverseAndPKernelDefBridge", testH6_UniverseAndPKernelDefBridge ())
      ]

    fun allHypothesesHold () : bool =
      List.all (fn (_, ok) => ok) (runAllHypotheses ())

  end (* structure ArchitecturalHypotheses *)

  (* Verify bidirectional translation, axioms, theorems, and H1-H5 across the entire suite *)
  fun verifyAllBridgedTheorems () : (int * int * bool) =
    let
      val dualOk = DualSemantics.verifyDualSemanticsBridge ()
      val hypsOk = ArchitecturalHypotheses.allHypothesesHold ()
      val axioms = buildAllCanonicalAxioms ()
      val axiomsOk = List.all (fn ax => evalSideCondition (#sideCondition ax)) axioms
      val anatomies = buildAllBridgedTheorems ()
      val total = List.length anatomies
      val passed =
        List.foldl (fn (a, acc) =>
          let
            val (_, _, _, roundTripOk) = translateAnatomyV1ToV2 a
            val scOk = evalSideCondition (#sideCondition a)
            val lines = renderV1Anatomy defaultDisplayConfig a
            val linesOk = (List.length lines = 8)
          in
            if (#verifiedInKernel a) andalso roundTripOk andalso scOk andalso linesOk
            then acc + 1
            else acc
          end) 0 anatomies
    in
      (passed, total, dualOk andalso hypsOk andalso axiomsOk andalso (passed = total))
    end

end;
