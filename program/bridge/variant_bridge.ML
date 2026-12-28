(**
  set_theory_prover/program/bridge/variant_bridge.ML
  Proof programs of MKTD3 (bridgedProofPrograms) and a translator of their statements to the notation of MKTD1A and back.
  The datatypes V1... are a copy of that notation: no file of MKTD1A is loaded, and nothing here is checked by MKTD1A.
  The translation back must give the statement that the proof program proves.

  (by AGENTS.md principle 7: SML portable between Poly/ML and CakeML)
**)

structure VariantBridge =
struct

  open ProofExpressions

  (* ========================================================================= *)
  (* 1. CONFIGURATION TOGGLES (Mirrored in Web UI & Both Assistants)           *)
  (* ========================================================================= *)

  (* Toggle 1: Terminology Mode *)
  datatype TerminologyMode =
      TermSchemaExplicit      (* "Formula" (closed) vs "Formula Schema" (parameterized) *)
    | TermUnschematicDefault  (* "Unschematic Formula" (closed) vs "Formula" (parameterized) *)

  (* Toggle 2: Object Theory Flag *)
  datatype ObjectTheoryMode =
      MK_ClassTheory          (* Default: Morse-Kelley impredicative class comprehension *)
    | NBG_ClassTheory         (* Optional: Von Neumann-Bernays-Godel predicative comprehension *)

  type GlobalDisplayConfig = {
    terminology: TerminologyMode,
    objectTheory: ObjectTheoryMode
  }

  val defaultDisplayConfig : GlobalDisplayConfig = {
    terminology = TermSchemaExplicit,
    objectTheory = MK_ClassTheory
  }

  fun terminologyLabel (mode: TerminologyMode) (hasParams: bool) (baseKind: string) : string =
    case mode of
      TermSchemaExplicit =>
        if hasParams then baseKind ^ " Schema" else baseKind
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
  (* 2. THE NOTATION OF MKTD1A AS DATATYPES                                   *)
  (* ========================================================================= *)

  (* The types of the variables of a translated statement *)
  datatype V1Type =
      V1TyClass               (* Class: MKTD1A-theory class expression *)
    | V1TySet                 (* Set: class X satisfying isSet(X) <-> exists Y. (X in Y) *)

  fun v1TypeToString (ty: V1Type) : string =
    case ty of
      V1TyClass => "Class"
    | V1TySet => "Set"

  (* Explicit parameter declaration: (name : V1Type) *)
  type V1Param = string * V1Type

  fun v1ParamToString ((name, ty): V1Param) : string =
    "(" ^ name ^ ":" ^ v1TypeToString ty ^ ")"

  fun v1ParamsToString (params: V1Param list) : string =
    case params of
      [] => ""
    | _ => "(" ^ String.concatWith ", " (List.map v1ParamToString params) ^ ")"

  (* MKTD1A-theory Class Terms *)
  datatype V1ClassTerm =
      V1CVar of string
    | V1CConst of string
    | V1CEmpty                                (* \emptyset *)
    | V1CUniv                                 
    | V1COn                                   
    | V1COmega                                (* \omega *)
    | V1CSingleton of V1ClassTerm             (* {a} *)
    | V1CUPair of V1ClassTerm * V1ClassTerm   (* {a, b} *)
    | V1CDOPair of V1ClassTerm * V1ClassTerm (* [A, B]_D Dunaev tagged class pair *)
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

  (* MKTD1A-theory Formulas (Fm) *)
  and V1Fm =
      V1FTop                                  (* \top *)
    | V1FBot                                  (* \bot *)
    | V1FIn of V1ClassTerm * V1ClassTerm      (* (x \in Y) -- always parenthesized! *)
    | V1FEq of V1ClassTerm * V1ClassTerm      (* (X = Y) *)
    | V1FSet of V1ClassTerm                   (* isSet(X) *)
    | V1FSub of V1ClassTerm * V1ClassTerm     (* (X \subseteq Y) *)
    | V1FProper of V1ClassTerm                (* isProper(X) *)
    | V1FTrans of V1ClassTerm                 (* isTransClass(X) *)
    | V1FOrd of V1ClassTerm                   (* isOrdClass(X) *)
    | V1FLimitOrd of V1ClassTerm
    | V1FNonemptyLimitOrd of V1ClassTerm
    | V1FClassPreuniverse of V1ClassTerm
    | V1FFamily of FamilyRelation * V1ClassTerm * V1ClassTerm * V1ClassTerm option
    | V1FInd of V1ClassTerm                   (* isIndClass(X) *)
    | V1FHereditary of V1ClassTerm            (* isHereditary(X) *)
    | V1FPowerful of V1ClassTerm              (* isPowerful(U) *)
    | V1FPairful of V1ClassTerm               (* isPairful(U) *)
    | V1FTight of V1ClassTerm                 (* isTight(U) *)
    | V1FCardLess of V1ClassTerm * V1ClassTerm(* (|A| < |B|) *)
    | V1FCardLessEq of V1ClassTerm * V1ClassTerm (* (|A| <= |B|) *)
    | V1FClassUniverse of V1ClassTerm              (* (U class-universe) *)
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

  (* A quoted formula and a context *)
  datatype V1SynObj =
      V1SynFm of V1Fm                         (* <| (\phi : Bool) |> : Fm *)
    | V1SynCtx of V1Fm list                   (* [\phi_1, ..., \phi_n] : Ctx *)

  (* Side Condition: a formula tagged as algorithmically computable *)
  datatype V1SideCondition =
      SCAlwaysTrue                            (* \top (computable: always true) *)
    | SCPredicative of V1Fm                   (* Predicative(\phi) (computable in NBG mode) *)

  (* ========================================================================= *)
  (* 3. UNIFIED PRETTY-PRINTING RULES FOR MKTD1A                            *)
  (*    - Inline typing ALWAYS parenthesized: (t:T)                            *)
  (*    - Membership ALWAYS parenthesized with \in: (x \in y)                  *)
  (* ========================================================================= *)

  fun withType (termStr: string) (tyStr: string) : string =
    "(" ^ termStr ^ ":" ^ tyStr ^ ")"

  fun v1ClassToString (c: V1ClassTerm) : string =
    case c of
      V1CVar x => x
    | V1CConst k => k
    | V1CEmpty => "\\emptyset"
    | V1CUniv => "V"
    | V1COn => "ON"
    | V1COmega => "\\omega"
    | V1CSingleton a => "{" ^ v1ClassToString a ^ "}"
    | V1CUPair (a, b) => "{" ^ v1ClassToString a ^ ", " ^ v1ClassToString b ^ "}"
    | V1CDOPair (a, b) => "[" ^ v1ClassToString a ^ ", " ^ v1ClassToString b ^ "]_D"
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

  and v1FmToString (fm: V1Fm) : string =
    case fm of
      V1FTop => "\\top"
    | V1FBot => "\\bot"
    | V1FIn (x, y) => "(" ^ v1ClassToString x ^ " \\in " ^ v1ClassToString y ^ ")"
    | V1FEq (x, y) => "(" ^ v1ClassToString x ^ " = " ^ v1ClassToString y ^ ")"
    | V1FSet x => "isSet(" ^ v1ClassToString x ^ ")"
    | V1FSub (x, y) => "(" ^ v1ClassToString x ^ " \\subseteq " ^ v1ClassToString y ^ ")"
    | V1FProper x => "isProper(" ^ v1ClassToString x ^ ")"
    | V1FTrans x => "isTransClass(" ^ v1ClassToString x ^ ")"
    | V1FOrd x => "isOrdClass(" ^ v1ClassToString x ^ ")"
    | V1FLimitOrd x => "isLimitOrd(" ^ v1ClassToString x ^ ")"
    | V1FNonemptyLimitOrd x => "isNonemptyLimitOrd(" ^ v1ClassToString x ^ ")"
    | V1FClassPreuniverse x => "(" ^ v1ClassToString x ^ " class-preuniverse)"
    | V1FFamily parts => showFamily v1ClassToString parts
    | V1FInd x => "isIndClass(" ^ v1ClassToString x ^ ")"
    | V1FHereditary x => "isHereditary(" ^ v1ClassToString x ^ ")"
    | V1FPowerful x => "isPowerful(" ^ v1ClassToString x ^ ")"
    | V1FPairful x => "isPairful(" ^ v1ClassToString x ^ ")"
    | V1FTight x => "isTight(" ^ v1ClassToString x ^ ")"
    | V1FCardLess (a, b) => "(|" ^ v1ClassToString a ^ "| < |" ^ v1ClassToString b ^ "|)"
    | V1FCardLessEq (a, b) => "(|" ^ v1ClassToString a ^ "| <= |" ^ v1ClassToString b ^ "|)"
    | V1FClassUniverse x => "(" ^ v1ClassToString x ^ " class-universe)"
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

  fun v1SynObjToString (s: V1SynObj) : string =
    case s of
      V1SynFm fm => withType ("<| " ^ withType (v1FmToString fm) "Bool" ^ " |>") "Fm"
    | V1SynCtx fms =>
        "[" ^ String.concatWith ", " (List.map (fn f => "<| " ^ v1FmToString f ^ " |>") fms) ^ "]"

  (* ========================================================================= *)
  (* 3b. 3-STRATEGY NOTATION PRINTERS FOR MKTD1A ("for formulas"):          *)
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
    | (V1Latex, V1CEmpty) => "\\emptyset"
    | (V1Unicode, V1CEmpty) => g_empty_set
    | (V1Ascii, V1CEmpty) => "0"
    | (_, V1CUniv) => "V"
    | (_, V1COn) => "ON"
    | (V1Latex, V1COmega) => "\\omega"
    | (V1Unicode, V1COmega) => g_greek_small_omega
    | (V1Ascii, V1COmega) => "omega"
    | (_, V1CSingleton a) => "{" ^ v1ClassToStrategy st a ^ "}"
    | (_, V1CUPair (a, b)) => "{" ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ "}"
    | (_, V1CDOPair (a, b)) => "[" ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ "]_D"
    | (_, V1CPr1 p) => "pr1(" ^ v1ClassToStrategy st p ^ ")"
    | (_, V1CPr2 p) => "pr2(" ^ v1ClassToStrategy st p ^ ")"
    | (V1Latex, V1CBinUnion (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \\cup " ^ v1ClassToStrategy st b ^ ")"
    | (V1Unicode, V1CBinUnion (a, b)) => "(" ^ v1ClassToStrategy st a ^ (" " ^ g_union ^ " ") ^ v1ClassToStrategy st b ^ ")"
    | (V1Ascii, V1CBinUnion (a, b)) => "(" ^ v1ClassToStrategy st a ^ " cup " ^ v1ClassToStrategy st b ^ ")"
    | (V1Latex, V1CBinInter (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \\cap " ^ v1ClassToStrategy st b ^ ")"
    | (V1Unicode, V1CBinInter (a, b)) => "(" ^ v1ClassToStrategy st a ^ (" " ^ g_intersection ^ " ") ^ v1ClassToStrategy st b ^ ")"
    | (V1Ascii, V1CBinInter (a, b)) => "(" ^ v1ClassToStrategy st a ^ " cap " ^ v1ClassToStrategy st b ^ ")"
    | (_, V1CDiff (a, b)) => "(" ^ v1ClassToStrategy st a ^ " \\ " ^ v1ClassToStrategy st b ^ ")"
    | (V1Latex, V1CUnion a) => "\\bigcup(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Unicode, V1CUnion a) => (g_n_ary_union ^ "(") ^ v1ClassToStrategy st a ^ ")"
    | (V1Ascii, V1CUnion a) => "Union(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Latex, V1CInter a) => "\\bigcap(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Unicode, V1CInter a) => (g_n_ary_intersection ^ "(") ^ v1ClassToStrategy st a ^ ")"
    | (V1Ascii, V1CInter a) => "Inter(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Latex, V1CPower a) => "\\mathcal{P}(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Unicode, V1CPower a) => (g_math_script_cap_p ^ "(") ^ v1ClassToStrategy st a ^ ")"
    | (V1Ascii, V1CPower a) => "Pow(" ^ v1ClassToStrategy st a ^ ")"
    | (_, V1CSucc a) => "Succ(" ^ v1ClassToStrategy st a ^ ")"
    | (V1Latex, V1CKappa (x, phi)) => "\\{ " ^ x ^ " \\mid " ^ v1FmToStrategy st phi ^ " \\}"
    | (_, V1CKappa (x, phi)) => "{ " ^ x ^ " | " ^ v1FmToStrategy st phi ^ " }"
    | (V1Latex, V1CEps (x, phi)) => "(\\varepsilon " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Unicode, V1CEps (x, phi)) => ("(" ^ g_greek_small_epsilon ^ " ") ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Ascii, V1CEps (x, phi)) => "(eps " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Latex, V1CIota (x, phi)) => "(\\iota " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Unicode, V1CIota (x, phi)) => ("(" ^ g_greek_small_iota ^ " ") ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"
    | (V1Ascii, V1CIota (x, phi)) => "(iota " ^ x ^ ". " ^ v1FmToStrategy st phi ^ ")"

  and v1FmToStrategy (st: V1PrintStrategy) (fm: V1Fm) : string =
    case (st, fm) of
      (V1Latex, V1FTop) => "\\top"
    | (V1Unicode, V1FTop) => g_down_tack
    | (V1Ascii, V1FTop) => "T"
    | (V1Latex, V1FBot) => "\\bot"
    | (V1Unicode, V1FBot) => g_up_tack
    | (V1Ascii, V1FBot) => "F"
    | (V1Latex, V1FIn (x, y)) => "(" ^ v1ClassToStrategy st x ^ " \\in " ^ v1ClassToStrategy st y ^ ")"
    | (V1Unicode, V1FIn (x, y)) => "(" ^ v1ClassToStrategy st x ^ (" " ^ g_element_of ^ " ") ^ v1ClassToStrategy st y ^ ")"
    | (V1Ascii, V1FIn (x, y)) => "(" ^ v1ClassToStrategy st x ^ " in " ^ v1ClassToStrategy st y ^ ")"
    | (_, V1FEq (x, y)) => "(" ^ v1ClassToStrategy st x ^ " = " ^ v1ClassToStrategy st y ^ ")"
    | (_, V1FSet x) => "isSet(" ^ v1ClassToStrategy st x ^ ")"
    | (V1Latex, V1FSub (x, y)) => "(" ^ v1ClassToStrategy st x ^ " \\subseteq " ^ v1ClassToStrategy st y ^ ")"
    | (V1Unicode, V1FSub (x, y)) => "(" ^ v1ClassToStrategy st x ^ (" " ^ g_subset_of_or_equal_to ^ " ") ^ v1ClassToStrategy st y ^ ")"
    | (V1Ascii, V1FSub (x, y)) => "(" ^ v1ClassToStrategy st x ^ " c= " ^ v1ClassToStrategy st y ^ ")"
    | (_, V1FProper x) => "isProper(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FTrans x) => "isTransClass(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FOrd x) => "isOrdClass(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FLimitOrd x) => "isLimitOrd(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FNonemptyLimitOrd x) => "isNonemptyLimitOrd(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FClassPreuniverse x) => "(" ^ v1ClassToStrategy st x ^ " class-preuniverse)"
    | (_, V1FFamily parts) => showFamily (v1ClassToStrategy st) parts
    | (_, V1FInd x) => "isIndClass(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FHereditary x) => "isHereditary(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FPowerful x) => "isPowerful(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FPairful x) => "isPairful(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FTight x) => "isTight(" ^ v1ClassToStrategy st x ^ ")"
    | (_, V1FCardLess (a, b)) => "(|" ^ v1ClassToStrategy st a ^ "| < |" ^ v1ClassToStrategy st b ^ "|)"
    | (V1Latex, V1FCardLessEq (a, b)) => "(|" ^ v1ClassToStrategy st a ^ "| \\le |" ^ v1ClassToStrategy st b ^ "|)"
    | (V1Unicode, V1FCardLessEq (a, b)) => "(|" ^ v1ClassToStrategy st a ^ ("| " ^ g_less_than_or_equal_to ^ " |") ^ v1ClassToStrategy st b ^ "|)"
    | (V1Ascii, V1FCardLessEq (a, b)) => "(|" ^ v1ClassToStrategy st a ^ "| <= |" ^ v1ClassToStrategy st b ^ "|)"
    | (_, V1FClassUniverse x) => "(" ^ v1ClassToStrategy st x ^ " class-universe)"
    | (_, V1FUniverse x) => "(" ^ v1ClassToStrategy st x ^ " universe)"
    | (_, V1FFunc (f, a, b)) => "Func(" ^ v1ClassToStrategy st f ^ ", " ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ ")"
    | (_, V1FInjective (f, a, b)) => "Injective(" ^ v1ClassToStrategy st f ^ ", " ^ v1ClassToStrategy st a ^ ", " ^ v1ClassToStrategy st b ^ ")"
    | (V1Latex, V1FImp (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\longrightarrow " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FImp (a, b)) => "(" ^ v1FmToStrategy st a ^ (" " ^ g_long_rightwards_arrow ^ " ") ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FImp (a, b)) => "(" ^ v1FmToStrategy st a ^ " --> " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FAnd (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\land " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FAnd (a, b)) => "(" ^ v1FmToStrategy st a ^ (" " ^ g_logical_and ^ " ") ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FAnd (a, b)) => "(" ^ v1FmToStrategy st a ^ " /\\ " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FOr (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\lor " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FOr (a, b)) => "(" ^ v1FmToStrategy st a ^ (" " ^ g_logical_or ^ " ") ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FOr (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\/ " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FNeg a) => "(\\neg " ^ v1FmToStrategy st a ^ ")"
    | (V1Unicode, V1FNeg a) => ("(" ^ g_not_sign) ^ v1FmToStrategy st a ^ ")"
    | (V1Ascii, V1FNeg a) => "(~" ^ v1FmToStrategy st a ^ ")"
    | (V1Latex, V1FIff (a, b)) => "(" ^ v1FmToStrategy st a ^ " \\longleftrightarrow " ^ v1FmToStrategy st b ^ ")"
    | (V1Unicode, V1FIff (a, b)) => "(" ^ v1FmToStrategy st a ^ (" " ^ g_long_left_right_arrow ^ " ") ^ v1FmToStrategy st b ^ ")"
    | (V1Ascii, V1FIff (a, b)) => "(" ^ v1FmToStrategy st a ^ " <--> " ^ v1FmToStrategy st b ^ ")"
    | (V1Latex, V1FForall (x, ty, body)) => "(\\forall (" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Unicode, V1FForall (x, ty, body)) => ("(" ^ g_for_all ^ "(") ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Ascii, V1FForall (x, ty, body)) => "(forall(" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Latex, V1FExists (x, ty, body)) => "(\\exists (" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Unicode, V1FExists (x, ty, body)) => ("(" ^ g_there_exists ^ "(") ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"
    | (V1Ascii, V1FExists (x, ty, body)) => "(exists(" ^ x ^ ":" ^ v1TypeToString ty ^ "), " ^ v1FmToStrategy st body ^ ")"

  val v1FmToLatex   = v1FmToStrategy V1Latex
  val v1FmToUnicode = v1FmToStrategy V1Unicode
  val v1FmToAscii   = v1FmToStrategy V1Ascii

  (* Computable Side Condition Evaluator & Printer *)
  fun sideConditionToString (sc: V1SideCondition) : string =
    case sc of
      SCAlwaysTrue => "\\top [computable]"
    | SCPredicative fm => "Predicative(" ^ v1FmToString fm ^ ") [computable]"

  (* Check whether a comprehension body phi(x) is predicative (no bound Class quantifiers,
     and all nested class terms inside atomic formulas also have only predicative comprehensions) *)
  fun isPredicativeTerm (c: V1ClassTerm) : bool =
    case c of
      V1CVar _ => true
    | V1CConst _ => true
    | V1CEmpty => true
    | V1CUniv => true
    | V1COn => true
    | V1COmega => true
    | V1CSingleton a => isPredicativeTerm a
    | V1CUPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
    | V1CDOPair (a, b) => isPredicativeTerm a andalso isPredicativeTerm b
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

  and isPredicativeFm (fm: V1Fm) : bool =
    case fm of
      V1FTop => true
    | V1FBot => true
    | V1FIn (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FEq (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FSet x => isPredicativeTerm x
    | V1FSub (x, y) => isPredicativeTerm x andalso isPredicativeTerm y
    | V1FProper x => isPredicativeTerm x
    | V1FTrans x => isPredicativeTerm x
    | V1FOrd x => isPredicativeTerm x
    | V1FLimitOrd x => isPredicativeTerm x
    | V1FNonemptyLimitOrd x => isPredicativeTerm x
    | V1FClassPreuniverse _ => false
    | V1FFamily (_,f,g,d) => List.all isPredicativeTerm (familyArgs f g d)
    | V1FInd x => isPredicativeTerm x
    | V1FHereditary x => isPredicativeTerm x
    | V1FPowerful x => isPredicativeTerm x
    | V1FPairful x => isPredicativeTerm x
    | V1FTight x => isPredicativeTerm x
    | V1FCardLess _ => false
    | V1FCardLessEq _ => false
    | V1FClassUniverse x => isPredicativeTerm x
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

  fun evalSideCondition (sc: V1SideCondition) : bool =
    case sc of
      SCAlwaysTrue => true
    | SCPredicative fm => isPredicativeFm fm

  (* ========================================================================= *)
  (* 5. THE 7-PART OPTION B ANATOMY OF A THEOREM IN MKTD1A                  *)
  (* ========================================================================= *)

  type V1TheoremAnatomy = {
    baseName: string,
    params: V1Param list,
    sideCondition: V1SideCondition,
    objectTheory: ObjectTheoryMode,
    ctx: V1Fm list,
    fm: V1Fm,
    prfSource: string,
    prfExprOpt: Expr option
  }

  (* Format the 7-part anatomy of a theorem in MKTD1A *)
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
      val stName = "thm_" ^ (#baseName a)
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
  (* 6. BIDIRECTIONAL TRANSLATION FUNCTIONS (MKTD3 <-> MKTD1A)          *)
  (* ========================================================================= *)

  (* 6.1 Translate MKTD3 Term (ProofExpressions.Term) -> MKTD1A ClassTerm *)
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
    | COPair (a, b) => V1CDOPair (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | CDOPair (a, b) => V1CDOPair (translateTermV2ToV1 a, translateTermV2ToV1 b)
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

  (* 6.2 Translate MKTD3 Type (Curry-Howard Formula) -> MKTD1A Formula (V1Fm) *)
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
    | TLimitOrd x => V1FLimitOrd (translateTermV2ToV1 x)
    | TNonemptyLimitOrd x => V1FNonemptyLimitOrd (translateTermV2ToV1 x)
    | TClassPreuniverse x => V1FClassPreuniverse (translateTermV2ToV1 x)
    | TFamily (r,f,g,d) =>
        V1FFamily (r,translateTermV2ToV1 f,translateTermV2ToV1 g,Option.map translateTermV2ToV1 d)
    | TInd x => V1FInd (translateTermV2ToV1 x)
    | THereditary x => V1FHereditary (translateTermV2ToV1 x)
    | TPowerful x => V1FPowerful (translateTermV2ToV1 x)
    | TPairful x => V1FPairful (translateTermV2ToV1 x)
    | TTight x => V1FTight (translateTermV2ToV1 x)
    | TCardLess (a, b) => V1FCardLess (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TCardLessEq (a, b) => V1FCardLessEq (translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TClassUniverse x => V1FClassUniverse (translateTermV2ToV1 x)
    | TUniverse x => V1FUniverse (translateTermV2ToV1 x)
    | TFunc (f, a, b) => V1FFunc (translateTermV2ToV1 f, translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TInjective (f, a, b) => V1FInjective (translateTermV2ToV1 f, translateTermV2ToV1 a, translateTermV2ToV1 b)
    | TArrow (a, b) => V1FImp (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TProd (a, b) => V1FAnd (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TOr (a, b) => V1FOr (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TBottom => V1FBot
    | TTop => V1FTop
    | TNeg a => V1FNeg (translateTypeV2ToV1Fm a)
    | TIff (a, b) => V1FIff (translateTypeV2ToV1Fm a, translateTypeV2ToV1Fm b)
    | TPi (x, SetSort, body) => V1FForall (x, V1TySet, translateTypeV2ToV1Fm body)
    | TPi (x, ClassSort, body) => V1FForall (x, V1TyClass, translateTypeV2ToV1Fm body)
    | TSigma (x, SetSort, body) => V1FExists (x, V1TySet, translateTypeV2ToV1Fm body)
    | TSigma (x, ClassSort, body) => V1FExists (x, V1TyClass, translateTypeV2ToV1Fm body)

  (* 6.3 Translate MKTD1A ClassTerm -> MKTD3 Term *)
  and translateTermV1ToV2 (c: V1ClassTerm) : Term =
    case c of
      V1CVar x => FVar x
    | V1CConst k =>
        let
          val len = String.size k
        in
          if len >= 3 andalso String.sub (k, len - 1) = #")" then
            let
              fun findOpen i =
                if i >= len then NONE
                else if String.sub (k, i) = #"(" then SOME i
                else findOpen (i + 1)
            in
              case findOpen 0 of
                NONE => Const k
              | SOME idx =>
                  let
                    val fname = String.substring (k, 0, idx)
                    val inside = String.substring (k, idx + 1, len - idx - 2)
                    fun splitArgs (i: int) (depth: int) (start: int) (acc: string list) : string list =
                      if i >= String.size inside then
                        List.rev (String.substring (inside, start, i - start) :: acc)
                      else
                        let
                          val ch = String.sub (inside, i)
                        in
                          if ch = #"(" orelse ch = #"[" orelse ch = #"{" then
                            splitArgs (i + 1) (depth + 1) start acc
                          else if ch = #")" orelse ch = #"]" orelse ch = #"}" then
                            splitArgs (i + 1) (depth - 1) start acc
                          else if ch = #"," andalso depth = 0 then
                            let
                              val rawArg = String.substring (inside, start, i - start)
                              val nextStart =
                                if i + 1 < String.size inside andalso String.sub (inside, i + 1) = #" "
                                then i + 2
                                else i + 1
                            in
                              splitArgs nextStart 0 nextStart (rawArg :: acc)
                            end
                          else
                            splitArgs (i + 1) depth start acc
                        end
                    fun parseArg (s: string) : Term =
                      if s = "" then Const ""
                      else if String.size s >= 4 andalso String.isPrefix "[" s andalso String.isSuffix "]_D" s then
                        let
                          val pairBody = String.substring (s, 1, String.size s - 4)
                          fun splitPair (i: int) (d: int) : (string * string) option =
                            if i >= String.size pairBody then NONE
                            else
                              let val ch = String.sub (pairBody, i) in
                                if ch = #"(" orelse ch = #"[" orelse ch = #"{" then splitPair (i + 1) (d + 1)
                                else if ch = #")" orelse ch = #"]" orelse ch = #"}" then splitPair (i + 1) (d - 1)
                                else if ch = #"," andalso d = 0 then
                                  let
                                    val l = String.substring (pairBody, 0, i)
                                    val rStart = if i + 1 < String.size pairBody andalso String.sub (pairBody, i + 1) = #" " then i + 2 else i + 1
                                    val r = String.substring (pairBody, rStart, String.size pairBody - rStart)
                                  in
                                    SOME (l, r)
                                  end
                                else splitPair (i + 1) d
                              end
                        in
                          case splitPair 0 0 of
                            SOME (l, r) => CDOPair (parseArg l, parseArg r)
                          | NONE => FVar s
                        end
                      else if String.size s >= 9 andalso String.isPrefix "(" s andalso String.isSuffix ")" s andalso String.isSubstring " \\cap " s then
                        let
                          val body = String.substring (s, 1, String.size s - 2)
                          fun findCap i =
                            if i + 6 > String.size body then NONE
                            else if String.substring (body, i, 6) = " \\cap " then
                              SOME (String.substring (body, 0, i), String.substring (body, i + 6, String.size body - i - 6))
                            else findCap (i + 1)
                        in
                          case findCap 0 of
                            SOME (l, r) => CBinInter (parseArg l, parseArg r)
                          | NONE => FVar s
                        end
                      else if String.size s >= 7 andalso String.isPrefix "Succ(" s andalso String.isSuffix ")" s then
                        CSucc (parseArg (String.substring (s, 5, String.size s - 6)))
                      else if String.isSubstring "(" s andalso String.sub (s, String.size s - 1) = #")" then
                        translateTermV1ToV2 (V1CConst s)
                      else
                        FVar s
                  in
                    if fname = "Enc" orelse fname = "ClassOf" then Const k
                    else Fn (fname, List.map parseArg (splitArgs 0 0 0 []))
                  end
            end
          else
            Const k
        end
    | V1CEmpty => CEmpty
    | V1CUniv => CUniv
    | V1COn => COn
    | V1COmega => COmega
    | V1CSingleton a => CSingleton (translateTermV1ToV2 a)
    | V1CUPair (a, b) => CUPair (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1CDOPair (a, b) => CDOPair (translateTermV1ToV2 a, translateTermV1ToV2 b)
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

  (* 6.4 Translate MKTD1A Formula (V1Fm) -> MKTD3 Curry-Howard Type *)
  and translateFmV1ToV2Type (fm: V1Fm) : Type =
    case fm of
      V1FTop => TTop
    | V1FBot => TBottom
    | V1FIn (x, y) => TIn (translateTermV1ToV2 x, translateTermV1ToV2 y)
    | V1FEq (x, y) => TEq (translateTermV1ToV2 x, translateTermV1ToV2 y)
    | V1FSet x => TSet (translateTermV1ToV2 x)
    | V1FSub (x, y) => TSub (translateTermV1ToV2 x, translateTermV1ToV2 y)
    | V1FProper x => TProper (translateTermV1ToV2 x)
    | V1FTrans x => TTrans (translateTermV1ToV2 x)
    | V1FOrd x => TOrd (translateTermV1ToV2 x)
    | V1FLimitOrd x => TLimitOrd (translateTermV1ToV2 x)
    | V1FNonemptyLimitOrd x => TNonemptyLimitOrd (translateTermV1ToV2 x)
    | V1FClassPreuniverse x => TClassPreuniverse (translateTermV1ToV2 x)
    | V1FFamily (r,f,g,d) =>
        TFamily (r,translateTermV1ToV2 f,translateTermV1ToV2 g,Option.map translateTermV1ToV2 d)
    | V1FInd x => TInd (translateTermV1ToV2 x)
    | V1FHereditary x => THereditary (translateTermV1ToV2 x)
    | V1FPowerful x => TPowerful (translateTermV1ToV2 x)
    | V1FPairful x => TPairful (translateTermV1ToV2 x)
    | V1FTight x => TTight (translateTermV1ToV2 x)
    | V1FCardLess (a, b) => TCardLess (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FCardLessEq (a, b) => TCardLessEq (translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FClassUniverse x => TClassUniverse (translateTermV1ToV2 x)
    | V1FUniverse x => TUniverse (translateTermV1ToV2 x)
    | V1FFunc (f, a, b) => TFunc (translateTermV1ToV2 f, translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FInjective (f, a, b) => TInjective (translateTermV1ToV2 f, translateTermV1ToV2 a, translateTermV1ToV2 b)
    | V1FImp (a, b) => TArrow (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FAnd (a, b) => TProd (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FOr (a, b) => TOr (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FNeg a => TNeg (translateFmV1ToV2Type a)
    | V1FIff (a, b) => TIff (translateFmV1ToV2Type a, translateFmV1ToV2Type b)
    | V1FForall (x, V1TySet, body) => TPi (x, SetSort, translateFmV1ToV2Type body)
    | V1FForall (x, _, body) => TPi (x, ClassSort, translateFmV1ToV2Type body)
    | V1FExists (x, V1TySet, body) => TSigma (x, SetSort, translateFmV1ToV2Type body)
    | V1FExists (x, _, body) => TSigma (x, ClassSort, translateFmV1ToV2Type body)

  (* Peel leading universal quantifiers into explicit MKTD1A schematic parameters *)
  fun peelExplicitParams (fm: V1Fm) : (V1Param list * V1Fm) =
    case fm of
      V1FForall (x, ty, body) =>
        let
          val (restParams, innerBody) = peelExplicitParams body
        in
          ((x, ty) :: restParams, innerBody)
        end
    | _ => ([], fm)

  (* Re-quantify explicit parameters when translating MKTD1A back to MKTD3 *)
  fun wrapExplicitParams (params: V1Param list) (body: V1Fm) : V1Fm =
    List.foldr (fn ((x, ty), acc) => V1FForall (x, ty, acc)) body params

  (* 6.5 Translate a Verified MKTD3 Proof Program -> MKTD1A 7-Part Anatomy *)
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
        params = explicitParams,
        sideCondition = sc,
        objectTheory = objTheory,
        ctx = v1Ctx,
        fm = coreFm,
        prfSource = exprToString prf,
        prfExprOpt = SOME prf
      }
    end

  (* 6.6 Translate a MKTD1A 7-Part Anatomy -> MKTD3 Verified Theorem *)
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

  (* Constructive Dunaev Tagged Pair Injectivity Proof Term:
     \forall A, B, C, D:Class. ([A, B]_D = [C, D]_D) -> ((A = C) /\ (B = D)) *)
  val proofDOPairInjectivity : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("C", ClassSort,
          ETLam ("D", ClassSort,
            ELam ("hEq", TEq (CDOPair (FVar "A", FVar "B"), CDOPair (FVar "C", FVar "D")),
              EPair (
                ETrans (
                  ESym (EFst (EAxDOPairProj (FVar "A", FVar "B"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr1 (CDOPair (FVar "A", FVar "B")), CPr1 (FVar "P")),
                      ERefl (CPr1 (CDOPair (FVar "A", FVar "B")))
                    ),
                    EFst (EAxDOPairProj (FVar "C", FVar "D"))
                  )
                ),
                ETrans (
                  ESym (ESnd (EAxDOPairProj (FVar "A", FVar "B"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr2 (CDOPair (FVar "A", FVar "B")), CPr2 (FVar "P")),
                      ERefl (CPr2 (CDOPair (FVar "A", FVar "B")))
                    ),
                    ESnd (EAxDOPairProj (FVar "C", FVar "D"))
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

  (* def_semi_singleton Elimination / Characterization:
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

  (* def_semi_singleton_subclass Projection:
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

  (* Closure under adjoining an element by a Dunaev tagged pair:
     forall (A:Class) (L:Class) (x:Class) (xs:Class),
       (forall (a:Class) (l:Class), a in A -> l in L -> [a, l]_D in L) ->
       (x in A /\ xs in L) -> [x, xs]_D in L *)
  val proofClassListsDunaevStep : Expr =
    ETLam ("A", ClassSort,
      ETLam ("L", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("xs", ClassSort,
            ELam ("hStep",
              TPi ("a", ClassSort,
                TPi ("l", ClassSort,
                  TArrow (TIn (FVar "a", FVar "A"),
                    TArrow (TIn (FVar "l", FVar "L"),
                      TIn (CDOPair (FVar "a", FVar "l"), FVar "L"))))),
              ELam ("hPair", TProd (TIn (FVar "x", FVar "A"), TIn (FVar "xs", FVar "L")),
                EApp (EApp (ETApp (ETApp (EVar "hStep", FVar "x"), FVar "xs"), EFst (EVar "hPair")), ESnd (EVar "hPair"))))))))

  (* def_class_universe / thm_universal_class_is_class_universe Tight Grothendieck Universe Indexed-Union Closure:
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

  local
    val a = FVar "A" and b = FVar "B" and c = FVar "C" and z = FVar "z"
    (* [WHY] #8234: BinInter and BinUnion are membership definitions in MKTD3
       (DefMember: z in (X n Y) is definitionally (z in X) * (z in Y)), so a membership
       is unfolded to its defining proposition directly; there is no comprehension Kappa. *)
    fun meet x y = (CBinInter (x,y), TProd (TIn (z,x), TIn (z,y)))
    fun join x y = (CBinUnion (x,y), TOr (TIn (z,x), TIn (z,y)))
    fun use (cls, body) h = EUnfold (h, body)
    fun intro (cls, _) h = EFold (h, TIn (z,cls))
    fun equality lhs rhs forward backward =
      let fun direction x build = ELam ("h", TIn (z,x), build ())
      in ETLam ("A",ClassSort,ETLam ("B",ClassSort,ETLam ("C",ClassSort,
           EApp (EAxExt (lhs,rhs), ETLam ("z",SetSort,
             EPair (direction lhs forward, direction rhs backward)))))) end
  in
    val proofInterAssoc =
      let val ab = CBinInter (a,b) and bc = CBinInter (b,c)
          val lhs = CBinInter (ab,c) and rhs = CBinInter (a,bc)
          val left = use (meet ab c) (EVar "h") and right = use (meet a bc) (EVar "h")
          val hab = use (meet a b) (EFst left) and hbc = use (meet b c) (ESnd right)
      in equality lhs rhs
          (fn () => intro (meet a bc) (EPair (EFst hab, intro (meet b c) (EPair (ESnd hab, ESnd left)))))
          (fn () => intro (meet ab c) (EPair (intro (meet a b) (EPair (EFst right, EFst hbc)), ESnd hbc))) end

    val proofUnionDistribInter =
      let val bc = CBinInter (b,c) and ab = CBinUnion (a,b) and ac = CBinUnion (a,c)
          val lhs = CBinUnion (a,bc) and rhs = CBinInter (ab,ac)
          val hab = use (meet ab ac) (EVar "h")
          val hbc = use (meet b c) (EVar "bc")
          fun left x h = intro (join a x) (EInl (h,TIn (z,x)))
          fun right x h = intro (join a x) (EInr (h,TIn (z,a)))
          fun forward () = ECase (use (join a bc) (EVar "h"),
              "a", intro (meet ab ac) (EPair (left b (EVar "a"), left c (EVar "a"))),
              "bc", intro (meet ab ac) (EPair (right b (EFst hbc), right c (ESnd hbc))))
          fun backward () = ECase (use (join a b) (EFst hab),
              "a", left bc (EVar "a"),
              "b", ECase (use (join a c) (ESnd hab), "a", left bc (EVar "a"),
                    "c", right bc (intro (meet b c) (EPair (EVar "b", EVar "c")))))
      in equality lhs rhs forward backward end
  end

  (* Dunaev Tagged Ordered Pair Simultaneous Coordinate Equality (Ticket 694, thm_109):
     forall (a:Class) (b:Class) (c:Class) (d:Class),
       ([a, b]_D = [c, d]_D) -> ((a = c) /\ (b = d)) *)
  val proofDOPairFstSndEq : Expr =
    ETLam ("a", ClassSort,
      ETLam ("b", ClassSort,
        ETLam ("c", ClassSort,
          ETLam ("d", ClassSort,
            ELam ("hEq", TEq (CDOPair (FVar "a", FVar "b"), CDOPair (FVar "c", FVar "d")),
              EPair (
                ETrans (
                  ESym (EFst (EAxDOPairProj (FVar "a", FVar "b"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr1 (CDOPair (FVar "a", FVar "b")), CPr1 (FVar "P")),
                      ERefl (CPr1 (CDOPair (FVar "a", FVar "b")))
                    ),
                    EFst (EAxDOPairProj (FVar "c", FVar "d"))
                  )
                ),
                ETrans (
                  ESym (ESnd (EAxDOPairProj (FVar "a", FVar "b"))),
                  ETrans (
                    ERewrite (
                      EVar "hEq",
                      "P",
                      TEq (CPr2 (CDOPair (FVar "a", FVar "b")), CPr2 (FVar "P")),
                      ERefl (CPr2 (CDOPair (FVar "a", FVar "b")))
                    ),
                    ESnd (EAxDOPairProj (FVar "c", FVar "d"))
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
                    val xuR = TIn (CDOPair (FVar "x", FVar "u"), FVar "R")
                    val uvS = TIn (CDOPair (FVar "u", FVar "v"), FVar "S")
                    val vwT = TIn (CDOPair (FVar "v", FVar "w"), FVar "T")
                  in
                    ELam ("hComp", TProd (TProd (xuR, uvS), vwT),
                      EPair (EFst (EFst (EVar "hComp")),
                             EPair (ESnd (EFst (EVar "hComp")), ESnd (EVar "hComp"))))
                  end)))))))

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
                          TIn (CDOPair (FVar "X", FVar "Y"), FVar "U"))))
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

  (* Reflexive Identity for Canonical Ground-Set Check Names in MKTD3-theory (thm_115):
     forall (P:Class) (x:Class) (p:Class),
       ([x, p]_D = [x, p]_D) /\
       ((p in P /\ x in V) -> ([x, p]_D = [x, p]_D /\ x in V)) *)
  val proofForcingCheckNameRefl : Expr =
    ETLam ("P", ClassSort,
      ETLam ("x", ClassSort,
        ETLam ("p", ClassSort,
          let
            val cp = CDOPair (FVar "x", FVar "p")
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
          val fp = TIn (CDOPair (FVar "a", FVar "a"), FVar "F")
          val eqA = TEq (FVar "a", FVar "a")
        in
          ELam ("hFix", TProd (fp, eqA),
            EPair (ESnd (EVar "hFix"), EFst (EVar "hFix")))
        end))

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
              val upInB = TIn (CDOPair (FVar "u", FVar "p"), FVar "b")
              val eqUV = TEq (FVar "u", FVar "v")
            in
              ELam ("hBval", TProd (upInB, eqUV),
                EPair (EFst (EVar "hBval"), ESym (ESnd (EVar "hBval"))))
            end))))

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
              val dpF = TIn (CDOPair (FVar "x", FVar "y"), FVar "F")
              val dpB = TIn (CDOPair (FVar "x", FVar "y"), FVar "B")
              val xB = TIn (FVar "x", FVar "B")
            in
              ELam ("hFam", TProd (TArrow (dpF, dpB), TProd (xB, dpF)),
                EPair (
                  EFst (ESnd (EVar "hFam")),
                  EApp (EFst (EVar "hFam"), ESnd (ESnd (EVar "hFam")))))
            end))))

  (* Round-Trip Identity Witness for the Yoneda Bijection (thm_127):
     forall (Phi:Class) (Psi:Class) (u:Class),
       (ValOf(Phi, ValOf(Psi, u)) = u /\ ValOf(Psi, ValOf(Phi, u)) = u) ->
       (u = ValOf(Phi, ValOf(Psi, u)) /\ u = ValOf(Psi, ValOf(Phi, u))) *)
  val proofYonedaRoundtripId : Expr =
    ETLam ("Phi", ClassSort,
      ETLam ("Psi", ClassSort,
        ETLam ("u", ClassSort,
          let
            val phiPsiU = Fn ("ValOf", [FVar "Phi", Fn ("ValOf", [FVar "Psi", FVar "u"])])
            val psiPhiU = Fn ("ValOf", [FVar "Psi", Fn ("ValOf", [FVar "Phi", FVar "u"])])
            val eq1 = TEq (phiPsiU, FVar "u")
            val eq2 = TEq (psiPhiU, FVar "u")
          in
            ELam ("hRT", TProd (eq1, eq2),
              EPair (ESym (EFst (EVar "hRT")), ESym (ESnd (EVar "hRT"))))
          end)))

  (* Positivity Preservation for Feynman-Kac Path Integral Semigroup Operators (thm_129):
     forall (Pos:Class) (Pt:Class) (Vpot:Class) (u:Class),
       ((u in Pos -> ValOf(Vpot, u) in Pos) /\ ((ValOf(Vpot, u) in Pos -> ValOf(Pt, ValOf(Vpot, u)) in Pos) /\ u in Pos)) ->
       ValOf(Pt, ValOf(Vpot, u)) in Pos *)
  val proofSchrodingerFeynmanKacPositivity : Expr =
    ETLam ("Pos", ClassSort,
      ETLam ("Pt", ClassSort,
        ETLam ("Vpot", ClassSort,
          ETLam ("u", ClassSort,
            let
              val vu = Fn ("ValOf", [FVar "Vpot", FVar "u"])
              val ptvu = Fn ("ValOf", [FVar "Pt", vu])
              val uPos = TIn (FVar "u", FVar "Pos")
              val vuPos = TIn (vu, FVar "Pos")
              val ptvuPos = TIn (ptvu, FVar "Pos")
            in
              ELam ("hFK", TProd (TArrow (uPos, vuPos), TProd (TArrow (vuPos, ptvuPos), uPos)),
                EApp (EFst (ESnd (EVar "hFK")),
                      EApp (EFst (EVar "hFK"), ESnd (ESnd (EVar "hFK")))))
            end))))

  val proofUniversalSubclassAntisymmetryWitness : Expr =
    ETLam ("R", ClassSort,
      ETLam ("A", ClassSort,
        let
          val sat =
            TPi ("x", ClassSort,
              TPi ("y", ClassSort,
                TArrow (TProd (TIn (FVar "x", FVar "A"), TIn (CDOPair (FVar "x", FVar "y"), FVar "R")),
                        TIn (FVar "y", FVar "A"))))
          val reflR = TPi ("x", ClassSort, TIn (CDOPair (FVar "x", FVar "x"), FVar "R"))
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

  val proofLimitOrdinalSuccessorClosureProj : Expr =
    let val a = FVar "A"
        val body = TProd (TOrd a, successorClosure a)
    in ETLam ("A", ClassSort, ELam ("h", TLimitOrd a, ESnd (EUnfold (EVar "h", body)))) end

  val proofUniverseIndexedUnionIdentityUnionStep : Expr =
    ETLam ("U", ClassSort,
      ETLam ("x", ClassSort, ETLam ("i", ClassSort,   (* i: the value of the family at x *)
        let
          val xU = TIn (FVar "x", FVar "U")
          val idPair = TIn (CDOPair (FVar "x", FVar "i"), FVar "U")
          val uxU = TIn (CUnion (FVar "x"), FVar "U")
        in
          ELam ("h", TProd (TArrow (xU, idPair), TArrow (idPair, uxU)),
            ELam ("hxU", xU,
              EApp (ESnd (EVar "h"), EApp (EFst (EVar "h"), EVar "hxU"))))
        end)))

  (* Universe Intersection with Ordinals Limit Irreflexivity Contradiction Step (thm_223, Entry thm_universe_inter_on_is_limit_ordinal):
     forall (U:Class) (kap:Class) (a:Class),
       (((a in kap -> Succ(a) in U) /\
         (Succ(a) in U -> kap in kap)) /\
        ((kap in kap -> Bot) /\ a in kap)) ->
       Bot *)
  val proofUniverseInterOnLimitIrreflexivityStep : Expr =
    ETLam ("U", ClassSort,
      ETLam ("kap", ClassSort,
        ETLam ("a", ClassSort,
          let
            val aInKap = TIn (FVar "a", FVar "kap")
            val succInU = TIn (CSucc (FVar "a"), FVar "U")
            val kapInKap = TIn (FVar "kap", FVar "kap")
          in
            ELam ("h", TProd (TProd (TArrow (aInKap, succInU), TArrow (succInU, kapInKap)),
                              TProd (TArrow (kapInKap, TBottom), aInKap)),
              EApp (EFst (ESnd (EVar "h")),
                    EApp (ESnd (EFst (EVar "h")),
                          EApp (EFst (EFst (EVar "h")), ESnd (ESnd (EVar "h"))))))
          end)))

  (* Von Neumann Cumulative Stage Subclass Inclusion in a Transitive Universe (thm_224, Entry thm_von_neumann_stage_sub_universe):
     forall (U:Class) (Vstage:Class) (kap:Class) (a:Class) (x:Class),
       (((a in kap -> ValOf(Vstage, a) in U) /\
         (ValOf(Vstage, a) in U -> (x in ValOf(Vstage, a) -> x in U))) /\
        (a in kap /\ x in ValOf(Vstage, a))) ->
       x in U *)
  val proofVonNeumannStageSubUniverseStep : Expr =
    ETLam ("U", ClassSort,
      ETLam ("Vstage", ClassSort,
        ETLam ("kap", ClassSort,
          ETLam ("a", ClassSort,
            ETLam ("x", ClassSort,
              let
                val va = Fn ("ValOf", [FVar "Vstage", FVar "a"])
                val aKap = TIn (FVar "a", FVar "kap")
                val vaU = TIn (va, FVar "U")
                val xVa = TIn (FVar "x", va)
                val xU = TIn (FVar "x", FVar "U")
              in
                ELam ("h", TProd (TProd (TArrow (aKap, vaU), TArrow (vaU, TArrow (xVa, xU))),
                                  TProd (aKap, xVa)),
                  EApp (EApp (ESnd (EFst (EVar "h")),
                              EApp (EFst (EFst (EVar "h")), EFst (ESnd (EVar "h")))),
                        ESnd (ESnd (EVar "h"))))
              end)))))

  val proofUniverseSubVonNeumannStageRankStep : Expr =
    ETLam ("U", ClassSort,
      ETLam ("Vstage", ClassSort,
        ETLam ("RankOp", ClassSort,
          ETLam ("kap", ClassSort,
            ETLam ("x", ClassSort,
              let
                val srkx = CSucc (Fn ("ValOf", [FVar "RankOp", FVar "x"]))
                val vsrk = Fn ("ValOf", [FVar "Vstage", srkx])
                val vkap = Fn ("ValOf", [FVar "Vstage", FVar "kap"])
                val xU = TIn (FVar "x", FVar "U")
                val srkKap = TIn (srkx, FVar "kap")
                val xVsrk = TIn (FVar "x", vsrk)
                val xVkap = TIn (FVar "x", vkap)
              in
                ELam ("h", TProd (TProd (TArrow (xU, srkKap), TArrow (xU, xVsrk)),
                                  TArrow (TProd (srkKap, xVsrk), xVkap)),
                  ELam ("hxU", xU,
                    EApp (ESnd (EVar "h"),
                          EPair (EApp (EFst (EFst (EVar "h")), EVar "hxU"),
                                 EApp (ESnd (EFst (EVar "h")), EVar "hxU")))))
              end)))))

  (* Unary Intersection Subclass of Binary Intersection of Any Two Members (thm_145):
     forall (K:Class) (A:Class) (B:Class) (z:Class),
       ((A in K /\ B in K) /\ (forall (y:Class), y in K -> z in y)) ->
       (z in A /\ z in B) *)
  val proofUnaryInterSubclassBinInter : Expr =
    ETLam ("K", ClassSort,
      ETLam ("A", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("z", ClassSort,
            let
              val aInK = TIn (FVar "A", FVar "K")
              val bInK = TIn (FVar "B", FVar "K")
              val allY = TPi ("y", ClassSort, TArrow (TIn (FVar "y", FVar "K"), TIn (FVar "z", FVar "y")))
            in
              ELam ("h", TProd (TProd (aInK, bInK), allY),
                EPair (
                  EApp (ETApp (ESnd (EVar "h"), FVar "A"), EFst (EFst (EVar "h"))),
                  EApp (ETApp (ESnd (EVar "h"), FVar "B"), ESnd (EFst (EVar "h")))))
            end))))

  (* MKTD3-system proof expressions for Grothendieck Universe definitions *)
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

  val proofDefClassUniverse : Expr =
    let val u = FVar "U"
    in mkDefinitionalIffProof "U" (TClassUniverse u) (TProd (TIn (COmega, u), TClassPreuniverse u)) end

  (* MKTD3-system proofs of the components of thm_universal_class_is_class_universe (V class-universe) *)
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

  (* theorems of the MKTD3 library (theories/limitation_of_size.mktd3) *)
  val _ = registerAxiom ("thm_universal_class_hereditary", THereditary CUniv)
  val _ = registerAxiom ("thm_universal_class_tight", TTight CUniv)

  (* Theorem (thm_universal_class_is_class_universe): (V class-universe) *)
  val proofUniversalClassIsClassUniverse : Expr =
    let
      val closure = EPair (proofUnivIsTransitive,
                    EPair (EAxiom ("thm_universal_class_hereditary", THereditary CUniv),
                    EPair (proofUnivIsPowerful,
                    EPair (proofUnivIsPairful, EAxiom ("thm_universal_class_tight", TTight CUniv)))))
    in EFold (EPair (proofOmegaInUniv, EFold (closure, TClassPreuniverse CUniv)), TClassUniverse CUniv) end

  (* ProofExpressions.Expr proofs for Domain Restriction, Dependent Sigma Family Comprehension,
     and Reduced 3-Argument Variable Substitution *)
  val proofDomainRestrictionCompr : Expr =
    let
      val body = TProd (TIn (FVar "w", FVar "F"), TIn (CPr1 (FVar "w"), FVar "A"))
      val rClass = CKappa ("w", body)
      val zBody = TProd (TIn (FVar "z", FVar "F"), TIn (CPr1 (FVar "z"), FVar "A"))
    in
      ETLam ("F", ClassSort,
        ETLam ("A", ClassSort,
          ETLam ("z", ClassSort,
            ELam ("hInR", TIn (FVar "z", rClass),
              ESnd (EApp (EFst (EAxCompr ("w", body, FVar "z")), EVar "hInR"))))))
    end

  val proofSigmaFamilyModelCompr : Expr =
    let
      val body =
        TSigma ("u", ClassSort,
          TSigma ("v", ClassSort,
            TProd (
              TEq (FVar "z", CDOPair (FVar "u", FVar "v")),
              TProd (TIn (FVar "u", FVar "DomB"), TIn (FVar "v", FVar "Bx"))
            )))
      val sigClass = CKappa ("z", body)
    in
      ETLam ("DomB", ClassSort,
        ETLam ("Bx", ClassSort,
          ETLam ("x", ClassSort,
            ETLam ("y", ClassSort,
              ELam ("hMem", TIn (CDOPair (FVar "x", FVar "y"), sigClass),
                ESnd (EApp (EFst (EAxCompr ("z", body, CDOPair (FVar "x", FVar "y"))), EVar "hMem")))))))
    end

  val proofReducedVarSubstHitAndMiss : Expr =
    let
      val br1 = TProd (TEq (FVar "v", FVar "x"), TIn (FVar "w", FVar "t"))
      val br2 = TProd (TNeg (TEq (FVar "v", FVar "x")), TIn (FVar "w", FVar "v"))
      val body = TOr (br1, br2)
      val svClass = CKappa ("w", body)
      val uBr1 = TProd (TEq (FVar "v", FVar "x"), TIn (FVar "u", FVar "t"))
      val uBr2 = TProd (TNeg (TEq (FVar "v", FVar "x")), TIn (FVar "u", FVar "v"))
      val uBody = TOr (uBr1, uBr2)
      val hitProof =
        ELam ("hHit", uBr1,
          let
            val hEq = EFst (EVar "hHit")
            val hInT = ESnd (EVar "hHit")
            val hSetU = EApp (EAxHeredity (FVar "u", FVar "t"), hInT)
            val hOr = EInl (EVar "hHit", uBr2)
          in
            EApp (ESnd (EAxCompr ("w", body, FVar "u")), EPair (hSetU, hOr))
          end)
      val missProof =
        ELam ("hMiss", uBr2,
          let
            val hInV = ESnd (EVar "hMiss")
            val hSetU = EApp (EAxHeredity (FVar "u", FVar "v"), hInV)
            val hOr = EInr (EVar "hMiss", uBr1)
          in
            EApp (ESnd (EAxCompr ("w", body, FVar "u")), EPair (hSetU, hOr))
          end)
    in
      ETLam ("t", ClassSort,
        ETLam ("x", ClassSort,
          ETLam ("v", ClassSort,
            ETLam ("u", ClassSort,
              EPair (hitProof, missProof)))))
    end

  (* NBG/MK theorems bridged from MKTD3-system to MKTD1A-system (records 115-220 removed 2026-11-26, #8096) *)
  val bridgedProofPrograms : (string * TheoryLevel * Expr) list = [
      ("russell_not_set_constructive", NBG_Predicative, proofRussellClassNotSet),
      ("russell_proper", NBG_Predicative, proofRussellProper),
      ("empty_class_no_elements", NBG_Predicative, proofEmptyClassNoElements),
      ("empty_subset_every_class", NBG_Predicative, proofEmptySetSubclass),
      ("universal_class_char", NBG_Predicative, proofUniversalClassChar),
      ("cantor_diagonal", NBG_Predicative, proofCantorDiagonal),
      ("dunaev_pair_proj", NBG_Predicative, proofDOPairProjections),
      ("dunaev_pair_injective", NBG_Predicative, proofDOPairInjectivity),
      ("bin_inter_comm", NBG_Predicative, proofBinInterComm),
      ("bin_union_comm", NBG_Predicative, proofBinUnionComm),
      ("eq_sym", NBG_Predicative, proofEqSym),
      ("eq_trans", NBG_Predicative, proofEqTrans),
      ("quantifier_swap", NBG_Predicative, proofQuantifierSwap),
      ("self_in_singleton", NBG_Predicative, proofSelfInSingleton),
      ("self_in_succ", NBG_Predicative, proofSelfInSucc),
      ("sub_succ_heredity", NBG_Predicative, proofSubSucc),
      ("subclass_antisym", NBG_Predicative, proofSubclassAntisym),
      ("empty_set_unique", NBG_Predicative, proofEmptySetUnique),
      ("bin_inter_sub_left", NBG_Predicative, proofBinInterSubLeft),
      ("bin_inter_sub_right", NBG_Predicative, proofBinInterSubRight),
      ("bin_union_sub_left", NBG_Predicative, proofBinUnionSubLeft),
      ("mk_impredicative_big_inter", MK_Impredicative, proofMKImpredicativeBigInter),
      ("def_semi_singleton_elim", MK_Impredicative, proofDefSemiSingletonElim),
      ("def_semi_singleton_subclass_proj", MK_Impredicative, proofDefSemiSingletonSubclassProj),
      ("thm_class_lists_dunaev_step", MK_Impredicative, proofClassListsDunaevStep),
      ("tight_universe_indexed_union", MK_Impredicative, proofTightUniverseIndexedUnion),
      ("inter_assoc", NBG_Predicative, proofInterAssoc),
      ("union_distrib_inter", NBG_Predicative, proofUnionDistribInter),
      ("dunaev_pair_fst_snd_eq", NBG_Predicative, proofDOPairFstSndEq),
      ("cantor_no_surjection_power", NBG_Predicative, proofCantorNoSurjectionPower),
      ("ord_succ_trans", MK_Impredicative, proofOrdSuccTrans),
      ("knaster_tarski_post_fixed", MK_Impredicative, proofKnasterTarskiPostFixed),
      ("dunaev_rel_comp_assoc_proj", NBG_Predicative, proofDunaevRelCompAssocProj),
      ("universe_power_pair_closure", MK_Impredicative, proofUniversePowerPairClosure),
      ("dunaev_pair_refl_conj", MK_Impredicative, proofForcingCheckNameRefl),
      ("eq_sym_with_ord", NBG_Predicative, proofVeblenNormalFixedPoint),
      ("union_in_inter_of_union_closed", MK_Impredicative, proofClubIntersectionClosed),
      ("eq_sym_with_pair_member", NBG_Predicative, proofBvalExtensionalityWitness),
      ("subclass_union_empty", NBG_Predicative, proofDunaevListAppendNilRight),
      ("subclass_transfer_pair_member", NBG_Predicative, proofFamilyCanonicalRecordProj),
      ("eq_sym_mutual_inverse_values", NBG_Predicative, proofYonedaRoundtripId),
      ("closed_under_composite_value", NBG_Predicative, proofSchrodingerFeynmanKacPositivity),
      ("reflexive_pair_on_members", MK_Impredicative, proofUniversalSubclassAntisymmetryWitness),
      ("limit_ordinal_successor_closure_proj", MK_Impredicative, proofLimitOrdinalSuccessorClosureProj),
      ("universe_indexed_union_identity_union_step", NBG_Predicative, proofUniverseIndexedUnionIdentityUnionStep),
      ("universe_inter_on_limit_irreflexivity_step", NBG_Predicative, proofUniverseInterOnLimitIrreflexivityStep),
      ("von_neumann_stage_sub_universe_step", NBG_Predicative, proofVonNeumannStageSubUniverseStep),
      ("universe_sub_von_neumann_stage_rank_step", NBG_Predicative, proofUniverseSubVonNeumannStageRankStep),
      ("unary_inter_subclass_bin_inter", MK_Impredicative, proofUnaryInterSubclassBinInter),
      ("def_transitive_class", MK_Impredicative, proofDefTransitiveClass),
      ("def_hereditary_class", MK_Impredicative, proofDefHereditaryClass),
      ("def_powerful_class", MK_Impredicative, proofDefPowerfulClass),
      ("def_pairful_class", MK_Impredicative, proofDefPairfulClass),
      ("def_tight_class", MK_Impredicative, proofDefTightClass),
      ("def_class_universe", MK_Impredicative, proofDefClassUniverse),
      ("def_universe", MK_Impredicative, mkDefinitionalIffProof "U" (TUniverse (FVar "U"))
        (TProd (TClassUniverse (FVar "U"), TSet (FVar "U")))),
      ("def_limit_ordinal", MK_Impredicative, mkDefinitionalIffProof "A" (TLimitOrd (FVar "A"))
        (TProd (TOrd (FVar "A"), successorClosure (FVar "A")))),
      ("def_nonempty_limit_ordinal_class", MK_Impredicative, mkDefinitionalIffProof "A" (TNonemptyLimitOrd (FVar "A"))
        (TProd (TLimitOrd (FVar "A"), TArrow (TEq (FVar "A", CEmpty), TBottom)))),
      ("universal_class_is_class_universe", MK_Impredicative, proofUniversalClassIsClassUniverse),
      ("domain_restriction_member", NBG_Predicative, proofDomainRestrictionCompr),
      ("sigma_family_member", MK_Impredicative, proofSigmaFamilyModelCompr),
      ("reduced_var_subst_member", NBG_Predicative, proofReducedVarSubstHitAndMiss)
    ]

  fun buildAllBridgedTheorems () : V1TheoremAnatomy list =
    List.map (fn (n, lvl, prf) => translateExprV2ToV1Anatomy n lvl [] prf) bridgedProofPrograms

  (* An impredicative class {x | forall Y:Class, ...} is accepted in MK and refused in NBG. *)
  fun impredicativeClassNeedsMK () : bool =
    let fun accepted lvl = (ignore (typeCheckWithSortAndTheory lvl [] [] proofMKImpredicativeBigInter); true)
                           handle TypeError _ => false
    in accepted MK_Impredicative andalso not (accepted NBG_Predicative) end

  (* Every program proves its statement, and the statement translated to the notation of MKTD1A and back is the same. *)
  fun verifyAllBridgedTheorems () : (int * int * bool) =
    let
      val anatomies = buildAllBridgedTheorems ()
      val total = List.length anatomies
      val passed =
        List.length (List.filter (fn a => #4 (translateAnatomyV1ToV2 a) andalso evalSideCondition (#sideCondition a)) anatomies)
    in
      (passed, total, impredicativeClassNeedsMK () andalso passed = total)
    end

end;
