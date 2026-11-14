(**
  set_theory_prover/program/nbg_quat_stage3.ML
  Stage III of the Obelisk Architecture:
  2-Stage Stabilized Quotation (<<...>>) & Antiquotation ([[...]]) with Tarski Metalevel Stratification.
  Architected & Implemented by Gemini 4 Argon.

  MATHEMATICAL DESIGN (Georgy Dunaev's Quat Stabilization + Tarski Hierarchy):
  1. Why 2 Stages (`Term`/`Type` at Stage 1 and `QTerm`/`QFm` at Stage 2) Suffice:
     In SML, naive infinite tower types require polymorphic recursion and cannot be
     compiled. In Dunaev's Quat calculus, quotation stabilizes at Stage 2 (`TermTerm` /
     `QTerm` & `QFm`) because nested quotations <<<<phi>>>> encode as syntactic constructor
     terms inside Stage 2, and antiquotations [[...]] splice Stage 1 terms/formulas into
     Stage 2 templates with capture-avoiding binder renaming.
  2. Tarski Metalevel Stratification (`Tau < Fau < Qau < Wau`):
     Unstratified truth/reflection `Holds(Tau, <<phi>>)` inside `Tau` produces the Liar
     contradiction `L <-> ~Holds(Tau, <<L>>)`.
     `ensureStratified ambientTh qfm` enforces `level(targetTh) < level(ambientTh)` on
     every `QHolds(targetTh, innerQFm)`, statically blocking self-referential paradoxes
     while allowing `Fau` (meta-theory, level 1) to state and verify schemas over `Tau`
     (object NBG theory, level 0).
**)

structure NBGQuatStage3 =
struct

  open NBGCompiler

  (* Tarski Hierarchy of Theories: Tau (0) < Fau (1) < Qau (2) < Wau (3) *)
  datatype TheoryId =
      Tau   (* Level 0: Object-level NBG / MK Set & Class Theory *)
    | Fau   (* Level 1: First meta-theory reasoning about Tau formulas & proofs *)
    | Qau   (* Level 2: Meta-meta-theory reasoning about Fau *)
    | Wau   (* Level 3: Reflection omega-tower guard *)

  fun levelOfTheory (th: TheoryId) : int =
    case th of
      Tau => 0
    | Fau => 1
    | Qau => 2
    | Wau => 3

  fun theoryToString (th: TheoryId) : string =
    case th of
      Tau => "Tau(0)"
    | Fau => "Fau(1)"
    | Qau => "Qau(2)"
    | Wau => "Wau(3)"

  exception StratificationError of string
  exception QuotationError of string

  (* Stage 2 Quoted Terms (`QTerm`) and Quoted Formulas (`QFm`) *)
  datatype QTerm =
      QConst of string
    | QVar of string
    | QAntiTerm of string                    (* [[name]]_term: antiquoted term hole *)
    | QDirectTerm of Term                    (* [[t]]: direct splice of Stage 1 Term *)
    | QEmpty
    | QUniv
    | QSingleton of QTerm
    | QUPair of QTerm * QTerm
    | QDunaevPair of QTerm * QTerm
    | QPr1 of QTerm
    | QPr2 of QTerm
    | QBinUnion of QTerm * QTerm
    | QBinInter of QTerm * QTerm
    | QPower of QTerm
    | QSucc of QTerm
    | QKappa of string * QFm                 (* <<{ x | phi(x) }>> *)
    | QEps of string * QFm                   (* <<eps x. phi(x)>> *)
    | QQuoteFm of QFm                        (* Nested quote <<<<phi>>>> stabilized at Stage 2 *)

  and QFm =
      QIn of QTerm * QTerm
    | QEq of QTerm * QTerm
    | QSet of QTerm
    | QSub of QTerm * QTerm
    | QProper of QTerm
    | QArrow of QFm * QFm
    | QProd of QFm * QFm
    | QSum of QFm * QFm
    | QBottom
    | QTop
    | QNeg of QFm
    | QIff of QFm * QFm
    | QPi of string * Sort * QFm
    | QSigma of string * Sort * QFm
    | QAntiFm of string                      (* [[name]]_fm: antiquoted formula hole *)
    | QDirectFm of Type                      (* [[phi]]: direct splice of Stage 1 Type *)
    | QHolds of TheoryId * QFm               (* Holds(th, <<phi>>): stratified truth predicate *)

  type MetaEnv = {
    termEnv: (string * Term) list,
    fmEnv: (string * Type) list
  }

  val emptyMetaEnv : MetaEnv = { termEnv = [], fmEnv = [] }

  fun lookupTermEnv (env: MetaEnv, k: string) : Term =
    case List.find (fn (name, _) => name = k) (#termEnv env) of
      SOME (_, t) => t
    | NONE => raise QuotationError ("Unbound antiquoted term hole: [[" ^ k ^ "]]")

  fun lookupFmEnv (env: MetaEnv, k: string) : Type =
    case List.find (fn (name, _) => name = k) (#fmEnv env) of
      SOME (_, ty) => ty
    | NONE => raise QuotationError ("Unbound antiquoted formula hole: [[" ^ k ^ "]]")

  (* ========================================================================= *)
  (* Tarski Metalevel Stratification Checker                                   *)
  (* ========================================================================= *)

  fun checkStratificationTerm (ambient: TheoryId) (qt: QTerm) : bool =
    case qt of
      QConst _ => true
    | QVar _ => true
    | QAntiTerm _ => true
    | QDirectTerm _ => true
    | QEmpty => true
    | QUniv => true
    | QSingleton a => checkStratificationTerm ambient a
    | QUPair (a, b) => checkStratificationTerm ambient a andalso checkStratificationTerm ambient b
    | QDunaevPair (a, b) => checkStratificationTerm ambient a andalso checkStratificationTerm ambient b
    | QPr1 a => checkStratificationTerm ambient a
    | QPr2 a => checkStratificationTerm ambient a
    | QBinUnion (a, b) => checkStratificationTerm ambient a andalso checkStratificationTerm ambient b
    | QBinInter (a, b) => checkStratificationTerm ambient a andalso checkStratificationTerm ambient b
    | QPower a => checkStratificationTerm ambient a
    | QSucc a => checkStratificationTerm ambient a
    | QKappa (_, qphi) => checkStratification ambient qphi
    | QEps (_, qphi) => checkStratification ambient qphi
    | QQuoteFm qphi => checkStratification ambient qphi

  and checkStratification (ambient: TheoryId) (qfm: QFm) : bool =
    case qfm of
      QIn (a, b) => checkStratificationTerm ambient a andalso checkStratificationTerm ambient b
    | QEq (a, b) => checkStratificationTerm ambient a andalso checkStratificationTerm ambient b
    | QSet a => checkStratificationTerm ambient a
    | QSub (a, b) => checkStratificationTerm ambient a andalso checkStratificationTerm ambient b
    | QProper a => checkStratificationTerm ambient a
    | QArrow (a, b) => checkStratification ambient a andalso checkStratification ambient b
    | QProd (a, b) => checkStratification ambient a andalso checkStratification ambient b
    | QSum (a, b) => checkStratification ambient a andalso checkStratification ambient b
    | QBottom => true
    | QTop => true
    | QNeg a => checkStratification ambient a
    | QIff (a, b) => checkStratification ambient a andalso checkStratification ambient b
    | QPi (_, _, body) => checkStratification ambient body
    | QSigma (_, _, body) => checkStratification ambient body
    | QAntiFm _ => true
    | QDirectFm _ => true
    | QHolds (targetTh, innerQFm) =>
        (levelOfTheory targetTh < levelOfTheory ambient) andalso
        checkStratification targetTh innerQFm

  fun ensureStratified (ambient: TheoryId) (qfm: QFm) : unit =
    if checkStratification ambient qfm then ()
    else raise StratificationError
      ("Tarski stratification violation in ambient theory " ^ theoryToString ambient ^
       ": Holds(target, <<phi>>) requires level(target) < level(ambient) to prevent Liar paradox")

  (* ========================================================================= *)
  (* 2-Stage Stabilized Quotation Reflection & Antiquotation Splicing          *)
  (* ========================================================================= *)

  (* Reflects a Stage 1 Term into its Goedel/syntactic representation in Stage 1 *)
  fun reflectStage1Term (t: Term) : Term =
    case t of
      Const c => Fn ("QuoteConst", [Const c])
    | FVar x => Fn ("QuoteVar", [Const x])
    | BVar i => Fn ("QuoteBVar", [Const (Int.toString i)])
    | CEmpty => Fn ("QuoteEmpty", [])
    | CUniv => Fn ("QuoteUniv", [])
    | CSingleton a => Fn ("QuoteSingleton", [reflectStage1Term a])
    | CUPair (a, b) => Fn ("QuoteUPair", [reflectStage1Term a, reflectStage1Term b])
    | CDunaevPair (a, b) => Fn ("QuoteDunaevPair", [reflectStage1Term a, reflectStage1Term b])
    | other => Fn ("QuoteTerm", [other])

  (* Reflects a Stage 1 Type (Formula) as a first-class Stage 1 Term code *)
  fun reflectStage1Type (ty: Type) : Term =
    case ty of
      TIn (a, b) => Fn ("QuoteIn", [reflectStage1Term a, reflectStage1Term b])
    | TEq (a, b) => Fn ("QuoteEq", [reflectStage1Term a, reflectStage1Term b])
    | TSet a => Fn ("QuoteSet", [reflectStage1Term a])
    | TSub (a, b) => Fn ("QuoteSub", [reflectStage1Term a, reflectStage1Term b])
    | TProper a => Fn ("QuoteProper", [reflectStage1Term a])
    | TArrow (a, b) => Fn ("QuoteArrow", [reflectStage1Type a, reflectStage1Type b])
    | TProd (a, b) => Fn ("QuoteProd", [reflectStage1Type a, reflectStage1Type b])
    | TSum (a, b) => Fn ("QuoteSum", [reflectStage1Type a, reflectStage1Type b])
    | TBottom => Fn ("QuoteBottom", [])
    | TTop => Fn ("QuoteTop", [])
    | TNeg a => Fn ("QuoteNeg", [reflectStage1Type a])
    | TIff (a, b) => Fn ("QuoteIff", [reflectStage1Type a, reflectStage1Type b])
    | TPi (x, s, body) => Fn ("QuotePi", [Const x, Const (sortToString s), reflectStage1Type body])
    | TSigma (x, s, body) => Fn ("QuoteSigma", [Const x, Const (sortToString s), reflectStage1Type body])
    | _ => Fn ("QuoteProp", [])

  (* Collect all free Stage 1 variables introduced by antiquotations in env *)
  fun envFreeVars (env: MetaEnv) : string list =
    let
      val tVars = List.foldl (fn ((_, t), acc) => unionVars (freeVarsTerm t) acc) [] (#termEnv env)
      val fVars = List.foldl (fn ((_, ty), acc) => unionVars (freeVarsType ty) acc) tVars (#fmEnv env)
    in
      fVars
    end

  (* Rename quoted object variable QVar oldName -> QVar newName inside Stage 2 *)
  (* without touching antiquoted holes QAntiTerm / QAntiFm!                    *)
  fun renameQVarTerm (oldName: string) (newName: string) (qt: QTerm) : QTerm =
    case qt of
      QConst c => QConst c
    | QVar x => if x = oldName then QVar newName else QVar x
    | QAntiTerm h => QAntiTerm h
    | QDirectTerm t => QDirectTerm t
    | QEmpty => QEmpty
    | QUniv => QUniv
    | QSingleton a => QSingleton (renameQVarTerm oldName newName a)
    | QUPair (a, b) => QUPair (renameQVarTerm oldName newName a, renameQVarTerm oldName newName b)
    | QDunaevPair (a, b) => QDunaevPair (renameQVarTerm oldName newName a, renameQVarTerm oldName newName b)
    | QPr1 a => QPr1 (renameQVarTerm oldName newName a)
    | QPr2 a => QPr2 (renameQVarTerm oldName newName a)
    | QBinUnion (a, b) => QBinUnion (renameQVarTerm oldName newName a, renameQVarTerm oldName newName b)
    | QBinInter (a, b) => QBinInter (renameQVarTerm oldName newName a, renameQVarTerm oldName newName b)
    | QPower a => QPower (renameQVarTerm oldName newName a)
    | QSucc a => QSucc (renameQVarTerm oldName newName a)
    | QKappa (y, qphi) =>
        if y = oldName then QKappa (y, qphi)
        else QKappa (y, renameQVarFm oldName newName qphi)
    | QEps (y, qphi) =>
        if y = oldName then QEps (y, qphi)
        else QEps (y, renameQVarFm oldName newName qphi)
    | QQuoteFm qphi => QQuoteFm (renameQVarFm oldName newName qphi)

  and renameQVarFm (oldName: string) (newName: string) (qfm: QFm) : QFm =
    case qfm of
      QIn (a, b) => QIn (renameQVarTerm oldName newName a, renameQVarTerm oldName newName b)
    | QEq (a, b) => QEq (renameQVarTerm oldName newName a, renameQVarTerm oldName newName b)
    | QSet a => QSet (renameQVarTerm oldName newName a)
    | QSub (a, b) => QSub (renameQVarTerm oldName newName a, renameQVarTerm oldName newName b)
    | QProper a => QProper (renameQVarTerm oldName newName a)
    | QArrow (a, b) => QArrow (renameQVarFm oldName newName a, renameQVarFm oldName newName b)
    | QProd (a, b) => QProd (renameQVarFm oldName newName a, renameQVarFm oldName newName b)
    | QSum (a, b) => QSum (renameQVarFm oldName newName a, renameQVarFm oldName newName b)
    | QBottom => QBottom
    | QTop => QTop
    | QNeg a => QNeg (renameQVarFm oldName newName a)
    | QIff (a, b) => QIff (renameQVarFm oldName newName a, renameQVarFm oldName newName b)
    | QPi (y, s, body) =>
        if y = oldName then QPi (y, s, body)
        else QPi (y, s, renameQVarFm oldName newName body)
    | QSigma (y, s, body) =>
        if y = oldName then QSigma (y, s, body)
        else QSigma (y, s, renameQVarFm oldName newName body)
    | QAntiFm h => QAntiFm h
    | QDirectFm ty => QDirectFm ty
    | QHolds (th, inner) => QHolds (th, renameQVarFm oldName newName inner)

  (* Evaluate/splice a Stage 2 Quoted Term (`QTerm`) into a Stage 1 `Term` *)
  fun evalQuoteTerm (ambient: TheoryId) (env: MetaEnv) (qt: QTerm) : Term =
    case qt of
      QConst c => Const c
    | QVar x => FVar x
    | QAntiTerm hole => lookupTermEnv (env, hole)
    | QDirectTerm t => t
    | QEmpty => CEmpty
    | QUniv => CUniv
    | QSingleton a => CSingleton (evalQuoteTerm ambient env a)
    | QUPair (a, b) => CUPair (evalQuoteTerm ambient env a, evalQuoteTerm ambient env b)
    | QDunaevPair (a, b) => CDunaevPair (evalQuoteTerm ambient env a, evalQuoteTerm ambient env b)
    | QPr1 a => CPr1 (evalQuoteTerm ambient env a)
    | QPr2 a => CPr2 (evalQuoteTerm ambient env a)
    | QBinUnion (a, b) => CBinUnion (evalQuoteTerm ambient env a, evalQuoteTerm ambient env b)
    | QBinInter (a, b) => CBinInter (evalQuoteTerm ambient env a, evalQuoteTerm ambient env b)
    | QPower a => CPower (evalQuoteTerm ambient env a)
    | QSucc a => CSucc (evalQuoteTerm ambient env a)
    | QKappa (x, qphi) =>
        let
          val avoid = envFreeVars env
          val (binder, qphi') =
            if member x avoid then
              let val z = freshVar x avoid
              in (z, renameQVarFm x z qphi) end
            else (x, qphi)
          val bodyTy = evalQuoteFm ambient env qphi'
        in
          CKappa (binder, bodyTy)
        end
    | QEps (x, qphi) =>
        let
          val avoid = envFreeVars env
          val (binder, qphi') =
            if member x avoid then
              let val z = freshVar x avoid
              in (z, renameQVarFm x z qphi) end
            else (x, qphi)
          val bodyTy = evalQuoteFm ambient env qphi'
        in
          CEps (binder, bodyTy)
        end
    | QQuoteFm qphi =>
        let
          val stage1Ty = evalQuoteFm ambient env qphi
        in
          reflectStage1Type stage1Ty
        end

  (* Evaluate/splice a Stage 2 Quoted Formula (`QFm`) into a Stage 1 `Type` *)
  and evalQuoteFm (ambient: TheoryId) (env: MetaEnv) (qfm: QFm) : Type =
    let
      val _ = ensureStratified ambient qfm
    in
      case qfm of
        QIn (a, b) => TIn (evalQuoteTerm ambient env a, evalQuoteTerm ambient env b)
      | QEq (a, b) => TEq (evalQuoteTerm ambient env a, evalQuoteTerm ambient env b)
      | QSet a => TSet (evalQuoteTerm ambient env a)
      | QSub (a, b) => TSub (evalQuoteTerm ambient env a, evalQuoteTerm ambient env b)
      | QProper a => TProper (evalQuoteTerm ambient env a)
      | QArrow (a, b) => TArrow (evalQuoteFm ambient env a, evalQuoteFm ambient env b)
      | QProd (a, b) => TProd (evalQuoteFm ambient env a, evalQuoteFm ambient env b)
      | QSum (a, b) => TSum (evalQuoteFm ambient env a, evalQuoteFm ambient env b)
      | QBottom => TBottom
      | QTop => TTop
      | QNeg a => TNeg (evalQuoteFm ambient env a)
      | QIff (a, b) => TIff (evalQuoteFm ambient env a, evalQuoteFm ambient env b)
      | QPi (x, s, body) =>
          let
            val avoid = envFreeVars env
            val (binder, body') =
              if member x avoid then
                let val z = freshVar x avoid
                in (z, renameQVarFm x z body) end
              else (x, body)
          in
            TPi (binder, s, evalQuoteFm ambient env body')
          end
      | QSigma (x, s, body) =>
          let
            val avoid = envFreeVars env
            val (binder, body') =
              if member x avoid then
                let val z = freshVar x avoid
                in (z, renameQVarFm x z body) end
              else (x, body)
          in
            TSigma (binder, s, evalQuoteFm ambient env body')
          end
      | QAntiFm hole => lookupFmEnv (env, hole)
      | QDirectFm ty => ty
      | QHolds (targetTh, innerQFm) =>
          let
            val innerTy = evalQuoteFm targetTh env innerQFm
            val codeTerm = reflectStage1Type innerTy
            val truthClass = Const ("TruthClass_" ^ theoryToString targetTh)
          in
            TIn (codeTerm, truthClass)
          end
    end

  (* ========================================================================= *)
  (* Meta-Level Proof Schemas & Verified Splicing into Stage 1 NBGCompiler     *)
  (* ========================================================================= *)

  (* 1. Quoted Schema for Separation / Generalized Russell Subclass Theorem:   *)
  (*    For any class [[A]], let R_A = <<{ x | x in [[A]] /\ (x in x -> _|_) }>>. *)
  (*    Then <<(Set(R_A) /\ R_A in [[A]]) -> _|_>>!                             *)
  fun quotedSeparationRussellFormula (holeA: string) : QFm =
    let
      val qBody = QProd (QIn (QVar "x", QAntiTerm holeA), QArrow (QIn (QVar "x", QVar "x"), QBottom))
      val qRA = QKappa ("x", qBody)
    in
      QArrow (QProd (QSet qRA, QIn (qRA, QAntiTerm holeA)), QBottom)
    end

  fun instantiateSeparationRussellProof (ambient: TheoryId) (classA: Term) : Expr * Type =
    let
      val env = { termEnv = [("A", classA)], fmEnv = [] }
      val targetTy = evalQuoteFm ambient env (quotedSeparationRussellFormula "A")
      (* Avoid variable capture if "x" is free in classA *)
      val xVar = freshVar "x" (freeVarsTerm classA)
      val bodyPhi = TProd (TIn (FVar xVar, classA), TArrow (TIn (FVar xVar, FVar xVar), TBottom))
      val rA = CKappa (xVar, bodyPhi)
      val rInR = TIn (rA, rA)
      val notRInR = TArrow (rInR, TBottom)
      val compr = EAxCompr (xVar, bodyPhi, rA)
      val hypTy = TProd (TSet rA, TIn (rA, classA))
      (* Under h : Set(rA) /\ rA in A: *)
      val fwd =
        ELam ("hInR", rInR,
          ESnd (ESnd (EApp (EFst compr, EVar "hInR"))))
      val bwd =
        ELam ("hNotInR", notRInR,
          EApp (ESnd compr,
            EPair (
              EFst (EVar "h"),
              EPair (ESnd (EVar "h"), EVar "hNotInR")
            )))
      val prf =
        ELam ("h", hypTy,
          EApp (proofNoFixedPointNegIff rInR, EPair (fwd, bwd)))
      val checkedTy = typeCheck [] prf
    in
      if convType (checkedTy, targetTy) then (prf, checkedTy)
      else raise QuotationError ("Schema proof type mismatch:\n  Expected: " ^
                                 typeToString targetTy ^ "\n  Actual:   " ^
                                 typeToString checkedTy)
    end

  (* 2. Quoted Schema for Law of Excluded Middle over any Antiquoted Formula [[P]] *)
  val quotedLEMSchema : QFm =
    QSum (QAntiFm "P", QArrow (QAntiFm "P", QBottom))

  fun instantiateLEMSchema (ambient: TheoryId) (phi: Type) : Expr * Type =
    let
      val env = { termEnv = [], fmEnv = [("P", phi)] }
      val targetTy = evalQuoteFm ambient env quotedLEMSchema
      val prf = ELEM phi
      val checkedTy = typeCheck [] prf
    in
      if convType (checkedTy, targetTy) then (prf, checkedTy)
      else raise QuotationError "LEM schema instantiation mismatch"
    end

  (* 3. Quoted Schema for Contraposition over Antiquoted Formulas [[A]], [[B]] *)
  val quotedContrapositionSchema : QFm =
    QArrow (
      QArrow (QAntiFm "A", QAntiFm "B"),
      QArrow (QArrow (QAntiFm "B", QBottom), QArrow (QAntiFm "A", QBottom))
    )

  fun instantiateContrapositionSchema (ambient: TheoryId) (tyA: Type) (tyB: Type) : Expr * Type =
    let
      val env = { termEnv = [], fmEnv = [("A", tyA), ("B", tyB)] }
      val targetTy = evalQuoteFm ambient env quotedContrapositionSchema
      val prf =
        ELam ("f", TArrow (tyA, tyB),
          ELam ("notB", TArrow (tyB, TBottom),
            ELam ("a", tyA,
              EApp (EVar "notB", EApp (EVar "f", EVar "a")))))
      val checkedTy = typeCheck [] prf
    in
      if convType (checkedTy, targetTy) then (prf, checkedTy)
      else raise QuotationError "Contraposition schema instantiation mismatch"
    end

  (* 4. Quoted Schema for Binary Intersection Commutativity over [[A]], [[B]], [[z]] *)
  val quotedBinaryInterSchema : QFm =
    QArrow (
      QIn (QAntiTerm "z", QKappa ("x", QProd (QIn (QVar "x", QAntiTerm "A"), QIn (QVar "x", QAntiTerm "B")))),
      QIn (QAntiTerm "z", QKappa ("x", QProd (QIn (QVar "x", QAntiTerm "B"), QIn (QVar "x", QAntiTerm "A"))))
    )

  fun instantiateBinaryInterSchema (ambient: TheoryId) (classA: Term) (classB: Term) (termZ: Term) : Expr * Type =
    let
      val env = { termEnv = [("A", classA), ("B", classB), ("z", termZ)], fmEnv = [] }
      val targetTy = evalQuoteFm ambient env quotedBinaryInterSchema
      val prf = ETApp (ETApp (ETApp (proofBinInterComm, classA), classB), termZ)
      val checkedTy = typeCheck [] prf
    in
      if convType (checkedTy, targetTy) then (prf, checkedTy)
      else raise QuotationError "BinaryInter schema instantiation mismatch"
    end

end;
