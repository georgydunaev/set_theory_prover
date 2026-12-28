(**
  set_theory_prover/program/mktd3/library/nbg_quat_ext.ML
  Stage III Quotation & Antiquotation Meta-Schemas: Equality & Syllogism.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-630).
**)

structure NBGQuatExt =
struct

  open ProofExpressions
  open NBGQuatStage3

  (* Guard ensuring meta-schemas are only instantiated in meta-theories Fau, Qau, Wau *)
  fun ensureMetaTheory (ambient: TheoryId) : unit =
    if levelOfTheory ambient <= levelOfTheory Tau
    then raise StratificationError "Meta-schema instantiation requires ambient meta-theory strictly higher than Tau"
    else ()

  (* 1. Quoted Schema for Equality Reflexivity: << [[t]] = [[t]] >> *)
  val quotedEqReflSchema : QFm =
    QEq (QAntiTerm "t", QAntiTerm "t")

  fun instantiateEqReflSchema (ambient: TheoryId) (t: Term) : Expr * Type =
    let
      val _ = ensureMetaTheory ambient
      val env = { termEnv = [("t", t)], fmEnv = [] }
      val targetTy = evalQuoteFm ambient env quotedEqReflSchema
      val prf = ERefl t
      val checkedTy = typeCheck [] prf
    in
      if convType (checkedTy, targetTy) then (prf, checkedTy)
      else raise QuotationError "EqRefl schema instantiation mismatch"
    end

  (* 2. Quoted Schema for Equality Symmetry: << [[t1]] = [[t2]] -> [[t2]] = [[t1]] >> *)
  val quotedEqSymSchema : QFm =
    QArrow (
      QEq (QAntiTerm "t1", QAntiTerm "t2"),
      QEq (QAntiTerm "t2", QAntiTerm "t1")
    )

  fun instantiateEqSymSchema (ambient: TheoryId) (t1: Term) (t2: Term) : Expr * Type =
    let
      val _ = ensureMetaTheory ambient
      val env = { termEnv = [("t1", t1), ("t2", t2)], fmEnv = [] }
      val targetTy = evalQuoteFm ambient env quotedEqSymSchema
      val prf = ELam ("h", TEq (t1, t2), ESym (EVar "h"))
      val checkedTy = typeCheck [] prf
    in
      if convType (checkedTy, targetTy) then (prf, checkedTy)
      else raise QuotationError "EqSym schema instantiation mismatch"
    end

  (* 3. Quoted Schema for Hypothetical Syllogism: << ([[A]] -> [[B]]) -> (([[B]] -> [[C]]) -> ([[A]] -> [[C]])) >> *)
  val quotedSyllogismSchema : QFm =
    QArrow (
      QArrow (QAntiFm "A", QAntiFm "B"),
      QArrow (
        QArrow (QAntiFm "B", QAntiFm "C"),
        QArrow (QAntiFm "A", QAntiFm "C")
      )
    )

  fun instantiateSyllogismSchema (ambient: TheoryId) (tyA: Type) (tyB: Type) (tyC: Type) : Expr * Type =
    let
      val _ = ensureMetaTheory ambient
      val env = { termEnv = [], fmEnv = [("A", tyA), ("B", tyB), ("C", tyC)] }
      val targetTy = evalQuoteFm ambient env quotedSyllogismSchema
      val prf =
        ELam ("f", TArrow (tyA, tyB),
          ELam ("g", TArrow (tyB, tyC),
            ELam ("x", tyA,
              EApp (EVar "g", EApp (EVar "f", EVar "x")))))
      val checkedTy = typeCheck [] prf
    in
      if convType (checkedTy, targetTy) then (prf, checkedTy)
      else raise QuotationError "Syllogism schema instantiation mismatch"
    end

end;
