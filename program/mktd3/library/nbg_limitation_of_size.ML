(**
  set_theory_prover/program/mktd3/library/nbg_limitation_of_size.ML
  Von Neumann's Axiom of Limitation of Size & Russell Injection Theorems.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-637).
**)

structure NBGLimitationOfSize =
struct

  open ProofExpressions
  open ProofExpressionTactics

  (* Theorem: Von Neumann's Theorem for Russell Class: *)
  (* The Russell class R = { x | x notin x } injects the Universal Class V: exists F. Injective(F, V, R) *)
  val proofRussellInjectsUniv : Expr =
    let
      val rClass = CKappa ("x", TArrow (TIn (FVar "x", FVar "x"), TBottom))
      val prfProperR = EFold (proofRussellClassNotSet, TProper rClass)
      val fwdR =
        EFst (EUnfold (EAxLimitationOfSize rClass,
          TProd (
            TArrow (TProper rClass, TSigma ("_F", ClassSort, TInjective (FVar "_F", CUniv, rClass))),
            TArrow (TSigma ("_F", ClassSort, TInjective (FVar "_F", CUniv, rClass)), TProper rClass)
          )))
    in
      EApp (fwdR, prfProperR)
    end

  (* Theorem: Converse Limitation of Size: Any class into which V injects cannot be a set *)
  (* forall X:Class. (exists F:Class. Injective(F, V, X)) -> (isSet(X) -> _|_) *)
  val proofUnivInjectionImpliesNotSet : Expr =
    ETLam ("X", ClassSort,
      ELam ("hInj", TSigma ("F", ClassSort, TInjective (FVar "F", CUniv, FVar "X")),
        let
          val losX = EAxLimitationOfSize (FVar "X")
          val unfoldedLos =
            EUnfold (losX,
              TProd (
                TArrow (TProper (FVar "X"), TSigma ("F", ClassSort, TInjective (FVar "F", CUniv, FVar "X"))),
                TArrow (TSigma ("F", ClassSort, TInjective (FVar "F", CUniv, FVar "X")), TProper (FVar "X"))
              ))
          val prfProperX = EApp (ESnd unfoldedLos, EVar "hInj")
        in
          EUnfold (prfProperX, TArrow (TSet (FVar "X"), TBottom))
        end))

end;
