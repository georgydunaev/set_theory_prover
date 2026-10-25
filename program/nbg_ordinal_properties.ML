(**
  set_theory_prover/program/nbg_ordinal_properties.ML
  Empty Class Transitivity & Infinity Axiom Omega Properties in NBG.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-638).
**)

structure NBGOrdinalProperties =
struct

  open NBGCompiler
  open NBGTactics

  (* Theorem: Empty Class is Transitive: Tr(0) *)
  val proofEmptyIsTransitive : Expr =
    let
      val body =
        ETLam ("y", SetSort,
          ELam ("hyInEmpty", TIn (FVar "y", CEmpty),
            ETLam ("z", ClassSort,
              ELam ("hzInY", TIn (FVar "z", FVar "y"),
                EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "y"), EVar "hyInEmpty"), TIn (FVar "z", CEmpty))))))
    in
      EFold (body, TTrans CEmpty)
    end

  (* Theorem: Omega is a Set: Set(omega) *)
  val proofOmegaIsSet : Expr = EFst EAxInfinity

  (* Theorem: Empty set is an element of omega: 0 in omega *)
  val proofZeroInOmega : Expr =
    let
      val indUnfolded =
        EUnfold (ESnd EAxInfinity,
          TProd (
            TIn (CEmpty, COmega),
            TPi ("y", SetSort, TArrow (TIn (FVar "y", COmega), TIn (CSucc (FVar "y"), COmega)))
          ))
    in
      EFst indUnfolded
    end

  (* Theorem: Omega is closed under successor: forall y:Set. y in omega -> Succ(y) in omega *)
  val proofOmegaSuccClosed : Expr =
    let
      val indUnfolded =
        EUnfold (ESnd EAxInfinity,
          TProd (
            TIn (CEmpty, COmega),
            TPi ("y", SetSort, TArrow (TIn (FVar "y", COmega), TIn (CSucc (FVar "y"), COmega)))
          ))
    in
      ESnd indUnfolded
    end

end;
