(**
  set_theory_prover/program/mktd3/library/nbg_choice_theorems.ML
  Global Choice (Hilbert Epsilon) and Definite Description Theorems in NBG.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-636).
**)

structure NBGChoiceTheorems =
struct

  open ProofExpressions
  open ProofExpressionTactics

  (* Theorem: Global Choice selects a set element from any non-empty class *)
  (* forall A:Class. forall z:Class. z in A -> (isSet(eps x. x in A) /\ (eps x. x in A) in A) *)
  val proofChoiceFromNonEmptyClass : Expr =
    introAllVars [("A", ClassSort), ("z", ClassSort)]
      (ELam ("hzInA", TIn (FVar "z", FVar "A"),
        let
          val exWitness = EPack (FVar "z", EVar "hzInA", TSigma ("x", SetSort, TIn (FVar "x", FVar "A")))
        in
          EApp (EAxGlobalChoice ("x", TIn (FVar "x", FVar "A")), exWitness)
        end))

  (* Theorem: Global Choice on singleton equality is the identical element *)
  (* forall a:Class. isSet(a) -> (eps x. x = a) = a *)
  (* [WHY] eps chooses among sets: for a proper class a no set equals a, so isSet(a) is needed. *)
  val proofSingletonChoiceEq : Expr =
    ETLam ("a", ClassSort,
      ELam ("hSetA", TSet (FVar "a"),
        let
          val exWitness = EPack (FVar "a", ERefl (FVar "a"), TSigma ("x", SetSort, TEq (FVar "x", FVar "a")))
        in
          ESnd (EApp (EAxGlobalChoice ("x", TEq (FVar "x", FVar "a")), exWitness))
        end))

end;
