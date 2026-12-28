(**
  set_theory_prover/program/mktd3/library/nbg_ordinal_properties.ML
  Empty Class Transitivity & Infinity Axiom Omega Properties in NBG.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-638).
**)

structure NBGOrdinalProperties =
struct

  open ProofExpressions
  open ProofExpressionTactics

  (* Theorem: Empty Class is Transitive: Tr(0) *)
  val proofEmptyIsTransitive : Expr =
    let
      val body =
        ETLam ("y", ClassSort,
          ELam ("hyInEmpty", TIn (FVar "y", CEmpty),
            ETLam ("z", ClassSort,
              ELam ("hzInY", TIn (FVar "z", FVar "y"),
                EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "y"), EVar "hyInEmpty"), TIn (FVar "z", CEmpty))))))
    in
      EFold (body, TTrans CEmpty)
    end

  (* Theorem: Omega is a Set: isSet(omega) *)
  val proofOmegaIsSet : Expr = EFst EAxInfinity

  (* Theorem: Empty set is an element of omega: 0 in omega *)
  val proofZeroInOmega : Expr =
    let
      val indUnfolded =
        EUnfold (ESnd EAxInfinity,
          TProd (
            TIn (CEmpty, COmega),
            TPi ("y", ClassSort, TArrow (TIn (FVar "y", COmega), TIn (CSucc (FVar "y"), COmega)))
          ))
    in
      EFst indUnfolded
    end

  (* Theorem: Omega is closed under successor: forall y:Class. y in omega -> Succ(y) in omega *)
  val proofOmegaSuccClosed : Expr =
    let
      val indUnfolded =
        EUnfold (ESnd EAxInfinity,
          TProd (
            TIn (CEmpty, COmega),
            TPi ("y", ClassSort, TArrow (TIn (FVar "y", COmega), TIn (CSucc (FVar "y"), COmega)))
          ))
    in
      ESnd indUnfolded
    end

  (* Theorem: Successor Preserves Transitivity:                                *)
  (*   forall x:Class. Tr(x) -> Tr({ u | u in x \/ u = x })                    *)
  (*   Core von Neumann ordinal lemma: any transitive class has a transitive successor.*)
  val proofSuccPreservesTrans : Expr =
    let
      val phi = TOr (TIn (FVar "u", FVar "x"), TEq (FVar "u", FVar "x"))
      val sX = CKappa ("u", phi)
    in
      ETLam ("x", ClassSort,
        ELam ("hTrX", TTrans (FVar "x"),
          let
            val trUnfolded =
              EUnfold (EVar "hTrX",
                TPi ("_y", ClassSort,
                  TArrow (TIn (FVar "_y", FVar "x"),
                    TPi ("_z", ClassSort,
                      TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", FVar "x"))))))

            val subSuccInst = ETApp (proofSubSucc, FVar "x")

            val body =
              ETLam ("_y", ClassSort,
                ELam ("hyInSucc", TIn (FVar "_y", sX),
                  let
                    val comprY = EAxCompr ("u", phi, FVar "_y")
                    val unpackY = EApp (EFst comprY, EVar "hyInSucc")
                    val disjY = ESnd unpackY

                    val branchIn =
                      ELam ("hYInX", TIn (FVar "_y", FVar "x"),
                        let
                          val ySubX = EApp (ETApp (trUnfolded, FVar "_y"), EVar "hYInX")
                        in
                          ETLam ("_z", ClassSort,
                            ELam ("hZInY", TIn (FVar "_z", FVar "_y"),
                              let
                                val zInX = EApp (ETApp (ySubX, FVar "_z"), EVar "hZInY")
                              in
                                EApp (ETApp (subSuccInst, FVar "_z"), zInX)
                              end))
                        end)

                    val branchEq =
                      ELam ("hYEqX", TEq (FVar "_y", FVar "x"),
                        ETLam ("_z", ClassSort,
                          ELam ("hZInY", TIn (FVar "_z", FVar "_y"),
                            let
                              val zInX = ERewrite (EVar "hYEqX", "c", TIn (FVar "_z", FVar "c"), EVar "hZInY")
                            in
                              EApp (ETApp (subSuccInst, FVar "_z"), zInX)
                            end)))
                  in
                    ECase (disjY, "hYInX", EApp (branchIn, EVar "hYInX"), "hYEqX", EApp (branchEq, EVar "hYEqX"))
                  end))
          in
            EFold (body, TTrans sX)
          end))
    end

end;
