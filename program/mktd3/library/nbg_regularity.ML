(**
  set_theory_prover/program/mktd3/library/nbg_regularity.ML
  No Self-Membership & Foundation/Regularity Axiom Applications in NBG.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-629).
**)

structure NBGRegularity =
struct

  open ProofExpressions
  open ProofExpressionTactics

  (* Theorem: No Self-Membership (isSet(a) -> ~(a in a)) *)
  (* Derived purely constructively by instantiating EAxFoundation on { u | u = a } *)
  val proofNoSelfMembership : Expr =
    ETLam ("a", ClassSort,
      ELam ("hSetA", TSet (FVar "a"),
        ELam ("hInAA", TIn (FVar "a", FVar "a"),
          let
            val eqPhi = TEq (FVar "u", FVar "a")
            val singA = CKappa ("u", eqPhi)
            val prfAinSing = EApp (ESnd (EAxCompr ("u", eqPhi, FVar "a")), EPair (EVar "hSetA", ERefl (FVar "a")))
            val exNonEmpty = EPack (FVar "a", prfAinSing, TSigma ("x", SetSort, TIn (FVar "x", singA)))
            val exDisjoint = EApp (EAxFoundation singA, exNonEmpty)
            val prfYeqA = ESnd (EApp (EFst (EAxCompr ("u", eqPhi, FVar "y")), EFst (EVar "hMin")))
            val prfAeqY = ESym prfYeqA
            val prfAinY = ERewrite (prfAeqY, "v", TIn (FVar "a", FVar "v"), EVar "hInAA")
          in
            EUnpack (exDisjoint, "y", "hMin",
              EApp (ETApp (ESnd (EVar "hMin"), FVar "a"), EPair (prfAinY, prfAinSing)))
          end)))

  (* Theorem: No Membership 2-Cycle: (isSet(a) /\ isSet(b)) -> ~ (a in b /\ b in a) *)
  (* Derived constructively by instantiating EAxFoundation on { u | u = a \/ u = b } *)
  val proofNoTwoCycle : Expr =
    introAllVars [("a", ClassSort), ("b", ClassSort)]
      (ELam ("hSets", TProd (TSet (FVar "a"), TSet (FVar "b")),
        ELam ("hCycle", TProd (TIn (FVar "a", FVar "b"), TIn (FVar "b", FVar "a")),
          let
            val pairPhi = TOr (TEq (FVar "u", FVar "a"), TEq (FVar "u", FVar "b"))
            val upAB = CKappa ("u", pairPhi)
            val prfAinUp =
              EApp (ESnd (EAxCompr ("u", pairPhi, FVar "a")),
                EPair (EFst (EVar "hSets"), EInl (ERefl (FVar "a"), TEq (FVar "a", FVar "b"))))
            val prfBinUp =
              EApp (ESnd (EAxCompr ("u", pairPhi, FVar "b")),
                EPair (ESnd (EVar "hSets"), EInr (ERefl (FVar "b"), TEq (FVar "b", FVar "a"))))
            val exNonEmpty = EPack (FVar "a", prfAinUp, TSigma ("x", SetSort, TIn (FVar "x", upAB)))
            val exDisjoint = EApp (EAxFoundation upAB, exNonEmpty)
            val yOr = ESnd (EApp (EFst (EAxCompr ("u", pairPhi, FVar "y")), EFst (EVar "hMin")))
            val branchA =
              let
                val prfBinY = ERewrite (ESym (EVar "hYeqA"), "v", TIn (FVar "b", FVar "v"), ESnd (EVar "hCycle"))
              in
                EApp (ETApp (ESnd (EVar "hMin"), FVar "b"), EPair (prfBinY, prfBinUp))
              end
            val branchB =
              let
                val prfAinY = ERewrite (ESym (EVar "hYeqB"), "v", TIn (FVar "a", FVar "v"), EFst (EVar "hCycle"))
              in
                EApp (ETApp (ESnd (EVar "hMin"), FVar "a"), EPair (prfAinY, prfAinUp))
              end
          in
            EUnpack (exDisjoint, "y", "hMin",
              ECase (yOr, "hYeqA", branchA, "hYeqB", branchB))
          end)))

  (* Theorem: Universal Class Non-Sethood (TKT-436)                            *)
  (*   forall V:Class. V = { x | Top } -> isSet(V) -> _|_                        *)
  (*   Deduces that the Universal Class is strictly a proper class by combining *)
  (*   the Universal Class Characterization and Foundation (No Self-Membership).*)
  val proofUniversalClassNotSet : Expr =
    ETLam ("V", ClassSort,
      ELam ("hDefV", TEq (FVar "V", CKappa ("x", TTop)),
        ELam ("hSetV", TSet (FVar "V"),
          let
            val V_term = FVar "V"
            val charV = ETApp (proofUniversalClassChar, V_term)
            val bwd = ESnd charV
            val vInUniv = EApp (bwd, EVar "hSetV")
            val vInV = ERewrite (ESym (EVar "hDefV"), "c", TIn (V_term, FVar "c"), vInUniv)
            val noSelfV = ETApp (proofNoSelfMembership, V_term)
            val notVInV = EApp (noSelfV, EVar "hSetV")
          in
            EApp (notVInV, vInV)
          end)))

  (* Theorem: Unconditional Membership Irreflexivity (via Heredity + Foundation) *)
  (*   forall a:Class. a in a -> _|_                                             *)
  val proofMembershipIrrefl : Expr =
    ETLam ("a", ClassSort,
      ELam ("hInAA", TIn (FVar "a", FVar "a"),
        let
          val hSetA = EApp (EAxHeredity (FVar "a", FVar "a"), EVar "hInAA")
          val notInAA = EApp (ETApp (proofNoSelfMembership, FVar "a"), hSetA)
        in
          EApp (notInAA, EVar "hInAA")
        end))

  (* Theorem: Unconditional Membership Asymmetry (via Heredity + Foundation)     *)
  (*   forall a:Class. forall b:Class. a in b -> b in a -> _|_                   *)
  val proofMembershipAsym : Expr =
    introAllVars [("a", ClassSort), ("b", ClassSort)]
      (ELam ("hInAB", TIn (FVar "a", FVar "b"),
        ELam ("hInBA", TIn (FVar "b", FVar "a"),
          let
            val hSetA = EApp (EAxHeredity (FVar "a", FVar "b"), EVar "hInAB")
            val hSetB = EApp (EAxHeredity (FVar "b", FVar "a"), EVar "hInBA")
            val no2 = ETApp (ETApp (proofNoTwoCycle, FVar "a"), FVar "b")
          in
            EApp (EApp (no2, EPair (hSetA, hSetB)), EPair (EVar "hInAB", EVar "hInBA"))
          end)))

end;
