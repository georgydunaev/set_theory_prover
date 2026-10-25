(**
  set_theory_prover/program/nbg_regularity.ML
  No Self-Membership & Foundation/Regularity Axiom Applications in NBG.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-629).
**)

structure NBGRegularity =
struct

  open NBGCompiler
  open NBGTactics

  (* Theorem: No Self-Membership (Set(a) -> ~(a in a)) *)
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

end;
