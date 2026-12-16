(**
  set_theory_prover/program/mktd3/nbg/nbg_power_theorems.ML
  Power Class (CPower) Self-Membership & Subclass Elimination Theorems.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-628).
**)

structure NBGPowerTheorems =
struct

  open NBGCompiler
  open NBGTactics

  (* Theorem: Reflexivity of Subclass *)
  (* forall A:Class. A c= A *)
  val proofSubRefl : Expr =
    ETLam ("A", ClassSort,
      EFold (
        ETLam ("z", ClassSort, ELam ("hz", TIn (FVar "z", FVar "A"), EVar "hz")),
        TSub (FVar "A", FVar "A")
      ))

  (* Theorem: Singleton elimination *)
  (* forall x:Class. forall u:Class. u in { v | v = x } -> u = x *)
  val proofSingletonElimEq : Expr =
    introAllVars [("x", ClassSort), ("u", ClassSort)]
      (ELam ("hInSing", TIn (FVar "u", CSingleton (FVar "x")),
        let
          val eqPhi = TEq (FVar "v", FVar "x")
          val singX = CKappa ("v", eqPhi)
          val unIn = EUnfold (EVar "hInSing", TIn (FVar "u", singX))
          val comprU = EAxCompr ("v", eqPhi, FVar "u")
          val unpacked = EApp (EFst comprU, unIn)
        in
          ESnd unpacked
        end))

  (* Theorem: Set is member of its power class *)
  (* forall A:Class. Set(A) -> A in P(A) *)
  (* Note: in MK_Impredicative mode because CPower definition quantifies over ClassSort *)
  val proofSelfInPower : Expr =
    ETLam ("A", ClassSort,
      ELam ("hSetA", TSet (FVar "A"),
        let
          val subPhi = TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "u"), TIn (FVar "z", FVar "A")))
          val powKappa = CKappa ("u", subPhi)
          val subAA = EUnfold (ETApp (proofSubRefl, FVar "A"), TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TIn (FVar "z", FVar "A"))))
          val comprA = EAxCompr ("u", subPhi, FVar "A")
          val inKappa = EApp (ESnd comprA, EPair (EVar "hSetA", subAA))
        in
          EFold (inKappa, TIn (FVar "A", CPower (FVar "A")))
        end))

  (* Theorem: Power class elimination *)
  (* forall A:Class. forall u:Class. u in P(A) -> u c= A *)
  val proofPowerElimSub : Expr =
    introAllVars [("A", ClassSort), ("u", ClassSort)]
      (ELam ("hInPow", TIn (FVar "u", CPower (FVar "A")),
        let
          val subPhi = TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "v"), TIn (FVar "z", FVar "A")))
          val powKappa = CKappa ("v", subPhi)
          val unIn = EUnfold (EVar "hInPow", TIn (FVar "u", powKappa))
          val comprU = EAxCompr ("v", subPhi, FVar "u")
          val unpacked = EApp (EFst comprU, unIn)
        in
          EFold (ESnd unpacked, TSub (FVar "u", FVar "A"))
        end))

  (* Theorem: Power class introduction from sethood and subclass *)
  (* forall A:Class. forall u:Class. (Set(u) /\ u c= A) -> u in P(A) *)
  val proofPowerIntroSub : Expr =
    introAllVars [("A", ClassSort), ("u", ClassSort)]
      (ELam ("hSetSub", TProd (TSet (FVar "u"), TSub (FVar "u", FVar "A")),
        let
          val subPhi = TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "v"), TIn (FVar "z", FVar "A")))
          val unSub = EUnfold (ESnd (EVar "hSetSub"), TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "u"), TIn (FVar "z", FVar "A"))))
          val comprU = EAxCompr ("v", subPhi, FVar "u")
          val inKappa = EApp (ESnd comprU, EPair (EFst (EVar "hSetSub"), unSub))
        in
          EFold (inKappa, TIn (FVar "u", CPower (FVar "A")))
        end))

  (* Theorem: Empty set is an element of every power class *)
  (* forall A:Class. Set(0) -> 0 in P(A) *)
  val proofEmptyInPower : Expr =
    ETLam ("A", ClassSort,
      ELam ("hSet0", TSet CEmpty,
        let
          val subPhi = TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "v"), TIn (FVar "z", FVar "A")))
          val sub0A =
            ETLam ("z", ClassSort,
              ELam ("hzIn0", TIn (FVar "z", CEmpty),
                EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "z"), EVar "hzIn0"), TIn (FVar "z", FVar "A"))))
          val compr0 = EAxCompr ("v", subPhi, CEmpty)
          val inKappa = EApp (ESnd compr0, EPair (EVar "hSet0", sub0A))
        in
          EFold (inKappa, TIn (CEmpty, CPower (FVar "A")))
        end))

end;
