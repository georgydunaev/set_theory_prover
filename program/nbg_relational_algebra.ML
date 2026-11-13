(**
  set_theory_prover/program/nbg_relational_algebra.ML
  Morse-Kelley Class Relations Algebra & Dunaev Tagged Pair Operations.
  Architected & Implemented by Antigravity (Tickets TKT-027, TKT-028).

  All proofs are written in the portable SML'97 core subset (CakeML & Poly/ML
  compatible, zero raw non-ASCII bytes) and verified by
  NBGCompiler.typeCheckWithTheory NBGCompiler.MK_Impredicative [].
**)

structure NBGRelationalAlgebra =
struct

  open NBGCompiler
  open NBGTactics
  open NBGFunctions

  (* ========================================================================= *)
  (* 1. Relational Term Constructors for Morse-Kelley Classes                  *)
  (* ========================================================================= *)

  (* Helper to construct Dunaev Tagged Ordered Pairs [A, B]_D *)
  fun mkDunaevPair (a: Term, b: Term) : Term =
    CDunaevPair (a, b)

  (* Relational Restriction R \u21be A:
     R \u21be A = { p | exists u:Class. exists v:Class. ([u, v]_D in R /\ u in A) /\ p = [u, v]_D }
  *)
  fun mkRelRestrict (r: Term, a: Term) : Term =
    let
      val avoid = unionVars (freeVarsTerm r) (freeVarsTerm a)
      val p = freshVar "p" avoid
      val u = freshVar "u" (p :: avoid)
      val v = freshVar "v" (u :: p :: avoid)
    in
      CKappa (p,
        TSigma (u, ClassSort,
          TSigma (v, ClassSort,
            TProd (
              TProd (TIn (CDunaevPair (FVar u, FVar v), r), TIn (FVar u, a)),
              TEq (FVar p, CDunaevPair (FVar u, FVar v))
            ))))
    end

  (* Relational Image R[A]:
     R[A] = { y | exists x:Class. [x, y]_D in R /\ x in A }
  *)
  fun mkRelImage (r: Term, a: Term) : Term =
    let
      val avoid = unionVars (freeVarsTerm r) (freeVarsTerm a)
      val y = freshVar "y" avoid
      val x = freshVar "x" (y :: avoid)
    in
      CKappa (y,
        TSigma (x, ClassSort,
          TProd (
            TIn (CDunaevPair (FVar x, FVar y), r),
            TIn (FVar x, a)
          )))
    end

  (* ========================================================================= *)
  (* 2. Ticket TKT-027: Morse-Kelley Class Relations Algebra Theorems          *)
  (* ========================================================================= *)

  (* 2.1 Converse Introduction:
     forall R:Class. forall u:Class. forall v:Class.
       Set([u, v]_D) -> [v, u]_D in R -> [u, v]_D in mkConverseRel(R)
  *)
  val proofConverseIntro : Expr =
    introAllVars [("R", ClassSort), ("u_0", ClassSort), ("v_0", ClassSort)]
      (let
        val uv = mkDunaevPair (FVar "u_0", FVar "v_0")
        val vu = mkDunaevPair (FVar "v_0", FVar "u_0")
        val convKappa = mkConverseRel (FVar "R")
        val CKappa (pVar, convPhi) = convKappa
        val expectedPhi = substTermInType pVar uv convPhi
        val TSigma (uVar, _, bodyU) = expectedPhi
        val TSigma (vVar, _, innerType) = bodyU
        val compr = EAxCompr (pVar, convPhi, uv)
      in
        ELam ("hSetUV", TSet uv,
          ELam ("hVUinR", TIn (vu, FVar "R"),
            let
              val innerPair = EPair (EVar "hVUinR", ERefl uv)
              val witV = EPack (FVar "v_0", innerPair, substTermInType uVar (FVar "u_0") bodyU)
              val witU = EPack (FVar "u_0", witV, expectedPhi)
              val setAndWit = EPair (EVar "hSetUV", witU)
              val inKappa = EApp (EIffElimR compr, setAndWit)
            in
              inKappa
            end))
      end)

  (* 2.2 Converse Pair Elimination:
     forall R:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkConverseRel(R) -> [v, u]_D in R
  *)
  val proofConversePairElim : Expr =
    introAllVars [("R", ClassSort), ("u_0", ClassSort), ("v_0", ClassSort)]
      (let
        val uv = mkDunaevPair (FVar "u_0", FVar "v_0")
        val convKappa = mkConverseRel (FVar "R")
        val CKappa (pVar, convPhi) = convKappa
        val expectedPhi = substTermInType pVar uv convPhi
        val TSigma (uVar, _, bodyU) = expectedPhi
        val TSigma (vVar, _, innerType) = bodyU
        val compr = EAxCompr (pVar, convPhi, uv)
      in
        ELam ("hInConv", TIn (uv, convKappa),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInConv")
            val existsU = ESnd unpacked
          in
            EUnpack (existsU, "u_wit", "hU",
              EUnpack (EVar "hU", "v_wit", "hV",
                let
                  val uTerm = FVar "u_wit"
                  val vTerm = FVar "v_wit"
                  val hypV = EVar "hV"
                  val inR = EFst hypV
                  val eqP = ESnd hypV
                  val inj = ETApp (ETApp (ETApp (ETApp (proofDunaevPairInjectivity, FVar "u_0"), FVar "v_0"), uTerm), vTerm)
                  val eqUV = EApp (inj, eqP)
                  val eqU = EFst eqUV
                  val eqV = ESnd eqUV
                  val eqVU = EApp (elimAllVars proofDunaevPairCongruence [vTerm, FVar "v_0", uTerm, FVar "u_0"],
                                   EPair (ESym eqV, ESym eqU))
                  val inVU = ERewrite (eqVU, "p", TIn (FVar "p", FVar "R"), inR)
                in
                  inVU
                end))
          end)
      end)

  (* 2.3 Relational Restriction Pair Introduction:
     forall R:Class. forall A:Class. forall u:Class. forall v:Class.
       Set([u, v]_D) -> [u, v]_D in R -> u in A -> [u, v]_D in mkRelRestrict(R, A)
  *)
  val proofRestrictPairIntro : Expr =
    introAllVars [("R", ClassSort), ("A", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (let
        val uv = mkDunaevPair (FVar "u", FVar "v")
        val restKappa = mkRelRestrict (FVar "R", FVar "A")
        val CKappa (pVarRest, restPhi) = restKappa
        val expectedRestPhi = substTermInType pVarRest uv restPhi
        val TSigma (uVarRest, _, bodyURest) = expectedRestPhi
        val TSigma (vVarRest, _, innerTypeRest) = bodyURest
        val compr = EAxCompr (pVarRest, restPhi, uv)
      in
        ELam ("hSetUV", TSet uv,
          ELam ("hUVinR", TIn (uv, FVar "R"),
            ELam ("hUinA", TIn (FVar "u", FVar "A"),
              let
                val innerProd = EPair (EPair (EVar "hUVinR", EVar "hUinA"), ERefl uv)
                val witV = EPack (FVar "v", innerProd, substTermInType uVarRest (FVar "u") bodyURest)
                val witU = EPack (FVar "u", witV, expectedRestPhi)
                val setAndWit = EPair (EVar "hSetUV", witU)
                val inKappa = EApp (EIffElimR compr, setAndWit)
              in
                inKappa
              end)))
      end)

  (* 2.4 Relational Restriction Pair Elimination:
     forall R:Class. forall A:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkRelRestrict(R, A) -> ([u, v]_D in R /\ u in A)
  *)
  val proofRestrictPairElim : Expr =
    introAllVars [("R", ClassSort), ("A", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (let
        val uv = mkDunaevPair (FVar "u", FVar "v")
        val restKappa = mkRelRestrict (FVar "R", FVar "A")
        val CKappa (pVarRest, restPhi) = restKappa
        val expectedRestPhi = substTermInType pVarRest uv restPhi
        val TSigma (uVarRest, _, bodyURest) = expectedRestPhi
        val TSigma (vVarRest, _, innerTypeRest) = bodyURest
        val compr = EAxCompr (pVarRest, restPhi, uv)
      in
        ELam ("hInRest", TIn (uv, restKappa),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInRest")
            val existsU = ESnd unpacked
          in
            EUnpack (existsU, "u_wit", "hU",
              EUnpack (EVar "hU", "v_wit", "hV",
                let
                  val uTerm = FVar "u_wit"
                  val vTerm = FVar "v_wit"
                  val hypV = EVar "hV"
                  val inR_and_A = EFst hypV
                  val eqP = ESnd hypV
                  val inR = EFst inR_and_A
                  val inA = ESnd inR_and_A
                  val inj = ETApp (ETApp (ETApp (ETApp (proofDunaevPairInjectivity, FVar "u"), FVar "v"), uTerm), vTerm)
                  val eqUV = EApp (inj, eqP)
                  val eqU = EFst eqUV
                  val eqV = ESnd eqUV
                  val eqPair = EApp (elimAllVars proofDunaevPairCongruence [uTerm, FVar "u", vTerm, FVar "v"],
                                    EPair (ESym eqU, ESym eqV))
                  val inR_sub = ERewrite (eqPair, "p", TIn (FVar "p", FVar "R"), inR)
                  val inA_sub = ERewrite (ESym eqU, "x", TIn (FVar "x", FVar "A"), inA)
                in
                  EPair (inR_sub, inA_sub)
                end))
          end)
      end)

  (* 2.5 Restriction Domain Projection:
     forall R:Class. forall A:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkRelRestrict(R, A) -> u in A
  *)
  val proofRestrictDomain : Expr =
    introAllVars [("R", ClassSort), ("A", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (ELam ("hInRest", TIn (mkDunaevPair (FVar "u", FVar "v"), mkRelRestrict (FVar "R", FVar "A")),
        let
          val elimRest = ETApp (ETApp (ETApp (ETApp (proofRestrictPairElim, FVar "R"), FVar "A"), FVar "u"), FVar "v")
        in
          ESnd (EApp (elimRest, EVar "hInRest"))
        end))

  (* 2.6 Restriction Subclass Inclusion:
     forall R:Class. forall A:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkRelRestrict(R, A) -> [u, v]_D in R
  *)
  val proofRestrictSubclass : Expr =
    introAllVars [("R", ClassSort), ("A", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (ELam ("hInRest", TIn (mkDunaevPair (FVar "u", FVar "v"), mkRelRestrict (FVar "R", FVar "A")),
        let
          val elimRest = ETApp (ETApp (ETApp (ETApp (proofRestrictPairElim, FVar "R"), FVar "A"), FVar "u"), FVar "v")
        in
          EFst (EApp (elimRest, EVar "hInRest"))
        end))

  (* 2.7 Relational Image Introduction:
     forall R:Class. forall A:Class. forall x:Class. forall y:Class.
       Set(y) -> x in A -> [x, y]_D in R -> y in mkRelImage(R, A)
  *)
  val proofImageIntro : Expr =
    introAllVars [("R", ClassSort), ("A", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (let
        val xy = mkDunaevPair (FVar "x", FVar "y")
        val imgKappa = mkRelImage (FVar "R", FVar "A")
        val CKappa (yVarImg, imgPhi) = imgKappa
        val expectedImgPhi = substTermInType yVarImg (FVar "y") imgPhi
        val compr = EAxCompr (yVarImg, imgPhi, FVar "y")
      in
        ELam ("hSetY", TSet (FVar "y"),
          ELam ("hXinA", TIn (FVar "x", FVar "A"),
            ELam ("hXYinR", TIn (xy, FVar "R"),
              let
                val wit = EPack (FVar "x", EPair (EVar "hXYinR", EVar "hXinA"), expectedImgPhi)
                val setAndWit = EPair (EVar "hSetY", wit)
                val inKappa = EApp (EIffElimR compr, setAndWit)
              in
                inKappa
              end)))
      end)

  (* 2.8 Relational Image Elimination:
     forall R:Class. forall A:Class. forall y:Class.
       y in mkRelImage(R, A) -> exists x:Class. [x, y]_D in R /\ x in A
  *)
  val proofImageElim : Expr =
    introAllVars [("R", ClassSort), ("A", ClassSort), ("y", ClassSort)]
      (let
        val imgKappa = mkRelImage (FVar "R", FVar "A")
        val CKappa (yVarImg, imgPhi) = imgKappa
        val expectedImgPhi = substTermInType yVarImg (FVar "y") imgPhi
        val TSigma (xVarImg, _, innerTypeImg) = expectedImgPhi
        val compr = EAxCompr (yVarImg, imgPhi, FVar "y")
      in
        ELam ("hInImg", TIn (FVar "y", imgKappa),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInImg")
            val existsX = ESnd unpacked
          in
            EUnpack (existsX, "x_wit", "hX",
              let
                val xTerm = FVar "x_wit"
                val hypX = EVar "hX"
                val inR = EFst hypX
                val inA = ESnd hypX
                val body = EPair (inR, inA)
                val targetType = TSigma ("x", ClassSort, TProd (TIn (mkDunaevPair (FVar "x", FVar "y"), FVar "R"), TIn (FVar "x", FVar "A")))
              in
                EPack (xTerm, body, targetType)
              end)
          end)
      end)

  (* 2.9 Relational Image Monotonicity under Subclass Inclusion:
     forall R:Class. forall A:Class. forall B:Class. forall y:Class.
       A c= B -> y in mkRelImage(R, A) -> y in mkRelImage(R, B)
  *)
  val proofImageMonotone : Expr =
    introAllVars [("R", ClassSort), ("A", ClassSort), ("B", ClassSort), ("y", ClassSort)]
      (ELam ("hSub", TSub (FVar "A", FVar "B"),
        ELam ("hInImgA", TIn (FVar "y", mkRelImage (FVar "R", FVar "A")),
          let
            val elimA = ETApp (ETApp (ETApp (proofImageElim, FVar "R"), FVar "A"), FVar "y")
            val existsX = EApp (elimA, EVar "hInImgA")
            val hSetY = EApp (EAxHeredity (FVar "y", mkRelImage (FVar "R", FVar "A")), EVar "hInImgA")
            val unSub = EUnfold (EVar "hSub", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TIn (FVar "z", FVar "B"))))
          in
            EUnpack (existsX, "x0", "hX0",
              let
                val x0 = FVar "x0"
                val hyp = EVar "hX0"
                val inR = EFst hyp
                val inA = ESnd hyp
                val inB = EApp (ETApp (unSub, x0), inA)
                val introB = ETApp (ETApp (ETApp (ETApp (proofImageIntro, FVar "R"), FVar "B"), x0), FVar "y")
              in
                EApp (EApp (EApp (introB, hSetY), inB), inR)
              end)
          end)))

  (* 2.10 Relational Composition Pair Introduction:
     forall R:Class. forall S:Class. forall u:Class. forall v:Class. forall w:Class.
       Set([u, w]_D) -> [u, v]_D in R -> [v, w]_D in S -> [u, w]_D in mkRelComp(S, R)
  *)
  val proofCompPairIntro : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("u_0", ClassSort), ("v_0", ClassSort), ("w_0", ClassSort)]
      (let
        val uw = mkDunaevPair (FVar "u_0", FVar "w_0")
        val compKappa = mkRelComp (FVar "S", FVar "R")
        val CKappa (pVarComp, compPhi) = compKappa
        val expectedCompPhi = substTermInType pVarComp uw compPhi
        val TSigma (uVarComp, _, bodyUComp) = expectedCompPhi
        val TSigma (vVarComp, _, bodyVComp) = bodyUComp
        val TSigma (wVarComp, _, innerTypeComp) = bodyVComp
        val compr = EAxCompr (pVarComp, compPhi, uw)
      in
        ELam ("hSetUW", TSet uw,
          ELam ("hUVinR", TIn (mkDunaevPair (FVar "u_0", FVar "v_0"), FVar "R"),
            ELam ("hVWinS", TIn (mkDunaevPair (FVar "v_0", FVar "w_0"), FVar "S"),
              let
                val innerProd = EPair (EPair (EVar "hUVinR", EVar "hVWinS"), ERefl uw)
                val subU = substTermInType uVarComp (FVar "u_0") bodyUComp
                val subV = substTermInType vVarComp (FVar "v_0") (substTermInType uVarComp (FVar "u_0") bodyVComp)
                val witW = EPack (FVar "w_0", innerProd, subV)
                val witV = EPack (FVar "v_0", witW, subU)
                val witU = EPack (FVar "u_0", witV, expectedCompPhi)
                val setAndWit = EPair (EVar "hSetUW", witU)
                val inKappa = EApp (EIffElimR compr, setAndWit)
              in
                inKappa
              end)))
      end)

  (* 2.11 Relational Composition Pair Elimination:
     forall R:Class. forall S:Class. forall u:Class. forall w:Class.
       [u, w]_D in mkRelComp(S, R) -> exists v:Class. [u, v]_D in R /\ [v, w]_D in S
  *)
  val proofCompPairElim : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("u_0", ClassSort), ("w_0", ClassSort)]
      (let
        val uw = mkDunaevPair (FVar "u_0", FVar "w_0")
        val compKappa = mkRelComp (FVar "S", FVar "R")
        val CKappa (pVarComp, compPhi) = compKappa
        val expectedCompPhi = substTermInType pVarComp uw compPhi
        val TSigma (uVarComp, _, bodyUComp) = expectedCompPhi
        val TSigma (vVarComp, _, bodyVComp) = bodyUComp
        val TSigma (wVarComp, _, innerTypeComp) = bodyVComp
        val compr = EAxCompr (pVarComp, compPhi, uw)
      in
        ELam ("hInComp", TIn (uw, compKappa),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInComp")
            val existsU = ESnd unpacked
          in
            EUnpack (existsU, "u_wit", "hU",
              EUnpack (EVar "hU", "v_wit", "hV",
                EUnpack (EVar "hV", "w_wit", "hW",
                  let
                    val uTerm = FVar "u_wit"
                    val vTerm = FVar "v_wit"
                    val wTerm = FVar "w_wit"
                    val hypW = EVar "hW"
                    val inR_and_S = EFst hypW
                    val eqP = ESnd hypW
                    val inR = EFst inR_and_S
                    val inS = ESnd inR_and_S
                    val inj = ETApp (ETApp (ETApp (ETApp (proofDunaevPairInjectivity, FVar "u_0"), FVar "w_0"), uTerm), wTerm)
                    val eqUW = EApp (inj, eqP)
                    val eqU = EFst eqUW
                    val eqW = ESnd eqUW
                    val eqPairUV = EApp (elimAllVars proofDunaevPairCongruence [uTerm, FVar "u_0", vTerm, vTerm],
                                        EPair (ESym eqU, ERefl vTerm))
                    val eqPairVW = EApp (elimAllVars proofDunaevPairCongruence [vTerm, vTerm, wTerm, FVar "w_0"],
                                        EPair (ERefl vTerm, ESym eqW))
                    val inR_sub = ERewrite (eqPairUV, "p", TIn (FVar "p", FVar "R"), inR)
                    val inS_sub = ERewrite (eqPairVW, "p", TIn (FVar "p", FVar "S"), inS)
                    val targetEx = TSigma ("v", ClassSort, TProd (TIn (mkDunaevPair (FVar "u_0", FVar "v"), FVar "R"),
                                                                  TIn (mkDunaevPair (FVar "v", FVar "w_0"), FVar "S")))
                  in
                    EPack (vTerm, EPair (inR_sub, inS_sub), targetEx)
                  end)))
          end)
      end)

  (* ========================================================================= *)
  (* 3. Ticket TKT-028: Single-Valuedness, Injectivity & Relational Inversion   *)
  (* ========================================================================= *)

  (* 3.1 Relational Inversion Involutive Elimination:
     forall R:Class. forall u:Class. forall v:Class.
       [u, v]_D in (R^-1)^-1 -> [u, v]_D in R
  *)
  val proofConverseInvolutiveElim : Expr =
    introAllVars [("R", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (ELam ("hInDoubleConv", TIn (mkDunaevPair (FVar "u", FVar "v"), mkConverseRel (mkConverseRel (FVar "R"))),
        let
          val elim1 = ETApp (ETApp (ETApp (proofConversePairElim, mkConverseRel (FVar "R")), FVar "u"), FVar "v")
          val inConv1 = EApp (elim1, EVar "hInDoubleConv")
          val elim2 = ETApp (ETApp (ETApp (proofConversePairElim, FVar "R"), FVar "v"), FVar "u")
        in
          EApp (elim2, inConv1)
        end))

  (* 3.2 Relational Inversion Involutive Introduction:
     forall R:Class. forall u:Class. forall v:Class.
       Set([u, v]_D) -> Set([v, u]_D) -> [u, v]_D in R -> [u, v]_D in (R^-1)^-1
  *)
  val proofConverseInvolutiveIntro : Expr =
    introAllVars [("R", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (ELam ("hSetUV", TSet (mkDunaevPair (FVar "u", FVar "v")),
        ELam ("hSetVU", TSet (mkDunaevPair (FVar "v", FVar "u")),
          ELam ("hInR", TIn (mkDunaevPair (FVar "u", FVar "v"), FVar "R"),
            let
              val intro1 = ETApp (ETApp (ETApp (proofConverseIntro, FVar "R"), FVar "v"), FVar "u")
              val inConv1 = EApp (EApp (intro1, EVar "hSetVU"), EVar "hInR")
              val intro2 = ETApp (ETApp (ETApp (proofConverseIntro, mkConverseRel (FVar "R")), FVar "u"), FVar "v")
            in
              EApp (EApp (intro2, EVar "hSetUV"), inConv1)
            end))))

  (* 3.3 Relational Inversion Involutive Biconditional:
     forall R:Class. forall u:Class. forall v:Class.
       Set([u, v]_D) -> Set([v, u]_D) ->
         ([u, v]_D in (R^-1)^-1 <-> [u, v]_D in R)
  *)
  val proofConverseInvolutiveIff : Expr =
    introAllVars [("R", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (ELam ("hSetUV", TSet (mkDunaevPair (FVar "u", FVar "v")),
        ELam ("hSetVU", TSet (mkDunaevPair (FVar "v", FVar "u")),
          let
            val elimApp = ETApp (ETApp (ETApp (proofConverseInvolutiveElim, FVar "R"), FVar "u"), FVar "v")
            val introApp = EApp (EApp (ETApp (ETApp (ETApp (proofConverseInvolutiveIntro, FVar "R"), FVar "u"), FVar "v"),
                                      EVar "hSetUV"), EVar "hSetVU")
          in
            EIffIntro (elimApp, introApp)
          end)))

  (* 3.4 Injective Relation Implies Single-Valued Converse:
     forall R:Class. isInjectiveRel(R) -> isSingleValued(mkConverseRel(R))
  *)
  val proofInjectiveToSingleValuedInv : Expr =
    ETLam ("R", ClassSort,
      ELam ("hInj", isInjectiveRel (FVar "R"),
        introAllVars [("x", ClassSort), ("y1", ClassSort), ("y2", ClassSort)]
          (ELam ("hConj", TProd (TIn (mkDunaevPair (FVar "x", FVar "y1"), mkConverseRel (FVar "R")),
                                 TIn (mkDunaevPair (FVar "x", FVar "y2"), mkConverseRel (FVar "R"))),
            let
              val h1 = EFst (EVar "hConj")
              val h2 = ESnd (EVar "hConj")
              val elim1 = ETApp (ETApp (ETApp (proofConversePairElim, FVar "R"), FVar "x"), FVar "y1")
              val inR1 = EApp (elim1, h1)
              val elim2 = ETApp (ETApp (ETApp (proofConversePairElim, FVar "R"), FVar "x"), FVar "y2")
              val inR2 = EApp (elim2, h2)
              val injInst = ETApp (ETApp (ETApp (EVar "hInj", FVar "y1"), FVar "y2"), FVar "x")
            in
              EApp (injInst, EPair (inR1, inR2))
            end))))

  (* 3.5 Single-Valued Converse Implies Injective Relation (under pair setness):
     forall R:Class.
       (forall x:Class. forall y:Class. [x, y]_D in R -> Set([y, x]_D)) ->
         isSingleValued(mkConverseRel(R)) -> isInjectiveRel(R)
  *)
  val proofSingleValuedInvRelToInjective : Expr =
    ETLam ("R", ClassSort,
      ELam ("hSetConv", TPi ("x", ClassSort, TPi ("y", ClassSort,
                          TArrow (TIn (mkDunaevPair (FVar "x", FVar "y"), FVar "R"),
                                  TSet (mkDunaevPair (FVar "y", FVar "x"))))),
        ELam ("hSV", isSingleValued (mkConverseRel (FVar "R")),
          introAllVars [("x1", ClassSort), ("x2", ClassSort), ("y", ClassSort)]
            (ELam ("hConj", TProd (TIn (mkDunaevPair (FVar "x1", FVar "y"), FVar "R"),
                                   TIn (mkDunaevPair (FVar "x2", FVar "y"), FVar "R")),
              let
                val h1 = EFst (EVar "hConj")
                val h2 = ESnd (EVar "hConj")
                val hSet1 = EApp (ETApp (ETApp (EVar "hSetConv", FVar "x1"), FVar "y"), h1)
                val hSet2 = EApp (ETApp (ETApp (EVar "hSetConv", FVar "x2"), FVar "y"), h2)
                val intro1 = ETApp (ETApp (ETApp (proofConverseIntro, FVar "R"), FVar "y"), FVar "x1")
                val inConv1 = EApp (EApp (intro1, hSet1), h1)
                val intro2 = ETApp (ETApp (ETApp (proofConverseIntro, FVar "R"), FVar "y"), FVar "x2")
                val inConv2 = EApp (EApp (intro2, hSet2), h2)
                val svInst = ETApp (ETApp (ETApp (EVar "hSV", FVar "y"), FVar "x1"), FVar "x2")
              in
                EApp (svInst, EPair (inConv1, inConv2))
              end)))))

  (* 3.6 Single-Valued Converse Equivalent to Injective Relation:
     forall R:Class.
       (forall x:Class. forall y:Class. [x, y]_D in R -> Set([y, x]_D)) ->
         (isSingleValued(mkConverseRel(R)) <-> isInjectiveRel(R))
  *)
  val proofSingleValuedInvIffInjective : Expr =
    ETLam ("R", ClassSort,
      ELam ("hSetConv", TPi ("x", ClassSort, TPi ("y", ClassSort,
                          TArrow (TIn (mkDunaevPair (FVar "x", FVar "y"), FVar "R"),
                                  TSet (mkDunaevPair (FVar "y", FVar "x"))))),
        let
          val fwd = EApp (ETApp (proofSingleValuedInvRelToInjective, FVar "R"), EVar "hSetConv")
          val bwd = ETApp (proofInjectiveToSingleValuedInv, FVar "R")
        in
          EIffIntro (fwd, bwd)
        end))

  (* 3.7 Composition Converse Pair Elimination:
     forall R:Class. forall S:Class. forall u:Class. forall w:Class.
       [u, w]_D in mkConverseRel(mkRelComp(S, R)) ->
         exists v:Class. [w, v]_D in R /\ [v, u]_D in S
  *)
  val proofCompConversePairElim : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("u", ClassSort), ("w", ClassSort)]
      (let
        val uw = mkDunaevPair (FVar "u", FVar "w")
      in
        ELam ("hInConv", TIn (uw, mkConverseRel (mkRelComp (FVar "S", FVar "R"))),
          let
            val elimConv = ETApp (ETApp (ETApp (proofConversePairElim, mkRelComp (FVar "S", FVar "R")), FVar "u"), FVar "w")
            val inComp = EApp (elimConv, EVar "hInConv")
            val elimComp = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, FVar "R"), FVar "S"), FVar "w"), FVar "u")
            val existsV = EApp (elimComp, inComp)
            val targetEx = TSigma ("v", ClassSort, TProd (TIn (mkDunaevPair (FVar "w", FVar "v"), FVar "R"),
                                                          TIn (mkDunaevPair (FVar "v", FVar "u"), FVar "S")))
          in
            EUnpack (existsV, "v0", "hV0",
              let
                val v0 = FVar "v0"
                val hyp = EVar "hV0"
                val inR = EFst hyp
                val inS = ESnd hyp
              in
                EPack (v0, EPair (inR, inS), targetEx)
              end)
          end)
      end)

  (* 3.8 Composition Converse Pair Introduction:
     forall R:Class. forall S:Class. forall u:Class. forall w:Class. forall v:Class.
       Set([u, w]_D) -> Set([w, u]_D) -> [w, v]_D in R -> [v, u]_D in S ->
         [u, w]_D in mkConverseRel(mkRelComp(S, R))
  *)
  val proofCompConverseIntro : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("u", ClassSort), ("w", ClassSort), ("v", ClassSort)]
      (ELam ("hSetUW", TSet (mkDunaevPair (FVar "u", FVar "w")),
        ELam ("hSetWU", TSet (mkDunaevPair (FVar "w", FVar "u")),
          ELam ("hWVinR", TIn (mkDunaevPair (FVar "w", FVar "v"), FVar "R"),
            ELam ("hVUinS", TIn (mkDunaevPair (FVar "v", FVar "u"), FVar "S"),
              let
                val compIntro = ETApp (ETApp (ETApp (ETApp (ETApp (proofCompPairIntro, FVar "R"), FVar "S"), FVar "w"), FVar "v"), FVar "u")
                val inComp = EApp (EApp (EApp (compIntro, EVar "hSetWU"), EVar "hWVinR"), EVar "hVUinS")
                val convIntro = ETApp (ETApp (ETApp (proofConverseIntro, mkRelComp (FVar "S", FVar "R")), FVar "u"), FVar "w")
              in
                EApp (EApp (convIntro, EVar "hSetUW"), inComp)
              end)))))

  (* 3.9 Converse of Composition from Inverses:
     forall R:Class. forall S:Class. forall u:Class. forall w:Class.
       (exists v:Class. [u, v]_D in mkConverseRel(S) /\ [v, w]_D in mkConverseRel(R)) ->
         exists v:Class. [w, v]_D in R /\ [v, u]_D in S
  *)
  val proofCompConverseFromInverses : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("u", ClassSort), ("w", ClassSort)]
      (let
        val exInversesHyp =
          TSigma ("v", ClassSort,
            TProd (TIn (mkDunaevPair (FVar "u", FVar "v"), mkConverseRel (FVar "S")),
                   TIn (mkDunaevPair (FVar "v", FVar "w"), mkConverseRel (FVar "R"))))
        val targetEx =
          TSigma ("v", ClassSort,
            TProd (TIn (mkDunaevPair (FVar "w", FVar "v"), FVar "R"),
                   TIn (mkDunaevPair (FVar "v", FVar "u"), FVar "S")))
      in
        ELam ("hEx", exInversesHyp,
          EUnpack (EVar "hEx", "v0", "hV0",
            let
              val v0 = FVar "v0"
              val hyp = EVar "hV0"
              val inConvS = EFst hyp
              val inConvR = ESnd hyp
              val elimS = ETApp (ETApp (ETApp (proofConversePairElim, FVar "S"), FVar "u"), v0)
              val inS = EApp (elimS, inConvS)
              val elimR = ETApp (ETApp (ETApp (proofConversePairElim, FVar "R"), v0), FVar "w")
              val inR = EApp (elimR, inConvR)
            in
              EPack (v0, EPair (inR, inS), targetEx)
            end))
      end)

end;
