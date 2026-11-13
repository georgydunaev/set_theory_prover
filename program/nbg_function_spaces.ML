(**
  set_theory_prover/program/nbg_function_spaces.ML
  Morse-Kelley Class Function Spaces, Bijections & Inverse Compositions.
  Architected & Implemented by Antigravity (Tickets TKT-035, TKT-036).

  All proofs are written in the portable SML'97 core subset (CakeML & Poly/ML
  compatible, zero raw non-ASCII bytes) and verified by
  NBGCompiler.typeCheckWithTheory NBGCompiler.MK_Impredicative [].
**)

structure NBGFunctionSpaces =
struct

  open NBGCompiler
  open NBGTactics
  open NBGFunctions
  open NBGRelationalAlgebra

  (* ========================================================================= *)
  (* 1. Class Function Space Term Constructors                                 *)
  (* ========================================================================= *)

  (* Identity Class Map:
     Id_A = { p | exists x:Class. x in A /\ p = [x, x]_D }
  *)
  fun mkIdMap (a: Term) : Term =
    let
      val avoid = freeVarsTerm a
      val p = freshVar "p" avoid
      val x = freshVar "x" (p :: avoid)
    in
      CKappa (p,
        TSigma (x, ClassSort,
          TProd (
            TIn (FVar x, a),
            TEq (FVar p, CDunaevPair (FVar x, FVar x))
          )))
    end

  (* Class Function Application via Definite Description:
     F(x) = iota y. [x, y]_D in F
  *)
  fun mkMapApply (f: Term, x: Term) : Term =
    let
      val avoid = unionVars (freeVarsTerm f) (freeVarsTerm x)
      val y = freshVar "y" avoid
    in
      CIota (y, TIn (CDunaevPair (x, FVar y), f))
    end

  (* Class Function Composition G o F:
     Identical to relational composition mkRelComp(G, F)
  *)
  fun mkMapComp (g: Term, f: Term) : Term =
    mkRelComp (g, f)

  (* ========================================================================= *)
  (* 2. Predicates for Class Function Spaces                                   *)
  (* ========================================================================= *)

  (* Relation between class A and class B:
     forall u:Class. forall v:Class. [u, v]_D in F -> (u in A /\ v in B)
  *)
  fun isRelBetween (a: Term, b: Term, f: Term) : Type =
    TPi ("u", ClassSort,
      TPi ("v", ClassSort,
        TArrow (
          TIn (CDunaevPair (FVar "u", FVar "v"), f),
          TProd (TIn (FVar "u", a), TIn (FVar "v", b))
        )))

  (* Total relation on domain A with values in B:
     forall x:Class. x in A -> exists y:Class. y in B /\ [x, y]_D in F
  *)
  fun isTotalOn (a: Term, b: Term, f: Term) : Type =
    TPi ("x", ClassSort,
      TArrow (
        TIn (FVar "x", a),
        TSigma ("y", ClassSort,
          TProd (
            TIn (FVar "y", b),
            TIn (CDunaevPair (FVar "x", FVar "y"), f)
          ))))

  (* Single-valued total class map from A to B:
     isRelBetween(A, B, F) /\ isSingleValued(F) /\ isTotalOn(A, B, F)
  *)
  fun isClassMap (a: Term, b: Term, f: Term) : Type =
    TProd (
      isRelBetween (a, b, f),
      TProd (
        isSingleValued f,
        isTotalOn (a, b, f)
      ))

  (* Injective class map: isClassMap(A, B, F) /\ isInjectiveRel(F) *)
  fun isClassInj (a: Term, b: Term, f: Term) : Type =
    TProd (isClassMap (a, b, f), isInjectiveRel f)

  (* Surjective class map: isClassMap(A, B, F) /\ isSurjectiveRel(F, B) *)
  fun isClassSurj (a: Term, b: Term, f: Term) : Type =
    TProd (isClassMap (a, b, f), isSurjectiveRel (f, b))

  (* Bijective class map: isClassMap(A, B, F) /\ isInjectiveRel(F) /\ isSurjectiveRel(F, B) *)
  fun isClassBij (a: Term, b: Term, f: Term) : Type =
    TProd (
      isClassMap (a, b, f),
      TProd (
        isInjectiveRel f,
        isSurjectiveRel (f, b)
      ))

  (* ========================================================================= *)
  (* 3. Ticket TKT-035: Identity Map & Function Spaces Theorems                *)
  (* ========================================================================= *)

  (* 3.1 Identity Map Pair Introduction:
     forall A:Class. forall x:Class.
       Set([x, x]_D) -> x in A -> [x, x]_D in mkIdMap(A)
  *)
  val proofIdMapPairIntro : Expr =
    introAllVars [("A", ClassSort), ("x_0", ClassSort)]
      (let
        val xx = CDunaevPair (FVar "x_0", FVar "x_0")
        val idKappa = mkIdMap (FVar "A")
        val CKappa (pVar, idPhi) = idKappa
        val expectedPhi = substTermInType pVar xx idPhi
        val TSigma (xVar, _, innerType) = expectedPhi
        val compr = EAxCompr (pVar, idPhi, xx)
      in
        ELam ("hSetXX", TSet xx,
          ELam ("hXinA", TIn (FVar "x_0", FVar "A"),
            let
              val innerPair = EPair (EVar "hXinA", ERefl xx)
              val wit = EPack (FVar "x_0", innerPair, expectedPhi)
              val setAndWit = EPair (EVar "hSetXX", wit)
              val inKappa = EApp (EIffElimR compr, setAndWit)
            in
              inKappa
            end))
      end)

  (* 3.2 Identity Map Pair Elimination:
     forall A:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkIdMap(A) -> (u in A /\ u = v)
  *)
  val proofIdMapPairElim : Expr =
    introAllVars [("A", ClassSort), ("u_0", ClassSort), ("v_0", ClassSort)]
      (let
        val uv = CDunaevPair (FVar "u_0", FVar "v_0")
        val idKappa = mkIdMap (FVar "A")
        val CKappa (pVar, idPhi) = idKappa
        val compr = EAxCompr (pVar, idPhi, uv)
      in
        ELam ("hInId", TIn (uv, idKappa),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInId")
            val existsX = ESnd unpacked
          in
            EUnpack (existsX, "x_wit", "hX",
              let
                val xTerm = FVar "x_wit"
                val hypX = EVar "hX"
                val inA = EFst hypX
                val eqP = ESnd hypX
                val inj = ETApp (ETApp (ETApp (ETApp (proofDunaevPairInjectivity, FVar "u_0"), FVar "v_0"), xTerm), xTerm)
                val eqUV = EApp (inj, eqP)
                val eqU = EFst eqUV
                val eqV = ESnd eqUV
                val inA_u = ERewrite (ESym eqU, "t", TIn (FVar "t", FVar "A"), inA)
                val u_eq_v = ETrans (eqU, ESym eqV)
              in
                EPair (inA_u, u_eq_v)
              end)
          end)
      end)

  (* 3.3 Identity Map Endpoint Domain Inclusion:
     forall A:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkIdMap(A) -> (u in A /\ v in A)
  *)
  val proofIdMapRelBetween : Expr =
    introAllVars [("A", ClassSort), ("u_0", ClassSort), ("v_0", ClassSort)]
      (ELam ("hInId", TIn (CDunaevPair (FVar "u_0", FVar "v_0"), mkIdMap (FVar "A")),
        let
          val elimId = ETApp (ETApp (ETApp (proofIdMapPairElim, FVar "A"), FVar "u_0"), FVar "v_0")
          val pair = EApp (elimId, EVar "hInId")
          val inA_u = EFst pair
          val u_eq_v = ESnd pair
          val inA_v = ERewrite (u_eq_v, "t", TIn (FVar "t", FVar "A"), inA_u)
        in
          EPair (inA_u, inA_v)
        end))

  (* 3.4 Identity Map is Single-Valued:
     forall A:Class. isSingleValued(mkIdMap(A))
  *)
  val proofIdMapSingleValued : Expr =
    ETLam ("A", ClassSort,
      introAllVars [("x", ClassSort), ("y1", ClassSort), ("y2", ClassSort)]
        (ELam ("hConj", TProd (TIn (CDunaevPair (FVar "x", FVar "y1"), mkIdMap (FVar "A")),
                               TIn (CDunaevPair (FVar "x", FVar "y2"), mkIdMap (FVar "A"))),
          let
            val h1 = EFst (EVar "hConj")
            val h2 = ESnd (EVar "hConj")
            val elim1 = ETApp (ETApp (ETApp (proofIdMapPairElim, FVar "A"), FVar "x"), FVar "y1")
            val elim2 = ETApp (ETApp (ETApp (proofIdMapPairElim, FVar "A"), FVar "x"), FVar "y2")
            val x_eq_y1 = ESnd (EApp (elim1, h1))
            val x_eq_y2 = ESnd (EApp (elim2, h2))
            val y1_eq_y2 = ETrans (ESym x_eq_y1, x_eq_y2)
          in
            y1_eq_y2
          end)))

  (* 3.5 Identity Map is Injective:
     forall A:Class. isInjectiveRel(mkIdMap(A))
  *)
  val proofIdMapInjective : Expr =
    ETLam ("A", ClassSort,
      introAllVars [("x1", ClassSort), ("x2", ClassSort), ("y", ClassSort)]
        (ELam ("hConj", TProd (TIn (CDunaevPair (FVar "x1", FVar "y"), mkIdMap (FVar "A")),
                               TIn (CDunaevPair (FVar "x2", FVar "y"), mkIdMap (FVar "A"))),
          let
            val h1 = EFst (EVar "hConj")
            val h2 = ESnd (EVar "hConj")
            val elim1 = ETApp (ETApp (ETApp (proofIdMapPairElim, FVar "A"), FVar "x1"), FVar "y")
            val elim2 = ETApp (ETApp (ETApp (proofIdMapPairElim, FVar "A"), FVar "x2"), FVar "y")
            val x1_eq_y = ESnd (EApp (elim1, h1))
            val x2_eq_y = ESnd (EApp (elim2, h2))
            val x1_eq_x2 = ETrans (x1_eq_y, ESym x2_eq_y)
          in
            x1_eq_x2
          end)))

  (* 3.6 Identity Map is Total on A:
     forall A:Class.
       (forall z:Class. z in A -> Set([z, z]_D)) ->
         isTotalOn(A, A, mkIdMap(A))
  *)
  val proofIdMapTotal : Expr =
    ETLam ("A", ClassSort,
      ELam ("hSetDiag", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (CDunaevPair (FVar "z", FVar "z")))),
        ETLam ("x", ClassSort,
          ELam ("hXinA", TIn (FVar "x", FVar "A"),
            let
              val xx = CDunaevPair (FVar "x", FVar "x")
              val hSetXX = EApp (ETApp (EVar "hSetDiag", FVar "x"), EVar "hXinA")
              val introId = ETApp (ETApp (proofIdMapPairIntro, FVar "A"), FVar "x")
              val inId = EApp (EApp (introId, hSetXX), EVar "hXinA")
              val targetTy = TSigma ("y", ClassSort,
                               TProd (TIn (FVar "y", FVar "A"),
                                      TIn (CDunaevPair (FVar "x", FVar "y"), mkIdMap (FVar "A"))))
            in
              EPack (FVar "x", EPair (EVar "hXinA", inId), targetTy)
            end))))

  (* 3.7 Identity Map is Surjective onto A:
     forall A:Class.
       (forall z:Class. z in A -> Set([z, z]_D)) ->
         isSurjectiveRel(mkIdMap(A), A)
  *)
  val proofIdMapSurjective : Expr =
    ETLam ("A", ClassSort,
      ELam ("hSetDiag", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (CDunaevPair (FVar "z", FVar "z")))),
        ETLam ("y", ClassSort,
          ELam ("hYinA", TIn (FVar "y", FVar "A"),
            let
              val yy = CDunaevPair (FVar "y", FVar "y")
              val hSetYY = EApp (ETApp (EVar "hSetDiag", FVar "y"), EVar "hYinA")
              val introId = ETApp (ETApp (proofIdMapPairIntro, FVar "A"), FVar "y")
              val inId = EApp (EApp (introId, hSetYY), EVar "hYinA")
              val targetTy = TSigma ("x", ClassSort,
                               TIn (CDunaevPair (FVar "x", FVar "y"), mkIdMap (FVar "A")))
            in
              EPack (FVar "y", inId, targetTy)
            end))))

  (* 3.8 Identity Map is a Class Map:
     forall A:Class.
       (forall z:Class. z in A -> Set([z, z]_D)) ->
         isClassMap(A, A, mkIdMap(A))
  *)
  val proofIdMapIsClassMap : Expr =
    ETLam ("A", ClassSort,
      ELam ("hSetDiag", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (CDunaevPair (FVar "z", FVar "z")))),
        let
          val relBtw = ETApp (proofIdMapRelBetween, FVar "A")
          val sv = ETApp (proofIdMapSingleValued, FVar "A")
          val tot = EApp (ETApp (proofIdMapTotal, FVar "A"), EVar "hSetDiag")
        in
          EPair (relBtw, EPair (sv, tot))
        end))

  (* 3.9 Identity Map is a Bijective Class Map:
     forall A:Class.
       (forall z:Class. z in A -> Set([z, z]_D)) ->
         isClassBij(A, A, mkIdMap(A))
  *)
  val proofIdMapIsClassBij : Expr =
    ETLam ("A", ClassSort,
      ELam ("hSetDiag", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (CDunaevPair (FVar "z", FVar "z")))),
        let
          val mapPf = EApp (ETApp (proofIdMapIsClassMap, FVar "A"), EVar "hSetDiag")
          val injPf = ETApp (proofIdMapInjective, FVar "A")
          val surjPf = EApp (ETApp (proofIdMapSurjective, FVar "A"), EVar "hSetDiag")
        in
          EPair (mapPf, EPair (injPf, surjPf))
        end))

  (* 3.10 Function Application Pointwise Uniqueness:
     forall F:Class. forall x:Class. forall y1:Class. forall y2:Class.
       isSingleValued(F) -> [x, y1]_D in F -> [x, y2]_D in F -> y1 = y2
  *)
  val proofMapApplyEq : Expr =
    introAllVars [("F", ClassSort), ("x", ClassSort), ("y1", ClassSort), ("y2", ClassSort)]
      (ELam ("hSV", isSingleValued (FVar "F"),
        ELam ("h1", TIn (CDunaevPair (FVar "x", FVar "y1"), FVar "F"),
          ELam ("h2", TIn (CDunaevPair (FVar "x", FVar "y2"), FVar "F"),
            let
              val svInst = ETApp (ETApp (ETApp (EVar "hSV", FVar "x"), FVar "y1"), FVar "y2")
            in
              EApp (svInst, EPair (EVar "h1", EVar "h2"))
            end))))

  (* 3.11 Composition Preserves Relational Endpoints:
     forall A:Class. forall B:Class. forall C:Class. forall F:Class. forall G:Class.
       isRelBetween(A, B, F) -> isRelBetween(B, C, G) ->
         forall u:Class. forall w:Class. [u, w]_D in mkMapComp(G, F) -> (u in A /\ w in C)
  *)
  val proofCompRelBetween : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("C", ClassSort), ("F", ClassSort), ("G", ClassSort)]
      (ELam ("hRelF", isRelBetween (FVar "A", FVar "B", FVar "F"),
        ELam ("hRelG", isRelBetween (FVar "B", FVar "C", FVar "G"),
          introAllVars [("u_0", ClassSort), ("w_0", ClassSort)]
            (ELam ("hInComp", TIn (CDunaevPair (FVar "u_0", FVar "w_0"), mkMapComp (FVar "G", FVar "F")),
              let
                val elimComp = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, FVar "F"), FVar "G"), FVar "u_0"), FVar "w_0")
                val existsV = EApp (elimComp, EVar "hInComp")
              in
                EUnpack (existsV, "v_wit", "hV",
                  let
                    val vTerm = FVar "v_wit"
                    val hypV = EVar "hV"
                    val inF = EFst hypV
                    val inG = ESnd hypV
                    val relF_inst = ETApp (ETApp (EVar "hRelF", FVar "u_0"), vTerm)
                    val relG_inst = ETApp (ETApp (EVar "hRelG", vTerm), FVar "w_0")
                    val u_in_A = EFst (EApp (relF_inst, inF))
                    val w_in_C = ESnd (EApp (relG_inst, inG))
                  in
                    EPair (u_in_A, w_in_C)
                  end)
              end)))))

  (* 3.12 Composition Preserves Single-Valuedness:
     forall F:Class. forall G:Class.
       isSingleValued(F) -> isSingleValued(G) -> isSingleValued(mkMapComp(G, F))
  *)
  val proofCompSingleValued : Expr =
    introAllVars [("F", ClassSort), ("G", ClassSort)]
      (ELam ("hSVF", isSingleValued (FVar "F"),
        ELam ("hSVG", isSingleValued (FVar "G"),
          introAllVars [("x", ClassSort), ("z1", ClassSort), ("z2", ClassSort)]
            (ELam ("hConj", TProd (TIn (CDunaevPair (FVar "x", FVar "z1"), mkMapComp (FVar "G", FVar "F")),
                                   TIn (CDunaevPair (FVar "x", FVar "z2"), mkMapComp (FVar "G", FVar "F"))),
              let
                val h1 = EFst (EVar "hConj")
                val h2 = ESnd (EVar "hConj")
                val elim1 = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, FVar "F"), FVar "G"), FVar "x"), FVar "z1")
                val elim2 = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, FVar "F"), FVar "G"), FVar "x"), FVar "z2")
                val ex1 = EApp (elim1, h1)
                val ex2 = EApp (elim2, h2)
              in
                EUnpack (ex1, "y1_wit", "hY1",
                  EUnpack (ex2, "y2_wit", "hY2",
                    let
                      val y1 = FVar "y1_wit"
                      val y2 = FVar "y2_wit"
                      val inF1 = EFst (EVar "hY1")
                      val inG1 = ESnd (EVar "hY1")
                      val inF2 = EFst (EVar "hY2")
                      val inG2 = ESnd (EVar "hY2")
                      val step1 = ETApp (ETApp (proofSingleValuedComp, FVar "F"), FVar "G")
                      val step2 = EApp (EApp (step1, EVar "hSVF"), EVar "hSVG")
                      val step3 = elimAllVars step2 [FVar "x", y1, y2, FVar "z1", FVar "z2"]
                      val step4 = EApp (EApp (EApp (EApp (step3, inF1), inG1), inF2), inG2)
                    in
                      step4
                    end))
              end)))))

  (* 3.13 Composition Preserves Totality:
     forall A:Class. forall B:Class. forall C:Class. forall F:Class. forall G:Class.
       (forall u:Class. forall w:Class. forall v:Class. [u, v]_D in F -> [v, w]_D in G -> Set([u, w]_D)) ->
         isTotalOn(A, B, F) -> isTotalOn(B, C, G) -> isTotalOn(A, C, mkMapComp(G, F))
  *)
  val proofCompTotal : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("C", ClassSort), ("F", ClassSort), ("G", ClassSort)]
      (ELam ("hSetComp", TPi ("u", ClassSort, TPi ("w", ClassSort, TPi ("v", ClassSort,
                           TArrow (TIn (CDunaevPair (FVar "u", FVar "v"), FVar "F"),
                             TArrow (TIn (CDunaevPair (FVar "v", FVar "w"), FVar "G"),
                               TSet (CDunaevPair (FVar "u", FVar "w"))))))),
        ELam ("hTotF", isTotalOn (FVar "A", FVar "B", FVar "F"),
          ELam ("hTotG", isTotalOn (FVar "B", FVar "C", FVar "G"),
            ETLam ("x", ClassSort,
              ELam ("hXinA", TIn (FVar "x", FVar "A"),
                let
                  val exY = EApp (ETApp (EVar "hTotF", FVar "x"), EVar "hXinA")
                in
                  EUnpack (exY, "y_wit", "hY",
                    let
                      val y = FVar "y_wit"
                      val yInB = EFst (EVar "hY")
                      val xyInF = ESnd (EVar "hY")
                      val exZ = EApp (ETApp (EVar "hTotG", y), yInB)
                    in
                      EUnpack (exZ, "z_wit", "hZ",
                        let
                          val z = FVar "z_wit"
                          val zInC = EFst (EVar "hZ")
                          val yzInG = ESnd (EVar "hZ")
                          val hSetXZ = EApp (EApp (ETApp (ETApp (ETApp (EVar "hSetComp", FVar "x"), z), y), xyInF), yzInG)
                          val introComp = elimAllVars proofCompPairIntro [FVar "F", FVar "G", FVar "x", y, z]
                          val inComp = EApp (EApp (EApp (introComp, hSetXZ), xyInF), yzInG)
                          val targetTy = TSigma ("z0", ClassSort,
                                           TProd (TIn (FVar "z0", FVar "C"),
                                                  TIn (CDunaevPair (FVar "x", FVar "z0"), mkMapComp (FVar "G", FVar "F"))))
                        in
                          EPack (z, EPair (zInC, inComp), targetTy)
                        end)
                    end)
                end))))))

  (* 3.14 Composition of Class Maps is a Class Map:
     forall A:Class. forall B:Class. forall C:Class. forall F:Class. forall G:Class.
       (forall u:Class. forall w:Class. forall v:Class. [u, v]_D in F -> [v, w]_D in G -> Set([u, w]_D)) ->
         isClassMap(A, B, F) -> isClassMap(B, C, G) -> isClassMap(A, C, mkMapComp(G, F))
  *)
  val proofCompIsClassMap : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("C", ClassSort), ("F", ClassSort), ("G", ClassSort)]
      (ELam ("hSetComp", TPi ("u", ClassSort, TPi ("w", ClassSort, TPi ("v", ClassSort,
                           TArrow (TIn (CDunaevPair (FVar "u", FVar "v"), FVar "F"),
                             TArrow (TIn (CDunaevPair (FVar "v", FVar "w"), FVar "G"),
                               TSet (CDunaevPair (FVar "u", FVar "w"))))))),
        ELam ("hMapF", isClassMap (FVar "A", FVar "B", FVar "F"),
          ELam ("hMapG", isClassMap (FVar "B", FVar "C", FVar "G"),
            let
              val relF = EFst (EVar "hMapF")
              val svF = EFst (ESnd (EVar "hMapF"))
              val totF = ESnd (ESnd (EVar "hMapF"))

              val relG = EFst (EVar "hMapG")
              val svG = EFst (ESnd (EVar "hMapG"))
              val totG = ESnd (ESnd (EVar "hMapG"))

              val relCompApp = elimAllVars proofCompRelBetween [FVar "A", FVar "B", FVar "C", FVar "F", FVar "G"]
              val relComp = EApp (EApp (relCompApp, relF), relG)

              val svCompApp = elimAllVars proofCompSingleValued [FVar "F", FVar "G"]
              val svComp = EApp (EApp (svCompApp, svF), svG)

              val totCompApp = elimAllVars proofCompTotal [FVar "A", FVar "B", FVar "C", FVar "F", FVar "G"]
              val totComp = EApp (EApp (EApp (totCompApp, EVar "hSetComp"), totF), totG)
            in
              EPair (relComp, EPair (svComp, totComp))
            end))))

  (* ========================================================================= *)
  (* 4. Ticket TKT-036: Injective, Surjective & Bijective Class Maps & Inverses *)
  (* ========================================================================= *)

  (* 4.1 Composition Preserves Injectivity:
     forall F:Class. forall G:Class.
       isInjectiveRel(F) -> isInjectiveRel(G) -> isInjectiveRel(mkMapComp(G, F))
  *)
  val proofCompPreservesInj : Expr =
    introAllVars [("F", ClassSort), ("G", ClassSort)]
      (ELam ("hInjF", isInjectiveRel (FVar "F"),
        ELam ("hInjG", isInjectiveRel (FVar "G"),
          introAllVars [("x1", ClassSort), ("x2", ClassSort), ("z", ClassSort)]
            (ELam ("hConj", TProd (TIn (CDunaevPair (FVar "x1", FVar "z"), mkMapComp (FVar "G", FVar "F")),
                                   TIn (CDunaevPair (FVar "x2", FVar "z"), mkMapComp (FVar "G", FVar "F"))),
              let
                val h1 = EFst (EVar "hConj")
                val h2 = ESnd (EVar "hConj")
                val elim1 = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, FVar "F"), FVar "G"), FVar "x1"), FVar "z")
                val elim2 = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, FVar "F"), FVar "G"), FVar "x2"), FVar "z")
                val ex1 = EApp (elim1, h1)
                val ex2 = EApp (elim2, h2)
              in
                EUnpack (ex1, "y1_wit", "hY1",
                  EUnpack (ex2, "y2_wit", "hY2",
                    let
                      val y1 = FVar "y1_wit"
                      val y2 = FVar "y2_wit"
                      val inF1 = EFst (EVar "hY1")
                      val inG1 = ESnd (EVar "hY1")
                      val inF2 = EFst (EVar "hY2")
                      val inG2 = ESnd (EVar "hY2")
                      val step1 = ETApp (ETApp (proofInjectiveComp, FVar "F"), FVar "G")
                      val step2 = EApp (EApp (step1, EVar "hInjF"), EVar "hInjG")
                      val step3 = elimAllVars step2 [FVar "x1", FVar "x2", y1, y2, FVar "z"]
                      val step4 = EApp (EApp (EApp (EApp (step3, inF1), inG1), inF2), inG2)
                    in
                      step4
                    end))
              end)))))

  (* 4.2 Composition Preserves Surjectivity:
     forall B:Class. forall C:Class. forall F:Class. forall G:Class.
       (forall u:Class. forall w:Class. forall v:Class. [u, v]_D in F -> [v, w]_D in G -> Set([u, w]_D)) ->
         isRelBetween(B, C, G) -> isSurjectiveRel(F, B) -> isSurjectiveRel(G, C) ->
           isSurjectiveRel(mkMapComp(G, F), C)
  *)
  val proofCompPreservesSurj : Expr =
    introAllVars [("B", ClassSort), ("C", ClassSort), ("F", ClassSort), ("G", ClassSort)]
      (ELam ("hSetComp", TPi ("u", ClassSort, TPi ("w", ClassSort, TPi ("v", ClassSort,
                           TArrow (TIn (CDunaevPair (FVar "u", FVar "v"), FVar "F"),
                             TArrow (TIn (CDunaevPair (FVar "v", FVar "w"), FVar "G"),
                               TSet (CDunaevPair (FVar "u", FVar "w"))))))),
        ELam ("hRelG", isRelBetween (FVar "B", FVar "C", FVar "G"),
          ELam ("hSurjF", isSurjectiveRel (FVar "F", FVar "B"),
            ELam ("hSurjG", isSurjectiveRel (FVar "G", FVar "C"),
              ETLam ("z", ClassSort,
                ELam ("hZinC", TIn (FVar "z", FVar "C"),
                  let
                    val exY = EApp (ETApp (EVar "hSurjG", FVar "z"), EVar "hZinC")
                  in
                    EUnpack (exY, "y_wit", "hY",
                      let
                        val y = FVar "y_wit"
                        val inG = EVar "hY"
                        val relG_inst = EApp (ETApp (ETApp (EVar "hRelG", y), FVar "z"), inG)
                        val yInB = EFst relG_inst
                        val exX = EApp (ETApp (EVar "hSurjF", y), yInB)
                      in
                        EUnpack (exX, "x_wit", "hX",
                          let
                            val x = FVar "x_wit"
                            val inF = EVar "hX"
                            val hSetXZ = EApp (EApp (ETApp (ETApp (ETApp (EVar "hSetComp", x), FVar "z"), y), inF), inG)
                            val introComp = elimAllVars proofCompPairIntro [FVar "F", FVar "G", x, y, FVar "z"]
                            val inComp = EApp (EApp (EApp (introComp, hSetXZ), inF), inG)
                            val targetTy = TSigma ("x0", ClassSort,
                                             TIn (CDunaevPair (FVar "x0", FVar "z"), mkMapComp (FVar "G", FVar "F")))
                          in
                            EPack (x, inComp, targetTy)
                          end)
                      end)
                  end)))))))

  (* 4.3 Single-Valued Relation Implies Injective Converse:
     forall R:Class. isSingleValued(R) -> isInjectiveRel(mkConverseRel(R))
  *)
  val proofSingleValuedToInjectiveInv : Expr =
    ETLam ("R", ClassSort,
      ELam ("hSV", isSingleValued (FVar "R"),
        introAllVars [("x1", ClassSort), ("x2", ClassSort), ("y", ClassSort)]
          (ELam ("hConj", TProd (TIn (CDunaevPair (FVar "x1", FVar "y"), mkConverseRel (FVar "R")),
                                 TIn (CDunaevPair (FVar "x2", FVar "y"), mkConverseRel (FVar "R"))),
            let
              val h1 = EFst (EVar "hConj")
              val h2 = ESnd (EVar "hConj")
              val elim1 = ETApp (ETApp (ETApp (proofConversePairElim, FVar "R"), FVar "x1"), FVar "y")
              val inR1 = EApp (elim1, h1)
              val elim2 = ETApp (ETApp (ETApp (proofConversePairElim, FVar "R"), FVar "x2"), FVar "y")
              val inR2 = EApp (elim2, h2)
              val svInst = ETApp (ETApp (ETApp (EVar "hSV", FVar "y"), FVar "x1"), FVar "x2")
            in
              EApp (svInst, EPair (inR1, inR2))
            end))))

  (* 4.4 Converse Inverts Relational Endpoints:
     forall A:Class. forall B:Class. forall F:Class.
       isRelBetween(A, B, F) -> isRelBetween(B, A, mkConverseRel(F))
  *)
  val proofConverseRelBetween : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("F", ClassSort)]
      (ELam ("hRel", isRelBetween (FVar "A", FVar "B", FVar "F"),
        introAllVars [("u_0", ClassSort), ("v_0", ClassSort)]
          (ELam ("hInConv", TIn (CDunaevPair (FVar "u_0", FVar "v_0"), mkConverseRel (FVar "F")),
            let
              val elimConv = ETApp (ETApp (ETApp (proofConversePairElim, FVar "F"), FVar "u_0"), FVar "v_0")
              val inF = EApp (elimConv, EVar "hInConv")
              val relInst = ETApp (ETApp (EVar "hRel", FVar "v_0"), FVar "u_0")
              val vuPair = EApp (relInst, inF)
            in
              EPair (ESnd vuPair, EFst vuPair)
            end))))

  (* 4.5 Left Inverse Cancellation Elimination:
     forall F:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkMapComp(mkConverseRel(F), F) -> isInjectiveRel(F) -> u = v
  *)
  val proofCompLeftInverseElim : Expr =
    introAllVars [("F", ClassSort), ("u_0", ClassSort), ("v_0", ClassSort)]
      (ELam ("hInComp", TIn (CDunaevPair (FVar "u_0", FVar "v_0"), mkMapComp (mkConverseRel (FVar "F"), FVar "F")),
        ELam ("hInj", isInjectiveRel (FVar "F"),
          let
            val elimComp = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, FVar "F"), mkConverseRel (FVar "F")), FVar "u_0"), FVar "v_0")
            val exW = EApp (elimComp, EVar "hInComp")
          in
            EUnpack (exW, "w_wit", "hW",
              let
                val w = FVar "w_wit"
                val inF = EFst (EVar "hW")
                val inConv = ESnd (EVar "hW")
                val elimConv = ETApp (ETApp (ETApp (proofConversePairElim, FVar "F"), w), FVar "v_0")
                val inF2 = EApp (elimConv, inConv)
                val injInst = ETApp (ETApp (ETApp (EVar "hInj", FVar "u_0"), FVar "v_0"), w)
              in
                EApp (injInst, EPair (inF, inF2))
              end)
          end)))

  (* 4.6 Right Inverse Cancellation Elimination:
     forall F:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkMapComp(F, mkConverseRel(F)) -> isSingleValued(F) -> u = v
  *)
  val proofCompRightInverseElim : Expr =
    introAllVars [("F", ClassSort), ("u_0", ClassSort), ("v_0", ClassSort)]
      (ELam ("hInComp", TIn (CDunaevPair (FVar "u_0", FVar "v_0"), mkMapComp (FVar "F", mkConverseRel (FVar "F"))),
        ELam ("hSV", isSingleValued (FVar "F"),
          let
            val elimComp = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, mkConverseRel (FVar "F")), FVar "F"), FVar "u_0"), FVar "v_0")
            val exW = EApp (elimComp, EVar "hInComp")
          in
            EUnpack (exW, "w_wit", "hW",
              let
                val w = FVar "w_wit"
                val inConv = EFst (EVar "hW")
                val inF = ESnd (EVar "hW")
                val elimConv = ETApp (ETApp (ETApp (proofConversePairElim, FVar "F"), FVar "u_0"), w)
                val inF1 = EApp (elimConv, inConv)
                val svInst = ETApp (ETApp (ETApp (EVar "hSV", w), FVar "u_0"), FVar "v_0")
              in
                EApp (svInst, EPair (inF1, inF))
              end)
          end)))

  (* 4.7 Left Inverse Cancellation Introduction:
     forall F:Class. forall x:Class. forall y:Class.
       Set([x, x]_D) -> Set([y, x]_D) -> [x, y]_D in F ->
         [x, x]_D in mkMapComp(mkConverseRel(F), F)
  *)
  val proofCompLeftInverseIntro : Expr =
    introAllVars [("F", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hSetXX", TSet (CDunaevPair (FVar "x", FVar "x")),
        ELam ("hSetYX", TSet (CDunaevPair (FVar "y", FVar "x")),
          ELam ("hXYinF", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "F"),
            let
              val introConv = ETApp (ETApp (ETApp (proofConverseIntro, FVar "F"), FVar "y"), FVar "x")
              val inConv = EApp (EApp (introConv, EVar "hSetYX"), EVar "hXYinF")
              val introComp = elimAllVars proofCompPairIntro [FVar "F", mkConverseRel (FVar "F"), FVar "x", FVar "y", FVar "x"]
              val inComp = EApp (EApp (EApp (introComp, EVar "hSetXX"), EVar "hXYinF"), inConv)
            in
              inComp
            end))))

  (* 4.8 Right Inverse Cancellation Introduction:
     forall F:Class. forall x:Class. forall y:Class.
       Set([y, y]_D) -> Set([y, x]_D) -> [x, y]_D in F ->
         [y, y]_D in mkMapComp(F, mkConverseRel(F))
  *)
  val proofCompRightInverseIntro : Expr =
    introAllVars [("F", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hSetYY", TSet (CDunaevPair (FVar "y", FVar "y")),
        ELam ("hSetYX", TSet (CDunaevPair (FVar "y", FVar "x")),
          ELam ("hXYinF", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "F"),
            let
              val introConv = ETApp (ETApp (ETApp (proofConverseIntro, FVar "F"), FVar "y"), FVar "x")
              val inConv = EApp (EApp (introConv, EVar "hSetYX"), EVar "hXYinF")
              val introComp = elimAllVars proofCompPairIntro [mkConverseRel (FVar "F"), FVar "F", FVar "y", FVar "x", FVar "y"]
              val inComp = EApp (EApp (EApp (introComp, EVar "hSetYY"), inConv), EVar "hXYinF")
            in
              inComp
            end))))

end;
