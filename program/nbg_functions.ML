(**
  set_theory_prover/program/nbg_functions.ML
  Single-Valued Functions, Injections & Endpoint Equality Combinators in NBG.
  Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (Ticket TKT-627).
**)

structure NBGFunctions =
struct

  open NBGCompiler
  open NBGTactics

  (* Definition: Single-valued relation (functional property) *)
  (* forall x:Class. forall y1:Class. forall y2:Class. ([x, y1]_D in f /\ [x, y2]_D in f) -> y1 = y2 *)
  fun isSingleValued (f: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y1", ClassSort,
        TPi ("y2", ClassSort,
          TArrow (
            TProd (
              TIn (CDunaevPair (FVar "x", FVar "y1"), f),
              TIn (CDunaevPair (FVar "x", FVar "y2"), f)
            ),
            TEq (FVar "y1", FVar "y2")
          ))))

  (* Definition: Injective relation *)
  (* forall x1:Class. forall x2:Class. forall y:Class. ([x1, y]_D in f /\ [x2, y]_D in f) -> x1 = x2 *)
  fun isInjectiveRel (f: Term) : Type =
    TPi ("x1", ClassSort,
      TPi ("x2", ClassSort,
        TPi ("y", ClassSort,
          TArrow (
            TProd (
              TIn (CDunaevPair (FVar "x1", FVar "y"), f),
              TIn (CDunaevPair (FVar "x2", FVar "y"), f)
            ),
            TEq (FVar "x1", FVar "x2")
          ))))

  (* Definition: Surjective relation onto class B *)
  (* forall y:Class. y in B -> exists x:Class. [x, y]_D in f *)
  fun isSurjectiveRel (f: Term, b: Term) : Type =
    TPi ("y", ClassSort,
      TArrow (
        TIn (FVar "y", b),
        TSigma ("x", ClassSort,
          TIn (CDunaevPair (FVar "x", FVar "y"), f)
        )))

  (* Definition: Bijective relation between classes *)
  (* isSingleValued(f) /\ (isInjectiveRel(f) /\ isSurjectiveRel(f, B)) *)
  fun isBijectiveRel (f: Term, b: Term) : Type =
    TProd (
      isSingleValued f,
      TProd (
        isInjectiveRel f,
        isSurjectiveRel (f, b)
      ))

  (* Theorem: Shared right endpoint equality *)
  (* forall y1:Class. forall y2:Class. forall t:Class. (y1 = t /\ y2 = t) -> y1 = y2 *)
  val proofSharedRightEndpointEq : Expr =
    introAllVars [("y1", ClassSort), ("y2", ClassSort), ("t", ClassSort)]
      (ELam ("h", TProd (TEq (FVar "y1", FVar "t"), TEq (FVar "y2", FVar "t")),
        ETrans (EFst (EVar "h"), ESym (ESnd (EVar "h")))))

  (* Theorem: Shared left endpoint equality *)
  (* forall x1:Class. forall x2:Class. forall s:Class. (s = x1 /\ s = x2) -> x1 = x2 *)
  val proofSharedLeftEndpointEq : Expr =
    introAllVars [("x1", ClassSort), ("x2", ClassSort), ("s", ClassSort)]
      (ELam ("h", TProd (TEq (FVar "s", FVar "x1"), TEq (FVar "s", FVar "x2")),
        ETrans (ESym (EFst (EVar "h")), ESnd (EVar "h"))))

  (* Theorem: Subclass transitivity *)
  (* forall A:Class. forall B:Class. forall C:Class. (A c= B /\ B c= C) -> A c= C *)
  val proofSubclassTrans : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("C", ClassSort)]
      (ELam ("h", TProd (TSub (FVar "A", FVar "B"), TSub (FVar "B", FVar "C")),
        let
          val unAB = EUnfold (EFst (EVar "h"), TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TIn (FVar "z", FVar "B"))))
          val unBC = EUnfold (ESnd (EVar "h"), TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "B"), TIn (FVar "z", FVar "C"))))
          val body =
            ETLam ("z", ClassSort,
              ELam ("hzA", TIn (FVar "z", FVar "A"),
                EApp (ETApp (unBC, FVar "z"), EApp (ETApp (unAB, FVar "z"), EVar "hzA"))))
        in
          EFold (body, TSub (FVar "A", FVar "C"))
        end))

  (* Theorem: Single-valuedness curried elimination *)
  (* forall f:Class. isSingleValued(f) -> forall x:Class. forall y1:Class. forall y2:Class. [x, y1]_D in f -> [x, y2]_D in f -> y1 = y2 *)
  val proofSingleValuedElim : Expr =
    ETLam ("f", ClassSort,
      ELam ("hSV", isSingleValued (FVar "f"),
        introAllVars [("x", ClassSort), ("y1", ClassSort), ("y2", ClassSort)]
          (ELam ("h1", TIn (CDunaevPair (FVar "x", FVar "y1"), FVar "f"),
            ELam ("h2", TIn (CDunaevPair (FVar "x", FVar "y2"), FVar "f"),
              EApp (ETApp (ETApp (ETApp (EVar "hSV", FVar "x"), FVar "y1"), FVar "y2"),
                    EPair (EVar "h1", EVar "h2")))))))

  (* Theorem: Injective relation curried elimination *)
  (* forall f:Class. isInjectiveRel(f) -> forall x1:Class. forall x2:Class. forall y:Class. [x1, y]_D in f -> [x2, y]_D in f -> x1 = x2 *)
  val proofInjectiveRelElim : Expr =
    ETLam ("f", ClassSort,
      ELam ("hInj", isInjectiveRel (FVar "f"),
        introAllVars [("x1", ClassSort), ("x2", ClassSort), ("y", ClassSort)]
          (ELam ("h1", TIn (CDunaevPair (FVar "x1", FVar "y"), FVar "f"),
            ELam ("h2", TIn (CDunaevPair (FVar "x2", FVar "y"), FVar "f"),
              EApp (ETApp (ETApp (ETApp (EVar "hInj", FVar "x1"), FVar "x2"), FVar "y"),
                    EPair (EVar "h1", EVar "h2")))))))

  (* Theorem: Composition of single-valued relations preserves single-valuedness *)
  (* forall R:Class. forall S:Class.
       isSingleValued(R) ->
       isSingleValued(S) ->
       forall x:Class. forall y1:Class. forall y2:Class. forall z1:Class. forall z2:Class.
         [x, y1]_D in R -> [y1, z1]_D in S ->
         [x, y2]_D in R -> [y2, z2]_D in S ->
         z1 = z2 *)
  val proofSingleValuedComp : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort)]
      (ELam ("hR", isSingleValued (FVar "R"),
        ELam ("hS", isSingleValued (FVar "S"),
          introAllVars [("x", ClassSort), ("y1", ClassSort), ("y2", ClassSort), ("z1", ClassSort), ("z2", ClassSort)]
            (ELam ("hR1", TIn (CDunaevPair (FVar "x", FVar "y1"), FVar "R"),
              ELam ("hS1", TIn (CDunaevPair (FVar "y1", FVar "z1"), FVar "S"),
                ELam ("hR2", TIn (CDunaevPair (FVar "x", FVar "y2"), FVar "R"),
                  ELam ("hS2", TIn (CDunaevPair (FVar "y2", FVar "z2"), FVar "S"),
                    let
                      val y1_eq_y2 =
                        EApp (ETApp (ETApp (ETApp (EVar "hR", FVar "x"), FVar "y1"), FVar "y2"),
                              EPair (EVar "hR1", EVar "hR2"))
                      val hS1_rewritten =
                        ERewrite (y1_eq_y2, "u", TIn (CDunaevPair (FVar "u", FVar "z1"), FVar "S"), EVar "hS1")
                      val z1_eq_z2 =
                        EApp (ETApp (ETApp (ETApp (EVar "hS", FVar "y2"), FVar "z1"), FVar "z2"),
                              EPair (hS1_rewritten, EVar "hS2"))
                    in
                      z1_eq_z2
                    end))))))))

  (* Theorem: Composition of injective relations preserves injectivity *)
  (* forall R:Class. forall S:Class.
       isInjectiveRel(R) ->
       isInjectiveRel(S) ->
       forall x1:Class. forall x2:Class. forall y1:Class. forall y2:Class. forall z:Class.
         [x1, y1]_D in R -> [y1, z]_D in S ->
         [x2, y2]_D in R -> [y2, z]_D in S ->
         x1 = x2 *)
  val proofInjectiveComp : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort)]
      (ELam ("hR", isInjectiveRel (FVar "R"),
        ELam ("hS", isInjectiveRel (FVar "S"),
          introAllVars [("x1", ClassSort), ("x2", ClassSort), ("y1", ClassSort), ("y2", ClassSort), ("z", ClassSort)]
            (ELam ("hR1", TIn (CDunaevPair (FVar "x1", FVar "y1"), FVar "R"),
              ELam ("hS1", TIn (CDunaevPair (FVar "y1", FVar "z"), FVar "S"),
                ELam ("hR2", TIn (CDunaevPair (FVar "x2", FVar "y2"), FVar "R"),
                  ELam ("hS2", TIn (CDunaevPair (FVar "y2", FVar "z"), FVar "S"),
                    let
                      val y1_eq_y2 =
                        EApp (ETApp (ETApp (ETApp (EVar "hS", FVar "y1"), FVar "y2"), FVar "z"),
                              EPair (EVar "hS1", EVar "hS2"))
                      val hR1_rewritten =
                        ERewrite (y1_eq_y2, "u", TIn (CDunaevPair (FVar "x1", FVar "u"), FVar "R"), EVar "hR1")
                      val x1_eq_x2 =
                        EApp (ETApp (ETApp (ETApp (EVar "hR", FVar "x1"), FVar "x2"), FVar "y2"),
                              EPair (hR1_rewritten, EVar "hR2"))
                    in
                      x1_eq_x2
                    end))))))))

  (* Theorem: Bijective relation single-valued projection *)
  val proofBijectiveElimSV : Expr =
    ETLam ("f", ClassSort,
      ETLam ("b", ClassSort,
        ELam ("hBij", isBijectiveRel (FVar "f", FVar "b"),
          EFst (EVar "hBij"))))

  (* Theorem: Bijective relation injectivity projection *)
  val proofBijectiveElimInj : Expr =
    ETLam ("f", ClassSort,
      ETLam ("b", ClassSort,
        ELam ("hBij", isBijectiveRel (FVar "f", FVar "b"),
          EFst (ESnd (EVar "hBij")))))

  (* Theorem: Bijective relation surjectivity projection *)
  val proofBijectiveElimSurj : Expr =
    ETLam ("f", ClassSort,
      ETLam ("b", ClassSort,
        ELam ("hBij", isBijectiveRel (FVar "f", FVar "b"),
          ESnd (ESnd (EVar "hBij")))))

  (* ========================================================================= *)
  (* TKT-650: Cartesian Products & Relational Inverses over Dunaev Pairs       *)
  (* ========================================================================= *)

  (* Definition: Cartesian product of two classes A x B over Dunaev pairs *)
  (* { p : Class | exists u:Class. exists v:Class. (u in A /\ v in B) /\ p = [u, v]_D } *)
  fun cartesianProd (a: Term, b: Term) : Term =
    mkDunaevCartesian (a, b)

  (* Definition: Relational inverse R^{-1} over Dunaev pairs *)
  (* { p : Class | exists u:Class. exists v:Class. p = [u, v]_D /\ [v, u]_D in R } *)
  fun relationalInverse (r: Term) : Term =
    mkConverseRel r

  (* Definition: Domain class Dom(R) over Dunaev pairs *)
  (* { x : Class | exists y:Class. [x, y]_D in R } *)
  fun relDomain (r: Term) : Term =
    CKappa ("x",
      TSigma ("y", ClassSort,
        TIn (CDunaevPair (FVar "x", FVar "y"), r)
      ))

  (* Internal helper: Given hInInv : [u, v]_D in relationalInverse(r), derive [v, u]_D in r *)
  fun elimRelationalInversePair (r: Term) (u: Term) (v: Term) (hInInv: Expr) : Expr =
    let
      val fvs = unionVars (freeVarsTerm r) (unionVars (freeVarsTerm u) (freeVarsTerm v))
      val aVar = freshVar "_a" fvs
      val bVar = freshVar "_b" (aVar :: fvs)
      val haName = freshVar "_ha" (bVar :: aVar :: fvs)
      val hbName = freshVar "_hb" (haName :: bVar :: aVar :: fvs)
      val p = CDunaevPair (u, v)
      val phi =
        TSigma ("u", ClassSort,
          TSigma ("v", ClassSort,
            TProd (
              TIn (CDunaevPair (FVar "v", FVar "u"), r),
              TEq (FVar "p", CDunaevPair (FVar "u", FVar "v"))
            )))
      val compr = EAxCompr ("p", phi, p)
      val exU = ESnd (EApp (EFst compr, hInInv))
      val inR_ba = EFst (EVar hbName)
      val pairEq = ESnd (EVar hbName)
      val projUV = EAxDunaevPairProj (u, v)
      val projAB = EAxDunaevPairProj (FVar aVar, FVar bVar)
      val pr1Eq =
        ERewrite (pairEq, "_q", TEq (CPr1 (FVar "_q"), u), EFst projUV)
      val a_eq_u = ETrans (ESym (EFst projAB), pr1Eq)
      val pr2Eq =
        ERewrite (pairEq, "_q", TEq (CPr2 (FVar "_q"), v), ESnd projUV)
      val b_eq_v = ETrans (ESym (ESnd projAB), pr2Eq)
      val step1 =
        ERewrite (a_eq_u, "_z", TIn (CDunaevPair (FVar bVar, FVar "_z"), r), inR_ba)
      val step2 =
        ERewrite (b_eq_v, "_z", TIn (CDunaevPair (FVar "_z", u), r), step1)
    in
      EUnpack (exU, aVar, haName,
        EUnpack (EVar haName, bVar, hbName, step2))
    end

  (* Internal helper: Given hInR : [v, u]_D in r, derive [u, v]_D in relationalInverse(r) *)
  fun introRelationalInversePair (r: Term) (u: Term) (v: Term) (hInR: Expr) : Expr =
    let
      val p = CDunaevPair (u, v)
      val q = CDunaevPair (v, u)
      val hSetQ = EApp (EAxHeredity (q, r), hInR)
      val axSwap = EAxiom ("ax_dunaev_pair_swap_set", axDunaevPairSwapSet)
      val hSetP = EApp (ETApp (ETApp (axSwap, v), u), hSetQ)
      val phi =
        TSigma ("u", ClassSort,
          TSigma ("v", ClassSort,
            TProd (
              TIn (CDunaevPair (FVar "v", FVar "u"), r),
              TEq (FVar "p", CDunaevPair (FVar "u", FVar "v"))
            )))
      val compr = EAxCompr ("p", phi, p)
      val innerSigmaTy =
        TSigma ("v", ClassSort,
          TProd (
            TIn (CDunaevPair (FVar "v", u), r),
            TEq (p, CDunaevPair (u, FVar "v"))
          ))
      val outerSigmaTy =
        TSigma ("u", ClassSort,
          TSigma ("v", ClassSort,
            TProd (
              TIn (CDunaevPair (FVar "v", FVar "u"), r),
              TEq (p, CDunaevPair (FVar "u", FVar "v"))
            )))
      val exWitness =
        EPack (u,
          EPack (v, EPair (hInR, ERefl p), innerSigmaTy),
          outerSigmaTy)
    in
      EApp (ESnd compr, EPair (hSetP, exWitness))
    end

  (* Theorem: Cartesian product introduction (`prod_intro`) *)
  (* forall A:Class. forall B:Class. forall x:Class. forall y:Class.
       (x in A /\ y in B) -> [x, y]_D in cartesianProd(A, B) *)
  val proofCartesianProdIntro : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hAB", TProd (TIn (FVar "x", FVar "A"), TIn (FVar "y", FVar "B")),
        let
          val x = FVar "x"
          val y = FVar "y"
          val a = FVar "A"
          val b = FVar "B"
          val p = CDunaevPair (x, y)
          val hxSet = EApp (EAxHeredity (x, a), EFst (EVar "hAB"))
          val hySet = EApp (EAxHeredity (y, b), ESnd (EVar "hAB"))
          val axPairSet = EAxiom ("ax_dunaev_pair_set", axDunaevPairSet)
          val hpSet = EApp (ETApp (ETApp (axPairSet, x), y), EPair (hxSet, hySet))
          val phi =
            TSigma ("u", ClassSort,
              TSigma ("v", ClassSort,
                TProd (
                  TProd (TIn (FVar "u", a), TIn (FVar "v", b)),
                  TEq (FVar "p", CDunaevPair (FVar "u", FVar "v"))
                )))
          val compr = EAxCompr ("p", phi, p)
          val innerSigmaTy =
            TSigma ("v", ClassSort,
              TProd (
                TProd (TIn (x, a), TIn (FVar "v", b)),
                TEq (p, CDunaevPair (x, FVar "v"))
              ))
          val outerSigmaTy =
            TSigma ("u", ClassSort,
              TSigma ("v", ClassSort,
                TProd (
                  TProd (TIn (FVar "u", a), TIn (FVar "v", b)),
                  TEq (p, CDunaevPair (FVar "u", FVar "v"))
                )))
          val exWitness =
            EPack (x,
              EPack (y, EPair (EVar "hAB", ERefl p), innerSigmaTy),
              outerSigmaTy)
        in
          EApp (ESnd compr, EPair (hpSet, exWitness))
        end))

  (* Theorem: Cartesian product left elimination (`prod_elim_left`) *)
  (* forall A:Class. forall B:Class. forall x:Class. forall y:Class.
       [x, y]_D in cartesianProd(A, B) -> x in A *)
  val proofCartesianProdElimLeft : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hInProd", TIn (CDunaevPair (FVar "x", FVar "y"), cartesianProd (FVar "A", FVar "B")),
        let
          val x = FVar "x"
          val y = FVar "y"
          val a = FVar "A"
          val b = FVar "B"
          val p = CDunaevPair (x, y)
          val phi =
            TSigma ("u", ClassSort,
              TSigma ("v", ClassSort,
                TProd (
                  TProd (TIn (FVar "u", a), TIn (FVar "v", b)),
                  TEq (FVar "p", CDunaevPair (FVar "u", FVar "v"))
                )))
          val compr = EAxCompr ("p", phi, p)
          val exU = ESnd (EApp (EFst compr, EVar "hInProd"))
          val uInA = EFst (EFst (EVar "hv"))
          val pairEq = ESnd (EVar "hv")
          val projXY = EAxDunaevPairProj (x, y)
          val projUV = EAxDunaevPairProj (FVar "u0", FVar "v0")
          val pr1Eq = ERewrite (pairEq, "_q", TEq (CPr1 (FVar "_q"), x), EFst projXY)
          val u_eq_x = ETrans (ESym (EFst projUV), pr1Eq)
        in
          EUnpack (exU, "u0", "hu",
            EUnpack (EVar "hu", "v0", "hv",
              ERewrite (u_eq_x, "_z", TIn (FVar "_z", a), uInA)))
        end))

  (* Theorem: Cartesian product right elimination (`prod_elim_right`) *)
  (* forall A:Class. forall B:Class. forall x:Class. forall y:Class.
       [x, y]_D in cartesianProd(A, B) -> y in B *)
  val proofCartesianProdElimRight : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hInProd", TIn (CDunaevPair (FVar "x", FVar "y"), cartesianProd (FVar "A", FVar "B")),
        let
          val x = FVar "x"
          val y = FVar "y"
          val a = FVar "A"
          val b = FVar "B"
          val p = CDunaevPair (x, y)
          val phi =
            TSigma ("u", ClassSort,
              TSigma ("v", ClassSort,
                TProd (
                  TProd (TIn (FVar "u", a), TIn (FVar "v", b)),
                  TEq (FVar "p", CDunaevPair (FVar "u", FVar "v"))
                )))
          val compr = EAxCompr ("p", phi, p)
          val exU = ESnd (EApp (EFst compr, EVar "hInProd"))
          val vInB = ESnd (EFst (EVar "hv"))
          val pairEq = ESnd (EVar "hv")
          val projXY = EAxDunaevPairProj (x, y)
          val projUV = EAxDunaevPairProj (FVar "u0", FVar "v0")
          val pr2Eq = ERewrite (pairEq, "_q", TEq (CPr2 (FVar "_q"), y), ESnd projXY)
          val v_eq_y = ETrans (ESym (ESnd projUV), pr2Eq)
        in
          EUnpack (exU, "u0", "hu",
            EUnpack (EVar "hu", "v0", "hv",
              ERewrite (v_eq_y, "_z", TIn (FVar "_z", b), vInB)))
        end))

  (* Theorem: Relational inverse involution (`proofInverseInvolutive`) *)
  (* forall R:Class. forall x:Class. forall y:Class.
       ([x, y]_D in R <-> [x, y]_D in relationalInverse(relationalInverse(R))) *)
  val proofInverseInvolutive : Expr =
    introAllVars [("R", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (let
        val r = FVar "R"
        val invR = relationalInverse r
        val invInvR = relationalInverse invR
        val x = FVar "x"
        val y = FVar "y"
        val xy = CDunaevPair (x, y)
        val fwd =
          ELam ("hInR", TIn (xy, r),
            let
              val hInInv = introRelationalInversePair r y x (EVar "hInR")
            in
              introRelationalInversePair invR x y hInInv
            end)
        val bwd =
          ELam ("hInInv2", TIn (xy, invInvR),
            let
              val hInInv = elimRelationalInversePair invR x y (EVar "hInInv2")
            in
              elimRelationalInversePair r y x hInInv
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* Theorem: Bijection inverse preservation (`proofBijectiveInverse`) *)
  (* forall f:Class. forall B:Class.
       isBijectiveRel(f, B) ->
       (isSingleValued(relationalInverse(f)) /\
        (isInjectiveRel(relationalInverse(f)) /\
         isSurjectiveRel(relationalInverse(f), relDomain(f)))) *)
  val proofBijectiveInverse : Expr =
    introAllVars [("f", ClassSort), ("B", ClassSort)]
      (ELam ("hBij", isBijectiveRel (FVar "f", FVar "B"),
        let
          val f = FVar "f"
          val invF = relationalInverse f
          val domF = relDomain f
          val hSV = EFst (EVar "hBij")
          val hInj = EFst (ESnd (EVar "hBij"))
          (* 1. Single-valuedness of f^{-1} from injectivity of f *)
          val svInv =
            introAllVars [("y", ClassSort), ("x1", ClassSort), ("x2", ClassSort)]
              (ELam ("hPair",
                TProd (
                  TIn (CDunaevPair (FVar "y", FVar "x1"), invF),
                  TIn (CDunaevPair (FVar "y", FVar "x2"), invF)
                ),
                let
                  val h1 = elimRelationalInversePair f (FVar "y") (FVar "x1") (EFst (EVar "hPair"))
                  val h2 = elimRelationalInversePair f (FVar "y") (FVar "x2") (ESnd (EVar "hPair"))
                in
                  EApp (ETApp (ETApp (ETApp (hInj, FVar "x1"), FVar "x2"), FVar "y"),
                        EPair (h1, h2))
                end))
          (* 2. Injectivity of f^{-1} from single-valuedness of f *)
          val injInv =
            introAllVars [("y1", ClassSort), ("y2", ClassSort), ("x", ClassSort)]
              (ELam ("hPair",
                TProd (
                  TIn (CDunaevPair (FVar "y1", FVar "x"), invF),
                  TIn (CDunaevPair (FVar "y2", FVar "x"), invF)
                ),
                let
                  val h1 = elimRelationalInversePair f (FVar "y1") (FVar "x") (EFst (EVar "hPair"))
                  val h2 = elimRelationalInversePair f (FVar "y2") (FVar "x") (ESnd (EVar "hPair"))
                in
                  EApp (ETApp (ETApp (ETApp (hSV, FVar "x"), FVar "y1"), FVar "y2"),
                        EPair (h1, h2))
                end))
          (* 3. Surjectivity of f^{-1} onto Dom(f) *)
          val domPhi = TSigma ("y", ClassSort, TIn (CDunaevPair (FVar "x", FVar "y"), f))
          val surjInv =
            ETLam ("y", ClassSort,
              ELam ("hyDom", TIn (FVar "y", domF),
                let
                  val comprDom = EAxCompr ("x", domPhi, FVar "y")
                  val exY0 = ESnd (EApp (EFst comprDom, EVar "hyDom"))
                  val targetSigma =
                    TSigma ("x", ClassSort,
                      TIn (CDunaevPair (FVar "x", FVar "y"), invF))
                  val inInv = introRelationalInversePair f (FVar "x0") (FVar "y") (EVar "hyx0")
                in
                  EUnpack (exY0, "x0", "hyx0",
                    EPack (FVar "x0", inInv, targetSigma))
                end))
        in
          EPair (svInv, EPair (injInv, surjInv))
        end))

end;
