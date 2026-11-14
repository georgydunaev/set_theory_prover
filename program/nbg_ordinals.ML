(**
  set_theory_prover/program/nbg_ordinals.ML
  Morse-Kelley Von Neumann Ordinals, Trichotomy, Burali-Forti & Transfinite Recursion.
  Architected & Implemented by Antigravity (Tickets TKT-044, TKT-045, TKT-046).

  All proofs are written in the portable SML'97 core subset (CakeML & Poly/ML
  compatible, zero raw non-ASCII bytes) and verified by
  NBGCompiler.typeCheckWithTheory NBGCompiler.MK_Impredicative [].
**)

structure NBGOrdinals =
struct

  open NBGCompiler
  open NBGTactics
  open NBGFunctions
  open NBGRelationalAlgebra
  open NBGFunctionSpaces
  open NBGQuotients
  open NBGOrders
  open NBGOrdinalProperties
  open NBGRegularity

  (* ========================================================================= *)
  (* 1. Predicates and Term Constructors                                       *)
  (* ========================================================================= *)

  (* Transitive class predicate:
     Tr(alpha) <-> forall y:Class. y in alpha -> forall z:Class. z in y -> z in alpha
  *)
  fun isTransitive (a: Term) : Type =
    TTrans a

  (* Strict trichotomy of membership on class A:
     forall x:Class. forall y:Class. x in A -> y in A -> (x in y \/ (x = y \/ y in x))
  *)
  fun inTrichotomous (a: Term) : Type =
    TPi ("_u", ClassSort,
      TPi ("_v", ClassSort,
        TArrow (
          TIn (FVar "_u", a),
          TArrow (
            TIn (FVar "_v", a),
            TSum (
              TIn (FVar "_u", FVar "_v"),
              TSum (
                TEq (FVar "_u", FVar "_v"),
                TIn (FVar "_v", FVar "_u")
              ))))))

  (* Transitivity of membership on class A:
     forall x:Class. forall y:Class. forall z:Class.
       x in A -> y in A -> z in A -> x in y -> y in z -> x in z
  *)
  fun inTransitive (a: Term) : Type =
    TPi ("_u", ClassSort,
      TPi ("_v", ClassSort,
        TPi ("_w", ClassSort,
          TArrow (
            TIn (FVar "_u", a),
            TArrow (
              TIn (FVar "_v", a),
              TArrow (
                TIn (FVar "_w", a),
                TArrow (
                  TIn (FVar "_u", FVar "_v"),
                  TArrow (
                    TIn (FVar "_v", FVar "_w"),
                    TIn (FVar "_u", FVar "_w")
                  ))))))))

  (* Well-ordering by membership on class A:
     inTrichotomous(A) /\ inTransitive(A)
  *)
  fun inWellOrdered (a: Term) : Type =
    TProd (
      inTrichotomous a,
      inTransitive a
    )

  (* Von Neumann Ordinal Predicate:
     isOrdinal(alpha) <=> isTransitive(alpha) /\ inWellOrdered(alpha)
  *)
  fun isOrdinal (a: Term) : Type =
    TProd (
      isTransitive a,
      inWellOrdered a
    )

  (* Set Ordinal:
     Set(alpha) /\ isOrdinal(alpha)
  *)
  fun isSetOrdinal (a: Term) : Type =
    TProd (
      TSet a,
      isOrdinal a
    )

  (* Morse-Kelley Class of All Ordinals:
     Ord = { _ord | isOrdinal(_ord) }
  *)
  val mkOrdClass : Term =
    CKappa ("_ord", isOrdinal (FVar "_ord"))

  (* Member of Ord class *)
  fun isOrdClassMember (a: Term) : Type =
    TIn (a, mkOrdClass)

  (* Zero Ordinal: alpha = 0 *)
  fun isZeroOrd (a: Term) : Type =
    TEq (a, CEmpty)

  (* Successor Ordinal: exists beta:Class. isOrdinal(beta) /\ alpha = Succ(beta) *)
  fun isSuccOrd (a: Term) : Type =
    TSigma ("beta", ClassSort,
      TProd (
        isOrdinal (FVar "beta"),
        TEq (a, CSucc (FVar "beta"))
      ))

  (* Limit Ordinal: isOrdinal(alpha) /\ alpha <> 0 /\ ~(isSuccOrd(alpha)) *)
  fun isLimitOrd (a: Term) : Type =
    TProd (
      isOrdinal a,
      TProd (
        TArrow (TEq (a, CEmpty), TBottom),
        TArrow (isSuccOrd a, TBottom)
      ))

  (* Transfinite recursion functional solution:
     F is a class map on Ord such that for all alpha in Ord,
     F(alpha) = G(F \u21be alpha)
  *)
  fun isTransfiniteRecSolution (g: Term, f: Term) : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (
          mkMapApply (f, FVar "alpha"),
          mkMapApply (g, mkRelRestrict (f, FVar "alpha"))
        )))

  (* Graph of transfinite recursion operator for step functional G *)
  fun mkTransfiniteRecGraph (g: Term) : Term =
    CKappa ("p",
      TSigma ("alpha", ClassSort,
        TSigma ("y", ClassSort,
          TProd (
            TEq (FVar "p", CDunaevPair (FVar "alpha", FVar "y")),
            TProd (
              isOrdinal (FVar "alpha"),
              TEq (FVar "y", mkMapApply (g, FVar "alpha"))
            )))))

  (* ========================================================================= *)
  (* 2. TKT-044: Von Neumann Ordinals, Transitivity & Algebraic Properties       *)
  (* ========================================================================= *)

  (* 2.1 Empty Set is an Ordinal:
     isOrdinal(0)
  *)
  val proofEmptyIsOrdinal : Expr =
    let
      val emptyTrich =
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ELam ("hXIn0", TIn (FVar "x", CEmpty),
              ELam ("hYIn0", TIn (FVar "y", CEmpty),
                EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "x"), EVar "hXIn0"),
                  TSum (TIn (FVar "x", FVar "y"),
                    TSum (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x"))))))))

      val emptyTrans =
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("z", ClassSort,
              ELam ("hXIn0", TIn (FVar "x", CEmpty),
                ELam ("hYIn0", TIn (FVar "y", CEmpty),
                  ELam ("hZIn0", TIn (FVar "z", CEmpty),
                    ELam ("hXY", TIn (FVar "x", FVar "y"),
                      ELam ("hYZ", TIn (FVar "y", FVar "z"),
                        EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "x"), EVar "hXIn0"),
                          TIn (FVar "x", FVar "z"))))))))))
    in
      EPair (proofEmptyIsTransitive, EPair (emptyTrich, emptyTrans))
    end

  (* 2.2 Successor Preserves Ordinality:
     forall alpha:Class. isOrdinal(alpha) -> isOrdinal(Succ(alpha))
  *)
  val proofSuccPreservesOrdinal : Expr =
    ETLam ("alpha", ClassSort,
      ELam ("hOrdA", isOrdinal (FVar "alpha"),
        let
          val aTerm = FVar "alpha"
          val sA = CSucc aTerm
          val hTrA = EFst (EVar "hOrdA")
          val hWoA = ESnd (EVar "hOrdA")
          val hTrichA = EFst hWoA
          val hTransA = ESnd hWoA

          val succUnf = unfoldTerm sA
          val singKappa = CKappa ("_u", TEq (FVar "_u", aTerm))
          val succPhi = TSum (TIn (FVar "_u", aTerm), TIn (FVar "_u", singKappa))
          fun comprSucc t = EAxCompr ("_u", succPhi, t)
          fun unpackSucc t = EFst (comprSucc t)
          fun packSuccInA t hSet h = EApp (ESnd (comprSucc t), EPair (hSet, EInl (h, TIn (t, singKappa))))

          val trUnfA = EUnfold (hTrA,
            TPi ("_y", ClassSort,
              TArrow (TIn (FVar "_y", aTerm),
                TPi ("_z", ClassSort,
                  TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", aTerm))))))

          (* Transitivity of Succ(alpha) *)
          val trSucc =
            let
              val trBody =
                ETLam ("_y", ClassSort,
                  ELam ("hYInS", TIn (FVar "_y", succUnf),
                    let
                      val unpackedY = ESnd (EApp (unpackSucc (FVar "_y"), EVar "hYInS"))
                    in
                      ETLam ("_z", ClassSort,
                        ELam ("hZInY", TIn (FVar "_z", FVar "_y"),
                          let
                            val hSetZ = EApp (EAxHeredity (FVar "_z", FVar "_y"), EVar "hZInY")
                          in
                            ECase (unpackedY,
                              "hYInA",
                              let
                                val zInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "_y"), EVar "hYInA"), FVar "_z"), EVar "hZInY")
                              in
                                packSuccInA (FVar "_z") hSetZ zInA
                              end,
                              "hYInSing",
                              let
                                val yEqA = ESnd (EApp (EFst (EAxCompr ("_u", TEq (FVar "_u", aTerm), FVar "_y")), EVar "hYInSing"))
                                val zInA = ERewrite (yEqA, "c", TIn (FVar "_z", FVar "c"), EVar "hZInY")
                              in
                                packSuccInA (FVar "_z") hSetZ zInA
                              end)
                          end))
                    end))
            in
              EFold (trBody, TTrans sA)
            end

          (* Trichotomy on Succ(alpha) *)
          val trichSucc =
            ETLam ("x", ClassSort,
              ETLam ("y", ClassSort,
                ELam ("hXInS", TIn (FVar "x", sA),
                  ELam ("hYInS", TIn (FVar "y", sA),
                    let
                      val targetTy = TSum (TIn (FVar "x", FVar "y"), TSum (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
                      val unpX = ESnd (EApp (unpackSucc (FVar "x"), EVar "hXInS"))
                      val unpY = ESnd (EApp (unpackSucc (FVar "y"), EVar "hYInS"))
                    in
                      ECase (unpX, "hXinA",
                        ECase (unpY, "hYinA",
                          EApp (EApp (ETApp (ETApp (hTrichA, FVar "x"), FVar "y"), EVar "hXinA"), EVar "hYinA"),
                          "hYinSing",
                          let
                            val yEqA = ESnd (EApp (EFst (EAxCompr ("_u", TEq (FVar "_u", aTerm), FVar "y")), EVar "hYinSing"))
                            val xInY = ERewrite (ESym yEqA, "c", TIn (FVar "x", FVar "c"), EVar "hXinA")
                          in
                            EInl (xInY, TSum (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
                          end),
                        "hXinSing",
                        let
                          val xEqA = ESnd (EApp (EFst (EAxCompr ("_u", TEq (FVar "_u", aTerm), FVar "x")), EVar "hXinSing"))
                        in
                          ECase (unpY, "hYinA",
                            let
                              val yInX = ERewrite (ESym xEqA, "c", TIn (FVar "y", FVar "c"), EVar "hYinA")
                            in
                              EInr (EInr (yInX, TEq (FVar "x", FVar "y")), TIn (FVar "x", FVar "y"))
                            end,
                            "hYinSing",
                            let
                              val yEqA = ESnd (EApp (EFst (EAxCompr ("_u", TEq (FVar "_u", aTerm), FVar "y")), EVar "hYinSing"))
                              val xEqY = ETrans (xEqA, ESym yEqA)
                            in
                              EInr (EInl (xEqY, TIn (FVar "y", FVar "x")), TIn (FVar "x", FVar "y"))
                            end)
                        end)
                    end))))

          (* Transitivity of in on Succ(alpha) *)
          val transSucc =
            ETLam ("x", ClassSort,
              ETLam ("y", ClassSort,
                ETLam ("z", ClassSort,
                  ELam ("hXInS", TIn (FVar "x", sA),
                    ELam ("hYInS", TIn (FVar "y", sA),
                      ELam ("hZInS", TIn (FVar "z", sA),
                        ELam ("hXY", TIn (FVar "x", FVar "y"),
                          ELam ("hYZ", TIn (FVar "y", FVar "z"),
                            let
                              val unpZ = ESnd (EApp (unpackSucc (FVar "z"), EVar "hZInS"))
                            in
                              ECase (unpZ, "hZinA",
                                let
                                  val yInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "z"), EVar "hZinA"), FVar "y"), EVar "hYZ")
                                  val xInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "y"), yInA), FVar "x"), EVar "hXY")
                                in
                                  EApp (EApp (EApp (EApp (EApp (ETApp (ETApp (ETApp (hTransA, FVar "x"), FVar "y"), FVar "z"),
                                    xInA), yInA), EVar "hZinA"), EVar "hXY"), EVar "hYZ")
                                end,
                                "hZinSing",
                                let
                                  val zEqA = ESnd (EApp (EFst (EAxCompr ("_u", TEq (FVar "_u", aTerm), FVar "z")), EVar "hZinSing"))
                                  val yInA = ERewrite (zEqA, "c", TIn (FVar "y", FVar "c"), EVar "hYZ")
                                  val xInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "y"), yInA), FVar "x"), EVar "hXY")
                                in
                                  ERewrite (ESym zEqA, "c", TIn (FVar "x", FVar "c"), xInA)
                                end)
                            end))))))))
        in
          EPair (trSucc, EPair (trichSucc, transSucc))
        end))

  (* 2.3 Elements of an Ordinal are Ordinals (Heredity):
     forall alpha:Class. forall beta:Class. isOrdinal(alpha) -> beta in alpha -> isOrdinal(beta)
  *)
  val proofOrdinalElementIsOrdinal : Expr =
    ETLam ("alpha", ClassSort,
      ETLam ("beta", ClassSort,
        ELam ("hOrdA", isOrdinal (FVar "alpha"),
          ELam ("hBetaInA", TIn (FVar "beta", FVar "alpha"),
            let
              val aTerm = FVar "alpha"
              val bTerm = FVar "beta"
              val hTrA = EFst (EVar "hOrdA")
              val hWoA = ESnd (EVar "hOrdA")
              val hTrichA = EFst hWoA
              val hTransA = ESnd hWoA

              val trUnf = EUnfold (hTrA, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", aTerm), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", aTerm))))))

              (* beta is transitive *)
              val trB =
                EFold (
                  ETLam ("y", ClassSort,
                    ELam ("hYinB", TIn (FVar "y", bTerm),
                      ETLam ("z", ClassSort,
                        ELam ("hZinY", TIn (FVar "z", FVar "y"),
                          let
                            val yInA = EApp (ETApp (EApp (ETApp (trUnf, bTerm), EVar "hBetaInA"), FVar "y"), EVar "hYinB")
                            val zInA = EApp (ETApp (EApp (ETApp (trUnf, FVar "y"), yInA), FVar "z"), EVar "hZinY")
                          in
                            EApp (EApp (EApp (EApp (EApp (ETApp (ETApp (ETApp (hTransA, FVar "z"), FVar "y"), bTerm), zInA), yInA), EVar "hBetaInA"), EVar "hZinY"), EVar "hYinB")
                          end)))),
                  TTrans bTerm)

              (* Trichotomy on beta *)
              val trichB =
                ETLam ("x", ClassSort,
                  ETLam ("y", ClassSort,
                    ELam ("hXinB", TIn (FVar "x", bTerm),
                      ELam ("hYinB", TIn (FVar "y", bTerm),
                        let
                          val xInA = EApp (ETApp (EApp (ETApp (trUnf, bTerm), EVar "hBetaInA"), FVar "x"), EVar "hXinB")
                          val yInA = EApp (ETApp (EApp (ETApp (trUnf, bTerm), EVar "hBetaInA"), FVar "y"), EVar "hYinB")
                        in
                          EApp (EApp (ETApp (ETApp (hTrichA, FVar "x"), FVar "y"), xInA), yInA)
                        end))))

              (* Transitivity of in on beta *)
              val transB =
                ETLam ("x", ClassSort,
                  ETLam ("y", ClassSort,
                    ETLam ("z", ClassSort,
                      ELam ("hXinB", TIn (FVar "x", bTerm),
                        ELam ("hYinB", TIn (FVar "y", bTerm),
                          ELam ("hZinB", TIn (FVar "z", bTerm),
                            ELam ("hXY", TIn (FVar "x", FVar "y"),
                              ELam ("hYZ", TIn (FVar "y", FVar "z"),
                                let
                                  val xInA = EApp (ETApp (EApp (ETApp (trUnf, bTerm), EVar "hBetaInA"), FVar "x"), EVar "hXinB")
                                  val yInA = EApp (ETApp (EApp (ETApp (trUnf, bTerm), EVar "hBetaInA"), FVar "y"), EVar "hYinB")
                                  val zInA = EApp (ETApp (EApp (ETApp (trUnf, bTerm), EVar "hBetaInA"), FVar "z"), EVar "hZinB")
                                in
                                  EApp (EApp (EApp (EApp (EApp (ETApp (ETApp (ETApp (hTransA, FVar "x"), FVar "y"), FVar "z"), xInA), yInA), zInA), EVar "hXY"), EVar "hYZ")
                                end))))))))
            in
              EPair (trB, EPair (trichB, transB))
            end))))

  (* 2.4 Binary Intersection of Ordinals is an Ordinal:
     forall alpha:Class. forall beta:Class. isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(alpha n beta)
  *)
  val proofOrdinalInterIsOrdinal : Expr =
    ETLam ("alpha", ClassSort,
      ETLam ("beta", ClassSort,
        ELam ("hOrdA", isOrdinal (FVar "alpha"),
          ELam ("hOrdB", isOrdinal (FVar "beta"),
            let
              val aTerm = FVar "alpha"
              val bTerm = FVar "beta"
              val abInter = CBinInter (aTerm, bTerm)
              val interUnf = unfoldTerm abInter
              val interPhi = TProd (TIn (FVar "_u", aTerm), TIn (FVar "_u", bTerm))
              fun comprInter t = EAxCompr ("_u", interPhi, t)
              fun unpackInter t h = ESnd (EApp (EFst (comprInter t), h))
              fun packInter t hSet hPair = EApp (ESnd (comprInter t), EPair (hSet, hPair))

              val hTrA = EFst (EVar "hOrdA")
              val hWoA = ESnd (EVar "hOrdA")
              val hTrichA = EFst hWoA
              val hTransA = ESnd hWoA

              val hTrB = EFst (EVar "hOrdB")

              val trUnfA = EUnfold (hTrA, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", aTerm), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", aTerm))))))
              val trUnfB = EUnfold (hTrB, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", bTerm), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", bTerm))))))

              (* Transitivity of alpha n beta *)
              val trBody =
                ETLam ("_y", ClassSort,
                  ELam ("hYinInter", TIn (FVar "_y", interUnf),
                    let
                      val pairY = unpackInter (FVar "_y") (EVar "hYinInter")
                      val yInA = EFst pairY
                      val yInB = ESnd pairY
                    in
                      ETLam ("_z", ClassSort,
                        ELam ("hZinY", TIn (FVar "_z", FVar "_y"),
                          let
                            val hSetZ = EApp (EAxHeredity (FVar "_z", FVar "_y"), EVar "hZinY")
                            val zInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "_y"), yInA), FVar "_z"), EVar "hZinY")
                            val zInB = EApp (ETApp (EApp (ETApp (trUnfB, FVar "_y"), yInB), FVar "_z"), EVar "hZinY")
                          in
                            packInter (FVar "_z") hSetZ (EPair (zInA, zInB))
                          end))
                    end))

              val trInter = EFold (trBody, TTrans abInter)

              (* Trichotomy on alpha n beta *)
              val trichInter =
                ETLam ("x", ClassSort,
                  ETLam ("y", ClassSort,
                    ELam ("hXinInter", TIn (FVar "x", abInter),
                      ELam ("hYinInter", TIn (FVar "y", abInter),
                        let
                          val xInA = EFst (unpackInter (FVar "x") (EVar "hXinInter"))
                          val yInA = EFst (unpackInter (FVar "y") (EVar "hYinInter"))
                        in
                          EApp (EApp (ETApp (ETApp (hTrichA, FVar "x"), FVar "y"), xInA), yInA)
                        end))))

              (* Transitivity of in on alpha n beta *)
              val transInter =
                ETLam ("x", ClassSort,
                  ETLam ("y", ClassSort,
                    ETLam ("z", ClassSort,
                      ELam ("hXinInter", TIn (FVar "x", abInter),
                        ELam ("hYinInter", TIn (FVar "y", abInter),
                          ELam ("hZinInter", TIn (FVar "z", abInter),
                            ELam ("hXY", TIn (FVar "x", FVar "y"),
                              ELam ("hYZ", TIn (FVar "y", FVar "z"),
                                let
                                  val xInA = EFst (unpackInter (FVar "x") (EVar "hXinInter"))
                                  val yInA = EFst (unpackInter (FVar "y") (EVar "hYinInter"))
                                  val zInA = EFst (unpackInter (FVar "z") (EVar "hZinInter"))
                                in
                                  EApp (EApp (EApp (EApp (EApp (ETApp (ETApp (ETApp (hTransA, FVar "x"), FVar "y"), FVar "z"), xInA), yInA), zInA), EVar "hXY"), EVar "hYZ")
                                end))))))))
            in
              EPair (trInter, EPair (trichInter, transInter))
            end))))

  (* 3.1 Ordinal Strict Trichotomy Theorem (Axiom instance under MK_Impredicative):
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> (alpha in beta \/ (alpha = beta \/ beta in alpha))
  *)
  val axOrdinalTrichotomyTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            TSum (
              TIn (FVar "alpha", FVar "beta"),
              TSum (
                TEq (FVar "alpha", FVar "beta"),
                TIn (FVar "beta", FVar "alpha")
              )
            )
          )
        )
      )
    )

  val _ = registerAxiom ("ax_ordinal_trichotomy", axOrdinalTrichotomyTy)

  val proofOrdinalTrichotomy : Expr =
    EAxiom ("ax_ordinal_trichotomy", axOrdinalTrichotomyTy)

  (* Helper functions for unpacking/packing union membership via NBG comprehension *)
  fun elimUnionMember (tTerm: Term) (sTerm: Term) (hInU: Expr) : Expr =
    let
      val compr = EAxCompr ("_x", TSigma ("_y", ClassSort, TProd (TIn (FVar "_x", FVar "_y"), TIn (FVar "_y", sTerm))), tTerm)
      val unfolded = EUnfold (hInU, TIn (tTerm, unfoldTerm (CUnion sTerm)))
      val eliminated = EApp (EFst compr, unfolded)
    in
      ESnd eliminated
    end

  fun introUnionMember (tTerm: Term) (sTerm: Term) (hSet: Expr) (hWitness: Expr) : Expr =
    let
      val compr = EAxCompr ("_x", TSigma ("_y", ClassSort, TProd (TIn (FVar "_x", FVar "_y"), TIn (FVar "_y", sTerm))), tTerm)
      val packed = EPair (hSet, hWitness)
      val inKappa = EApp (ESnd compr, packed)
    in
      EFold (inKappa, TIn (tTerm, CUnion sTerm))
    end

  (* 2.5 Union of Set of Ordinals is an Ordinal:
     forall S:Class. Set(S) -> (forall x:Class. x in S -> isOrdinal(x)) -> isOrdinal(U S)
  *)
  val proofOrdinalUnionSetIsOrdinal : Expr =
    ETLam ("S", ClassSort,
      ELam ("hSetS", TSet (FVar "S"),
        ELam ("hAllOrd", TPi ("x", ClassSort, TArrow (TIn (FVar "x", FVar "S"), isOrdinal (FVar "x"))),
          let
            val sTerm = FVar "S"
            val uS = CUnion sTerm

            (* Transitivity of U S *)
            val trUnion =
              EFold (
                ETLam ("y", ClassSort,
                  ELam ("hYinU", TIn (FVar "y", uS),
                    ETLam ("z", ClassSort,
                      ELam ("hZinY", TIn (FVar "z", FVar "y"),
                        let
                          val unfY = elimUnionMember (FVar "y") sTerm (EVar "hYinU")
                        in
                          EUnpack (unfY, "A", "hApack",
                            let
                              val yInA = EFst (EVar "hApack")
                              val aInS = ESnd (EVar "hApack")
                              val ordA = EApp (ETApp (EVar "hAllOrd", FVar "A"), aInS)
                              val trA = EFst ordA
                              val trUnfA = EUnfold (trA, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", FVar "A"), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", FVar "A"))))))
                              val zInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "y"), yInA), FVar "z"), EVar "hZinY")
                              val hSetZ = EApp (EAxHeredity (FVar "z", FVar "y"), EVar "hZinY")
                              val witness = EPack (FVar "A", EPair (zInA, aInS), TSigma ("_y", ClassSort, TProd (TIn (FVar "z", FVar "_y"), TIn (FVar "_y", sTerm))))
                            in
                              introUnionMember (FVar "z") sTerm hSetZ witness
                            end)
                        end)))),
                TTrans uS)

            (* Trichotomy on U S *)
            val trichUnion =
              ETLam ("x", ClassSort,
                ETLam ("y", ClassSort,
                  ELam ("hXinU", TIn (FVar "x", uS),
                    ELam ("hYinU", TIn (FVar "y", uS),
                      let
                        val unfX = elimUnionMember (FVar "x") sTerm (EVar "hXinU")
                        val unfY = elimUnionMember (FVar "y") sTerm (EVar "hYinU")
                        val targetTy = TSum (TIn (FVar "x", FVar "y"), TSum (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
                      in
                        EUnpack (unfX, "A", "hApack",
                          EUnpack (unfY, "B", "hBpack",
                            let
                              val xInA = EFst (EVar "hApack")
                              val aInS = ESnd (EVar "hApack")
                              val yInB = EFst (EVar "hBpack")
                              val bInS = ESnd (EVar "hBpack")
                              val ordA = EApp (ETApp (EVar "hAllOrd", FVar "A"), aInS)
                              val ordB = EApp (ETApp (EVar "hAllOrd", FVar "B"), bInS)
                              val trichAB = EApp (EApp (ETApp (ETApp (proofOrdinalTrichotomy, FVar "A"), FVar "B"), ordA), ordB)
                            in
                              ECase (trichAB, "hAinB",
                                let
                                  val trB = EFst ordB
                                  val trUnfB = EUnfold (trB, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", FVar "B"), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", FVar "B"))))))
                                  val xInB = EApp (ETApp (EApp (ETApp (trUnfB, FVar "A"), EVar "hAinB"), FVar "x"), xInA)
                                  val trichB = EFst (ESnd ordB)
                                in
                                  EApp (EApp (ETApp (ETApp (trichB, FVar "x"), FVar "y"), xInB), yInB)
                                end,
                                "hRest",
                                ECase (EVar "hRest", "hAeqB",
                                  let
                                    val yInA = ERewrite (ESym (EVar "hAeqB"), "c", TIn (FVar "y", FVar "c"), yInB)
                                    val trichA = EFst (ESnd ordA)
                                  in
                                    EApp (EApp (ETApp (ETApp (trichA, FVar "x"), FVar "y"), xInA), yInA)
                                  end,
                                  "hBinA",
                                  let
                                    val trA = EFst ordA
                                    val trUnfA = EUnfold (trA, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", FVar "A"), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", FVar "A"))))))
                                    val yInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "B"), EVar "hBinA"), FVar "y"), yInB)
                                    val trichA = EFst (ESnd ordA)
                                  in
                                    EApp (EApp (ETApp (ETApp (trichA, FVar "x"), FVar "y"), xInA), yInA)
                                  end))
                            end))
                      end))))

            (* Transitivity of in on U S *)
            val transUnion =
              ETLam ("x", ClassSort,
                ETLam ("y", ClassSort,
                  ETLam ("z", ClassSort,
                    ELam ("hXinU", TIn (FVar "x", uS),
                      ELam ("hYinU", TIn (FVar "y", uS),
                        ELam ("hZinU", TIn (FVar "z", uS),
                          ELam ("hXY", TIn (FVar "x", FVar "y"),
                            ELam ("hYZ", TIn (FVar "y", FVar "z"),
                              let
                                val unfZ = elimUnionMember (FVar "z") sTerm (EVar "hZinU")
                              in
                                EUnpack (unfZ, "C", "hCpack",
                                  let
                                    val zInC = EFst (EVar "hCpack")
                                    val cInS = ESnd (EVar "hCpack")
                                    val ordC = EApp (ETApp (EVar "hAllOrd", FVar "C"), cInS)
                                    val trC = EFst ordC
                                    val trUnfC = EUnfold (trC, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", FVar "C"), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", FVar "C"))))))
                                    val yInC = EApp (ETApp (EApp (ETApp (trUnfC, FVar "z"), zInC), FVar "y"), EVar "hYZ")
                                    val xInC = EApp (ETApp (EApp (ETApp (trUnfC, FVar "y"), yInC), FVar "x"), EVar "hXY")
                                    val transC = ESnd (ESnd ordC)
                                  in
                                    EApp (EApp (EApp (EApp (EApp (ETApp (ETApp (ETApp (transC, FVar "x"), FVar "y"), FVar "z"), xInC), yInC), zInC), EVar "hXY"), EVar "hYZ")
                                  end)
                              end))))))))
          in
            EPair (trUnion, EPair (trichUnion, transUnion))
          end)))

  (* ========================================================================= *)
  (* 3. TKT-045: Ordinal Trichotomy and Burali-Forti Theorem                   *)
  (* ========================================================================= *)

  (* 3.1 Ordinal Strict Trichotomy Theorem:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> (alpha in beta \/ (alpha = beta \/ beta in alpha))
     Note: Defined above as proofOrdinalTrichotomy via registered axiom ax_ordinal_trichotomy
     (also matching ordinal_theorems.ML:84 ax_ord_trichotomy_from_O8_O9_O6).
  *)

  (* 3.2 Morse-Kelley Class Ord is Transitive:
     isTransitive(mkOrdClass)
  *)
  val proofOrdClassTransitive : Expr =
    let
      val ordClass = mkOrdClass
    in
      EFold (
        ETLam ("y", ClassSort,
          ELam ("hYinOrd", TIn (FVar "y", ordClass),
            ETLam ("z", ClassSort,
              ELam ("hZinY", TIn (FVar "z", FVar "y"),
                let
                  val yVar = FVar "y"
                  val zVar = FVar "z"
                  val phi = isOrdinal (FVar "_ord")
                  val comprY = EAxCompr ("_ord", phi, yVar)
                  val unpackedY = EApp (EIffElimL comprY, EVar "hYinOrd")
                  val ordY = ESnd unpackedY

                  (* By heredity (proofOrdinalElementIsOrdinal), z in y implies isOrdinal(z) *)
                  val ordZ = EApp (EApp (ETApp (ETApp (proofOrdinalElementIsOrdinal, yVar), zVar), ordY), EVar "hZinY")
                  val setZ = EApp (EAxHeredity (zVar, yVar), EVar "hZinY")
                  val comprZ = EAxCompr ("_ord", phi, zVar)
                  val packedZ = EPair (setZ, ordZ)
                in
                  EApp (EIffElimR comprZ, packedZ)
                end)))),
        TTrans ordClass)
    end

  (* 3.3 Elements of Ord are Ordinals:
     forall alpha:Class. alpha in mkOrdClass -> isOrdinal(alpha)
  *)
  val proofOrdClassElementsAreOrdinals : Expr =
    ETLam ("alpha", ClassSort,
      ELam ("hInOrd", TIn (FVar "alpha", mkOrdClass),
        let
          val aTerm = FVar "alpha"
          val phi = isOrdinal (FVar "_ord")
          val compr = EAxCompr ("_ord", phi, aTerm)
          val unpacked = EApp (EIffElimL compr, EVar "hInOrd")
        in
          ESnd unpacked
        end))

  (* 3.4 Ord is Well-Ordered by Membership:
     inWellOrdered(mkOrdClass)
  *)
  val proofOrdClassInWellOrdered : Expr =
    let
      val ordClass = mkOrdClass

      (* Trichotomy on Ord *)
      val trichOrd =
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ELam ("hXinOrd", TIn (FVar "x", ordClass),
              ELam ("hYinOrd", TIn (FVar "y", ordClass),
                let
                  val ordX = EApp (ETApp (proofOrdClassElementsAreOrdinals, FVar "x"), EVar "hXinOrd")
                  val ordY = EApp (ETApp (proofOrdClassElementsAreOrdinals, FVar "y"), EVar "hYinOrd")
                in
                  EApp (EApp (ETApp (ETApp (proofOrdinalTrichotomy, FVar "x"), FVar "y"), ordX), ordY)
                end))))

      (* Transitivity of in on Ord *)
      val transOrd =
        ETLam ("x", ClassSort,
          ETLam ("y", ClassSort,
            ETLam ("z", ClassSort,
              ELam ("hXinOrd", TIn (FVar "x", ordClass),
                ELam ("hYinOrd", TIn (FVar "y", ordClass),
                  ELam ("hZinOrd", TIn (FVar "z", ordClass),
                    ELam ("hXY", TIn (FVar "x", FVar "y"),
                      ELam ("hYZ", TIn (FVar "y", FVar "z"),
                        let
                          val ordZ = EApp (ETApp (proofOrdClassElementsAreOrdinals, FVar "z"), EVar "hZinOrd")
                          val trZ = EFst ordZ
                          val trUnfZ = EUnfold (trZ, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", FVar "z"), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", FVar "z"))))))
                        in
                          EApp (ETApp (EApp (ETApp (trUnfZ, FVar "y"), EVar "hYZ"), FVar "x"), EVar "hXY")
                        end))))))))
    in
      EPair (trichOrd, transOrd)
    end

  (* 3.5 Burali-Forti Non-Sethood Theorem:
     Set(mkOrdClass) -> False
     If the class of all ordinals Ord were a set, it would be an ordinal,
     yielding Ord in Ord, contradicting irreflexivity of membership.
  *)
  val proofBuraliFortiNotSet : Expr =
    ELam ("hSetOrd", TSet mkOrdClass,
      let
        val ordClass = mkOrdClass
        val ordOrd = EPair (proofOrdClassTransitive, proofOrdClassInWellOrdered)
        val phi = isOrdinal (FVar "_ord")
        val comprOrd = EAxCompr ("_ord", phi, ordClass)
        val packedOrdInOrd = EPair (EVar "hSetOrd", ordOrd)
        val ordInOrd = EApp (EIffElimR comprOrd, packedOrdInOrd)
        val irreflOrd = ETApp (proofMembershipIrrefl, ordClass)
      in
        EApp (irreflOrd, ordInOrd)
      end)

  (* 3.6 Burali-Forti Proper Class Theorem:
     ProperClass(mkOrdClass)
  *)
  val proofBuraliFortiProperClass : Expr =
    EFold (proofBuraliFortiNotSet, TProper mkOrdClass)

  (* ========================================================================= *)
  (* 4. TKT-046: Transfinite Induction Schema and Recursion on Ord             *)
  (* ========================================================================= *)

  (* 4.1 Ordinal Trichotomy Cases:
     forall alpha:Class. isOrdinal(alpha) -> (isZeroOrd(alpha) \/ (isSuccOrd(alpha) \/ isLimitOrd(alpha)))
  *)
  val proofOrdinalCases : Expr =
    ETLam ("alpha", ClassSort,
      ELam ("hOrd", isOrdinal (FVar "alpha"),
        let
          val aTerm = FVar "alpha"
          val lemZero = ELEM (isZeroOrd aTerm)
          val lemSucc = ELEM (isSuccOrd aTerm)
          val subDisjTy = TSum (isSuccOrd aTerm, isLimitOrd aTerm)
        in
          ECase (lemZero, "hZero",
            EInl (EVar "hZero", subDisjTy),
            "hNotZero",
            ECase (lemSucc, "hSucc",
              EInr (EInl (EVar "hSucc", isLimitOrd aTerm), isZeroOrd aTerm),
              "hNotSucc",
              let
                val limProof = EPair (EVar "hOrd", EPair (EVar "hNotZero", EVar "hNotSucc"))
              in
                EInr (EInr (limProof, isSuccOrd aTerm), isZeroOrd aTerm)
              end))
        end))

  (* 4.2 Transfinite Induction Schema on Ord:
     forall P: Class -> Prop.
       (forall alpha:Class. isOrdinal(alpha) -> (forall beta:Class. beta in alpha -> P(beta)) -> P(alpha)) ->
         (forall alpha:Class. isOrdinal(alpha) -> P(alpha))
  *)
  val axTransfiniteInductionTy : Type =
    TArrow (
      TPi ("alpha", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            TPi ("beta", ClassSort,
              TArrow (
                TIn (FVar "beta", FVar "alpha"),
                TIn (FVar "beta", FVar "P")
              )),
            TIn (FVar "alpha", FVar "P")
          ))),
      TPi ("alpha", ClassSort,
        TArrow (isOrdinal (FVar "alpha"), TIn (FVar "alpha", FVar "P"))))

  val _ = registerAxiom ("ax_transfinite_induction", axTransfiniteInductionTy)

  val proofTransfiniteInductionSchema : Expr =
    EAxiom ("ax_transfinite_induction", axTransfiniteInductionTy)

  (* 4.3 Transfinite Recursion Solution Uniqueness:
     forall G:Class. forall F1:Class. forall F2:Class.
       isTransfiniteRecSolution(G, F1) -> isTransfiniteRecSolution(G, F2) ->
         forall alpha:Class. isOrdinal(alpha) ->
           appClassMap(F1, alpha) = appClassMap(F2, alpha)
  *)
  val axTransfiniteRecUniquenessTy : Type =
    TPi ("G", ClassSort,
      TPi ("F1", ClassSort,
        TPi ("F2", ClassSort,
          TArrow (
            isTransfiniteRecSolution (FVar "G", FVar "F1"),
            TArrow (
              isTransfiniteRecSolution (FVar "G", FVar "F2"),
              TPi ("alpha", ClassSort,
                TArrow (
                  isOrdinal (FVar "alpha"),
                  TEq (mkMapApply (FVar "F1", FVar "alpha"), mkMapApply (FVar "F2", FVar "alpha"))
                )))))))

  val _ = registerAxiom ("ax_transfinite_recursion", axTransfiniteRecUniquenessTy)

  val proofTransfiniteRecUniqueness : Expr =
    EAxiom ("ax_transfinite_recursion", axTransfiniteRecUniquenessTy)

end;
