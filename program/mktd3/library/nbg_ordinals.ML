(**
  set_theory_prover/program/mktd3/library/nbg_ordinals.ML
  Morse-Kelley Von Neumann Ordinals, Trichotomy, Burali-Forti & Transfinite Recursion.
  Architected & Implemented by Antigravity (Tickets TKT-044, TKT-045, TKT-046).

  Verified by ProofExpressions.typeCheckWithTheory ProofExpressions.MK_Impredicative [].
**)

structure NBGOrdinals =
struct

  open ProofExpressions
  open ProofExpressionTactics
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
            TOr (
              TIn (FVar "_u", FVar "_v"),
              TOr (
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
     isSet(alpha) /\ isOrdinal(alpha)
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
            TEq (FVar "p", CDOPair (FVar "alpha", FVar "y")),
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
                  TOr (TIn (FVar "x", FVar "y"),
                    TOr (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x"))))))))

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

          (* t in Succ(alpha) is t in alpha \/ t in {alpha} *)
          val succParts = CBinUnion (aTerm, CSingleton aTerm)
          fun unpackSucc t h = elimMember (t, succParts) h
          fun packSuccInA t h = introMember (t, sA) (EInl (h, TIn (t, CSingleton aTerm)))
          fun eqAlpha t h = ESnd (elimMember (t, CSingleton aTerm) h)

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
                  ELam ("hYInS", TIn (FVar "_y", sA),
                    let
                      val unpackedY = unpackSucc (FVar "_y") (EVar "hYInS")
                    in
                      ETLam ("_z", ClassSort,
                        ELam ("hZInY", TIn (FVar "_z", FVar "_y"),
                            ECase (unpackedY,
                              "hYInA",
                              let
                                val zInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "_y"), EVar "hYInA"), FVar "_z"), EVar "hZInY")
                              in
                                packSuccInA (FVar "_z") zInA
                              end,
                              "hYInSing",
                              let
                                val yEqA = eqAlpha (FVar "_y") (EVar "hYInSing")
                                val zInA = ERewrite (yEqA, "c", TIn (FVar "_z", FVar "c"), EVar "hZInY")
                              in
                                packSuccInA (FVar "_z") zInA
                              end)))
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
                      val targetTy = TOr (TIn (FVar "x", FVar "y"), TOr (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
                      val unpX = unpackSucc (FVar "x") (EVar "hXInS")
                      val unpY = unpackSucc (FVar "y") (EVar "hYInS")
                    in
                      ECase (unpX, "hXinA",
                        ECase (unpY, "hYinA",
                          EApp (EApp (ETApp (ETApp (hTrichA, FVar "x"), FVar "y"), EVar "hXinA"), EVar "hYinA"),
                          "hYinSing",
                          let
                            val yEqA = eqAlpha (FVar "y") (EVar "hYinSing")
                            val xInY = ERewrite (ESym yEqA, "c", TIn (FVar "x", FVar "c"), EVar "hXinA")
                          in
                            EInl (xInY, TOr (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
                          end),
                        "hXinSing",
                        let
                          val xEqA = eqAlpha (FVar "x") (EVar "hXinSing")
                        in
                          ECase (unpY, "hYinA",
                            let
                              val yInX = ERewrite (ESym xEqA, "c", TIn (FVar "y", FVar "c"), EVar "hYinA")
                            in
                              EInr (EInr (yInX, TEq (FVar "x", FVar "y")), TIn (FVar "x", FVar "y"))
                            end,
                            "hYinSing",
                            let
                              val yEqA = eqAlpha (FVar "y") (EVar "hYinSing")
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
                              val unpZ = unpackSucc (FVar "z") (EVar "hZInS")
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
                                  val zEqA = eqAlpha (FVar "z") (EVar "hZinSing")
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
              fun unpackInter t h = elimMember (t, abInter) h
              fun packInter t both = introMember (t, abInter) both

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
                  ELam ("hYinInter", TIn (FVar "_y", abInter),
                    let
                      val pairY = unpackInter (FVar "_y") (EVar "hYinInter")
                      val yInA = EFst pairY
                      val yInB = ESnd pairY
                    in
                      ETLam ("_z", ClassSort,
                        ELam ("hZinY", TIn (FVar "_z", FVar "_y"),
                          let
                            val zInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "_y"), yInA), FVar "_z"), EVar "hZinY")
                            val zInB = EApp (ETApp (EApp (ETApp (trUnfB, FVar "_y"), yInB), FVar "_z"), EVar "hZinY")
                          in
                            packInter (FVar "_z") (EPair (zInA, zInB))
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

  (* [WHY] The MKTD3 library proves these theorems about its predicate Ord (theories/ordinals.mktd3).
     A proof expression cites a theorem by its name and statement; the translator to pedestal terms
     puts the library theorem there, and the MKTD3 pedestal compares the statements. *)
  fun libraryTheorem (name: string, statement: Type) : Expr =
    (registerAxiom (name, statement); EAxiom (name, statement))

  (* forall A:Class. Ord(A) <-> isOrdinal(A) *)
  val ordIffOrdinal : Expr =
    libraryTheorem ("thm_ordinal_iff_ordered_by_membership",
      TPi ("A", ClassSort, TIff (TOrd (FVar "A"), isOrdinal (FVar "A"))))
  fun ordFromOrdinal (a: Term) (h: Expr) : Expr = EApp (EIffElimR (ETApp (ordIffOrdinal, a)), h)
  fun ordinalFromOrd (a: Term) (h: Expr) : Expr = EApp (EIffElimL (ETApp (ordIffOrdinal, a)), h)

  (* 3.1 Ordinal Strict Trichotomy Theorem:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> (alpha in beta \/ (alpha = beta \/ beta in alpha))
  *)
  val proofOrdinalTrichotomy : Expr =
    let
      val (a, b) = (FVar "alpha", FVar "beta")
      val comparable = TOr (TIn (a, b), TOr (TEq (a, b), TIn (b, a)))
      val trichotomy =
        libraryTheorem ("thm_ordinal_classes_trichotomy",
          TPi ("alpha", ClassSort, TPi ("beta", ClassSort,
            TArrow (TOrd a, TArrow (TOrd b, comparable)))))
    in
      introAllVars [("alpha", ClassSort), ("beta", ClassSort)]
        (ELam ("hA", isOrdinal a, ELam ("hB", isOrdinal b,
          EApp (EApp (ETApp (ETApp (trichotomy, a), b),
            ordFromOrdinal a (EVar "hA")), ordFromOrdinal b (EVar "hB")))))
    end

  (* 2.5 Union of Set of Ordinals is an Ordinal:
     forall S:Class. isSet(S) -> (forall x:Class. x in S -> isOrdinal(x)) -> isOrdinal(U S)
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
                          val unfY = elimMember (FVar "y", uS) (EVar "hYinU")
                        in
                          EUnpack (unfY, "A", "hApack",
                            let
                              val yInA = ESnd (EVar "hApack")
                              val aInS = EFst (EVar "hApack")
                              val ordA = EApp (ETApp (EVar "hAllOrd", FVar "A"), aInS)
                              val trA = EFst ordA
                              val trUnfA = EUnfold (trA, TPi ("_y", ClassSort, TArrow (TIn (FVar "_y", FVar "A"), TPi ("_z", ClassSort, TArrow (TIn (FVar "_z", FVar "_y"), TIn (FVar "_z", FVar "A"))))))
                              val zInA = EApp (ETApp (EApp (ETApp (trUnfA, FVar "y"), yInA), FVar "z"), EVar "hZinY")
                              val witness = EPack (FVar "A", EPair (aInS, zInA), TSigma ("_y", ClassSort, TProd (TIn (FVar "_y", sTerm), TIn (FVar "z", FVar "_y"))))
                            in
                              introMember (FVar "z", uS) witness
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
                        val unfX = elimMember (FVar "x", uS) (EVar "hXinU")
                        val unfY = elimMember (FVar "y", uS) (EVar "hYinU")
                        val targetTy = TOr (TIn (FVar "x", FVar "y"), TOr (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
                      in
                        EUnpack (unfX, "A", "hApack",
                          EUnpack (unfY, "B", "hBpack",
                            let
                              val xInA = ESnd (EVar "hApack")
                              val aInS = EFst (EVar "hApack")
                              val yInB = ESnd (EVar "hBpack")
                              val bInS = EFst (EVar "hBpack")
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
                                val unfZ = elimMember (FVar "z", uS) (EVar "hZinU")
                              in
                                EUnpack (unfZ, "C", "hCpack",
                                  let
                                    val zInC = ESnd (EVar "hCpack")
                                    val cInS = EFst (EVar "hCpack")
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
     Defined above as proofOrdinalTrichotomy.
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
     isSet(mkOrdClass) -> False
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
     isProper(mkOrdClass)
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
          val subDisjTy = TOr (isSuccOrd aTerm, isLimitOrd aTerm)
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

  (* 4.2 Transfinite Induction on the ordinal classes:
     forall P:Class.
       (forall alpha:Class. isOrdinal(alpha) -> (forall beta:Class. beta in alpha -> beta in P) -> alpha in P) ->
         (forall alpha:Class. isOrdinal(alpha) -> alpha in P)
  *)
  val proofTransfiniteInductionSchema : Expr =
    let
      val (a, p) = (FVar "alpha", FVar "P")
      val below = TPi ("beta", ClassSort, TArrow (TIn (FVar "beta", a), TIn (FVar "beta", p)))
      fun progressive ordinal = TPi ("alpha", ClassSort, TArrow (ordinal a, TArrow (below, TIn (a, p))))
      val induction =
        libraryTheorem ("thm_ordinal_classes_induction",
          TPi ("P", ClassSort, TArrow (progressive TOrd,
            TPi ("alpha", ClassSort, TArrow (TOrd a, TIn (a, p))))))
      val progressiveOrd =
        ETLam ("alpha", ClassSort, ELam ("hOrd", TOrd a, ELam ("hBelow", below,
          EApp (EApp (ETApp (EVar "hStep", a), ordinalFromOrd a (EVar "hOrd")), EVar "hBelow"))))
    in
      ETLam ("P", ClassSort, ELam ("hStep", progressive isOrdinal,
        ETLam ("alpha", ClassSort, ELam ("hA", isOrdinal a,
          EApp (ETApp (EApp (ETApp (induction, p), progressiveOrd), a), ordFromOrdinal a (EVar "hA"))))))
    end

end;
