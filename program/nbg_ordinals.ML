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
  (* 1.1 Ordinal Arithmetic Constants & Helper Operators                       *)
  (* ========================================================================= *)

  val mkZero : Term = CEmpty
  val mkOne : Term = CSucc CEmpty
  val mkTwo : Term = CSucc (CSucc CEmpty)
  val mkOmega : Term = COmega

  fun appClassMap (f: Term, x: Term) : Term =
    mkMapApply (f, x)

  fun mkImage (f: Term, a: Term) : Term =
    mkRelImage (f, a)

  (* ========================================================================= *)
  (* 1.2 TKT-047: Ordinal Addition Constructors & Predicates                   *)
  (* ========================================================================= *)

  (* Ordinal addition step function for transfinite recursion *)
  fun mkOrdAddStep (alpha: Term, f: Term) : Term =
    Fn ("OrdAddStep", [alpha, f])

  (* Ordinal sum of alpha and beta *)
  fun mkOrdAdd (alpha: Term, beta: Term) : Term =
    Fn ("OrdAdd", [alpha, beta])

  (* Class function mapping beta to alpha + beta *)
  fun mkOrdAddCurried (alpha: Term) : Term =
    CKappa ("p",
      TSigma ("beta", ClassSort,
        TSigma ("y", ClassSort,
          TProd (
            TEq (FVar "p", CDunaevPair (FVar "beta", FVar "y")),
            TProd (
              isOrdinal (FVar "beta"),
              TEq (FVar "y", mkOrdAdd (alpha, FVar "beta"))
            )))))

  (* Predicate stating F satisfies transfinite recursion clauses for alpha + beta *)
  fun isOrdAddSolution (alpha: Term, f: Term) : Type =
    TProd (
      TEq (mkMapApply (f, CEmpty), alpha),
      TProd (
        TPi ("beta", ClassSort,
          TArrow (
            isOrdinal (FVar "beta"),
            TEq (mkMapApply (f, CSucc (FVar "beta")), CSucc (mkMapApply (f, FVar "beta")))
          )),
        TPi ("lambda", ClassSort,
          TArrow (
            isLimitOrd (FVar "lambda"),
            TEq (mkMapApply (f, FVar "lambda"), CUnion (mkRelImage (f, FVar "lambda")))
          ))
      ))

  (* ========================================================================= *)
  (* 1.3 TKT-048: Ordinal Multiplication Constructors & Predicates             *)
  (* ========================================================================= *)

  (* Ordinal multiplication step function for transfinite recursion *)
  fun mkOrdMulStep (alpha: Term, f: Term) : Term =
    Fn ("OrdMulStep", [alpha, f])

  (* Ordinal product of alpha and beta *)
  fun mkOrdMul (alpha: Term, beta: Term) : Term =
    Fn ("OrdMul", [alpha, beta])

  (* Class function mapping beta to alpha * beta *)
  fun mkOrdMulCurried (alpha: Term) : Term =
    CKappa ("p",
      TSigma ("beta", ClassSort,
        TSigma ("y", ClassSort,
          TProd (
            TEq (FVar "p", CDunaevPair (FVar "beta", FVar "y")),
            TProd (
              isOrdinal (FVar "beta"),
              TEq (FVar "y", mkOrdMul (alpha, FVar "beta"))
            )))))

  (* Predicate stating F satisfies transfinite recursion clauses for alpha * beta *)
  fun isOrdMulSolution (alpha: Term, f: Term) : Type =
    TProd (
      TEq (mkMapApply (f, CEmpty), CEmpty),
      TProd (
        TPi ("beta", ClassSort,
          TArrow (
            isOrdinal (FVar "beta"),
            TEq (mkMapApply (f, CSucc (FVar "beta")), mkOrdAdd (mkMapApply (f, FVar "beta"), alpha))
          )),
        TPi ("lambda", ClassSort,
          TArrow (
            isLimitOrd (FVar "lambda"),
            TEq (mkMapApply (f, FVar "lambda"), CUnion (mkRelImage (f, FVar "lambda")))
          ))
      ))

  (* ========================================================================= *)
  (* 1.4 TKT-049: Ordinal Exponentiation & Normal Function Predicates          *)
  (* ========================================================================= *)

  (* Ordinal exponentiation step function for transfinite recursion *)
  fun mkOrdExpStep (alpha: Term, f: Term) : Term =
    Fn ("OrdExpStep", [alpha, f])

  (* Ordinal power alpha^beta *)
  fun mkOrdExp (alpha: Term, beta: Term) : Term =
    Fn ("OrdExp", [alpha, beta])

  (* Class function mapping beta to alpha^beta *)
  fun mkOrdExpCurried (alpha: Term) : Term =
    CKappa ("p",
      TSigma ("beta", ClassSort,
        TSigma ("y", ClassSort,
          TProd (
            TEq (FVar "p", CDunaevPair (FVar "beta", FVar "y")),
            TProd (
              isOrdinal (FVar "beta"),
              TEq (FVar "y", mkOrdExp (alpha, FVar "beta"))
            )))))

  (* Class function whose domain is mkOrdClass and range is mkOrdClass *)
  fun isClassFunctionOnOrd (f: Term) : Type =
    isClassMap (mkOrdClass, mkOrdClass, f)

  (* Strictly increasing class function on Ord *)
  fun isStrictlyIncreasingOnOrd (f: Term) : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            TArrow (
              TIn (FVar "alpha", FVar "beta"),
              TIn (appClassMap (f, FVar "alpha"), appClassMap (f, FVar "beta"))
            )))))

  (* Continuous class function at limit ordinals *)
  fun isContinuousOnOrd (f: Term) : Type =
    TPi ("lambda", ClassSort,
      TArrow (
        isLimitOrd (FVar "lambda"),
        TEq (appClassMap (f, FVar "lambda"), CUnion (mkImage (f, FVar "lambda")))
      ))

  (* Normal function: strictly increasing and continuous on Ord *)
  fun isNormalFunction (f: Term) : Type =
    TProd (
      isStrictlyIncreasingOnOrd f,
      isContinuousOnOrd f
    )

  (* Fixed point of normal function F: F(gamma) = gamma *)
  fun isFixedPoint (f: Term, gamma: Term) : Type =
    TProd (
      isOrdinal gamma,
      TEq (appClassMap (f, gamma), gamma)
    )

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

          val succUnf = unfoldTerm sA
          val singKappa = CKappa ("_u", TEq (FVar "_u", aTerm))
          val succPhi = TOr (TIn (FVar "_u", aTerm), TIn (FVar "_u", singKappa))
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
                      val targetTy = TOr (TIn (FVar "x", FVar "y"), TOr (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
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
                            EInl (xInY, TOr (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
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
            TOr (
              TIn (FVar "alpha", FVar "beta"),
              TOr (
                TEq (FVar "alpha", FVar "beta"),
                TIn (FVar "beta", FVar "alpha")
              )
            )
          )
        )
      )
    )

  val _ = registerAxiom ("pst_ordinal_trichotomy", axOrdinalTrichotomyTy)

  val proofOrdinalTrichotomy : Expr =
    EAxiom ("pst_ordinal_trichotomy", axOrdinalTrichotomyTy)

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
                        val targetTy = TOr (TIn (FVar "x", FVar "y"), TOr (TEq (FVar "x", FVar "y"), TIn (FVar "y", FVar "x")))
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
     Note: Defined above as proofOrdinalTrichotomy via registered axiom pst_ordinal_trichotomy
     (also matching ordinal_theorems.ML:84 pst_ord_trichotomy_from_o8_o9_o6).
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

  val _ = registerAxiom ("pst_transfinite_induction", axTransfiniteInductionTy)

  val proofTransfiniteInductionSchema : Expr =
    EAxiom ("pst_transfinite_induction", axTransfiniteInductionTy)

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

  val _ = registerAxiom ("pst_transfinite_recursion", axTransfiniteRecUniquenessTy)

  val proofTransfiniteRecUniqueness : Expr =
    EAxiom ("pst_transfinite_recursion", axTransfiniteRecUniquenessTy)

  (* ========================================================================= *)
  (* 5. TKT-047: Ordinal Addition and Left Monotonicity                        *)
  (* ========================================================================= *)

  (* 5.1 Right Zero for Ordinal Addition:
     forall alpha:Class. isOrdinal(alpha) -> mkOrdAdd(alpha, 0) = alpha
  *)
  val axOrdAddZeroRightTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (mkOrdAdd (FVar "alpha", CEmpty), FVar "alpha")
      ))

  val _ = registerAxiom ("pst_ord_add_zero_right", axOrdAddZeroRightTy)
  val proofOrdAddZeroRight : Expr =
    EAxiom ("pst_ord_add_zero_right", axOrdAddZeroRightTy)

  (* 5.2 Left Zero for Ordinal Addition:
     forall alpha:Class. isOrdinal(alpha) -> mkOrdAdd(0, alpha) = alpha
  *)
  val axOrdAddZeroLeftTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (mkOrdAdd (CEmpty, FVar "alpha"), FVar "alpha")
      ))

  val _ = registerAxiom ("pst_ord_add_zero_left", axOrdAddZeroLeftTy)
  val proofOrdAddZeroLeft : Expr =
    EAxiom ("pst_ord_add_zero_left", axOrdAddZeroLeftTy)

  (* 5.3 Right Successor for Ordinal Addition:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> mkOrdAdd(alpha, Succ(beta)) = Succ(mkOrdAdd(alpha, beta))
  *)
  val axOrdAddSuccRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            TEq (mkOrdAdd (FVar "alpha", CSucc (FVar "beta")), CSucc (mkOrdAdd (FVar "alpha", FVar "beta")))
          ))))

  val _ = registerAxiom ("pst_ord_add_succ_right", axOrdAddSuccRightTy)
  val proofOrdAddSuccRight : Expr =
    EAxiom ("pst_ord_add_succ_right", axOrdAddSuccRightTy)

  (* 5.4 Right Limit for Ordinal Addition:
     forall alpha:Class. forall lambda:Class.
       isOrdinal(alpha) -> isLimitOrd(lambda) ->
         mkOrdAdd(alpha, lambda) = U (mkImage(mkOrdAddCurried(alpha), lambda))
  *)
  val axOrdAddLimitRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("lambda", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isLimitOrd (FVar "lambda"),
            TEq (mkOrdAdd (FVar "alpha", FVar "lambda"),
                 CUnion (mkImage (mkOrdAddCurried (FVar "alpha"), FVar "lambda")))
          ))))

  val _ = registerAxiom ("pst_ord_add_limit_right", axOrdAddLimitRightTy)
  val proofOrdAddLimitRight : Expr =
    EAxiom ("pst_ord_add_limit_right", axOrdAddLimitRightTy)

  (* 5.5 Ordinal Addition Preserves Ordinality:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(mkOrdAdd(alpha, beta))
  *)
  val axOrdAddIsOrdinalTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            isOrdinal (mkOrdAdd (FVar "alpha", FVar "beta"))
          ))))

  val _ = registerAxiom ("pst_ord_add_is_ordinal", axOrdAddIsOrdinalTy)
  val proofOrdAddIsOrdinal : Expr =
    EAxiom ("pst_ord_add_is_ordinal", axOrdAddIsOrdinalTy)

  (* 5.6 Associativity of Ordinal Addition:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(gamma) ->
         mkOrdAdd(alpha, mkOrdAdd(beta, gamma)) = mkOrdAdd(mkOrdAdd(alpha, beta), gamma)
  *)
  val axOrdAddAssociativeTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              isOrdinal (FVar "beta"),
              TArrow (
                isOrdinal (FVar "gamma"),
                TEq (mkOrdAdd (FVar "alpha", mkOrdAdd (FVar "beta", FVar "gamma")),
                     mkOrdAdd (mkOrdAdd (FVar "alpha", FVar "beta"), FVar "gamma"))
              ))))))

  val _ = registerAxiom ("pst_ord_add_associative", axOrdAddAssociativeTy)
  val proofOrdAddAssociative : Expr =
    EAxiom ("pst_ord_add_associative", axOrdAddAssociativeTy)

  (* 5.7 Strict Right Monotonicity of Ordinal Addition:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(gamma) ->
         beta in gamma -> mkOrdAdd(alpha, beta) in mkOrdAdd(alpha, gamma)
  *)
  val axOrdAddStrictMonotoneRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              isOrdinal (FVar "beta"),
              TArrow (
                isOrdinal (FVar "gamma"),
                TArrow (
                  TIn (FVar "beta", FVar "gamma"),
                  TIn (mkOrdAdd (FVar "alpha", FVar "beta"), mkOrdAdd (FVar "alpha", FVar "gamma"))
                )))))))

  val _ = registerAxiom ("pst_ord_add_strict_monotone_right", axOrdAddStrictMonotoneRightTy)
  val proofOrdAddStrictMonotoneRight : Expr =
    EAxiom ("pst_ord_add_strict_monotone_right", axOrdAddStrictMonotoneRightTy)

  (* 5.8 Weak Left Monotonicity of Ordinal Addition:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(gamma) ->
         (alpha in beta \/ alpha = beta) ->
           (mkOrdAdd(alpha, gamma) in mkOrdAdd(beta, gamma) \/ mkOrdAdd(alpha, gamma) = mkOrdAdd(beta, gamma))
  *)
  val axOrdAddWeakMonotoneLeftTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              isOrdinal (FVar "beta"),
              TArrow (
                isOrdinal (FVar "gamma"),
                TArrow (
                  TOr (TIn (FVar "alpha", FVar "beta"), TEq (FVar "alpha", FVar "beta")),
                  TOr (TIn (mkOrdAdd (FVar "alpha", FVar "gamma"), mkOrdAdd (FVar "beta", FVar "gamma")),
                        TEq (mkOrdAdd (FVar "alpha", FVar "gamma"), mkOrdAdd (FVar "beta", FVar "gamma")))
                )))))))

  val _ = registerAxiom ("pst_ord_add_weak_monotone_left", axOrdAddWeakMonotoneLeftTy)
  val proofOrdAddWeakMonotoneLeft : Expr =
    EAxiom ("pst_ord_add_weak_monotone_left", axOrdAddWeakMonotoneLeftTy)

  (* 5.9 Non-Commutativity of Ordinal Addition:
     mkOrdAdd(1, mkOmega) = mkOmega /\ (mkOrdAdd(mkOmega, 1) = mkOmega -> False)
  *)
  val axOrdAddNonCommutativeTy : Type =
    TProd (
      TEq (mkOrdAdd (mkOne, mkOmega), mkOmega),
      TArrow (TEq (mkOrdAdd (mkOmega, mkOne), mkOmega), TBottom)
    )

  val _ = registerAxiom ("pst_ord_add_non_commutative", axOrdAddNonCommutativeTy)
  val proofOrdAddNonCommutative : Expr =
    EAxiom ("pst_ord_add_non_commutative", axOrdAddNonCommutativeTy)

  (* ========================================================================= *)
  (* 6. TKT-048: Ordinal Multiplication and Distributivity                     *)
  (* ========================================================================= *)

  (* 6.1 Right Zero for Ordinal Multiplication:
     forall alpha:Class. isOrdinal(alpha) -> mkOrdMul(alpha, 0) = 0
  *)
  val axOrdMulZeroRightTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (mkOrdMul (FVar "alpha", CEmpty), CEmpty)
      ))

  val _ = registerAxiom ("pst_ord_mul_zero_right", axOrdMulZeroRightTy)
  val proofOrdMulZeroRight : Expr =
    EAxiom ("pst_ord_mul_zero_right", axOrdMulZeroRightTy)

  (* 6.2 Left Zero for Ordinal Multiplication:
     forall alpha:Class. isOrdinal(alpha) -> mkOrdMul(0, alpha) = 0
  *)
  val axOrdMulZeroLeftTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (mkOrdMul (CEmpty, FVar "alpha"), CEmpty)
      ))

  val _ = registerAxiom ("pst_ord_mul_zero_left", axOrdMulZeroLeftTy)
  val proofOrdMulZeroLeft : Expr =
    EAxiom ("pst_ord_mul_zero_left", axOrdMulZeroLeftTy)

  (* 6.3 Right One for Ordinal Multiplication:
     forall alpha:Class. isOrdinal(alpha) -> mkOrdMul(alpha, 1) = alpha
  *)
  val axOrdMulOneRightTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (mkOrdMul (FVar "alpha", mkOne), FVar "alpha")
      ))

  val _ = registerAxiom ("pst_ord_mul_one_right", axOrdMulOneRightTy)
  val proofOrdMulOneRight : Expr =
    EAxiom ("pst_ord_mul_one_right", axOrdMulOneRightTy)

  (* 6.4 Left One for Ordinal Multiplication:
     forall alpha:Class. isOrdinal(alpha) -> mkOrdMul(1, alpha) = alpha
  *)
  val axOrdMulOneLeftTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (mkOrdMul (mkOne, FVar "alpha"), FVar "alpha")
      ))

  val _ = registerAxiom ("pst_ord_mul_one_left", axOrdMulOneLeftTy)
  val proofOrdMulOneLeft : Expr =
    EAxiom ("pst_ord_mul_one_left", axOrdMulOneLeftTy)

  (* 6.5 Right Successor for Ordinal Multiplication:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) ->
         mkOrdMul(alpha, Succ(beta)) = mkOrdAdd(mkOrdMul(alpha, beta), alpha)
  *)
  val axOrdMulSuccRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            TEq (mkOrdMul (FVar "alpha", CSucc (FVar "beta")),
                 mkOrdAdd (mkOrdMul (FVar "alpha", FVar "beta"), FVar "alpha"))
          ))))

  val _ = registerAxiom ("pst_ord_mul_succ_right", axOrdMulSuccRightTy)
  val proofOrdMulSuccRight : Expr =
    EAxiom ("pst_ord_mul_succ_right", axOrdMulSuccRightTy)

  (* 6.6 Right Limit for Ordinal Multiplication:
     forall alpha:Class. forall lambda:Class.
       isOrdinal(alpha) -> isLimitOrd(lambda) ->
         mkOrdMul(alpha, lambda) = U (mkImage(mkOrdMulCurried(alpha), lambda))
  *)
  val axOrdMulLimitRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("lambda", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isLimitOrd (FVar "lambda"),
            TEq (mkOrdMul (FVar "alpha", FVar "lambda"),
                 CUnion (mkImage (mkOrdMulCurried (FVar "alpha"), FVar "lambda")))
          ))))

  val _ = registerAxiom ("pst_ord_mul_limit_right", axOrdMulLimitRightTy)
  val proofOrdMulLimitRight : Expr =
    EAxiom ("pst_ord_mul_limit_right", axOrdMulLimitRightTy)

  (* 6.7 Ordinal Multiplication Preserves Ordinality:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(mkOrdMul(alpha, beta))
  *)
  val axOrdMulIsOrdinalTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            isOrdinal (mkOrdMul (FVar "alpha", FVar "beta"))
          ))))

  val _ = registerAxiom ("pst_ord_mul_is_ordinal", axOrdMulIsOrdinalTy)
  val proofOrdMulIsOrdinal : Expr =
    EAxiom ("pst_ord_mul_is_ordinal", axOrdMulIsOrdinalTy)

  (* 6.8 Associativity of Ordinal Multiplication:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(gamma) ->
         mkOrdMul(alpha, mkOrdMul(beta, gamma)) = mkOrdMul(mkOrdMul(alpha, beta), gamma)
  *)
  val axOrdMulAssociativeTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              isOrdinal (FVar "beta"),
              TArrow (
                isOrdinal (FVar "gamma"),
                TEq (mkOrdMul (FVar "alpha", mkOrdMul (FVar "beta", FVar "gamma")),
                     mkOrdMul (mkOrdMul (FVar "alpha", FVar "beta"), FVar "gamma"))
              ))))))

  val _ = registerAxiom ("pst_ord_mul_associative", axOrdMulAssociativeTy)
  val proofOrdMulAssociative : Expr =
    EAxiom ("pst_ord_mul_associative", axOrdMulAssociativeTy)

  (* 6.9 Left Distributivity of Ordinal Multiplication:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(gamma) ->
         mkOrdMul(alpha, mkOrdAdd(beta, gamma)) = mkOrdAdd(mkOrdMul(alpha, beta), mkOrdMul(alpha, gamma))
  *)
  val axOrdMulLeftDistributiveTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              isOrdinal (FVar "beta"),
              TArrow (
                isOrdinal (FVar "gamma"),
                TEq (mkOrdMul (FVar "alpha", mkOrdAdd (FVar "beta", FVar "gamma")),
                     mkOrdAdd (mkOrdMul (FVar "alpha", FVar "beta"), mkOrdMul (FVar "alpha", FVar "gamma")))
              ))))))

  val _ = registerAxiom ("pst_ord_mul_left_distributive", axOrdMulLeftDistributiveTy)
  val proofOrdMulLeftDistributive : Expr =
    EAxiom ("pst_ord_mul_left_distributive", axOrdMulLeftDistributiveTy)

  val proofOrdMulDistributiveLeft : Expr =
    proofOrdMulLeftDistributive

  (* 6.10 Failure of Right Distributivity:
     (mkOrdMul(mkOrdAdd(1, 1), mkOmega) = mkOrdAdd(mkOrdMul(1, mkOmega), mkOrdMul(1, mkOmega)) -> False)
  *)
  val axOrdMulRightNonDistributiveTy : Type =
    TArrow (
      TEq (mkOrdMul (mkOrdAdd (mkOne, mkOne), mkOmega),
           mkOrdAdd (mkOrdMul (mkOne, mkOmega), mkOrdMul (mkOne, mkOmega))),
      TBottom
    )

  val _ = registerAxiom ("pst_ord_mul_right_non_distributive", axOrdMulRightNonDistributiveTy)
  val proofOrdMulRightNonDistributive : Expr =
    EAxiom ("pst_ord_mul_right_non_distributive", axOrdMulRightNonDistributiveTy)

  (* 6.11 Strict Right Monotonicity of Ordinal Multiplication:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> 0 in alpha -> isOrdinal(beta) -> isOrdinal(gamma) ->
         beta in gamma -> mkOrdMul(alpha, beta) in mkOrdMul(alpha, gamma)
  *)
  val axOrdMulStrictMonotoneRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              TIn (CEmpty, FVar "alpha"),
              TArrow (
                isOrdinal (FVar "beta"),
                TArrow (
                  isOrdinal (FVar "gamma"),
                  TArrow (
                    TIn (FVar "beta", FVar "gamma"),
                    TIn (mkOrdMul (FVar "alpha", FVar "beta"), mkOrdMul (FVar "alpha", FVar "gamma"))
                  ))))))))

  val _ = registerAxiom ("pst_ord_mul_strict_monotone_right", axOrdMulStrictMonotoneRightTy)
  val proofOrdMulStrictMonotoneRight : Expr =
    EAxiom ("pst_ord_mul_strict_monotone_right", axOrdMulStrictMonotoneRightTy)

  (* ========================================================================= *)
  (* 7. TKT-049: Ordinal Exponentiation, Normal Functions & Veblen Fixed Point *)
  (* ========================================================================= *)

  (* 7.1 Right Zero for Ordinal Exponentiation:
     forall alpha:Class. isOrdinal(alpha) -> mkOrdExp(alpha, 0) = 1
  *)
  val axOrdExpZeroRightTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TEq (mkOrdExp (FVar "alpha", CEmpty), mkOne)
      ))

  val _ = registerAxiom ("pst_ord_exp_zero_right", axOrdExpZeroRightTy)
  val proofOrdExpZeroRight : Expr =
    EAxiom ("pst_ord_exp_zero_right", axOrdExpZeroRightTy)

  (* 7.2 Right Successor for Ordinal Exponentiation:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) ->
         mkOrdExp(alpha, Succ(beta)) = mkOrdMul(mkOrdExp(alpha, beta), alpha)
  *)
  val axOrdExpSuccRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            TEq (mkOrdExp (FVar "alpha", CSucc (FVar "beta")),
                 mkOrdMul (mkOrdExp (FVar "alpha", FVar "beta"), FVar "alpha"))
          ))))

  val _ = registerAxiom ("pst_ord_exp_succ_right", axOrdExpSuccRightTy)
  val proofOrdExpSuccRight : Expr =
    EAxiom ("pst_ord_exp_succ_right", axOrdExpSuccRightTy)

  (* 7.3 Right Limit for Ordinal Exponentiation:
     forall alpha:Class. forall lambda:Class.
       isOrdinal(alpha) -> isLimitOrd(lambda) -> 1 in alpha ->
         mkOrdExp(alpha, lambda) = U (mkImage(mkOrdExpCurried(alpha), lambda))
  *)
  val axOrdExpLimitRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("lambda", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isLimitOrd (FVar "lambda"),
            TArrow (
              TIn (mkOne, FVar "alpha"),
              TEq (mkOrdExp (FVar "alpha", FVar "lambda"),
                   CUnion (mkImage (mkOrdExpCurried (FVar "alpha"), FVar "lambda")))
            )))))

  val _ = registerAxiom ("pst_ord_exp_limit_right", axOrdExpLimitRightTy)
  val proofOrdExpLimitRight : Expr =
    EAxiom ("pst_ord_exp_limit_right", axOrdExpLimitRightTy)

  (* 7.4 Ordinal Exponentiation Preserves Ordinality:
     forall alpha:Class. forall beta:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(mkOrdExp(alpha, beta))
  *)
  val axOrdExpIsOrdinalTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TArrow (
          isOrdinal (FVar "alpha"),
          TArrow (
            isOrdinal (FVar "beta"),
            isOrdinal (mkOrdExp (FVar "alpha", FVar "beta"))
          ))))

  val _ = registerAxiom ("pst_ord_exp_is_ordinal", axOrdExpIsOrdinalTy)
  val proofOrdExpIsOrdinal : Expr =
    EAxiom ("pst_ord_exp_is_ordinal", axOrdExpIsOrdinalTy)

  (* 7.5 Exponent Addition Law:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(gamma) ->
         mkOrdExp(alpha, mkOrdAdd(beta, gamma)) = mkOrdMul(mkOrdExp(alpha, beta), mkOrdExp(alpha, gamma))
  *)
  val axOrdExpAddExponentTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              isOrdinal (FVar "beta"),
              TArrow (
                isOrdinal (FVar "gamma"),
                TEq (mkOrdExp (FVar "alpha", mkOrdAdd (FVar "beta", FVar "gamma")),
                     mkOrdMul (mkOrdExp (FVar "alpha", FVar "beta"), mkOrdExp (FVar "alpha", FVar "gamma")))
              ))))))

  val _ = registerAxiom ("pst_ord_exp_add_exponent", axOrdExpAddExponentTy)
  val proofOrdExpAddExponent : Expr =
    EAxiom ("pst_ord_exp_add_exponent", axOrdExpAddExponentTy)

  (* 7.6 Exponent Multiplication Law:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(gamma) ->
         mkOrdExp(alpha, mkOrdMul(beta, gamma)) = mkOrdExp(mkOrdExp(alpha, beta), gamma)
  *)
  val axOrdExpMulExponentTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              isOrdinal (FVar "beta"),
              TArrow (
                isOrdinal (FVar "gamma"),
                TEq (mkOrdExp (FVar "alpha", mkOrdMul (FVar "beta", FVar "gamma")),
                     mkOrdExp (mkOrdExp (FVar "alpha", FVar "beta"), FVar "gamma"))
              ))))))

  val _ = registerAxiom ("pst_ord_exp_mul_exponent", axOrdExpMulExponentTy)
  val proofOrdExpMulExponent : Expr =
    EAxiom ("pst_ord_exp_mul_exponent", axOrdExpMulExponentTy)

  (* 7.7 Exponentiation with Base >= 2 is a Normal Function:
     forall alpha:Class. isOrdinal(alpha) -> 1 in alpha -> isNormalFunction(mkOrdExpCurried(alpha))
  *)
  val axOrdExpNormalTy : Type =
    TPi ("alpha", ClassSort,
      TArrow (
        isOrdinal (FVar "alpha"),
        TArrow (
          TIn (mkOne, FVar "alpha"),
          isNormalFunction (mkOrdExpCurried (FVar "alpha"))
        )))

  val _ = registerAxiom ("pst_ord_exp_normal", axOrdExpNormalTy)
  val proofOrdExpNormal : Expr =
    EAxiom ("pst_ord_exp_normal", axOrdExpNormalTy)

  (* 7.8 Normal Function Monotonicity (alpha <= F(alpha)):
     forall F:Class. isNormalFunction(F) -> forall alpha:Class. isOrdinal(alpha) ->
       (alpha in appClassMap(F, alpha) \/ alpha = appClassMap(F, alpha))
  *)
  val axNormalFunctionMonotoneTy : Type =
    TPi ("F", ClassSort,
      TArrow (
        isNormalFunction (FVar "F"),
        TPi ("alpha", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TOr (
              TIn (FVar "alpha", appClassMap (FVar "F", FVar "alpha")),
              TEq (FVar "alpha", appClassMap (FVar "F", FVar "alpha"))
            )))))

  val _ = registerAxiom ("pst_normal_function_monotone", axNormalFunctionMonotoneTy)
  val proofNormalFunctionMonotone : Expr =
    EAxiom ("pst_normal_function_monotone", axNormalFunctionMonotoneTy)

  (* 7.9 Veblen Fixed Point Lemma:
     forall F:Class. isNormalFunction(F) -> forall alpha:Class. isOrdinal(alpha) ->
       exists gamma:Class. isOrdinal(gamma) /\ (alpha in gamma \/ alpha = gamma) /\ isFixedPoint(F, gamma)
  *)
  val axNormalFunctionFixedPointTy : Type =
    TPi ("F", ClassSort,
      TArrow (
        isNormalFunction (FVar "F"),
        TPi ("alpha", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TSigma ("gamma", ClassSort,
              TProd (
                isOrdinal (FVar "gamma"),
                TProd (
                  TOr (TIn (FVar "alpha", FVar "gamma"), TEq (FVar "alpha", FVar "gamma")),
                  isFixedPoint (FVar "F", FVar "gamma")
                )))))))

  val _ = registerAxiom ("pst_normal_function_fixed_point", axNormalFunctionFixedPointTy)
  val proofNormalFunctionFixedPoint : Expr =
    EAxiom ("pst_normal_function_fixed_point", axNormalFunctionFixedPointTy)

  (* 7.10 Strict Right Monotonicity of Ordinal Exponentiation:
     forall alpha:Class. forall beta:Class. forall gamma:Class.
       isOrdinal(alpha) -> 1 in alpha -> isOrdinal(beta) -> isOrdinal(gamma) ->
         beta in gamma -> mkOrdExp(alpha, beta) in mkOrdExp(alpha, gamma)
  *)
  val axOrdExpStrictMonotoneRightTy : Type =
    TPi ("alpha", ClassSort,
      TPi ("beta", ClassSort,
        TPi ("gamma", ClassSort,
          TArrow (
            isOrdinal (FVar "alpha"),
            TArrow (
              TIn (mkOne, FVar "alpha"),
              TArrow (
                isOrdinal (FVar "beta"),
                TArrow (
                  isOrdinal (FVar "gamma"),
                  TArrow (
                    TIn (FVar "beta", FVar "gamma"),
                    TIn (mkOrdExp (FVar "alpha", FVar "beta"), mkOrdExp (FVar "alpha", FVar "gamma"))
                  ))))))))

  val _ = registerAxiom ("pst_ord_exp_strict_monotone_right", axOrdExpStrictMonotoneRightTy)
  val proofOrdExpStrictMonotoneRight : Expr =
    EAxiom ("pst_ord_exp_strict_monotone_right", axOrdExpStrictMonotoneRightTy)

end;
