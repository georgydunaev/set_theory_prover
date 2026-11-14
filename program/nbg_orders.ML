(**
  set_theory_prover/program/nbg_orders.ML
  Morse-Kelley Class Orders, Bounds, Extremal Elements & Well-Foundations.
  Architected & Implemented by Antigravity (Tickets TKT-041, TKT-042, TKT-043).

  All proofs are written in the portable SML'97 core subset (CakeML & Poly/ML
  compatible, zero raw non-ASCII bytes) and verified by
  NBGCompiler.typeCheckWithTheory NBGCompiler.MK_Impredicative [].
**)

structure NBGOrders =
struct

  open NBGCompiler
  open NBGTactics
  open NBGFunctions
  open NBGRelationalAlgebra
  open NBGFunctionSpaces
  open NBGQuotients

  (* Subclass inclusion: forall z:Class. z in A -> z in B *)
  fun isSubclass (a: Term, b: Term) : Type =
    TPi ("z", ClassSort,
      TArrow (
        TIn (FVar "z", a),
        TIn (FVar "z", b)
      ))

  (* ========================================================================= *)
  (* 1. Order Predicates & Term Constructors                                   *)
  (* ========================================================================= *)

  (* Irreflexivity on domain class A:
     forall x:Class. x in A -> [x, x]_D in R -> False
  *)
  fun isIrreflexiveOn (a: Term, r: Term) : Type =
    TPi ("x", ClassSort,
      TArrow (
        TIn (FVar "x", a),
        TArrow (
          TIn (CDunaevPair (FVar "x", FVar "x"), r),
          TBottom
        )))

  (* Antisymmetry of relation R:
     forall x:Class. forall y:Class. [x, y]_D in R -> [y, x]_D in R -> x = y
  *)
  fun isAntisymmetricRel (r: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TIn (CDunaevPair (FVar "x", FVar "y"), r),
          TArrow (
            TIn (CDunaevPair (FVar "y", FVar "x"), r),
            TEq (FVar "x", FVar "y")
          ))))

  (* Asymmetry of relation R:
     forall x:Class. forall y:Class. [x, y]_D in R -> [y, x]_D in R -> False
  *)
  fun isAsymmetricRel (r: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TIn (CDunaevPair (FVar "x", FVar "y"), r),
          TArrow (
            TIn (CDunaevPair (FVar "y", FVar "x"), r),
            TBottom
          ))))

  (* Partial order (poset) on class A:
     isRelBetween(A, A, R) /\ isReflexiveOn(A, R) /\ isAntisymmetricRel(R) /\ isTransitiveRel(R)
  *)
  fun isPartialOrderOn (a: Term, r: Term) : Type =
    TProd (
      isRelBetween (a, a, r),
      TProd (
        isReflexiveOn (a, r),
        TProd (
          isAntisymmetricRel r,
          isTransitiveRel r
        )))

  (* Strict partial order on class A:
     isRelBetween(A, A, R) /\ isIrreflexiveOn(A, R) /\ isTransitiveRel(R)
  *)
  fun isStrictPartialOrderOn (a: Term, r: Term) : Type =
    TProd (
      isRelBetween (a, a, r),
      TProd (
        isIrreflexiveOn (a, r),
        isTransitiveRel r
      ))

  (* Connectedness / Totality of order R on class A:
     forall x:Class. forall y:Class. x in A -> y in A -> ([x, y]_D in R \/ [y, x]_D in R)
  *)
  fun isTotalRelOn (a: Term, r: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TIn (FVar "x", a),
          TArrow (
            TIn (FVar "y", a),
            TSum (
              TIn (CDunaevPair (FVar "x", FVar "y"), r),
              TIn (CDunaevPair (FVar "y", FVar "x"), r)
            )))))

  (* Linear (Total) order on class A:
     isPartialOrderOn(A, R) /\ isTotalRelOn(A, R)
  *)
  fun isLinearOrderOn (a: Term, r: Term) : Type =
    TProd (
      isPartialOrderOn (a, r),
      isTotalRelOn (a, r)
    )

  (* Strict trichotomy on class A:
     forall x:Class. forall y:Class. x in A -> y in A -> ([x, y]_D in R \/ (x = y \/ [y, x]_D in R))
  *)
  fun isStrictTrichotomousOn (a: Term, r: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TIn (FVar "x", a),
          TArrow (
            TIn (FVar "y", a),
            TSum (
              TIn (CDunaevPair (FVar "x", FVar "y"), r),
              TSum (
                TEq (FVar "x", FVar "y"),
                TIn (CDunaevPair (FVar "y", FVar "x"), r)
              )
            )))))

  (* Strict linear order on class A:
     isStrictPartialOrderOn(A, R) /\ isStrictTrichotomousOn(A, R)
  *)
  fun isStrictLinearOrderOn (a: Term, r: Term) : Type =
    TProd (
      isStrictPartialOrderOn (a, r),
      isStrictTrichotomousOn (a, r)
    )

  (* Chain C in ordered class (A, R):
     isSubclass(C, A) /\ forall x:Class. forall y:Class. x in C -> y in C -> ([x, y]_D in R \/ [y, x]_D in R)
  *)
  fun isChainIn (a: Term, r: Term, c: Term) : Type =
    TProd (
      isSubclass (c, a),
      TPi ("x", ClassSort,
        TPi ("y", ClassSort,
          TArrow (
            TIn (FVar "x", c),
            TArrow (
              TIn (FVar "y", c),
              TSum (
                TIn (CDunaevPair (FVar "x", FVar "y"), r),
                TIn (CDunaevPair (FVar "y", FVar "x"), r)
              )
            )))))

  (* ========================================================================= *)
  (* 2. Bounds and Extremal Elements Constructors                              *)
  (* ========================================================================= *)

  (* Upper bound of subclass S in class A under R:
     u in A /\ forall x:Class. x in S -> [x, u]_D in R
  *)
  fun isUpperBound (a: Term, r: Term, s: Term, u: Term) : Type =
    TProd (
      TIn (u, a),
      TPi ("x", ClassSort,
        TArrow (
          TIn (FVar "x", s),
          TIn (CDunaevPair (FVar "x", u), r)
        )))

  (* Lower bound of subclass S in class A under R:
     l in A /\ forall x:Class. x in S -> [l, x]_D in R
  *)
  fun isLowerBound (a: Term, r: Term, s: Term, l: Term) : Type =
    TProd (
      TIn (l, a),
      TPi ("x", ClassSort,
        TArrow (
          TIn (FVar "x", s),
          TIn (CDunaevPair (l, FVar "x"), r)
        )))

  (* Maximal element of subclass S under R:
     m in S /\ forall x:Class. x in S -> [m, x]_D in R -> x = m
  *)
  fun isMaximalIn (r: Term, s: Term, m: Term) : Type =
    TProd (
      TIn (m, s),
      TPi ("x", ClassSort,
        TArrow (
          TIn (FVar "x", s),
          TArrow (
            TIn (CDunaevPair (m, FVar "x"), r),
            TEq (FVar "x", m)
          ))))

  (* Minimal element of subclass S under R:
     m in S /\ forall x:Class. x in S -> [x, m]_D in R -> x = m
  *)
  fun isMinimalIn (r: Term, s: Term, m: Term) : Type =
    TProd (
      TIn (m, s),
      TPi ("x", ClassSort,
        TArrow (
          TIn (FVar "x", s),
          TArrow (
            TIn (CDunaevPair (FVar "x", m), r),
            TEq (FVar "x", m)
          ))))

  (* Greatest element of subclass S under R:
     g in S /\ forall x:Class. x in S -> [x, g]_D in R
  *)
  fun isGreatestIn (r: Term, s: Term, g: Term) : Type =
    TProd (
      TIn (g, s),
      TPi ("x", ClassSort,
        TArrow (
          TIn (FVar "x", s),
          TIn (CDunaevPair (FVar "x", g), r)
        )))

  (* Least element of subclass S under R:
     l in S /\ forall x:Class. x in S -> [l, x]_D in R
  *)
  fun isLeastIn (r: Term, s: Term, l: Term) : Type =
    TProd (
      TIn (l, s),
      TPi ("x", ClassSort,
        TArrow (
          TIn (FVar "x", s),
          TIn (CDunaevPair (l, FVar "x"), r)
        )))

  (* Supremum (Least Upper Bound) of subclass S in class A under R:
     isUpperBound(A, R, S, sup) /\ forall u:Class. isUpperBound(A, R, S, u) -> [sup, u]_D in R
  *)
  fun isSupremum (a: Term, r: Term, s: Term, sup: Term) : Type =
    TProd (
      isUpperBound (a, r, s, sup),
      TPi ("u", ClassSort,
        TArrow (
          isUpperBound (a, r, s, FVar "u"),
          TIn (CDunaevPair (sup, FVar "u"), r)
        )))

  (* Infimum (Greatest Lower Bound) of subclass S in class A under R:
     isLowerBound(A, R, S, inf) /\ forall l:Class. isLowerBound(A, R, S, l) -> [l, inf]_D in R
  *)
  fun isInfimum (a: Term, r: Term, s: Term, inf: Term) : Type =
    TProd (
      isLowerBound (a, r, s, inf),
      TPi ("l", ClassSort,
        TArrow (
          isLowerBound (a, r, s, FVar "l"),
          TIn (CDunaevPair (FVar "l", inf), r)
        )))

  (* ========================================================================= *)
  (* 3. Well-Foundations and Initial Segments Constructors                     *)
  (* ========================================================================= *)

  (* Strict minimal element of subclass S under strict relation R:
     m in S /\ forall x:Class. x in S -> [x, m]_D in R -> False
  *)
  fun isStrictMinimalIn (r: Term, s: Term, m: Term) : Type =
    TProd (
      TIn (m, s),
      TPi ("x", ClassSort,
        TArrow (
          TIn (FVar "x", s),
          TArrow (
            TIn (CDunaevPair (FVar "x", m), r),
            TBottom
          ))))

  (* Well-founded relation on class A:
     Every non-empty subclass S of A has an R-strictly-minimal element:
     forall S:Class. isSubclass(S, A) -> (exists w:Class. w in S) -> exists m:Class. isStrictMinimalIn(R, S, m)
  *)
  fun isWellFoundedOn (a: Term, r: Term) : Type =
    TPi ("s", ClassSort,
      TArrow (
        isSubclass (FVar "s", a),
        TArrow (
          TSigma ("w", ClassSort, TIn (FVar "w", FVar "s")),
          TSigma ("m", ClassSort, isStrictMinimalIn (r, FVar "s", FVar "m"))
        )))

  (* Strict Well-Ordering on class A:
     isStrictLinearOrderOn(A, R) /\ isWellFoundedOn(A, R)
  *)
  fun isWellOrderOn (a: Term, r: Term) : Type =
    TProd (
      isStrictLinearOrderOn (a, r),
      isWellFoundedOn (a, r)
    )

  (* Initial segment of class A under R determined by a0:
     mkInitialSegment(A, R, a0) = { x | x in A /\ [x, a0]_D in R }
  *)
  fun mkInitialSegment (a: Term, r: Term, a0: Term) : Term =
    let
      val avoid = unionVars (unionVars (freeVarsTerm a) (freeVarsTerm r)) (freeVarsTerm a0)
      val x = freshVar "_seg_elem" avoid
    in
      CKappa (x,
        TProd (
          TIn (FVar x, a),
          TIn (CDunaevPair (FVar x, a0), r)
        ))
    end

  (* ========================================================================= *)
  (* 4. Ticket TKT-041: Partial Orders, Linear Orders, and Chains              *)
  (* ========================================================================= *)

  (* 4.1 Partial Order is a Relation on A:
     forall A:Class. forall R:Class.
       isPartialOrderOn(A, R) -> isRelBetween(A, A, R)
  *)
  val proofPartialOrderRelBetween : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort)]
      (ELam ("hPO", isPartialOrderOn (FVar "A", FVar "R"),
        EFst (EVar "hPO")))

  (* 4.2 Partial Order Reflexivity:
     forall A:Class. forall R:Class. forall x:Class.
       isPartialOrderOn(A, R) -> x in A -> [x, x]_D in R
  *)
  val proofPartialOrderRefl : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort)]
      (ELam ("hPO", isPartialOrderOn (FVar "A", FVar "R"),
        ELam ("hXinA", TIn (FVar "x", FVar "A"),
          let
            val refl = EFst (ESnd (EVar "hPO"))
          in
            EApp (ETApp (refl, FVar "x"), EVar "hXinA")
          end)))

  (* 4.3 Partial Order Antisymmetry:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class.
       isPartialOrderOn(A, R) -> [x, y]_D in R -> [y, x]_D in R -> x = y
  *)
  val proofPartialOrderAntisym : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hPO", isPartialOrderOn (FVar "A", FVar "R"),
        ELam ("hXY", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R"),
          ELam ("hYX", TIn (CDunaevPair (FVar "y", FVar "x"), FVar "R"),
            let
              val antisym = EFst (ESnd (ESnd (EVar "hPO")))
            in
              EApp (EApp (ETApp (ETApp (antisym, FVar "x"), FVar "y"), EVar "hXY"), EVar "hYX")
            end))))

  (* 4.4 Partial Order Transitivity:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class. forall z:Class.
       isPartialOrderOn(A, R) -> [x, y]_D in R -> [y, z]_D in R -> [x, z]_D in R
  *)
  val proofPartialOrderTrans : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort), ("z", ClassSort)]
      (ELam ("hPO", isPartialOrderOn (FVar "A", FVar "R"),
        ELam ("hXY", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R"),
          ELam ("hYZ", TIn (CDunaevPair (FVar "y", FVar "z"), FVar "R"),
            let
              val trans = ESnd (ESnd (ESnd (EVar "hPO")))
            in
              EApp (EApp (ETApp (ETApp (ETApp (trans, FVar "x"), FVar "y"), FVar "z"), EVar "hXY"), EVar "hYZ")
            end))))

  (* 4.5 Strict Partial Order Irreflexivity:
     forall A:Class. forall R:Class. forall x:Class.
       isStrictPartialOrderOn(A, R) -> x in A -> [x, x]_D in R -> False
  *)
  val proofStrictPartialOrderIrrefl : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort)]
      (ELam ("hSPO", isStrictPartialOrderOn (FVar "A", FVar "R"),
        ELam ("hXinA", TIn (FVar "x", FVar "A"),
          ELam ("hXX", TIn (CDunaevPair (FVar "x", FVar "x"), FVar "R"),
            let
              val irrefl = EFst (ESnd (EVar "hSPO"))
            in
              EApp (EApp (ETApp (irrefl, FVar "x"), EVar "hXinA"), EVar "hXX")
            end))))

  (* 4.6 Strict Partial Order Transitivity:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class. forall z:Class.
       isStrictPartialOrderOn(A, R) -> [x, y]_D in R -> [y, z]_D in R -> [x, z]_D in R
  *)
  val proofStrictPartialOrderTrans : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort), ("z", ClassSort)]
      (ELam ("hSPO", isStrictPartialOrderOn (FVar "A", FVar "R"),
        ELam ("hXY", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R"),
          ELam ("hYZ", TIn (CDunaevPair (FVar "y", FVar "z"), FVar "R"),
            let
              val trans = ESnd (ESnd (EVar "hSPO"))
            in
              EApp (EApp (ETApp (ETApp (ETApp (trans, FVar "x"), FVar "y"), FVar "z"), EVar "hXY"), EVar "hYZ")
            end))))

  (* 4.7 Strict Partial Order Asymmetry:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class.
       isStrictPartialOrderOn(A, R) -> [x, y]_D in R -> [y, x]_D in R -> False
  *)
  val proofStrictPartialOrderAsym : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hSPO", isStrictPartialOrderOn (FVar "A", FVar "R"),
        ELam ("hXY", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R"),
          ELam ("hYX", TIn (CDunaevPair (FVar "y", FVar "x"), FVar "R"),
            let
              val relBtw = EFst (EVar "hSPO")
              val irrefl = EFst (ESnd (EVar "hSPO"))
              val trans = ESnd (ESnd (EVar "hSPO"))
              val xInA = EFst (EApp (ETApp (ETApp (relBtw, FVar "x"), FVar "y"), EVar "hXY"))
              val xxInR = EApp (EApp (ETApp (ETApp (ETApp (trans, FVar "x"), FVar "y"), FVar "x"), EVar "hXY"), EVar "hYX")
            in
              EApp (EApp (ETApp (irrefl, FVar "x"), xInA), xxInR)
            end))))

  (* 4.8 Linear Order is a Partial Order:
     forall A:Class. forall R:Class.
       isLinearOrderOn(A, R) -> isPartialOrderOn(A, R)
  *)
  val proofLinearOrderIsPartialOrder : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort)]
      (ELam ("hLO", isLinearOrderOn (FVar "A", FVar "R"),
        EFst (EVar "hLO")))

  (* 4.9 Linear Order Connectedness / Totality:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class.
       isLinearOrderOn(A, R) -> x in A -> y in A -> ([x, y]_D in R \/ [y, x]_D in R)
  *)
  val proofLinearOrderTrichotomy : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hLO", isLinearOrderOn (FVar "A", FVar "R"),
        ELam ("hXinA", TIn (FVar "x", FVar "A"),
          ELam ("hYinA", TIn (FVar "y", FVar "A"),
            let
              val tot = ESnd (EVar "hLO")
            in
              EApp (EApp (ETApp (ETApp (tot, FVar "x"), FVar "y"), EVar "hXinA"), EVar "hYinA")
            end))))

  (* 4.10 Chain Totality:
     forall A:Class. forall R:Class. forall C:Class. forall x:Class. forall y:Class.
       isChainIn(A, R, C) -> x in C -> y in C -> ([x, y]_D in R \/ [y, x]_D in R)
  *)
  val proofChainTotality : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("C", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hChain", isChainIn (FVar "A", FVar "R", FVar "C"),
        ELam ("hXinC", TIn (FVar "x", FVar "C"),
          ELam ("hYinC", TIn (FVar "y", FVar "C"),
            let
              val tot = ESnd (EVar "hChain")
            in
              EApp (EApp (ETApp (ETApp (tot, FVar "x"), FVar "y"), EVar "hXinC"), EVar "hYinC")
            end))))

  (* 4.11 Subclass of Linear Order is a Chain:
     forall A:Class. forall R:Class. forall C:Class.
       isLinearOrderOn(A, R) -> isSubclass(C, A) -> isChainIn(A, R, C)
  *)
  val proofLinearOrderSubclassIsChain : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("C", ClassSort)]
      (ELam ("hLO", isLinearOrderOn (FVar "A", FVar "R"),
        ELam ("hSub", isSubclass (FVar "C", FVar "A"),
          let
            val totLO = ESnd (EVar "hLO")
            val chainTot =
              ETLam ("x", ClassSort,
                ETLam ("y", ClassSort,
                  ELam ("hXinC", TIn (FVar "x", FVar "C"),
                    ELam ("hYinC", TIn (FVar "y", FVar "C"),
                      let
                        val xInA = EApp (ETApp (EVar "hSub", FVar "x"), EVar "hXinC")
                        val yInA = EApp (ETApp (EVar "hSub", FVar "y"), EVar "hYinC")
                      in
                        EApp (EApp (ETApp (ETApp (totLO, FVar "x"), FVar "y"), xInA), yInA)
                      end))))
          in
            EPair (EVar "hSub", chainTot)
          end)))

  (* ========================================================================= *)
  (* 5. Ticket TKT-042: Bounds and Extremal Elements                           *)
  (* ========================================================================= *)

  (* 5.1 Least Element is Minimal:
     forall R:Class. forall S:Class. forall l:Class.
       isAntisymmetricRel(R) -> isLeastIn(R, S, l) -> isMinimalIn(R, S, l)
  *)
  val proofLeastIsMinimal : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("l", ClassSort)]
      (ELam ("hAntisym", isAntisymmetricRel (FVar "R"),
        ELam ("hLeast", isLeastIn (FVar "R", FVar "S", FVar "l"),
          let
            val lInS = EFst (EVar "hLeast")
            val allX = ESnd (EVar "hLeast")
            val minProof =
              ETLam ("x", ClassSort,
                ELam ("hXinS", TIn (FVar "x", FVar "S"),
                  ELam ("hXLinR", TIn (CDunaevPair (FVar "x", FVar "l"), FVar "R"),
                    let
                      val lXinR = EApp (ETApp (allX, FVar "x"), EVar "hXinS")
                    in
                      EApp (EApp (ETApp (ETApp (EVar "hAntisym", FVar "x"), FVar "l"), EVar "hXLinR"), lXinR)
                    end)))
          in
            EPair (lInS, minProof)
          end)))

  (* 5.2 Greatest Element is Maximal:
     forall R:Class. forall S:Class. forall g:Class.
       isAntisymmetricRel(R) -> isGreatestIn(R, S, g) -> isMaximalIn(R, S, g)
  *)
  val proofGreatestIsMaximal : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("g", ClassSort)]
      (ELam ("hAntisym", isAntisymmetricRel (FVar "R"),
        ELam ("hGreatest", isGreatestIn (FVar "R", FVar "S", FVar "g"),
          let
            val gInS = EFst (EVar "hGreatest")
            val allX = ESnd (EVar "hGreatest")
            val maxProof =
              ETLam ("x", ClassSort,
                ELam ("hXinS", TIn (FVar "x", FVar "S"),
                  ELam ("hGXinR", TIn (CDunaevPair (FVar "g", FVar "x"), FVar "R"),
                    let
                      val xGinR = EApp (ETApp (allX, FVar "x"), EVar "hXinS")
                    in
                      EApp (EApp (ETApp (ETApp (EVar "hAntisym", FVar "x"), FVar "g"), xGinR), EVar "hGXinR")
                    end)))
          in
            EPair (gInS, maxProof)
          end)))

  (* 5.3 Least Element is Unique:
     forall R:Class. forall S:Class. forall l1:Class. forall l2:Class.
       isAntisymmetricRel(R) -> isLeastIn(R, S, l1) -> isLeastIn(R, S, l2) -> l1 = l2
  *)
  val proofLeastUnique : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("l1", ClassSort), ("l2", ClassSort)]
      (ELam ("hAntisym", isAntisymmetricRel (FVar "R"),
        ELam ("hL1", isLeastIn (FVar "R", FVar "S", FVar "l1"),
          ELam ("hL2", isLeastIn (FVar "R", FVar "S", FVar "l2"),
            let
              val l1InS = EFst (EVar "hL1")
              val l2InS = EFst (EVar "hL2")
              val l1L2InR = EApp (ETApp (ESnd (EVar "hL1"), FVar "l2"), l2InS)
              val l2L1InR = EApp (ETApp (ESnd (EVar "hL2"), FVar "l1"), l1InS)
            in
              EApp (EApp (ETApp (ETApp (EVar "hAntisym", FVar "l1"), FVar "l2"), l1L2InR), l2L1InR)
            end))))

  (* 5.4 Greatest Element is Unique:
     forall R:Class. forall S:Class. forall g1:Class. forall g2:Class.
       isAntisymmetricRel(R) -> isGreatestIn(R, S, g1) -> isGreatestIn(R, S, g2) -> g1 = g2
  *)
  val proofGreatestUnique : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("g1", ClassSort), ("g2", ClassSort)]
      (ELam ("hAntisym", isAntisymmetricRel (FVar "R"),
        ELam ("hG1", isGreatestIn (FVar "R", FVar "S", FVar "g1"),
          ELam ("hG2", isGreatestIn (FVar "R", FVar "S", FVar "g2"),
            let
              val g1InS = EFst (EVar "hG1")
              val g2InS = EFst (EVar "hG2")
              val g2G1InR = EApp (ETApp (ESnd (EVar "hG1"), FVar "g2"), g2InS)
              val g1G2InR = EApp (ETApp (ESnd (EVar "hG2"), FVar "g1"), g1InS)
            in
              EApp (EApp (ETApp (ETApp (EVar "hAntisym", FVar "g1"), FVar "g2"), g1G2InR), g2G1InR)
            end))))

  (* 5.5 Supremum is Unique:
     forall A:Class. forall R:Class. forall S:Class. forall s1:Class. forall s2:Class.
       isAntisymmetricRel(R) -> isSupremum(A, R, S, s1) -> isSupremum(A, R, S, s2) -> s1 = s2
  *)
  val proofSupremumUnique : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("S", ClassSort), ("s1", ClassSort), ("s2", ClassSort)]
      (ELam ("hAntisym", isAntisymmetricRel (FVar "R"),
        ELam ("hSup1", isSupremum (FVar "A", FVar "R", FVar "S", FVar "s1"),
          ELam ("hSup2", isSupremum (FVar "A", FVar "R", FVar "S", FVar "s2"),
            let
              val ub1 = EFst (EVar "hSup1")
              val ub2 = EFst (EVar "hSup2")
              val least1 = ESnd (EVar "hSup1")
              val least2 = ESnd (EVar "hSup2")
              val s1S2InR = EApp (ETApp (least1, FVar "s2"), ub2)
              val s2S1InR = EApp (ETApp (least2, FVar "s1"), ub1)
            in
              EApp (EApp (ETApp (ETApp (EVar "hAntisym", FVar "s1"), FVar "s2"), s1S2InR), s2S1InR)
            end))))

  (* 5.6 Infimum is Unique:
     forall A:Class. forall R:Class. forall S:Class. forall i1:Class. forall i2:Class.
       isAntisymmetricRel(R) -> isInfimum(A, R, S, i1) -> isInfimum(A, R, S, i2) -> i1 = i2
  *)
  val proofInfimumUnique : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("S", ClassSort), ("i1", ClassSort), ("i2", ClassSort)]
      (ELam ("hAntisym", isAntisymmetricRel (FVar "R"),
        ELam ("hInf1", isInfimum (FVar "A", FVar "R", FVar "S", FVar "i1"),
          ELam ("hInf2", isInfimum (FVar "A", FVar "R", FVar "S", FVar "i2"),
            let
              val lb1 = EFst (EVar "hInf1")
              val lb2 = EFst (EVar "hInf2")
              val greatest1 = ESnd (EVar "hInf1")
              val greatest2 = ESnd (EVar "hInf2")
              val i2I1InR = EApp (ETApp (greatest1, FVar "i2"), lb2)
              val i1I2InR = EApp (ETApp (greatest2, FVar "i1"), lb1)
            in
              EApp (EApp (ETApp (ETApp (EVar "hAntisym", FVar "i1"), FVar "i2"), i1I2InR), i2I1InR)
            end))))

  (* 5.7 Greatest Element is a Supremum:
     forall A:Class. forall R:Class. forall S:Class. forall g:Class.
       isSubclass(S, A) -> isGreatestIn(R, S, g) -> isSupremum(A, R, S, g)
  *)
  val proofGreatestIsSupremum : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("S", ClassSort), ("g", ClassSort)]
      (ELam ("hSub", isSubclass (FVar "S", FVar "A"),
        ELam ("hGreatest", isGreatestIn (FVar "R", FVar "S", FVar "g"),
          let
            val gInS = EFst (EVar "hGreatest")
            val allX = ESnd (EVar "hGreatest")
            val gInA = EApp (ETApp (EVar "hSub", FVar "g"), gInS)
            val ubG = EPair (gInA, allX)
            val leastUB =
              ETLam ("u", ClassSort,
                ELam ("hUB", isUpperBound (FVar "A", FVar "R", FVar "S", FVar "u"),
                  let
                    val allXUB = ESnd (EVar "hUB")
                  in
                    EApp (ETApp (allXUB, FVar "g"), gInS)
                  end))
          in
            EPair (ubG, leastUB)
          end)))

  (* 5.8 Least Element is an Infimum:
     forall A:Class. forall R:Class. forall S:Class. forall l:Class.
       isSubclass(S, A) -> isLeastIn(R, S, l) -> isInfimum(A, R, S, l)
  *)
  val proofLeastIsInfimum : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("S", ClassSort), ("l", ClassSort)]
      (ELam ("hSub", isSubclass (FVar "S", FVar "A"),
        ELam ("hLeast", isLeastIn (FVar "R", FVar "S", FVar "l"),
          let
            val lInS = EFst (EVar "hLeast")
            val allX = ESnd (EVar "hLeast")
            val lInA = EApp (ETApp (EVar "hSub", FVar "l"), lInS)
            val lbL = EPair (lInA, allX)
            val greatestLB =
              ETLam ("u", ClassSort,
                ELam ("hLB", isLowerBound (FVar "A", FVar "R", FVar "S", FVar "u"),
                  let
                    val allXLB = ESnd (EVar "hLB")
                  in
                    EApp (ETApp (allXLB, FVar "l"), lInS)
                  end))
          in
            EPair (lbL, greatestLB)
          end)))

  (* ========================================================================= *)
  (* 6. Ticket TKT-043: Well-Founded Relations, Well-Orders & Initial Segments *)
  (* ========================================================================= *)

  (* 6.1 Strict Minimal Element Belongs to Subclass:
     forall R:Class. forall S:Class. forall m:Class.
       isStrictMinimalIn(R, S, m) -> m in S
  *)
  val proofStrictMinInSubclass : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("m", ClassSort)]
      (ELam ("hMin", isStrictMinimalIn (FVar "R", FVar "S", FVar "m"),
        EFst (EVar "hMin")))

  (* 6.2 Strict Minimal Element Non-Precedence:
     forall R:Class. forall S:Class. forall m:Class. forall x:Class.
       isStrictMinimalIn(R, S, m) -> x in S -> [x, m]_D in R -> False
  *)
  val proofStrictMinNotRel : Expr =
    introAllVars [("R", ClassSort), ("S", ClassSort), ("m", ClassSort), ("x", ClassSort)]
      (ELam ("hMin", isStrictMinimalIn (FVar "R", FVar "S", FVar "m"),
        ELam ("hXinS", TIn (FVar "x", FVar "S"),
          ELam ("hXMinR", TIn (CDunaevPair (FVar "x", FVar "m"), FVar "R"),
            let
              val notRel = ESnd (EVar "hMin")
            in
              EApp (EApp (ETApp (notRel, FVar "x"), EVar "hXinS"), EVar "hXMinR")
            end))))

  (* 6.3 Well-Ordering is Strict Linear Order:
     forall A:Class. forall R:Class.
       isWellOrderOn(A, R) -> isStrictLinearOrderOn(A, R)
  *)
  val proofWellOrderIsStrictLinear : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort)]
      (ELam ("hWO", isWellOrderOn (FVar "A", FVar "R"),
        EFst (EVar "hWO")))

  (* 6.4 Well-Ordering is Well-Founded:
     forall A:Class. forall R:Class.
       isWellOrderOn(A, R) -> isWellFoundedOn(A, R)
  *)
  val proofWellOrderIsWellFounded : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort)]
      (ELam ("hWO", isWellOrderOn (FVar "A", FVar "R"),
        ESnd (EVar "hWO")))

  (* 6.5 Non-Empty Subclass under Well-Ordering Has Minimal Element:
     forall A:Class. forall R:Class. forall S:Class.
       isWellOrderOn(A, R) -> isSubclass(S, A) -> (exists w:Class. w in S) -> exists m:Class. isStrictMinimalIn(R, S, m)
  *)
  val proofWellOrderNonEmptyHasMin : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("S", ClassSort)]
      (ELam ("hWO", isWellOrderOn (FVar "A", FVar "R"),
        ELam ("hSub", isSubclass (FVar "S", FVar "A"),
          ELam ("hNonEmpty", TSigma ("w", ClassSort, TIn (FVar "w", FVar "S")),
            let
              val wf = ESnd (EVar "hWO")
            in
              EApp (EApp (ETApp (wf, FVar "S"), EVar "hSub"), EVar "hNonEmpty")
            end))))

  (* 6.6 Initial Segment Member Introduction:
     forall A:Class. forall R:Class. forall a0:Class. forall x:Class.
       Set(x) -> x in A -> [x, a0]_D in R -> x in mkInitialSegment(A, R, a0)
  *)
  val proofInitialSegmentMemberIntro : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("a0", ClassSort), ("x", ClassSort)]
      (let
        val seg = mkInitialSegment (FVar "A", FVar "R", FVar "a0")
        val CKappa (xVar, segPhi) = seg
        val compr = EAxCompr (xVar, segPhi, FVar "x")
      in
        ELam ("hSetX", TSet (FVar "x"),
          ELam ("hXinA", TIn (FVar "x", FVar "A"),
            ELam ("hXAinR", TIn (CDunaevPair (FVar "x", FVar "a0"), FVar "R"),
              let
                val witness = EPair (EVar "hXinA", EVar "hXAinR")
                val packCompr = EPair (EVar "hSetX", witness)
              in
                EApp (EIffElimR compr, packCompr)
              end)))
      end)

  (* 6.7 Initial Segment Member Elimination:
     forall A:Class. forall R:Class. forall a0:Class. forall x:Class.
       x in mkInitialSegment(A, R, a0) -> (x in A /\ [x, a0]_D in R)
  *)
  val proofInitialSegmentMemberElim : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("a0", ClassSort), ("x", ClassSort)]
      (let
        val seg = mkInitialSegment (FVar "A", FVar "R", FVar "a0")
        val CKappa (xVar, segPhi) = seg
        val compr = EAxCompr (xVar, segPhi, FVar "x")
      in
        ELam ("hInSeg", TIn (FVar "x", seg),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInSeg")
          in
            ESnd unpacked
          end)
      end)

  (* 6.8 Initial Segment is Subclass of A:
     forall A:Class. forall R:Class. forall a0:Class.
       isSubclass(mkInitialSegment(A, R, a0), A)
  *)
  val proofInitialSegmentIsSubclass : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("a0", ClassSort)]
      (ETLam ("z", ClassSort,
        ELam ("hZinSeg", TIn (FVar "z", mkInitialSegment (FVar "A", FVar "R", FVar "a0")),
          let
            val elimPrf = ETApp (ETApp (ETApp (ETApp (proofInitialSegmentMemberElim, FVar "A"), FVar "R"), FVar "a0"), FVar "z")
            val conj = EApp (elimPrf, EVar "hZinSeg")
          in
            EFst conj
          end)))

  (* 6.9 Initial Segment Downward Closed:
     forall A:Class. forall R:Class. forall a0:Class. forall x:Class. forall y:Class.
       isTransitiveRel(R) -> Set(y) -> x in mkInitialSegment(A, R, a0) -> y in A -> [y, x]_D in R ->
         y in mkInitialSegment(A, R, a0)
  *)
  val proofInitialSegmentDownwardClosed : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("a0", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hTrans", isTransitiveRel (FVar "R"),
        ELam ("hSetY", TSet (FVar "y"),
          ELam ("hXinSeg", TIn (FVar "x", mkInitialSegment (FVar "A", FVar "R", FVar "a0")),
            ELam ("hYinA", TIn (FVar "y", FVar "A"),
              ELam ("hYXinR", TIn (CDunaevPair (FVar "y", FVar "x"), FVar "R"),
                let
                  val elimPrf = ETApp (ETApp (ETApp (ETApp (proofInitialSegmentMemberElim, FVar "A"), FVar "R"), FVar "a0"), FVar "x")
                  val conj = EApp (elimPrf, EVar "hXinSeg")
                  val xAinR = ESnd conj
                  val yAinR = EApp (EApp (ETApp (ETApp (ETApp (EVar "hTrans", FVar "y"), FVar "x"), FVar "a0"), EVar "hYXinR"), xAinR)
                  val introPrf = ETApp (ETApp (ETApp (ETApp (proofInitialSegmentMemberIntro, FVar "A"), FVar "R"), FVar "a0"), FVar "y")
                in
                  EApp (EApp (EApp (introPrf, EVar "hSetY"), EVar "hYinA"), yAinR)
                end))))))

  (* 6.10 Element is Not in Its Own Initial Segment under Irreflexive Order:
     forall A:Class. forall R:Class. forall a0:Class.
       isIrreflexiveOn(A, R) -> a0 in A -> (a0 in mkInitialSegment(A, R, a0) -> False)
  *)
  val proofInitialSegmentIrreflSelf : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("a0", ClassSort)]
      (ELam ("hIrrefl", isIrreflexiveOn (FVar "A", FVar "R"),
        ELam ("hA0inA", TIn (FVar "a0", FVar "A"),
          ELam ("hA0inSeg", TIn (FVar "a0", mkInitialSegment (FVar "A", FVar "R", FVar "a0")),
            let
              val elimPrf = ETApp (ETApp (ETApp (ETApp (proofInitialSegmentMemberElim, FVar "A"), FVar "R"), FVar "a0"), FVar "a0")
              val conj = EApp (elimPrf, EVar "hA0inSeg")
              val a0A0inR = ESnd conj
            in
              EApp (EApp (ETApp (EVar "hIrrefl", FVar "a0"), EVar "hA0inA"), a0A0inR)
            end))))

  (* 6.11 Initial Segment Monotonicity under Transitive Order:
     forall A:Class. forall R:Class. forall a0:Class. forall b0:Class.
       isTransitiveRel(R) -> a0 in A -> b0 in A -> [a0, b0]_D in R ->
         isSubclass(mkInitialSegment(A, R, a0), mkInitialSegment(A, R, b0))
  *)
  val proofInitialSegmentMonotone : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("a0", ClassSort), ("b0", ClassSort)]
      (ELam ("hTrans", isTransitiveRel (FVar "R"),
        ELam ("hA0inA", TIn (FVar "a0", FVar "A"),
          ELam ("hB0inA", TIn (FVar "b0", FVar "A"),
            ELam ("hA0B0inR", TIn (CDunaevPair (FVar "a0", FVar "b0"), FVar "R"),
              ETLam ("z", ClassSort,
                ELam ("hZinSegA", TIn (FVar "z", mkInitialSegment (FVar "A", FVar "R", FVar "a0")),
                  let
                    val segA = mkInitialSegment (FVar "A", FVar "R", FVar "a0")
                    val CKappa (xVarA, segPhiA) = segA
                    val comprA = EAxCompr (xVarA, segPhiA, FVar "z")
                    val unpackedA = EApp (EIffElimL comprA, EVar "hZinSegA")
                    val setZ = EFst unpackedA
                    val conjA = ESnd unpackedA
                    val zInA = EFst conjA
                    val zA0inR = ESnd conjA
                    val zB0inR = EApp (EApp (ETApp (ETApp (ETApp (EVar "hTrans", FVar "z"), FVar "a0"), FVar "b0"), zA0inR), EVar "hA0B0inR")
                    val introB = ETApp (ETApp (ETApp (ETApp (proofInitialSegmentMemberIntro, FVar "A"), FVar "R"), FVar "b0"), FVar "z")
                  in
                    EApp (EApp (EApp (introB, setZ), zInA), zB0inR)
                  end)))))))

end;
