(**
  set_theory_prover/program/nbg_quotients.ML
  Morse-Kelley Class Equivalence Relations, Quotients & Homomorphism Theorems.
  Architected & Implemented by Antigravity (Tickets TKT-038, TKT-039, TKT-040).

  All proofs are written in the portable SML'97 core subset (CakeML & Poly/ML
  compatible, zero raw non-ASCII bytes) and verified by
  NBGCompiler.typeCheckWithTheory NBGCompiler.MK_Impredicative [].
**)

structure NBGQuotients =
struct

  open NBGCompiler
  open NBGTactics
  open NBGFunctions
  open NBGRelationalAlgebra
  open NBGFunctionSpaces

  (* ========================================================================= *)
  (* 1. Equivalence Relations & Quotient Class Term Constructors               *)
  (* ========================================================================= *)

  (* Reflexivity on domain class A:
     forall x:Class. x in A -> [x, x]_D in R
  *)
  fun isReflexiveOn (a: Term, r: Term) : Type =
    TPi ("x", ClassSort,
      TArrow (
        TIn (FVar "x", a),
        TIn (CDunaevPair (FVar "x", FVar "x"), r)
      ))

  (* Symmetry of relation R:
     forall x:Class. forall y:Class. [x, y]_D in R -> [y, x]_D in R
  *)
  fun isSymmetricRel (r: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TIn (CDunaevPair (FVar "x", FVar "y"), r),
          TIn (CDunaevPair (FVar "y", FVar "x"), r)
        )))

  (* Transitivity of relation R:
     forall x:Class. forall y:Class. forall z:Class.
       [x, y]_D in R -> [y, z]_D in R -> [x, z]_D in R
  *)
  fun isTransitiveRel (r: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TPi ("z", ClassSort,
          TArrow (
            TIn (CDunaevPair (FVar "x", FVar "y"), r),
            TArrow (
              TIn (CDunaevPair (FVar "y", FVar "z"), r),
              TIn (CDunaevPair (FVar "x", FVar "z"), r)
            )))))

  (* Equivalence relation on class A:
     isRelBetween(A, A, R) /\ isReflexiveOn(A, R) /\ isSymmetricRel(R) /\ isTransitiveRel(R)
  *)
  fun isEquivRelOn (a: Term, r: Term) : Type =
    TProd (
      isRelBetween (a, a, r),
      TProd (
        isReflexiveOn (a, r),
        TProd (
          isSymmetricRel r,
          isTransitiveRel r
        )))

  (* Equivalence Class [x]_R of element x in A:
     [x]_R = { y | y in A /\ [x, y]_D in R }
  *)
  fun mkEquivClass (a: Term, r: Term, x: Term) : Term =
    let
      val avoid = unionVars (unionVars (freeVarsTerm a) (freeVarsTerm r)) (freeVarsTerm x)
      val y = freshVar "_cls_elem" avoid
    in
      CKappa (y,
        TProd (
          TIn (FVar y, a),
          TIn (CDunaevPair (x, FVar y), r)
        ))
    end

  (* Canonical Quotient Class A/R:
     A/R = { C in Pow(A) | exists x:Class. x in A /\ C = [x]_R }
  *)
  fun mkQuotientClass (a: Term, r: Term) : Term =
    let
      val avoid = unionVars (freeVarsTerm a) (freeVarsTerm r)
      val c = freshVar "_quot_cls" avoid
      val x = freshVar "_quot_rep" (c :: avoid)
    in
      CKappa (c,
        TProd (
          TIn (FVar c, CPower a),
          TSigma (x, ClassSort,
            TProd (
              TIn (FVar x, a),
              TEq (FVar c, mkEquivClass (a, r, FVar x))
            ))))
    end

  (* Canonical Projection Map pi_R : A -> A/R:
     pi_R = { p | exists x:Class. x in A /\ p = [x, [x]_R]_D }
  *)
  fun mkCanonProj (a: Term, r: Term) : Term =
    let
      val avoid = unionVars (freeVarsTerm a) (freeVarsTerm r)
      val p = freshVar "_proj_pair" avoid
      val x = freshVar "_proj_rep" (p :: avoid)
    in
      CKappa (p,
        TSigma (x, ClassSort,
          TProd (
            TIn (FVar x, a),
            TEq (FVar p, CDunaevPair (FVar x, mkEquivClass (a, r, FVar x)))
          )))
    end

  (* Class map F respects equivalence relation R:
     forall x:Class. forall y:Class.
       [x, y]_D in R -> forall fx:Class. forall fy:Class.
         [x, fx]_D in F -> [y, fy]_D in F -> fx = fy
  *)
  fun respectsEquivRel (a: Term, r: Term, f: Term) : Type =
    TPi ("x", ClassSort,
      TPi ("y", ClassSort,
        TArrow (
          TIn (CDunaevPair (FVar "x", FVar "y"), r),
          TPi ("fx", ClassSort,
            TPi ("fy", ClassSort,
              TArrow (
                TIn (CDunaevPair (FVar "x", FVar "fx"), f),
                TArrow (
                  TIn (CDunaevPair (FVar "y", FVar "fy"), f),
                  TEq (FVar "fx", FVar "fy")
                )))))))

  (* Induced Class Map F_bar : A/R -> B:
     F_bar = { q | exists x:Class. exists y:Class. (x in A /\ y in B /\ [x, y]_D in F) /\ q = [[x]_R, y]_D }
  *)
  fun mkInducedQuotientMap (a: Term, r: Term, b: Term, f: Term) : Term =
    let
      val avoid = unionVars (unionVars (freeVarsTerm a) (freeVarsTerm r))
                            (unionVars (freeVarsTerm b) (freeVarsTerm f))
      val q = freshVar "_ind_pair" avoid
      val x = freshVar "_ind_x" (q :: avoid)
      val y = freshVar "_ind_y" (x :: q :: avoid)
    in
      CKappa (q,
        TSigma (x, ClassSort,
          TSigma (y, ClassSort,
            TProd (
              TProd (TIn (FVar x, a), TProd (TIn (FVar y, b), TIn (CDunaevPair (FVar x, FVar y), f))),
              TEq (FVar q, CDunaevPair (mkEquivClass (a, r, FVar x), FVar y))
            ))))
    end

  (* ========================================================================= *)
  (* 2. Ticket TKT-038: Equivalence Relations and Equivalence Classes          *)
  (* ========================================================================= *)

  (* 2.1 Equivalence Relation Endpoints:
     forall A:Class. forall R:Class. forall u:Class. forall v:Class.
       isEquivRelOn(A, R) -> [u, v]_D in R -> (u in A /\ v in A)
  *)
  val proofEquivRelEndpoints : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hUVinR", TIn (CDunaevPair (FVar "u", FVar "v"), FVar "R"),
          let
            val relBtw = EFst (EVar "hEquiv")
            val appRel = ETApp (ETApp (relBtw, FVar "u"), FVar "v")
          in
            EApp (appRel, EVar "hUVinR")
          end)))

  (* 2.2 Reflexivity of Equivalence Relation:
     forall A:Class. forall R:Class. forall x:Class.
       isEquivRelOn(A, R) -> x in A -> [x, x]_D in R
  *)
  val proofEquivRefl : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hXinA", TIn (FVar "x", FVar "A"),
          let
            val refl = EFst (ESnd (EVar "hEquiv"))
            val appRefl = ETApp (refl, FVar "x")
          in
            EApp (appRefl, EVar "hXinA")
          end)))

  (* 2.3 Symmetry of Equivalence Relation:
     forall A:Class. forall R:Class. forall _u:Class. forall _v:Class.
       isEquivRelOn(A, R) -> [_u, _v]_D in R -> [_v, _u]_D in R
  *)
  val proofEquivSym : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("_u", ClassSort), ("_v", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hUVinR", TIn (CDunaevPair (FVar "_u", FVar "_v"), FVar "R"),
          let
            val sym = EFst (ESnd (ESnd (EVar "hEquiv")))
            val appSym = ETApp (ETApp (sym, FVar "_u"), FVar "_v")
          in
            EApp (appSym, EVar "hUVinR")
          end)))

  (* 2.4 Transitivity of Equivalence Relation:
     forall A:Class. forall R:Class. forall _u:Class. forall _v:Class. forall _w:Class.
       isEquivRelOn(A, R) -> [_u, _v]_D in R -> [_v, _w]_D in R -> [_u, _w]_D in R
  *)
  val proofEquivTrans : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("_u", ClassSort), ("_v", ClassSort), ("_w", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hUVinR", TIn (CDunaevPair (FVar "_u", FVar "_v"), FVar "R"),
          ELam ("hVWinR", TIn (CDunaevPair (FVar "_v", FVar "_w"), FVar "R"),
            let
              val trans = ESnd (ESnd (ESnd (EVar "hEquiv")))
              val appTrans = ETApp (ETApp (ETApp (trans, FVar "_u"), FVar "_v"), FVar "_w")
            in
              EApp (EApp (appTrans, EVar "hUVinR"), EVar "hVWinR")
            end))))

  (* 2.5 Equivalence Class Member Introduction:
     forall A:Class. forall R:Class. forall _rep:Class. forall _elem:Class.
       Set(_elem) -> _elem in A -> [_rep, _elem]_D in R -> _elem in mkEquivClass(A, R, _rep)
  *)
  val proofEquivClassMemberIntro : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("_rep", ClassSort), ("_elem", ClassSort)]
      (let
        val cls = mkEquivClass (FVar "A", FVar "R", FVar "_rep")
        val CKappa (yVar, phi) = cls
        val compr = EAxCompr (yVar, phi, FVar "_elem")
      in
        ELam ("hSetElem", TSet (FVar "_elem"),
          ELam ("hElemInA", TIn (FVar "_elem", FVar "A"),
            ELam ("hRepElemInR", TIn (CDunaevPair (FVar "_rep", FVar "_elem"), FVar "R"),
              let
                val body = EPair (EVar "hElemInA", EVar "hRepElemInR")
                val packed = EPair (EVar "hSetElem", body)
              in
                EApp (EIffElimR compr, packed)
              end)))
      end)

  (* 2.6 Equivalence Class Member Elimination:
     forall A:Class. forall R:Class. forall _rep:Class. forall _elem:Class.
       _elem in mkEquivClass(A, R, _rep) -> (_elem in A /\ [_rep, _elem]_D in R)
  *)
  val proofEquivClassMemberElim : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("_rep", ClassSort), ("_elem", ClassSort)]
      (let
        val cls = mkEquivClass (FVar "A", FVar "R", FVar "_rep")
        val CKappa (yVar, phi) = cls
        val compr = EAxCompr (yVar, phi, FVar "_elem")
      in
        ELam ("hElemInCls", TIn (FVar "_elem", cls),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hElemInCls")
          in
            ESnd unpacked
          end)
      end)

  (* 2.7 Equivalence Class Self-Membership:
     forall A:Class. forall R:Class. forall x:Class.
       isEquivRelOn(A, R) -> Set(x) -> x in A -> x in mkEquivClass(A, R, x)
  *)
  val proofEquivClassSelfMember : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hSetX", TSet (FVar "x"),
          ELam ("hXinA", TIn (FVar "x", FVar "A"),
            let
              val reflPrf = EApp (EApp (ETApp (ETApp (ETApp (proofEquivRefl, FVar "A"), FVar "R"), FVar "x"), EVar "hEquiv"), EVar "hXinA")
              val introCls = ETApp (ETApp (ETApp (ETApp (proofEquivClassMemberIntro, FVar "A"), FVar "R"), FVar "x"), FVar "x")
            in
              EApp (EApp (EApp (introCls, EVar "hSetX"), EVar "hXinA"), reflPrf)
            end))))

  (* 2.8 Equivalence Class is a Subclass of Domain A:
     forall A:Class. forall R:Class. forall _rep:Class. forall _elem:Class.
       _elem in mkEquivClass(A, R, _rep) -> _elem in A
  *)
  val proofEquivClassSubset : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("_rep", ClassSort), ("_elem", ClassSort)]
      (ELam ("hElemInCls", TIn (FVar "_elem", mkEquivClass (FVar "A", FVar "R", FVar "_rep")),
        let
          val elimCls = ETApp (ETApp (ETApp (ETApp (proofEquivClassMemberElim, FVar "A"), FVar "R"), FVar "_rep"), FVar "_elem")
          val pair = EApp (elimCls, EVar "hElemInCls")
        in
          EFst pair
        end))

  (* ========================================================================= *)
  (* 3. Ticket TKT-039: Canonical Quotient, Projection & Class Equality        *)
  (* ========================================================================= *)

  (* 3.1 Equivalence Implies Equivalence Class Subclass:
     forall A:Class. forall R:Class. forall _u:Class. forall _v:Class.
       isEquivRelOn(A, R) -> [_u, _v]_D in R ->
         forall _z_elem:Class. _z_elem in mkEquivClass(A, R, _v) -> _z_elem in mkEquivClass(A, R, _u)
  *)
  val proofEquivToClassSub : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("_u", ClassSort), ("_v", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hUVinR", TIn (CDunaevPair (FVar "_u", FVar "_v"), FVar "R"),
          ETLam ("_z_elem", ClassSort,
            ELam ("hZinV", TIn (FVar "_z_elem", mkEquivClass (FVar "A", FVar "R", FVar "_v")),
              let
                val elimV = ETApp (ETApp (ETApp (ETApp (proofEquivClassMemberElim, FVar "A"), FVar "R"), FVar "_v"), FVar "_z_elem")
                val pairV = EApp (elimV, EVar "hZinV")
                val zinA = EFst pairV
                val vzInR = ESnd pairV
                val heredZ = EApp (EAxHeredity (FVar "_z_elem", mkEquivClass (FVar "A", FVar "R", FVar "_v")), EVar "hZinV")
                val transPrf = EApp (EApp (EApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofEquivTrans, FVar "A"), FVar "R"), FVar "_u"), FVar "_v"), FVar "_z_elem"), EVar "hEquiv"), EVar "hUVinR"), vzInR)
                val introU = ETApp (ETApp (ETApp (ETApp (proofEquivClassMemberIntro, FVar "A"), FVar "R"), FVar "_u"), FVar "_z_elem")
              in
                EApp (EApp (EApp (introU, heredZ), zinA), transPrf)
              end)))))

  (* 3.2 Equivalence Implies Equivalence Class Extensional Equality:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class.
       isEquivRelOn(A, R) -> [x, y]_D in R -> mkEquivClass(A, R, x) = mkEquivClass(A, R, y)
  *)
  val proofEquivToClassEq : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hXYinR", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "R"),
          let
            val clsX = mkEquivClass (FVar "A", FVar "R", FVar "x")
            val clsY = mkEquivClass (FVar "A", FVar "R", FVar "y")
            val symPrf = EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofEquivSym, FVar "A"), FVar "R"), FVar "x"), FVar "y"), EVar "hEquiv"), EVar "hXYinR")
            val subXY = EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofEquivToClassSub, FVar "A"), FVar "R"), FVar "x"), FVar "y"), EVar "hEquiv"), EVar "hXYinR")
            val subYX = EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofEquivToClassSub, FVar "A"), FVar "R"), FVar "y"), FVar "x"), EVar "hEquiv"), symPrf)
            val extAx = EAxExt (clsX, clsY)
            val extBody = ETLam ("_z", SetSort,
              EPair (
                ELam ("hInX", TIn (FVar "_z", clsX), EApp (ETApp (subYX, FVar "_z"), EVar "hInX")),
                ELam ("hInY", TIn (FVar "_z", clsY), EApp (ETApp (subXY, FVar "_z"), EVar "hInY"))
              ))
          in
            EApp (extAx, extBody)
          end)))

  (* 3.3 Equivalence Class Equality Implies Relatedness:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class.
       isEquivRelOn(A, R) -> Set(x) -> x in A -> y in A ->
         mkEquivClass(A, R, x) = mkEquivClass(A, R, y) -> [x, y]_D in R
  *)
  val proofClassEqToEquiv : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hSetX", TSet (FVar "x"),
          ELam ("hXinA", TIn (FVar "x", FVar "A"),
            ELam ("hYinA", TIn (FVar "y", FVar "A"),
              ELam ("hClsEq", TEq (mkEquivClass (FVar "A", FVar "R", FVar "x"), mkEquivClass (FVar "A", FVar "R", FVar "y")),
                let
                  val selfX = EApp (EApp (EApp (ETApp (ETApp (ETApp (proofEquivClassSelfMember, FVar "A"), FVar "R"), FVar "x"), EVar "hEquiv"), EVar "hSetX"), EVar "hXinA")
                  val xinClsY = ERewrite (EVar "hClsEq", "c", TIn (FVar "x", FVar "c"), selfX)
                  val elimY = ETApp (ETApp (ETApp (ETApp (proofEquivClassMemberElim, FVar "A"), FVar "R"), FVar "y"), FVar "x")
                  val pairYX = EApp (elimY, xinClsY)
                  val yxInR = ESnd pairYX
                  val symPrf = EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofEquivSym, FVar "A"), FVar "R"), FVar "y"), FVar "x"), EVar "hEquiv"), yxInR)
                in
                  symPrf
                end))))))

  (* 3.4 Disjointness or Identity: Shared Witness Implies Equality:
     forall A:Class. forall R:Class. forall x:Class. forall y:Class. forall w:Class.
       isEquivRelOn(A, R) ->
         w in mkEquivClass(A, R, x) -> w in mkEquivClass(A, R, y) ->
           mkEquivClass(A, R, x) = mkEquivClass(A, R, y)
  *)
  val proofDisjointOrEqualWitness : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort), ("y", ClassSort), ("w", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hWinX", TIn (FVar "w", mkEquivClass (FVar "A", FVar "R", FVar "x")),
          ELam ("hWinY", TIn (FVar "w", mkEquivClass (FVar "A", FVar "R", FVar "y")),
            let
              val elimX = ETApp (ETApp (ETApp (ETApp (proofEquivClassMemberElim, FVar "A"), FVar "R"), FVar "x"), FVar "w")
              val elimY = ETApp (ETApp (ETApp (ETApp (proofEquivClassMemberElim, FVar "A"), FVar "R"), FVar "y"), FVar "w")
              val xwInR = ESnd (EApp (elimX, EVar "hWinX"))
              val ywInR = ESnd (EApp (elimY, EVar "hWinY"))
              val wyInR = EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofEquivSym, FVar "A"), FVar "R"), FVar "y"), FVar "w"), EVar "hEquiv"), ywInR)
              val xyInR = EApp (EApp (EApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofEquivTrans, FVar "A"), FVar "R"), FVar "x"), FVar "w"), FVar "y"), EVar "hEquiv"), xwInR), wyInR)
            in
              EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofEquivToClassEq, FVar "A"), FVar "R"), FVar "x"), FVar "y"), EVar "hEquiv"), xyInR)
            end))))

  (* 3.5 Equivalence Class Power Set Inclusion:
     forall A:Class. forall R:Class. forall x:Class.
       Set(mkEquivClass(A, R, x)) -> mkEquivClass(A, R, x) in CPower(A)
  *)
  val proofEquivClassInPower : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort)]
      (let
        val cls = mkEquivClass (FVar "A", FVar "R", FVar "x")
        val subPhi = TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "v"), TIn (FVar "z", FVar "A")))
        val comprCls = EAxCompr ("v", subPhi, cls)
      in
        ELam ("hSetCls", TSet cls,
          let
            val subPrf = ETLam ("z", ClassSort,
              ELam ("hZinCls", TIn (FVar "z", cls),
                let
                  val elimSub = ETApp (ETApp (ETApp (ETApp (proofEquivClassSubset, FVar "A"), FVar "R"), FVar "x"), FVar "z")
                in
                  EApp (elimSub, EVar "hZinCls")
                end))
            val inKappa = EApp (ESnd comprCls, EPair (EVar "hSetCls", subPrf))
          in
            EFold (inKappa, TIn (cls, CPower (FVar "A")))
          end)
      end)

  (* 3.6 Canonical Projection Pair Introduction:
     forall A:Class. forall R:Class. forall x:Class.
       Set([x, [x]_R]_D) -> x in A -> [x, [x]_R]_D in mkCanonProj(A, R)
  *)
  val proofCanonProjPairIntro : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("x", ClassSort)]
      (let
        val cls = mkEquivClass (FVar "A", FVar "R", FVar "x")
        val pair = CDunaevPair (FVar "x", cls)
        val projKappa = mkCanonProj (FVar "A", FVar "R")
        val CKappa (pVar, projPhi) = projKappa
        val compr = EAxCompr (pVar, projPhi, pair)
        val expectedPhi = substTermInType pVar pair projPhi
      in
        ELam ("hSetPair", TSet pair,
          ELam ("hXinA", TIn (FVar "x", FVar "A"),
            let
              val innerWit = EPair (EVar "hXinA", ERefl pair)
              val packedWit = EPack (FVar "x", innerWit, expectedPhi)
              val setAndWit = EPair (EVar "hSetPair", packedWit)
            in
              EApp (EIffElimR compr, setAndWit)
            end))
      end)

  (* 3.7 Canonical Projection Pair Elimination:
     forall A:Class. forall R:Class. forall u:Class. forall v:Class.
       [u, v]_D in mkCanonProj(A, R) -> (u in A /\ v = mkEquivClass(A, R, u))
  *)
  val proofCanonProjPairElim : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("u", ClassSort), ("v", ClassSort)]
      (let
        val uv = CDunaevPair (FVar "u", FVar "v")
        val projKappa = mkCanonProj (FVar "A", FVar "R")
        val CKappa (pVar, projPhi) = projKappa
        val compr = EAxCompr (pVar, projPhi, uv)
      in
        ELam ("hInProj", TIn (uv, projKappa),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInProj")
            val existsX = ESnd unpacked
          in
            EUnpack (existsX, "x_wit", "hWit",
              let
                val xTerm = FVar "x_wit"
                val hypWit = EVar "hWit"
                val inA = EFst hypWit
                val eqPairs = ESnd hypWit
                val clsX = mkEquivClass (FVar "A", FVar "R", xTerm)
                val inj = ETApp (ETApp (ETApp (ETApp (proofDunaevPairInjectivity, FVar "u"), FVar "v"), xTerm), clsX)
                val eqUV = EApp (inj, eqPairs)
                val eqU = EFst eqUV
                val eqV = ESnd eqUV
                val uInA = ERewrite (ESym eqU, "t", TIn (FVar "t", FVar "A"), inA)
                val clsU = mkEquivClass (FVar "A", FVar "R", FVar "u")
                val clsX_eq_clsU = ERewrite (ESym eqU, "t", TEq (clsX, mkEquivClass (FVar "A", FVar "R", FVar "t")), ERefl clsX)
                val v_eq_clsU = ETrans (eqV, clsX_eq_clsU)
              in
                EPair (uInA, v_eq_clsU)
              end)
          end)
      end)

  (* 3.8 Canonical Projection is Single-Valued:
     forall A:Class. forall R:Class. isSingleValued(mkCanonProj(A, R))
  *)
  val proofCanonProjSingleValued : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        introAllVars [("x", ClassSort), ("v1", ClassSort), ("v2", ClassSort)]
          (ELam ("hPair1", TIn (CDunaevPair (FVar "x", FVar "v1"), mkCanonProj (FVar "A", FVar "R")),
            ELam ("hPair2", TIn (CDunaevPair (FVar "x", FVar "v2"), mkCanonProj (FVar "A", FVar "R")),
              let
                val elim1 = ETApp (ETApp (ETApp (ETApp (proofCanonProjPairElim, FVar "A"), FVar "R"), FVar "x"), FVar "v1")
                val elim2 = ETApp (ETApp (ETApp (ETApp (proofCanonProjPairElim, FVar "A"), FVar "R"), FVar "x"), FVar "v2")
                val eq1 = ESnd (EApp (elim1, EVar "hPair1"))
                val eq2 = ESnd (EApp (elim2, EVar "hPair2"))
              in
                ETrans (eq1, ESym eq2)
              end)))))

  (* 3.9 Canonical Projection is Total onto Quotient Class A/R:
     forall A:Class. forall R:Class.
       (forall x:Class. x in A -> Set(mkEquivClass(A, R, x))) ->
       (forall x:Class. x in A -> Set([x, mkEquivClass(A, R, x)]_D)) ->
         isTotalOn(A, mkQuotientClass(A, R), mkCanonProj(A, R))
  *)
  val proofCanonProjTotal : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ELam ("hSetCls", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (mkEquivClass (FVar "A", FVar "R", FVar "z")))),
          ELam ("hSetProj", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (CDunaevPair (FVar "z", mkEquivClass (FVar "A", FVar "R", FVar "z"))))),
            ETLam ("x", ClassSort,
              ELam ("hXinA", TIn (FVar "x", FVar "A"),
                let
                  val clsX = mkEquivClass (FVar "A", FVar "R", FVar "x")
                  val pairX = CDunaevPair (FVar "x", clsX)
                  val setClsX = EApp (ETApp (EVar "hSetCls", FVar "x"), EVar "hXinA")
                  val setPairX = EApp (ETApp (EVar "hSetProj", FVar "x"), EVar "hXinA")
                  val inPow = EApp (ETApp (ETApp (ETApp (proofEquivClassInPower, FVar "A"), FVar "R"), FVar "x"), setClsX)
                  val quotKappa = mkQuotientClass (FVar "A", FVar "R")
                  val CKappa (cVar, quotPhi) = quotKappa
                  val comprQuot = EAxCompr (cVar, quotPhi, clsX)
                  val expectedQuotPhi = substTermInType cVar clsX quotPhi
                  val TProd (_, innerSigma) = expectedQuotPhi
                  val witX = EPack (FVar "x", EPair (EVar "hXinA", ERefl clsX), innerSigma)
                  val quotBody = EPair (inPow, witX)
                  val clsXInQuot = EApp (EIffElimR comprQuot, EPair (setClsX, quotBody))
                  val pairInProj = EApp (EApp (ETApp (ETApp (ETApp (proofCanonProjPairIntro, FVar "A"), FVar "R"), FVar "x"), setPairX), EVar "hXinA")
                  val targetSigma = TSigma ("y", ClassSort,
                    TProd (
                      TIn (FVar "y", quotKappa),
                      TIn (CDunaevPair (FVar "x", FVar "y"), mkCanonProj (FVar "A", FVar "R"))
                    ))
                in
                  EPack (clsX, EPair (clsXInQuot, pairInProj), targetSigma)
                end))))))

  (* 3.10 Canonical Projection Relation Endpoints:
     forall A:Class. forall R:Class.
       (forall x:Class. x in A -> Set(mkEquivClass(A, R, x))) ->
         isRelBetween(A, mkQuotientClass(A, R), mkCanonProj(A, R))
  *)
  val proofCanonProjRelBetween : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ELam ("hSetCls", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (mkEquivClass (FVar "A", FVar "R", FVar "z")))),
          introAllVars [("u", ClassSort), ("v", ClassSort)]
            (ELam ("hInProj", TIn (CDunaevPair (FVar "u", FVar "v"), mkCanonProj (FVar "A", FVar "R")),
              let
                val elimProj = ETApp (ETApp (ETApp (ETApp (proofCanonProjPairElim, FVar "A"), FVar "R"), FVar "u"), FVar "v")
                val pair = EApp (elimProj, EVar "hInProj")
                val uInA = EFst pair
                val vEqClsU = ESnd pair
                val clsU = mkEquivClass (FVar "A", FVar "R", FVar "u")
                val setClsU = EApp (ETApp (EVar "hSetCls", FVar "u"), uInA)
                val inPow = EApp (ETApp (ETApp (ETApp (proofEquivClassInPower, FVar "A"), FVar "R"), FVar "u"), setClsU)
                val quotKappa = mkQuotientClass (FVar "A", FVar "R")
                val CKappa (cVar, quotPhi) = quotKappa
                val comprQuot = EAxCompr (cVar, quotPhi, clsU)
                val expectedQuotPhi = substTermInType cVar clsU quotPhi
                val TProd (_, innerSigma) = expectedQuotPhi
                val witU = EPack (FVar "u", EPair (uInA, ERefl clsU), innerSigma)
                val clsUInQuot = EApp (EIffElimR comprQuot, EPair (setClsU, EPair (inPow, witU)))
                val vInQuot = ERewrite (ESym vEqClsU, "t", TIn (FVar "t", quotKappa), clsUInQuot)
              in
                EPair (uInA, vInQuot)
              end)))))

  (* 3.11 Canonical Projection is a Class Map:
     forall A:Class. forall R:Class.
       (forall x:Class. x in A -> Set(mkEquivClass(A, R, x))) ->
       (forall x:Class. x in A -> Set([x, mkEquivClass(A, R, x)]_D)) ->
         isClassMap(A, mkQuotientClass(A, R), mkCanonProj(A, R))
  *)
  val proofCanonProjIsClassMap : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ELam ("hSetCls", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (mkEquivClass (FVar "A", FVar "R", FVar "z")))),
          ELam ("hSetProj", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (CDunaevPair (FVar "z", mkEquivClass (FVar "A", FVar "R", FVar "z"))))),
            let
              val relBtw = EApp (ETApp (ETApp (proofCanonProjRelBetween, FVar "A"), FVar "R"), EVar "hSetCls")
              val sv = ETApp (ETApp (proofCanonProjSingleValued, FVar "A"), FVar "R")
              val tot = EApp (EApp (ETApp (ETApp (proofCanonProjTotal, FVar "A"), FVar "R"), EVar "hSetCls"), EVar "hSetProj")
            in
              EPair (relBtw, EPair (sv, tot))
            end))))

  (* 3.12 Canonical Projection is Surjective onto Quotient Class A/R:
     forall A:Class. forall R:Class.
       (forall x:Class. x in A -> Set(mkEquivClass(A, R, x))) ->
       (forall x:Class. x in A -> Set([x, mkEquivClass(A, R, x)]_D)) ->
         isClassSurj(A, mkQuotientClass(A, R), mkCanonProj(A, R))
  *)
  val proofCanonProjIsClassSurj : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ELam ("hSetCls", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (mkEquivClass (FVar "A", FVar "R", FVar "z")))),
          ELam ("hSetProj", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (CDunaevPair (FVar "z", mkEquivClass (FVar "A", FVar "R", FVar "z"))))),
            let
              val isMap = EApp (EApp (ETApp (ETApp (proofCanonProjIsClassMap, FVar "A"), FVar "R"), EVar "hSetCls"), EVar "hSetProj")
              val isSurj = ETLam ("C", ClassSort,
                ELam ("hCinQuot", TIn (FVar "C", mkQuotientClass (FVar "A", FVar "R")),
                  let
                    val quotKappa = mkQuotientClass (FVar "A", FVar "R")
                    val CKappa (cVar, quotPhi) = quotKappa
                    val comprQuot = EAxCompr (cVar, quotPhi, FVar "C")
                    val unpacked = EApp (EIffElimL comprQuot, EVar "hCinQuot")
                    val innerProd = ESnd unpacked
                    val existsX = ESnd innerProd
                  in
                    EUnpack (existsX, "x_wit", "hXWit",
                      let
                        val xTerm = FVar "x_wit"
                        val hypX = EVar "hXWit"
                        val inA = EFst hypX
                        val cEqClsX = ESnd hypX
                        val setProjX = EApp (ETApp (EVar "hSetProj", xTerm), inA)
                        val pairInProj = EApp (EApp (ETApp (ETApp (ETApp (proofCanonProjPairIntro, FVar "A"), FVar "R"), xTerm), setProjX), inA)
                        val pairWithC = ERewrite (ESym cEqClsX, "t", TIn (CDunaevPair (xTerm, FVar "t"), mkCanonProj (FVar "A", FVar "R")), pairInProj)
                        val targetSigma = TSigma ("x", ClassSort, TIn (CDunaevPair (FVar "x", FVar "C"), mkCanonProj (FVar "A", FVar "R")))
                      in
                        EPack (xTerm, pairWithC, targetSigma)
                      end)
                  end))
            in
              EPair (isMap, isSurj)
            end))))

  (* ========================================================================= *)
  (* 4. Ticket TKT-040: Fundamental Homomorphism Theorem for Quotients         *)
  (* ========================================================================= *)

  (* 4.1 Induced Quotient Map Pair Introduction:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class. forall x:Class. forall y:Class.
       Set([[x]_R, y]_D) -> x in A -> y in B -> [x, y]_D in F ->
         [[x]_R, y]_D in mkInducedQuotientMap(A, R, B, F)
  *)
  val proofInducedMapPairIntro : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("B", ClassSort), ("F", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (let
        val clsX = mkEquivClass (FVar "A", FVar "R", FVar "x")
        val pair = CDunaevPair (clsX, FVar "y")
        val indKappa = mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")
        val CKappa (qVar, indPhi) = indKappa
        val compr = EAxCompr (qVar, indPhi, pair)
        val expectedPhi = substTermInType qVar pair indPhi
        val TSigma (xVar, _, bodyX) = expectedPhi
        val TSigma (yVar, _, innerType) = bodyX
      in
        ELam ("hSetPair", TSet pair,
          ELam ("hXinA", TIn (FVar "x", FVar "A"),
            ELam ("hYinB", TIn (FVar "y", FVar "B"),
              ELam ("hXYinF", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "F"),
                let
                  val innerData = EPair (EVar "hXinA", EPair (EVar "hYinB", EVar "hXYinF"))
                  val innerWit = EPair (innerData, ERefl pair)
                  val witY = EPack (FVar "y", innerWit, substTermInType xVar (FVar "x") bodyX)
                  val witX = EPack (FVar "x", witY, expectedPhi)
                  val setAndWit = EPair (EVar "hSetPair", witX)
                in
                  EApp (EIffElimR compr, setAndWit)
                end))))
      end)

  (* 4.2 Induced Quotient Map Pair Elimination:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class. forall c:Class. forall y:Class.
       [c, y]_D in mkInducedQuotientMap(A, R, B, F) ->
         exists x:Class. (x in A /\ y in B /\ [x, y]_D in F /\ c = mkEquivClass(A, R, x))
  *)
  val proofInducedMapPairElim : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("B", ClassSort), ("F", ClassSort), ("c", ClassSort), ("y", ClassSort)]
      (let
        val cy = CDunaevPair (FVar "c", FVar "y")
        val indKappa = mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")
        val CKappa (qVar, indPhi) = indKappa
        val compr = EAxCompr (qVar, indPhi, cy)
      in
        ELam ("hInInd", TIn (cy, indKappa),
          let
            val unpacked = EApp (EIffElimL compr, EVar "hInInd")
            val existsX = ESnd unpacked
            val targetSigma = TSigma ("x_res", ClassSort,
              TProd (TIn (FVar "x_res", FVar "A"),
              TProd (TIn (FVar "y", FVar "B"),
              TProd (TIn (CDunaevPair (FVar "x_res", FVar "y"), FVar "F"),
                     TEq (FVar "c", mkEquivClass (FVar "A", FVar "R", FVar "x_res"))))))
          in
            EUnpack (existsX, "x_wit", "hXWit",
              let
                val existsY = EVar "hXWit"
              in
                EUnpack (existsY, "y_wit", "hYWit",
                  let
                    val xTerm = FVar "x_wit"
                    val yTerm = FVar "y_wit"
                    val hyp = EVar "hYWit"
                    val data = EFst hyp
                    val eqPair = ESnd hyp
                    val inA = EFst data
                    val inB = EFst (ESnd data)
                    val inF = ESnd (ESnd data)
                    val clsX = mkEquivClass (FVar "A", FVar "R", xTerm)
                    val inj = ETApp (ETApp (ETApp (ETApp (proofDunaevPairInjectivity, FVar "c"), FVar "y"), clsX), yTerm)
                    val eqCY = EApp (inj, eqPair)
                    val eqC = EFst eqCY
                    val eqY = ESnd eqCY
                    val yInB = ERewrite (ESym eqY, "t", TIn (FVar "t", FVar "B"), inB)
                    val xyInF = ERewrite (ESym eqY, "t", TIn (CDunaevPair (xTerm, FVar "t"), FVar "F"), inF)
                    val outData = EPair (inA, EPair (yInB, EPair (xyInF, eqC)))
                  in
                    EPack (xTerm, outData, targetSigma)
                  end)
              end)
          end)
      end)

  (* 4.3 Induced Quotient Map Relation Endpoints:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class.
       (forall x:Class. x in A -> Set(mkEquivClass(A, R, x))) ->
         isRelBetween(mkQuotientClass(A, R), B, mkInducedQuotientMap(A, R, B, F))
  *)
  val proofInducedMapRelBetween : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("F", ClassSort,
            ELam ("hSetCls", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (mkEquivClass (FVar "A", FVar "R", FVar "z")))),
              introAllVars [("c", ClassSort), ("y", ClassSort)]
                (ELam ("hInInd", TIn (CDunaevPair (FVar "c", FVar "y"), mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")),
                  let
                    val elimInd = ETApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapPairElim, FVar "A"), FVar "R"), FVar "B"), FVar "F"), FVar "c"), FVar "y")
                    val unpacked = EApp (elimInd, EVar "hInInd")
                    val targetProd = TProd (TIn (FVar "c", mkQuotientClass (FVar "A", FVar "R")), TIn (FVar "y", FVar "B"))
                  in
                    EUnpack (unpacked, "x_wit", "hWit",
                      let
                        val xTerm = FVar "x_wit"
                        val hyp = EVar "hWit"
                        val inA = EFst hyp
                        val inB = EFst (ESnd hyp)
                        val inF = EFst (ESnd (ESnd hyp))
                        val eqC = ESnd (ESnd (ESnd hyp))
                        val clsX = mkEquivClass (FVar "A", FVar "R", xTerm)
                        val setClsX = EApp (ETApp (EVar "hSetCls", xTerm), inA)
                        val inPow = EApp (ETApp (ETApp (ETApp (proofEquivClassInPower, FVar "A"), FVar "R"), xTerm), setClsX)
                        val quotKappa = mkQuotientClass (FVar "A", FVar "R")
                        val CKappa (cVar, quotPhi) = quotKappa
                        val comprQuot = EAxCompr (cVar, quotPhi, clsX)
                        val expectedQuotPhi = substTermInType cVar clsX quotPhi
                        val TProd (_, innerSigma) = expectedQuotPhi
                        val witX = EPack (xTerm, EPair (inA, ERefl clsX), innerSigma)
                        val clsXInQuot = EApp (EIffElimR comprQuot, EPair (setClsX, EPair (inPow, witX)))
                        val cInQuot = ERewrite (ESym eqC, "t", TIn (FVar "t", quotKappa), clsXInQuot)
                      in
                        EPair (cInQuot, inB)
                      end)
                  end)))))))

  (* 4.4 Induced Quotient Map is Single-Valued:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class.
       isEquivRelOn(A, R) ->
       (forall x:Class. x in A -> Set(x)) ->
       respectsEquivRel(A, R, F) ->
         isSingleValued(mkInducedQuotientMap(A, R, B, F))
  *)
  val proofInducedMapSingleValued : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("F", ClassSort,
            ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
              ELam ("hSetElems", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (FVar "z"))),
                ELam ("hResp", respectsEquivRel (FVar "A", FVar "R", FVar "F"),
                  introAllVars [("c", ClassSort), ("y1", ClassSort), ("y2", ClassSort)]
                    (ELam ("hPair1", TIn (CDunaevPair (FVar "c", FVar "y1"), mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")),
                      ELam ("hPair2", TIn (CDunaevPair (FVar "c", FVar "y2"), mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")),
                        let
                          val elim1 = ETApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapPairElim, FVar "A"), FVar "R"), FVar "B"), FVar "F"), FVar "c"), FVar "y1")
                          val elim2 = ETApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapPairElim, FVar "A"), FVar "R"), FVar "B"), FVar "F"), FVar "c"), FVar "y2")
                          val unp1 = EApp (elim1, EVar "hPair1")
                          val unp2 = EApp (elim2, EVar "hPair2")
                        in
                          EUnpack (unp1, "x1_wit", "h1",
                            EUnpack (unp2, "x2_wit", "h2",
                              let
                                val x1 = FVar "x1_wit"
                                val x2 = FVar "x2_wit"
                                val hyp1 = EVar "h1"
                                val hyp2 = EVar "h2"
                                val inA1 = EFst hyp1
                                val inF1 = EFst (ESnd (ESnd hyp1))
                                val eqC1 = ESnd (ESnd (ESnd hyp1))
                                val inA2 = EFst hyp2
                                val inF2 = EFst (ESnd (ESnd hyp2))
                                val eqC2 = ESnd (ESnd (ESnd hyp2))
                                val setX1 = EApp (ETApp (EVar "hSetElems", x1), inA1)
                                val setX2 = EApp (ETApp (EVar "hSetElems", x2), inA2)
                                val clsEq = ETrans (ESym eqC1, eqC2)
                                val x1x2InR = EApp (EApp (EApp (EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofClassEqToEquiv, FVar "A"), FVar "R"), x1), x2), EVar "hEquiv"), setX1), inA1), inA2), clsEq)
                                val respAt = ETApp (ETApp (EVar "hResp", x1), x2)
                                val respAtInR = EApp (respAt, x1x2InR)
                                val respAtY = ETApp (ETApp (respAtInR, FVar "y1"), FVar "y2")
                              in
                                EApp (EApp (respAtY, inF1), inF2)
                              end))
                        end))))))))))

  (* 4.5 Induced Quotient Map is Total onto B:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class.
       isTotalOn(A, B, F) ->
       (forall x:Class. forall y:Class. x in A -> y in B -> Set([mkEquivClass(A, R, x), y]_D)) ->
         isTotalOn(mkQuotientClass(A, R), B, mkInducedQuotientMap(A, R, B, F))
  *)
  val proofInducedMapTotal : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("F", ClassSort,
            ELam ("hTotF", isTotalOn (FVar "A", FVar "B", FVar "F"),
              ELam ("hSetIndPair", TPi ("x_p", ClassSort, TPi ("y_p", ClassSort, TArrow (TIn (FVar "x_p", FVar "A"), TArrow (TIn (FVar "y_p", FVar "B"), TSet (CDunaevPair (mkEquivClass (FVar "A", FVar "R", FVar "x_p"), FVar "y_p")))))),
                ETLam ("c", ClassSort,
                  ELam ("hCinQuot", TIn (FVar "c", mkQuotientClass (FVar "A", FVar "R")),
                    let
                      val quotKappa = mkQuotientClass (FVar "A", FVar "R")
                      val CKappa (cVar, quotPhi) = quotKappa
                      val comprQuot = EAxCompr (cVar, quotPhi, FVar "c")
                      val unpacked = EApp (EIffElimL comprQuot, EVar "hCinQuot")
                      val existsX = ESnd (ESnd unpacked)
                      val targetSigma = TSigma ("y_res", ClassSort,
                        TProd (TIn (FVar "y_res", FVar "B"),
                               TIn (CDunaevPair (FVar "c", FVar "y_res"), mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F"))))
                    in
                      EUnpack (existsX, "x_wit", "hXWit",
                        let
                          val xTerm = FVar "x_wit"
                          val hypX = EVar "hXWit"
                          val inA = EFst hypX
                          val cEqClsX = ESnd hypX
                          val totAtX = EApp (ETApp (EVar "hTotF", xTerm), inA)
                        in
                          EUnpack (totAtX, "y_wit", "hYWit",
                            let
                              val yTerm = FVar "y_wit"
                              val hypY = EVar "hYWit"
                              val inB = EFst hypY
                              val inF = ESnd hypY
                              val setPair = EApp (EApp (ETApp (ETApp (EVar "hSetIndPair", xTerm), yTerm), inA), inB)
                              val introInd = ETApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapPairIntro, FVar "A"), FVar "R"), FVar "B"), FVar "F"), xTerm), yTerm)
                              val pairInInd = EApp (EApp (EApp (EApp (introInd, setPair), inA), inB), inF)
                              val cyInInd = ERewrite (ESym cEqClsX, "t", TIn (CDunaevPair (FVar "t", yTerm), mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")), pairInInd)
                            in
                              EPack (yTerm, EPair (inB, cyInInd), targetSigma)
                            end)
                        end)
                    end))))))))

  (* 4.6 Induced Quotient Map is a Class Map:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class.
       isEquivRelOn(A, R) ->
       (forall x:Class. x in A -> Set(x)) ->
       (forall x:Class. x in A -> Set(mkEquivClass(A, R, x))) ->
       (forall x:Class. forall y:Class. x in A -> y in B -> Set([mkEquivClass(A, R, x), y]_D)) ->
       respectsEquivRel(A, R, F) ->
       isTotalOn(A, B, F) ->
         isClassMap(mkQuotientClass(A, R), B, mkInducedQuotientMap(A, R, B, F))
  *)
  val proofInducedMapIsClassMap : Expr =
    ETLam ("A", ClassSort,
      ETLam ("R", ClassSort,
        ETLam ("B", ClassSort,
          ETLam ("F", ClassSort,
            ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
              ELam ("hSetElems", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (FVar "z"))),
                ELam ("hSetCls", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (mkEquivClass (FVar "A", FVar "R", FVar "z")))),
                  ELam ("hSetIndPair", TPi ("x_p", ClassSort, TPi ("y_p", ClassSort, TArrow (TIn (FVar "x_p", FVar "A"), TArrow (TIn (FVar "y_p", FVar "B"), TSet (CDunaevPair (mkEquivClass (FVar "A", FVar "R", FVar "x_p"), FVar "y_p")))))),
                    ELam ("hResp", respectsEquivRel (FVar "A", FVar "R", FVar "F"),
                      ELam ("hTotF", isTotalOn (FVar "A", FVar "B", FVar "F"),
                        let
                          val relBtw = EApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapRelBetween, FVar "A"), FVar "R"), FVar "B"), FVar "F"), EVar "hSetCls")
                          val sv = EApp (EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapSingleValued, FVar "A"), FVar "R"), FVar "B"), FVar "F"), EVar "hEquiv"), EVar "hSetElems"), EVar "hResp")
                          val tot = EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapTotal, FVar "A"), FVar "R"), FVar "B"), FVar "F"), EVar "hTotF"), EVar "hSetIndPair")
                        in
                          EPair (relBtw, EPair (sv, tot))
                        end))))))))))

  (* 4.7 Fundamental Factorization: F_bar o pi_R Pointwise Introduction:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class. forall x:Class. forall y:Class.
       Set([x, y]_D) -> Set([x, [x]_R]_D) -> Set([[x]_R, y]_D) ->
       x in A -> y in B -> [x, y]_D in F ->
         [x, y]_D in mkMapComp(mkInducedQuotientMap(A, R, B, F), mkCanonProj(A, R))
  *)
  val proofInducedMapFactorizationIntro : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("B", ClassSort), ("F", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hSetXY", TSet (CDunaevPair (FVar "x", FVar "y")),
        ELam ("hSetProj", TSet (CDunaevPair (FVar "x", mkEquivClass (FVar "A", FVar "R", FVar "x"))),
          ELam ("hSetInd", TSet (CDunaevPair (mkEquivClass (FVar "A", FVar "R", FVar "x"), FVar "y")),
            ELam ("hXinA", TIn (FVar "x", FVar "A"),
              ELam ("hYinB", TIn (FVar "y", FVar "B"),
                ELam ("hXYinF", TIn (CDunaevPair (FVar "x", FVar "y"), FVar "F"),
                  let
                    val inProj = EApp (EApp (ETApp (ETApp (ETApp (proofCanonProjPairIntro, FVar "A"), FVar "R"), FVar "x"), EVar "hSetProj"), EVar "hXinA")
                    val introInd = ETApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapPairIntro, FVar "A"), FVar "R"), FVar "B"), FVar "F"), FVar "x"), FVar "y")
                    val inInd = EApp (EApp (EApp (EApp (introInd, EVar "hSetInd"), EVar "hXinA"), EVar "hYinB"), EVar "hXYinF")
                    val compIntro = ETApp (ETApp (ETApp (ETApp (ETApp (proofCompPairIntro, mkCanonProj (FVar "A", FVar "R")), mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")), FVar "x"), mkEquivClass (FVar "A", FVar "R", FVar "x")), FVar "y")
                  in
                    EApp (EApp (EApp (compIntro, EVar "hSetXY"), inProj), inInd)
                  end)))))))

  (* 4.8 Fundamental Factorization: F_bar o pi_R Pointwise Elimination:
     forall A:Class. forall R:Class. forall B:Class. forall F:Class. forall x:Class. forall y:Class.
       isEquivRelOn(A, R) ->
       (forall z:Class. z in A -> Set(z)) ->
       respectsEquivRel(A, R, F) ->
       isClassMap(A, B, F) ->
         [x, y]_D in mkMapComp(mkInducedQuotientMap(A, R, B, F), mkCanonProj(A, R)) ->
           [x, y]_D in F
  *)
  val proofInducedMapFactorizationElim : Expr =
    introAllVars [("A", ClassSort), ("R", ClassSort), ("B", ClassSort), ("F", ClassSort), ("x", ClassSort), ("y", ClassSort)]
      (ELam ("hEquiv", isEquivRelOn (FVar "A", FVar "R"),
        ELam ("hSetElems", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TSet (FVar "z"))),
          ELam ("hResp", respectsEquivRel (FVar "A", FVar "R", FVar "F"),
            ELam ("hMapF", isClassMap (FVar "A", FVar "B", FVar "F"),
              ELam ("hInComp", TIn (CDunaevPair (FVar "x", FVar "y"), mkMapComp (mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F"), mkCanonProj (FVar "A", FVar "R"))),
                let
                  val compElim = ETApp (ETApp (ETApp (ETApp (proofCompPairElim, mkCanonProj (FVar "A", FVar "R")), mkInducedQuotientMap (FVar "A", FVar "R", FVar "B", FVar "F")), FVar "x"), FVar "y")
                  val unpComp = EApp (compElim, EVar "hInComp")
                in
                  EUnpack (unpComp, "c_wit", "hCWit",
                    let
                      val cTerm = FVar "c_wit"
                      val inProj = EFst (EVar "hCWit")
                      val inInd = ESnd (EVar "hCWit")
                      val elimProj = ETApp (ETApp (ETApp (ETApp (proofCanonProjPairElim, FVar "A"), FVar "R"), FVar "x"), cTerm)
                      val pairProj = EApp (elimProj, inProj)
                      val xInA = EFst pairProj
                      val cEqClsX = ESnd pairProj
                      val elimInd = ETApp (ETApp (ETApp (ETApp (ETApp (ETApp (proofInducedMapPairElim, FVar "A"), FVar "R"), FVar "B"), FVar "F"), cTerm), FVar "y")
                      val unpInd = EApp (elimInd, inInd)
                    in
                      EUnpack (unpInd, "x_prime", "hPrimeWit",
                        let
                          val xPrime = FVar "x_prime"
                          val hyp = EVar "hPrimeWit"
                          val xPrimeInA = EFst hyp
                          val yInB = EFst (ESnd hyp)
                          val xPrimeYInF = EFst (ESnd (ESnd hyp))
                          val cEqClsXPrime = ESnd (ESnd (ESnd hyp))
                          val clsXEqClsXPrime = ETrans (ESym cEqClsX, cEqClsXPrime)
                          val setX = EApp (ETApp (EVar "hSetElems", FVar "x"), xInA)
                          val setXPrime = EApp (ETApp (EVar "hSetElems", xPrime), xPrimeInA)
                          val xXPrimeInR = EApp (EApp (EApp (EApp (EApp (ETApp (ETApp (ETApp (ETApp (proofClassEqToEquiv, FVar "A"), FVar "R"), FVar "x"), xPrime), EVar "hEquiv"), setX), xInA), xPrimeInA), clsXEqClsXPrime)
                          val totF = ESnd (ESnd (EVar "hMapF"))
                          val totAtX = EApp (ETApp (totF, FVar "x"), xInA)
                        in
                          EUnpack (totAtX, "fx_wit", "hFXWit",
                            let
                              val fx = FVar "fx_wit"
                              val hypFX = EVar "hFXWit"
                              val fxInB = EFst hypFX
                              val xFxInF = ESnd hypFX
                              val respAt = ETApp (ETApp (EVar "hResp", FVar "x"), xPrime)
                              val respAtInR = EApp (respAt, xXPrimeInR)
                              val fxEqY = EApp (EApp (ETApp (ETApp (respAtInR, fx), FVar "y"), xFxInF), xPrimeYInF)
                            in
                              ERewrite (fxEqY, "t", TIn (CDunaevPair (FVar "x", FVar "t"), FVar "F"), xFxInF)
                            end)
                        end)
                    end)
                end))))))

end;
