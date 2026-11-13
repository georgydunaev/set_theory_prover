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

end;
