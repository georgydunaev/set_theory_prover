(**
  set_theory_prover/program/nbg_set_algebra.ML
  Standard Library NBG Set & Class Boolean Algebra Lemmas (Stage I Predicative).
  Architected & Implemented by Gemini 4 Argon (Ticket TKT-025).

  All proofs are written in the portable SML'97 core subset (CakeML & Poly/ML
  compatible, zero raw non-ASCII bytes) and verified by NBGCompiler.typeCheck [].
**)

structure NBGSetAlgebra =
struct

  open NBGCompiler
  open NBGTactics

  (* ========================================================================= *)
  (* 1. Idempotence of Binary Class Intersection                               *)
  (*    forall A:Class. forall x:Class. x in (A n A) <-> x in A                *)
  (* ========================================================================= *)
  val proofInterIdemp : Expr =
    introAllVars [("A", ClassSort), ("x", ClassSort)]
      (let
        val interPhi = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "A"))
        val interKappa = CKappa ("_u", interPhi)
        val comprX = EAxCompr ("_u", interPhi, FVar "x")
        val fwd =
          ELam ("hInInter", TIn (FVar "x", CBinInter (FVar "A", FVar "A")),
            let
              val unIn = EUnfold (EVar "hInInter", TIn (FVar "x", interKappa))
              val unpacked = EApp (EFst comprX, unIn)
            in
              EFst (ESnd unpacked)
            end)
        val bwd =
          ELam ("hInA", TIn (FVar "x", FVar "A"),
            let
              val hSetX = EApp (EAxHeredity (FVar "x", FVar "A"), EVar "hInA")
              val pairInA = EPair (EVar "hInA", EVar "hInA")
              val inKappa = EApp (ESnd comprX, EPair (hSetX, pairInA))
            in
              EFold (inKappa, TIn (FVar "x", CBinInter (FVar "A", FVar "A")))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* ========================================================================= *)
  (* 2. Idempotence of Binary Class Union                                      *)
  (*    forall A:Class. forall x:Class. x in (A u A) <-> x in A                *)
  (* ========================================================================= *)
  val proofUnionIdemp : Expr =
    introAllVars [("A", ClassSort), ("x", ClassSort)]
      (let
        val unionPhi = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "A"))
        val unionKappa = CKappa ("_u", unionPhi)
        val comprX = EAxCompr ("_u", unionPhi, FVar "x")
        val fwd =
          ELam ("hInUnion", TIn (FVar "x", CBinUnion (FVar "A", FVar "A")),
            let
              val unIn = EUnfold (EVar "hInUnion", TIn (FVar "x", unionKappa))
              val unpacked = EApp (EFst comprX, unIn)
            in
              ECase (ESnd unpacked, "hL", EVar "hL", "hR", EVar "hR")
            end)
        val bwd =
          ELam ("hInA", TIn (FVar "x", FVar "A"),
            let
              val hSetX = EApp (EAxHeredity (FVar "x", FVar "A"), EVar "hInA")
              val disjInA = EInl (EVar "hInA", TIn (FVar "x", FVar "A"))
              val inKappa = EApp (ESnd comprX, EPair (hSetX, disjInA))
            in
              EFold (inKappa, TIn (FVar "x", CBinUnion (FVar "A", FVar "A")))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* ========================================================================= *)
  (* 3. Binary Intersection Left Inclusion / Absorption                        *)
  (*    forall A:Class. forall B:Class. (A n B) c= A                           *)
  (* ========================================================================= *)
  val proofInterSubLeft : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort)]
      (let
        val interPhi = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val interKappa = CKappa ("_u", interPhi)
        val comprZ = EAxCompr ("_u", interPhi, FVar "z")
        val body =
          ETLam ("z", ClassSort,
            ELam ("hInInter", TIn (FVar "z", CBinInter (FVar "A", FVar "B")),
              let
                val unIn = EUnfold (EVar "hInInter", TIn (FVar "z", interKappa))
                val unpacked = EApp (EFst comprZ, unIn)
              in
                EFst (ESnd unpacked)
              end))
      in
        EFold (body, TSub (CBinInter (FVar "A", FVar "B"), FVar "A"))
      end)

  (* ========================================================================= *)
  (* 4. Binary Intersection Right Inclusion / Absorption                       *)
  (*    forall A:Class. forall B:Class. (A n B) c= B                           *)
  (* ========================================================================= *)
  val proofInterSubRight : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort)]
      (let
        val interPhi = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val interKappa = CKappa ("_u", interPhi)
        val comprZ = EAxCompr ("_u", interPhi, FVar "z")
        val body =
          ETLam ("z", ClassSort,
            ELam ("hInInter", TIn (FVar "z", CBinInter (FVar "A", FVar "B")),
              let
                val unIn = EUnfold (EVar "hInInter", TIn (FVar "z", interKappa))
                val unpacked = EApp (EFst comprZ, unIn)
              in
                ESnd (ESnd unpacked)
              end))
      in
        EFold (body, TSub (CBinInter (FVar "A", FVar "B"), FVar "B"))
      end)

  (* ========================================================================= *)
  (* 5. Binary Union Left Inclusion / Absorption                               *)
  (*    forall A:Class. forall B:Class. A c= (A u B)                           *)
  (* ========================================================================= *)
  val proofUnionSubLeft : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort)]
      (let
        val unionPhi = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val comprZ = EAxCompr ("_u", unionPhi, FVar "z")
        val body =
          ETLam ("z", ClassSort,
            ELam ("hInA", TIn (FVar "z", FVar "A"),
              let
                val hSetZ = EApp (EAxHeredity (FVar "z", FVar "A"), EVar "hInA")
                val disj = EInl (EVar "hInA", TIn (FVar "z", FVar "B"))
                val inKappa = EApp (ESnd comprZ, EPair (hSetZ, disj))
              in
                EFold (inKappa, TIn (FVar "z", CBinUnion (FVar "A", FVar "B")))
              end))
      in
        EFold (body, TSub (FVar "A", CBinUnion (FVar "A", FVar "B")))
      end)

  (* ========================================================================= *)
  (* 6. Binary Union Right Inclusion / Absorption                              *)
  (*    forall A:Class. forall B:Class. B c= (A u B)                           *)
  (* ========================================================================= *)
  val proofUnionSubRight : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort)]
      (let
        val unionPhi = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val comprZ = EAxCompr ("_u", unionPhi, FVar "z")
        val body =
          ETLam ("z", ClassSort,
            ELam ("hInB", TIn (FVar "z", FVar "B"),
              let
                val hSetZ = EApp (EAxHeredity (FVar "z", FVar "B"), EVar "hInB")
                val disj = EInr (EVar "hInB", TIn (FVar "z", FVar "A"))
                val inKappa = EApp (ESnd comprZ, EPair (hSetZ, disj))
              in
                EFold (inKappa, TIn (FVar "z", CBinUnion (FVar "A", FVar "B")))
              end))
      in
        EFold (body, TSub (FVar "B", CBinUnion (FVar "A", FVar "B")))
      end)

  (* ========================================================================= *)
  (* 7. Empty Class Intersection Absorption                                    *)
  (*    forall A:Class. forall x:Class. x in (A n 0) -> _|_                    *)
  (* ========================================================================= *)
  val proofInterEmptyRight : Expr =
    introAllVars [("A", ClassSort), ("x", ClassSort)]
      (let
        val interPhi = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", CEmpty))
        val interKappa = CKappa ("_u", interPhi)
        val comprX = EAxCompr ("_u", interPhi, FVar "x")
      in
        ELam ("hInInter", TIn (FVar "x", CBinInter (FVar "A", CEmpty)),
          let
            val unIn = EUnfold (EVar "hInInter", TIn (FVar "x", interKappa))
            val unpacked = EApp (EFst comprX, unIn)
            val hInEmpty = ESnd (ESnd unpacked)
          in
            EApp (ETApp (proofEmptyClassNoElements, FVar "x"), hInEmpty)
          end)
      end)

  (* ========================================================================= *)
  (* 8. Empty Class Union Identity                                             *)
  (*    forall A:Class. forall x:Class. x in (A u 0) <-> x in A                *)
  (* ========================================================================= *)
  val proofUnionEmptyRight : Expr =
    introAllVars [("A", ClassSort), ("x", ClassSort)]
      (let
        val unionPhi = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", CEmpty))
        val unionKappa = CKappa ("_u", unionPhi)
        val comprX = EAxCompr ("_u", unionPhi, FVar "x")
        val fwd =
          ELam ("hInUnion", TIn (FVar "x", CBinUnion (FVar "A", CEmpty)),
            let
              val unIn = EUnfold (EVar "hInUnion", TIn (FVar "x", unionKappa))
              val unpacked = EApp (EFst comprX, unIn)
              val absR = EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "x"), EVar "hR"), TIn (FVar "x", FVar "A"))
            in
              ECase (ESnd unpacked, "hL", EVar "hL", "hR", absR)
            end)
        val bwd =
          ELam ("hInA", TIn (FVar "x", FVar "A"),
            let
              val hSetX = EApp (EAxHeredity (FVar "x", FVar "A"), EVar "hInA")
              val disjInA = EInl (EVar "hInA", TIn (FVar "x", CEmpty))
              val inKappa = EApp (ESnd comprX, EPair (hSetX, disjInA))
            in
              EFold (inKappa, TIn (FVar "x", CBinUnion (FVar "A", CEmpty)))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* ========================================================================= *)
  (* 9. Binary Class Intersection Commutativity                                *)
  (*    forall A:Class. forall B:Class. forall x:Class.                        *)
  (*      x in (A n B) <-> x in (B n A)                                        *)
  (* ========================================================================= *)
  val proofInterComm : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("x", ClassSort)]
      (let
        val interPhiAB = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val interPhiBA = TProd (TIn (FVar "_u", FVar "B"), TIn (FVar "_u", FVar "A"))
        val comprAB = EAxCompr ("_u", interPhiAB, FVar "x")
        val comprBA = EAxCompr ("_u", interPhiBA, FVar "x")
        val fwd =
          ELam ("hInAB", TIn (FVar "x", CBinInter (FVar "A", FVar "B")),
            let
              val unIn = EUnfold (EVar "hInAB", TIn (FVar "x", CKappa ("_u", interPhiAB)))
              val unpacked = EApp (EFst comprAB, unIn)
              val hSet = EFst unpacked
              val hAB = ESnd unpacked
              val hBA = EPair (ESnd hAB, EFst hAB)
              val inKappaBA = EApp (ESnd comprBA, EPair (hSet, hBA))
            in
              EFold (inKappaBA, TIn (FVar "x", CBinInter (FVar "B", FVar "A")))
            end)
        val bwd =
          ELam ("hInBA", TIn (FVar "x", CBinInter (FVar "B", FVar "A")),
            let
              val unIn = EUnfold (EVar "hInBA", TIn (FVar "x", CKappa ("_u", interPhiBA)))
              val unpacked = EApp (EFst comprBA, unIn)
              val hSet = EFst unpacked
              val hBA = ESnd unpacked
              val hAB = EPair (ESnd hBA, EFst hBA)
              val inKappaAB = EApp (ESnd comprAB, EPair (hSet, hAB))
            in
              EFold (inKappaAB, TIn (FVar "x", CBinInter (FVar "A", FVar "B")))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* ========================================================================= *)
  (* 10. Binary Class Union Commutativity                                      *)
  (*     forall A:Class. forall B:Class. forall x:Class.                       *)
  (*       x in (A u B) <-> x in (B u A)                                       *)
  (* ========================================================================= *)
  val proofUnionComm : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("x", ClassSort)]
      (let
        val unionPhiAB = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val unionPhiBA = TSum (TIn (FVar "_u", FVar "B"), TIn (FVar "_u", FVar "A"))
        val comprAB = EAxCompr ("_u", unionPhiAB, FVar "x")
        val comprBA = EAxCompr ("_u", unionPhiBA, FVar "x")
        val fwd =
          ELam ("hInAB", TIn (FVar "x", CBinUnion (FVar "A", FVar "B")),
            let
              val unIn = EUnfold (EVar "hInAB", TIn (FVar "x", CKappa ("_u", unionPhiAB)))
              val unpacked = EApp (EFst comprAB, unIn)
              val hSet = EFst unpacked
              val hAB = ESnd unpacked
              val swapped = ECase (hAB, "hA", EInr (EVar "hA", TIn (FVar "x", FVar "B")),
                                        "hB", EInl (EVar "hB", TIn (FVar "x", FVar "A")))
              val inKappaBA = EApp (ESnd comprBA, EPair (hSet, swapped))
            in
              EFold (inKappaBA, TIn (FVar "x", CBinUnion (FVar "B", FVar "A")))
            end)
        val bwd =
          ELam ("hInBA", TIn (FVar "x", CBinUnion (FVar "B", FVar "A")),
            let
              val unIn = EUnfold (EVar "hInBA", TIn (FVar "x", CKappa ("_u", unionPhiBA)))
              val unpacked = EApp (EFst comprBA, unIn)
              val hSet = EFst unpacked
              val hBA = ESnd unpacked
              val swapped = ECase (hBA, "hB", EInr (EVar "hB", TIn (FVar "x", FVar "A")),
                                        "hA", EInl (EVar "hA", TIn (FVar "x", FVar "B")))
              val inKappaAB = EApp (ESnd comprAB, EPair (hSet, swapped))
            in
              EFold (inKappaAB, TIn (FVar "x", CBinUnion (FVar "A", FVar "B")))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* ========================================================================= *)
  (* 11. Empty Class Left Intersection Absorption                              *)
  (*     forall A:Class. forall x:Class. x in (0 n A) -> _|_                   *)
  (* ========================================================================= *)
  val proofInterEmptyLeft : Expr =
    introAllVars [("A", ClassSort), ("x", ClassSort)]
      (let
        val interPhi = TProd (TIn (FVar "_u", CEmpty), TIn (FVar "_u", FVar "A"))
        val interKappa = CKappa ("_u", interPhi)
        val comprX = EAxCompr ("_u", interPhi, FVar "x")
      in
        ELam ("hInInter", TIn (FVar "x", CBinInter (CEmpty, FVar "A")),
          let
            val unIn = EUnfold (EVar "hInInter", TIn (FVar "x", interKappa))
            val unpacked = EApp (EFst comprX, unIn)
            val hInEmpty = EFst (ESnd unpacked)
          in
            EApp (ETApp (proofEmptyClassNoElements, FVar "x"), hInEmpty)
          end)
      end)

  (* ========================================================================= *)
  (* 12. Empty Class Left Union Identity                                       *)
  (*     forall A:Class. forall x:Class. x in (0 u A) <-> x in A               *)
  (* ========================================================================= *)
  val proofUnionEmptyLeft : Expr =
    introAllVars [("A", ClassSort), ("x", ClassSort)]
      (let
        val unionPhi = TSum (TIn (FVar "_u", CEmpty), TIn (FVar "_u", FVar "A"))
        val unionKappa = CKappa ("_u", unionPhi)
        val comprX = EAxCompr ("_u", unionPhi, FVar "x")
        val fwd =
          ELam ("hInUnion", TIn (FVar "x", CBinUnion (CEmpty, FVar "A")),
            let
              val unIn = EUnfold (EVar "hInUnion", TIn (FVar "x", unionKappa))
              val unpacked = EApp (EFst comprX, unIn)
              val absL = EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "x"), EVar "hL"), TIn (FVar "x", FVar "A"))
            in
              ECase (ESnd unpacked, "hL", absL, "hR", EVar "hR")
            end)
        val bwd =
          ELam ("hInA", TIn (FVar "x", FVar "A"),
            let
              val hSetX = EApp (EAxHeredity (FVar "x", FVar "A"), EVar "hInA")
              val disjInA = EInr (EVar "hInA", TIn (FVar "x", CEmpty))
              val inKappa = EApp (ESnd comprX, EPair (hSetX, disjInA))
            in
              EFold (inKappa, TIn (FVar "x", CBinUnion (CEmpty, FVar "A")))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* ========================================================================= *)
  (* 13. Subclass Inclusion Reflexivity                                        *)
  (*     forall A:Class. A c= A                                                *)
  (* ========================================================================= *)
  val proofSubRefl : Expr =
    introAllVars [("A", ClassSort)]
      (let
        val body =
          ETLam ("z", ClassSort,
            ELam ("hInA", TIn (FVar "z", FVar "A"),
              EVar "hInA"))
      in
        EFold (body, TSub (FVar "A", FVar "A"))
      end)

  (* ========================================================================= *)
  (* 14. Subclass Inclusion Transitivity                                       *)
  (*     forall A:Class. forall B:Class. forall C:Class.                       *)
  (*       (A c= B) -> (B c= C) -> (A c= C)                                    *)
  (* ========================================================================= *)
  val proofSubTrans : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("C", ClassSort)]
      (ELam ("hAB", TSub (FVar "A", FVar "B"),
        ELam ("hBC", TSub (FVar "B", FVar "C"),
          let
            val unAB = EUnfold (EVar "hAB", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TIn (FVar "z", FVar "B"))))
            val unBC = EUnfold (EVar "hBC", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "B"), TIn (FVar "z", FVar "C"))))
            val body =
              ETLam ("z", ClassSort,
                ELam ("hInA", TIn (FVar "z", FVar "A"),
                  let
                    val inB = EApp (ETApp (unAB, FVar "z"), EVar "hInA")
                    val inC = EApp (ETApp (unBC, FVar "z"), inB)
                  in
                    inC
                  end))
          in
            EFold (body, TSub (FVar "A", FVar "C"))
          end)))

  (* ========================================================================= *)
  (* 15. Binary Intersection Inclusion (Greatest Lower Bound)                  *)
  (*     forall A:Class. forall B:Class. forall C:Class.                       *)
  (*       (C c= A) -> (C c= B) -> (C c= (A n B))                              *)
  (* ========================================================================= *)
  val proofInterSubBoth : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("C", ClassSort)]
      (ELam ("hCA", TSub (FVar "C", FVar "A"),
        ELam ("hCB", TSub (FVar "C", FVar "B"),
          let
            val interPhi = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
            val comprZ = EAxCompr ("_u", interPhi, FVar "z")
            val unCA = EUnfold (EVar "hCA", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "C"), TIn (FVar "z", FVar "A"))))
            val unCB = EUnfold (EVar "hCB", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "C"), TIn (FVar "z", FVar "B"))))
            val body =
              ETLam ("z", ClassSort,
                ELam ("hInC", TIn (FVar "z", FVar "C"),
                  let
                    val inA = EApp (ETApp (unCA, FVar "z"), EVar "hInC")
                    val inB = EApp (ETApp (unCB, FVar "z"), EVar "hInC")
                    val hSetZ = EApp (EAxHeredity (FVar "z", FVar "C"), EVar "hInC")
                    val inKappa = EApp (ESnd comprZ, EPair (hSetZ, EPair (inA, inB)))
                  in
                    EFold (inKappa, TIn (FVar "z", CBinInter (FVar "A", FVar "B")))
                  end))
          in
            EFold (body, TSub (FVar "C", CBinInter (FVar "A", FVar "B")))
          end)))

  (* ========================================================================= *)
  (* 16. Binary Union Inclusion (Least Upper Bound)                            *)
  (*     forall A:Class. forall B:Class. forall C:Class.                       *)
  (*       (A c= C) -> (B c= C) -> ((A u B) c= C)                              *)
  (* ========================================================================= *)
  val proofUnionSubBoth : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("C", ClassSort)]
      (ELam ("hAC", TSub (FVar "A", FVar "C"),
        ELam ("hBC", TSub (FVar "B", FVar "C"),
          let
            val unionPhi = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
            val unionKappa = CKappa ("_u", unionPhi)
            val comprZ = EAxCompr ("_u", unionPhi, FVar "z")
            val unAC = EUnfold (EVar "hAC", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "A"), TIn (FVar "z", FVar "C"))))
            val unBC = EUnfold (EVar "hBC", TPi ("z", ClassSort, TArrow (TIn (FVar "z", FVar "B"), TIn (FVar "z", FVar "C"))))
            val body =
              ETLam ("z", ClassSort,
                ELam ("hInUnion", TIn (FVar "z", CBinUnion (FVar "A", FVar "B")),
                  let
                    val unIn = EUnfold (EVar "hInUnion", TIn (FVar "z", unionKappa))
                    val unpacked = EApp (EFst comprZ, unIn)
                    val disj = ESnd unpacked
                    val caseA = EApp (ETApp (unAC, FVar "z"), EVar "hA")
                    val caseB = EApp (ETApp (unBC, FVar "z"), EVar "hB")
                  in
                    ECase (disj, "hA", caseA, "hB", caseB)
                  end))
          in
            EFold (body, TSub (CBinUnion (FVar "A", FVar "B"), FVar "C"))
          end)))

  (* ========================================================================= *)
  (* 17. Intersection-over-Union Absorption Law                                *)
  (*     forall A:Class. forall B:Class. forall x:Class.                       *)
  (*       x in (A n (A u B)) <-> x in A                                       *)
  (* ========================================================================= *)
  val proofInterUnionAbsorb : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("x", ClassSort)]
      (let
        val unionAB = CBinUnion (FVar "A", FVar "B")
        val unionPhi = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val comprUnion = EAxCompr ("_u", unionPhi, FVar "x")
        val interPhi = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", unionAB))
        val comprInter = EAxCompr ("_u", interPhi, FVar "x")
        val fwd =
          ELam ("hInInter", TIn (FVar "x", CBinInter (FVar "A", unionAB)),
            let
              val unIn = EUnfold (EVar "hInInter", TIn (FVar "x", CKappa ("_u", interPhi)))
              val unpacked = EApp (EFst comprInter, unIn)
            in
              EFst (ESnd unpacked)
            end)
        val bwd =
          ELam ("hInA", TIn (FVar "x", FVar "A"),
            let
              val hSetX = EApp (EAxHeredity (FVar "x", FVar "A"), EVar "hInA")
              val disj = EInl (EVar "hInA", TIn (FVar "x", FVar "B"))
              val inUnion = EFold (EApp (ESnd comprUnion, EPair (hSetX, disj)), TIn (FVar "x", unionAB))
              val inKappaInter = EApp (ESnd comprInter, EPair (hSetX, EPair (EVar "hInA", inUnion)))
            in
              EFold (inKappaInter, TIn (FVar "x", CBinInter (FVar "A", unionAB)))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

  (* ========================================================================= *)
  (* 18. Union-over-Intersection Absorption Law                                *)
  (*     forall A:Class. forall B:Class. forall x:Class.                       *)
  (*       x in (A u (A n B)) <-> x in A                                       *)
  (* ========================================================================= *)
  val proofUnionInterAbsorb : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("x", ClassSort)]
      (let
        val interAB = CBinInter (FVar "A", FVar "B")
        val interPhi = TProd (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", FVar "B"))
        val comprInter = EAxCompr ("_u", interPhi, FVar "x")
        val unionPhi = TSum (TIn (FVar "_u", FVar "A"), TIn (FVar "_u", interAB))
        val comprUnion = EAxCompr ("_u", unionPhi, FVar "x")
        val fwd =
          ELam ("hInUnion", TIn (FVar "x", CBinUnion (FVar "A", interAB)),
            let
              val unIn = EUnfold (EVar "hInUnion", TIn (FVar "x", CKappa ("_u", unionPhi)))
              val unpacked = EApp (EFst comprUnion, unIn)
              val disj = ESnd unpacked
              val caseInter =
                let
                  val unInter = EUnfold (EVar "hInter", TIn (FVar "x", CKappa ("_u", interPhi)))
                  val unpackedInter = EApp (EFst comprInter, unInter)
                in
                  EFst (ESnd unpackedInter)
                end
            in
              ECase (disj, "hA", EVar "hA", "hInter", caseInter)
            end)
        val bwd =
          ELam ("hInA", TIn (FVar "x", FVar "A"),
            let
              val hSetX = EApp (EAxHeredity (FVar "x", FVar "A"), EVar "hInA")
              val disj = EInl (EVar "hInA", TIn (FVar "x", interAB))
              val inKappaUnion = EApp (ESnd comprUnion, EPair (hSetX, disj))
            in
              EFold (inKappaUnion, TIn (FVar "x", CBinUnion (FVar "A", interAB)))
            end)
      in
        EIffIntro (fwd, bwd)
      end)

end;
