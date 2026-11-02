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

end;
