(**
  Boolean algebra of classes: laws of intersection, union and inclusion as proof expressions.
  Membership in A n B and A u B unfolds to its defining formula (ProofExpressionTactics.elimMember).
**)

structure NBGSetAlgebra =
struct

  open ProofExpressions
  open ProofExpressionTactics

  local
    val a = FVar "A" and b = FVar "B" and c = FVar "C" and x = FVar "x" and z = FVar "z"
    fun classes names = introAllVars (List.map (fn n => (n, ClassSort)) names)
    (* x in K <-> x in L, from the proof of each direction under a hypothesis *)
    fun sameMembers (k, l) (h1, fwd) (h2, bwd) =
      EIffIntro (ELam (h1, TIn (x, k), fwd), ELam (h2, TIn (x, l), bwd))
    fun fromEmpty (t, h) goal = EAbort (EApp (ETApp (proofEmptyClassNoElements, t), EVar h), goal)
  in

  (* x in (A n A) <-> x in A *)
  val proofInterIdemp : Expr =
    let val k = CBinInter (a, a) in
      classes ["A", "x"] (sameMembers (k, a)
        ("h", EFst (elimMember (x, k) (EVar "h")))
        ("hA", introMember (x, k) (EPair (EVar "hA", EVar "hA"))))
    end

  (* x in (A u A) <-> x in A *)
  val proofUnionIdemp : Expr =
    let val k = CBinUnion (a, a) in
      classes ["A", "x"] (sameMembers (k, a)
        ("h", ECase (elimMember (x, k) (EVar "h"), "hL", EVar "hL", "hR", EVar "hR"))
        ("hA", introMember (x, k) (EInl (EVar "hA", TIn (x, a)))))
    end

  (* (A n B) c= A *)
  val proofInterSubLeft : Expr =
    let val k = CBinInter (a, b) in
      classes ["A", "B"] (introSub ("z", "h") (k, a) (EFst (elimMember (z, k) (EVar "h"))))
    end

  (* (A n B) c= B *)
  val proofInterSubRight : Expr =
    let val k = CBinInter (a, b) in
      classes ["A", "B"] (introSub ("z", "h") (k, b) (ESnd (elimMember (z, k) (EVar "h"))))
    end

  (* A c= (A u B) *)
  val proofUnionSubLeft : Expr =
    let val k = CBinUnion (a, b) in
      classes ["A", "B"] (introSub ("z", "hA") (a, k) (introMember (z, k) (EInl (EVar "hA", TIn (z, b)))))
    end

  (* B c= (A u B) *)
  val proofUnionSubRight : Expr =
    let val k = CBinUnion (a, b) in
      classes ["A", "B"] (introSub ("z", "hB") (b, k) (introMember (z, k) (EInr (EVar "hB", TIn (z, a)))))
    end

  (* x in (A n 0) -> _|_ *)
  val proofInterEmptyRight : Expr =
    let val k = CBinInter (a, CEmpty) in
      classes ["A", "x"] (ELam ("h", TIn (x, k),
        EApp (ETApp (proofEmptyClassNoElements, x), ESnd (elimMember (x, k) (EVar "h")))))
    end

  (* x in (A u 0) <-> x in A *)
  val proofUnionEmptyRight : Expr =
    let val k = CBinUnion (a, CEmpty) in
      classes ["A", "x"] (sameMembers (k, a)
        ("h", ECase (elimMember (x, k) (EVar "h"), "hL", EVar "hL", "hR", fromEmpty (x, "hR") (TIn (x, a))))
        ("hA", introMember (x, k) (EInl (EVar "hA", TIn (x, CEmpty)))))
    end

  (* x in (A n B) <-> x in (B n A) *)
  val proofInterComm : Expr =
    let
      val ab = CBinInter (a, b) and ba = CBinInter (b, a)
      fun swap (k, l) h =
        let val both = elimMember (x, k) (EVar h) in introMember (x, l) (EPair (ESnd both, EFst both)) end
    in
      classes ["A", "B", "x"] (sameMembers (ab, ba) ("hAB", swap (ab, ba) "hAB") ("hBA", swap (ba, ab) "hBA"))
    end

  (* x in (A u B) <-> x in (B u A) *)
  val proofUnionComm : Expr =
    let
      val ab = CBinUnion (a, b) and ba = CBinUnion (b, a)
      fun swap (k, l) (p, q) h =   (* K is P u Q, L is Q u P *)
        introMember (x, l) (ECase (elimMember (x, k) (EVar h),
          "hP", EInr (EVar "hP", TIn (x, q)), "hQ", EInl (EVar "hQ", TIn (x, p))))
    in
      classes ["A", "B", "x"]
        (sameMembers (ab, ba) ("hAB", swap (ab, ba) (a, b) "hAB") ("hBA", swap (ba, ab) (b, a) "hBA"))
    end

  (* x in (0 n A) -> _|_ *)
  val proofInterEmptyLeft : Expr =
    let val k = CBinInter (CEmpty, a) in
      classes ["A", "x"] (ELam ("h", TIn (x, k),
        EApp (ETApp (proofEmptyClassNoElements, x), EFst (elimMember (x, k) (EVar "h")))))
    end

  (* x in (0 u A) <-> x in A *)
  val proofUnionEmptyLeft : Expr =
    let val k = CBinUnion (CEmpty, a) in
      classes ["A", "x"] (sameMembers (k, a)
        ("h", ECase (elimMember (x, k) (EVar "h"), "hL", fromEmpty (x, "hL") (TIn (x, a)), "hR", EVar "hR"))
        ("hA", introMember (x, k) (EInr (EVar "hA", TIn (x, CEmpty)))))
    end

  (* A c= A *)
  val proofSubRefl : Expr = classes ["A"] (introSub ("z", "hA") (a, a) (EVar "hA"))

  (* (A c= B) -> (B c= C) -> (A c= C) *)
  val proofSubTrans : Expr =
    classes ["A", "B", "C"] (introImpls [("hAB", TSub (a, b)), ("hBC", TSub (b, c))]
      (introSub ("z", "hA") (a, c)
        (elimSub (b, c) (EVar "hBC") z (elimSub (a, b) (EVar "hAB") z (EVar "hA")))))

  (* (C c= A) -> (C c= B) -> (C c= (A n B)) *)
  val proofInterSubBoth : Expr =
    let val k = CBinInter (a, b) in
      classes ["A", "B", "C"] (introImpls [("hCA", TSub (c, a)), ("hCB", TSub (c, b))]
        (introSub ("z", "hC") (c, k) (introMember (z, k)
          (EPair (elimSub (c, a) (EVar "hCA") z (EVar "hC"), elimSub (c, b) (EVar "hCB") z (EVar "hC"))))))
    end

  (* (A c= C) -> (B c= C) -> ((A u B) c= C) *)
  val proofUnionSubBoth : Expr =
    let val k = CBinUnion (a, b) in
      classes ["A", "B", "C"] (introImpls [("hAC", TSub (a, c)), ("hBC", TSub (b, c))]
        (introSub ("z", "h") (k, c) (ECase (elimMember (z, k) (EVar "h"),
          "hA", elimSub (a, c) (EVar "hAC") z (EVar "hA"),
          "hB", elimSub (b, c) (EVar "hBC") z (EVar "hB")))))
    end

  (* x in (A n (A u B)) <-> x in A *)
  val proofInterUnionAbsorb : Expr =
    let val union = CBinUnion (a, b) val k = CBinInter (a, union) in
      classes ["A", "B", "x"] (sameMembers (k, a)
        ("h", EFst (elimMember (x, k) (EVar "h")))
        ("hA", introMember (x, k)
          (EPair (EVar "hA", introMember (x, union) (EInl (EVar "hA", TIn (x, b)))))))
    end

  (* x in (A u (A n B)) <-> x in A *)
  val proofUnionInterAbsorb : Expr =
    let val inter = CBinInter (a, b) val k = CBinUnion (a, inter) in
      classes ["A", "B", "x"] (sameMembers (k, a)
        ("h", ECase (elimMember (x, k) (EVar "h"),
          "hA", EVar "hA", "hInter", EFst (elimMember (x, inter) (EVar "hInter"))))
        ("hA", introMember (x, k) (EInl (EVar "hA", TIn (x, inter)))))
    end

  end
end;
