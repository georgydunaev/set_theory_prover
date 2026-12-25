(**
  set_theory_prover/program/mktd3/surface/proof_expression_tactics.ML
  First-Order Tactic Combinators, Boolean Algebra & Dunaev Relational Algebra
  built on top of `ProofExpressions` (Stages I & II).
  Architected & Implemented by Gemini 4 Argon (Ticket TKT-625).
**)

structure ProofExpressionTactics =
struct

  open ProofExpressions

  (* ========================================================================= *)
  (* 1. Tactical Proof-Building Combinators                                    *)
  (* ========================================================================= *)

  (* Wrap a proof body in nested universal introductions /\(x1:s1).../\(xn:sn) *)
  fun introAllVars (vars: (string * Sort) list) (body: Expr) : Expr =
    List.foldr (fn ((x, s), acc) => ETLam (x, s, acc)) body vars

  (* Instantiate a universal proof with a sequence of class/set terms          *)
  fun elimAllVars (prf: Expr) (terms: Term list) : Expr =
    List.foldl (fn (t, acc) => ETApp (acc, t)) prf terms

  (* Wrap a proof body in nested implication introductions \(h1:T1)...\(hn:Tn) *)
  fun introImpls (hyps: (string * Type) list) (body: Expr) : Expr =
    List.foldr (fn ((h, ty), acc) => ELam (h, ty, acc)) body hyps

  (* Construct an instance of NBG comprehension schema z in {x | phi} <-> (isSet(z) /\ phi[x:=z]) *)
  fun proveFromComprehension (x: string) (phi: Type) (z: Term) : Expr =
    EAxCompr (x, phi, z)

  (* Membership in a class that is defined by its members (ProofExpressions.memberFormula): from a proof
     of z in K a proof of the defining formula, and back. A comprehension {x | phi} is no such
     class; its members are reached by EAxCompr. *)
  fun elimMember (z: Term, class: Term) (prf: Expr) : Expr =
    case memberFormula (z, class) of
      SOME phi => EUnfold (prf, phi)
    | NONE => raise TypeError ("elimMember: " ^ termToString class ^ " is not defined by its members")
  fun introMember (z: Term, class: Term) (prf: Expr) : Expr = EFold (prf, TIn (z, class))

  (* Inclusion: from the proof, for a variable z and a proof of z in A, that z in B *)
  fun introSub (z: string, h: string) (a: Term, b: Term) (body: Expr) : Expr =
    EFold (ETLam (z, ClassSort, ELam (h, TIn (FVar z, a), body)), TSub (a, b))
  fun elimSub (a: Term, b: Term) (sub: Expr) (z: Term) (hIn: Expr) : Expr =
    let val v = freshVar "z" (unionVars (freeVarsTerm a) (freeVarsTerm b))
    in EApp (ETApp (EUnfold (sub, TPi (v, ClassSort, TArrow (TIn (FVar v, a), TIn (FVar v, b)))), z), hIn) end

  (* ========================================================================= *)
  (* 2. Biconditional & De Morgan Algebra Combinators                          *)
  (* ========================================================================= *)

  (* Theorem: Biconditional Reflexivity: A <-> A *)
  fun proofIffRefl (tyA: Type) : Expr =
    EIffIntro (proofIdentity tyA, proofIdentity tyA)

  (* Theorem: Biconditional Symmetry: (A <-> B) -> (B <-> A) *)
  fun proofIffSym (tyA: Type) (tyB: Type) : Expr =
    ELam ("hIff", TIff (tyA, tyB),
      EIffIntro (EIffElimR (EVar "hIff"), EIffElimL (EVar "hIff")))

  (* Theorem: Biconditional Transitivity: ((A <-> B) /\ (B <-> C)) -> (A <-> C) *)
  fun proofIffTrans (tyA: Type) (tyB: Type) (tyC: Type) : Expr =
    let
      val premTy = TProd (TIff (tyA, tyB), TIff (tyB, tyC))
      val ab = EFst (EVar "h")
      val bc = ESnd (EVar "h")
      val fwd =
        ELam ("x", tyA,
          EApp (EIffElimL bc, EApp (EIffElimL ab, EVar "x")))
      val bwd =
        ELam ("z", tyC,
          EApp (EIffElimR ab, EApp (EIffElimR bc, EVar "z")))
    in
      ELam ("h", premTy, EIffIntro (fwd, bwd))
    end

  (* Theorem: Contraposition: (A -> B) -> ((B -> _|_) -> (A -> _|_)) *)
  fun proofContraposition (tyA: Type) (tyB: Type) : Expr =
    ELam ("f", TArrow (tyA, tyB),
      ELam ("notB", TArrow (tyB, TBottom),
        ELam ("a", tyA,
          EApp (EVar "notB", EApp (EVar "f", EVar "a")))))

  (* Theorem: Constructive De Morgan 1: ((A \/ B) -> _|_) -> ((A -> _|_) /\ (B -> _|_)) *)
  fun proofDeMorganNotOr (tyA: Type) (tyB: Type) : Expr =
    ELam ("notOr", TArrow (TOr (tyA, tyB), TBottom),
      EPair (
        ELam ("a", tyA, EApp (EVar "notOr", EInl (EVar "a", tyB))),
        ELam ("b", tyB, EApp (EVar "notOr", EInr (EVar "b", tyA)))
      ))

  (* Theorem: Constructive De Morgan 2: ((A -> _|_) /\ (B -> _|_)) -> ((A \/ B) -> _|_) *)
  fun proofDeMorganAndNotToNotOr (tyA: Type) (tyB: Type) : Expr =
    ELam ("p", TProd (TArrow (tyA, TBottom), TArrow (tyB, TBottom)),
      ELam ("disj", TOr (tyA, tyB),
        ECase (EVar "disj",
          "a", EApp (EFst (EVar "p"), EVar "a"),
          "b", EApp (ESnd (EVar "p"), EVar "b"))))

  (* Theorem: Class Difference Exclusion Law:                                  *)
  (*   forall A:Class. forall B:Class. forall z:Class.                         *)
  (*     (z in { x | x in A /\ (x in B -> _|_) } /\ z in B) -> _|_             *)
  val proofDiffExcludesRight : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("z", ClassSort)]
      (let
        val diffPhi = TProd (TIn (FVar "x", FVar "A"), TArrow (TIn (FVar "x", FVar "B"), TBottom))
        val diffClass = CKappa ("x", diffPhi)
        val compr = EAxCompr ("x", diffPhi, FVar "z")
        val premTy = TProd (TIn (FVar "z", diffClass), TIn (FVar "z", FVar "B"))
      in
        ELam ("h", premTy,
          let
            val unpacked = EApp (EFst compr, EFst (EVar "h"))
            val notInB = ESnd (ESnd unpacked)
          in
            EApp (notInB, ESnd (EVar "h"))
          end)
      end)

  (* Theorem: Class Difference Subclass Left Law:                               *)
  (*   forall A:Class. forall B:Class. forall z:Class.                         *)
  (*     z in { x | x in A /\ (x in B -> _|_) } -> z in A                      *)
  val proofDiffSubclassLeft : Expr =
    introAllVars [("A", ClassSort), ("B", ClassSort), ("z", ClassSort)]
      (let
        val diffPhi = TProd (TIn (FVar "x", FVar "A"), TArrow (TIn (FVar "x", FVar "B"), TBottom))
        val diffClass = CKappa ("x", diffPhi)
        val compr = EAxCompr ("x", diffPhi, FVar "z")
      in
        ELam ("hInDiff", TIn (FVar "z", diffClass),
          let
            val unpacked = EApp (EFst compr, EVar "hInDiff")
            val inA_and_notInB = ESnd unpacked
          in
            EFst inA_and_notInB
          end)
      end)

  (* ========================================================================= *)
  (* 3. Dunaev Tagged-Pair Relational Algebra (Using Class Variables!)         *)
  (* MANDATORY RULE: We fiercely avoid using the type Set (SetSort). Use the   *)
  (* type Class (ClassSort) everywhere. Any kind of class comprehension        *)
  (* {x | phi(x)} MUST NOT be altered with NBG/Set-type motivation -- it MUST  *)
  (* use Class variables.                                                      *)
  (* ========================================================================= *)

  (* Cartesian Product A x_D B = { p | exists u:Class. exists v:Class. (u in A /\ v in B) /\ p = [u, v]_D } *)
  fun mkDunaevCartesian (a: Term, b: Term) : Term =
    let
      val avoid = unionVars (freeVarsTerm a) (freeVarsTerm b)
      val p = freshVar "p" avoid
      val u = freshVar "u" (p :: avoid)
      val v = freshVar "v" (u :: p :: avoid)
    in
      CKappa (p,
        TSigma (u, ClassSort,
          TSigma (v, ClassSort,
            TProd (
              TProd (TIn (FVar u, a), TIn (FVar v, b)),
              TEq (FVar p, CDOPair (FVar u, FVar v))
            ))))
    end

  (* Converse Relation R^-1 = { p | exists u:Class. exists v:Class. [v, u]_D in R /\ p = [u, v]_D } *)
  fun mkConverseRel (r: Term) : Term =
    let
      val avoid = freeVarsTerm r
      val p = freshVar "p" avoid
      val u = freshVar "u" (p :: avoid)
      val v = freshVar "v" (u :: p :: avoid)
    in
      CKappa (p,
        TSigma (u, ClassSort,
          TSigma (v, ClassSort,
            TProd (
              TIn (CDOPair (FVar v, FVar u), r),
              TEq (FVar p, CDOPair (FVar u, FVar v))
            ))))
    end

  (* Relational Composition S o R = { p | exists u:Class. exists v:Class. exists w:Class. ([u, v]_D in R /\ [v, w]_D in S) /\ p = [u, w]_D } *)
  fun mkRelComp (sRel: Term, rRel: Term) : Term =
    let
      val avoid = unionVars (freeVarsTerm sRel) (freeVarsTerm rRel)
      val p = freshVar "p" avoid
      val u = freshVar "u" (p :: avoid)
      val v = freshVar "v" (u :: p :: avoid)
      val w = freshVar "w" (v :: u :: p :: avoid)
    in
      CKappa (p,
        TSigma (u, ClassSort,
          TSigma (v, ClassSort,
            TSigma (w, ClassSort,
              TProd (
                TProd (TIn (CDOPair (FVar u, FVar v), rRel), TIn (CDOPair (FVar v, FVar w), sRel)),
                TEq (FVar p, CDOPair (FVar u, FVar w))
              )))))
    end

  (* Theorem: Dunaev Pair Congruence under Class Equality:                     *)
  (*   forall A1 A2 B1 B2:Class. (A1 = A2 /\ B1 = B2) -> [A1, B1]_D = [A2, B2]_D *)
  val proofDOPairCongruence : Expr =
    introAllVars [("A1", ClassSort), ("A2", ClassSort), ("B1", ClassSort), ("B2", ClassSort)]
      (ELam ("hEqs", TProd (TEq (FVar "A1", FVar "A2"), TEq (FVar "B1", FVar "B2")),
        let
          (* Step 1: rewrite A1 -> A2 in [A1, B1]_D = [u, B1]_D starting from refl([A1, B1]_D) *)
          val step1 =
            ERewrite (
              EFst (EVar "hEqs"),
              "u",
              TEq (CDOPair (FVar "A1", FVar "B1"), CDOPair (FVar "u", FVar "B1")),
              ERefl (CDOPair (FVar "A1", FVar "B1"))
            )
          (* Step 2: rewrite B1 -> B2 in [A1, B1]_D = [A2, v]_D starting from step1 *)
        in
          ERewrite (
            ESnd (EVar "hEqs"),
            "v",
            TEq (CDOPair (FVar "A1", FVar "B1"), CDOPair (FVar "A2", FVar "v")),
            step1
          )
        end))

  (* Theorem: Dunaev Tagged Pair Injectivity for Arbitrary Classes:            *)
  (*   forall A B C D:Class. [A, B]_D = [C, D]_D -> (A = C /\ B = D)           *)
  (* Derived from the projection axioms plus Leibniz rewriting; this is the   *)
  (* property that Kuratowski pairs lose on proper classes.                   *)
  val proofDOPairInjectivity : Expr =
    ETLam ("A", ClassSort,
      ETLam ("B", ClassSort,
        ETLam ("C", ClassSort,
          ETLam ("D", ClassSort,
            ELam ("h",
              TEq (CDOPair (FVar "A", FVar "B"),
                   CDOPair (FVar "C", FVar "D")),
              let
                val pAB = CDOPair (FVar "A", FVar "B")
                val pCD = CDOPair (FVar "C", FVar "D")
                val projAB = EAxDOPairProj (FVar "A", FVar "B")
                val projCD = EAxDOPairProj (FVar "C", FVar "D")
                (* A = pr1([A,B]) = pr1([C,D]) = C *)
                val eqA =
                  ETrans (
                    ESym (EFst projAB),
                    ETrans (
                      ERewrite (EVar "h", "u",
                        TEq (CPr1 pAB, CPr1 (FVar "u")),
                        ERefl (CPr1 pAB)),
                      EFst projCD))
                (* B = pr2([A,B]) = pr2([C,D]) = D *)
                val eqB =
                  ETrans (
                    ESym (ESnd projAB),
                    ETrans (
                      ERewrite (EVar "h", "u",
                        TEq (CPr2 pAB, CPr2 (FVar "u")),
                        ERefl (CPr2 pAB)),
                      ESnd projCD))
              in
                EPair (eqA, eqB)
              end)))))

end;
