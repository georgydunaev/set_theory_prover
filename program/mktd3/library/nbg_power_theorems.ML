(**
  Members of a power class and of a singleton, as proof expressions.
  Membership in P(A) and {x} unfolds to its defining formula (ProofExpressionTactics.elimMember).
**)

structure NBGPowerTheorems =
struct

  open ProofExpressions
  open ProofExpressionTactics

  local
    val a = FVar "A" and u = FVar "u" and x = FVar "x"
    val pow = CPower a
  in

  (* A c= A *)
  val proofSubRefl : Expr = ETLam ("A", ClassSort, introSub ("z", "hz") (a, a) (EVar "hz"))

  (* u in {x} -> u = x *)
  val proofSingletonElimEq : Expr =
    introAllVars [("x", ClassSort), ("u", ClassSort)]
      (ELam ("h", TIn (u, CSingleton x), ESnd (elimMember (u, CSingleton x) (EVar "h"))))

  (* isSet(A) -> A in P(A) *)
  val proofSelfInPower : Expr =
    ETLam ("A", ClassSort, ELam ("hSet", TSet a,
      introMember (a, pow) (EPair (EVar "hSet", ETApp (proofSubRefl, a)))))

  (* u in P(A) -> u c= A *)
  val proofPowerElimSub : Expr =
    introAllVars [("A", ClassSort), ("u", ClassSort)]
      (ELam ("h", TIn (u, pow), ESnd (elimMember (u, pow) (EVar "h"))))

  (* (isSet(u) /\ u c= A) -> u in P(A) *)
  val proofPowerIntroSub : Expr =
    introAllVars [("A", ClassSort), ("u", ClassSort)]
      (ELam ("h", TProd (TSet u, TSub (u, a)), introMember (u, pow) (EVar "h")))

  (* isSet(0) -> 0 in P(A) *)
  val proofEmptyInPower : Expr =
    ETLam ("A", ClassSort, ELam ("hSet", TSet CEmpty,
      introMember (CEmpty, pow) (EPair (EVar "hSet",
        introSub ("z", "hz") (CEmpty, a)
          (EAbort (EApp (ETApp (proofEmptyClassNoElements, FVar "z"), EVar "hz"), TIn (FVar "z", a)))))))

  end
end;
