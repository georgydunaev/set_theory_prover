(**
  program/mktd1/library/type_conditionals.ML

  #8183: the conditionals over types are theorems of the core, derived from the class
  conditional (rule IfDef, D12) through the laws CondFromCompr.if_true / if_false. Each Boolean
  value has its own theorem (2026-12-10):

    thm_simple_conditional_true      forall A B.  IF T THEN A ELSE B FI = A
    thm_simple_conditional_false     forall A B.  IF F THEN A ELSE B FI = B
    thm_dependent_conditional_true   forall x y X Y.  x in X --> IF T THEN x ELSE y FI in IF T THEN X ELSE Y FI
    thm_dependent_conditional_false  forall x y X Y.  y in Y --> IF F THEN x ELSE y FI in IF F THEN X ELSE Y FI

  [WHY] In MKTD1 a type is a class and Bool is {T, F}, so the polymorphic conditional
  simple_if(T_e, b, t1, t2) is the class conditional with b in {T, F}: thm_simple_conditional_true/_false state its
  two computation rules for every pair of classes. The dependent conditional if_dep(b, t1, t2) has a
  result whose type depends on b: thm_dependent_conditional_true/_false state that for b = T and b = F the selected element lies
  in the selected type, IF b THEN X ELSE Y FI, which is T_e(b) for the family T_e(T) = X,
  T_e(F) = Y (MKTD3 proves the same rules as thm_85 / thm_86 in verified_theorems.ML). Until
  2026-12-05 both entries were unchecked postulates on the kernel allowlist
  (mktd1/kernel/06_definitions.ML), displayed by hand-written strings while their kernel formula
  was the formula of thm_simple_conditional for both; now each entry's formula is generated from the statement below
  and proved. Loaded after mktd1/library/eq_subst.ML (thm_dependent_conditional_* rewrite the two sides of a membership).
**)

structure TypeConditionals =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKitBase

  fun cif phi a b = EIf (phi, a, b)
  val thm_top = A13 (cx [])                       (* |- T *)
  val thm_not_bot = negI (hyp [Bot] Bot)          (* |- ~F *)
  (* |- IF T THEN a ELSE b FI = a   and   |- IF F THEN a ELSE b FI = b *)
  fun sel_true a b = use (CondFromCompr.if_true Top a b) thm_top
  fun sel_false a b = use (CondFromCompr.if_false Bot a b) thm_not_bot

  (* gl |- x in X  ==>  gl |- IF c THEN x ELSE y FI in IF c THEN X ELSE Y FI, given the two
     selection equations for c *)
  fun sel_member gl th_in eq_elem eq_type =
    let
      val hyps = [lift gl eq_elem, lift gl eq_type]
      val (e, _) = dest_eq (concl eq_elem)
      val (t, _) = dest_eq (concl eq_type)
      val (x, X) = dest_in (concl th_in)
    in
      bwd (EqSubst.eq_subst_fm hyps (In e t) (In x X)) th_in
    end
in
  (* [WHY] Operator 2026-12-10: each former statement (thm_simple_conditional,
     thm_dependent_conditional) was the conjunction of two independent facts, one per Boolean
     value, so each is now two theorems, adjacent in mktd1/library/order_sec3.txt. *)
  fun simple_true_formula () : Truth.Expression =
    Fora (TyVariable_id (vA, TClass)) (Fora (TyVariable_id (vB, TClass))
      (Eq (cif Top (EVar vA) (EVar vB)) (EVar vA)))

  fun simple_false_formula () : Truth.Expression =
    Fora (TyVariable_id (vA, TClass)) (Fora (TyVariable_id (vB, TClass))
      (Eq (cif Bot (EVar vA) (EVar vB)) (EVar vB)))

  fun dependent_formula branch : Truth.Expression =
    let
      val (x, y, X, Y) = (EVar vx, EVar vy, EVar vX, EVar vY)
      val body = if branch then Impl (In x X) (In (cif Top x y) (cif Top X Y))
                 else Impl (In y Y) (In (cif Bot x y) (cif Bot X Y))
    in
      Fora (TyVariable_id (vx, TClass)) (Fora (TyVariable_id (vy, TClass))
      (Fora (TyVariable_id (vX, TClass)) (Fora (TyVariable_id (vY, TClass)) body)))
    end
  fun dependent_true_formula () = dependent_formula true
  fun dependent_false_formula () = dependent_formula false

  val thm_simple_true : Thm =
    let val (a, b) = (EVar vA, EVar vB) in allI vA (allI vB (sel_true a b)) end
  val thm_simple_false : Thm =
    let val (a, b) = (EVar vA, EVar vB) in allI vA (allI vB (sel_false a b)) end

  val (thm_dependent_true : Thm, thm_dependent_false : Thm) =
    let
      val (x, y, X, Y) = (EVar vx, EVar vy, EVar vX, EVar vY)
      val g1 = [In x X]
      val g2 = [In y Y]
      val c1 = impI (sel_member g1 (hyp g1 (In x X)) (sel_true x y) (sel_true X Y))
      val c2 = impI (sel_member g2 (hyp g2 (In y Y)) (sel_false x y) (sel_false X Y))
      fun close c = allI vx (allI vy (allI vX (allI vY c)))
    in
      (close c1, close c2)
    end
  (* #8220: cited by name *)
  val thm_simple_true = Thm.name_theorem "thm_simple_conditional_true" thm_simple_true
  val thm_simple_false = Thm.name_theorem "thm_simple_conditional_false" thm_simple_false
  val thm_dependent_true = Thm.name_theorem "thm_dependent_conditional_true" thm_dependent_true
  val thm_dependent_false = Thm.name_theorem "thm_dependent_conditional_false" thm_dependent_false
end
end;
