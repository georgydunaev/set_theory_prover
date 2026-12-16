(**
  program/mktd1/library/regularity.ML: the textbook axiom of regularity, derived.

  thm_epsilon_induction_iff_regularity:
    (forall X. P(X) c= X --> V c= X)
      <->  (forall A. (Ex x. x in A) --> Ex x. x in A /\ forall y. y in x --> ~(y in A))
  thm_regularity:  the right side, from axm_regularity.

  A is any class, so this is regularity for classes.  The equivalence uses neither axm_regularity nor
  the union axiom: for A take X = {v | ~(v in A)}, and the other way round.
**)
local
  open GlobVar ThmWithPrf SeqKit
  val V = eSets
  fun choose thEx callback =
    let val v = DefGen.fresh_var ()
    in exE_as v thEx (fn h => callback (EVar v) (hyp (h :: gl_of thEx) h)) end
  fun power t = EInject (CHPower t)
  fun intoV m =
    bwd (elem def_universal_class_cert [] (#1 (dest_in (concl m)))) (andI (in_set m) (lift (gl_of m) (A13 (cx []))))
  val (X,A,x,y) = (EVar vX,EVar vA,EVar vx,EVar vy)
  val induction = Fa vX (Impl (Sub (power X) X) (Sub V X))
  fun least A x = And (In x A) (Fa vy (Impl (In y x) (Neg (In y A))))
  fun hasLeast A = Ex vx (least A x)
  fun inhabited A = Ex vx (In x A)
  val regularity = Fa vA (Impl (inhabited A) (hasLeast A))
  fun complement A = let val v = DefGen.fresh_var () in CKappa (ClassBound v (Neg (In (EVar v) A))) end
  fun into K m body = bwd (kappa_iff K (#1 (dest_in (concl m)))) (andI (in_set m) body)
  fun outof K m = andE2 (fwd (kappa_iff K (#1 (dest_in (concl m)))) m)

  val forward =
    let
      val K = complement A
      val none = Neg (hasLeast A)
      val g = [none,inhabited A,induction]
      val w = DefGen.fresh_var ()
      val gw = In (EVar w) (power K) :: g
      val inPower = hyp gw (In (EVar w) (power K))
      val below = andE2 (fwd (elem def_power_class_cert [K] (EVar w)) inPower)
      val gA = In (EVar w) A :: gw
      val gy = In y (EVar w) :: gA
      val outside = allI vy (impI (outof K (subE (lift gy below) (hyp gy (In y (EVar w))))))
      val minimal = exI (hasLeast A) (EVar w) (andI (hyp gA (In (EVar w) A)) outside)
      val closed = subI (power K) K w (into K inPower (negI (negE (hyp gA none) minimal)))
      val all = use (allE (hyp g induction) [K]) closed
      val absurd = choose (hyp g (inhabited A)) (fn _ => fn m =>
        negE (outof K (subE (lift (gl_of m) all) (intoV m))) m)
      val g0 = tl g
    in allI vA (impI (cases g0 (hasLeast A) (hyp (hasLeast A :: g0) (hasLeast A)) (botE absurd (hasLeast A)))) end

  val backward =
    let
      val closed = Sub (power X) X
      val g = [closed,regularity]
      val K = complement X
      val w = DefGen.fresh_var ()
      val gw = In (EVar w) V :: g
      val inV = hyp gw (In (EVar w) V)
      val gn = Neg (In (EVar w) X) :: gw
      val member = into K (lift gn inV) (hyp gn (Neg (In (EVar w) X)))
      val absurd = choose (use (allE (hyp gn regularity) [K]) (exI (inhabited K) (EVar w) member)) (fn m => fn info =>
        let
          val h = gl_of info
          val u = DefGen.fresh_var ()
          val gu = In (EVar u) m :: h
          val uIn = hyp gu (In (EVar u) m)
          val gnu = Neg (In (EVar u) X) :: gu
          val bad = negE (use (allE (lift gnu (andE2 info)) [EVar u]) (lift gnu uIn))
                         (into K (lift gnu uIn) (hyp gnu (Neg (In (EVar u) X))))
          val uX = cases gu (In (EVar u) X) (hyp (In (EVar u) X :: gu) (In (EVar u) X)) (botE bad (In (EVar u) X))
          val inPower = bwd (elem def_power_class_cert [X] m) (andI (in_set (andE1 info)) (subI m X u uX))
        in negE (outof K (andE1 info)) (subE (hyp h closed) inPower) end)
      val wX = cases gw (In (EVar w) X) (hyp (In (EVar w) X :: gw) (In (EVar w) X)) (botE absurd (In (EVar w) X))
    in allI vX (impI (subI V X w wX)) end
in
val thm_epsilon_induction_iff_regularity =
  DefGen.verify "thm_epsilon_induction_iff_regularity" (DefGen.iff_intro (impI forward) (impI backward))
val thm_regularity =
  DefGen.verify "thm_regularity" (fwd thm_epsilon_induction_iff_regularity Thm.EpsIndAx_closed)
end;
