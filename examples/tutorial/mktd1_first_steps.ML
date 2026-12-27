(* examples/tutorial/mktd1_first_steps.ML
   Examples of the MKTD1A tutorial (docs/explain/tutorials/mktd1_tutorial.tex).
   Check:  bash tools/mktd1_check.sh examples/tutorial/mktd1_first_steps.ML *)
local
  open GlobVar ThmWithPrf SeqKit
  val z = EVar vz and A = EVar vA and B = EVar vB
in

(* 1. |- forall z A B. (z in A /\ z in B) -> (z in B /\ z in A) *)
val t_and_swap =
  let
    val h = And (In z A) (In z B)          (* the hypothesis *)
    val g = [h]                            (* context: the list of hypotheses *)
    val th = hyp g h                       (* h |- h *)
  in
    DefGen.verify "t_and_swap"
      (allI vz (allI vA (allI vB (impI (andI (andE2 th) (andE1 th))))))
  end

(* 2. Comprehension: |- forall z A B. z in {x | x in A /\ x in B} -> z in A *)
val t_inter_left =
  let
    val I = CKappa (ClassBound vx (And (In (EVar vx) A) (In (EVar vx) B)))
    val h = In z I
    val th = hyp [h] h
    val unfolded = fwd (kappa_iff I z) th  (* isSet(z) /\ (z in A /\ z in B) *)
  in
    DefGen.verify "t_inter_left"
      (allI vz (allI vA (allI vB (impI (andE1 (andE2 unfolded))))))
  end

(* 3. Russell: |- ~ isSet({x | ~ x in x}) *)
val t_russell =
  let
    val R = CKappa (ClassBound vx (Neg (In (EVar vx) (EVar vx))))
    val g = [Set R]
    val a = In R R
    val inCase =                           (* R in R  |-  Bot *)
      let val th = hyp (a :: g) a
      in negE (andE2 (fwd (kappa_iff R R) th)) th end
    val outCase =                          (* ~ R in R  |-  Bot *)
      let val g2 = Neg a :: g
          val th = hyp g2 (Neg a)
      in negE th (bwd (kappa_iff R R) (andI (hyp g2 (Set R)) th)) end
  in
    DefGen.verify "t_russell" (negI (cases g a inCase outCase))
  end

end;
