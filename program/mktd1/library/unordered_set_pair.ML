(* Sethood and the membership law for the unordered pair of two sets. *)
local
  open GlobVar ThmWithPrf SeqKit
  val a = EVar va
  val b = EVar vb
  val z = EVar vz
  val sets = And (Set a) (Set b)
  val member = In z (up (a, b))
  val alternatives = Or (Eq z a) (Eq z b)
  val premise = hyp [sets] sets
  val pairSet = use (allE (EqSubst.freshen (PairSetAx (vA)
                                                         (vB))) [a,b]) premise
  val definition = elem def_upair_cert [a,b] z
  val forward = impI (andE2 (fwd definition (hyp [member, sets] member)))

  (* Membership also requires z to be a set. Transport the appropriate
     component's sethood along the equality supplied in each branch. *)
  fun transport component componentSet =
    let val g = [Eq z component, alternatives, sets]
    in rw (eqSym (hyp g (Eq z component))) (Set z) (lift g componentSet) end
  val either = hyp [alternatives, sets] alternatives
  val zSet = orE either (transport a (andE1 premise)) (transport b (andE2 premise))
  val backward = impI (bwd definition (andI zSet either))
in
  val thm_unordered_set_pair = DefGen.verify "thm_unordered_set_pair"
    (allI va (allI vb (impI (andI pairSet (allI vz (DefGen.iff_intro forward backward))))))
end;

(* The singleton of a set is a set: {a} is the unordered pair {a, a}. *)
local
  open GlobVar ThmWithPrf SeqKit
  val a = EVar va
  val h = Set a
  val setA = hyp [h] h
  val pairSet = andE1 (use (allE (EqSubst.freshen thm_unordered_set_pair) [a,a]) (andI setA setA))
in
  val thm_singleton_is_set = DefGen.verify "thm_singleton_is_set"
    (allI va (impI (rw (lift [h] (allE (EqSubst.freshen thm_upair_diag_eq_singleton) [a])) (Set (sng a)) pairSet)))
end;
