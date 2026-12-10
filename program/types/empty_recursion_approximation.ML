(* The empty graph is a recursion approximation on zero for every generator. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun rhs th = case concl th of EInject (HP (TpIff (_,r))) => r | _ => err "equivalence"
  fun arbitrary thMember target =
    let val (t,_) = dest_in (concl thMember)
    in botE (negE (lift (gl_of thMember) (allE thm_not_in_emptyset [t])) thMember) target end
  val d = EInject (CHDom emp)
  fun fromDomain member target =
    let val (t,_) = dest_in (concl member)
        val ex = andE2 (fwd (elem def_big_domain_cert [emp] t) member)
        val w = DefGen.fresh_var ()
    in exE_as w ex (fn h => arbitrary (hyp (h :: gl_of member) h) target) end
  fun vacuous cert eliminate =
    let val rule = unf cert [emp]
        val (v,body) = dest_fora (rhs rule)
        val (premise,result) = dest_impl body
    in bwd rule (allI v (impI (eliminate (hyp [premise] premise) result))) end
  val family = bwd (unf def_family_cert [emp])
    (andI (vacuous def_has_concentrated_cert fromDomain)
       (andI (vacuous def_flat_cert fromDomain) (vacuous def_pure_graph_cert arbitrary)))
  val cf = bwd (unf def_class_function_cert [emp])
               (andI family (vacuous def_set_valued_cert fromDomain))
  val emptyInOmega = andE1 (fwd (unf def_inductive_class_cert [om]) thm_3_59_omega_inductive)
  val emptySet = in_set emptyInOmega
  val func = bwd (unf def_function_cert [emp]) (andI cf emptySet)
  val x = EVar vx
  val h = In x d
  val domainEmpty = eqI (subI d emp vx (fromDomain (hyp [h] h) (In x emp)))
                        (allE thm_emptyset_subclass_all [d])
  val emptyOn = use (allE thm_set_ord_to_in_on [emp]) (andI emptySet thm_emptyset_is_ordinal)
  val domOn = rw (eqSym domainEmpty) (In d on) emptyOn
  val G = EVar vG
  val rule = unf def_transfinite_approx_cert [G,emp]
  fun second fm = case fm of EInject (HP (TpAnd (_,p))) => p | _ => err "conjunction"
  val law = second (second (rhs rule))
  val (v1,r1) = dest_fora law
  val (v2,r2) = dest_fora r1
  val (premise,result) = dest_impl r2
  val vacuousStep = allI v1 (allI v2 (impI
    (fromDomain (andE1 (hyp [premise] premise)) result)))
in
  val thm_empty_recursion_approximation = DefGen.verify "thm_empty_recursion_approximation"
    (allI vG (bwd (unf def_approximation_on_cert [G, emp, emp])
               (andI (bwd rule (andI func (andI domOn vacuousStep))) domainEmpty)))
end;
