(* Ordinal boundary cases and the class-universe closure conditions. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun pre u = EInject (HP (TpSymbol ("ClassPreuniverse", false, [lo u])))
  fun preBody u =
    And (And (And (EInject (HPTrans u)) (EInject (HPHereditary u)))
             (And (EInject (HPPowerful u)) (EInject (HPTight u))))
        (EInject (HPPairful u))
in
  val def_class_preuniverse_cert = KernelDefinitions.new_pred_definition {
    name = "def_class_preuniverse", params = [LVariable_id vU], extra_bound = [],
    lhs = fn [u] => pre u | _ => err "ClassPreuniverse arity",
    rhs = fn [u] => (fn [] => preBody u | _ => err "ClassPreuniverse binders")
           | _ => err "ClassPreuniverse argument"
  }
  val thm_class_universe_iff_preuniverse = let
    val u = EVar vU
    val universe = EInject (HPClassUniverse u)
    val smaller = And (In om u) (pre u)
    val un = unf def_class_universe_cert [u]
    val pr = unf def_class_preuniverse_cert [u]
    val parts = fwd un (hyp [universe] universe)
    val l = andE1 parts
    val forward = andI (andE1 l) (bwd pr (andI (andE2 l) (andE2 parts)))
    val both = hyp [smaller] smaller
    val closure = fwd pr (andE2 both)
    val reverse = bwd un (andI (andI (andE1 both) (andE1 closure)) (andE2 closure))
  in DefGen.verify "thm_class_universe_iff_preuniverse"
       (allI vU (DefGen.iff_intro (impI forward) (impI reverse))) end

  val thm_empty_limit_ordinal = let
    val x = EVar vB
    val h = In x emp
    val closed = allI vB (impI (botE (negE (lift [h] (allE thm_not_in_emptyset [x])) (hyp [h] h))
                                          (In (succ x) emp)))
  in DefGen.verify "thm_empty_limit_ordinal"
       (bwd (unf def_limit_ord_cert [emp]) (andI thm_emptyset_is_ordinal closed)) end

  (* Pair closure at 1 would put {1,1} in omega. Transitivity of that
     ordinal would then put 0 in {1,1}, contradicting 0 in 1. *)
  val thm_omega_not_class_preuniverse = let
    val h = pre om
    val g = [h]
    val pairful = andE2 (fwd (unf def_class_preuniverse_cert [om]) (hyp g h))
    val pairLaw = fwd (unf def_pairful_class_cert [om]) pairful
    val ind = fwd (unf def_inductive_class_cert [om]) thm_3_59_omega_inductive
    val zeroIn = andE1 ind
    val one = succ emp
    val oneIn = use (allE (andE2 ind) [emp]) zeroIn
    val pair = up (one,one)
    val pairIn = use (allE pairLaw [one,one]) (lift g (andI oneIn oneIn))
    val ordinal = use (allE (EqSubst.freshen thm_elem_of_ordinal_is_ordinal) [om,pair])
                      (andI (lift g thm_3_62_omega_ordinal) pairIn)
    val trans = andE1 (fwd (unf def_ordinal_class_cert [pair]) ordinal)
    val onePair = bwd (elem def_upair_cert [one,one] one)
                       (andI (in_set oneIn) (orI1 (Eq one one) (eqRefl [] one)))
    val sub = use (allE (fwd (unf def_transitive_class_cert [pair]) trans) [one]) (lift g onePair)
    val zSing = bwd (elem def_singleton_cert [emp] emp) (andI (in_set zeroIn) (eqRefl [] emp))
    val zOne = bwd (elem def_binunion_cert [emp,sng emp] emp)
                   (andI (in_set zeroIn) (orI2 (In emp emp) zSing))
    val zPair = use (allE (fwd (sub_iff one pair vx) sub) [emp]) (lift g zOne)
    val disj = andE2 (fwd (elem def_upair_cert [one,one] emp) zPair)
    val same = Eq emp one
    val gg = same :: g
    val impossible = rw (eqSym (hyp gg same)) (In emp emp) (lift gg zOne)
    val branch = negE (lift gg (allE thm_not_in_emptyset [emp])) impossible
  in DefGen.verify "thm_omega_not_class_preuniverse" (negI (orE disj branch branch)) end

  val identityClass = EInject (HC (CpSymbol ("IdentityClassFunction", false, [])))
  val def_identity_class_function_cert = KernelDefinitions.new_class_definition {
    name = "def_identity_class_function", params = [], extra_bound = [LVariable_id vp,LVariable_id vx],
    lhs = fn [] => identityClass | _ => err "identity arity",
    rhs = fn [] => (fn [LVariable_id p,LVariable_id x] =>
      CKappa (ClassBound p (Ex x (And (In (EVar x) eSets) (Eq (EVar p) (pr (EVar x,EVar x))))))
      | _ => err "identity binders") | _ => err "identity argument"
  }
  val thm_identity_class_function = let
    val {graph,cf,value,inDomain,fromDomain,...} = classFunctionGraph [] eSets (fn x => x) in_set
    val (pv,kv) = case graph of
      EInject (HC (CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (p,_),body))))) => (p,#1 (dest_ex body))
      | _ => err "identity graph comprehension"
    val rename = eqSym (Thm.KernelDef def_identity_class_function_cert [LVariable_id pv,LVariable_id kv])
    val x = EVar va
    fun dom f = EInject (CHDom f)
    val from = subI (dom graph) eSets va (fromDomain (Ident Fau (In x (dom graph))))
    val into = subI eSets (dom graph) va (inDomain (Ident Fau (In x eSets)))
    val at = allI va (impI (value (Ident Fau (In x eSets))))
    val facts = andI cf (andI (eqI from into) at)
    val target = And (EInject (HPClassFunc identityClass))
      (And (Eq (dom identityClass) eSets) (Fa va (Impl (In x eSets) (Eq (EInject (CHValOf (identityClass,x))) x))))
  in DefGen.verify "thm_identity_class_function" (rw rename target facts) end

  val thm_universe_union_closed_from_indexed_union = let
    val u = EVar vU
    val lemma = allE thm_step1a_union_closed_from_indexed_union [u,identityClass]
    val (h,_) = dest_impl (concl lemma)
    val conditions = case h of EInject (HP (TpAnd (p,_))) => p | _ => err "indexed union hypotheses"
    val facts = thm_identity_class_function
    val witness = andI (andE1 facts) (andI (eq_sub2 (andE1 (andE2 facts))) (andE2 (andE2 facts)))
  in DefGen.verify "thm_universe_union_closed_from_indexed_union"
      (allI vU (impI (use lemma (andI (hyp [conditions] conditions) (lift [conditions] witness))))) end
end;
