(* Stage and rank bounds from indexed unions inside a class.  The two bounds need only a
   transitive class closed under power classes and indexed unions, not a class-universe:
   types/grothendieck_universe.ML derives tightness from them. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun pow t = EInject (CHPower t)
  fun inter a b = EInject (CHBinInter (a,b))
  fun app f t = EInject (CHValOf (f,t))
  fun img f d = EInject (CHImage (f,d))
  fun dom f = EInject (CHDom f)
  fun union t = EInject (CHUnion t)
  fun closure u = EInject (HP (TpSymbol ("IndexedUnionClosed",false,[lo u])))
  fun stageLaws f = EInject (HP (TpSymbol ("VStageLaws",false,[lo f])))
  fun rankLaws r f = EInject (HP (TpSymbol ("SetRankLaws",false,[lo r,lo f])))
  fun iffBody th = case concl th of EInject (HP (TpIff (_,q))) => q | _ => err "equivalence"
  fun parts fm = case fm of EInject (HP (TpAnd pair)) => pair | _ => err "conjunction"
  fun choose th k = let val i = DefGen.fresh_var ()
    in exE_as i th (fn h => k (EVar i) (hyp (h :: gl_of th) h)) end
  fun closedClass u = And (EInject (HPTrans u)) (And (EInject (HPPowerful u)) (closure u))
  fun powerIn u powerful member =
    use (allE (fwd (unf def_powerful_class_cert [u]) (lift (gl_of member) powerful))
              [#1 (dest_in (concl member))]) member

  (* A law of the form value = union {z | exists y in d. z = term(y)}.
     Build the graph on d itself, where the induction hypothesis supplies
     set values. This needs no assumption about values outside d. *)
  fun indexedValues u closed dIn law term valueIn =
    let
      val g = gl_of dIn
      val (d,_) = dest_in (concl dIn)
      val (value,unionFamily) = dest_eq (concl law)
      val family = case unionFamily of EInject h => valOf (destCHUnion h) | _ => err "union"
      val {graph,cf,value=evaluate,inDomain,...} = classFunctionGraph g d term (in_set o valueIn)
      val image = img graph d
      val i = DefGen.fresh_var ()
      val y = EVar i
      val yd = In y d
      val domain = subI d (dom graph) i (inDomain (hyp (yd :: g) yd))
      val inImage = In y image
      val imageParts = fwd (elem def_relational_image_cert [graph,d] y) (hyp (inImage :: g) inImage)
      val imageSet = andE1 imageParts
      val imageReps = andE2 imageParts
      fun between info = eqTrans (eqSym (evaluate (andE1 info))) (andE2 info)
      val bounded = subI image u i (choose imageReps (fn _ => fn info =>
        rw (between info) (In y u) (valueIn (andE1 info))))
      val imageUnion = use (allE (fwd (unf def_indexed_union_closed_cert [u]) (lift g closed)) [d,graph])
        (andI dIn (andI cf (andI domain bounded)))
      val memberRule = kappa_iff family y
      val imageRule = elem def_relational_image_cert [graph,d] y
      val imageToFamily = choose imageReps (fn z => fn info =>
        exI (#2 (parts (iffBody memberRule))) z (andI (andE1 info) (eqSym (between info))))
      val forward = subI image family i (bwd memberRule (andI imageSet imageToFamily))
      val yf = In y family
      val familyParts = fwd memberRule (hyp (yf :: g) yf)
      val familyToImage = choose (andE2 familyParts) (fn z => fn info =>
        exI (#2 (parts (iffBody imageRule))) z
          (andI (andE1 info) (eqTrans (evaluate (andE1 info)) (eqSym (andE2 info)))))
      val reverse = subI family image i (bwd imageRule (andI (andE1 familyParts) familyToImage))
      val familyUnion = rw (eqI forward reverse) (In unionFamily u) imageUnion
    in rw (eqSym law) (In value u) familyUnion end

  (* Prove pointwise bounds on a transitive class by applying membership
     induction to the class of indices whose values belong to u. *)
  fun boundByInduction u f k trans step =
    let
      val base = gl_of trans
      val xi = DefGen.fresh_var ()
      val x = EVar xi
      val pred = CKappa (ClassBound xi (In (app f x) u))
      val carrier = inter k (pow pred)
      val xc = In x carrier
      val g = xc :: base
      val members = andE2 (fwd (elem def_bininter_cert [k,pow pred] x) (hyp g xc))
      val xk = andE1 members
      val contained = andE2 (fwd (elem def_power_class_cert [pred] x) (andE2 members))
      fun smaller member =
        let val (t,_) = dest_in (concl member)
        in andE2 (fwd (kappa_iff pred t) (subE (lift (gl_of member) contained) member)) end
      val stepBound = step x xk smaller
      val closed = subI carrier pred xi (bwd (kappa_iff pred x) (andI (in_set xk) stepBound))
      val all = use (allE (EqSubst.freshen thm_3_71_transitive_class_induction) [k,pred])
                    (andI trans closed)
      val mapDef = unf def_maps_into_cert [f,k,u]
      val (v,body) = dest_fora (iffBody mapDef)
      val h = #1 (dest_impl body)
      val member = subE (lift (h :: base) all) (hyp (h :: base) h)
    in bwd mapDef (allI v (impI (andE2 (fwd (kappa_iff pred (EVar v)) member)))) end

  val stageBound = let
    val f = EVar vF and u = EVar vU
    val k = inter u on
    val h = And (stageLaws f) (closedClass u)
    val g = [h]
    val args = hyp g h
    val laws = fwd (unf def_v_stage_laws_cert [f]) (andE1 args)
    val powerful = andE1 (andE2 (andE2 args))
    val closed = andE2 (andE2 (andE2 args))
    val ordinal = use (allE thm_step0_transitive_inter_on_is_ordinal [u]) (andE1 (andE2 args))
    val trans = andE1 (fwd (unf def_ordinal_class_cert [k]) ordinal)
    (* V(x) = U {P(V(b)) | b in x}: each P(V(b)) is in u, and u is closed under indexed unions *)
    fun step x member smaller = let
      val both = andE2 (fwd (elem def_bininter_cert [u,on] x) member)
      val ord = use (allE (EqSubst.freshen thm_in_on_to_ordinal) [x]) (andE2 both)
      val law = use (allE (lift (gl_of member) laws) [x]) ord
    in indexedValues u closed (andE1 both) law (pow o app f) (fn bIn => powerIn u powerful (smaller bIn)) end
  in allI vF (allI vU (impI (boundByInduction u f k trans step))) end

  val rankBound = let
    val r = EVar vR and f = EVar vF and u = EVar vU
    val h = And (rankLaws r f) (closedClass u)
    val args = hyp [h] h
    val laws = fwd (unf def_rank_laws_cert [r,f]) (andE1 args)
    val trans = andE1 (andE2 args)
    val powerful = andE1 (andE2 (andE2 args))
    val closed = andE2 (andE2 (andE2 args))
    val transLaw = fwd (unf def_transitive_class_cert [u]) trans
    fun step x member smaller = let
      val rankLaw = use (allE (andE1 (andE2 laws)) [x]) (in_set member)
      fun next yIn = let
        val (y,_) = dest_in (concl yIn)
        val ry = app r y
        val ord = use (allE (andE1 laws) [y]) (in_set yIn)
        val tr = andE1 (fwd (unf def_ordinal_class_cert [ry]) ord)
        val bound = use (allE (EqSubst.freshen thm_transitive_successor_sub_power) [ry]) tr
        (* ry + 1 c= P(ry), so ry + 1 is in P(P(ry)), a member of u *)
        val powerRank = powerIn u powerful (smaller yIn)
        val succSet = use (allE (HeredityAx (LVariable_id vA) (LVariable_id vB)) [succ ry,pow ry])
                          (andI bound (in_set powerRank))
        val inPower = bwd (elem def_power_class_cert [pow ry] (succ ry)) (andI succSet bound)
        val powerPower = powerIn u powerful powerRank
      in subE (use (allE (lift (gl_of yIn) transLaw) [pow (pow ry)]) powerPower) inPower end
    in indexedValues u closed member rankLaw (succ o app r) next end
  in allI vR (allI vF (allI vU (impI (boundByInduction u r u trans step)))) end

  val indexedCharacterization = let
    val f = EVar vF and r = EVar vR and u = EVar vU
    val conditions = And (EInject (HPClassUniverse u)) (closure u)
    val h = And (stageLaws f) (And (rankLaws r f) conditions)
    val args = hyp [h] h
    val stage = andE1 args
    val rank = andE1 (andE2 args)
    val cls = andE2 (andE2 args)
    val un = andE1 cls
    val weak = andI (universe_elim_transitive u un) (andI (universe_elim_powerful u un) (andE2 cls))
    val stages = use (allE stageBound [f,u]) (andI stage weak)
    val ranks = use (allE rankBound [r,f,u]) (andI rank weak)
    val direct = EqSubst.fold_with fold_maps_into thm_universe_eq_v_inter_on
    val result = use (allE (EqSubst.freshen direct) [f,r,u])
                     (andI stage (andI rank (andI (andE1 cls) (andI stages ranks))))
  in allI vF (allI vR (allI vU (impI result))) end

  val universalClosure = let
    val rule = unf def_indexed_union_closed_cert [eSets]
    val (di,body) = dest_fora (iffBody rule)
    val (fi,imp) = dest_fora body
    val d = EVar di and f = EVar fi
    val h = #1 (dest_impl imp)
    val imageSet = use (allE (EqSubst.freshen thm_set_image) [f,d]) (in_set (andE1 (hyp [h] h)))
    val unionSet = use (allE (EqSubst.freshen thm_union_set_from_tarski) [img f d]) imageSet
    val inV = use (allE (v_universe_lemma_set_to_in_v ()) [union (img f d)]) unionSet
  in bwd rule (allI di (allI fi (impI inV))) end

in
  val lem_universal_class_indexed_union_closed = DefGen.verify "lem_universal_class_indexed_union_closed" universalClosure
  val lem_indexed_union_closed_universe_eq_stage = DefGen.verify "lem_indexed_union_closed_universe_eq_stage" indexedCharacterization
  val lem_closed_class_contains_stages = DefGen.verify "lem_closed_class_contains_stages" stageBound
  val lem_closed_class_contains_ranks = DefGen.verify "lem_closed_class_contains_ranks" rankBound
end;
