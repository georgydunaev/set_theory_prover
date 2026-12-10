(* Recover sethood of both components from sethood of their tagged pair.
   A payload in pr(s)(L) occurs four membership levels below an element of L. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun un t = EInject (CHUnion t)
  fun proper t = EInject (HPProper t)
  fun unionMember outer inner = let
    val (container,collection) = dest_in (concl outer)
    val (item,_) = dest_in (concl inner)
    val rule = elem def_unary_union_cert [collection] item
    val ex = case concl rule of EInject (HP (TpIff (_,EInject (HP (TpAnd (_,e)))))) => e
                               | _ => err "union membership"
    in bwd rule (andI (in_set inner) (exI ex container (andI outer inner))) end
  fun selfSingleton t setT =
    bwd (elem def_singleton_cert [t] t) (andI setT (eqRefl (gl_of setT) t))
  fun singletonSet t setT = let
    val pairSet = andE1 (use (allE (EqSubst.freshen thm_unordered_set_pair) [t,t]) (andI setT setT))
    in rw (lift (gl_of setT) (allE (EqSubst.freshen thm_upair_diag_eq_singleton) [t]))
          (Set (sng t)) pairSet end

  val projectionSet = let
    val s = EVar vs and l = EVar vL and x = EVar vx
    val proj = EInject (CHSymClass "pr" [s,l])
    val h = Set l
    val member = In x proj
    val g = [member,h]
    val parts = fwd (elem def_tagged_projection_cert [s,l] x) (hyp g member)
    val xSet = andE1 parts
    val one = sng x and two = sng (sng x) and three = sng (sng (sng x))
    val oneSet = singletonSet x xSet
    val twoSet = singletonSet one oneSet
    val threeSet = singletonSet two twoSet
    val tripleIn = bwd (elem def_upair_cert [three,s] three)
       (andI threeSet (orI1 (Eq three s) (eqRefl g three)))
    val tagIn = rw (unf def_tagged_element_cert [x,s]) (In (up (three,s)) l) (andE2 parts)
    val inFirst = unionMember tagIn tripleIn
    val inSecond = unionMember inFirst (selfSingleton two twoSet)
    val inThird = unionMember inSecond (selfSingleton one oneSet)
    val inFourth = unionMember inThird (selfSingleton x xSet)
    val bound = un (un (un (un l)))
    val subset = subI proj bound vx inFourth
    fun unionSet setT =
      let val t = valOf (setPart (concl setT))
      in use (allE (EqSubst.freshen thm_union_set_from_tarski) [t]) setT end
    val boundSet = unionSet (unionSet (unionSet (unionSet (hyp [h] h))))
    val hered = allE (Thm.HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [proj,bound]
  in allI vs (allI vL (impI (use hered (andI subset boundSet)))) end

  val pairSetIff = let
    val a = EVar vA and b = EVar vB
    val pair = pr (a,b)
    val h = Set pair
    fun component tag coord rule result = let
      val tagged = use (allE (EqSubst.freshen projectionSet) [set_numeral tag,pair]) (hyp [h] h)
      val coordinateSet = rw (eqSym (unf coord [pair])) (Set (if tag = 1 then CPr1 pair else CPr2 pair)) tagged
    in rw (allE (EqSubst.freshen rule) [a,b]) (Set result) coordinateSet end
    val both = andI (component 1 def_pr1_cert thm_dunaev_first_projection a)
                    (component 2 def_pr2_cert thm_dunaev_second_projection b)
    val intro = allE (EqSubst.freshen thm_dunaev_pair_set) [a,b]
  in allI vA (allI vB (DefGen.iff_intro (impI both) intro)) end

  val properValue = let
    val f = EVar vF and a = EVar va
    val h = proper a
    val rule = unf def_value_at_arg_cert [f,a]
    val (condition,yes,no) = case #2 (dest_eq (concl rule)) of EIf args => args | _ => err "value"
    val i = DefGen.fresh_var ()
    val notSet = fwd (allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [a]) (hyp [h] h)
    val absurd = exE_as i (hyp [condition,h] condition) (fn member => let
      val g = [member,condition,h]
      val setPair = in_set (hyp g member)
      val setA = andE1 (fwd (allE (EqSubst.freshen pairSetIff) [a,EVar i]) setPair)
    in negE (lift g notSet) setA end)
    val value = eqTrans (lift [h] rule) (use (CondFromCompr.if_false condition yes no) (negI absurd))
  in allI vF (allI va (impI value)) end
in
  val thm_tagged_projection_set = DefGen.verify "thm_tagged_projection_set" projectionSet
  val thm_dunaev_pair_set_iff = DefGen.verify "thm_dunaev_pair_set_iff" pairSetIff
  val thm_value_at_proper_class = DefGen.verify "thm_value_at_proper_class" properValue
  val thm_von_neumann_stage_at_on = DefGen.verify "thm_von_neumann_stage_at_on"
    (use (allE (EqSubst.freshen properValue) [eVStageGraph,on])
         thm_burali_forti_on_proper)
end;
