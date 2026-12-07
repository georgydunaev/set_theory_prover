(* Glue the local values. At x choose an approximation on succ(x); coherence
   makes its value independent of the chosen graph. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun conjunct (EInject (HP (TpAnd ab))) = ab | conjunct _ = err "conjunction"
  fun iff (EInject (HP (TpIff ab))) = ab | iff _ = err "equivalence"
  fun dom f = EInject (CHDom f)
  fun value f x = EInject (CHValOf (f,x))
  val G = EVar vG and L = EVar vA and h = EVar vh
  val i = DefGen.fresh_var () and j = DefGen.fresh_var ()
  val x = EVar i and f = EVar j
  fun approx t = fmTransfiniteApprox (G,t)
  fun atStage b t = And (approx t) (Eq (dom t) b)
  val earlier = Fa i (Impl (In x L) (Ex j (atStage x f)))
  val limitRule = unf def_limit_ord_cert [L]
  val limit = #1 (iff (concl limitRule))
  val base = [earlier,limit,In L on]
  val limitFacts = fwd limitRule (hyp base limit)
  fun trans b ordinal = fwd (unf def_transitive_class_cert [b])
    (andE1 (fwd (unf def_ordinal_class_cert [b]) ordinal))
  val transL = trans L (andE1 limitFacts)
  fun facts t proof = fwd (unf def_transfinite_approx_cert [G,t]) proof
  fun func t proof = fwd (unf def_function_cert [t]) (andE1 (facts t proof))
  fun pred b = ClassBound j (atStage (succ b) f)
  fun chosen b = CEps (pred b)
  fun step b = value (chosen b) b
  fun localAt member =
    let val (b,_) = dest_in (concl member)
        val gl = gl_of member
        val successor = use (allE (andE2 (andE2 limitFacts)) [b]) member
        val available = use (allE (hyp base earlier) [succ b]) successor
        val choice = Thm.EpsChoiceAx (pred b)
        val ex = #1 (dest_impl (concl choice))
        val w = DefGen.fresh_var ()
        val exists = exE_as w available (fn a =>
          let val hw = hyp (a :: gl) a
          in exI ex (EVar w) (andI (andE2 (func (EVar w) (andE1 hw))) hw) end)
        val selected = andE2 (fwd (kappa_iff (CKappa (pred b)) (chosen b)) (use choice exists))
        val singleton = bwd (elem def_singleton_cert [b] b) (andI (in_set member) (eqRefl gl b))
        val inside = bwd (elem def_binunion_cert [b,sng b] b)
          (andI (in_set member) (orI2 (In b b) singleton))
    in (andE1 selected,rw (eqSym (andE2 selected)) (In b (dom (chosen b))) inside) end
  fun setStep m =
    let val (b,_) = dest_in (concl m)
        val (ap,inside) = localAt m
        val t = chosen b
        val sets = andE2 (fwd (unf def_class_function_cert [t]) (andE1 (func t ap)))
    in use (allE (fwd (unf def_set_valued_cert [t]) sets) [b]) inside end
  val vals = Fa i (Impl (In x L) (Eq (value h x) (step x)))
  val contract = And (EInject (HPFunc h)) (And (Eq (dom h) L) vals)
  val ctx = contract :: base
  val info = hyp ctx contract
  val hDom = andE1 (andE2 info)
  val hCF = andE1 (fwd (unf def_function_cert [h]) (andE1 info))
  fun evalH m = use (allE (andE2 (andE2 info)) [#1 (dest_in (concl m))]) m
  val coherence = EqSubst.freshen thm_approx_coherence_on_overlap
  fun restriction t ap b subL subD =
    let val gl = gl_of subL
        val td = dom t
        val agreement = use (use (allE (EqSubst.freshen thm_class_function_agreement)
                                   [h,t]) hCF) (andE1 (func t ap))
        val pv = DefGen.fresh_var ()
        val p = EVar pv and k = CPr1 (EVar pv)
        fun direction a c elim =
          let val ra = eRestrict (a,b) and rc = eRestrict (c,b)
              val m = hyp (In p ra :: gl) (In p ra)
              val parts = andE2 (fwd (elem def_domain_restriction_cert [a,b] p) m)
              val kb = andE2 parts
              val kL = subE (lift (gl_of m) subL) kb
              val kd = subE (lift (gl_of m) subD) kb
              val (ak,kk) = localAt kL
              val both = bwd (elem def_bininter_cert [dom (chosen k),td] k)
                             (andI (in_set kb) (andI kk kd))
              val agrees = use (use (use (allE coherence [G,chosen k,t,k]) ak) (lift (gl_of m) ap)) both
              val eq = eqTrans (evalH kL) (andE2 (andE2 agrees))
              val pc = elim (use (allE agreement [p]) eq) (andE1 parts)
          in subI ra rc pv (bwd (elem def_domain_restriction_cert [c,b] p)
               (andI (in_set m) (andI pc kb))) end
    in eqI (direction h t fwd) (direction t h bwd) end
  val rule = unf def_transfinite_approx_cert [G,h]
  val law = #2 (conjunct (#2 (conjunct (#2 (iff (concl rule))))))
  val (bv,zquant) = dest_fora law
  val (zv,body) = dest_fora zquant
  val b = EVar bv and z = EVar zv
  val premise = #1 (dest_impl body)
  val hh = hyp (premise :: ctx) premise
  val bL = rw hDom (In b L) (andE1 hh)
  val (ap,bd) = localAt bL
  val t = chosen b
  val rt = eRestrict (t,b)
  val localLaw = use (allE (andE2 (andE2 (facts t ap))) [b,rt]) (andI bd (eqRefl (gl_of hh) rt))
  val ordD = use (allE thm_in_on_to_ordinal [dom t]) (andE1 (andE2 (facts t ap)))
  val zrt = eqTrans (andE2 hh) (restriction t ap b (use (allE transL [b]) bL)
                    (use (allE (trans (dom t) ordD) [b]) bd))
  val equation = rw (eqSym zrt) (Eq (value h b) (value G z)) (eqTrans (evalH bL) localLaw)
  val result = bwd rule (andI (andE1 info) (andI
    (rw (eqSym hDom) (In (dom h) on) (hyp ctx (In L on))) (allI bv (allI zv (impI equation)))))
  (* Recover every entire earlier graph, including the empty one. *)
  val stage = atStage x f
  val gl = stage :: In x L :: ctx
  val apF = andE1 (hyp gl stage)
  val df = andE2 (hyp gl stage)
  val subL = use (allE transL [x]) (hyp gl (In x L))
  val onDomain = restriction f apF x subL (eq_sub1 (eqSym df))
  val pv = DefGen.fresh_var ()
  val p = EVar pv
  val member = hyp (In p f :: gl) (In p f)
  val k = CPr1 p
  val cf = andE1 (func f apF)
  val pairEq = use (allE (use (allE classFunctionMemberPair [f]) cf) [p]) member
  val pair = rw pairEq (In (pr (k,value f k)) f) member
  val pure = andE2 (andE2 (fwd (unf def_family_cert [f])
                 (andE1 (fwd (unf def_class_function_cert [f]) cf))))
  val kd = TypeFormerModels.pure_comps pure pair (fn g => fn small => fn _ =>
    let val dr = elem def_big_domain_cert [f] k
        val ex = #2 (conjunct (#2 (iff (concl dr))))
    in bwd dr (andI small (exI ex (value f k) (lift g pair))) end)
  val full = eqI (lift gl (allE thm_restrict_subclass [f,x]))
    (subI f (eRestrict (f,x)) pv (bwd (elem def_domain_restriction_cert [f,x] p)
       (andI (in_set member) (andI member (rw df (In k x) kd)))))
  val extends = allI i (impI (allI j (impI (eqTrans onDomain full))))
  val witness = Ex vh (And (atStage L h) (concl extends))
  val abstract = allI vh (impI (exI witness h (andI (andI result hDom) extends)))
  val typed = allI i (impI (setStep (hyp (In x L :: base) (In x L))))
  val gc = concl typed :: Set L :: base
  fun range m = use (allE (hyp gc (concl typed)) [#1 (dest_in (concl m))]) m
  val {graph,function,domain,value=ev} = setFunctionGraph L step (hyp gc (Set L)) range
  val computed = allI i (impI (ev (hyp (In x L :: gc) (In x L))))
  val built = use (allE abstract [graph]) (andI function (andI domain computed))
  val proof = use (use (impI (impI built)) (in_set (hyp base (In L on)))) typed
in
  val thm_limit_recursion_approximation = DefGen.verify "thm_limit_recursion_approximation"
    (allI vG (allI vA (impI (impI (impI proof)))))
end;

(* At omega only the earlier-stage existence premise remains. *)
local
  open GlobVar ThmWithPrf SeqKit
  val inductive = fwd (unf def_inductive_class_cert [om]) thm_3_59_omega_inductive
  val gl = [Eq om emp]
  val impossible = rw (hyp gl (hd gl)) (In emp emp) (lift gl (andE1 inductive))
  val nonempty = negI (negE (lift gl (allE thm_not_in_emptyset [emp])) impossible)
  val sz = EVar vB
  val closed = allI vB (impI (use (allE (andE2 inductive) [sz]) (hyp [In sz om] (In sz om))))
  val limit = bwd (unf def_limit_ord_cert [om])
    (andI thm_3_62_omega_ordinal (andI nonempty closed))
  val instance = use (use (allE thm_limit_recursion_approximation [EVar vG,om])
                           thm_3_63_omega_in_on) limit
  val (premise, result) = dest_impl (concl instance)
  val (v, implication) = dest_fora premise
  val (_, _) = dest_ex result
  val _ = if #1 (dest_impl implication) = In (EVar v) om then ()
          else err "unexpected omega approximation premise"
in end;
