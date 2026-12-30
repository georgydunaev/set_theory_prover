(* ON succ(A), take x to G(g restricted to x). ON A the old recursion
   law identifies this value with g(x), so the new graph extends g. *)
use "mktd1/theories/ordinals_inductive.mktd1";
use "mktd1/library/set_images.ML";
use "mktd1/theories/empty_recursion_approximation.mktd1";
local
  open GlobVar ThmWithPrf SeqKit
  fun dom t = EInject (CHDom t)
  fun value f x = EInject (CHValOf (f,x))
  fun cf f = EInject (HPClassFunc f)
  fun succIntro m =
    let val (x,a) = dest_in (concl m)
    in bwd (elem def_binunion_cert [a,sng a] x) (andI (in_set m) (orI1 (In x (sng a)) m)) end
  fun atEnd setA a =
    let val singleton = bwd (elem def_singleton_cert [a] a) (andI setA (eqRefl (gl_of setA) a))
    in bwd (elem def_binunion_cert [a,sng a] a) (andI setA (orI2 (In a a) singleton)) end
  val G = EVar vG and g = EVar vg and A = EVar vA
  val approx = fmTransfiniteApprox (G,g)
  val base = [Eq (dom g) A, approx, Eq (dom G) eSets, cf G]
  val oldDomain = hyp base (hd base)
  val old = fwd (unf def_transfinite_approx_cert [G,g]) (hyp base approx)
  val oldFunction = fwd (unf def_function_cert [g]) (andE1 old)
  val oldCF = andE1 oldFunction
  val ordinal = rw oldDomain (In A on) (andE1 (andE2 old))
  val oldLaw = andE2 (andE2 old)
  val S = succ A
  val succOrdinal = use (allE (andE2 (fwd (unf def_inductive_class_cert [on])
                                      (Mktd1Reader.theorem "thm_ordinals_inductive"))) [A]) ordinal
  fun step x = value G (eRestrict (g,x))
  val setValues = fwd (unf def_set_valued_cert [G])
    (andE2 (fwd (unf def_class_function_cert [G]) (hyp base (cf G))))
  fun setStep m =
    let val (x,_) = dest_in (concl m)
        val r = eRestrict (g,x)
        val subset = allE (Mktd1Reader.theorem "lem_restriction_is_subclass") [g,x]
        val hereditary = HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())
        val small = use (allE hereditary [r,g]) (andI (lift (gl_of m) subset)
                                                     (lift (gl_of m) (andE2 oldFunction)))
        val inV = use (allE thm_set_in_universal_class [r]) small
    in use (allE setValues [r])
         (rw (eqSym (lift (gl_of m) (hyp base (Eq (dom G) eSets)))) (In r (dom G)) inV) end

  (* Keep the graph abstract while proving its recursion law. *)
  val h = EVar vh
  val xvar = DefGen.fresh_var ()
  val x = EVar xvar
  val vals = Fa xvar (Impl (In x S) (Eq (value h x) (step x)))
  fun contract h vals = And (EInject (HPFunc h)) (And (Eq (dom h) S) vals)
  val context = contract h vals :: base
  val assumptions = hyp context (hd context)
  val hCF = andE1 (fwd (unf def_function_cert [h]) (andE1 assumptions))
  val hDom = andE1 (andE2 assumptions)
  fun evalH m = use (allE (andE2 (andE2 assumptions)) [#1 (dest_in (concl m))]) m
  val trans = fwd (unf def_transitive_class_cert [A]) (andE1
    (fwd (unf def_ordinal_class_cert [A]) (use (allE (Mktd1Reader.theorem "lem_member_of_ordinals_is_ordinal") [A]) ordinal)))

  (* Every index B of the successor satisfies B subclass A. *)
  fun bounded m =
    let val (b,_) = dest_in (concl m)
        val gl = gl_of m
        val either = andE2 (fwd (elem def_binunion_cert [A,sng A] b) m)
        val (left,right) = dest_or (concl either)
        val gr = right :: gl
        val equal = andE2 (fwd (elem def_singleton_cert [A] b) (hyp gr right))
    in orE either (use (allE trans [b]) (hyp (left :: gl) left)) (eq_sub1 equal) end

  val agreement = use (use (allE lem_class_function_agreement
                               [h,g]) hCF) (lift context oldCF)
  fun restriction sub =
    let val (b,_) = dest_sub (concl sub)
        val gl = gl_of sub
        val pv = DefGen.fresh_var ()
        val p = EVar pv
        val k = CPr1 p
        fun direction f t eliminate =
          let val r = eRestrict (f,b)
              val s = eRestrict (t,b)
              val gm = In p r :: gl
              val m = hyp gm (In p r)
              val parts = andE2 (fwd (elem def_domain_restriction_cert [f,b] p) m)
              val kA = subE (lift gm sub) (andE2 parts)
              val inOld = rw (eqSym (lift gm oldDomain)) (In k (dom g)) kA
              val oldValue = use (allE oldLaw [k,eRestrict (g,k)])
                                 (andI inOld (eqRefl gm (eRestrict (g,k))))
              val same = eqTrans (evalH (succIntro kA)) (eqSym oldValue)
              val member = eliminate (use (allE agreement [p]) same) (andE1 parts)
          in subI r s pv (bwd (elem def_domain_restriction_cert [t,b] p)
               (andI (in_set m) (andI member (andE2 parts)))) end
    in eqI (direction h g fwd) (direction g h bwd) end

  val rule = unf def_transfinite_approx_cert [G,h]
  val (_,requirements) = dest_iff (concl rule)
  val (_,ordinalAndLaw) = dest_and requirements
  val (_,law) = dest_and ordinalAndLaw
  val (bv,zquant) = dest_fora law
  val (zv,body) = dest_fora zquant
  val b = EVar bv and z = EVar zv
  val prem = #1 (dest_impl body)
  val gl = prem :: context
  val facts = hyp gl prem
  val inSucc = rw (lift gl hDom) (In b S) (andE1 facts)
  val zOld = eqTrans (andE2 facts) (restriction (bounded inSucc))
  val equation = rw (eqSym zOld) (Eq (value h b) (value G z)) (evalH inSucc)
  val approximates = bwd rule (andI (andE1 assumptions)
    (andI (rw (eqSym hDom) (In (dom h) on) (lift context succOrdinal))
          (allI bv (allI zv (impI equation)))))

  (* Restricting the old pure graph to its entire domain returns it. *)
  val pv = DefGen.fresh_var ()
  val p = EVar pv
  val gm = In p g :: context
  val member = hyp gm (In p g)
  val k = CPr1 p
  val pairEq = use (allE (use (allE (Mktd1Reader.theorem "lem_class_function_member_pair") [g]) oldCF) [p]) member
  val pair = rw pairEq (In (pr (k,value g k)) g) member
  val pure = andE2 (andE2 (fwd (unf def_family_cert [g])
                      (andE1 (fwd (unf def_class_function_cert [g]) oldCF))))
  val kDom = TypeFormerModels.pure_comps pure pair (fn ctx => fn small => fn _ =>
    let val dr = elem def_big_domain_cert [g] k
        val ex = #2 (dest_and (#2 (dest_iff (concl dr))))
    in bwd dr (andI small (exI ex (value g k) (lift ctx pair))) end)
  val oldR = eRestrict (g,A)
  val full = eqI (lift context (allE (Mktd1Reader.theorem "lem_restriction_is_subclass") [g,A]))
    (subI g oldR pv (bwd (elem def_domain_restriction_cert [g,A] p)
       (andI (in_set member) (andI member (rw (lift gm oldDomain) (In k A) kDom)))))
  val extends = eqTrans (restriction (eq_sub1 (eqRefl context A))) full
  val last = rw (lift context full) (Eq (value h A) (value G g))
    (evalH (atEnd (in_set (lift context ordinal)) A))
  val result = andI approximates (andI hDom (andI extends last))
  val exists = Ex vh (concl result)
  val implication = impI (exI exists h result)
  (* Discharge sethood once, after constructing the graph. The graph proof
     uses these facts repeatedly and the replay checker traverses proof trees. *)
  val typed = allI xvar (impI (setStep (hyp (In x S :: base) (In x S))))
  val graphContext = concl typed :: Set S :: base
  fun range m = use (allE (hyp graphContext (concl typed)) [#1 (dest_in (concl m))]) m
  val {graph,function,domain,value=evalGraph} =
    setFunctionGraph S step (hyp graphContext (Set S)) range
  val computed = allI xvar (impI (evalGraph (hyp (In x S :: graphContext) (In x S))))
  val constructed = use (allE (allI vh implication) [graph]) (andI function (andI domain computed))
  val witness = use (use (impI (impI constructed)) (in_set succOrdinal)) typed
  (* [WHY] The statement says ApproxOn(G, g, A) and ApproxOn(G, h, succ(A))
     (def_approximation_on) instead of the two conjunctions. The proof above is unchanged; this
     step unfolds the hypothesis and folds the witness. *)
  val expanded = impI (impI (impI (impI witness)))
  val stage = fmApproxOn (G,g,A)
  val total = Eq (dom G) eSets
  val gs = [stage, total, cf G]
  val facts = fwd (unf def_approximation_on_cert [G,g,A]) (hyp gs stage)
  val found = use (use (use (use expanded (hyp gs (cf G))) (hyp gs total)) (andE1 facts)) (andE2 facts)
  val (hv, body) = dest_ex (concl found)
  val (_, afterApprox) = dest_and body
  val (_, rest) = dest_and afterApprox
  val target = Ex hv (And (fmApproxOn (G, EVar hv, S)) rest)
  val wv = DefGen.fresh_var ()
  val folded = exE_as wv found (fn row =>
    let val info = hyp (row :: gs) row
        val st = bwd (unf def_approximation_on_cert [G, EVar wv, S]) (andI (andE1 info) (andE1 (andE2 info)))
    in exI target (EVar wv) (andI st (andE2 (andE2 info))) end)
  val lem = DefGen.verify "lem_successor_recursion_approximation"
    (allI vG (allI vg (allI vA (impI (impI (impI folded))))))
  val foldedSucc =
    EqSubst.fold_terms (fn t => if t = S then SOME (ord_succ_of A) else NONE) lem
  (* Upgrade exists h. (ApproxOn(G, h, Succ(A)) /\ ...) to exists! h by thm_approximation_unique *)
  val uniqueExt =
    let
      val atG = allE foldedSucc [G, g, A]
      val gs2 = [stage, total, cf G]
      val thEx = use (use (use atG (hyp gs2 (cf G))) (hyp gs2 total)) (hyp gs2 stage)
      val (hv, phi) = dest_ex (concl thEx)
      val wv = DefGen.fresh_var ()
      (* Unfold the uniqueness theorem with its own binder f. Instantiate
         the resulting universal statement at the extension witness h below. *)
      val approx = fmApproxOn (G, EVar vf, ord_succ_of A)
      val amoP = fwd (Thm.BinderDef "def_at_most_one_binder" vf approx [wv])
                     (lift gs2 (allE thm_approximation_unique [G, ord_succ_of A]))
      val amoDefPQ = Thm.BinderDef "def_at_most_one_binder" hv phi [wv]
      val hboth = #1 (dest_impl (#2 (dest_fora (#2 (dest_fora (#2 (dest_iff (concl amoDefPQ))))))))
      val gb = hboth :: gs2
      val hb = hyp gb hboth
      val eqHW = use (allE (lift gb amoP) [EVar hv, EVar wv]) (andI (andE1 (andE1 hb)) (andE1 (andE2 hb)))
      val amoPQ = bwd (lift gs2 amoDefPQ)
                    (allI hv (allI wv (impI eqHW)))
      val euPQ = bwd (lift gs2 (Thm.BinderDef "def_exists_unique_binder" hv phi [])) (andI thEx amoPQ)
    in
      allI vG (allI vg (allI vA (impI (impI (impI euPQ)))))
    end
in
  val lem_successor_recursion_approximation = lem
  val thm_successor_recursion_approximation =
    DefGen.verify "thm_successor_recursion_approximation" uniqueExt
end;

(* Exercise the zero-to-one instance during library checking. *)
local
  open GlobVar ThmWithPrf SeqKit
  val generator = EVar vG
  val h = EVar vh
  fun dom f = EInject (CHDom f)
  fun value f x = EInject (CHValOf (f,x))
  val function = EInject (HPClassFunc generator)
  val total = Eq (dom generator) eSets
  val gl = [total,function]
  val emptyStage = lift gl (allE (Mktd1Reader.theorem "thm_empty_recursion_approximation") [generator])
  val extend = allE thm_successor_recursion_approximation [generator,emp,emp]
  val first = use (use (use extend (hyp gl function)) (hyp gl total)) emptyStage
  val body = And (fmApproxOn (generator,h,ord_succ_of emp))
      (And (Eq (eRestrict (h,emp)) emp) (Eq (value h emp) (value generator emp)))
  val expected = EInject (HPExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (vh, TClass), body))))
in
  val _ = if concl first = expected then () else err "unexpected zero-to-one recursion statement"
end;
