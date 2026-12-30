(* The graph of an approximation on b, as a defined term: the union of all of them. There is at
   most one (thm_approximation_unique), so the union is that one as soon as it exists:
     forall G b. (exists f. ApproxOn(G, f, b)) --> ApproxOn(G, Union({f | ApproxOn(G, f, b)}), b)
   [WHY] #8603: both gluing proofs below took eps f. ApproxOn(G, f, succ(b)) here, which needs
   axm_global_choice; the union needs comprehension only. *)
use "mktd1/library/limit_ordinals.ML";
use "mktd1/theories/omega_ordinal.mktd1";
use "mktd1/library/successor_recursion_approximation.ML";
fun approximationsOn (G,b) =
  let open GlobVar SeqKit in CKappa (ClassBound vf (fmApproxOn (G,EVar vf,b))) end
fun approximationUnion (G,b) = EInject (CHUnion (approximationsOn (G,b)))
val lem_union_of_approximations =
  let
    open GlobVar ThmWithPrf SeqKit SeqKit.Steps
    val G = EVar vG and b = EVar vb and f = EVar vf
    val K = approximationsOn (G,b)
    val t = approximationUnion (G,b)
    val some = Ex vf (fmApproxOn (G,f,b))
    val w = DefGen.fresh_var () and other = DefGen.fresh_var () and zv = DefGen.fresh_var ()
    val z = EVar zv
    val unique = fwd (Thm.BinderDef "def_at_most_one_binder" vf (fmApproxOn (G,f,b)) [other])
                     (allE thm_approximation_unique [G,b])
    val union = elem def_unary_union_cert [K] z
    val ex = case rhsOf union of
        EInject (HP (TpConj [_,e])) => e | _ => err "union"
    val body = exE_as w (hyp [some] some) (fn a =>
      let
        val g = a :: [some]
        val approx = hyp g a
        val facts = andE1 (fwd (unf def_approximation_on_cert [G,EVar w,b]) approx)
        val function = andE1 (fwd (unf def_transfinite_approx_cert [G,EVar w]) facts)
        val setW = andE2 (fwd (unf def_function_cert [EVar w]) function)
        val inK = bwd (kappa_iff K (EVar w)) (andI setW approx)
        val gt = In z t :: g
        val u = DefGen.fresh_var ()
        val below = subI t (EVar w) zv (exE_as u (andE2 (fwd union (hyp gt (In z t)))) (fn h =>
          let
            val gh = h :: gt
            val info = hyp gh h
            val approxU = andE2 (fwd (kappa_iff K (EVar u)) (andE1 info))
            val same = use (allE (lift gh unique) [EVar u,EVar w]) (andI approxU (lift gh approx))
          in rw same (In z (EVar w)) (andE2 info) end))
        val gw = In z (EVar w) :: g
        val inW = hyp gw (In z (EVar w))
        val above = subI (EVar w) t zv
          (bwd union (andI (in_set inW) (exI ex (EVar w) (andI (lift gw inK) inW))))
      in andE2 (fwd (kappa_iff K t) (rw (eqI above below) (In t K) inK)) end)
  in DefGen.verify "lem_union_of_approximations" (allI vG (allI vb (impI body))) end;

(* Glue the local values. At x take the approximation on succ(x); coherence
   makes its value independent of the graph. *)
local
  open GlobVar ThmWithPrf SeqKit SeqKit.Steps
  fun dom f = EInject (CHDom f)
  fun value f x = EInject (CHValOf (f,x))
  val G = EVar vG and L = EVar vA and h = EVar vh
  (* [WHY] i and j are bound in the exported statements, so they carry stable names (#8211):
     machine names from DefGen.fresh_var changed with the counter and printed as dg3810.
     None of the definitions unfolded below binds x or f. *)
  val i = vx and j = vf
  val x = EVar i and f = EVar j
  (* [WHY] a stage is ApproxOn(G, t, b) (def_approximation_on, 2026-12-10), so the exported
     statements say it in one word; stageApprox and stageDom unfold it, mkStage folds it. *)
  fun atStage b t = fmApproxOn (G,t,b)
  fun stageFacts th =
    case concl th of
      EInject (HP (TpSymbol ("ApproxOn", _, [_, EInject (HLO (VClass t)), EInject (HLO (VClass b))]))) =>
        fwd (unf def_approximation_on_cert [G,t,b]) th
    | _ => err "stage"
  fun stageApprox th = andE1 (stageFacts th)
  fun stageDom th = andE2 (stageFacts th)
  fun mkStage t b ap dm = bwd (unf def_approximation_on_cert [G,t,b]) (andI ap dm)
  val earlier = Fa i (Impl (In x L) (Ex j (atStage x f)))
  val limitRule = unf def_limit_ord_cert [L]
  val limit = #1 (dest_iff (concl limitRule))
  val cover = Fa i (Impl (In x L) (Ex j (atStage (succ x) f)))
  val base = [cover,In L on]
  fun trans b ordinal = fwd (unf def_transitive_class_cert [b])
    (andE1 (fwd (unf def_ordinal_class_cert [b]) ordinal))
  val transL = trans L (use (allE (Mktd1Reader.theorem "lem_member_of_ordinals_is_ordinal") [L]) (hyp base (In L on)))
  fun facts t proof = fwd (unf def_transfinite_approx_cert [G,t]) proof
  fun func t proof = fwd (unf def_function_cert [t]) (andE1 (facts t proof))
  fun localGraph b = approximationUnion (G,succ b)
  fun step b = value (localGraph b) b
  fun localAt member =
    let val (b,_) = dest_in (concl member)
        val gl = gl_of member
        val available = use (allE (hyp base cover) [b]) member
        val selected = use (allE lem_union_of_approximations [G,succ b]) available
        val singleton = bwd (elem def_singleton_cert [b] b) (andI (in_set member) (eqRefl gl b))
        val inside = bwd (elem def_binunion_cert [b,sng b] b)
          (andI (in_set member) (orI2 (In b b) singleton))
    in (stageApprox selected,rw (eqSym (stageDom selected)) (In b (dom (localGraph b))) inside) end
  fun setStep m =
    let val (b,_) = dest_in (concl m)
        val (ap,inside) = localAt m
        val t = localGraph b
        val sets = andE2 (fwd (unf def_class_function_cert [t]) (andE1 (func t ap)))
    in use (allE (fwd (unf def_set_valued_cert [t]) sets) [b]) inside end
  val vals = Fa i (Impl (In x L) (Eq (value h x) (step x)))
  val contract = And (EInject (HPFunc h)) (And (Eq (dom h) L) vals)
  val ctx = contract :: base
  val info = hyp ctx contract
  val hDom = andE1 (andE2 info)
  val hCF = andE1 (fwd (unf def_function_cert [h]) (andE1 info))
  fun evalH m = use (allE (andE2 (andE2 info)) [#1 (dest_in (concl m))]) m
  val coherence = lem_approx_coherence_on_overlap
  fun restriction t ap b subL subD =
    let val gl = gl_of subL
        val td = dom t
        val agreement = use (use (allE lem_class_function_agreement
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
              val both = bwd (elem def_bininter_cert [dom (localGraph k),td] k)
                             (andI (in_set kb) (andI kk kd))
              val agrees = use (use (use (allE coherence [G,localGraph k,t,k]) ak) (lift (gl_of m) ap)) both
              val eq = eqTrans (evalH kL) (andE2 (andE2 agrees))
              val pc = elim (use (allE agreement [p]) eq) (andE1 parts)
          in subI ra rc pv (bwd (elem def_domain_restriction_cert [c,b] p)
               (andI (in_set m) (andI pc kb))) end
    in eqI (direction h t fwd) (direction t h bwd) end
  val rule = unf def_transfinite_approx_cert [G,h]
  val law = #2 (dest_and (#2 (dest_and (#2 (dest_iff (concl rule))))))
  val (bv,zquant) = dest_fora law
  val (zv,body) = dest_fora zquant
  (* The local approximation contains its index free. Use a fresh index
     while unfolding its law, then quantify with the binder of the goal. *)
  val point = DefGen.fresh_var ()
  val b = EVar point and z = EVar zv
  val premise = valOf (Truth_Expression_subst (lo b) Nat.zero bv (#1 (dest_impl body)))
  val hh = hyp (premise :: ctx) premise
  val bL = rw hDom (In b L) (andE1 hh)
  val (ap,bd) = localAt bL
  val t = localGraph b
  val rt = eRestrict (t,b)
  val localLaw = use (allE (andE2 (andE2 (facts t ap))) [b,rt]) (andI bd (eqRefl (gl_of hh) rt))
  val ordD = use (allE (Mktd1Reader.theorem "lem_member_of_ordinals_is_ordinal") [dom t]) (andE1 (andE2 (facts t ap)))
  val zrt = eqTrans (andE2 hh) (restriction t ap b (use (allE transL [b]) bL)
                    (use (allE (trans (dom t) ordD) [b]) bd))
  val equation = rw (eqSym zrt) (Eq (value h b) (value G z)) (eqTrans (evalH bL) localLaw)
  val result = bwd rule (andI (andE1 info) (andI
    (rw (eqSym hDom) (In (dom h) on) (hyp ctx (In L on))) (allI bv (allE (allI point (allI zv (impI equation))) [EVar bv]))))
  (* Recover every entire earlier graph, including the empty one. *)
  val stage = atStage x f
  val gl = stage :: In x L :: ctx
  val apF = stageApprox (hyp gl stage)
  val df = stageDom (hyp gl stage)
  val subL = use (allE transL [x]) (hyp gl (In x L))
  val onDomain = restriction f apF x subL (eq_sub1 (eqSym df))
  val pv = DefGen.fresh_var ()
  val p = EVar pv
  val member = hyp (In p f :: gl) (In p f)
  val k = CPr1 p
  val cf = andE1 (func f apF)
  val pairEq = use (allE (use (allE (Mktd1Reader.theorem "lem_class_function_member_pair") [f]) cf) [p]) member
  val pair = rw pairEq (In (pr (k,value f k)) f) member
  val pure = andE2 (andE2 (fwd (unf def_family_cert [f])
                 (andE1 (fwd (unf def_class_function_cert [f]) cf))))
  val kd = TypeFormerModels.pure_comps pure pair (fn g => fn small => fn _ =>
    let val dr = elem def_big_domain_cert [f] k
        val ex = #2 (dest_and (#2 (dest_iff (concl dr))))
    in bwd dr (andI small (exI ex (value f k) (lift g pair))) end)
  val full = eqI (lift gl (allE (Mktd1Reader.theorem "lem_restriction_is_subclass") [f,x]))
    (subI f (eRestrict (f,x)) pv (bwd (elem def_domain_restriction_cert [f,x] p)
       (andI (in_set member) (andI member (rw df (In k x) kd)))))
  val extends = allI i (impI (allI j (impI (eqTrans onDomain full))))
  val witness = Ex vh (And (atStage L h) (concl extends))
  val abstract = allI vh (impI (exI witness h (andI (mkStage h L result hDom) extends)))
  val typed = allI i (impI (setStep (hyp (In x L :: base) (In x L))))
  val gc = concl typed :: Set L :: base
  fun range m = use (allE (hyp gc (concl typed)) [#1 (dest_in (concl m))]) m
  val {graph,function,domain,value=ev} = setFunctionGraph L step (hyp gc (Set L)) range
  val computed = allI i (impI (ev (hyp (In x L :: gc) (In x L))))
  val built = use (allE abstract [graph]) (andI function (andI domain computed))
  val proof = use (use (impI (impI built)) (in_set (hyp base (In L on)))) typed
  (* Gluing needs a witness on succ(x) for each x in L. At a limit
     these domains are themselves earlier stages. In the induction proof
     they are obtained by extending the witness at x. *)
  (* [WHY] #8221: used by the limit and the ordinal theorem; as a named lemma both cite it instead
     of copying its proof (thm_ordinal_recursion_approximation: 56 million written nodes) *)
  val glue = DefGen.verify "lem_recursion_approximation_glue" (allI vG (allI vA (impI (impI proof))))
  val limCtx = [earlier,limit,In L on]
  val inL = hyp (In x L :: limCtx) (In x L)
  val limitFacts = fwd limitRule (hyp limCtx limit)
  val successor = use (allE (andE2 limitFacts) [x]) inL
  val limCover = allI i (impI (use (allE (hyp limCtx earlier) [succ x]) successor))
  val limitProof = use (use (allE glue [G,L]) (hyp limCtx (In L on))) limCover

  (* Induct on the class of set ordinals carrying a set approximation. *)
  val generator = EInject (HPClassFunc G)
  val total = Eq (dom G) eSets
  val assumptions = [total,generator]
  fun existsAt a = Ex j (atStage a f)
  val stages = CKappa (ClassBound i (existsAt x))
  val induction = allE (Mktd1Reader.theorem "thm_transitive_class_induction") [on,stages]
  val (inter,_) = dest_sub (#2 (dest_and (#1 (dest_impl (concl induction)))))
  val power = EInject (CHPower stages)
  val gl = In L inter :: assumptions
  val components = andE2 (fwd (elem def_bininter_cert [on,power] L) (hyp gl (hd gl)))
  val predecessors = andE2 (fwd (elem def_power_class_cert [stages] L) (andE2 components))
  val gx = In x L :: gl
  val xStage = subE (lift gx predecessors) (hyp gx (In x L))
  val old = andE2 (fwd (kappa_iff stages x) xStage)
  val w = DefGen.fresh_var ()
  val target = existsAt (succ x)
  val extended = exE_as w old (fn row =>
    let val g = row :: gx
        val witness = hyp g row
        val extend = allE lem_successor_recursion_approximation [G,EVar w,x]
        val next = use (use (use extend (hyp g generator)) (hyp g total)) witness
        val u = DefGen.fresh_var ()
    in exE_as u next (fn r =>
      exI target (EVar u) (andE1 (hyp (r :: g) r))) end)
  val witnesses = allI i (impI extended)
  val glued = use (use (allE glue [G,L]) (andE1 components)) witnesses
  val existsL = exE_as w glued (fn row =>
    exI (existsAt L) (EVar w) (andE1 (hyp (row :: gl) row)))
  val closed = subI inter stages vA (bwd (kappa_iff stages L)
                 (andI (in_set (andE1 components)) existsL))
  val allStages = use induction (andI (lift assumptions (Mktd1Reader.theorem "lem_ordinals_transitive")) closed)
  val gL = In L on :: assumptions
  val atL = andE2 (fwd (kappa_iff stages L)
                  (subE (lift gL allStages) (hyp gL (In L on))))
  (* Upgrade limitProof (exists h. ApproxOn(G, h, A) /\ ...) to exists! h by thm_approximation_unique *)
  val limitUnique =
    let
      val (hv, phi) = dest_ex (concl limitProof)
      val wv = DefGen.fresh_var ()
      (* Unfold the uniqueness theorem with its own binder f. Instantiate
         the resulting universal statement at the extension witness h below. *)
      val approx = fmApproxOn (G, EVar vf, L)
      val amoP = fwd (Thm.BinderDef "def_at_most_one_binder" vf approx [wv])
                     (lift limCtx (allE thm_approximation_unique [G, L]))
      val amoDefPQ = Thm.BinderDef "def_at_most_one_binder" hv phi [wv]
      val hboth = #1 (dest_impl (#2 (dest_fora (#2 (dest_fora (#2 (dest_iff (concl amoDefPQ))))))))
      val gb = hboth :: limCtx
      val hb = hyp gb hboth
      val eqHW = use (allE (lift gb amoP) [EVar hv, EVar wv]) (andI (andE1 (andE1 hb)) (andE1 (andE2 hb)))
      val amoPQ = bwd (lift limCtx amoDefPQ)
                    (allI hv (allI wv (impI eqHW)))
    in
      bwd (lift limCtx (Thm.BinderDef "def_exists_unique_binder" hv phi [])) (andI limitProof amoPQ)
    end
  (* Upgrade atL (exists f. ApproxOn(G, f, A)) to exists! f by thm_approximation_unique *)
  val atLUnique =
    let
      val (fv, phi) = dest_ex (concl atL)
      val amo = lift gL (allE thm_approximation_unique [G, L])
    in
      bwd (lift gL (Thm.BinderDef "def_exists_unique_binder" fv phi [])) (andI atL amo)
    end
in
  val lem_ordinal_recursion_approximation = DefGen.verify "lem_ordinal_recursion_approximation"
    (allI vG (impI (impI (allI vA (impI atL)))))
  val thm_limit_recursion_approximation = DefGen.verify "thm_limit_recursion_approximation"
    (allI vG (allI vA (impI (impI (impI limitUnique)))))
  val thm_ordinal_recursion_approximation = DefGen.verify "thm_ordinal_recursion_approximation"
    (allI vG (impI (impI (allI vA (impI atLUnique)))))
end;

(* Global Transfinite Recursion on ON:
     forall G. ((G class-function /\ Dom(G) = V) -> exists! F. RecSolution(G, F)) *)
val thm_transfinite_recursion =
  let
    open GlobVar ThmWithPrf SeqKit SeqKit.Steps
    fun dom f = EInject (CHDom f)
    fun value f x = EInject (CHValOf (f, x))
    val G = EVar vG and F = EVar vF
    val hypFm = And (EInject (HPClassFunc G)) (Eq (dom G) eSets)
    val base = [hypFm]
    val h0 = hyp base hypFm
    val hCF = andE1 h0 and hTot = andE2 h0
    val onInd = andE2 (fwd (unf def_inductive_class_cert [on]) (Mktd1Reader.theorem "thm_ordinals_inductive"))
    val transOn = fwd (unf def_transitive_class_cert [on]) (Mktd1Reader.theorem "lem_ordinals_transitive")
    fun trans b ordinal = fwd (unf def_transitive_class_cert [b])
      (andE1 (fwd (unf def_ordinal_class_cert [b]) ordinal))
    fun facts t proof = fwd (unf def_transfinite_approx_cert [G, t]) proof
    fun func t proof = fwd (unf def_function_cert [t]) (andE1 (facts t proof))
    fun localGraph b = approximationUnion (G, succ b)
    fun step b = value (localGraph b) b
    fun localAt member =
      let
        val (b, _) = dest_in (concl member)
        val gl = gl_of member
        val succInOn = use (allE (lift gl onInd) [b]) member
        val available = use (allE (use (use (allE lem_ordinal_recursion_approximation [G])
                              (lift gl hCF)) (lift gl hTot)) [succ b]) succInOn
        val selected = use (allE lem_union_of_approximations [G, succ b]) available
        val stSel = fwd (unf def_approximation_on_cert [G, localGraph b, succ b]) selected
        val singleton = bwd (elem def_singleton_cert [b] b) (andI (in_set member) (eqRefl gl b))
        val inside = bwd (elem def_binunion_cert [b, sng b] b)
          (andI (in_set member) (orI2 (In b b) singleton))
      in
        (andE1 stSel, rw (eqSym (andE2 stSel)) (In b (dom (localGraph b))) inside)
      end
    fun setStep m =
      let
        val (b, _) = dest_in (concl m)
        val (ap, inside) = localAt m
        val t = localGraph b
        val sets = andE2 (fwd (unf def_class_function_cert [t]) (andE1 (func t ap)))
      in
        use (allE (fwd (unf def_set_valued_cert [t]) sets) [b]) inside
      end
    val {graph, cf, value = evalGraph, inDomain, fromDomain, ...} =
      classFunctionGraph base on step setStep
    val dv = DefGen.fresh_var ()
    fun inclusion A B move = subI A B dv (move (hyp (In (EVar dv) A :: base) (In (EVar dv) A)))
    val domEq = eqI (inclusion (dom graph) on fromDomain) (inclusion on (dom graph) inDomain)
    val coherence = lem_approx_coherence_on_overlap
    fun restriction t ap b subOn subD =
      let
        val gl = gl_of subOn
        val td = dom t
        val agreement = use (use (allE lem_class_function_agreement
                                   [graph, t]) (lift gl cf)) (andE1 (func t ap))
        val pv = DefGen.fresh_var ()
        val p = EVar pv and k = CPr1 (EVar pv)
        fun direction a c elim =
          let
            val ra = eRestrict (a, b) and rc = eRestrict (c, b)
            val m = hyp (In p ra :: gl) (In p ra)
            val parts = andE2 (fwd (elem def_domain_restriction_cert [a, b] p) m)
            val kb = andE2 parts
            val kOn = subE (lift (gl_of m) subOn) kb
            val kd = subE (lift (gl_of m) subD) kb
            val (ak, kk) = localAt kOn
            val both = bwd (elem def_bininter_cert [dom (localGraph k), td] k)
                           (andI (in_set kb) (andI kk kd))
            val agrees = use (use (use (allE coherence [G, localGraph k, t, k]) ak)
                                  (lift (gl_of m) ap)) both
            val eq = eqTrans (evalGraph kOn) (andE2 (andE2 agrees))
            val pc = elim (use (allE agreement [p]) eq) (andE1 parts)
          in
            subI ra rc pv (bwd (elem def_domain_restriction_cert [c, b] p)
              (andI (in_set m) (andI pc kb)))
          end
      in
        eqI (direction graph t fwd) (direction t graph bwd)
      end
    val lawRule = unf def_recursion_law_cert [graph, G, on]
    val (_, lawFm) = dest_iff (concl lawRule)
    val (bv, zquant) = dest_fora lawFm
    val (zv, body) = dest_fora zquant
    val point = DefGen.fresh_var ()
    val b = EVar point and z = EVar zv
    val prem = valOf (Truth_Expression_subst (lo b) Nat.zero bv (#1 (dest_impl body)))
    val gp = prem :: base
    val hh = hyp gp prem
    val bOn = andE1 hh
    val (ap, bd) = localAt bOn
    val t = localGraph b
    val rt = eRestrict (t, b)
    val localLaw = use (allE (andE2 (andE2 (facts t ap))) [b, rt]) (andI bd (eqRefl gp rt))
    val ordD = use (allE (Mktd1Reader.theorem "lem_member_of_ordinals_is_ordinal") [dom t]) (andE1 (andE2 (facts t ap)))
    val zrt = eqTrans (andE2 hh)
                (restriction t ap b (use (allE (lift gp transOn) [b]) bOn)
                   (use (allE (trans (dom t) ordD) [b]) bd))
    val equation = rw (eqSym zrt) (Eq (value graph b) (value G z)) (eqTrans (evalGraph bOn) localLaw)
    val recLaw = bwd (lift base lawRule) (allI bv (allE (allI point (allI zv (impI equation))) [EVar bv]))
    val solGraph = bwd (lift base (unf def_recursion_solution_cert [G, graph]))
                     (andI (andI cf domEq) recLaw)
    val phi = fmRecSolution (G, F)
    val exSol = exI (Ex vF phi) graph solGraph
    val amoSol = lift base (allE thm_recursion_graph_unique [G])
    val euSol = bwd (lift base (Thm.BinderDef "def_exists_unique_binder" vF phi [])) (andI exSol amoSol)
  in
    DefGen.verify "thm_transfinite_recursion" (allI vG (impI euSol))
  end;

(* At omega only the earlier-stage existence premise remains. *)
local
  open GlobVar ThmWithPrf SeqKit SeqKit.Steps
  val inductive = fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive")
  val sz = EVar vB
  val closed = allI vB (impI (use (allE (andE2 inductive) [sz]) (hyp [In sz om] (In sz om))))
  val limit = bwd (unf def_limit_ord_cert [om])
    (andI (Mktd1Reader.theorem "thm_omega_ordinal") closed)
  val instance = use (use (allE thm_limit_recursion_approximation [EVar vG,om])
                           (Mktd1Reader.theorem "thm_omega_in_ordinals")) limit
  val (premise, result) = dest_impl (concl instance)
  val (v, implication) = dest_fora premise
  val _ = case result of EInject (HP (TpBinder ("ExistsUnique", _))) => () | _ => err "expected ExistsUnique"
  val _ = if #1 (dest_impl implication) = In (EVar v) om then ()
          else err "unexpected omega approximation premise"
in end;

(* At omega the induction theorem has only the generator premises. *)
local
  open GlobVar ThmWithPrf SeqKit SeqKit.Steps
  val G = EVar vG
  val cf = EInject (HPClassFunc G)
  val total = Eq (EInject (CHDom G)) eSets
  val gl = [total,cf]
  val every = use (use (allE thm_ordinal_recursion_approximation [G]) (hyp gl cf)) (hyp gl total)
  val omega = use (allE every [om]) (lift gl (Mktd1Reader.theorem "thm_omega_in_ordinals"))
  val expected = EInject (HPExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (vf, TClass), fmApproxOn (G, EVar vf, om)))))
in
  val _ = if concl omega = expected then () else err "unexpected ordinal induction instance"
end;
