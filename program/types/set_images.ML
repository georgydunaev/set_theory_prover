(* Build an injection graph by comprehension from a set-valued expression on a
   class domain. The callbacks supply kernel theorems for the range and injectivity. *)
local
open GlobVar ThmWithPrf SeqKit
fun rhs th = case concl th of EInject (HP (TpIff (_,r))) => r | _ => err "equivalence"
fun conjunction fm = case fm of EInject (HP (TpAnd pair)) => pair | _ => err "conjunction"
fun dom t = EInject (CHDom t)
fun app f x = EInject (CHValOf (f,x))
fun img f t = EInject (CHImage (f,t))
fun afterWitness fm term =
  let val (v,body) = dest_ex fm
  in case Truth_Expression_subst (lo term) Nat.zero v body of
       SOME x => x | NONE => err "witness substitution" end
fun choose thEx callback =
  let val v = DefGen.fresh_var ()
  in exE_as v thEx (fn h => callback (EVar v) (hyp (h :: gl_of thEx) h)) end
fun inImage f D hx setValue =
  let val (x,_) = dest_in (concl hx)
      val e = elem def_relational_image_cert [f,D] (app f x)
      val ex = #2 (conjunction (rhs e))
  in bwd e (andI setValue (exI ex x (andI hx (eqRefl (gl_of hx) (app f x))))) end

(* Equality of set parameters transports any object-level formula through its
   comprehension, even when the formula contains a choice term. *)
fun transport property eq setLeft fact =
  let val (left,right) = dest_eq (concl eq)
      val v = DefGen.fresh_var ()
      val carrier = CKappa (ClassBound v (property (EVar v)))
      val member = bwd (kappa_iff carrier left) (andI setLeft fact)
      val moved = rw eq (In right carrier) member
  in andE2 (fwd (kappa_iff carrier right) moved) end

fun termGraph D term setValue =
  let
    val kv = DefGen.fresh_var () and pv = DefGen.fresh_var ()
    val k = EVar kv
    val graph = CKappa (ClassBound pv (Ex kv (And (In k D) (Eq (EVar pv) (pr (k,term k))))))
    val pairSet = EqSubst.freshen thm_dunaev_pair_set
    val pairInj = EqSubst.freshen thm_dunaev_opair_injective
    fun pairAt member =
      let val (t,_) = dest_in (concl member)
          val p = pr (t,term t)
          val setP = use (allE pairSet [t,term t]) (andI (in_set member) (setValue member))
          val rule = kappa_iff graph p
          val ex = #2 (conjunction (rhs rule))
      in bwd rule (andI setP (exI ex t (andI member (eqRefl (gl_of member) p)))) end
    fun decompose member =
      let val (p,_) = dest_in (concl member)
          val (t,u) = case p of EInject h => valOf (destCHOPair h) | _ => err "ordered pair"
          val reps = andE2 (fwd (kappa_iff graph p) member)
      in choose reps (fn w => fn info =>
           let val components = use (allE pairInj [t,u,w,term w]) (andE2 info)
               val w_t = eqSym (andE1 components)
               val wD = andE1 info
               val u_eq = transport (fn arg => Eq u (term arg)) w_t (in_set wD) (andE2 components)
           in andI (rw w_t (In t D) wD) u_eq end) end
  in (graph,pairAt,decompose) end

fun functionGraph base D term setAt =
  let
    val (graph,pairAt,decompose) = termGraph D term setAt
    fun inDomain member =
      let val (t,_) = dest_in (concl member)
          val rule = elem def_big_domain_cert [graph] t
          val ex = #2 (conjunction (rhs rule))
      in bwd rule (andI (in_set member) (exI ex (term t) (pairAt member))) end
    fun fromDomain member =
      let val (t,_) = dest_in (concl member)
          val reps = andE2 (fwd (elem def_big_domain_cert [graph] t) member)
      in choose reps (fn _ => fn pair => andE1 (decompose pair)) end

    val evalRule = EqSubst.freshen thm_eval_unique_pair
    val nv = DefGen.fresh_var ()
    val n = EVar nv
    val gn = In n D :: base
    val nD = hyp gn (In n D)
    val atN = allE evalRule [graph,n,term n]
    val unique = #2 (conjunction (#2 (conjunction (#1 (dest_impl (concl atN))))))
    val (zv,body) = dest_fora unique
    val hz = #1 (dest_impl body)
    val nValue = use atN (andI (pairAt nD) (andI (setAt nD)
                   (allI zv (impI (andE2 (decompose (hyp (hz :: gn) hz)))))))
    val values = allI nv (impI nValue)
    fun value member = use (allE values [#1 (dest_in (concl member))]) member

    val sv = unf def_set_valued_cert [graph]
    val (xv,xbody) = dest_fora (rhs sv)
    val x = EVar xv
    val xd = #1 (dest_impl xbody)
    val gx = xd :: base
    val xD = fromDomain (hyp gx xd)
    val setValue = rw (eqSym (value xD)) (Set (app graph x)) (setAt xD)
    val setValued = bwd sv (allI xv (impI setValue))
    val conc = unf def_has_concentrated_cert [graph]
    val eu = #2 (dest_impl (#2 (dest_impl (#2 (dest_fora (rhs conc))))))
    val (yv,phi) = case eu of
      EInject (HP (TpBinder ("ExistsUnique",Fm_TyBound_id (TyBound_id (TyVariable_id (v,_),p))))) => (v,p)
      | _ => err "unique fibre"
    val uniqueDef = Thm.BinderDef "def_exists_unique" yv phi []
    val other = DefGen.fresh_var ()
    val atMost = Thm.BinderDef "def_at_most_one" yv phi [other]
    val premise = #1 (dest_impl (#2 (dest_fora (#2 (dest_fora (rhs atMost))))))
    val gc = Set (app graph x) :: gx
    val both = hyp (premise :: gc) premise
    val eqFibres = eqTrans (andE2 (decompose (andE1 both))) (eqSym (andE2 (decompose (andE2 both))))
    val single = bwd atMost (allI yv (allI other (impI eqFibres)))
    val exists = exI (Ex yv phi) (term x) (pairAt (lift gc xD))
    val concentrated = bwd conc (allI xv (impI (impI (bwd uniqueDef (andI exists single)))))
    val flat = unf def_flat_cert [graph]
    val (proper,flatConclusion) = dest_impl (#2 (dest_impl (#2 (dest_fora (rhs flat)))))
    val gf = proper :: gx
    val notSet = fwd (allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [app graph x]) (hyp gf proper)
    val flatValues = bwd flat (allI xv (impI (impI (botE (negE notSet (lift gf setValue)) flatConclusion))))
    val pure = unf def_pure_graph_cert [graph]
    val (pv0,body) = dest_fora (rhs pure)
    val (hp,ex) = dest_impl body
    val pg = hyp (hp :: base) hp
    val normalized = choose (andE2 (fwd (kappa_iff graph (EVar pv0)) pg)) (fn t => fn info =>
      exI ex t (exI (afterWitness ex t) (term t)
        (andI (in_set (andE1 info)) (andI (setAt (andE1 info)) (andE2 info)))))
    val pureGraph = bwd pure (allI pv0 (impI normalized))
    val family = bwd (unf def_family_cert [graph]) (andI concentrated (andI flatValues pureGraph))
    val cf = bwd (unf def_class_function_cert [graph]) (andI family setValued)

  in {graph=graph, cf=cf, value=value, inDomain=inDomain, fromDomain=fromDomain,
      pairAt=pairAt, decompose=decompose, pureGraph=pureGraph} end

fun injection base D C term range injective =
  let
    val {graph,cf,value,inDomain,fromDomain,...} =
      functionGraph base D term (fn m => in_set (range m))
    val nv = DefGen.fresh_var ()
    val n = EVar nv
    val nD = hyp (In n D :: base) (In n D)
    val inject = unf def_injective_cert [graph]
    val quantified = #2 (conjunction (rhs inject))
    val (v1,r1) = dest_fora quantified
    val (v2,r2) = dest_fora r1
    val condition = #1 (dest_impl r2)
    val hh = hyp (condition :: base) condition
    val one = fromDomain (andE1 (andE1 hh))
    val two = fromDomain (andE2 (andE1 hh))
    val termsEqual = eqTrans (eqSym (value one)) (eqTrans (andE2 hh) (value two))
    val inj = bwd inject (andI cf (allI v1 (allI v2 (impI (injective one two termsEqual)))))

    val subsetDom = subI D (dom graph) nv (inDomain nD)
    val im = img graph D
    val gn' = In n im :: base
    val reps = andE2 (fwd (elem def_relational_image_cert [graph,D] n) (hyp gn' (In n im)))
    val bounded = choose reps (fn _ => fn info =>
      let val m = andE1 info
          val eq = eqTrans (eqSym (value m)) (andE2 info)
      in rw eq (In n C) (range m) end)
    val result = unf def_card_lesseq_cert [D,C]
  in bwd result (exI (rhs result) graph (andI (andI (andI cf subsetDom) (subI im C nv bounded)) inj)) end

(* If every member of D occurs among the values of operation on I, choose a
   preimage for each member. An injection of I into an ordinal induces one
   of D into the same ordinal. *)
(* representatives proves, for each y in D, an existential over x with
   x in I and operation(x) = y. Its binder may be chosen by the caller. *)
fun setOfRange setI D operation representatives =
  let
    val I = case concl setI of EInject h => valOf (destHPSet h) | _ => err "set domain"
    val base = gl_of setI
    val transfer = use (allE (EqSubst.freshen thm_set_by_ordinal_injection_bounds) [D,I]) setI
    val (alpha,rule) = dest_fora (#1 (dest_impl (concl transfer)))
    val C = EVar alpha
    val (isOrdinal,injects) = dest_impl rule
    val comparison = #1 (dest_impl injects)
    val context = comparison :: isOrdinal :: base
    val ex = fwd (unf def_card_lesseq_cert [I,C]) (hyp context comparison)
    val bounded = choose ex (fn j => fn contract =>
      let
        val g = gl_of contract
        val cf = andE1 (andE1 (andE1 contract))
        val domIncludes = andE2 (andE1 (andE1 contract))
        val imageBound = andE2 (andE1 contract)
        val oneToOne = andE2 (fwd (unf def_injective_cert [j]) (andE2 contract))
        val sets = fwd (unf def_set_valued_cert [j])
                       (andE2 (fwd (unf def_class_function_cert [j]) cf))
        val uv = DefGen.fresh_var ()
        val u = EVar uv
        fun predicate y = ClassBound uv (And (In u I) (Eq (operation u) y))
        fun chosen y = CEps (predicate y)
        fun term y = app j (chosen y)
        fun preimage member =
          let
            val (y,_) = dest_in (concl member)
            val pred = predicate y
            val choice = Thm.EpsChoiceAx pred
            val wanted = #1 (dest_impl (concl choice))
            val nonempty = choose (representatives member) (fn w => fn info =>
              exI wanted w (andI (in_set (andE1 info)) info))
          in andE2 (fwd (kappa_iff (CKappa pred) (chosen y)) (use choice nonempty)) end
        fun inDom pre = subE (lift (gl_of pre) domIncludes) (andE1 pre)
        fun range member =
          let val pre = preimage member
              val (x,_) = dest_in (concl (andE1 pre))
              val setValue = use (allE sets [x]) (inDom pre)
          in subE (lift (gl_of member) imageBound) (inImage j I (andE1 pre) setValue) end
        fun distinct one two equal =
          let val p = preimage one and q = preimage two
              val (x,_) = dest_in (concl (andE1 p)) and (y,_) = dest_in (concl (andE1 q))
              val same = use (allE oneToOne [x,y]) (andI (andI (inDom p) (inDom q)) equal)
              val (out,_) = dest_in (concl one)
              val eqOutputs = transport (fn w => Eq out (operation w)) same
                                        (in_set (andE1 p)) (eqSym (andE2 p))
          in eqTrans eqOutputs (andE2 q) end
      in injection g D C term range distinct end)
  in use transfer (allI alpha (impI (impI bounded))) end

  (* Recover the input and the value from each member of a class function. *)
  val representedPair =
    let
      val F = EVar vF
      val pv = DefGen.fresh_var ()
      val p = EVar pv
      val cf = EInject (HPClassFunc F)
      val gl = [In p F,cf]
      val function = fwd (unf def_class_function_cert [F]) (hyp gl cf)
      val family = fwd (unf def_family_cert [F]) (andE1 function)
      val pure = andE2 (andE2 family)
      val parts = use (allE (fwd (unf def_pure_graph_cert [F]) pure) [p]) (hyp gl (In p F))
      val result = choose parts (fn a => fn second => choose second (fn b => fn info =>
        let
          val g = gl_of info
          val pairEq = andE2 (andE2 info)
          val member = rw pairEq (In (pr (a,b)) F) (hyp g (In p F))
          val dRule = elem def_big_domain_cert [F] a
          val inDom = bwd dRule (andI (andE1 info)
                         (exI (#2 (conjunction (rhs dRule))) b member))
          val setVa = use (allE (fwd (unf def_set_valued_cert [F]) (andE2 function)) [a]) inDom
          val eu = use (use (allE (fwd (unf def_has_concentrated_cert [F]) (andE1 family)) [a])
                              inDom) setVa
          val (_,unique) = TypeFormerModels.eu_parts eu
          val eval = TypeFormerModels.eval_at member unique (andE1 (andE2 info))
          val p1 = eqTrans (rw pairEq (Eq (CPr1 p) (CPr1 (pr (a,b)))) (eqRefl g (CPr1 p)))
                           (lift g (TypeFormerModels.pr1_pair a b))
          val usingValue = rw (eqSym eval) (Eq p (pr (a,app F a))) pairEq
        in rw (eqSym p1) (Eq p (pr (CPr1 p,app F (CPr1 p)))) usingValue end))
    in allI vF (impI (allI pv (impI result))) end

(* Dependent sum and product over a set of indices and set fibres. *)
val typeSizes =
  let
    val B = EVar vB and x = EVar vx
    val D = dom B
    val fibres = Fa vx (Impl (In x D) (Set (app B x)))
    val gl = [fibres, Set D]
    val element = DefGen.fresh_var () and index = DefGen.fresh_var ()
    val w = EVar element and i = EVar index
    fun rangeOf D expression =
      CKappa (ClassBound element (Ex index (And (In i D) (Eq (expression i) w))))
    fun fibre a = rangeOf (app B a) (fn b => pr (a,b))
    (* Distinct binders for the outer range: its index occurs inside fibre. *)
    val outer = DefGen.fresh_var () and ov = DefGen.fresh_var ()
    val family = CKappa (ClassBound ov (Ex outer
      (And (In (EVar outer) D) (Eq (fibre (EVar outer)) (EVar ov)))))
    fun reps class m = andE2 (fwd (kappa_iff class (#1 (dest_in (concl m)))) m)
    val av = DefGen.fresh_var ()
    val a = EVar av
    val ga = In a D :: gl
    val setOfFibre = allI av (impI (setOfRange
      (use (allE (hyp ga fibres) [a]) (hyp ga (In a D)))
      (fibre a) (fn b => pr (a,b)) (reps (fibre a))))
    val setFamily = setOfRange (hyp gl (Set D)) family fibre (reps family)
    val cover = EInject (CHUnion family)
    val setCover = use (allE thm_union_set_from_tarski [family]) setFamily
    val zv = DefGen.fresh_var ()
    val z = EVar zv
    val S = CSigma B
    val gz = In z S :: gl
    val member = hyp gz (In z S)
    val inCover = TypeFormerModels.sigma_elim member (fn info =>
      let
        val g = gl_of info
        val aIn = andE1 (andE2 info)
        val bIn = andE2 (andE2 info)
        val (a,_) = dest_in (concl aIn) and (b,_) = dest_in (concl bIn)
        val K = fibre a
        val setK = use (allE setOfFibre [a]) aIn
        val inFamily = kappa_iff family K
        val exK = #2 (conjunction (rhs inFamily))
        val kMember = bwd inFamily (andI setK (exI exK a (andI aIn (eqRefl g K))))
        val inK = kappa_iff K z
        val exZ = #2 (conjunction (rhs inK))
        val zMember = bwd inK (andI (in_set (lift g member))
                       (exI exZ b (andI bIn (eqSym (andE1 info)))))
        val intoUnion = elem def_unary_union_cert [family] z
        val ex = #2 (conjunction (rhs intoUnion))
      in bwd intoUnion (andI (in_set (lift g member)) (exI ex K (andI kMember zMember))) end)
    val hered = EqSubst.freshen (Thm.HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ()))
    val sigmaSet = use (allE hered [S,cover]) (andI (subI S cover zv inCover) setCover)
    val P = CPi B
    val power = EInject (CHPower S)
    val gp = In z P :: gl
    val (small,sub,_,_) = TypeFormerModels.pi_parts (hyp gp (In z P))
    val inPower = bwd (allE (EqSubst.freshen thm_in_power_iff) [S,z]) (andI small sub)
    val piSet = use (allE hered [P,power]) (andI (subI P power zv inPower)
                                                  (use (Thm.PowSetAx S) sigmaSet))
  in allI vB (impI (impI (andI sigmaSet piSet))) end

(* A typed operation on a set domain has a graph in Pi and satisfies beta. *)
val operationLambda =
  let
    val B = EVar vB and T = EVar vT and x = EVar vx
    val D = dom B
    val typed = Fa vx (Impl (In x D) (In (app T x) (app B x)))
    val gl = [typed,Set D]
    fun typedAt member = use (allE (hyp (gl_of member) typed) [#1 (dest_in (concl member))]) member
    fun opAt a = pr (a,app T a)
    val (graph,pairAt,decompose) = termGraph D (app T) (fn m => in_set (typedAt m))
    fun reps m =
      let val (p,_) = dest_in (concl m)
          val v = DefGen.fresh_var ()
          val target = Ex v (And (In (EVar v) D) (Eq (opAt (EVar v)) p))
      in choose (andE2 (fwd (kappa_iff graph p) m)) (fn w => fn info =>
           exI target w (andI (andE1 info) (eqSym (andE2 info)))) end
    val graphSet = setOfRange (hyp gl (Set D)) graph opAt reps
    val piRule = elem TypeFormerModels.def_pi_cert [B] graph
    val (_, constraints) = conjunction (rhs piRule)
    val (_, tail) = conjunction constraints
    val (total,single) = conjunction tail
    val z = EVar vz
    val gz = In z graph :: gl
    val member = hyp gz (In z graph)
    val inSigma = choose (andE2 (fwd (kappa_iff graph z) member)) (fn a => fn info =>
      let val aIn = andE1 info
          val pair = fwd (allE (EqSubst.freshen thm_sigma_pair) [B,a,app T a])
                         (andI aIn (typedAt aIn))
      in rw (eqSym (andE2 info)) (In z (CSigma B)) pair end)
    val sub = subI graph (CSigma B) vz inSigma
    val (arg,body) = dest_fora total
    val (premise,ex) = dest_impl body
    val gt = premise :: gl
    val input = hyp gt premise
    val totalProof = allI arg (impI (exI ex (app T (EVar arg)) (pairAt input)))
    val (p,r1) = dest_fora single
    val (q,r2) = dest_fora r1
    val (r,r3) = dest_fora r2
    val both = #1 (dest_impl r3)
    val h = hyp (both :: gl) both
    val same = eqTrans (andE2 (decompose (andE1 h))) (eqSym (andE2 (decompose (andE2 h))))
    val unique = allI p (allI q (allI r (impI same)))
    val piMember = bwd piRule (andI graphSet (andI sub (andI totalProof unique)))
    val gx = In x D :: gl
    val xIn = hyp gx (In x D)
    val beta = allI vx (impI (TypeFormerModels.eval_by_sv (pairAt xIn)
                                      (in_set (typedAt xIn)) (lift gx unique)))
    val f = EVar vf
    val target = Ex vf (And (In f (CPi B)) (Fa vx (Impl (In x D) (Eq (app f x) (app T x)))))
  in allI vB (allI vT (impI (impI (exI target graph (andI piMember beta))))) end

local
  val F = EVar vF and I = EVar vI
  val gl = [Set I]
  fun representatives m =
    andE2 (fwd (elem def_relational_image_cert [F,I] (#1 (dest_in (concl m)))) m)
  val cf = EInject (HPClassFunc F)
  val inRestriction = eRestrict (F,I)
  fun paired x = pr (x,app F x)
  fun restricted m =
    let val (p,_) = dest_in (concl m)
        val g = gl_of m
        val parts = andE2 (fwd (elem def_domain_restriction_cert [F,I] p) m)
        val pEq = use (allE (use (allE representedPair [F]) (hyp g cf)) [p]) (andE1 parts)
        val w = DefGen.fresh_var ()
        val ex = Ex w (And (In (EVar w) I) (Eq (paired (EVar w)) p))
    in exI ex (CPr1 p) (andI (andE2 parts) (eqSym pEq)) end
  fun inDomain m =
    let val (a,_) = dest_in (concl m)
        val fibres = andE2 (fwd (elem def_big_domain_cert [I] a) m)
        val w = DefGen.fresh_var ()
        val ex = Ex w (And (In (EVar w) I) (Eq (CPr1 (EVar w)) a))
    in choose fibres (fn b => fn member =>
         exI ex (pr (a,b)) (andI member (lift (gl_of member) (TypeFormerModels.pr1_pair a b)))) end
in
  val imageSet = allI vF (allI vI (impI
    (setOfRange (hyp gl (Set I)) (img F I) (app F) representatives)))
  val restrictionSet = allI vF (allI vI (impI (impI
    (setOfRange (hyp [Set I,cf] (Set I)) inRestriction paired restricted))))
  val domainSet = allI vI (impI (setOfRange (hyp gl (Set I)) (dom I) CPr1 inDomain))
end
in
(* The graph {(k, term(k)) : k in D} of a set-valued term on a class domain, with its class-function
   proof (used by types/m_type_corecursion.ML). *)
val classFunctionGraph = functionGraph
(* Construct the graph of a set-valued term on a set domain. *)
fun setFunctionGraph D term setD setAt =
  let
    val base = gl_of setD
    val {graph,cf,value,inDomain,fromDomain,...} = functionGraph base D term setAt
    fun pair x = pr (x,term x)
    fun reps m =
      let val (p,_) = dest_in (concl m)
          val v = DefGen.fresh_var ()
          val target = Ex v (And (In (EVar v) D) (Eq (pair (EVar v)) p))
      in choose (andE2 (fwd (kappa_iff graph p) m)) (fn x => fn info =>
        exI target x (andI (andE1 info) (eqSym (andE2 info)))) end
    val small = setOfRange setD graph pair reps
    val v = DefGen.fresh_var ()
    val x = EVar v
    fun inclusion A B move = subI A B v (move (hyp (In x A :: base) (In x A)))
  in {graph=graph, function=bwd (unf def_function_cert [graph]) (andI cf small),
      domain=eqI (inclusion (dom graph) D fromDomain) (inclusion D (dom graph) inDomain),
      value=value} end
val classFunctionMemberPair = representedPair
val thm_set_image = DefGen.verify "thm_set_image" imageSet;
val thm_set_restriction = DefGen.verify "thm_set_restriction" restrictionSet;
val thm_set_domain = DefGen.verify "thm_set_domain" domainSet;
val thm_dependent_type_sizes = DefGen.verify "thm_dependent_type_sizes" typeSizes;
(* [WHY] Operator 2026-12-10: beta stated with FamEq (def_family_equality) *)
val thm_operation_lambda =
  DefGen.verify "thm_operation_lambda"
    (EqSubst.fold_into
       (Fa vx (Impl (In (EVar vx) (dom (EVar vB)))
                    (Eq (app (EVar vf) (EVar vx)) (app (EVar vT) (EVar vx)))),
        fmFamEq (EVar vf, EVar vT, dom (EVar vB)))
       operationLambda);
end;
