(* Build an injection graph by comprehension from a set-valued expression on a
   class domain. The callbacks supply pedestal theorems for the range and injectivity. *)
local
open GlobVar ThmWithPrf SeqKit
fun rhs th = case concl th of EInject (HP (TpIff (_,r))) => r | _ => err "equivalence"
fun conjunction fm = case fm of EInject (HP (TpConj [a,b])) => (a,b) | _ => err "conjunction"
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

    val pure = unf def_pure_graph_cert [graph]
    val (pv0,body) = dest_fora (rhs pure)
    val (hp,ex) = dest_impl body
    val pg = hyp (hp :: base) hp
    val normalized = choose (andE2 (fwd (kappa_iff graph (EVar pv0)) pg)) (fn t => fn info =>
      exI ex t (exI (afterWitness ex t) (term t)
        (andI (in_set (andE1 info)) (andI (setAt (andE1 info)) (andE2 info)))))
    val pureGraph = bwd pure (allI pv0 (impI normalized))
    val singleRule = unf TypeFormerModels.def_single_valued_cert [graph]
    val (xv,r1) = dest_fora (rhs singleRule)
    val (yv,r2) = dest_fora r1
    val (zv,r3) = dest_fora r2
    val both = #1 (dest_impl r3)
    val h = hyp (both :: base) both
    val single = bwd singleRule (allI xv (allI yv (allI zv (impI
      (eqTrans (andE2 (decompose (andE1 h))) (eqSym (andE2 (decompose (andE2 h)))))))))
    val cf = use (use (allE (Mktd1Reader.theorem "lem_class_function_from_graph") [graph]) pureGraph) single

  in {graph=graph, cf=cf, value=value, inDomain=inDomain, fromDomain=fromDomain,
      pairAt=pairAt, decompose=decompose, pureGraph=pureGraph} end

(* [WHY] #8448: the last step of every injection, proved once (it unfolded def_card_less_eq and
   def_class_map at each use: 32106 symbols, 58 times in MKTD1A_PROOF_REPETITIONS).
   G class function, Dom G = D, G[D] c= C, G injective  ==>  D <= C *)
val lem_card_less_eq_from_injection =
  let
    val (gv, dv, cv) = (DefGen.fresh_var (), DefGen.fresh_var (), DefGen.fresh_var ())
    val (G, D, C) = (EVar gv, EVar dv, EVar cv)
    val (cfF, domF, subF, injF) =
      (EInject (HPClassFunc G), Eq (dom G) D, Sub (img G D) C, EInject (HPInjective G))
    val g = [injF, subF, domF, cfF]
    val result = unf def_card_lesseq_cert [D,C]
    val mapping = bwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [G,D,C])
                      (andI (andI (hyp g cfF) (hyp g domF)) (hyp g subF))
    val body = bwd result (exI (rhs result) G (andI mapping (hyp g injF)))
  in DefGen.verify "lem_card_less_eq_from_injection"
       (allI gv (allI dv (allI cv (impI (impI (impI (impI body))))))) end

fun injectionCore base D C term range injective =
  let
    val {graph,cf,value,inDomain,fromDomain,...} =
      functionGraph base D term (fn m => in_set (range m))
    val nv = DefGen.fresh_var ()
    val n = EVar nv
    val nD = hyp (In n D :: base) (In n D)
    val v1 = DefGen.fresh_var ()
    val v2 = DefGen.fresh_var ()
    val condition = And (And (In (EVar v1) (dom graph)) (In (EVar v2) (dom graph)))
                        (Eq (EInject (CHValOf (graph,EVar v1))) (EInject (CHValOf (graph,EVar v2))))
    val hh = hyp (condition :: base) condition
    val one = fromDomain (andE1 (andE1 hh))
    val two = fromDomain (andE2 (andE1 hh))
    val termsEqual = eqTrans (eqSym (value one)) (eqTrans (andE2 hh) (value two))
    val inj = injective_from_values graph (allI v1 (allI v2 (impI (injective one two termsEqual))))

    val exactDomain = eqI (subI (dom graph) D nv (fromDomain (hyp (In n (dom graph) :: base) (In n (dom graph)))))
                          (subI D (dom graph) nv (inDomain nD))
    val im = img graph D
    val gn' = In n im :: base
    val reps = andE2 (fwd (elem def_relational_image_cert [graph,D] n) (hyp gn' (In n im)))
    val bounded = choose reps (fn _ => fn info =>
      let val m = andE1 info
          val eq = eqTrans (eqSym (value m)) (andE2 info)
      in rw eq (In n C) (range m) end)
  in use (use (use (use (allE (EqSubst.freshen lem_card_less_eq_from_injection) [graph,D,C]) cf)
                   exactDomain) (subI im C nv bounded)) inj end

(* D injects into C by the map u |-> term u.  range and injective are proved once, at fresh points, and
   enter the graph construction as two hypotheses: proof terms are trees, and the construction uses
   them several times, so nested injections would multiply them. *)
fun injection base D C term range injective =
  let
    val uv = DefGen.fresh_var () and wv = DefGen.fresh_var ()
    val u = EVar uv and w = EVar wv
    fun name m = #1 (dest_in (concl m))
    val ranges = allI uv (impI (range (hyp (In u D :: base) (In u D))))
    val g1 = In u D :: base
    val g2 = In w D :: g1
    val same = Eq (term u) (term w)
    val g3 = same :: g2
    val cancels = allI uv (allI wv (impI (impI (impI
      (injective (hyp g3 (In u D)) (hyp g3 (In w D)) (hyp g3 same))))))
    val R = concl ranges and I = concl cancels
    val g = I :: R :: base
    val core = injectionCore g D C term
      (fn m => use (allE (lift (gl_of m) (hyp g R)) [name m]) m)
      (fn one => fn two => fn eq =>
        let fun at th = lift (gl_of eq) th
        in use (use (use (allE (at (hyp g I)) [name one,name two]) (at one)) (at two)) eq end)
  in use (use (impI (impI core)) ranges) cancels end

val comparisonByExtension =
  let
    val a = EVar vA and b = EVar vB and f = EVar vF
    val extended = Ex vF (And (And (And (EInject (HPClassFunc f)) (Sub a (dom f)))
                                       (Sub (img f a) b)) (EInject (HPInjective f)))
    val le = EInject (HPLessEq (a,b))
    val order = unf def_card_lesseq_cert [a,b]
    val forward = choose (fwd order (hyp [le] le)) (fn g => fn pair =>
      let val mapping = fwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [g,a,b]) (andE1 pair)
          val facts = andE1 mapping
      in exI extended g (andI (andI (andI (andE1 facts) (eq_sub2 (andE2 facts))) (andE2 mapping))
                              (andE2 pair)) end)
    val reverse = choose (hyp [extended] extended) (fn g => fn contract =>
      let val base = gl_of contract
          val bounds = andE1 contract
          val domain = andE2 (andE1 bounds)
          val range = andE2 bounds
          val cf = andE1 (andE1 bounds)
          val sets = fwd (unf def_set_valued_cert [g]) (andE2 (fwd (unf def_class_function_cert [g]) cf))
          val oneToOne = injective_values g (andE2 contract)
          fun inDom m = subE (lift (gl_of m) domain) m
          fun image m =
            let val x = #1 (dest_in (concl m))
                val setValue = use (allE (lift (gl_of m) sets) [x]) (inDom m)
            in subE (lift (gl_of m) range) (inImage g a m setValue) end
          fun equal m n eq =
            use (allE (lift (gl_of eq) oneToOne) [#1 (dest_in (concl m)),#1 (dest_in (concl n))])
                (andI (andI (inDom m) (inDom n)) eq)
      in injection base a b (app g) image equal end)
  in allI vA (allI vB (DefGen.iff_intro (impI forward) (impI reverse))) end

(* If every member of D occurs among the values of operation on I, then D is a set. For
   an injection j of I into an ordinal, let y in D have the code
     Inter({v in ON | exists u. u in I /\ operation(u) = y /\ j(u) = v}),
   the least ordinal j(u) of a preimage u of y. The code determines y, so D injects into the same ordinal.
   [WHY] #8603: the code is a defined term. A preimage chosen by epsilon brought axm_global_choice
   into every theorem on images, transfinite recursion and ordinal arithmetic. *)
(* representatives proves, for each y in D, an existential over x with
   x in I and operation(x) = y. Its binder may be chosen by the caller. *)
fun setOfRange setI D operation representatives =
  let
    val I = case concl setI of EInject h => valOf (destHPSet h) | _ => err "set domain"
    val base = gl_of setI
    val transfer = use (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_set_by_ordinal_injection_bounds")) [D,I]) setI
    val (alpha,rule) = dest_fora (#1 (dest_impl (concl transfer)))
    val C = EVar alpha
    val (isOrdinal,injects) = dest_impl rule
    val comparison = #1 (dest_impl injects)
    val context = comparison :: isOrdinal :: base
    val ex = fwd (unf def_card_lesseq_cert [I,C]) (hyp context comparison)
    val bounded = choose ex (fn j => fn contract =>
      let
        val g = gl_of contract
        val mapping = fwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [j,I,C]) (andE1 contract)
        val cf = andE1 (andE1 mapping)
        val domIncludes = eq_sub2 (andE2 (andE1 mapping))
        val imageBound = andE2 mapping
        val oneToOne = injective_values j (andE2 contract)
        val sets = fwd (unf def_set_valued_cert [j])
                       (andE2 (fwd (unf def_class_function_cert [j]) cf))
        val inON = use (allE (fwd (unf def_transitive_class_cert [on]) thm_on_is_transitive) [C])
                       (hyp context isOrdinal)
        val uv = DefGen.fresh_var () and vv = DefGen.fresh_var ()
        val u = EVar uv
        fun codes y = CKappa (ClassBound vv (And (In (EVar vv) on)
          (Ex uv (And (In u I) (And (Eq (operation u) y) (Eq (app j u) (EVar vv)))))))
        fun term y = EInject (CHInter (codes y))
        fun inDom m = subE (lift (gl_of m) domIncludes) m
        fun valueInC m =
          let val (x,_) = dest_in (concl m)
          in subE (lift (gl_of m) imageBound)
                  (inImage j I m (use (allE (lift (gl_of m) sets) [x]) (inDom m))) end
        (* gl |- y in D  ==>  gl |- exists u. u in I /\ operation(u) = y /\ j(u) = term(y) *)
        fun preimage member =
          let
            val (y,_) = dest_in (concl member)
            val K = codes y
            val zv = DefGen.fresh_var ()
            val z = EVar zv
            val gz = In z K :: gl_of member
            val ordinals = subI K on zv (andE1 (andE2 (fwd (kappa_iff K z) (hyp gz (In z K)))))
            val least = use (allE (EqSubst.freshen lem_nonempty_ordinal_subclass_contains_intersection) [K]) ordinals
            val wanted = #1 (dest_impl (concl least))
            val nonempty = choose (representatives member) (fn w => fn info =>
              let
                val inC = valueInC (andE1 info)
                val value = app j w
                val rule = kappa_iff K value
                val ex = #2 (conjunction (#2 (conjunction (rhs rule))))
              in exI wanted value (bwd rule (andI (in_set inC) (andI (subE (lift (gl_of info) inON) inC)
                   (exI ex w (andI (andE1 info) (andI (andE2 info) (eqRefl (gl_of info) value))))))) end)
          in andE2 (andE2 (fwd (kappa_iff K (term y)) (use least nonempty))) end
        fun range member =
          choose (preimage member) (fn _ => fn info =>
            rw (andE2 (andE2 info)) (In (term (#1 (dest_in (concl member)))) C) (valueInC (andE1 info)))
        fun distinct one two equal =
          choose (preimage one) (fn x => fn first =>
            choose (lift (gl_of first) (preimage two)) (fn y => fn second =>
              let
                val g = gl_of second
                val p = lift g first
                val values = eqTrans (andE2 (andE2 p)) (eqTrans (lift g equal) (eqSym (andE2 (andE2 second))))
                val same = use (allE (lift g oneToOne) [x,y])
                             (andI (andI (inDom (andE1 p)) (inDom (andE1 second))) values)
                val (out,_) = dest_in (concl one)
                val eqOutputs = transport (fn w => Eq out (operation w)) same
                                          (in_set (andE1 p)) (eqSym (andE1 (andE2 p)))
              in eqTrans eqOutputs (andE1 (andE2 second)) end))
      in injection g D C term range distinct end)
  in use transfer (allI alpha (impI (impI bounded))) end

  (* Recover the input and the value from each member of a class function.
     [WHY] #8448: named, so its uses (set_images, card_order_choice, von_neumann_stages,
     successor_recursion_approximation) cite it instead of copying its derivation. *)
  val representedPair = DefGen.verify "lem_class_function_member_pair" (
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
    in allI vF (impI (allI pv (impI result))) end)

(* Dependent sum and product over a set of indices and set fibres. *)
val typeSizes =
  let
    val B = EVar vF
    val D = dom B
    val fibres = EInject (HPSetValued B)
    val gl = [fibres, Set D]
    val fibreSets = fwd (unf def_set_valued_cert [B]) (hyp gl fibres)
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
      (use (allE fibreSets [a]) (hyp ga (In a D)))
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
    val hered = EqSubst.freshen (HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ()))
    val sigmaSet = use (allE hered [S,cover]) (andI (subI S cover zv inCover) setCover)
    val P = CPi B
    val power = EInject (CHPower S)
    val gp = In z P :: gl
    val (small,sub,_,_) = TypeFormerModels.pi_parts (hyp gp (In z P))
    val inPower = bwd (allE (EqSubst.freshen thm_in_power_iff) [S,z]) (andI small sub)
    val piSet = use (allE hered [P,power]) (andI (subI P power zv inPower)
                                                  (use (PowSetAx S) sigmaSet))
  in allI vF (impI (impI (andI sigmaSet piSet))) end

local
  val F = EVar vF and D = EVar vD
  val gl = [Set D]
  fun representatives m =
    andE2 (fwd (elem def_relational_image_cert [F,D] (#1 (dest_in (concl m)))) m)
  val cf = EInject (HPClassFunc F)
  val inRestriction = eRestrict (F,D)
  fun paired x = pr (x,app F x)
  fun restricted m =
    let val (p,_) = dest_in (concl m)
        val g = gl_of m
        val parts = andE2 (fwd (elem def_domain_restriction_cert [F,D] p) m)
        val pEq = use (allE (use (allE representedPair [F]) (hyp g cf)) [p]) (andE1 parts)
        val w = DefGen.fresh_var ()
        val ex = Ex w (And (In (EVar w) D) (Eq (paired (EVar w)) p))
    in exI ex (CPr1 p) (andI (andE2 parts) (eqSym pEq)) end
  fun inDomain m =
    let val (a,_) = dest_in (concl m)
        val fibres = andE2 (fwd (elem def_big_domain_cert [D] a) m)
        val w = DefGen.fresh_var ()
        val ex = Ex w (And (In (EVar w) D) (Eq (CPr1 (EVar w)) a))
    in choose fibres (fn b => fn member =>
         exI ex (pr (a,b)) (andI member (lift (gl_of member) (TypeFormerModels.pr1_pair a b)))) end
in
  val imageSet = allI vF (allI vD (impI
    (setOfRange (hyp gl (Set D)) (img F D) (app F) representatives)))
  val restrictionSet = allI vF (allI vD (impI (impI
    (setOfRange (hyp [Set D,cf] (Set D)) inRestriction paired restricted))))
  val domainSet = allI vD (impI (setOfRange (hyp gl (Set D)) (dom D) CPr1 inDomain))
end

(* Implementation-independent characterization of Pi(B):
     forall B f. f in Pi(B) <-> ((f function) /\ FamIn(f, B)) *)
fun fold_forall_pred cert args v thImp =
  let
    val u = unf cert args
    val (uv, _) = dest_fora (rhs u)
  in
    bwd u (allI uv (allE (allI v thImp) [EVar uv]))
  end
fun dest_pair p = case p of EInject h => valOf (destCHOPair h) | _ => err "ordered pair"

val piCharacterization =
  let
    val B = EVar vF and f = EVar vf
    val D = dom B
    val sigmaPair = EqSubst.freshen thm_sigma_pair
    val piApp = EqSubst.freshen thm_pi_app
    val pairInj = EqSubst.freshen thm_dunaev_opair_injective
    val lhsFm = In f (CPi B)
    val rhsFm = And (EInject (HPFunc f)) (fmFamIn (f, B))
    (* (=>) f in Pi(B) -> rhsFm *)
    val toRhs =
      let
        val g0 = [lhsFm]
        val hPi = hyp g0 lhsFm
        val (small, subS, tot, sv) = TypeFormerModels.pi_parts hPi
        val xv = DefGen.fresh_var ()
        val ex = EVar xv
        (* FamInOver(f, B, Dom(B)) *)
        val famInOver =
          let
            val gx = In ex D :: g0
            val appAt = use (allE (lift gx piApp) [B, f, ex]) (andI (lift gx hPi) (hyp gx (In ex D)))
          in
            fold_forall_pred def_family_membership_over_cert [f,B,D] xv (impI (andE2 appAt))
          end
        (* Dom(f) = Dom(B) *)
        val subDom1 =
          let
            val gx = In ex (dom f) :: g0
            val exY = andE2 (fwd (elem def_big_domain_cert [f] ex) (hyp gx (In ex (dom f))))
            val inD = choose exY (fn y => fn hxy =>
              andE1 (bwd (allE sigmaPair [B, ex, y]) (subE (lift (gl_of hxy) subS) hxy)))
          in
            subI (dom f) D xv inD
          end
        val subDom2 =
          let
            val gx = In ex D :: g0
            val hxD = hyp gx (In ex D)
            val appAt = use (allE (lift gx piApp) [B, f, ex]) (andI (lift gx hPi) hxD)
            val dRule = elem def_big_domain_cert [f] ex
            val exFm = #2 (conjunction (rhs dRule))
          in
            subI D (dom f) xv (bwd dRule (andI (in_set hxD) (exI exFm (app f ex) (andE1 appAt))))
          end
        val domEq = eqI subDom1 subDom2
        (* f function *)
        val pureRule = unf def_pure_graph_cert [f]
        val (pv, pureBody) = dest_fora (rhs pureRule)
        val (hpIn, pureEx) = dest_impl pureBody
        val pureProof =
          let
            val gp = hpIn :: g0
            val hpS = subE (lift gp subS) (hyp gp hpIn)
            val norm = TypeFormerModels.sigma_elim hpS (fn info =>
              let
                val aIn = andE1 (andE2 info) and bIn = andE2 (andE2 info)
                val (a, _) = dest_in (concl aIn) and (b, _) = dest_in (concl bIn)
              in
                exI pureEx a (exI (afterWitness pureEx a) b
                  (andI (in_set aIn) (andI (in_set bIn) (andE1 info))))
              end)
          in
            bwd pureRule (allI pv (impI norm))
          end
        val svRule = unf def_set_valued_cert [f]
        val (svx, svBody) = dest_fora (rhs svRule)
        val xsv = EVar svx
        val svPrem = #1 (dest_impl svBody)
        val gsv = svPrem :: g0
        val xsvD = rw (lift gsv domEq) (In xsv D) (hyp gsv svPrem)
        val fxInB = andE2 (use (allE (lift gsv piApp) [B, f, xsv]) (andI (lift gsv hPi) xsvD))
        val setFx = in_set fxInB
        val setValued = bwd svRule (allI svx (impI setFx))
        val concRule = unf def_has_concentrated_cert [f]
        val (cvx, concBody1) = dest_fora (rhs concRule)
        val (cPrem1, concBody2) = dest_impl concBody1
        val (cPrem2, euFm) = dest_impl concBody2
        val (yv, phi) =
          case euFm of
              EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), p))))) => (v, p)
            | _ => err "piCharacterization: ExistsUnique"
        val uDef = Thm.BinderDef "def_exists_unique" yv phi []
        val other = DefGen.fresh_var ()
        val amoDef = Thm.BinderDef "def_at_most_one" yv phi [other]
        val amoPrem = #1 (dest_impl (#2 (dest_fora (#2 (dest_fora (rhs amoDef))))))
        val gc = cPrem2 :: cPrem1 :: g0
        val xcD = rw (lift gc domEq) (In (EVar cvx) D) (hyp gc cPrem1)
        val pairFx = andE1 (use (allE (lift gc piApp) [B, f, EVar cvx]) (andI (lift gc hPi) xcD))
        val gamo = amoPrem :: gc
        val hamo = hyp gamo amoPrem
        val eqY = use (allE (lift gamo sv) [EVar cvx, EVar yv, EVar other])
                    (andI (andE1 hamo) (andE2 hamo))
        val amoTh = bwd (lift gc amoDef) (allI yv (allI other (impI eqY)))
        val concTh = bwd concRule (allI cvx (impI (impI (bwd (lift gc uDef) (andI (exI (Ex yv phi) (app f (EVar cvx)) pairFx) amoTh)))))
        val flatRule = unf def_flat_cert [f]
        val (fvx, flatBody1) = dest_fora (rhs flatRule)
        val (fPrem1, flatBody2) = dest_impl flatBody1
        val (fPrem2, flatConcl) = dest_impl flatBody2
        val gf = fPrem2 :: fPrem1 :: g0
        val xfD = rw (lift gf domEq) (In (EVar fvx) D) (hyp gf fPrem1)
        val setFvx = in_set (andE2 (use (allE (lift gf piApp) [B, f, EVar fvx]) (andI (lift gf hPi) xfD)))
        val notSet = fwd (allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [app f (EVar fvx)]) (hyp gf fPrem2)
        val flatTh = bwd flatRule (allI fvx (impI (impI (botE (negE notSet setFvx) flatConcl))))
        val famF = bwd (unf def_family_cert [f]) (andI concTh (andI flatTh pureProof))
        val cfF = bwd (unf def_class_function_cert [f]) (andI famF setValued)
        val funcF = bwd (unf def_function_cert [f]) (andI cfF small)
      in
        impI (andI funcF
          (TypeFormerModels.family_intro TypeFormerModels.family_membership (f, B) domEq famInOver))
      end
    (* (<=) rhsFm -> f in Pi(B) *)
    val toLhs =
      let
        val g0 = [rhsFm]
        val hR = hyp g0 rhsFm
        val fnParts = fwd (unf def_function_cert [f]) (andE1 hR)
        val cfF = andE1 fnParts and small = andE2 fnParts
        val (domEq, famInOver) =
          TypeFormerModels.family_parts TypeFormerModels.family_membership (f, B) (andE2 hR)
        val famIn = fwd (unf def_family_membership_over_cert [f,B,D]) famInOver
        val pureF = andE2 (andE2 (fwd (unf def_family_cert [f])
                      (andE1 (fwd (unf def_class_function_cert [f]) cfF))))
        val piRule = elem TypeFormerModels.def_pi_cert [B] f
        val (_, constraints) = conjunction (rhs piRule)
        val (_, tail) = conjunction constraints
        val (totalFm, singleFm) = conjunction tail
        (* f c= Sigma(B) *)
        val zv = DefGen.fresh_var ()
        val ez = EVar zv
        val gz = In ez f :: g0
        val hzIn = hyp gz (In ez f)
        val zPairEq = use (allE (use (allE representedPair [f]) (lift gz cfF)) [ez]) hzIn
        val k = CPr1 ez
        val pairIn = rw zPairEq (In (pr (k, app f k)) f) hzIn
        val kInDom = TypeFormerModels.pure_comps (lift gz pureF) pairIn (fn g1 => fn kSet => fn _ =>
          let val dr = elem def_big_domain_cert [f] k
              val ex = #2 (conjunction (rhs dr))
          in bwd dr (andI kSet (exI ex (app f k) (lift g1 pairIn))) end)
        val kInD = rw (lift gz domEq) (In k D) kInDom
        val fkInB = use (allE (lift gz famIn) [k]) kInD
        val pairSigma = fwd (allE sigmaPair [B, k, app f k]) (andI kInD fkInB)
        val subS = subI f (CSigma B) zv (rw (eqSym zPairEq) (In ez (CSigma B)) pairSigma)
        (* TotalOn *)
        val (tv, tBody) = dest_fora totalFm
        val (tPrem, tEx) = dest_impl tBody
        val gt = tPrem :: g0
        val inDomF = rw (eqSym (lift gt domEq)) (In (EVar tv) (dom f)) (hyp gt tPrem)
        val totTh = allI tv (impI (choose (andE2 (fwd (elem def_big_domain_cert [f] (EVar tv)) inDomF))
                      (fn y => fn hxy => exI tEx y hxy)))
        (* isSingleValued *)
        val (p1, r1) = dest_fora singleFm
        val (q1, r2) = dest_fora r1
        val (s1, r3) = dest_fora r2
        val bothFm = #1 (dest_impl r3)
        val gs = bothFm :: g0
        val hboth = hyp gs bothFm
        fun valFromPair hxy =
          let
            val (pxy, _) = dest_in (concl hxy)
            val (xx, yy) = dest_pair pxy
            val eqRep = use (allE (use (allE representedPair [f]) (lift gs cfF)) [pxy]) hxy
            val comps = use (allE pairInj [xx, yy, CPr1 pxy, app f (CPr1 pxy)]) eqRep
            val p1Eq = lift gs (TypeFormerModels.pr1_pair xx yy)
          in
            rw p1Eq (Eq yy (app f xx)) (andE2 comps)
          end
        val svTh = allI p1 (allI q1 (allI s1 (impI (eqTrans (valFromPair (andE1 hboth))
                                                            (eqSym (valFromPair (andE2 hboth)))))))
      in
        impI (bwd piRule (andI small (andI subS (andI totTh svTh))))
      end
  in
    allI vF (allI vf (DefGen.iff_intro toRhs toLhs))
  end

val piCharacterization = DefGen.verify "thm_dependent_product_characterization" piCharacterization

(* forall B f g. ((f in Pi(B) /\ g in Pi(B)) /\ FamEq(f, g)) -> f = g: members of Pi(B) are families. *)
val piExtensionality =
  let
    val B = EVar vF and f = EVar vf and g = EVar vg
    val fm = And (And (In f (CPi B)) (In g (CPi B))) (fmFamEq (f, g))
    val h = hyp [fm] fm
    fun family t inPi =
      let
        val function = andE1 (fwd (allE piCharacterization [B, t]) inPi)
        val classFunction = andE1 (fwd (unf def_function_cert [t]) function)
      in andE1 (fwd (unf def_class_function_cert [t]) classFunction) end
    val equal = use (use (use (allE thm_family_ext [f, g]) (family f (andE1 (andE1 h))))
                         (family g (andE2 (andE1 h)))) (andE2 h)
  in
    allI vF (allI vf (allI vg (impI equal)))
  end

val piExtensionality = DefGen.verify "thm_dependent_product_extensionality" piExtensionality

(* Unique Pi-abstraction of a class function on a set domain:
     forall B F. (((F class-function /\ Dom(B) set) /\ (Dom(B) c= Dom(F) /\ FamInOver(F, B, Dom(B))))
                  -> exists! f. (f in Pi(B) /\ FamEqOver(f, F, Dom(B)))) *)
val piFunctionAbstraction =
  let
    val B = EVar vG and F = EVar vF and f = EVar vf
    val D = dom B
    val cfF = EInject (HPClassFunc F)
    val hypFm = And (And cfF (Set D)) (And (Sub D (dom F)) (fmFamInOver (F, B, D)))
    val g0 = [hypFm]
    val h0 = hyp g0 hypFm
    val hCF = andE1 (andE1 h0)
    val hSetD = andE2 (andE1 h0)
    val hSub = andE1 (andE2 h0)
    val hFamIn = fwd (unf def_family_membership_over_cert [F,B,D]) (andE2 (andE2 h0))
    val r = eRestrict (F, D)
    val rSet = use (use (allE restrictionSet [F, D]) hCF) hSetD
    val sigmaPair = EqSubst.freshen thm_sigma_pair
    val pairInj = EqSubst.freshen thm_dunaev_opair_injective
    val piExt = EqSubst.freshen piExtensionality
    val piRule = elem TypeFormerModels.def_pi_cert [B] r
    val (_, constraints) = conjunction (rhs piRule)
    val (_, tail) = conjunction constraints
    val (totalFm, singleFm) = conjunction tail
    (* r c= Sigma(B) *)
    val zv = DefGen.fresh_var ()
    val ez = EVar zv
    val gz = In ez r :: g0
    val rParts = andE2 (fwd (elem def_domain_restriction_cert [F, D] ez) (hyp gz (In ez r)))
    val zEq = use (allE (use (allE representedPair [F]) (lift gz hCF)) [ez]) (andE1 rParts)
    val k = CPr1 ez
    val pairSigma = fwd (allE sigmaPair [B, k, app F k])
                      (andI (andE2 rParts) (use (allE (lift gz hFamIn) [k]) (andE2 rParts)))
    val subS = subI r (CSigma B) zv (rw (eqSym zEq) (In ez (CSigma B)) pairSigma)
    (* TotalOn(r, D) *)
    val (tv, tBody) = dest_fora totalFm
    val (tPrem, tEx) = dest_impl tBody
    val gt = tPrem :: g0
    val xD = hyp gt tPrem
    val xDomF = subE (lift gt hSub) xD
    val exY = andE2 (fwd (elem def_big_domain_cert [F] (EVar tv)) xDomF)
    val totTh = allI tv (impI (choose exY (fn y => fn hxy =>
      let
        val g1 = gl_of hxy
        val pxy = pr (EVar tv, y)
        val p1Eq = lift g1 (TypeFormerModels.pr1_pair (EVar tv) y)
        val prInD = rw (eqSym p1Eq) (In (CPr1 pxy) D) (lift g1 xD)
        val inR = bwd (elem def_domain_restriction_cert [F, D] pxy)
                    (andI (in_set hxy) (andI hxy prInD))
      in exI tEx y inR end)))
    (* isSingleValued(r) *)
    val (p1, r1) = dest_fora singleFm
    val (q1, r2) = dest_fora r1
    val (s1, r3) = dest_fora r2
    val bothFm = #1 (dest_impl r3)
    val gs = bothFm :: g0
    val hboth = hyp gs bothFm
    fun valInF hxyR =
      let
        val (pxy, _) = dest_in (concl hxyR)
        val (xx, yy) = dest_pair pxy
        val hxyF = andE1 (andE2 (fwd (elem def_domain_restriction_cert [F, D] pxy) hxyR))
        val eqRep = use (allE (use (allE representedPair [F]) (lift gs hCF)) [pxy]) hxyF
        val comps = use (allE pairInj [xx, yy, CPr1 pxy, app F (CPr1 pxy)]) eqRep
        val p1Eq = lift gs (TypeFormerModels.pr1_pair xx yy)
      in
        rw p1Eq (Eq yy (app F xx)) (andE2 comps)
      end
    val svTh = allI p1 (allI q1 (allI s1 (impI (eqTrans (valInF (andE1 hboth))
                                                        (eqSym (valInF (andE2 hboth)))))))
    val rInPi = bwd piRule (andI rSet (andI subS (andI totTh svTh)))
    (* FamEqOver(r, F, D) *)
    val xv = DefGen.fresh_var ()
    val ex = EVar xv
    val gx = In ex D :: g0
    val hxD = hyp gx (In ex D)
    val xDomF2 = subE (lift gx hSub) hxD
    val exY2 = andE2 (fwd (elem def_big_domain_cert [F] ex) xDomF2)
    val eqAtX = choose exY2 (fn y => fn hxyF =>
      let
        val g1 = gl_of hxyF
        val pxy = pr (ex, y)
        val p1Eq = lift g1 (TypeFormerModels.pr1_pair ex y)
        val prInD = rw (eqSym p1Eq) (In (CPr1 pxy) D) (lift g1 hxD)
        val hxyR = bwd (elem def_domain_restriction_cert [F, D] pxy)
                     (andI (in_set hxyF) (andI hxyF prInD))
        val eqRep = use (allE (use (allE representedPair [F]) (lift g1 hCF)) [pxy]) hxyF
        val comps = use (allE pairInj [ex, y, CPr1 pxy, app F (CPr1 pxy)]) eqRep
        val yEqFx = rw p1Eq (Eq y (app F ex)) (andE2 comps)
        val ySet = in_set (rw (eqSym yEqFx) (In y (app B ex))
                     (use (allE (lift g1 hFamIn) [ex]) (lift g1 hxD)))
        val rxEqY = TypeFormerModels.eval_by_sv hxyR ySet (lift g1 svTh)
      in
        eqTrans rxEqY yEqFx
      end)
    val rFamEq = fold_forall_pred def_family_equality_over_cert [r, F, D] xv (impI eqAtX)
    val phi = And (In f (CPi B)) (fmFamEqOver (f, F, D))
    val exTh = exI (Ex vf phi) r (andI rInPi rFamEq)
    (* Uniqueness: AtMostOne f. phi *)
    val gv = vg
    val g = EVar gv
    val amoDef = Thm.BinderDef "def_at_most_one" vf phi [gv]
    val amoPrem = #1 (dest_impl (#2 (dest_fora (#2 (dest_fora (rhs amoDef))))))
    val ga = amoPrem :: g0
    val ha = hyp ga amoPrem
    val pf = andE1 ha
    val pg = andE2 ha
    val famF = fwd (unf def_family_equality_over_cert [f, F, D]) (andE2 pf)
    val famG = fwd (unf def_family_equality_over_cert [g, F, D]) (andE2 pg)
    val uv = DefGen.fresh_var ()
    val eu = EVar uv
    fun domainOf h inPi = #1 (TypeFormerModels.family_parts TypeFormerModels.family_membership (h, B)
      (andE2 (fwd (allE (EqSubst.freshen piCharacterization) [B,h]) inPi)))
    val domF = domainOf f (andE1 pf)
    val domG = domainOf g (andE1 pg)
    val gu = In eu (dom g) :: ga
    val huD = rw (lift gu domG) (In eu D) (hyp gu (In eu (dom g)))
    val fgAtU = eqTrans (use (allE (lift gu famF) [eu]) huD)
                        (eqSym (use (allE (lift gu famG) [eu]) huD))
    val famFG = TypeFormerModels.family_intro TypeFormerModels.family_equality (f, g) (eqTrans domF (eqSym domG))
      (fold_forall_pred def_family_equality_over_cert [f,g,dom g] uv (impI fgAtU))
    val fgEq = use (allE (lift ga piExt) [B, f, g]) (andI (andI (andE1 pf) (andE1 pg)) famFG)
    val amoTh = bwd (lift g0 amoDef) (allI vf (allI gv (impI fgEq)))
    val euDef = lift g0 (Thm.BinderDef "def_exists_unique" vf phi [])
  in
    allI vG (allI vF (impI (bwd euDef (andI exTh amoTh))))
  end
in
(* The graph {(k, term(k)) : k in D} of a set-valued term on a class domain, with its class-function
   proof (used by mktd1/library/m_type_corecursion.ML). *)
val thm_card_less_eq_iff_injection_on_superdomain = DefGen.verify "thm_card_less_eq_iff_injection_on_superdomain" comparisonByExtension
val classFunctionGraph = functionGraph
val setOfRange = setOfRange   (* used by mktd1/library/von_neumann_stages.ML *)
val classInjectionGraph = injection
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
val thm_dependent_product_characterization = piCharacterization;
val thm_dependent_product_extensionality = piExtensionality;
val thm_dependent_product_abstraction =
  DefGen.verify "thm_dependent_product_abstraction" piFunctionAbstraction;
end;

(* Classes of values of a term. The unfolded trees of m_type_corecursion.ML and the recursion
   relation of w_type_recursion.ML are built from them. *)
structure TermRangeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit
  fun part sel th = case concl th of EInject (HP (TpIff (_, EInject (HP (TpConj [a,b]))))) => sel (a,b) | _ => err "TermRangeKit"
in
  (* {u | exists v. v in I /\ f(v) = u} *)
  fun rangeClass I f =
    let val uv = DefGen.fresh_var () and vv = DefGen.fresh_var ()
    in CKappa (ClassBound uv (Ex vv (And (In (EVar vv) I) (Eq (f (EVar vv)) (EVar uv))))) end
  (* gl |- z in {u | exists v. P}  ==>  gl |- exists v. P[z/u] *)
  fun unpack K m = andE2 (fwd (kappa_iff K (#1 (dest_in (concl m)))) m)
  (* gl |- I set  ==>  gl |- {f(v) : v in I} set *)
  fun rangeSet setI K f = setOfRange setI K f (unpack K)
  (* gl |- z set,  gl |- v in I,  gl |- f(v) = z  ==>  gl |- z in {f(v) : v in I} *)
  fun intoRange K setZ m eq =
    let val rule = kappa_iff K (case concl setZ of EInject h => valOf (destHPSet h) | _ => err "intoRange")
    in bwd rule (andI setZ (exI (part #2 rule) (#1 (dest_in (concl m))) (andI m eq))) end
  (* the same for z = f(v) *)
  fun valueInRange K setZ m =
    intoRange K setZ m (eqRefl (gl_of setZ) (case concl setZ of EInject h => valOf (destHPSet h) | _ => err "valueInRange"))
  (* gl |- exists x. (p(x) in C)  ==>  gl |- p(eps x. p(x) in C) in C, for the bound class pred *)
  fun chooseMember pred ex =
    let val choice = EpsChoiceAx pred
        val wanted = #1 (dest_impl (concl choice))
        val v = DefGen.fresh_var ()
        val nonempty = exE_as v ex (fn h =>
          let val th = hyp (h :: gl_of ex) h in exI wanted (EVar v) (andI (andE1 th) (andE2 th)) end)
    in andE2 (fwd (kappa_iff (CKappa pred) (CEps pred)) (use choice nonempty)) end
end
end;
