(* Build an injection graph by comprehension from a set-valued expression on a
   class domain. The callbacks supply pedestal theorems for the range and injectivity. *)
use "mktd1/theories/union_from_tarski.mktd1";
use "mktd1/library/class_injections.ML";
use "mktd1/theories/cardinal_bounds.mktd1";
use "mktd1/theories/ordinal_comparison.mktd1";
use "mktd1/theories/class_function_graphs.mktd1";
use "mktd1/theories/injections.mktd1";
local
open GlobVar ThmWithPrf SeqKit SeqKit.Steps DunaevPairRules
fun dom t = EInject (CHDom t)
fun app f x = EInject (CHValOf (f,x))
fun img f t = EInject (CHImage (f,t))
fun afterWitness fm term =
  let val (v,body) = dest_ex fm
  in case Truth_Expression_subst (lo term) Nat.zero v body of
       SOME x => x | NONE => err "witness substitution" end
fun inImage f D hx setValue =
  let val (x,_) = dest_in (concl hx)
      val e = elem def_relational_image_cert [f,D] (app f x)
      val ex = #2 (dest_and (rhsOf e))
  in bwd e (andI setValue (exI ex x (andI hx (eqRefl (gl_of hx) (app f x))))) end


fun termGraph D term setValue =
  let
    val kv = DefGen.fresh_var () and pv = DefGen.fresh_var ()
    val k = EVar kv
    val graph = CKappa (ClassBound pv (Ex kv (And (In k D) (Eq (EVar pv) (pr (k,term k))))))
    fun pairAt member =
      let val (t,_) = dest_in (concl member)
          val p = pr (t,term t)
          val setP = pairIsSet (in_set member) (setValue member)
          val rule = kappa_iff graph p
          val ex = #2 (dest_and (rhsOf rule))
      in bwd rule (andI setP (exI ex t (andI member (eqRefl (gl_of member) p)))) end
    fun decompose member =
      let val (p,_) = dest_in (concl member)
          val (t,u) = pairParts p
          val reps = andE2 (fwd (kappa_iff graph p) member)
      in choose reps (fn w => fn info =>
           let val components = equalParts (andE2 info)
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
          val ex = #2 (dest_and (rhsOf rule))
      in bwd rule (andI (in_set member) (exI ex (term t) (pairAt member))) end
    fun fromDomain member =
      let val (t,_) = dest_in (concl member)
          val reps = andE2 (fwd (elem def_big_domain_cert [graph] t) member)
      in choose reps (fn _ => fn pair => andE1 (decompose pair)) end

    val evalRule = thm_eval_unique_pair
    val nv = DefGen.fresh_var ()
    val n = EVar nv
    val gn = In n D :: base
    val nD = hyp gn (In n D)
    val atN = allE evalRule [graph,n,term n]
    val unique = #2 (dest_and (#2 (dest_and (#1 (dest_impl (concl atN))))))
    val (zv,body) = dest_fora unique
    val hz = #1 (dest_impl body)
    val nValue = use atN (andI (pairAt nD) (andI (setAt nD)
                   (allI zv (impI (andE2 (decompose (hyp (hz :: gn) hz)))))))
    val values = allI nv (impI nValue)
    fun value member = use (allE values [#1 (dest_in (concl member))]) member

    val pure = unf def_pure_graph_cert [graph]
    val (pv0,body) = dest_fora (rhsOf pure)
    val (hp,ex) = dest_impl body
    val pg = hyp (hp :: base) hp
    val normalized = choose (andE2 (fwd (kappa_iff graph (EVar pv0)) pg)) (fn t => fn info =>
      exI ex t (exI (afterWitness ex t) (term t)
        (andI (in_set (andE1 info)) (andI (setAt (andE1 info)) (andE2 info)))))
    val pureGraph = bwd pure (allI pv0 (impI normalized))
    val singleRule = unf TypeFormerModels.def_single_valued_cert [graph]
    val (xv,r1) = dest_fora (rhsOf singleRule)
    val (yv,r2) = dest_fora r1
    val (zv,r3) = dest_fora r2
    val both = #1 (dest_impl r3)
    val h = hyp (both :: base) both
    val single = bwd singleRule (allI xv (allI yv (allI zv (impI
      (eqTrans (andE2 (decompose (andE1 h))) (eqSym (andE2 (decompose (andE2 h)))))))))
    val cf = use (use (allE (Mktd1Reader.theorem "lem_class_function_from_graph") [graph]) pureGraph) single

  in {graph=graph, cf=cf, value=value, inDomain=inDomain, fromDomain=fromDomain,
      pairAt=pairAt, decompose=decompose, pureGraph=pureGraph} end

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
  in use (use (use (use (allE (Mktd1Reader.theorem "lem_card_less_eq_from_injection") [graph,D,C]) cf)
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
      let val mapping = fwd (allE (Mktd1Reader.theorem "thm_class_map_by_image") [g,a,b]) (andE1 pair)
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
    val transfer = use (allE (Mktd1Reader.theorem "thm_set_by_ordinal_injection_bounds") [D,I]) setI
    val (alpha,rule) = dest_fora (#1 (dest_impl (concl transfer)))
    val C = EVar alpha
    val (isOrdinal,injects) = dest_impl rule
    val comparison = #1 (dest_impl injects)
    val context = comparison :: isOrdinal :: base
    val ex = fwd (unf def_card_lesseq_cert [I,C]) (hyp context comparison)
    val bounded = choose ex (fn j => fn contract =>
      let
        val g = gl_of contract
        val mapping = fwd (allE (Mktd1Reader.theorem "thm_class_map_by_image") [j,I,C]) (andE1 contract)
        val cf = andE1 (andE1 mapping)
        val domIncludes = eq_sub2 (andE2 (andE1 mapping))
        val imageBound = andE2 mapping
        val oneToOne = injective_values j (andE2 contract)
        val sets = fwd (unf def_set_valued_cert [j])
                       (andE2 (fwd (unf def_class_function_cert [j]) cf))
        val inON = use (allE (fwd (unf def_transitive_class_cert [on]) (Mktd1Reader.theorem "lem_ordinals_transitive")) [C])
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
            val least = use (allE (Mktd1Reader.theorem "lem_nonempty_ordinal_subclass_contains_intersection") [K]) ordinals
            val wanted = #1 (dest_impl (concl least))
            val nonempty = choose (representatives member) (fn w => fn info =>
              let
                val inC = valueInC (andE1 info)
                val value = app j w
                val rule = kappa_iff K value
                val ex = #2 (dest_and (#2 (dest_and (rhsOf rule))))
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

local
  val F = EVar vF and D = EVar vD
  val gl = [Set D]
  fun representatives m =
    andE2 (fwd (elem def_relational_image_cert [F,D] (#1 (dest_in (concl m)))) m)
  fun inDomain m =
    let val (a,_) = dest_in (concl m)
        val fibres = andE2 (fwd (elem def_big_domain_cert [D] a) m)
        val w = DefGen.fresh_var ()
        val ex = Ex w (And (In (EVar w) D) (Eq (CPr1 (EVar w)) a))
    in choose fibres (fn b => fn member =>
         exI ex (pr (a,b)) (andI member (lift (gl_of member) (firstOf (a, b))))) end
in
  val imageSet = allI vF (allI vD (impI
    (setOfRange (hyp gl (Set D)) (img F D) (app F) representatives)))
  val domainSet = allI vD (impI (setOfRange (hyp gl (Set D)) (dom D) CPr1 inDomain))
end

in
(* The graph {(k, term(k)) : k in D} of a set-valued term on a class domain, with its class-function
   proof (used by mktd1/library/m_type_unfolded_tree.ML). *)
val thm_card_less_eq_iff_injection_on_superdomain = DefGen.verify "thm_card_less_eq_iff_injection_on_superdomain" comparisonByExtension
val classFunctionGraph = functionGraph
val setOfRange = setOfRange   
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
val thm_set_image = DefGen.verify "thm_set_image" imageSet;
val thm_set_domain = DefGen.verify "thm_set_domain" domainSet;
end;

(* Classes of values of a term. The unfolded trees of m_type_unfolded_tree.ML and the recursion
   relation of w_type_recursion.ML are built from them. *)
structure TermRangeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules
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

(* k g f valueIn cancel, for an injection f of source into target: valueIn from u in source to f(u) in target, cancel from
   two members of source with the same value to their equality. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun app f x = EInject (CHValOf (f,x))
in
  fun withClassInjection source target comparison derive =
    let
      val existence = fwd (unf def_card_lesseq_cert [source,target]) comparison
      val fv = DefGen.fresh_var ()
      val f = EVar fv
    in exE_as fv existence (fn h =>
         let
           val g = h :: gl_of comparison
           val witness = hyp g h
           val mapping = fwd (allE (Mktd1Reader.theorem "thm_class_map_by_image") [f,source,target]) (andE1 witness)
           val domain = eq_sub2 (andE2 (andE1 mapping))
           val setValue = fwd (unf def_set_valued_cert [f])
             (andE2 (fwd (unf def_class_function_cert [f]) (andE1 (andE1 mapping))))
           val single = injective_values f (andE2 witness)
           fun inDomain m = subE (lift (gl_of m) domain) m
           fun valueIn m =
             let
               val u = #1 (dest_in (concl m))
               val result = app f u
               val ims = elem def_relational_image_cert [f,source] result
               val ex = case concl ims of EInject (HP (TpIff (_,EInject (HP (TpConj [_,e]))))) => e
                                        | _ => err "image membership"
               val valueSet = use (allE setValue [u]) (inDomain m)
               val member = bwd ims (andI valueSet (exI ex u (andI m (eqRefl (gl_of m) result))))
             in subE (lift (gl_of m) (andE2 mapping)) member end
           fun cancel u v same =
             use (allE single [#1 (dest_in (concl u)),#1 (dest_in (concl v))])
                 (andI (andI (inDomain u) (inDomain v)) same)
         in derive g (app f) valueIn cancel end)
    end
end;
