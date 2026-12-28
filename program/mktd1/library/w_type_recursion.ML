(**
  program/mktd1/library/w_type_recursion.ML

  Recursion on the MKTD1A W-type (GitLab #8126): every algebra a on a class X,
      a((x, k)) in X  for x in Dom(B) and k in Arrow(B(x), X),
  has exactly one homomorphism H from WType(B) on the class WType(B): H maps WType(B) into X and
      H((x, f)) = a((x, k))  whenever k(b) = H(f(b)) for every b in B(x).
  Untrusted library code; every step goes through ThmWithPrf.

  Rec is the least class of pairs that contains ((x, f), a((x, k))) whenever (f(b), k(b)) is in it
  for every b in B(x). Proved here: introduction, inversion, and by thm_w_type_induction that
  each w in WType(B) has exactly one value in Rec. H(w) is this value.

  [WHY] The computation law quantifies over k instead of writing the composition of H and f: the
  composite is the unique such k, and no new symbol is needed. No hypothesis says that B(x) is a
  set: if B(x) is a proper class, no set f lies in Arrow(B(x), X), and the law holds vacuously.
  [WHY] The parameters are fresh variables inside the proof, as in m_type_corecursion.ML.
**)
structure WTypeRecursion =
struct
local
  open GlobVar ThmWithPrf SeqKit TypeFormerModels TermRangeKit
  exception WTypeRecursionError of string
  fun err s = raise WTypeRecursionError s
  fun kap v body = EInject (HC (CpKappa (ClassBound v body)))
  fun app (f, x) = EInject (CHValOf (f, x))
  fun dom t = EInject (CHDom t)
  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "dest_iff"
  fun dest_and f = case f of EInject (HP (TpConj [a, b])) => (a, b) | _ => err "dest_and"
  fun dest_pair t =
    case t of EInject h => (case destCHOPair h of SOME pq => pq | NONE => err "dest_pair") | _ => err "dest_pair"
  fun dest_arrow (EInject (HC (CpSymbol ("Arrow", _, [EInject (HLO (VClass a)), EInject (HLO (VClass x))])))) = (a, x)
    | dest_arrow _ = err "dest_arrow"
  fun fresh () = DefGen.fresh_var ()
  fun subject th = #1 (dest_in (concl th))
  fun witnessed fm t =
    let val (v, body) = dest_ex fm
    in case Truth_Expression_subst (lo t) Nat.zero v body of SOME f => f | NONE => err "witnessed" end
  fun exIn fm [] th = th
    | exIn fm (t :: ts) th = exI fm t (exIn (witnessed fm t) ts th)
  fun exEn 0 th k = k [] th
    | exEn n th k =
        let val w = fresh ()
        in exE_as w th (fn h => exEn (n - 1) (hyp (h :: gl_of th) h) (fn ws => fn body => k (EVar w :: ws) body)) end
  fun generalize v k = let val w = fresh () in allI v (allE (allI w (k (EVar w))) [EVar v]) end
  (* the body of exists-conjunct of a comprehension z in K <-> z set /\ phi *)
  fun condition iff = #2 (dest_and (#2 (dest_iff (concl iff))))
  val opair_inj_l = EqSubst.freshen thm_dunaev_opair_injective
  val pair_set_l = EqSubst.freshen thm_dunaev_pair_set
  fun pairInj thEq =
    let val (l, r) = dest_eq (concl thEq)
        val (a, b) = dest_pair l and (c, d) = dest_pair r
    in use (allE opair_inj_l [a, b, c, d]) thEq end
  fun pairSet thA thB =
    use (allE pair_set_l [valOf (setPart (concl thA)), valOf (setPart (concl thB))]) (andI thA thB)
  (* Equality of set parameters transports a formula through its comprehension. *)
  fun transport property eq setLeft fact =
    let val (left, right) = dest_eq (concl eq)
        val v = fresh ()
        val carrier = kap v (property (EVar v))
        val moved = rw eq (In right carrier) (bwd (kappa_iff carrier left) (andI setLeft fact))
    in andE2 (fwd (kappa_iff carrier right) moved) end

  (* |- forall f x b. ((x, b) in f /\ (b set /\ isSingleValued(f))) --> f(x) = b
     [WHY] eval_by_sv generalises over a name that may be free in a larger context, so it is applied
     once, to variables, and the closed law is instantiated. *)
  val evaluation =
    let
      val fv = fresh () and xv = fresh () and bv = fresh ()
      val f = EVar fv and x = EVar xv and b = EVar bv
      val h = And (In (pr (x, b)) f) (And (Set b) (singleValuedP f))
      val th = hyp [h] h
      val single = fwd (unf def_single_valued_cert [f]) (andE2 (andE2 th))
    in allI fv (allI xv (allI bv (impI (eval_by_sv (andE1 th) (andE1 (andE2 th)) single)))) end
  fun valueAt thP setB single =
    let val (p, f) = dest_in (concl thP)
        val (x, b) = dest_pair p
    in use (allE evaluation [f, x, b]) (andI thP (andI setB single)) end

  (* ---- set functions: gl |- f in Arrow(A, X) ---- *)
  fun arrowParts thF =
    let val (f, AX) = dest_in (concl thF)
        val (A, X) = dest_arrow AX
        val m = fwd (elem def_arrow_cert [A, X] f) thF
    in {f = f, A = A, X = X, set = andE1 m, pairs = andE1 (andE2 m),
        total = fwd (unf def_total_on_cert [f, A]) (andE1 (andE2 (andE2 m))), single = andE2 (andE2 (andE2 m))} end
  (* z in f, k u v : z = (u, v), u in A, v in X, f(u) = v  ==>  the goal of k *)
  fun arrowElim thF thZ k =
    let val {pairs, single, ...} = arrowParts (lift (gl_of thZ) thF)
    in exEn 2 (use (allE pairs [subject thZ]) thZ) (fn [u, v] => fn body =>
         let val L = lift (gl_of body)
             val pairIn = rw (andE1 body) (In (pr (u, v)) (#2 (dest_in (concl thZ)))) (L thZ)
             val value = valueAt pairIn (in_set (andE2 (andE2 body))) (L single)
         in k (andE1 body) (andE1 (andE2 body)) (andE2 (andE2 body)) value end
         | _ => err "arrowElim") end
  val thm_function_space_value = lawUnder "thm_function_space_value" [GlobVar.vA, GlobVar.vX, GlobVar.vf, GlobVar.va]
    (fn [A, X, f, b] => [In f (arrowT (A, X)), In b A] | _ => err "function space")
    (fn [A, X, f, b] => (fn [thF, thB] =>
        exEn 1 (use (allE (#total (arrowParts thF)) [b]) thB) (fn [y] => fn hy =>
          arrowElim thF hy (fn eq => fn _ => fn vX => fn value =>
            let
              val inj = pairInj eq                                   (* b = u /\ y = v *)
              val (u, v) = dest_pair (#2 (dest_eq (concl eq)))
              val fb = rw (eqSym (andE1 inj)) (Eq (app (f, b)) v) value
              val vfb = eqSym fb
              val p1 = rw (andE2 inj) (In (pr (b, v)) f) (lift (gl_of eq) hy)
            in andI (rw vfb (In (pr (b, app (f, b))) f) p1) (rw vfb (In (app (f, b)) X) vX) end)
          | _ => err "function space")
      | _ => err "function space") | _ => err "function space")
  (* b in A  ==>  ((b, f(b)) in f, f(b) in X) *)
  fun arrowAt thF thB =
    let val {f, A, X, ...} = arrowParts thF
        val both = citeLaw thm_function_space_value [A, X, f, subject thB] [thF, thB]
    in (andE1 both, andE2 both) end
  (* f, g in Arrow(A, X);  agree : b in A ==> f(b) = g(b)  ==>  f = g *)
  fun arrowExt thF thG agree =
    let
      val gl = gl_of thF
      val (f, AX) = dest_in (concl thF) and (g, _) = dest_in (concl thG)
      fun side (thF, thG, f, g) agree =
        let val zv = fresh ()
            val h = In (EVar zv) f
            val thZ = hyp (h :: gl) h
        in subI f g zv (arrowElim thF thZ (fn eq => fn uA => fn _ => fn value =>
             let
               val gz = gl_of eq
               val (u, v) = dest_pair (#2 (dest_eq (concl eq)))
               val vEq = eqTrans (eqSym (agree uA)) value           (* g(u) = v *)
               val (inG, _) = arrowAt (lift gz thG) uA
               val inG' = rw vEq (In (pr (u, v)) g) inG
             in rw (eqSym eq) (In (EVar zv) g) inG' end)) end
    in eqI (side (thF, thG, f, g) agree) (side (thG, thF, g, f) (fn b => eqSym (agree b))) end
  (* A set, term(b) in X for b in A  ==>  k = {(b, term(b)) : b in A} in Arrow(A, X), k(b) = term(b) *)
  fun arrowGraph setA X term inX =
    let
      val gl = gl_of setA
      val A = valOf (setPart (concl setA))
      fun node b = pr (b, term b)
      val K = rangeClass A node
      val setK = rangeSet setA K node
      fun nodeIn thB = valueInRange K (pairSet (in_set thB) (in_set (inX thB))) thB
      (* (b, y) in K  ==>  term(b) = y *)
      fun valueOf thP =
        exEn 1 (unpack K thP) (fn [w] => fn body =>
          let val inj = pairInj (andE2 body)
              val (_, y) = dest_pair (subject thP)
          in transport (fn t => Eq (term t) y) (andE1 inj) (in_set (andE1 body)) (andE2 inj) end
          | _ => err "valueOf")
      val iff = elem def_arrow_cert [A, X] K
      val (pairsFm, _) = dest_and (condition iff)
      val totalIff = unf def_total_on_cert [K, A] and singleIff = unf def_single_valued_cert [K]
      val totalFm = #2 (dest_iff (concl totalIff)) and singleFm = #2 (dest_iff (concl singleIff))
      val (zv, zbody) = dest_fora pairsFm
      val exFm = #2 (dest_impl zbody)
      val hz = In (EVar zv) K
      val pairs = allI zv (impI (exEn 1 (unpack K (hyp (hz :: gl) hz)) (fn [w] => fn body =>
        exIn exFm [w, term w] (andI (eqSym (andE2 body)) (andI (andE1 body) (inX (andE1 body))))
        | _ => err "arrowGraph")))
      val (xv, xbody) = dest_fora totalFm
      val (hx, exY) = dest_impl xbody
      val total = allI xv (impI (exI exY (term (EVar xv)) (nodeIn (hyp (hx :: gl) hx))))
      val (v1, b1) = dest_fora singleFm
      val (v2, b2) = dest_fora b1
      val (v3, b3) = dest_fora b2
      val (hs, _) = dest_impl b3
      val both = hyp (hs :: gl) hs
      val single = allI v1 (allI v2 (allI v3 (impI (eqTrans (eqSym (valueOf (andE1 both))) (valueOf (andE2 both))))))
      val thK = bwd iff (andI setK (andI pairs (andI (bwd totalIff total) (bwd singleIff single))))
    in {k = K, arrow = thK, value = fn thB =>
          let val {single, ...} = arrowParts (lift (gl_of thB) thK)
          in valueAt (nodeIn thB) (in_set (inX thB)) single end} end
  val thm_function_space_domain_is_set = lawUnder "thm_function_space_domain_is_set" [GlobVar.vA, GlobVar.vX, GlobVar.vf]
    (fn [A, X, f] => [In f (arrowT (A, X))] | _ => err "function space")
    (fn [A, X, f] => (fn [thF] =>
        let
          val rv = fresh ()
          fun reps m =
            let val b = subject m
                val (inF, _) = arrowAt thF m
            in exI (Ex rv (And (In (EVar rv) f) (Eq (CPr1 (EVar rv)) b))) (pr (b, app (f, b)))
                 (andI inF (lift (gl_of m) (pr1_pair b (app (f, b))))) end
        in setOfRange (in_set thF) A CPr1 reps end
      | _ => err "function space") | _ => err "function space")
  (* f in Arrow(A, X)  ==>  A set *)
  fun arrowDomainSet thF =
    let val {f, A, X, ...} = arrowParts thF in citeLaw thm_function_space_domain_is_set [A, X, f] [thF] end

  (* ---- the algebra ---- *)
  val Bf = fresh () and Xf = fresh () and af = fresh ()
  val B = EVar Bf and X = EVar Xf and aF = EVar af
  val W = wT B
  fun at (x, k) = app (aF, pr (x, k))
  fun arity x = app (B, x)
  fun algebraFm (B, X, a) (x, k) =
    Fa x (Fa k (Impl (And (In (EVar x) (dom B)) (In (EVar k) (arrowT (app (B, EVar x), X))))
                     (In (app (a, pr (EVar x, EVar k))) X)))
  val hxv = fresh () and hkv = fresh ()
  val algebra = algebraFm (B, X, aF) (hxv, hkv)
  val g0 = [algebra]
  fun algAt thX thK = use (allE (lift (gl_of thX) (hyp g0 algebra)) [subject thX, subject thK]) (andI thX thK)
  fun wIntro thX thF = use (allE w_intro_l [B, subject thX, subject thF]) (andI thX thF)

  (* ---- Rec ---- *)
  val cxv = fresh () and cfv = fresh () and ckv = fresh () and cbv = fresh ()
  fun branches C x f k = Fa cbv (Impl (In (EVar cbv) (arity x)) (In (pr (app (f, EVar cbv), app (k, EVar cbv))) C))
  fun premise C x f k =
    And (In x (dom B)) (And (In f (arrowT (arity x, W))) (And (In k (arrowT (arity x, X))) (branches C x f k)))
  fun node x f k = pr (pr (x, f), at (x, k))
  fun closed C =
    let val x = EVar cxv and f = EVar cfv and k = EVar ckv
    in Fa cxv (Fa cfv (Fa ckv (Impl (premise C x f k) (In (node x f k) C)))) end
  val rzv = fresh () and rCv = fresh ()
  val Rec = kap rzv (Fa rCv (Impl (closed (EVar rCv)) (In (EVar rzv) (EVar rCv))))
  fun parts th = (andE1 th, andE1 (andE2 th), andE1 (andE2 (andE2 th)), andE2 (andE2 (andE2 th)))

  (* gl |- premise(Rec, x, f, k)  ==>  gl |- ((x, f), a((x, k))) in Rec *)
  fun recIntro th =
    let
      val gl = gl_of th
      val (thX, thF, thK, thB) = parts th
      val x = subject thX and f = subject thF and k = subject thK
      val iff = kappa_iff Rec (node x f k)
      val (cv, body) = dest_fora (condition iff)
      val (cl, _) = dest_impl body
      val gc = cl :: gl
      val hc = hyp gc cl
      val C = EVar cv
      val hb = In (EVar cbv) (arity x)
      val gb = hb :: gc
      val prev = use (allE (lift gb thB) [EVar cbv]) (hyp gb hb)
      val inC = use (allE (andE2 (fwd (kappa_iff Rec (subject prev)) prev)) [C]) (lift gb hc)
      val L = lift gc
      val res = use (allE hc [x, f, k]) (andI (L thX) (andI (L thF) (andI (L thK) (allI cbv (impI inC)))))
    in bwd iff (andI (pairSet (in_set (wIntro thX thF)) (in_set (algAt thX thK))) (allI cv (impI res))) end

  (* z in Rec  ==>  exists x f k. z = ((x, f), a((x, k))) /\ premise(Rec, x, f, k) *)
  val izv = fresh () and ixv = fresh () and ifv = fresh () and ikv = fresh ()
  val Inv = kap izv (And (In (EVar izv) Rec) (Ex ixv (Ex ifv (Ex ikv
              (And (Eq (EVar izv) (node (EVar ixv) (EVar ifv) (EVar ikv)))
                   (premise Rec (EVar ixv) (EVar ifv) (EVar ikv)))))))
  val invClosed =
    let
      val x = EVar cxv and f = EVar cfv and k = EVar ckv
      val h = premise Inv x f k
      val g = h :: g0
      val (thX, thF, thK, thB) = parts (hyp g h)
      val hb = In (EVar cbv) (arity x)
      val gb = hb :: g
      val prev = use (allE (lift gb thB) [EVar cbv]) (hyp gb hb)
      val inRec = andE1 (andE2 (fwd (kappa_iff Inv (subject prev)) prev))
      val prem = andI thX (andI thF (andI thK (allI cbv (impI inRec))))
      val res = recIntro prem
      val iff = kappa_iff Inv (node x f k)
      val exFm = #2 (dest_and (condition iff))
    in allI cxv (allI cfv (allI ckv (impI
         (bwd iff (andI (in_set res) (andI res (exIn exFm [x, f, k] (andI (eqRefl g (node x f k)) prem)))))))) end
  fun inversion thR =
    let val inInv = use (allE (andE2 (fwd (kappa_iff Rec (subject thR)) thR)) [Inv]) (lift (gl_of thR) invClosed)
    in andE2 (andE2 (fwd (kappa_iff Inv (subject thR)) inInv)) end
  (* (w, y) in Rec  ==>  y in X *)
  fun valueInX thR =
    exEn 3 (inversion thR) (fn [x, f, k] => fn body =>
      let val (_, y) = dest_pair (subject thR)
          val (thX, _, thK, _) = parts (andE2 body)
      in rw (eqSym (andE2 (pairInj (andE1 body)))) (In y X) (algAt thX thK) end
      | _ => err "valueInX")

  (* the value of w in Rec, as a choice term *)
  val tyv = fresh ()
  fun valueBound w = ClassBound tyv (In (pr (w, EVar tyv)) Rec)
  fun valueTerm w = CEps (valueBound w)
  (* gl |- exists y. (w, y) in Rec  ==>  gl |- (w, valueTerm w) in Rec *)
  fun valueFact w ex =
    let val choice = EpsChoiceAx (valueBound w)
        val wanted = #1 (dest_impl (concl choice))
        val nonempty = exEn 1 ex (fn [y] => fn hy => exI wanted y (andI (in_set (valueInX hy)) hy) | _ => err "valueFact")
    in andE2 (fwd (kappa_iff (CKappa (valueBound w)) (valueTerm w)) (use choice nonempty)) end

  (* Uniq: the members of WType(B) with exactly one value. *)
  val uwv = fresh () and uyv = fresh () and uzv = fresh ()
  fun one w = Ex uyv (And (In (pr (w, EVar uyv)) Rec) (Fa uzv (Impl (In (pr (w, EVar uzv)) Rec) (Eq (EVar uzv) (EVar uyv)))))
  val Uniq = kap uwv (And (In (EVar uwv) W) (one (EVar uwv)))
  fun uniqParts thU = andE2 (fwd (kappa_iff Uniq (subject thU)) thU)
  (* w in Uniq  ==>  (w, valueTerm w) in Rec *)
  fun uniqValue thU =
    let val w = subject thU
        val ex = exEn 1 (andE2 (uniqParts thU)) (fn [y] => fn body =>
                   exI (Ex tyv (In (pr (w, EVar tyv)) Rec)) y (andE1 body) | _ => err "uniqValue")
    in valueFact w ex end
  (* w in Uniq, (w, y) in Rec, (w, z) in Rec  ==>  y = z *)
  fun uniqEq thU th1 th2 =
    exEn 1 (andE2 (uniqParts thU)) (fn [_] => fn body =>
      let val L = lift (gl_of body)
          fun eq th = use (allE (andE2 body) [#2 (dest_pair (subject th))]) (L th)
      in eqTrans (eq th1) (eqSym (eq th2)) end
      | _ => err "uniqEq")
  val uniqSub = let val v = fresh () val h = In (EVar v) Uniq in subI Uniq W v (andE1 (uniqParts (hyp [h] h))) end

  (* gl |- WClosed(B, Q)  from  k x f h : h :: gl |- (x, f) in Q,  h = (x in Dom(B) /\ f in Arrow(B(x), Q)).
     [WHY] x and f are fresh: the helpers above generalise over the names of the definitions. *)
  fun wClosed Q k =
    let
      val iff = unf def_wclosed_cert [B, Q]
      val (rv, r1) = dest_fora (#2 (dest_iff (concl iff)))
      val (sv, _) = dest_fora r1
      val xv = fresh () and fv = fresh ()
      val x = EVar xv and f = EVar fv
      val all = allI xv (allI fv (impI (k x f (And (In x (dom B)) (In f (arrowT (arity x, Q)))))))
    in bwd iff (allI rv (allI sv (allE all [EVar rv, EVar sv]))) end
  val uniqClosed = wClosed Uniq (fn x => fn f => fn h =>
    let
      val g = h :: g0
      val thX = andE1 (hyp g h) and thFU = andE2 (hyp g h)
      val thFW = arrow_mono (lift g uniqSub) thFU
      val w = pr (x, f)
      fun child thB = #2 (arrowAt (lift (gl_of thB) thFU) thB)        (* f(b) in Uniq *)
      fun childValue thB = uniqValue (child thB)                      (* (f(b), value) in Rec *)
      val {k, arrow, value} = arrowGraph (arrowDomainSet thFU) X (fn b => valueTerm (app (f, b)))
                                (fn thB => valueInX (childValue thB))
      val hb = In (EVar cbv) (arity x)
      val gb = hb :: g
      val thB = hyp gb hb
      val inRec = rw (eqSym (value thB)) (In (pr (app (f, EVar cbv), app (k, EVar cbv))) Rec) (childValue thB)
      val prem = andI thX (andI thFW (andI arrow (allI cbv (impI inRec))))
      val thR = recIntro prem
      val y = at (x, k)
      val hz = In (pr (w, EVar uzv)) Rec
      val gz = hz :: g
      val unique = allI uzv (impI (exEn 3 (inversion (hyp gz hz)) (fn [x', f', k'] => fn body =>
        let
          val g1 = gl_of body
          val L = lift g1
          val inj = pairInj (andE1 body)
          val xf = pairInj (andE1 inj)                                (* x = x' /\ f = f' *)
          val (_, _, thK', br) = parts (andE2 body)
          val toX = eqSym (andE1 xf) and toF = eqSym (andE2 xf)
          val thK2 = rw toX (In k' (arrowT (arity x, X))) thK'
          val same = arrowExt thK2 (L arrow) (fn thB =>
            let
              val g2 = gl_of thB
              val b = subject thB
              val L2 = lift g2
              val thB' = rw (L2 (andE1 xf)) (In b (arity x')) thB
              val r1 = use (allE (L2 br) [b]) thB'
              val r2 = rw (L2 toF) (In (pr (app (f, b), app (k', b))) Rec) r1
              val r3 = rw (eqSym (value thB)) (In (pr (app (f, b), app (k, b))) Rec) (childValue thB)
            in uniqEq (child thB) r2 r3 end)
          val e1 = andE2 inj                                          (* z = a((x', k')) *)
          val e2 = rw toX (Eq (EVar uzv) (at (x, k'))) e1
        in rw same (Eq (EVar uzv) y) e2 end
        | _ => err "uniqClosed")))
      val thW = wIntro thX thFW
      val iffU = kappa_iff Uniq w
      val exFm = #2 (dest_and (condition iffU))
    in bwd iffU (andI (in_set thW) (andI thW (exI exFm y (andI thR unique)))) end)
  (* gl |- w in WType(B)  ==>  gl |- w in Uniq *)
  fun inUniq thW = subE (lift (gl_of thW) (w_below uniqClosed)) thW

  (* ---- the homomorphism H ---- *)
  val HG = classFunctionGraph g0 W valueTerm (fn thW => in_set (valueInX (uniqValue (inUniq thW))))
  val H = #graph HG
  fun hValue thW =        (* (w, H(w)) in Rec *)
    let val w = subject thW
    in rw (eqSym ((#value HG) thW)) (In (pr (w, app (H, w))) Rec) (uniqValue (inUniq thW)) end

  fun recursionLawP (B, X, a, h) = EInject (HP (TpSymbol ("WRecursionLaw", false, [lo B, lo X, lo a, lo h])))
  fun homP (B, X, a, h) = EInject (HP (TpSymbol ("WAlgHom", false, [lo B, lo X, lo a, lo h])))
  (* ---- the statements ---- *)
  fun fmWAlgebra (B, X, a) = algebraFm (B, X, a) (vx, vk)
  val fmWAlgHom = homP
  val def_w_recursion_law_cert : PedestalDefinitions.def_cert =
    PedestalDefinitions.new_pred_definition {
      name = "def_w_recursion_law",
      params = [vF, vX, va, vH],
      extra_bound = [vx, vf, vk, vb],
      lhs = fn [B, X, a, h] => recursionLawP (B, X, a, h) | _ => err "def_w_recursion_law: arity",
      rhs = fn [B, X, a, h] => (fn [x, f, k, b] =>
          let val ex = EVar x and ef = EVar f and ek = EVar k and eb = EVar b
              val A = app (B, ex)
          in Fa x (Fa f (Fa k (Impl
               (And (In ex (dom B)) (And (In ef (arrowT (A, wT B))) (In ek (arrowT (A, X)))))
               (Impl (Fa b (Impl (In eb A) (Eq (app (ek, eb)) (app (h, app (ef, eb))))))
                     (Eq (app (h, pr (ex, ef))) (app (a, pr (ex, ek))))))))
          end
        | _ => err "def_w_recursion_law: bound")
        | _ => err "def_w_recursion_law: params"
    }
  val def_w_algebra_hom_cert : PedestalDefinitions.def_cert =
    PedestalDefinitions.new_pred_definition {
      name = "def_w_algebra_hom",
      params = [vF, vX, va, vH],
      extra_bound = [],
      lhs = fn [B, X, a, h] => homP (B, X, a, h) | _ => err "def_w_algebra_hom: arity",
      rhs = fn [B, X, a, h] => (fn _ => And (fmMapsInto (h, wT B, X)) (recursionLawP (B, X, a, h)))
             | _ => err "def_w_algebra_hom: params"
    }
  (* gl |- WAlgHom(B, X, a, h)  ==>  its two laws *)
  fun homParts th =
    case concl th of
        EInject (HP (TpSymbol ("WAlgHom", _, [EInject (HLO (VClass b)), EInject (HLO (VClass x)), EInject (HLO (VClass a)), EInject (HLO (VClass h))]))) =>
          let val body = fwd (unf def_w_algebra_hom_cert [b, x, a, h]) th
          in (fwd (unf def_maps_into_cert [h, wT b, x]) (andE1 body), fwd (unf def_w_recursion_law_cert [b, x, a, h]) (andE2 body)) end
      | _ => err "homParts"
  val mapsH =
    let val iff = unf def_maps_into_cert [H, W, X]
        val (v, _) = dest_fora (#2 (dest_iff (concl iff)))
    in bwd iff (generalize v (fn w => let val h = In w W in impI (valueInX (hValue (hyp (h :: g0) h))) end)) end
  val lawH =
    let
      val iff = unf def_w_algebra_hom_cert [B, X, aF, H]
      val lawIff = unf def_w_recursion_law_cert [B, X, aF, H]
      val law = #2 (dest_iff (concl lawIff))
      val (xv, l1) = dest_fora law
      val (fv, l2) = dest_fora l1
      val (kv, l3) = dest_fora l2
      val x' = fresh () and f' = fresh () and k' = fresh ()
      val x = EVar x' and f = EVar f' and k = EVar k'
      fun at3 th = allE th [x, f, k]
      (* the instance of the law at fresh variables, read off the formula *)
      val inst3 = case Truth_Expression_subst (lo x) Nat.zero xv l1 of
          SOME m1 => (case Truth_Expression_subst (lo f) Nat.zero fv (#2 (dest_fora m1)) of
              SOME m2 => (case Truth_Expression_subst (lo k) Nat.zero kv (#2 (dest_fora m2)) of SOME m3 => m3 | NONE => err "lawH")
            | NONE => err "lawH") | NONE => err "lawH"
      val (h1, r1) = dest_impl inst3
      val (h2, _) = dest_impl r1
      val g1 = h1 :: g0
      val g = h2 :: g1
      val a1 = hyp g h1
      val thX = andE1 a1 and thF = andE1 (andE2 a1) and thK = andE2 (andE2 a1)
      val hb = In (EVar cbv) (arity x)
      val gb = hb :: g
      val thB = hyp gb hb
      val eq = use (allE (lift gb (hyp g h2)) [EVar cbv]) thB           (* k(b) = H(f(b)) *)
      val (_, inW) = arrowAt (lift gb thF) thB
      val inRec = rw (eqSym eq) (In (pr (app (f, EVar cbv), app (k, EVar cbv))) Rec) (hValue inW)
      val thR = recIntro (andI thX (andI thF (andI thK (allI cbv (impI inRec)))))
      val thW = wIntro thX thF
      val res = uniqEq (inUniq thW) (hValue thW) thR
      val all3 = allI x' (allI f' (allI k' (impI (impI res))))
      val law' = allI xv (allI fv (allI kv (allE all3 [EVar xv, EVar fv, EVar kv])))
    in bwd iff (andI mapsH (bwd lawIff law')) end
  val uv = fresh ()
  val domH =
    let fun side (A, C, move) = let val h = In (EVar uv) A in subI A C uv (move (hyp (h :: g0) h)) end
    in eqI (side (dom H, W, #fromDomain HG)) (side (W, dom H, #inDomain HG)) end
  fun closeOver fresh' names th = List.foldr (fn (v, t) => allI v t) (allE (List.foldr (fn (v, t) => allI v t) th fresh') (map EVar names)) names
in
  val def_w_recursion_law_cert = def_w_recursion_law_cert
  val def_w_algebra_hom_cert = def_w_algebra_hom_cert
  (* forall F X a. (a is an F-algebra on X) --> exists H. (H class-function /\ Dom(H) = WType(F)) /\ WAlgHom(F, X, a, H) *)
  val thm_w_type_recursion =
    let
      val goal = Ex vH (And (And (EInject (HPClassFunc (EVar vH))) (Eq (dom (EVar vH)) W)) (fmWAlgHom (B, X, aF, EVar vH)))
      val th = impI (exI goal H (andI (andI (#cf HG) domH) lawH))
      (* the hypothesis with the bound names x, k *)
      val named = fmWAlgebra (B, X, aF)
      val g = [named]
      val renamed = allI hxv (allI hkv (allE (hyp g named) [EVar hxv, EVar hkv]))
    in closeOver [Bf, Xf, af] [vF, vX, va] (impI (use th renamed)) end
  (* forall F X a H G. WAlgHom(F, X, a, H) /\ WAlgHom(F, X, a, G) --> FamEqOver(H, G, WType(F)) *)
  val thm_w_type_recursion_unique =
    let
      val pv = fresh () and qv = fresh ()
      val p = EVar pv and q = EVar qv
      val both = And (fmWAlgHom (B, X, aF, p)) (fmWAlgHom (B, X, aF, q))
      val g1 = [both]
      val (mapP, lawP) = homParts (andE1 (hyp g1 both))
      val (_, lawQ) = homParts (andE2 (hyp g1 both))
      val ev = fresh ()
      val E = kap ev (And (In (EVar ev) W) (Eq (app (p, EVar ev)) (app (q, EVar ev))))
      fun partsE th = andE2 (fwd (kappa_iff E (subject th)) th)
      val subW = let val v = fresh () val h = In (EVar v) E in subI E W v (andE1 (partsE (hyp [h] h))) end
      val closedE = wClosed E (fn x => fn f => fn h =>
        let
          val g = h :: g1
          val thX = andE1 (hyp g h) and thFE = andE2 (hyp g h)
          val thFW = arrow_mono (lift g subW) thFE
          fun child thB = partsE (#2 (arrowAt (lift (gl_of thB) thFE) thB))
          val {k, arrow, value} = arrowGraph (arrowDomainSet thFE) X (fn b => app (p, app (f, b)))
            (fn thB => let val c = andE1 (child thB) in use (allE (lift (gl_of thB) mapP) [subject c]) c end)
          fun branch other =
            let val v = fresh ()
                val hb = In (EVar v) (arity x)
                val thB = hyp (hb :: g) hb
            in (v, if other then eqTrans (value thB) (andE2 (child thB)) else value thB) end
          fun lawAt law other =
            let val inst = use (allE (lift g law) [x, f, k]) (andI thX (andI thFW arrow))
                val (bv, _) = dest_fora (#1 (dest_impl (concl inst)))
                val (v, th) = branch other
            in use inst (allI bv (allE (allI v (impI th)) [EVar bv])) end
          val same = eqTrans (lawAt lawP false) (eqSym (lawAt lawQ true))
          val thW = wIntro thX thFW
        in bwd (kappa_iff E (pr (x, f))) (andI (in_set thW) (andI thW same)) end)
      val below = w_below closedE
      val famIff = unf def_family_equality_over_cert [p, q, W]
      val (fv, _) = dest_fora (#2 (dest_iff (concl famIff)))
      val fam = bwd famIff (generalize fv (fn w =>
        let val hw = In w W
            val g' = hw :: g1
        in impI (andE2 (partsE (subE (lift g' below) (hyp g' hw)))) end))
    in closeOver [Bf, Xf, af, pv, qv] [vF, vX, va, vH, vG] (impI fam) end
end
end;

fun w_recursion_law_def_entry_fm () = PedestalDefinitions.def_formula WTypeRecursion.def_w_recursion_law_cert;
fun w_algebra_hom_def_entry_fm () = PedestalDefinitions.def_formula WTypeRecursion.def_w_algebra_hom_cert;
val thm_w_type_recursion = DefGen.verify "thm_w_type_recursion" WTypeRecursion.thm_w_type_recursion;
val thm_w_type_recursion_unique = DefGen.verify "thm_w_type_recursion_unique" WTypeRecursion.thm_w_type_recursion_unique;
