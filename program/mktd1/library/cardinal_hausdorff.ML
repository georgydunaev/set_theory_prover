(* Hausdorff's formula for the power of a successor cardinal, K = SuccCard(X).

   thm_functions_into_successor_bounded:  omega <~ X, Y set, Y < K
                                   -->  Functions(Y,K) <~ Functions(Y,X) x K
     Every f : Y -> K is bounded by some d in K, since K is regular.  The chosen d(f) injects into X
     by a chosen j(d).  Then f |-> (y |-> j(d(f))(f(y)), d(f)) is an injection.
   thm_hausdorff_formula:  omega <~ X, omega <~ Y, X and Y sets
                                   -->  |Functions(Y,K)| = |Functions(Y,X) x K|  *)
use "mktd1/theories/cardinal_regular.mktd1";
use "mktd1/library/cardinal_power_laws.ML";
use "mktd1/library/class_product_steps.ML";
local
  val sameFunction = extensional   (* of cardinal_powers.ML; OrdinalIterationKit has another one *)
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
       CardinalKit CardinalMaps ClassProduct InfiniteSquares FunctionsClass
  val subject = FunctionsClass.subject and law2 = CardinalKit.law2
  val F = eFunctions and S = eSuccCard
  fun allIn v D body = Fa v (Impl (In (EVar v) D) (body (EVar v)))
  fun succParts X m = andE2 (fwd (elem (PedestalDefinitions.lookup_cert "def_successor_cardinal") [X] (subject m)) m)
  fun succIntro X onA small = bwd (elem (PedestalDefinitions.lookup_cert "def_successor_cardinal") [X] (subject onA)) (andI (in_set onA) (andI onA small))
  (* m : a in ON  ==>  {a} <~ omega *)
  fun singletonSmall onA =
    let val a = subject onA
        fun isA m = andE2 (fwd (elem def_singleton_cert [a] (subject m)) m)
    in injection (gl_of onA) (sng a) om (fn _ => emp) (fn _ => fn m => at zeroOm m)
         (fn _ => fn _ => fn mu => fn mv => fn same => eqTrans (isA (at mu same)) (eqSym (isA (at mv same)))) end
  fun leftOf same = andE1 (fwd (allE thm_cardinality_eq_iff (let val (p,q) = dest_eq (concl same)
    fun arg t = case t of EInject a => valOf (destCHCard a) | _ => err "cardinality"
    in [arg p,arg q] end)) same)
  (* inf : omega <~ X,  m : a in SuccCard(X)  ==>  succ a in SuccCard(X):  a u {a} <~ a + {a} <~ X + X <~ X *)
  fun succClosed inf m =
    let
      val g = gl_of m
      val inf = lift g inf
      val (_,X) = leParts inf
      val a = subject m
      val info = succParts X m
      val parts = use (use (allE (Mktd1Reader.theorem "thm_class_sum_monotone") [a,sng a,X,X]) (andE2 info))
                    (leTrans (singletonSmall (andE1 info)) inf)
      val twice = leftOf (use (use (allE (Mktd1Reader.theorem "thm_infinite_class_sum") [X,X]) inf) (leRefl g X))
      val small = leTrans (lift g (allE (Mktd1Reader.theorem "thm_union_injects_into_sum") [a,sng a])) (leTrans parts twice)
    in succIntro X (succOn (andE1 info)) small end
in
  val thm_functions_into_successor_bounded = law2 "thm_functions_into_successor_bounded" (vX,vY) (fn X => fn Y =>
    let val K = S X
    in suppose [] (le om X) (fn inf => suppose (gl_of inf) (And (Set Y) (lt Y K)) (fn hY =>
      let
        val g0 = gl_of hY
        val setY = andE1 hY
        val rv = DefGen.fresh_var () and yv = DefGen.fresh_var () and dv = DefGen.fresh_var ()
        val jv = DefGen.fresh_var () and uv = DefGen.fresh_var () and vv = DefGen.fresh_var ()
        val u = EVar uv and v = EVar vv
        (* R(f) = the values of f *)
        fun source f r y = And (In y Y) (Eq (app f y) r)
        fun values f = CKappa (ClassBound rv (And (In (EVar rv) K) (Ex yv (source f (EVar rv) (EVar yv)))))
        fun valueFact f m = andE2 (fwd (kappa_iff (values f) (subject m)) m)
        fun bounds f d = And (In d K) (allIn yv Y (fn y => In (app f y) d))
        fun bound f = CEps (ClassBound dv (bounds f (EVar dv)))
        (* mf : f in F(Y,K)  ==>  d(f) in K and f(y) in d(f) for every y in Y *)
        fun boundFact mf =
          let
            val f = subject mf
            val g = gl_of mf
            val R = values f
            fun pick r = ClassBound yv (source f r (EVar yv))
            fun picked m = epsFact (pick (subject m)) (andE2 (valueFact f m))
            val few = injection g R Y (fn r => CEps (pick r)) (fn _ => fn m => andE1 (picked m))
              (fn _ => fn _ => fn mu => fn mv => fn same =>
                let val fu = andE2 (picked (at mu same)) and fv = andE2 (picked (at mv same))
                    val (a,b) = dest_eq (concl same)
                    val apps = rw same (Eq (app f a) (app f b)) (eqRefl (gl_of same) (app f a))
                in eqTrans (eqSym fu) (eqTrans apps fv) end)
            val large = le K R
            val notLarge = fwd (unf def_card_less_cert [Y,K]) (at (andE2 hY) mf)
            val fewer = bwd (unf def_card_less_cert [R,K])
              (negI (let val h = hyp (large :: g) large in negE (at notLarge h) (leTrans h (at few h)) end))
            val sub = subI R K uv (andE1 (valueFact f (hyp (In u R :: g) (In u R))))
            val top = use (use (use (allE (Mktd1Reader.theorem "thm_successor_cardinal_regular") [X,R]) (at inf mf)) sub) fewer
            val d = succ (cup R)
            val dIn = succClosed (at inf mf) top
            val my = hyp (In u Y :: g) (In u Y)
            val inK = valueAt (Y,K) mf my
            val fu = app f u
            val exists = exI (Ex yv (source f fu (EVar yv))) u (andI my (eqRefl (gl_of my) fu))
            val inR = bwd (kappa_iff R fu) (andI (in_set inK) (andI inK exists))
            val below = subI fu (cup R) vv (unionIntro (lift (In v fu :: gl_of my) inR) (hyp (In v fu :: gl_of my) (In v fu)))
            val onTop = andE1 (succParts X top)
            val inside = subCases (andE1 (succParts X inK)) (at onTop my) below
              (fn less => inLeft (sng (cup R)) less)
              (fn eq => rw (eqSym eq) (In fu d) (lift (gl_of eq) (selfInSucc (in_set (at onTop my)))))
            val each = allI uv (impI inside)
            val wanted = allI yv (allE each [EVar yv])
          in epsFact (ClassBound dv (bounds f (EVar dv))) (exI (Ex dv (bounds f (EVar dv))) d (andI dIn wanted)) end
        (* j(d) : an injection of d into X *)
        fun good d j = And (In j (F (d,X)))
          (allIn uv d (fn u => allIn vv d (fn v => Impl (Eq (app j u) (app j v)) (Eq u v))))
        fun chosen d = CEps (ClassBound jv (good d (EVar jv)))
        fun goodAt m =
          let val d = subject m
              val exists = withClassInjection d X (andE2 (succParts X m)) (fn g => fn e => fn eIn => fn eCancel =>
                let
                  val {graph,member,value,...} = build (in_set (lift g m)) X e eIn
                  val gu = In u d :: g
                  val mu = hyp gu (In u d)
                  val gv = In v d :: gu
                  val mv = hyp gv (In v d)
                  val mu' = at mu mv
                  val equal = Eq (app graph u) (app graph v)
                  val h = hyp (equal :: gv) equal
                  val cancel = allI uv (impI (allI vv (impI (impI (eCancel (at mu' h) (at mv h)
                    (eqTrans (eqSym (value (at mu' h))) (eqTrans h (value (at mv h)))))))))
                in exI (Ex jv (good d (EVar jv))) graph (andI member cancel) end)
          in epsFact (ClassBound jv (good d (EVar jv))) exists end
        val L = lambda (Y,X)
        fun term f y = app (chosen (bound f)) (app f y)
        fun range mf my =
          let val b = at (boundFact mf) my
          in valueAt (bound (subject mf),X) (andE1 (goodAt (andE1 b))) (atMember (andE2 b) my) end
        fun get which mf = which (at setY mf) (term (subject mf)) (range mf)
      in injection g0 (F (Y,K)) (prod (F (Y,X),K)) (fn f => pr (#code L (term f),bound f))
           (fn _ => fn mf => pairIn (get (#member L) mf) (andE1 (boundFact mf)))
           (fn f => fn h => fn mf => fn mh => fn same =>
             let
               val (codes,sameBound) = pairSplit same
               val back = eqSym sameBound
             in sameFunction (Y,K) mf mh (fn my =>
               let
                 val y = subject my
                 val bf = at (boundFact mf) my and bh = at (boundFact mh) my
                 val inF = atMember (andE2 bf) my
                 val inH = rw (at back my) (In (app h y) (bound f)) (atMember (andE2 bh) my)
                 val values = eqTrans (eqSym (get (#value L) (at mf my) my))
                   (eqTrans (applied (at codes my) y) (get (#value L) (at mh my) my))
                 val moved = transport (fn d => Eq (term f y) (app (chosen d) (app h y))) (at back my)
                   (in_set (andE1 bh)) values
                 val cancel = andE2 (goodAt (andE1 bf))
               in use (atMember (atMember cancel inF) inH) moved end) end) end)) end)

  val thm_hausdorff_formula = law2 "thm_hausdorff_formula" (vX,vY) (fn X => fn Y =>
    let val K = S X
    in suppose [] (And (le om X) (Set X)) (fn hX => suppose (gl_of hX) (And (le om Y) (Set Y)) (fn hY =>
      let
        val g = gl_of hY
        val infX = lift g (andE1 hX) and infY = andE1 hY and setY = andE2 hY
        fun smallOrdinal m = (* m : n in omega ==> n in K *)
          succIntro X (omToOn m) (leTrans (leSub (inside m (lift (gl_of m) omOn))) (at infX m))
        val zeroK = smallOrdinal (lift g zeroOm) and oneK = smallOrdinal (lift g oneOm)
        val zero = subject zeroOm and one = subject oneOm
        val differ = let val e = Eq zero one in negI (zeroOne (hyp (e :: g) e)) end
        val notBack = fwd (unf def_card_less_cert [X,K]) (use (allE (Mktd1Reader.theorem "thm_set_less_than_successor_cardinal") [X]) (lift g (andE2 hX)))
        val xk = let val either = lift g (allE thm_class_size_comparable [X,K])
                     val (l,r) = dest_or (concl either)
                 in orE either (hyp (l :: g) l) (let val h = hyp (r :: g) r in botE (negE (at notBack h) h) (le X K) end) end
        val A = F (Y,K) and B = F (Y,X)
        (* B x K <~ A x A <~ A *)
        val constant = withClassInjection om Y infY (fn g1 => fn _ => fn eIn => fn _ =>
          let
            val y0 = eIn (lift g1 zeroOm)
            val L = lambda (Y,K)
            fun get which mk = which (at setY mk) (fn _ => subject mk) (fn my => at mk my)
          in injection g1 K A (fn k => #code L (fn _ => k)) (fn _ => fn mk => get (#member L) mk)
               (fn _ => fn _ => fn mk => fn ml => fn same =>
                 eqTrans (eqSym (get (#value L) (at mk same) (at y0 same)))
                   (eqTrans (applied same (subject y0)) (get (#value L) (at ml same) (at y0 same)))) end)
        val widen = use (use (allE thm_functions_monotone_values [Y,X,K]) setY) xk
        val down = leTrans (productLe widen constant) (squareLe (leTrans (leTrans infX xk) constant))
        (* A <~ B x K *)
        val case1 = le K Y
        val up_ = cases g case1
          (let
             val h = hyp (case1 :: g) case1
             val g1 = gl_of h
             val toPower = leTrans h (lift g1 (allE (Mktd1Reader.theorem "thm_class_injects_into_power_class") [Y]))
             val size = use (use (use (allE thm_infinite_functions_cardinality [Y,K,zero,one]) (at hY h))
                          (at (andI (andI zeroK oneK) differ) h)) toPower
             val two = withClassInjection om X (at infX h) (fn g2 => fn e => fn eIn => fn eCancel =>
               let
                 val m0 = eIn (lift g2 zeroOm) and m1 = eIn (lift g2 oneOm)
                 val same = Eq (e zero) (e one)
                 val hs = hyp (same :: g2) same
                 val apart = negI (zeroOne (eCancel (at zeroOm hs) (at oneOm hs) hs))
               in use (use (allE thm_power_class_injects_into_functions [Y,X,e zero,e one]) (lift g2 setY))
                    (andI (andI m0 m1) apart) end)
             val pad = injection g1 B (prod (B,K)) (fn f => pr (f,zero)) (fn _ => fn m => pairIn m (at zeroK m))
               (fn _ => fn _ => fn _ => fn _ => fn same => #1 (pairSplit same))
           in leTrans (leftOf size) (leTrans two pad) end)
          (let val h = hyp (Neg case1 :: g) (Neg case1)
           in use (use (allE thm_functions_into_successor_bounded [X,Y]) (at infX h))
                (andI (at setY h) (bwd (unf def_card_less_cert [Y,K]) h)) end)
      in sameSize up_ down end)) end)
end;
