(* The class of functions from X to A, and Koenig's inequality.

   Functions(X,A) = { f | f function, Dom(f) = X, f(x) in A for every x in X }
   For sets X and A its size is the cardinal power |A|^|X|.

   thm_functions_extensional:       two members with the same values on X are equal
   thm_power_class_injects_into_functions:
                                    X set, p /= q in A               -->  P(X) <~ Functions(X,A)
   thm_functions_inject_into_power_of_square:
                                    X set, A <~ P(X)                 -->  Functions(X,A) <~ P(X x X)
   thm_infinite_functions_cardinality:
                                    X infinite set, p /= q in A, A <~ P(X)
                                                                     -->  |Functions(X,A)| = |P(X)|
   thm_koenig:                      Dom(F) set, F(i) < G(i) for i in Dom(F) = Dom(G)
                                                                     -->  Sigma(F) < Pi(G)
   thm_koenig_cofinality:           S set, A c= U(S), s < A for every s in S
                                                                     -->  A < Functions(S,A)
   X < Y is defined as: not Y <~ X.  The last one is kappa < kappa^cf(kappa) when A is an infinite cardinal and S a cofinal subset. *)
use "mktd1/theories/dependent_products.mktd1";
use "mktd1/library/maps_into.ML";
use "mktd1/library/cardinal_infinite_squares.ML";
use "mktd1/library/class_product_steps.ML";
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  fun eFunctions (X,A) = EInject (HC (CpSymbol ("Functions", false, [lo X,lo A])))
  val def_functions_class_cert = PedestalDefinitions.new_class_definition {
    name = "def_functions_class", params = [vX,vA], extra_bound = [vf],
    lhs = fn [X,A] => eFunctions (X,A) | _ => err "Functions arity",
    rhs = fn [X,A] => (fn [f] =>
        CKappa (ClassBound f (And (EInject (HPFunc (EVar f)))
          (And (Eq (EInject (CHDom (EVar f))) X) (fmMapsInto (EVar f,X,A)))))
      | _ => err "Functions binder") | _ => err "Functions arguments"
  }
end;

structure FunctionsClass = struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit CardinalKit
in
  fun subject m = #1 (dest_in (concl m))
  (* th : forall x. x in D --> P(x),  m : t in D  ==>  P(t) *)
  fun atMember th m = use (allE (at th m) [subject m]) m
  fun rule (X,A) f = elem def_functions_class_cert [X,A] f
  (* m : f in Functions(X,A) *)
  fun facts (X,A) m =
    let
      val f = subject m
      val info = andE2 (fwd (at (rule (X,A) f) m) m)
      val function = fwd (unf def_function_cert [f]) (andE1 info)
      val values = fwd (unf def_maps_into_cert [f,X,A]) (andE2 (andE2 info))
    in {cf = andE1 function, set = andE2 function, domain = andE1 (andE2 info),
        valueIn = fn x => use (allE (at values x) [subject x]) x} end
  (* the function x |-> term x on the set X, range : m : x in X ==> term x in A *)
  fun build setX A term range =
    let
      val X = valOf (setPart (concl setX))
      val g = gl_of setX
      (* Run range once, at a new variable: it may call build again, with the same library binders. *)
      val w = DefGen.fresh_var ()
      val ranges = allI w (impI (range (hyp (In (EVar w) X :: g) (In (EVar w) X))))
      fun range m = atMember ranges m
      val {graph,function,domain,value} = setFunctionGraph X term setX (in_set o range)
      val into_ = unf def_maps_into_cert [graph,X,A]
      val (xv,_) = dest_fora (rhsOf into_)
      val m = hyp (In (EVar xv) X :: g) (In (EVar xv) X)
      val maps = bwd into_ (allI xv (impI (rw (eqSym (value m)) (In (app graph (EVar xv)) A) (range m))))
      val small = andE2 (fwd (unf def_function_cert [graph]) function)
      val member = bwd (rule (X,A) graph) (andI small (andI function (andI domain maps)))
    in {graph = graph, member = member, value = value, function = function, domain = domain, small = small} end
  (* lambda (X,A) has its own binders;  code term = the function x |-> term x on X *)
  fun lambda (X,A) =
    let
      val hv = DefGen.fresh_var () and xv = DefGen.fresh_var ()
      fun good term h = And (In h (eFunctions (X,A))) (Fa xv (Impl (In (EVar xv) X) (Eq (app h (EVar xv)) (term (EVar xv)))))
      fun code term = CEps (ClassBound hv (good term (EVar hv)))
      (* setX : X set,  range : m : x in X ==> term x in A  (in the context of setX) *)
      fun fact setX term range =
        let
          val {graph,member,value,...} = build setX A term range
          val m = hyp (In (EVar xv) X :: gl_of setX) (In (EVar xv) X)
        in epsFact (ClassBound hv (good term (EVar hv)))
             (exI (Ex hv (good term (EVar hv))) graph (andI member (allI xv (impI (value m))))) end
    in {code = code,
        member = fn s => fn t => fn r => andE1 (fact s t r),
        value = fn s => fn t => fn r => fn m => atMember (andE2 (fact (at s m) t r)) m} end
  (* same : h = k  ==>  h(x) = k(x) *)
  fun applied same x =
    let val (h,k) = dest_eq (concl same)
    in rw same (Eq (app h x) (app k x)) (eqRefl (gl_of same) (app h x)) end
  fun valueAt (X,A) mf mx = #valueIn (facts (X,A) (at mf mx)) mx
  (* rule : (forall x. x in D --> P(x)) --> Q,   k : m : x in D ==> P(x)   ==>  Q
     k runs at a new variable, since the binder of the rule may be free in an enclosing proof. *)
  fun forMembers rule k =
    let val (xv,body) = dest_fora (#1 (dest_impl (concl rule)))
        val (_,D) = dest_in (#1 (dest_impl body))
        val w = DefGen.fresh_var ()
        val all = allI w (impI (k (hyp (In (EVar w) D :: gl_of rule) (In (EVar w) D))))
    in use rule (allI xv (allE all [EVar xv])) end
end
end;

local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules VonNeumannStageKit CardinalKit CardinalMaps ClassProduct InfiniteSquares FunctionsClass
  val law2 = CardinalKit.law2
  fun allIn v D body = Fa v (Impl (In (EVar v) D) (body (EVar v)))
  fun differ p q = Neg (Eq p q)
in
  val thm_functions_agreeing_sub = law "thm_functions_agreeing_sub" [vX,vf,vg] (fn [X,f,g] =>
    suppose [] (And (And (EInject (HPClassFunc f)) (EInject (HPClassFunc g))) (And (Eq (dom f) X) (Eq (dom g) X))) (fn h =>
      suppose (gl_of h) (allIn vx X (fn x => Eq (app f x) (app g x))) (fn same =>
        let
          val g0 = gl_of same
          val pv = DefGen.fresh_var ()
          val p = EVar pv
          val gp = In p f :: g0
          val m = hyp gp (In p f)
          val cfF = andE1 (andE1 h) and cfG = andE2 (andE1 h)
          val pure = andE2 (andE2 (fwd (unf def_family_cert [f]) (andE1 (fwd (unf def_class_function_cert [f]) cfF))))
          val pairs = use (allE (at (fwd (unf def_pure_graph_cert [f]) pure) m) [p]) m
          val agreement = fwd (unf def_graph_agreement_cert [f,g])
            (use (use (allE thm_class_function_agreement [f,g]) cfF) cfG)
          val inside = choose pairs (fn a => fn more => choose more (fn b => fn info =>
            let
              val eq = andE2 (andE2 info)
              val member = rw eq (In (pr (a,b)) f) (at m info)
              val domRule = elem def_big_domain_cert [f] a
              val inX = rw (at (andE1 (andE2 h)) info) (In a X)
                (bwd domRule (andI (andE1 info) (exI (#2 (dest_and (rhsOf domRule))) b member)))
              val first = firstFrom eq
              val values = rw (eqSym first) (Eq (app f (CPr1 p)) (app g (CPr1 p))) (atMember same inX)
            in fwd (use (allE (at agreement info) [p]) values) (at m info) end))
        in subI f g pv inside end)) | _ => err "agreeing")

  val thm_functions_extensional = law "thm_functions_extensional" [vX,vA,vf,vg] (fn [X,A,f,g] =>
    suppose [] (And (In f (eFunctions (X,A))) (In g (eFunctions (X,A)))) (fn h =>
      suppose (gl_of h) (allIn vx X (fn x => Eq (app f x) (app g x))) (fn same =>
        let
          val F = facts (X,A) (at (andE1 h) same) and G = facts (X,A) (at (andE2 h) same)
          fun half f g F G k = forMembers (use (allE thm_functions_agreeing_sub [X,f,g])
            (andI (andI (#cf F) (#cf G)) (andI (#domain F) (#domain G)))) k
        in eqI (half f g F G (atMember same)) (half g f G F (fn m => eqSym (atMember same m))) end)) | _ => err "extensional")
  (* mf, mg : f, g in Functions(X,A);  k : m : x in X ==> f(x) = g(x) *)
  fun extensional (X,A) mf mg k =
    forMembers (use (allE thm_functions_extensional [X,A,subject mf,subject mg]) (andI mf mg)) k

  (* X set, p /= q in A: the subset S of X goes to the function that is p on S and q elsewhere *)
  val thm_power_class_injects_into_functions = law "thm_power_class_injects_into_functions" [vX,vA,vp,vq] (fn [X,A,p,q] =>
    suppose [] (Set X) (fn setX => suppose (gl_of setX) (And (And (In p A) (In q A)) (differ p q)) (fn pq =>
      let
        val F = eFunctions (X,A)
        val g0 = gl_of pq
        val setX = lift g0 setX
        val pA = andE1 (andE1 pq) and qA = andE2 (andE1 pq)
        val vv = DefGen.fresh_var () and yv = DefGen.fresh_var ()
        val y = EVar yv
        (* the choice v in A with (x in S and v = p) or (x not in S and v = q) *)
        fun body S x v = And (In v A) (Or (And (In x S) (Eq v p)) (And (Neg (In x S)) (Eq v q)))
        fun pick S x = ClassBound vv (body S x (EVar vv))
        fun value S x = CEps (pick S x)
        fun valueFact S x gl =
          let val ex = Ex vv (body S x (EVar vv))
              val inS = In x S
              val one = hyp (inS :: gl) inS and two = hyp (Neg inS :: gl) (Neg inS)
          in epsFact (pick S x) (cases gl inS
               (exI ex p (andI (lift (gl_of one) pA) (orI1 (And (Neg inS) (Eq p q)) (andI one (eqRefl (gl_of one) p)))))
               (exI ex q (andI (lift (gl_of two) qA) (orI2 (And inS (Eq q p)) (andI two (eqRefl (gl_of two) q)))))) end
        (* the function itself is chosen too: a chosen term is the same term each time, a graph has a new binder *)
        val fv = DefGen.fresh_var () and xv = DefGen.fresh_var ()
        fun good S f = And (In f F) (Fa xv (Impl (In (EVar xv) X) (body S (EVar xv) (app f (EVar xv)))))
        fun goodOnes S = ClassBound fv (good S (EVar fv))
        fun code S = CEps (goodOnes S)
        fun codeFact S gl =
          let
            val made = build (lift gl setX) A (value S) (fn m => andE1 (valueFact S (subject m) (gl_of m)))
            val m = hyp (In (EVar xv) X :: gl) (In (EVar xv) X)
            val x = EVar xv
            val at_x = rw (eqSym (#value made m)) (body S x (app (#graph made) x)) (valueFact S x (gl_of m))
          in epsFact (goodOnes S) (exI (Ex fv (good S (EVar fv))) (#graph made) (andI (#member made) (allI xv (impI at_x)))) end
        (* x in S, x in X, code S = code T ==> x in T *)
        fun move S T x inS inX same =
          let
            val g = gl_of inS
            val fs = rw (lift g same) (body S x (app (code T) x)) (atMember (andE2 (codeFact S g)) inX)
            val ft = atMember (andE2 (codeFact T g)) inX
            val ds = andE2 fs and dt = andE2 ft
            val (s1,s2) = dest_or (concl ds) and (t1,t2) = dest_or (concl dt)
            val isP = orE ds (andE2 (hyp (s1 :: g) s1))
              (botE (negE (andE1 (hyp (s2 :: g) s2)) (lift (s2 :: g) inS)) (Eq (app (code T) x) p))
            val gt = t2 :: g
            val eq = eqTrans (eqSym (lift gt isP)) (andE2 (hyp gt t2))
          in orE dt (andE1 (hyp (t1 :: g) t1)) (botE (negE (lift gt (andE2 pq)) eq) (In x T)) end
      in injection g0 (Power X) F code
           (fn S => fn m => andE1 (codeFact S (gl_of m)))
           (fn S => fn T => fn mS => fn mT => fn same =>
             let fun half S T mS same =
                   let val m = hyp (In y S :: gl_of same) (In y S)
                   in subI S T yv (move S T y m (into (powSub mS) m) same) end
             in eqI (half S T (at mS same) same) (half T S (at mT same) (eqSym same)) end) end)) | _ => err "power into functions")

  (* X set, e : A <~ P(X):  f |-> {(x,y) in X x X | y in e(f(x))} *)
  val thm_functions_inject_into_power_of_square = law2 "thm_functions_inject_into_power_of_square" (vX,vA) (fn X => fn A =>
    suppose [] (Set X) (fn setX => suppose (gl_of setX) (le A (Power X)) (fn small =>
      withClassInjection A (Power X) small (fn g0 => fn e => fn eIn => fn eCancel =>
        let
          val F = eFunctions (X,A) and Q = prod (X,X)
          val zv = DefGen.fresh_var () and yv = DefGen.fresh_var ()
          fun body f z = And (In z Q) (In (CPr2 z) (e (app f (CPr1 z))))
          fun code f = CKappa (ClassBound zv (body f (EVar zv)))
          val setQ = use (use (allE (Mktd1Reader.theorem "thm_class_product_set") [X,X]) (lift g0 setX)) (lift g0 setX)
        in injection g0 F (Power Q) code
             (fn f => fn m =>
               let val g = In (EVar zv) (code f) :: gl_of m
                   val sub = subI (code f) Q zv (andE1 (andE2 (fwd (kappa_iff (code f) (EVar zv)) (hyp g (In (EVar zv) (code f))))))
               in powIntro sub (subsetSet sub (at setQ m)) end)
             (fn f => fn h => fn mf => fn mh => fn same =>
               extensional (X,A) mf mh (fn m =>
                 let
                   val x = subject m and y = EVar yv
                   val g = gl_of m
                   val vf_ = #valueIn (facts (X,A) (lift g mf)) m and vh_ = #valueIn (facts (X,A) (lift g mh)) m
                   val z = pr (x,y)
                   fun half f h vf_ same =
                     let
                       val E = e (app f x)
                       val my = hyp (In y E :: g) (In y E)
                       val gy = gl_of my
                       val inQ = pairIn (lift gy m) (into (powSub (eIn vf_)) my)
                       val first = lift gy (firstOf (x,y))
                       val second = lift gy (secondOf (x,y))
                       (* y in e(k(x)) <-> (x,y) in code k, through the projections of (x,y) *)
                       fun place k th = rw (eqSym second) (In (CPr2 z) (e (app k (CPr1 z))))
                         (rw (eqSym first) (In y (e (app k (CPr1 z)))) th)
                       fun unplace k th = rw first (In y (e (app k x))) (rw second (In y (e (app k (CPr1 z)))) th)
                       val inF = bwd (kappa_iff (code f) z) (andI (in_set inQ) (andI inQ (place f my)))
                       val inH = rw (lift gy same) (In z (code h)) inF
                     in subI E (e (app h x)) yv (unplace h (andE2 (andE2 (fwd (kappa_iff (code h) z) inH)))) end
                 in eCancel vf_ vh_ (eqI (half f h vf_ (lift g same)) (half h f vh_ (eqSym (lift g same)))) end)) end))))

  (* Two different members make a class of functions on X as large as P(X); no class of at most
     P(X) values makes it larger. *)
  val thm_infinite_functions_cardinality = law "thm_infinite_functions_cardinality" [vX,vA,vp,vq] (fn [X,A,p,q] =>
    suppose [] (And (le om X) (Set X)) (fn inf => suppose (gl_of inf) (And (And (In p A) (In q A)) (differ p q)) (fn pq =>
      suppose (gl_of pq) (le A (Power X)) (fn small =>
        let
          val g = gl_of small
          val setX = lift g (andE2 inf)
          val up = use (use (allE thm_functions_inject_into_power_of_square [X,A]) setX) small
          val square = squareLe (at (andE1 inf) small)
          val upper = leTrans up (use (allE (Mktd1Reader.theorem "thm_power_class_monotone") [prod (X,X),X]) square)
          val lower = use (use (allE thm_power_class_injects_into_functions [X,A,p,q]) setX) (lift g pq)
        in sameSize upper lower end))) | _ => err "functions cardinality")

  (* The diagonal step.  m : i in I,  large : not B <~ D,  every g with rel(g,v) has code g in D,
     and equal codes give equal values v.  Then some v in B has no g with rel(g,v); the chosen one
     is  eps v. v in B /\ not exists g. rel(g,v). *)
  fun diagonalChoice (gv,vv) B rel = ClassBound vv (And (In (EVar vv) B) (Neg (Ex gv (rel (EVar gv) (EVar vv)))))
  fun diagonalFact (gv,vv) B D rel large code range back =
    let
      val g0 = gl_of large
      val pred = diagonalChoice (gv,vv) B rel
      fun taken v = Ex gv (rel (EVar gv) v)
      val v = EVar vv
      val wanted = Ex vv (And (In v B) (Neg (taken v)))
      val g1 = Neg wanted :: g0
      fun witness v = CEps (ClassBound gv (rel (EVar gv) v))
      (* m : v in B ==> rel(witness v, v) *)
      fun found m =
        let val v = subject m
            val g = gl_of m
            val no = Neg (taken v)
            val mno = hyp (no :: g) no
            val isTaken = cases g (taken v) (hyp (taken v :: g) (taken v))
              (botE (negE (hyp (no :: g) (Neg wanted)) (exI wanted v (andI (at m mno) mno))) (taken v))
        in epsFact (ClassBound gv (rel (EVar gv) v)) isTaken end
      val inject = injection g1 B D (fn v => code (witness v))
        (fn _ => fn m => range (found m))
        (fn _ => fn _ => fn mu => fn mv => fn same => back (found mu) (found mv) same)
    in epsFact pred (cases g0 wanted (hyp (wanted :: g0) wanted)
         (botE (negE (lift g1 large) inject) wanted)) end

  (* r : rel i g v  ==>  exists g'. rel i g' v.  Proved at variables and then instantiated, because
     the terms i and v of the diagonal argument bind the name gv themselves. *)
  fun isTaken gv rel (i,g,v) r =
    let val iv = DefGen.fresh_var () and fv = DefGen.fresh_var () and wv = DefGen.fresh_var ()
        val h = rel (EVar iv) (EVar fv) (EVar wv)
        val rule = allI iv (allI fv (allI wv (impI
          (exI (Ex gv (rel (EVar iv) (EVar gv) (EVar wv))) (EVar fv) (hyp (h :: gl_of r) h)))))
    in use (allE rule [i,g,v]) r end

  (* prove : m : x in D ==> P(x)  is run once at a variable, then instantiated (same reason) *)
  fun throughVariable g D prove =
    let val xv = DefGen.fresh_var ()
        val all = allI xv (impI (prove (hyp (In (EVar xv) D :: g) (In (EVar xv) D))))
    in atMember all end

  (* Koenig: the sum of the F(i) is smaller than the product of the G(i). *)
  val thm_koenig = law2 "thm_koenig" (vF,vG) (fn F => fn G =>
    suppose [] (And (Set (dom F)) (Eq (dom G) (dom F))) (fn doms =>
      suppose (gl_of doms) (allIn vx (dom F) (fn x => lt (app F x) (app G x))) (fn less =>
        let
          val I = dom F and P = CPi G and S = CSigma F
          val gl = le P S :: gl_of less
          val gv = DefGen.fresh_var () and vv = DefGen.fresh_var ()
          val bad = withClassInjection P S (hyp gl (le P S)) (fn g0 => fn e => fn eIn => fn eCancel =>
            let
              val setI = lift g0 (andE1 doms)
              fun rel i g v = And (In g P) (And (Eq (CPr1 (e g)) i) (Eq (app g i) v))
              fun pick i = diagonalChoice (gv,vv) (app G i) (rel i)
              fun chosen i = CEps (pick i)
              fun parts mg = use (allE thm_sigma_proj [F,e (subject mg)]) (eIn mg)
              fun factAtVariable m =
                let
                  val i = subject m
                  val large = fwd (unf def_card_less_cert [app F i,app G i]) (atMember less m)
                in diagonalFact (gv,vv) (app G i) (app F i) (rel i) large (fn g => CPr2 (e g))
                     (fn r => rw (andE1 (andE2 r)) (In (CPr2 (e (subject (andE1 r)))) (app F i)) (andE2 (andE1 (parts (andE1 r)))))
                     (fn r => fn s => fn same =>
                       let
                         val g = gl_of same
                         val r = lift g r and s = lift g s
                         val gr = subject (andE1 r) and gs = subject (andE1 s)
                         val firsts = eqTrans (andE1 (andE2 r)) (eqSym (andE1 (andE2 s)))
                         val wr = andE2 (parts (andE1 r)) and ws = andE2 (parts (andE1 s))
                         val mid = rw same (Eq (e gr) (pr (CPr1 (e gr),CPr2 (e gs)))) wr
                         val mid = rw firsts (Eq (e gr) (pr (CPr1 (e gs),CPr2 (e gs)))) mid
                         val equal = eCancel (andE1 r) (andE1 s) (eqTrans mid (eqSym ws))
                         val moved = rw equal (Eq (app gs i) (#2 (dest_eq (concl (andE2 (andE2 r)))))) (andE2 (andE2 r))
                       in eqTrans (eqSym moved) (andE2 (andE2 s)) end)
                end
              val fact = throughVariable g0 I factAtVariable
              val {graph = f,function,domain,value} = setFunctionGraph I chosen setI (fn m => in_set (andE1 (fact m)))
              val domG = lift g0 (andE2 doms)
              val over = unf def_family_membership_over_cert [f,G,dom G]
              val (xv,_) = dest_fora (rhsOf over)
              val mx = hyp (In (EVar xv) (dom G) :: g0) (In (EVar xv) (dom G))
              val mI = rw (at domG mx) (In (EVar xv) I) mx
              val family = TypeFormerModels.family_intro TypeFormerModels.family_membership (f,G)
                (eqTrans domain (eqSym domG)) (bwd over (allI xv (impI
                (rw (eqSym (value mI)) (In (app f (EVar xv)) (app G (EVar xv))) (andE1 (fact mI))))))
              val inP = bwd (allE (Mktd1Reader.theorem "thm_dependent_product_characterization") [G,f])
                (andI function family)
              val m = andE1 (andE1 (parts inP))
              val i = subject m
            in negE (andE2 (fact m)) (isTaken gv rel (i,f,chosen i) (andI inP (andI (eqRefl g0 i) (value m)))) end)
        in bwd (unf def_card_less_cert [S,P]) (negI bad) end)))

  (* Koenig for one class A that is covered by smaller members of S:  kappa < kappa^cf(kappa). *)
  val thm_koenig_cofinality = law2 "thm_koenig_cofinality" (vS,vA) (fn S => fn A =>
    suppose [] (And (Set S) (Sub A (EInject (CHUnion S)))) (fn cover =>
      suppose (gl_of cover) (allIn vx S (fn x => lt x A)) (fn less =>
        let
          val g0 = gl_of less
          val P = eFunctions (S,A)
          val gv = DefGen.fresh_var () and vv = DefGen.fresh_var ()
          val setS = lift g0 (andE1 cover) and sub = lift g0 (andE2 cover)
          val gl = le P A :: g0
          val bad = withClassInjection P A (hyp gl (le P A)) (fn g0 => fn e => fn eIn => fn eCancel =>
            let
              fun rel i g v = And (In g P) (And (In (e g) i) (Eq (app g i) v))
              fun chosen i = CEps (diagonalChoice (gv,vv) A (rel i))
              fun factAtVariable m =
                let
                  val i = subject m
                  val large = fwd (unf def_card_less_cert [i,A]) (atMember less m)
                in diagonalFact (gv,vv) A i (rel i) large e (fn r => andE1 (andE2 r))
                     (fn r => fn s => fn same =>
                       let
                         val r = at r same and s = at s same
                         val gs = subject (andE1 s)
                         val (_,v) = dest_eq (concl (andE2 (andE2 r)))
                         val moved = rw (eCancel (andE1 r) (andE1 s) same) (Eq (app gs i) v) (andE2 (andE2 r))
                       in eqTrans (eqSym moved) (andE2 (andE2 s)) end)
                end
              val fact = throughVariable g0 S factAtVariable
              val {graph = f,member,value,...} = build (lift g0 setS) A chosen (fn m => andE1 (fact m))
            in unionElim (into sub (eIn member)) (fn i => fn info =>
                 let val m = andE1 info
                 in negE (andE2 (fact m)) (isTaken gv rel (i,f,chosen i) (andI (at member m) (andI (andE2 info) (value m)))) end) end)
        in bwd (unf def_card_less_cert [A,P]) (negI bad) end)))
end;
