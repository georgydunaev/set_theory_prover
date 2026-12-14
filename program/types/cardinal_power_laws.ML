(* The laws of the cardinal power, for classes of functions with a set as domain.

   thm_functions_monotone_values:  X set, A <~ B           -->  Functions(X,A) <~ Functions(X,B)
   thm_functions_monotone_domain:  Y set, X <~ Y, A has a member
                                                            -->  Functions(X,A) <~ Functions(Y,A)
   thm_functions_size_cong:        X, Y sets, |X| = |Y|, |A| = |B|, A has a member
                                                            -->  |Functions(X,A)| = |Functions(Y,B)|
   thm_functions_into_product:     X set                    -->  |Functions(X,A x B)| = |Functions(X,A) x Functions(X,B)|
   thm_functions_on_product:       X, Y sets                -->  |Functions(X x Y,A)| = |Functions(Y,Functions(X,A))|
   thm_functions_on_sum:           X, Y sets                -->  |Functions(X + Y,A)| = |Functions(X,A) x Functions(Y,A)|

   thm_two_valued_functions:       X set, p /= q sets       -->  |Functions(X,{p,q})| = |P(X)|

   Every map below sends p to the function x |-> term p x.  The kernel chooses that function with
   eps instead of writing its graph, so that the same p always gives the same term. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit CardinalKit CardinalMaps ClassProduct ClassSum FunctionsClass
  val law3 = CardinalKit.law3
  val F = eFunctions
  (* lambda (X,A) has its own binders;  code term = the function x |-> term x on X *)
  fun lambda (X,A) =
    let
      val hv = DefGen.fresh_var () and xv = DefGen.fresh_var ()
      fun good term h = And (In h (F (X,A))) (Fa xv (Impl (In (EVar xv) X) (Eq (app h (EVar xv)) (term (EVar xv)))))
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
  (* p = q ==> pr1 p = pr1 q and h(x) = h(y) *)
  fun argument same h =
    let val (x,y) = dest_eq (concl same)
    in rw same (Eq (app h x) (app h y)) (eqRefl (gl_of same) (app h x)) end
  fun valueAt (X,A) mf mx = #valueIn (facts (X,A) (at mf mx)) mx
  fun hasMember A = Ex vy (In (EVar vy) A)
  fun first g a b = lift g (freshAll thm_dunaev_first_projection [a,b])
  fun second g a b = lift g (freshAll thm_dunaev_second_projection [a,b])
in
  val thm_functions_monotone_values = law3 "thm_functions_monotone_values" (vX,vA,vB) (fn X => fn A => fn B =>
    suppose [] (Set X) (fn setX => suppose (gl_of setX) (le A B) (fn small =>
      withClassInjection A B small (fn g0 => fn e => fn eIn => fn eCancel =>
        let
          val L = lambda (X,B)
          fun term f x = e (app f x)
          fun range mf mx = eIn (valueAt (X,A) mf mx)
          fun at_ get mf = get (at setX mf) (term (subject mf)) (range mf)
        in injection g0 (F (X,A)) (F (X,B)) (fn f => #code L (term f))
             (fn _ => at_ (#member L))
             (fn _ => fn _ => fn mf => fn mg => fn same => extensional (X,A) mf mg (fn mx =>
               eCancel (valueAt (X,A) mf mx) (valueAt (X,A) mg mx)
                 (eqTrans (eqSym (at_ (#value L) (at mf mx) mx))
                   (eqTrans (applied (at same mx) (subject mx)) (at_ (#value L) (at mg mx) mx))))) end))))

  (* f on X goes to the function on Y that is f(x) at j(x) and a fixed member of A outside j"X *)
  val thm_functions_monotone_domain = law3 "thm_functions_monotone_domain" (vX,vY,vA) (fn X => fn Y => fn A =>
    suppose [] (Set Y) (fn setY => suppose (gl_of setY) (le X Y) (fn small => suppose (gl_of small) (hasMember A) (fn some =>
      choose some (fn a => fn ma => withClassInjection X Y (at small ma) (fn g0 => fn j => fn jIn => fn jCancel =>
        let
          val L = lambda (Y,A)
          val uv = DefGen.fresh_var ()
          fun body y u = And (In u X) (Eq (j u) y)
          fun back y = CEps (ClassBound uv (body y (EVar uv)))
          fun hit y = Ex uv (body y (EVar uv))
          fun term f y = iff_ (hit y) (app f (back y)) a
          fun range mf my =
            let
              val y = subject my and f = subject mf
              val g = gl_of my
              val yes = hyp (hit y :: g) (hit y) and no = hyp (Neg (hit y) :: g) (Neg (hit y))
              val goal = In (term f y) A
            in cases g (hit y)
                 (rw (eqSym (ifYes yes (app f (back y)) a)) goal
                   (valueAt (X,A) mf (andE1 (epsFact (ClassBound uv (body y (EVar uv))) yes))))
                 (rw (eqSym (ifNo (hit y) no (app f (back y)) a)) goal (at ma no)) end
          fun at_ get mf = get (at setY mf) (term (subject mf)) (range mf)
          (* mx : x in X  ==>  (code f)(j x) = f(x) *)
          fun value mf mx =
            let
              val x = subject mx and f = subject mf
              val y = j x
              val yes = exI (hit y) x (andI mx (eqRefl (gl_of mx) y))
              val found = epsFact (ClassBound uv (body y (EVar uv))) yes
              val same = jCancel (andE1 found) mx (andE2 found)
            in eqTrans (at_ (#value L) (at mf mx) (jIn mx)) (eqTrans (ifYes yes (app f (back y)) a) (argument same f)) end
        in injection g0 (F (X,A)) (F (Y,A)) (fn f => #code L (term f))
             (fn _ => at_ (#member L))
             (fn _ => fn _ => fn mf => fn mg => fn same => extensional (X,A) mf mg (fn mx =>
               eqTrans (eqSym (value mf mx)) (eqTrans (applied (at same mx) (j (subject mx))) (value mg mx)))) end))))))

  val thm_functions_size_cong = law "thm_functions_size_cong" [vX,vY,vA,vB] (fn [X,Y,A,B] =>
    suppose [] (And (Set X) (Set Y)) (fn sets => suppose (gl_of sets) (And (Eq (CCard X) (CCard Y)) (Eq (CCard A) (CCard B))) (fn sizes =>
      suppose (gl_of sizes) (hasMember A) (fn some =>
        let
          val g = gl_of some
          val (xy,yx) = sizeParts (lift g (andE1 sizes)) and (ab,ba) = sizeParts (lift g (andE2 sizes))
          val setX = lift g (andE1 sets) and setY = lift g (andE2 sets)
          val someB = choose some (fn _ => fn m => withClassInjection A B (at ab m) (fn g => fn _ => fn eIn => fn _ =>
            let val r = eIn (lift g m) in exI (hasMember B) (subject r) r end))
          fun one (X,Y,A,B) setX setY xy ab someB = leTrans
            (use (use (freshAll thm_functions_monotone_values [X,A,B]) setX) ab)
            (use (use (use (freshAll thm_functions_monotone_domain [X,Y,B]) setY) xy) someB)
        in sameSize (one (X,Y,A,B) setX setY xy ab someB) (one (Y,X,B,A) setY setX yx ba some) end))) | _ => err "cong")

  (* (kappa mu)^nu = kappa^nu mu^nu *)
  val thm_functions_into_product = law3 "thm_functions_into_product" (vX,vA,vB) (fn X => fn A => fn B =>
    suppose [] (Set X) (fn setX =>
      let
        val g0 = gl_of setX
        val P = prod (A,B) and Q = prod (F (X,A),F (X,B))
        val L1 = lambda (X,A) and L2 = lambda (X,B) and L = lambda (X,P)
        fun t1 f x = CPr1 (app f x) and t2 f x = CPr2 (app f x)
        fun one get mf = get (at setX mf) (t1 (subject mf)) (fn mx => #first (projections (valueAt (X,P) mf mx)))
        fun two get mf = get (at setX mf) (t2 (subject mf)) (fn mx => #second (projections (valueAt (X,P) mf mx)))
        val up = injection g0 (F (X,P)) Q (fn f => pr (#code L1 (t1 f),#code L2 (t2 f)))
          (fn _ => fn mf => pairIn (one (#member L1) mf) (two (#member L2) mf))
          (fn _ => fn _ => fn mf => fn mg => fn same =>
            let val (s1,s2) = pairSplit same
            in extensional (X,P) mf mg (fn mx =>
                 let
                   val x = subject mx
                   fun part get s = eqTrans (eqSym (get (at mf mx) mx)) (eqTrans (applied (at s mx) x) (get (at mg mx) mx))
                 in samePair (valueAt (X,P) mf mx) (valueAt (X,P) mg mx)
                      (part (one (#value L1)) s1) (part (two (#value L2)) s2) end) end)
        fun t p x = pr (app (CPr1 p) x,app (CPr2 p) x)
        fun join get mp =
          let val h = projections mp
          in get (at setX mp) (t (subject mp))
               (fn mx => pairIn (valueAt (X,A) (#first h) mx) (valueAt (X,B) (#second h) mx)) end
        val down = injection g0 Q (F (X,P)) (fn p => #code L (t p))
          (fn _ => fn mp => join (#member L) mp)
          (fn _ => fn _ => fn mp => fn mq => fn same =>
            let
              val hp = projections mp and hq = projections mq
              fun values mx = pairSplit (eqTrans (eqSym (join (#value L) (at mp mx) mx))
                (eqTrans (applied (at same mx) (subject mx)) (join (#value L) (at mq mx) mx)))
            in samePair mp mq (extensional (X,A) (#first hp) (#first hq) (#1 o values))
                 (extensional (X,B) (#second hp) (#second hq) (#2 o values)) end)
      in sameSize up down end))

  (* (kappa^mu)^nu = kappa^(mu nu):  f |-> (y |-> (x |-> f(x,y))) *)
  val thm_functions_on_product = law3 "thm_functions_on_product" (vX,vY,vA) (fn X => fn Y => fn A =>
    suppose [] (And (Set X) (Set Y)) (fn sets =>
      let
        val g0 = gl_of sets
        val setX = andE1 sets and setY = andE2 sets
        val P = prod (X,Y) and K = F (X,A)
        val setP = use (use (freshAll thm_class_product_set [X,Y]) setX) setY
        val inner = lambda (X,A) and outer = lambda (Y,K) and flat = lambda (P,A)
        fun ti f y x = app f (pr (x,y))
        fun inside get mf my = get (at setX my) (ti (subject mf) (subject my)) (fn mx => valueAt (P,A) mf (pairIn mx (at my mx)))
        fun to f y = #code inner (ti f y)
        fun outside get mf = get (at setY mf) (to (subject mf)) (throughVariable (gl_of mf) Y (inside (#member inner) mf))
        val up = injection g0 (F (P,A)) (F (Y,K)) (fn f => #code outer (to f))
          (fn _ => fn mf => outside (#member outer) mf)
          (fn f => fn h => fn mf => fn mh => fn same => extensional (P,A) mf mh (fn mz =>
            let
              val {first=mx,second=my,whole} = projections mz
              val x = subject mx and y = subject my
              val curried = eqTrans (eqSym (outside (#value outer) (at mf mz) my))
                (eqTrans (applied (at same mz) y) (outside (#value outer) (at mh mz) my))
              val atPair = eqTrans (eqSym (inside (#value inner) mf my mx))
                (eqTrans (applied curried x) (inside (#value inner) mh my mx))
            in eqTrans (argument whole f) (eqTrans atPair (eqSym (argument whole h))) end))
        fun tf k z = app (app k (CPr2 z)) (CPr1 z)
        fun all get mk = get (at setP mk) (tf (subject mk)) (fn mz =>
          let val h = projections mz in valueAt (X,A) (valueAt (Y,K) mk (#second h)) (#first h) end)
        val down = injection g0 (F (Y,K)) (F (P,A)) (fn k => #code flat (tf k))
          (fn _ => fn mk => all (#member flat) mk)
          (fn _ => fn _ => fn mk => fn ml => fn same => extensional (Y,K) mk ml (fn my =>
            extensional (X,A) (valueAt (Y,K) mk my) (valueAt (Y,K) ml my) (fn mx =>
              let
                val x = subject mx and y = subject my
                val g = gl_of mx
                val mz = pairIn mx (at my mx)
                (* (flat k)(x,y) = k(y)(x) *)
                fun there mk =
                  let val k = subject mk
                      val e = all (#value flat) (at mk mx) mz
                      val lhs = app (#code flat (tf k)) (pr (x,y))
                      val e1 = rw (second g x y) (Eq lhs (app (app k y) (CPr1 (pr (x,y))))) e
                  in rw (first g x y) (Eq lhs (app (app k y) x)) e1 end
              in eqTrans (eqSym (there mk)) (eqTrans (applied (at same mx) (pr (x,y))) (there ml)) end)))
      in sameSize up down end))

  (* kappa^(mu + nu) = kappa^mu kappa^nu *)
  val thm_functions_on_sum = law3 "thm_functions_on_sum" (vX,vY,vA) (fn X => fn Y => fn A =>
    suppose [] (And (Set X) (Set Y)) (fn sets =>
      let
        val g0 = gl_of sets
        val setX = andE1 sets and setY = andE2 sets
        val S = csum (X,Y) and Q = prod (F (X,A),F (Y,A))
        val setS = use (use (freshAll thm_class_sum_set [X,Y]) setX) setY
        val L1 = lambda (X,A) and L2 = lambda (Y,A) and L = lambda (S,A)
        fun t1 f x = app f (pr (x,tag0)) and t2 f y = app f (pr (y,tag1))
        fun one get mf = get (at setX mf) (t1 (subject mf)) (fn mx => valueAt (S,A) mf (inl Y mx))
        fun two get mf = get (at setY mf) (t2 (subject mf)) (fn my => valueAt (S,A) mf (inr X my))
        val up = injection g0 (F (S,A)) Q (fn f => pr (#code L1 (t1 f),#code L2 (t2 f)))
          (fn _ => fn mf => pairIn (one (#member L1) mf) (two (#member L2) mf))
          (fn f => fn h => fn mf => fn mh => fn same =>
            let
              val (s1,s2) = pairSplit same
              fun part get s {first=mx,whole,tag=_} = eqTrans (argument whole f) (eqTrans
                (eqTrans (eqSym (get (at mf mx) mx)) (eqTrans (applied (at s mx) (subject mx)) (get (at mh mx) mx)))
                (eqSym (argument whole h)))
            in extensional (S,A) mf mh (fn mz => sumCases mz (part (one (#value L1)) s1) (part (two (#value L2)) s2)) end)
        fun isLeft z = Eq (CPr2 z) tag0
        fun t p z = iff_ (isLeft z) (app (CPr1 p) (CPr1 z)) (app (CPr2 p) (CPr1 z))
        fun notLeft z tag = negI (tagClash_ (hyp (isLeft z :: gl_of tag) (isLeft z)) tag)
        and tagClash_ e0 e1 = negE (at tagsDiffer e0) (eqTrans (eqSym e0) (at e1 e0))
        fun join get mp =
          let val h = projections mp and p = subject mp
          in get (at setS mp) (t p) (fn mz =>
               let val z = subject mz
                   val a = app (CPr1 p) (CPr1 z) and b = app (CPr2 p) (CPr1 z)
                   val goal = In (t p z) A
               in sumCases mz
                    (fn {first=mx,tag,...} => rw (eqSym (ifYes tag a b)) goal (valueAt (X,A) (#first h) mx))
                    (fn {first=my,tag,...} => rw (eqSym (ifNo (isLeft z) (notLeft z tag) a b)) goal (valueAt (Y,A) (#second h) my)) end) end
        (* (code p)(x,0) = pr1 p (x) and (code p)(y,1) = pr2 p (y) *)
        fun leftValue mp mx =
          let val x = subject mx and p = subject mp and g = gl_of mx
              val z = pr (x,tag0)
              val v = eqTrans (join (#value L) (at mp mx) (inl Y mx))
                (ifYes (second g x tag0) (app (CPr1 p) (CPr1 z)) (app (CPr2 p) (CPr1 z)))
          in rw (first g x tag0) (Eq (app (#code L (t p)) z) (app (CPr1 p) x)) v end
        fun rightValue mp my =
          let val y = subject my and p = subject mp and g = gl_of my
              val z = pr (y,tag1)
              val v = eqTrans (join (#value L) (at mp my) (inr X my))
                (ifNo (isLeft z) (notLeft z (second g y tag1)) (app (CPr1 p) (CPr1 z)) (app (CPr2 p) (CPr1 z)))
          in rw (first g y tag1) (Eq (app (#code L (t p)) z) (app (CPr2 p) y)) v end
        val down = injection g0 Q (F (S,A)) (fn p => #code L (t p))
          (fn _ => fn mp => join (#member L) mp)
          (fn _ => fn _ => fn mp => fn mq => fn same =>
            let
              val hp = projections mp and hq = projections mq
              fun part value tag mx = eqTrans (eqSym (value mp mx))
                (eqTrans (applied (at same mx) (pr (subject mx,tag))) (value mq mx))
            in samePair mp mq (extensional (X,A) (#first hp) (#first hq) (part leftValue tag0))
                 (extensional (Y,A) (#second hp) (#second hq) (part rightValue tag1)) end)
      in sameSize up down end))

  (* 2^kappa is the size of the power set:  f |-> {x in X | f(x) = p} *)
  val thm_two_valued_functions = law "thm_two_valued_functions" [vX,vp,vq] (fn [X,p,q] =>
    suppose [] (Set X) (fn setX => suppose (gl_of setX) (And (And (Set p) (Set q)) (Neg (Eq p q))) (fn pq =>
      let
        val g0 = gl_of pq
        val T = up (p,q)
        val setX = lift g0 setX
        val xv = DefGen.fresh_var () and yv = DefGen.fresh_var ()
        fun inPair t setT which = bwd (elem def_upair_cert [p,q] t) (andI setT which)
        val setP = andE1 (andE1 pq) and setQ = andE2 (andE1 pq)
        val pT = inPair p setP (orI1 (Eq p q) (eqRefl g0 p)) and qT = inPair q setQ (orI2 (Eq q p) (eqRefl g0 q))
        fun code f = CKappa (ClassBound xv (And (In (EVar xv) X) (Eq (app f (EVar xv)) p)))
        fun inside f m = andE2 (fwd (kappa_iff (code f) (subject m)) m)
        val up_ = injection g0 (F (X,T)) (Power X) code
          (fn f => fn mf =>
            let val m = hyp (In (EVar yv) (code f) :: gl_of mf) (In (EVar yv) (code f))
                val sub = subI (code f) X yv (andE1 (inside f m))
            in powIntro sub (subsetSet sub (at setX mf)) end)
          (fn f => fn h => fn mf => fn mh => fn same => extensional (X,T) mf mh (fn mx =>
            let
              val x = subject mx
              fun either k mk = andE2 (fwd (elem def_upair_cert [p,q] (app k x)) (valueAt (X,T) mk mx))
              (* e : k(x) = p, codes equal  ==>  l(x) = p *)
              fun carry l codes e =
                let val (kx,_) = dest_eq (concl e)
                    val k = #1 (valOf (case kx of EInject h => destCHValOf h | _ => NONE))
                    val m = bwd (kappa_iff (code k) x) (andI (in_set (at mx e)) (andI (at mx e) e))
                in andE2 (inside l (rw (at codes e) (In x (code l)) m)) end
              val g = gl_of mx
              val fp = Eq (app f x) p and fq = Eq (app f x) q
              val one = hyp (fp :: g) fp and two = hyp (fq :: g) fq
              val hp = Eq (app h x) p and hq = Eq (app h x) q
              val three = hyp (hp :: gl_of two) hp and four = hyp (hq :: gl_of two) hq
            in orE (either f mf)
                 (eqTrans one (eqSym (carry h same one)))
                 (orE (at (either h mh) two)
                   (eqTrans (carry f (eqSym same) three) (eqSym three))
                   (eqTrans (at two four) (eqSym four))) end))
        val down = use (use (freshAll thm_power_class_injects_into_functions [X,T,p,q]) setX)
          (andI (andI pT qT) (andE2 pq))
      in sameSize up_ down end)) | _ => err "two values")
end;
