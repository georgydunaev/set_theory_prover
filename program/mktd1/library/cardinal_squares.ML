(* Exhaustion by rank, and the square of an infinite cardinal.

   Exhaustion: let every member w of W have an ordinal rank R(w), and let K in ON be an ordinal
   that injects into no initial segment { v in W | R(v) c= R(w) }.  Then W <~ K.
   Proof: choose F(a), for a in ON, of least rank among the members of W that are not values of F
   below a.  If W does not inject into K, then F is defined and injective on K, and it misses
   some w in W; all values F(a), a in K, have rank at most R(w), so K injects into the initial
   segment of w. *)
use "mktd1/theories/cardinal_cantor.mktd1";
local
  open GlobVar ThmWithPrf SeqKit CardinalKit CardinalMaps
  fun app f x = EInject (CHValOf (f,x))
  fun img f d = EInject (CHImage (f,d))
  fun ordinalSub onA member =
    let val (t,a) = dest_in (concl member)
    in use (use (allE (Mktd1Reader.theorem "lem_ordinal_member_is_subclass") [a,t]) (at onA member)) member end
  fun inOn onA member =
    let val onTrans = fwd (unf def_transitive_class_cert [on]) (Mktd1Reader.theorem "lem_ordinals_transitive")
        val (_,a) = dest_in (concl member)
    in subE (use (allE (at onTrans member) [a]) (at onA member)) member end
in
  (* Every nonempty subclass of a ranked class has a member of least rank. *)
  val lem_least_rank_member = law "lem_least_rank_member" [vW,vR] (fn [W,R] =>
    let
      val x = EVar vx and y = EVar vy
      val ranked = Fa vx (Impl (In x W) (In (app R x) on))
      val some = Ex vx (In x W)
      val least = Ex vx (And (In x W) (Fa vy (Impl (In y W) (Sub (app R x) (app R y)))))
      val g0 = [some,ranked]
      val cv = DefGen.fresh_var () and wv = DefGen.fresh_var ()
      fun cond c = Ex wv (And (In (EVar wv) W) (Eq (app R (EVar wv)) c))
      val S = CKappa (ClassBound cv (And (In (EVar cv) on) (cond (EVar cv))))
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val subS = subI S on zv (andE1 (andE2 (fwd (kappa_iff S z) (hyp (In z S :: g0) (In z S)))))
      fun rankOn m = use (allE (at (hyp g0 ranked) m) [#1 (dest_in (concl m))]) m
      fun rankIn m =
        let val c = app R (#1 (dest_in (concl m)))
            val onC = rankOn m
        in bwd (kappa_iff S c) (andI (in_set onC) (andI onC
             (exI (cond c) (#1 (dest_in (concl m))) (andI m (eqRefl (gl_of m) c))))) end
      val minimum = allE (Mktd1Reader.theorem "lem_nonempty_ordinal_subclass_has_least_element") [S]
      val nonempty = choose (hyp g0 some) (fn x => fn m =>
        exI (#1 (dest_impl (#2 (dest_impl (concl minimum))))) (app R x) (rankIn m))
      val found = use (use minimum subS) nonempty
    in impI (impI (choose found (fn c => fn info =>
      choose (andE2 (andE2 (fwd (kappa_iff S c) (andE1 info)))) (fn x => fn xInfo =>
        let
          val bound = generalize vy (fn y => suppose (gl_of xInfo) (In y W) (fn m =>
            let
              val b = app R y
              val either = use (allE (at (andE2 info) m) [b]) (rankIn m)
              val (e,l) = dest_or (concl either)
              val g = gl_of either
              val sub = orE either (eq_sub1 (hyp (e :: g) e)) (ordinalSub (rankOn m) (hyp (l :: g) l))
            in rw (eqSym (at (andE2 xInfo) sub)) (Sub (app R x) b) sub end))
        in exI least x (andI (andE1 xInfo) bound) end)))) end
    | _ => err "least rank")

  val thm_exhaustion_by_rank = law "thm_exhaustion_by_rank" [vK,vW,vR] (fn [K,W,R] =>
    let
      val w = EVar vw and v = EVar vv
      val goal = le W K
      val kOn = In K on
      val ranked = Fa vw (Impl (In w W) (In (app R w) on))
      fun seg w = CKappa (ClassBound vv (And (In v W) (Sub (app R v) (app R w))))
      val small = Fa vw (Impl (In w W) (Neg (le K (seg w))))
      val gx = [small,ranked,kOn]
      val none = Neg goal
      val g0 = none :: gx
      val yv = DefGen.fresh_var ()
      fun fresh g y = And (In y W) (Neg (In y (below g eSets)))
      fun psi g x = And (fresh g x) (Fa yv (Impl (fresh g (EVar yv)) (Sub (app R x) (app R (EVar yv)))))
      val contradiction = withEpsRecursion [] psi (fn r =>
        let
          val F = #F r
          (* the hypotheses sit on top of the facts about F: withEpsRecursion takes a closed goal *)
          val c0 = g0 @ #ctx r
          (* below (F|a, V) c= F[a] *)
          fun belowImage a gl =
            let
              val B = below (eRestrict (F,a)) eSets
              val uv = DefGen.fresh_var ()
              val u = EVar uv
              val m = hyp (In u B :: gl) (In u B)
              val rule = elem def_relational_image_cert [F,a] u
              val ex = #2 (dest_and (rhsOf rule))
            in subI B (img F a) uv (belowElim r a m (fn t => fn _ => fn tA => fn eq =>
                 bwd rule (andI (at (in_set m) eq) (exI ex t (andI (at tA eq) eq))))) end
          (* gl |- a c= K  ==>  gl |- exists x in W outside F[a] *)
          val leftover = generalize va (fn a => suppose c0 (Sub a K) (fn aK =>
            let
              val gl = gl_of aK
              val xv = DefGen.fresh_var ()
              val x = EVar xv
              val I = img F a
              val e = Ex xv (And (In x W) (Neg (In x I)))
              val gn = Neg e :: gl
              val gz = In x W :: gn
              val gzn = Neg (In x I) :: gz
              val covered = cases gz (In x I) (hyp (In x I :: gz) (In x I))
                (botE (negE (hyp gzn (Neg e)) (exI e x (andI (hyp gzn (In x W)) (hyp gzn (Neg (In x I)))))) (In x I))
              val onto = surjection gn F a W (subI W I xv covered)
              val bad = leTrans onto (leSub (lift gn aK))
            in cases gl e (hyp (e :: gl) e) (botE (negE (hyp gn none) bad) e) end))
          (* a in K  ==>  psi (F|a, F a) *)
          val stepAll = generalize va (fn a => suppose c0 (In a K) (fn aK =>
            let
              val gl = gl_of aK
              val onK = hyp gl kOn
              val onA = inOn onK aK
              val Ra = eRestrict (F,a)
              val rest = use (allE (lift gl leftover) [a]) (ordinalSub onK aK)
              val uv = DefGen.fresh_var ()
              val left = CKappa (ClassBound uv (fresh Ra (EVar uv)))
              val lv = DefGen.fresh_var ()
              val rankedLeft = allI lv (let val g = In (EVar lv) left :: gl
                                            val m = hyp g (In (EVar lv) left)
                                            val f = andE2 (fwd (kappa_iff left (EVar lv)) m)
                                        in impI (use (allE (hyp g ranked) [EVar lv]) (andE1 f)) end)
              val minimum = allE lem_least_rank_member [left,R]
              val (h1,tail) = dest_impl (concl minimum)
              val (h2,_) = dest_impl tail
              val (hv,_) = dest_fora h1
              val some = choose rest (fn x => fn info =>
                let val mx = andE1 info
                    val notIn = negI (let val h = In x (below Ra eSets)
                                          val g = h :: gl_of info
                                      in negE (lift g (andE2 info)) (subE (belowImage a g) (hyp g h)) end)
                in exI h2 x (bwd (kappa_iff left x) (andI (in_set mx) (andI mx notIn))) end)
              val found = use (use minimum (allI hv (allE rankedLeft [EVar hv]))) some
              val wit = choose found (fn x => fn info =>
                let
                  val g = gl_of info
                  val fx = fwd (kappa_iff left x) (andE1 info)
                  val bound = allI yv (
                    let val h = fresh Ra (EVar yv)
                        val gy = h :: g
                        val hy = hyp gy h
                        val my = bwd (kappa_iff left (EVar yv)) (andI (in_set (andE1 hy)) hy)
                    in impI (use (allE (lift gy (andE2 info)) [EVar yv]) my) end)
                in exI (#exists r Ra) x (andI (andE1 fx) (andI (andE2 fx) bound)) end)
            in #step r onA wit end))
          val gs = concl stepAll :: c0
          fun stepAt m = use (allE (at (hyp gs (concl stepAll)) m) [#1 (dest_in (concl m))]) m
          fun onOf m = inOn (hyp (gl_of m) kOn) m
          (* i in o, o in K, F o = F i is impossible *)
          fun clash inner mo same C =
            let
              val (i,outer) = dest_in (concl inner)
              val novel = andE2 (andE1 (stepAt mo))
              val onO = onOf mo
              val inB = belowIntro r (use (allE thm_set_in_universal_class [i]) (in_set inner)) inner onO
              val moved = rw same (In (app F outer) (below (eRestrict (F,outer)) eSets)) inB
            in botE (negE novel moved) C end
          fun cancel u v mu mv same =
            let
              val tri = use (allE (use (allE (Mktd1Reader.theorem "lem_ordinal_trichotomy") [u]) (onOf mu)) [v]) (onOf mv)
              val (l,rest) = dest_or (concl tri)
              val (e,r') = dest_or rest
              val g = gl_of tri
              val g2 = rest :: g
              val goal = Eq u v
              val gl = l :: g and gr = r' :: g2
            in orE tri (clash (hyp gl l) (lift gl mv) (lift gl same) goal)
                 (orE (hyp g2 rest) (hyp (e :: g2) e)
                    (clash (hyp gr r') (lift gr mu) (eqSym (lift gr same)) goal)) end
          val missed = use (allE (lift gs leftover) [K]) (subRefl gs K)
          val final = choose missed (fn w => fn info =>
            let
              val g = gl_of info
              val mw = andE1 info
              val L = seg w
              val intoL = injection g K L (app F)
                (fn a => fn ma =>
                  let
                    val psiA = stepAt ma
                    val notBelow = negI (
                      let val h = In w (below (eRestrict (F,a)) eSets)
                          val gh = h :: gl_of ma
                          val inA = subE (belowImage a gh) (hyp gh h)
                          val rule = elem def_relational_image_cert [F,a] w
                          val ruleK = elem def_relational_image_cert [F,K] w
                          val ex = #2 (dest_and (rhsOf ruleK))
                          val inK = choose (andE2 (fwd rule inA)) (fn t => fn ti =>
                            bwd ruleK (andI (at (in_set mw) ti) (exI ex t (andI
                              (into (ordinalSub (hyp (gl_of ma) kOn) ma) (andE1 ti)) (andE2 ti)))))
                      in negE (lift gh (andE2 info)) inK end)
                    val bound = use (allE (andE2 psiA) [w]) (andI (at mw ma) notBelow)
                    val member = andE1 (andE1 psiA)
                  in bwd (kappa_iff L (app F a)) (andI (in_set member) (andI member bound)) end)
                cancel
            in negE (use (allE (hyp g small) [w]) mw) intoL end)
        in impI (impI (impI (impI (use (impI final) stepAll)))) end)
    in suppose [] kOn (fn h1 => suppose (gl_of h1) ranked (fn h2 => suppose (gl_of h2) small (fn h3 =>
         cases (gl_of h3) goal (hyp (goal :: gl_of h3) goal) (botE (use (use (use (use contradiction (hyp g0 kOn)) (hyp g0 ranked)) (hyp g0 small)) (hyp g0 none)) goal)))) end
    | _ => err "exhaustion")
end;
