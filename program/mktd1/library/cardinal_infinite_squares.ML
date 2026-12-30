(* The square of an infinite class has the size of the class, and what follows for infinite
   products, sums and unions.

   Order of the proof:
   (1) For ordinals a and b, a x b injects into the ordinal product a b, by division with
       remainder: (x,y) |-> a y + x.
   (2) omega is closed under ordinal sums and products, so n x n injects into a member of omega
       for n in omega.
   (3) a x a <~ a for every ordinal a that contains omega, by induction on a.  If |a| is a member
       of a, use the hypothesis for |a|.  Otherwise a is a cardinal.  Rank the pair (x,y) by
       x U y, the larger of the two.  The pairs of rank at most m lie in (m+1) x (m+1).  If m is in
       omega, (2) applies; otherwise m+1 <~ m x m <~ m by the hypothesis for m.  So these pairs
       inject into a member of a, and a does not inject into them.  thm_exhaustion_by_rank gives
       a x a <~ a.
   (4) A set X has the size of the ordinal |X|; a proper class has the size of every proper class. *)
use "mktd1/library/ordinal_arithmetic_steps.ML";
use "mktd1/theories/cardinal_successor.mktd1";
use "mktd1/theories/cardinal_sums.mktd1";
use "mktd1/theories/exhaustion_by_rank.mktd1";
use "mktd1/library/class_product_steps.ML";
use "mktd1/library/class_sum_steps.ML";
structure InfiniteSquares = struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
       CardinalKit CardinalMaps ClassProduct ClassSum
in
  (* one = succ 0 differs from 0 *)
  val zeroInOne = selfInSucc zeroSet
  (* same : 0 = 1 ==> Bot *)
  fun zeroOne same =
    let val g = gl_of same
    in negE (lift g (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [emp])) (rw (eqSym same) (In emp emp) (lift g zeroInOne)) end
  val oneOm = succOm zeroOm
  (* bc : B <~ A ==> A + B <~ A x omega:  x |-> (x,0), y |-> (y,1) *)
  val lem_sum_injects_into_product_with_omega = CardinalKit.law2 "lem_sum_injects_into_product_with_omega" (vA,vB) (fn A => fn B =>
    suppose [] (le B A) (fn bc =>
      withClassInjection B A bc (fn g => fn h => fn hIn => fn hCancel =>
        sumInjection g A B (prod (A,om)) (fn x => pr (x,emp)) (fn y => pr (h y,one))
          (fn m => pairIn m (at zeroOm m)) (fn m => pairIn (hIn m) (at oneOm m))
          (fn _ => fn _ => fn same => #1 (pairSplit same))
          (fn mu => fn mv => fn same => hCancel mu mv (#1 (pairSplit same)))
          (fn _ => fn _ => fn same => zeroOne (#2 (pairSplit same))))))
  fun sumIntoProduct bc =
    let val (B,A) = leParts bc in use (allE lem_sum_injects_into_product_with_omega [A,B]) bc end
  fun productLe ac bd =
    let val (A,C) = leParts ac and (B,D) = leParts bd
        val g = gl_of (both ac bd)
    in use (use (allE (Mktd1Reader.theorem "thm_class_product_monotone") [A,B,C,D]) (lift g ac)) (lift g bd) end
  fun same xy yx = sameSize (lift (gl_of (both xy yx)) xy) (lift (gl_of (both xy yx)) yx)
end
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
       CardinalKit CardinalMaps ClassProduct ClassSum InfiniteSquares
  val law1 = CardinalKit.law1 and law2 = CardinalKit.law2
  fun square a = prod (a,a)
  fun infinite X = le om X
  fun memberSub onA member =
    let val (t,a) = dest_in (concl member)
    in use (use (allE (Mktd1Reader.theorem "lem_ordinal_member_is_subclass") [a,t]) (at onA member)) member end
in
  (* (1) *)
  val thm_product_injects_into_ordinal_product = law2 "thm_product_injects_into_ordinal_product" (va,vb) (fn a => fn b =>
    suppose [] (And (In a on) (In b on)) (fn ons =>
      injection (gl_of ons) (prod (a,b)) (ordProd (a,b)) (fn z => ordSum (ordProd (a,CPr2 z),CPr1 z))
        (fn _ => fn m => let val p = projections m val ons = at ons m
                         in prodMember (andE1 ons) (andE2 ons) (#second p) (#first p) end)
        (fn u => fn v => fn mu => fn mv => fn same =>
          let
            val p = projections mu and q = projections mv
            val ons = at ons same
            val onA = andE1 ons and onB = andE2 ons
            val rule = use (allE (Mktd1Reader.theorem "thm_ordinal_division_unique") [a,CPr2 u,CPr2 v])
              (andI (andI onA (inOn (#second p) onB)) (inOn (#second q) onB))
            val both_ = use (allE rule [CPr1 u,CPr1 v]) (andI (andI (#first p) (#first q)) same)
          in samePair mu mv (andE2 both_) (andE1 both_) end)))

  (* (2) *)
  val thm_omega_closed_under_sum = law2 "thm_omega_closed_under_sum" (vm,vn) (fn m => fn n =>
    suppose [] (And (In m om) (In n om)) (fn h =>
      let
        val mOm = andE1 h and nv = DefGen.fresh_var ()
        val all = omegaInduction (gl_of h) nv (fn n => In (ordSum (m,n)) om)
          (rw (eqSym (by (Mktd1Reader.theorem "thm_ordinal_sum_zero") [omToOn mOm] [])) (In (ordSum (m,emp)) om) mOm)
          (fn nOm => fn ih =>
            let val n = subject nOm
            in rw (eqSym (by (Mktd1Reader.theorem "thm_ordinal_sum_successor") [at (omToOn mOm) nOm,omToOn nOm] []))
                 (In (ordSum (m,succ n)) om) (succOm ih) end)
      in use (allE all [n]) (andE2 h) end))

  val thm_omega_closed_under_product = law2 "thm_omega_closed_under_product" (vm,vn) (fn m => fn n =>
    suppose [] (And (In m om) (In n om)) (fn h =>
      let
        val mOm = andE1 h and nv = DefGen.fresh_var ()
        val all = omegaInduction (gl_of h) nv (fn n => In (ordProd (m,n)) om)
          (rw (eqSym (by (Mktd1Reader.theorem "thm_ordinal_product_zero") [omToOn mOm] [])) (In (ordProd (m,emp)) om) (at zeroOm mOm))
          (fn nOm => fn ih =>
            let val n = subject nOm
                val sum = use (allE thm_omega_closed_under_sum [ordProd (m,n),m]) (andI ih (at mOm ih))
            in rw (eqSym (by (Mktd1Reader.theorem "thm_ordinal_product_successor") [at (omToOn mOm) nOm,omToOn nOm] []))
                 (In (ordProd (m,succ n)) om) sum end)
      in use (allE all [n]) (andE2 h) end))

  (* (3), the case of a cardinal a *)
  val lem_infinite_cardinal_square = law1 "lem_infinite_cardinal_square" va (fn a =>
    let
      val bv = DefGen.fresh_var ()
      fun claim b = Impl (Sub om b) (le (square b) b)
      val earlier = Fa bv (Impl (In (EVar bv) a) (claim (EVar bv)))
      val W = square a
      fun rank z = binCup (CPr1 z,CPr2 z)
      fun rankOn onA m =
        let val p = projections m
        in use (allE (Mktd1Reader.theorem "lem_ordinal_binary_union") [CPr1 (subject m),CPr2 (subject m)])
             (andI (inOn (#first p) (at onA m)) (inOn (#second p) (at onA m))) end
    in suppose [] (In a on) (fn onA => suppose (gl_of onA) (Sub om a) (fn omA =>
       suppose (gl_of omA) (isCard a) (fn cardA => suppose (gl_of cardA) earlier (fn smaller =>
        let
          val g0 = gl_of smaller
          val onA = lift g0 onA and omA = lift g0 omA
          val own = fwd (allE thm_cardinal_iff_own_cardinality [a]) (lift g0 cardA)
          val {graph,value,...} = classFunctionGraph g0 W rank (fn m => in_set (rankOn onA m))
          val R = graph
          val values = let val zv = DefGen.fresh_var ()
            in allI zv (impI (value (hyp (In (EVar zv) W :: g0) (In (EVar zv) W)))) end
          fun valueAt m = use (allE (at values m) [subject m]) m
          val exhaust = allE (Mktd1Reader.theorem "thm_exhaustion_by_rank") [a,W,R]
          val (_,t1) = dest_impl (concl exhaust)
          val (h2,t2) = dest_impl t1
          val (h3,_) = dest_impl t2
          val ranked = let val (v,_) = dest_fora h2
            in generalize v (fn w => suppose g0 (In w W) (fn m =>
                 rw (eqSym (valueAt m)) (In (app R w) on) (rankOn onA m))) end
          (* no member t of a has a <~ t *)
          fun tooSmall tIn at_ =
            let
              val t = subject tIn
              val onA = at onA at_ and tIn = at tIn at_
              val sub = fwd (allE thm_class_le_iff_cardinality_sub [a,t]) at_
              val subT = use (allE (Mktd1Reader.theorem "lem_ordinal_cardinality_sub") [t]) (inOn tIn onA)
              val aSub = rw (at own at_) (Sub a (CCard t)) sub
            in absurdSelf (into subT (into aSub tIn)) end
          (* m : w in a x a ==> rank w in a *)
          fun rankIn m =
            let
              val w = subject m val p = projections m
              val x = CPr1 w and y = CPr2 w
              val onA = at onA m
              val xOn = inOn (#first p) onA and yOn = inOn (#second p) onA
              fun bounded part sub gl = (* sub : x U y c= part, part in a *)
                subIn (lift gl (rankOn onA m)) (lift gl onA) sub (lift gl part)
              fun union left right gl top =
                let val zv = DefGen.fresh_var () val g = In (EVar zv) (rank w) :: gl
                in subI (rank w) top zv (binCases (x,y) (hyp g (In (EVar zv) (rank w))) left right) end
            in byCases (trichotomy xOn yOn)
                 (fn lt => let val gl = gl_of lt
                    in bounded (#second p) (union (into (memberSub (lift gl yOn) lt)) (fn r => r) gl y) gl end)
                 (fn eq => let val gl = gl_of eq
                    in bounded (#second p) (union (into (eq_sub1 eq)) (fn r => r) gl y) gl end)
                 (fn gt => let val gl = gl_of gt
                    in bounded (#first p) (union (fn l => l) (into (memberSub (lift gl xOn) gt)) gl x) gl end) end
          val small = let val (v,_) = dest_fora h3
            in generalize v (fn w => suppose g0 (In w W) (fn m =>
              let
                val (_,body) = dest_impl (concl (allE (hyp [h3] h3) [w]))
                val h = dest_neg body
                val (_,seg) = leParts (hyp [h] h)
                val g = h :: gl_of m
                val m = lift g m and onA = lift g onA and omA = lift g omA
                val r = rank w and s = succ (rank w)
                val rOn = rankOn onA m and rIn = rankIn m
                (* the pairs of rank at most r lie in (r+1) x (r+1) *)
                val zv = DefGen.fresh_var ()
                val z = EVar zv
                val gz = In z seg :: g
                val info = andE2 (fwd (kappa_iff seg z) (hyp gz (In z seg)))
                val zW = andE1 info
                val bound = rw (valueAt (lift gz m)) (Sub (rank z) r)
                              (rw (valueAt zW) (Sub (rank z) (app R w)) (andE2 info))
                val p = projections zW
                fun part member enter =
                  let
                    val c = subject member
                    val xv = DefGen.fresh_var ()
                    val sub = subI c r xv (into bound (enter (hyp (In (EVar xv) c :: gz) (In (EVar xv) c))))
                  in subCases (inOn member (lift gz onA)) (lift gz rOn) sub oldInSucc
                       (fn eq => rw (eqSym eq) (In c s) (selfInSucc (in_set (at rOn eq)))) end
                val segSub = subI seg (square s) zv
                  (rw (eqSym (#whole p)) (In z (square s))
                     (pairIn (part (#first p) (inLeft (CPr2 z))) (part (#second p) (inRight (CPr1 z)))))
                val reach = leTrans (hyp g h) (leSub segSub)
                fun finite rOm =
                  let val sOm = succOm rOm
                      val ons = andI (omToOn sOm) (omToOn sOm)
                      val tOm = use (allE thm_omega_closed_under_product [s,s]) (andI sOm sOm)
                  in tooSmall (into omA tOm)
                       (leTrans (at reach rOm) (use (allE thm_product_injects_into_ordinal_product [s,s]) ons)) end
                fun infinite omR =
                  let
                    val gl = gl_of omR
                    val below = use (use (allE (at smaller omR) [r]) (at rIn omR)) omR
                    fun equalsR m = andE2 (fwd (elem def_singleton_cert [r] (subject m)) m)
                    val single = injection gl (sng r) r (fn _ => emp) (fn _ => fn m => into omR (at zeroOm m))
                      (fn _ => fn _ => fn mu => fn mv => fn _ => eqTrans (equalsR mu) (eqSym (equalsR mv)))
                    val next = leTrans (lift gl (allE (Mktd1Reader.theorem "thm_union_injects_into_sum") [r,sng r]))
                      (leTrans (sumIntoProduct single) (leTrans (productLe (leRefl gl r) (leSub omR)) below))
                  in tooSmall (at rIn omR) (leTrans (at reach omR) (leTrans (productLe next next) below)) end
              in negI (byCases (trichotomy rOn (lift g omOn)) finite
                   (fn eq => infinite (eq_sub2 eq)) (fn gt => infinite (memberSub (at rOn gt) gt))) end)) end
        in use (use (use exhaust onA) ranked) small end)))) end)

  (* (3) *)
  val thm_infinite_ordinal_square = law1 "thm_infinite_ordinal_square" va (fn a =>
    suppose [] (In a on) (fn onA =>
      let
        fun claim b = Impl (Sub om b) (le (square b) b)
        val tv = DefGen.fresh_var ()
        val all = ordinalInduction (gl_of onA) tv claim (fn onB => fn earlier =>
          let val b = subject onB val c = CCard b
          in suppose (gl_of onB) (Sub om b) (fn omB =>
            let
              val g = gl_of omB
              val onB = lift g onB
              val inC = use (allE (Mktd1Reader.theorem "lem_set_injects_into_ordinal_cardinal") [b]) (in_set onB)
              val onC = andE1 inC
              val toC = lift g (allE lem_class_injects_into_cardinality [b])
              val back = lift g (allE thm_cardinality_injects [b])
            in subCases onC onB (use (allE (Mktd1Reader.theorem "lem_ordinal_cardinality_sub") [b]) onB)
                 (fn cIn =>
                   let
                     val omC = rw (at (Mktd1Reader.theorem "lem_omega_card_eq") cIn) (Sub om c)
                       (fwd (allE thm_class_le_iff_cardinality_sub [om,b]) (leSub (at omB cIn)))
                     val toC = at toC cIn
                   in leTrans (productLe toC toC) (leTrans (use (earlier cIn) omC) (at back cIn)) end)
                 (fn eq =>
                   let
                     val cardB = bwd (allE thm_cardinal_iff_own_cardinality [b]) eq
                     val step = use (use (use (allE lem_infinite_cardinal_square [b]) (at onB eq)) (at omB eq)) cardB
                     val (uv,_) = dest_fora (#1 (dest_impl (concl step)))
                   in use step (generalize uv (fn u => suppose (gl_of eq) (In u b) earlier)) end) end) end)
      in use (allE all [a]) onA end))

  (* (4)  X infinite: omega <~ X *)
  (* rule : (exists y. y in X) --> p,  omega <~ X  ==>  p *)
  fun nonempty rule infX =
    let val (_,X) = leParts infX
        val rule = at rule infX
    in use rule (withClassInjection om X infX (fn g => fn f => fn fIn => fn _ =>
         exI (#1 (dest_impl (concl rule))) (f emp) (fIn (lift g zeroOm)))) end
  val thm_infinite_class_square = law1 "thm_infinite_class_square" vX (fn X =>
    suppose [] (infinite X) (fn inf =>
      bySize (gl_of inf) X
        (fn setX =>
          let
            val inf = at inf setX
            val c = CCard X
            val onC = use (allE thm_set_cardinality_in_on [X]) setX
            val omC = rw (at (Mktd1Reader.theorem "lem_omega_card_eq") setX) (Sub om c)
              (fwd (allE thm_class_le_iff_cardinality_sub [om,X]) inf)
            val toC = at (allE lem_class_injects_into_cardinality [X]) setX
            val back = at (allE thm_cardinality_injects [X]) setX
            val down = leTrans (productLe toC toC)
              (leTrans (use (use (allE thm_infinite_ordinal_square [c]) onC) omC) back)
          in same down (nonempty (allE (Mktd1Reader.theorem "thm_class_injects_into_product") [X,X]) inf) end)
        (fn properX =>
          let val productProper = nonempty (use (allE (Mktd1Reader.theorem "thm_class_product_proper") [X,X]) properX) (at inf properX)
          in use (use (allE (Mktd1Reader.theorem "thm_proper_classes_same_cardinality") [square X,X]) productProper) properX end)))

  (* X infinite ==> X x X <~ X *)
  fun squareLe inf =
    let val (_,X) = leParts inf
    in andE1 (fwd (allE thm_cardinality_eq_iff [square X,X]) (use (allE thm_infinite_class_square [X]) inf)) end

  (* Y <~ X, Y not empty ==> |X x Y| = |X| *)
  val thm_infinite_class_product = law2 "thm_infinite_class_product" (vX,vY) (fn X => fn Y =>
    suppose [] (infinite X) (fn inf => suppose (gl_of inf) (le Y X) (fn yx =>
      suppose (gl_of yx) (Ex vy (In (EVar vy) Y)) (fn some =>
        let val g = gl_of some
            val down = leTrans (productLe (leRefl g X) (lift g yx)) (squareLe (lift g inf))
            val rule = allE (Mktd1Reader.theorem "thm_class_injects_into_product") [X,Y]
        in same down (choose some (fn y => fn m => use rule (exI (#1 (dest_impl (concl rule))) y m))) end))))

  (* Y <~ X ==> |X + Y| = |X| and |X U Y| = |X| *)
  fun sumLe inf yx = leTrans (sumIntoProduct yx)
    (leTrans (productLe (leRefl (gl_of yx) (#2 (leParts yx))) (at inf yx)) (squareLe (at inf yx)))
  val thm_infinite_class_sum = law2 "thm_infinite_class_sum" (vX,vY) (fn X => fn Y =>
    suppose [] (infinite X) (fn inf => suppose (gl_of inf) (le Y X) (fn yx =>
      same (sumLe inf yx) (at (allE (Mktd1Reader.theorem "thm_class_injects_into_sum") [X,Y]) yx))))
  val thm_infinite_class_union = law2 "thm_infinite_class_union" (vX,vY) (fn X => fn Y =>
    suppose [] (infinite X) (fn inf => suppose (gl_of inf) (le Y X) (fn yx =>
      let val zv = DefGen.fresh_var () val g = In (EVar zv) X :: gl_of yx
      in same (leTrans (at (allE (Mktd1Reader.theorem "thm_union_injects_into_sum") [X,Y]) yx) (sumLe inf yx))
              (leSub (subI X (binCup (X,Y)) zv (inLeft Y (hyp g (In (EVar zv) X))))) end)))
end;
