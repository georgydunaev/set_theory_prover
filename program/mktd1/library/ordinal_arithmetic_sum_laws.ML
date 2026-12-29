(* Laws of ordinal sums, from the membership form thm_ordinal_sum_members. *)
use "mktd1/library/ordinal_arithmetic_sum.ML";
structure OrdinalSumKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
in
  fun sumIn ma mb = by thm_ordinal_sum_in_on [ma,mb] []
  fun sumRule g ma mb z = allE (by thm_ordinal_sum_members [lift g ma,lift g mb] []) [z]
  val thm_ordinal_sum_right_monotone = DefGen.verify "thm_ordinal_sum_right_monotone"
    (lawIf [va,vb,vc] (fn [a,b,c] => [In b c] | _ => err "law")
      (fn [a,b,c] => (fn [ma,_,mc] => (fn [m] =>
          let val g = gl_of m val t = ordSum (a,b)
              val rule = sumRule g ma mc t
              val (za,ex) = dest_or (rhsOf rule)
          in bwd rule (orI2 za (exI ex b (andI m (eqRefl g t)))) end
        | _ => err "law") | _ => err "law") | _ => err "law"))
  val thm_ordinal_sum_contains_left = DefGen.verify "thm_ordinal_sum_contains_left"
    (lawIf [va,vb] (fn _ => []) (fn [a,b] => (fn [ma,mb] => (fn _ =>
        let val v = DefGen.fresh_var () val h = In (EVar v) a val g = h :: gl_of ma
            val rule = sumRule g ma mb (EVar v)
        in subI a (ordSum (a,b)) v (bwd rule (orI1 (#2 (dest_or (rhsOf rule))) (hyp g h))) end)
      | _ => err "law") | _ => err "law"))
  (* m : z in a ==> z in a + b *)
  fun sumLeft ma mb m = into (by thm_ordinal_sum_contains_left [ma,mb] []) (lift (longest [ma,mb,m]) m)
  (* m : c in b ==> a + c in a + b *)
  fun sumRight ma mb m =
    let val m = lift (longest [ma,mb,m]) m
    in by thm_ordinal_sum_right_monotone [ma,inOn m (lift (gl_of m) mb),mb] [m] end
  (* m : z in a + b ==> left (z in a), right c (c in b) (z = a + c) *)
  fun sumElim ma mb m left right =
    let val g = longest [ma,mb,m]
        val either = fwd (sumRule g ma mb (subject m)) (lift g m)
        val (za,ex) = dest_or (concl either)
    in orE either (left (hyp (za::g) za))
         (choose (hyp (ex::g) ex) (fn c => fn info => right c (andE1 info) (andE2 info))) end
  (* eq : z = t,  m : t in X  ==>  z in X *)
  fun replaceBy eq m =
    let val g = longest [eq,m]
        val (z,_) = dest_eq (concl eq) and (_,X) = dest_in (concl m)
    in rw (eqSym (lift g eq)) (In z X) (lift g m) end
  fun eqIn eq m = (* eq : t = z, m : t in X ==> z in X *)
    let val g = longest [eq,m] val (_,z) = dest_eq (concl eq) and (_,X) = dest_in (concl m)
    in rw (lift g eq) (In z X) (lift g m) end
  fun inEq m eq = (* m : z in X, eq : X = Y ==> z in Y *)
    let val g = longest [eq,m] val (z,_) = dest_in (concl m) and (_,Y) = dest_eq (concl eq)
    in rw (lift g eq) (In z Y) (lift g m) end
  fun chain e1 e2 = let val g = longest [e1,e2] in eqTrans (lift g e1) (lift g e2) end
  (* eq : s = t ==> ctx s = ctx t *)
  fun congruence f eq = let val (s,t) = dest_eq (concl eq)
    in rw eq (Eq (f s) (f t)) (eqRefl (gl_of eq) (f s)) end
  fun unpack2 f = fn xs => fn ms => (case (xs,ms) of ([a,b],[ma,mb]) => f (a,b) (ma,mb) | _ => err "two variables")
  fun unpack3 f = fn xs => fn ms =>
    (case (xs,ms) of ([a,b,c],[ma,mb,mc]) => f (a,b,c) (ma,mb,mc) | _ => err "three variables")
  fun unpack1 f = fn xs => fn ms => (case (xs,ms) of ([a],[ma]) => f a ma | _ => err "one variable")
  fun law1 v p = law [v] (unpack1 p)
  fun law2 (v,w) p = law [v,w] (unpack2 p)
  fun law3 (u,v,w) p = law [u,v,w] (unpack3 p)
end
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit
  val verify = DefGen.verify
  fun fresh () = DefGen.fresh_var ()
in
  val thm_ordinal_sum_zero = verify "thm_ordinal_sum_zero" (law1 va (fn a => fn ma =>
    let val g = gl_of ma val z0 = lift g zeroOn
    in comprehensive g (ordSum (a,emp)) a
         (fn m => sumElim ma z0 m (fn l => l) (fn c => fn cIn => fn _ => emptyMember cIn (In (subject m) a)))
         (sumLeft ma z0) end))
  val thm_ordinal_sum_successor = verify "thm_ordinal_sum_successor" (law2 (va,vb) (fn (a,b) => fn (ma,mb) =>
    let val g = gl_of ma
        val sb = succOn mb and s = ordSum (a,b) and ms = sumIn ma mb
        val setB = in_set mb
        fun there m = sumElim ma sb m (fn l => oldInSucc (sumLeft ma mb l))
          (fn c => fn cIn => fn eq => succCases b cIn
             (fn old => replaceBy eq (oldInSucc (sumRight ma mb old)))
             (fn same => let val gg = gl_of same
                in replaceBy (chain eq (congruence (fn t => ordSum (a,t)) same)) (selfInSucc (in_set (lift gg ms))) end))
        fun back m = succCases s m
          (fn old => sumElim ma mb old (sumLeft ma sb)
             (fn c => fn cIn => fn eq => replaceBy eq (sumRight ma sb (oldInSucc cIn))))
          (fn same => replaceBy same (sumRight ma sb (lift (gl_of same) (selfInSucc setB))))
    in comprehensive g (ordSum (a,succ b)) (succ s) there back end))
  val thm_ordinal_sum_one = verify "thm_ordinal_sum_one" (law1 va (fn a => fn ma =>
    let val z0 = lift (gl_of ma) zeroOn
    in chain (by thm_ordinal_sum_successor [ma,z0] [])
             (congruence succ (by thm_ordinal_sum_zero [ma] [])) end))

  (* Order: strictly increasing on the right, and so cancellation on the left. *)
  val thm_ordinal_sum_right_monotone = OrdinalSumKit.thm_ordinal_sum_right_monotone
  val thm_ordinal_sum_reflects_order = verify "thm_ordinal_sum_reflects_order"
    (lawIf [va,vb,vc] (fn [a,b,c] => [In (ordSum (a,b)) (ordSum (a,c))] | _ => err "law")
      (fn xs => fn ms => fn es =>
        let val (a,b,c) = (hd xs,List.nth (xs,1),List.nth (xs,2))
            val (ma,mb,mc) = (hd ms,List.nth (ms,1),List.nth (ms,2))
            val m = hd es
        in byCases (trichotomy mb mc) (fn l => l)
             (fn eq => botE (absurdSelf (inEq (lift (gl_of eq) m)
                 (eqSym (congruence (fn t => ordSum (a,t)) eq)))) (In b c))
             (fn gt => botE (absurdSelf (transIn (sumRight ma mb gt) (lift (gl_of gt) m)
                 (lift (gl_of gt) (sumIn ma mc)))) (In b c)) end))
  val thm_ordinal_sum_left_cancellation = verify "thm_ordinal_sum_left_cancellation"
    (lawIf [va,vb,vc] (fn [a,b,c] => [Eq (ordSum (a,b)) (ordSum (a,c))] | _ => err "law")
      (fn xs => fn ms => fn es =>
        let val (a,b,c) = (hd xs,List.nth (xs,1),List.nth (xs,2))
            val (ma,mb,mc) = (hd ms,List.nth (ms,1),List.nth (ms,2))
            val eq = hd es
        in byCases (trichotomy mb mc)
             (fn lt => botE (absurdSelf (replaceBy (eqSym (lift (gl_of lt) eq)) (sumRight ma mc lt))) (Eq b c))
             (fn e => e)
             (fn gt => botE (absurdSelf (replaceBy (lift (gl_of gt) eq) (sumRight ma mb gt))) (Eq b c)) end))
  val thm_ordinal_sum_contains_left = OrdinalSumKit.thm_ordinal_sum_contains_left
  val thm_ordinal_zero_sum = verify "thm_ordinal_zero_sum"
    (renamed [vb] (ordinalInduction [] vb (fn t => Eq (ordSum (emp,t)) t) (fn onB => fn earlier =>
      let val b = subject onB val g = gl_of onB val z0 = lift g zeroOn
      in comprehensive g (ordSum (emp,b)) b
           (fn m => sumElim z0 onB m (fn l => emptyMember l (In (subject m) b))
              (fn c => fn cIn => fn eq => replaceBy (chain eq (earlier cIn)) cIn))
           (fn m => eqIn (earlier m) (sumRight z0 onB m)) end)))
  val thm_ordinal_sum_contains_right = verify "thm_ordinal_sum_contains_right"
    (law2 (va,vb) (fn (a,b) => fn (ma,mb) =>
      let val tv = fresh ()
          val all = ordinalInduction (gl_of ma) tv (fn t => Sub t (ordSum (a,t))) (fn onB => fn earlier =>
            let val b = subject onB val g = gl_of onB val v = fresh () val z = EVar v
                val m = hyp (In z b :: g) (In z b)
            in subI b (ordSum (a,b)) v
                 (subIn (inOn m (lift (gl_of m) onB)) (lift (gl_of m) (sumIn (lift g ma) onB))
                        (earlier m) (sumRight ma onB m)) end)
      in use (allE all [b]) mb end))
  val thm_ordinal_sum_left_monotone = verify "thm_ordinal_sum_left_monotone"
    (lawIf [va,vb,vc] (fn [a,b,c] => [Sub a b] | _ => err "law") (fn xs => fn ms => fn es =>
      let val (a,b,c) = (hd xs,List.nth (xs,1),List.nth (xs,2))
          val (ma,mb,mc) = (hd ms,List.nth (ms,1),List.nth (ms,2))
          val sub = hd es val g0 = gl_of sub
          val ma = lift g0 ma and mb = lift g0 mb
          val tv = fresh ()
          val all = ordinalInduction g0 tv (fn t => Sub (ordSum (a,t)) (ordSum (b,t))) (fn onC => fn earlier =>
            let val t = subject onC val g = gl_of onC val v = fresh ()
                val h = In (EVar v) (ordSum (a,t))
                val X = ordSum (b,t)
            in subI (ordSum (a,t)) X v (sumElim ma onC (hyp (h::g) h)
                 (fn l => sumLeft mb onC (into sub l))
                 (fn d => fn dIn => fn eq =>
                   let val gg = longest [dIn,eq] val dIn = lift gg dIn
                       val dOn = inOn dIn (lift gg onC)
                   in replaceBy eq (subIn (sumIn (lift gg ma) dOn) (sumIn (lift gg mb) (lift gg onC))
                                      (earlier dIn) (sumRight mb onC dIn)) end)) end)
      in use (allE all [c]) (lift g0 mc) end))

  val thm_ordinal_sum_associative = verify "thm_ordinal_sum_associative"
    (law3 (va,vb,vc) (fn (a,b,c) => fn (ma,mb,mc) =>
      let val tv = fresh () val ab = ordSum (a,b) val mab = sumIn ma mb
          val all = ordinalInduction (gl_of ma) tv
            (fn t => Eq (ordSum (ab,t)) (ordSum (a,ordSum (b,t)))) (fn onC => fn earlier =>
            let val t = subject onC val g = gl_of onC
                val ma = lift g ma and mb = lift g mb and mab = lift g mab
                val bt = ordSum (b,t) val mbt = sumIn mb onC
                fun there m = sumElim mab onC m
                  (fn l => sumElim ma mb l (sumLeft ma mbt)
                     (fn d => fn dIn => fn eq => replaceBy eq (sumRight ma mbt (sumLeft mb onC dIn))))
                  (fn e => fn eIn => fn eq =>
                     replaceBy (chain eq (earlier eIn)) (sumRight ma mbt (sumRight mb onC eIn)))
                fun back m = sumElim ma mbt m
                  (fn l => sumLeft mab onC (sumLeft ma mb l))
                  (fn d => fn dIn => fn eq => sumElim mb onC dIn
                     (fn l => replaceBy (lift (gl_of l) eq) (sumLeft mab onC (sumRight ma mb l)))
                     (fn e => fn eIn => fn eq2 =>
                        replaceBy (chain (chain eq (congruence (fn x => ordSum (a,x)) eq2)) (eqSym (earlier eIn)))
                                  (sumRight mab onC eIn)))
            in comprehensive g (ordSum (ab,t)) (ordSum (a,bt)) there back end)
      in use (allE all [c]) mc end))

  (* Subtraction: for a c= b exactly one ordinal c has a + c = b. *)
  val thm_ordinal_subtraction = verify "thm_ordinal_subtraction"
    (lawIf [va,vb] (fn [a,b] => [Sub a b] | _ => err "law") (fn xs => fn ms => fn es =>
      let val (a,b) = (hd xs,List.nth (xs,1))
          val sub = hd es val g = gl_of sub
          val ma = lift g (hd ms) and mb = lift g (List.nth (ms,1))
          val wanted = Ex vc (And (In (EVar vc) on) (Eq (ordSum (a,EVar vc)) b))
          fun found c onC eq = exI wanted c (conjAll [onC,eq])
          val s = ordSum (a,b)
      in subCases mb (sumIn ma mb) (by thm_ordinal_sum_contains_right [ma,mb] [])
           (fn lt => sumElim ma mb lt
              (fn l => botE (absurdSelf (into (lift (gl_of l) sub) l)) wanted)
              (fn c => fn cIn => fn eq => found c (inOn cIn (lift (gl_of cIn) mb)) (eqSym eq)))
           (fn eq => found b (lift (gl_of eq) mb) (eqSym eq)) end))
end;
