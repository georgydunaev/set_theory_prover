(* Laws of ordinal products, from the membership form thm_ordinal_product_members. *)
use "mktd1/library/ordinal_arithmetic_product.ML";
structure OrdinalProductKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit
in
  fun prodIn ma mb = by thm_ordinal_product_in_on [ma,mb] []
  fun prodRule g ma mb z = allE (by thm_ordinal_product_members [lift g ma,lift g mb] []) [z]
  (* m : z in a * b ==> k c (c in b) r (r in a) (z = (a * c) + r) *)
  fun prodElim ma mb m k =
    let val g = longest [ma,mb,m]
        val ex = fwd (prodRule g ma mb (subject m)) (lift g m)
    in choose ex (fn c => fn info => choose (andE2 info) (fn r => fn rInfo =>
         k c (lift (gl_of rInfo) (andE1 info)) r (andE1 rInfo) (andE2 rInfo))) end
  val thm_ordinal_product_member = DefGen.verify "thm_ordinal_product_member"
    (lawIf [va,vb,vc,vd] (fn [a,b,c,d] => [In c b,In d a] | _ => err "law")
      (fn [a,b,c,r] => (fn [ma,mb,_,_] => (fn [cIn,rIn] =>
          let val g = gl_of rIn
              val z = ordSum (ordProd (a,c),r)
              val rule = prodRule g ma mb z
              val ex = rhsOf rule
              val (_,innerEx) = dest_and (#2 (dest_ex ex))
              val (rv,_) = dest_ex innerEx
              val inner = Ex rv (And (In (EVar rv) a) (Eq z (ordSum (ordProd (a,c),EVar rv))))
          in bwd rule (exI ex c (andI cIn (exI inner r (andI rIn (eqRefl g z))))) end
        | _ => err "law") | _ => err "law") | _ => err "law"))
  (* cIn : c in b, rIn : r in a ==> (a * c) + r in a * b *)
  fun prodMember ma mb cIn rIn =
    let val g = longest [ma,mb,cIn,rIn]
        val cIn = lift g cIn and rIn = lift g rIn
    in by thm_ordinal_product_member [ma,mb,inOn cIn (lift g mb),inOn rIn (lift g ma)] [cIn,rIn] end
  fun assocSum ma mb mc = by thm_ordinal_sum_associative [ma,mb,mc] []
  fun laws3 names extra p = lawIf names extra
    (fn xs => fn ms => fn es => case (xs,ms) of ([a,b,c],[ma,mb,mc]) =>
        let val g = longest (ms @ es) in p (a,b,c) (lift g ma,lift g mb,lift g mc) es end | _ => err "three variables")
  fun laws2 names extra p = lawIf names extra
    (fn xs => fn ms => fn es => case (xs,ms) of ([a,b],[ma,mb]) =>
        let val g = longest (ms @ es) in p (a,b) (lift g ma,lift g mb) es end | _ => err "two variables")
  val oneOn = succOn zeroOn
  val one = succ emp
  (* zero belongs to every nonempty ordinal *)
  val lem_ordinal_with_member_contains_zero = lawUnder "lem_ordinal_with_member_contains_zero" [va,vx]
    (fn [a,r] => [In a on,In r a] | _ => err "ordinal")
    (fn [a,_] => (fn [ma,m] =>
        byCases (trichotomy (lift (gl_of m) zeroOn) ma) (fn l => l)
          (fn eq => emptyMember (inEq (lift (gl_of eq) m) (eqSym eq)) (In emp a))
          (fn gt => emptyMember gt (In emp a))
      | _ => err "ordinal") | _ => err "ordinal")
  fun nonzero ma m =  (* m : r in a ==> 0 in a *)
    let val (r,a) = dest_in (concl m) in citeLaw lem_ordinal_with_member_contains_zero [a,r] [ma,m] end
  fun oneCases m goal k = (* m : r in 1 ==> k (r = 0) *)
    succCases emp m (fn l => emptyMember l goal) k
end
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit OrdinalProductKit
  val verify = DefGen.verify
  fun fresh () = DefGen.fresh_var ()
  fun inductionAt mb property step =
    use (allE (ordinalInduction (gl_of mb) (fresh ()) property step) [subject mb]) mb
in
  val thm_ordinal_product_zero = verify "thm_ordinal_product_zero" (law1 va (fn a => fn ma =>
    let val g = gl_of ma val z0 = lift g zeroOn
    in comprehensive g (ordProd (a,emp)) emp
         (fn m => prodElim ma z0 m (fn c => fn cIn => fn _ => fn _ => fn _ => emptyMember cIn (In (subject m) emp)))
         (fn m => emptyMember m (In (subject m) (ordProd (a,emp)))) end))
  val thm_ordinal_zero_product = verify "thm_ordinal_zero_product" (law1 va (fn a => fn ma =>
    let val g = gl_of ma val z0 = lift g zeroOn
    in comprehensive g (ordProd (emp,a)) emp
         (fn m => prodElim z0 ma m (fn _ => fn _ => fn _ => fn rIn => fn _ => emptyMember rIn (In (subject m) emp)))
         (fn m => emptyMember m (In (subject m) (ordProd (emp,a)))) end))
  val thm_ordinal_product_successor = verify "thm_ordinal_product_successor" (law2 (va,vb) (fn (a,b) => fn (ma,mb) =>
    let val g = gl_of ma val sb = succOn mb val p = ordProd (a,b) val mp = prodIn ma mb
        fun there m = prodElim ma sb m (fn c => fn cIn => fn r => fn rIn => fn eq => succCases b cIn
          (fn old => replaceBy (lift (gl_of old) eq) (sumLeft mp ma (prodMember ma mb old rIn)))
          (fn same => replaceBy (chain eq (congruence (fn t => ordSum (ordProd (a,t),r)) same))
                                (lift (gl_of same) (sumRight mp ma rIn))))
        fun back m = sumElim mp ma m
          (fn old => prodElim ma mb old (fn c => fn cIn => fn r => fn rIn => fn eq =>
             replaceBy eq (prodMember ma sb (oldInSucc cIn) rIn)))
          (fn r => fn rIn => fn eq =>
             replaceBy eq (prodMember ma sb (lift (gl_of rIn) (selfInSucc (in_set mb))) rIn))
    in comprehensive g (ordProd (a,succ b)) (ordSum (p,a)) there back end))
  val thm_ordinal_product_one = verify "thm_ordinal_product_one" (law1 va (fn a => fn ma =>
    let val z0 = lift (gl_of ma) zeroOn
    in chain (by thm_ordinal_product_successor [ma,z0] [])
         (chain (congruence (fn t => ordSum (t,a)) (by thm_ordinal_product_zero [ma] []))
                (use (allE thm_ordinal_zero_sum [a]) ma)) end))
  val thm_ordinal_one_product = verify "thm_ordinal_one_product"
    (renamed [vb] (ordinalInduction [] vb (fn t => Eq (ordProd (one,t)) t) (fn onB => fn earlier =>
      let val b = subject onB val g = gl_of onB val m1 = lift g oneOn
          fun plusZero cOn = by thm_ordinal_sum_zero [prodIn (lift (gl_of cOn) m1) cOn] []
          fun there m = prodElim m1 onB m (fn c => fn cIn => fn r => fn rIn => fn eq =>
            oneCases rIn (In (subject m) b) (fn r0 =>
              let val gg = gl_of r0 val cIn = lift gg cIn
                  val z = chain eq (chain (congruence (fn t => ordSum (ordProd (one,c),t)) r0)
                                          (chain (plusZero (inOn cIn (lift gg onB))) (earlier cIn)))
              in replaceBy z cIn end))
          fun back m =
            let val gg = gl_of m
                val zero = lift gg (selfInSucc zeroSet)
                val eq = chain (plusZero (inOn m (lift gg onB))) (earlier m)
            in eqIn eq (prodMember m1 onB m zero) end
      in comprehensive g (ordProd (one,b)) b there back end)))

  (* Order. *)
  val thm_ordinal_product_right_monotone = verify "thm_ordinal_product_right_monotone"
    (laws3 [va,vb,vc] (fn [a,b,c] => [In emp a,In b c] | _ => err "law") (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
      eqIn (by thm_ordinal_sum_zero [prodIn ma mb] []) (prodMember ma mc (List.nth (es,1)) (hd es))))
  val thm_ordinal_product_left_cancellation = verify "thm_ordinal_product_left_cancellation"
    (laws3 [va,vb,vc] (fn [a,b,c] => [In emp a,Eq (ordProd (a,b)) (ordProd (a,c))] | _ => err "law")
      (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
        let val pos = hd es and eq = List.nth (es,1)
        in byCases (trichotomy mb mc)
             (fn lt => botE (absurdSelf (replaceBy (eqSym (lift (gl_of lt) eq))
                (by thm_ordinal_product_right_monotone [ma,mb,mc] [pos,lt]))) (Eq b c))
             (fn e => e)
             (fn gt => botE (absurdSelf (replaceBy (lift (gl_of gt) eq)
                (by thm_ordinal_product_right_monotone [ma,mc,mb] [pos,gt]))) (Eq b c)) end))
  val thm_ordinal_product_right_weakly_monotone = verify "thm_ordinal_product_right_weakly_monotone"
    (laws3 [va,vb,vc] (fn [a,b,c] => [Sub b c] | _ => err "law") (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
      let val v = fresh () val h = In (EVar v) (ordProd (a,b)) val g = h :: gl_of ma
      in subI (ordProd (a,b)) (ordProd (a,c)) v (prodElim ma mb (hyp g h) (fn d => fn dIn => fn r => fn rIn => fn eq =>
           replaceBy eq (prodMember ma mc (into (hd es) dIn) rIn))) end))
  val thm_ordinal_product_left_monotone = verify "thm_ordinal_product_left_monotone"
    (laws3 [va,vb,vc] (fn [a,b,c] => [Sub a b] | _ => err "law") (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
      inductionAt mc (fn t => Sub (ordProd (a,t)) (ordProd (b,t))) (fn onC => fn earlier =>
        let val t = subject onC val g = gl_of onC val v = fresh () val h = In (EVar v) (ordProd (a,t))
            val sub = hd es
        in subI (ordProd (a,t)) (ordProd (b,t)) v (prodElim ma onC (hyp (h::g) h)
             (fn d => fn dIn => fn r => fn rIn => fn eq =>
               let val gg = gl_of eq val dOn = inOn dIn (lift gg onC)
                   val ma = lift gg ma and mb = lift gg mb
                   val rOn = inOn rIn ma
                   val pa = prodIn ma dOn and pb = prodIn mb dOn
                   val below = by thm_ordinal_sum_left_monotone [pa,pb,rOn] [earlier dIn]
                   val rb = into sub rIn
               in replaceBy eq (subIn (sumIn pa rOn) (prodIn mb (lift gg onC)) below (prodMember mb onC dIn rb)) end)) end)))
  val thm_ordinal_product_contains_right = verify "thm_ordinal_product_contains_right"
    (laws2 [va,vb] (fn [a,b] => [In emp a] | _ => err "law") (fn (a,b) => fn (ma,mb) => fn es =>
      inductionAt mb (fn t => Sub t (ordProd (a,t))) (fn onB => fn earlier =>
        let val t = subject onB val g = gl_of onB val v = fresh () val h = In (EVar v) t
            val m = hyp (h::g) h val mOn = inOn m (lift (h::g) onB)
        in subI t (ordProd (a,t)) v (subIn mOn (prodIn (lift g ma) onB) (earlier m)
             (by thm_ordinal_product_right_monotone [ma,mOn,onB] [hd es,m])) end)))

  val thm_ordinal_product_distributive = verify "thm_ordinal_product_distributive"
    (law3 (va,vb,vc) (fn (a,b,c) => fn (ma,mb,mc) =>
      inductionAt mc (fn t => Eq (ordProd (a,ordSum (b,t))) (ordSum (ordProd (a,b),ordProd (a,t))))
        (fn onC => fn earlier =>
          let val t = subject onC val g = gl_of onC
              val ma = lift g ma and mb = lift g mb
              val ab = ordProd (a,b) and at = ordProd (a,t) and bt = ordSum (b,t)
              val mab = prodIn ma mb and mat = prodIn ma onC and mbt = sumIn mb onC
              (* a * (b + e) + r = (a * b) + ((a * e) + r) *)
              fun regroup eIn rIn =
                let val gg = longest [eIn,rIn] val eIn = lift gg eIn
                    val e = subject eIn and r = subject rIn
                    val eOn = inOn eIn (lift gg onC)
                in chain (congruence (fn x => ordSum (x,r)) (earlier eIn))
                     (assocSum (lift gg mab) (prodIn (lift gg ma) eOn) (inOn (lift gg rIn) (lift gg ma))) end
              fun there m = prodElim ma mbt m (fn d => fn dIn => fn r => fn rIn => fn eq =>
                sumElim mb onC dIn
                  (fn l => replaceBy (lift (gl_of l) eq) (sumLeft mab mat (prodMember ma mb l rIn)))
                  (fn e => fn eIn => fn eq2 =>
                     let val z = chain (chain eq (congruence (fn x => ordSum (ordProd (a,x),r)) eq2))
                                       (regroup eIn (lift (gl_of eIn) rIn))
                     in replaceBy z (sumRight mab mat (prodMember ma onC eIn rIn)) end))
              fun back m = sumElim mab mat m
                (fn l => prodElim ma mb l (fn d => fn dIn => fn r => fn rIn => fn eq =>
                   replaceBy eq (prodMember ma mbt (sumLeft mb onC dIn) rIn)))
                (fn w => fn wIn => fn eq => prodElim ma onC wIn (fn e => fn eIn => fn r => fn rIn => fn eq2 =>
                   let val z = chain (chain eq (congruence (fn x => ordSum (ab,x)) eq2)) (eqSym (regroup eIn rIn))
                   in replaceBy z (prodMember ma mbt (sumRight mb onC eIn) rIn) end))
          in comprehensive g (ordProd (a,bt)) (ordSum (ab,at)) there back end)))

  val thm_ordinal_product_associative = verify "thm_ordinal_product_associative"
    (law3 (va,vb,vc) (fn (a,b,c) => fn (ma,mb,mc) =>
      inductionAt mc (fn t => Eq (ordProd (ordProd (a,b),t)) (ordProd (a,ordProd (b,t))))
        (fn onC => fn earlier =>
          let val t = subject onC val g = gl_of onC
              val ma = lift g ma and mb = lift g mb
              val ab = ordProd (a,b) and bt = ordProd (b,t)
              val mab = prodIn ma mb and mbt = prodIn mb onC
              (* d in t, e in b, r in a:  (ab)d + (ae + r) = a(bd + e) + r *)
              fun regroup dIn eIn rIn =
                let val gg = longest [dIn,eIn,rIn]
                    val dIn = lift gg dIn and eIn = lift gg eIn and rIn = lift gg rIn
                    val d = subject dIn and e = subject eIn and r = subject rIn
                    val ma = lift gg ma and mb = lift gg mb
                    val dOn = inOn dIn (lift gg onC) and eOn = inOn eIn mb and rOn = inOn rIn ma
                    val abd = prodIn (lift gg mab) dOn and ae = prodIn ma eOn and bd = prodIn mb dOn
                    val s1 = eqSym (assocSum abd ae rOn)
                    val s2 = congruence (fn x => ordSum (ordSum (x,ordProd (a,e)),r)) (earlier dIn)
                    val s3 = congruence (fn x => ordSum (x,r))
                      (eqSym (by thm_ordinal_product_distributive [ma,bd,eOn] []))
                in chain s1 (chain s2 s3) end
              fun there m = prodElim mab onC m (fn d => fn dIn => fn w => fn wIn => fn eq =>
                prodElim ma mb wIn (fn e => fn eIn => fn r => fn rIn => fn eq2 =>
                  let val z = chain (chain eq (congruence (fn x => ordSum (ordProd (ab,d),x)) eq2)) (regroup dIn eIn rIn)
                  in replaceBy z (prodMember ma mbt (prodMember mb onC dIn eIn) rIn) end))
              fun back m = prodElim ma mbt m (fn f => fn fIn => fn r => fn rIn => fn eq =>
                prodElim mb onC fIn (fn d => fn dIn => fn e => fn eIn => fn eq2 =>
                  let val z = chain (chain eq (congruence (fn x => ordSum (ordProd (a,x),r)) eq2))
                                    (eqSym (regroup dIn eIn rIn))
                  in replaceBy z (prodMember mab onC dIn (prodMember ma mb eIn rIn)) end))
          in comprehensive g (ordProd (ab,t)) (ordProd (a,bt)) there back end)))

  (* Division with remainder. *)
  val thm_ordinal_division = verify "thm_ordinal_division"
    (laws2 [va,vb] (fn [a,b] => [In emp a] | _ => err "law") (fn (a,b) => fn (ma,mb) => fn es =>
      let val pos = hd es val g = gl_of pos
          val inner = fn q => Ex vr (And (In (EVar vr) a) (Eq b (ordSum (ordProd (a,q),EVar vr))))
          val wanted = Ex vq (And (In (EVar vq) on) (inner (EVar vq)))
          val below = subIn mb (prodIn ma (succOn mb)) (by thm_ordinal_product_contains_right [ma,mb] [pos])
            (by thm_ordinal_product_right_monotone [ma,mb,succOn mb] [pos,selfInSucc (in_set mb)])
      in prodElim ma (succOn mb) below (fn q => fn qIn => fn r => fn rIn => fn eq =>
           exI wanted q (andI (inOn qIn (lift (gl_of qIn) (succOn mb))) (exI (inner q) r (andI rIn eq)))) end))
  (* a * b + r = a * c + s with r, s in a  ==>  b = c and r = s *)
  val thm_ordinal_division_unique = verify "thm_ordinal_division_unique"
    (laws3 [va,vb,vc] (fn [a,b,c] => [] | _ => err "law") (fn (a,b,c) => fn (ma,mb,mc) => fn _ =>
      generalize vr (fn r => generalize vs (fn s =>
        let val x = ordSum (ordProd (a,b),r) and y = ordSum (ordProd (a,c),s)
            val h = And (And (In r a) (In s a)) (Eq x y)
            val g = h :: gl_of ma
            val facts = hyp g h
            val rIn = andE1 (andE1 facts) and sIn = andE2 (andE1 facts) and eq = andE2 facts
            val ma = lift g ma and mb = lift g mb and mc = lift g mc
            val rOn = inOn rIn ma and sOn = inOn sIn ma
            val wanted = And (Eq b c) (Eq r s)
            (* b in c: x in a * c c= y = x *)
            fun clash mb mc rIn sOn lt eq =
              let val inProduct = prodMember ma mc lt rIn
                  val inY = sumLeft (prodIn (lift (gl_of lt) ma) (lift (gl_of lt) mc)) (lift (gl_of lt) sOn) inProduct
              in botE (absurdSelf (replaceBy (eqSym (lift (gl_of lt) eq)) inY)) wanted end
        in impI (byCases (trichotomy mb mc)
             (fn lt => clash mb mc rIn sOn lt eq)
             (fn same =>
               let val gg = gl_of same
                   val e = chain eq (congruence (fn t => ordSum (ordProd (a,t),s)) (eqSym same))
               in andI same (by thm_ordinal_sum_left_cancellation
                    [lift gg (prodIn ma mb),lift gg rOn,lift gg sOn] [e]) end)
             (fn gt => clash mc mb sIn rOn gt (eqSym eq))) end))))
end;
