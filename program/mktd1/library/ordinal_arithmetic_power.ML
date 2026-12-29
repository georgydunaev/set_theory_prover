(* Ordinal powers.  a ^ b = OrdIteration(x |-> x * a, 1)(b), so
     a ^ b = 1 U U{(a ^ c) * a | c in b}.
   The exponent 0 gives 1 for every base; the base 0 gives 0 ^ b = 1 for every b, so the
   successor and limit laws ask for a nonempty base, and the laws of exponents hold for all. *)
use "mktd1/library/ordinal_arithmetic_product_laws.ML";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
in
  fun ordPowerMap a = classSymbol ("OrdPowerMap",[a])
  fun ordPow (a,b) = classSymbol ("OrdPow",[a,b])
  val def_ordinal_power_map_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_power_map", params = [va], extra_bound = [vx,vp],
    lhs = fn [a] => ordPowerMap a | _ => raise (excErr "OrdPowerMap arity"),
    rhs = fn [a] => (fn [x,p] => CKappa (ClassBound p (Ex x (And (In (EVar x) on)
        (Eq (EVar p) (pr (EVar x,ordProd (EVar x,a)))))))
      | _ => raise (excErr "OrdPowerMap binders"))
      | _ => raise (excErr "OrdPowerMap arguments") }
  val def_ordinal_power_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_power", params = [va,vb], extra_bound = [],
    lhs = fn [a,b] => ordPow (a,b) | _ => raise (excErr "OrdPow arity"),
    rhs = fn [a,b] => (fn [] => app (iteration (ordPowerMap a,ord_succ_of emp)) b
      | _ => raise (excErr "OrdPow binders")) | _ => raise (excErr "OrdPow arguments") }
  val _ = EqSubst.expand_on_unfold def_ordinal_power_cert
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit OrdinalProductKit
in
  val (lem_ordinal_power_map_value,thm_ordinal_power_in_on,thm_ordinal_power_one_step) =
    iteratedOperation {mapCert=def_ordinal_power_map_cert,
      mapOf=ordPowerMap,operation=ordPow,opCert=def_ordinal_power_cert,start=one,startOn=oneOn,
      step=ordProd,stepOn=prodIn,label="power"}
end;

structure OrdinalPowerKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit OrdinalProductKit
in
  fun powIn ma mb = by thm_ordinal_power_in_on [ma,mb] []
  fun powRule g ma mb z = allE (by thm_ordinal_power_one_step [lift g ma,lift g mb] []) [z]
  (* m : z in 1 ==> z in a ^ b;  cIn : c in b, m : z in (a ^ c) * a ==> z in a ^ b *)
  val lem_ordinal_power_contains_one = lawUnder "lem_ordinal_power_contains_one" [va,vb,vz]
    (fn [a,b,z] => [In a on,In b on,In z one] | _ => err "power")
    (fn _ => (fn [ma,mb,m] =>
        let val rule = powRule (gl_of m) ma mb (subject m) in bwd rule (orI1 (#2 (dest_or (rhsOf rule))) m) end
      | _ => err "power"))
  val lem_member_of_earlier_ordinal_power = lawUnder "lem_member_of_earlier_ordinal_power" [va,vb,vc,vz]
    (fn [a,b,c,z] => [In a on,In b on,In c b,In z (ordProd (ordPow (a,c),a))] | _ => err "power")
    (fn _ => (fn [ma,mb,cIn,m] =>
        let val rule = powRule (gl_of m) ma mb (subject m)
            val (z1,ex) = dest_or (rhsOf rule)
        in bwd rule (orI2 z1 (exI ex (subject cIn) (andI cIn m))) end
      | _ => err "power"))
  fun powBase ma mb m = citeLaw lem_ordinal_power_contains_one [subject ma,subject mb,subject m] [ma,mb,m]
  fun powStep ma mb cIn m =
    citeLaw lem_member_of_earlier_ordinal_power [subject ma,subject mb,subject cIn,subject m] [ma,mb,cIn,m]
  fun powElim ma mb m base step =
    let val g = longest [ma,mb,m]
        val either = fwd (powRule g ma mb (subject m)) (lift g m)
        val (z1,ex) = dest_or (concl either)
    in orE either (base (hyp (z1::g) z1))
         (choose (hyp (ex::g) ex) (fn c => fn info => step c (andE1 info) (andE2 info))) end
  val thm_ordinal_power_positive = DefGen.verify "thm_ordinal_power_positive"
    (law2 (va,vb) (fn _ => fn (ma,mb) => powBase ma mb (lift (gl_of ma) (selfInSucc zeroSet))))
  val thm_ordinal_product_positive = DefGen.verify "thm_ordinal_product_positive"
    (lawIf [va,vb] (fn [a,b] => [In emp a,In emp b] | _ => err "law")
      (fn _ => (fn [ma,mb] => (fn [pa,pb] =>
          let val z0 = lift (gl_of pb) zeroOn
          in eqIn (chain (by thm_ordinal_sum_zero [prodIn ma z0] []) (by thm_ordinal_product_zero [ma] []))
                  (prodMember ma mb pb pa) end
        | _ => err "law") | _ => err "law")))
  (* 0 in a ^ b *)
  fun powPositive ma mb = by thm_ordinal_power_positive [ma,mb] []
  (* pa : 0 in a, pb : 0 in b ==> 0 in a * b *)
  fun prodPositive ma mb pa pb = by thm_ordinal_product_positive [ma,mb] [pa,pb]
  (* one c= a from 0 in a *)
  fun oneSub ma pos = succSub pos (lift (gl_of pos) ma)
  fun subset g X Y move = let val v = DefGen.fresh_var () val h = In (EVar v) X in subI X Y v (move (hyp (h::g) h)) end
  val thm_ordinal_product_contains_left = DefGen.verify "thm_ordinal_product_contains_left"
    (lawIf [va,vb] (fn [a,b] => [In emp b] | _ => err "law")
      (fn [x,a] => (fn [mx,ma] => (fn [pos] =>
          rw (by thm_ordinal_product_one [mx] []) (Sub x (ordProd (x,a)))
             (by thm_ordinal_product_right_weakly_monotone [mx,lift (gl_of pos) oneOn,ma] [oneSub ma pos])
        | _ => err "law") | _ => err "law") | _ => err "law"))
  (* 0 in a ==> x c= x * a *)
  fun growsWeakly mx ma pos = by thm_ordinal_product_contains_left [mx,ma] [pos]
end
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit OrdinalProductKit OrdinalPowerKit
  val verify = DefGen.verify
  fun inductionAt mb property step =
    use (allE (ordinalInduction (gl_of mb) (DefGen.fresh_var ()) property step) [subject mb]) mb
  (* z in 1 ==> z in X from 0 in X *)
  fun oneInto m zeroIn = oneCases m (In (subject m) (#2 (dest_in (concl zeroIn)))) (fn eq => replaceBy eq zeroIn)
  fun assocProd ma mb mc = by thm_ordinal_product_associative [ma,mb,mc] []
in
  val thm_ordinal_power_zero = verify "thm_ordinal_power_zero" (law1 va (fn a => fn ma =>
    let val g = gl_of ma val z0 = lift g zeroOn
    in comprehensive g (ordPow (a,emp)) one
         (fn m => powElim ma z0 m (fn l => l) (fn c => fn cIn => fn _ => emptyMember cIn (In (subject m) one)))
         (powBase ma z0) end))
  val thm_ordinal_power_successor = verify "thm_ordinal_power_successor"
    (laws2 [va,vb] (fn [a,b] => [In emp a] | _ => err "law") (fn (a,b) => fn (ma,mb) => fn es =>
      let val pos = hd es val g = gl_of pos val sb = succOn mb
          val p = ordPow (a,b) val mp = powIn ma mb
          val zeroIn = prodPositive mp ma (powPositive ma mb) pos
          val grow = growsWeakly mp ma pos
          fun there m = powElim ma sb m (fn l => oneInto l zeroIn)
            (fn c => fn cIn => fn zIn => succCases b cIn
               (fn old => into grow (powStep ma mb old (lift (gl_of old) zIn)))
               (fn same => inEq (lift (gl_of same) zIn) (congruence (fn t => ordProd (ordPow (a,t),a)) same)))
          fun back m = powStep ma sb (lift (gl_of m) (selfInSucc (in_set mb))) m
      in comprehensive g (ordPow (a,succ b)) (ordProd (p,a)) there back end))
  val thm_ordinal_power_one = verify "thm_ordinal_power_one"
    (lawIf [va] (fn [a] => [In emp a] | _ => err "law") (fn xs => fn ms => fn es =>
      let val a = hd xs val pos = hd es val g = gl_of pos val ma = lift g (hd ms)
      in chain (by thm_ordinal_power_successor [ma,lift g zeroOn] [pos])
           (chain (congruence (fn t => ordProd (t,a)) (by thm_ordinal_power_zero [ma] []))
                  (use (allE thm_ordinal_one_product [a]) ma)) end))
  val thm_ordinal_one_power = verify "thm_ordinal_one_power"
    (renamed [vb] (ordinalInduction [] vb (fn t => Eq (ordPow (one,t)) one) (fn onB => fn earlier =>
      let val b = subject onB val g = gl_of onB val m1 = lift g oneOn
      in comprehensive g (ordPow (one,b)) one
           (fn m => powElim m1 onB m (fn l => l) (fn c => fn cIn => fn zIn =>
              let val gg = gl_of zIn val cOn = inOn cIn (lift gg onB)
                  val eq = by thm_ordinal_product_one [powIn (lift gg m1) cOn] []
              in inEq zIn (chain eq (earlier cIn)) end))
           (powBase m1 onB) end)))

  val thm_ordinal_power_right_weakly_monotone = verify "thm_ordinal_power_right_weakly_monotone"
    (laws3 [va,vb,vc] (fn [a,b,c] => [Sub b c] | _ => err "law") (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
      subset (gl_of ma) (ordPow (a,b)) (ordPow (a,c)) (fn m =>
        powElim ma mb m (powBase ma mc) (fn d => fn dIn => fn zIn => powStep ma mc (into (hd es) dIn) zIn))))
  val thm_ordinal_power_right_monotone = verify "thm_ordinal_power_right_monotone"
    (laws3 [va,vb,vc] (fn [a,b,c] => [In one a,In b c] | _ => err "law") (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
      let val g = gl_of ma val mp = powIn ma mb val p = ordPow (a,b)
          val larger = by thm_ordinal_product_right_monotone [mp,lift g oneOn,ma] [powPositive ma mb,hd es]
      in powStep ma mc (List.nth (es,1)) (eqIn (by thm_ordinal_product_one [mp] []) larger) end))
  val thm_ordinal_power_left_cancellation = verify "thm_ordinal_power_left_cancellation"
    (laws3 [va,vb,vc] (fn [a,b,c] => [In one a,Eq (ordPow (a,b)) (ordPow (a,c))] | _ => err "law")
      (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
        let val big = hd es and eq = List.nth (es,1)
        in byCases (trichotomy mb mc)
             (fn lt => botE (absurdSelf (replaceBy (eqSym (lift (gl_of lt) eq))
                (by thm_ordinal_power_right_monotone [ma,mb,mc] [big,lt]))) (Eq b c))
             (fn e => e)
             (fn gt => botE (absurdSelf (replaceBy (lift (gl_of gt) eq)
                (by thm_ordinal_power_right_monotone [ma,mc,mb] [big,gt]))) (Eq b c)) end))
  val thm_ordinal_power_left_monotone = verify "thm_ordinal_power_left_monotone"
    (laws3 [va,vb,vc] (fn [a,b,c] => [Sub a b] | _ => err "law") (fn (a,b,c) => fn (ma,mb,mc) => fn es =>
      inductionAt mc (fn t => Sub (ordPow (a,t)) (ordPow (b,t))) (fn onC => fn earlier =>
        let val t = subject onC val g = gl_of onC val ma = lift g ma and mb = lift g mb
        in subset g (ordPow (a,t)) (ordPow (b,t)) (fn m => powElim ma onC m (powBase mb onC)
             (fn d => fn dIn => fn zIn =>
               let val gg = gl_of zIn val dOn = inOn dIn (lift gg onC)
                   val ma = lift gg ma and mb = lift gg mb
                   val pa = powIn ma dOn and pb = powIn mb dOn
                   val s1 = by thm_ordinal_product_left_monotone [pa,pb,ma] [earlier dIn]
                   val s2 = by thm_ordinal_product_right_weakly_monotone [pb,ma,mb] [hd es]
               in powStep mb onC dIn (into s2 (into s1 zIn)) end)) end)))
  val thm_ordinal_power_contains_exponent = verify "thm_ordinal_power_contains_exponent"
    (laws2 [va,vb] (fn [a,b] => [In one a] | _ => err "law") (fn (a,b) => fn (ma,mb) => fn es =>
      inductionAt mb (fn t => Sub t (ordPow (a,t))) (fn onB => fn earlier =>
        let val t = subject onB val g = gl_of onB
        in subset g t (ordPow (a,t)) (fn m =>
             let val mOn = inOn m (lift (gl_of m) onB)
             in subIn mOn (powIn (lift g ma) onB) (earlier m)
                  (by thm_ordinal_power_right_monotone [ma,mOn,onB] [hd es,m]) end) end)))

  val thm_ordinal_power_of_sum = verify "thm_ordinal_power_of_sum"
    (law3 (va,vb,vc) (fn (a,b,c) => fn (ma,mb,mc) =>
      inductionAt mc (fn t => Eq (ordPow (a,ordSum (b,t))) (ordProd (ordPow (a,b),ordPow (a,t))))
        (fn onC => fn earlier =>
          let val t = subject onC val g = gl_of onC val ma = lift g ma and mb = lift g mb
              val mbt = sumIn mb onC
              val pb = powIn ma mb and pt = powIn ma onC
              val ab = ordPow (a,b)
              (* a ^ (b + e) * a = a ^ b * (a ^ e * a) *)
              fun regroup eIn =
                let val gg = gl_of eIn val eOn = inOn eIn (lift gg onC)
                in chain (congruence (fn x => ordProd (x,a)) (earlier eIn))
                     (assocProd (lift gg pb) (powIn (lift gg ma) eOn) (lift gg ma)) end
              fun there m = powElim ma mbt m
                (fn l => oneInto l (prodPositive pb pt (powPositive ma mb) (powPositive ma onC)))
                (fn d => fn dIn => fn zIn => sumElim mb onC dIn
                   (fn l => into (growsWeakly pb pt (powPositive ma onC)) (powStep ma mb l (lift (gl_of l) zIn)))
                   (fn e => fn eIn => fn eq =>
                     let val gg = gl_of eq val eOn = inOn eIn (lift gg onC) val ma' = lift gg ma
                         val z1 = inEq (lift gg zIn) (chain (congruence (fn x => ordProd (ordPow (a,x),a)) eq) (regroup eIn))
                         val inner = ordProd (ordPow (a,subject eIn),a)
                         val small = subset gg inner (ordPow (a,t)) (powStep ma onC eIn)
                         val s = by thm_ordinal_product_right_weakly_monotone
                                   [lift gg pb,prodIn (powIn ma' eOn) ma',lift gg pt] [small]
                     in into s z1 end))
              fun back m = prodElim pb pt m (fn w => fn wIn => fn r => fn rIn => fn eq =>
                let val grow = by thm_ordinal_power_right_weakly_monotone [ma,mb,mbt]
                                 [by thm_ordinal_sum_contains_left [mb,onC] []]
                in powElim ma onC wIn
                  (fn l => oneCases l (In (subject m) (ordPow (a,ordSum (b,t)))) (fn w0 =>
                     let val gg = gl_of w0
                         val rOn = inOn (lift gg rIn) (lift gg pb)
                         val z = chain (chain eq (congruence (fn x => ordSum (ordProd (ab,x),r)) w0))
                                  (chain (congruence (fn x => ordSum (x,r)) (by thm_ordinal_product_zero [lift gg pb] []))
                                         (use (allE thm_ordinal_zero_sum [r]) rOn))
                     in replaceBy z (into grow (lift gg rIn)) end))
                  (fn e => fn eIn => fn wIn' =>
                     let val gg = gl_of wIn' val eOn = inOn eIn (lift gg onC) val ma' = lift gg ma
                         val inProduct = replaceBy eq (prodMember pb (prodIn (powIn ma' eOn) ma') wIn' (lift gg rIn))
                     in powStep ma mbt (sumRight mb onC eIn) (inEq inProduct (eqSym (regroup eIn))) end) end)
          in comprehensive g (ordPow (a,ordSum (b,t))) (ordProd (ab,ordPow (a,t))) there back end)))

  val thm_ordinal_power_of_product = verify "thm_ordinal_power_of_product"
    (law3 (va,vb,vc) (fn (a,b,c) => fn (ma,mb,mc) =>
      inductionAt mc (fn t => Eq (ordPow (a,ordProd (b,t))) (ordPow (ordPow (a,b),t)))
        (fn onC => fn earlier =>
          let val t = subject onC val g = gl_of onC val ma = lift g ma and mb = lift g mb
              val mbt = prodIn mb onC val pb = powIn ma mb val ab = ordPow (a,b)
              fun there m = powElim ma mbt m (powBase pb onC) (fn d => fn dIn => fn zIn =>
                prodElim mb onC dIn (fn e => fn eIn => fn r => fn rIn => fn eq =>
                  let val gg = gl_of eq val eOn = inOn eIn (lift gg onC)
                      val ma = lift gg ma and mb = lift gg mb and pb = lift gg pb
                      val rOn = inOn rIn mb val be = prodIn mb eOn
                      val pbe = powIn ma be and pr = powIn ma rOn
                      val eq1 = congruence (fn x => ordProd (ordPow (a,x),a)) eq
                      val eq2 = congruence (fn x => ordProd (x,a)) (by thm_ordinal_power_of_sum [ma,be,rOn] [])
                      val eq3 = assocProd pbe pr ma
                      val z1 = inEq (lift gg zIn) (chain eq1 (chain eq2 eq3))
                      val small = subset gg (ordProd (ordPow (a,subject rIn),a)) ab (powStep ma mb rIn)
                      val z2 = into (by thm_ordinal_product_right_weakly_monotone [pbe,prodIn pr ma,pb] [small]) z1
                  in powStep pb onC eIn (inEq z2 (congruence (fn x => ordProd (x,ab)) (earlier eIn))) end))
              fun back m = powElim pb onC m (powBase ma mbt) (fn e => fn eIn => fn zIn =>
                let val gg = gl_of zIn val eOn = inOn eIn (lift gg onC)
                    val ma = lift gg ma and mb = lift gg mb and onC = lift gg onC
                    val be = prodIn mb eOn
                    val z1 = inEq zIn (congruence (fn x => ordProd (x,ab)) (eqSym (earlier eIn)))
                    val z2 = inEq z1 (eqSym (by thm_ordinal_power_of_sum [ma,be,mb] []))
                    val z3 = inEq z2 (congruence (fn x => ordPow (a,x))
                                        (eqSym (by thm_ordinal_product_successor [mb,eOn] [])))
                    val sub = by thm_ordinal_product_right_weakly_monotone [mb,succOn eOn,onC] [succSub eIn onC]
                in into (by thm_ordinal_power_right_weakly_monotone [ma,prodIn mb (succOn eOn),prodIn mb onC] [sub]) z3 end)
          in comprehensive g (ordPow (a,ordProd (b,t))) (ordPow (ab,t)) there back end)))
end;
