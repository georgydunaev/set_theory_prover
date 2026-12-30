(* The limit clauses of the three operations, and limits among their values.
   Together with the zero and successor laws they are the usual recursion clauses. *)
use "mktd1/library/ordinal_arithmetic_power.ML";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit OrdinalSumKit OrdinalProductKit OrdinalPowerKit
  val verify = DefGen.verify
  fun limit t = EInject (HPLimitOrd t)
  val thm_limit_ordinal_successor = lawUnder "thm_limit_ordinal_successor" [vb,vc]
    (fn [b,c] => [limit b,In c b] | _ => err "limit")
    (fn [b,c] => (fn [lim,m] => use (allE (andE2 (fwd (unf def_limit_ord_cert [b]) lim)) [c]) m
      | _ => err "limit") | _ => err "limit")
  (* lim : b limit, m : c in b ==> succ c in b *)
  fun next lim m = let val (c,b) = dest_in (concl m) in citeLaw thm_limit_ordinal_successor [b,c] [lim,m] end
  (* mt : t in ON, step m : succ z in t from m : z in t ==> t limit *)
  fun makeLimit mt step =
    let val t = subject mt val g = gl_of mt
        val rule = unf def_limit_ord_cert [t]
        val (v,_) = dest_fora (#2 (dest_and (rhsOf rule)))
    in bwd rule (andI (ordOf mt) (generalize v (fn z => impI (step (hyp (In z t :: g) (In z t)))))) end
  fun values operation a b = CKappa (ClassBound vy
    (Ex vc (And (In (EVar vc) b) (Eq (EVar vy) (operation (a,EVar vc))))))
  (* operation(a,b) = U{operation(a,c) | c in b}:
     up m : z in operation(a,c) for some c in b, given to the continuation; down c in b : operation(a,c) c= operation(a,b) *)
  fun supremum operation (a,b) g valueOn up down =
    let val K = values operation a b val U = cup K val total = operation (a,b)
        fun enter cIn zIn =
          let val gg = longest [cIn,zIn] val cIn = lift gg cIn val zIn = lift gg zIn
              val t = operation (a,subject cIn) val rule = kappa_iff K t
              val ex = #2 (dest_and (rhsOf rule))
          in unionIntro (bwd rule (andI (in_set (valueOn cIn)) (exI ex (subject cIn) (andI cIn (eqRefl gg t))))) zIn end
        fun back m = unionElim m (fn y => fn info =>
          choose (andE2 (fwd (kappa_iff K y) (andE1 info))) (fn c => fn cInfo =>
            into (down (andE1 cInfo)) (inEq (andE2 info) (andE2 cInfo))))
    in comprehensive g total U (fn m => up m enter) back end
  fun limits extra p = laws2 [va,vb] (fn [a,b] => limit b :: extra a b | _ => err "law")
        (fn ab => fn ms => fn es => p ab ms (hd es) (tl es))
in
  fun limitNext lim m = next lim m
  fun limitOf mt step = makeLimit mt step
  val thm_ordinal_sum_limit = verify "thm_ordinal_sum_limit" (limits (fn _ => fn b => [In emp b])
    (fn (a,b) => fn (ma,mb) => fn lim => fn es =>
      supremum ordSum (a,b) (gl_of ma) (fn cIn => sumIn (lift (gl_of cIn) ma) (inOn cIn (lift (gl_of cIn) mb)))
        (fn m => fn enter => sumElim ma mb m
           (fn l => enter (hd es) (sumLeft ma zeroOn l))
           (fn c => fn cIn => fn eq =>
              let val cOn = inOn cIn (lift (gl_of cIn) mb)
              in enter (next lim cIn) (replaceBy eq (sumRight ma (succOn cOn) (selfInSucc (in_set cIn)))) end))
        (fn cIn => inside (sumRight ma mb cIn) (lift (gl_of cIn) (sumIn ma mb)))))
  val thm_ordinal_product_limit = verify "thm_ordinal_product_limit" (limits (fn _ => fn _ => [])
    (fn (a,b) => fn (ma,mb) => fn lim => fn _ =>
      supremum ordProd (a,b) (gl_of ma) (fn cIn => prodIn (lift (gl_of cIn) ma) (inOn cIn (lift (gl_of cIn) mb)))
        (fn m => fn enter => prodElim ma mb m (fn c => fn cIn => fn r => fn rIn => fn eq =>
              let val cOn = inOn cIn (lift (gl_of cIn) mb)
              in enter (next lim cIn) (replaceBy eq (prodMember ma (succOn cOn) (selfInSucc (in_set cIn)) rIn)) end))
        (fn cIn => let val gg = gl_of cIn val mb = lift gg mb
           in by thm_ordinal_product_right_weakly_monotone [ma,inOn cIn mb,mb] [inside cIn mb] end)))
  val thm_ordinal_power_limit = verify "thm_ordinal_power_limit" (limits (fn _ => fn b => [In emp b])
    (fn (a,b) => fn (ma,mb) => fn lim => fn es =>
      supremum ordPow (a,b) (gl_of ma) (fn cIn => powIn (lift (gl_of cIn) ma) (inOn cIn (lift (gl_of cIn) mb)))
        (fn m => fn enter => powElim ma mb m
           (fn l => enter (hd es) (powBase ma zeroOn l))
           (fn c => fn cIn => fn zIn =>
              let val cOn = inOn cIn (lift (gl_of cIn) mb)
              in enter (next lim cIn) (powStep ma (succOn cOn) (selfInSucc (in_set cIn)) zIn) end))
        (fn cIn => let val gg = gl_of cIn val mb = lift gg mb
           in by thm_ordinal_power_right_weakly_monotone [ma,inOn cIn mb,mb] [inside cIn mb] end)))

  (* a + b, a * b and a ^ b are limits when b is one. *)
  val thm_ordinal_sum_is_limit = verify "thm_ordinal_sum_is_limit" (limits (fn _ => fn b => [In emp b])
    (fn (a,b) => fn (ma,mb) => fn lim => fn es =>
      let val s = ordSum (a,b) val ms = sumIn ma mb
          val aIn = eqIn (by thm_ordinal_sum_zero [ma] []) (sumRight ma mb (hd es))
      in makeLimit ms (fn m => sumElim ma mb m
           (fn l => subIn (succOn (inOn l (lift (gl_of l) ma))) ms (succSub l (lift (gl_of l) ma)) aIn)
           (fn c => fn cIn => fn eq =>
              let val cOn = inOn cIn (lift (gl_of cIn) mb)
                  val value = chain (by thm_ordinal_sum_successor [ma,cOn] []) (eqSym (congruence succ eq))
              in eqIn value (sumRight ma mb (next lim cIn)) end)) end))
  val thm_ordinal_product_is_limit = verify "thm_ordinal_product_is_limit" (limits (fn _ => fn _ => [])
    (fn (a,b) => fn (ma,mb) => fn lim => fn _ =>
      makeLimit (prodIn ma mb) (fn m => prodElim ma mb m (fn c => fn cIn => fn r => fn rIn => fn eq =>
        let val g = gl_of eq val ma = lift g ma and mb = lift g mb
            val cOn = inOn cIn mb val sc = succOn cOn
            val zIn = replaceBy eq (prodMember ma sc (selfInSucc (in_set cIn)) rIn)
            val larger = by thm_ordinal_product_right_monotone [ma,sc,mb] [nonzero ma rIn,next lim cIn]
            val zOn = inOn zIn (prodIn ma sc)
        in subIn (succOn zOn) (prodIn ma mb) (succSub zIn (prodIn ma sc)) larger end))))
  val thm_ordinal_power_is_limit = verify "thm_ordinal_power_is_limit" (limits (fn a => fn b => [In emp b,In one a])
    (fn (a,b) => fn (ma,mb) => fn lim => fn es =>
      let val p = powIn ma mb val big = List.nth (es,1)
      in makeLimit p (fn m => powElim ma mb m
        (fn l => oneCases l (In (succ (subject m)) (ordPow (a,b))) (fn z0 =>
           let val larger = by thm_ordinal_power_right_monotone [ma,lift (gl_of ma) zeroOn,mb] [big,hd es]
           in replaceBy (congruence succ z0) (eqIn (by thm_ordinal_power_zero [ma] []) larger) end))
        (fn c => fn cIn => fn zIn =>
           let val g = gl_of zIn val ma = lift g ma and mb = lift g mb
               val sc = succOn (inOn cIn mb)
               val zs = powStep ma sc (selfInSucc (in_set cIn)) zIn
               val larger = by thm_ordinal_power_right_monotone [ma,sc,mb] [big,next lim cIn]
               val zOn = inOn zs (powIn ma sc)
           in subIn (succOn zOn) (powIn ma mb) (succSub zs (powIn ma sc)) larger end)) end))
end;
