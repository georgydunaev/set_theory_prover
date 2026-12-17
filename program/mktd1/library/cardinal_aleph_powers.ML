(* The powers of the cardinals omega, SuccCard(omega), SuccCard(SuccCard(omega)), ... .

   thm_aleph_power:  A(0) = omega,  A(succ n) = SuccCard(A(n)) for n in omega,  omega <~ Y, Y set
                     -->  for every n in omega:  |Functions(Y,A(n))| = |P(Y) x A(n)|
     Induction on n.  At 0 both sides are |P(Y)|.  At succ n, with X = A(n) and K = SuccCard(X):
       Functions(Y,K) ~ Functions(Y,X) x K  (thm_hausdorff_formula)
                      ~ (P(Y) x X) x K ~ P(Y) x (X x K) ~ P(Y) x K.
   [WHY] A is any class with these values; a symbol for the aleph function is not needed. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
       CardinalKit CardinalMaps ClassProduct InfiniteSquares FunctionsClass
  val subject = FunctionsClass.subject and law2 = CardinalKit.law2
  val F = eFunctions and S = eSuccCard
  fun cardOf X = EInject (CHCard X)
  fun partsOf same = let val (p,q) = dest_eq (concl same)
      fun arg t = case t of EInject a => valOf (destCHCard a) | _ => err "cardinality"
    in fwd (freshAll thm_cardinality_eq_iff [arg p,arg q]) same end
  fun leftOf same = andE1 (partsOf same) and rightOf same = andE2 (partsOf same)
  val zero = subject zeroOm and one = subject oneOm
  val differ = let val e = Eq zero one in negI (zeroOne (hyp [e] e)) end
  (* X set  ==>  X <~ SuccCard(X) *)
  fun belowSucc setX =
    let
      val g = gl_of setX
      val X = case concl setX of EInject h => valOf (destHPSet h) | _ => err "set"
      val K = S X
      val notBack = fwd (unf def_card_less_cert [X,K]) (use (freshAll thm_set_less_than_successor_cardinal [X]) setX)
      val either = lift g (freshAll thm_class_size_comparable [X,K])
      val (l,r) = dest_or (concl either)
    in orE either (hyp (l :: g) l)
         (let val h = hyp (r :: g) r in botE (negE (at notBack h) h) (le X K) end) end
in
  val thm_aleph_power = law2 "thm_aleph_power" (vF,vY) (fn A => fn Y =>
    let
      val P = Power Y
      val nv = vx
      val start = Eq (app A emp) om
      val next = Fa nv (Impl (In (EVar nv) om) (Eq (app A (succ (EVar nv))) (S (app A (EVar nv)))))
    in suppose [] (And start next) (fn hA => suppose (gl_of hA) (And (le om Y) (Set Y)) (fn hY =>
      let
        val g = gl_of hY
        val infY = andE1 hY and setY = andE2 hY
        fun size X = Eq (cardOf (F (Y,X))) (cardOf (prod (P,X)))
        fun claim X = And (And (le om X) (Set X)) (size X)
        val toPower = lift g (freshAll thm_class_injects_into_power_class [Y])
        val infP = leTrans infY toPower
        (* X x B ~> the first factor is padded with 0 *)
        fun pad X inf = withClassInjection om X inf (fn g1 => fn e => fn eIn => fn _ =>
          let val m0 = eIn (lift g1 zeroOm)
          in injection g1 P (prod (P,X)) (fn p => pr (p,subject m0)) (fn _ => fn m => pairIn m (at m0 m))
               (fn _ => fn _ => fn _ => fn _ => fn same => #1 (pairSplit same)) end)
        val zeroCase =
          let
            val power = use (use (use (freshAll thm_infinite_functions_cardinality [Y,om,zero,one]) hY)
                          (lift g (andI (andI zeroOm oneOm) differ))) infP
            val refl = leRefl g om
            val setOm = lift g (Thm.OmegaSetAx ())
            val sizeOm = sameSize (leTrans (leftOf power) (pad om refl))
              (leTrans (leTrans (productLe (leRefl g P) infP) (squareLe infP)) (rightOf power))
          in rw (eqSym (lift g (andE1 hA))) (claim (app A emp)) (andI (andI refl setOm) sizeOm) end
        fun step m ih =
          let
            val g1 = gl_of ih
            val X = app A (subject m) and K = S (app A (subject m))
            val hX = andE1 ih
            val infX = andE1 hX and setX = andE2 hX
            val xk = belowSucc setX
            val infK = leTrans infX xk
            val setK = use (freshAll thm_successor_cardinal_set [X]) setX
            val haus = use (use (freshAll thm_hausdorff_formula [X,Y]) hX) (lift g1 hY)
            val assoc = lift g1 (freshAll thm_class_product_associative [P,X,K])
            val up = leTrans (productLe (leftOf (andE2 ih)) (leRefl g1 K))
                       (leTrans (leftOf assoc)
                         (productLe (leRefl g1 P) (leTrans (productLe xk (leRefl g1 K)) (squareLe infK))))
            val down = leTrans (productLe (lift g1 (pad X infX)) (leRefl g1 K))
                         (productLe (rightOf (andE2 ih)) (leRefl g1 K))
            val sizeK = sameSize (leTrans (leftOf haus) up) (leTrans down (rightOf haus))
            val eq = use (allE (lift g1 (andE2 hA)) [subject m]) m
          in rw (eqSym eq) (claim (app A (succ (subject m)))) (andI (andI infK setK) sizeK) end
        val kv = DefGen.fresh_var ()
        val all = omegaInduction g kv (fn n => claim (app A n)) zeroCase step
        val k = EVar kv
        val gk = In k om :: g
        val each = allI kv (impI (andE2 (use (allE (lift gk all) [k]) (hyp gk (In k om)))))
      in allI nv (allE each [EVar nv]) end)) end)
end;
