(* Unions of few small sets are small, and the successor of an infinite cardinal is regular.

   thm_infinite_union_bound:  omega <~ X, I <~ X and x <~ X for every x in I  -->  U(I) <~ X
     Global choice gives every x in I a set g(x) that is an injective function from x to X, and
     every y in U(I) a member x(y) of I with y in x(y).  Then y |-> (x(y), g(x(y))(y)) injects
     U(I) into I x X, and I x X <~ X x X <~ X.
   thm_countable_union:  the case X = omega.
   thm_successor_cardinal_regular:  omega <~ X, B c= SuccCard(X), B < SuccCard(X)  -->  U(B) in SuccCard(X)
     Every subclass of SuccCard(X) that is smaller than SuccCard(X) is bounded in it.  X may be
     proper; then SuccCard(X) = ON. *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit CardinalKit CardinalMaps ClassProduct InfiniteSquares
  val law1 = CardinalKit.law1 and law2 = CardinalKit.law2
  fun infinite X = le om X
  fun union I = EInject (CHUnion I)
  fun subject m = #1 (dest_in (concl m))
  fun allIn v D body = Fa v (Impl (In (EVar v) D) (body (EVar v)))
  (* m : x in D,  th : forall v. v in D --> body v  ==>  body x *)
  fun atMember th m = use (allE (at th m) [subject m]) m
in
  val thm_infinite_union_bound = law2 "thm_infinite_union_bound" (vX,vI) (fn X => fn I =>
    suppose [] (infinite X) (fn inf => suppose (gl_of inf) (le I X) (fn few =>
      suppose (gl_of few) (allIn vx I (fn x => le x X)) (fn small =>
        let
          val g0 = gl_of small
          val U = union I
          val jv = DefGen.fresh_var () and yv = DefGen.fresh_var () and zv = DefGen.fresh_var ()
          val iv = DefGen.fresh_var ()
          val y = EVar yv and z = EVar zv
          (* j is an injection of x into X *)
          fun good j x = And (allIn yv x (fn y => In (app j y) X))
            (allIn yv x (fn y => allIn zv x (fn z => Impl (Eq (app j y) (app j z)) (Eq y z))))
          fun pick x = ClassBound jv (And (In (EVar jv) eSets) (good (EVar jv) x))
          fun chosen x = CEps (pick x)
          (* m : x in I  ==>  good (chosen x) x *)
          fun goodAt m =
            let
              val x = subject m
              val exists = withClassInjection x X (atMember small m) (fn g => fn f => fn fIn => fn fCancel =>
                let
                  val {graph,function,value,...} = setFunctionGraph x f (in_set (lift g m)) (in_set o fIn)
                  val graphSet = andE2 (fwd (unf def_function_cert [graph]) function)
                  val gy = In y x :: g
                  val my = hyp gy (In y x)
                  val gz = In z x :: gy
                  val mz = hyp gz (In z x) and my' = hyp gz (In y x)
                  val range = allI yv (impI (rw (eqSym (value my)) (In (app graph y) X) (fIn my)))
                  val equal = Eq (app graph y) (app graph z)
                  val h = hyp (equal :: gz) equal
                  val cancel = allI yv (impI (allI zv (impI (impI
                    (fCancel (at my' h) (at mz h)
                      (eqTrans (eqSym (value (at my' h))) (eqTrans h (value (at mz h)))))))))
                in exI (Ex jv (And (In (EVar jv) eSets) (good (EVar jv) x))) graph
                     (andI (setInV graphSet) (andI range cancel)) end)
            in andE2 (epsFact (pick x) exists) end
          (* m : y in U(I)  ==>  home y in I /\ y in home y *)
          fun homeOf y = ClassBound iv (And (In (EVar iv) I) (In y (EVar iv)))
          fun home y = CEps (homeOf y)
          fun homeFact m =
            let val y = subject m
            in epsFact (homeOf y) (unionElim m (fn i => fn info =>
                 exI (Ex iv (And (In (EVar iv) I) (In y (EVar iv)))) i info)) end
          val down = injection g0 U (prod (I,X)) (fn y => pr (home y,app (chosen (home y)) y))
            (fn _ => fn m =>
              let val h = homeFact m
              in pairIn (andE1 h) (atMember (andE1 (goodAt (andE1 h))) (andE2 h)) end)
            (fn u => fn v => fn mu => fn mv => fn same =>
              let
                val hu = homeFact mu and hv = homeFact mv
                val (sameHome,sameValue) = pairSplit same
                val back = eqSym sameHome
                val vIn = rw (lift (gl_of (both hv back)) back) (In v (home u)) (andE2 hv)
                val valueV = transport (fn h => Eq (app (chosen (home u)) u) (app (chosen h) v)) back
                  (in_set (at (andE1 hv) sameValue)) sameValue
                val cancel = andE2 (goodAt (andE1 hu))
              in use (atMember (atMember cancel (andE2 hu)) vIn) valueV end)
        in leTrans down (leTrans (productLe (at few small) (leRefl g0 X)) (squareLe (at inf small))) end))))

  val thm_countable_union = law1 "thm_countable_union" vI (fn I =>
    suppose [] (le I om) (fn few =>
      let val g = gl_of few
      in use (use (allE thm_infinite_union_bound [om,I]) (leRefl g om)) few end))

  val thm_successor_cardinal_regular = law2 "thm_successor_cardinal_regular" (vX,vB) (fn X => fn B =>
    let val K = eSuccCard X
    in suppose [] (infinite X) (fn inf => suppose (gl_of inf) (Sub B K) (fn sub => suppose (gl_of sub) (lt B K) (fn less =>
      let
        val g = gl_of less
        val zv = DefGen.fresh_var ()
        fun parts m = andE2 (fwd (elem (PedestalDefinitions.lookup_cert "def_successor_cardinal") [X] (subject m)) (into sub m))
        val mz = hyp (In (EVar zv) B :: g) (In (EVar zv) B)
        val inOn_ = subI B on zv (andE1 (parts mz))
        val setB = use (allE thm_smaller_class_is_set [B,K]) less
        val unionOn = use (allE lem_union_of_ordinal_set_in_on [B]) (andI setB inOn_)
        val few = bySize g X
          (fn setX => fwd (use (allE (Mktd1Reader.theorem "thm_less_successor_cardinal_iff") [X,B]) setX) (at less setX))
          (fn properX =>
            let val same = use (use (allE thm_proper_classes_same_cardinality [on,X])
                  (at thm_burali_forti_on_proper properX)) properX
            in leTrans (leSub (at inOn_ properX)) (andE1 (fwd (allE thm_cardinality_eq_iff [on,X]) same)) end)
        val bound = allE thm_infinite_union_bound [X,B]
        val (wv,_) = dest_fora (#1 (dest_impl (#2 (dest_impl (#2 (dest_impl (concl bound)))))))
        val each = allI wv (impI (andE2 (parts (hyp (In (EVar wv) B :: g) (In (EVar wv) B)))))
        val small = use (use (use bound (at inf less)) few) each
      in bwd (elem (PedestalDefinitions.lookup_cert "def_successor_cardinal") [X] (union B)) (andI (in_set unionOn) (andI unionOn small)) end))) end)
end;
