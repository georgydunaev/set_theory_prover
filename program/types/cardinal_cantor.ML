(* Cantor's theorem and its consequences for all classes: X < P(X) exactly when X is a set,
   all proper classes have the size of V, and there is no set of all cardinals. *)
structure CardinalMaps = struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  (* Injection of D into C given by a term, from
       range   : fn u => fn m => ..   with m : u in D          |- term u in C
       cancel  : fn u => fn v => fn mu => fn mv => fn same => ..       |- u = v
     Both are proved once at fresh points, so the binders of the library graph cannot clash with
     binders of the term. *)
  fun injection base D C term range cancel =
    let
      val uv = DefGen.fresh_var () and vv = DefGen.fresh_var ()
      val u = EVar uv and v = EVar vv
      val ranges = allI uv (suppose base (In u D) (fn m => range u m))
      val cancels = allI uv (allI vv (suppose base (In u D) (fn mu =>
        suppose (gl_of mu) (In v D) (fn mv => suppose (gl_of mv) (Eq (term u) (term v)) (fn same =>
          cancel u v (at mu same) (at mv same) same)))))
      fun name m = #1 (dest_in (concl m))
    in classInjectionGraph base D C term (fn m => use (allE (at ranges m) [name m]) m)
         (fn mu => fn mv => fn same =>
           use (use (use (allE (at cancels same) [name mu,name mv]) (at mu same)) (at mv same)) same)
    end
  (* setA : A set  ==>  {A} set *)
  fun singletonSet setA =
    let
      val A = valOf (setPart (concl setA))
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val g = [In z (sng A)]
      val info = fwd (elem def_singleton_cert [A] z) (hyp g (In z (sng A)))
      val sub = subI (sng A) (up (A,A)) zv
        (bwd (elem def_upair_cert [A,A] z) (andI (andE1 info) (orI1 (Eq z A) (andE2 info))))
    in subsetSet sub (use (freshAll Thm.PairSetAx_closed [A,A]) (andI setA setA)) end
end
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit CardinalMaps
  fun inPower setS sub =
    let val (S,X) = dest_sub (concl sub)
    in bwd (freshAll thm_in_power_iff [X,S]) (both setS sub) end
  fun powerSub m =
    let val (S,P) = dest_in (concl m)
        val X = case P of EInject h => valOf (destCHPower h) | _ => err "power"
    in andE2 (fwd (freshAll thm_in_power_iff [X,S]) m) end
in
  (* Cantor: the power class of a set does not inject into the set. *)
  val thm_cantor_no_injection = law1 "thm_cantor_no_injection" vX (fn X =>
    suppose [] (Set X) (fn setX => negI (
      let
        val P = Power X
        val h = le P X
        val g0 = h :: gl_of setX
      in withClassInjection P X (hyp g0 h) (fn g => fn f => fn valueIn => fn cancel =>
        let
          val yv = DefGen.fresh_var () and sv = DefGen.fresh_var ()
          fun body y s = And (In s P) (And (Eq (f s) y) (Neg (In y s)))
          fun cond y = Ex sv (body y (EVar sv))
          val D = CKappa (ClassBound yv (cond (EVar yv)))
          val y = EVar yv
          val gy = In y D :: g
          val subD = subI D X yv (choose (andE2 (fwd (kappa_iff D y) (hyp gy (In y D)))) (fn s => fn info =>
            rw (andE1 (andE2 info)) (In y X) (valueIn (andE1 info))))
          val inP = inPower (subsetSet subD (lift g setX)) subD
          val d = f D
          val ind = In d D
          val gd = ind :: g
          val absent = negI (choose (andE2 (fwd (kappa_iff D d) (hyp gd ind))) (fn s => fn info =>
            let val same = cancel (andE1 info) (at inP info) (andE1 (andE2 info))
            in negE (rw same (Neg ind) (andE2 (andE2 info))) (at (hyp gd ind) info) end))
          val present = bwd (kappa_iff D d) (andI (in_set (valueIn inP))
            (exI (cond d) D (andI inP (andI (eqRefl g d) absent))))
        in negE absent present end) end)))

  (* X < P(X) exactly when X is a set. *)
  val thm_cantor = law1 "thm_cantor" vX (fn X =>
    DefGen.iff_intro
      (freshAll thm_smaller_class_is_set [X,Power X])
      (suppose [] (Set X) (fn s =>
        bwd (unf def_card_less_cert [X,Power X]) (use (freshAll thm_cantor_no_injection [X]) s))))

  (* Every class injects into its power class by x |-> {x}. *)
  val thm_class_injects_into_power_class = law1 "thm_class_injects_into_power_class" vX (fn X =>
    injection [] X (Power X) sng
      (fn x => fn m =>
        let
          val zv = DefGen.fresh_var ()
          val z = EVar zv
          val sub = subI (sng x) X zv
            (let val g = In z (sng x) :: gl_of m
                 val e = andE2 (fwd (elem def_singleton_cert [x] z) (hyp g (In z (sng x))))
             in rw (eqSym e) (In z X) (lift g m) end)
        in inPower (singletonSet (in_set m)) sub end)
      (fn x => fn y => fn mx => fn my => fn same =>
        let val self = bwd (elem def_singleton_cert [x] x) (andI (in_set mx) (eqRefl (gl_of mx) x))
        in andE2 (fwd (elem def_singleton_cert [y] x) (rw same (In x (sng y)) self)) end))

  (* V, the power classes and the class of set cardinals *)
  fun properIff K = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [K]
  fun cardOn p K = fwd (lift (gl_of p) (freshAll thm_proper_class_iff_cardinality_ordinals [K])) p

  (* Limitation of size: all proper classes have the same cardinality. *)
  val thm_proper_classes_same_cardinality = law2 "thm_proper_classes_same_cardinality" (vX,vY) (fn X => fn Y =>
    suppose [] (proper X) (fn p => suppose (gl_of p) (proper Y) (fn q =>
      eqTrans (at (cardOn p X) q) (eqSym (cardOn q Y)))))

  val thm_proper_power_class_same_cardinality = law1 "thm_proper_power_class_same_cardinality" vX (fn X =>
    suppose [] (proper X) (fn p =>
      let
        val P = Power X
        val g = Set P :: gl_of p
        val setX = use (use (freshAll thm_set_from_injection_into_set [X,P])
          (lift g (freshAll thm_class_injects_into_power_class [X]))) (hyp g (Set P))
        val notSet = negI (negE (lift g (fwd (properIff X) p)) setX)
        val q = bwd (properIff P) notSet
      in eqTrans (cardOn q P) (eqSym (cardOn p X)) end))

  (* For every set there is a strictly larger set. *)
  val thm_no_largest_set_size = law1 "thm_no_largest_set_size" vX (fn X =>
    suppose [] (Set X) (fn s =>
      let
        val Y = EVar vY
        val wanted = Ex vY (And (Set Y) (lt X Y))
        val setP = use (freshAll lem_power_set_from_tarski [X]) s
      in exI wanted (Power X) (andI setP (bwd (freshAll thm_cantor [X]) s)) end))

  (* The cardinals that are sets form a proper class. *)
  val thm_set_cardinals_proper = law "thm_set_cardinals_proper" [] (fn _ =>
    let
      val k = EVar vk
      val C = CKappa (ClassBound vk (And (In k on) (isCard k)))
      val g = [Set C]
      val U = EInject (CHUnion C)
      val setU = use (freshAll thm_union_set_from_tarski [C]) (hyp g (Set C))
      val P = Power U
      val setP = use (freshAll lem_power_set_from_tarski [U]) setU
      val c = CCard P
      val inOn = use (freshAll thm_set_cardinality_in_on [P]) setP
      val inC = bwd (kappa_iff C c) (andI (in_set inOn) (andI inOn (lift g (freshAll thm_cardinality_is_cardinal [P]))))
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val rule = elem def_unary_union_cert [C] z
      val gz = In z c :: g
      val mz = hyp gz (In z c)
      val sub = subI c U zv (bwd rule (andI (in_set mz)
        (exI (#2 (conj (rhsOf rule))) c (andI (lift gz inC) mz))))
      val small = leTrans (lift g (freshAll lem_class_injects_into_cardinality [P])) (leSub sub)
      val absurd = negE (use (freshAll thm_cantor_no_injection [U]) setU) small
    in bwd (properIff C) (negI absurd) end)
end;

(* X <~ Y implies P(X) <~ P(Y): a subset s of X goes to its image under the injection. *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit CardinalMaps
  fun powerParts X m = fwd (at (freshAll thm_in_power_iff [X,#1 (dest_in (concl m))]) m) m
in
  val thm_power_class_monotone = law2 "thm_power_class_monotone" (vX,vY) (fn X => fn Y =>
    suppose [] (le X Y) (fn h => withClassInjection X Y h (fn g => fn f => fn valueIn => fn cancel =>
      let
        val yv = DefGen.fresh_var () and xv = DefGen.fresh_var ()
        fun cond s y = Ex xv (And (In (EVar xv) s) (Eq (f (EVar xv)) y))
        fun image s = CKappa (ClassBound yv (cond s (EVar yv)))
        (* m : x in s  ==>  f x in image s *)
        fun imageIn subS m =
          let val (x,s) = dest_in (concl m)
              val fx = in_set (valueIn (into subS m))
          in bwd (kappa_iff (image s) (f x)) (andI fx (exI (cond s (f x)) x (andI m (eqRefl (gl_of m) (f x))))) end
        fun range s m =
          let
            val parts = powerParts X m
            val D = image s
            val y = EVar yv
            fun reps n = andE2 (fwd (kappa_iff D (#1 (dest_in (concl n)))) n)
            val gy = In y D :: gl_of m
            val sub = subI D Y yv (choose (reps (hyp gy (In y D))) (fn x => fn info =>
              rw (andE2 info) (In y Y) (valueIn (into (andE2 parts) (andE1 info)))))
            val setD = setOfRange (andE1 parts) D f reps
          in bwd (freshAll thm_in_power_iff [Y,D]) (andI setD sub) end
        (* one half of injectivity: image s = image t ==> s c= t *)
        fun half s t ms mt same =
          let
            val ps = powerParts X ms and pt = powerParts X mt
            val x = EVar xv
            val zv = DefGen.fresh_var ()
            val z = EVar zv
            val gz = In z s :: gl_of same
            val mz = hyp gz (In z s)
            val inT = rw (at same mz) (In (f z) (image t)) (imageIn (andE2 ps) mz)
          in subI s t zv (choose (andE2 (fwd (kappa_iff (image t) (f z)) inT)) (fn w => fn info =>
               let val e = cancel (into (andE2 pt) (andE1 info)) (at (into (andE2 ps) mz) info) (andE2 info)
               in rw e (In z t) (andE1 info) end)) end
      in injection g (Power X) (Power Y) image range
           (fn s => fn t => fn ms => fn mt => fn same =>
             eqI (half s t ms mt same) (half t s mt ms (eqSym same))) end)))

  (* Equal cardinalities give power classes of equal cardinality. *)
  val thm_power_class_cardinality_cong = law2 "thm_power_class_cardinality_cong" (vX,vY) (fn X => fn Y =>
    suppose [] (Eq (CCard X) (CCard Y)) (fn e =>
      let val both_ = fwd (freshAll thm_cardinality_eq_iff [X,Y]) e
      in bwd (freshAll thm_cardinality_eq_iff [Power X,Power Y])
           (andI (use (freshAll thm_power_class_monotone [X,Y]) (andE1 both_))
                 (use (freshAll thm_power_class_monotone [Y,X]) (andE2 both_))) end))
end;
