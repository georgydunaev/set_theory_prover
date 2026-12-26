(**
  program/mktd1/library/union_from_tightness.ML

  thm_tightness_implies_union:
    V tight  -->  forall x. (x set) --> (U(x) set)

  V is tight when every proper class admits an injection from V (thm_universal_tightness_iff_
  proper_class_injections): this is limitation of size in von Neumann's form.  The proof uses
  comprehension, extensionality, heredity and the pair set.  It uses neither Tarski's axiom nor the
  power set, choice or regularity.

  (1) Replacement.  Let B be the class of the values on a set s of a functional relation phi, and
      suppose B is proper.  Take an injection j : V -> B and the set
      D = {u in s | some v has phi(u, j(v)) and u is not in v}.  Then j(D) is the value of some u in
      s, and u is in D exactly when it is not.
  (2) Union.  Let x be a set, suppose U(x) is proper and take an injection i : V -> U(x).  For y in x
      let A(y) be the class of the values at y of the sets v with i(v) in y; here a is the value of v
      at y when it is the only set with <y,a> in v.  A(y) is a set by (1), so
      D(y) = {a in A(y) | a is not in a} is a set outside A(y) (Russell).
      By (1) again, d = {<y,D(y)> | y in x} is a set.  Now i(d) lies in some y in x, and the value
      of d at y is D(y), so D(y) is in A(y).

  [WHY] The pedestal's axiom thm_size_limitation is about the cardinalities |X| and |V|, and
  |V| = ON when V injects into no ordinal.  In that form it does not give the union axiom without
  axm_tarski_universes (docs/explain/papers/math/union_and_size.tex); the tightness of V does.
**)
local
  open GlobVar ThmWithPrf SeqKit
  val V = eSets
  fun kpair a b = EInject (CHSymClass "opairK" [a,b])
  fun app f x = EInject (CHValOf (f,x))
  fun choose thEx callback =
    let val v = DefGen.fresh_var ()
    in exE_as v thEx (fn h => callback (EVar v) (hyp (h :: gl_of thEx) h)) end
  fun rhs th = case concl th of EInject (HP (TpIff (_,r))) => r | _ => err "equivalence"
  fun second fm = case fm of EInject (HP (TpConj [_,b])) => b | _ => err "conjunction"
  (* t in {v | body}: from (t set) and the body at t, and back *)
  fun into K t setT body = bwd (kappa_iff K t) (andI setT body)
  fun outof K m = andE2 (fwd (kappa_iff K (#1 (dest_in (concl m)))) m)
  fun wanted K t = second (rhs (kappa_iff K t))
  fun inV setT = use (allE (EqSubst.freshen thm_set_in_universal_class) [case concl setT of EInject e => valOf (destHPSet e)
                                                        | _ => err "sethood"]) setT
  (* eq : a = b, setA : a set, fact : P(a)  ==>  P(b) *)
  fun transport P eq setA fact =
    let val (a,b) = dest_eq (concl eq)
        val v = DefGen.fresh_var ()
        val K = CKappa (ClassBound v (P (EVar v)))
    in outof K (rw eq (In b K) (into K a setA fact)) end
  fun downward sub setB =
    let val (a,b) = dest_sub (concl sub)
    in use (allE (HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [a,b]) (andI sub setB) end
  fun properIff b = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [b]

  (* wide : G |- forall B. B proper --> V <~ B.   G |- B set, or a contradiction from an injection
     f of V into B; value m : f(v) in B and cancel p q eq : v = w for members v, w of V. *)
  fun setUnlessWide wide B refute =
    let
      val G = gl_of wide
      val gn = Neg (Set B) :: G
      val wideB = use (allE wide [B]) (bwd (properIff B) (hyp gn (Neg (Set B))))
      val absurd = choose (fwd (unf def_card_lesseq_cert [V,B]) wideB) (fn f => fn w =>
        let
          val mapping = fwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [f,V,B]) (andE1 w)
          val domain = eq_sub2 (andE2 (andE1 mapping))
          val range = andE2 mapping
          val single = injective_values f (andE2 w)
          val setValues = fwd (unf def_set_valued_cert [f])
            (andE2 (fwd (unf def_class_function_cert [f]) (andE1 (andE1 mapping))))
          fun inDom m = subE (lift (gl_of m) domain) m
          fun value m =
            let
              val (v,_) = dest_in (concl m)
              val rule = elem def_relational_image_cert [f,V] (app f v)
              val setValue = use (allE setValues [v]) (inDom m)
              val ex = second (rhs rule)
            in subE (lift (gl_of m) range)
                 (bwd rule (andI setValue (exI ex v (andI m (eqRefl (gl_of m) (app f v)))))) end
          fun cancel p q eq =
            use (allE (lift (gl_of eq) single) [#1 (dest_in (concl p)),#1 (dest_in (concl q))])
                (andI (andI (inDom (lift (gl_of eq) p)) (inDom (lift (gl_of eq) q))) eq)
        in refute f value cancel w end)
    in cases G (Set B) (hyp (Set B :: G) (Set B)) (botE absurd (Set B)) end

  (* (1): setS : s set;  uniq p q : b = c from p : phi(u,b), q : phi(u,c), both with u in s.
     The class of the values is {b | Ex u. u in s /\ phi(u,b)}, with the given bound variables. *)
  fun valuesClass bv uv s phi = CKappa (ClassBound bv (Ex uv (And (In (EVar uv) s) (phi (EVar uv) (EVar bv)))))
  fun replacement wide setS bv uv phi uniq =
    let
      val s = case concl setS of EInject e => valOf (destHPSet e) | _ => err "sethood"
      val B = valuesClass bv uv s phi
    in setUnlessWide wide B (fn j => fn value => fn cancel => fn w =>
      let
        val g = gl_of w
        val dv = DefGen.fresh_var () and vv = DefGen.fresh_var ()
        val v = EVar vv
        fun body u = Ex vv (And (In v V) (And (phi u (app j v)) (Neg (In u v))))
        val D = CKappa (ClassBound dv (And (In (EVar dv) s) (body (EVar dv))))
        val tv = DefGen.fresh_var ()
        val gt = In (EVar tv) D :: g
        val setD = downward (subI D s tv (andE1 (outof D (hyp gt (In (EVar tv) D))))) (lift g setS)
        val dV = inV setD
      in choose (outof B (value dV)) (fn u => fn info =>
        let
          val h = gl_of info
          val uS = andE1 info
          val m = In u D
          val gm = m :: h
          val notIn = negI (choose (andE2 (outof D (hyp gm m))) (fn v => fn e =>
            let
              val ge = gl_of e
              val same = cancel (andE1 e) dV (uniq (lift ge uS) (andE1 (andE2 e)) (lift ge (andE2 info)))
            in negE (andE2 (andE2 e)) (rw (eqSym same) (In u v) (hyp ge m)) end))
          val isIn = into D u (in_set uS)
            (andI uS (exI (second (wanted D u)) D (andI (lift h dV) (andI (andE2 info) notIn))))
        in negE notIn isIn end) end)
    end

  val pairSet = EqSubst.freshen (Mktd1Reader.theorem "thm_unordered_set_pair")
  fun setUp a b = andE1 (use (allE pairSet [#1 a,#1 b]) (andI (#2 a) (#2 b)))
  fun setOf th = (case concl th of EInject e => valOf (destHPSet e) | _ => err "sethood", th)
  fun setKpair setA setB =
    let val a = setOf setA and b = setOf setB
        val code = setUp (setOf (setUp a a)) (setOf (setUp a b))
    in rw (eqSym (unf (PedestalDefinitions.lookup_cert "def_kuratowski_pair") [#1 a,#1 b])) (Set (kpair (#1 a) (#1 b))) code end
  val pairInj = EqSubst.freshen (Mktd1Reader.theorem "lem_kuratowski_pair_injective")

  val x = EVar vx
  val tight = EInject (HPTight V)
  val G = [Set x,tight]
  val wide = fwd (lift G (Mktd1Reader.theorem "thm_universal_tightness_iff_proper_class_injections")) (hyp G tight)
  val setX = hyp G (Set x)
  val U = EInject (CHUnion x)
  val (av,uv,vv,bv,yv,pv,rv) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var (),
    DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())

  val unionSet = setUnlessWide wide U (fn i => fn value => fn cancel => fn w =>
    let
      val g = gl_of w
      val wide = lift g wide
      (* a is the only set with <y,a> in v *)
      fun only v y a = Fa bv (Impl (And (Set (EVar bv)) (In (kpair y (EVar bv)) v)) (Eq (EVar bv) a))
      fun valueAt v y a = And (In (kpair y a) v) (only v y a)
      fun phi y u a = And (Set a) (Ex vv (And (In (EVar vv) V)
                        (And (Eq (app i (EVar vv)) u) (valueAt (EVar vv) y a))))
      fun A y = valuesClass av uv y (phi y)
      fun D y = CKappa (ClassBound rv (And (In (EVar rv) (A y)) (Neg (In (EVar rv) (EVar rv)))))
      fun uniqA y _ p q =
        let val b = #1 (setOf (andE1 p))
        in choose (andE2 p) (fn _ => fn m => choose (lift (gl_of m) (andE2 q)) (fn v' => fn m' =>
          let
            val h = gl_of m'
            val m = lift h m
            val same = cancel (andE1 m) (andE1 m')
                         (eqTrans (andE1 (andE2 m)) (eqSym (andE1 (andE2 m'))))
            val bIn = rw same (In (kpair y b) v') (andE1 (andE2 (andE2 m)))
          in use (allE (andE2 (andE2 (andE2 m'))) [b]) (andI (lift h (andE1 p)) bIn) end)) end
      (* yx : y in x  ==>  D(y) set *)
      fun setD yx =
        let
          val h = gl_of yx
          val (y,_) = dest_in (concl yx)
          val setA = replacement (lift h wide) (in_set yx) av uv (phi y) (uniqA y)
          val t = DefGen.fresh_var ()
          val gt = In (EVar t) (D y) :: h
        in downward (subI (D y) (A y) t (andE1 (outof (D y) (hyp gt (In (EVar t) (D y)))))) setA end
      fun pairOf y p = Eq p (kpair y (D y))
      val d = valuesClass pv yv x pairOf
      val dSet = replacement wide (lift g setX) pv yv pairOf (fn _ => fn p => fn q => eqTrans p (eqSym q))
      val dV = inV dSet
    in choose (andE2 (fwd (elem def_unary_union_cert [x] (app i d)) (value dV))) (fn y => fn info =>
      let
        val h = gl_of info
        val yx = andE1 info
        val setY = in_set yx
        val Dy = D y
        val setDy = setD yx
        val code = kpair y Dy
        val codeIn = into d code (setKpair setY setDy)
                       (exI (wanted d code) y (andI yx (eqRefl h code)))
        val b = EVar bv
        val hb = And (Set b) (In (kpair y b) d)
        val gb = hb :: h
        val unique = choose (outof d (andE2 (hyp gb hb))) (fn y' => fn e =>
          let
            val ge = gl_of e
            val setY' = in_set (andE1 e)
            val parts = use (use (allE pairInj [y,b,y',D y'])
                (andI (andI (lift ge setY) (andE1 (hyp ge hb))) (andI setY' (setD (andE1 e))))) (andE2 e)
          in transport (fn t => Eq b (D t)) (eqSym (andE1 parts)) setY' (andE2 parts) end)
        val valued = andI codeIn (allI bv (impI unique))
        val u = app i d
        val body = wanted (A y) Dy
        val phiU = andI setDy (exI (second (phi y u Dy)) d
                     (andI (lift h dV) (andI (eqRefl h u) valued)))
        val inA = into (A y) Dy setDy (exI body u (andI (andE2 info) phiU))
        val self = In Dy Dy
        val gs = self :: h
        val notSelf = negI (negE (andE2 (outof Dy (hyp gs self))) (hyp gs self))
      in negE notSelf (into Dy Dy setDy (andI inA notSelf)) end) end)
in
  val thm_tightness_implies_union = DefGen.verify "thm_tightness_implies_union"
    (impI (allI vx (impI unionSet)))
end;
