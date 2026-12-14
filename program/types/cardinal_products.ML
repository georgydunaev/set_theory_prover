(* The product of two classes, A x B = { z | exists a in A, b in B, z = (a, b) }, with Dunaev
   pairs; its size is the product of the cardinalities.  The laws of multiplication hold for all
   classes; equality of cardinal numbers is |X| = |Y|. *)
structure ClassProduct = struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit CardinalMaps
in
  fun prod (A,B) = EInject (HC (CpSymbol ("ClassProduct", false, [lo A, lo B])))
  val def_class_product_cert = KernelDefinitions.new_class_definition {
    name = "def_class_product", params = map LVariable_id [vA,vB], extra_bound = map LVariable_id [vz,va,vb],
    lhs = fn [A,B] => prod (A,B) | _ => err "ClassProduct arity",
    rhs = fn [A,B] => (fn [LVariable_id z,LVariable_id a,LVariable_id b] =>
        CKappa (ClassBound z (Ex a (And (In (EVar a) A)
          (Ex b (And (In (EVar b) B) (Eq (EVar z) (pr (EVar a,EVar b))))))))
      | _ => err "ClassProduct binders") | _ => err "ClassProduct arguments"
  }
  fun prodParts c = case c of
      EInject (HC (CpSymbol ("ClassProduct",_,[EInject (HLO (VClass A)),EInject (HLO (VClass B))]))) => (A,B)
    | _ => err "not a class product"

  (* (a, b) in A x B  iff  a in A /\ b in B *)
  val thm_pair_in_class_product = law "thm_pair_in_class_product" [vA,vB,va,vb]
    (fn [A,B,a,b] =>
      let
        val p = pr (a,b)
        val rule = elem def_class_product_cert [A,B] p
        val ahead = suppose [] (In p (prod (A,B))) (fn m =>
          choose (andE2 (fwd rule m)) (fn x => fn info =>
            choose (andE2 info) (fn y => fn info2 =>
              let val same = use (freshAll thm_dunaev_opair_injective [a,b,x,y]) (andE2 info2)
              in andI (rw (eqSym (andE1 same)) (In a A) (at (andE1 info) info2))
                      (rw (eqSym (andE2 same)) (In b B) (andE1 info2)) end)))
        val back = suppose [] (And (In a A) (In b B)) (fn h =>
          let
            val setP = use (freshAll thm_dunaev_pair_set [a,b]) (andI (in_set (andE1 h)) (in_set (andE2 h)))
            val ex = #2 (conj (rhsOf rule))
            val (w,_) = dest_ex (#2 (conj (#2 (dest_ex ex))))
            val inner = Ex w (And (In (EVar w) B) (Eq p (pr (a,EVar w))))
          in bwd rule (andI setP (exI ex a (andI (andE1 h) (exI inner b (andI (andE2 h) (eqRefl (gl_of h) p)))))) end)
      in DefGen.iff_intro ahead back end
     | _ => err "pair in product")

  (* z in A x B  ==>  pr1 z in A, pr2 z in B, z = (pr1 z, pr2 z) *)
  val lem_class_product_projections = law3 "lem_class_product_projections" (vA,vB,vz) (fn A => fn B => fn z =>
    let
      val goal = And (In (CPr1 z) A) (And (In (CPr2 z) B) (Eq z (pr (CPr1 z,CPr2 z))))
    in suppose [] (In z (prod (A,B))) (fn m =>
      choose (andE2 (fwd (elem def_class_product_cert [A,B] z) m)) (fn x => fn info =>
        choose (andE2 info) (fn y => fn info2 =>
          let
            val g = gl_of info2
            val e = andE2 info2
            val p = pr (x,y)
            val one = eqTrans (rw (eqSym e) (Eq (CPr1 z) (CPr1 p)) (eqRefl g (CPr1 p)))
                              (lift g (TypeFormerModels.pr1_pair x y))
            val two = eqTrans (rw (eqSym e) (Eq (CPr2 z) (CPr2 p)) (eqRefl g (CPr2 p)))
                              (lift g (TypeFormerModels.pr2_pair x y))
            val whole = eqTrans e (eqTrans (rw (eqSym one) (Eq p (pr (CPr1 z,y))) (eqRefl g p))
              (rw (eqSym two) (Eq (pr (CPr1 z,y)) (pr (CPr1 z,CPr2 z))) (eqRefl g (pr (CPr1 z,y)))))
          in andI (rw (eqSym one) (In (CPr1 z) A) (at (andE1 info) info2))
               (andI (rw (eqSym two) (In (CPr2 z) B) (andE1 info2)) whole) end))) end)

  fun pairIn ma mb =
    let val (a,A) = dest_in (concl ma) and (b,B) = dest_in (concl mb)
    in bwd (freshAll thm_pair_in_class_product [A,B,a,b]) (both ma mb) end
  (* m : z in A x B  ==>  {first : pr1 z in A, second : pr2 z in B, whole : z = (pr1 z, pr2 z)} *)
  fun projections m =
    let val (z,P) = dest_in (concl m)
        val (A,B) = prodParts P
        val h = use (freshAll lem_class_product_projections [A,B,z]) m
    in {first = andE1 h, second = andE1 (andE2 h), whole = andE2 (andE2 h)} end
  (* a = c, b = d  ==>  (a, b) = (c, d) *)
  fun pairEq e1 e2 =
    let val g = gl_of (both e1 e2)
        val (a,c) = dest_eq (concl e1) and (b,d) = dest_eq (concl e2)
    in eqTrans (rw (lift g e1) (Eq (pr (a,b)) (pr (c,b))) (eqRefl g (pr (a,b))))
               (rw (lift g e2) (Eq (pr (c,b)) (pr (c,d))) (eqRefl g (pr (c,b)))) end
  (* (a, b) = (c, d)  ==>  a = c,  b = d *)
  fun pairSplit same =
    let
      val (p,q) = dest_eq (concl same)
      fun comps t = case t of EInject h => valOf (destCHOPair h) | _ => err "pair"
      val (a,b) = comps p and (c,d) = comps q
      val h = use (freshAll thm_dunaev_opair_injective [a,b,c,d]) same
    in (andE1 h,andE2 h) end
  (* u, v in products with equal projections are equal *)
  fun samePair mu mv e1 e2 =
    eqTrans (at (#whole (projections mu)) e1) (eqTrans (pairEq e1 e2) (eqSym (at (#whole (projections mv)) e1)))
  (* Same cardinality from two injections. *)
  fun sameSize xy yx =
    let val (a,b) = leParts xy
    in use (use (freshAll thm_cantor_bernstein [a,b]) xy) yx end
  fun sizeParts e =
    let val (a,b) = dest_eq (concl e)
        fun k t = case t of EInject h => valOf (destCHCard h) | _ => err "cardinality"
        val h = fwd (freshAll thm_cardinality_eq_iff [k a,k b]) e
    in (andE1 h,andE2 h) end
end
end;
(* used by types/entries.ML *)
val def_class_product_cert = ClassProduct.def_class_product_cert;
val thm_pair_in_class_product = ClassProduct.thm_pair_in_class_product;

(* ---- The laws of multiplication ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit CardinalMaps ClassProduct
in
  val thm_class_product_monotone = law "thm_class_product_monotone" [vA,vB,vC,vD] (fn [A,B,C,D] =>
    suppose [] (le A C) (fn ac => suppose (gl_of ac) (le B D) (fn bd =>
      withClassInjection A C (at ac bd) (fn g1 => fn f => fn fIn => fn fCancel =>
        withClassInjection B D (lift g1 bd) (fn g2 => fn h => fn hIn => fn hCancel =>
          injection g2 (prod (A,B)) (prod (C,D)) (fn z => pr (f (CPr1 z),h (CPr2 z)))
            (fn _ => fn m => let val p = projections m in pairIn (fIn (#first p)) (hIn (#second p)) end)
            (fn _ => fn _ => fn mu => fn mv => fn same =>
              let val (e1,e2) = pairSplit same
                  val p = projections mu and q = projections mv
              in samePair mu mv (fCancel (#first p) (#first q) e1) (hCancel (#second p) (#second q) e2) end)))))
    | _ => err "product monotone")

  (* Multiplication is well defined on cardinalities. *)
  val thm_class_product_cardinality_cong = law "thm_class_product_cardinality_cong" [vA,vB,vC,vD] (fn [A,B,C,D] =>
    suppose [] (Eq (CCard A) (CCard C)) (fn e1 => suppose (gl_of e1) (Eq (CCard B) (CCard D)) (fn e2 =>
      let
        val (ac,ca) = sizeParts (at e1 e2) and (bd,db) = sizeParts e2
        fun mono (a,b,c,d) x y = use (use (freshAll thm_class_product_monotone [a,b,c,d]) x) y
      in sameSize (mono (A,B,C,D) ac bd) (mono (C,D,A,B) ca db) end))
    | _ => err "product congruence")

  val lem_class_product_swap = law2 "lem_class_product_swap" (vA,vB) (fn A => fn B =>
    injection [] (prod (A,B)) (prod (B,A)) (fn z => pr (CPr2 z,CPr1 z))
      (fn _ => fn m => let val p = projections m in pairIn (#second p) (#first p) end)
      (fn _ => fn _ => fn mu => fn mv => fn same =>
        let val (e2,e1) = pairSplit same in samePair mu mv e1 e2 end))

  val thm_class_product_commutative = law2 "thm_class_product_commutative" (vA,vB) (fn A => fn B =>
    sameSize (freshAll lem_class_product_swap [A,B]) (freshAll lem_class_product_swap [B,A]))

  val lem_class_product_associate = law3 "lem_class_product_associate" (vA,vB,vC) (fn A => fn B => fn C =>
    injection [] (prod (prod (A,B),C)) (prod (A,prod (B,C)))
      (fn z => pr (CPr1 (CPr1 z),pr (CPr2 (CPr1 z),CPr2 z)))
      (fn _ => fn m =>
        let val p = projections m val q = projections (#first p)
        in pairIn (#first q) (pairIn (#second q) (#second p)) end)
      (fn _ => fn _ => fn mu => fn mv => fn same =>
        let val (e1,rest) = pairSplit same
            val (e2,e3) = pairSplit rest
        in samePair mu mv (samePair (#first (projections mu)) (#first (projections mv)) e1 e2) e3 end))

  (* (A x B) x C and A x (B x C) have the same cardinality: the second injection goes through
     the first one and three exchanges of factors. *)
  val thm_class_product_associative = law3 "thm_class_product_associative" (vA,vB,vC) (fn A => fn B => fn C =>
    let
      fun swap x y = freshAll lem_class_product_swap [x,y]
      fun assoc x y z = freshAll lem_class_product_associate [x,y,z]
      val back = leTrans (swap A (prod (B,C))) (leTrans (assoc B C A) (leTrans (swap B (prod (C,A)))
                   (leTrans (assoc C A B) (swap C (prod (A,B))))))
    in sameSize (assoc A B C) back end)

  (* One factor with a member does not make the product smaller. *)
  val thm_class_injects_into_product = law2 "thm_class_injects_into_product" (vA,vB) (fn A => fn B =>
    let val some = Ex vb (In (EVar vb) B)
    in suppose [] some (fn h => choose h (fn b => fn mb =>
         injection (gl_of mb) A (prod (A,B)) (fn x => pr (x,b))
           (fn _ => fn m => pairIn m mb)
           (fn _ => fn _ => fn _ => fn _ => fn same => #1 (pairSplit same)))) end)

  (* 1 is neutral: A x {b} has the size of A for every set b. *)
  val thm_class_product_singleton = law2 "thm_class_product_singleton" (vA,vb) (fn A => fn b =>
    suppose [] (Set b) (fn s =>
      let
        val one = sng b
        val mb = bwd (elem def_singleton_cert [b] b) (andI s (eqRefl (gl_of s) b))
        fun value m = andE2 (fwd (elem def_singleton_cert [b] (#1 (dest_in (concl m)))) m)
        val down = injection (gl_of s) (prod (A,one)) A CPr1
          (fn _ => fn m => #first (projections m))
          (fn _ => fn _ => fn mu => fn mv => fn same =>
            samePair mu mv same (eqTrans (at (value (#second (projections mu))) same)
              (eqSym (at (value (#second (projections mv))) same))))
        val up_ = injection (gl_of s) A (prod (A,one)) (fn x => pr (x,b))
          (fn _ => fn m => pairIn m (at mb m))
          (fn _ => fn _ => fn _ => fn _ => fn same => #1 (pairSplit same))
      in sameSize down up_ end))

  (* 0 annihilates: A x 0 = 0. *)
  val thm_class_product_empty = law1 "thm_class_product_empty" vA (fn A =>
    let
      val P = prod (A,emp)
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      fun none m = negE (at (freshAll thm_not_in_emptyset [#1 (dest_in (concl m))]) m) m
      val m1 = hyp [In z P] (In z P) and m2 = hyp [In z emp] (In z emp)
    in eqI (subI P emp zv (botE (none (#second (projections m1))) (In z emp)))
           (subI emp P zv (botE (none m2) (In z P))) end)

  (* The product of two sets is a set. *)
  val thm_class_product_set = law2 "thm_class_product_set" (vA,vB) (fn A => fn B =>
    suppose [] (Set A) (fn setA => suppose (gl_of setA) (Set B) (fn setB =>
      let
        val g0 = gl_of setB
        val yv = DefGen.fresh_var () and bv = DefGen.fresh_var () and av = DefGen.fresh_var ()
        fun rowCond a y = Ex bv (And (In (EVar bv) B) (Eq (pr (a,EVar bv)) y))
        fun row a = CKappa (ClassBound yv (rowCond a (EVar yv)))
        val rowSets = allI av (setOfRange setB (row (EVar av)) (fn b => pr (EVar av,b))
          (fn m => andE2 (fwd (kappa_iff (row (EVar av)) (#1 (dest_in (concl m)))) m)))
        val tv = DefGen.fresh_var ()
        fun famCond t = Ex av (And (In (EVar av) A) (Eq (row (EVar av)) t))
        val F = CKappa (ClassBound tv (famCond (EVar tv)))
        val setF = setOfRange (lift g0 setA) F row
          (fn m => andE2 (fwd (kappa_iff F (#1 (dest_in (concl m)))) m))
        val U = EInject (CHUnion F)
        val setU = use (freshAll thm_union_set_from_tarski [F]) setF
        val zv = DefGen.fresh_var ()
        val z = EVar zv
        val g = In z (prod (A,B)) :: g0
        val m = hyp g (In z (prod (A,B)))
        val p = projections m
        val a = CPr1 z
        val inRow = bwd (kappa_iff (row a) z) (andI (in_set m)
          (exI (rowCond a z) (CPr2 z) (andI (#second p) (eqSym (#whole p)))))
        val inF = bwd (kappa_iff F (row a)) (andI (lift g (allE rowSets [a]))
          (exI (famCond (row a)) a (andI (#first p) (eqRefl g (row a)))))
        val rule = elem def_unary_union_cert [F] z
        val sub = subI (prod (A,B)) U zv (bwd rule (andI (in_set m)
          (exI (#2 (conj (rhsOf rule))) (row a) (andI inF inRow))))
      in subsetSet sub setU end)))

  (* A product with a nonempty proper factor has the size of V. *)
  val thm_class_product_proper = law2 "thm_class_product_proper" (vA,vB) (fn A => fn B =>
    suppose [] (proper A) (fn p => suppose (gl_of p) (Ex vb (In (EVar vb) B)) (fn some =>
      let
        val P = prod (A,B)
        val g = Set P :: gl_of some
        val inj = use (freshAll thm_class_injects_into_product [A,B]) some
        val setA = use (use (freshAll thm_set_from_injection_into_set [A,P]) (lift g inj)) (hyp g (Set P))
        fun properIff K = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [K]
      in bwd (properIff P) (negI (negE (lift g (fwd (properIff A) p)) setA)) end)))
end;
