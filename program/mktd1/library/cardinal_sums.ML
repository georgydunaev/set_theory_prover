(* The disjoint sum of two classes, A + B = (A x {set0}) u (B x {set1}); its size is the sum of the
   cardinalities.  The laws of addition and distributivity hold for all classes. *)
use "mktd1/theories/cardinal_products.mktd1";
use "mktd1/library/class_product_steps.ML";
structure ClassSum = struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit CardinalMaps ClassProduct
in
  val tag0 = set_numeral 0
  val tag1 = set_numeral 1
  fun bu (a,b) = EInject (CHBinUnion (a,b))
  fun csum (A,B) = EInject (HC (CpSymbol ("ClassSum", false, [lo A, lo B])))
  val def_class_sum_cert = PedestalDefinitions.new_class_definition {
    name = "def_class_sum", params = [vA,vB], extra_bound = [],
    lhs = fn [A,B] => csum (A,B) | _ => err "ClassSum arity",
    rhs = fn [A,B] => (fn [] => bu (prod (A,sng tag0),prod (B,sng tag1))
      | _ => err "ClassSum binders") | _ => err "ClassSum arguments"
  }
  fun sumParts c = case c of
      EInject (HC (CpSymbol ("ClassSum",_,[EInject (HLO (VClass A)),EInject (HLO (VClass B))]))) => (A,B)
    | _ => err "not a class sum"

  val zero = unf def_set0_cert []                                                    (* |- set0 = 0 *)
  val tag0Set = in_set (rw (eqSym zero) (In tag0 om) (andE1 (fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive"))))
  fun selfIn s = let val b = valOf (setPart (concl s))
                 in bwd (elem def_singleton_cert [b] b) (andI s (eqRefl (gl_of s) b)) end
  val zeroInOne = rw (eqSym thm_set1_singleton) (In tag0 tag1) (selfIn tag0Set)
  val tag1Set = in_set (rw (eqSym thm_set1_singleton) (In tag1 (sng (sng tag0))) (selfIn (singletonSet tag0Set)))
  (* set0 = set1 is impossible *)
  val tagsDiffer = DefGen.verify "lem_sum_tags_differ"
    (let val h = Eq tag0 tag1
         val m = rw (lift [h] zero) (In tag0 emp) (rw (eqSym (hyp [h] h)) (In tag0 tag0) (lift [h] zeroInOne))
     in negI (negE (lift [h] (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [tag0])) m) end)

  (* z in A + B  iff  z in A x {set0} or z in B x {set1} *)
  val lem_class_sum_members = law3 "lem_class_sum_members" (vA,vB,vz) (fn A => fn B => fn z =>
    let
      val df = unf def_class_sum_cert [A,B]
      val (K,U) = dest_eq (concl df)
      val L = prod (A,sng tag0) and R = prod (B,sng tag1)
      val rule = elem def_binunion_cert [L,R] z
      val ahead = suppose [] (In z K) (fn m => andE2 (fwd rule (rw (at df m) (In z U) m)))
      val back = suppose [] (Or (In z L) (In z R)) (fn h =>
        let val s = orE h (in_set (hyp (In z L :: gl_of h) (In z L))) (in_set (hyp (In z R :: gl_of h) (In z R)))
        in rw (eqSym (at df h)) (In z K) (bwd rule (andI s h)) end)
    in DefGen.iff_intro ahead back end)

  val thm_class_sum_left_member = lawUnder "thm_class_sum_left_member" [vA,vB,vx]
    (fn [A,B,a] => [In a A] | _ => err "class sum")
    (fn [A,B,a] => (fn [m] =>
        bwd (allE lem_class_sum_members [A,B,pr (a,tag0)])
            (orI1 (In (pr (a,tag0)) (prod (B,sng tag1))) (pairIn m (at (selfIn tag0Set) m)))
      | _ => err "class sum") | _ => err "class sum")
  val thm_class_sum_right_member = lawUnder "thm_class_sum_right_member" [vA,vB,vx]
    (fn [A,B,b] => [In b B] | _ => err "class sum")
    (fn [A,B,b] => (fn [m] =>
        bwd (allE lem_class_sum_members [A,B,pr (b,tag1)])
            (orI2 (In (pr (b,tag1)) (prod (A,sng tag0))) (pairIn m (at (selfIn tag1Set) m)))
      | _ => err "class sum") | _ => err "class sum")
  fun inl B m =    (* m : a in A ==> (a,set0) in A + B *)
    let val (a,A) = dest_in (concl m) in citeLaw thm_class_sum_left_member [A,B,a] [m] end
  fun inr A m =    (* m : b in B ==> (b,set1) in A + B *)
    let val (b,B) = dest_in (concl m) in citeLaw thm_class_sum_right_member [A,B,b] [m] end

  (* m : z in A + B;  left gets  pr1 z in A, pr2 z = set0;  right gets  pr1 z in B, pr2 z = set1;
     both get z = (pr1 z, pr2 z) *)
  fun sumCases m left right =
    let
      val (z,S) = dest_in (concl m)
      val (A,B) = sumParts S
      val either = fwd (allE lem_class_sum_members [A,B,z]) m
      val (l,r) = dest_or (concl either)
      fun info b h =
        let val p = projections h
            val e = andE2 (fwd (elem def_singleton_cert [b] (CPr2 z)) (#second p))
        in {first = #first p, tag = e, whole = eqTrans (#whole p) (equalPairs (eqRefl (gl_of h) (CPr1 z)) e)} end
    in orE either (left (info tag0 (hyp (l :: gl_of either) l)))
                  (right (info tag1 (hyp (r :: gl_of either) r))) end

  fun iff_ phi a b = #1 (dest_eq (#2 (dest_impl (concl (CondFromCompr.if_true phi a b)))))
  (* yes : phi ==> CIF phi THEN a ELSE b = a;   no : ~phi ==> .. = b *)
  fun ifYes yes a b = use (CondFromCompr.if_true (concl yes) a b) yes
  fun ifNo phi no a b = use (CondFromCompr.if_false phi a b) no

  (* An injection A + B -> C from injective f : A -> C and g : B -> C with disjoint ranges.
       rangeF m, rangeG m ;  cancelF mu mv same, cancelG mu mv same : u = v
       clash ma mb same : Bot   for  f a = g b  *)
  fun sumInjection base A B C f g rangeF rangeG cancelF cancelG clash =
    let
      fun phi z = Eq (CPr2 z) tag0
      fun term z = iff_ (phi z) (f (CPr1 z)) (g (CPr1 z))
      fun notZero e = (* e : t = set1 ==> ~ t = set0 *)
        let val t = #1 (dest_eq (concl e))
            val h = Eq t tag0
            val gh = h :: gl_of e
        in negI (negE (lift gh tagsDiffer) (eqTrans (eqSym (hyp gh h)) (lift gh e))) end
      fun valueL z i = ifYes (#tag i) (f (CPr1 z)) (g (CPr1 z))
      fun valueR z i = ifNo (phi z) (notZero (#tag i)) (f (CPr1 z)) (g (CPr1 z))
      fun sameWhole iu iv e = (* pr1 u = pr1 v, both with the same tag *)
        let val g0 = gl_of e
            val tg = eqRefl g0 (#2 (dest_eq (concl (#tag iu))))
        in eqTrans (at (#whole iu) e) (eqTrans (equalPairs e tg) (eqSym (at (#whole iv) e))) end
    in injection base (csum (A,B)) C term
         (fn z => fn m => sumCases m
           (fn i => rw (eqSym (valueL z i)) (In (term z) C) (rangeF (#first i)))
           (fn i => rw (eqSym (valueR z i)) (In (term z) C) (rangeG (#first i))))
         (fn u => fn v => fn mu => fn mv => fn same =>
           sumCases (at mu same)
             (fn i => sumCases (at mv (#tag i))
               (fn j => let val e = eqTrans (eqSym (at (valueL u i) (#tag j))) (eqTrans (at same (#tag j)) (valueL v j))
                        in sameWhole i j (cancelF (at (#first i) e) (#first j) e) end)
               (fn j => let val e = eqTrans (eqSym (at (valueL u i) (#tag j))) (eqTrans (at same (#tag j)) (valueR v j))
                        in botE (clash (at (#first i) e) (#first j) e) (Eq u v) end))
             (fn i => sumCases (at mv (#tag i))
               (fn j => let val e = eqTrans (eqSym (at (valueR u i) (#tag j))) (eqTrans (at same (#tag j)) (valueL v j))
                        in botE (clash (#first j) (at (#first i) e) (eqSym e)) (Eq u v) end)
               (fn j => let val e = eqTrans (eqSym (at (valueR u i) (#tag j))) (eqTrans (at same (#tag j)) (valueR v j))
                        in sameWhole i j (cancelG (at (#first i) e) (#first j) e) end)))
    end
  (* (a,set0) = (b,set1)  ==>  Bot *)
  fun tagClash same = negE (at tagsDiffer same) (#2 (pairSplit same))
end
end;
(* used by mktd1/library/entries.ML *)
val def_class_sum_cert = ClassSum.def_class_sum_cert;

(* ---- The laws of addition ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit CardinalMaps ClassProduct ClassSum
in
  val thm_class_sum_monotone = law "thm_class_sum_monotone" [vA,vB,vC,vD] (fn [A,B,C,D] =>
    suppose [] (le A C) (fn ac => suppose (gl_of ac) (le B D) (fn bd =>
      withClassInjection A C (at ac bd) (fn g1 => fn f => fn fIn => fn fCancel =>
        withClassInjection B D (lift g1 bd) (fn g2 => fn h => fn hIn => fn hCancel =>
          sumInjection g2 A B (csum (C,D)) (fn x => pr (f x,tag0)) (fn y => pr (h y,tag1))
            (fn m => inl D (fIn m)) (fn m => inr C (hIn m))
            (fn mu => fn mv => fn same => fCancel mu mv (#1 (pairSplit same)))
            (fn mu => fn mv => fn same => hCancel mu mv (#1 (pairSplit same)))
            (fn _ => fn _ => tagClash)))))
    | _ => err "sum monotone")

  val thm_class_sum_cardinality_cong = law "thm_class_sum_cardinality_cong" [vA,vB,vC,vD] (fn [A,B,C,D] =>
    suppose [] (Eq (CCard A) (CCard C)) (fn e1 => suppose (gl_of e1) (Eq (CCard B) (CCard D)) (fn e2 =>
      let
        val (ac,ca) = sizeParts (at e1 e2) and (bd,db) = sizeParts e2
        fun mono (a,b,c,d) x y = use (use (allE thm_class_sum_monotone [a,b,c,d]) x) y
      in sameSize (mono (A,B,C,D) ac bd) (mono (C,D,A,B) ca db) end))
    | _ => err "sum congruence")

  val lem_class_sum_swap = law2 "lem_class_sum_swap" (vA,vB) (fn A => fn B =>
    sumInjection [] A B (csum (B,A)) (fn x => pr (x,tag1)) (fn y => pr (y,tag0))
      (fn m => inr B m) (fn m => inl A m)
      (fn _ => fn _ => fn same => #1 (pairSplit same)) (fn _ => fn _ => fn same => #1 (pairSplit same))
      (fn _ => fn _ => fn same => tagClash (eqSym same)))
  val thm_class_sum_commutative = law2 "thm_class_sum_commutative" (vA,vB) (fn A => fn B =>
    sameSize (allE lem_class_sum_swap [A,B]) (allE lem_class_sum_swap [B,A]))

  val thm_class_injects_into_sum = law2 "thm_class_injects_into_sum" (vA,vB) (fn A => fn B =>
    injection [] A (csum (A,B)) (fn x => pr (x,tag0)) (fn _ => fn m => inl B m)
      (fn _ => fn _ => fn _ => fn _ => fn same => #1 (pairSplit same)))

  (* A union is not larger than the disjoint sum. *)
  val thm_union_injects_into_sum = law2 "thm_union_injects_into_sum" (vA,vB) (fn A => fn B =>
    let
      val U = bu (A,B) and S = csum (A,B)
      fun term x = iff_ (In x A) (pr (x,tag0)) (pr (x,tag1))
      (* m : x in U; k gets a member of S and the equation term x = that member *)
      fun byPlace m k =
        let
          val x = #1 (dest_in (concl m))
          val either = andE2 (fwd (elem def_binunion_cert [A,B] x) m)
          val (l,r) = dest_or (concl either)
          val gl = gl_of m
          val gy = In x A :: gl and gn = Neg (In x A) :: gl
          val yes = hyp gy (In x A) and no = hyp gn (Neg (In x A))
          val inB = orE (lift gn either) (botE (negE (lift (l :: gn) no) (hyp (l :: gn) l)) r) (hyp (r :: gn) r)
        in cases gl (In x A) (k (inl B yes,ifYes yes (pr (x,tag0)) (pr (x,tag1)),tag0))
                             (k (inr A inB,ifNo (In x A) no (pr (x,tag0)) (pr (x,tag1)),tag1)) end
    in injection [] U S term
         (fn x => fn m => byPlace m (fn (s,e,_) => rw (eqSym (at e s)) (In (term x) S) s))
         (fn u => fn v => fn mu => fn mv => fn same =>
           byPlace mu (fn (_,e1,_) => byPlace (at mv e1) (fn (_,e2,_) =>
             #1 (pairSplit (eqTrans (eqSym (at e1 e2)) (eqTrans (at same e2) e2))))))
    end)

  (* Disjoint subclasses U, W of C of at least the sizes of A and B leave room for A + B. *)
  val lem_class_sum_into_disjoint_parts = law "lem_class_sum_into_disjoint_parts" [vA,vB,vU,vW,vC] (fn [A,B,U,W,C] =>
    let
      val x = EVar vx
      val disjoint = Fa vx (Neg (And (In x U) (In x W)))
    in suppose [] (le A U) (fn au => suppose (gl_of au) (le B W) (fn bw =>
         suppose (gl_of bw) (Sub U C) (fn uc => suppose (gl_of uc) (Sub W C) (fn wc =>
           suppose (gl_of wc) disjoint (fn dis =>
             withClassInjection A U (at au dis) (fn g1 => fn f => fn fIn => fn fCancel =>
               withClassInjection B W (lift g1 bw) (fn g2 => fn h => fn hIn => fn hCancel =>
                 sumInjection g2 A B C f h (fn m => into uc (fIn m)) (fn m => into wc (hIn m)) fCancel hCancel
                   (fn ma => fn mb => fn same =>
                     let val inW = rw (eqSym same) (In (f (#1 (dest_in (concl ma)))) W) (hIn mb)
                         val inU = fIn ma
                     in negE (allE (at dis same) [#1 (dest_in (concl inU))]) (andI inU inW) end))))))))
    end
    | _ => err "disjoint parts")

  (* A + 0 has the size of A. *)
  val thm_class_sum_empty = law1 "thm_class_sum_empty" vA (fn A =>
    let
      fun none m = negE (at (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [#1 (dest_in (concl m))]) m) m
      val down = sumInjection [] A emp A (fn x => x) (fn x => x) (fn m => m)
        (fn m => botE (none m) (In (#1 (dest_in (concl m))) A)) (fn _ => fn _ => fn same => same)
        (fn _ => fn _ => fn same => same) (fn _ => fn mb => fn same => none (at mb same))
    in sameSize down (allE thm_class_injects_into_sum [A,emp]) end)

  (* A x (B + C) and (A x B) + (A x C) *)
  val lem_class_product_sum_split = law3 "lem_class_product_sum_split" (vA,vB,vC) (fn A => fn B => fn C =>
    let
      val D = prod (A,csum (B,C)) and T = csum (prod (A,B),prod (A,C))
      fun term z = pr (pr (CPr1 z,CPr1 (CPr2 z)),CPr2 (CPr2 z))
    in injection [] D T term
         (fn z => fn m =>
           let
             val p = projections m
             val a = CPr1 z and w = CPr2 z
             fun finish i member = (* member : ((a, pr1 w), tag) in T *)
               rw (eqSym (equalPairs (eqRefl (gl_of member) (pr (a,CPr1 w))) (#tag i))) (In (term z) T) member
           in sumCases (#second p)
                (fn i => finish i (inl (prod (A,C)) (pairIn (at (#first p) (#tag i)) (#first i))))
                (fn i => finish i (inr (prod (A,B)) (pairIn (at (#first p) (#tag i)) (#first i)))) end)
         (fn _ => fn _ => fn mu => fn mv => fn same =>
           let
             val (e12,e3) = pairSplit same
             val (e1,e2) = pairSplit e12
             val p = projections mu and q = projections mv
             fun full m = sumCases m (fn i => eqTrans (#whole i) (equalPairs (eqRefl (gl_of (#tag i)) (CPr1 (#1 (dest_in (concl m))))) (eqSym (#tag i))))
                                     (fn i => eqTrans (#whole i) (equalPairs (eqRefl (gl_of (#tag i)) (CPr1 (#1 (dest_in (concl m))))) (eqSym (#tag i))))
             val second = eqTrans (at (full (#second p)) e3) (eqTrans (equalPairs e2 e3) (eqSym (at (full (#second q)) e3)))
           in samePair mu mv e1 second end) end)

  val lem_class_product_sum_join = law3 "lem_class_product_sum_join" (vA,vB,vC) (fn A => fn B => fn C =>
    let
      val D = prod (A,csum (B,C))
      fun f t x = pr (CPr1 x,pr (CPr2 x,t))
      fun cancel mu mv same =
        let val (e1,rest) = pairSplit same
        in samePair mu mv e1 (#1 (pairSplit rest)) end
    in sumInjection [] (prod (A,B)) (prod (A,C)) D (f tag0) (f tag1)
         (fn m => let val p = projections m in pairIn (#first p) (inl C (#second p)) end)
         (fn m => let val p = projections m in pairIn (#first p) (inr B (#second p)) end)
         cancel cancel (fn _ => fn _ => fn same => tagClash (#2 (pairSplit same))) end)

  val thm_class_product_distributive = law3 "thm_class_product_distributive" (vA,vB,vC) (fn A => fn B => fn C =>
    sameSize (allE lem_class_product_sum_split [A,B,C]) (allE lem_class_product_sum_join [A,B,C]))
end;

(* ---- Associativity; sums of sets ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit CardinalMaps ClassProduct ClassSum
  val thm_product_with_singleton_tag = lawUnder "thm_product_with_singleton_tag" [vA,va,vx]
    (fn [K,t,x] => [In x (prod (K,sng t))] | _ => err "tag")
    (fn [K,t,x] => (fn [m] => andE2 (fwd (elem def_singleton_cert [t] (CPr2 x)) (#second (projections m)))
      | _ => err "tag") | _ => err "tag")
  (* m : x in K x {t}  ==>  pr2 x = t *)
  fun tagOf t m =
    let val (x,P) = dest_in (concl m) in citeLaw thm_product_with_singleton_tag [#1 (prodParts P),t,x] [m] end
  fun atTag setT K t = (* K <~ K x {t} *)
    #2 (sizeParts (use (allE (Mktd1Reader.theorem "thm_class_product_singleton") [K,t]) setT))
  fun apart e0 e1 = (* t = set0, t = set1 ==> Bot *)
    negE (at tagsDiffer e1) (eqTrans (eqSym (at e0 e1)) e1)
  fun inUnion A B x = elem def_binunion_cert [A,B] x
in
  val lem_class_sum_associate = law3 "lem_class_sum_associate" (vA,vB,vC) (fn A => fn B => fn C =>
    let
      val T = csum (A,csum (B,C))
      val one = sng tag1 and zero = sng tag0
      val PA = prod (A,zero) and B0 = prod (B,zero) and C1 = prod (C,one)
      val PB = prod (B0,one) and W = prod (C1,one)
      val U = bu (PA,PB)
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      fun disjoint L R refute = generalize vx (fn x =>
        let val h = And (In x L) (In x R)
            val m = hyp [h] h
        in negI (refute (andE1 m) (andE2 m)) end)
      val dis1 = disjoint PA PB (fn m => fn n => apart (tagOf tag0 m) (tagOf tag1 n))
      val bLe = leTrans (atTag tag0Set B tag0) (atTag tag1Set B0 tag1)
      fun sub L R k = let val h = In x L in subI L R xv (k (hyp [h] h)) end
      fun inU side m = bwd (inUnion PA PB x) (andI (in_set m) (side m))
      fun parts lem le1 le2 s1 s2 dis = use (use (use (use (use lem le1) le2) s1) s2) dis
      val abU = parts (allE lem_class_sum_into_disjoint_parts [A,B,PA,PB,U]) (atTag tag0Set A tag0) bLe
        (sub PA U (inU (orI1 (In x PB)))) (sub PB U (inU (orI2 (In x PA)))) dis1
      val S = csum (B,C)
      fun intoT side m = bwd (allE lem_class_sum_members [A,S,x]) (side m)
      (* m : x in K' x {1} with K' c= B + C  ==>  x in (B + C) x {1} *)
      fun deeper side m =
        let val p = projections m
            val member = bwd (allE lem_class_sum_members [B,C,CPr1 x]) (side (#first p))
            val q = pairIn member (#second p)
        in rw (eqSym (#whole p)) (In x (prod (S,one))) q end
      fun fromPB m = intoT (orI2 (In x PA)) (deeper (orI1 (In (CPr1 x) C1)) m)
      fun fromW m = intoT (orI2 (In x PA)) (deeper (orI2 (In (CPr1 x) B0)) m)
      fun casesU m k1 k2 =
        let val either = andE2 (fwd (inUnion PA PB (#1 (dest_in (concl m)))) m)
            val (l,r) = dest_or (concl either)
            val g = gl_of either
        in orE either (k1 (hyp (l :: g) l)) (k2 (hyp (r :: g) r)) end
      val uT = sub U T (fn m => casesU m (intoT (orI1 (In x (prod (S,one))))) fromPB)
      val wT = sub W T fromW
      val dis2 = disjoint U W (fn m => fn n => casesU m
        (fn m0 => apart (tagOf tag0 m0) (at (tagOf tag1 n) m0))
        (fn m1 => apart (tagOf tag0 (#first (projections m1))) (at (tagOf tag1 (#first (projections n))) m1)))
      val cW = leTrans (atTag tag1Set C tag1) (atTag tag1Set C1 tag1)
    in parts (allE lem_class_sum_into_disjoint_parts [csum (A,B),C,U,W,T]) abU cW uT wT dis2 end)

  val thm_class_sum_associative = law3 "thm_class_sum_associative" (vA,vB,vC) (fn A => fn B => fn C =>
    let
      fun swap x y = allE lem_class_sum_swap [x,y]
      fun assoc x y z = allE lem_class_sum_associate [x,y,z]
      val back = leTrans (swap A (csum (B,C))) (leTrans (assoc B C A) (leTrans (swap B (csum (C,A)))
                   (leTrans (assoc C A B) (swap C (csum (A,B))))))
    in sameSize (assoc A B C) back end)

  (* The sum of two sets is a set. *)
  val thm_class_sum_set = law2 "thm_class_sum_set" (vA,vB) (fn A => fn B =>
    suppose [] (Set A) (fn setA => suppose (gl_of setA) (Set B) (fn setB =>
      let
        val g = gl_of setB
        val L = prod (A,sng tag0) and R = prod (B,sng tag1)
        fun small s K t setT = use (use (allE (Mktd1Reader.theorem "thm_class_product_set") [K,sng t]) (lift g s)) (lift g (singletonSet setT))
        val setPair = use (allE Thm.PairSetAx_closed [L,R]) (andI (small setA A tag0 tag0Set) (small setB B tag1 tag1Set))
        val F = up (L,R)
        val setU = use (allE thm_union_set_from_tarski [F]) setPair
        val zv = DefGen.fresh_var ()
        val z = EVar zv
        val S = csum (A,B)
        val gz = In z S :: g
        val m = hyp gz (In z S)
        val either = fwd (allE lem_class_sum_members [A,B,z]) m
        val rule = elem def_unary_union_cert [F] z
        val (l,r) = dest_or (concl either)
        fun inF setK K pick = bwd (elem def_upair_cert [L,R] K) (andI setK (pick (eqRefl (gl_of setK) K)))
        fun finish K h setK pick =
          let val gk = h :: gz
              val mk = hyp gk h
          in bwd rule (andI (in_set mk) (exI (#2 (dest_and (rhsOf rule))) K (andI (lift gk (inF setK K pick)) mk))) end
        val sub = subI S (EInject (CHUnion F)) zv (orE either
          (finish L l (small setA A tag0 tag0Set) (orI1 (Eq L R)))
          (finish R r (small setB B tag1 tag1Set) (orI2 (Eq R L))))
      in subsetSet sub setU end)))
end;
