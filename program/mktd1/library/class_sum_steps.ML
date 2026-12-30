(* Steps with members of a class sum (mktd1/theories/cardinal_sums.mktd1) for the SML files. *)
use "mktd1/library/class_product_steps.ML";
use "mktd1/theories/cardinal_sums.mktd1";
use "mktd1/library/size_steps.ML";
structure ClassSum = struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit CardinalMaps ClassProduct
in
  val tag0 = set_numeral 0
  val tag1 = set_numeral 1
  fun bu (a,b) = EInject (CHBinUnion (a,b))
  fun csum (A,B) = EInject (HC (CpSymbol ("ClassSum", false, [lo A, lo B])))
  fun sumParts c = case c of
      EInject (HC (CpSymbol ("ClassSum",_,[EInject (HLO (VClass A)),EInject (HLO (VClass B))]))) => (A,B)
    | _ => err "not a class sum"

  fun inl B m =    (* m : a in A ==> (a,set0) in A + B *)
    let val (a,A) = dest_in (concl m) in citeLaw (Mktd1Reader.theorem "thm_class_sum_left_member") [A,B,a] [m] end
  fun inr A m =    (* m : b in B ==> (b,set1) in A + B *)
    let val (b,B) = dest_in (concl m) in citeLaw (Mktd1Reader.theorem "thm_class_sum_right_member") [A,B,b] [m] end

  (* m : z in A + B;  left gets  pr1 z in A, pr2 z = set0;  right gets  pr1 z in B, pr2 z = set1;
     both get z = (pr1 z, pr2 z) *)
  fun sumCases m left right =
    let
      val (z,S) = dest_in (concl m)
      val (A,B) = sumParts S
      val either = fwd (allE (Mktd1Reader.theorem "lem_class_sum_members") [A,B,z]) m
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
        in negI (negE (lift gh (Mktd1Reader.theorem "lem_sum_tags_differ")) (eqTrans (eqSym (hyp gh h)) (lift gh e))) end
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
  fun tagClash same = negE (at (Mktd1Reader.theorem "lem_sum_tags_differ") same) (#2 (pairSplit same))
end
end;
