(**
  program/mktd1/library/numerals.ML

  set0 = emptyset, set1 = Succ(set0), set2 = Succ(set1) (mktd1/kernel/06_definitions.ML) and
  their singleton and unordered-pair forms:
    thm_set1_singleton   set1 = {set0}
    thm_set2_pair        set2 = {set0, set1}
  [WHY] Operator 2026-12-10: the tags of mark and of the Dunaev pair are set0, set1, set2. The
  proofs about pairs work with the spelled-out tags; registering these equations as proof forms
  (EqSubst.register_proof_form) lets DefGen.unfold give them, so those proofs are unchanged.
  Loaded after mktd1/library/eq_subst.ML, before mktd1/library/universe_definitions.ML.
**)

local
  open GlobVar ThmWithPrf SeqKitBase
  val emp = EInject CHEmptySet
  fun sng t = EInject (CHSingleton t)
  fun up (a, b) = EInject (CHUPair (a, b))
  fun bu (a, b) = EInject (CHBinUnion (a, b))
  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "numerals: dest_iff"
  fun dest_and f = case f of EInject (HP (TpAnd (a, b))) => (a, b) | _ => err "numerals: dest_and"
  val eq_trans_l = EqSubst.freshen thm_eq_trans
  fun eqTrans th1 th2 =
    let val (a, b) = dest_eq (concl th1) val (_, c) = dest_eq (concl th2)
    in use (allE eq_trans_l [a, b, c]) (andI th1 th2) end
  val z = DefGen.fresh_var ()
  val ez = EVar z
  (* |- z in F(args) <-> ((z set) /\ phi) *)
  fun mem cert args = elem cert args ez
  fun phi_of cert args = #2 (dest_and (#2 (dest_iff (concl (mem cert args)))))
  (* gl |- z in F(args)  ==>  gl |- z set,  gl |- phi *)
  fun out cert args th = let val m = fwd (mem cert args) th in (andE1 m, andE2 m) end
  fun into cert args thSet thPhi = bwd (mem cert args) (andI thSet thPhi)

  (* emptyset u {emptyset} = {emptyset} *)
  val union_l = (def_binunion_cert, [emp, sng emp])
  val sng_l = (def_singleton_cert, [emp])
  val th_lemma1 =
    let
      val L = bu (emp, sng emp) and R = sng emp
      val gl = [In ez L]
      val (_, th_or) = out def_binunion_cert [emp, sng emp] (hyp gl (In ez L))
      val (a, b) = dest_or (concl th_or)
      val from_empty =
        botE (#2 (out def_empty_set_cert [] (hyp (a :: gl) a))) (In ez R)
      val from_sng = hyp (b :: gl) b
      val sub_LR = subI L R z (orE th_or from_empty from_sng)
      val gr = [In ez R]
      val thR = hyp gr (In ez R)
      val (thSet, _) = out def_singleton_cert [emp] thR
      val sub_RL = subI R L z (into def_binunion_cert [emp, sng emp] thSet
                                 (orI2 (In ez emp) thR))
    in
      eqI sub_LR sub_RL
    end

  (* {emptyset} u {{emptyset}} = {emptyset, {emptyset}} *)
  val th_lemma2 =
    let
      val one = sng emp
      val L = bu (one, sng one) and R = up (emp, one)
      val gl = [In ez L]
      val (thSet, th_or) = out def_binunion_cert [one, sng one] (hyp gl (In ez L))
      val (a, b) = dest_or (concl th_or)
      val (pa, pb) = dest_or (phi_of def_upair_cert [emp, one])
      fun case_a () =
        let val g = a :: gl
        in into def_upair_cert [emp, one] (lift g thSet)
             (orI1 pb (#2 (out def_singleton_cert [emp] (hyp g a)))) end
      fun case_b () =
        let val g = b :: gl
        in into def_upair_cert [emp, one] (lift g thSet)
             (orI2 pa (#2 (out def_singleton_cert [one] (hyp g b)))) end
      val sub_LR = subI L R z (orE th_or (case_a ()) (case_b ()))
      val gr = [In ez R]
      val (thSetR, th_orR) = out def_upair_cert [emp, one] (hyp gr (In ez R))
      fun case_0 () =
        let val g = pa :: gr
        in into def_binunion_cert [one, sng one] (lift g thSetR)
             (orI1 (In ez (sng one)) (into def_singleton_cert [emp] (lift g thSetR) (hyp g pa))) end
      fun case_1 () =
        let val g = pb :: gr
        in into def_binunion_cert [one, sng one] (lift g thSetR)
             (orI2 (In ez one) (into def_singleton_cert [one] (lift g thSetR) (hyp g pb))) end
      val sub_RL = subI R L z (orE th_orR (case_0 ()) (case_1 ()))
    in
      eqI sub_LR sub_RL
    end

  val set0 = set_numeral 0 and set1 = set_numeral 1 and set2 = set_numeral 2
  val th_set0 = unf def_set0_cert []
  (* setK = Succ(set(K-1)) = set(K-1) u {set(K-1)} = (spelled out) u {(spelled out)} *)
  fun step cert prev th_prev lemma =
    let
      val th_def = unf cert []
      val th_succ = unf def_successor_cert [prev]
      val (_, u) = dest_eq (concl th_succ)
      val (_, spelled) = dest_eq (concl th_prev)
      val th_subst = EqSubst.eq_subst_tm [th_prev] u (bu (spelled, sng spelled))
    in
      eqTrans th_def (eqTrans th_succ (eqTrans th_subst lemma))
    end
  val oneExpanded = step def_set1_cert set0 th_set0 th_lemma1
  val twoExpanded = step def_set2_cert set1 oneExpanded th_lemma2
in
  val thm_set1_singleton = DefGen.verify "thm_set1_singleton"
    (eqTrans oneExpanded (EqSubst.eq_subst_tm [th_set0] (sng emp) (sng set0)))
  val thm_set2_pair = DefGen.verify "thm_set2_pair"
    (eqTrans twoExpanded (EqSubst.eq_subst_tm [th_set0, oneExpanded]
      (up (emp, sng emp)) (up (set0, set1))))

  val _ = EqSubst.register_abbreviation def_set0_cert
  val _ = EqSubst.register_abbreviation def_tagged_element_cert
  val _ = EqSubst.register_abbreviation def_mark_cert
  val _ = List.app EqSubst.register_proof_form [oneExpanded, twoExpanded]
  val _ = EqSubst.expand_on_unfold def_dunaev_opair_cert

  (* {emptyset} ~> set1,  {emptyset, {emptyset}} ~> set2   (for EqSubst.fold_terms) *)
  fun numeral_tags (t: Class.Expression) : Class.Expression option =
    if t = sng emp then SOME set1
    else if t = up (emp, sng emp) then SOME set2
    else NONE
end;
