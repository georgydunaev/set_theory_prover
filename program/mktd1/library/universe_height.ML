(**
  program/mktd1/library/universe_height.ML: the height U n On of a universe U is an inaccessible cardinal.

  thm_class_universe_cardinality:    U class-universe  -->  |U| = U n On
  thm_class_universe_strong_limit:   U class-universe  -->  forall x in U.  |P(x)| in |U|
  thm_class_universe_regular:        U class-universe  -->  forall B c= |U|.  B < |U| --> U(B) in |U|

  thm_inaccessible_above_ordinal:    a in On  -->  Ex u. (u universe) /\ a in |u|

  The second says that |U| is a strong limit, the third that it is regular (a subclass smaller than
  |U| is bounded in it).  U may be proper: then |U| = On.

  (1) k = U n On is an ordinal and U <~ k c= U, so |U| = |k|.  If |k| were a member of k, then k
      would inject into a member of U, so k would be a member of U and hence of itself.
  (2) P(x) is a member of U and U is tight, so P(x) < U.
  (3) B < U, so B is a member of U, and so is U(B), which is an ordinal.
**)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit
  fun inter a b = EInject (CHBinInter (a,b))
  fun union a = EInject (CHUnion a)
  fun universe U = EInject (HPClassUniverse U)
  fun closedOf U un = andE2 (fwd (freshAll thm_class_universe_iff_grothendieck [U]) un)
  fun dest_iff f = case f of EInject (HP (TpIff p)) => p | _ => err "equivalence"
  fun inHeight U x xU xOn = bwd (elem def_bininter_cert [U,on] x) (andI (in_set xU) (andI xU xOn))
  fun heightParts U m = andE2 (fwd (elem def_bininter_cert [U,on] (#1 (dest_in (concl m)))) m)
  (* sub : B c= U  ==>  (B < U <-> B in U) *)
  fun tightRule U un sub =
    use (allE (at (fwd (unf def_tight_class_cert [U]) (universe_elim_tight U un)) sub) [#1 (dest_sub (concl sub))]) sub
in
  val thm_class_universe_cardinality = law1 "thm_class_universe_cardinality" vU (fn U =>
    suppose [] (universe U) (fn un =>
      let
        val g = gl_of un
        val c = closedOf U un
        val k = inter U on
        val card = CCard k
        val zv = DefGen.fresh_var ()
        val kSub = subI k U zv (andE1 (heightParts U (hyp (In (EVar zv) k :: g) (In (EVar zv) k))))
        val sameSize = bwd (freshAll thm_cardinality_eq_iff [U,k])
          (andI (use (freshAll lem_closed_class_injects_into_its_ordinals [U]) c) (leSub kSub))
        val ordinal = use (freshAll thm_step0_transitive_inter_on_is_ordinal [U]) (andE1 c)
        val goal = Eq card k
        val isSet = suppose g (In k on) (fn kOn =>
          let
            val cardOn = use (freshAll thm_set_cardinality_in_on [k]) (in_set kOn)
            val cardSub = use (freshAll lem_ordinal_cardinality_sub [k]) kOn
            fun selfMember m = botE (absurdSelf m) goal
          in byCases (trichotomy cardOn kOn)
               (fn m =>
                 let
                   val back = andE2 (fwd (freshAll thm_cardinality_eq_iff [card,k]) (freshAll thm_cardinality_idempotent [k]))
                   val kIn = use (use (use (use (freshAll lem_closed_class_contains_small_subclasses [U,card,k])
                     (at c m)) (andE1 (heightParts U m))) (at kSub m)) (at back m)
                 in selfMember (inHeight U k kIn (at kOn m)) end)
               (fn e => e)
               (fn m => selfMember (into cardSub m)) end)
        val isOn = suppose g (Eq k on) (fn e =>
          let
            val cardOn = fwd (freshAll thm_proper_class_iff_cardinality_ordinals [on]) thm_burali_forti_on_proper
            val back = eqSym e
          in rw back (Eq (CCard k) k) (rw back (Eq (CCard k) on) (at cardOn e)) end)
        val either = use (freshAll lem_ordinal_class_cases [k]) ordinal
        val (a,b) = dest_or (concl either)
        val own = orE either (use isSet (hyp (a :: g) a)) (use isOn (hyp (b :: g) b))
      in eqTrans sameSize own end))

  val thm_class_universe_strong_limit = law1 "thm_class_universe_strong_limit" vU (fn U =>
    suppose [] (universe U) (fn un => generalize vx (fn x => suppose (gl_of un) (In x U) (fn m =>
      let
        val un = at un m
        val pIn = use (allE (fwd (unf def_powerful_class_cert [U]) (universe_elim_powerful U un)) [x]) m
        val pSub = use (allE (fwd (unf def_transitive_class_cert [U]) (universe_elim_transitive U un)) [Power x]) pIn
      in fwd (freshAll thm_class_less_iff_cardinality_member [Power x,U]) (bwd (tightRule U un pSub) pIn) end))))

  val thm_class_universe_regular = law1 "thm_class_universe_regular" vU (fn U =>
    suppose [] (universe U) (fn un =>
      let val card = CCard U and k = inter U on
      in generalize vB (fn B => suppose (gl_of un) (Sub B card) (fn sub => suppose (gl_of sub) (lt B card) (fn less =>
        let
          val g = gl_of less
          val un = lift g un
          val height = use (freshAll thm_class_universe_cardinality [U]) un
          val zv = DefGen.fresh_var ()
          val gz = In (EVar zv) B :: g
          val parts = heightParts U (rw (lift gz height) (In (EVar zv) k) (into sub (hyp gz (In (EVar zv) B))))
          val inU = subI B U zv (andE1 parts) and inOn = subI B on zv (andE2 parts)
          (* |U| <~ U, so U <~ B would give |U| <~ B *)
          val lessU = bwd (unf def_card_less_cert [B,U]) (negI (
            let val gh = le U B :: g
            in negE (lift gh (fwd (unf def_card_less_cert [B,card]) less))
                 (leTrans (lift gh (freshAll thm_cardinality_injects [U])) (hyp gh (le U B))) end))
          val bIn = fwd (tightRule U un inU) lessU
          val closedUnion = freshAll (Mktd1Reader.theorem "thm_universe_union_closed_from_indexed_union") [U]
          val unionIn = use (allE (use closedUnion (let val c = closedOf U un in andI (andE1 c) (andE2 (andE2 (andE2 c))) end)) [B]) bIn
          val unionOn = use (freshAll lem_union_of_ordinal_set_in_on [B]) (andI (in_set bIn) inOn)
        in rw (eqSym height) (In (union B) card) (inHeight U (union B) unionIn unionOn) end))) end))

  (* Tarski's axiom puts an ordinal a into a set u that is a universe; then a is in u n On = |u|. *)
  val thm_inaccessible_above_ordinal = law1 "thm_inaccessible_above_ordinal" va (fn a =>
    suppose [] (In a on) (fn aOn =>
      let
        val tarski = use (freshAll (Thm.TarskiAx ()) [a]) (in_set aOn)
        fun universeSet u = #1 (dest_iff (concl (unf def_universe_cert [u])))
        val goal = Ex vU (And (universeSet (EVar vU)) (In a (CCard (EVar vU))))
      in choose tarski (fn u => fn m =>
        let
          val un = andE1 (fwd (unf def_universe_cert [u]) (andE1 m))
          val height = use (freshAll thm_class_universe_cardinality [u]) un
          val member = rw (eqSym height) (In a (CCard u)) (inHeight u a (andE2 m) (at aOn m))
        in exI goal u (andI (andE1 m) member) end) end))
end;
