(* Injective class maps compose. In particular any class that injects into a
   set satisfies the same upper ordinal-injection bounds as that set. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun le a b = EInject (HPLessEq (a,b))
  fun app f x = EInject (CHValOf (f,x))
  fun withMap source target comparison derive =
    let
      val existence = fwd (unf def_card_lesseq_cert [source,target]) comparison
      val fv = DefGen.fresh_var ()
      val f = EVar fv
    in exE_as fv existence (fn h =>
         let
           val g = h :: gl_of comparison
           val witness = hyp g h
           val mapping = fwd (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_class_map_by_image")) [f,source,target]) (andE1 witness)
           val domain = eq_sub2 (andE2 (andE1 mapping))
           val setValue = fwd (unf def_set_valued_cert [f])
             (andE2 (fwd (unf def_class_function_cert [f]) (andE1 (andE1 mapping))))
           val single = injective_values f (andE2 witness)
           fun inDomain m = subE (lift (gl_of m) domain) m
           fun valueIn m =
             let
               val u = #1 (dest_in (concl m))
               val result = app f u
               val ims = elem def_relational_image_cert [f,source] result
               val ex = case concl ims of EInject (HP (TpIff (_,EInject (HP (TpConj [_,e]))))) => e
                                        | _ => err "image membership"
               val valueSet = use (allE setValue [u]) (inDomain m)
               val member = bwd ims (andI valueSet (exI ex u (andI m (eqRefl (gl_of m) result))))
             in subE (lift (gl_of m) (andE2 mapping)) member end
           fun cancel u v same =
             use (allE single [#1 (dest_in (concl u)),#1 (dest_in (concl v))])
                 (andI (andI (inDomain u) (inDomain v)) same)
         in derive g (app f) valueIn cancel end)
    end
  val x = EVar vX and d = EVar vD and a = EVar va
  val g = [le d a,le x d]
  val composition = withMap x d (hyp g (le x d)) (fn gf => fn f => fn fIn => fn fCancel =>
    withMap d a (hyp gf (le d a)) (fn gh => fn h => fn hIn => fn hCancel =>
      classInjectionGraph gh x a (h o f) (hIn o fIn)
        (fn u => fn v => fn same => fCancel u v (hCancel (fIn u) (fIn v) same))))
in
  val withClassInjection = withMap
  val thm_subclass_implies_card_less_eq = let
    val inclusion = Sub x d
    val base = [inclusion]
    fun bounded m = subE (hyp (gl_of m) inclusion) m
    val idMap = classInjectionGraph base x d (fn u => u) bounded (fn _ => fn _ => fn same => same)
  in DefGen.verify "thm_subclass_implies_card_less_eq" (allI vX (allI vD (impI idMap))) end

  val thm_card_less_eq_transitive = DefGen.verify "thm_card_less_eq_transitive"
    (allI vX (allI vD (allI va (impI (impI composition)))))
  val lem_injection_implies_cardinality_inclusion = let
    val transfer = allE (EqSubst.freshen (Mktd1Reader.theorem "lem_cardinality_inclusion_from_ordinal_bounds")) [x,d]
    val (v,p) = dest_fora (#1 (dest_impl (concl transfer)))
    val (ord,rest) = dest_impl p
    val small = #1 (dest_impl rest)
    val context = [small,ord,le x d]
    val composed = use (use (allE (EqSubst.freshen thm_card_less_eq_transitive) [x,d,EVar v])
                            (hyp context (le x d))) (hyp context small)
    val inclusion = use transfer (allI v (impI (impI composed)))
  in DefGen.verify "lem_injection_implies_cardinality_inclusion" (allI vX (allI vD (impI inclusion))) end

  val lem_strict_cardinal_comparison_implies_class_comparison = let
    val small = EInject (HPLess (CCard x,CCard d))
    val g = [le d x,small]
    val inclusion = use (allE (EqSubst.freshen lem_injection_implies_cardinality_inclusion) [d,x]) (hyp g (le d x))
    val injection = use (allE (EqSubst.freshen thm_subclass_implies_card_less_eq) [CCard d,CCard x]) inclusion
    val forbidden = fwd (unf def_card_less_cert [CCard x,CCard d]) (hyp g small)
    val result = bwd (unf def_card_less_cert [x,d]) (negI (negE forbidden injection))
  in DefGen.verify "lem_strict_cardinal_comparison_implies_class_comparison"
       (allI vX (allI vD (impI result))) end

  (* One direction of the non-strict cardinal order axiom:
     (A <~ B) -> (|A| <~ |B|).  Reuses lem_injection_implies_cardinality_inclusion
     (class comparison implies cardinal inclusion) and
     thm_subclass_implies_card_less_eq (inclusion implies comparison), exactly as the
     strict lemma above, so no proof is repeated.  The converses need global choice
     (card_order_choice.ML, thm_card_less_order). *)
  val lem_card_le_implies_cardinal_le = let
    val g = [le x d]
    val inclusion = use (allE (EqSubst.freshen lem_injection_implies_cardinality_inclusion) [x,d]) (hyp g (le x d))
    val injection = use (allE (EqSubst.freshen thm_subclass_implies_card_less_eq) [CCard x,CCard d]) inclusion
  in DefGen.verify "lem_card_le_implies_cardinal_le"
       (allI vX (allI vD (impI injection))) end

  val thm_set_from_injection_into_set = let
    val transfer = use (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_set_by_ordinal_injection_bounds")) [x,d])
                       (hyp [Set d,le x d] (Set d))
    val (v,p) = dest_fora (#1 (dest_impl (concl transfer)))
    val (ord,rest) = dest_impl p
    val small = #1 (dest_impl rest)
    val context = [small,ord,Set d,le x d]
    val composed = use (use (allE (EqSubst.freshen thm_card_less_eq_transitive) [x,d,EVar v])
                            (hyp context (le x d))) (hyp context small)
    val setX = use transfer (allI v (impI (impI composed)))
  in DefGen.verify "thm_set_from_injection_into_set" (allI vX (allI vD (impI (impI setX)))) end
end;

(* In def_cardinality a proper class has no ordinal injection target, so
   the intersection over the eligible ordinals contains every ordinal. *)
local
  open GlobVar ThmWithPrf SeqKit
  val x = EVar vX and z = EVar vz
  val proper = EInject (HPProper x)
  val properDef = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [x]
  val card = CCard x
  val cardDef = unf def_cardinality_cert [x]
  val (_,rhs) = dest_eq (concl cardDef)
  val inter = case rhs of EInject e => #2 (valOf (destCHBinInter e)) | _ => err "cardinality"
  val eligible = case inter of EInject e => valOf (destCHInter e) | _ => err "ordinal bounds"
  val bin = allE (EqSubst.freshen thm_in_bininter_iff) [on,inter,z]
  val av = DefGen.fresh_var ()
  val targetExists = Ex av (In (EVar av) eligible)
  val noTarget = Neg targetExists
  val whole = [In z card]
  val decomposed = rw (lift whole cardDef) (In z rhs) (hyp whole (In z card))
  val intoOn = subI card on vz (andE1 (fwd bin decomposed))
  val intoInter = subI card inter vz (andE2 (fwd bin decomposed))

  val gl = [In z on,noTarget]
  val intersection = elem def_unary_intersection_cert [eligible] z
  val binder = case concl intersection of
      EInject (HP (TpIff (_,EInject (HP (TpConj [_,quantified]))))) => #1 (dest_fora quantified)
    | _ => err "intersection membership"
  val y = EVar binder
  val gy = In y eligible :: gl
  val impossible = negE (hyp gy noTarget) (exI targetExists y (hyp gy (In y eligible)))
  val zInOn = hyp gl (In z on)
  val belongs = bwd intersection (andI (in_set zInOn) (allI binder (impI (botE impossible (In z y)))))
  val inCard = rw (eqSym (lift gl cardDef)) (In z card) (bwd bin (andI zInOn belongs))
  val default = impI (eqI (lift [noTarget] intoOn) (subI on card vz inCard))

  val gp = [targetExists,proper]
  val impossibleTarget = exE_as binder (hyp gp targetExists) (fn h =>
    let val g = h :: gp
        val facts = fwd (kappa_iff eligible y) (hyp g h)
        val setX = use (use (allE (EqSubst.freshen thm_set_from_injection_into_set) [x,y])
                            (andE2 (andE2 facts))) (andE1 facts)
    in negE (fwd properDef (hyp g proper)) setX end)
  val equality = impI (use default (negI impossibleTarget))
  val same = Eq card on
  val ctx = [Set x,same]
  val xInV = use (allE (EqSubst.freshen thm_set_in_universal_class) [x]) (hyp ctx (Set x))
  val small = fwd (allE (SizeLimIff (DefGen.fresh_lvar ())) [x]) xInV
  val forbidden = fwd (unf def_card_less_cert [card,CCard eSets]) small
  val cardV = use (allE (allI vX equality) [eSets]) thm_v_is_proper_class
  val self = use (allE thm_subclass_implies_card_less_eq [on,on]) (subI on on vz (Ident Fau (In z on)))
  val ontoCard = rw (eqSym (hyp ctx same)) (EInject (HPLessEq (on,card))) (lift ctx self)
  val fromCardV = rw (eqSym (lift ctx cardV)) (EInject (HPLessEq (CCard eSets,card))) ontoCard
  val fromEquality = impI (bwd properDef (negI (negE forbidden fromCardV)))
in
  val thm_proper_class_iff_cardinality_ordinals =
    DefGen.verify "thm_proper_class_iff_cardinality_ordinals" (allI vX (DefGen.iff_intro equality fromEquality))

  val lem_set_injects_into_ordinal_cardinal = let
    val absent = [noTarget,Set x]
    val notSet = fwd properDef (use fromEquality (use default (hyp absent noTarget)))
    val absurd = negE notSet (hyp absent (Set x))
    val exists = cases [Set x] targetExists (hyp [targetExists,Set x] targetExists) (botE absurd targetExists)
    val zz = In z eligible
    val subset = subI eligible on vz (andE1 (andE2 (fwd (kappa_iff eligible z) (Ident Fau zz))))
    val atInter = allE (EqSubst.freshen lem_nonempty_ordinal_subclass_contains_intersection) [eligible]
    val (v,_) = dest_ex (#1 (dest_impl (#2 (dest_impl (concl atInter)))))
    val ex = Ex v (In (EVar v) eligible)
    val renamed = exE_as binder exists (fn h => exI ex y (hyp (h :: [Set x]) h))
    val interMember = use (use atInter subset) renamed
    val facts = andE2 (fwd (kappa_iff eligible inter) interMember)
    val onTrans = fwd (unf def_transitive_class_cert [on]) thm_on_is_transitive
    val interSubOn = use (allE onTrans [inter]) (andE1 facts)
    val gz = [In z inter,Set x]
    val inInter = hyp gz (In z inter)
    val rhsMember = bwd bin (andI (subE (lift gz interSubOn) inInter) inInter)
    val cardMember = rw (eqSym (lift gz cardDef)) (In z card) rhsMember
    val name = eqI (subI inter card vz cardMember) (lift [Set x] intoInter)
    val target = And (In card on) (EInject (HPLessEq (x,card)))
  in DefGen.verify "lem_set_injects_into_ordinal_cardinal" (allI vX (impI (rw name target facts))) end
end;
