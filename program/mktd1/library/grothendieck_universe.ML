(**
  program/mktd1/library/grothendieck_universe.ML

  The class-universes of the pedestal are the textbook Grothendieck universes with omega as a member.

    lem_closed_class_contains_small_subclasses, lem_closed_class_injects_into_its_ordinals,
    thm_closed_class_is_tight:  steps of the proof, for a class U that is transitive and closed
      under pairs, power classes and unions of families indexed by its members
    thm_class_universe_iff_grothendieck:
      U class-universe  <->  omega in U, and U is transitive and closed as above

  isTight (def_tight_class) says that the subclasses of U smaller than U are the members of U.
  The textbook does not list it; it follows:
  (1) A subclass B of U that injects into a member S of U is a member of U: it is contained in the
      union of the family s |-> {b}, where s in S is the value of b.
  (2) U injects into k = U intersect ON.  If k = ON, this is global choice.  If k is an ordinal,
      use the exhaustion by rank: the members of U of rank at most R(w) form a subclass of
      P(V(R(w))), which is a member of U, so k does not inject into it: by (1) k would be a
      member of U, hence of itself.
  (3) If B c= U is smaller than U, then |B| is a member of k (otherwise U <~ k <~ |B| <~ B), so B
      is a member of U by (1).  Conversely, U does not inject into a member B of U, because
      P(B) c= U does not (Cantor).
  U is any class here, so the theorem also covers V.
**)
use "mktd1/library/class_universe_stages.ML";
use "mktd1/theories/exhaustion_by_rank.mktd1";
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit
  val R = eSetRankGraph
  val V = eVStageGraph
  fun rank x = app R x
  fun stage a = app V a
  fun img f d = EInject (CHImage (f,d))
  fun inter a b = EInject (CHBinInter (a,b))
  fun closure u = EInject (HP (TpSymbol ("isIndexedUnionClosed",false,[lo u])))
  (* (U transitive) /\ (isPairful(U) /\ (isPowerful(U) /\ isIndexedUnionClosed(U))) *)
  fun closedClass u = And (EInject (HPTrans u)) (And (EInject (HPPairful u))
                        (And (EInject (HPPowerful u)) (closure u)))
  fun name m = #1 (dest_in (concl m))
  (* th : f maps k into u,  m : x in k  ==>  f(x) in u *)
  fun maps (f,k,u) th m = use (allE (at (fwd (unf def_maps_into_cert [f,k,u]) th) m) [name m]) m

  (* m : a in ON  ==>  V(a) = U {P(V(b)) | b in a} *)
  fun stageLaw m = lawAt V (at (Mktd1Reader.theorem "thm_von_neumann_stage_graph_laws") m) (ordOf m)

  fun closedParts u th =
    let val pairful = andE1 (andE2 th) and powerful = andE1 (andE2 (andE2 th))
    in {sub = fwd (unf def_transitive_class_cert [u]) (andE1 th),
        pair = fwd (unf def_pairful_class_cert [u]) pairful,
        power = fwd (unf def_powerful_class_cert [u]) powerful} end
  val lem_member_of_closed_class_is_subclass = lawUnder "lem_member_of_closed_class_is_subclass" [vU,vx]
    (fn [U,x] => [closedClass U,In x U] | _ => err "closed class")
    (fn [U,x] => (fn [c,m] => use (allE (#sub (closedParts U c)) [x]) m | _ => err "closed class") | _ => err "closed class")
  val lem_closed_class_has_pairs = lawUnder "lem_closed_class_has_pairs" [vU,vx,vy]
    (fn [U,x,y] => [closedClass U,In x U,In y U] | _ => err "closed class")
    (fn [U,x,y] => (fn [c,mx,my] => use (allE (#pair (closedParts U c)) [x,y]) (andI mx my) | _ => err "closed class")
      | _ => err "closed class")
  val lem_closed_class_has_power_classes = lawUnder "lem_closed_class_has_power_classes" [vU,vx]
    (fn [U,x] => [closedClass U,In x U] | _ => err "closed class")
    (fn [U,x] => (fn [c,m] => use (allE (#power (closedParts U c)) [x]) m | _ => err "closed class") | _ => err "closed class")
  val lem_closed_class_has_smaller_sets = lawUnder "lem_closed_class_has_smaller_sets" [vU,vx,vy]
    (fn [U,x,y] => [closedClass U,Sub x y,In y U] | _ => err "closed class")
    (fn [U,x,y] => (fn [c,sub,m] =>
        let val power = citeLaw lem_closed_class_has_power_classes [U,y] [c,m]
        in into (citeLaw lem_member_of_closed_class_is_subclass [U,EInject (CHPower y)] [c,power])
             (powIntro sub (subsetSet sub (in_set m))) end
      | _ => err "closed class") | _ => err "closed class")

  (* th : closedClass(u) *)
  fun facts u th =
    {trans = andE1 th, pairful = andE1 (andE2 th), powerful = andE1 (andE2 (andE2 th)), closed = andE2 (andE2 (andE2 th)),
     sub = fn m => citeLaw lem_member_of_closed_class_is_subclass [u,name m] [th,m],
     power = fn m => citeLaw lem_closed_class_has_power_classes [u,name m] [th,m],
     pair = fn m => citeLaw lem_closed_class_has_pairs [u,name m,name m] [th,m,m],
     (* sub : X c= B,  m : B in u  ==>  X in u *)
     down = fn sub => fn m => citeLaw lem_closed_class_has_smaller_sets [u,#1 (dest_sub (concl sub)),name m] [th,sub,m]}
in
  val lem_closed_class_contains_small_subclasses =
    law "lem_closed_class_contains_small_subclasses" [vU,vS,vB] (fn [U,S,B] =>
      suppose [] (closedClass U) (fn c => suppose (gl_of c) (In S U) (fn sIn =>
      suppose (gl_of sIn) (Sub B U) (fn sub => suppose (gl_of sub) (le B S) (fn small =>
        let val ff = facts U (at c small)
        in withClassInjection B S small (fn g => fn e => fn valueIn => fn cancel =>
          let
            val bv = DefGen.fresh_var () and sv = DefGen.fresh_var ()
            val s = EVar sv
            fun body x = And (In (EVar bv) B) (Eq (e (EVar bv)) x)
            fun source x = CEps (ClassBound bv (body x))
            (* D: the values of the injection *)
            val D = CKappa (ClassBound sv (Ex bv (body s)))
            val gs = In s D :: g
            val subD = subI D S sv (choose (andE2 (fwd (kappa_iff D s) (hyp gs (In s D)))) (fn _ => fn info =>
              rw (andE2 info) (In s S) (valueIn (andE1 info))))
            val dIn = #down ff subD (at sIn subD)
            fun fact m = epsFact (ClassBound bv (body (name m))) (andE2 (fwd (kappa_iff D (name m)) m))
            fun single m = #pair ff (into sub (andE1 (fact m)))
            fun term x = up (source x,source x)
            val {graph,cf,value,inDomain,...} = classFunctionGraph g D term (in_set o single)
            val domain = subI D (dom graph) sv (inDomain (hyp gs (In s D)))
            val I = img graph D
            val gi = In s I :: g
            val bounded = subI I U sv (choose (andE2 (fwd (elem def_relational_image_cert [graph,D] s)
                              (hyp gi (In s I)))) (fn t => fn info =>
              rw (eqTrans (eqSym (value (andE1 info))) (andE2 info)) (In s U) (single (andE1 info))))
            val union = use (allE (fwd (unf def_indexed_union_closed_cert [U]) (lift g (#closed ff))) [D,graph])
                            (andI (lift g dIn) (andI cf (andI domain bounded)))
            val cv = DefGen.fresh_var ()   (* not bv: the values below bind bv *)
            val b = EVar cv
            val gb = In b B :: g
            val mb = hyp gb (In b B)
            val eb = e b
            val ruleD = kappa_iff D eb
            val ex = #2 (dest_and (rhsOf ruleD))
            val inD = bwd ruleD (andI (in_set (valueIn mb)) (exI ex b (andI mb (eqRefl gb eb))))
            val back = fact inD
            val same = cancel mb (andE1 back) (eqSym (andE2 back))
            val inPair = bwd (elem def_upair_cert [source eb,source eb] b)
                             (andI (in_set mb) (orI1 (Eq b (source eb)) same))
            val ruleI = elem def_relational_image_cert [graph,D] (app graph eb)
            val exI' = #2 (dest_and (rhsOf ruleI))
            val evaluate = value inD
            val setPair = in_set (single inD)
            val inImage = bwd ruleI (andI (rw (eqSym evaluate) (Set (app graph eb)) setPair)
                            (exI exI' eb (andI inD (eqRefl gb (app graph eb)))))
            val cover = subI B (cup I) cv
              (unionIntro inImage (rw (eqSym evaluate) (In b (app graph eb)) inPair))
          in #down ff cover union end) end)))) | _ => err "small subclasses")

  val lem_closed_class_injects_into_its_ordinals =
    law1 "lem_closed_class_injects_into_its_ordinals" vU (fn U =>
      suppose [] (closedClass U) (fn c =>
        let
          val ff = facts U c
          val g = gl_of c
          val k = inter U on
          val goal = le U k
          val weak = andI (#trans ff) (andI (#powerful ff) (#closed ff))
          val ordinal = use (allE (Mktd1Reader.theorem "lem_transitive_inter_ordinals_is_ordinal") [U]) (#trans ff)
          val either = use (allE (Mktd1Reader.theorem "lem_ordinal_class_cases") [k]) ordinal
          val (small,large) = dest_or (concl either)
          val whenLarge =
            let
              val gl = large :: g
              val v = DefGen.fresh_var ()
              val gv = In (EVar v) U :: gl
              val inV = subI U eSets v (use (allE thm_set_in_universal_class [EVar v]) (in_set (hyp gv (In (EVar v) U))))
              val toOn = leTrans (leSub inV) (lift gl thm_universe_injects_into_ordinals)
            in rw (eqSym (hyp gl large)) goal toOn end
          val whenSmall =
            let
              val gk = small :: g
              val kOn = hyp gk small
              val ranks = use (allE lem_closed_class_contains_ranks [R,V,U])
                              (andI (lift gk (Mktd1Reader.theorem "thm_set_rank_graph_laws")) (lift gk weak))
              val stages = use (allE lem_closed_class_contains_stages [V,U])
                              (andI (lift gk (Mktd1Reader.theorem "thm_von_neumann_stage_graph_laws")) (lift gk weak))
              fun least m = andE1 (use (at (allE (Mktd1Reader.theorem "thm_set_rank_is_least_stage") [name m]) m) (in_set m))
              val ex = allE (Mktd1Reader.theorem "thm_exhaustion_by_rank") [k,U,R]
              val step = use ex kOn
              val (ranked,rest) = dest_impl (concl step)
              val (noInjection,_) = dest_impl rest
              val (rv,_) = dest_fora ranked
              val (wv,wBody) = dest_fora noInjection
              val rankedTh = allI rv (suppose gk (In (EVar rv) U) (fn m => andE1 (least m)))
              val w0 = DefGen.fresh_var ()
              (* { v in U | R(v) c= R(w) } *)
              fun segment w = CKappa (ClassBound vv (And (In (EVar vv) U) (Sub (rank (EVar vv)) (rank w))))
              val w = EVar w0
              val smallAt = suppose gk (In w U) (fn mw =>
                let
                  val seg = segment w
                  val gw = gl_of mw
                  val rw' = rank w
                  val rankOn = andE1 (least mw)
                  val rankIn = bwd (elem def_bininter_cert [U,on] rw')
                    (andI (in_set rankOn) (andI (maps (R,U,U) ranks mw) rankOn))
                  val stageIn = maps (V,k,U) stages rankIn
                  val P = pow (stage rw')
                  val pIn = #power ff stageIn
                  val xv = DefGen.fresh_var ()
                  val x = EVar xv
                  val gx = In x seg :: gw
                  val info = andE2 (fwd (kappa_iff seg x) (hyp gx (In x seg)))
                  val mx = andE1 info
                  val lx = least mx
                  (* V(R(x)) c= V(R(w)), because R(x) c= R(w) *)
                  val zv = DefGen.fresh_var ()
                  val z = EVar zv
                  val gz = In z (stage (rank x)) :: gx
                  val lawX = stageLaw (lift gz (andE1 lx))
                  val lawW = stageLaw (lift gz rankOn)
                  val mono = subI (stage (rank x)) (stage rw') zv
                    (stageElim lawX (hyp gz (In z (stage (rank x)))) (fn _ => fn bIn => fn zP => fn pSet =>
                      stageIntro (at lawW pSet) (into (andE2 info) (at bIn pSet)) zP pSet))
                  val xSub = subTrans (andE2 lx) mono
                  val segSub = subI seg P xv (powIntro xSub (in_set mx))
                  val segIn = #down ff segSub (at pIn segSub)
                  val h = le k seg
                  val gh = h :: gw
                  val kv = DefGen.fresh_var ()
                  val inK = hyp (In (EVar kv) k :: gh) (In (EVar kv) k)
                  val kSub = subI k U kv (andE1 (andE2 (fwd (elem def_bininter_cert [U,on] (EVar kv)) inK)))
                  val kIn = use (use (use (use (allE lem_closed_class_contains_small_subclasses [U,seg,k])
                                 (lift gh c)) (lift gh segIn)) kSub) (hyp gh h)
                  val kOn' = lift gh kOn
                  val self = bwd (elem def_bininter_cert [U,on] k) (andI (in_set kOn') (andI kIn kOn'))
                in negI (absurdSelf self) end)
              val smallTh = allI wv (allE (allI w0 smallAt) [EVar wv])
            in use (use step rankedTh) smallTh end
        in orE either whenSmall whenLarge end))

  (* A transitive class closed under pairs, power classes and indexed unions is tight. *)
  val thm_closed_class_is_tight = law1 "thm_closed_class_is_tight" vU (fn U =>
    suppose [] (closedClass U) (fn c =>
      let
        val ff = facts U c
        val k = inter U on
        val rule = unf def_tight_class_cert [U]
        val (bv,_) = dest_fora (rhsOf rule)
        val ordinal = use (allE (Mktd1Reader.theorem "lem_transitive_inter_ordinals_is_ordinal") [U]) (#trans ff)
        val intoK = use (allE lem_closed_class_injects_into_its_ordinals [U]) c
        val law = generalize bv (fn B => suppose (gl_of c) (Sub B U) (fn sub =>
          let
            val g = gl_of sub
            val less = lt B U
            val lessRule = unf def_card_less_cert [B,U]
            val ahead = suppose g less (fn h =>
              let
                val gh = gl_of h
                val none = fwd lessRule h
                val setB = use (allE thm_smaller_class_is_set [B,U]) h
                val both' = use (allE (Mktd1Reader.theorem "lem_set_injects_into_ordinal_cardinal") [B]) setB
                val cardOn = andE1 both'
                val card = CCard B
                val goal = In card k
                (* k c= |B|  ==>  U <~ k <~ |B| <~ B *)
                fun impossible kSub =
                  let val gi = gl_of kSub
                      val chain = leTrans (leTrans (lift gi intoK) (leSub kSub))
                                          (lift gi (allE thm_cardinality_injects [B]))
                  in botE (negE (lift gi none) chain) goal end
                val either = use (at (allE (Mktd1Reader.theorem "lem_ordinal_class_cases") [k]) h) (lift gh ordinal)
                val (inOnH,eqOn) = dest_or (concl either)
                val gl = inOnH :: gh and gr = eqOn :: gh
                val kIn = hyp gl inOnH
                val member = orE either
                  (byCases (trichotomy (lift gl cardOn) kIn) (fn m => m)
                     (fn e => impossible (eq_sub2 e))
                     (fn m => impossible (inside m (at cardOn m))))
                  (rw (eqSym (hyp gr eqOn)) goal (lift gr cardOn))
                val cardIn = andE1 (andE2 (fwd (elem def_bininter_cert [U,on] card) member))
              in use (use (use (use (allE lem_closed_class_contains_small_subclasses [U,card,B])
                   (lift gh c)) cardIn) (lift gh sub)) (andE2 both') end)
            val back = suppose g (In B U) (fn m =>
              let
                val h = le U B
                val gh = h :: gl_of m
                val inj = leTrans (leSub (#sub ff (#power ff (lift gh m)))) (hyp gh h)
                val cantor = use (allE (Mktd1Reader.theorem "thm_cantor_no_injection") [B]) (in_set (lift gh m))
              in bwd lessRule (negI (negE cantor inj)) end)
          in DefGen.iff_intro ahead back end))
      in bwd rule law end))

  val thm_class_universe_iff_grothendieck = law1 "thm_class_universe_iff_grothendieck" vU (fn U =>
    let
      val universe = EInject (HPClassUniverse U)
      val conditions = And (In om U) (closedClass U)
      val ahead = suppose [] universe (fn un =>
        andI (universe_elim_omega_in U un) (andI (universe_elim_transitive U un)
          (andI (universe_elim_pairful U un) (andI (universe_elim_powerful U un)
            (use (allE thm_class_universe_indexed_union_closed [U]) un)))))
      val back = suppose [] conditions (fn h =>
        let
          val c = andE2 h
          val ff = facts U c
          val tight = use (allE thm_closed_class_is_tight [U]) c
          val rule = unf def_hereditary_class_cert [U]
          val (bv,body) = dest_fora (rhsOf rule)
          val (_,inner) = dest_impl body
          val (xv,_) = dest_fora inner
          val hereditary = bwd rule (generalize bv (fn B => suppose (gl_of c) (In B U) (fn m =>
            generalize xv (fn X => suppose (gl_of m) (Sub X B) (fn sub => #down ff sub (at m sub))))))
          val pre = bwd (unf def_class_preuniverse_cert [U])
            (andI (andI (andI (#trans ff) hereditary) (andI (#powerful ff) tight)) (#pairful ff))
        in bwd (unf def_class_universe_cert [U]) (andI (andE1 h) pre) end)
    in DefGen.iff_intro ahead back end)
end;
