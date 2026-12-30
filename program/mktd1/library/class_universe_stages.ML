(* Every class-universe U is closed under unions of families indexed by its members,
   hence U = VStageGraph(U intersect ON).  The closure is Koenig's diagonal argument:
   if U injected into the union Y of the classes f(i), i in d, choose for each i in d a
   member t(i) of U that is not the value at i of any member of U sent into f(i).  The
   graph T of t belongs to U because it injects into d; the index j with e(T) in f(j)
   then contradicts the choice of t(j). *)
use "mktd1/theories/class_injection_bounds.mktd1";
use "mktd1/library/universe_hierarchy_closure.ML";
use "mktd1/theories/set_rank.mktd1";
use "mktd1/theories/omega_ordinal.mktd1";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit
  fun le a b = EInject (HPLessEq (a,b))
  fun img f d = EInject (CHImage (f,d))
  fun code a b = KuratowskiPair.pair (a,b)
  fun universe u = EInject (HPClassUniverse u)

  val indexedUnion =
    let
      val uv = DefGen.fresh_var ()
      val u = EVar uv
      val base = [universe u]
      fun closedAt d f =
        let
          val h = And (In d u) (And (classFn f) (And (Sub d (dom f)) (Sub (img f d) u)))
          val g = h :: base
          val un = hyp g (universe u)
          val facts = hyp g h
          val dIn = andE1 facts
          val cf = andE1 (andE2 facts)
          val domSub = andE1 (andE2 (andE2 facts))
          val imageSub = andE2 (andE2 (andE2 facts))
          val trans = fwd (unf def_transitive_class_cert [u]) (universe_elim_transitive u un)
          val criterion = fwd (unf def_tight_class_cert [u]) (universe_elim_tight u un)
          val pairs = fwd (unf def_pairful_class_cert [u]) (universe_elim_pairful u un)
          (* m : b in u  ==>  ~(u <~ b) *)
          fun smallAt m =
            let val (b,_) = dest_in (concl m)
                val smaller = bwd (use (allE criterion [b]) (use (allE trans [b]) m)) m
            in fwd (unf def_card_less_cert [b,u]) smaller end
          (* sub : b c= u,  noInjection : ~(u <~ b)  ==>  b in u *)
          fun tightIn sub noInjection =
            let val (b,_) = dest_sub (concl sub)
            in fwd (use (allE criterion [b]) sub) (bwd (unf def_card_less_cert [b,u]) noInjection) end
          (* m : i in d  ==>  f(i) in u *)
          fun valueIn m =
            let val (i,_) = dest_in (concl m)
                val rule = elem def_relational_image_cert [f,d] (app f i)
                val ex = #2 (dest_and (rhsOf rule))
                val image = bwd rule (andI (valueIsSet f cf (into domSub m))
                              (exI ex i (andI m (eqRefl (gl_of m) (app f i)))))
            in into imageSub image end
          fun indexIn m = into (use (allE trans [d]) dIn) m
          (* a, b in u  ==>  the Kuratowski pair of a and b is in u *)
          fun codeIn mA mB =
            let val (a,_) = dest_in (concl mA) and (b,_) = dest_in (concl mB)
                val index = use (allE pairs [a,a]) (andI mA mA)
                val body = use (allE pairs [a,b]) (andI mA mB)
                val raw = use (allE pairs [up (a,a),up (a,b)]) (andI index body)
            in rw (eqSym (unf KuratowskiPair.definition [a,b])) (In (code a b) u) raw end

          val Y = cup (img f d)
          val zv = DefGen.fresh_var ()
          val z = EVar zv
          val unionSub = subI Y u zv (unionElim (hyp (In z Y :: g) (In z Y)) (fn y => fn info =>
            into (use (allE trans [y]) (into imageSub (andE1 info))) (andE2 info)))

          val gi = le u Y :: g
          val diagonal = withClassInjection u Y (hyp gi (le u Y))
            (fn g1 => fn e => fn eIn => fn cancel =>
            let
              val xv = DefGen.fresh_var () and gv = DefGen.fresh_var ()
              val wv = DefGen.fresh_var () and sv = DefGen.fresh_var ()
              val w = EVar wv and s = EVar sv
              (* k in u is sent into f(i) and its only value at i is x *)
              fun represents i x k = And (In k u) (And (In (e k) (app f i))
                (And (In (code i x) k)
                     (Fa wv (Impl (Set w) (Impl (In (code i w) k) (Eq w x))))))
              fun witnesses i x = ClassBound gv (represents i x (EVar gv))
              fun values i = CKappa (ClassBound xv (Ex gv (represents i (EVar xv) (EVar gv))))
              fun newBody i x = And (In x u) (Neg (In x (values i)))
              fun new i = ClassBound sv (newBody i s)
              fun t i = CEps (new i)

              (* values(i) injects into f(i), so it does not contain u. *)
              fun choiceAt m =
                let
                  val (i,_) = dest_in (concl m)
                  val gm = gl_of m
                  val D = values i
                  fun chosen x = CEps (witnesses i x)
                  fun at mx =
                    let val (x,_) = dest_in (concl mx)
                    in epsFact (witnesses i x) (andE2 (fwd (kappa_iff D x) mx)) end
                  fun range mx = andE1 (andE2 (at mx))
                  fun distinct one two same =
                    let
                      val p = at one and q = at two
                      val (x,_) = dest_in (concl one) and (y,_) = dest_in (concl two)
                      val eq = cancel (andE1 p) (andE1 q) same
                      val moved = rw eq (In (code i x) (chosen y)) (andE1 (andE2 (andE2 p)))
                      val only = andE2 (andE2 (andE2 q))
                    in use (use (allE only [x]) (in_set one)) moved end
                  val bounded = classInjectionGraph gm D (app f i) (e o chosen) range distinct
                  val goal = Ex sv (newBody i s)
                  val gn = Neg goal :: gm
                  val cv = DefGen.fresh_var ()
                  val c = EVar cv
                  val gc = In c u :: gn
                  val ga = Neg (In c D) :: gc
                  val inside = cases gc (In c D) (hyp (In c D :: gc) (In c D))
                    (botE (negE (hyp ga (Neg goal))
                       (exI goal c (andI (hyp ga (In c u)) (hyp ga (Neg (In c D)))))) (In c D))
                  val cover = use (allE (Mktd1Reader.theorem "thm_subclass_implies_card_less_eq") [u,D])
                                  (subI u D cv inside)
                  val through = use (use (allE (Mktd1Reader.theorem "thm_card_less_eq_transitive") [u,D,app f i]) cover)
                                    (lift gn bounded)
                  val found = cases gm goal (hyp (goal :: gm) goal)
                    (botE (negE (lift gn (smallAt (valueIn m))) through) goal)
                in epsFact (new i) found end

              (* [WHY] the choice facts enter as one hypothesis, so they are checked once. *)
              val iv = DefGen.fresh_var ()
              val i0 = EVar iv
              val choices = allI iv (impI (choiceAt (hyp (In i0 d :: g1) (In i0 d))))
              val choicesFm = Fa iv (Impl (In i0 d) (newBody i0 (t i0)))
              val g2 = choicesFm :: g1
              (* m : i in d  ==>  t(i) in u /\ ~(t(i) in values(i)) *)
              fun newAt m = use (allE (hyp g2 choicesFm) [#1 (dest_in (concl m))]) m

              (* The graph T = {<i,t(i)> | i in d} *)
              val pv = DefGen.fresh_var () and jv = DefGen.fresh_var ()
              fun element i = code i (t i)
              fun origin p = ClassBound jv (And (In (EVar jv) d) (Eq (element (EVar jv)) p))
              val T = CKappa (ClassBound pv
                (Ex jv (And (In (EVar jv) d) (Eq (element (EVar jv)) (EVar pv)))))
              fun indexOf m = andE2 (fwd (kappa_iff T (#1 (dest_in (concl m)))) m)
              fun elementIn m = codeIn (indexIn m) (andE1 (newAt m))
              val qv = DefGen.fresh_var ()
              val q = EVar qv
              val graphSub = subI T u qv (choose (indexOf (hyp (In q T :: g2) (In q T)))
                (fn _ => fn info => rw (andE2 info) (In q u) (elementIn (andE1 info))))
              fun preimage m = epsFact (origin (#1 (dest_in (concl m)))) (indexOf m)
              fun sameImage one two same =
                let val p = preimage one and r = preimage two
                    val (a,_) = dest_in (concl one)
                    val moved = transport (fn x => Eq (element x) a) same (in_set (andE1 p)) (andE2 p)
                in eqTrans (eqSym moved) (andE2 r) end
              val graphBound = classInjectionGraph g2 T d (fn p => CEps (origin p))
                                 (fn m => andE1 (preimage m)) sameImage
              val gT = le u T :: g2
              val tooLarge = use (use (allE (Mktd1Reader.theorem "thm_card_less_eq_transitive") [u,T,d])
                                      (hyp gT (le u T))) (lift gT graphBound)
              val graphIn = tightIn graphSub (negI (negE (lift gT (smallAt dIn)) tooLarge))

              val contradiction = unionElim (eIn graphIn) (fn y => fn info =>
                choose (andE2 (fwd (elem def_relational_image_cert [f,d] y) (andE1 info)))
                  (fn j => fn jInfo =>
                  let
                    val gj = gl_of jInfo
                    val jd = andE1 jInfo
                    val inValue = rw (eqSym (andE2 jInfo)) (In (e T) (app f j)) (lift gj (andE2 info))
                    val fact = newAt jd
                    val setT = in_set (andE1 fact)
                    val rule = kappa_iff T (element j)
                    val ex = #2 (dest_and (rhsOf rule))
                    val member = bwd rule (andI (in_set (elementIn jd))
                                   (exI ex j (andI jd (eqRefl gj (element j)))))
                    val only = generalize wv (fn x =>
                      let
                        val here = In (code j x) T
                        val gx = here :: Set x :: gj
                        val eq = choose (indexOf (hyp gx here)) (fn i => fn iInfo =>
                          let
                            val gl = gl_of iInfo
                            val setI = in_set (andE1 iInfo)
                            val sets = andI (andI setI (in_set (andE1 (newAt (andE1 iInfo)))))
                                            (andI (lift gl (in_set jd)) (hyp gl (Set x)))
                            val parts = use (use (allE KuratowskiPair.injective_on_sets [i,t i,j,x])
                                                 sets) (andE2 iInfo)
                          in eqSym (transport (fn k => Eq (t k) x) (andE1 parts) setI (andE2 parts)) end)
                      in impI (impI eq) end)
                    val valueRule = kappa_iff (values j) (t j)
                    val exValue = #2 (dest_and (rhsOf valueRule))
                    val old = bwd valueRule (andI setT (exI exValue T
                                (andI (lift gj graphIn) (andI inValue (andI member only)))))
                  in negE (andE2 fact) old end))
            in use (impI contradiction) choices end)
        in impI (tightIn unionSub (negI diagonal)) end
      val rule = unf def_indexed_union_closed_cert [u]
      val (dv,body) = dest_fora (rhsOf rule)
      val (fv,_) = dest_fora body
      val closed = bwd rule (generalize dv (fn d => generalize fv (fn f => closedAt d f)))
    in renamed [vU] (allI uv (impI closed)) end
  val lem_closed = DefGen.verify "thm_class_universe_indexed_union_closed" indexedUnion

  val asStage =
    let
      val uv = DefGen.fresh_var ()
      val u = EVar uv
      val g = [universe u]
      val un = hyp g (universe u)
      val closed = use (allE lem_closed [u]) un
      val both = use (allE lem_indexed_union_closed_universe_eq_stage [stageGraph,eSetRankGraph,u])
        (andI (lift g (Mktd1Reader.theorem "thm_von_neumann_stage_graph_laws"))
              (andI (lift g (Mktd1Reader.theorem "thm_set_rank_graph_laws")) (andI un closed)))
    in renamed [vU] (allI uv (impI (andE2 both))) end

  (* No ordinal a belongs to VStageGraph(a): otherwise a c= VStageGraph(b) for some b in a,
     and b would belong to VStageGraph(b). *)
  val ordinalOutside =
    ordinalInduction [] va (fn a => Neg (In a (app stageGraph a))) (fn onA => fn earlier =>
      let
        val (a,_) = dest_in (concl onA)
        val inside = In a (app stageGraph a)
        val g = inside :: gl_of onA
        val law = lawAt stageGraph (Mktd1Reader.theorem "thm_von_neumann_stage_graph_laws") (ordOf onA)
      in negI (stageElim law (hyp g inside) (fn _ => fn bIn => fn aP => fn _ =>
           negE (earlier bIn) (into (powSub aP) bIn))) end)
  val lem_outside = DefGen.verify "lem_ordinal_not_in_its_stage" ordinalOutside

  val notUniverse =
    let
      val hf = app stageGraph om
      val g = [universe hf]
      val absent = use (allE lem_outside [om]) (Mktd1Reader.theorem "thm_omega_in_ordinals")
    in negI (negE (lift g absent) (universe_elim_omega_in hf (hyp g (universe hf)))) end
in
  val thm_class_universe_indexed_union_closed = lem_closed
  (* forall U. U class-universe --> U = VStageGraph(U intersect ON) *)
  val thm_class_universe_eq_von_neumann_stage =
    DefGen.verify "thm_class_universe_eq_von_neumann_stage" asStage
  val lem_ordinal_not_in_its_stage = lem_outside
  (* HF = VStageGraph(omega) does not contain omega. *)
  val thm_hf_not_class_universe = DefGen.verify "thm_hf_not_class_universe" notUniverse
end;
