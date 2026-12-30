(* The canonical rank function without hypotheses.  The rank of a set x is the least
   ordinal a with x c= VStageGraph(a), taken as an intersection of a class of ordinals.
   These values satisfy SetRankLaws over VStageGraph, and epsilon-induction shows that
   every class function satisfying SetRankLaws has the same values; hence the graph of
   the least stages is SetRankGraph. *)
use "mktd1/library/von_neumann_stages.ML";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit
  fun stage a = app stageGraph a
  fun rankLaws R = EInject (HP (TpSymbol ("SetRankLaws",false,[lo R,lo stageGraph])))

  (* t is the least a in ON with x c= VStageGraph(a). *)
  fun leastStage t x = And (And (In t on) (Sub x (stage t)))
    (Fa vb (Impl (And (In (EVar vb) on) (Sub x (stage (EVar vb)))) (Sub t (EVar vb))))
  fun stagesOf x = CKappa (ClassBound va (And (In (EVar va) on) (Sub x (stage (EVar va)))))
  fun leastTerm x = EInject (CHInter (stagesOf x))
  fun leastRank R = Fa vx (Impl (Set (EVar vx)) (leastStage (app R (EVar vx)) (EVar vx)))
  fun rankFunction R = And (And (classFn R) (Eq (dom R) eSets)) (leastRank R)

  fun stageSetAt m = use (allE lem_von_neumann_stage_set [#1 (dest_in (concl m))]) m
  fun stageLawAt m = lawAt stageGraph thm_von_neumann_stage_graph_laws (ordOf m)

  val leastStageExists =
    let
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      val g = [Set x]
      val K = stagesOf x
      val t = leastTerm x
      val kv = DefGen.fresh_var ()
      val k = EVar kv
      val sub = subI K on kv (andE1 (andE2 (fwd (kappa_iff K k) (hyp (In k K :: g) (In k K)))))
      val least = use (allE (Mktd1Reader.theorem "lem_nonempty_ordinal_subclass_contains_intersection") [K]) sub
      val someMember = #1 (dest_impl (concl least))
      val covered = use (allE thm_every_set_in_von_neumann_stage [x]) (hyp g (Set x))
      val nonempty = choose covered (fn a => fn info =>
        exI someMember a (bwd (kappa_iff K a) (andI (in_set (andE1 info)) info)))
      val facts = andE2 (fwd (kappa_iff K t) (use least nonempty))
      fun below b =
        let
          val h = And (In b on) (Sub x (stage b))
          val gb = h :: g
          val hb = hyp gb h
          val bK = bwd (kappa_iff K b) (andI (in_set (andE1 hb)) hb)
          val zv = DefGen.fresh_var ()
          val z = EVar zv
          val gz = In z t :: gb
          val all = andE2 (fwd (elem def_unary_intersection_cert [K] z) (hyp gz (In z t)))
        in impI (subI t b zv (use (allE all [b]) (lift gz bK))) end
    in renamed [vx] (allI xv (impI (andI facts (generalize vb below)))) end
  val lem_least_stage = DefGen.verify "lem_least_von_neumann_stage" leastStageExists

  (* The graph of the least stages. *)
  val rankExists =
    let
      fun leastAt s = use (allE lem_least_stage [valOf (setPart (concl s))]) s
      fun setAt m = in_set (andE1 (andE1 (leastAt (in_set m))))
      val {graph,cf,value,inDomain,fromDomain,...} = classFunctionGraph [] eSets leastTerm setAt
      val dv = DefGen.fresh_var ()
      fun inclusion A B move = subI A B dv (move (hyp [In (EVar dv) A] (In (EVar dv) A)))
      val domEq = eqI (inclusion (dom graph) eSets fromDomain) (inclusion eSets (dom graph) inDomain)
      val least = generalize vx (fn x =>
        let val s = hyp [Set x] (Set x)
        in impI (rw (eqSym (value (setInV s))) (leastStage (app graph x) x) (leastAt s)) end)
    in exI (Ex vR (rankFunction (EVar vR))) graph (andI (andI cf domEq) least) end
  val lem_rank_exists = DefGen.verify "lem_set_rank_function_exists" rankExists

  (* The family {succ(R(y)) | y in x}, with the binders of def_set_rank_laws. *)
  fun successors R x = CKappa (ClassBound vz
    (Ex vy (And (In (EVar vy) x) (Eq (EVar vz) (succ (app R (EVar vy)))))))
  (* m : y in x  ==>  succ(R(y)) in successors R x,  given succ(R(y)) set *)
  val lem_successor_of_rank_in_family = lawUnder "lem_successor_of_rank_in_family" [vR,vx,va]
    (fn [R,x,y] => [In y x,Set (succ (app R y))] | _ => err "rank")
    (fn [R,x,y] => (fn [m,s] =>
        let val t = succ (app R y)
            val rule = kappa_iff (successors R x) t
        in bwd rule (andI s (exI (#2 (dest_and (rhsOf rule))) y (andI m (eqRefl (gl_of m) t)))) end
      | _ => err "rank") | _ => err "rank")
  fun successorIn R m s = let val (y,x) = dest_in (concl m) in citeLaw lem_successor_of_rank_in_family [R,x,y] [m,s] end

  val rv = DefGen.fresh_var ()
  val R = EVar rv
  val lawsFromLeast =
    let
      val g0 = [leastRank R]
      val all = hyp g0 (leastRank R)
      (* s : x set  ==>  leastStage (R x) x *)
      fun at s = use (allE all [valOf (setPart (concl s))]) s
      fun rankOn s = andE1 (andE1 (at s))
      fun inStage s = andE2 (andE1 (at s))
      fun below s bOn sub = use (allE (andE2 (at s)) [#1 (dest_in (concl bOn))]) (andI bOn sub)

      val rule = unf def_rank_laws_cert [R,stageGraph]
      val (law1,rest) = dest_and (rhsOf rule)
      val (law2,law3) = dest_and rest
      fun forEach law prove =
        generalize (#1 (dest_fora law)) (fn x => impI (prove x (hyp (Set x :: g0) (Set x))))
      val ordinal = forEach law1 (fn _ => fn s => ordOf (rankOn s))
      val nextStage = forEach law3 (fn x => fn s =>
        let val on1 = rankOn s
        in stageIntro (stageLawAt (succOn on1)) (selfInSucc (in_set on1))
             (powIntro (inStage s) s) (powSet (stageSetAt on1)) end)

      fun equation x setX =
        let
          val g = gl_of setX
          val r = app R x
          val rOn = rankOn setX
          val K = successors R x
          val U = cup K
          fun operation y = succ (app R y)
          val wv = DefGen.fresh_var ()
          fun parts m = andE2 (fwd (kappa_iff K (#1 (dest_in (concl m)))) m)
          fun representatives m =
            let val (z,_) = dest_in (concl m)
                val target = Ex wv (And (In (EVar wv) x) (Eq (operation (EVar wv)) z))
            in choose (parts m) (fn y => fn info =>
                 exI target y (andI (andE1 info) (eqSym (andE2 info)))) end
          val setK = setOfRange setX K operation representatives
          val zv = DefGen.fresh_var ()
          val z = EVar zv
          val onK = subI K on zv (choose (parts (hyp (In z K :: g) (In z K))) (fn _ => fn info =>
            rw (eqSym (andE2 info)) (In z on) (succOn (rankOn (in_set (andE1 info))))))
          val onU = use (allE lem_union_of_ordinal_set_in_on [K]) (andI setK onK)
          val yv = DefGen.fresh_var ()
          val y = EVar yv
          val gy = In y x :: g
          val my = hyp gy (In y x)
          val setY = in_set my
          val yOn = rankOn setY
          val yU = unionIntro (successorIn R my (in_set (succOn yOn))) (selfInSucc (in_set yOn))
          val xInU = subI x (stage U) yv (stageIntro (stageLawAt onU) yU
            (powIntro (inStage setY) setY) (powSet (stageSetAt yOn)))
          val down = below setX onU xInU

          (* The rank of a member y of x is a member of the rank r of x:  y c= VStageGraph(b)
             for some b in r, so R(y) c= b. *)
          fun memberBelow my k =
            let val (y,_) = dest_in (concl my)
                val inR = into (inStage setX) my
            in stageElim (stageLawAt rOn) inR (fn _ => fn bIn => fn yP => fn _ =>
                 let val bOn = inOn bIn (lift (gl_of bIn) rOn)
                 in k bIn (below (in_set (lift (gl_of bIn) my)) bOn (powSub yP)) end) end
          (* bIn : b in r,  sub : q c= b,  qOn : q in ON  ==>  q in r *)
          fun strictly bIn sub qOn =
            let
              val (q,_) = dest_sub (concl sub)
              val rOn' = lift (gl_of qOn) rOn
              val goal = In q r
            in byCases (trichotomy qOn rOn') (fn m => m)
                 (fn same => botE (absurdSelf (into sub
                    (rw (eqSym same) (In (#1 (dest_in (concl bIn))) q) (lift (gl_of same) bIn)))) goal)
                 (fn m =>
                    let val inB = into sub m
                        val bSub = inside (lift (gl_of m) bIn) (lift (gl_of m) rOn)
                    in botE (absurdSelf (into bSub inB)) goal end) end
          val gz = In z U :: g
          val up = unionElim (hyp gz (In z U)) (fn _ => fn info =>
            choose (parts (andE1 info)) (fn y => fn yInfo =>
              let
                val gi = gl_of yInfo
                val my = andE1 yInfo
                val zSucc = rw (andE2 yInfo) (In z (succ (app R y))) (lift gi (andE2 info))
              in memberBelow my (fn bIn => fn sub =>
                   let val gl = gl_of sub
                       val qOn = rankOn (in_set (lift gl my))
                       val ry = strictly bIn sub qOn
                   in succCases (app R y) (lift gl zSucc)
                        (fn m => into (inside (lift (gl_of m) ry) (lift (gl_of m) rOn)) m)
                        (fn same => rw (eqSym same) (In z r) (lift (gl_of same) ry)) end) end))
        in eqI down (subI U r zv up) end
      val recursion = forEach law2 equation
    in renamed [vR] (allI rv (impI (bwd rule (andI ordinal (andI recursion nextStage))))) end
  val lem_least_rank_laws = DefGen.verify "lem_least_rank_satisfies_rank_laws" lawsFromLeast

  (* Epsilon-induction with the second law of def_set_rank_laws. *)
  val unique =
    let
      val fv = DefGen.fresh_var ()
      val F = EVar fv
      val h1 = And (And (classFn R) (Eq (dom R) eSets)) (rankLaws R)
      val h2 = And (classFn F) (rankLaws F)
      val g0 = [h2,h1]
      val r1 = hyp g0 h1 and r2 = hyp g0 h2
      fun recursion T laws s =
        use (allE (andE1 (andE2 (fwd (unf def_rank_laws_cert [T,stageGraph]) laws)))
                  [valOf (setPart (concl s))]) s
      val wv = DefGen.fresh_var ()
      val W = CKappa (ClassBound wv (Eq (app R (EVar wv)) (app F (EVar wv))))
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      val gx = In x (pow W) :: g0
      val parts = fwd (elem def_power_class_cert [W] x) (hyp gx (In x (pow W)))
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      fun side P Q same =
        let val U = cup (successors P x)
            val m = hyp (In z U :: gx) (In z U)
        in subI U (cup (successors Q x)) zv (unionElim m (fn u => fn info =>
             let val yParts = fwd (kappa_iff (successors P x) u) (andE1 info)
             in choose (andE2 yParts) (fn y => fn yInfo =>
                  let val g = gl_of yInfo
                      val my = andE1 yInfo
                      val eq = eqTrans (andE2 yInfo) (rw (same my)
                        (Eq (succ (app P y)) (succ (app Q y))) (eqRefl g (succ (app P y))))
                      val setS = rw eq (Set (succ (app Q y))) (lift g (andE1 yParts))
                  in unionIntro (successorIn Q my setS)
                       (rw eq (In z (succ (app Q y))) (lift g (andE2 info))) end) end)) end
      fun old my = andE2 (fwd (kappa_iff W (#1 (dest_in (concl my)))) (into (andE2 parts) my))
      val setX = andE1 parts
      val families = eqI (side R F old) (side F R (fn my => eqSym (old my)))
      val equal = eqTrans (recursion R (lift gx (andE2 r1)) setX)
                    (eqTrans families (eqSym (recursion F (lift gx (andE2 r2)) setX)))
      val all = use (EpsIndAx W) (subI (pow W) W xv (bwd (kappa_iff W x) (andI setX equal)))
      fun same m = andE2 (fwd (kappa_iff W (#1 (dest_in (concl m)))) (into all m))
      val sub = classFnSub R F (andE1 (andE1 r1)) (andE1 r2) eSets (andE2 (andE1 r1)) same
      val everyF = allI vF (allE (allI fv (impI sub)) [EVar vF])
    in renamed [vR] (allI rv (impI everyF)) end
  val lem_rank_unique = DefGen.verify "lem_set_rank_function_unique" unique

  val canonical = exE_as rv lem_rank_exists (fn h =>
    let
      val g = [h]
      val core = hyp g h
      val laws = use (allE lem_least_rank_laws [R]) (andE2 core)
      val uniqueR = use (allE lem_rank_unique [R]) (andI (andE1 core) laws)
      val below = use (allE thm_set_rank_graph_sub_witness [R])
                      (andI (andE1 (andE1 core)) laws)
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val gz = In z R :: g
      val mz = hyp gz (In z R)
      val rule = elem def_rank_graph_cert [] z
      val (witness,_) = dest_fora (#2 (dest_and (rhsOf rule)))
      val inEvery = generalize witness (fn F =>
        let val premise = And (classFn F) (rankLaws F)
            val gp = premise :: gz
        in impI (into (use (allE uniqueR [F]) (hyp gp premise)) (lift gp mz)) end)
      val above = subI R eSetRankGraph zv (bwd rule (andI (in_set mz) inEvery))
    in rw (eqI above below) (rankFunction eSetRankGraph) core end)
  val lem_canonical = DefGen.verify "lem_set_rank_graph_function" canonical
in
  val lem_least_von_neumann_stage = lem_least_stage
  val lem_set_rank_function_exists = lem_rank_exists
  val lem_least_rank_satisfies_rank_laws = lem_least_rank_laws
  val lem_set_rank_function_unique = lem_rank_unique
  val lem_set_rank_graph_function = lem_canonical
  val thm_set_rank_graph_is_class_function =
    DefGen.verify "thm_set_rank_graph_is_class_function" (andE1 lem_canonical)
  (* For each set x, SetRankGraph(x) is the least a in ON with x c= VStageGraph(a). *)
  val thm_set_rank_is_least_stage =
    DefGen.verify "thm_set_rank_is_least_stage" (andE2 lem_canonical)
  val thm_set_rank_graph_laws = DefGen.verify "thm_set_rank_graph_laws"
    (use (allE lem_least_rank_laws [eSetRankGraph]) thm_set_rank_is_least_stage)

  (* The ranks of {}, {y} and the first numerals, from the recursion law
     rank(x) = U {succ(rank(y)) | y in x}. *)
  local
    val Q = eSetRankGraph
    fun rank x = app Q x
    val recursion = andE1 (andE2 (fwd (unf def_rank_laws_cert [Q,stageGraph]) thm_set_rank_graph_laws))
    (* s : x set  ==>  rank x = U (successors Q x) *)
    fun rankEq s = use (allE recursion [valOf (setPart (concl s))]) s
    (* s : x set  ==>  rank x in ON *)
    fun rankOn s = andE1 (andE1 (use (allE thm_set_rank_is_least_stage [valOf (setPart (concl s))]) s))
    val lem_member_of_rank_family = lawUnder "lem_member_of_rank_family" [vx,vz]
      (fn [x,z] => [In z (cup (successors Q x))] | _ => err "rank")
      (fn [x,z] => (fn [m] =>
          unionElim m (fn u => fn info =>
            choose (andE2 (fwd (kappa_iff (successors Q x) u) (andE1 info))) (fn y => fn yInfo =>
              let val target = Ex vy (And (In (EVar vy) x) (In z (succ (rank (EVar vy)))))
              in exI target y (andI (andE1 yInfo)
                   (rw (andE2 yInfo) (In z (succ (rank y))) (lift (gl_of yInfo) (andE2 info)))) end))
        | _ => err "rank") | _ => err "rank")
    (* m : z in U (successors Q x)  ==>  k y (y in x) (z in succ(rank y)) *)
    fun fromRank x m k =
      choose (citeLaw lem_member_of_rank_family [x,#1 (dest_in (concl m))] [m]) (fn y => fn info =>
        k y (andE1 info) (andE2 info))
    val setEmpty = in_set (andE1 (fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive")))
    fun setSingleton s = use (allE (Mktd1Reader.theorem "thm_singleton_is_set") [(valOf (setPart (concl s)))]) s
    val zv = DefGen.fresh_var ()
    val z = EVar zv
    val rankEmpty =
      let
        val U = cup (successors Q emp)
        val down = subI U emp zv (fromRank emp (hyp [In z U] (In z U)) (fn y => fn my => fn _ =>
          botE (negE (lift (gl_of my) (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [y])) my) (In z emp)))
      in eqTrans (rankEq setEmpty) (eqI down (allE (Mktd1Reader.theorem "thm_empty_set_is_subclass") [U])) end
    val thm_set_rank_singleton = DefGen.verify "thm_set_rank_singleton" (generalize vy (fn y =>
      let
        val g = [Set y]
        val setY = hyp g (Set y)
        val x = sng y
        val U = cup (successors Q x)
        val r = succ (rank y)
        val down = subI U r zv (fromRank x (hyp (In z U :: g) (In z U)) (fn w => fn mw => fn zIn =>
          rw (andE2 (fwd (elem def_singleton_cert [y] w) mw)) (In z r) zIn))
        val my = bwd (elem def_singleton_cert [y] y) (andI setY (eqRefl g y))
        val up = subI r U zv (unionIntro (successorIn Q my (in_set (succOn (rankOn setY))))
                                         (hyp (In z r :: g) (In z r)))
      in impI (eqTrans (rankEq (setSingleton setY)) (eqI down up)) end))
    (* s : y set,  eq : rank y = a  ==>  rank {y} = succ a *)
    fun next s eq =
      let val (_,a) = dest_eq (concl eq)
          val y = valOf (setPart (concl s))
          val law = use (allE thm_set_rank_singleton [y]) s
      in rw eq (Eq (rank (sng y)) (succ a)) law end
  in
    val thm_set_rank_emptyset = DefGen.verify "thm_set_rank_emptyset" rankEmpty
    val thm_set_rank_singleton = thm_set_rank_singleton
    val thm_set_rank_one = DefGen.verify "thm_set_rank_one" (next setEmpty rankEmpty)
    val thm_set_rank_two = DefGen.verify "thm_set_rank_two"
      (next (setSingleton setEmpty) thm_set_rank_one)
  end
end;
