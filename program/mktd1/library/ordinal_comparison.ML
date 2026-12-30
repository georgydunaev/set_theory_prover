(* Membership induction on ON, with a comprehension as the induction class. *)
use "mktd1/library/class_of_ordinals.ML";
use "mktd1/library/class_induction.ML";
use "mktd1/library/seq_kit.ML";
local
  open GlobVar ThmWithPrf SeqKit
  fun induction base resultVar property step =
    let
      val kv = DefGen.fresh_var () and av = DefGen.fresh_var ()
      val a = EVar av
      val stages = CKappa (ClassBound kv (property (EVar kv)))
      val rule = allE thm_3_71_transitive_class_induction [on,stages]
      val dom = EInject (CHBinInter (on,Power stages))
      val g = In a dom :: base
      val pair = andE2 (fwd (elem def_bininter_cert [on,Power stages] a) (hyp g (In a dom)))
      val onA = andE1 pair
      val pred = andE2 (fwd (elem def_power_class_cert [stages] a) (andE2 pair))
      fun earlier member =
        let val (t,_) = dest_in (concl member)
        in andE2 (fwd (kappa_iff stages t) (subE (lift (gl_of member) pred) member)) end
      val closed = subI dom stages av (bwd (kappa_iff stages a) (andI (in_set onA) (step onA earlier)))
      val all = use rule (andI (lift base thm_on_is_transitive) closed)
      val t = EVar resultVar
      val gg = In t on :: base
      val att = andE2 (fwd (kappa_iff stages t) (subE (lift gg all) (hyp gg (In t on))))
    in allI resultVar (impI att) end

  fun cmp a b = Or (In a b) (Or (Eq a b) (In b a))
  fun byCases th left equal right =
    let val g = gl_of th
        val (l,other) = dest_or (concl th)
        val (e,r) = dest_or other
        val rest = other :: g
    in orE th (left (hyp (l :: g) l))
              (orE (hyp rest other) (equal (hyp (e :: rest) e)) (right (hyp (r :: rest) r))) end
  fun flip a b th =
    byCases th (fn lt => orI2 (In b a) (orI2 (Eq b a) lt))
               (fn same => orI2 (In b a) (orI1 (In a b) (eqSym same)))
               (fn gt => orI1 (Or (Eq b a) (In a b)) gt)
  fun transAt member =
    let val t = #1 (dest_in (concl member))
        val ordT = use (allE thm_in_on_to_ordinal [t]) member
    in fwd (unf def_transitive_class_cert [t]) (andE1 (fwd (unf def_ordinal_class_cert [t]) ordT)) end

  (* When neither ordinal is an element of the other, compare each
     predecessor with the opposite ordinal to obtain both inclusions. *)
  fun includeSide a b transA absent old =
    let val g = gl_of absent
        val zv = DefGen.fresh_var ()
        val z = EVar zv
        val gz = In z a :: g
        val zInA = hyp gz (In z a)
        fun impossible member = botE (negE (lift (gl_of member) absent) member) (In z b)
        fun equal same = impossible (rw same (In b a) (lift (gl_of same) zInA))
        fun above bInZ =
          let val gg = gl_of bInZ
              val sub = use (allE transA [z]) (lift gg zInA)
          in impossible (subE sub bInZ) end
    in subI a b zv (byCases (old zInA) (fn m => m) equal above) end

  fun outerStep onA earlierA =
    let val a = #1 (dest_in (concl onA))
        fun innerStep onB earlierB =
          let val b = #1 (dest_in (concl onB))
              val g = gl_of onB
              val ab = In a b and ba = In b a
              val g1 = Neg ab :: g
              val neither = Neg ba :: g1
              val abSub = includeSide a b (transAt onA) (hyp neither (Neg ba))
                (fn za => use (allE (earlierA za) [b]) (lift (gl_of za) onB))
              val baSub = includeSide b a (transAt onB) (hyp neither (Neg ab))
                (fn zb => flip a (#1 (dest_in (concl zb))) (earlierB zb))
              val same = orI2 ab (orI1 ba (eqI abSub baSub))
              val backwards = orI2 ab (orI2 (Eq a b) (hyp (ba :: g1) ba))
              val forwards = orI1 (Or (Eq a b) ba) (hyp (ab :: g) ab)
          in cases g ab forwards (cases g1 ba backwards same) end
    in induction (gl_of onA) vB (cmp a) innerStep end
in
  val ordinalInduction = induction
  val lem_ordinal_trichotomy = DefGen.verify "lem_ordinal_trichotomy"
    (induction [] vA (fn a => Fa vB (Impl (In (EVar vB) on) (cmp a (EVar vB)))) outerStep)
end;

(* From any member of a nonempty ordinal class, descend to a smaller member
   or stop at a minimum. The induction hypothesis supplies a global least
   member in the descent case, so the class need not itself be a set. *)
local
  open GlobVar ThmWithPrf SeqKit
  val s = EVar vS
  val y = EVar vy
  val domain = Sub s on
  fun least m = And (In m s) (Fa vy (Impl (In y s) (Or (Eq m y) (In m y))))
  val wanted = Ex vm (least (EVar vm))
  fun step onA earlier =
    let val a = #1 (dest_in (concl onA))
        val g = In a s :: gl_of onA
        val w = EVar vw
        val hasSmaller = Ex vw (And (In w a) (In w s))
        val gp = hasSmaller :: g and gn = Neg hasSmaller :: g
        val fresh = DefGen.fresh_var ()
        val descends = exE_as fresh (hyp gp hasSmaller) (fn h =>
          let val facts = hyp (h :: gp) h
          in use (earlier (andE1 facts)) (andE2 facts) end)
        val gy = In y s :: gn
        val onY = subE (hyp gy domain) (hyp gy (In y s))
        val comparison = use (allE (use (allE lem_ordinal_trichotomy [a])
                                        (lift gy onA)) [y]) onY
        val (less,rest) = dest_or (concl comparison)
        val (equal,below) = dest_or rest
        val gr = rest :: gy
        val gb = below :: gr
        val contradiction = negE (hyp gb (Neg hasSmaller))
                                (exI hasSmaller y (andI (hyp gb below) (hyp gb (In y s))))
        val right = orE (hyp gr rest) (orI1 less (hyp (equal :: gr) equal))
                        (botE contradiction (Or equal less))
        val leastA = allI vy (impI (orE comparison (orI2 equal (hyp (less :: gy) less)) right))
        val stops = exI wanted a (andI (hyp gn (In a s)) leastA)
    in impI (cases g hasSmaller descends stops) end

  val canStart = ordinalInduction [domain] va (fn a => Impl (In a s) wanted) step
  val nonempty = Ex vz (In (EVar vz) s)
  val initial = [nonempty,domain]
  val initialVar = DefGen.fresh_var ()
  val solution = exE_as initialVar (hyp initial nonempty) (fn h =>
    let val g = h :: initial
        val member = hyp g h
        val onA = subE (hyp g domain) member
    in use (use (allE canStart [EVar initialVar]) onA) member end)
in
  val lem_nonempty_ordinal_subclass_has_least_element =
    DefGen.verify "lem_nonempty_ordinal_subclass_has_least_element" (allI vS (impI (impI solution)))
end;

(* In a nonempty class of ordinals, a member m that is least for
   membership is contained in every other member. Its intersection is m. *)
local
  open GlobVar ThmWithPrf SeqKit
  val s = EVar vS and z = EVar vz
  val inter = EInject (CHInter s)
  val sub = Sub s on
  val nonempty = Ex vz (In z s)
  val base = [nonempty,sub]
  val least = use (use (allE lem_nonempty_ordinal_subclass_has_least_element [s])
                       (hyp base sub)) (hyp base nonempty)
  val mv = DefGen.fresh_var ()
  val m = EVar mv
  val member = exE_as mv least (fn found =>
    let val g = found :: base
        val fact = hyp g found
        val mInS = andE1 fact
        val gz = In z inter :: g
        val interAtZ = elem def_unary_intersection_cert [s] z
        val inMembers = andE2 (fwd interAtZ (hyp gz (In z inter)))
        val intoM = subI inter m vz (use (allE inMembers [m]) (lift gz mInS))
        val gm = In z m :: g
        val (v,_) = case concl interAtZ of
            EInject (HP (TpIff (_,EInject (HP (TpConj [_,quantified]))))) => dest_fora quantified
          | _ => err "intersection guard"
        val a = EVar v
        val ga = In a s :: gm
        val aOn = subE (hyp ga sub) (hyp ga (In a s))
        val aOrd = use (allE thm_in_on_to_ordinal [a]) aOn
        val transA = fwd (unf def_transitive_class_cert [a]) (andE1 (fwd (unf def_ordinal_class_cert [a]) aOrd))
        val order = use (allE (andE2 fact) [a]) (hyp ga (In a s))
        val ge = Eq m a :: ga and gl = In m a :: ga
        val inA = orE order
          (rw (hyp ge (Eq m a)) (In z a) (hyp ge (In z m)))
          (subE (use (allE transA [m]) (hyp gl (In m a))) (hyp gl (In z m)))
        val intoInter = subI m inter vz (bwd interAtZ (andI (in_set (hyp gm (In z m))) (allI v (impI inA))))
    in rw (eqI intoInter intoM) (In inter s) mInS end)
in
  val lem_nonempty_ordinal_subclass_contains_intersection =
    DefGen.verify "lem_nonempty_ordinal_subclass_contains_intersection" (allI vS (impI (impI member)))
end;
