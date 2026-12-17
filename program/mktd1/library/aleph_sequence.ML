(* The alephs as a sequence, GitLab #8253.

   AlephSequence(A):  for every ordinal b,  A(b) = omega u U{SuccCard(A(c)) | c in b},
   written with members, so that no name for the family is needed.

   thm_aleph_sequence_exists:     some A is an aleph sequence (iterate SuccCard from omega).
   thm_aleph_is_cardinal:         A(b) is a cardinal in On and includes omega.
   thm_aleph_strictly_increasing: c in b  -->  A(c) in A(b).
   thm_infinite_cardinal_is_aleph: every cardinal in On that includes omega is A(b) for some b in On.
   The last one is an induction on b: if K in A(b), then K in SuccCard(A(c)) for some c in b, so
   K c= A(c), and either K = A(c) or K in A(c).  Every a is a subclass of A(a), so K in A(succ K). *)
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
in
  fun eAlephSequence A = predSymbol ("AlephSequence",[A])
  val def_aleph_sequence_cert = KernelDefinitions.new_pred_definition {
    name = "def_aleph_sequence", params = [vF], extra_bound = [vb,vz,vc],
    lhs = fn [A] => eAlephSequence A | _ => raise (excErr "AlephSequence arity"),
    rhs = fn [A] => (fn [b,z,c] =>
        Fa b (Impl (In (EVar b) on) (Fa z (Iff (In (EVar z) (app A (EVar b)))
          (Or (In (EVar z) om) (Ex c (And (In (EVar c) (EVar b)) (In (EVar z) (eSuccCard (app A (EVar c))))))))))
      | _ => raise (excErr "AlephSequence binders"))
      | _ => raise (excErr "AlephSequence argument") }
end;

local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
  val subject = OrdinalArithmeticKit.subject
  val S = eSuccCard
  fun at th m = lift (gl_of m) th
  val leTrans = CardinalKit.leTrans and leSub = CardinalKit.leSub and leRefl = CardinalKit.leRefl
  val isCard = CardinalKit.isCard
  fun law names prove =
    let val vs = map (fn _ => DefGen.fresh_var ()) names
    in renamed names (List.foldr (fn (v,t) => allI v t) (prove (map EVar vs)) vs) end
  fun suppose gl h k = impI (k (hyp (h :: gl) h))

  (* ---- cardinals in On ---- *)
  fun own K cardK = fwd (freshAll thm_cardinal_iff_own_cardinality [K]) cardK          (* |K| = K *)
  fun sizeSub xy =                                                  (* X <~ Y  ==>  |X| c= |Y| *)
    let val (x,y) = CardinalKit.leParts xy in fwd (freshAll thm_class_le_iff_cardinality_sub [x,y]) xy end
  (* a in On  ==>  |a| c= a:  a itself is an ordinal into which a injects *)
  fun cardSub onA =
    let
      val a = subject onA
      val v = DefGen.fresh_var ()
      val x = EVar v
      val c = EInject (CHCard a)
      val g = In x c :: gl_of onA
      val m = hyp g (In x c)
      val df = unf def_cardinality_cert [a]
      val inter = case #2 (dest_eq (concl df)) of EInject h => #2 (valOf (destCHBinInter h)) | _ => err "cardinality"
      val parts = fwd (freshAll thm_in_bininter_iff [on,inter,x]) (rw (lift g df) (In x (#2 (dest_eq (concl df)))) m)
      val K = case inter of EInject h => valOf (destCHInter h) | _ => err "intersection"
      val above = bwd (kappa_iff K a) (andI (at (in_set onA) m) (andI (at onA m) (leRefl g a)))
      val every = andE2 (fwd (elem def_unary_intersection_cert [K] x) (andE2 parts))
    in subI c a v (use (allE every [a]) above) end
  (* K a cardinal, x in K, x in On, K <~ x  ==>  Bot *)
  fun noSmaller K cardK xIn onX small =
    let val g = gl_of small
        val sub = rw (lift g (own K cardK)) (Sub K (EInject (CHCard (subject xIn)))) (sizeSub small)
    in absurdSelf (into (cardSub (lift g onX)) (into sub (lift g xIn))) end
  (* cardinals K, L with K <~ L  ==>  K c= L *)
  fun cardinalSub (K,cardK) (L,cardL) small =
    let val g = gl_of small
        val s1 = rw (lift g (own K cardK)) (Sub K (EInject (CHCard L))) (sizeSub small)
    in rw (lift g (own L cardL)) (Sub K L) s1 end
  (* a in On  ==>  a in SuccCard(a) *)
  fun inNext onA =
    let val a = subject onA
    in bwd (elem def_successor_cardinal_cert [a] a) (andI (in_set onA) (andI onA (leRefl (gl_of onA) a))) end
  fun nextParts X m = andE2 (fwd (elem def_successor_cardinal_cert [X] (subject m)) m)   (* a in On /\ a <~ X *)

  (* ---- the members of A(b), for seq : AlephSequence(A) and onB : b in On ---- *)
  fun rule A seq onB z =
    allE (use (allE (fwd (unf def_aleph_sequence_cert [A]) (at seq onB)) [subject onB]) onB) [z]
  fun elim A seq onB m inOmega inStep =
    let val either = fwd (rule A (at seq m) (at onB m) (subject m)) m
        val (l,r) = dest_or (concl either)
        val g = gl_of m
    in orE either (inOmega (hyp (l :: g) l))
         (choose (hyp (r :: g) r) (fn c => fn info => inStep c (andE1 info) (andE2 info))) end
  fun cases2 iff = dest_or (rhsOf iff)
  fun fromOmega A seq onB m =
    let val iff = rule A (at seq m) (at onB m) (subject m) in bwd iff (orI1 (#2 (cases2 iff)) m) end
  fun fromStep A seq onB cIn m =
    let val iff = rule A (at seq m) (at onB m) (subject m)
        val (l,r) = cases2 iff
    in bwd iff (orI2 l (exI r (subject cIn) (andI (at cIn m) m))) end
  fun stepSub A seq onB cIn =                                  (* c in b  ==>  SuccCard(A(c)) c= A(b) *)
    let val v = DefGen.fresh_var ()
        val X = S (app A (subject cIn))
        val h = In (EVar v) X
    in subI X (app A (subject onB)) v (fromStep A seq onB cIn (hyp (h :: gl_of cIn) h)) end
  fun omegaSub A seq onB =
    let val v = DefGen.fresh_var () val h = In (EVar v) om
    in subI om (app A (subject onB)) v (fromOmega A seq onB (hyp (h :: gl_of onB) h)) end

  (* A(b) in On, by induction on b *)
  val lem_aleph_in_on = DefGen.verify "lem_aleph_in_on" (law [vF] (fn [A] =>
    suppose [] (eAlephSequence A) (fn seq =>
      let
        val tv = DefGen.fresh_var ()
        fun step onB earlier =
          let
            val g = gl_of onB
            val b = subject onB
            fun next c = S (app A c)
            val K = TermRangeKit.rangeClass b next
            fun nextOn cIn = use (freshAll thm_successor_cardinal_in_on [app A (subject cIn)]) (in_set (earlier cIn))
            val setK = TermRangeKit.rangeSet (in_set onB) K next
            val kv = DefGen.fresh_var ()
            val mk = hyp (In (EVar kv) K :: g) (In (EVar kv) K)
            val inOnK = subI K on kv (choose (TermRangeKit.unpack K mk) (fn c => fn info =>
              rw (andE2 info) (In (EVar kv) on) (nextOn (andE1 info))))
            val unionOn = use (freshAll lem_union_of_ordinal_set_in_on [K]) (andI setK inOnK)
            val total = use (freshAll lem_ordinal_binary_union [om,cup K]) (both (lift g omOn) unionOn)
            fun there m = elim A seq onB m (inLeft (cup K)) (fn _ => fn cIn => fn zIn =>
              inRight om (unionIntro (TermRangeKit.valueInRange K (in_set (nextOn cIn)) cIn) zIn))
            fun back m = binCases (om,cup K) m (fromOmega A seq onB) (fn r =>
              unionElim r (fn y => fn info => choose (TermRangeKit.unpack K (andE1 info)) (fn c => fn cInfo =>
                fromStep A seq onB (andE1 cInfo)
                  (rw (eqSym (andE2 cInfo)) (In (subject m) (next c)) (at (andE2 info) cInfo)))))
          in rw (eqSym (extensional g (app A b) (binCup (om,cup K)) there back)) (In (app A b) on) total end
      in allI vb (allE (ordinalInduction (gl_of seq) tv (fn t => In (app A t) on) step) [EVar vb]) end)
    | _ => err "lem_aleph_in_on"))
  fun alephOn A seq onB = use (allE (use (freshAll lem_aleph_in_on [A]) (at seq onB)) [subject onB]) onB
in
  val thm_aleph_strictly_increasing = DefGen.verify "thm_aleph_strictly_increasing" (law [vF,vb,vc] (fn [A,b,c] =>
    suppose [] (eAlephSequence A) (fn seq => suppose (gl_of seq) (In b on) (fn onB => suppose (gl_of onB) (In c b) (fn cIn =>
      fromStep A seq onB cIn (inNext (alephOn A seq (inOn cIn (at onB cIn))))))) | _ => err "aleph increasing"))

  val thm_aleph_is_cardinal = DefGen.verify "thm_aleph_is_cardinal" (law [vF,vb] (fn [A,b] =>
    suppose [] (eAlephSequence A) (fn seq => suppose (gl_of seq) (In b on) (fn onB =>
      let
        val g = gl_of onB
        val L = app A b
        val onL = alephOn A seq onB
        val C = EInject (CHCard L)
        val onC = use (freshAll thm_set_cardinality_in_on [L]) (in_set onL)
        val goal = Eq C L
        val large = freshAll lem_class_injects_into_cardinality [L]                  (* L <~ |L| *)
        val omL = omegaSub A seq onB
        val same = subCases onC onL (cardSub onL)
          (fn less => elim A seq onB less
            (fn inOm => botE (noSmaller om thm_3_65_omega_cardinal inOm (omToOn inOm)
                               (leTrans (leSub (at omL inOm)) (at large inOm))) goal)
            (fn c => fn cIn => fn m =>
              let
                val X = app A c
                val onX = alephOn A seq (inOn cIn (at onB cIn))
                val small = leTrans (leSub (stepSub A seq onB cIn)) (leTrans (at large m) (andE2 (nextParts X m)))
              in botE (noSmaller (S X) (freshAll thm_successor_cardinal_is_cardinal [X]) (inNext onX) onX small) goal end))
          (fn e => e)
      in andI (andI onL (bwd (freshAll thm_cardinal_iff_own_cardinality [L]) same)) omL end)) | _ => err "aleph cardinal"))

  val thm_infinite_cardinal_is_aleph = DefGen.verify "thm_infinite_cardinal_is_aleph" (law [vF,vK] (fn [A,K] =>
    suppose [] (eAlephSequence A) (fn seq => suppose (gl_of seq) (And (And (In K on) (isCard K)) (Sub om K)) (fn hK =>
      let
        val g = gl_of hK
        val onK = andE1 (andE1 hK) and cardK = andE2 (andE1 hK) and omK = andE2 hK
        val seq = lift g seq
        fun cardAleph onB = andE2 (andE1 (use (use (freshAll thm_aleph_is_cardinal [A,subject onB]) (at seq onB)) onB))
        val found = Ex vb (And (In (EVar vb) on) (Eq K (app A (EVar vb))))
        val tv = DefGen.fresh_var () and sv = DefGen.fresh_var ()
        (* if K in A(b) then K is an earlier value *)
        val search = ordinalInduction g tv (fn t => Impl (In K (app A t)) found) (fn onB => fn earlier =>
          suppose (gl_of onB) (In K (app A (subject onB))) (fn m =>
            elim A seq onB m
              (fn inOm => botE (absurdSelf (into (at omK inOm) inOm)) found)
              (fn c => fn cIn => fn next =>
                let
                  val onc = inOn cIn (at onB cIn)
                  val X = app A c
                  val sub = cardinalSub (K,at cardK next) (X,at (cardAleph onc) next) (andE2 (nextParts X next))
                in subCases (at onK next) (at (alephOn A seq onc) next) sub
                     (fn less => use (at (earlier cIn) less) less)
                     (fn e => exI found c (andI (at onc e) e)) end)))
        (* a c= A(a) *)
        val grows = ordinalInduction g sv (fn t => Sub t (app A t)) (fn onB => fn earlier =>
          let val v = DefGen.fresh_var ()
              val b = subject onB
              val m = hyp (In (EVar v) b :: gl_of onB) (In (EVar v) b)
              val onc = inOn m (at onB m)
              val up = use (use (use (freshAll thm_aleph_strictly_increasing [A,b,EVar v]) (at seq m)) (at onB m)) m
          in subI b (app A b) v (subIn onc (alephOn A seq (at onB m)) (earlier m) up) end)
        val onNext = succOn onK
        val inside' = into (use (allE grows [succ K]) onNext) (selfInSucc (in_set onK))
      in use (use (allE search [succ K]) onNext) inside' end)) | _ => err "aleph surjective"))

  val thm_aleph_sequence_exists =
    let
      val {graph,value,...} = classFunctionGraph [] on S
        (fn m => in_set (use (freshAll thm_successor_cardinal_in_on [subject m]) (in_set m)))
      fun nextOn m = use (freshAll thm_successor_cardinal_in_on [subject m]) (in_set m)
      val xv = DefGen.fresh_var ()
      val mapOn = allI xv (impI (let val m = hyp [In (EVar xv) on] (In (EVar xv) on)
        in rw (eqSym (value m)) (In (app graph (EVar xv)) on) (nextOn m) end))
      val J = iteration (graph,om)
      val closed = allE (EqSubst.freshen thm_ordinal_iteration_in_on) [graph,om]
      val (_,r) = dest_impl (concl closed)
      val (hMap,_) = dest_impl r
      val (mv,_) = dest_fora hMap
      val onJ = use (use closed omOn) (allI mv (allE mapOn [EVar mv]))
      val core = OrdinalIterationLaws.solutionFacts (use (freshAll thm_ordinal_iteration_solution [graph,om]) (in_set omOn))
      val goal = unf def_aleph_sequence_cert [J]
      val (bv,_) = dest_fora (rhsOf goal)
      val all = generalize bv (fn b => suppose [] (In b on) (fn onB =>
        let
          val g = gl_of onB
          val eq = OrdinalIterationLaws.equationAt core onB
          val K = OrdinalIterationLaws.familyOf eq
          val zv = vz
        in generalize zv (fn z =>
          let
            val cv = vc
            val step = Ex cv (And (In (EVar cv) b) (In z (S (app J (EVar cv)))))
            fun valueAt cIn = value (use (allE (at onJ cIn) [subject cIn]) (inOn cIn (at onB cIn)))
            val ahead = suppose g (In z (app J b)) (fn m =>
              binCases (om,cup K) (rw (at eq m) (In z (binCup (om,cup K))) m)
                (fn l => orI1 step l)
                (fn r => OrdinalIterationLaws.famElim K (graph,J) r (fn c => fn cIn => fn zIn => fn _ =>
                  orI2 (In z om) (exI step c (andI (at cIn zIn) (rw (at (valueAt cIn) zIn) (In z (S (app J c))) zIn))))))
            val back = suppose g (Or (In z om) step) (fn h =>
              let
                val gh = gl_of h
                val total = orE h (inLeft (cup K) (hyp (In z om :: gh) (In z om)))
                  (choose (hyp (step :: gh) step) (fn c => fn info =>
                    let
                      val cIn = andE1 info
                      val e = eqSym (valueAt cIn)
                      val zIn = rw e (In z (app graph (app J c))) (andE2 info)
                      val set = rw e (Set (app graph (app J c)))
                        (in_set (nextOn (use (allE (at onJ cIn) [c]) (inOn cIn (at onB cIn)))))
                    in inRight om (OrdinalIterationLaws.famIntro K (graph,J) cIn zIn set) end))
              in rw (eqSym (at eq h)) (In z (app J b)) total end)
          in DefGen.iff_intro ahead back end) end))
    in DefGen.verify "thm_aleph_sequence_exists" (exI (Ex vF (eAlephSequence (EVar vF))) J (bwd goal all)) end
end;

fun aleph_sequence_def_entry_fm () = KernelDefinitions.def_formula def_aleph_sequence_cert;
