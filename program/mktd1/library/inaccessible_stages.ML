(* The stage of the cumulative hierarchy at a strongly inaccessible cardinal is a universe, GitLab #8253.

   isInaccessible(k):  k is a cardinal in ON with omega in k, P(a) < k for every a in k (strong limit),
     and U(B) in k for every B c= k with B < k (regular).

   lem_inaccessible_stage_smaller:  a in k  -->  V(a) < k, by induction on a:  V(a) is the union of the
     classes P(V(c)) with c in a.  Their cardinals form a subclass of k that is not larger than a, so its
     union s is in k, and V(a) injects into the larger of s, a and omega (thm_infinite_union_bound).
   thm_inaccessible_stage_is_class_universe:  V(k) is transitive and closed under pairs, power classes
     and unions of families indexed by its members, hence a universe (thm_class_universe_iff_grothendieck).
     For the last closure, a family indexed by i in V(k) has fewer than k ranks, so they have a bound in k.
   thm_class_universe_cardinality_inaccessible:  |U| is inaccessible for every universe U that is a set. *)
use "mktd1/theories/cardinal_regular.mktd1";
use "mktd1/theories/universe_height.mktd1";
use "mktd1/library/ordinal_arithmetic_steps.ML";
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  fun eInaccessible k = EInject (HP (TpSymbol ("isInaccessible",false,[lo k])))
  val def_inaccessible_cert = PedestalDefinitions.new_pred_definition {
    name = "def_inaccessible", params = [vK], extra_bound = [va,vB],
    lhs = fn [k] => eInaccessible k | _ => err "isInaccessible arity",
    rhs = fn [k] => (fn [a,B] =>
        And (And (And (In k on) (isCard k)) (In om k))
          (And (Fa a (Impl (In (EVar a) k) (lt (Power (EVar a)) k)))
               (Fa B (Impl (Sub (EVar B) k) (Impl (lt (EVar B) k) (In (EInject (CHUnion (EVar B))) k)))))
      | _ => err "isInaccessible binders") | _ => err "isInaccessible argument"
  }
end;

(* Members of the stages V(a) = VStageGraph(a), also used by mktd1/library/syntax_codes.ML. *)
structure StageMemberKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit
  val V = eVStageGraph
  val subject = OrdinalArithmeticKit.subject
in
  fun stage a = app V a
  fun stageLaw m = lawAt V (at (Mktd1Reader.theorem "thm_von_neumann_stage_graph_laws") m) (ordOf m)
  fun stageSet m = use (allE (Mktd1Reader.theorem "lem_von_neumann_stage_set") [subject m]) m
  val thm_subclass_of_earlier_stage = lawUnder "thm_subclass_of_earlier_stage" [va,vb,vx]
    (fn [a,b,x] => [In a on,In b a,Sub x (stage b),EInject (HPSet x)] | _ => err "stage")
    (fn _ => (fn [onA,bIn,sub,setX] =>
        stageIntro (stageLaw onA) bIn (powIntro sub setX) (powSet (stageSet (inOn bIn onA)))
      | _ => err "stage"))
  (* bIn : b in a,  onA : a in ON,  sub : x c= V(b),  setX  ==>  x in V(a) *)
  fun enter onA bIn sub setX =
    citeLaw thm_subclass_of_earlier_stage [subject onA,subject bIn,#1 (dest_sub (concl sub))] [onA,bIn,sub,setX]
  fun leave onA m k = stageElim (stageLaw (at onA m)) m (fn b => fn bIn => fn xP => fn _ => k b bIn (powSub xP))
  val thm_von_neumann_stage_monotone = lawUnder "thm_von_neumann_stage_monotone" [va,vb]
    (fn [a,b] => [In a on,In b on,Sub a b] | _ => err "stage")
    (fn [a,b] => (fn [onA,onB,sub] =>
        let val v = DefGen.fresh_var ()
            val h = In (EVar v) (stage a)
            val m = hyp (h :: gl_of sub) h
        in subI (stage a) (stage b) v
             (leave onA m (fn _ => fn bIn => fn xb => enter onB (into sub bIn) xb (at (in_set m) xb))) end
      | _ => err "stage") | _ => err "stage")
  (* onA, onB, sub : a c= b  ==>  V(a) c= V(b) *)
  fun monotone onA onB sub = citeLaw thm_von_neumann_stage_monotone [subject onA,subject onB] [onA,onB,sub]
end
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit OrdinalIterationKit StageMemberKit
  val subject = OrdinalArithmeticKit.subject and subIn = OrdinalArithmeticKit.subIn
  val omOn = OrdinalArithmeticKit.omOn
  val rangeClass = TermRangeKit.rangeClass and unpack = TermRangeKit.unpack
  fun rank x = app eSetRankGraph x
  fun dest_le th = leParts th

  fun own K cardK = fwd (allE thm_cardinal_iff_own_cardinality [K]) cardK          (* |K| = K *)
  fun notLe (X,Y) less = fwd (unf def_card_less_cert [X,Y]) less                        (* X < Y  ==>  not Y <~ X *)
  val thm_less_or_equal_then_less = lawUnder "thm_less_or_equal_then_less" [vX,vY,vK]
    (fn [X,Y,K] => [le X Y,lt Y K] | _ => err "less")
    (fn [X,Y,K] => (fn [small,less] =>
        let val gh = le K X :: gl_of small
        in bwd (unf def_card_less_cert [X,K])
             (negI (negE (lift gh (notLe (Y,K) less)) (leTrans (hyp gh (le K X)) (lift gh small)))) end
      | _ => err "less") | _ => err "less")
  (* small : X <~ Y,  less : Y < K  ==>  X < K *)
  fun smaller small (K,less) =
    let val (X,Y) = dest_le small in citeLaw thm_less_or_equal_then_less [X,Y,K] [small,less] end
  val thm_member_of_cardinal_is_smaller = lawUnder "thm_member_of_cardinal_is_smaller" [vK,va]
    (fn [k,a] => [In k on,isCard k,In a k] | _ => err "cardinal")
    (fn [k,a] => (fn [onK,cardK,m] =>
        let val h = le k a
            val gh = h :: gl_of m
            val mh = lift gh m
            val s1 = fwd (allE thm_class_le_iff_cardinality_sub [k,a]) (hyp gh h)
            val s2 = rw (lift gh (own k cardK)) (Sub k (CCard a)) s1
            val s3 = use (allE (Mktd1Reader.theorem "lem_ordinal_cardinality_sub") [a]) (inOn mh (lift gh onK))
        in bwd (unf def_card_less_cert [a,k]) (negI (absurdSelf (into s3 (into s2 mh)))) end
      | _ => err "cardinal") | _ => err "cardinal")
  (* {f(v) | v in D} <~ D: global choice takes a preimage *)
  fun rangeSmall g D f =
    let
      val K = rangeClass D f
      val bv = DefGen.fresh_var ()
      fun pred u = ClassBound bv (And (In (EVar bv) D) (Eq (f (EVar bv)) u))
      fun inv u = CEps (pred u)
      fun fact u m = epsFact (pred u) (unpack K m)
    in (K, CardinalMaps.injection g K D inv (fn u => fn m => andE1 (fact u m))
         (fn u => fn v => fn mu => fn mv => fn same =>
            let val fu = andE2 (fact u mu) and fv = andE2 (fact v mv)
                val moved = transport (fn w => Eq (f w) u) same (in_set (andE1 (fact u mu))) fu
            in eqTrans (eqSym moved) fv end)) end

  (* the facts of th : isInaccessible(k) *)
  fun facts k th =
    let
      val info = fwd (unf def_inaccessible_cert [k]) th
      val first = andE1 info and laws = andE2 info
      val onK = andE1 (andE1 first) and cardK = andE2 (andE1 first) and omIn = andE2 first
      fun power m = use (allE (at (andE1 laws) m) [subject m]) m
      fun sup sub less = use (use (allE (at (andE2 laws) less) [#1 (dest_sub (concl sub))]) (at sub less)) less
      fun below m = inOn m (at onK m)
      fun inK m n = into (inside (at n m) (at onK m)) m                                 (* m : a in b, n : b in k *)
      (* m : a in k  ==>  a < k *)
      fun memberSmaller m = citeLaw thm_member_of_cardinal_is_smaller [k,subject m] [at onK m,at cardK m,m]
      (* less : X < k  ==>  |X| in k *)
      fun cardIn less =
        let val X = case concl less of EInject h => #1 (valOf (destHPLess h)) | _ => err "less"
        in rw (at (own k cardK) less) (In (CCard X) k)
             (fwd (allE thm_class_less_iff_cardinality_member [X,k]) less) end
    in {inaccessible = th, onK = onK, omIn = omIn, power = power, sup = sup, below = below, inK = inK,
        memberSmaller = memberSmaller, cardIn = cardIn} end

  (* a, b in k  ==>  a u b in k: it is the larger of the two *)
  val lem_inaccessible_has_unions = lawUnder "lem_inaccessible_has_unions" [vK,va,vb]
    (fn [k,a,b] => [eInaccessible k,In a k,In b k] | _ => err "inaccessible")
    (fn [k,a,b] => (fn [th,ma,mb] =>
        let
          val ff = facts k th
          val C = binCup (a,b)
          val onA = #below ff ma and onB = #below ff mb
          fun right sub = extensional (gl_of sub) C b (fn m => binCases (a,b) m (fn l => into sub l) (fn r => r)) (inRight a)
          fun left sub = extensional (gl_of sub) C a (fn m => binCases (a,b) m (fn l => l) (fn r => into sub r)) (inLeft b)
          fun take m eq = rw (eqSym eq) (In C k) (at m eq)
        in byCases (trichotomy onA onB)
             (fn lt => take mb (right (inside lt (at onB lt))))
             (fn e => take mb (right (eq_sub1 e)))
             (fn gt => take ma (left (inside gt (at onA gt)))) end
      | _ => err "inaccessible") | _ => err "inaccessible")
  fun join ff ma mb =
    let val (a,k) = dest_in (concl ma)
    in citeLaw lem_inaccessible_has_unions [k,a,subject mb] [#inaccessible ff,ma,mb] end
  (* b in k  ==>  succ b in k:  otherwise succ b = k, and succ b c= P(b) *)
  val lem_inaccessible_has_successors = lawUnder "lem_inaccessible_has_successors" [vK,vb]
    (fn [k,b] => [eInaccessible k,In b k] | _ => err "inaccessible")
    (fn [k,b] => (fn [th,m] =>
        let
          val ff = facts k th
          val onK = #onK ff
          val g = gl_of m
          val onB = #below ff m
          val S = succ b
          val onS = succOn onB
          val v = DefGen.fresh_var ()
          val h = hyp (In (EVar v) S :: g) (In (EVar v) S)
          val sub = subI S (Power b) v (succCases b h
            (fn l => powIntro (inside l (at onB l)) (in_set l))
            (fn e => powIntro (eq_sub1 e) (in_set (at h e))))
          val less = smaller (leSub sub) (k,#power ff m)
          fun tooLarge sub' = botE (negE (notLe (S,k) (at less sub')) (leSub sub')) (In S k)
        in byCases (trichotomy onS (at onK m)) (fn l => l)
             (fn e => tooLarge (eq_sub2 e)) (fn gt => tooLarge (inside gt (at onS gt))) end
      | _ => err "inaccessible") | _ => err "inaccessible")
in
  val lem_inaccessible_stage_smaller = law1 "lem_inaccessible_stage_smaller" vK (fn k =>
    suppose [] (eInaccessible k) (fn th =>
      let
        val ff = facts k th
        val tv = DefGen.fresh_var ()
        fun step onB earlier = suppose (gl_of onB) (In (subject onB) k) (fn bIn =>
          let
            val g = gl_of bIn
            val b = subject bIn
            fun P c = Power (stage c)
            fun size c = CCard (P c)
            fun small cIn =                                                         (* c in b  ==>  P(V(c)) < k *)
              let
                val less = use (at (earlier cIn) cIn) (#inK ff cIn bIn)
                val X = stage (subject cIn)
                val up = use (allE (Mktd1Reader.theorem "thm_power_class_monotone") [X,CCard X])
                             (at (allE lem_class_injects_into_cardinality [X]) cIn)
              in smaller up (k,#power ff (#cardIn ff less)) end
            val (C,few) = rangeSmall g b size
            val uv = DefGen.fresh_var ()
            val subC = subI C k uv (choose (unpack C (hyp (In (EVar uv) C :: g) (In (EVar uv) C))) (fn _ => fn info =>
              rw (andE2 info) (In (EVar uv) k) (#cardIn ff (small (andE1 info)))))
            val bound = #sup ff subC (smaller few (k,#memberSmaller ff bIn))
            val rest = join ff bIn (at (#omIn ff) bIn)
            val large = join ff bound rest
            val L = subject large
            val sup = cup C and tail = subject rest
            fun inL sub = subTrans sub (subI tail L uv (inRight sup (hyp (In (EVar uv) tail :: gl_of sub) (In (EVar uv) tail))))
            fun piece A move = subI A tail uv (move (hyp (In (EVar uv) A :: g) (In (EVar uv) A)))
            val (K,kFew) = rangeSmall g b P
            val kL = leTrans kFew (leSub (inL (piece b (inLeft om))))
            val omL = leSub (inL (piece om (inRight b)))
            val each = generalize vx (fn x => suppose g (In x K) (fn m =>
              choose (unpack K m) (fn c => fn info =>
                let
                  val cIn = andE1 info
                  val gi = gl_of info
                  val inC = TermRangeKit.valueInRange C (in_set (#cardIn ff (small cIn))) cIn
                  val sv = DefGen.fresh_var ()
                  val h = In (EVar sv) (size c)
                  val sub = subI (size c) L sv (inLeft tail (unionIntro inC (hyp (h :: gi) h)))
                  val le1 = leTrans (at (allE lem_class_injects_into_cardinality [P c]) info) (leSub sub)
                in rw (andE2 info) (le x L) le1 end)))
            val union = use (use (use (allE (Mktd1Reader.theorem "thm_infinite_union_bound") [L,K]) omL) kL) each
            val xv = DefGen.fresh_var ()
            val cover = subI (stage b) (cup K) xv
              (stageElim (stageLaw (at onB (hyp (In (EVar xv) (stage b) :: g) (In (EVar xv) (stage b)))))
                (hyp (In (EVar xv) (stage b) :: g) (In (EVar xv) (stage b)))
                (fn _ => fn cIn => fn xP => fn pSet => unionIntro (TermRangeKit.valueInRange K pSet cIn) xP))
          in smaller (leTrans (leSub cover) union) (k,#memberSmaller ff large) end)
        val all = ordinalInduction (gl_of th) tv (fn t => Impl (In t k) (lt (stage t) k)) step
      in generalize va (fn a => suppose (gl_of th) (In a k) (fn m => use (use (allE (at all m) [a]) (#below ff m)) m)) end))

  (* every ordinal is a subclass of its stage *)
  val lem_ordinal_sub_stage = DefGen.verify "lem_ordinal_sub_stage"
    (let val tv = DefGen.fresh_var ()
         val all = ordinalInduction [] tv (fn t => Sub t (stage t)) (fn onB => fn earlier =>
           let val v = DefGen.fresh_var ()
               val m = hyp (In (EVar v) (subject onB) :: gl_of onB) (In (EVar v) (subject onB))
           in subI (subject onB) (stage (subject onB)) v (enter (at onB m) m (earlier m) (in_set m)) end)
     in generalize va (fn a => allE all [a]) end)

  val thm_inaccessible_stage_is_class_universe = law1 "thm_inaccessible_stage_is_class_universe" vK (fn k =>
    suppose [] (eInaccessible k) (fn th =>
      let
        val ff = facts k th
        val g0 = gl_of th
        val U = stage k
        val onK = #onK ff
        fun next m = citeLaw lem_inaccessible_has_successors [k,subject m] [th,m]
        fun out m k' = leave onK m k'
        fun put bIn sub setX = enter onK bIn sub setX
        val transitive = bwd (unf def_transitive_class_cert [U])
          (let val (bv,_) = dest_fora (rhsOf (unf def_transitive_class_cert [U]))
           in generalize bv (fn x => suppose g0 (In x U) (fn m =>
                out m (fn _ => fn bIn => fn xb =>
                  subTrans xb (monotone (#below ff bIn) (at onK xb) (inside (at bIn xb) (at onK xb)))))) end)
        val powerRule = unf def_powerful_class_cert [U]
        val powerful = bwd powerRule (generalize (#1 (dest_fora (rhsOf powerRule))) (fn x => suppose g0 (In x U) (fn m =>
          out m (fn _ => fn bIn => fn xb =>
            let
              val g = gl_of xb
              val bIn = lift g bIn
              val nextIn = next bIn
              val v = DefGen.fresh_var ()
              val z = hyp (In (EVar v) (Power x) :: g) (In (EVar v) (Power x))
              val sub = subI (Power x) (stage (subject nextIn)) v
                (enter (#below ff (at nextIn z)) (selfInSucc (in_set (at bIn z)))
                   (subTrans (powSub z) (at xb z)) (in_set z))
            in put nextIn sub (powSet (in_set (at m xb))) end))))
        val pairRule = unf def_pairful_class_cert [U]
        val (pa,pRest) = dest_fora (rhsOf pairRule)
        val (pb,_) = dest_fora pRest
        val pairful = bwd pairRule (generalize pa (fn x => generalize pb (fn y => suppose g0 (And (In x U) (In y U)) (fn h =>
          out (andE1 h) (fn _ => fn bIn => fn xb => out (at (andE2 h) xb) (fn _ => fn cIn => fn yc =>
            let
              val g = gl_of yc
              val bIn = lift g bIn and cIn = lift g cIn and xb = lift g xb and h = lift g h
              val both' = join ff bIn cIn
              val d = subject both'
              val b = subject bIn and c = subject cIn
              val v = DefGen.fresh_var ()
              fun widen A move = subI A d v (move (hyp (In (EVar v) A :: g) (In (EVar v) A)))
              val xd = subTrans xb (monotone (#below ff bIn) (#below ff both') (widen b (inLeft c)))
              val yd = subTrans yc (monotone (#below ff cIn) (#below ff both') (widen c (inRight b)))
              val nextIn = next both'
              val S = stage (subject nextIn)
              fun inS sub m = enter (#below ff nextIn) (selfInSucc (in_set both')) sub (in_set m)
              val xS = inS xd (andE1 h) and yS = inS yd (andE2 h)
              val p = hyp (In (EVar v) (up (x,y)) :: g) (In (EVar v) (up (x,y)))
              val either = andE2 (fwd (elem def_upair_cert [x,y] (EVar v)) p)
              val (l,r) = dest_or (concl either)
              fun case' e m = let val he = hyp (e :: gl_of p) e in rw (eqSym he) (In (EVar v) S) (at m he) end
              val sub = subI (up (x,y)) S v (orE either (case' l xS) (case' r yS))
            in put nextIn sub (andE1 (use (allE (Mktd1Reader.theorem "thm_unordered_set_pair") [x,y]) (andI (in_set (andE1 h)) (in_set (andE2 h))))) end))))))
        val closedRule = unf def_indexed_union_closed_cert [U]
        val (iv,iRest) = dest_fora (rhsOf closedRule)
        val (fv,_) = dest_fora iRest
        val closed = bwd closedRule (generalize iv (fn I => generalize fv (fn f =>
          let val J = EInject (CHImage (f,I))
          in suppose g0 (And (In I U) (And (EInject (HPClassFunc f)) (And (Sub I (dom f)) (Sub J U)))) (fn h =>
            let
              val iU = andE1 h and cf = andE1 (andE2 h) and inDom = andE1 (andE2 (andE2 h)) and values = andE2 (andE2 (andE2 h))
            in out iU (fn _ => fn bIn => fn ib =>
              let
                val g = gl_of ib
                val lessStage = use (allE (use (allE lem_inaccessible_stage_smaller [k]) (at th ib)) [subject bIn]) (lift g bIn)
                val lessI = smaller (leSub ib) (k,lessStage)
                fun height i = rank (app f i)
                val (C,few) = rangeSmall g I height
                fun value iIn =                                                     (* i in I  ==>  f(i) in J *)
                  let
                    val i = subject iIn
                    val t = app f i
                    val rule = elem def_relational_image_cert [f,I] t
                    val ex = #2 (dest_and (rhsOf rule))
                  in bwd rule (andI (valueIsSet f (at cf iIn) (into inDom iIn))
                       (exI ex i (andI iIn (eqRefl (gl_of iIn) t)))) end
                fun least m = use (allE (Mktd1Reader.theorem "thm_set_rank_is_least_stage") [subject m]) (in_set m)
                fun heightIn iIn =
                  let val m = into values (value iIn) val l = least m
                  in out m (fn c => fn cIn => fn yc =>
                       let val gc = gl_of yc val l = lift gc l val cIn = lift gc cIn
                       in subIn (andE1 (andE1 l)) (at onK yc)
                            (use (allE (andE2 l) [c]) (andI (#below ff cIn) yc)) cIn end) end
                val uv = DefGen.fresh_var ()
                val mC = hyp (In (EVar uv) C :: g) (In (EVar uv) C)
                val subC = subI C k uv (choose (unpack C mC) (fn _ => fn info =>
                  rw (andE2 info) (In (EVar uv) k) (heightIn (andE1 info))))
                val bound = #sup ff subC (smaller few (k,lessI))
                val top = subject bound
                val zv = DefGen.fresh_var ()
                val z = EVar zv
                val mz = hyp (In z (cup J) :: g) (In z (cup J))
                val sub = subI (cup J) (stage top) zv (unionElim mz (fn y => fn info =>
                  choose (andE2 (fwd (elem def_relational_image_cert [f,I] y) (andE1 info))) (fn i => fn iInfo =>
                    let
                      val gi = gl_of iInfo
                      val iIn = andE1 iInfo
                      val zf = rw (eqSym (andE2 iInfo)) (In z (app f i)) (lift gi (andE2 info))
                      val hIn = heightIn iIn
                      val v = DefGen.fresh_var ()
                      val w = hyp (In (EVar v) (height i) :: gi) (In (EVar v) (height i))
                      val under = subI (height i) top v
                        (unionIntro (TermRangeKit.valueInRange C (in_set (at hIn w)) (at iIn w)) w)
                      val mono = monotone (#below ff hIn) (#below ff (lift gi bound)) under
                    in into mono (into (andE2 (andE1 (least (into values (value iIn))))) zf) end)))
              in put bound sub (subsetSet sub (stageSet (#below ff bound))) end) end) end)))
        val omU = put (#omIn ff) (use (allE lem_ordinal_sub_stage [om]) (at omOn th)) (in_set (#omIn ff))
      in bwd (allE thm_class_universe_iff_grothendieck [U])
           (andI omU (andI transitive (andI pairful (andI powerful closed)))) end))

  val thm_class_universe_cardinality_inaccessible = law1 "thm_class_universe_cardinality_inaccessible" vU (fn U =>
    suppose [] (And (EInject (HPClassUniverse U)) (Set U)) (fn h =>
      let
        val un = andE1 h
        val k = CCard U
        val H = EInject (CHBinInter (U,on))
        val height = use (allE (Mktd1Reader.theorem "thm_class_universe_cardinality") [U]) un
        val idem = allE thm_cardinality_idempotent [U]                          (* ||U|| = |U| *)
        val onK = use (allE thm_set_cardinality_in_on [U]) (andE2 h)
        val cardK = bwd (allE thm_cardinal_iff_own_cardinality [k]) (lift (gl_of h) idem)
        val omU = universe_elim_omega_in U un
        val omIn = rw (eqSym height) (In om k)
          (bwd (elem def_bininter_cert [U,on] om) (andI (in_set omU) (andI omU (at omOn h))))
        val rule = unf def_inaccessible_cert [k]
        val (_,laws) = dest_and (rhsOf rule)
        val (strong,_) = dest_and laws
        val strongLimit = generalize (#1 (dest_fora strong)) (fn a => suppose (gl_of h) (In a k) (fn m =>
          let
            val aU = andE1 (andE2 (fwd (elem def_bininter_cert [U,on] a) (rw (at height m) (In a H) m)))
            val small = use (allE (use (allE (Mktd1Reader.theorem "thm_class_universe_strong_limit") [U]) (at un m)) [a]) aU
          in bwd (allE thm_class_less_iff_cardinality_member [Power a,k])
               (rw (lift (gl_of m) (eqSym idem)) (In (CCard (Power a)) (CCard k)) small) end))
        val regular = use (allE (Mktd1Reader.theorem "thm_class_universe_regular") [U]) un
      in bwd rule (andI (andI (andI onK cardK) omIn) (andI strongLimit regular)) end))
end;

fun inaccessible_def_entry_fm () = PedestalDefinitions.def_formula def_inaccessible_cert;
