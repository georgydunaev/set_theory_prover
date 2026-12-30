(* The laws of cofinality that follow from the inequality of Koenig, #8603.

   A subclass S of an ordinal a is cofinal in a when every x in a is contained in a member of S.

   thm_cofinality_least:            S cofinal in a  -->  Cofinality(a) c= |S|
   thm_cofinal_subclass_exists:     some S cofinal in a has |S| = Cofinality(a)
     The two together are the usual definition of the cofinality by subsets of a.
   thm_cofinality_is_cardinal:      Cofinality(a) is a cardinal.
   thm_infinite_cardinal_successor_closed:  K an infinite cardinal in ON, a in K  -->  succ a in K
   thm_cardinal_less_cofinal_power: K an infinite cardinal in ON  -->  K < Functions(Cofinality(K),K)
   thm_cofinality_of_power_class:   X an infinite set  -->  X < Cofinality(|P(X)|)
   thm_cofinality_of_successor_cardinal:
                                    X an infinite set  -->  Cofinality(SuccCard(X)) = SuccCard(X)
   thm_power_of_omega_is_not_aleph_omega:
                                    A the sequence of the alephs  -->  |P(omega)| /= A(omega)
   [WHY] A file of its own, after inaccessible_stages.ML: it cites thm_member_of_cardinal_is_smaller. *)
use "mktd1/theories/cardinal_cofinality.mktd1";
use "mktd1/library/cardinal_power_laws.ML";
use "mktd1/library/aleph_sequence.ML";
use "mktd1/theories/alephs.mktd1";
use "mktd1/library/inaccessible_stages.ML";
use "mktd1/library/class_product_steps.ML";
use "mktd1/library/class_sum_steps.ML";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit
       CardinalKit CardinalMaps ClassProduct ClassSum InfiniteSquares FunctionsClass
  val subject = FunctionsClass.subject
  fun cf a = EInject (HC (CpSymbol ("Cofinality",false,[lo a])))
  val F = eFunctions
  val rangeClass = TermRangeKit.rangeClass and unpack = TermRangeKit.unpack
  (* theorems of inaccessible_stages.ML, which names them only inside its own block *)
  val memberIsSmaller = ThmWithPrf.check (Prf_id (PThm_prf "thm_member_of_cardinal_is_smaller"))
  val lessOrEqualThenLess = ThmWithPrf.check (Prf_id (PThm_prf "thm_less_or_equal_then_less"))
  fun badLaw _ = err "cofinality"
  fun allIn v D body = Fa v (Impl (In (EVar v) D) (body (EVar v)))
  fun cofinalIn (S,a) = And (Sub S a) (allIn vx a (fn x => Ex vy (And (In (EVar vy) S) (Sub x (EVar vy)))))
  fun toCard gl X = lift gl (allE lem_class_injects_into_cardinality [X])                     (* X <~ |X| *)
  fun sizeSub xy =                                                            (* X <~ Y  ==>  |X| c= |Y| *)
    let val (x,y) = leParts xy in fwd (allE thm_class_le_iff_cardinality_sub [x,y]) xy end
  fun sizeOn setX = use (allE thm_set_cardinality_in_on [valOf (setPart (concl setX))]) setX  (* |X| in ON *)
  fun cofinalityFacts onA = use (allE (Mktd1Reader.theorem "thm_cofinality") [subject onA]) onA
  (* the class of the ordinals whose least member is Cofinality(a) *)
  fun candidates a =
    case #2 (dest_eq (concl (unf (PedestalDefinitions.lookup_cert "def_cofinality") [a]))) of
        EInject h => valOf (destCHInter h) | _ => err "Cofinality"
  (* {f(u) | u in D} <~ D: global choice takes a preimage *)
  fun rangeSmall g D f =
    let
      val S = rangeClass D f
      val bv = DefGen.fresh_var ()
      fun pred u = ClassBound bv (And (In (EVar bv) D) (Eq (f (EVar bv)) u))
      fun fact u m = epsFact (pred u) (unpack S m)
    in (S,injection g S D (fn u => CEps (pred u)) (fn u => fn m => andE1 (fact u m))
         (fn u => fn v => fn mu => fn mv => fn same =>
           let val fu = andE2 (fact u mu) and fv = andE2 (fact v mv)
               val moved = transport (fn w => Eq (f w) u) same (in_set (andE1 (fact u mu))) fu
           in eqTrans (eqSym moved) fv end)) end
  (* m : b in candidates(a)  ==>  Cofinality(a) c= b *)
  fun belowCandidate a m =
    let
      val K = candidates a and b = subject m and v = DefGen.fresh_var ()
      val law = lift (gl_of m) (unf (PedestalDefinitions.lookup_cert "def_cofinality") [a])
      val least = #2 (dest_eq (concl law))
      val h = hyp (In (EVar v) least :: gl_of m) (In (EVar v) least)
      val below = subI least b v
        (use (allE (andE2 (fwd (elem def_unary_intersection_cert [K] (EVar v)) h)) [b]) (at m h))
    in rw (eqSym law) (Sub (cf a) b) below end
  fun memberSmaller (onK,cardK) m = citeLaw memberIsSmaller [subject onK,subject m] [at onK m,at cardK m,m]
in
  (* Enumerate S by |S|: i injects S into |S|, and z in |S| goes to the y in S with i(y) = z, or, if there is
     none, to j(z) for an injection j of |S| into S. *)
  val thm_cofinality_least = lawUnder "thm_cofinality_least" [va,vS]
    (fn [a,S] => [In a on,cofinalIn (S,a)] | _ => badLaw ())
    (fn [a,S] => (fn [onA,cofinal] =>
      let
        val g = gl_of cofinal
        val sub = andE1 cofinal
        val setS = subsetSet sub (in_set onA)
        val c = CCard S
        val onC = sizeOn setS
      in withClassInjection S c (toCard g S) (fn g1 => fn i => fn iIn => fn iCancel =>
         withClassInjection c S (lift g1 (allE thm_cardinality_injects [S])) (fn g2 => fn j => fn jIn => fn _ =>
           let
             val uv = DefGen.fresh_var ()
             fun body z u = And (In u S) (Eq (i u) z)
             fun hit z = Ex uv (body z (EVar uv))
             fun back z = CEps (ClassBound uv (body z (EVar uv)))
             fun found yes z = epsFact (ClassBound uv (body z (EVar uv))) yes
             fun term z = iff_ (hit z) (back z) (j z)
             fun range mz =
               let
                 val z = subject mz and gz = gl_of mz
                 val yes = hyp (hit z :: gz) (hit z) and no = hyp (Neg (hit z) :: gz) (Neg (hit z))
                 val inS = cases gz (hit z)
                   (rw (eqSym (ifYes yes (back z) (j z))) (In (term z) S) (andE1 (found yes z)))
                   (rw (eqSym (ifNo (hit z) no (back z) (j z))) (In (term z) S) (jIn (at mz no)))
               in into sub inS end
             val {graph,member,value,...} = build (in_set (lift g2 onC)) a term range
             (* my : y in S  ==>  graph(i(y)) = y *)
             fun reaches my =
               let
                 val y = subject my val z = i y
                 val yes = exI (hit z) y (andI my (eqRefl (gl_of my) z))
                 val f = found yes z
               in eqTrans (value (iIn my)) (eqTrans (ifYes yes (back z) (j z)) (iCancel (andE1 f) my (andE2 f))) end
             val K = candidates a
             val rule = kappa_iff K c
             val wanted = #2 (dest_and (#2 (dest_and (rhsOf rule))))
             val x = EVar (DefGen.fresh_var ())
             val xv = case x of EVar v => v | _ => badLaw ()
             val mx = hyp (In x a :: g2) (In x a)
             fun reached z = And (In z c) (Sub x (EInject (CHValOf (graph,z))))
             val each = choose (atMember (andE2 cofinal) mx) (fn y => fn info =>
               let val z = i y
               in exI (Ex vy (reached (EVar vy))) z (andI (iIn (andE1 info))
                    (rw (eqSym (reaches (andE1 info))) (Sub x (EInject (CHValOf (graph,z)))) (andE2 info))) end)
             val all = allI vx (allE (allI xv (impI each)) [EVar vx])
             val inK = bwd rule (andI (in_set (lift g2 onC)) (andI (lift g2 onC) (exI wanted graph (andI member all))))
           in belowCandidate a inK end)) end
      | _ => badLaw ()) | _ => badLaw ())

  (* The values of a cofinal function on Cofinality(a). *)
  val thm_cofinal_subclass_exists = lawUnder "thm_cofinal_subclass_exists" [va]
    (fn [a] => [In a on] | _ => badLaw ())
    (fn [a] => (fn [onA] =>
      let
        val facts = cofinalityFacts onA
        val c = cf a
        val onC = andE1 (andE1 facts)
      in choose (andE2 facts) (fn f => fn info =>
        let
          val g = gl_of info
          val mf = andE1 info
          val (S,few) = rangeSmall g c (app f)
          val zv = DefGen.fresh_var () and xv = DefGen.fresh_var ()
          val z = EVar zv and x = EVar xv
          val sub = subI S a zv (choose (unpack S (hyp (In z S :: g) (In z S))) (fn _ => fn h =>
            rw (andE2 h) (In z a) (valueAt (c,a) mf (andE1 h))))
          val mx = hyp (In x a :: g) (In x a)
          val each = choose (atMember (andE2 info) mx) (fn y => fn h =>
            let val inS = TermRangeKit.valueInRange S (in_set (valueAt (c,a) mf (andE1 h))) (andE1 h)
            in exI (Ex vy (And (In (EVar vy) S) (Sub x (EVar vy)))) (app f y) (andI inS (andE2 h)) end)
          val cofinal = andI sub (allI vx (allE (allI xv (impI each)) [EVar vx]))
          val upper = subTrans (sizeSub few) (use (allE (Mktd1Reader.theorem "lem_ordinal_cardinality_sub") [c]) (lift g onC))
          val lower = citeLaw thm_cofinality_least [a,S] [lift g onA,cofinal]
        in exI (Ex vS (And (cofinalIn (EVar vS,a)) (Eq (CCard (EVar vS)) c))) S (andI cofinal (eqI upper lower)) end) end
      | _ => badLaw ()) | _ => badLaw ())

  val thm_cofinality_is_cardinal = lawUnder "thm_cofinality_is_cardinal" [va]
    (fn [a] => [In a on] | _ => badLaw ())
    (fn [a] => (fn [onA] =>
      choose (citeLaw thm_cofinal_subclass_exists [a] [onA]) (fn S => fn info =>
        rw (andE2 info) (isCard (cf a)) (lift (gl_of info) (allE thm_cardinality_is_cardinal [S])))
      | _ => badLaw ()) | _ => badLaw ())

  (* If succ a = K, then a is not in omega, and a u {a} <~ a, so K <~ a. *)
  val thm_infinite_cardinal_successor_closed = lawUnder "thm_infinite_cardinal_successor_closed" [vK,va]
    (fn [K,a] => [In K on,isCard K,Sub om K,In a K] | _ => badLaw ())
    (fn [K,a] => (fn [onK,cardK,omK,m] =>
      let
        val onA = inOn m onK
        val goal = In (succ a) K
      in subCases (succOn onA) onK (succSub m onK) (fn less => less) (fn equal =>
        let
          val ge = gl_of equal
          val m = lift ge m and onA = lift ge onA
          val finite = In a om
        in cases ge finite
             (let val h = hyp (finite :: ge) finite in into (at omK h) (succOm h) end)
             (let
                val no = hyp (Neg finite :: ge) (Neg finite)
                val gn = gl_of no
                val omA = citeLaw (Mktd1Reader.theorem "thm_ordinal_member_or_includes") [a,om] [lift gn onA,lift gn omOn]
                val (l,r) = dest_or (concl omA)
                val below = orE omA (botE (negE (lift (l :: gn) no) (hyp (l :: gn) l)) r) (hyp (r :: gn) r)
                val infA = leSub below
                val one = injection gn (sng a) om (fn _ => emp) (fn _ => fn x => at zeroOm x)
                  (fn _ => fn _ => fn mu => fn mv => fn same =>
                    let fun isA x = andE2 (fwd (elem def_singleton_cert [a] (subject x)) x)
                    in eqTrans (isA (at mu same)) (eqSym (isA (at mv same))) end)
                val union = use (use (allE (Mktd1Reader.theorem "thm_infinite_class_union") [a,sng a]) infA) (leTrans one infA)
                val small = rw (lift gn equal) (le K a) (andE1 (fwd (allE thm_cardinality_eq_iff [succ a,a]) union))
                val strict = fwd (unf def_card_less_cert [a,K]) (memberSmaller (onK,cardK) (lift gn m))
              in botE (negE strict small) goal end)
        end) end
      | _ => badLaw ()) | _ => badLaw ())

  (* The members of a cofinal S are smaller than K and cover K. *)
  val thm_cardinal_less_cofinal_power = lawUnder "thm_cardinal_less_cofinal_power" [vK]
    (fn [K] => [In K on,isCard K,Sub om K] | _ => badLaw ())
    (fn [K] => (fn [onK,cardK,omK] =>
      choose (citeLaw thm_cofinal_subclass_exists [K] [onK]) (fn S => fn info =>
        let
          val g = gl_of info
          val c = cf K
          val sub = andE1 (andE1 info)
          val setS = subsetSet sub (lift g (in_set onK))
          val xv = DefGen.fresh_var ()
          val x = EVar xv
          val covers = subI K (cup S) xv
            (let val mx = hyp (In x K :: g) (In x K)
                 val next = citeLaw thm_infinite_cardinal_successor_closed [K,x] [lift g onK,lift g cardK,lift g omK,mx]
             in choose (atMember (andE2 (andE1 info)) next) (fn _ => fn h =>
                  unionIntro (andE1 h) (into (andE2 h) (at (selfInSucc (in_set mx)) h))) end)
          val law = use (allE thm_koenig_cofinality [S,K]) (andI setS covers)
          val less = forMembers law (fn my => memberSmaller (onK,cardK) (into sub my))
          val setC = lift g (in_set (andE1 (andE1 (cofinalityFacts onK))))
          val few = rw (andE2 info) (le S c) (toCard g S)
          val some = exI (Ex vy (In (EVar vy) K)) emp (into (lift g omK) (lift g zeroOm))
          val wider = use (use (use (allE thm_functions_monotone_domain [S,c,K]) setC) few) some
          val h = le (F (c,K)) K
          val strict = fwd (unf def_card_less_cert [K,F (S,K)]) less
        in bwd (unf def_card_less_cert [K,F (c,K)])
             (negI (let val hh = hyp (h :: g) h in negE (at strict hh) (leTrans (at wider hh) hh) end)) end)
      | _ => badLaw ()) | _ => badLaw ())

  (* With L = |P(X)|: if Cofinality(L) <~ X, then Functions(Cofinality(L),L) <~ Functions(X,L) <~ P(X) <~ L. *)
  val thm_cofinality_of_power_class = lawUnder "thm_cofinality_of_power_class" [vX]
    (fn [X] => [Set X,le om X] | _ => badLaw ())
    (fn [X] => (fn [setX,inf] =>
      let
        val g = gl_of inf
        val P = Power X val L = CCard P
        val onL = sizeOn (powSet setX)
        val cardL = lift g (allE thm_cardinality_is_cardinal [P])
        val infP = leTrans inf (lift g (allE (Mktd1Reader.theorem "thm_class_injects_into_power_class") [X]))
        val omL = rw (lift g (Mktd1Reader.theorem "lem_omega_card_eq")) (Sub om L) (sizeSub infP)
        val large = citeLaw thm_cardinal_less_cofinal_power [L] [onL,cardL,omL]
        val c = cf L
        val h = le c X
        val gh = h :: g
        val few = hyp gh h
        val zero = subject zeroOm and one = subject oneOm
        val differ = let val e = Eq zero one in negI (zeroOne (hyp [e] e)) end
        val zeroL = into omL (lift g zeroOm) and oneL = into omL (lift g oneOm)
        val back = lift g (allE thm_cardinality_injects [P])
        val some = exI (Ex vy (In (EVar vy) L)) zero (lift gh zeroL)
        val wider = use (use (use (allE thm_functions_monotone_domain [c,X,L]) (lift gh setX)) few) some
        val size = use (use (use (allE thm_infinite_functions_cardinality [X,L,zero,one]) (andI inf setX))
                     (andI (andI zeroL oneL) (lift g differ))) back
        val bound = leTrans (andE1 (fwd (allE thm_cardinality_eq_iff [F (X,L),P]) size)) (toCard g P)
        val strict = fwd (unf def_card_less_cert [L,F (c,L)]) large
      in bwd (unf def_card_less_cert [X,c]) (negI (negE (lift gh strict) (leTrans wider (lift gh bound)))) end
      | _ => badLaw ()) | _ => badLaw ())

  (* A cofinal S with fewer members would have its union u in SuccCard(X), and succ u is in no member of S. *)
  val thm_cofinality_of_successor_cardinal = lawUnder "thm_cofinality_of_successor_cardinal" [vX]
    (fn [X] => [Set X,le om X] | _ => badLaw ())
    (fn [X] => (fn [setX,inf] =>
      let
        val g = gl_of inf
        val K = eSuccCard X
        val onK = use (allE (Mktd1Reader.theorem "thm_successor_cardinal_in_on") [X]) setX
        val cardK = lift g (allE (Mktd1Reader.theorem "thm_successor_cardinal_is_cardinal") [X])
        val nv = DefGen.fresh_var ()
        val omK = subI om K nv
          (let val m = hyp (In (EVar nv) om :: g) (In (EVar nv) om) val onN = omToOn m
           in bwd (elem (PedestalDefinitions.lookup_cert "def_successor_cardinal") [X] (EVar nv))
                (andI (in_set m) (andI onN (leTrans (leSub (inside m (at omOn m))) (at inf m)))) end)
        val facts = cofinalityFacts onK
      in subCases (andE1 (andE1 facts)) onK (andE2 (andE1 facts))
           (fn fewer => choose (citeLaw thm_cofinal_subclass_exists [K] [at onK fewer]) (fn S => fn info =>
              let
                val sub = andE1 (andE1 info)
                val g = gl_of info
                val c = cf K
                val few = rw (andE2 info) (le S c) (toCard g S)
                val less = citeLaw lessOrEqualThenLess [S,c,K]
                  [few,memberSmaller (onK,cardK) (lift g fewer)]
                val top = use (use (use (allE (Mktd1Reader.theorem "thm_successor_cardinal_regular") [X,S]) (lift g inf)) sub) less
                val next = citeLaw thm_infinite_cardinal_successor_closed [K,cup S] [lift g onK,cardK,omK,top]
                val absurd = choose (atMember (andE2 (andE1 info)) next) (fn _ => fn h =>
                  absurdSelf (unionIntro (andE1 h) (into (andE2 h) (at (selfInSucc (in_set top)) h))))
              in botE absurd (Eq c K) end))
           (fn equal => equal) end
      | _ => badLaw ()) | _ => badLaw ())

  (* The A(n) with n in omega are cofinal in A(omega), so its cofinality is at most omega; that of |P(omega)| is larger. *)
  val thm_power_of_omega_is_not_aleph_omega = lawUnder "thm_power_of_omega_is_not_aleph_omega" [vF]
    (fn [A] => [eAlephSequence A] | _ => badLaw ())
    (fn [A] => (fn [seq] =>
      let
        val same = Eq (CCard (Power om)) (app A om)
        val e = hyp (same :: gl_of seq) same
        val g = gl_of e
        val seq = lift g seq
        fun alephFacts onB = use (use (allE (Mktd1Reader.theorem "thm_aleph_is_cardinal") [A,subject onB]) (at seq onB)) onB
        fun alephOn onB = andE1 (andE1 (alephFacts onB))
        val onOm = lift g omOn
        val L = app A om
        val onL = alephOn onOm
        fun members onB z =
          allE (use (allE (fwd (unf def_aleph_sequence_cert [A]) (at seq onB)) [subject onB]) onB) [z]
        val (S,few) = rangeSmall g om (app A)
        val zv = DefGen.fresh_var () and xv = DefGen.fresh_var ()
        val z = EVar zv and x = EVar xv
        val sub = subI S L zv (choose (unpack S (hyp (In z S :: g) (In z S))) (fn n => fn h =>
          rw (andE2 h) (In z L)
            (use (use (use (allE (Mktd1Reader.theorem "thm_aleph_strictly_increasing") [A,om,n]) (at seq h)) (at onOm h)) (andE1 h))))
        val reached = Ex vy (And (In (EVar vy) S) (Sub x (EVar vy)))
        fun reach mn small =                                                       (* n in omega,  x c= A(n) *)
          exI reached (app A (subject mn)) (andI (TermRangeKit.valueInRange S (in_set (alephOn (omToOn mn))) mn) small)
        val mx = hyp (In x L :: g) (In x L)
        val split = fwd (members (at onOm mx) x) mx
        val (l,r) = dest_or (concl split)
        val gx = gl_of split
        val each = orE split
          (let val m = hyp (l :: gx) l and zero = lift (l :: gx) zeroOm
           in reach zero (subTrans (inside m (at omOn m)) (andE2 (alephFacts (omToOn zero)))) end)
          (choose (hyp (r :: gx) r) (fn n => fn h =>
             let
               val next = succOm (andE1 h)
               val onNext = omToOn next
               val rule = members onNext x
               val (_,later) = dest_or (rhsOf rule)
               val inNext = bwd rule (orI2 (In x om) (exI later n (andI (at (selfInSucc (in_set (andE1 h))) h) (andE2 h))))
             in reach next (inside inNext (alephOn onNext)) end))
        val cofinal = andI sub (allI vx (allE (allI xv (impI each)) [EVar vx]))
        val small = leTrans (leSub (citeLaw thm_cofinality_least [L,S] [onL,cofinal]))
                      (leTrans (lift g (allE thm_cardinality_injects [S])) few)
        val large = citeLaw thm_cofinality_of_power_class [om] [lift g (Thm.OmegaSetAx ()),leRefl g om]
        val strict = fwd (unf def_card_less_cert [om,cf L]) (rw e (lt om (cf L)) large)
      in negI (negE strict small) end
      | _ => badLaw ()) | _ => badLaw ())
end;
