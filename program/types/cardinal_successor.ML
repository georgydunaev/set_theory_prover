(* The successor cardinal of a class X (Hartogs): SuccCard(X) = { a in On | a <~ X }.
   For a set X it is the least cardinal larger than X; for a proper class it is On. *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  fun eSuccCard X = EInject (HC (CpSymbol ("SuccCard", false, [lo X])))
  val def_successor_cardinal_cert = KernelDefinitions.new_class_definition {
    name = "def_successor_cardinal", params = [LVariable_id vX], extra_bound = [LVariable_id va],
    lhs = fn [X] => eSuccCard X | _ => err "SuccCard arity",
    rhs = fn [X] => (fn [LVariable_id a] =>
        CKappa (ClassBound a (And (In (EVar a) on) (le (EVar a) X)))
      | _ => err "SuccCard binder") | _ => err "SuccCard argument"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit
  val S = eSuccCard
  fun cardOf setX = use (freshAll lem_set_injects_into_ordinal_cardinal [valOf (setPart (concl setX))]) setX
  fun memberRule X a = elem def_successor_cardinal_cert [X] a
  (* m : a in S(X)  ==>  a in On /\ a <~ X *)
  fun parts X m = andE2 (fwd (at (memberRule X (#1 (dest_in (concl m)))) m) m)
  fun intro X onA small =
    bwd (memberRule X (#1 (dest_in (concl onA)))) (andI (in_set onA) (andI onA small))
  fun memberSub onA member =
    let val (t,a) = dest_in (concl member)
    in use (use (freshAll lem_ordinal_member_is_subclass [a,t]) (at onA member)) member end
  (* a, b in On ==> a in b \/ b c= a *)
  fun memberOrAbove onA onB whenMember whenAbove =
    let
      val a = #1 (dest_in (concl onA)) and b = #1 (dest_in (concl onB))
      val g0 = gl_of (both onA onB)
      val tri = use (allE (use (freshAll lem_ordinal_trichotomy [a]) (lift g0 onA)) [b]) (lift g0 onB)
      val (l,rest) = dest_or (concl tri)
      val (e,r) = dest_or rest
      val gr = rest :: g0
    in orE tri (whenMember (hyp (l :: g0) l))
         (orE (hyp gr rest) (whenAbove (eq_sub2 (hyp (e :: gr) e)))
            (whenAbove (memberSub onA (hyp (r :: gr) r)))) end
  fun properIff K = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [K]
  fun cardOn K p = fwd (lift (gl_of p) (freshAll thm_proper_class_iff_cardinality_ordinals [K])) p
in
  (* The cardinality of an ordinal is contained in the ordinal. *)
  val lem_ordinal_cardinality_sub = law1 "lem_ordinal_cardinality_sub" va (fn a =>
    suppose [] (In a on) (fn onA =>
      let
        val df = unf def_cardinality_cert [a]
        val (card,rhs) = dest_eq (concl df)
        val inter = case rhs of EInject h => #2 (valOf (destCHBinInter h)) | _ => err "cardinality"
        val family = case inter of EInject h => valOf (destCHInter h) | _ => err "family"
        val zv = DefGen.fresh_var ()
        val z = EVar zv
        val g = In z card :: gl_of onA
        val m = rw (lift g df) (In z rhs) (hyp g (In z card))
        val inInter = andE2 (fwd (freshAll thm_in_bininter_iff [on,inter,z]) m)
        val all = andE2 (fwd (elem def_unary_intersection_cert [family] z) inInter)
        val self = bwd (kappa_iff family a) (andI (in_set onA) (andI onA (leRefl (gl_of onA) a)))
      in subI card a zv (use (allE all [a]) (lift g self)) end))

  val lem_successor_cardinal_sub_ordinals = law1 "lem_successor_cardinal_sub_ordinals" vX (fn X =>
    let val zv = DefGen.fresh_var ()
        val m = In (EVar zv) (S X)
    in subI (S X) on zv (andE1 (parts X (hyp [m] m))) end)

  (* SuccCard(X) is an ordinal class. *)
  val thm_successor_cardinal_ordinal = law1 "thm_successor_cardinal_ordinal" vX (fn X =>
    let
      val K = S X
      val ruleT = unf def_transitive_class_cert [K]
      val (tv,_) = dest_fora (rhsOf ruleT)
      val onTrans = fwd (unf def_transitive_class_cert [on]) thm_on_is_transitive
      val zv = DefGen.fresh_var ()
      val transitive = bwd ruleT (generalize tv (fn t => suppose [] (In t K) (fn m =>
        let
          val info = parts X m
          val z = EVar zv
          val g = In z t :: gl_of m
          val mz = hyp g (In z t)
          val onT = andE1 info
          val onZ = subE (use (allE (lift g onTrans) [t]) (lift g onT)) mz
        in subI t K zv (intro X onZ (leTrans (leSub (memberSub onT mz)) (lift g (andE2 info)))) end)))
      val rule = unf def_ordinal_class_cert [K]
      val (bv,_) = dest_fora (#2 (conj (rhsOf rule)))
      val members = generalize bv (fn b => suppose [] (In b K) (fn m =>
        andE1 (fwd (unf def_ordinal_class_cert [b])
          (use (freshAll thm_in_on_to_ordinal [b]) (andE1 (parts X m))))))
    in bwd rule (andI transitive members) end)

  (* The ordinals that inject into X are exactly the members of |P(X)|-many stages: they form a set. *)
  val thm_successor_cardinal_set = law1 "thm_successor_cardinal_set" vX (fn X =>
    suppose [] (Set X) (fn setX =>
      let
        val P = Power X
        val setP = use (freshAll lem_power_set_from_tarski [X]) setX
        val c = CCard P
        val onC = andE1 (cardOf setP)
        val zv = DefGen.fresh_var ()
        val z = EVar zv
        val g = In z (S X) :: gl_of setX
        val info = parts X (hyp g (In z (S X)))
        val none = lift g (use (freshAll thm_cantor_no_injection [X]) setX)
        val sub = subI (S X) c zv (memberOrAbove (andE1 info) (lift g onC) (fn m => m) (fn above =>
          botE (negE (at none above)
            (leTrans (at (andE2 (cardOf setP)) above) (leTrans (leSub above) (at (andE2 info) above)))) (In z c)))
      in subsetSet sub (in_set onC) end))

  val thm_successor_cardinal_in_on = law1 "thm_successor_cardinal_in_on" vX (fn X =>
    suppose [] (Set X) (fn setX =>
      use (freshAll thm_set_ord_to_in_on [S X]) (andI (use (freshAll thm_successor_cardinal_set [X]) setX)
        (lift (gl_of setX) (freshAll thm_successor_cardinal_ordinal [X])))))

  (* For a proper class the successor cardinal is On. *)
  val thm_successor_cardinal_of_proper_class = law1 "thm_successor_cardinal_of_proper_class" vX (fn X =>
    suppose [] (proper X) (fn p =>
      let
        val zv = DefGen.fresh_var ()
        val z = EVar zv
        val g = In z on :: gl_of p
        val mz = hyp g (In z on)
        val eq = lift g (cardOn X p)
        val onTrans = lift g (fwd (unf def_transitive_class_cert [on]) thm_on_is_transitive)
        val inCard = rw (eqSym eq) (Sub z (CCard X)) (use (allE onTrans [z]) mz)
        val small = leTrans (leSub inCard) (lift g (freshAll thm_cardinality_injects [X]))
      in eqI (lift (gl_of p) (freshAll lem_successor_cardinal_sub_ordinals [X]))
             (subI on (S X) zv (intro X mz small)) end))

  (* X < SuccCard(X) for every set X. *)
  val thm_set_less_than_successor_cardinal = law1 "thm_set_less_than_successor_cardinal" vX (fn X =>
    suppose [] (Set X) (fn setX => bwd (unf def_card_less_cert [X,S X]) (negI (
      let val h = le (S X) X
          val g = h :: gl_of setX
          val self = intro X (lift g (use (freshAll thm_successor_cardinal_in_on [X]) setX)) (hyp g h)
      in negE (lift g (freshAll thm_not_in_self [S X])) self end))))

  (* It is the least class larger than X: X < Y implies SuccCard(X) <~ Y. *)
  val thm_successor_cardinal_least = law2 "thm_successor_cardinal_least" (vX,vY) (fn X => fn Y =>
    suppose [] (lt X Y) (fn less =>
      let
        val b = CCard Y
        val notBack = fwd (unf def_card_less_cert [X,Y]) less
        val zv = DefGen.fresh_var ()
        val z = EVar zv
        fun below gl = (* z in S(X) ==> z in |Y| *)
          let val g = In z (S X) :: gl
          in (g, parts X (hyp g (In z (S X)))) end
        val sub = bySize (gl_of less) Y
          (fn setY =>
            let val (g,info) = below (gl_of setY)
            in subI (S X) b zv (memberOrAbove (andE1 info) (lift g (andE1 (cardOf setY))) (fn m => m)
                 (fn above => botE (negE (at notBack above)
                   (leTrans (at (andE2 (cardOf setY)) above) (leTrans (leSub above) (at (andE2 info) above)))) (In z b))) end)
          (fn properY =>
            let val (g,info) = below (gl_of properY)
            in subI (S X) b zv (rw (eqSym (lift g (cardOn Y properY))) (In z b) (andE1 info)) end)
      in leTrans (leSub sub) (at (freshAll thm_cardinality_injects [Y]) sub) end))

  (* For a set X:  X < Y  iff  SuccCard(X) <~ Y,  for every class Y. *)
  val thm_less_iff_successor_cardinal_le = law2 "thm_less_iff_successor_cardinal_le" (vX,vY) (fn X => fn Y =>
    suppose [] (Set X) (fn setX => DefGen.iff_intro
      (lift (gl_of setX) (freshAll thm_successor_cardinal_least [X,Y]))
      (suppose (gl_of setX) (le (S X) Y) (fn h => bwd (unf def_card_less_cert [X,Y]) (negI (
        let val g = le Y X :: gl_of h
            val back = leTrans (lift g h) (hyp g (le Y X))
            val strict = fwd (unf def_card_less_cert [X,S X])
              (use (freshAll thm_set_less_than_successor_cardinal [X]) setX)
        in negE (lift g strict) back end))))))

  (* There is nothing between X and SuccCard(X):  Y < SuccCard(X)  iff  Y <~ X,  X a set. *)
  val thm_less_successor_cardinal_iff = law2 "thm_less_successor_cardinal_iff" (vX,vY) (fn X => fn Y =>
    suppose [] (Set X) (fn setX =>
      let
        val g0 = gl_of setX
        val df = unf def_card_less_cert [Y,S X]
        val comparable = freshAll thm_class_size_comparable [X,Y]
        val ahead = suppose g0 (lt Y (S X)) (fn less =>
          cases (gl_of less) (le Y X) (hyp (le Y X :: gl_of less) (le Y X))
            (let val g = Neg (le Y X) :: gl_of less
                 val xy = bwd (unf def_card_less_cert [X,Y]) (hyp g (Neg (le Y X)))
                 val up_ = use (freshAll thm_successor_cardinal_least [X,Y]) xy
             in botE (negE (lift g (fwd df less)) up_) (le Y X) end))
        val back = suppose g0 (le Y X) (fn h => bwd df (negI (
          let val g = le (S X) Y :: gl_of h
              val strict = fwd (unf def_card_less_cert [X,S X])
                (use (freshAll thm_set_less_than_successor_cardinal [X]) setX)
          in negE (lift g strict) (leTrans (hyp g (le (S X) Y)) (lift g h)) end)))
      in DefGen.iff_intro ahead back end))

  (* SuccCard(X) is a cardinal, for every class X. *)
  val thm_successor_cardinal_is_cardinal = law1 "thm_successor_cardinal_is_cardinal" vX (fn X =>
    bySize [] X
      (fn setX =>
        let
          val K = S X and c = CCard (S X)
          val onK = use (freshAll thm_successor_cardinal_in_on [X]) setX
          val setK = in_set onK
          val onC = andE1 (cardOf setK)
          val strict = fwd (unf def_card_less_cert [X,K]) (use (freshAll thm_set_less_than_successor_cardinal [X]) setX)
          val whole = memberOrAbove onC onK
            (fn m => botE (negE (at strict m)
               (leTrans (at (andE2 (cardOf setK)) m) (andE2 (parts X m)))) (Sub K c))
            (fn above => above)
          val same = eqI (use (freshAll lem_ordinal_cardinality_sub [K]) onK) whole
        in bwd (freshAll thm_cardinal_iff_own_cardinality [K]) same end)
      (fn p => rw (eqSym (use (freshAll thm_successor_cardinal_of_proper_class [X]) p)) (isCard (S X))
         (bwd (lift (gl_of p) (freshAll thm_cardinal_iff_own_cardinality [on]))
            (lift (gl_of p) (cardOn on thm_burali_forti_on_proper)))))
end;
