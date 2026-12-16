(* Cardinalities of classes, their order, and induction on cardinals.

   In MKTD1 every class X has a cardinality |X|, a subclass of On: |X| is in On when X is a set
   and |X| = On when X is proper (thm_proper_class_iff_cardinality_ordinals).  By global choice X
   and |X| inject into each other, so for all classes
     X <~ Y  iff  |X| c= |Y|      and      X < Y  iff  |X| in |Y|.
   The cardinals that are sets are therefore well-ordered by membership, which gives induction on
   cardinals and induction on the size of sets. *)
structure CardinalKit = struct
local
  open GlobVar ThmWithPrf SeqKit
in
  fun le a b = EInject (HPLessEq (a,b))
  fun lt a b = EInject (HPLess (a,b))
  fun isCard a = EInject (HPCard a)
  fun proper a = EInject (HPProper a)
  fun freshAll th ts = allE (EqSubst.freshen th) ts
  fun renamed names th = List.foldr (fn (v,t) => allI v t) (allE th (map EVar names)) names
  (* Prove P(X1,..,Xn) at fresh variables, then quantify under the given names: the names may
     be spelled like binders of the definitions unfolded in the proof. *)
  fun law name names prove =
    let
      val fresh = map (fn _ => DefGen.fresh_var ()) names
      val th = List.foldr (fn (v,t) => allI v t) (prove (map EVar fresh)) fresh
    in DefGen.verify name (renamed names th) end
  fun law1 name v prove = law name [v] (fn [a] => prove a | _ => err "law1")
  fun law2 name (v,w) prove = law name [v,w] (fn [a,b] => prove a b | _ => err "law2")
  fun law3 name (v,w,u) prove = law name [v,w,u] (fn [a,b,c] => prove a b c | _ => err "law3")
  fun generalize v k =
    let val w = DefGen.fresh_var ()
    in allI v (allE (allI w (k (EVar w))) [EVar v]) end
  fun suppose gl h k = impI (k (hyp (h :: gl) h))
  fun at th m = lift (gl_of m) th
  fun both a b =
    let val ga = gl_of a and gb = gl_of b
        val g = if length ga >= length gb then ga else gb
    in andI (lift g a) (lift g b) end
  fun into sub m = subE (at sub m) m
  fun rhsOf th = case concl th of EInject (HP (TpIff (_,r))) => r | _ => err "rhsOf"
  fun conj f = case f of EInject (HP (TpAnd p)) => p | _ => err "conj"
  fun choose thEx k =
    let val (v,_) = dest_ex (concl thEx)
        val w = DefGen.fresh_var ()
    in exE_as w thEx (fn h => k (EVar w) (hyp (h :: gl_of thEx) h)) end
  (* setY : Y set,  sub : A c= Y  ==>  A set *)
  fun subsetSet sub setY =
    let val (A,Y) = dest_sub (concl sub)
    in use (allE (HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [A,Y])
           (both sub setY) end
  (* case K set, case K proper *)
  fun bySize gl K whenSet whenProper =
    let val s = Set K and p = proper K
        val rule = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [K]
        val g = Neg s :: gl
    in cases gl s (whenSet (hyp (s :: gl) s))
         (cut (bwd (lift g rule) (hyp g (Neg s))) whenProper) end
  and cut th k = use (suppose (gl_of th) (concl th) k) th
  fun leRefl gl a = use (freshAll (lift [] thm_subclass_implies_card_less_eq) [a,a])
    (let val v = DefGen.fresh_var () in subI a a v (hyp (In (EVar v) a :: gl) (In (EVar v) a)) end)
  fun subRefl gl a =
    let val v = DefGen.fresh_var () in subI a a v (hyp (In (EVar v) a :: gl) (In (EVar v) a)) end
  fun subTrans ab bc =
    let val (a,_) = dest_sub (concl ab) and (_,c) = dest_sub (concl bc)
        val v = DefGen.fresh_var ()
        val g = In (EVar v) a :: gl_of (both ab bc)
        val m = hyp g (In (EVar v) a)
    in subI a c v (subE (lift g bc) (subE (lift g ab) m)) end
  fun leParts th = case concl th of
      EInject h => (case destHPSymClass2 "LessEq" h of SOME p => p | NONE => err "leParts")
    | _ => err "leParts"
  fun leTrans ab bc =
    let val (a,b) = leParts ab and (_,c) = leParts bc
        val g = gl_of (both ab bc)
    in use (use (freshAll thm_card_less_eq_transitive [a,b,c]) (lift g ab)) (lift g bc) end
  fun leSub sub = let val (a,b) = dest_sub (concl sub)
    in use (freshAll thm_subclass_implies_card_less_eq [a,b]) sub end
end
end;

(* ---- |X| as a subclass of On; Cantor-Bernstein; cardinals ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  val thm_cardinality_sub_ordinals = law1 "thm_cardinality_sub_ordinals" vX (fn X =>
    let
      val df = unf def_cardinality_cert [X]
      val (card,rhs) = dest_eq (concl df)
      val inter = case rhs of EInject h => #2 (valOf (destCHBinInter h)) | _ => err "cardinality"
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val g = [In z card]
      val m = rw (lift g df) (In z rhs) (hyp g (In z card))
    in subI card on zv (andE1 (fwd (freshAll thm_in_bininter_iff [on,inter,z]) m)) end)

  (* X <~ Y  iff  |X| c= |Y| *)
  val thm_class_le_iff_cardinality_sub = law2 "thm_class_le_iff_cardinality_sub" (vX,vY) (fn X => fn Y =>
    let
      val ahead = freshAll lem_injection_implies_cardinality_inclusion [X,Y]
      val back = suppose [] (Sub (CCard X) (CCard Y)) (fn sub =>
        leTrans (at (freshAll lem_class_injects_into_cardinality [X]) sub)
          (leTrans (leSub sub) (at (freshAll thm_cardinality_injects [Y]) sub)))
    in DefGen.iff_intro ahead back end)

  val thm_cantor_bernstein = law2 "thm_cantor_bernstein" (vX,vY) (fn X => fn Y =>
    suppose [] (le X Y) (fn xy => suppose (gl_of xy) (le Y X) (fn yx =>
      let fun inclusion m = let val (a,b) = leParts m
            in use (freshAll lem_injection_implies_cardinality_inclusion [a,b]) m end
      in eqI (at (inclusion xy) yx) (inclusion yx) end)))

  (* |X| = |Y|  iff  X <~ Y and Y <~ X *)
  val thm_cardinality_eq_iff = law2 "thm_cardinality_eq_iff" (vX,vY) (fn X => fn Y =>
    let
      val same = Eq (CCard X) (CCard Y)
      fun leOf sub = let val (a,b) = dest_sub (concl sub) in
        case (a,b) of
          (EInject p, EInject q) =>
            bwd (freshAll thm_class_le_iff_cardinality_sub [valOf (destCHCard p), valOf (destCHCard q)]) sub
        | _ => err "leOf" end
      val ahead = suppose [] same (fn e => andI (leOf (eq_sub1 e)) (leOf (eq_sub2 e)))
      val back = suppose [] (And (le X Y) (le Y X)) (fn h =>
        use (use (freshAll thm_cantor_bernstein [X,Y]) (andE1 h)) (andE2 h))
    in DefGen.iff_intro ahead back end)

  val thm_cardinality_idempotent = law1 "thm_cardinality_idempotent" vX (fn X =>
    use (use (freshAll thm_cantor_bernstein [CCard X,X]) (freshAll thm_cardinality_injects [X]))
        (freshAll lem_class_injects_into_cardinality [X]))

  (* C is a cardinal iff |C| = C *)
  val thm_cardinal_iff_own_cardinality = law1 "thm_cardinal_iff_own_cardinality" vX (fn C =>
    let
      val df = unf def_is_cardinal_cert [C]
      val ahead = suppose [] (isCard C) (fn h =>
        choose (fwd df h) (fn K => fn e =>
          let val idem = at (freshAll thm_cardinality_idempotent [K]) e
          in eqTrans (eqTrans (eqSym (rw e (Eq (CCard (CCard K)) (CCard C)) (eqRefl (gl_of e) (CCard (CCard K)))))
                idem) e end))
      val back = suppose [] (Eq (CCard C) C) (fn h => bwd df (exI (rhsOf df) C h))
    in DefGen.iff_intro ahead back end)

  val thm_cardinality_is_cardinal = law1 "thm_cardinality_is_cardinal" vX (fn X =>
    bwd (freshAll thm_cardinal_iff_own_cardinality [CCard X]) (freshAll thm_cardinality_idempotent [X]))
end;

(* ---- The order of sizes is total, and it is membership of cardinalities ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
  val onTrans = fwd (unf def_transitive_class_cert [on]) thm_on_is_transitive
  (* t in a, a in On  ==>  t c= a for members of the ordinal a *)
  fun memberSub onA member =
    let val (t,a) = dest_in (concl member)
        val ordA = use (freshAll thm_in_on_to_ordinal [a]) onA
        val trans = fwd (unf def_transitive_class_cert [a])
                        (andE1 (fwd (unf def_ordinal_class_cert [a]) ordA))
    in use (allE (at trans member) [t]) member end
  fun cardOf setX = use (freshAll lem_set_injects_into_ordinal_cardinal [valOf (setPart (concl setX))]) setX
  fun properCard X properX =
    fwd (lift (gl_of properX) (freshAll thm_proper_class_iff_cardinality_ordinals [X])) properX
  (* p : |X| = On  ==>  |Y| c= |X| *)
  fun belowProper Y eqX =
    let val sub = lift (gl_of eqX) (freshAll thm_cardinality_sub_ordinals [Y])
    in subTrans sub (eq_sub2 eqX) end
in
  val lem_ordinal_member_is_subclass = law2 "lem_ordinal_member_is_subclass" (va,vb) (fn a => fn b =>
    suppose [] (In a on) (fn onA => suppose (gl_of onA) (In b a) (fn m => memberSub (at onA m) m)))

  val thm_set_cardinality_in_on = law1 "thm_set_cardinality_in_on" vX (fn X =>
    suppose [] (Set X) (fn s => andE1 (cardOf s)))

  val lem_cardinality_sub_comparable = law2 "lem_cardinality_sub_comparable" (vX,vY) (fn X => fn Y =>
    let
      val a = CCard X and b = CCard Y
      val ab = Sub a b and ba = Sub b a
    in bySize [] X
      (fn setX => bySize (gl_of setX) Y
        (fn setY =>
          let
            val onB = andE1 (cardOf setY)
            val onA = at (andE1 (cardOf setX)) setY
            val tri = use (allE (use (freshAll lem_ordinal_trichotomy [a]) onA) [b]) onB
            val (l,rest) = dest_or (concl tri)
            val (e,r) = dest_or rest
            val g = gl_of tri
            val gr = rest :: g
          in orE tri (orI1 ba (memberSub onB (hyp (l :: g) l)))
               (orE (hyp gr rest) (orI1 ba (eq_sub1 (hyp (e :: gr) e)))
                  (orI2 ab (memberSub onA (hyp (r :: gr) r)))) end)
        (fn properY => orI1 ba (belowProper X (properCard Y properY))))
      (fn properX => orI2 ab (belowProper Y (properCard X properX)))
    end)

  (* Any two classes are comparable in size. *)
  val thm_class_size_comparable = law2 "thm_class_size_comparable" (vX,vY) (fn X => fn Y =>
    let val either = freshAll lem_cardinality_sub_comparable [X,Y]
        val (l,r) = dest_or (concl either)
        fun down a b h = bwd (lift [concl h] (freshAll thm_class_le_iff_cardinality_sub [a,b])) h
    in orE either (orI1 (le Y X) (down X Y (hyp [l] l))) (orI2 (le X Y) (down Y X (hyp [r] r))) end)

  (* X < Y  iff  |X| in |Y|, also when Y is proper *)
  val thm_class_less_iff_cardinality_member = law2 "thm_class_less_iff_cardinality_member" (vX,vY) (fn X => fn Y =>
    let
      val a = CCard X and b = CCard Y
      val df = unf def_card_less_cert [X,Y]
      val iffSub = freshAll thm_class_le_iff_cardinality_sub [Y,X]
      val ahead = suppose [] (lt X Y) (fn less =>
        let
          val g0 = gl_of less
          val notBack = fwd df less
          fun absurd sub C = botE (negE (at notBack sub) (bwd iffSub sub)) C
          val wanted = In a b
        in bySize g0 X
          (fn setX => bySize (gl_of setX) Y
            (fn setY =>
              let
                val onA = at (andE1 (cardOf setX)) setY and onB = andE1 (cardOf setY)
                val tri = use (allE (use (freshAll lem_ordinal_trichotomy [a]) onA) [b]) onB
                val (l,rest) = dest_or (concl tri)
                val (e,r) = dest_or rest
                val g = gl_of tri
                val gr = rest :: g
              in orE tri (hyp (l :: g) l)
                   (orE (hyp gr rest) (absurd (eq_sub2 (hyp (e :: gr) e)) wanted)
                      (absurd (memberSub onA (hyp (r :: gr) r)) wanted)) end)
            (fn properY => rw (eqSym (properCard Y properY)) wanted
               (at (andE1 (cardOf setX)) properY)))
          (fn properX => absurd (belowProper Y (properCard X properX)) wanted) end)
      val back = suppose [] (In a b) (fn m =>
        bwd df (negI (let val g = le Y X :: gl_of m
                          val sub = fwd iffSub (hyp g (le Y X))
                          val self = subE sub (lift g m)
                      in negE (lift g (freshAll thm_not_in_self [a])) self end)))
    in DefGen.iff_intro ahead back end)

  (* Only sets are smaller than some class. *)
  val thm_smaller_class_is_set = law2 "thm_smaller_class_is_set" (vX,vY) (fn X => fn Y =>
    suppose [] (lt X Y) (fn less => bySize (gl_of less) X (fn s => s) (fn p =>
      let val sub = belowProper Y (properCard X p)
          val back = bwd (freshAll thm_class_le_iff_cardinality_sub [Y,X]) sub
      in botE (negE (at (fwd (unf def_card_less_cert [X,Y]) less) p) back) (Set X) end)))
end;

(* ---- Induction on cardinals ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
  fun cardOf setX = use (freshAll lem_set_injects_into_ordinal_cardinal [valOf (setPart (concl setX))]) setX
in
  (* Strong induction on the cardinals that are sets: if a cardinal k has P as soon as every
     smaller cardinal has P, then every set cardinal has P. *)
  val thm_cardinal_induction = law1 "thm_cardinal_induction" vP (fn P =>
    let
      val k = EVar vk and m = EVar vm
      val smaller = Fa vm (Impl (In m k) (Impl (isCard m) (In m P)))
      val step = Fa vk (Impl (In k on) (Impl (isCard k) (Impl smaller (In k P))))
      val g0 = [step]
      val tv = DefGen.fresh_var ()
      val all = ordinalInduction g0 tv (fn a => Impl (isCard a) (In a P)) (fn onA => fn earlier =>
        let val a = #1 (dest_in (concl onA))
        in suppose (gl_of onA) (isCard a) (fn cardA =>
          let
            val rule = use (use (allE (at (hyp g0 step) cardA) [a]) (at onA cardA)) cardA
            val below = generalize vm (fn t =>
              suppose (gl_of cardA) (In t a) (fn mem =>
                suppose (gl_of mem) (isCard t) (fn c => use (at (earlier mem) c) c)))
          in use rule below end) end)
    in impI (generalize vk (fn t => allE all [t])) end)

  (* Strong induction on the size of sets: if a set X is in P as soon as every set of smaller size
     is in P, then every set is in P. *)
  val thm_induction_on_set_size = law1 "thm_induction_on_set_size" vP (fn P =>
    let
      val X = EVar vX and Y = EVar vY
      val smaller = Fa vY (Impl (Set Y) (Impl (lt Y X) (In Y P)))
      val step = Fa vX (Impl (Set X) (Impl smaller (In X P)))
      val g0 = [step]
      val tv = DefGen.fresh_var () and xv = DefGen.fresh_var ()
      fun ofSize a = Fa xv (Impl (Set (EVar xv)) (Impl (Eq (CCard (EVar xv)) a) (In (EVar xv) P)))
      val all = ordinalInduction g0 tv ofSize (fn onA => fn earlier =>
        let val a = #1 (dest_in (concl onA))
        in generalize xv (fn x => suppose (gl_of onA) (Set x) (fn setX =>
          suppose (gl_of setX) (Eq (CCard x) a) (fn size =>
            let
              val rule = use (allE (at (hyp g0 step) size) [x]) (at setX size)
              val below = generalize vY (fn y => suppose (gl_of size) (Set y) (fn setY =>
                suppose (gl_of setY) (lt y x) (fn less =>
                  let
                    val member = fwd (freshAll thm_class_less_iff_cardinality_member [y,x]) less
                    val inA = rw (at size less) (In (CCard y) a) member
                  in use (use (allE (earlier inA) [y]) (at setY less)) (eqRefl (gl_of less) (CCard y)) end)))
            in use rule below end))) end)
      val every = generalize vX (fn x => suppose g0 (Set x) (fn setX =>
        let val sized = use (allE (at all setX) [CCard x]) (andE1 (cardOf setX))
        in use (use (allE sized [x]) setX) (eqRefl (gl_of setX) (CCard x)) end))
    in impI every end)

  (* Every nonempty class has a member of least size. *)
  val thm_least_size_member = law1 "thm_least_size_member" vP (fn P =>
    let
      val X = EVar vX and Y = EVar vY
      val some = Ex vX (In X P)
      val least = Ex vX (And (In X P) (Fa vY (Impl (In Y P) (le X Y))))
      val cv = DefGen.fresh_var () and wv = DefGen.fresh_var ()
      fun sizeOf c = Ex wv (And (In (EVar wv) P) (Eq (CCard (EVar wv)) c))
      val S = CKappa (ClassBound cv (And (In (EVar cv) on) (sizeOf (EVar cv))))
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val subS = subI S on zv (andE1 (andE2 (fwd (kappa_iff S z) (hyp [In z S] (In z S)))))
      fun sizeIn m = (* m : x in P ==> |x| in S *)
        let val x = #1 (dest_in (concl m))
            val onC = andE1 (cardOf (in_set m))
        in bwd (kappa_iff S (CCard x)) (andI (in_set onC) (andI onC
             (exI (sizeOf (CCard x)) x (andI m (eqRefl (gl_of m) (CCard x)))))) end
      val minimum = freshAll lem_nonempty_ordinal_subclass_has_least_element [S]
      val g0 = [some]
      val nonempty = choose (hyp g0 some) (fn x => fn m =>
        exI (#1 (dest_impl (#2 (dest_impl (concl minimum))))) (CCard x) (sizeIn m))
      val found = use (use minimum subS) nonempty
    in impI (choose found (fn c => fn info =>
      choose (andE2 (andE2 (fwd (kappa_iff S c) (andE1 info)))) (fn x => fn xInfo =>
        let
          val bound = generalize vY (fn y => suppose (gl_of xInfo) (In y P) (fn m =>
            let
              val b = CCard y
              val either = use (allE (at (andE2 info) m) [b]) (sizeIn m)
              val (e,l) = dest_or (concl either)
              val g = gl_of either
              val cb = Sub c b
              val sub = orE either (eq_sub1 (hyp (e :: g) e))
                (use (use (freshAll lem_ordinal_member_is_subclass [b,c])
                   (at (andE1 (cardOf (in_set m))) (hyp (l :: g) l))) (hyp (l :: g) l))
              val xb = rw (eqSym (at (andE2 xInfo) sub)) (Sub (CCard x) b) sub
            in bwd (freshAll thm_class_le_iff_cardinality_sub [x,y]) xb end))
        in exI least x (andI (andE1 xInfo) bound) end))) end)
end;
