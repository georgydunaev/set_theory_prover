(* Cardinalities of classes, their order, and induction on cardinals.

   In MKTD1A every class X has a cardinality |X|, a subclass of ON: |X| is in ON when X is a set
   and |X| = ON when X is proper (thm_proper_class_iff_cardinality_ordinals).  By global choice X
   and |X| inject into each other, so for all classes
     X <~ Y  iff  |X| c= |Y|      and      X < Y  iff  |X| in |Y|.
   The cardinals that are sets are therefore well-ordered by membership, which gives induction on
   cardinals and induction on the size of sets. *)
use "mktd1/library/card_order_choice.ML";
use "mktd1/theories/cardinality_of_sets.mktd1";
structure CardinalKit = struct
local
  open GlobVar ThmWithPrf SeqKit
in
  open SeqKit.Steps
  fun le a b = EInject (HPLessEq (a,b))
  fun lt a b = EInject (HPLess (a,b))
  fun isCard a = EInject (HPCard a)
  fun eSuccCard X = EInject (HC (CpSymbol ("SuccCard",false,[lo X])))   (* def_successor_cardinal, cardinal_successor.mktd1 *)
  fun proper a = EInject (HPProper a)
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
  fun suppose gl h k = impI (k (hyp (h :: gl) h))
  fun at th m = lift (gl_of m) th
  fun into sub m = subE (at sub m) m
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
  fun leRefl gl a = use (allE (lift [] (Mktd1Reader.theorem "thm_subclass_implies_card_less_eq")) [a,a])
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
      EInject h => (case destHPSymClass2 "CardLessEq" h of SOME p => p | NONE => err "leParts")
    | _ => err "leParts"
  fun leTrans ab bc =
    let val (a,b) = leParts ab and (_,c) = leParts bc
        val g = gl_of (both ab bc)
    in use (use (allE (Mktd1Reader.theorem "thm_card_less_eq_transitive") [a,b,c]) (lift g ab)) (lift g bc) end
  fun leSub sub = let val (a,b) = dest_sub (concl sub)
    in use (allE (Mktd1Reader.theorem "thm_subclass_implies_card_less_eq") [a,b]) sub end
end
end;

(* ---- |X| as a subclass of ON; Cantor-Bernstein; cardinals ---- *)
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
    in subI card on zv (andE1 (fwd (allE (Mktd1Reader.theorem "lem_member_of_intersection") [on,inter,z]) m)) end)

  (* X <~ Y  iff  |X| c= |Y| *)
  val thm_class_le_iff_cardinality_sub = law2 "thm_class_le_iff_cardinality_sub" (vX,vY) (fn X => fn Y =>
    let
      val ahead = allE (Mktd1Reader.theorem "lem_injection_implies_cardinality_inclusion") [X,Y]
      val back = suppose [] (Sub (CCard X) (CCard Y)) (fn sub =>
        leTrans (at (allE lem_class_injects_into_cardinality [X]) sub)
          (leTrans (leSub sub) (at (allE thm_cardinality_injects [Y]) sub)))
    in DefGen.iff_intro ahead back end)

  val thm_cantor_bernstein = law2 "thm_cantor_bernstein" (vX,vY) (fn X => fn Y =>
    suppose [] (le X Y) (fn xy => suppose (gl_of xy) (le Y X) (fn yx =>
      let fun inclusion m = let val (a,b) = leParts m
            in use (allE (Mktd1Reader.theorem "lem_injection_implies_cardinality_inclusion") [a,b]) m end
      in eqI (at (inclusion xy) yx) (inclusion yx) end)))

  (* |X| = |Y|  iff  X <~ Y and Y <~ X *)
  val thm_cardinality_eq_iff = law2 "thm_cardinality_eq_iff" (vX,vY) (fn X => fn Y =>
    let
      val same = Eq (CCard X) (CCard Y)
      fun leOf sub = let val (a,b) = dest_sub (concl sub) in
        case (a,b) of
          (EInject p, EInject q) =>
            bwd (allE thm_class_le_iff_cardinality_sub [valOf (destCHCard p), valOf (destCHCard q)]) sub
        | _ => err "leOf" end
      val ahead = suppose [] same (fn e => andI (leOf (eq_sub1 e)) (leOf (eq_sub2 e)))
      val back = suppose [] (And (le X Y) (le Y X)) (fn h =>
        use (use (allE thm_cantor_bernstein [X,Y]) (andE1 h)) (andE2 h))
    in DefGen.iff_intro ahead back end)

  val thm_cardinality_idempotent = law1 "thm_cardinality_idempotent" vX (fn X =>
    use (use (allE thm_cantor_bernstein [CCard X,X]) (allE thm_cardinality_injects [X]))
        (allE lem_class_injects_into_cardinality [X]))

  (* C is a cardinal iff |C| = C *)
  val thm_cardinal_iff_own_cardinality = law1 "thm_cardinal_iff_own_cardinality" vX (fn C =>
    let
      val df = unf def_is_cardinal_cert [C]
      val ahead = suppose [] (isCard C) (fn h =>
        choose (fwd df h) (fn K => fn e =>
          let val idem = at (allE thm_cardinality_idempotent [K]) e
          in eqTrans (eqTrans (eqSym (rw e (Eq (CCard (CCard K)) (CCard C)) (eqRefl (gl_of e) (CCard (CCard K)))))
                idem) e end))
      val back = suppose [] (Eq (CCard C) C) (fn h => bwd df (exI (rhsOf df) C h))
    in DefGen.iff_intro ahead back end)

  val thm_cardinality_is_cardinal = law1 "thm_cardinality_is_cardinal" vX (fn X =>
    bwd (allE thm_cardinal_iff_own_cardinality [CCard X]) (allE thm_cardinality_idempotent [X]))
end;

(* ---- The order of sizes is total, and it is membership of cardinalities ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
  fun memberSub onA member =
    let val (t,a) = dest_in (concl member)
    in use (use (allE (Mktd1Reader.theorem "lem_ordinal_member_is_subclass") [a,t]) (at onA member)) member end
  fun cardOf setX = use (allE (Mktd1Reader.theorem "lem_set_injects_into_ordinal_cardinal") [valOf (setPart (concl setX))]) setX
  fun properCard X properX =
    fwd (lift (gl_of properX) (allE (Mktd1Reader.theorem "thm_proper_class_iff_cardinality_ordinals") [X])) properX
  (* p : |X| = ON  ==>  |Y| c= |X| *)
  fun belowProper Y eqX =
    let val sub = lift (gl_of eqX) (allE thm_cardinality_sub_ordinals [Y])
    in subTrans sub (eq_sub2 eqX) end
in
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
            val tri = use (allE (use (allE (Mktd1Reader.theorem "lem_ordinal_trichotomy") [a]) onA) [b]) onB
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
    let val either = allE lem_cardinality_sub_comparable [X,Y]
        val (l,r) = dest_or (concl either)
        fun down a b h = bwd (lift [concl h] (allE thm_class_le_iff_cardinality_sub [a,b])) h
    in orE either (orI1 (le Y X) (down X Y (hyp [l] l))) (orI2 (le X Y) (down Y X (hyp [r] r))) end)

  (* X < Y  iff  |X| in |Y|, also when Y is proper *)
  val thm_class_less_iff_cardinality_member = law2 "thm_class_less_iff_cardinality_member" (vX,vY) (fn X => fn Y =>
    let
      val a = CCard X and b = CCard Y
      val df = unf def_card_less_cert [X,Y]
      val iffSub = allE thm_class_le_iff_cardinality_sub [Y,X]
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
                val tri = use (allE (use (allE (Mktd1Reader.theorem "lem_ordinal_trichotomy") [a]) onA) [b]) onB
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
                      in negE (lift g (allE (Mktd1Reader.theorem "thm_not_in_self") [a])) self end)))
    in DefGen.iff_intro ahead back end)

  (* Only sets are smaller than some class. *)
  val thm_smaller_class_is_set = law2 "thm_smaller_class_is_set" (vX,vY) (fn X => fn Y =>
    suppose [] (lt X Y) (fn less => bySize (gl_of less) X (fn s => s) (fn p =>
      let val sub = belowProper Y (properCard X p)
          val back = bwd (allE thm_class_le_iff_cardinality_sub [Y,X]) sub
      in botE (negE (at (fwd (unf def_card_less_cert [X,Y]) less) p) back) (Set X) end)))
end;

(* ---- Induction on cardinals ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
  fun cardOf setX = use (allE (Mktd1Reader.theorem "lem_set_injects_into_ordinal_cardinal") [valOf (setPart (concl setX))]) setX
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
                    val member = fwd (allE thm_class_less_iff_cardinality_member [y,x]) less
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
      val minimum = allE (Mktd1Reader.theorem "lem_nonempty_ordinal_subclass_has_least_element") [S]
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
                (use (use (allE (Mktd1Reader.theorem "lem_ordinal_member_is_subclass") [b,c])
                   (at (andE1 (cardOf (in_set m))) (hyp (l :: g) l))) (hyp (l :: g) l))
              val xb = rw (eqSym (at (andE2 xInfo) sub)) (Sub (CCard x) b) sub
            in bwd (allE thm_class_le_iff_cardinality_sub [x,y]) xb end))
        in exI least x (andI (andE1 xInfo) bound) end))) end)
end;

structure CardinalMaps = struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  (* Injection of D into C given by a term, from
       range   : fn u => fn m => ..   with m : u in D          |- term u in C
       cancel  : fn u => fn v => fn mu => fn mv => fn same => ..       |- u = v *)
  fun injection base D C term range cancel =
    let fun name m = #1 (dest_in (concl m))
    in classInjectionGraph base D C term (fn m => range (name m) m)
         (fn mu => fn mv => fn same => cancel (name mu) (name mv) mu mv same) end
  (* setA : A set  ==>  {A} set *)
  fun singletonSet setA = use (allE (Mktd1Reader.theorem "thm_singleton_is_set") [(valOf (setPart (concl setA)))]) setA
end
end;
