(**
  set_theory_prover/program/mktd3/library/library_dunaev_pairs.ML
  The projections and the sethood of Dunaev pairs, from their definitions.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryDunaevPairs =
struct

  open LibraryFamilies

  (* ------------------------------------------------------------------------ *)
  (* #8114: the Dunaev projections derived from the MKTD3 definitions of       *)
  (* DOPair (MKTD1 def_dunaev_ordered_pair) and DunaevPr1/DunaevPr2 (dependent_eval.ML).      *)
  (* z in pr_i((A, B)) is Set(z) /\ {{{{z}}}, tag_i} in (A, B); of the four     *)
  (* kinds of member of (A, B) only the tagged elements of the i-th component   *)
  (* fit, by the small facts f1-f8 below and injectivity of singletons.        *)
  (* ------------------------------------------------------------------------ *)
  local
    val e0 = EmptySet
    fun sng t = App (Const "Singleton", t)
    fun sss t = sng (sng (sng t))
    val tag1 = sng e0
    val tag2 = UPair e0 (sng e0)
    fun dpr a b = App (App (Const "DOPair", a), b)
    fun tagged cls n m = Exists "a" TClass (And (In (Var "a") cls) (Eq m (taggedElement (Var "a") n)))
    fun hdrEq m n = Eq m (UPair e0 n)
    fun header m n = And (IsSet (UPair e0 n)) (hdrEq m n)
    fun payload m cls n = And (IsSet m) (tagged cls n m)
    fun memMark m cls n = Or (header m n) (payload m cls n)
    fun memDP a b m = Or (memMark m a tag1) (memMark m b tag2)
    fun asT ty h = Let ("_as", ty, h, Var "_as")
    fun sym x y e = App (App (App (equalityProof "pst_eq_sym", x), y), e)
    fun exFalso goal f = App (App (Const "pst_false_elim", goal), f)
    fun tr motive x y e px = Transport (TClass, motive, x, y, e, px)
    fun inMotive y = Lam ("w", TClass, In y (Var "w"))
    fun ext x y f = App (App (App (Const "axm_extensionality", x), y), f)
    (* Set a -> Set {a}: {a} is a subclass of the set {a, a} (heredity) *)
    fun setSng a h =
      App (App (App (Const "axm_heredity", sng a), UPair a a),
        Pair (App (App (#proofProgram thm_91_singleton_subset_upair_left, a), a),
              App (App (App (Const "axm_pair_set", a), a), Pair (h, h))))
    fun setSS z hz = setSng (sng z) (setSng z hz)
    fun setSSS z hz = setSng (sng (sng z)) (setSS z hz)
    val setE0 = Const "pst_empty_set"
    val setTag1 = setSng e0 setE0
    val setTag2 = App (App (App (Const "axm_pair_set", e0), tag1), Pair (setE0, setTag1))
    (* a member of a class is a set *)
    fun setOfMem x cls h =
      Let ("_sm", Exists "Y" TClass (In x (Var "Y")),
        Lam ("C", TProp, Lam ("k", Pi ("Y", TClass, Pi ("_", In x (Var "Y"), Var "C")),
          App (App (Var "k", cls), h))),
        Var "_sm")
    fun selfIn a h = App (App (#proofProgram thm_71_singleton_self_in, a), h)          (* a in {a} *)
    fun elemEq a z h = App (App (App (#proofProgram thm_90_singleton_elem_eq, a), z), h) (* z = a *)
    fun upL a b h = App (App (App (#proofProgram thm_72_upair_left_in, a), b), h)
    fun upR a b h = App (App (App (#proofProgram thm_73_upair_right_in, a), b), h)
    (* w in {p, q} -> w = p \/ w = q *)
    fun upCases p q w h = Snd (App (Fst (App (App (App (#proofProgram def_61_upair, p), q), w)), h))
    fun orElim ov goal (na, ta, fa) (nb, tb, fb) =
      LibraryBase.orElim ta tb ov goal (Lam (na, ta, fa)) (Lam (nb, tb, fb))
    fun orL a b pa = Lam ("C", TProp, Lam ("l", Impl a (Var "C"), Lam ("r", Impl b (Var "C"), App (Var "l", pa))))
    fun orR a b pb = Lam ("C", TProp, Lam ("l", Impl a (Var "C"), Lam ("r", Impl b (Var "C"), App (Var "r", pb))))
    (* y in x, x = 0 -> False *)
    fun notEmpty y x hy e = App (App (Const "pst_empty_no_elements", y), tr (inMotive y) x e0 e hy)
    (* {x} = {y} -> x = y, for a set x *)
    fun sngInj x y hx e = elemEq y x (tr (inMotive x) (sng x) (sng y) e (selfIn x hx))
    fun sssInj z a hz e =
      sngInj z a hz (sngInj (sng z) (sng a) (setSng z hz)
        (sngInj (sng (sng z)) (sng (sng a)) (setSS z hz) e))
    fun f1 z hz e = notEmpty (sng (sng z)) (sss z) (selfIn (sng (sng z)) (setSS z hz)) e   (* {{{z}}} <> 0 *)
    fun f2 z hz e =                                                                      (* {{{z}}} <> {0} *)
      notEmpty (sng z) (sng (sng z)) (selfIn (sng z) (setSng z hz))
        (elemEq e0 (sng (sng z)) (tr (inMotive (sng (sng z))) (sss z) tag1 e (selfIn (sng (sng z)) (setSS z hz))))
    fun f3 e = notEmpty e0 tag1 (selfIn e0 setE0) e                                       (* {0} <> 0 *)
    fun f4 e =                                                                           (* {0} <> {0, {0}} *)
      f3 (elemEq e0 tag1 (tr (inMotive tag1) tag2 tag1 (sym tag1 tag2 e) (upR e0 tag1 setTag1)))
    fun emptyNotInSss a ha h0 =                                                          (* 0 notin {{{a}}} *)
      notEmpty (sng a) (sng (sng a)) (selfIn (sng a) (setSng a ha))
        (sym e0 (sng (sng a)) (elemEq (sng (sng a)) e0 h0))
    fun f5 a ha e = emptyNotInSss a ha (tr (inMotive e0) tag1 (sss a) e (selfIn e0 setE0))   (* {0} <> {{{a}}} *)
    fun f6 a ha e = emptyNotInSss a ha (tr (inMotive e0) tag2 (sss a) e (upL e0 tag1 setE0)) (* tag2 <> {{{a}}} *)
    fun f7 z hz e =                                                                      (* {{{z}}} <> tag2 *)
      let
        val inSss = tr (inMotive tag1) tag2 (sss z) (sym (sss z) tag2 e) (upR e0 tag1 setTag1)
        val e0z = sngInj e0 (sng z) setE0 (elemEq (sng (sng z)) tag1 inSss)
      in
        notEmpty z (sng z) (selfIn z hz) (sym e0 (sng z) e0z)
      end
    fun f8 e = notEmpty e0 tag2 (upL e0 tag1 setE0) e                                    (* tag2 <> 0 *)

    val vA = Var "A"
    val vB = Var "B"
    val z = Var "z"
    val a = Var "a"
    fun statementFor proj comp =
      Forall "A" TClass (Forall "B" TClass (Eq (App (Const proj, dpr vA vB)) comp))

    (* the common shape: i = 1 (own tag tag1, other tag2) or i = 2 *)
    fun proofFor proj own other ownCls otherCls ownIsFirst =
      let
        val p = App (Const proj, dpr vA vB)
        val tz = taggedElement z own
        val goal = In z ownCls
        (* z in pr_i(...) -> z in own component *)
        val hU = asT (And (IsSet z) (In tz (dpr vA vB))) (Var "hP")
        val hz = Fst hU
        val hT = asT (memDP vA vB tz) (Snd hU)
        val inTz = upL (sss z) own (setSSS z hz)                       (* {{{z}}} in tz *)
        val setOwn = if ownIsFirst then setTag1 else setTag2
        val inTzTag = upR (sss z) own setOwn                            (* own tag in tz *)
        (* tz equals a header (UPair 0 n): contradiction *)
        fun hdrCase n e =
          if (ownIsFirst andalso n = tag1) orelse (not ownIsFirst andalso n = tag2) then
            (* {{{z}}} in {0, own}: {{{z}}} = 0 or {{{z}}} = own *)
            orElim (upCases e0 own (sss z) (tr (inMotive (sss z)) tz (UPair e0 own) e inTz)) goal
              ("c1", Eq (sss z) e0, exFalso goal (f1 z hz (Var "c1")))
              ("c2", Eq (sss z) own,
                 exFalso goal (if ownIsFirst then f2 z hz (Var "c2") else f7 z hz (Var "c2")))
          else
            (* own tag in {0, other}: own = 0 or own = other *)
            orElim (upCases e0 other own (tr (inMotive own) tz (UPair e0 other) e inTzTag)) goal
              ("c1", Eq own e0, exFalso goal (if ownIsFirst then f3 (Var "c1") else f8 (Var "c1")))
              ("c2", Eq own other,
                 exFalso goal (if ownIsFirst then f4 (Var "c2") else f4 (sym own other (Var "c2"))))
        (* tz equals a tagged element of the own component: z = a *)
        fun ownTagged ex =
          App (App (ex, goal), Lam ("a", TClass, Lam ("ha", And (In a ownCls) (Eq tz (taggedElement a own)),
            orElim (upCases (sss a) own (sss z) (tr (inMotive (sss z)) tz (taggedElement a own) (Snd (Var "ha")) inTz)) goal
              ("c1", Eq (sss z) (sss a),
                 tr (Lam ("w", TClass, In (Var "w") ownCls)) a z (sym z a (sssInj z a hz (Var "c1"))) (Fst (Var "ha")))
              ("c2", Eq (sss z) own,
                 exFalso goal (if ownIsFirst then f2 z hz (Var "c2") else f7 z hz (Var "c2"))))))
        (* tz equals a tagged element of the other component: contradiction *)
        fun otherTagged ex =
          App (App (ex, goal), Lam ("a", TClass, Lam ("ha", And (In a otherCls) (Eq tz (taggedElement a other)),
            orElim (upCases (sss a) other own (tr (inMotive own) tz (taggedElement a other) (Snd (Var "ha")) inTzTag)) goal
              ("c1", Eq own (sss a),
                 exFalso goal (if ownIsFirst then f5 a (setOfMem a otherCls (Fst (Var "ha"))) (Var "c1")
                               else f6 a (setOfMem a otherCls (Fst (Var "ha"))) (Var "c1")))
              ("c2", Eq own other,
                 exFalso goal (if ownIsFirst then f4 (Var "c2") else f4 (sym own other (Var "c2")))))))
        fun component cls n ownTag =
          ("component", memMark tz cls n, orElim (Var "component") goal
            ("h", header tz n, hdrCase n (Snd (Var "h")))
            ("t", payload tz cls n,
             if ownTag then ownTagged (Snd (Var "t")) else otherTagged (Snd (Var "t"))))
        val dirF = Lam ("hP", In z p, orElim hT goal
                    (component vA tag1 ownIsFirst) (component vB tag2 (not ownIsFirst)))
        (* z in own component -> z in pr_i(...) *)
        val hzS = setOfMem z ownCls (Var "hzA")
        val setTz = App (App (App (Const "axm_pair_set", sss z), own), Pair (setSSS z hzS, setOwn))
        val exTz = Lam ("C", TProp, Lam ("k", Pi ("a", TClass, Pi ("_", And (In a ownCls) (Eq tz (taggedElement a own)), Var "C")),
                     App (App (Var "k", z), Pair (Var "hzA", Refl tz))))
        val h1 = memMark tz vA tag1
        val h2 = memMark tz vB tag2
        val inMark = orR (header tz own) (payload tz ownCls own) (Pair (setTz, exTz))
        val inPair = if ownIsFirst then orL h1 h2 inMark else orR h1 h2 inMark
        val dirB = Lam ("hzA", In z ownCls, Pair (hzS, asT (memDP vA vB tz) inPair))
      in
        Lam ("A", TClass, Lam ("B", TClass, ext p ownCls (Lam ("z", TClass, Pair (dirF, dirB)))))
      end
  in
    local
      fun apply f args = List.foldl (fn (x,h) => App (h,x)) f args
      fun binary x y = App (App (Const "BinUnion", x), y)
      fun mark x n = App (App (Const "Mark", x), n)
      fun pairSet x y hx hy = apply (Const "axm_pair_set") [x,y,Pair (hx,hy)]
      fun hereditary x y sub hy = apply (Const "axm_heredity") [x,y,Pair (sub,hy)]
      fun powerSet x hx = apply (Const "axm_exponent") [x,hx]
      fun law x y = apply (#proofProgram def_25_subclass) [x,y]
      fun restrict x y z hsub hz = apply (Fst (law x y)) [hsub,z,hz]
      fun memberFromEq t cls z eq h = tr (Lam ("k",TClass,In (Var "k") cls)) t z (sym z t eq) h
      val y = Var "y" and n = Var "n"
    in
      val thm_binary_union_set : TheoremRecord =
        let val pair = UPair vA vB
            val bound = App (Const "Union", pair)
            val rhs = Exists "w" TClass (And (In (Var "w") pair) (In z (Var "w")))
            val members = asT (Or (In z vA) (In z vB)) (Var "hz")
            fun witness s hs = ExIntro ("w",TClass,And (In (Var "w") pair) (In z (Var "w"))) s (Pair (hs,Var "hs"))
            val body = orElim members rhs
              ("hs",In z vA,witness vA (upL vA vB (Var "ha")))
              ("hs",In z vB,witness vB (upR vA vB (Var "hb")))
            val sub = App (Snd (law (binary vA vB) bound),
              Lam ("z",TClass,Lam ("hz",In z (binary vA vB),body)))
            val hbound = apply (Const "axm_union_set") [pair,pairSet vA vB (Var "ha") (Var "hb")]
            fun bind k t = k ("A",TClass,k ("B",TClass,t))
        in {id = 359,name = "thm_binary_union_set",
            statement = bind Pi (Impl (IsSet vA) (Impl (IsSet vB) (IsSet (binary vA vB)))),
            proofProgram = bind Lam (Lam ("ha",IsSet vA,Lam ("hb",IsSet vB,
              hereditary (binary vA vB) bound sub hbound)))} end

      (* Every marked element is a subset of P(P(P(A))) union {n}.
         The first coordinate is either empty or the triple singleton of a member of A. *)
      val thm_mark_set : TheoremRecord =
        let
          val p2 = Power (Power vA)
          val p3 = Power p2
          val base = binary p3 (sng n)
          val bound = Power base
          val setN = Var "hn"
          fun liftSingleton t cls ht =
            let val under = memberFromEq t cls y (elemEq t y (Var "hy")) ht
                val sub = App (Snd (law (sng t) cls),Lam ("y",TClass,Lam ("hy",In y (sng t),under)))
            in asT (In (sng t) (Power cls)) (Pair (setSng t (setOfMem t cls ht),sub)) end
          val h1 = liftSingleton a vA (Fst (Var "ha"))
          val h2 = liftSingleton (sng a) (Power vA) h1
          val h3 = liftSingleton (sng (sng a)) p2 h2
          val emptyInP3 = asT (In e0 p3) (Pair (setE0,App (#proofProgram thm_95_emptyset_subset_all,p2)))
          fun inBase t h = restrict p3 base t (apply (#proofProgram thm_76_union_subset_left) [p3,sng n]) h
          val nInBase = restrict (sng n) base n (apply (#proofProgram thm_77_union_subset_right) [p3,sng n]) (selfIn n setN)
          fun below t ht =
            let val ty = In y base
                val byCases = orElim (upCases t n y (Var "hy")) ty
                    ("e",Eq y t,memberFromEq t base y (Var "e") (inBase t ht))
                    ("e",Eq y n,memberFromEq n base y (Var "e") nInBase)
            in App (Snd (law (UPair t n) base),Lam ("y",TClass,Lam ("hy",In y (UPair t n),byCases))) end
          fun place t ht setZ eq =
            let val prop = Lam ("q",TClass,Subset (Var "q") base)
                val toZ = tr prop (UPair t n) z (sym z (UPair t n) eq) (below t ht)
            in asT (In z bound) (Pair (setZ,toZ)) end
          val setZ = setOfMem z (mark vA n) (Var "hz")
          val headerCase = place e0 emptyInP3 setZ (Snd (Var "hdr"))
          val payloadCase = ExElim (Snd (Var "pay")) (In z bound)
            ("a",TClass,And (In a vA) (Eq z (taggedElement a n))) "ha"
            (place (sss a) h3 setZ (Snd (Var "ha")))
          val into = orElim (asT (memMark z vA n) (Var "hz")) (In z bound)
            ("hdr",header z n,headerCase) ("pay",payload z vA n,payloadCase)
          val sub = App (Snd (law (mark vA n) bound),Lam ("z",TClass,Lam ("hz",In z (mark vA n),into)))
          val p3Set = powerSet p2 (powerSet (Power vA) (powerSet vA (Var "hA")))
          val baseSet = apply (#proofProgram thm_binary_union_set) [p3,sng n,p3Set,setSng n setN]
          fun bind k t = k ("A",TClass,k ("n",TClass,t))
        in {id = 360,name = "thm_mark_set",
            statement = bind Pi (Impl (IsSet vA) (Impl (IsSet n) (IsSet (mark vA n)))),
            proofProgram = bind Lam (Lam ("hA",IsSet vA,Lam ("hn",IsSet n,
                 hereditary (mark vA n) bound sub (powerSet base baseSet))))} end

      val thm_dunaev_pair_set : TheoremRecord =
        let val first = mark vA tag1 and second = mark vB tag2
            val firstSet = apply (#proofProgram thm_mark_set) [vA,tag1,Fst (Var "h"),setTag1]
            val secondSet = apply (#proofProgram thm_mark_set) [vB,tag2,Snd (Var "h"),setTag2]
            val input = And (IsSet vA) (IsSet vB)
        in {id = 361,name = "thm_dunaev_pair_set",
            statement = Forall "A" TClass (Forall "B" TClass (Impl input (IsSet (dpr vA vB)))),
            proofProgram = Lam ("A",TClass,Lam ("B",TClass,Lam ("h",input,
              apply (#proofProgram thm_binary_union_set) [first,second,firstSet,secondSet])))} end
    end

    (* 322. #8114 MKTD1 thm_dunaev_first_projection in MKTD3: pr1((A, B)) = A, from the definitions (was pst_dunaev_pr1). *)
    val thm_322_dunaev_pr1_derived : TheoremRecord = {
      id = 322,
      name = "thm_dunaev_pr1_derived",
      statement = statementFor "DunaevPr1" vA,
      proofProgram = proofFor "DunaevPr1" tag1 tag2 vA vB true
    }
    (* 323. #8114 MKTD1 thm_dunaev_second_projection in MKTD3: pr2((A, B)) = B, from the definitions (was pst_dunaev_pr2). *)
    val thm_323_dunaev_pr2_derived : TheoremRecord = {
      id = 323,
      name = "thm_dunaev_pr2_derived",
      statement = statementFor "DunaevPr2" vB,
      proofProgram = proofFor "DunaevPr2" tag2 tag1 vB vA false
    }
  end

end;
