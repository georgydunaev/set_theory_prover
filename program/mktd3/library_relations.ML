(**
  set_theory_prover/program/mktd3/library_relations.ML
  Relations as classes of Dunaev pairs, Cantor's theorem, fixed points.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryRelations =
struct

  open LibraryMembership

  local
    val f = Var "F" and x = Var "x" and y = Var "y" and i = Var "i"
    fun value i = App (App (Const "ValOf", f), i)
    fun sing a = App (Const "Singleton", a)
    fun union a = App (Const "Union", a)
    val image = App (App (Const "Image", f), sing x)
    fun ext a b byMember = App (App (App (Const "axm_extensionality", a), b), byMember)
    fun asType ty proof = Let ("p%", ty, proof, Var "p%")
    fun sym a b proof = App (App (App (equalityProof "pst_eq_sym", a), b), proof)
    fun setFromMember a b proof = ExIntro ("A", TClass, In a (Var "A")) b proof
    fun selfIn a proof = App (App (#proofProgram thm_71_singleton_self_in, a), proof)
    fun elemEq a b proof = App (App (App (#proofProgram thm_90_singleton_elem_eq, a), b), proof)
    fun bindFx constructor body = constructor ("F", TClass, constructor ("x", TClass, body))
  in
    val thm_image_of_singleton : TheoremRecord =
      let
        val witness = And (In i (sing x)) (Eq (value i) y)
        val members = And (IsSet y) (Exists "i" TClass witness)
        val hy = asType members (Var "hy")
        val atX = Transport (TClass, Lam ("k", TClass, Eq (value (Var "k")) y), i, x,
                    elemEq x i (Fst (Var "hi")), Snd (Var "hi"))
        val eqYX = sym (value x) y (ExElim (Snd hy) (Eq (value x) y) ("i", TClass, witness) "hi" atX)
        val forward = Lam ("hy", In y image,
          Let ("equal", Eq y (value x), eqYX,
            Pair (Transport (TClass, Lam ("z", TClass, IsSet (Var "z")), y, value x,
                             Var "equal", Fst hy), Var "equal")))
        val hy' = Var "hy"
        val backward = Lam ("hy", In y (sing (value x)),
          Pair (setFromMember y (sing (value x)) hy',
                ExIntro ("i", TClass, witness) x
                  (Pair (selfIn x (Var "hx"), sym y (value x) (elemEq (value x) y hy')))))
      in {id = 347, name = "thm_image_of_singleton",
          statement = bindFx Pi (Impl (IsSet x) (Eq image (sing (value x)))),
          proofProgram = bindFx Lam (Lam ("hx", IsSet x,
            ext image (sing (value x)) (Lam ("y", TClass, Pair (forward, backward)))))} end

    val thm_union_singleton : TheoremRecord =
      let val a = Var "A"
          val witness = And (In i (sing a)) (In y i)
          val lhs = union (sing a)
          val forward = Lam ("hy", In y lhs,
            ExElim (asType (Exists "i" TClass witness) (Var "hy")) (In y a)
              ("i", TClass, witness) "hi"
              (Transport (TClass, Lam ("k", TClass, In y (Var "k")), i, a,
                          elemEq a i (Fst (Var "hi")), Snd (Var "hi"))))
          val backward = Lam ("hy", In y a, ExIntro ("i", TClass, witness) a
            (Pair (selfIn a (Var "ha"), Var "hy")))
      in {id = 348, name = "thm_union_singleton",
          statement = Forall "A" TClass (Impl (IsSet a) (Eq lhs a)),
          proofProgram = Lam ("A", TClass, Lam ("ha", IsSet a,
            ext lhs a (Lam ("y", TClass, Pair (forward, backward)))))} end

    val thm_104_family_value_vs_image : TheoremRecord =
      let val v = value x
          val imageEq = App (App (App (#proofProgram thm_image_of_singleton, f), x), Var "hx")
          val collapse = App (App (#proofProgram thm_union_singleton, v), Var "hv")
      in {id = 104, name = "thm_family_value_vs_image",
          statement = bindFx Pi (Impl (IsSet x) (Impl (IsSet v) (Eq v (union image)))),
          proofProgram = bindFx Lam (Lam ("hx", IsSet x, Lam ("hv", IsSet v,
            Transport (TClass, Lam ("k", TClass, Eq v (union (Var "k"))), sing v, image,
                       sym image (sing v) imageEq, sym (union (sing v)) v collapse))))} end
  end

  val thm_indexed_union_closed_elim : TheoremRecord =
    let val u = Var "U" and d = Var "D" and f = Var "F"
        val closure = App (Const "IndexedUnionClosed",u)
        val image = App (App (Const "Image",f),d)
        val conclusion = In (App (Const "Union",image)) u
        val premises = indexedUnionPremises u d f
        val law = Let ("p",indexedUnionBody u,Var "closed",Var "p")
    in {id = 105, name = "thm_indexed_union_closed_elim",
        statement = Forall "U" TClass (Impl closure
          (Forall "D" TClass (Forall "F" TClass (Impl premises conclusion)))),
        proofProgram = Lam ("U",TClass,Lam ("closed",closure,law))} end

  val thm_106_dunaev_rel_inverse_involutive : TheoremRecord = {
    id = 106,
    name = "thm_dunaev_rel_inverse_involutive",
    statement =
      Forall "R" TClass (
        Forall "x" TClass (
          Forall "y" TClass (
            let
              val invR = App (Const "RelConverse", Var "R")
              val invInvR = App (Const "RelConverse", invR)
            in
              Impl (Forall "u" TClass (
                      Forall "v" TClass (
                        Iff (In (App (App (Const "DOPair", Var "u"), Var "v")) invR) (In (App (App (Const "DOPair", Var "v"), Var "u")) (Var "R")))))
                   (Impl (Forall "u" TClass (
                            Forall "v" TClass (
                              Iff (In (App (App (Const "DOPair", Var "u"), Var "v")) invInvR) (In (App (App (Const "DOPair", Var "v"), Var "u")) invR))))
                         (Iff (In (App (App (Const "DOPair", Var "x"), Var "y")) (Var "R")) (In (App (App (Const "DOPair", Var "x"), Var "y")) invInvR)))
            end))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("x", TClass,
          Lam ("y", TClass,
            let
              val invR = App (Const "RelConverse", Var "R")
              val invInvR = App (Const "RelConverse", invR)
            in
              Lam ("hInv1",
                Forall "u" TClass (
                  Forall "v" TClass (
                    Iff (In (App (App (Const "DOPair", Var "u"), Var "v")) invR) (In (App (App (Const "DOPair", Var "v"), Var "u")) (Var "R")))),
                Lam ("hInv2",
                  Forall "u" TClass (
                    Forall "v" TClass (
                      Iff (In (App (App (Const "DOPair", Var "u"), Var "v")) invInvR) (In (App (App (Const "DOPair", Var "v"), Var "u")) invR))),
                  Pair (
                    Lam ("hInR", In (App (App (Const "DOPair", Var "x"), Var "y")) (Var "R"),
                      App (Snd (App (App (Var "hInv2", Var "x"), Var "y")),
                           App (Snd (App (App (Var "hInv1", Var "y"), Var "x")), Var "hInR"))),
                    Lam ("hInInv2", In (App (App (Const "DOPair", Var "x"), Var "y")) invInvR,
                      App (Fst (App (App (Var "hInv1", Var "y"), Var "x")),
                           App (Fst (App (App (Var "hInv2", Var "x"), Var "y")), Var "hInInv2"))))))
            end)))
  }

  local
    val a = Var "A" and b = Var "B" and c = Var "C" and z = Var "z"
    fun inter x y = App (App (Const "BinInter", x), y)
    fun union x y = App (App (Const "BinUnion", x), y)
    fun membership def x y = App (App (App (def, x), y), z)
    fun meet x y = membership (#proofProgram def_57_binary_inter) x y
    fun join x y = membership (#proofProgram def_56_binary_union) x y
    fun use law h = App (Fst law, h)
    fun intro law h = App (Snd law, h)
    fun inJoin x y side h =
      let val r = Var "R"
      in intro (join x y) (Lam ("R", TProp, Lam ("left", Impl (In z x) r,
           Lam ("right", Impl (In z y) r, App (Var side, h))))) end
    fun either h goal x left y right = App (App (App (h, goal),
          Lam ("hx", In z x, left)), Lam ("hy", In z y, right))
    fun equality id name lhs rhs forward backward : TheoremRecord =
      let fun bind k body = k ("A", TClass, k ("B", TClass, k ("C", TClass, body)))
          val both = Pair (Lam ("h", In z lhs, forward), Lam ("h", In z rhs, backward))
      in {id = id, name = name, statement = bind Pi (Eq lhs rhs),
          proofProgram = bind Lam (App (App (App (Const "axm_extensionality", lhs), rhs),
                                        Lam ("z", TClass, both)))} end
  in
    val thm_107_inter_assoc =
      let val ab = inter a b and bc = inter b c
          val left = use (meet ab c) (Var "h")
          val right = use (meet a bc) (Var "h")
          val hab = use (meet a b) (Fst left)
          val hbc = use (meet b c) (Snd right)
      in equality 107 "thm_inter_assoc" (inter ab c) (inter a bc)
           (intro (meet a bc) (Pair (Fst hab, intro (meet b c) (Pair (Snd hab, Snd left)))))
           (intro (meet ab c) (Pair (intro (meet a b) (Pair (Fst right, Fst hbc)), Snd hbc))) end

    val thm_108_union_distrib_inter =
      let
        val bc = inter b c and ab = union a b and ac = union a c
        val lhs = union a bc and rhs = inter ab ac
        val inBC = use (meet b c) (Var "hy")
        val leftCase = Pair (inJoin a b "left" (Var "hx"), inJoin a c "left" (Var "hx"))
        val rightCase = Pair (inJoin a b "right" (Fst inBC), inJoin a c "right" (Snd inBC))
        val forward = either (use (join a bc) (Var "h")) (In z rhs)
                          a (intro (meet ab ac) leftCase) bc (intro (meet ab ac) rightCase)
        val both = use (meet ab ac) (Var "h")
        val fromA = inJoin a bc "left" (Var "hx")
        val fromC = inJoin a bc "right" (intro (meet b c) (Pair (Var "hb", Var "hy")))
        val fromB = Let ("hb", In z b, Var "hy",
                      either (use (join a c) (Snd both)) (In z lhs) a fromA c fromC)
        val backward = either (use (join a b) (Fst both)) (In z lhs) a fromA b fromB
      in equality 108 "thm_union_distrib_inter" lhs rhs forward backward end
  end

  (* 109. Dunaev Tagged Ordered Pair Simultaneous Coordinate Equality (Ticket 694):
          forall a b c d. DOPair(a, b) = DOPair(c, d) -> (a = c /\ b = d) *)
  val thm_109_dunaev_pair_fst_snd_eq : TheoremRecord = {
    id = 109,
    name = "thm_dunaev_pair_fst_snd_eq",
    statement =
      Forall "a" TClass (
        Forall "b" TClass (
          Forall "c" TClass (
            Forall "d" TClass (
              Impl (Eq (App (App (Const "DOPair", Var "a"), Var "b"))
                       (App (App (Const "DOPair", Var "c"), Var "d")))
                   (And (Eq (Var "a") (Var "c"))
                        (Eq (Var "b") (Var "d"))))))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("c", TClass,
            Lam ("d", TClass,
              App (App (App (App (#proofProgram thm_64_dunaev_pair_injectivity, Var "a"), Var "b"), Var "c"), Var "d")))))
  }

  (* 110. Constructive Cantor Diagonalization on Class Subclasses:
          forall A F D.
            (forall x. (x in D -> (x in A /\ (x in ValOf(F, x) -> False))) /\
                       ((x in A /\ (x in ValOf(F, x) -> False)) -> x in D)) ->
            (exists a. a in A /\ (forall z. (z in D -> z in ValOf(F, a)) /\ (z in ValOf(F, a) -> z in D))) ->
            False *)
  val thm_110_cantor_no_surjection_power : TheoremRecord = {
    id = 110,
    name = "thm_cantor_no_surjection_power",
    statement =
      Forall "A" TClass (
        Forall "F" TClass (
          Forall "D" TClass (
            let
              val diagSpec =
                Forall "x" TClass (
                  Iff (In (Var "x") (Var "D"))
                      (And (In (Var "x") (Var "A"))
                           (Impl (In (Var "x") (App (App (Const "ValOf", Var "F"), Var "x"))) (Const "False"))))
              val surjHyp =
                Exists "a" TClass (
                  And (In (Var "a") (Var "A"))
                      (Forall "z" TClass (
                        Iff (In (Var "z") (Var "D"))
                            (In (Var "z") (App (App (Const "ValOf", Var "F"), Var "a"))))))
            in
              Impl diagSpec (Impl surjHyp (Const "False"))
            end))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("F", TClass,
          Lam ("D", TClass,
            let
              val diagSpec =
                Forall "x" TClass (
                  Iff (In (Var "x") (Var "D"))
                      (And (In (Var "x") (Var "A"))
                           (Impl (In (Var "x") (App (App (Const "ValOf", Var "F"), Var "x"))) (Const "False"))))
              val surjHyp =
                Exists "a" TClass (
                  And (In (Var "a") (Var "A"))
                      (Forall "z" TClass (
                        Iff (In (Var "z") (Var "D"))
                            (In (Var "z") (App (App (Const "ValOf", Var "F"), Var "a"))))))
            in
              Lam ("hDiag", diagSpec,
                Lam ("hSurj", surjHyp,
                  ExElim (Var "hSurj") (Const "False")
                    ("a", TClass,
                     And (In (Var "a") (Var "A"))
                         (Forall "z" TClass (
                            Iff (In (Var "z") (Var "D"))
                                (In (Var "z") (App (App (Const "ValOf", Var "F"), Var "a"))))))
                    "hA"
                  (let
                    val aVar = Var "a"
                    val hInA = Fst (Var "hA")
                    val hEqAll = Snd (Var "hA")
                    val fa = App (App (Const "ValOf", Var "F"), aVar)
                    val hDiagA = App (Var "hDiag", aVar)
                    val hEqA = App (hEqAll, aVar)
                    val notInD =
                      Lam ("hInD", In aVar (Var "D"),
                        App (Snd (App (Fst hDiagA, Var "hInD")),
                             App (Fst hEqA, Var "hInD")))
                    val notInFa =
                      Lam ("hInFa", In aVar fa,
                        App (notInD, App (Snd hEqA, Var "hInFa")))
                    val inDProof =
                      App (Snd hDiagA, Pair (hInA, notInFa))
                  in
                    App (notInD, inDProof)
                  end)))
            end)))
  }

  (* 111. Transitivity Preservation under Ordinal Successor:
          forall a x.
            ((forall u. u in a -> Subset(u, a)) /\ (Subset(x, a) -> Subset(x, SuccOrd(a)))) ->
            (x in a -> Subset(x, SuccOrd(a))) *)
  val thm_111_ord_succ_trans : TheoremRecord = {
    id = 111,
    name = "thm_ord_succ_trans",
    statement =
      Forall "a" TClass (
        Forall "x" TClass (
          Impl (And (Forall "u" TClass (Impl (In (Var "u") (Var "a")) (Subset (Var "u") (Var "a"))))
                    (Impl (Subset (Var "x") (Var "a")) (Subset (Var "x") (App (Const "SuccOrd", Var "a")))))
               (Impl (In (Var "x") (Var "a"))
                     (Subset (Var "x") (App (Const "SuccOrd", Var "a")))))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("x", TClass,
          Lam ("hTransSucc",
            And (Forall "u" TClass (Impl (In (Var "u") (Var "a")) (Subset (Var "u") (Var "a"))))
                (Impl (Subset (Var "x") (Var "a")) (Subset (Var "x") (App (Const "SuccOrd", Var "a")))),
            Lam ("hxInA", In (Var "x") (Var "a"),
              App (Snd (Var "hTransSucc"),
                   App (App (Fst (Var "hTransSucc"), Var "x"), Var "hxInA"))))))
  }

  val thm_112_knaster_tarski_post_fixed : TheoremRecord = {
    id = 112,
    name = "thm_knaster_tarski_post_fixed",
    statement =
      Forall "F" TClass (
        Forall "A" TClass (
          Forall "X" TClass (
            let
              val fA = App (App (Const "ValOf", Var "F"), Var "A")
              val fX = App (App (Const "ValOf", Var "F"), Var "X")
              val mono =
                Forall "B" TClass (
                  Forall "C" TClass (
                    Impl (Subset (Var "B") (Var "C"))
                         (Subset (App (App (Const "ValOf", Var "F"), Var "B"))
                                 (App (App (Const "ValOf", Var "F"), Var "C")))))
            in
              Impl mono
                   (Impl (And (Subset (Var "A") (Var "X")) (Subset fX (Var "X")))
                         (Subset fA (Var "X")))
            end))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("A", TClass,
          Lam ("X", TClass,
            let
              val fA = App (App (Const "ValOf", Var "F"), Var "A")
              val fX = App (App (Const "ValOf", Var "F"), Var "X")
              val mono =
                Forall "B" TClass (
                  Forall "C" TClass (
                    Impl (Subset (Var "B") (Var "C"))
                         (Subset (App (App (Const "ValOf", Var "F"), Var "B"))
                                 (App (App (Const "ValOf", Var "F"), Var "C")))))
              val subElimFAX = Fst (App (App (#proofProgram def_25_subclass, fA), fX))
              val subElimFXX = Fst (App (App (#proofProgram def_25_subclass, fX), Var "X"))
              val subIntroFAX = Snd (App (App (#proofProgram def_25_subclass, fA), Var "X"))
            in
              Lam ("hMono", mono,
                Lam ("hPost", And (Subset (Var "A") (Var "X")) (Subset fX (Var "X")),
                  let
                    val hSubFAX = App (App (App (Var "hMono", Var "A"), Var "X"), Fst (Var "hPost"))
                    val hAllFAX = App (subElimFAX, hSubFAX)
                    val hAllFXX = App (subElimFXX, Snd (Var "hPost"))
                  in
                    App (subIntroFAX,
                      Lam ("z", TClass,
                        Lam ("hz", In (Var "z") fA,
                          App (App (hAllFXX, Var "z"),
                               App (App (hAllFAX, Var "z"), Var "hz")))))
                  end))
            end)))
  }

  (* 113. Relational Composition Associativity Witness Unpack/Repack over Dunaev Pairs:
          forall R S T x w.
            (exists v. (exists u. [x, u]_D in R /\ [u, v]_D in S) /\ [v, w]_D in T) ->
            (exists u. [x, u]_D in R /\ (exists v. [u, v]_D in S /\ [v, w]_D in T)) *)
  val thm_113_dunaev_rel_comp_assoc_proj : TheoremRecord = {
    id = 113,
    name = "thm_dunaev_rel_comp_assoc_proj",
    statement =
      Forall "R" TClass (
        Forall "S" TClass (
          Forall "T" TClass (
            Forall "x" TClass (
              Forall "w" TClass (
                let
                  fun dp a b = App (App (Const "DOPair", a), b)
                  val lhs =
                    Exists "v" TClass (
                      And (Exists "u" TClass (
                             And (In (dp (Var "x") (Var "u")) (Var "R"))
                                 (In (dp (Var "u") (Var "v")) (Var "S"))))
                          (In (dp (Var "v") (Var "w")) (Var "T")))
                  val rhs =
                    Exists "u" TClass (
                      And (In (dp (Var "x") (Var "u")) (Var "R"))
                          (Exists "v" TClass (
                             And (In (dp (Var "u") (Var "v")) (Var "S"))
                                 (In (dp (Var "v") (Var "w")) (Var "T")))))
                in
                  Impl lhs rhs
                end))))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("S", TClass,
          Lam ("T", TClass,
            Lam ("x", TClass,
              Lam ("w", TClass,
                let
                  fun dp a b = App (App (Const "DOPair", a), b)
                  val lhs =
                    Exists "v" TClass (
                      And (Exists "u" TClass (
                             And (In (dp (Var "x") (Var "u")) (Var "R"))
                                 (In (dp (Var "u") (Var "v")) (Var "S"))))
                          (In (dp (Var "v") (Var "w")) (Var "T")))
                in
                  Lam ("hComp", lhs,
                    let
                      val inR = In (dp (Var "x") (Var "u")) (Var "R")
                      val inS = In (dp (Var "u") (Var "v")) (Var "S")
                      val inT = In (dp (Var "v") (Var "w")) (Var "T")
                      val innerRhs = ("v", TClass, And inS inT)
                      val rhs = Exists "u" TClass (And inR (Exists "v" TClass (And inS inT)))
                    in
                      ExElim (Var "hComp") rhs ("v", TClass, And (Exists "u" TClass (And inR inS)) inT) "hv"
                        (ExElim (Fst (Var "hv")) rhs ("u", TClass, And inR inS) "hu"
                          (ExIntro ("u", TClass, And inR (Exists "v" TClass (And inS inT))) (Var "u")
                            (Pair (Fst (Var "hu"),
                                   ExIntro innerRhs (Var "v") (Pair (Snd (Var "hu"), Snd (Var "hv")))))))
                    end)
                end)))))
  }

  val thm_114_universe_power_pair_closure : TheoremRecord = {
    id = 114,
    name = "thm_universe_power_pair_closure",
    statement =
      Forall "U" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            let
              fun dp a b = App (App (Const "DOPair", a), b)
              val powClosure =
                Forall "X" TClass (
                  Impl (In (Var "X") (Var "U")) (In (Power (Var "X")) (Var "U")))
              val pairClosure =
                Forall "X" TClass (
                  Forall "Y" TClass (
                    Impl (And (In (Var "X") (Var "U")) (In (Var "Y") (Var "U")))
                         (In (dp (Var "X") (Var "Y")) (Var "U"))))
            in
              Impl (And powClosure pairClosure)
                   (Impl (And (In (Var "A") (Var "U")) (In (Var "B") (Var "U")))
                         (In (dp (Power (Var "A")) (Power (Var "B"))) (Var "U")))
            end))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            let
              fun dp a b = App (App (Const "DOPair", a), b)
              val powClosure =
                Forall "X" TClass (
                  Impl (In (Var "X") (Var "U")) (In (Power (Var "X")) (Var "U")))
              val pairClosure =
                Forall "X" TClass (
                  Forall "Y" TClass (
                    Impl (And (In (Var "X") (Var "U")) (In (Var "Y") (Var "U")))
                         (In (dp (Var "X") (Var "Y")) (Var "U"))))
            in
              Lam ("hUniv", And powClosure pairClosure,
                Lam ("hAB", And (In (Var "A") (Var "U")) (In (Var "B") (Var "U")),
                  let
                    val hPowA = App (App (Fst (Var "hUniv"), Var "A"), Fst (Var "hAB"))
                    val hPowB = App (App (Fst (Var "hUniv"), Var "B"), Snd (Var "hAB"))
                  in
                    App (App (App (Snd (Var "hUniv"), Power (Var "A")), Power (Var "B")),
                         Pair (hPowA, hPowB))
                  end))
            end)))
  }

end;
