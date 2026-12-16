(**
  set_theory_prover/program/mktd3/library/library_membership.ML
  Membership, inclusion, singletons, unordered pairs, unions and intersections.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryMembership =
struct

  open LibraryNaturals

  (* 62. Russell Class Non-Sethood Contradiction -- Pure Constructive Proof by Argon (Zero ax_russell_diagonal) *)
  val thm_62_russell_class_not_set : TheoremRecord = {
    id = 62,
    name = "thm_russell_class_not_set",
    statement = Impl (Exists "R" TClass (And (IsSet (Var "R")) (Forall "x" TClass (Iff (In (Var "x") (Var "R")) (And (IsSet (Var "x")) (Impl (In (Var "x") (Var "x")) (Const "False"))))))) (Const "False"),
    proofProgram =
      let
        val hypType = Exists "R" TClass (And (IsSet (Var "R")) (Forall "x" TClass (Iff (In (Var "x") (Var "R")) (And (IsSet (Var "x")) (Impl (In (Var "x") (Var "x")) (Const "False"))))))
      in
        Lam ("hExists", hypType,
          ExElim (Var "hExists") (Const "False")
            ("R", TClass, And (IsSet (Var "R")) (Forall "x" TClass (Iff (In (Var "x") (Var "R")) (And (IsSet (Var "x")) (Impl (In (Var "x") (Var "x")) (Const "False"))))))
            "hPairR"
          (let
            val rVar = Var "R"
            val hPair = Var "hPairR"
            val hSet = Fst hPair
            val hDefAll = Snd hPair
            val hDefInst = App (hDefAll, rVar)
            (* hDefInst : Iff (In rVar rVar) (And (IsSet rVar) (Impl (In rVar rVar) False)) *)
            val fwd = Fst hDefInst
            val bwd = Snd hDefInst
            (* Derive notRInR : Impl (In rVar rVar) False *)
            val notRInR =
              Lam ("hIn", In rVar rVar,
                App (Snd (App (fwd, Var "hIn")), Var "hIn"))
            (* Derive rInR : In rVar rVar *)
            val rInRProof = App (bwd, Pair (hSet, notRInR))
          in
            App (notRInR, rInRProof)
          end))
      end
  }

  (* 63. Dunaev Tagged Pair Projections for Arbitrary Classes (Sets & Proper Classes) *)
  val thm_63_dunaev_tagged_pair_proj : TheoremRecord = {
    id = 63,
    name = "thm_dunaev_tagged_pair_proj",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          And (Eq (App (Const "DunaevPr1", App (App (Const "DOPair", Var "A"), Var "B"))) (Var "A"))
              (Eq (App (Const "DunaevPr2", App (App (Const "DOPair", Var "A"), Var "B"))) (Var "B")))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Pair (
            App (App (Const "pst_dunaev_pr1", Var "A"), Var "B"),
            App (App (Const "pst_dunaev_pr2", Var "A"), Var "B")
          )))
  }

  (* 64. Dunaev Tagged Pair Injectivity for Arbitrary Classes (Sets & Proper Classes) *)
  val thm_64_dunaev_pair_injectivity : TheoremRecord = {
    id = 64,
    name = "thm_dunaev_pair_injectivity",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          Forall "C" TClass (
            Forall "D" TClass (
              Impl (Eq (App (App (Const "DOPair", Var "A"), Var "B"))
                       (App (App (Const "DOPair", Var "C"), Var "D")))
                   (And (Eq (Var "A") (Var "C"))
                        (Eq (Var "B") (Var "D"))))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("C", TClass,
            Lam ("D", TClass,
              let
                val pAB = App (App (Const "DOPair", Var "A"), Var "B")
                val pCD = App (App (Const "DOPair", Var "C"), Var "D")
              in
                Lam ("hEq", Eq pAB pCD,
                  let
                    val projAB = App (App (#proofProgram thm_63_dunaev_tagged_pair_proj, Var "A"), Var "B")
                    val projCD = App (App (#proofProgram thm_63_dunaev_tagged_pair_proj, Var "C"), Var "D")
                    val pr1AB = Fst projAB
                    val pr1CD = Fst projCD
                    val symPr1AB = App (App (App (equalityProof "pst_eq_sym", App (Const "DunaevPr1", pAB)), Var "A"), pr1AB)
                    val congPr1 = App (App (App (equalityProof "pst_eq_cong_pr1", pAB), pCD), Var "hEq")
                    val step1 = App (App (App (App (App (equalityProof "pst_eq_trans", Var "A"), App (Const "DunaevPr1", pAB)), App (Const "DunaevPr1", pCD)), symPr1AB), congPr1)
                    val eqAC = App (App (App (App (App (equalityProof "pst_eq_trans", Var "A"), App (Const "DunaevPr1", pCD)), Var "C"), step1), pr1CD)

                    val pr2AB = Snd projAB
                    val pr2CD = Snd projCD
                    val symPr2AB = App (App (App (equalityProof "pst_eq_sym", App (Const "DunaevPr2", pAB)), Var "B"), pr2AB)
                    val congPr2 = App (App (App (equalityProof "pst_eq_cong_pr2", pAB), pCD), Var "hEq")
                    val step2 = App (App (App (App (App (equalityProof "pst_eq_trans", Var "B"), App (Const "DunaevPr2", pAB)), App (Const "DunaevPr2", pCD)), symPr2AB), congPr2)
                    val eqBD = App (App (App (App (App (equalityProof "pst_eq_trans", Var "B"), App (Const "DunaevPr2", pCD)), Var "D"), step2), pr2CD)
                  in
                    Pair (eqAC, eqBD)
                  end)
              end))))
  }

  (* 65. Empty Set Elimination via Extensionality:
         forall X. (forall z. z in X -> False) -> X = EmptySet.
         The converse direction is the definition def_empty_set; this
         derived direction is the useful elimination rule for proving equality
         to the empty class. *)
  val thm_65_empty_set_elim : TheoremRecord = {
    id = 65,
    name = "thm_empty_set_elim",
    statement =
      Forall "X" TClass (
        Impl (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False")))
             (Eq (Var "X") EmptySet)),
    proofProgram =
      Lam ("X", TClass,
        Lam ("h", Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False")),
          App (App (App (#proofProgram axm_27_extensionality, Var "X"), EmptySet),
            Lam ("z", TClass,
              Pair (
                Lam ("hz", In (Var "z") (Var "X"),
                  App (App (Const "pst_false_elim", In (Var "z") EmptySet),
                       App (App (Var "h", Var "z"), Var "hz"))),
                Lam ("hz", In (Var "z") EmptySet,
                  App (App (Const "pst_false_elim", In (Var "z") (Var "X")),
                       App (App (Const "pst_empty_no_elements", Var "z"), Var "hz")))
              )))))
  }

  (* 66. Every set belongs to the Universal Class V:
         forall x. Set(x) -> x in V
         Derived from universal_class definition (thm_24) instantiated at X := V and Refl V. *)
  val thm_66_every_set_in_v : TheoremRecord = {
    id = 66,
    name = "thm_every_set_in_v",
    statement = Forall "x" TClass (Impl (IsSet (Var "x")) (In (Var "x") UnivV)),
    proofProgram =
      Lam ("x", TClass,
        Snd (App (App (Fst (App (#proofProgram def_24_universal_class, UnivV)), Refl UnivV), Var "x")))
  }

  val thm_67_in_v_is_set : TheoremRecord = {
    id = 67,
    name = "thm_in_v_is_set",
    statement = Forall "x" TClass (Impl (In (Var "x") UnivV) (IsSet (Var "x"))),
    proofProgram =
      Lam ("x", TClass,
        Fst (App (App (Fst (App (#proofProgram def_24_universal_class, UnivV)), Refl UnivV), Var "x")))
  }

  (* 68. The Empty Set belongs to the Universal Class V:
         EmptySet in V
         Derived from thm_66_every_set_in_v and pst_empty_set. *)
  val thm_68_emptyset_in_v : TheoremRecord = {
    id = 68,
    name = "thm_emptyset_in_v",
    statement = In EmptySet UnivV,
    proofProgram =
      App (App (#proofProgram thm_66_every_set_in_v, EmptySet), Const "pst_empty_set")
  }

  (* 69. Omega belongs to the Universal Class V:
         omega in V
         Derived from thm_66_every_set_in_v and thm_45_omega_set. *)
  val thm_69_omega_in_v : TheoremRecord = {
    id = 69,
    name = "thm_omega_in_v",
    statement = In Omega UnivV,
    proofProgram =
      App (App (#proofProgram thm_66_every_set_in_v, Omega), #proofProgram thm_45_omega_set)
  }

  (* 70. The Powerset of Omega is a Set:
         Set(Power(omega))
         Derived from axm_29_exponent and thm_45_omega_set. *)
  val thm_70_power_omega_is_set : TheoremRecord = {
    id = 70,
    name = "thm_power_omega_is_set",
    statement = IsSet (Power Omega),
    proofProgram =
      App (App (#proofProgram axm_29_exponent, Omega), #proofProgram thm_45_omega_set)
  }

  (* 71. Every Set Belongs to its Singleton Class:
         forall a. Set(a) -> a in Singleton(a)
         Derived from def_60_singleton and Refl. *)
  val thm_71_singleton_self_in : TheoremRecord = {
    id = 71,
    name = "thm_singleton_self_in",
    statement = Forall "a" TClass (Impl (IsSet (Var "a")) (In (Var "a") (App (Const "Singleton", Var "a")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hSetA", IsSet (Var "a"),
          App (Snd (App (App (#proofProgram def_60_singleton, Var "a"), Var "a")),
               Pair (Var "hSetA", Refl (Var "a")))))
  }

  (* 72/73. Pair introduction requires sethood of the introduced element.
     Proper classes cannot be members of an unordered pair. *)
  val thm_72_upair_left_in : TheoremRecord = {
    id = 72,
    name = "thm_upair_left_in",
    statement = Forall "a" TClass (Forall "b" TClass
      (Impl (IsSet (Var "a")) (In (Var "a") (UPair (Var "a") (Var "b"))))),
    proofProgram = Lam ("a", TClass, Lam ("b", TClass, Lam ("hSetA", IsSet (Var "a"),
      App (Snd (App (App (App (#proofProgram def_61_upair, Var "a"), Var "b"), Var "a")),
        Pair (Var "hSetA", Lam ("C", TProp,
          Lam ("fa", Impl (Eq (Var "a") (Var "a")) (Var "C"),
            Lam ("fb", Impl (Eq (Var "a") (Var "b")) (Var "C"),
              App (Var "fa", Refl (Var "a"))))))))))
  }

  val thm_73_upair_right_in : TheoremRecord = {
    id = 73,
    name = "thm_upair_right_in",
    statement = Forall "a" TClass (Forall "b" TClass
      (Impl (IsSet (Var "b")) (In (Var "b") (UPair (Var "a") (Var "b"))))),
    proofProgram = Lam ("a", TClass, Lam ("b", TClass, Lam ("hSetB", IsSet (Var "b"),
      App (Snd (App (App (App (#proofProgram def_61_upair, Var "a"), Var "b"), Var "b")),
        Pair (Var "hSetB", Lam ("C", TProp,
          Lam ("fa", Impl (Eq (Var "b") (Var "a")) (Var "C"),
            Lam ("fb", Impl (Eq (Var "b") (Var "b")) (Var "C"),
              App (Var "fb", Refl (Var "b"))))))))))
  }

  (* 74. Binary Intersection is a Subclass of Left Operand:
         forall A B. Subset(BinInter(A, B), A)
         Derived from def_25_subclass and def_57_binary_inter. *)
  val thm_74_inter_subset_left : TheoremRecord = {
    id = 74,
    name = "thm_inter_subset_left",
    statement = Forall "A" TClass (Forall "B" TClass (Subset (App (App (Const "BinInter", Var "A"), Var "B")) (Var "A"))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          let
            val interAB = App (App (Const "BinInter", Var "A"), Var "B")
          in
            App (Snd (App (App (#proofProgram def_25_subclass, interAB), Var "A")),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") interAB,
                     Fst (App (Fst (App (App (App (#proofProgram def_57_binary_inter, Var "A"), Var "B"), Var "z")), Var "hz")))))
          end))
  }

  (* 75. Binary Intersection is a Subclass of Right Operand:
         forall A B. Subset(BinInter(A, B), B)
         Derived from def_25_subclass and def_57_binary_inter. *)
  val thm_75_inter_subset_right : TheoremRecord = {
    id = 75,
    name = "thm_inter_subset_right",
    statement = Forall "A" TClass (Forall "B" TClass (Subset (App (App (Const "BinInter", Var "A"), Var "B")) (Var "B"))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          let
            val interAB = App (App (Const "BinInter", Var "A"), Var "B")
          in
            App (Snd (App (App (#proofProgram def_25_subclass, interAB), Var "B")),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") interAB,
                     Snd (App (Fst (App (App (App (#proofProgram def_57_binary_inter, Var "A"), Var "B"), Var "z")), Var "hz")))))
          end))
  }

  (* 76. Left Operand is a Subclass of Binary Union:
         forall A B. Subset(A, BinUnion(A, B))
         Derived from def_25_subclass and def_56_binary_union. *)
  val thm_76_union_subset_left : TheoremRecord = {
    id = 76,
    name = "thm_union_subset_left",
    statement = Forall "A" TClass (Forall "B" TClass (Subset (Var "A") (App (App (Const "BinUnion", Var "A"), Var "B")))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          let
            val unionAB = App (App (Const "BinUnion", Var "A"), Var "B")
          in
            App (Snd (App (App (#proofProgram def_25_subclass, Var "A"), unionAB)),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") (Var "A"),
                     App (Snd (App (App (App (#proofProgram def_56_binary_union, Var "A"), Var "B"), Var "z")),
                          Lam ("C", TProp,
                            Lam ("fa", Impl (In (Var "z") (Var "A")) (Var "C"),
                              Lam ("fb", Impl (In (Var "z") (Var "B")) (Var "C"),
                                App (Var "fa", Var "hz"))))))))
          end))
  }

  (* 77. Right Operand is a Subclass of Binary Union:
         forall A B. Subset(B, BinUnion(A, B))
         Derived from def_25_subclass and def_56_binary_union. *)
  val thm_77_union_subset_right : TheoremRecord = {
    id = 77,
    name = "thm_union_subset_right",
    statement = Forall "A" TClass (Forall "B" TClass (Subset (Var "B") (App (App (Const "BinUnion", Var "A"), Var "B")))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          let
            val unionAB = App (App (Const "BinUnion", Var "A"), Var "B")
          in
            App (Snd (App (App (#proofProgram def_25_subclass, Var "B"), unionAB)),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") (Var "B"),
                     App (Snd (App (App (App (#proofProgram def_56_binary_union, Var "A"), Var "B"), Var "z")),
                          Lam ("C", TProp,
                            Lam ("fa", Impl (In (Var "z") (Var "A")) (Var "C"),
                              Lam ("fb", Impl (In (Var "z") (Var "B")) (Var "C"),
                                App (Var "fb", Var "hz"))))))))
          end))
  }

  (* 78. Self-Intersection is a Subclass of Self:
         forall A. Subset(BinInter(A, A), A)
         Derived from thm_74_inter_subset_left. *)
  val thm_78_inter_idem_subset : TheoremRecord = {
    id = 78,
    name = "thm_inter_idem_subset",
    statement = Forall "A" TClass (Subset (App (App (Const "BinInter", Var "A"), Var "A")) (Var "A")),
    proofProgram =
      Lam ("A", TClass,
        App (App (#proofProgram thm_74_inter_subset_left, Var "A"), Var "A"))
  }

  (* 79. Self is a Subclass of Self-Union:
         forall A. Subset(A, BinUnion(A, A))
         Derived from thm_76_union_subset_left. *)
  val thm_79_union_idem_subset : TheoremRecord = {
    id = 79,
    name = "thm_union_idem_subset",
    statement = Forall "A" TClass (Subset (Var "A") (App (App (Const "BinUnion", Var "A"), Var "A"))),
    proofProgram =
      Lam ("A", TClass,
        App (App (#proofProgram thm_76_union_subset_left, Var "A"), Var "A"))
  }

  (* 80. Intersection of a Set with Any Class is a Set:
         forall A B. Set(A) -> Set(BinInter(A, B))
         Derived from axm_28_heredity and thm_74_inter_subset_left. *)
  val thm_80_inter_set_left : TheoremRecord = {
    id = 80,
    name = "thm_inter_set_left",
    statement = Forall "A" TClass (Forall "B" TClass (Impl (IsSet (Var "A")) (IsSet (App (App (Const "BinInter", Var "A"), Var "B"))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("hSetA", IsSet (Var "A"),
            let
              val interAB = App (App (Const "BinInter", Var "A"), Var "B")
            in
              App (App (App (#proofProgram axm_28_heredity, interAB), Var "A"),
                   Pair (App (App (#proofProgram thm_74_inter_subset_left, Var "A"), Var "B"), Var "hSetA"))
            end)))
  }

  (* 81. Semi-Singleton Subset Characterization (Foundations ch. 110):
         forall s A x y. ((s c= A) /\ (forall u v. ((u in s) /\ (v in s)) -> (u = v)))
           -> (((x in s) /\ (y in s)) -> ((x in A) /\ (x = y)))
         Lambda-term proof establishing both elementhood in A and uniqueness. *)
  val thm_81_semi_singleton_sub_char : TheoremRecord = {
    id = 81,
    name = "thm_semi_singleton_sub_char",
    statement =
      Forall "s" TClass (
        Forall "A" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              Impl
                (And (Subset (Var "s") (Var "A"))
                     (Forall "u" TClass (Forall "v" TClass (
                        Impl (And (In (Var "u") (Var "s")) (In (Var "v") (Var "s")))
                             (Eq (Var "u") (Var "v"))))))
                (Impl
                  (And (In (Var "x") (Var "s")) (In (Var "y") (Var "s")))
                  (And (In (Var "x") (Var "A")) (Eq (Var "x") (Var "y")))))))),
    proofProgram =
      Lam ("s", TClass,
        Lam ("A", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              Lam ("hSSS",
                And (Subset (Var "s") (Var "A"))
                    (Forall "u" TClass (Forall "v" TClass (
                       Impl (And (In (Var "u") (Var "s")) (In (Var "v") (Var "s")))
                            (Eq (Var "u") (Var "v"))))),
                Lam ("hXY", And (In (Var "x") (Var "s")) (In (Var "y") (Var "s")),
                  let
                    val hSub = Fst (Var "hSSS")
                    val hUniq = Snd (Var "hSSS")
                    val hSubDef = Fst (App (App (#proofProgram def_25_subclass, Var "s"), Var "A"))
                    val hXinA = App (App (hSubDef, hSub), Var "x")
                  in
                    Pair (App (hXinA, Fst (Var "hXY")),
                          App (App (App (hUniq, Var "x"), Var "y"), Var "hXY"))
                  end))))))
  }

  (* 82. On the domain, ValOf(F,x) is bounded by any class containing
     every fibre member s with (x,s) in F. Dom(F) supplies a witness that
     rules out the off-domain branch of ValOf. *)
  val thm_82_family_value_eval : TheoremRecord =
    let
      val f = Var "F" and x = Var "x" and z = Var "z"
      val s = Var "s" and u = Var "u"
      val value = App (App (Const "ValOf", f), x)
      val inDomain = In x (App (Const "Dom", f))
      val represented = In (App (App (Const "DOPair", x), s)) f
      val hasValue = Exists "s" TClass represented
      val bound = Forall "s" TClass (Impl represented (Subset s z))
      val target = In u z
      val witness = And represented (In u s)
      val inFibre = Exists "s" TClass witness
      val absent = Impl hasValue (Const "False")
      val member = Let ("m", And (IsSet u) (Or inFibre absent), Var "hu", Var "m")
      val domain = Let ("d", And (IsSet x) hasValue, Var "hx", Var "d")
      val sub = App (App (Var "bound", s), Fst (Var "hs"))
      val below = App (Fst (App (App (#proofProgram def_25_subclass, s), z)), sub)
      val fromFibre = Lam ("e", inFibre, ExElim (Var "e") target ("s", TClass, witness) "hs"
                        (App (App (below, u), Snd (Var "hs"))))
      val contradiction = App (Var "absent", Snd domain)
      val fromAbsent = Lam ("absent", absent,
        Let ("bottom", Pi ("P", TProp, Var "P"), contradiction, App (Var "bottom", target)))
      val intoZ = Lam ("u", TClass, Lam ("hu", In u value,
                    orElim inFibre absent (Snd member) target fromFibre fromAbsent))
    in {
      id = 82, name = "thm_family_value_eval",
      statement = Forall "F" TClass (Forall "x" TClass (Forall "z" TClass
        (Impl inDomain (Impl bound (Subset value z))))),
      proofProgram = Lam ("F", TClass, Lam ("x", TClass, Lam ("z", TClass,
        Lam ("hx", inDomain, Lam ("bound", bound,
          App (Snd (App (App (#proofProgram def_25_subclass, value), z)), intoZ))))))
    } end

  (* 83. Membership of a Dunaev pair in SigmaModel(F) computes to the two
     component conditions by the dependent-sum membership definition. *)
  val thm_83_sigma_model_proj : TheoremRecord =
    let
      val b = Var "F" and x = Var "x" and y = Var "y"
      val member = In (App (App (Const "DOPair", x), y)) (App (Const "SigmaModel", b))
      val components = And (In x (App (Const "Dom", b)))
                           (In y (App (App (Const "ValOf", b), x)))
    in {
      id = 83, name = "thm_sigma_model_proj",
      statement = Forall "F" TClass (Forall "x" TClass (Forall "y" TClass (Impl member components))),
      proofProgram = Lam ("F", TClass, Lam ("x", TClass, Lam ("y", TClass,
        Lam ("p", member, Var "p"))))
    } end

  (* 84. Apply the section supplied by membership in the pointwise PiModel. *)
  val thm_84_pi_model_elim : TheoremRecord =
    let
      val b = Var "F" and f = Var "f" and x = Var "x"
      val domain = App (Const "Dom", b)
      fun fibreAt t = In (App (App (Const "ValOf", f), t)) (App (App (Const "ValOf", b), t))
      val member = In f (App (Const "PiModel", b))
      val section = Forall "u" TClass (Impl (In (Var "u") domain) (fibreAt (Var "u")))
      val parts = Let ("p", And (IsSet f) section, Var "hf", Var "p")
    in {
      id = 84, name = "thm_pi_model_elim",
      statement = Forall "F" TClass (Forall "f" TClass (Forall "x" TClass
        (Impl member (Impl (In x domain) (fibreAt x))))),
      proofProgram = Lam ("F", TClass, Lam ("f", TClass, Lam ("x", TClass,
        Lam ("hf", member, App (Snd parts, x)))))
    } end

  (* 85. Dependent Conditional True-Branch Elimination (if_dep, Entry thm_dependent_conditional_true):
         forall (Phi : Prop) (T1 : Phi -> Prop) (T2 : (Phi -> False) -> Prop).
           ((forall (h : Phi). T1(h)) /\ (forall (nh : Phi -> False). T2(nh)))
             -> forall (h : Phi). T1(h) *)
  val thm_85_if_dep_true_branch : TheoremRecord = {
    id = 85,
    name = "thm_if_dep_true_branch",
    statement =
      Pi ("Phi", TProp,
        Pi ("T1", Pi ("_", Var "Phi", TProp),
          Pi ("T2", Pi ("_", Impl (Var "Phi") (Const "False"), TProp),
            Impl
              (And (Pi ("h", Var "Phi", App (Var "T1", Var "h")))
                   (Pi ("nh", Impl (Var "Phi") (Const "False"), App (Var "T2", Var "nh"))))
              (Pi ("h", Var "Phi", App (Var "T1", Var "h")))))),
    proofProgram =
      Lam ("Phi", TProp,
        Lam ("T1", Pi ("_", Var "Phi", TProp),
          Lam ("T2", Pi ("_", Impl (Var "Phi") (Const "False"), TProp),
            Lam ("branches",
              And (Pi ("h", Var "Phi", App (Var "T1", Var "h")))
                  (Pi ("nh", Impl (Var "Phi") (Const "False"), App (Var "T2", Var "nh"))),
              Lam ("h", Var "Phi",
                App (Fst (Var "branches"), Var "h"))))))
  }

  (* 86. Dependent Conditional False-Branch Elimination (if_dep, Entry thm_dependent_conditional_true):
         forall (Phi : Prop) (T1 : Phi -> Prop) (T2 : (Phi -> False) -> Prop).
           ((forall (h : Phi). T1(h)) /\ (forall (nh : Phi -> False). T2(nh)))
             -> forall (nh : Phi -> False). T2(nh) *)
  val thm_86_if_dep_false_branch : TheoremRecord = {
    id = 86,
    name = "thm_if_dep_false_branch",
    statement =
      Pi ("Phi", TProp,
        Pi ("T1", Pi ("_", Var "Phi", TProp),
          Pi ("T2", Pi ("_", Impl (Var "Phi") (Const "False"), TProp),
            Impl
              (And (Pi ("h", Var "Phi", App (Var "T1", Var "h")))
                   (Pi ("nh", Impl (Var "Phi") (Const "False"), App (Var "T2", Var "nh"))))
              (Pi ("nh", Impl (Var "Phi") (Const "False"), App (Var "T2", Var "nh")))))),
    proofProgram =
      Lam ("Phi", TProp,
        Lam ("T1", Pi ("_", Var "Phi", TProp),
          Lam ("T2", Pi ("_", Impl (Var "Phi") (Const "False"), TProp),
            Lam ("branches",
              And (Pi ("h", Var "Phi", App (Var "T1", Var "h")))
                  (Pi ("nh", Impl (Var "Phi") (Const "False"), App (Var "T2", Var "nh"))),
              Lam ("nh", Impl (Var "Phi") (Const "False"),
                App (Snd (Var "branches"), Var "nh"))))))
  }

  val thm_87_model_stratification_trans : TheoremRecord = {
    id = 87,
    name = "thm_model_stratification_trans",
    statement =
      Forall "W" TClass (
        Forall "E" TClass (
          Forall "T" TClass (
            Forall "F" TClass (
              let
                val mW = App (Const "mu_A", Var "W")
                val mE = App (Const "mu_A", Var "E")
                val mT = App (Const "mu_A", Var "T")
                val mF = App (Const "mu_A", Var "F")
              in
                Impl
                  (And (Subset mW mE) (And (Subset mE mT) (Subset mT mF)))
                  (Subset mW mF)
              end)))),
    proofProgram =
      Lam ("W", TClass,
        Lam ("E", TClass,
          Lam ("T", TClass,
            Lam ("F", TClass,
              let
                val mW = App (Const "mu_A", Var "W")
                val mE = App (Const "mu_A", Var "E")
                val mT = App (Const "mu_A", Var "T")
                val mF = App (Const "mu_A", Var "F")
                val subElimWE = Fst (App (App (#proofProgram def_25_subclass, mW), mE))
                val subElimET = Fst (App (App (#proofProgram def_25_subclass, mE), mT))
                val subElimTF = Fst (App (App (#proofProgram def_25_subclass, mT), mF))
                val subIntroWF = Snd (App (App (#proofProgram def_25_subclass, mW), mF))
              in
                Lam ("hStrat", And (Subset mW mE) (And (Subset mE mT) (Subset mT mF)),
                  App (subIntroWF,
                    Lam ("z", TClass,
                      Lam ("hz", In (Var "z") mW,
                        let
                          val hWE = App (subElimWE, Fst (Var "hStrat"))
                          val hET = App (subElimET, Fst (Snd (Var "hStrat")))
                          val hTF = App (subElimTF, Snd (Snd (Var "hStrat")))
                        in
                          App (App (hTF, Var "z"),
                            App (App (hET, Var "z"),
                              App (App (hWE, Var "z"), Var "hz")))
                        end))))
              end))))
  }

  (* 88. Dunaev Tagged Ordered Pair First-Projection Beta Law (Foundations ch. 100):
         forall x y. DunaevPr1(DOPair(x, y)) = x *)
  val thm_88_dunaev_pair_fst_beta : TheoremRecord = {
    id = 88,
    name = "thm_dunaev_pair_fst_beta",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Eq (App (Const "DunaevPr1", App (App (Const "DOPair", Var "x"), Var "y")))
             (Var "x"))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          App (App (Const "pst_dunaev_pr1", Var "x"), Var "y")))
  }

  (* 89. Dunaev Tagged Ordered Pair Second-Projection Beta Law (Foundations ch. 100):
         forall x y. DunaevPr2(DOPair(x, y)) = y *)
  val thm_89_dunaev_pair_snd_beta : TheoremRecord = {
    id = 89,
    name = "thm_dunaev_pair_snd_beta",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Eq (App (Const "DunaevPr2", App (App (Const "DOPair", Var "x"), Var "y")))
             (Var "y"))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          App (App (Const "pst_dunaev_pr2", Var "x"), Var "y")))
  }

  (* 90. Singleton Membership Inversion: forall a z. (z in {a}) -> (z = a) *)
  val thm_90_singleton_elem_eq : TheoremRecord = {
    id = 90,
    name = "thm_singleton_elem_eq",
    statement =
      Forall "a" TClass (
        Forall "z" TClass (
          Impl (In (Var "z") (App (Const "Singleton", Var "a")))
               (Eq (Var "z") (Var "a")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("z", TClass,
          Lam ("hz", In (Var "z") (App (Const "Singleton", Var "a")),
            Snd (App (Fst (App (App (#proofProgram def_60_singleton, Var "a"), Var "z")), Var "hz")))))
  }

  (* 91. Singleton Left Subclass of Unordered Pair:
         forall a b. Subset(Singleton(a), UPair(a, b))
         Derived from def_25_subclass, thm_90_singleton_elem_eq, and def_61_upair. *)
  val thm_91_singleton_subset_upair_left : TheoremRecord = {
    id = 91,
    name = "thm_singleton_subset_upair_left",
    statement =
      Forall "a" TClass (
        Forall "b" TClass (
          Subset (App (Const "Singleton", Var "a")) (UPair (Var "a") (Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          let
            val singA = App (Const "Singleton", Var "a")
            val upAB = UPair (Var "a") (Var "b")
          in
            App (Snd (App (App (#proofProgram def_25_subclass, singA), upAB)),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") singA,
                     let
                       val hEq = App (App (App (#proofProgram thm_90_singleton_elem_eq, Var "a"), Var "z"), Var "hz")
                       val hOr =
                         Lam ("C", TProp,
                           Lam ("fa", Impl (Eq (Var "z") (Var "a")) (Var "C"),
                             Lam ("fb", Impl (Eq (Var "z") (Var "b")) (Var "C"),
                               App (Var "fa", hEq))))
                     in
                       App (Snd (App (App (App (#proofProgram def_61_upair, Var "a"), Var "b"), Var "z")),
                         Pair (ExIntro ("Y", TClass, In (Var "z") (Var "Y")) singA (Var "hz"), hOr))
                     end)))
          end))
  }

  (* 92. Singleton Right Subclass of Unordered Pair:
         forall a b. Subset(Singleton(b), UPair(a, b))
         Derived from def_25_subclass, thm_90_singleton_elem_eq, and def_61_upair. *)
  val thm_92_singleton_subset_upair_right : TheoremRecord = {
    id = 92,
    name = "thm_singleton_subset_upair_right",
    statement =
      Forall "a" TClass (
        Forall "b" TClass (
          Subset (App (Const "Singleton", Var "b")) (UPair (Var "a") (Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          let
            val singB = App (Const "Singleton", Var "b")
            val upAB = UPair (Var "a") (Var "b")
          in
            App (Snd (App (App (#proofProgram def_25_subclass, singB), upAB)),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") singB,
                     let
                       val hEq = App (App (App (#proofProgram thm_90_singleton_elem_eq, Var "b"), Var "z"), Var "hz")
                       val hOr =
                         Lam ("C", TProp,
                           Lam ("fa", Impl (Eq (Var "z") (Var "a")) (Var "C"),
                             Lam ("fb", Impl (Eq (Var "z") (Var "b")) (Var "C"),
                               App (Var "fb", hEq))))
                     in
                       App (Snd (App (App (App (#proofProgram def_61_upair, Var "a"), Var "b"), Var "z")),
                         Pair (ExIntro ("Y", TClass, In (Var "z") (Var "Y")) singB (Var "hz"), hOr))
                     end)))
          end))
  }

  (* 93. Binary Intersection is a Subclass of Binary Union:
         forall A B. Subset(BinInter(A, B), BinUnion(A, B))
         Derived from def_25_subclass, thm_74_inter_subset_left, and thm_76_union_subset_left. *)
  val thm_93_inter_subset_union : TheoremRecord = {
    id = 93,
    name = "thm_inter_subset_union",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          Subset (App (App (Const "BinInter", Var "A"), Var "B"))
                 (App (App (Const "BinUnion", Var "A"), Var "B")))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          let
            val interAB = App (App (Const "BinInter", Var "A"), Var "B")
            val unionAB = App (App (Const "BinUnion", Var "A"), Var "B")
            val hSubLeft = App (App (#proofProgram thm_74_inter_subset_left, Var "A"), Var "B")
            val hSubUnion = App (App (#proofProgram thm_76_union_subset_left, Var "A"), Var "B")
            val hInterToA = App (Fst (App (App (#proofProgram def_25_subclass, interAB), Var "A")), hSubLeft)
            val hAToUnion = App (Fst (App (App (#proofProgram def_25_subclass, Var "A"), unionAB)), hSubUnion)
            val hTrans =
              App (App (App (App (App (#proofProgram thm_34_subset_trans, interAB), Var "A"), unionAB), hInterToA), hAToUnion)
          in
            App (Snd (App (App (#proofProgram def_25_subclass, interAB), unionAB)), hTrans)
          end))
  }

  (* 94. Intersection of Any Class with a Set is a Set (Right Operand):
         forall A B. Set(B) -> Set(BinInter(A, B))
         Derived from axm_28_heredity and thm_75_inter_subset_right. *)
  val thm_94_inter_set_right : TheoremRecord = {
    id = 94,
    name = "thm_inter_set_right",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          Impl (IsSet (Var "B"))
               (IsSet (App (App (Const "BinInter", Var "A"), Var "B"))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("hSetB", IsSet (Var "B"),
            let
              val interAB = App (App (Const "BinInter", Var "A"), Var "B")
            in
              App (App (App (#proofProgram axm_28_heredity, interAB), Var "B"),
                   Pair (App (App (#proofProgram thm_75_inter_subset_right, Var "A"), Var "B"), Var "hSetB"))
            end)))
  }

  (* 95. Empty Set is a Subclass of Every Class (Folded Subset Form):
         forall X. Subset(EmptySet, X)
         Derived from def_25_subclass and thm_26_emptyset_is_subclass. *)
  val thm_95_emptyset_subset_all : TheoremRecord = {
    id = 95,
    name = "thm_emptyset_subset_all",
    statement = Forall "X" TClass (Subset EmptySet (Var "X")),
    proofProgram =
      Lam ("X", TClass,
        App (Snd (App (App (#proofProgram def_25_subclass, EmptySet), Var "X")),
             App (#proofProgram thm_26_emptyset_is_subclass, Var "X")))
  }

  (* 96. Subclass Antisymmetry via Extensionality:
         forall X Y. (Subset(X, Y) /\ Subset(Y, X)) -> X = Y
         Derived from def_25_subclass and axm_27_extensionality. *)
  val thm_96_subset_antisym : TheoremRecord = {
    id = 96,
    name = "thm_subset_antisym",
    statement =
      Forall "X" TClass (
        Forall "Y" TClass (
          Impl (And (Subset (Var "X") (Var "Y")) (Subset (Var "Y") (Var "X")))
               (Eq (Var "X") (Var "Y")))),
    proofProgram =
      Lam ("X", TClass,
        Lam ("Y", TClass,
          Lam ("hSubPair", And (Subset (Var "X") (Var "Y")) (Subset (Var "Y") (Var "X")),
            let
              val hXY = App (Fst (App (App (#proofProgram def_25_subclass, Var "X"), Var "Y")), Fst (Var "hSubPair"))
              val hYX = App (Fst (App (App (#proofProgram def_25_subclass, Var "Y"), Var "X")), Snd (Var "hSubPair"))
            in
              App (App (App (#proofProgram axm_27_extensionality, Var "X"), Var "Y"),
                   Lam ("z", TClass,
                     Pair (App (hXY, Var "z"), App (hYX, Var "z"))))
            end)))
  }

  (* 97. Universal Subclass Criterion (Classes of Sets are Subclasses of V):
         forall A. (forall z. z in A -> Set(z)) -> Subset(A, V)
         Derived from def_25_subclass and thm_66_every_set_in_v. *)
  val thm_97_every_set_subset_v : TheoremRecord = {
    id = 97,
    name = "thm_every_set_subset_v",
    statement =
      Forall "A" TClass (
        Impl (Forall "z" TClass (Impl (In (Var "z") (Var "A")) (IsSet (Var "z"))))
             (Subset (Var "A") UnivV)),
    proofProgram =
      Lam ("A", TClass,
        Lam ("hElemSet", Forall "z" TClass (Impl (In (Var "z") (Var "A")) (IsSet (Var "z"))),
          App (Snd (App (App (#proofProgram def_25_subclass, Var "A"), UnivV)),
               Lam ("z", TClass,
                 Lam ("hz", In (Var "z") (Var "A"),
                   App (App (#proofProgram thm_66_every_set_in_v, Var "z"),
                        App (App (Var "hElemSet", Var "z"), Var "hz")))))))
  }

  (* 98. Set-Valued Singleton Belongs to V:
         forall a. Set(Singleton(a)) -> Singleton(a) in V
         Derived from thm_66_every_set_in_v. *)
  val thm_98_singleton_in_v_if_set : TheoremRecord = {
    id = 98,
    name = "thm_singleton_in_v_if_set",
    statement =
      Forall "a" TClass (
        Impl (IsSet (App (Const "Singleton", Var "a")))
             (In (App (Const "Singleton", Var "a")) UnivV)),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hSetSing", IsSet (App (Const "Singleton", Var "a")),
          App (App (#proofProgram thm_66_every_set_in_v, App (Const "Singleton", Var "a")), Var "hSetSing")))
  }

  (* 99. The Powerset of Omega belongs to the Universal Class V:
         Power(omega) in V
         Derived from thm_66_every_set_in_v and thm_70_power_omega_is_set. *)
  val thm_99_power_omega_in_v : TheoremRecord = {
    id = 99,
    name = "thm_power_omega_in_v",
    statement = In (Power Omega) UnivV,
    proofProgram =
      App (App (#proofProgram thm_66_every_set_in_v, Power Omega), #proofProgram thm_70_power_omega_is_set)
  }

  (* 100. Binary Intersection is a Common Lower Bound for Subclass Inclusion:
          forall A B. Subset(BinInter(A, B), A) /\ Subset(BinInter(A, B), B)
          Derived from thm_74_inter_subset_left and thm_75_inter_subset_right. *)
  val thm_100_inter_subset_both : TheoremRecord = {
    id = 100,
    name = "thm_inter_subset_both",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          And (Subset (App (App (Const "BinInter", Var "A"), Var "B")) (Var "A"))
              (Subset (App (App (Const "BinInter", Var "A"), Var "B")) (Var "B")))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Pair (App (App (#proofProgram thm_74_inter_subset_left, Var "A"), Var "B"),
                App (App (#proofProgram thm_75_inter_subset_right, Var "A"), Var "B"))))
  }

  (* 101. def_semi_singleton Elimination / Characterization:
          forall s x y.
            (forall u v. u in s -> v in s -> u = v) ->
            x in s -> y in s -> x = y *)
  val thm_101_semi_singleton_eq : TheoremRecord = {
    id = 101,
    name = "thm_semi_singleton_eq",
    statement =
      Forall "s" TClass (
        Forall "x" TClass (
          Forall "y" TClass (
            Impl (Forall "u" TClass (
                    Forall "v" TClass (
                      Impl (In (Var "u") (Var "s"))
                           (Impl (In (Var "v") (Var "s"))
                                 (Eq (Var "u") (Var "v"))))))
                 (Impl (In (Var "x") (Var "s"))
                       (Impl (In (Var "y") (Var "s"))
                             (Eq (Var "x") (Var "y"))))))),
    proofProgram =
      Lam ("s", TClass,
        Lam ("x", TClass,
          Lam ("y", TClass,
            Lam ("hSemi",
              Forall "u" TClass (
                Forall "v" TClass (
                  Impl (In (Var "u") (Var "s"))
                       (Impl (In (Var "v") (Var "s"))
                             (Eq (Var "u") (Var "v"))))),
              Lam ("hx", In (Var "x") (Var "s"),
                Lam ("hy", In (Var "y") (Var "s"),
                  App (App (App (App (Var "hSemi", Var "x"), Var "y"), Var "hx"), Var "hy")))))))
  }

  (* 102. def_semi_singleton_subclass Projection:
          forall s A.
            (Subset(s, A) /\ (forall u v. u in s -> v in s -> u = v)) ->
            (Subset(s, A) /\ (forall u v. u in s -> v in s -> u = v)) *)
  val thm_102_semi_singleton_subclass_proj : TheoremRecord = {
    id = 102,
    name = "thm_semi_singleton_subclass_proj",
    statement =
      Forall "s" TClass (
        Forall "A" TClass (
          Impl (And (Subset (Var "s") (Var "A"))
                    (Forall "u" TClass (
                      Forall "v" TClass (
                        Impl (In (Var "u") (Var "s"))
                             (Impl (In (Var "v") (Var "s"))
                                   (Eq (Var "u") (Var "v")))))))
               (And (Subset (Var "s") (Var "A"))
                    (Forall "u" TClass (
                      Forall "v" TClass (
                        Impl (In (Var "u") (Var "s"))
                             (Impl (In (Var "v") (Var "s"))
                                   (Eq (Var "u") (Var "v"))))))))),
    proofProgram =
      Lam ("s", TClass,
        Lam ("A", TClass,
          Lam ("hSss",
            And (Subset (Var "s") (Var "A"))
                (Forall "u" TClass (
                  Forall "v" TClass (
                    Impl (In (Var "u") (Var "s"))
                         (Impl (In (Var "v") (Var "s"))
                               (Eq (Var "u") (Var "v")))))),
            Pair (Fst (Var "hSss"), Snd (Var "hSss")))))
  }

  (* 103. Closure step for lists formed with Dunaev tagged pairs:
          forall A L x xs.
            (forall a l. a in A -> l in L -> [a, l]_D in L) ->
            (x in A /\ xs in L) ->
            [x, xs]_D in L *)
  val thm_103_class_lists_dunaev_step : TheoremRecord = {
    id = 103,
    name = "thm_class_lists_dunaev_step",
    statement =
      Forall "A" TClass (
        Forall "L" TClass (
          Forall "x" TClass (
            Forall "xs" TClass (
              Impl (Forall "a" TClass (
                      Forall "l" TClass (
                        Impl (In (Var "a") (Var "A"))
                             (Impl (In (Var "l") (Var "L"))
                                   (In (App (App (Const "DOPair", Var "a"), Var "l")) (Var "L"))))))
                   (Impl (And (In (Var "x") (Var "A")) (In (Var "xs") (Var "L")))
                         (In (App (App (Const "DOPair", Var "x"), Var "xs")) (Var "L"))))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("L", TClass,
          Lam ("x", TClass,
            Lam ("xs", TClass,
              Lam ("hStep",
                Forall "a" TClass (
                  Forall "l" TClass (
                    Impl (In (Var "a") (Var "A"))
                         (Impl (In (Var "l") (Var "L"))
                               (In (App (App (Const "DOPair", Var "a"), Var "l")) (Var "L"))))),
                Lam ("hPair", And (In (Var "x") (Var "A")) (In (Var "xs") (Var "L")),
                  App (App (App (App (Var "hStep", Var "x"), Var "xs"), Fst (Var "hPair")), Snd (Var "hPair"))))))))
  }

  (* ---------------------------------------------------------------------- *)
  (* Records 115-220 were replaced on 2026-11-26 (#8096): most were instances  *)
  (* of logic lemmas named after unrelated theories (forcing, Yoneda, monads, *)
  (* sheaves, ...) and stated with uninterpreted constants. Nine specific set *)
  (* or equality facts keep their ids with accurate names; the rest became   *)
  (* the general lemmas 240-289 below (generated by abstracting atoms to      *)
  (* proposition and predicate variables, each re-checked by the MKTD3       *)
  (* checker). Old names: docs/REMOVED_DOCUMENTS.md.                          *)
  (* ---------------------------------------------------------------------- *)

  val thm_dunaev_pair_refl_conj : TheoremRecord = {
    id = 115,
    name = "thm_dunaev_pair_refl_conj",
    statement =
      Forall "P" TClass (
        Forall "x" TClass (
          Forall "p" TClass (
            let
              val checkPair = App (App (Const "DOPair", Var "x"), Var "p")
            in
              And (Eq checkPair checkPair)
                  (Impl (And (In (Var "p") (Var "P")) (In (Var "x") UnivV))
                        (And (Eq checkPair checkPair) (In (Var "x") UnivV)))
            end))),
    proofProgram =
      Lam ("P", TClass,
        Lam ("x", TClass,
          Lam ("p", TClass,
            let
              val checkPair = App (App (Const "DOPair", Var "x"), Var "p")
            in
              Pair (
                Refl checkPair,
                Lam ("hCond", And (In (Var "p") (Var "P")) (In (Var "x") UnivV),
                  Pair (Refl checkPair, Snd (Var "hCond"))))
            end)))
  }

  val thm_eq_sym_with_ord : TheoremRecord = {
    id = 116,
    name = "thm_eq_sym_with_ord",
    statement =
      Forall "F" TClass (
        Forall "a" TClass (
          let
            val fa = App (App (Const "ValOf", Var "F"), Var "a")
          in
            Impl (And (Ord (Var "a")) (Eq fa (Var "a")))
                 (And (Ord (Var "a")) (Eq (Var "a") fa))
          end)),
    proofProgram =
      Lam ("F", TClass,
        Lam ("a", TClass,
          let
            val fa = App (App (Const "ValOf", Var "F"), Var "a")
          in
            Lam ("hFix", And (Ord (Var "a")) (Eq fa (Var "a")),
              Pair (
                Fst (Var "hFix"),
                App (App (App (equalityProof "pst_eq_sym", fa), Var "a"), Snd (Var "hFix"))))
          end))
  }

  (* 117. B c= C1, B c= C2, both closed under unions of subclasses -> U B in C1 n C2
     (renamed 2026-11-26 from thm_club_intersection_closed, #8096) *)
  val thm_union_in_inter_of_union_closed : TheoremRecord = {
    id = 117,
    name = "thm_union_in_inter_of_union_closed",
    statement =
      Forall "C1" TClass (
        Forall "C2" TClass (
          Forall "B" TClass (
            let
              val uB = App (Const "Union", Var "B")
              val interC = App (App (Const "BinInter", Var "C1"), Var "C2")
              val cl1 = Forall "D" TClass (Impl (Subset (Var "D") (Var "C1")) (In (App (Const "Union", Var "D")) (Var "C1")))
              val cl2 = Forall "D" TClass (Impl (Subset (Var "D") (Var "C2")) (In (App (Const "Union", Var "D")) (Var "C2")))
            in
              Impl (And (And (Subset (Var "B") (Var "C1")) (Subset (Var "B") (Var "C2")))
                        (And cl1 cl2))
                   (In uB interC)
            end))),
    proofProgram =
      Lam ("C1", TClass,
        Lam ("C2", TClass,
          Lam ("B", TClass,
            let
              val uB = App (Const "Union", Var "B")
              val cl1 = Forall "D" TClass (Impl (Subset (Var "D") (Var "C1")) (In (App (Const "Union", Var "D")) (Var "C1")))
              val cl2 = Forall "D" TClass (Impl (Subset (Var "D") (Var "C2")) (In (App (Const "Union", Var "D")) (Var "C2")))
              val interIntro = Snd (App (App (App (#proofProgram def_57_binary_inter, Var "C1"), Var "C2"), uB))
            in
              Lam ("hClub",
                And (And (Subset (Var "B") (Var "C1")) (Subset (Var "B") (Var "C2")))
                    (And cl1 cl2),
                let
                  val hSub1 = Fst (Fst (Var "hClub"))
                  val hSub2 = Snd (Fst (Var "hClub"))
                  val hCl1 = Fst (Snd (Var "hClub"))
                  val hCl2 = Snd (Snd (Var "hClub"))
                  val in1 = App (App (hCl1, Var "B"), hSub1)
                  val in2 = App (App (hCl2, Var "B"), hSub2)
                in
                  App (interIntro, Pair (in1, in2))
                end)
            end)))
  }

  val thm_eq_sym_with_pair_member : TheoremRecord = {
    id = 119,
    name = "thm_eq_sym_with_pair_member",
    statement =
      Forall "u" TClass (
        Forall "v" TClass (
          Forall "p" TClass (
            Forall "b" TClass (
              let
                val up = App (App (Const "DOPair", Var "u"), Var "p")
              in
                Impl (And (In up (Var "b")) (Eq (Var "u") (Var "v")))
                     (And (In up (Var "b")) (Eq (Var "v") (Var "u")))
              end)))),
    proofProgram =
      Lam ("u", TClass,
        Lam ("v", TClass,
          Lam ("p", TClass,
            Lam ("b", TClass,
              let
                val up = App (App (Const "DOPair", Var "u"), Var "p")
              in
                Lam ("hBval", And (In up (Var "b")) (Eq (Var "u") (Var "v")),
                  Pair (
                    Fst (Var "hBval"),
                    App (App (App (equalityProof "pst_eq_sym", Var "u"), Var "v"), Snd (Var "hBval"))))
              end))))
  }

  (* 124. L c= L u emptyset /\ emptyset c= L
     (renamed 2026-11-26 from thm_dunaev_list_append_nil_right, #8096) *)
  val thm_subclass_union_empty : TheoremRecord = {
    id = 124,
    name = "thm_subclass_union_empty",
    statement =
      Forall "L" TClass (
        And (Subset (Var "L") (App (App (Const "BinUnion", Var "L"), EmptySet)))
            (Subset EmptySet (Var "L"))),
    proofProgram =
      Lam ("L", TClass,
        Pair (
          App (App (#proofProgram thm_76_union_subset_left, Var "L"), EmptySet),
          App (#proofProgram thm_26_emptyset_is_subclass, Var "L")))
  }

  val thm_subclass_transfer_pair_member : TheoremRecord = {
    id = 125,
    name = "thm_subclass_transfer_pair_member",
    statement =
      Forall "F" TClass (
        Forall "B" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              let
                val dp = App (App (Const "DOPair", Var "x"), Var "y")
              in
                Impl (And (Subset (Var "F") (Var "B"))
                          (And (In (Var "x") (Var "B")) (In dp (Var "F"))))
                     (And (In (Var "x") (Var "B")) (In dp (Var "B")))
              end)))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("B", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              let
                val dp = App (App (Const "DOPair", Var "x"), Var "y")
                val subElimFB = Fst (App (App (#proofProgram def_25_subclass, Var "F"), Var "B"))
              in
                Lam ("hFam",
                  And (Subset (Var "F") (Var "B"))
                      (And (In (Var "x") (Var "B")) (In dp (Var "F"))),
                  Pair (
                    Fst (Snd (Var "hFam")),
                    App (App (App (subElimFB, Fst (Var "hFam")), dp), Snd (Snd (Var "hFam")))))
              end))))
  }

  val thm_eq_sym_mutual_inverse_values : TheoremRecord = {
    id = 127,
    name = "thm_eq_sym_mutual_inverse_values",
    statement =
      Forall "Phi" TClass (
        Forall "Psi" TClass (
          Forall "u" TClass (
            let
              val phiPsiU = App (App (Const "ValOf", Var "Phi"), App (App (Const "ValOf", Var "Psi"), Var "u"))
              val psiPhiU = App (App (Const "ValOf", Var "Psi"), App (App (Const "ValOf", Var "Phi"), Var "u"))
            in
              Impl (And (Eq phiPsiU (Var "u")) (Eq psiPhiU (Var "u")))
                   (And (Eq (Var "u") phiPsiU) (Eq (Var "u") psiPhiU))
            end))),
    proofProgram =
      Lam ("Phi", TClass,
        Lam ("Psi", TClass,
          Lam ("u", TClass,
            let
              val phiPsiU = App (App (Const "ValOf", Var "Phi"), App (App (Const "ValOf", Var "Psi"), Var "u"))
              val psiPhiU = App (App (Const "ValOf", Var "Psi"), App (App (Const "ValOf", Var "Phi"), Var "u"))
            in
              Lam ("hRT", And (Eq phiPsiU (Var "u")) (Eq psiPhiU (Var "u")),
                Pair (
                  App (App (App (equalityProof "pst_eq_sym", phiPsiU), Var "u"), Fst (Var "hRT")),
                  App (App (App (equalityProof "pst_eq_sym", psiPhiU), Var "u"), Snd (Var "hRT"))))
            end)))
  }

  (* 129. Pos closed under Pt(.) and Vpot(.), u in Pos -> Pt(Vpot(u)) in Pos
     (renamed 2026-11-26 from thm_schrodinger_feynman_kac_positivity, #8096) *)
  val thm_closed_under_composite_value : TheoremRecord = {
    id = 129,
    name = "thm_closed_under_composite_value",
    statement =
      Forall "Pos" TClass (
        Forall "Pt" TClass (
          Forall "Vpot" TClass (
            Forall "u" TClass (
              let
                val ptPres =
                  Forall "f" TClass (
                    Impl (In (Var "f") (Var "Pos"))
                         (In (App (App (Const "ValOf", Var "Pt"), Var "f")) (Var "Pos")))
                val vPres =
                  Forall "f" TClass (
                    Impl (In (Var "f") (Var "Pos"))
                         (In (App (App (Const "ValOf", Var "Vpot"), Var "f")) (Var "Pos")))
                val vu = App (App (Const "ValOf", Var "Vpot"), Var "u")
                val ptvu = App (App (Const "ValOf", Var "Pt"), vu)
              in
                Impl (And ptPres (And vPres (In (Var "u") (Var "Pos"))))
                     (In ptvu (Var "Pos"))
              end)))),
    proofProgram =
      Lam ("Pos", TClass,
        Lam ("Pt", TClass,
          Lam ("Vpot", TClass,
            Lam ("u", TClass,
              let
                val ptPres =
                  Forall "f" TClass (
                    Impl (In (Var "f") (Var "Pos"))
                         (In (App (App (Const "ValOf", Var "Pt"), Var "f")) (Var "Pos")))
                val vPres =
                  Forall "f" TClass (
                    Impl (In (Var "f") (Var "Pos"))
                         (In (App (App (Const "ValOf", Var "Vpot"), Var "f")) (Var "Pos")))
                val vu = App (App (Const "ValOf", Var "Vpot"), Var "u")
              in
                Lam ("hFK", And ptPres (And vPres (In (Var "u") (Var "Pos"))),
                  let
                    val hPt = Fst (Var "hFK")
                    val hV = Fst (Snd (Var "hFK"))
                    val hu = Snd (Snd (Var "hFK"))
                    val hVuInPos = App (App (hV, Var "u"), hu)
                  in
                    App (App (hPt, vu), hVuInPos)
                  end)
              end))))
  }

  val thm_reflexive_pair_on_members : TheoremRecord = {
    id = 150,
    name = "thm_reflexive_pair_on_members",
    statement =
      Forall "R" TClass (
        Forall "A" TClass (
          let
            fun dp a b = App (App (Const "DOPair", a), b)
            val sat =
              Forall "x" TClass (
                Forall "y" TClass (
                  Impl (And (In (Var "x") (Var "A")) (In (dp (Var "x") (Var "y")) (Var "R")))
                       (In (Var "y") (Var "A"))))
            val reflR = Forall "x" TClass (In (dp (Var "x") (Var "x")) (Var "R"))
          in
            Impl (And sat reflR)
                 (Forall "x" TClass (
                   Impl (In (Var "x") (Var "A"))
                        (And (In (Var "x") (Var "A")) (In (dp (Var "x") (Var "x")) (Var "R")))))
          end)),
    proofProgram =
      Lam ("R", TClass,
        Lam ("A", TClass,
          let
            fun dp a b = App (App (Const "DOPair", a), b)
            val sat =
              Forall "x" TClass (
                Forall "y" TClass (
                  Impl (And (In (Var "x") (Var "A")) (In (dp (Var "x") (Var "y")) (Var "R")))
                       (In (Var "y") (Var "A"))))
            val reflR = Forall "x" TClass (In (dp (Var "x") (Var "x")) (Var "R"))
          in
            Lam ("hSatRefl", And sat reflR,
              Lam ("x", TClass,
                Lam ("hxA", In (Var "x") (Var "A"),
                  let
                    val hReflX = App (Snd (Var "hSatRefl"), Var "x")
                    val hInA = App (App (App (Fst (Var "hSatRefl"), Var "x"), Var "x"), Pair (Var "hxA", hReflX))
                  in
                    Pair (hInA, hReflX)
                  end)))
          end))
  }

  (* 240. exists a, exists b, phi -> exists b, exists a, phi
     (general form of former records 118) *)
  val thm_exists_exists_swap : TheoremRecord = {
    id = 240,
    name = "thm_exists_exists_swap",
    statement =
      let
        val pred1 = Pi ("_", TClass, TProp)
        val pred2 = Pi ("_", TClass, Pi ("_", TClass, TProp))
        val body = And (App (Var "p1", Var "a"))
                       (And (App (App (Var "p2", Var "b"), Var "a")) (App (App (Var "p3", Var "a"), Var "b")))
      in
        Pi ("p1", pred1, Pi ("p2", pred2, Pi ("p3", pred2,
          Impl (Exists "a" TClass (Exists "b" TClass body))
               (Exists "b" TClass (Exists "a" TClass body)))))
      end,
    proofProgram =
      let
        val pred1 = Pi ("_", TClass, TProp)
        val pred2 = Pi ("_", TClass, Pi ("_", TClass, TProp))
        val body = And (App (Var "p1", Var "a"))
                       (And (App (App (Var "p2", Var "b"), Var "a")) (App (App (Var "p3", Var "a"), Var "b")))
        val goal = Exists "b" TClass (Exists "a" TClass body)
      in
        Lam ("p1", pred1, Lam ("p2", pred2, Lam ("p3", pred2,
          Lam ("h", Exists "a" TClass (Exists "b" TClass body),
            ExElim (Var "h") goal ("a", TClass, Exists "b" TClass body) "ha"
              (ExElim (Var "ha") goal ("b", TClass, body) "hb"
                (ExIntro ("b", TClass, Exists "a" TClass body) (Var "b")
                  (ExIntro ("a", TClass, body) (Var "a") (Var "hb"))))))))
      end
  }

end;
