(**
  set_theory_prover/program/mktd3/library/library_set_axioms.ML
  The definitions of set theory and the set axioms as records.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibrarySetAxioms =
struct

  open LibraryLogic

  (*****************************************************************************)
  (* PART 3: CLASS & SET THEORY THEOREMS (FROM foundations.ML)                 *)
  (*****************************************************************************)

  (* 21. isSet Definition: forall X. Set(X) <-> exists Y. X in Y *)
  val def_21_is_set : TheoremRecord = {
    id = 21,
    name = "def_is_set",
    statement = Forall "X" TClass (Iff (IsSet (Var "X")) (Exists "Y" TClass (In (Var "X") (Var "Y")))),
    proofProgram =
      Lam ("X", TClass,
        DefIff (IsSet (Var "X")) (Exists "Y" TClass (In (Var "X") (Var "Y"))))
  }

  (* 22. isProper Definition: forall K. Proper(K) <-> ~ Set(K) *)
  val def_22_is_proper : TheoremRecord = {
    id = 22,
    name = "def_is_proper",
    statement = Forall "K" TClass (Iff (IsProper (Var "K")) (Impl (IsSet (Var "K")) (Const "False"))),
    proofProgram =
      Lam ("K", TClass,
        DefIff (IsProper (Var "K")) (Impl (IsSet (Var "K")) (Const "False")))
  }

  (* 23. empty_set Definition: forall X. X = EmptySet <-> forall z. ~ (z in X) *)
  val def_23_empty_set : TheoremRecord = {
    id = 23,
    name = "def_empty_set",
    statement = Forall "X" TClass (Iff (Eq (Var "X") EmptySet) (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False")))),
    proofProgram =
      Lam ("X", TClass,
        Pair (
          Lam ("hEq", Eq (Var "X") EmptySet,
            Lam ("z", TClass,
              Lam ("hzX", In (Var "z") (Var "X"),
                let
                  val hzEmpty =
                    App (
                      App (
                        App (
                          App (
                            App (equalityProof "pst_eq_subst", Lam ("C", TClass, In (Var "z") (Var "C"))),
                            Var "X"),
                          EmptySet),
                        Var "hEq"),
                      Var "hzX")
                in
                  App (App (Const "pst_empty_no_elements", Var "z"), hzEmpty)
                end))),
          Lam ("hNoElts", Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False")),
            App (
              App (App (Const "axm_extensionality", Var "X"), EmptySet),
              Lam ("z", TClass,
                Pair (
                  Lam ("hzX", In (Var "z") (Var "X"),
                    App (App (Const "pst_false_elim", In (Var "z") EmptySet),
                         App (App (Var "hNoElts", Var "z"), Var "hzX"))),
                  Lam ("hzE", In (Var "z") EmptySet,
                    App (App (Const "pst_false_elim", In (Var "z") (Var "X")),
                         App (App (Const "pst_empty_no_elements", Var "z"), Var "hzE")))))))))
  }

  (* 24. universal_class Definition: forall X. X = V <-> forall z. z in X <-> Set(z) *)
  val def_24_universal_class : TheoremRecord = {
    id = 24,
    name = "def_universal_class",
    statement = Forall "X" TClass (Iff (Eq (Var "X") UnivV) (Forall "z" TClass (Iff (In (Var "z") (Var "X")) (IsSet (Var "z"))))),
    proofProgram =
      Lam ("X", TClass,
        Pair (
          Lam ("hEq", Eq (Var "X") UnivV,
            Lam ("z", TClass,
              Pair (
                Lam ("hzX", In (Var "z") (Var "X"),
                  (* [WHY] z in V is Set z /\ True since V := {x | True} (definitionTable) *)
                  Fst (Let ("_u", And (IsSet (Var "z")) (Const "True"),
                  App (
                    App (
                      App (
                        App (
                          App (equalityProof "pst_eq_subst", Lam ("C", TClass, In (Var "z") (Var "C"))),
                          Var "X"),
                        UnivV),
                      Var "hEq"),
                    Var "hzX"), Var "_u"))),
                Lam ("hzSet", IsSet (Var "z"),
                  let
                    val hSym = App (App (App (equalityProof "pst_eq_sym", Var "X"), UnivV), Var "hEq")
                  in
                    App (
                      App (
                        App (
                          App (
                            App (equalityProof "pst_eq_subst", Lam ("C", TClass, In (Var "z") (Var "C"))),
                            UnivV),
                          Var "X"),
                        hSym),
                      Pair (Var "hzSet", TrueIntro))
                  end)))),
          Lam ("hChar", Forall "z" TClass (Iff (In (Var "z") (Var "X")) (IsSet (Var "z"))),
            App (App (App (Const "axm_extensionality", Var "X"), UnivV),
              Lam ("z", TClass,
                Pair (Lam ("_a", In (Var "z") (Var "X"),
                        Pair (App (Fst (App (Var "hChar", Var "z")), Var "_a"), TrueIntro)),
                      Lam ("_b", In (Var "z") UnivV,
                        App (Snd (App (Var "hChar", Var "z")),
                             Fst (Let ("_u", And (IsSet (Var "z")) (Const "True"), Var "_b", Var "_u"))))))))))
  }

  (* 25. subclass Definition: forall X Y. X subset Y <-> forall z. z in X -> z in Y *)
  val def_25_subclass : TheoremRecord = {
    id = 25,
    name = "def_subclass",
    statement = Forall "X" TClass (Forall "Y" TClass (Iff (Subset (Var "X") (Var "Y")) (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))))),
    proofProgram =
      Lam ("X", TClass,
        Lam ("Y", TClass,
          DefIff (Subset (Var "X") (Var "Y"))
                 (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y"))))))
  }

  (* 26. Theorem: Empty set is a subset of every class: forall X. EmptySet subset X *)
  val thm_26_emptyset_is_subclass : TheoremRecord = {
    id = 26,
    name = "thm_emptyset_is_subclass",
    statement = Forall "X" TClass (Forall "z" TClass (Impl (In (Var "z") EmptySet) (In (Var "z") (Var "X")))),
    proofProgram =
      Lam ("X", TClass,
        Lam ("z", TClass,
          Lam ("h", In (Var "z") EmptySet,
            let
              val falsum = App (App (Const "pst_empty_no_elements", Var "z"), Var "h")
            in
              App (App (Const "pst_false_elim", In (Var "z") (Var "X")), falsum)
            end)))
  }

  (* 27. Axiom of Extensionality *)
  val axm_27_extensionality : TheoremRecord = {
    id = 27,
    name = "axm_extensionality",
    statement = Forall "X" TClass (Forall "Y" TClass (Impl (Forall "z" TClass (Iff (In (Var "z") (Var "X")) (In (Var "z") (Var "Y"))))
                                                           (Eq (Var "X") (Var "Y")))),
    proofProgram = Const "axm_extensionality"
  }

  (* 28. Heredity Axiom (foundations.ML:2023): forall A B. A subset B /\ Set(B) -> Set(A) *)
  val axm_28_heredity : TheoremRecord = {
    id = 28,
    name = "axm_heredity",
    statement = Forall "A" TClass (Forall "B" TClass (Impl (And (Subset (Var "A") (Var "B")) (IsSet (Var "B"))) (IsSet (Var "A")))),
    proofProgram = Const "axm_heredity"
  }

  (* 29. Exponent / Power Set Axiom: forall x. Set(x) -> Set(Power(x)) *)
  val axm_29_exponent : TheoremRecord = {
    id = 29,
    name = "axm_exponent",
    statement = Forall "x" TClass (Impl (IsSet (Var "x")) (IsSet (Power (Var "x")))),
    proofProgram = Const "axm_exponent"
  }

  (* 30. Regularity / Foundation Axiom: forall X. Power(X) subset X -> V subset X *)
  val axm_30_regularity : TheoremRecord = {
    id = 30,
    name = "axm_regularity",
    statement = Forall "X" TClass (Impl (Subset (Power (Var "X")) (Var "X")) (Subset UnivV (Var "X"))),
    proofProgram = Const "axm_regularity"
  }

  (* 31. Von Neumann Ordinal Definition: Ord(A) <-> Trans(A) /\ forall B in A. Trans(B) *)
  val def_31_ord : TheoremRecord = {
    id = 31,
    name = "def_ord",
    statement = Forall "A" TClass (Iff (Ord (Var "A")) (And (Trans (Var "A")) (Forall "B" TClass (Impl (In (Var "B") (Var "A")) (Trans (Var "B")))))),
    proofProgram =
      Lam ("A", TClass,
        DefIff (Ord (Var "A"))
               (And (Trans (Var "A")) (Forall "B" TClass (Impl (In (Var "B") (Var "A")) (Trans (Var "B"))))))
  }

  (* 32. Global Choice Axiom for Classes *)
  val axm_32_global_choice : TheoremRecord = {
    id = 32,
    name = "axm_global_choice",
    statement = Forall "A" TClass (Impl (Exists "x" TClass (In (Var "x") (Var "A"))) (In (App (Const "choice", Var "A")) (Var "A"))),
    proofProgram = Const "axm_global_choice"
  }

  (* 33. Subset Reflexivity: forall X. X subset X *)
  val thm_33_subset_refl : TheoremRecord = {
    id = 33,
    name = "thm_subset_refl",
    statement = Forall "X" TClass (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "X")))),
    proofProgram =
      Lam ("X", TClass,
        Lam ("z", TClass,
          Lam ("hz", In (Var "z") (Var "X"),
            Var "hz")))
  }

  (* 34. Subset Transitivity: forall X Y Z. X subset Y -> Y subset Z -> X subset Z *)
  val thm_34_subset_trans : TheoremRecord = {
    id = 34,
    name = "thm_subset_trans",
    statement =
      Forall "X" TClass (
        Forall "Y" TClass (
          Forall "Z" TClass (
            Impl (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y"))))
                 (Impl (Forall "z" TClass (Impl (In (Var "z") (Var "Y")) (In (Var "z") (Var "Z"))))
                       (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Z")))))))),
    proofProgram =
      Lam ("X", TClass,
        Lam ("Y", TClass,
          Lam ("Z", TClass,
            Lam ("h1", Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y"))),
              Lam ("h2", Forall "z" TClass (Impl (In (Var "z") (Var "Y")) (In (Var "z") (Var "Z"))),
                Lam ("z", TClass,
                  Lam ("hz", In (Var "z") (Var "X"),
                    App (App (Var "h2", Var "z"), App (App (Var "h1", Var "z"), Var "hz")))))))))
  }

  (* 35. Dunaev Tagged Ordered Pair Definition for arbitrary classes:
         Pair(A, B) = [A, B]_D = mark(A,1) u mark(B,2).
         Unlike Kuratowski pairs, this is injective on proper classes. *)
  val def_35_dunaev_opair : TheoremRecord = {
    id = 35,
    name = "def_dunaev_opair",
    statement = Forall "a" TClass (Forall "b" TClass (Eq (App (App (Const "Pair", Var "a"), Var "b")) (App (App (Const "DOPair", Var "a"), Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Refl (App (App (Const "DOPair", Var "a"), Var "b"))))
  }

  (* 36. Relational Function Definition (Question #7 Resolution):
         Func(F) is checked on Dunaev tagged pairs [x, y]_D, so it remains
         meaningful when x or y is a proper class. *)
  val def_36_relational_func : TheoremRecord = {
    id = 36,
    name = "def_relational_func",
    statement = Forall "F" TClass (Iff (Func (Var "F"))
                                      (Forall "x" TClass (Forall "y" TClass (Forall "z" TClass (Impl (And (In (App (App (Const "DOPair", Var "x"), Var "y")) (Var "F"))
                                                                                                          (In (App (App (Const "DOPair", Var "x"), Var "z")) (Var "F")))
                                                                                                     (Eq (Var "y") (Var "z"))))))),
    proofProgram =
      Lam ("F", TClass,
        let
          val rhs =
            Forall "x" TClass (
              Forall "y" TClass (
                Forall "z" TClass (
                  Impl (And (In (App (App (Const "DOPair", Var "x"), Var "y")) (Var "F"))
                            (In (App (App (Const "DOPair", Var "x"), Var "z")) (Var "F")))
                       (Eq (Var "y") (Var "z")))))
        in
          DefIff (Func (Var "F")) rhs
        end)
  }

  (* 55. Tarski Axiom of Universes: forall X. Set(X) -> exists U. Universe(U) /\ X in U *)
  val axm_55_tarski_universes : TheoremRecord = {
    id = 55,
    name = "axm_tarski_universes",
    statement = Forall "X" TClass (Impl (IsSet (Var "X")) (Exists "U" TClass (And (App (Const "Universe", Var "U")) (In (Var "X") (Var "U"))))),
    proofProgram = Const "axm_tarski_universes"
  }

  (* 56. Binary Union: z in (A union B) <-> z in A \/ z in B *)
  val def_56_binary_union : TheoremRecord = {
    id = 56,
    name = "def_binary_union",
    statement = Forall "A" TClass (Forall "B" TClass (Forall "z" TClass (Iff (In (Var "z") (App (App (Const "BinUnion", Var "A"), Var "B"))) (Or (In (Var "z") (Var "A")) (In (Var "z") (Var "B")))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("z", TClass,
            DefIff (In (Var "z") (App (App (Const "BinUnion", Var "A"), Var "B")))
                   (Or (In (Var "z") (Var "A")) (In (Var "z") (Var "B"))))))
  }

  (* 57. Binary Intersection: z in (A inter B) <-> z in A /\ z in B *)
  val def_57_binary_inter : TheoremRecord = {
    id = 57,
    name = "def_binary_inter",
    statement = Forall "A" TClass (Forall "B" TClass (Forall "z" TClass (Iff (In (Var "z") (App (App (Const "BinInter", Var "A"), Var "B"))) (And (In (Var "z") (Var "A")) (In (Var "z") (Var "B")))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("z", TClass,
            DefIff (In (Var "z") (App (App (Const "BinInter", Var "A"), Var "B")))
                   (And (In (Var "z") (Var "A")) (In (Var "z") (Var "B"))))))
  }

  (* 58. Unary Union: z in Union(A) <-> exists y. y in A /\ z in y *)
  val def_58_unary_union : TheoremRecord = {
    id = 58,
    name = "def_unary_union",
    statement = Forall "A" TClass (Forall "z" TClass (Iff (In (Var "z") (App (Const "Union", Var "A"))) (Exists "y" TClass (And (In (Var "y") (Var "A")) (In (Var "z") (Var "y")))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("z", TClass,
          DefIff (In (Var "z") (App (Const "Union", Var "A")))
                 (Exists "y" TClass (And (In (Var "y") (Var "A")) (In (Var "z") (Var "y"))))))
  }

  (* 59. Unary Intersection: only sets can be members, including when A is empty. *)
  val def_59_unary_inter : TheoremRecord =
    let
      fun rhs a z = And (IsSet z)
        (Forall "y" TClass (Impl (In (Var "y") a) (In z (Var "y"))))
    in {
      id = 59,
      name = "def_unary_inter",
      statement = Forall "A" TClass (Forall "z" TClass
        (Iff (In (Var "z") (App (Const "Inter", Var "A"))) (rhs (Var "A") (Var "z")))),
      proofProgram = Lam ("A", TClass, Lam ("z", TClass,
        DefIff (In (Var "z") (App (Const "Inter", Var "A"))) (rhs (Var "A") (Var "z"))))
    } end

  (* 60. Singleton Class: z in {a} <-> (Set(a) /\ z = a) *)
  val def_60_singleton : TheoremRecord = {
    id = 60,
    name = "def_singleton",
    statement = Forall "a" TClass (Forall "z" TClass (Iff (In (Var "z") (App (Const "Singleton", Var "a"))) (And (IsSet (Var "a")) (Eq (Var "z") (Var "a"))))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("z", TClass,
          DefIff (In (Var "z") (App (Const "Singleton", Var "a")))
                 (And (IsSet (Var "a")) (Eq (Var "z") (Var "a")))))
  }

  (* 61. Unordered Pair: z in {a,b} iff Set(z) and (z=a or z=b).
     [WHY] Without Set(z), reflexivity made every class a member and hence a set. *)
  val def_61_upair : TheoremRecord =
    let fun rhs a b z = And (IsSet z) (Or (Eq z a) (Eq z b))
    in {
      id = 61,
      name = "def_upair",
      statement = Forall "a" TClass (Forall "b" TClass (Forall "z" TClass
        (Iff (In (Var "z") (UPair (Var "a") (Var "b"))) (rhs (Var "a") (Var "b") (Var "z"))))),
      proofProgram = Lam ("a", TClass, Lam ("b", TClass, Lam ("z", TClass,
        DefIff (In (Var "z") (UPair (Var "a") (Var "b"))) (rhs (Var "a") (Var "b") (Var "z")))))
    } end

end;
