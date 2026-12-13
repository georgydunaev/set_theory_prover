(**
  set_theory_prover/program/mktd3/library_logic.ML
  Propositional and predicate logic.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryLogic =
struct

  open LibraryBase

  (*****************************************************************************)
  (* PART 1: PROPOSITIONAL LOGIC THEOREMS (A01 - A12 & FOUNDATIONAL RULES)     *)
  (*****************************************************************************)

  (* 1. A01: A -> (B -> A) *)
  val thm_01_A01 : TheoremRecord = {
    id = 1,
    name = "thm_a01",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (Var "A") (Impl (Var "B") (Var "A")))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("a", Var "A",
            Lam ("b", Var "B",
              Var "a"))))
  }

  (* 2. A02: (A -> B -> C) -> (A -> B) -> (A -> C) *)
  val thm_02_A02 : TheoremRecord = {
    id = 2,
    name = "thm_a02",
    statement =
      Pi ("A", TProp,
        Pi ("B", TProp,
          Pi ("C", TProp,
            Impl (Impl (Var "A") (Impl (Var "B") (Var "C")))
                 (Impl (Impl (Var "A") (Var "B"))
                       (Impl (Var "A") (Var "C")))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("C", TProp,
            Lam ("f", Impl (Var "A") (Impl (Var "B") (Var "C")),
              Lam ("g", Impl (Var "A") (Var "B"),
                Lam ("x", Var "A",
                  App (App (Var "f", Var "x"), App (Var "g", Var "x"))))))))
  }

  (* 3. A03: (A /\ B) -> A
     Note: (fn (A:Prop) => (fn (B:Prop) => (fn (p:(A /\ B)) => fst(p))))
     is eta-equivalent to (fn (A:Prop) => (fn (B:Prop) => fst)).
     Both forms type-check against thm_a03's statement and are definitionally equal. *)
  val thm_03_A03_expanded_prog : Term =
    Lam ("A", TProp,
      Lam ("B", TProp,
        Lam ("p", And (Var "A") (Var "B"),
          Fst (Var "p"))))

  val thm_03_A03_eta_prog : Term =
    Lam ("A", TProp,
      Lam ("B", TProp,
        Const "fst"))

  val thm_03_A03 : TheoremRecord = {
    id = 3,
    name = "thm_a03",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "A"))),
    proofProgram = thm_03_A03_expanded_prog
  }

  val thm_03_A03_eta : TheoremRecord = {
    id = 3,
    name = "thm_a03_eta",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "A"))),
    proofProgram = thm_03_A03_eta_prog
  }

  val thm_03_A03_eta_equiv : TheoremRecord = {
    id = 3,
    name = "thm_a03_eta_equiv",
    statement =
      Id (Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "A"))),
          thm_03_A03_expanded_prog,
          thm_03_A03_eta_prog),
    proofProgram = Refl thm_03_A03_expanded_prog
  }

  (* 4. A04: (A /\ B) -> B *)
  val thm_04_A04 : TheoremRecord = {
    id = 4,
    name = "thm_a04",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "B"))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("p", And (Var "A") (Var "B"),
            Snd (Var "p"))))
  }

  (* 5. A05: A -> B -> (A /\ B) *)
  val thm_05_A05 : TheoremRecord = {
    id = 5,
    name = "thm_a05",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (Var "A") (Impl (Var "B") (And (Var "A") (Var "B"))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("a", Var "A",
            Lam ("b", Var "B",
              Pair (Var "a", Var "b")))))
  }

  (* 6. A06: A -> (A \/ B) (using second-order / impredicative encoding) *)
  val thm_06_A06 : TheoremRecord = {
    id = 6,
    name = "thm_a06",
    statement =
      Pi ("A", TProp,
        Pi ("B", TProp,
          Impl (Var "A")
               (Pi ("C", TProp, Impl (Impl (Var "A") (Var "C")) (Impl (Impl (Var "B") (Var "C")) (Var "C")))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("a", Var "A",
            Lam ("C", TProp,
              Lam ("fa", Impl (Var "A") (Var "C"),
                Lam ("fb", Impl (Var "B") (Var "C"),
                  App (Var "fa", Var "a")))))))
  }

  (* 7. A07: B -> (A \/ B) *)
  val thm_07_A07 : TheoremRecord = {
    id = 7,
    name = "thm_a07",
    statement =
      Pi ("A", TProp,
        Pi ("B", TProp,
          Impl (Var "B")
               (Pi ("C", TProp, Impl (Impl (Var "A") (Var "C")) (Impl (Impl (Var "B") (Var "C")) (Var "C")))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("b", Var "B",
            Lam ("C", TProp,
              Lam ("fa", Impl (Var "A") (Var "C"),
                Lam ("fb", Impl (Var "B") (Var "C"),
                  App (Var "fb", Var "b")))))))
  }

  (* 8. A08: (A -> C) -> (B -> C) -> (A \/ B) -> C *)
  val thm_08_A08 : TheoremRecord = {
    id = 8,
    name = "thm_a08",
    statement =
      Pi ("A", TProp,
        Pi ("B", TProp,
          Pi ("C", TProp,
            Impl (Impl (Var "A") (Var "C"))
                 (Impl (Impl (Var "B") (Var "C"))
                       (Impl (Pi ("D", TProp, Impl (Impl (Var "A") (Var "D")) (Impl (Impl (Var "B") (Var "D")) (Var "D"))))
                             (Var "C")))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("C", TProp,
            Lam ("fa", Impl (Var "A") (Var "C"),
              Lam ("fb", Impl (Var "B") (Var "C"),
                Lam ("disj", Pi ("D", TProp, Impl (Impl (Var "A") (Var "D")) (Impl (Impl (Var "B") (Var "D")) (Var "D"))),
                  App (App (App (Var "disj", Var "C"), Var "fa"), Var "fb")))))))
  }

  (* 9. A09: (A -> B) -> (A -> ~B) -> ~A *)
  val thm_09_A09 : TheoremRecord = {
    id = 9,
    name = "thm_a09",
    statement =
      Pi ("A", TProp,
        Pi ("B", TProp,
          Impl (Impl (Var "A") (Var "B"))
               (Impl (Impl (Var "A") (Impl (Var "B") (Const "False")))
                     (Impl (Var "A") (Const "False"))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("f", Impl (Var "A") (Var "B"),
            Lam ("g", Impl (Var "A") (Impl (Var "B") (Const "False")),
              Lam ("a", Var "A",
                App (App (Var "g", Var "a"), App (Var "f", Var "a")))))))
  }

  (* 10. A10: ~~A -> A (Double Negation Elimination) *)
  val thm_10_A10 : TheoremRecord = {
    id = 10,
    name = "thm_a10",
    statement = Pi ("A", TProp, Impl (Impl (Impl (Var "A") (Const "False")) (Const "False")) (Var "A")),
    proofProgram =
      Lam ("A", TProp,
        Lam ("dneg", Impl (Impl (Var "A") (Const "False")) (Const "False"),
          App (App (Const "pst_dneg_elim", Var "A"), Var "dneg")))
  }

  (* 11. A11: False -> A (Ex Falso Quodlibet) *)
  val thm_11_A11 : TheoremRecord = {
    id = 11,
    name = "thm_a11",
    statement = Pi ("A", TProp, Impl (Const "False") (Var "A")),
    proofProgram =
      Lam ("A", TProp,
        Lam ("falsum", Const "False",
          App (App (Const "pst_false_elim", Var "A"), Var "falsum")))
  }

  (* 12. A12: ((A -> B) -> A) -> A (Peirce's Law) *)
  val thm_12_A12 : TheoremRecord = {
    id = 12,
    name = "thm_a12",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (Impl (Impl (Var "A") (Var "B")) (Var "A")) (Var "A"))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("h", Impl (Impl (Var "A") (Var "B")) (Var "A"),
            App (App (App (Const "pst_peirce", Var "A"), Var "B"), Var "h"))))
  }

  (* 13. Identity: A -> A *)
  val thm_13_identity : TheoremRecord = {
    id = 13,
    name = "thm_identity",
    statement = Pi ("A", TProp, Impl (Var "A") (Var "A")),
    proofProgram =
      Lam ("A", TProp,
        Lam ("x", Var "A",
          Var "x"))
  }

  (* 14. Modus Ponens: (A -> B) -> A -> B *)
  val thm_14_modus_ponens : TheoremRecord = {
    id = 14,
    name = "thm_modus_ponens",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (Impl (Var "A") (Var "B")) (Impl (Var "A") (Var "B")))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("f", Impl (Var "A") (Var "B"),
            Lam ("a", Var "A",
              App (Var "f", Var "a")))))
  }

  (* 15. Transitivity / Syllogism: (A -> B) -> (B -> C) -> (A -> C) *)
  val thm_15_transitivity : TheoremRecord = {
    id = 15,
    name = "thm_transitivity",
    statement =
      Pi ("A", TProp,
        Pi ("B", TProp,
          Pi ("C", TProp,
            Impl (Impl (Var "A") (Var "B"))
                 (Impl (Impl (Var "B") (Var "C"))
                       (Impl (Var "A") (Var "C")))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("C", TProp,
            Lam ("f", Impl (Var "A") (Var "B"),
              Lam ("g", Impl (Var "B") (Var "C"),
                Lam ("a", Var "A",
                  App (Var "g", App (Var "f", Var "a"))))))))
  }

  (* 16. Conjunction Commutativity: (A /\ B) -> (B /\ A) *)
  val thm_16_and_comm : TheoremRecord = {
    id = 16,
    name = "thm_and_comm",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (And (Var "B") (Var "A")))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("p", And (Var "A") (Var "B"),
            Pair (Snd (Var "p"), Fst (Var "p")))))
  }

  (* 17. Contraposition: (A -> B) -> (~B -> ~A) *)
  val thm_17_contraposition : TheoremRecord = {
    id = 17,
    name = "thm_contraposition",
    statement =
      Pi ("A", TProp,
        Pi ("B", TProp,
          Impl (Impl (Var "A") (Var "B"))
               (Impl (Impl (Var "B") (Const "False"))
                     (Impl (Var "A") (Const "False"))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("f", Impl (Var "A") (Var "B"),
            Lam ("nb", Impl (Var "B") (Const "False"),
              Lam ("a", Var "A",
                App (Var "nb", App (Var "f", Var "a")))))))
  }

  (*****************************************************************************)
  (* PART 2: PREDICATE LOGIC THEOREMS (D01 & QUANTIFIERS)                      *)
  (*****************************************************************************)

  (* 18. D01: (forall x. A -> B(x)) -> (A -> forall x. B(x)) *)
  val thm_18_D01 : TheoremRecord = {
    id = 18,
    name = "thm_d01",
    statement =
      Pi ("A", TProp,
        Pi ("B", Pi ("_", TClass, TProp),
          Impl (Pi ("x", TClass, Impl (Var "A") (App (Var "B", Var "x"))))
               (Impl (Var "A") (Pi ("x", TClass, App (Var "B", Var "x")))))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", Pi ("_", TClass, TProp),
          Lam ("h", Pi ("x", TClass, Impl (Var "A") (App (Var "B", Var "x"))),
            Lam ("a", Var "A",
              Lam ("x", TClass,
                App (App (Var "h", Var "x"), Var "a"))))))
  }

  (* 19. Forall Instantiation: (forall x. B(x)) -> B(c) *)
  val thm_19_forall_inst : TheoremRecord = {
    id = 19,
    name = "thm_forall_inst",
    statement =
      Pi ("B", Pi ("_", TClass, TProp),
        Pi ("c", TClass,
          Impl (Pi ("x", TClass, App (Var "B", Var "x")))
               (App (Var "B", Var "c")))),
    proofProgram =
      Lam ("B", Pi ("_", TClass, TProp),
        Lam ("c", TClass,
          Lam ("h", Pi ("x", TClass, App (Var "B", Var "x")),
            App (Var "h", Var "c"))))
  }

  (* 20. Exists Introduction: B(c) -> (exists x. B(x)) *)
  val thm_20_exists_intro : TheoremRecord = {
    id = 20,
    name = "thm_exists_intro",
    statement =
      Pi ("B", Pi ("_", TClass, TProp),
        Pi ("c", TClass,
          Impl (App (Var "B", Var "c"))
               (Exists "x" TClass (App (Var "B", Var "x"))))),
    proofProgram =
      Lam ("B", Pi ("_", TClass, TProp),
        Lam ("c", TClass,
          Lam ("witness", App (Var "B", Var "c"),
            ExIntro ("x", TClass, App (Var "B", Var "x")) (Var "c") (Var "witness"))))
  }

  val thm_not_and_to_impl_not : TheoremRecord = {
    id = 241,
    name = "thm_not_and_to_impl_not",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Impl (Impl (And (Var "p1") (Var "p2")) (Const "False")) (Impl (Var "p1") (Impl (Var "p2") (Const "False"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("hExcl", Impl (And (Var "p1") (Var "p2")) (Const "False"), Lam ("h1", Var "p1", Lam ("h2", Var "p2", App (Var "hExcl", Pair (Var "h1", Var "h2")))))))
  }

  (* 242. (P /\ (P -> exists s, Q s)) -> exists s, Q s
     (general form of former records 121) *)
  val thm_and_modus_ponens_exists : TheoremRecord = {
    id = 242,
    name = "thm_and_modus_ponens_exists",
    statement =
      Pi ("p1", TProp, Pi ("p2", Pi ("_", TClass, TProp),
        Impl (And (Var "p1") (Impl (Var "p1") (Exists "s" TClass (App (Var "p2", Var "s")))))
             (Exists "s" TClass (App (Var "p2", Var "s"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", Pi ("_", TClass, TProp),
        Lam ("h", And (Var "p1") (Impl (Var "p1") (Exists "s" TClass (App (Var "p2", Var "s")))),
          App (Snd (Var "h"), Fst (Var "h")))))
  }

  (* 243. ((forall x, P x -> Q x) /\ P g) -> Q g
     (general form of former records 122) *)
  val thm_forall_impl_apply : TheoremRecord = {
    id = 243,
    name = "thm_forall_impl_apply",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Pi ("g", TClass, Impl (And (Pi ("x", TClass, Impl (App (Var "p1", Var "x")) (App (Var "p2", Var "x")))) (App (Var "p1", Var "g"))) (App (Var "p2", Var "g"))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("g", TClass, Lam ("hBorel", And (Pi ("x", TClass, Impl (App (Var "p1", Var "x")) (App (Var "p2", Var "x")))) (App (Var "p1", Var "g")), App (App (Fst (Var "hBorel"), Var "g"), Snd (Var "hBorel"))))))
  }

  (* 244. ((P a /\ P b) /\ forall A B, ((P A /\ P B) -> Q A B)) -> Q a b
     (general form of former records 123, 130) *)
  val thm_binary_rule_apply : TheoremRecord = {
    id = 244,
    name = "thm_binary_rule_apply",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (Impl (TClass) (TProp)), Pi ("T0", TClass, Pi ("P", TClass, Impl (And (And (App (Var "p1", Var "T0")) (App (Var "p1", Var "P"))) (Pi ("A", TClass, Pi ("B", TClass, Impl (And (App (Var "p1", Var "A")) (App (Var "p1", Var "B"))) (App (App (Var "p2", Var "A"), Var "B")))))) (App (App (Var "p2", Var "T0"), Var "P")))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (Impl (TClass) (TProp)), Lam ("T0", TClass, Lam ("P", TClass, Lam ("hDP", And (And (App (Var "p1", Var "T0")) (App (Var "p1", Var "P"))) (Pi ("A", TClass, Pi ("B", TClass, Impl (And (App (Var "p1", Var "A")) (App (Var "p1", Var "B"))) (App (App (Var "p2", Var "A"), Var "B"))))), App (App (App (Snd (Var "hDP"), Var "T0"), Var "P"), Fst (Var "hDP")))))))
  }

  (* 245. (P /\ (P -> Q)) -> Q
     (general form of former records 126) *)
  val thm_and_modus_ponens : TheoremRecord = {
    id = 245,
    name = "thm_and_modus_ponens",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Impl (And (Var "p1") (Impl (Var "p1") (Var "p2"))) (Var "p2"))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("hYon", And (Var "p1") (Impl (Var "p1") (Var "p2")), App (Snd (Var "hYon"), Fst (Var "hYon")))))
  }

  val thm_and_impl_carry : TheoremRecord = {
    id = 246,
    name = "thm_and_impl_carry",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Var "p1") (Impl (Var "p2") (Var "p3"))) (Impl (Var "p2") (And (Var "p1") (Var "p3")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("hKan", And (Var "p1") (Impl (Var "p2") (Var "p3")), Lam ("hSubG", Var "p2", Pair (Fst (Var "hKan"), App (Snd (Var "hKan"), Var "hSubG")))))))
  }

  val thm_or_and_distrib_right : TheoremRecord = {
    id = 247,
    name = "thm_or_and_distrib_right",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Pi ("C", TProp, Impl (Impl (Var "p1") (Var "C")) (Impl (Impl (Var "p2") (Var "C")) (Var "C")))) (Var "p3")) (Pi ("C", TProp, Impl (Impl (And (Var "p1") (Var "p3")) (Var "C")) (Impl (Impl (And (Var "p2") (Var "p3")) (Var "C")) (Var "C"))))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (Pi ("C", TProp, Impl (Impl (Var "p1") (Var "C")) (Impl (Impl (Var "p2") (Var "C")) (Var "C")))) (Var "p3"), Lam ("C", TProp, Lam ("fL", Impl (And (Var "p1") (Var "p3")) (Var "C"), Lam ("fR", Impl (And (Var "p2") (Var "p3")) (Var "C"), App (App (App (Fst (Var "h"), Var "C"), Lam ("hxX", Var "p1", App (Var "fL", Pair (Var "hxX", Snd (Var "h"))))), Lam ("hxY", Var "p2", App (Var "fR", Pair (Var "hxY", Snd (Var "h"))))))))))))
  }

  val thm_and_or_distrib_left : TheoremRecord = {
    id = 248,
    name = "thm_and_or_distrib_left",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Var "p1") (Pi ("C", TProp, Impl (Impl (Var "p2") (Var "C")) (Impl (Impl (Var "p3") (Var "C")) (Var "C"))))) (Pi ("C", TProp, Impl (Impl (And (Var "p1") (Var "p2")) (Var "C")) (Impl (Impl (And (Var "p1") (Var "p3")) (Var "C")) (Var "C"))))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (Var "p1") (Pi ("C", TProp, Impl (Impl (Var "p2") (Var "C")) (Impl (Impl (Var "p3") (Var "C")) (Var "C")))), Lam ("C", TProp, Lam ("fL", Impl (And (Var "p1") (Var "p2")) (Var "C"), Lam ("fR", Impl (And (Var "p1") (Var "p3")) (Var "C"), App (App (App (Snd (Var "h"), Var "C"), Lam ("hyY", Var "p2", App (Var "fL", Pair (Fst (Var "h"), Var "hyY")))), Lam ("hyZ", Var "p3", App (Var "fR", Pair (Fst (Var "h"), Var "hyZ")))))))))))
  }

  val thm_and_interchange : TheoremRecord = {
    id = 249,
    name = "thm_and_interchange",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Impl (And (And (Var "p1") (Var "p2")) (And (Var "p3") (Var "p4"))) (And (And (Var "p1") (Var "p3")) (And (Var "p2") (Var "p4"))))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("h", And (And (Var "p1") (Var "p2")) (And (Var "p3") (Var "p4")), Pair (Pair (Fst (Fst (Var "h")), Fst (Snd (Var "h"))), Pair (Snd (Fst (Var "h")), Snd (Snd (Var "h")))))))))
  }

  (* 250. ((A /\ ~B) \/ (A /\ B)) -> A
     (general form of former records 134) *)
  val thm_or_both_cases_left : TheoremRecord = {
    id = 250,
    name = "thm_or_both_cases_left",
    statement =
      Pi ("p1", Impl (TClass) (Impl (TClass) (TProp)), Pi ("p2", Impl (TClass) (TProp), Pi ("x", TClass, Pi ("A", TClass, Impl (Pi ("C", TProp, Impl (Impl (And (App (App (Var "p1", Var "x"), Var "A")) (Impl (App (Var "p2", Var "x")) (Const "False"))) (Var "C")) (Impl (Impl (And (App (App (Var "p1", Var "x"), Var "A")) (App (Var "p2", Var "x"))) (Var "C")) (Var "C")))) (App (App (Var "p1", Var "x"), Var "A")))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (Impl (TClass) (TProp)), Lam ("p2", Impl (TClass) (TProp), Lam ("x", TClass, Lam ("A", TClass, Lam ("hOr", Pi ("C", TProp, Impl (Impl (And (App (App (Var "p1", Var "x"), Var "A")) (Impl (App (Var "p2", Var "x")) (Const "False"))) (Var "C")) (Impl (Impl (And (App (App (Var "p1", Var "x"), Var "A")) (App (Var "p2", Var "x"))) (Var "C")) (Var "C"))), App (App (App (Var "hOr", App (App (Var "p1", Var "x"), Var "A")), Lam ("hDiff", And (App (App (Var "p1", Var "x"), Var "A")) (Impl (App (Var "p2", Var "x")) (Const "False")), Fst (Var "hDiff"))), Lam ("hInter", And (App (App (Var "p1", Var "x"), Var "A")) (App (Var "p2", Var "x")), Fst (Var "hInter"))))))))
  }

  val thm_forall_iff_split : TheoremRecord = {
    id = 251,
    name = "thm_forall_iff_split",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Impl (Pi ("X", TClass, Iff (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))) (And (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))) (Pi ("X", TClass, Impl (App (Var "p2", Var "X")) (App (Var "p1", Var "X"))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("hIff", Pi ("X", TClass, Iff (App (Var "p1", Var "X")) (App (Var "p2", Var "X"))), Pair (Lam ("X", TClass, Fst (App (Var "hIff", Var "X"))), Lam ("X", TClass, Snd (App (Var "hIff", Var "X")))))))
  }

  val thm_forall_iff_join : TheoremRecord = {
    id = 252,
    name = "thm_forall_iff_join",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Impl (And (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))) (Pi ("X", TClass, Impl (App (Var "p2", Var "X")) (App (Var "p1", Var "X"))))) (Pi ("X", TClass, Iff (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("hConj", And (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))) (Pi ("X", TClass, Impl (App (Var "p2", Var "X")) (App (Var "p1", Var "X")))), Lam ("X", TClass, Pair (App (Fst (Var "hConj"), Var "X"), App (Snd (Var "hConj"), Var "X"))))))
  }

  val thm_and_map_left : TheoremRecord = {
    id = 253,
    name = "thm_and_map_left",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3"))) (And (Var "p3") (Var "p2"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3")), Pair (App (Snd (Var "h"), Fst (Fst (Var "h"))), Snd (Fst (Var "h")))))))
  }

  val thm_and_map_right : TheoremRecord = {
    id = 254,
    name = "thm_and_map_right",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3"))) (And (Var "p1") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3")), Pair (Fst (Fst (Var "h")), App (Snd (Var "h"), Snd (Fst (Var "h"))))))))
  }

  val thm_xor_elim_left : TheoremRecord = {
    id = 255,
    name = "thm_xor_elim_left",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (Impl (TClass) (TProp)), Pi ("x", TClass, Pi ("B", TClass, Impl (And (Pi ("C", TProp, Impl (Impl (And (App (Var "p1", Var "x")) (Impl (App (App (Var "p2", Var "x"), Var "B")) (Const "False"))) (Var "C")) (Impl (Impl (And (App (App (Var "p2", Var "x"), Var "B")) (Impl (App (Var "p1", Var "x")) (Const "False"))) (Var "C")) (Var "C")))) (Impl (App (Var "p1", Var "x")) (Const "False"))) (And (App (App (Var "p2", Var "x"), Var "B")) (Impl (App (Var "p1", Var "x")) (Const "False"))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (Impl (TClass) (TProp)), Lam ("x", TClass, Lam ("B", TClass, Lam ("h", And (Pi ("C", TProp, Impl (Impl (And (App (Var "p1", Var "x")) (Impl (App (App (Var "p2", Var "x"), Var "B")) (Const "False"))) (Var "C")) (Impl (Impl (And (App (App (Var "p2", Var "x"), Var "B")) (Impl (App (Var "p1", Var "x")) (Const "False"))) (Var "C")) (Var "C")))) (Impl (App (Var "p1", Var "x")) (Const "False")), Pair (App (App (App (Fst (Var "h"), App (App (Var "p2", Var "x"), Var "B")), Lam ("hL", And (App (Var "p1", Var "x")) (Impl (App (App (Var "p2", Var "x"), Var "B")) (Const "False")), App (App (Const "pst_false_elim", App (App (Var "p2", Var "x"), Var "B")), App (Snd (Var "h"), Fst (Var "hL"))))), Lam ("hR", And (App (App (Var "p2", Var "x"), Var "B")) (Impl (App (Var "p1", Var "x")) (Const "False")), Fst (Var "hR"))), Snd (Var "h")))))))
  }

  val thm_xor_elim_right : TheoremRecord = {
    id = 256,
    name = "thm_xor_elim_right",
    statement =
      Pi ("p1", Impl (TClass) (Impl (TClass) (TProp)), Pi ("p2", Impl (TClass) (TProp), Pi ("x", TClass, Pi ("A", TClass, Impl (And (Pi ("C", TProp, Impl (Impl (And (App (App (Var "p1", Var "x"), Var "A")) (Impl (App (Var "p2", Var "x")) (Const "False"))) (Var "C")) (Impl (Impl (And (App (Var "p2", Var "x")) (Impl (App (App (Var "p1", Var "x"), Var "A")) (Const "False"))) (Var "C")) (Var "C")))) (Impl (App (Var "p2", Var "x")) (Const "False"))) (And (App (App (Var "p1", Var "x"), Var "A")) (Impl (App (Var "p2", Var "x")) (Const "False"))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (Impl (TClass) (TProp)), Lam ("p2", Impl (TClass) (TProp), Lam ("x", TClass, Lam ("A", TClass, Lam ("h", And (Pi ("C", TProp, Impl (Impl (And (App (App (Var "p1", Var "x"), Var "A")) (Impl (App (Var "p2", Var "x")) (Const "False"))) (Var "C")) (Impl (Impl (And (App (Var "p2", Var "x")) (Impl (App (App (Var "p1", Var "x"), Var "A")) (Const "False"))) (Var "C")) (Var "C")))) (Impl (App (Var "p2", Var "x")) (Const "False")), Pair (App (App (App (Fst (Var "h"), App (App (Var "p1", Var "x"), Var "A")), Lam ("hL", And (App (App (Var "p1", Var "x"), Var "A")) (Impl (App (Var "p2", Var "x")) (Const "False")), Fst (Var "hL"))), Lam ("hR", And (App (Var "p2", Var "x")) (Impl (App (App (Var "p1", Var "x"), Var "A")) (Const "False")), App (App (Const "pst_false_elim", App (App (Var "p1", Var "x"), Var "A")), App (Snd (Var "h"), Fst (Var "hR"))))), Snd (Var "h")))))))
  }

  (* 257. ((P /\ (P -> Q)) /\ (R /\ ~Q)) -> False
     (general form of former records 141) *)
  val thm_modus_ponens_absurd : TheoremRecord = {
    id = 257,
    name = "thm_modus_ponens_absurd",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Var "p1") (Impl (Var "p1") (Var "p2"))) (And (Var "p3") (Impl (Var "p2") (Const "False")))) (Const "False")))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Var "p1") (Impl (Var "p1") (Var "p2"))) (And (Var "p3") (Impl (Var "p2") (Const "False"))), App (Snd (Snd (Var "h")), App (Snd (Fst (Var "h")), Fst (Fst (Var "h"))))))))
  }

  val thm_and_map_both : TheoremRecord = {
    id = 258,
    name = "thm_and_map_both",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Impl (And (And (Var "p1") (Var "p2")) (And (Impl (Var "p1") (Var "p3")) (Impl (Var "p2") (Var "p4")))) (And (Var "p3") (Var "p4")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("h", And (And (Var "p1") (Var "p2")) (And (Impl (Var "p1") (Var "p3")) (Impl (Var "p2") (Var "p4"))), Pair (App (Fst (Snd (Var "h")), Fst (Fst (Var "h"))), App (Snd (Snd (Var "h")), Snd (Fst (Var "h")))))))))
  }

  val thm_impl_then_and_rule : TheoremRecord = {
    id = 259,
    name = "thm_impl_then_and_rule",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Impl (And (Impl (Var "p1") (Var "p2")) (Impl (And (Var "p2") (Var "p3")) (Var "p4"))) (Impl (And (Var "p1") (Var "p3")) (Var "p4")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("hSymTrans", And (Impl (Var "p1") (Var "p2")) (Impl (And (Var "p2") (Var "p3")) (Var "p4")), Lam ("hPair", And (Var "p1") (Var "p3"), App (Snd (Var "hSymTrans"), Pair (App (Fst (Var "hSymTrans"), Fst (Var "hPair")), Snd (Var "hPair")))))))))
  }

  val thm_forall_impl_and_intro : TheoremRecord = {
    id = 260,
    name = "thm_forall_impl_and_intro",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Pi ("p3", Impl (TClass) (TProp), Impl (And (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))) (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (App (Var "p3", Var "X"))))) (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (And (App (Var "p2", Var "X")) (App (Var "p3", Var "X")))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("p3", Impl (TClass) (TProp), Lam ("hBoth", And (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))) (Pi ("X", TClass, Impl (App (Var "p1", Var "X")) (App (Var "p3", Var "X")))), Lam ("X", TClass, Lam ("hxA", App (Var "p1", Var "X"), Pair (App (App (Fst (Var "hBoth"), Var "X"), Var "hxA"), App (App (Snd (Var "hBoth"), Var "X"), Var "hxA"))))))))
  }

  val thm_forall_impl_trans_through_and : TheoremRecord = {
    id = 261,
    name = "thm_forall_impl_trans_through_and",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Pi ("p3", Impl (TClass) (TProp), Pi ("p4", Impl (TClass) (TProp), Impl (And (Pi ("X", TClass, Impl (And (App (Var "p1", Var "X")) (App (Var "p2", Var "X"))) (App (Var "p3", Var "X")))) (Pi ("X", TClass, Impl (App (Var "p4", Var "X")) (And (App (Var "p1", Var "X")) (App (Var "p2", Var "X")))))) (Pi ("X", TClass, Impl (App (Var "p4", Var "X")) (App (Var "p3", Var "X")))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("p3", Impl (TClass) (TProp), Lam ("p4", Impl (TClass) (TProp), Lam ("h", And (Pi ("X", TClass, Impl (And (App (Var "p1", Var "X")) (App (Var "p2", Var "X"))) (App (Var "p3", Var "X")))) (Pi ("X", TClass, Impl (App (Var "p4", Var "X")) (And (App (Var "p1", Var "X")) (App (Var "p2", Var "X"))))), Lam ("X", TClass, Lam ("hxD", App (Var "p4", Var "X"), App (App (Fst (Var "h"), Var "X"), App (App (Snd (Var "h"), Var "X"), Var "hxD")))))))))
  }

  val thm_impl_trans_and : TheoremRecord = {
    id = 262,
    name = "thm_impl_trans_and",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3"))) (Impl (Var "p1") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (Impl (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3")), Lam ("hxy", Var "p1", App (Snd (Var "h"), App (Fst (Var "h"), Var "hxy")))))))
  }

  (* 263. ((P -> Q) /\ (~Q /\ P)) -> False
     (general form of former records 148) *)
  val thm_modus_tollens_absurd : TheoremRecord = {
    id = 263,
    name = "thm_modus_tollens_absurd",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Impl (And (Impl (Var "p1") (Var "p2")) (And (Impl (Var "p2") (Const "False")) (Var "p1"))) (Const "False"))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("h", And (Impl (Var "p1") (Var "p2")) (And (Impl (Var "p2") (Const "False")) (Var "p1")), App (Fst (Snd (Var "h")), App (Fst (Var "h"), Snd (Snd (Var "h")))))))
  }

  val thm_impl_and_to_two_ors : TheoremRecord = {
    id = 264,
    name = "thm_impl_and_to_two_ors",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Pi ("p5", TProp, Impl (And (Impl (Var "p1") (And (Var "p2") (Var "p3"))) (Var "p1")) (And (Pi ("C", TProp, Impl (Impl (Var "p2") (Var "C")) (Impl (Impl (Var "p4") (Var "C")) (Var "C")))) (Pi ("C", TProp, Impl (Impl (Var "p5") (Var "C")) (Impl (Impl (Var "p3") (Var "C")) (Var "C")))))))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("p5", TProp, Lam ("h", And (Impl (Var "p1") (And (Var "p2") (Var "p3"))) (Var "p1"), Pair (Lam ("C", TProp, Lam ("fL", Impl (Var "p2") (Var "C"), Lam ("fR", Impl (Var "p4") (Var "C"), App (Var "fL", Fst (App (Fst (Var "h"), Snd (Var "h"))))))), Lam ("C", TProp, Lam ("gL", Impl (Var "p5") (Var "C"), Lam ("gR", Impl (Var "p3") (Var "C"), App (Var "gR", Snd (App (Fst (Var "h"), Snd (Var "h"))))))))))))))
  }

  val thm_impl_back_and_forth : TheoremRecord = {
    id = 265,
    name = "thm_impl_back_and_forth",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Impl (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p2") (And (Var "p1") (Var "p1")))) (Impl (Var "p1") (And (Var "p1") (Var "p2"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("hDiag", And (Impl (Var "p1") (Var "p2")) (Impl (Var "p2") (And (Var "p1") (Var "p1"))), Lam ("hxA", Var "p1", Pair (Fst (App (Snd (Var "hDiag"), App (Fst (Var "hDiag"), Var "hxA"))), App (Fst (Var "hDiag"), Var "hxA"))))))
  }

  val thm_transitive_common_upper_bound : TheoremRecord = {
    id = 266,
    name = "thm_transitive_common_upper_bound",
    statement =
      Pi ("p1", Impl (TClass) (Impl (TClass) (TProp)), Pi ("a", TClass, Pi ("b", TClass, Pi ("c", TClass, Pi ("d", TClass, Impl (Pi ("x", TClass, Pi ("y", TClass, Pi ("z", TClass, Impl (And (App (App (Var "p1", Var "x"), Var "y")) (App (App (Var "p1", Var "y"), Var "z"))) (App (App (Var "p1", Var "x"), Var "z")))))) (Impl (And (And (App (App (Var "p1", Var "a"), Var "b")) (App (App (Var "p1", Var "c"), Var "b"))) (App (App (Var "p1", Var "b"), Var "d"))) (And (App (App (Var "p1", Var "a"), Var "d")) (App (App (Var "p1", Var "c"), Var "d"))))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (Impl (TClass) (TProp)), Lam ("a", TClass, Lam ("b", TClass, Lam ("c", TClass, Lam ("d", TClass, Lam ("hTrans", Pi ("x", TClass, Pi ("y", TClass, Pi ("z", TClass, Impl (And (App (App (Var "p1", Var "x"), Var "y")) (App (App (Var "p1", Var "y"), Var "z"))) (App (App (Var "p1", Var "x"), Var "z"))))), Lam ("hUB", And (And (App (App (Var "p1", Var "a"), Var "b")) (App (App (Var "p1", Var "c"), Var "b"))) (App (App (Var "p1", Var "b"), Var "d")), Pair (App (App (App (App (Var "hTrans", Var "a"), Var "b"), Var "d"), Pair (Fst (Fst (Var "hUB")), Snd (Var "hUB"))), App (App (App (App (Var "hTrans", Var "c"), Var "b"), Var "d"), Pair (Snd (Fst (Var "hUB")), Snd (Var "hUB")))))))))))
  }

  val thm_transitive_common_lower_bound : TheoremRecord = {
    id = 267,
    name = "thm_transitive_common_lower_bound",
    statement =
      Pi ("p1", Impl (TClass) (Impl (TClass) (TProp)), Pi ("a", TClass, Pi ("b", TClass, Pi ("c", TClass, Pi ("d", TClass, Impl (Pi ("x", TClass, Pi ("y", TClass, Pi ("z", TClass, Impl (And (App (App (Var "p1", Var "x"), Var "y")) (App (App (Var "p1", Var "y"), Var "z"))) (App (App (Var "p1", Var "x"), Var "z")))))) (Impl (And (App (App (Var "p1", Var "d"), Var "b")) (And (App (App (Var "p1", Var "b"), Var "a")) (App (App (Var "p1", Var "b"), Var "c")))) (And (App (App (Var "p1", Var "d"), Var "a")) (App (App (Var "p1", Var "d"), Var "c"))))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (Impl (TClass) (TProp)), Lam ("a", TClass, Lam ("b", TClass, Lam ("c", TClass, Lam ("d", TClass, Lam ("hTrans", Pi ("x", TClass, Pi ("y", TClass, Pi ("z", TClass, Impl (And (App (App (Var "p1", Var "x"), Var "y")) (App (App (Var "p1", Var "y"), Var "z"))) (App (App (Var "p1", Var "x"), Var "z"))))), Lam ("hLB", And (App (App (Var "p1", Var "d"), Var "b")) (And (App (App (Var "p1", Var "b"), Var "a")) (App (App (Var "p1", Var "b"), Var "c"))), Pair (App (App (App (App (Var "hTrans", Var "d"), Var "b"), Var "a"), Pair (Fst (Var "hLB"), Fst (Snd (Var "hLB")))), App (App (App (App (Var "hTrans", Var "d"), Var "b"), Var "c"), Pair (Fst (Var "hLB"), Snd (Snd (Var "hLB"))))))))))))
  }

  val thm_not_conclusion_to_not_and : TheoremRecord = {
    id = 268,
    name = "thm_not_conclusion_to_not_and",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Impl (And (Var "p1") (Var "p2")) (Var "p3")) (Impl (Var "p3") (Const "False"))) (Impl (Var "p1") (Impl (Var "p2") (Const "False")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (Impl (And (Var "p1") (Var "p2")) (Var "p3")) (Impl (Var "p3") (Const "False")), Lam ("h1", Var "p1", Lam ("h2", Var "p2", App (Snd (Var "h"), App (Fst (Var "h"), Pair (Var "h1", Var "h2")))))))))
  }

  (* 269. (((P -> Q) /\ (Q -> R)) /\ P) -> R
     (general form of former records 156, 187) *)
  val thm_impl_chain_apply : TheoremRecord = {
    id = 269,
    name = "thm_impl_chain_apply",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3"))) (Var "p1")) (Var "p3")))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3"))) (Var "p1"), App (Snd (Fst (Var "h")), App (Fst (Fst (Var "h")), Snd (Var "h")))))))
  }

  val thm_or_elim_common_goal : TheoremRecord = {
    id = 270,
    name = "thm_or_elim_common_goal",
    statement =
      Pi ("p1", Impl (TClass) (Impl (TClass) (TProp)), Pi ("p2", Impl (TClass) (Impl (TClass) (TProp)), Pi ("p3", Impl (TClass) (Impl (TClass) (TProp)), Pi ("x", TClass, Pi ("A", TClass, Impl (And (Impl (App (App (Var "p1", Var "x"), Var "A")) (App (App (Var "p2", Var "x"), Var "A"))) (Impl (App (App (Var "p3", Var "x"), Var "A")) (App (App (Var "p2", Var "x"), Var "A")))) (Impl (Pi ("C", TProp, Impl (Impl (App (App (Var "p1", Var "x"), Var "A")) (Var "C")) (Impl (Impl (App (App (Var "p3", Var "x"), Var "A")) (Var "C")) (Var "C")))) (App (App (Var "p2", Var "x"), Var "A")))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (Impl (TClass) (TProp)), Lam ("p2", Impl (TClass) (Impl (TClass) (TProp)), Lam ("p3", Impl (TClass) (Impl (TClass) (TProp)), Lam ("x", TClass, Lam ("A", TClass, Lam ("h", And (Impl (App (App (Var "p1", Var "x"), Var "A")) (App (App (Var "p2", Var "x"), Var "A"))) (Impl (App (App (Var "p3", Var "x"), Var "A")) (App (App (Var "p2", Var "x"), Var "A"))), Lam ("hOr", Pi ("C", TProp, Impl (Impl (App (App (Var "p1", Var "x"), Var "A")) (Var "C")) (Impl (Impl (App (App (Var "p3", Var "x"), Var "A")) (Var "C")) (Var "C"))), App (App (App (Var "hOr", App (App (Var "p2", Var "x"), Var "A")), Fst (Var "h")), Snd (Var "h")))))))))
  }

  val thm_impl_and_intro : TheoremRecord = {
    id = 271,
    name = "thm_impl_and_intro",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3"))) (Impl (Var "p1") (And (Var "p2") (Var "p3")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (Impl (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3")), Lam ("hx", Var "p1", Pair (App (Fst (Var "h"), Var "hx"), App (Snd (Var "h"), Var "hx")))))))
  }

  val thm_and_rule_then_rule : TheoremRecord = {
    id = 272,
    name = "thm_and_rule_then_rule",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Pi ("p5", TProp, Impl (And (Impl (And (Var "p1") (Var "p2")) (Var "p3")) (Impl (And (Var "p4") (Var "p3")) (Var "p5"))) (Impl (And (And (Var "p1") (Var "p2")) (Var "p4")) (Var "p5"))))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("p5", TProp, Lam ("h", And (Impl (And (Var "p1") (Var "p2")) (Var "p3")) (Impl (And (Var "p4") (Var "p3")) (Var "p5")), Lam ("hIn", And (And (Var "p1") (Var "p2")) (Var "p4"), App (Snd (Var "h"), Pair (Snd (Var "hIn"), App (Fst (Var "h"), Fst (Var "hIn")))))))))))
  }

  (* 273. (P x /\ forall Z, (P Z -> Q Z)) -> Q x
     (general form of former records 161, 162) *)
  val thm_member_forall_apply : TheoremRecord = {
    id = 273,
    name = "thm_member_forall_apply",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Pi ("x", TClass, Impl (And (App (Var "p1", Var "x")) (Pi ("Z", TClass, Impl (App (Var "p1", Var "Z")) (App (Var "p2", Var "Z"))))) (App (Var "p2", Var "x"))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("x", TClass, Lam ("h", And (App (Var "p1", Var "x")) (Pi ("Z", TClass, Impl (App (Var "p1", Var "Z")) (App (Var "p2", Var "Z")))), App (App (Snd (Var "h"), Var "x"), Fst (Var "h"))))))
  }

  val thm_impl_trans_keep_premise : TheoremRecord = {
    id = 274,
    name = "thm_impl_trans_keep_premise",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Impl (Var "p1") (Var "p2")) (Impl (And (Var "p1") (Var "p2")) (Var "p3"))) (Impl (Var "p1") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (Impl (Var "p1") (Var "p2")) (Impl (And (Var "p1") (Var "p2")) (Var "p3")), Lam ("hxfx", Var "p1", App (Snd (Var "h"), Pair (Var "hxfx", App (Fst (Var "h"), Var "hxfx"))))))))
  }

  val thm_apply_hypothesis : TheoremRecord = {
    id = 275,
    name = "thm_apply_hypothesis",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Pi ("p3", TProp, Impl (And (Pi ("Y", TClass, Impl (App (Var "p1", Var "Y")) (App (Var "p2", Var "Y")))) (Impl (Pi ("Y", TClass, Impl (App (Var "p1", Var "Y")) (App (Var "p2", Var "Y")))) (Var "p3"))) (Var "p3")))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("p3", TProp, Lam ("h", And (Pi ("Y", TClass, Impl (App (Var "p1", Var "Y")) (App (Var "p2", Var "Y")))) (Impl (Pi ("Y", TClass, Impl (App (Var "p1", Var "Y")) (App (Var "p2", Var "Y")))) (Var "p3")), App (Snd (Var "h"), Fst (Var "h"))))))
  }

  val thm_impl_and_apply_swap : TheoremRecord = {
    id = 276,
    name = "thm_impl_and_apply_swap",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (Impl (Var "p1") (And (Var "p2") (Var "p3"))) (Var "p1")) (And (Var "p3") (Var "p2"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (Impl (Var "p1") (And (Var "p2") (Var "p3"))) (Var "p1"), Pair (Snd (App (Fst (Var "h"), Snd (Var "h"))), Fst (App (Fst (Var "h"), Snd (Var "h"))))))))
  }

  val thm_modus_ponens_then_impl : TheoremRecord = {
    id = 277,
    name = "thm_modus_ponens_then_impl",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Var "p1") (Impl (Var "p1") (Var "p2"))) (Impl (Var "p2") (Var "p3"))) (And (Var "p1") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Var "p1") (Impl (Var "p1") (Var "p2"))) (Impl (Var "p2") (Var "p3")), Pair (Fst (Fst (Var "h")), App (Snd (Var "h"), App (Snd (Fst (Var "h")), Fst (Fst (Var "h")))))))))
  }

  val thm_curry : TheoremRecord = {
    id = 278,
    name = "thm_curry",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (Impl (And (Var "p1") (Var "p2")) (Var "p3")) (Impl (Var "p1") (Impl (Var "p2") (Var "p3")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", Impl (And (Var "p1") (Var "p2")) (Var "p3"), Lam ("hxA", Var "p1", Lam ("hxB", Var "p2", App (Var "h", Pair (Var "hxA", Var "hxB"))))))))
  }

  val thm_uncurry : TheoremRecord = {
    id = 279,
    name = "thm_uncurry",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (Impl (Var "p1") (Impl (Var "p2") (Var "p3"))) (Impl (And (Var "p1") (Var "p2")) (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", Impl (Var "p1") (Impl (Var "p2") (Var "p3")), Lam ("hAB", And (Var "p1") (Var "p2"), App (App (Var "h", Fst (Var "hAB")), Snd (Var "hAB")))))))
  }

  (* 280. (((P \/ (Q /\ R)) /\ ~P) /\ ~R) -> False
     (general form of former records 171) *)
  val thm_or_both_refuted : TheoremRecord = {
    id = 280,
    name = "thm_or_both_refuted",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Pi ("C", TProp, Impl (Impl (Var "p1") (Var "C")) (Impl (Impl (And (Var "p2") (Var "p3")) (Var "C")) (Var "C")))) (Impl (Var "p1") (Const "False"))) (Impl (Var "p3") (Const "False"))) (Const "False")))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Pi ("C", TProp, Impl (Impl (Var "p1") (Var "C")) (Impl (Impl (And (Var "p2") (Var "p3")) (Var "C")) (Var "C")))) (Impl (Var "p1") (Const "False"))) (Impl (Var "p3") (Const "False")), App (App (App (Fst (Fst (Var "h")), Const "False"), Snd (Fst (Var "h"))), Lam ("hR", And (Var "p2") (Var "p3"), App (Snd (Var "h"), Snd (Var "hR"))))))))
  }

  val thm_disjunctive_syllogism_under_impl : TheoremRecord = {
    id = 281,
    name = "thm_disjunctive_syllogism_under_impl",
    statement =
      Pi ("p1", Impl (TClass) (TProp), Pi ("p2", Impl (TClass) (TProp), Pi ("p3", Impl (TClass) (Impl (TClass) (TProp)), Pi ("x", TClass, Pi ("B2", TClass, Impl (And (Impl (App (Var "p1", Var "x")) (Pi ("C", TProp, Impl (Impl (App (Var "p2", Var "x")) (Var "C")) (Impl (Impl (App (App (Var "p3", Var "x"), Var "B2")) (Var "C")) (Var "C"))))) (Impl (And (App (Var "p1", Var "x")) (App (Var "p2", Var "x"))) (Const "False"))) (Impl (App (Var "p1", Var "x")) (App (App (Var "p3", Var "x"), Var "B2")))))))),
    proofProgram =
      Lam ("p1", Impl (TClass) (TProp), Lam ("p2", Impl (TClass) (TProp), Lam ("p3", Impl (TClass) (Impl (TClass) (TProp)), Lam ("x", TClass, Lam ("B2", TClass, Lam ("h", And (Impl (App (Var "p1", Var "x")) (Pi ("C", TProp, Impl (Impl (App (Var "p2", Var "x")) (Var "C")) (Impl (Impl (App (App (Var "p3", Var "x"), Var "B2")) (Var "C")) (Var "C"))))) (Impl (And (App (Var "p1", Var "x")) (App (Var "p2", Var "x"))) (Const "False")), Lam ("hxB1", App (Var "p1", Var "x"), App (App (App (App (Fst (Var "h"), Var "hxB1"), App (App (Var "p3", Var "x"), Var "B2")), Lam ("hxA", App (Var "p2", Var "x"), App (App (Const "pst_false_elim", App (App (Var "p3", Var "x"), Var "B2")), App (Snd (Var "h"), Pair (Var "hxB1", Var "hxA"))))), Lam ("hxB2", App (App (Var "p3", Var "x"), Var "B2"), Var "hxB2")))))))))
  }

  val thm_and3_drop_middle : TheoremRecord = {
    id = 282,
    name = "thm_and3_drop_middle",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Var "p1") (Var "p2")) (Var "p3")) (And (Var "p1") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Var "p1") (Var "p2")) (Var "p3"), Pair (Fst (Fst (Var "h")), Snd (Var "h"))))))
  }

  val thm_and3_drop_first : TheoremRecord = {
    id = 283,
    name = "thm_and3_drop_first",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Var "p1") (Var "p2")) (Var "p3")) (And (Var "p2") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Var "p1") (Var "p2")) (Var "p3"), Pair (Snd (Fst (Var "h")), Snd (Var "h"))))))
  }

  val thm_impl_and3_intro : TheoremRecord = {
    id = 284,
    name = "thm_impl_and3_intro",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Impl (And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3"))) (Impl (Var "p1") (Var "p4"))) (Impl (Var "p1") (And (And (Var "p2") (Var "p3")) (Var "p4"))))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("h", And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3"))) (Impl (Var "p1") (Var "p4")), Lam ("huP", Var "p1", Pair (Pair (App (Fst (Fst (Var "h")), Var "huP"), App (Snd (Fst (Var "h")), Var "huP")), App (Snd (Var "h"), Var "huP"))))))))
  }

  val thm_impl_and_proj_right : TheoremRecord = {
    id = 285,
    name = "thm_impl_and_proj_right",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (Impl (Var "p1") (And (Var "p2") (Var "p3"))) (Impl (Var "p1") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", Impl (Var "p1") (And (Var "p2") (Var "p3")), Lam ("hxEq", Var "p1", Snd (App (Var "h", Var "hxEq")))))))
  }

  val thm_impl_trans_three : TheoremRecord = {
    id = 286,
    name = "thm_impl_trans_three",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Impl (And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p3") (Var "p4"))) (Impl (Var "p1") (Var "p3"))) (Impl (Var "p1") (Var "p4")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("h", And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p3") (Var "p4"))) (Impl (Var "p1") (Var "p3")), Lam ("huX", Var "p1", App (Snd (Fst (Var "h")), App (Snd (Var "h"), Var "huX"))))))))
  }

  val thm_and_right_impl : TheoremRecord = {
    id = 287,
    name = "thm_and_right_impl",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Impl (And (And (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3"))) (Impl (Var "p1") (Var "p3"))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("h", And (And (Var "p1") (Var "p2")) (Impl (Var "p2") (Var "p3")), Lam ("hfHom", Var "p1", App (Snd (Var "h"), Snd (Fst (Var "h"))))))))
  }

  val thm_impl_and_intro_then_rule : TheoremRecord = {
    id = 288,
    name = "thm_impl_and_intro_then_rule",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Pi ("p3", TProp, Pi ("p4", TProp, Impl (And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3"))) (Impl (And (Var "p2") (Var "p3")) (Var "p4"))) (Impl (Var "p1") (Var "p4")))))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("p3", TProp, Lam ("p4", TProp, Lam ("h", And (And (Impl (Var "p1") (Var "p2")) (Impl (Var "p1") (Var "p3"))) (Impl (And (Var "p2") (Var "p3")) (Var "p4")), Lam ("hpOm", Var "p1", App (Snd (Var "h"), Pair (App (Fst (Fst (Var "h")), Var "hpOm"), App (Snd (Fst (Var "h")), Var "hpOm")))))))))
  }

  (* 289. ((P -> Q) /\ P) -> Q
     (general form of former records 197) *)
  val thm_modus_ponens_and : TheoremRecord = {
    id = 289,
    name = "thm_modus_ponens_and",
    statement =
      Pi ("p1", TProp, Pi ("p2", TProp, Impl (And (Impl (Var "p1") (Var "p2")) (Var "p1")) (Var "p2"))),
    proofProgram =
      Lam ("p1", TProp, Lam ("p2", TProp, Lam ("h", And (Impl (Var "p1") (Var "p2")) (Var "p1"), App (Fst (Var "h"), Snd (Var "h")))))
  }

end;
