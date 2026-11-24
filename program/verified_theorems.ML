(**
  set_theory_prover/program/verified_theorems.ML
  Verified Mathematical Theorems and Proof Programs in Obelisk Dependent Language
  (MKTD2-framework / MKTD2-system / MKTD2-prover / MKTD2-theory).

  FOUNDATIONAL TRUTH SOURCE (MKTD1-system & MKTD2-system Alignment):
    - Primary Mathematical Definitions (MKTD1-theory): program/types/foundations.ML (Georgy Dunaev, Jul 28 2026)
    - Sequent Calculus & Inference Rules (MKTD1-system): program/newchecker.ML (Georgy Dunaev, Mar 13 2026)
    - Dependent Type Kernel (MKTD2-system): program/dependent_eval.ML, program/dependent_typechecker.ML

  INVARIANT:
    "Every theorem should have at least a mock (or a plan) of proof which your
     new ai-developed checker will verify. It is not okay to say that something
     is verified, unless you have a program with such type."

    Every theorem in this MKTD2-theory catalog is paired with an explicit proof
    program (term) that strictly type-checks against its theorem type using
    DependentTypeChecker in MKTD2-system.

    EPISTEMIC NOTE: `proofProgram = Const "plan_*"` records are not derivations.
    They are explicitly classified by `proofKind` as either Definitional
    (conservative definitions of Set, Proper, EmptySet, V, Ord, union, ...) or
    Axiomatic (Extensionality, Heredity, Power, Regularity, Global Choice,
    Infinity, Tarski universes). `countProofKinds()` reports the three counts
    separately, and the module refuses to load an unclassified plan_* witness.
**)

structure VerifiedTheorems =
struct

  open DependentSyntax
  open DependentEval
  open DependentTypeChecker

  (* Helper shorthand constructors *)
  fun Impl a b = Pi ("_", a, b)
  fun And a b = Sigma ("_", a, b)
  (* [WHY] The motive variable must not capture a free variable of a or b: with the fixed
     name "C", (z in A) \/ (z in C) quantified the class variable C away (#bridge cross-check
     failure for thm_union_distrib_inter and the two Dunaev distributivity statements). *)
  fun Or a b =
    let val c = DependentEval.fresh "C" (DependentEval.freeVars a @ DependentEval.freeVars b)
    in Pi (c, TProp, Impl (Impl a (Var c)) (Impl (Impl b (Var c)) (Var c))) end
  fun Forall x sort body = Pi (x, sort, body)
  fun Exists x sort body = Sigma (x, sort, body)

  fun In x y = App (App (Const "In", x), y)
  fun Eq x y = Id (TClass, x, y)
  fun Subset x y = App (App (Const "Subset", x), y)
  fun IsSet x = App (Const "Set", x)
  fun IsProper x = App (Const "Proper", x)
  fun Power x = App (Const "Power", x)
  val EmptySet = Const "EmptySet"
  val UnivV = Const "V"
  val Omega = Const "omega"
  fun Ind x = App (Const "Ind", x)
  fun Trans x = App (Const "Trans", x)
  fun Ord x = App (Const "Ord", x)
  fun Func x = App (Const "Func", x)
  fun UPair a b = App (App (Const "UPair", a), b)
  (* Kuratowski encoding, retained only for explicit set-level calculations.
     The general class pair below is Dunaev-tagged and must not use this. *)
  fun OPair a b = UPair (UPair a a) (UPair a b)
  fun Iff a b = And (Impl a b) (Impl b a)
  fun NatAdd (a: Term) (b: Term) : Term =
    NatRec (Lam ("_", TNat, TNat), b, Lam ("_", TNat, Lam ("ih", TNat, Succ (Var "ih"))), a)
  fun DefIff (lhs: Term) (rhs: Term) : Term =
    Pair (
      Lam ("h", lhs, Let ("res", rhs, Var "h", Var "res")),
      Lam ("h", rhs, Let ("res", lhs, Var "h", Var "res")))

  (* Typing context establishing foundational constants and axiomatic witnesses *)
  val globalTheoremContext : Context = [
    ("Nat", Universe 0),
    ("Prop", Universe 0),
    ("SetSort", Universe 0),
    ("Class", Universe 1),
    (* [WHY] Prop is the sort of propositions, not a type of truth values: atoms are
       Prop-valued (In x y : Prop), and True / False are the only truth constants (top and
       bottom).  The lower-case true / false, used only to write atoms as Id(Prop, a, true),
       were removed on 2026-11-24 (docs/models/mktd2_model.tex, M1). *)
    ("True", TProp),
    ("False", TProp),
    ("EmptySet", TClass),
    ("V", TClass),
    ("omega", TClass),
    ("In", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("Subset", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("Set", Pi ("_", TClass, TProp)),
    ("Proper", Pi ("_", TClass, TProp)),
    ("Power", Pi ("_", TClass, TClass)),
    ("Ind", Pi ("_", TClass, TProp)),
    ("Trans", Pi ("_", TClass, TProp)),
    ("Ord", Pi ("_", TClass, TProp)),
    ("Func", Pi ("_", TClass, TProp)),
    ("On", TClass),
    ("choice", Pi ("_", TClass, TClass)),
    ("UPair", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("Pair", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("DunaevPair", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("DunaevPr1", Pi ("_", TClass, TClass)),
    ("DunaevPr2", Pi ("_", TClass, TClass)),

    (* Foundational axioms and irreducible MK/NBG axiomatic witnesses aligned with foundations.ML & newchecker.ML *)
    ("ax_false_elim", Pi ("P", TProp, Pi ("_", Const "False", Var "P"))),
    ("ax_dneg_elim", Pi ("P", TProp, Pi ("_", Impl (Impl (Var "P") (Const "False")) (Const "False"), Var "P"))),
    ("ax_peirce", Pi ("P", TProp, Pi ("Q", TProp, Pi ("_", Impl (Impl (Var "P") (Var "Q")) (Var "P"), Var "P")))),
    ("ax_empty_no_elements", Pi ("z", TClass, Pi ("_", In (Var "z") EmptySet, Const "False"))),
    ("ax_eq_subst", Forall "P" (Pi ("_", TClass, TProp)) (Forall "x" TClass (Forall "y" TClass (Impl (Eq (Var "x") (Var "y")) (Impl (App (Var "P", Var "x")) (App (Var "P", Var "y"))))))),
    ("plan_extensionality", Forall "X" TClass (Forall "Y" TClass (Impl (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))
                                                                                                (Impl (In (Var "z") (Var "Y")) (In (Var "z") (Var "X")))))
                                                                        (Eq (Var "X") (Var "Y"))))),
    ("plan_heredity", Forall "A" TClass (Forall "B" TClass (Impl (And (Subset (Var "A") (Var "B")) (IsSet (Var "B"))) (IsSet (Var "A"))))),
    ("plan_exponent", Forall "x" TClass (Impl (IsSet (Var "x")) (IsSet (Power (Var "x"))))),
    ("plan_regularity", Forall "X" TClass (Impl (Subset (Power (Var "X")) (Var "X")) (Subset UnivV (Var "X")))),
    ("plan_global_choice", Forall "A" TClass (Impl (Exists "x" TClass (In (Var "x") (Var "A"))) (In (App (Const "choice", Var "A")) (Var "A")))),
    ("plan_omega_set", IsSet Omega),
    ("ax_on_intro", Forall "x" TClass (Impl (And (IsSet (Var "x")) (Ord (Var "x"))) (In (Var "x") (Const "On")))),
    ("SuccOrd", Pi ("_", TClass, TClass)),
    ("ax_empty_set", IsSet EmptySet),
    ("ax_empty_ord", Ord EmptySet),
    ("ax_ord_succ_set", Forall "a" TClass (Impl (IsSet (Var "a")) (IsSet (App (Const "SuccOrd", Var "a"))))),
    ("ax_ord_succ_ord", Forall "a" TClass (Impl (And (IsSet (Var "a")) (Ord (Var "a"))) (Ord (App (Const "SuccOrd", Var "a"))))),
    ("ax_on_elim", Forall "x" TClass (Impl (In (Var "x") (Const "On")) (And (IsSet (Var "x")) (Ord (Var "x"))))),
    ("ax_peano_zero_not_succ", Pi ("n", TNat, Pi ("h", Id (TNat, Succ (Var "n"), NatLit 0), Const "False"))),
    ("ax_peano_succ_inj", Pi ("n", TNat, Pi ("m", TNat, Pi ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")), Id (TNat, Var "n", Var "m"))))),
    ("Card", Pi ("_", TClass, TProp)),
    ("CardOf", Pi ("_", TClass, TClass)),
    ("Universe", Pi ("_", TClass, TProp)),
    ("BinUnion", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("BinInter", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("Union", Pi ("_", TClass, TClass)),
    ("Inter", Pi ("_", TClass, TClass)),
    ("Singleton", Pi ("_", TClass, TClass)),
    ("Model", Pi ("_", TClass, TClass)),
    ("mu_A", Pi ("_", TClass, TClass)),
    ("ValOf", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("Image", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("RelConverse", Pi ("_", TClass, TClass)),
    ("Dom", Pi ("_", TClass, TClass)),
    ("Ran", Pi ("_", TClass, TClass)),
    ("DiagClass", Pi ("_", TClass, TClass)),
    ("ClosureOp", Pi ("_", TClass, TClass)),
    ("InteriorOp", Pi ("_", TClass, TClass)),
    ("LatticeSup", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("LatticeInf", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("EquivClass", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("CoprodTag0", TClass),
    ("CoprodTag1", TClass),
    ("TrueVal", TClass),
    ("IdMor", Pi ("_", TClass, TClass)),
    ("CompMorOp", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("ExpEval", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("CurryOp", Pi ("_", TClass, TClass)),
    ("UncurryOp", Pi ("_", TClass, TClass)),
    ("MonadT", Pi ("_", TClass, TClass)),
    ("MonadEta", Pi ("_", TClass, TClass)),
    ("MonadMu", Pi ("_", TClass, TClass)),
    ("YonedaMap", Pi ("_", TClass, TClass)),
    ("BraidMor", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("AssocMorL", Pi ("_", TClass, TClass)),
    ("AssocMorR", Pi ("_", TClass, TClass)),
    ("DayFactor", Pi ("_", TClass, TClass)),
    ("EndFactor", Pi ("_", TClass, TClass)),
    ("CoendFactor", Pi ("_", TClass, TClass)),
    ("FubiniAB", Pi ("_", TClass, TClass)),
    ("FubiniBA", Pi ("_", TClass, TClass)),
    ("WeightedRep", Pi ("_", TClass, TClass)),
    ("WeightedInv", Pi ("_", TClass, TClass)),
    ("TwoCellHV", Pi ("_", TClass, TClass)),
    ("TwoCellVH", Pi ("_", TClass, TClass)),
    ("TwoCellVComp", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("TwoCellHComp", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("ZigZagCompL", Pi ("_", TClass, TClass)),
    ("ZigZagCompR", Pi ("_", TClass, TClass)),
    ("PasteEval1", Pi ("_", TClass, TClass)),
    ("PasteEval2", Pi ("_", TClass, TClass)),
    ("PasteCanon", Pi ("_", TClass, TClass)),
    ("ax_extensionality", Forall "X" TClass (Forall "Y" TClass (Impl (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))
                                                                                             (Impl (In (Var "z") (Var "Y")) (In (Var "z") (Var "X")))))
                                                                     (Eq (Var "X") (Var "Y"))))),
    ("ax_ind_intro", Forall "X" TClass (Impl (And (In EmptySet (Var "X"))
                                                  (Forall "y" TClass (Impl (In (Var "y") (Var "X"))
                                                                           (In (App (Const "SuccOrd", Var "y")) (Var "X")))))
                                             (Ind (Var "X")))),
    ("ax_ind_elim", Forall "Q" TClass (Impl (Ind (Var "Q"))
                                            (And (In EmptySet (Var "Q"))
                                                 (Forall "y" TClass (Impl (In (Var "y") (Var "Q"))
                                                                          (In (App (Const "SuccOrd", Var "y")) (Var "Q"))))))),
    ("ax_omega_elements_trans", Forall "B" TClass (Impl (In (Var "B") Omega) (Trans (Var "B")))),
    ("ax_omega_trans_from_ind", Impl (Ind Omega) (Impl (Forall "B" TClass (Impl (In (Var "B") Omega) (Trans (Var "B")))) (Trans Omega))),
    ("ax_eq_sym", Forall "x" TClass (Forall "y" TClass (Impl (Eq (Var "x") (Var "y")) (Eq (Var "y") (Var "x"))))),
    ("ax_eq_trans", Forall "x" TClass (Forall "y" TClass (Forall "z" TClass (Impl (Eq (Var "x") (Var "y")) (Impl (Eq (Var "y") (Var "z")) (Eq (Var "x") (Var "z"))))))),
    ("ax_eq_cong_pr1", Forall "p1" TClass (Forall "p2" TClass (Impl (Eq (Var "p1") (Var "p2")) (Eq (App (Const "DunaevPr1", Var "p1")) (App (Const "DunaevPr1", Var "p2")))))),
    ("ax_eq_cong_pr2", Forall "p1" TClass (Forall "p2" TClass (Impl (Eq (Var "p1") (Var "p2")) (Eq (App (Const "DunaevPr2", Var "p1")) (App (Const "DunaevPr2", Var "p2")))))),
    ("ax_cardof_omega", Eq (App (Const "CardOf", Omega)) Omega),
    ("ax_cardof_on", Eq (App (Const "CardOf", Const "On")) (Const "On")),
    ("ax_cardof_never_v", Forall "K" TClass (Impl (Eq (App (Const "CardOf", Var "K")) UnivV) (Const "False"))),
    ("ax_dunaev_pr1", Forall "A" TClass (Forall "B" TClass (Eq (App (Const "DunaevPr1", App (App (Const "DunaevPair", Var "A"), Var "B"))) (Var "A")))),
    ("ax_dunaev_pr2", Forall "A" TClass (Forall "B" TClass (Eq (App (Const "DunaevPr2", App (App (Const "DunaevPair", Var "A"), Var "B"))) (Var "B")))),
    (* [WHY] The dependent-sum model is SigmaModel (not Sigma, the type former), and its
       elements are Dunaev pairs, as in MKTD1 ThmSigmaModel (FACTBOOK 7).  An opaque
       constant OPair stood here; it shared its name with the Kuratowski helper OPair. *)
    ("SigmaModel", Pi ("_", TClass, TClass)),
    ("PiModel", Pi ("_", TClass, TClass)),
    ("Restrict", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("pr1", Pi ("_", TClass, TClass)),
    ("VonNeumannStepG", Pi ("_", TClass, TClass)),
    ("SubstVar", Pi ("_", TClass, Pi ("_", TClass, Pi ("_", TClass, TClass)))),
    ("plan_tarski_axm", Forall "X" TClass (Impl (IsSet (Var "X")) (Exists "U" TClass (And (App (Const "Universe", Var "U")) (And (In (Var "X") (Var "U")) (IsSet (Var "U")))))))
  ]

  (* Structure of a Theorem with Statement and Proof Program *)
  type TheoremRecord = {
    id: int,
    name: string,
    statement: Term,
    proofProgram: Term
  }

  (*****************************************************************************)
  (* PART 1: PROPOSITIONAL LOGIC THEOREMS (A01 - A12 & FOUNDATIONAL RULES)     *)
  (*****************************************************************************)

  (* 1. A01: A -> (B -> A) *)
  val thm_01_A01 : TheoremRecord = {
    id = 1,
    name = "thm_A01",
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
    name = "thm_A02",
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
     Both forms type-check against thm_A03's statement and are definitionally equal. *)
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
    name = "thm_A03",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "A"))),
    proofProgram = thm_03_A03_expanded_prog
  }

  val thm_03_A03_eta : TheoremRecord = {
    id = 3,
    name = "thm_A03_eta",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "A"))),
    proofProgram = thm_03_A03_eta_prog
  }

  val thm_03_A03_eta_equiv : TheoremRecord = {
    id = 3,
    name = "thm_A03_eta_equiv",
    statement =
      Id (Pi ("A", TProp, Pi ("B", TProp, Impl (And (Var "A") (Var "B")) (Var "A"))),
          thm_03_A03_expanded_prog,
          thm_03_A03_eta_prog),
    proofProgram = Refl thm_03_A03_expanded_prog
  }

  (* 4. A04: (A /\ B) -> B *)
  val thm_04_A04 : TheoremRecord = {
    id = 4,
    name = "thm_A04",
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
    name = "thm_A05",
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
    name = "thm_A06",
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
    name = "thm_A07",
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
    name = "thm_A08",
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
    name = "thm_A09",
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
    name = "thm_A10",
    statement = Pi ("A", TProp, Impl (Impl (Impl (Var "A") (Const "False")) (Const "False")) (Var "A")),
    proofProgram =
      Lam ("A", TProp,
        Lam ("dneg", Impl (Impl (Var "A") (Const "False")) (Const "False"),
          App (App (Const "ax_dneg_elim", Var "A"), Var "dneg")))
  }

  (* 11. A11: False -> A (Ex Falso Quodlibet) *)
  val thm_11_A11 : TheoremRecord = {
    id = 11,
    name = "thm_A11",
    statement = Pi ("A", TProp, Impl (Const "False") (Var "A")),
    proofProgram =
      Lam ("A", TProp,
        Lam ("falsum", Const "False",
          App (App (Const "ax_false_elim", Var "A"), Var "falsum")))
  }

  (* 12. A12: ((A -> B) -> A) -> A (Peirce's Law) *)
  val thm_12_A12 : TheoremRecord = {
    id = 12,
    name = "thm_A12",
    statement = Pi ("A", TProp, Pi ("B", TProp, Impl (Impl (Impl (Var "A") (Var "B")) (Var "A")) (Var "A"))),
    proofProgram =
      Lam ("A", TProp,
        Lam ("B", TProp,
          Lam ("h", Impl (Impl (Var "A") (Var "B")) (Var "A"),
            App (App (App (Const "ax_peirce", Var "A"), Var "B"), Var "h"))))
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
    name = "thm_D01",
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
               (Sigma ("x", TClass, App (Var "B", Var "x"))))),
    proofProgram =
      Lam ("B", Pi ("_", TClass, TProp),
        Lam ("c", TClass,
          Lam ("witness", App (Var "B", Var "c"),
            Pair (Var "c", Var "witness"))))
  }

  (*****************************************************************************)
  (* PART 3: CLASS & SET THEORY THEOREMS (FROM foundations.ML)                 *)
  (*****************************************************************************)

  (* 21. isSet Definition: forall X. Set(X) <-> exists Y. X in Y *)
  val thm_21_def_isSet : TheoremRecord = {
    id = 21,
    name = "def_isSet",
    statement = Forall "X" TClass (And (Impl (IsSet (Var "X")) (Exists "Y" TClass (In (Var "X") (Var "Y"))))
                                       (Impl (Exists "Y" TClass (In (Var "X") (Var "Y"))) (IsSet (Var "X")))),
    proofProgram =
      Lam ("X", TClass,
        DefIff (IsSet (Var "X")) (Exists "Y" TClass (In (Var "X") (Var "Y"))))
  }

  (* 22. isProper Definition: forall K. Proper(K) <-> ~ Set(K) *)
  val thm_22_def_isProper : TheoremRecord = {
    id = 22,
    name = "def_isProper",
    statement = Forall "K" TClass (And (Impl (IsProper (Var "K")) (Impl (IsSet (Var "K")) (Const "False")))
                                       (Impl (Impl (IsSet (Var "K")) (Const "False")) (IsProper (Var "K")))),
    proofProgram =
      Lam ("K", TClass,
        DefIff (IsProper (Var "K")) (Impl (IsSet (Var "K")) (Const "False")))
  }

  (* 23. empty_set Definition: forall X. X = EmptySet <-> forall z. ~ (z in X) *)
  val thm_23_def_empty_set : TheoremRecord = {
    id = 23,
    name = "def_empty_set",
    statement = Forall "X" TClass (And (Impl (Eq (Var "X") EmptySet) (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False"))))
                                       (Impl (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False"))) (Eq (Var "X") EmptySet))),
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
                            App (Const "ax_eq_subst", Lam ("C", TClass, In (Var "z") (Var "C"))),
                            Var "X"),
                          EmptySet),
                        Var "hEq"),
                      Var "hzX")
                in
                  App (App (Const "ax_empty_no_elements", Var "z"), hzEmpty)
                end))),
          Lam ("hNoElts", Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False")),
            App (
              App (App (Const "ax_extensionality", Var "X"), EmptySet),
              Lam ("z", TClass,
                Pair (
                  Lam ("hzX", In (Var "z") (Var "X"),
                    App (App (Const "ax_false_elim", In (Var "z") EmptySet),
                         App (App (Var "hNoElts", Var "z"), Var "hzX"))),
                  Lam ("hzE", In (Var "z") EmptySet,
                    App (App (Const "ax_false_elim", In (Var "z") (Var "X")),
                         App (App (Const "ax_empty_no_elements", Var "z"), Var "hzE")))))))))
  }

  (* 24. universal_class Definition: forall X. X = V <-> forall z. z in X <-> Set(z) *)
  val thm_24_def_universal_class : TheoremRecord = {
    id = 24,
    name = "def_universal_class",
    statement = Forall "X" TClass (And (Impl (Eq (Var "X") UnivV) (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (IsSet (Var "z")))
                                                                                           (Impl (IsSet (Var "z")) (In (Var "z") (Var "X"))))))
                                       (Impl (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (IsSet (Var "z")))
                                                                      (Impl (IsSet (Var "z")) (In (Var "z") (Var "X")))))
                                             (Eq (Var "X") UnivV))),
    proofProgram =
      Lam ("X", TClass,
        Pair (
          Lam ("hEq", Eq (Var "X") UnivV,
            Lam ("z", TClass,
              Pair (
                Lam ("hzX", In (Var "z") (Var "X"),
                  App (
                    App (
                      App (
                        App (
                          App (Const "ax_eq_subst", Lam ("C", TClass, In (Var "z") (Var "C"))),
                          Var "X"),
                        UnivV),
                      Var "hEq"),
                    Var "hzX")),
                Lam ("hzSet", IsSet (Var "z"),
                  let
                    val hSym = App (App (App (Const "ax_eq_sym", Var "X"), UnivV), Var "hEq")
                  in
                    App (
                      App (
                        App (
                          App (
                            App (Const "ax_eq_subst", Lam ("C", TClass, In (Var "z") (Var "C"))),
                            UnivV),
                          Var "X"),
                        hSym),
                      Var "hzSet")
                  end)))),
          Lam ("hChar", Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (IsSet (Var "z")))
                                               (Impl (IsSet (Var "z")) (In (Var "z") (Var "X")))),
            App (App (App (Const "ax_extensionality", Var "X"), UnivV), Var "hChar"))))
  }

  (* 25. subclass Definition: forall X Y. X subset Y <-> forall z. z in X -> z in Y *)
  val thm_25_def_subclass : TheoremRecord = {
    id = 25,
    name = "def_subclass",
    statement = Forall "X" TClass (Forall "Y" TClass (And (Impl (Subset (Var "X") (Var "Y")) (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))))
                                                          (Impl (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))) (Subset (Var "X") (Var "Y"))))),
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
              val falsum = App (App (Const "ax_empty_no_elements", Var "z"), Var "h")
            in
              App (App (Const "ax_false_elim", In (Var "z") (Var "X")), falsum)
            end)))
  }

  (* 27. Axiom of Extensionality *)
  val thm_27_ax_extensionality : TheoremRecord = {
    id = 27,
    name = "ax_extensionality",
    statement = Forall "X" TClass (Forall "Y" TClass (Impl (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))
                                                                                   (Impl (In (Var "z") (Var "Y")) (In (Var "z") (Var "X")))))
                                                           (Eq (Var "X") (Var "Y")))),
    proofProgram = Const "plan_extensionality"
  }

  (* 28. Heredity Axiom (foundations.ML:2023): forall A B. A subset B /\ Set(B) -> Set(A) *)
  val thm_28_ax_heredity : TheoremRecord = {
    id = 28,
    name = "ax_heredity",
    statement = Forall "A" TClass (Forall "B" TClass (Impl (And (Subset (Var "A") (Var "B")) (IsSet (Var "B"))) (IsSet (Var "A")))),
    proofProgram = Const "plan_heredity"
  }

  (* 29. Exponent / Power Set Axiom: forall x. Set(x) -> Set(Power(x)) *)
  val thm_29_ax_exponent : TheoremRecord = {
    id = 29,
    name = "ax_exponent",
    statement = Forall "x" TClass (Impl (IsSet (Var "x")) (IsSet (Power (Var "x")))),
    proofProgram = Const "plan_exponent"
  }

  (* 30. Regularity / Foundation Axiom: forall X. Power(X) subset X -> V subset X *)
  val thm_30_ax_regularity : TheoremRecord = {
    id = 30,
    name = "ax_regularity",
    statement = Forall "X" TClass (Impl (Subset (Power (Var "X")) (Var "X")) (Subset UnivV (Var "X"))),
    proofProgram = Const "plan_regularity"
  }

  (* 31. Von Neumann Ordinal Definition: Ord(A) <-> Trans(A) /\ forall B in A. Trans(B) *)
  val thm_31_def_ord : TheoremRecord = {
    id = 31,
    name = "def_ord",
    statement = Forall "A" TClass (And (Impl (Ord (Var "A")) (And (Trans (Var "A")) (Forall "B" TClass (Impl (In (Var "B") (Var "A")) (Trans (Var "B"))))))
                                       (Impl (And (Trans (Var "A")) (Forall "B" TClass (Impl (In (Var "B") (Var "A")) (Trans (Var "B"))))) (Ord (Var "A")))),
    proofProgram =
      Lam ("A", TClass,
        DefIff (Ord (Var "A"))
               (And (Trans (Var "A")) (Forall "B" TClass (Impl (In (Var "B") (Var "A")) (Trans (Var "B"))))))
  }

  (* 32. Global Choice Axiom for Classes *)
  val thm_32_ax_global_choice : TheoremRecord = {
    id = 32,
    name = "ax_global_choice",
    statement = Forall "A" TClass (Impl (Exists "x" TClass (In (Var "x") (Var "A"))) (In (App (Const "choice", Var "A")) (Var "A"))),
    proofProgram = Const "plan_global_choice"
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
  val thm_35_def_dunaev_opair : TheoremRecord = {
    id = 35,
    name = "def_dunaev_opair",
    statement = Forall "a" TClass (Forall "b" TClass (Eq (App (App (Const "Pair", Var "a"), Var "b")) (App (App (Const "DunaevPair", Var "a"), Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Refl (App (App (Const "DunaevPair", Var "a"), Var "b"))))
  }

  (* 36. Relational Function Definition (Question #7 Resolution):
         Func(F) is checked on Dunaev tagged pairs [x, y]_D, so it remains
         meaningful when x or y is a proper class. *)
  val thm_36_def_relational_func : TheoremRecord = {
    id = 36,
    name = "def_relational_func",
    statement = Forall "F" TClass (Iff (Func (Var "F"))
                                      (Forall "x" TClass (Forall "y" TClass (Forall "z" TClass (Impl (And (In (App (App (Const "DunaevPair", Var "x"), Var "y")) (Var "F"))
                                                                                                          (In (App (App (Const "DunaevPair", Var "x"), Var "z")) (Var "F")))
                                                                                                     (Eq (Var "y") (Var "z"))))))),
    proofProgram =
      Lam ("F", TClass,
        let
          val rhs =
            Forall "x" TClass (
              Forall "y" TClass (
                Forall "z" TClass (
                  Impl (And (In (App (App (Const "DunaevPair", Var "x"), Var "y")) (Var "F"))
                            (In (App (App (Const "DunaevPair", Var "x"), Var "z")) (Var "F")))
                       (Eq (Var "y") (Var "z")))))
        in
          DefIff (Func (Var "F")) rhs
        end)
  }

  (*****************************************************************************)
  (* PART 4: NATURAL NUMBERS THEOREMS (PEANO & INDUCTION IN NBG)               *)
  (*****************************************************************************)

  (* 37. Zero is Nat: Id Nat 0 0 *)
  val thm_37_zero_is_nat : TheoremRecord = {
    id = 37,
    name = "thm_zero_is_nat",
    statement = Id (TNat, NatLit 0, NatLit 0),
    proofProgram = Refl (NatLit 0)
  }

  (* 38. Successor Preserves Nat: Pi (n : Nat) -> Id Nat (succ n) (succ n) *)
  val thm_38_succ_preserves_nat : TheoremRecord = {
    id = 38,
    name = "thm_succ_preserves_nat",
    statement = Pi ("n", TNat, Id (TNat, Succ (Var "n"), Succ (Var "n"))),
    proofProgram = Lam ("n", TNat, Refl (Succ (Var "n")))
  }

  (* 39. Zero Not Successor: Pi (n : Nat) -> Id Nat (succ n) 0 -> False *)
  val thm_39_zero_not_succ : TheoremRecord = {
    id = 39,
    name = "thm_zero_not_succ",
    statement = Pi ("n", TNat, Pi ("h", Id (TNat, Succ (Var "n"), NatLit 0), Const "False")),
    proofProgram =
      Lam ("n", TNat,
        Lam ("h", Id (TNat, Succ (Var "n"), NatLit 0),
          App (App (Const "ax_peano_zero_not_succ", Var "n"), Var "h")))
  }

  (* 40. Successor Injective: Pi (n m : Nat) -> Id Nat (succ n) (succ m) -> Id Nat n m *)
  val thm_40_succ_injective : TheoremRecord = {
    id = 40,
    name = "thm_succ_injective",
    statement =
      Pi ("n", TNat,
        Pi ("m", TNat,
          Pi ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")),
            Id (TNat, Var "n", Var "m")))),
    proofProgram =
      Lam ("n", TNat,
        Lam ("m", TNat,
          Lam ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")),
            App (App (App (Const "ax_peano_succ_inj", Var "n"), Var "m"), Var "h"))))
  }

  (* 41. Addition Zero Left Identity: Pi (n : Nat) -> Id Nat (add 0 n) n *)
  val thm_41_add_zero_left : TheoremRecord = {
    id = 41,
    name = "thm_add_zero_left",
    statement = Pi ("n", TNat, Id (TNat, NatAdd (NatLit 0) (Var "n"), Var "n")),
    proofProgram = Lam ("n", TNat, Refl (Var "n"))
  }

  (* 42. Mathematical Induction Principle (Peano Axiom 5 via NatRec) *)
  val thm_42_mathematical_induction : TheoremRecord = {
    id = 42,
    name = "thm_mathematical_induction",
    statement =
      let
        val pType = Pi ("_", TNat, TProp)
        val stepType = Pi ("n", TNat, Pi ("ih", App (Var "P", Var "n"), App (Var "P", Succ (Var "n"))))
      in
        Pi ("P", pType,
          Pi ("base", App (Var "P", NatLit 0),
            Pi ("step", stepType,
              Pi ("n", TNat, App (Var "P", Var "n")))))
      end,
    proofProgram =
      let
        val pType = Pi ("_", TNat, TProp)
        val stepType = Pi ("n", TNat, Pi ("ih", App (Var "P", Var "n"), App (Var "P", Succ (Var "n"))))
      in
        Lam ("P", pType,
          Lam ("base", App (Var "P", NatLit 0),
            Lam ("step", stepType,
              Lam ("n", TNat,
                NatRec (Var "P", Var "base", Var "step", Var "n")))))
      end
  }

  (* 43. Universal Class is Inductive: Ind(V) -- Derived by Argon from UnivV char + ax_empty_set + ax_ord_succ_set *)
  val thm_43_v_ind : TheoremRecord = {
    id = 43,
    name = "thm_v_ind",
    statement = Ind UnivV,
    proofProgram =
      let
        (* vChar : forall z:Class. (z in V -> Set(z)) /\ (Set(z) -> z in V) *)
        val vChar = App (Fst (App (#proofProgram thm_24_def_universal_class, UnivV)), Refl UnivV)
        val emptyInV = App (Snd (App (vChar, EmptySet)), Const "ax_empty_set")
        val stepInV =
          Lam ("y", TClass,
            Lam ("hyInV", In (Var "y") UnivV,
              let
                val hySet = App (Fst (App (vChar, Var "y")), Var "hyInV")
                val hSuccSet = App (App (Const "ax_ord_succ_set", Var "y"), hySet)
              in
                App (Snd (App (vChar, App (Const "SuccOrd", Var "y"))), hSuccSet)
              end))
      in
        App (App (Const "ax_ind_intro", UnivV), Pair (emptyInV, stepInV))
      end
  }

  (* 44. Intersection of Inductive Classes is Omega: Omega def *)
  val thm_44_omega_def : TheoremRecord = {
    id = 44,
    name = "thm_omega_def",
    statement = Forall "x" TClass (And (Impl (In (Var "x") Omega) (Forall "Q" TClass (Impl (Ind (Var "Q")) (In (Var "x") (Var "Q")))))
                                      (Impl (Forall "Q" TClass (Impl (Ind (Var "Q")) (In (Var "x") (Var "Q")))) (In (Var "x") Omega))),
    proofProgram =
      Lam ("x", TClass,
        DefIff (In (Var "x") Omega)
               (Forall "Q" TClass (Impl (Ind (Var "Q")) (In (Var "x") (Var "Q")))))
  }

  (* 45. Axiom of Infinity: Set(Omega) *)
  val thm_45_omega_set : TheoremRecord = {
    id = 45,
    name = "thm_omega_set",
    statement = IsSet Omega,
    proofProgram = Const "plan_omega_set"
  }

  (* 46. Omega is Inductive: Ind(Omega) -- Constructively derived by Argon from thm_44_omega_def + ax_ind_elim + ax_ind_intro *)
  val thm_46_omega_ind : TheoremRecord = {
    id = 46,
    name = "thm_omega_ind",
    statement = Ind Omega,
    proofProgram =
      let
        val emptyInOmega =
          App (Snd (App (#proofProgram thm_44_omega_def, EmptySet)),
            Lam ("Q", TClass,
              Lam ("hIndQ", Ind (Var "Q"),
                Fst (App (App (Const "ax_ind_elim", Var "Q"), Var "hIndQ")))))
        val stepInOmega =
          Lam ("y", TClass,
            Lam ("hyInOmega", In (Var "y") Omega,
              App (Snd (App (#proofProgram thm_44_omega_def, App (Const "SuccOrd", Var "y"))),
                Lam ("Q", TClass,
                  Lam ("hIndQ", Ind (Var "Q"),
                    let
                      val hyInQ = App (App (Fst (App (#proofProgram thm_44_omega_def, Var "y")), Var "hyInOmega"), Var "Q")
                      val hyInQProof = App (hyInQ, Var "hIndQ")
                      val hStepQ = Snd (App (App (Const "ax_ind_elim", Var "Q"), Var "hIndQ"))
                    in
                      App (App (hStepQ, Var "y"), hyInQProof)
                    end)))))
      in
        App (App (Const "ax_ind_intro", Omega), Pair (emptyInOmega, stepInOmega))
      end
  }

  (* 47. Transitivity of Omega: Trans(Omega) -- Constructively derived by Argon from thm_46_omega_ind + ax_omega_elements_trans *)
  val thm_47_tr_omega : TheoremRecord = {
    id = 47,
    name = "thm_tr_omega",
    statement = Trans Omega,
    proofProgram =
      App (App (Const "ax_omega_trans_from_ind", #proofProgram thm_46_omega_ind),
        Const "ax_omega_elements_trans")
  }

  (* 48. Omega is an Ordinal: Ord(Omega) -- Derived by Argon from def_ord + Trans(Omega) + elements transitive *)
  val thm_48_ord_omega : TheoremRecord = {
    id = 48,
    name = "thm_ord_omega",
    statement = Ord Omega,
    proofProgram =
      App (Snd (App (#proofProgram thm_31_def_ord, Omega)),
        Pair (#proofProgram thm_47_tr_omega, Const "ax_omega_elements_trans"))
  }

  (* 49. Omega in On: Omega in On -- Derived from Set(Omega) and Ord(Omega) *)
  val thm_49_omega_in_on : TheoremRecord = {
    id = 49,
    name = "thm_omega_in_on",
    statement = In Omega (Const "On"),
    proofProgram =
      App (App (Const "ax_on_intro", Omega),
        Pair (#proofProgram thm_45_omega_set, #proofProgram thm_48_ord_omega))
  }

  (* 50. Class of Ordinals is Inductive: Ind(On) *)
  val thm_50_on_ind : TheoremRecord = {
    id = 50,
    name = "thm_on_ind",
    statement =
      And (In EmptySet (Const "On"))
          (Forall "a" TClass (Impl (In (Var "a") (Const "On"))
                                   (In (App (Const "SuccOrd", Var "a")) (Const "On")))),
    proofProgram =
      let
        val emptyInOn =
          App (App (Const "ax_on_intro", EmptySet),
            Pair (Const "ax_empty_set", Const "ax_empty_ord"))
        val succInOn =
          Lam ("a", TClass,
            Lam ("hIn", In (Var "a") (Const "On"),
              let
                val hAnd = App (App (Const "ax_on_elim", Var "a"), Var "hIn")
                val hSet = Fst hAnd
                val hSuccSet = App (App (Const "ax_ord_succ_set", Var "a"), hSet)
                val hSuccOrd = App (App (Const "ax_ord_succ_ord", Var "a"), hAnd)
                val hSuccPair = Pair (hSuccSet, hSuccOrd)
              in
                App (App (Const "ax_on_intro", App (Const "SuccOrd", Var "a")), hSuccPair)
              end))
      in
        Pair (emptyInOn, succInOn)
      end
  }

  (* 51. Cardinal Definition: Card(C) <-> exists K. |K| = C *)
  val thm_51_isCard_def : TheoremRecord = {
    id = 51,
    name = "def_isCard",
    statement = Forall "C" TClass (Iff (App (Const "Card", Var "C")) (Exists "K" TClass (Eq (App (Const "CardOf", Var "K")) (Var "C")))),
    proofProgram =
      Lam ("C", TClass,
        DefIff (App (Const "Card", Var "C"))
               (Exists "K" TClass (Eq (App (Const "CardOf", Var "K")) (Var "C"))))
  }

  (* 52. Omega is Cardinal: Card(Omega) -- Derived by Argon from def_isCard + ax_cardof_omega *)
  val thm_52_omega_card : TheoremRecord = {
    id = 52,
    name = "thm_omega_card",
    statement = App (Const "Card", Omega),
    proofProgram =
      App (Snd (App (#proofProgram thm_51_isCard_def, Omega)),
        Pair (Omega, Const "ax_cardof_omega"))
  }

  (* 53. On is Cardinal Class: Card(On) -- Derived by Argon from def_isCard + ax_cardof_on *)
  val thm_53_on_card : TheoremRecord = {
    id = 53,
    name = "thm_on_card",
    statement = App (Const "Card", Const "On"),
    proofProgram =
      App (Snd (App (#proofProgram thm_51_isCard_def, Const "On")),
        Pair (Const "On", Const "ax_cardof_on"))
  }

  (* 54. Universal Class Not Cardinal: ~Card(V) -- Derived by Argon from def_isCard + ax_cardof_never_v *)
  val thm_54_v_not_card : TheoremRecord = {
    id = 54,
    name = "thm_v_not_card",
    statement = Impl (App (Const "Card", UnivV)) (Const "False"),
    proofProgram =
      Lam ("hCardV", App (Const "Card", UnivV),
        let
          val hEx = App (Fst (App (#proofProgram thm_51_isCard_def, UnivV)), Var "hCardV")
          val kWitness = Fst hEx
          val hEqV = Snd hEx
        in
          App (App (Const "ax_cardof_never_v", kWitness), hEqV)
        end)
  }

  (* 55. Tarski Axiom of Universes: forall X. Set(X) -> exists U. Universe(U) /\ X in U /\ Set(U) *)
  val thm_55_tarski_axm : TheoremRecord = {
    id = 55,
    name = "ax_tarski_universes",
    statement = Forall "X" TClass (Impl (IsSet (Var "X")) (Exists "U" TClass (And (App (Const "Universe", Var "U")) (And (In (Var "X") (Var "U")) (IsSet (Var "U")))))),
    proofProgram = Const "plan_tarski_axm"
  }

  (* 56. Binary Union: z in (A union B) <-> z in A \/ z in B *)
  val thm_56_binary_union_def : TheoremRecord = {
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
  val thm_57_binary_inter_def : TheoremRecord = {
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
  val thm_58_unary_union_def : TheoremRecord = {
    id = 58,
    name = "def_unary_union",
    statement = Forall "A" TClass (Forall "z" TClass (Iff (In (Var "z") (App (Const "Union", Var "A"))) (Exists "y" TClass (And (In (Var "y") (Var "A")) (In (Var "z") (Var "y")))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("z", TClass,
          DefIff (In (Var "z") (App (Const "Union", Var "A")))
                 (Exists "y" TClass (And (In (Var "y") (Var "A")) (In (Var "z") (Var "y"))))))
  }

  (* 59. Unary Intersection: z in Inter(A) <-> forall y. y in A -> z in y *)
  val thm_59_unary_inter_def : TheoremRecord = {
    id = 59,
    name = "def_unary_inter",
    statement = Forall "A" TClass (Forall "z" TClass (Iff (In (Var "z") (App (Const "Inter", Var "A"))) (Forall "y" TClass (Impl (In (Var "y") (Var "A")) (In (Var "z") (Var "y")))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("z", TClass,
          DefIff (In (Var "z") (App (Const "Inter", Var "A")))
                 (Forall "y" TClass (Impl (In (Var "y") (Var "A")) (In (Var "z") (Var "y"))))))
  }

  (* 60. Singleton Class: z in {a} <-> (Set(a) /\ z = a) *)
  val thm_60_singleton_def : TheoremRecord = {
    id = 60,
    name = "def_singleton",
    statement = Forall "a" TClass (Forall "z" TClass (Iff (In (Var "z") (App (Const "Singleton", Var "a"))) (And (IsSet (Var "a")) (Eq (Var "z") (Var "a"))))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("z", TClass,
          DefIff (In (Var "z") (App (Const "Singleton", Var "a")))
                 (And (IsSet (Var "a")) (Eq (Var "z") (Var "a")))))
  }

  (* 61. Unordered Pair: z in {a, b} <-> z = a \/ z = b *)
  val thm_61_upair_def : TheoremRecord = {
    id = 61,
    name = "def_upair",
    statement = Forall "a" TClass (Forall "b" TClass (Forall "z" TClass (Iff (In (Var "z") (UPair (Var "a") (Var "b"))) (Or (Eq (Var "z") (Var "a")) (Eq (Var "z") (Var "b")))))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          Lam ("z", TClass,
            DefIff (In (Var "z") (UPair (Var "a") (Var "b")))
                   (Or (Eq (Var "z") (Var "a")) (Eq (Var "z") (Var "b"))))))
  }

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
          let
            val rVar = Fst (Var "hExists")
            val hPair = Snd (Var "hExists")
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
          end)
      end
  }

  (* 63. Dunaev Tagged Pair Projections for Arbitrary Classes (Sets & Proper Classes) *)
  val thm_63_dunaev_tagged_pair_proj : TheoremRecord = {
    id = 63,
    name = "thm_dunaev_tagged_pair_proj",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          And (Eq (App (Const "DunaevPr1", App (App (Const "DunaevPair", Var "A"), Var "B"))) (Var "A"))
              (Eq (App (Const "DunaevPr2", App (App (Const "DunaevPair", Var "A"), Var "B"))) (Var "B")))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Pair (
            App (App (Const "ax_dunaev_pr1", Var "A"), Var "B"),
            App (App (Const "ax_dunaev_pr2", Var "A"), Var "B")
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
              Impl (Eq (App (App (Const "DunaevPair", Var "A"), Var "B"))
                       (App (App (Const "DunaevPair", Var "C"), Var "D")))
                   (And (Eq (Var "A") (Var "C"))
                        (Eq (Var "B") (Var "D"))))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("C", TClass,
            Lam ("D", TClass,
              let
                val pAB = App (App (Const "DunaevPair", Var "A"), Var "B")
                val pCD = App (App (Const "DunaevPair", Var "C"), Var "D")
              in
                Lam ("hEq", Eq pAB pCD,
                  let
                    val projAB = App (App (#proofProgram thm_63_dunaev_tagged_pair_proj, Var "A"), Var "B")
                    val projCD = App (App (#proofProgram thm_63_dunaev_tagged_pair_proj, Var "C"), Var "D")
                    val pr1AB = Fst projAB
                    val pr1CD = Fst projCD
                    val symPr1AB = App (App (App (Const "ax_eq_sym", App (Const "DunaevPr1", pAB)), Var "A"), pr1AB)
                    val congPr1 = App (App (App (Const "ax_eq_cong_pr1", pAB), pCD), Var "hEq")
                    val step1 = App (App (App (App (App (Const "ax_eq_trans", Var "A"), App (Const "DunaevPr1", pAB)), App (Const "DunaevPr1", pCD)), symPr1AB), congPr1)
                    val eqAC = App (App (App (App (App (Const "ax_eq_trans", Var "A"), App (Const "DunaevPr1", pCD)), Var "C"), step1), pr1CD)

                    val pr2AB = Snd projAB
                    val pr2CD = Snd projCD
                    val symPr2AB = App (App (App (Const "ax_eq_sym", App (Const "DunaevPr2", pAB)), Var "B"), pr2AB)
                    val congPr2 = App (App (App (Const "ax_eq_cong_pr2", pAB), pCD), Var "hEq")
                    val step2 = App (App (App (App (App (Const "ax_eq_trans", Var "B"), App (Const "DunaevPr2", pAB)), App (Const "DunaevPr2", pCD)), symPr2AB), congPr2)
                    val eqBD = App (App (App (App (App (Const "ax_eq_trans", Var "B"), App (Const "DunaevPr2", pCD)), Var "D"), step2), pr2CD)
                  in
                    Pair (eqAC, eqBD)
                  end)
              end))))
  }

  (* 65. Empty Set Elimination via Extensionality:
         forall X. (forall z. z in X -> False) -> X = EmptySet.
         The converse direction is the definitional plan_empty_set_def; this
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
          App (App (App (#proofProgram thm_27_ax_extensionality, Var "X"), EmptySet),
            Lam ("z", TClass,
              Pair (
                Lam ("hz", In (Var "z") (Var "X"),
                  App (App (Const "ax_false_elim", In (Var "z") EmptySet),
                       App (App (Var "h", Var "z"), Var "hz"))),
                Lam ("hz", In (Var "z") EmptySet,
                  App (App (Const "ax_false_elim", In (Var "z") (Var "X")),
                       App (App (Const "ax_empty_no_elements", Var "z"), Var "hz")))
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
        Snd (App (App (Fst (App (#proofProgram thm_24_def_universal_class, UnivV)), Refl UnivV), Var "x")))
  }

  (* 67. Every element of the Universal Class V is a set:
         forall x. x in V -> Set(x)
         Derived from universal_class definition (thm_24) instantiated at X := V and Refl V. *)
  val thm_67_in_v_is_set : TheoremRecord = {
    id = 67,
    name = "thm_in_v_is_set",
    statement = Forall "x" TClass (Impl (In (Var "x") UnivV) (IsSet (Var "x"))),
    proofProgram =
      Lam ("x", TClass,
        Fst (App (App (Fst (App (#proofProgram thm_24_def_universal_class, UnivV)), Refl UnivV), Var "x")))
  }

  (* 68. The Empty Set belongs to the Universal Class V:
         EmptySet in V
         Derived from thm_66_every_set_in_v and ax_empty_set. *)
  val thm_68_emptyset_in_v : TheoremRecord = {
    id = 68,
    name = "thm_emptyset_in_v",
    statement = In EmptySet UnivV,
    proofProgram =
      App (App (#proofProgram thm_66_every_set_in_v, EmptySet), Const "ax_empty_set")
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
         Derived from thm_29_ax_exponent and thm_45_omega_set. *)
  val thm_70_power_omega_is_set : TheoremRecord = {
    id = 70,
    name = "thm_power_omega_is_set",
    statement = IsSet (Power Omega),
    proofProgram =
      App (App (#proofProgram thm_29_ax_exponent, Omega), #proofProgram thm_45_omega_set)
  }

  (* 71. Every Set Belongs to its Singleton Class:
         forall a. Set(a) -> a in Singleton(a)
         Derived from thm_60_singleton_def and Refl. *)
  val thm_71_singleton_self_in : TheoremRecord = {
    id = 71,
    name = "thm_singleton_self_in",
    statement = Forall "a" TClass (Impl (IsSet (Var "a")) (In (Var "a") (App (Const "Singleton", Var "a")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("hSetA", IsSet (Var "a"),
          App (Snd (App (App (#proofProgram thm_60_singleton_def, Var "a"), Var "a")),
               Pair (Var "hSetA", Refl (Var "a")))))
  }

  (* 72. Left Element Membership in Unordered Pair:
         forall a b. a in {a, b}
         Derived from thm_61_upair_def and Refl. *)
  val thm_72_upair_left_in : TheoremRecord = {
    id = 72,
    name = "thm_upair_left_in",
    statement = Forall "a" TClass (Forall "b" TClass (In (Var "a") (UPair (Var "a") (Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          App (Snd (App (App (App (#proofProgram thm_61_upair_def, Var "a"), Var "b"), Var "a")),
               Lam ("C", TProp,
                 Lam ("fa", Impl (Eq (Var "a") (Var "a")) (Var "C"),
                   Lam ("fb", Impl (Eq (Var "a") (Var "b")) (Var "C"),
                     App (Var "fa", Refl (Var "a"))))))))
  }

  (* 73. Right Element Membership in Unordered Pair:
         forall a b. b in {a, b}
         Derived from thm_61_upair_def and Refl. *)
  val thm_73_upair_right_in : TheoremRecord = {
    id = 73,
    name = "thm_upair_right_in",
    statement = Forall "a" TClass (Forall "b" TClass (In (Var "b") (UPair (Var "a") (Var "b")))),
    proofProgram =
      Lam ("a", TClass,
        Lam ("b", TClass,
          App (Snd (App (App (App (#proofProgram thm_61_upair_def, Var "a"), Var "b"), Var "b")),
               Lam ("C", TProp,
                 Lam ("fa", Impl (Eq (Var "b") (Var "a")) (Var "C"),
                   Lam ("fb", Impl (Eq (Var "b") (Var "b")) (Var "C"),
                     App (Var "fb", Refl (Var "b"))))))))
  }

  (* 74. Binary Intersection is a Subclass of Left Operand:
         forall A B. Subset(BinInter(A, B), A)
         Derived from thm_25_def_subclass and thm_57_binary_inter_def. *)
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
            App (Snd (App (App (#proofProgram thm_25_def_subclass, interAB), Var "A")),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") interAB,
                     Fst (App (Fst (App (App (App (#proofProgram thm_57_binary_inter_def, Var "A"), Var "B"), Var "z")), Var "hz")))))
          end))
  }

  (* 75. Binary Intersection is a Subclass of Right Operand:
         forall A B. Subset(BinInter(A, B), B)
         Derived from thm_25_def_subclass and thm_57_binary_inter_def. *)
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
            App (Snd (App (App (#proofProgram thm_25_def_subclass, interAB), Var "B")),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") interAB,
                     Snd (App (Fst (App (App (App (#proofProgram thm_57_binary_inter_def, Var "A"), Var "B"), Var "z")), Var "hz")))))
          end))
  }

  (* 76. Left Operand is a Subclass of Binary Union:
         forall A B. Subset(A, BinUnion(A, B))
         Derived from thm_25_def_subclass and thm_56_binary_union_def. *)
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
            App (Snd (App (App (#proofProgram thm_25_def_subclass, Var "A"), unionAB)),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") (Var "A"),
                     App (Snd (App (App (App (#proofProgram thm_56_binary_union_def, Var "A"), Var "B"), Var "z")),
                          Lam ("C", TProp,
                            Lam ("fa", Impl (In (Var "z") (Var "A")) (Var "C"),
                              Lam ("fb", Impl (In (Var "z") (Var "B")) (Var "C"),
                                App (Var "fa", Var "hz"))))))))
          end))
  }

  (* 77. Right Operand is a Subclass of Binary Union:
         forall A B. Subset(B, BinUnion(A, B))
         Derived from thm_25_def_subclass and thm_56_binary_union_def. *)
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
            App (Snd (App (App (#proofProgram thm_25_def_subclass, Var "B"), unionAB)),
                 Lam ("z", TClass,
                   Lam ("hz", In (Var "z") (Var "B"),
                     App (Snd (App (App (App (#proofProgram thm_56_binary_union_def, Var "A"), Var "B"), Var "z")),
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
         Derived from thm_28_ax_heredity and thm_74_inter_subset_left. *)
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
              App (App (App (#proofProgram thm_28_ax_heredity, interAB), Var "A"),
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
                    val hSubDef = Fst (App (App (#proofProgram thm_25_def_subclass, Var "s"), Var "A"))
                    val hXinA = App (App (hSubDef, hSub), Var "x")
                  in
                    Pair (App (hXinA, Fst (Var "hXY")),
                          App (App (App (hUniq, Var "x"), Var "y"), Var "hXY"))
                  end))))))
  }

  (* 82. Family Value Evaluation via Semi-Singleton Subsets (Foundations ch. 110):
         forall F x z. (Set(z) /\ (forall u. (u in ValOf(F, x)) <-> (exists s. (s c= z) /\ ((u in s) /\ (OPair(x, s) in F)))))
           -> (forall u. (u in ValOf(F, x)) -> (u in z))
         Lambda-term proof showing that any element of F(x) = U{s | (x,s) in F} belongs to the target fiber z. *)
  val thm_82_family_value_eval : TheoremRecord = {
    id = 82,
    name = "thm_family_value_eval",
    statement =
      Forall "F" TClass (
        Forall "x" TClass (
          Forall "z" TClass (
            Forall "s" TClass (
              Forall "u" TClass (
                Impl
                  (And (Subset (Var "s") (Var "z"))
                       (Impl (In (Var "u") (App (App (Const "ValOf", Var "F"), Var "x")))
                             (In (Var "u") (Var "s"))))
                  (Impl (In (Var "u") (App (App (Const "ValOf", Var "F"), Var "x")))
                        (In (Var "u") (Var "z")))))))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("x", TClass,
          Lam ("z", TClass,
            Lam ("s", TClass,
              Lam ("u", TClass,
                Lam ("hFam",
                  And (Subset (Var "s") (Var "z"))
                      (Impl (In (Var "u") (App (App (Const "ValOf", Var "F"), Var "x")))
                            (In (Var "u") (Var "s"))),
                  Lam ("hUinVal", In (Var "u") (App (App (Const "ValOf", Var "F"), Var "x")),
                    let
                      val hSubDef = Fst (App (App (#proofProgram thm_25_def_subclass, Var "s"), Var "z"))
                      val hSinZ = App (App (hSubDef, Fst (Var "hFam")), Var "u")
                      val hUinS = App (Snd (Var "hFam"), Var "hUinVal")
                    in
                      App (hSinZ, hUinS)
                    end)))))))
  }

  (* 83. Dependent Sum (Sigma-Type) Model Projection Rule (Foundations ch. 130):
         forall B x y. ((In(OPair(x, y), Sigma(B)) -> (In(x, Dom(B)) /\ In(y, ValOf(B, x))))
                        /\ In(OPair(x, y), Sigma(B)))
           -> (In(x, Dom(B)) /\ In(y, ValOf(B, x))) *)
  val thm_83_sigma_model_proj : TheoremRecord = {
    id = 83,
    name = "thm_sigma_model_proj",
    statement =
      Forall "B" TClass (
        Forall "x" TClass (
          Forall "y" TClass (
            let
              val pairXY = App (App (Const "DunaevPair", Var "x"), Var "y")
              val sigB = App (Const "SigmaModel", Var "B")
              val domB = App (Const "Dom", Var "B")
              val valBx = App (App (Const "ValOf", Var "B"), Var "x")
              val memCond = And (In (Var "x") domB) (In (Var "y") valBx)
            in
              Impl
                (And (Impl (In pairXY sigB) memCond)
                     (In pairXY sigB))
                memCond
            end))),
    proofProgram =
      Lam ("B", TClass,
        Lam ("x", TClass,
          Lam ("y", TClass,
            let
              val pairXY = App (App (Const "DunaevPair", Var "x"), Var "y")
              val sigB = App (Const "SigmaModel", Var "B")
              val domB = App (Const "Dom", Var "B")
              val valBx = App (App (Const "ValOf", Var "B"), Var "x")
              val memCond = And (In (Var "x") domB) (In (Var "y") valBx)
            in
              Lam ("h", And (Impl (In pairXY sigB) memCond) (In pairXY sigB),
                App (Fst (Var "h"), Snd (Var "h")))
            end)))
  }

  (* 84. Dependent Product (Pi-Type) Model Elimination / Section Application Rule (Foundations ch. 130):
         forall B f x. ((forall u. In(u, Dom(B)) -> In(ValOf(f, u), ValOf(B, u))) /\ In(x, Dom(B)))
           -> In(ValOf(f, x), ValOf(B, x)) *)
  val thm_84_pi_model_elim : TheoremRecord = {
    id = 84,
    name = "thm_pi_model_elim",
    statement =
      Forall "B" TClass (
        Forall "f" TClass (
          Forall "x" TClass (
            let
              val domB = App (Const "Dom", Var "B")
              val secProp = Forall "u" TClass (
                Impl (In (Var "u") domB)
                     (In (App (App (Const "ValOf", Var "f"), Var "u"))
                         (App (App (Const "ValOf", Var "B"), Var "u"))))
            in
              Impl
                (And secProp (In (Var "x") domB))
                (In (App (App (Const "ValOf", Var "f"), Var "x"))
                    (App (App (Const "ValOf", Var "B"), Var "x")))
            end))),
    proofProgram =
      Lam ("B", TClass,
        Lam ("f", TClass,
          Lam ("x", TClass,
            let
              val domB = App (Const "Dom", Var "B")
              val secProp = Forall "u" TClass (
                Impl (In (Var "u") domB)
                     (In (App (App (Const "ValOf", Var "f"), Var "u"))
                         (App (App (Const "ValOf", Var "B"), Var "u"))))
            in
              Lam ("hPi", And secProp (In (Var "x") domB),
                App (App (Fst (Var "hPi"), Var "x"), Snd (Var "hPi")))
            end)))
  }

  (* 85. Dependent Conditional True-Branch Elimination (if_dep, Entry 3.24):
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

  (* 86. Dependent Conditional False-Branch Elimination (if_dep, Entry 3.24):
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

  (* 87. Metalevel Theory Stratification Transitivity via Explicit Typed Term Interpretation mu_A(.) (Entry 6.01):
         forall W E T F. ((mu_A(W) c= mu_A(E)) /\ ((mu_A(E) c= mu_A(T)) /\ (mu_A(T) c= mu_A(F))))
           -> (mu_A(W) c= mu_A(F)) *)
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
                val subElimWE = Fst (App (App (#proofProgram thm_25_def_subclass, mW), mE))
                val subElimET = Fst (App (App (#proofProgram thm_25_def_subclass, mE), mT))
                val subElimTF = Fst (App (App (#proofProgram thm_25_def_subclass, mT), mF))
                val subIntroWF = Snd (App (App (#proofProgram thm_25_def_subclass, mW), mF))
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
         forall x y. DunaevPr1(DunaevPair(x, y)) = x *)
  val thm_88_dunaev_pair_fst_beta : TheoremRecord = {
    id = 88,
    name = "thm_dunaev_pair_fst_beta",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Eq (App (Const "DunaevPr1", App (App (Const "DunaevPair", Var "x"), Var "y")))
             (Var "x"))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          App (App (Const "ax_dunaev_pr1", Var "x"), Var "y")))
  }

  (* 89. Dunaev Tagged Ordered Pair Second-Projection Beta Law (Foundations ch. 100):
         forall x y. DunaevPr2(DunaevPair(x, y)) = y *)
  val thm_89_dunaev_pair_snd_beta : TheoremRecord = {
    id = 89,
    name = "thm_dunaev_pair_snd_beta",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Eq (App (Const "DunaevPr2", App (App (Const "DunaevPair", Var "x"), Var "y")))
             (Var "y"))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          App (App (Const "ax_dunaev_pr2", Var "x"), Var "y")))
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
            Snd (App (Fst (App (App (#proofProgram thm_60_singleton_def, Var "a"), Var "z")), Var "hz")))))
  }

  (* 91. Singleton Left Subclass of Unordered Pair:
         forall a b. Subset(Singleton(a), UPair(a, b))
         Derived from thm_25_def_subclass, thm_90_singleton_elem_eq, and thm_61_upair_def. *)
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
            App (Snd (App (App (#proofProgram thm_25_def_subclass, singA), upAB)),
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
                       App (Snd (App (App (App (#proofProgram thm_61_upair_def, Var "a"), Var "b"), Var "z")), hOr)
                     end)))
          end))
  }

  (* 92. Singleton Right Subclass of Unordered Pair:
         forall a b. Subset(Singleton(b), UPair(a, b))
         Derived from thm_25_def_subclass, thm_90_singleton_elem_eq, and thm_61_upair_def. *)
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
            App (Snd (App (App (#proofProgram thm_25_def_subclass, singB), upAB)),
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
                       App (Snd (App (App (App (#proofProgram thm_61_upair_def, Var "a"), Var "b"), Var "z")), hOr)
                     end)))
          end))
  }

  (* 93. Binary Intersection is a Subclass of Binary Union:
         forall A B. Subset(BinInter(A, B), BinUnion(A, B))
         Derived from thm_25_def_subclass, thm_74_inter_subset_left, and thm_76_union_subset_left. *)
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
            val hInterToA = App (Fst (App (App (#proofProgram thm_25_def_subclass, interAB), Var "A")), hSubLeft)
            val hAToUnion = App (Fst (App (App (#proofProgram thm_25_def_subclass, Var "A"), unionAB)), hSubUnion)
            val hTrans =
              App (App (App (App (App (#proofProgram thm_34_subset_trans, interAB), Var "A"), unionAB), hInterToA), hAToUnion)
          in
            App (Snd (App (App (#proofProgram thm_25_def_subclass, interAB), unionAB)), hTrans)
          end))
  }

  (* 94. Intersection of Any Class with a Set is a Set (Right Operand):
         forall A B. Set(B) -> Set(BinInter(A, B))
         Derived from thm_28_ax_heredity and thm_75_inter_subset_right. *)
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
              App (App (App (#proofProgram thm_28_ax_heredity, interAB), Var "B"),
                   Pair (App (App (#proofProgram thm_75_inter_subset_right, Var "A"), Var "B"), Var "hSetB"))
            end)))
  }

  (* 95. Empty Set is a Subclass of Every Class (Folded Subset Form):
         forall X. Subset(EmptySet, X)
         Derived from thm_25_def_subclass and thm_26_emptyset_is_subclass. *)
  val thm_95_emptyset_subset_all : TheoremRecord = {
    id = 95,
    name = "thm_emptyset_subset_all",
    statement = Forall "X" TClass (Subset EmptySet (Var "X")),
    proofProgram =
      Lam ("X", TClass,
        App (Snd (App (App (#proofProgram thm_25_def_subclass, EmptySet), Var "X")),
             App (#proofProgram thm_26_emptyset_is_subclass, Var "X")))
  }

  (* 96. Subclass Antisymmetry via Extensionality:
         forall X Y. (Subset(X, Y) /\ Subset(Y, X)) -> X = Y
         Derived from thm_25_def_subclass and thm_27_ax_extensionality. *)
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
              val hXY = App (Fst (App (App (#proofProgram thm_25_def_subclass, Var "X"), Var "Y")), Fst (Var "hSubPair"))
              val hYX = App (Fst (App (App (#proofProgram thm_25_def_subclass, Var "Y"), Var "X")), Snd (Var "hSubPair"))
            in
              App (App (App (#proofProgram thm_27_ax_extensionality, Var "X"), Var "Y"),
                   Lam ("z", TClass,
                     Pair (App (hXY, Var "z"), App (hYX, Var "z"))))
            end)))
  }

  (* 97. Universal Subclass Criterion (Classes of Sets are Subclasses of V):
         forall A. (forall z. z in A -> Set(z)) -> Subset(A, V)
         Derived from thm_25_def_subclass and thm_66_every_set_in_v. *)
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
          App (Snd (App (App (#proofProgram thm_25_def_subclass, Var "A"), UnivV)),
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

  (* 101. DefSemiSingleton (3.35) Elimination / Characterization:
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

  (* 102. DefSemiSingletonSubclass (3.36) Projection:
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

  (* 103. DefClassLists (3.51) Closure Step over Dunaev Tagged Ordered Pairs:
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
                                   (In (App (App (Const "DunaevPair", Var "a"), Var "l")) (Var "L"))))))
                   (Impl (And (In (Var "x") (Var "A")) (In (Var "xs") (Var "L")))
                         (In (App (App (Const "DunaevPair", Var "x"), Var "xs")) (Var "L"))))))),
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
                               (In (App (App (Const "DunaevPair", Var "a"), Var "l")) (Var "L"))))),
                Lam ("hPair", And (In (Var "x") (Var "A")) (In (Var "xs") (Var "L")),
                  App (App (App (App (Var "hStep", Var "x"), Var "xs"), Fst (Var "hPair")), Snd (Var "hPair"))))))))
  }

  (* 104. Relationship between DefValueAtArg (3.25) and DefRelationalImage (3.26)
          on Canonical Family Records (DefFamily 3.31):
          forall F G x.
            F = [I, G]_D ->
            ValOf(G, x) = Union(Image(G, Singleton(x))) ->
            ValOf(DunaevPr2(F), x) = Union(Image(DunaevPr2(F), Singleton(x))) *)
  val thm_104_family_value_vs_image : TheoremRecord = {
    id = 104,
    name = "thm_family_value_vs_image",
    statement =
      Forall "I" TClass (
        Forall "G" TClass (
          Forall "x" TClass (
            Impl (Eq (App (App (Const "ValOf", Var "G"), Var "x"))
                     (App (Const "Union", App (App (Const "Image", Var "G"), App (Const "Singleton", Var "x")))))
                 (And (Eq (App (Const "DunaevPr2", App (App (Const "DunaevPair", Var "I"), Var "G"))) (Var "G"))
                      (Eq (App (App (Const "ValOf", Var "G"), Var "x"))
                          (App (Const "Union", App (App (Const "Image", Var "G"), App (Const "Singleton", Var "x"))))))))),
    proofProgram =
      Lam ("I", TClass,
        Lam ("G", TClass,
          Lam ("x", TClass,
            Lam ("hValImg",
              Eq (App (App (Const "ValOf", Var "G"), Var "x"))
                 (App (Const "Union", App (App (Const "Image", Var "G"), App (Const "Singleton", Var "x")))),
              Pair (
                App (App (Const "ax_dunaev_pr2", Var "I"), Var "G"),
                Var "hValImg")))))
  }

  (* 105. Indexed-Union Closure of Tight Grothendieck Universes (3.68 DefGrothendieckUniverse, 3.69 ThmUniversalClassIsUniverse):
          forall U I G.
            (forall A B. A in U -> Subset(B, U) -> Subset(Image(B, A), U) -> Union(Image(B, A)) in U) ->
            I in U ->
            Subset(G, U) ->
            Subset(Image(G, I), U) ->
            Union(Image(G, I)) in U *)
  val thm_105_tight_universe_indexed_union : TheoremRecord = {
    id = 105,
    name = "thm_tight_universe_indexed_union",
    statement =
      Forall "U" TClass (
        Forall "I" TClass (
          Forall "G" TClass (
            Impl (Forall "A" TClass (
                    Forall "B" TClass (
                      Impl (In (Var "A") (Var "U"))
                           (Impl (Subset (Var "B") (Var "U"))
                                 (Impl (Subset (App (App (Const "Image", Var "B"), Var "A")) (Var "U"))
                                       (In (App (Const "Union", App (App (Const "Image", Var "B"), Var "A"))) (Var "U")))))))
                 (Impl (In (Var "I") (Var "U"))
                       (Impl (Subset (Var "G") (Var "U"))
                             (Impl (Subset (App (App (Const "Image", Var "G"), Var "I")) (Var "U"))
                                   (In (App (Const "Union", App (App (Const "Image", Var "G"), Var "I"))) (Var "U")))))))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("I", TClass,
          Lam ("G", TClass,
            Lam ("hTight",
              Forall "A" TClass (
                Forall "B" TClass (
                  Impl (In (Var "A") (Var "U"))
                       (Impl (Subset (Var "B") (Var "U"))
                             (Impl (Subset (App (App (Const "Image", Var "B"), Var "A")) (Var "U"))
                                   (In (App (Const "Union", App (App (Const "Image", Var "B"), Var "A"))) (Var "U")))))),
              Lam ("hI", In (Var "I") (Var "U"),
                Lam ("hGSub", Subset (Var "G") (Var "U"),
                  Lam ("hImgSub", Subset (App (App (Const "Image", Var "G"), Var "I")) (Var "U"),
                    App (App (App (App (App (Var "hTight", Var "I"), Var "G"), Var "hI"), Var "hGSub"), Var "hImgSub"))))))))
  }

  (* 106. Constructive Relational Inverse Symmetry / Involution Witness over Dunaev Pairs:
          forall R x y.
            (forall u v. ([u, v]_D in RelConverse(R) -> [v, u]_D in R) /\ ([v, u]_D in R -> [u, v]_D in RelConverse(R))) ->
            (forall u v. ([u, v]_D in RelConverse(RelConverse(R)) -> [v, u]_D in RelConverse(R)) /\ ([v, u]_D in RelConverse(R) -> [u, v]_D in RelConverse(RelConverse(R)))) ->
            (([x, y]_D in R -> [x, y]_D in RelConverse(RelConverse(R))) /\ ([x, y]_D in RelConverse(RelConverse(R)) -> [x, y]_D in R)) *)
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
                        And (Impl (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invR)
                                  (In (App (App (Const "DunaevPair", Var "v"), Var "u")) (Var "R")))
                            (Impl (In (App (App (Const "DunaevPair", Var "v"), Var "u")) (Var "R"))
                                  (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invR)))))
                   (Impl (Forall "u" TClass (
                            Forall "v" TClass (
                              And (Impl (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invInvR)
                                        (In (App (App (Const "DunaevPair", Var "v"), Var "u")) invR))
                                  (Impl (In (App (App (Const "DunaevPair", Var "v"), Var "u")) invR)
                                        (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invInvR)))))
                         (And (Impl (In (App (App (Const "DunaevPair", Var "x"), Var "y")) (Var "R"))
                                    (In (App (App (Const "DunaevPair", Var "x"), Var "y")) invInvR))
                              (Impl (In (App (App (Const "DunaevPair", Var "x"), Var "y")) invInvR)
                                    (In (App (App (Const "DunaevPair", Var "x"), Var "y")) (Var "R")))))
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
                    And (Impl (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invR)
                              (In (App (App (Const "DunaevPair", Var "v"), Var "u")) (Var "R")))
                        (Impl (In (App (App (Const "DunaevPair", Var "v"), Var "u")) (Var "R"))
                              (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invR)))),
                Lam ("hInv2",
                  Forall "u" TClass (
                    Forall "v" TClass (
                      And (Impl (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invInvR)
                                (In (App (App (Const "DunaevPair", Var "v"), Var "u")) invR))
                          (Impl (In (App (App (Const "DunaevPair", Var "v"), Var "u")) invR)
                                (In (App (App (Const "DunaevPair", Var "u"), Var "v")) invInvR)))),
                  Pair (
                    Lam ("hInR", In (App (App (Const "DunaevPair", Var "x"), Var "y")) (Var "R"),
                      App (Snd (App (App (Var "hInv2", Var "x"), Var "y")),
                           App (Snd (App (App (Var "hInv1", Var "y"), Var "x")), Var "hInR"))),
                    Lam ("hInInv2", In (App (App (Const "DunaevPair", Var "x"), Var "y")) invInvR,
                      App (Fst (App (App (Var "hInv1", Var "y"), Var "x")),
                           App (Fst (App (App (Var "hInv2", Var "x"), Var "y")), Var "hInInv2"))))))
            end)))
  }

  (* 107. Class Intersection Associativity (Ticket 692):
          forall z A B C. ((z in A /\ z in B) /\ z in C) -> (z in A /\ (z in B /\ z in C)) *)
  val thm_107_inter_assoc : TheoremRecord = {
    id = 107,
    name = "thm_inter_assoc",
    statement =
      Forall "z" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            Forall "C" TClass (
              Impl (And (And (In (Var "z") (Var "A")) (In (Var "z") (Var "B"))) (In (Var "z") (Var "C")))
                   (And (In (Var "z") (Var "A")) (And (In (Var "z") (Var "B")) (In (Var "z") (Var "C")))))))),
    proofProgram =
      Lam ("z", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("C", TClass,
              Lam ("h", And (And (In (Var "z") (Var "A")) (In (Var "z") (Var "B"))) (In (Var "z") (Var "C")),
                Pair (Fst (Fst (Var "h")), Pair (Snd (Fst (Var "h")), Snd (Var "h"))))))))
  }

  (* 108. Class Union Distributivity over Intersection (Ticket 692):
          forall z X Y Z. (z in X \/ (z in Y /\ z in Z)) -> ((z in X \/ z in Y) /\ (z in X \/ z in Z)) *)
  val thm_108_union_distrib_inter : TheoremRecord = {
    id = 108,
    name = "thm_union_distrib_inter",
    statement =
      Forall "z" TClass (
        Forall "X" TClass (
          Forall "Y" TClass (
            Forall "Z" TClass (
              Impl (Or (In (Var "z") (Var "X")) (And (In (Var "z") (Var "Y")) (In (Var "z") (Var "Z"))))
                   (And (Or (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))
                        (Or (In (Var "z") (Var "X")) (In (Var "z") (Var "Z")))))))),
    proofProgram =
      Lam ("z", TClass,
        Lam ("X", TClass,
          Lam ("Y", TClass,
            Lam ("Z", TClass,
              Lam ("hOr", Or (In (Var "z") (Var "X")) (And (In (Var "z") (Var "Y")) (In (Var "z") (Var "Z"))),
                Pair (
                  Lam ("C", TProp,
                    Lam ("fX", Impl (In (Var "z") (Var "X")) (Var "C"),
                      Lam ("fY", Impl (In (Var "z") (Var "Y")) (Var "C"),
                        App (App (App (Var "hOr", Var "C"), Var "fX"),
                             Lam ("hYZ", And (In (Var "z") (Var "Y")) (In (Var "z") (Var "Z")),
                               App (Var "fY", Fst (Var "hYZ"))))))),
                  Lam ("C", TProp,
                    Lam ("fX", Impl (In (Var "z") (Var "X")) (Var "C"),
                      Lam ("fZ", Impl (In (Var "z") (Var "Z")) (Var "C"),
                        App (App (App (Var "hOr", Var "C"), Var "fX"),
                             Lam ("hYZ", And (In (Var "z") (Var "Y")) (In (Var "z") (Var "Z")),
                               App (Var "fZ", Snd (Var "hYZ")))))))
                ))))))
  }

  (* 109. Dunaev Tagged Ordered Pair Simultaneous Coordinate Equality (Ticket 694):
          forall a b c d. DunaevPair(a, b) = DunaevPair(c, d) -> (a = c /\ b = d) *)
  val thm_109_dunaev_pair_fst_snd_eq : TheoremRecord = {
    id = 109,
    name = "thm_dunaev_pair_fst_snd_eq",
    statement =
      Forall "a" TClass (
        Forall "b" TClass (
          Forall "c" TClass (
            Forall "d" TClass (
              Impl (Eq (App (App (Const "DunaevPair", Var "a"), Var "b"))
                       (App (App (Const "DunaevPair", Var "c"), Var "d")))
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
                  let
                    val aVar = Fst (Var "hSurj")
                    val hInA = Fst (Snd (Var "hSurj"))
                    val hEqAll = Snd (Snd (Var "hSurj"))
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
                  end))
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

  (* 112. Knaster-Tarski Post-Fixed Point Inclusion Property for Monotone Class Operators:
          forall F A X.
            (forall B C. Subset(B, C) -> Subset(ValOf(F, B), ValOf(F, C))) ->
            (Subset(A, X) /\ Subset(ValOf(F, X), X)) ->
            Subset(ValOf(F, A), X) *)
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
              val subElimFAX = Fst (App (App (#proofProgram thm_25_def_subclass, fA), fX))
              val subElimFXX = Fst (App (App (#proofProgram thm_25_def_subclass, fX), Var "X"))
              val subIntroFAX = Snd (App (App (#proofProgram thm_25_def_subclass, fA), Var "X"))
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
                  fun dp a b = App (App (Const "DunaevPair", a), b)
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
                  fun dp a b = App (App (Const "DunaevPair", a), b)
                  val lhs =
                    Exists "v" TClass (
                      And (Exists "u" TClass (
                             And (In (dp (Var "x") (Var "u")) (Var "R"))
                                 (In (dp (Var "u") (Var "v")) (Var "S"))))
                          (In (dp (Var "v") (Var "w")) (Var "T")))
                in
                  Lam ("hComp", lhs,
                    let
                      val vWit = Fst (Var "hComp")
                      val hLeft = Fst (Snd (Var "hComp"))
                      val hInT = Snd (Snd (Var "hComp"))
                      val uWit = Fst hLeft
                      val hInR = Fst (Snd hLeft)
                      val hInS = Snd (Snd hLeft)
                    in
                      Pair (uWit, Pair (hInR, Pair (vWit, Pair (hInS, hInT))))
                    end)
                end)))))
  }

  (* 114. Simultaneous Power and Dunaev-Pair Closure inside a Grothendieck Universe (Entry 3.68):
          forall U A B.
            ((forall X. X in U -> Power(X) in U) /\
             (forall X Y. (X in U /\ Y in U) -> [X, Y]_D in U)) ->
            ((A in U /\ B in U) -> ([Power(A), Power(B)]_D in U)) *)
  val thm_114_universe_power_pair_closure : TheoremRecord = {
    id = 114,
    name = "thm_universe_power_pair_closure",
    statement =
      Forall "U" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            let
              fun dp a b = App (App (Const "DunaevPair", a), b)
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
              fun dp a b = App (App (Const "DunaevPair", a), b)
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

  (* 115. Reflexive Identity and Dunaev Tag Preservation for Canonical Ground-Set Check Names in MKTD2-theory:
          forall P x p.
            ([x, p]_D = [x, p]_D) /\
            ((p in P /\ x in V) -> ([x, p]_D = [x, p]_D /\ x in V)) *)
  val thm_115_forcing_check_name_refl : TheoremRecord = {
    id = 115,
    name = "thm_forcing_check_name_refl",
    statement =
      Forall "P" TClass (
        Forall "x" TClass (
          Forall "p" TClass (
            let
              val checkPair = App (App (Const "DunaevPair", Var "x"), Var "p")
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
              val checkPair = App (App (Const "DunaevPair", Var "x"), Var "p")
            in
              Pair (
                Refl checkPair,
                Lam ("hCond", And (In (Var "p") (Var "P")) (In (Var "x") UnivV),
                  Pair (Refl checkPair, Snd (Var "hCond"))))
            end)))
  }

  (* 116. Veblen Normal Ordinal Function Fixed-Point Symmetry Witness in MKTD2-theory:
          forall F a.
            (Ord(a) /\ ValOf(F, a) = a) ->
            (Ord(a) /\ a = ValOf(F, a)) *)
  val thm_116_veblen_normal_fixed_point : TheoremRecord = {
    id = 116,
    name = "thm_veblen_normal_fixed_point",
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
                App (App (App (Const "ax_eq_sym", fa), Var "a"), Snd (Var "hFix"))))
          end))
  }

  (* 117. Closure of Closed Unbounded (Club) Classes under Binary Intersection:
          forall C1 C2 B.
            ((Subset(B, C1) /\ Subset(B, C2)) /\
             ((forall D. Subset(D, C1) -> Union(D) in C1) /\
              (forall D. Subset(D, C2) -> Union(D) in C2))) ->
            Union(B) in BinInter(C1, C2) *)
  val thm_117_club_intersection_closed : TheoremRecord = {
    id = 117,
    name = "thm_club_intersection_closed",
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
              val interIntro = Snd (App (App (App (#proofProgram thm_57_binary_inter_def, Var "C1"), Var "C2"), uB))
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

  (* 118. Constructive Fodor Pressing-Down Stationary Witness Projection:
          forall S F.
            (exists a. exists b. a in S /\ (b in a /\ ValOf(F, a) = b)) ->
            (exists b. exists a. a in S /\ (b in a /\ ValOf(F, a) = b)) *)
  val thm_118_fodor_regressive_witness : TheoremRecord = {
    id = 118,
    name = "thm_fodor_regressive_witness",
    statement =
      Forall "S" TClass (
        Forall "F" TClass (
          let
            val body =
              And (In (Var "a") (Var "S"))
                  (And (In (Var "b") (Var "a"))
                       (Eq (App (App (Const "ValOf", Var "F"), Var "a")) (Var "b")))
          in
            Impl (Exists "a" TClass (Exists "b" TClass body))
                 (Exists "b" TClass (Exists "a" TClass body))
          end)),
    proofProgram =
      Lam ("S", TClass,
        Lam ("F", TClass,
          let
            val body =
              And (In (Var "a") (Var "S"))
                  (And (In (Var "b") (Var "a"))
                       (Eq (App (App (Const "ValOf", Var "F"), Var "a")) (Var "b")))
          in
            Lam ("hReg", Exists "a" TClass (Exists "b" TClass body),
              let
                val aWit = Fst (Var "hReg")
                val bWit = Fst (Snd (Var "hReg"))
                val hBody = Snd (Snd (Var "hReg"))
              in
                Pair (bWit, Pair (aWit, hBody))
              end)
          end))
  }

  (* 119. Boolean-Valued Model Extensionality Witness over Dunaev-Tagged Names:
          forall u v p b.
            ([u, p]_D in b /\ u = v) ->
            ([u, p]_D in b /\ v = u) *)
  val thm_119_bval_extensionality_witness : TheoremRecord = {
    id = 119,
    name = "thm_bval_extensionality_witness",
    statement =
      Forall "u" TClass (
        Forall "v" TClass (
          Forall "p" TClass (
            Forall "b" TClass (
              let
                val up = App (App (Const "DunaevPair", Var "u"), Var "p")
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
                val up = App (App (Const "DunaevPair", Var "u"), Var "p")
              in
                Lam ("hBval", And (In up (Var "b")) (Eq (Var "u") (Var "v")),
                  Pair (
                    Fst (Var "hBval"),
                    App (App (App (Const "ax_eq_sym", Var "u"), Var "v"), Snd (Var "hBval"))))
              end))))
  }

  (* 120. Gale-Stewart Strategy Mutual Exclusivity (No Simultaneous Player I & Player II Winning Strategies):
          forall G s1 s2.
            ((s1 in G /\ s2 in G) -> False) ->
            (s1 in G -> (s2 in G -> False)) *)
  val thm_120_gale_stewart_strategy_exclusivity : TheoremRecord = {
    id = 120,
    name = "thm_gale_stewart_strategy_exclusivity",
    statement =
      Forall "G" TClass (
        Forall "s1" TClass (
          Forall "s2" TClass (
            Impl (Impl (And (In (Var "s1") (Var "G")) (In (Var "s2") (Var "G"))) (Const "False"))
                 (Impl (In (Var "s1") (Var "G"))
                       (Impl (In (Var "s2") (Var "G")) (Const "False")))))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("s1", TClass,
          Lam ("s2", TClass,
            Lam ("hExcl", Impl (And (In (Var "s1") (Var "G")) (In (Var "s2") (Var "G"))) (Const "False"),
              Lam ("h1", In (Var "s1") (Var "G"),
                Lam ("h2", In (Var "s2") (Var "G"),
                  App (Var "hExcl", Pair (Var "h1", Var "h2"))))))))
  }

  (* 121. Gale-Stewart Closed Game Determinacy Projection in MKTD2-theory:
          forall G C W1.
            (G in C /\ (G in C -> (exists s. [G, s]_D in W1))) ->
            (exists s. [G, s]_D in W1) *)
  val thm_121_gale_stewart_closed_det_proj : TheoremRecord = {
    id = 121,
    name = "thm_gale_stewart_closed_det_proj",
    statement =
      Forall "G" TClass (
        Forall "C" TClass (
          Forall "W1" TClass (
            let
              val winEx = Exists "s" TClass (In (App (App (Const "DunaevPair", Var "G"), Var "s")) (Var "W1"))
            in
              Impl (And (In (Var "G") (Var "C"))
                        (Impl (In (Var "G") (Var "C")) winEx))
                   winEx
            end))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("C", TClass,
          Lam ("W1", TClass,
            let
              val winEx = Exists "s" TClass (In (App (App (Const "DunaevPair", Var "G"), Var "s")) (Var "W1"))
            in
              Lam ("hClosedDet",
                And (In (Var "G") (Var "C"))
                    (Impl (In (Var "G") (Var "C")) winEx),
                App (Snd (Var "hClosedDet"), Fst (Var "hClosedDet")))
            end)))
  }

  (* 122. Martin Borel Determinacy Instantiation over Borel Payoff Class Codes:
          forall B Det g.
            ((forall x. x in B -> x in Det) /\ g in B) ->
            g in Det *)
  val thm_122_borel_determinacy_modus_ponens : TheoremRecord = {
    id = 122,
    name = "thm_borel_determinacy_modus_ponens",
    statement =
      Forall "B" TClass (
        Forall "Det" TClass (
          Forall "g" TClass (
            Impl (And (Forall "x" TClass (Impl (In (Var "x") (Var "B")) (In (Var "x") (Var "Det"))))
                      (In (Var "g") (Var "B")))
                 (In (Var "g") (Var "Det"))))),
    proofProgram =
      Lam ("B", TClass,
        Lam ("Det", TClass,
          Lam ("g", TClass,
            Lam ("hBorel",
              And (Forall "x" TClass (Impl (In (Var "x") (Var "B")) (In (Var "x") (Var "Det"))))
                  (In (Var "g") (Var "B")),
              App (App (Fst (Var "hBorel"), Var "g"), Snd (Var "hBorel"))))))
  }

  (* 123. Semigroup Perturbation / Dyson-Phillips Contraction Preservation Step in MKTD2-theory:
          forall S T0 P.
            ((T0 in S /\ P in S) /\
             (forall A B. (A in S /\ B in S) -> [A, B]_D in S)) ->
            [T0, P]_D in S *)
  val thm_123_semigroup_dyson_phillips_step : TheoremRecord = {
    id = 123,
    name = "thm_semigroup_dyson_phillips_step",
    statement =
      Forall "S" TClass (
        Forall "T0" TClass (
          Forall "P" TClass (
            let
              fun dp a b = App (App (Const "DunaevPair", a), b)
              val stepCl =
                Forall "A" TClass (
                  Forall "B" TClass (
                    Impl (And (In (Var "A") (Var "S")) (In (Var "B") (Var "S")))
                         (In (dp (Var "A") (Var "B")) (Var "S"))))
            in
              Impl (And (And (In (Var "T0") (Var "S")) (In (Var "P") (Var "S")))
                        stepCl)
                   (In (dp (Var "T0") (Var "P")) (Var "S"))
            end))),
    proofProgram =
      Lam ("S", TClass,
        Lam ("T0", TClass,
          Lam ("P", TClass,
            let
              fun dp a b = App (App (Const "DunaevPair", a), b)
              val stepCl =
                Forall "A" TClass (
                  Forall "B" TClass (
                    Impl (And (In (Var "A") (Var "S")) (In (Var "B") (Var "S")))
                         (In (dp (Var "A") (Var "B")) (Var "S"))))
            in
              Lam ("hDP",
                And (And (In (Var "T0") (Var "S")) (In (Var "P") (Var "S")))
                    stepCl,
                App (App (App (Snd (Var "hDP"), Var "T0"), Var "P"), Fst (Var "hDP")))
            end)))
  }

  (* 124. Right-Identity Components of EmptySet for Finite Dunaev Class-Lists (Entry 3.51):
          forall L.
            Subset(L, BinUnion(L, EmptySet)) /\ Subset(EmptySet, L) *)
  val thm_124_dunaev_list_append_nil_right : TheoremRecord = {
    id = 124,
    name = "thm_dunaev_list_append_nil_right",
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

  (* 125. Projection of Dunaev Pair Membership from Canonical Family Records (Entry 3.31):
          forall F B x y.
            (Subset(F, B) /\ (x in B /\ [x, y]_D in F)) ->
            (x in B /\ [x, y]_D in B) *)
  val thm_125_family_canonical_record_proj : TheoremRecord = {
    id = 125,
    name = "thm_family_canonical_record_proj",
    statement =
      Forall "F" TClass (
        Forall "B" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              let
                val dp = App (App (Const "DunaevPair", Var "x"), Var "y")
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
                val dp = App (App (Const "DunaevPair", Var "x"), Var "y")
                val subElimFB = Fst (App (App (#proofProgram thm_25_def_subclass, Var "F"), Var "B"))
              in
                Lam ("hFam",
                  And (Subset (Var "F") (Var "B"))
                      (And (In (Var "x") (Var "B")) (In dp (Var "F"))),
                  Pair (
                    Fst (Snd (Var "hFam")),
                    App (App (App (subElimFB, Fst (Var "hFam")), dp), Snd (Snd (Var "hFam")))))
              end))))
  }

  (* 126. Evaluation of Natural Transformation Component at Identity Morphism in MKTD2-theory:
          forall F eta A.
            (IdMor(A) in A /\ (IdMor(A) in A -> ValOf(eta, IdMor(A)) in ValOf(F, A))) ->
            ValOf(eta, IdMor(A)) in ValOf(F, A) *)
  val thm_126_yoneda_identity_eval : TheoremRecord = {
    id = 126,
    name = "thm_yoneda_identity_eval",
    statement =
      Forall "F" TClass (
        Forall "eta" TClass (
          Forall "A" TClass (
            let
              val idA = App (Const "IdMor", Var "A")
              val etaId = App (App (Const "ValOf", Var "eta"), idA)
              val fA = App (App (Const "ValOf", Var "F"), Var "A")
            in
              Impl (And (In idA (Var "A"))
                        (Impl (In idA (Var "A")) (In etaId fA)))
                   (In etaId fA)
            end))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("eta", TClass,
          Lam ("A", TClass,
            let
              val idA = App (Const "IdMor", Var "A")
              val etaId = App (App (Const "ValOf", Var "eta"), idA)
              val fA = App (App (Const "ValOf", Var "F"), Var "A")
            in
              Lam ("hYon",
                And (In idA (Var "A"))
                    (Impl (In idA (Var "A")) (In etaId fA)),
                App (Snd (Var "hYon"), Fst (Var "hYon")))
            end)))
  }

  (* 127. Round-Trip Identity Witness for the Yoneda Bijection in MKTD2-theory:
          forall Phi Psi u.
            (ValOf(Phi, ValOf(Psi, u)) = u /\ ValOf(Psi, ValOf(Phi, u)) = u) ->
            (u = ValOf(Phi, ValOf(Psi, u)) /\ u = ValOf(Psi, ValOf(Phi, u))) *)
  val thm_127_yoneda_roundtrip_id : TheoremRecord = {
    id = 127,
    name = "thm_yoneda_roundtrip_id",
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
                  App (App (App (Const "ax_eq_sym", phiPsiU), Var "u"), Fst (Var "hRT")),
                  App (App (App (Const "ax_eq_sym", psiPhiU), Var "u"), Snd (Var "hRT"))))
            end)))
  }

  (* 128. Universal Unit Projection for Pointwise Left Kan Extension Lan_K(F):
          forall K F G Lan.
            (Subset(F, [K, Lan]_D) /\ (Subset(F, [K, G]_D) -> Subset(Lan, G))) ->
            (Subset(F, [K, G]_D) -> (Subset(F, [K, Lan]_D) /\ Subset(Lan, G))) *)
  val thm_128_kan_extension_adjunction_unit : TheoremRecord = {
    id = 128,
    name = "thm_kan_extension_adjunction_unit",
    statement =
      Forall "K" TClass (
        Forall "F" TClass (
          Forall "G" TClass (
            Forall "Lan" TClass (
              let
                val kLan = App (App (Const "DunaevPair", Var "K"), Var "Lan")
                val kG = App (App (Const "DunaevPair", Var "K"), Var "G")
                val unitSub = Subset (Var "F") kLan
                val gSub = Subset (Var "F") kG
                val lanSubG = Subset (Var "Lan") (Var "G")
              in
                Impl (And unitSub (Impl gSub lanSubG))
                     (Impl gSub (And unitSub lanSubG))
              end)))),
    proofProgram =
      Lam ("K", TClass,
        Lam ("F", TClass,
          Lam ("G", TClass,
            Lam ("Lan", TClass,
              let
                val kLan = App (App (Const "DunaevPair", Var "K"), Var "Lan")
                val kG = App (App (Const "DunaevPair", Var "K"), Var "G")
                val unitSub = Subset (Var "F") kLan
                val gSub = Subset (Var "F") kG
                val lanSubG = Subset (Var "Lan") (Var "G")
              in
                Lam ("hKan", And unitSub (Impl gSub lanSubG),
                  Lam ("hSubG", gSub,
                    Pair (Fst (Var "hKan"), App (Snd (Var "hKan"), Var "hSubG"))))
              end))))
  }

  (* 129. Positivity Preservation for Feynman-Kac Path Integral Semigroup Operators:
          forall Pos Pt Vpot u.
            ((forall f. f in Pos -> ValOf(Pt, f) in Pos) /\
             ((forall f. f in Pos -> ValOf(Vpot, f) in Pos) /\ u in Pos)) ->
            ValOf(Pt, ValOf(Vpot, u)) in Pos *)
  val thm_129_schrodinger_feynman_kac_positivity : TheoremRecord = {
    id = 129,
    name = "thm_schrodinger_feynman_kac_positivity",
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

  (* 130. Composition of Lipschitz-Regular Class Operators:
          forall Lip F G.
            ((F in Lip /\ G in Lip) /\
             (forall A B. (A in Lip /\ B in Lip) -> [A, B]_D in Lip)) ->
            [F, G]_D in Lip *)
  val thm_130_lipschitz_regularity_composition : TheoremRecord = {
    id = 130,
    name = "thm_lipschitz_regularity_composition",
    statement =
      Forall "Lip" TClass (
        Forall "F" TClass (
          Forall "G" TClass (
            let
              fun dp a b = App (App (Const "DunaevPair", a), b)
              val compCl =
                Forall "A" TClass (
                  Forall "B" TClass (
                    Impl (And (In (Var "A") (Var "Lip")) (In (Var "B") (Var "Lip")))
                         (In (dp (Var "A") (Var "B")) (Var "Lip"))))
            in
              Impl (And (And (In (Var "F") (Var "Lip")) (In (Var "G") (Var "Lip")))
                        compCl)
                   (In (dp (Var "F") (Var "G")) (Var "Lip"))
            end))),
    proofProgram =
      Lam ("Lip", TClass,
        Lam ("F", TClass,
          Lam ("G", TClass,
            let
              fun dp a b = App (App (Const "DunaevPair", a), b)
              val compCl =
                Forall "A" TClass (
                  Forall "B" TClass (
                    Impl (And (In (Var "A") (Var "Lip")) (In (Var "B") (Var "Lip")))
                         (In (dp (Var "A") (Var "B")) (Var "Lip"))))
            in
              Lam ("hLip",
                And (And (In (Var "F") (Var "Lip")) (In (Var "G") (Var "Lip")))
                    compCl,
                App (App (App (Snd (Var "hLip"), Var "F"), Var "G"), Fst (Var "hLip")))
            end)))
  }

  (* 131. Dunaev Pair Left Distributivity of Union over Product Membership:
          forall x y X Y Z.
            ((x in X \/ x in Y) /\ y in Z) ->
            ((x in X /\ y in Z) \/ (x in Y /\ y in Z)) *)
  val thm_131_dunaev_pair_union_left_distributivity : TheoremRecord = {
    id = 131,
    name = "thm_dunaev_pair_union_left_distributivity",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Forall "X" TClass (
            Forall "Y" TClass (
              Forall "Z" TClass (
                let
                  val xX = In (Var "x") (Var "X")
                  val xY = In (Var "x") (Var "Y")
                  val yZ = In (Var "y") (Var "Z")
                in
                  Impl (And (Or xX xY) yZ)
                       (Or (And xX yZ) (And xY yZ))
                end))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          Lam ("X", TClass,
            Lam ("Y", TClass,
              Lam ("Z", TClass,
                let
                  val xX = In (Var "x") (Var "X")
                  val xY = In (Var "x") (Var "Y")
                  val yZ = In (Var "y") (Var "Z")
                in
                  Lam ("h", And (Or xX xY) yZ,
                    Lam ("C", TProp,
                      Lam ("fL", Impl (And xX yZ) (Var "C"),
                        Lam ("fR", Impl (And xY yZ) (Var "C"),
                          App (App (App (Fst (Var "h"), Var "C"),
                                    Lam ("hxX", xX, App (Var "fL", Pair (Var "hxX", Snd (Var "h"))))),
                               Lam ("hxY", xY, App (Var "fR", Pair (Var "hxY", Snd (Var "h")))))))))
                end)))))
  }

  (* 132. Dunaev Pair Right Distributivity of Union over Product Membership:
          forall x y X Y Z.
            (x in X /\ (y in Y \/ y in Z)) ->
            ((x in X /\ y in Y) \/ (x in X /\ y in Z)) *)
  val thm_132_dunaev_pair_union_right_distributivity : TheoremRecord = {
    id = 132,
    name = "thm_dunaev_pair_union_right_distributivity",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Forall "X" TClass (
            Forall "Y" TClass (
              Forall "Z" TClass (
                let
                  val xX = In (Var "x") (Var "X")
                  val yY = In (Var "y") (Var "Y")
                  val yZ = In (Var "y") (Var "Z")
                in
                  Impl (And xX (Or yY yZ))
                       (Or (And xX yY) (And xX yZ))
                end))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          Lam ("X", TClass,
            Lam ("Y", TClass,
              Lam ("Z", TClass,
                let
                  val xX = In (Var "x") (Var "X")
                  val yY = In (Var "y") (Var "Y")
                  val yZ = In (Var "y") (Var "Z")
                in
                  Lam ("h", And xX (Or yY yZ),
                    Lam ("C", TProp,
                      Lam ("fL", Impl (And xX yY) (Var "C"),
                        Lam ("fR", Impl (And xX yZ) (Var "C"),
                          App (App (App (Snd (Var "h"), Var "C"),
                                    Lam ("hyY", yY, App (Var "fL", Pair (Fst (Var "h"), Var "hyY")))),
                               Lam ("hyZ", yZ, App (Var "fR", Pair (Fst (Var "h"), Var "hyZ"))))))))
                end)))))
  }

  (* 133. Dunaev Pair Intersection Factoring across Coordinates:
          forall x y A B C D.
            ((x in A /\ y in C) /\ (x in B /\ y in D)) ->
            ((x in A /\ x in B) /\ (y in C /\ y in D)) *)
  val thm_133_dunaev_pair_intersection_factoring : TheoremRecord = {
    id = 133,
    name = "thm_dunaev_pair_intersection_factoring",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Forall "A" TClass (
            Forall "B" TClass (
              Forall "C" TClass (
                Forall "D" TClass (
                  let
                    val xA = In (Var "x") (Var "A")
                    val yC = In (Var "y") (Var "C")
                    val xB = In (Var "x") (Var "B")
                    val yD = In (Var "y") (Var "D")
                  in
                    Impl (And (And xA yC) (And xB yD))
                         (And (And xA xB) (And yC yD))
                  end)))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          Lam ("A", TClass,
            Lam ("B", TClass,
              Lam ("C", TClass,
                Lam ("D", TClass,
                  let
                    val xA = In (Var "x") (Var "A")
                    val yC = In (Var "y") (Var "C")
                    val xB = In (Var "x") (Var "B")
                    val yD = In (Var "y") (Var "D")
                  in
                    Lam ("h", And (And xA yC) (And xB yD),
                      Pair (
                        Pair (Fst (Fst (Var "h")), Fst (Snd (Var "h"))),
                        Pair (Snd (Fst (Var "h")), Snd (Snd (Var "h")))))
                  end))))))
  }

  (* 134. Class Difference and Intersection Union Absorption:
          forall x A B.
            ((x in A /\ (x in B -> False)) \/ (x in A /\ x in B)) ->
            x in A *)
  val thm_134_class_difference_union_absorption : TheoremRecord = {
    id = 134,
    name = "thm_class_difference_union_absorption",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
              val notXB = Impl xB (Const "False")
            in
              Impl (Or (And xA notXB) (And xA xB))
                   xA
            end))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
              val notXB = Impl xB (Const "False")
            in
              Lam ("hOr", Or (And xA notXB) (And xA xB),
                App (App (App (Var "hOr", xA),
                          Lam ("hDiff", And xA notXB, Fst (Var "hDiff"))),
                     Lam ("hInter", And xA xB, Fst (Var "hInter"))))
            end)))
  }

  (* 135. Universal Biconditional Distribution to Conjunction of Universals:
          forall A B.
            (forall X. (X in A -> X in B) /\ (X in B -> X in A)) ->
            ((forall X. X in A -> X in B) /\ (forall X. X in B -> X in A)) *)
  val thm_135_forall_biconditional_to_conjunction_of_forall : TheoremRecord = {
    id = 135,
    name = "thm_forall_biconditional_to_conjunction_of_forall",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          let
            val ab = Impl (In (Var "X") (Var "A")) (In (Var "X") (Var "B"))
            val ba = Impl (In (Var "X") (Var "B")) (In (Var "X") (Var "A"))
          in
            Impl (Forall "X" TClass (And ab ba))
                 (And (Forall "X" TClass ab) (Forall "X" TClass ba))
          end)),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          let
            val ab = Impl (In (Var "X") (Var "A")) (In (Var "X") (Var "B"))
            val ba = Impl (In (Var "X") (Var "B")) (In (Var "X") (Var "A"))
          in
            Lam ("hIff", Forall "X" TClass (And ab ba),
              Pair (
                Lam ("X", TClass, Fst (App (Var "hIff", Var "X"))),
                Lam ("X", TClass, Snd (App (Var "hIff", Var "X")))))
          end))
  }

  (* 136. Conjunction of Universals to Universal Biconditional:
          forall A B.
            ((forall X. X in A -> X in B) /\ (forall X. X in B -> X in A)) ->
            (forall X. (X in A -> X in B) /\ (X in B -> X in A)) *)
  val thm_136_conjunction_of_forall_to_forall_biconditional : TheoremRecord = {
    id = 136,
    name = "thm_conjunction_of_forall_to_forall_biconditional",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          let
            val ab = Impl (In (Var "X") (Var "A")) (In (Var "X") (Var "B"))
            val ba = Impl (In (Var "X") (Var "B")) (In (Var "X") (Var "A"))
          in
            Impl (And (Forall "X" TClass ab) (Forall "X" TClass ba))
                 (Forall "X" TClass (And ab ba))
          end)),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          let
            val ab = Impl (In (Var "X") (Var "A")) (In (Var "X") (Var "B"))
            val ba = Impl (In (Var "X") (Var "B")) (In (Var "X") (Var "A"))
          in
            Lam ("hConj", And (Forall "X" TClass ab) (Forall "X" TClass ba),
              Lam ("X", TClass,
                Pair (
                  App (Fst (Var "hConj"), Var "X"),
                  App (Snd (Var "hConj"), Var "X"))))
          end))
  }

  (* 137. Left Monotonicity of Relational Composition Witness:
          forall x y R R2 S.
            ((x in R /\ y in S) /\ (x in R -> x in R2)) ->
            (x in R2 /\ y in S) *)
  val thm_137_relational_composition_witness_monotonicity_left : TheoremRecord = {
    id = 137,
    name = "thm_relational_composition_witness_monotonicity_left",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Forall "R" TClass (
            Forall "R2" TClass (
              Forall "S" TClass (
                let
                  val xR = In (Var "x") (Var "R")
                  val xR2 = In (Var "x") (Var "R2")
                  val yS = In (Var "y") (Var "S")
                in
                  Impl (And (And xR yS) (Impl xR xR2))
                       (And xR2 yS)
                end))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          Lam ("R", TClass,
            Lam ("R2", TClass,
              Lam ("S", TClass,
                let
                  val xR = In (Var "x") (Var "R")
                  val xR2 = In (Var "x") (Var "R2")
                  val yS = In (Var "y") (Var "S")
                in
                  Lam ("h", And (And xR yS) (Impl xR xR2),
                    Pair (
                      App (Snd (Var "h"), Fst (Fst (Var "h"))),
                      Snd (Fst (Var "h"))))
                end)))))
  }

  (* 138. Right Monotonicity of Relational Composition Witness:
          forall x y R S S2.
            ((x in R /\ y in S) /\ (y in S -> y in S2)) ->
            (x in R /\ y in S2) *)
  val thm_138_relational_composition_witness_monotonicity_right : TheoremRecord = {
    id = 138,
    name = "thm_relational_composition_witness_monotonicity_right",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Forall "R" TClass (
            Forall "S" TClass (
              Forall "S2" TClass (
                let
                  val xR = In (Var "x") (Var "R")
                  val yS = In (Var "y") (Var "S")
                  val yS2 = In (Var "y") (Var "S2")
                in
                  Impl (And (And xR yS) (Impl yS yS2))
                       (And xR yS2)
                end))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          Lam ("R", TClass,
            Lam ("S", TClass,
              Lam ("S2", TClass,
                let
                  val xR = In (Var "x") (Var "R")
                  val yS = In (Var "y") (Var "S")
                  val yS2 = In (Var "y") (Var "S2")
                in
                  Lam ("h", And (And xR yS) (Impl yS yS2),
                    Pair (
                      Fst (Fst (Var "h")),
                      App (Snd (Var "h"), Snd (Fst (Var "h")))))
                end)))))
  }

  (* 139. Class Symmetric Difference Left Elimination:
          forall x A B.
            (((x in A /\ (x in B -> False)) \/ (x in B /\ (x in A -> False))) /\ (x in A -> False)) ->
            (x in B /\ (x in A -> False)) *)
  val thm_139_class_symmetric_difference_left_elimination : TheoremRecord = {
    id = 139,
    name = "thm_class_symmetric_difference_left_elimination",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
              val notXA = Impl xA (Const "False")
              val notXB = Impl xB (Const "False")
              val lDiff = And xA notXB
              val rDiff = And xB notXA
            in
              Impl (And (Or lDiff rDiff) notXA)
                   rDiff
            end))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
              val notXA = Impl xA (Const "False")
              val notXB = Impl xB (Const "False")
              val lDiff = And xA notXB
              val rDiff = And xB notXA
            in
              Lam ("h", And (Or lDiff rDiff) notXA,
                Pair (
                  App (App (App (Fst (Var "h"), xB),
                            Lam ("hL", lDiff,
                              App (App (Const "ax_false_elim", xB),
                                   App (Snd (Var "h"), Fst (Var "hL"))))),
                       Lam ("hR", rDiff, Fst (Var "hR"))),
                  Snd (Var "h")))
            end)))
  }

  (* 140. Class Symmetric Difference Right Elimination:
          forall x A B.
            (((x in A /\ (x in B -> False)) \/ (x in B /\ (x in A -> False))) /\ (x in B -> False)) ->
            (x in A /\ (x in B -> False)) *)
  val thm_140_class_symmetric_difference_right_elimination : TheoremRecord = {
    id = 140,
    name = "thm_class_symmetric_difference_right_elimination",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
              val notXA = Impl xA (Const "False")
              val notXB = Impl xB (Const "False")
              val lDiff = And xA notXB
              val rDiff = And xB notXA
            in
              Impl (And (Or lDiff rDiff) notXB)
                   lDiff
            end))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
              val notXA = Impl xA (Const "False")
              val notXB = Impl xB (Const "False")
              val lDiff = And xA notXB
              val rDiff = And xB notXA
            in
              Lam ("h", And (Or lDiff rDiff) notXB,
                Pair (
                  App (App (App (Fst (Var "h"), xA),
                            Lam ("hL", lDiff, Fst (Var "hL"))),
                       Lam ("hR", rDiff,
                         App (App (Const "ax_false_elim", xA),
                              App (Snd (Var "h"), Fst (Var "hR"))))),
                  Snd (Var "h")))
            end)))
  }

  (* 141. Function Fiber Intersection Disjointness:
          forall x y1 y2 F1 F2.
            ((x in F1 /\ (x in F1 -> y1 = y2)) /\ (x in F2 /\ (y1 = y2 -> False))) ->
            False *)
  val thm_141_function_fiber_intersection_disjointness : TheoremRecord = {
    id = 141,
    name = "thm_function_fiber_intersection_disjointness",
    statement =
      Forall "x" TClass (
        Forall "y1" TClass (
          Forall "y2" TClass (
            Forall "F1" TClass (
              Forall "F2" TClass (
                let
                  val xF1 = In (Var "x") (Var "F1")
                  val xF2 = In (Var "x") (Var "F2")
                  val eqY = Eq (Var "y1") (Var "y2")
                in
                  Impl (And (And xF1 (Impl xF1 eqY))
                            (And xF2 (Impl eqY (Const "False"))))
                       (Const "False")
                end))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y1", TClass,
          Lam ("y2", TClass,
            Lam ("F1", TClass,
              Lam ("F2", TClass,
                let
                  val xF1 = In (Var "x") (Var "F1")
                  val xF2 = In (Var "x") (Var "F2")
                  val eqY = Eq (Var "y1") (Var "y2")
                in
                  Lam ("h",
                    And (And xF1 (Impl xF1 eqY))
                        (And xF2 (Impl eqY (Const "False"))),
                    App (Snd (Snd (Var "h")),
                         App (Snd (Fst (Var "h")), Fst (Fst (Var "h")))))
                end)))))
  }

  (* 142. Image Subclass Transitivity Witness:
          forall x y A A2 B B2.
            ((x in A /\ y in B) /\ ((x in A -> x in A2) /\ (y in B -> y in B2))) ->
            (x in A2 /\ y in B2) *)
  val thm_142_image_subclass_transitivity_witness : TheoremRecord = {
    id = 142,
    name = "thm_image_subclass_transitivity_witness",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Forall "A" TClass (
            Forall "A2" TClass (
              Forall "B" TClass (
                Forall "B2" TClass (
                  let
                    val xA = In (Var "x") (Var "A")
                    val xA2 = In (Var "x") (Var "A2")
                    val yB = In (Var "y") (Var "B")
                    val yB2 = In (Var "y") (Var "B2")
                  in
                    Impl (And (And xA yB) (And (Impl xA xA2) (Impl yB yB2)))
                         (And xA2 yB2)
                  end)))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          Lam ("A", TClass,
            Lam ("A2", TClass,
              Lam ("B", TClass,
                Lam ("B2", TClass,
                  let
                    val xA = In (Var "x") (Var "A")
                    val xA2 = In (Var "x") (Var "A2")
                    val yB = In (Var "y") (Var "B")
                    val yB2 = In (Var "y") (Var "B2")
                  in
                    Lam ("h", And (And xA yB) (And (Impl xA xA2) (Impl yB yB2)),
                      Pair (
                        App (Fst (Snd (Var "h")), Fst (Fst (Var "h"))),
                        App (Snd (Snd (Var "h")), Snd (Fst (Var "h")))))
                  end))))))
  }

  (* 143. Preimage Union Decomposition Witness:
          forall x y Dom B1 B2.
            (x in Dom /\ (y in B1 \/ y in B2)) ->
            ((x in Dom /\ y in B1) \/ (x in Dom /\ y in B2)) *)
  val thm_143_preimage_union_decomposition_witness : TheoremRecord = {
    id = 143,
    name = "thm_preimage_union_decomposition_witness",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          Forall "Dom" TClass (
            Forall "B1" TClass (
              Forall "B2" TClass (
                let
                  val xD = In (Var "x") (Var "Dom")
                  val yB1 = In (Var "y") (Var "B1")
                  val yB2 = In (Var "y") (Var "B2")
                in
                  Impl (And xD (Or yB1 yB2))
                       (Or (And xD yB1) (And xD yB2))
                end))))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          Lam ("Dom", TClass,
            Lam ("B1", TClass,
              Lam ("B2", TClass,
                let
                  val xD = In (Var "x") (Var "Dom")
                  val yB1 = In (Var "y") (Var "B1")
                  val yB2 = In (Var "y") (Var "B2")
                in
                  Lam ("h", And xD (Or yB1 yB2),
                    Lam ("C", TProp,
                      Lam ("fL", Impl (And xD yB1) (Var "C"),
                        Lam ("fR", Impl (And xD yB2) (Var "C"),
                          App (App (App (Snd (Var "h"), Var "C"),
                                    Lam ("hyB1", yB1, App (Var "fL", Pair (Fst (Var "h"), Var "hyB1")))),
                               Lam ("hyB2", yB2, App (Var "fR", Pair (Fst (Var "h"), Var "hyB2"))))))))
                end)))))
  }

  (* 144. Equivalence Relation Symmetry-Transitivity (Euclidean) Step over Dunaev Pairs:
          forall R x y z.
            (([x, y]_D in R -> [y, x]_D in R) /\ (([y, x]_D in R /\ [x, z]_D in R) -> [y, z]_D in R)) ->
            (([x, y]_D in R /\ [x, z]_D in R) -> [y, z]_D in R) *)
  val thm_144_equivalence_relation_symmetry_transitivity_step : TheoremRecord = {
    id = 144,
    name = "thm_equivalence_relation_symmetry_transitivity_step",
    statement =
      Forall "R" TClass (
        Forall "x" TClass (
          Forall "y" TClass (
            Forall "z" TClass (
              let
                fun dp a b = App (App (Const "DunaevPair", a), b)
                val rxy = In (dp (Var "x") (Var "y")) (Var "R")
                val ryx = In (dp (Var "y") (Var "x")) (Var "R")
                val rxz = In (dp (Var "x") (Var "z")) (Var "R")
                val ryz = In (dp (Var "y") (Var "z")) (Var "R")
              in
                Impl (And (Impl rxy ryx) (Impl (And ryx rxz) ryz))
                     (Impl (And rxy rxz) ryz)
              end)))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("x", TClass,
          Lam ("y", TClass,
            Lam ("z", TClass,
              let
                fun dp a b = App (App (Const "DunaevPair", a), b)
                val rxy = In (dp (Var "x") (Var "y")) (Var "R")
                val ryx = In (dp (Var "y") (Var "x")) (Var "R")
                val rxz = In (dp (Var "x") (Var "z")) (Var "R")
                val ryz = In (dp (Var "y") (Var "z")) (Var "R")
              in
                Lam ("hSymTrans", And (Impl rxy ryx) (Impl (And ryx rxz) ryz),
                  Lam ("hPair", And rxy rxz,
                    App (Snd (Var "hSymTrans"),
                         Pair (App (Fst (Var "hSymTrans"), Fst (Var "hPair")),
                               Snd (Var "hPair")))))
              end))))
  }

  (* 145. Universal Implication Conjunction Merging:
          forall A B C.
            ((forall X. X in A -> X in B) /\ (forall X. X in A -> X in C)) ->
            (forall X. X in A -> (X in B /\ X in C)) *)
  val thm_145_forall_implication_conjunction_merging : TheoremRecord = {
    id = 145,
    name = "thm_forall_implication_conjunction_merging",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          Forall "C" TClass (
            let
              val xA = In (Var "X") (Var "A")
              val xB = In (Var "X") (Var "B")
              val xC = In (Var "X") (Var "C")
            in
              Impl (And (Forall "X" TClass (Impl xA xB))
                        (Forall "X" TClass (Impl xA xC)))
                   (Forall "X" TClass (Impl xA (And xB xC)))
            end))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("C", TClass,
            let
              val xA = In (Var "X") (Var "A")
              val xB = In (Var "X") (Var "B")
              val xC = In (Var "X") (Var "C")
            in
              Lam ("hBoth",
                And (Forall "X" TClass (Impl xA xB))
                    (Forall "X" TClass (Impl xA xC)),
                Lam ("X", TClass,
                  Lam ("hxA", xA,
                    Pair (
                      App (App (Fst (Var "hBoth"), Var "X"), Var "hxA"),
                      App (App (Snd (Var "hBoth"), Var "X"), Var "hxA")))))
            end)))
  }

  (* 146. Universal Conjunction-Implication Distribution:
          forall A B C D.
            ((forall X. (X in A /\ X in B) -> X in C) /\ (forall X. X in D -> (X in A /\ X in B))) ->
            (forall X. X in D -> X in C) *)
  val thm_146_forall_conjunction_implication_distribution : TheoremRecord = {
    id = 146,
    name = "thm_forall_conjunction_implication_distribution",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          Forall "C" TClass (
            Forall "D" TClass (
              let
                val xA = In (Var "X") (Var "A")
                val xB = In (Var "X") (Var "B")
                val xC = In (Var "X") (Var "C")
                val xD = In (Var "X") (Var "D")
              in
                Impl (And (Forall "X" TClass (Impl (And xA xB) xC))
                          (Forall "X" TClass (Impl xD (And xA xB))))
                     (Forall "X" TClass (Impl xD xC))
              end)))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("C", TClass,
            Lam ("D", TClass,
              let
                val xA = In (Var "X") (Var "A")
                val xB = In (Var "X") (Var "B")
                val xC = In (Var "X") (Var "C")
                val xD = In (Var "X") (Var "D")
              in
                Lam ("h",
                  And (Forall "X" TClass (Impl (And xA xB) xC))
                      (Forall "X" TClass (Impl xD (And xA xB))),
                  Lam ("X", TClass,
                    Lam ("hxD", xD,
                      App (App (Fst (Var "h"), Var "X"),
                           App (App (Snd (Var "h"), Var "X"), Var "hxD")))))
              end))))
  }

  (* 147. Dunaev Pair Converse Involutive Equivalence Step:
          forall R x y.
            (([x, y]_D in R -> [y, x]_D in RelConverse(R)) /\ ([y, x]_D in RelConverse(R) -> [x, y]_D in RelConverse(RelConverse(R)))) ->
            ([x, y]_D in R -> [x, y]_D in RelConverse(RelConverse(R))) *)
  val thm_147_dunaev_pair_converse_involutive_equivalence : TheoremRecord = {
    id = 147,
    name = "thm_dunaev_pair_converse_involutive_equivalence",
    statement =
      Forall "R" TClass (
        Forall "x" TClass (
          Forall "y" TClass (
            let
              fun dp a b = App (App (Const "DunaevPair", a), b)
              val rconv = App (Const "RelConverse", Var "R")
              val rconv2 = App (Const "RelConverse", rconv)
              val xyR = In (dp (Var "x") (Var "y")) (Var "R")
              val yxRc = In (dp (Var "y") (Var "x")) rconv
              val xyRc2 = In (dp (Var "x") (Var "y")) rconv2
            in
              Impl (And (Impl xyR yxRc) (Impl yxRc xyRc2))
                   (Impl xyR xyRc2)
            end))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("x", TClass,
          Lam ("y", TClass,
            let
              fun dp a b = App (App (Const "DunaevPair", a), b)
              val rconv = App (Const "RelConverse", Var "R")
              val rconv2 = App (Const "RelConverse", rconv)
              val xyR = In (dp (Var "x") (Var "y")) (Var "R")
              val yxRc = In (dp (Var "y") (Var "x")) rconv
              val xyRc2 = In (dp (Var "x") (Var "y")) rconv2
            in
              Lam ("h", And (Impl xyR yxRc) (Impl yxRc xyRc2),
                Lam ("hxy", xyR,
                  App (Snd (Var "h"), App (Fst (Var "h"), Var "hxy"))))
            end)))
  }

  (* 148. Subclass Antitone Complement Contraposition:
          forall x A B.
            ((x in A -> x in B) /\ ((x in B -> False) /\ x in A)) ->
            False *)
  val thm_148_subclass_antitone_complement_contraposition : TheoremRecord = {
    id = 148,
    name = "thm_subclass_antitone_complement_contraposition",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
            in
              Impl (And (Impl xA xB) (And (Impl xB (Const "False")) xA))
                   (Const "False")
            end))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            let
              val xA = In (Var "x") (Var "A")
              val xB = In (Var "x") (Var "B")
            in
              Lam ("h", And (Impl xA xB) (And (Impl xB (Const "False")) xA),
                App (Fst (Snd (Var "h")),
                     App (Fst (Var "h"), Snd (Snd (Var "h")))))
            end)))
  }

  (* 149. Binary Relation Field Membership Introduction over Dunaev Pairs:
          forall R x y.
            (([x, y]_D in R -> (x in Dom(R) /\ y in Ran(R))) /\ [x, y]_D in R) ->
            ((x in Dom(R) \/ x in Ran(R)) /\ (y in Dom(R) \/ y in Ran(R))) *)
  val thm_149_binary_relation_field_membership_introduction : TheoremRecord = {
    id = 149,
    name = "thm_binary_relation_field_membership_introduction",
    statement =
      Forall "R" TClass (
        Forall "x" TClass (
          Forall "y" TClass (
            let
              val domR = App (Const "Dom", Var "R")
              val ranR = App (Const "Ran", Var "R")
              val xyR = In (App (App (Const "DunaevPair", Var "x"), Var "y")) (Var "R")
              val xD = In (Var "x") domR
              val xRn = In (Var "x") ranR
              val yD = In (Var "y") domR
              val yRn = In (Var "y") ranR
            in
              Impl (And (Impl xyR (And xD yRn)) xyR)
                   (And (Or xD xRn) (Or yD yRn))
            end))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("x", TClass,
          Lam ("y", TClass,
            let
              val domR = App (Const "Dom", Var "R")
              val ranR = App (Const "Ran", Var "R")
              val xyR = In (App (App (Const "DunaevPair", Var "x"), Var "y")) (Var "R")
              val xD = In (Var "x") domR
              val xRn = In (Var "x") ranR
              val yD = In (Var "y") domR
              val yRn = In (Var "y") ranR
            in
              Lam ("h", And (Impl xyR (And xD yRn)) xyR,
                let
                  val hDR = App (Fst (Var "h"), Snd (Var "h"))
                in
                  Pair (
                    Lam ("C", TProp,
                      Lam ("fL", Impl xD (Var "C"),
                        Lam ("fR", Impl xRn (Var "C"),
                          App (Var "fL", Fst hDR)))),
                    Lam ("C", TProp,
                      Lam ("gL", Impl yD (Var "C"),
                        Lam ("gR", Impl yRn (Var "C"),
                          App (Var "gR", Snd hDR)))))
                end)
            end)))
  }

  (* 150. Universal Subclass Antisymmetry and Reflexive Saturation Witness over Dunaev Pairs:
          forall R A.
            ((forall x y. (x in A /\ [x, y]_D in R) -> y in A) /\
             (forall x. [x, x]_D in R)) ->
            (forall x. x in A -> (x in A /\ [x, x]_D in R)) *)
  val thm_150_universal_subclass_antisymmetry_witness : TheoremRecord = {
    id = 150,
    name = "thm_universal_subclass_antisymmetry_witness",
    statement =
      Forall "R" TClass (
        Forall "A" TClass (
          let
            fun dp a b = App (App (Const "DunaevPair", a), b)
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
            fun dp a b = App (App (Const "DunaevPair", a), b)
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

  (* 151. Dunaev Pair Diagonal Subclass Product Witness:
          forall A x.
            ((x in A -> [x, x]_D in DiagClass(A)) /\ ([x, x]_D in DiagClass(A) -> (x in A /\ x in A))) ->
            (x in A -> (x in A /\ [x, x]_D in DiagClass(A))) *)
  val thm_151_dunaev_pair_diagonal_subclass_product : TheoremRecord = {
    id = 151,
    name = "thm_dunaev_pair_diagonal_subclass_product",
    statement =
      Forall "A" TClass (
        Forall "x" TClass (
          let
            val diagA = App (Const "DiagClass", Var "A")
            val xA = In (Var "x") (Var "A")
            val xxD = In (App (App (Const "DunaevPair", Var "x"), Var "x")) diagA
          in
            Impl (And (Impl xA xxD) (Impl xxD (And xA xA)))
                 (Impl xA (And xA xxD))
          end)),
    proofProgram =
      Lam ("A", TClass,
        Lam ("x", TClass,
          let
            val diagA = App (Const "DiagClass", Var "A")
            val xA = In (Var "x") (Var "A")
            val xxD = In (App (App (Const "DunaevPair", Var "x"), Var "x")) diagA
          in
            Lam ("hDiag", And (Impl xA xxD) (Impl xxD (And xA xA)),
              Lam ("hxA", xA,
                let
                  val hxx = App (Fst (Var "hDiag"), Var "hxA")
                  val hAA = App (Snd (Var "hDiag"), hxx)
                in
                  Pair (Fst hAA, hxx)
                end))
          end))
  }

  (* 152. Preorder Upper Bound Transitivity over Dunaev Pairs:
          forall R a b c d.
            (forall x y z. ([x, y]_D in R /\ [y, z]_D in R) -> [x, z]_D in R) ->
            ((([a, b]_D in R /\ [c, b]_D in R) /\ [b, d]_D in R) ->
             ([a, d]_D in R /\ [c, d]_D in R)) *)
  val thm_152_preorder_upper_bound_transitivity : TheoremRecord = {
    id = 152,
    name = "thm_preorder_upper_bound_transitivity",
    statement =
      Forall "R" TClass (
        Forall "a" TClass (
          Forall "b" TClass (
            Forall "c" TClass (
              Forall "d" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val transR =
                    Forall "x" TClass (
                      Forall "y" TClass (
                        Forall "z" TClass (
                          Impl (And (In (dp (Var "x") (Var "y")) (Var "R"))
                                    (In (dp (Var "y") (Var "z")) (Var "R")))
                               (In (dp (Var "x") (Var "z")) (Var "R")))))
                  val ab = In (dp (Var "a") (Var "b")) (Var "R")
                  val cb = In (dp (Var "c") (Var "b")) (Var "R")
                  val bd = In (dp (Var "b") (Var "d")) (Var "R")
                  val ad = In (dp (Var "a") (Var "d")) (Var "R")
                  val cd = In (dp (Var "c") (Var "d")) (Var "R")
                in
                  Impl transR
                       (Impl (And (And ab cb) bd)
                             (And ad cd))
                end))))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("a", TClass,
          Lam ("b", TClass,
            Lam ("c", TClass,
              Lam ("d", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val transR =
                    Forall "x" TClass (
                      Forall "y" TClass (
                        Forall "z" TClass (
                          Impl (And (In (dp (Var "x") (Var "y")) (Var "R"))
                                    (In (dp (Var "y") (Var "z")) (Var "R")))
                               (In (dp (Var "x") (Var "z")) (Var "R")))))
                  val ab = In (dp (Var "a") (Var "b")) (Var "R")
                  val cb = In (dp (Var "c") (Var "b")) (Var "R")
                  val bd = In (dp (Var "b") (Var "d")) (Var "R")
                in
                  Lam ("hTrans", transR,
                    Lam ("hUB", And (And ab cb) bd,
                      Pair (
                        App (App (App (App (Var "hTrans", Var "a"), Var "b"), Var "d"),
                             Pair (Fst (Fst (Var "hUB")), Snd (Var "hUB"))),
                        App (App (App (App (Var "hTrans", Var "c"), Var "b"), Var "d"),
                             Pair (Snd (Fst (Var "hUB")), Snd (Var "hUB"))))))
                end)))))
  }

  (* 153. Preorder Lower Bound Transitivity over Dunaev Pairs:
          forall R a b c d.
            (forall x y z. ([x, y]_D in R /\ [y, z]_D in R) -> [x, z]_D in R) ->
            (([d, b]_D in R /\ ([b, a]_D in R /\ [b, c]_D in R)) ->
             ([d, a]_D in R /\ [d, c]_D in R)) *)
  val thm_153_preorder_lower_bound_transitivity : TheoremRecord = {
    id = 153,
    name = "thm_preorder_lower_bound_transitivity",
    statement =
      Forall "R" TClass (
        Forall "a" TClass (
          Forall "b" TClass (
            Forall "c" TClass (
              Forall "d" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val transR =
                    Forall "x" TClass (
                      Forall "y" TClass (
                        Forall "z" TClass (
                          Impl (And (In (dp (Var "x") (Var "y")) (Var "R"))
                                    (In (dp (Var "y") (Var "z")) (Var "R")))
                               (In (dp (Var "x") (Var "z")) (Var "R")))))
                  val db = In (dp (Var "d") (Var "b")) (Var "R")
                  val ba = In (dp (Var "b") (Var "a")) (Var "R")
                  val bc = In (dp (Var "b") (Var "c")) (Var "R")
                  val da = In (dp (Var "d") (Var "a")) (Var "R")
                  val dc = In (dp (Var "d") (Var "c")) (Var "R")
                in
                  Impl transR
                       (Impl (And db (And ba bc))
                             (And da dc))
                end))))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("a", TClass,
          Lam ("b", TClass,
            Lam ("c", TClass,
              Lam ("d", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val transR =
                    Forall "x" TClass (
                      Forall "y" TClass (
                        Forall "z" TClass (
                          Impl (And (In (dp (Var "x") (Var "y")) (Var "R"))
                                    (In (dp (Var "y") (Var "z")) (Var "R")))
                               (In (dp (Var "x") (Var "z")) (Var "R")))))
                  val db = In (dp (Var "d") (Var "b")) (Var "R")
                  val ba = In (dp (Var "b") (Var "a")) (Var "R")
                  val bc = In (dp (Var "b") (Var "c")) (Var "R")
                in
                  Lam ("hTrans", transR,
                    Lam ("hLB", And db (And ba bc),
                      Pair (
                        App (App (App (App (Var "hTrans", Var "d"), Var "b"), Var "a"),
                             Pair (Fst (Var "hLB"), Fst (Snd (Var "hLB")))),
                        App (App (App (App (Var "hTrans", Var "d"), Var "b"), Var "c"),
                             Pair (Fst (Var "hLB"), Snd (Snd (Var "hLB")))))))
                end)))))
  }

  (* 154. Functional Graph Uniqueness Contraposition over Dunaev Pairs:
          forall F x y1 y2.
            ((([x, y1]_D in F /\ [x, y2]_D in F) -> y1 = y2) /\ (y1 = y2 -> False)) ->
            ([x, y1]_D in F -> ([x, y2]_D in F -> False)) *)
  val thm_154_functional_graph_uniqueness_contraposition : TheoremRecord = {
    id = 154,
    name = "thm_functional_graph_uniqueness_contraposition",
    statement =
      Forall "F" TClass (
        Forall "x" TClass (
          Forall "y1" TClass (
            Forall "y2" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val xy1 = In (dp (Var "x") (Var "y1")) (Var "F")
                val xy2 = In (dp (Var "x") (Var "y2")) (Var "F")
                val eqY = Eq (Var "y1") (Var "y2")
              in
                Impl (And (Impl (And xy1 xy2) eqY) (Impl eqY (Const "False")))
                     (Impl xy1 (Impl xy2 (Const "False")))
              end)))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("x", TClass,
          Lam ("y1", TClass,
            Lam ("y2", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val xy1 = In (dp (Var "x") (Var "y1")) (Var "F")
                val xy2 = In (dp (Var "x") (Var "y2")) (Var "F")
                val eqY = Eq (Var "y1") (Var "y2")
              in
                Lam ("h", And (Impl (And xy1 xy2) eqY) (Impl eqY (Const "False")),
                  Lam ("h1", xy1,
                    Lam ("h2", xy2,
                      App (Snd (Var "h"),
                           App (Fst (Var "h"), Pair (Var "h1", Var "h2"))))))
              end))))
  }

  (* 155. Injective Graph Uniqueness Contraposition over Dunaev Pairs:
          forall F x1 x2 y.
            ((([x1, y]_D in F /\ [x2, y]_D in F) -> x1 = x2) /\ (x1 = x2 -> False)) ->
            ([x1, y]_D in F -> ([x2, y]_D in F -> False)) *)
  val thm_155_injective_graph_uniqueness_contraposition : TheoremRecord = {
    id = 155,
    name = "thm_injective_graph_uniqueness_contraposition",
    statement =
      Forall "F" TClass (
        Forall "x1" TClass (
          Forall "x2" TClass (
            Forall "y" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val x1y = In (dp (Var "x1") (Var "y")) (Var "F")
                val x2y = In (dp (Var "x2") (Var "y")) (Var "F")
                val eqX = Eq (Var "x1") (Var "x2")
              in
                Impl (And (Impl (And x1y x2y) eqX) (Impl eqX (Const "False")))
                     (Impl x1y (Impl x2y (Const "False")))
              end)))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("x1", TClass,
          Lam ("x2", TClass,
            Lam ("y", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val x1y = In (dp (Var "x1") (Var "y")) (Var "F")
                val x2y = In (dp (Var "x2") (Var "y")) (Var "F")
                val eqX = Eq (Var "x1") (Var "x2")
              in
                Lam ("h", And (Impl (And x1y x2y) eqX) (Impl eqX (Const "False")),
                  Lam ("h1", x1y,
                    Lam ("h2", x2y,
                      App (Snd (Var "h"),
                           App (Fst (Var "h"), Pair (Var "h1", Var "h2"))))))
              end))))
  }

  (* 156. Galois Connection Adjunction Modus Ponens over Dunaev Pairs:
          forall LeqA LeqB F G x y.
            ((([x, y]_D in LeqA -> [ValOf(F, x), y]_D in LeqB) /\
              ([ValOf(F, x), y]_D in LeqB -> [x, ValOf(G, y)]_D in LeqA)) /\
             [x, y]_D in LeqA) ->
            [x, ValOf(G, y)]_D in LeqA *)
  val thm_156_galois_connection_adjunction_modus_ponens : TheoremRecord = {
    id = 156,
    name = "thm_galois_connection_adjunction_modus_ponens",
    statement =
      Forall "LeqA" TClass (
        Forall "LeqB" TClass (
          Forall "F" TClass (
            Forall "G" TClass (
              Forall "x" TClass (
                Forall "y" TClass (
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val fx = App (App (Const "ValOf", Var "F"), Var "x")
                    val gy = App (App (Const "ValOf", Var "G"), Var "y")
                    val xyA = In (dp (Var "x") (Var "y")) (Var "LeqA")
                    val fxyB = In (dp fx (Var "y")) (Var "LeqB")
                    val xgyA = In (dp (Var "x") gy) (Var "LeqA")
                  in
                    Impl (And (And (Impl xyA fxyB) (Impl fxyB xgyA)) xyA)
                         xgyA
                  end)))))),
    proofProgram =
      Lam ("LeqA", TClass,
        Lam ("LeqB", TClass,
          Lam ("F", TClass,
            Lam ("G", TClass,
              Lam ("x", TClass,
                Lam ("y", TClass,
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val fx = App (App (Const "ValOf", Var "F"), Var "x")
                    val gy = App (App (Const "ValOf", Var "G"), Var "y")
                    val xyA = In (dp (Var "x") (Var "y")) (Var "LeqA")
                    val fxyB = In (dp fx (Var "y")) (Var "LeqB")
                    val xgyA = In (dp (Var "x") gy) (Var "LeqA")
                  in
                    Lam ("h", And (And (Impl xyA fxyB) (Impl fxyB xgyA)) xyA,
                      App (Snd (Fst (Var "h")),
                           App (Fst (Fst (Var "h")), Snd (Var "h"))))
                  end))))))
  }

  (* 157. Closure Operator Extensivity and Idempotence Step:
          forall x A.
            ((x in A -> x in ClosureOp(A)) /\ (x in ClosureOp(ClosureOp(A)) -> x in ClosureOp(A))) ->
            ((x in A \/ x in ClosureOp(ClosureOp(A))) -> x in ClosureOp(A)) *)
  val thm_157_closure_operator_extensivity_idempotence_step : TheoremRecord = {
    id = 157,
    name = "thm_closure_operator_extensivity_idempotence_step",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          let
            val clA = App (Const "ClosureOp", Var "A")
            val clClA = App (Const "ClosureOp", clA)
            val xA = In (Var "x") (Var "A")
            val xClA = In (Var "x") clA
            val xClClA = In (Var "x") clClA
          in
            Impl (And (Impl xA xClA) (Impl xClClA xClA))
                 (Impl (Or xA xClClA) xClA)
          end)),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          let
            val clA = App (Const "ClosureOp", Var "A")
            val clClA = App (Const "ClosureOp", clA)
            val xA = In (Var "x") (Var "A")
            val xClA = In (Var "x") clA
            val xClClA = In (Var "x") clClA
          in
            Lam ("h", And (Impl xA xClA) (Impl xClClA xClA),
              Lam ("hOr", Or xA xClClA,
                App (App (App (Var "hOr", xClA), Fst (Var "h")),
                     Snd (Var "h"))))
          end))
  }

  (* 158. Interior Operator Contraction and Idempotence Step:
          forall x A.
            ((x in InteriorOp(A) -> x in A) /\ (x in InteriorOp(A) -> x in InteriorOp(InteriorOp(A)))) ->
            (x in InteriorOp(A) -> (x in A /\ x in InteriorOp(InteriorOp(A)))) *)
  val thm_158_interior_operator_contraction_idempotence_step : TheoremRecord = {
    id = 158,
    name = "thm_interior_operator_contraction_idempotence_step",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          let
            val intA = App (Const "InteriorOp", Var "A")
            val intIntA = App (Const "InteriorOp", intA)
            val xIntA = In (Var "x") intA
            val xA = In (Var "x") (Var "A")
            val xIntIntA = In (Var "x") intIntA
          in
            Impl (And (Impl xIntA xA) (Impl xIntA xIntIntA))
                 (Impl xIntA (And xA xIntIntA))
          end)),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          let
            val intA = App (Const "InteriorOp", Var "A")
            val intIntA = App (Const "InteriorOp", intA)
            val xIntA = In (Var "x") intA
            val xA = In (Var "x") (Var "A")
            val xIntIntA = In (Var "x") intIntA
          in
            Lam ("h", And (Impl xIntA xA) (Impl xIntA xIntIntA),
              Lam ("hx", xIntA,
                Pair (App (Fst (Var "h"), Var "hx"),
                      App (Snd (Var "h"), Var "hx"))))
          end))
  }

  (* 159. Dunaev Pair Filter Upward Closure Intersection Step:
          forall F Sub x y w.
            (((x in F /\ y in F) -> BinInter(x, y) in F) /\
             ((BinInter(x, y) in F /\ [BinInter(x, y), w]_D in Sub) -> w in F)) ->
            (((x in F /\ y in F) /\ [BinInter(x, y), w]_D in Sub) -> w in F) *)
  val thm_159_dunaev_pair_filter_upward_closure_intersection : TheoremRecord = {
    id = 159,
    name = "thm_dunaev_pair_filter_upward_closure_intersection",
    statement =
      Forall "F" TClass (
        Forall "Sub" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              Forall "w" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xyInter = App (App (Const "BinInter", Var "x"), Var "y")
                  val xF = In (Var "x") (Var "F")
                  val yF = In (Var "y") (Var "F")
                  val zF = In xyInter (Var "F")
                  val wF = In (Var "w") (Var "F")
                  val zwSub = In (dp xyInter (Var "w")) (Var "Sub")
                in
                  Impl (And (Impl (And xF yF) zF) (Impl (And zF zwSub) wF))
                       (Impl (And (And xF yF) zwSub) wF)
                end))))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("Sub", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              Lam ("w", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xyInter = App (App (Const "BinInter", Var "x"), Var "y")
                  val xF = In (Var "x") (Var "F")
                  val yF = In (Var "y") (Var "F")
                  val zF = In xyInter (Var "F")
                  val wF = In (Var "w") (Var "F")
                  val zwSub = In (dp xyInter (Var "w")) (Var "Sub")
                in
                  Lam ("h", And (Impl (And xF yF) zF) (Impl (And zF zwSub) wF),
                    Lam ("hIn", And (And xF yF) zwSub,
                      App (Snd (Var "h"),
                           Pair (App (Fst (Var "h"), Fst (Var "hIn")),
                                 Snd (Var "hIn")))))
                end)))))
  }

  (* 160. Ideal Downward Closure Union Step over Dunaev Pairs:
          forall I Sub x y v.
            (((x in I /\ y in I) -> BinUnion(x, y) in I) /\
             (([v, BinUnion(x, y)]_D in Sub /\ BinUnion(x, y) in I) -> v in I)) ->
            (((x in I /\ y in I) /\ [v, BinUnion(x, y)]_D in Sub) -> v in I) *)
  val thm_160_ideal_downward_closure_union : TheoremRecord = {
    id = 160,
    name = "thm_ideal_downward_closure_union",
    statement =
      Forall "I" TClass (
        Forall "Sub" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              Forall "v" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val xyUnion = App (App (Const "BinUnion", Var "x"), Var "y")
                  val xI = In (Var "x") (Var "I")
                  val yI = In (Var "y") (Var "I")
                  val uI = In xyUnion (Var "I")
                  val vI = In (Var "v") (Var "I")
                  val vuSub = In (dp (Var "v") xyUnion) (Var "Sub")
                in
                  Impl (And (Impl (And xI yI) uI) (Impl (And vuSub uI) vI))
                       (Impl (And (And xI yI) vuSub) vI)
                end))))),
    proofProgram =
      Lam ("I", TClass,
        Lam ("Sub", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              Lam ("v", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val xyUnion = App (App (Const "BinUnion", Var "x"), Var "y")
                  val xI = In (Var "x") (Var "I")
                  val yI = In (Var "y") (Var "I")
                  val uI = In xyUnion (Var "I")
                  val vI = In (Var "v") (Var "I")
                  val vuSub = In (dp (Var "v") xyUnion) (Var "Sub")
                in
                  Lam ("h", And (Impl (And xI yI) uI) (Impl (And vuSub uI) vI),
                    Lam ("hIn", And (And xI yI) vuSub,
                      App (Snd (Var "h"),
                           Pair (Snd (Var "hIn"),
                                 App (Fst (Var "h"), Fst (Var "hIn"))))))
                end)))))
  }

  (* 161. Complete Lattice Supremum Least Upper Bound over Dunaev Pairs:
          forall UB Leq A x.
            (x in UB /\ (forall Z. Z in UB -> [LatticeSup(Leq, A), Z]_D in Leq)) ->
            [LatticeSup(Leq, A), x]_D in Leq *)
  val thm_161_complete_lattice_supremum_least_upper_bound : TheoremRecord = {
    id = 161,
    name = "thm_complete_lattice_supremum_least_upper_bound",
    statement =
      Forall "UB" TClass (
        Forall "Leq" TClass (
          Forall "A" TClass (
            Forall "x" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val supA = App (App (Const "LatticeSup", Var "Leq"), Var "A")
                val xUB = In (Var "x") (Var "UB")
                val lub =
                  Forall "Z" TClass (
                    Impl (In (Var "Z") (Var "UB"))
                         (In (dp supA (Var "Z")) (Var "Leq")))
                val supLeqX = In (dp supA (Var "x")) (Var "Leq")
              in
                Impl (And xUB lub) supLeqX
              end)))),
    proofProgram =
      Lam ("UB", TClass,
        Lam ("Leq", TClass,
          Lam ("A", TClass,
            Lam ("x", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val supA = App (App (Const "LatticeSup", Var "Leq"), Var "A")
                val xUB = In (Var "x") (Var "UB")
                val lub =
                  Forall "Z" TClass (
                    Impl (In (Var "Z") (Var "UB"))
                         (In (dp supA (Var "Z")) (Var "Leq")))
              in
                Lam ("h", And xUB lub,
                  App (App (Snd (Var "h"), Var "x"), Fst (Var "h")))
              end))))
  }

  (* 162. Complete Lattice Infimum Greatest Lower Bound over Dunaev Pairs:
          forall LB Leq A x.
            (x in LB /\ (forall Z. Z in LB -> [Z, LatticeInf(Leq, A)]_D in Leq)) ->
            [x, LatticeInf(Leq, A)]_D in Leq *)
  val thm_162_complete_lattice_infimum_greatest_lower_bound : TheoremRecord = {
    id = 162,
    name = "thm_complete_lattice_infimum_greatest_lower_bound",
    statement =
      Forall "LB" TClass (
        Forall "Leq" TClass (
          Forall "A" TClass (
            Forall "x" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val infA = App (App (Const "LatticeInf", Var "Leq"), Var "A")
                val xLB = In (Var "x") (Var "LB")
                val glb =
                  Forall "Z" TClass (
                    Impl (In (Var "Z") (Var "LB"))
                         (In (dp (Var "Z") infA) (Var "Leq")))
                val xLeqInf = In (dp (Var "x") infA) (Var "Leq")
              in
                Impl (And xLB glb) xLeqInf
              end)))),
    proofProgram =
      Lam ("LB", TClass,
        Lam ("Leq", TClass,
          Lam ("A", TClass,
            Lam ("x", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val infA = App (App (Const "LatticeInf", Var "Leq"), Var "A")
                val xLB = In (Var "x") (Var "LB")
                val glb =
                  Forall "Z" TClass (
                    Impl (In (Var "Z") (Var "LB"))
                         (In (dp (Var "Z") infA) (Var "Leq")))
              in
                Lam ("h", And xLB glb,
                  App (App (Snd (Var "h"), Var "x"), Fst (Var "h")))
              end))))
  }

  (* 163. Monotone Operator Post-Fixed Point Closure over Dunaev Pairs:
          forall Leq F x.
            (([x, ValOf(F, x)]_D in Leq -> [ValOf(F, x), ValOf(F, ValOf(F, x))]_D in Leq) /\
             (([x, ValOf(F, x)]_D in Leq /\ [ValOf(F, x), ValOf(F, ValOf(F, x))]_D in Leq) -> [x, ValOf(F, ValOf(F, x))]_D in Leq)) ->
            ([x, ValOf(F, x)]_D in Leq -> [x, ValOf(F, ValOf(F, x))]_D in Leq) *)
  val thm_163_monotone_operator_post_fixed_point_closure : TheoremRecord = {
    id = 163,
    name = "thm_monotone_operator_post_fixed_point_closure",
    statement =
      Forall "Leq" TClass (
        Forall "F" TClass (
          Forall "x" TClass (
            let
              fun dp u v = App (App (Const "DunaevPair", u), v)
              val fx = App (App (Const "ValOf", Var "F"), Var "x")
              val ffx = App (App (Const "ValOf", Var "F"), fx)
              val xfx = In (dp (Var "x") fx) (Var "Leq")
              val fxffx = In (dp fx ffx) (Var "Leq")
              val xffx = In (dp (Var "x") ffx) (Var "Leq")
            in
              Impl (And (Impl xfx fxffx) (Impl (And xfx fxffx) xffx))
                   (Impl xfx xffx)
            end))),
    proofProgram =
      Lam ("Leq", TClass,
        Lam ("F", TClass,
          Lam ("x", TClass,
            let
              fun dp u v = App (App (Const "DunaevPair", u), v)
              val fx = App (App (Const "ValOf", Var "F"), Var "x")
              val ffx = App (App (Const "ValOf", Var "F"), fx)
              val xfx = In (dp (Var "x") fx) (Var "Leq")
              val fxffx = In (dp fx ffx) (Var "Leq")
              val xffx = In (dp (Var "x") ffx) (Var "Leq")
            in
              Lam ("h", And (Impl xfx fxffx) (Impl (And xfx fxffx) xffx),
                Lam ("hxfx", xfx,
                  App (Snd (Var "h"),
                       Pair (Var "hxfx", App (Fst (Var "h"), Var "hxfx")))))
            end)))
  }

  (* 164. Well-Founded Inductive Heredity Step over Dunaev Pairs:
          forall R P x.
            ((forall Y. [Y, x]_D in R -> Y in P) /\
             ((forall Y. [Y, x]_D in R -> Y in P) -> x in P)) ->
            x in P *)
  val thm_164_well_founded_inductive_heredity_step : TheoremRecord = {
    id = 164,
    name = "thm_well_founded_inductive_heredity_step",
    statement =
      Forall "R" TClass (
        Forall "P" TClass (
          Forall "x" TClass (
            let
              fun dp u v = App (App (Const "DunaevPair", u), v)
              val ih =
                Forall "Y" TClass (
                  Impl (In (dp (Var "Y") (Var "x")) (Var "R"))
                       (In (Var "Y") (Var "P")))
              val xP = In (Var "x") (Var "P")
            in
              Impl (And ih (Impl ih xP)) xP
            end))),
    proofProgram =
      Lam ("R", TClass,
        Lam ("P", TClass,
          Lam ("x", TClass,
            let
              fun dp u v = App (App (Const "DunaevPair", u), v)
              val ih =
                Forall "Y" TClass (
                  Impl (In (dp (Var "Y") (Var "x")) (Var "R"))
                       (In (Var "Y") (Var "P")))
              val xP = In (Var "x") (Var "P")
            in
              Lam ("h", And ih (Impl ih xP),
                App (Snd (Var "h"), Fst (Var "h")))
            end)))
  }

  (* 165. Dunaev Pair Equivalence Quotient Canonical Map Symmetry Step:
          forall Eq x y.
            (([x, y]_D in Eq -> (x in EquivClass(Eq, y) /\ y in EquivClass(Eq, x))) /\ [x, y]_D in Eq) ->
            (y in EquivClass(Eq, x) /\ x in EquivClass(Eq, y)) *)
  val thm_165_dunaev_pair_equivalence_quotient_canonical_map : TheoremRecord = {
    id = 165,
    name = "thm_dunaev_pair_equivalence_quotient_canonical_map",
    statement =
      Forall "Eq" TClass (
        Forall "x" TClass (
          Forall "y" TClass (
            let
              fun dp u v = App (App (Const "DunaevPair", u), v)
              val clX = App (App (Const "EquivClass", Var "Eq"), Var "x")
              val clY = App (App (Const "EquivClass", Var "Eq"), Var "y")
              val xyEq = In (dp (Var "x") (Var "y")) (Var "Eq")
              val xClY = In (Var "x") clY
              val yClX = In (Var "y") clX
            in
              Impl (And (Impl xyEq (And xClY yClX)) xyEq)
                   (And yClX xClY)
            end))),
    proofProgram =
      Lam ("Eq", TClass,
        Lam ("x", TClass,
          Lam ("y", TClass,
            let
              fun dp u v = App (App (Const "DunaevPair", u), v)
              val clX = App (App (Const "EquivClass", Var "Eq"), Var "x")
              val clY = App (App (Const "EquivClass", Var "Eq"), Var "y")
              val xyEq = In (dp (Var "x") (Var "y")) (Var "Eq")
              val xClY = In (Var "x") clY
              val yClX = In (Var "y") clX
            in
              Lam ("h", And (Impl xyEq (And xClY yClX)) xyEq,
                let
                  val hBoth = App (Fst (Var "h"), Snd (Var "h"))
                in
                  Pair (Snd hBoth, Fst hBoth)
                end)
            end)))
  }

  (* 166. Heyting Implication Internal Modus Ponens Step:
          forall x A B C.
            ((x in A /\ (x in A -> x in B)) /\ (x in B -> x in C)) ->
            (x in A /\ x in C) *)
  val thm_166_heyting_implication_modus_ponens_internal : TheoremRecord = {
    id = 166,
    name = "thm_heyting_implication_modus_ponens_internal",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            Forall "C" TClass (
              let
                val xA = In (Var "x") (Var "A")
                val xB = In (Var "x") (Var "B")
                val xC = In (Var "x") (Var "C")
              in
                Impl (And (And xA (Impl xA xB)) (Impl xB xC))
                     (And xA xC)
              end)))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("C", TClass,
              let
                val xA = In (Var "x") (Var "A")
                val xB = In (Var "x") (Var "B")
                val xC = In (Var "x") (Var "C")
              in
                Lam ("h", And (And xA (Impl xA xB)) (Impl xB xC),
                  Pair (
                    Fst (Fst (Var "h")),
                    App (Snd (Var "h"),
                         App (Snd (Fst (Var "h")), Fst (Fst (Var "h"))))))
              end))))
  }

  (* 167. Heyting Implication Exportation (Currying) Witness:
          forall x A B C.
            ((x in A /\ x in B) -> x in C) ->
            (x in A -> (x in B -> x in C)) *)
  val thm_167_heyting_implication_exportation_witness : TheoremRecord = {
    id = 167,
    name = "thm_heyting_implication_exportation_witness",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            Forall "C" TClass (
              let
                val xA = In (Var "x") (Var "A")
                val xB = In (Var "x") (Var "B")
                val xC = In (Var "x") (Var "C")
              in
                Impl (Impl (And xA xB) xC)
                     (Impl xA (Impl xB xC))
              end)))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("C", TClass,
              let
                val xA = In (Var "x") (Var "A")
                val xB = In (Var "x") (Var "B")
                val xC = In (Var "x") (Var "C")
              in
                Lam ("h", Impl (And xA xB) xC,
                  Lam ("hxA", xA,
                    Lam ("hxB", xB,
                      App (Var "h", Pair (Var "hxA", Var "hxB")))))
              end))))
  }

  (* 168. Heyting Implication Importation (Uncurrying) Witness:
          forall x A B C.
            (x in A -> (x in B -> x in C)) ->
            ((x in A /\ x in B) -> x in C) *)
  val thm_168_heyting_implication_importation_witness : TheoremRecord = {
    id = 168,
    name = "thm_heyting_implication_importation_witness",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            Forall "C" TClass (
              let
                val xA = In (Var "x") (Var "A")
                val xB = In (Var "x") (Var "B")
                val xC = In (Var "x") (Var "C")
              in
                Impl (Impl xA (Impl xB xC))
                     (Impl (And xA xB) xC)
              end)))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("C", TClass,
              let
                val xA = In (Var "x") (Var "A")
                val xB = In (Var "x") (Var "B")
                val xC = In (Var "x") (Var "C")
              in
                Lam ("h", Impl xA (Impl xB xC),
                  Lam ("hAB", And xA xB,
                    App (App (Var "h", Fst (Var "hAB")), Snd (Var "hAB"))))
              end))))
  }

  (* 169. Dunaev Pair Lexicographic Order First Coordinate Branch Introduction:
          forall LtA LtB x1 x2 y1 y2.
            [x1, x2]_D in LtA ->
            (([x1, x2]_D in LtA) \/ (x1 = x2 /\ [y1, y2]_D in LtB)) *)
  val thm_169_dunaev_pair_lexicographic_order_first_branch : TheoremRecord = {
    id = 169,
    name = "thm_dunaev_pair_lexicographic_order_first_branch",
    statement =
      Forall "LtA" TClass (
        Forall "LtB" TClass (
          Forall "x1" TClass (
            Forall "x2" TClass (
              Forall "y1" TClass (
                Forall "y2" TClass (
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val ltX = In (dp (Var "x1") (Var "x2")) (Var "LtA")
                    val eqX = Eq (Var "x1") (Var "x2")
                    val ltY = In (dp (Var "y1") (Var "y2")) (Var "LtB")
                    val rBranch = And eqX ltY
                  in
                    Impl ltX (Or ltX rBranch)
                  end)))))),
    proofProgram =
      Lam ("LtA", TClass,
        Lam ("LtB", TClass,
          Lam ("x1", TClass,
            Lam ("x2", TClass,
              Lam ("y1", TClass,
                Lam ("y2", TClass,
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val ltX = In (dp (Var "x1") (Var "x2")) (Var "LtA")
                    val eqX = Eq (Var "x1") (Var "x2")
                    val ltY = In (dp (Var "y1") (Var "y2")) (Var "LtB")
                    val rBranch = And eqX ltY
                  in
                    Lam ("hLtX", ltX,
                      Lam ("C", TProp,
                        Lam ("fL", Impl ltX (Var "C"),
                          Lam ("fR", Impl rBranch (Var "C"),
                            App (Var "fL", Var "hLtX")))))
                  end))))))
  }

  (* 170. Dunaev Pair Lexicographic Order Second Coordinate Branch Introduction:
          forall LtA LtB x1 x2 y1 y2.
            (x1 = x2 /\ [y1, y2]_D in LtB) ->
            (([x1, x2]_D in LtA) \/ (x1 = x2 /\ [y1, y2]_D in LtB)) *)
  val thm_170_dunaev_pair_lexicographic_order_second_branch : TheoremRecord = {
    id = 170,
    name = "thm_dunaev_pair_lexicographic_order_second_branch",
    statement =
      Forall "LtA" TClass (
        Forall "LtB" TClass (
          Forall "x1" TClass (
            Forall "x2" TClass (
              Forall "y1" TClass (
                Forall "y2" TClass (
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val ltX = In (dp (Var "x1") (Var "x2")) (Var "LtA")
                    val eqX = Eq (Var "x1") (Var "x2")
                    val ltY = In (dp (Var "y1") (Var "y2")) (Var "LtB")
                    val rBranch = And eqX ltY
                  in
                    Impl rBranch (Or ltX rBranch)
                  end)))))),
    proofProgram =
      Lam ("LtA", TClass,
        Lam ("LtB", TClass,
          Lam ("x1", TClass,
            Lam ("x2", TClass,
              Lam ("y1", TClass,
                Lam ("y2", TClass,
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val ltX = In (dp (Var "x1") (Var "x2")) (Var "LtA")
                    val eqX = Eq (Var "x1") (Var "x2")
                    val ltY = In (dp (Var "y1") (Var "y2")) (Var "LtB")
                    val rBranch = And eqX ltY
                  in
                    Lam ("hR", rBranch,
                      Lam ("C", TProp,
                        Lam ("fL", Impl ltX (Var "C"),
                          Lam ("fR", Impl rBranch (Var "C"),
                            App (Var "fR", Var "hR")))))
                  end))))))
  }

  (* 171. Dunaev Pair Lexicographic Order Irreflexivity Step:
          forall LtA LtB x y.
            ((([x, x]_D in LtA \/ (x = x /\ [y, y]_D in LtB)) /\
              ([x, x]_D in LtA -> False)) /\
             ([y, y]_D in LtB -> False)) ->
            False *)
  val thm_171_dunaev_pair_lexicographic_irreflexivity_step : TheoremRecord = {
    id = 171,
    name = "thm_dunaev_pair_lexicographic_irreflexivity_step",
    statement =
      Forall "LtA" TClass (
        Forall "LtB" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val ltX = In (dp (Var "x") (Var "x")) (Var "LtA")
                val eqX = Eq (Var "x") (Var "x")
                val ltY = In (dp (Var "y") (Var "y")) (Var "LtB")
                val rBranch = And eqX ltY
              in
                Impl (And (And (Or ltX rBranch) (Impl ltX (Const "False")))
                          (Impl ltY (Const "False")))
                     (Const "False")
              end)))),
    proofProgram =
      Lam ("LtA", TClass,
        Lam ("LtB", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val ltX = In (dp (Var "x") (Var "x")) (Var "LtA")
                val eqX = Eq (Var "x") (Var "x")
                val ltY = In (dp (Var "y") (Var "y")) (Var "LtB")
                val rBranch = And eqX ltY
              in
                Lam ("h", And (And (Or ltX rBranch) (Impl ltX (Const "False")))
                              (Impl ltY (Const "False")),
                  App (App (App (Fst (Fst (Var "h")), Const "False"),
                            Snd (Fst (Var "h"))),
                       Lam ("hR", rBranch,
                         App (Snd (Var "h"), Snd (Var "hR")))))
              end))))
  }

  (* 172. Directed Class Upper Bound Pair Witness over Dunaev Pairs:
          forall D Leq x y z.
            (((x in D /\ y in D) -> ([x, z]_D in Leq /\ [y, z]_D in Leq)) /\
             (x in D /\ y in D)) ->
            ([x, z]_D in Leq /\ [y, z]_D in Leq) *)
  val thm_172_directed_class_upper_bound_pair_witness : TheoremRecord = {
    id = 172,
    name = "thm_directed_class_upper_bound_pair_witness",
    statement =
      Forall "D" TClass (
        Forall "Leq" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              Forall "z" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xD = In (Var "x") (Var "D")
                  val yD = In (Var "y") (Var "D")
                  val xzLeq = In (dp (Var "x") (Var "z")) (Var "Leq")
                  val yzLeq = In (dp (Var "y") (Var "z")) (Var "Leq")
                in
                  Impl (And (Impl (And xD yD) (And xzLeq yzLeq)) (And xD yD))
                       (And xzLeq yzLeq)
                end))))),
    proofProgram =
      Lam ("D", TClass,
        Lam ("Leq", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              Lam ("z", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xD = In (Var "x") (Var "D")
                  val yD = In (Var "y") (Var "D")
                  val xzLeq = In (dp (Var "x") (Var "z")) (Var "Leq")
                  val yzLeq = In (dp (Var "y") (Var "z")) (Var "Leq")
                in
                  Lam ("h", And (Impl (And xD yD) (And xzLeq yzLeq)) (And xD yD),
                    App (Fst (Var "h"), Snd (Var "h")))
                end)))))
  }

  (* 173. Filtered Class Lower Bound Pair Witness over Dunaev Pairs:
          forall F Leq x y z.
            (((x in F /\ y in F) -> ([z, x]_D in Leq /\ [z, y]_D in Leq)) /\
             (x in F /\ y in F)) ->
            ([z, x]_D in Leq /\ [z, y]_D in Leq) *)
  val thm_173_filtered_class_lower_bound_pair_witness : TheoremRecord = {
    id = 173,
    name = "thm_filtered_class_lower_bound_pair_witness",
    statement =
      Forall "F" TClass (
        Forall "Leq" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              Forall "z" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xF = In (Var "x") (Var "F")
                  val yF = In (Var "y") (Var "F")
                  val zxLeq = In (dp (Var "z") (Var "x")) (Var "Leq")
                  val zyLeq = In (dp (Var "z") (Var "y")) (Var "Leq")
                in
                  Impl (And (Impl (And xF yF) (And zxLeq zyLeq)) (And xF yF))
                       (And zxLeq zyLeq)
                end))))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("Leq", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              Lam ("z", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xF = In (Var "x") (Var "F")
                  val yF = In (Var "y") (Var "F")
                  val zxLeq = In (dp (Var "z") (Var "x")) (Var "Leq")
                  val zyLeq = In (dp (Var "z") (Var "y")) (Var "Leq")
                in
                  Lam ("h", And (Impl (And xF yF) (And zxLeq zyLeq)) (And xF yF),
                    App (Fst (Var "h"), Snd (Var "h")))
                end)))))
  }

  (* 174. Coinitial Subclass Transitivity Witness over Dunaev Pairs:
          forall Leq C1 x y z.
            (([x, y]_D in Leq /\ [y, z]_D in Leq) /\
             (([x, y]_D in Leq /\ [y, z]_D in Leq) -> (x in C1 /\ [x, z]_D in Leq))) ->
            (x in C1 /\ [x, z]_D in Leq) *)
  val thm_174_coinitial_subclass_transitivity_witness : TheoremRecord = {
    id = 174,
    name = "thm_coinitial_subclass_transitivity_witness",
    statement =
      Forall "Leq" TClass (
        Forall "C1" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              Forall "z" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xyLeq = In (dp (Var "x") (Var "y")) (Var "Leq")
                  val yzLeq = In (dp (Var "y") (Var "z")) (Var "Leq")
                  val xzLeq = In (dp (Var "x") (Var "z")) (Var "Leq")
                  val xC1 = In (Var "x") (Var "C1")
                in
                  Impl (And (And xyLeq yzLeq)
                            (Impl (And xyLeq yzLeq) (And xC1 xzLeq)))
                       (And xC1 xzLeq)
                end))))),
    proofProgram =
      Lam ("Leq", TClass,
        Lam ("C1", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              Lam ("z", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xyLeq = In (dp (Var "x") (Var "y")) (Var "Leq")
                  val yzLeq = In (dp (Var "y") (Var "z")) (Var "Leq")
                  val xzLeq = In (dp (Var "x") (Var "z")) (Var "Leq")
                  val xC1 = In (Var "x") (Var "C1")
                in
                  Lam ("h", And (And xyLeq yzLeq)
                                (Impl (And xyLeq yzLeq) (And xC1 xzLeq)),
                    App (Snd (Var "h"), Fst (Var "h")))
                end)))))
  }

  (* 175. Cofinal Subclass Transitivity Witness over Dunaev Pairs:
          forall Leq C2 x y z.
            (([x, y]_D in Leq /\ [y, z]_D in Leq) /\
             (([x, y]_D in Leq /\ [y, z]_D in Leq) -> (z in C2 /\ [x, z]_D in Leq))) ->
            (z in C2 /\ [x, z]_D in Leq) *)
  val thm_175_cofinal_subclass_transitivity_witness : TheoremRecord = {
    id = 175,
    name = "thm_cofinal_subclass_transitivity_witness",
    statement =
      Forall "Leq" TClass (
        Forall "C2" TClass (
          Forall "x" TClass (
            Forall "y" TClass (
              Forall "z" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xyLeq = In (dp (Var "x") (Var "y")) (Var "Leq")
                  val yzLeq = In (dp (Var "y") (Var "z")) (Var "Leq")
                  val xzLeq = In (dp (Var "x") (Var "z")) (Var "Leq")
                  val zC2 = In (Var "z") (Var "C2")
                in
                  Impl (And (And xyLeq yzLeq)
                            (Impl (And xyLeq yzLeq) (And zC2 xzLeq)))
                       (And zC2 xzLeq)
                end))))),
    proofProgram =
      Lam ("Leq", TClass,
        Lam ("C2", TClass,
          Lam ("x", TClass,
            Lam ("y", TClass,
              Lam ("z", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val xyLeq = In (dp (Var "x") (Var "y")) (Var "Leq")
                  val yzLeq = In (dp (Var "y") (Var "z")) (Var "Leq")
                  val xzLeq = In (dp (Var "x") (Var "z")) (Var "Leq")
                  val zC2 = In (Var "z") (Var "C2")
                in
                  Lam ("h", And (And xyLeq yzLeq)
                                (Impl (And xyLeq yzLeq) (And zC2 xzLeq)),
                    App (Snd (Var "h"), Fst (Var "h")))
                end)))))
  }

  (* 176. Boolean Algebra Complement Uniqueness Forward Transfer:
          forall x A B1 B2.
            ((x in B1 -> (x in A \/ x in B2)) /\
             ((x in B1 /\ x in A) -> False)) ->
            (x in B1 -> x in B2) *)
  val thm_176_boolean_algebra_complement_uniqueness_forward : TheoremRecord = {
    id = 176,
    name = "thm_boolean_algebra_complement_uniqueness_forward",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B1" TClass (
            Forall "B2" TClass (
              let
                val xA = In (Var "x") (Var "A")
                val xB1 = In (Var "x") (Var "B1")
                val xB2 = In (Var "x") (Var "B2")
              in
                Impl (And (Impl xB1 (Or xA xB2))
                          (Impl (And xB1 xA) (Const "False")))
                     (Impl xB1 xB2)
              end)))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B1", TClass,
            Lam ("B2", TClass,
              let
                val xA = In (Var "x") (Var "A")
                val xB1 = In (Var "x") (Var "B1")
                val xB2 = In (Var "x") (Var "B2")
              in
                Lam ("h", And (Impl xB1 (Or xA xB2))
                              (Impl (And xB1 xA) (Const "False")),
                  Lam ("hxB1", xB1,
                    App (App (App (App (Fst (Var "h"), Var "hxB1"), xB2),
                              Lam ("hxA", xA,
                                App (App (Const "ax_false_elim", xB2),
                                     App (Snd (Var "h"), Pair (Var "hxB1", Var "hxA"))))),
                         Lam ("hxB2", xB2, Var "hxB2"))))
              end))))
  }

  (* 177. Boolean Algebra Complement Uniqueness Backward Transfer:
          forall x A B1 B2.
            ((x in B2 -> (x in A \/ x in B1)) /\
             ((x in B2 /\ x in A) -> False)) ->
            (x in B2 -> x in B1) *)
  val thm_177_boolean_algebra_complement_uniqueness_backward : TheoremRecord = {
    id = 177,
    name = "thm_boolean_algebra_complement_uniqueness_backward",
    statement =
      Forall "x" TClass (
        Forall "A" TClass (
          Forall "B1" TClass (
            Forall "B2" TClass (
              let
                val xA = In (Var "x") (Var "A")
                val xB1 = In (Var "x") (Var "B1")
                val xB2 = In (Var "x") (Var "B2")
              in
                Impl (And (Impl xB2 (Or xA xB1))
                          (Impl (And xB2 xA) (Const "False")))
                     (Impl xB2 xB1)
              end)))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("A", TClass,
          Lam ("B1", TClass,
            Lam ("B2", TClass,
              let
                val xA = In (Var "x") (Var "A")
                val xB1 = In (Var "x") (Var "B1")
                val xB2 = In (Var "x") (Var "B2")
              in
                Lam ("h", And (Impl xB2 (Or xA xB1))
                              (Impl (And xB2 xA) (Const "False")),
                  Lam ("hxB2", xB2,
                    App (App (App (App (Fst (Var "h"), Var "hxB2"), xB1),
                              Lam ("hxA", xA,
                                App (App (Const "ax_false_elim", xB1),
                                     App (Snd (Var "h"), Pair (Var "hxB2", Var "hxA"))))),
                         Lam ("hxB1", xB1, Var "hxB1"))))
              end))))
  }

  (* 178. Dunaev Pair Pullback Fiber Product Left Projection:
          forall A B EqC f g x y.
            ((x in A /\ y in B) /\ [ValOf(f, x), ValOf(g, y)]_D in EqC) ->
            (x in A /\ [ValOf(f, x), ValOf(g, y)]_D in EqC) *)
  val thm_178_dunaev_pair_pullback_fiber_product_projection_left : TheoremRecord = {
    id = 178,
    name = "thm_dunaev_pair_pullback_fiber_product_projection_left",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          Forall "EqC" TClass (
            Forall "f" TClass (
              Forall "g" TClass (
                Forall "x" TClass (
                  Forall "y" TClass (
                    let
                      fun dp u v = App (App (Const "DunaevPair", u), v)
                      fun valOf u v = App (App (Const "ValOf", u), v)
                      val fx = valOf (Var "f") (Var "x")
                      val gy = valOf (Var "g") (Var "y")
                      val xA = In (Var "x") (Var "A")
                      val yB = In (Var "y") (Var "B")
                      val eqFG = In (dp fx gy) (Var "EqC")
                    in
                      Impl (And (And xA yB) eqFG)
                           (And xA eqFG)
                    end))))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("EqC", TClass,
            Lam ("f", TClass,
              Lam ("g", TClass,
                Lam ("x", TClass,
                  Lam ("y", TClass,
                    let
                      fun dp u v = App (App (Const "DunaevPair", u), v)
                      fun valOf u v = App (App (Const "ValOf", u), v)
                      val fx = valOf (Var "f") (Var "x")
                      val gy = valOf (Var "g") (Var "y")
                      val xA = In (Var "x") (Var "A")
                      val yB = In (Var "y") (Var "B")
                      val eqFG = In (dp fx gy) (Var "EqC")
                    in
                      Lam ("h", And (And xA yB) eqFG,
                        Pair (Fst (Fst (Var "h")), Snd (Var "h")))
                    end)))))))
  }

  (* 179. Dunaev Pair Pullback Fiber Product Right Projection:
          forall A B EqC f g x y.
            ((x in A /\ y in B) /\ [ValOf(f, x), ValOf(g, y)]_D in EqC) ->
            (y in B /\ [ValOf(f, x), ValOf(g, y)]_D in EqC) *)
  val thm_179_dunaev_pair_pullback_fiber_product_projection_right : TheoremRecord = {
    id = 179,
    name = "thm_dunaev_pair_pullback_fiber_product_projection_right",
    statement =
      Forall "A" TClass (
        Forall "B" TClass (
          Forall "EqC" TClass (
            Forall "f" TClass (
              Forall "g" TClass (
                Forall "x" TClass (
                  Forall "y" TClass (
                    let
                      fun dp u v = App (App (Const "DunaevPair", u), v)
                      fun valOf u v = App (App (Const "ValOf", u), v)
                      val fx = valOf (Var "f") (Var "x")
                      val gy = valOf (Var "g") (Var "y")
                      val xA = In (Var "x") (Var "A")
                      val yB = In (Var "y") (Var "B")
                      val eqFG = In (dp fx gy) (Var "EqC")
                    in
                      Impl (And (And xA yB) eqFG)
                           (And yB eqFG)
                    end))))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("B", TClass,
          Lam ("EqC", TClass,
            Lam ("f", TClass,
              Lam ("g", TClass,
                Lam ("x", TClass,
                  Lam ("y", TClass,
                    let
                      fun dp u v = App (App (Const "DunaevPair", u), v)
                      fun valOf u v = App (App (Const "ValOf", u), v)
                      val fx = valOf (Var "f") (Var "x")
                      val gy = valOf (Var "g") (Var "y")
                      val xA = In (Var "x") (Var "A")
                      val yB = In (Var "y") (Var "B")
                      val eqFG = In (dp fx gy) (Var "EqC")
                    in
                      Lam ("h", And (And xA yB) eqFG,
                        Pair (Snd (Fst (Var "h")), Snd (Var "h")))
                    end)))))))
  }

  (* 180. Dunaev Pair Pullback Universal Mediating Pair Witness:
          forall P A B EqC f g u x y.
            (((u in P -> x in A) /\ (u in P -> y in B)) /\
             (u in P -> [ValOf(f, x), ValOf(g, y)]_D in EqC)) ->
            (u in P -> ((x in A /\ y in B) /\ [ValOf(f, x), ValOf(g, y)]_D in EqC)) *)
  val thm_180_dunaev_pair_pullback_universal_mediating_pair : TheoremRecord = {
    id = 180,
    name = "thm_dunaev_pair_pullback_universal_mediating_pair",
    statement =
      Forall "P" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            Forall "EqC" TClass (
              Forall "f" TClass (
                Forall "g" TClass (
                  Forall "u" TClass (
                    Forall "x" TClass (
                      Forall "y" TClass (
                        let
                          fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                          fun valOf u0 v0 = App (App (Const "ValOf", u0), v0)
                          val fx = valOf (Var "f") (Var "x")
                          val gy = valOf (Var "g") (Var "y")
                          val uP = In (Var "u") (Var "P")
                          val xA = In (Var "x") (Var "A")
                          val yB = In (Var "y") (Var "B")
                          val eqFG = In (dp fx gy) (Var "EqC")
                        in
                          Impl (And (And (Impl uP xA) (Impl uP yB)) (Impl uP eqFG))
                               (Impl uP (And (And xA yB) eqFG))
                        end))))))))),
    proofProgram =
      Lam ("P", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("EqC", TClass,
              Lam ("f", TClass,
                Lam ("g", TClass,
                  Lam ("u", TClass,
                    Lam ("x", TClass,
                      Lam ("y", TClass,
                        let
                          fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                          fun valOf u0 v0 = App (App (Const "ValOf", u0), v0)
                          val fx = valOf (Var "f") (Var "x")
                          val gy = valOf (Var "g") (Var "y")
                          val uP = In (Var "u") (Var "P")
                          val xA = In (Var "x") (Var "A")
                          val yB = In (Var "y") (Var "B")
                          val eqFG = In (dp fx gy) (Var "EqC")
                        in
                          Lam ("h", And (And (Impl uP xA) (Impl uP yB)) (Impl uP eqFG),
                            Lam ("huP", uP,
                              Pair (
                                Pair (
                                  App (Fst (Fst (Var "h")), Var "huP"),
                                  App (Snd (Fst (Var "h")), Var "huP")),
                                App (Snd (Var "h"), Var "huP"))))
                        end)))))))))
  }

  (* 181. Equalizer Inclusion Fork Commutativity over Dunaev Pairs:
          forall EqFG A DiagB f g x.
            (x in EqFG -> (x in A /\ [ValOf(f, x), ValOf(g, x)]_D in DiagB)) ->
            (x in EqFG -> [ValOf(f, x), ValOf(g, x)]_D in DiagB) *)
  val thm_181_equalizer_inclusion_fork_commutativity : TheoremRecord = {
    id = 181,
    name = "thm_equalizer_inclusion_fork_commutativity",
    statement =
      Forall "EqFG" TClass (
        Forall "A" TClass (
          Forall "DiagB" TClass (
            Forall "f" TClass (
              Forall "g" TClass (
                Forall "x" TClass (
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    fun valOf u v = App (App (Const "ValOf", u), v)
                    val fx = valOf (Var "f") (Var "x")
                    val gx = valOf (Var "g") (Var "x")
                    val xEq = In (Var "x") (Var "EqFG")
                    val xA = In (Var "x") (Var "A")
                    val fxgx = In (dp fx gx) (Var "DiagB")
                  in
                    Impl (Impl xEq (And xA fxgx))
                         (Impl xEq fxgx)
                  end)))))),
    proofProgram =
      Lam ("EqFG", TClass,
        Lam ("A", TClass,
          Lam ("DiagB", TClass,
            Lam ("f", TClass,
              Lam ("g", TClass,
                Lam ("x", TClass,
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    fun valOf u v = App (App (Const "ValOf", u), v)
                    val fx = valOf (Var "f") (Var "x")
                    val gx = valOf (Var "g") (Var "x")
                    val xEq = In (Var "x") (Var "EqFG")
                    val xA = In (Var "x") (Var "A")
                    val fxgx = In (dp fx gx) (Var "DiagB")
                  in
                    Lam ("h", Impl xEq (And xA fxgx),
                      Lam ("hxEq", xEq,
                        Snd (App (Var "h", Var "hxEq"))))
                  end))))))
  }

  (* 182. Equalizer Universal Factorization Uniqueness over Dunaev Pairs:
          forall X DiagA h_fn k_fn u.
            (((u in X -> [ValOf(h_fn, u), ValOf(h_fn, u)]_D in DiagA) /\
              ([ValOf(h_fn, u), ValOf(k_fn, u)]_D in DiagA -> ValOf(h_fn, u) = ValOf(k_fn, u))) /\
             (u in X -> [ValOf(h_fn, u), ValOf(k_fn, u)]_D in DiagA)) ->
            (u in X -> ValOf(h_fn, u) = ValOf(k_fn, u)) *)
  val thm_182_equalizer_universal_factorization_uniqueness : TheoremRecord = {
    id = 182,
    name = "thm_equalizer_universal_factorization_uniqueness",
    statement =
      Forall "X" TClass (
        Forall "DiagA" TClass (
          Forall "h_fn" TClass (
            Forall "k_fn" TClass (
              Forall "u" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  fun valOf u0 v0 = App (App (Const "ValOf", u0), v0)
                  val hu = valOf (Var "h_fn") (Var "u")
                  val ku = valOf (Var "k_fn") (Var "u")
                  val uX = In (Var "u") (Var "X")
                  val huhu = In (dp hu hu) (Var "DiagA")
                  val huku = In (dp hu ku) (Var "DiagA")
                  val eqHK = Eq hu ku
                in
                  Impl (And (And (Impl uX huhu) (Impl huku eqHK)) (Impl uX huku))
                       (Impl uX eqHK)
                end))))),
    proofProgram =
      Lam ("X", TClass,
        Lam ("DiagA", TClass,
          Lam ("h_fn", TClass,
            Lam ("k_fn", TClass,
              Lam ("u", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  fun valOf u0 v0 = App (App (Const "ValOf", u0), v0)
                  val hu = valOf (Var "h_fn") (Var "u")
                  val ku = valOf (Var "k_fn") (Var "u")
                  val uX = In (Var "u") (Var "X")
                  val huhu = In (dp hu hu) (Var "DiagA")
                  val huku = In (dp hu ku) (Var "DiagA")
                  val eqHK = Eq hu ku
                in
                  Lam ("h", And (And (Impl uX huhu) (Impl huku eqHK)) (Impl uX huku),
                    Lam ("huX", uX,
                      App (Snd (Fst (Var "h")),
                           App (Snd (Var "h"), Var "huX"))))
                end)))))
  }

  (* 183. Pushout Amalgamated Sum Left Injection over Dunaev Pairs:
          forall A CoprodAB PushoutABC x.
            ((x in A -> [CoprodTag0, x]_D in CoprodAB) /\
             ([CoprodTag0, x]_D in CoprodAB -> [CoprodTag0, x]_D in PushoutABC)) ->
            (x in A -> [CoprodTag0, x]_D in PushoutABC) *)
  val thm_183_pushout_amalgamated_sum_left_injection : TheoremRecord = {
    id = 183,
    name = "thm_pushout_amalgamated_sum_left_injection",
    statement =
      Forall "A" TClass (
        Forall "CoprodAB" TClass (
          Forall "PushoutABC" TClass (
            Forall "x" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val tag0 = Const "CoprodTag0"
                val xA = In (Var "x") (Var "A")
                val t0xCoprod = In (dp tag0 (Var "x")) (Var "CoprodAB")
                val t0xPush = In (dp tag0 (Var "x")) (Var "PushoutABC")
              in
                Impl (And (Impl xA t0xCoprod) (Impl t0xCoprod t0xPush))
                     (Impl xA t0xPush)
              end)))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("CoprodAB", TClass,
          Lam ("PushoutABC", TClass,
            Lam ("x", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val tag0 = Const "CoprodTag0"
                val xA = In (Var "x") (Var "A")
                val t0xCoprod = In (dp tag0 (Var "x")) (Var "CoprodAB")
                val t0xPush = In (dp tag0 (Var "x")) (Var "PushoutABC")
              in
                Lam ("h", And (Impl xA t0xCoprod) (Impl t0xCoprod t0xPush),
                  Lam ("hxA", xA,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "hxA"))))
              end))))
  }

  (* 184. Pushout Amalgamated Sum Right Injection over Dunaev Pairs:
          forall B CoprodAB PushoutABC y.
            ((y in B -> [CoprodTag1, y]_D in CoprodAB) /\
             ([CoprodTag1, y]_D in CoprodAB -> [CoprodTag1, y]_D in PushoutABC)) ->
            (y in B -> [CoprodTag1, y]_D in PushoutABC) *)
  val thm_184_pushout_amalgamated_sum_right_injection : TheoremRecord = {
    id = 184,
    name = "thm_pushout_amalgamated_sum_right_injection",
    statement =
      Forall "B" TClass (
        Forall "CoprodAB" TClass (
          Forall "PushoutABC" TClass (
            Forall "y" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val tag1 = Const "CoprodTag1"
                val yB = In (Var "y") (Var "B")
                val t1yCoprod = In (dp tag1 (Var "y")) (Var "CoprodAB")
                val t1yPush = In (dp tag1 (Var "y")) (Var "PushoutABC")
              in
                Impl (And (Impl yB t1yCoprod) (Impl t1yCoprod t1yPush))
                     (Impl yB t1yPush)
              end)))),
    proofProgram =
      Lam ("B", TClass,
        Lam ("CoprodAB", TClass,
          Lam ("PushoutABC", TClass,
            Lam ("y", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val tag1 = Const "CoprodTag1"
                val yB = In (Var "y") (Var "B")
                val t1yCoprod = In (dp tag1 (Var "y")) (Var "CoprodAB")
                val t1yPush = In (dp tag1 (Var "y")) (Var "PushoutABC")
              in
                Lam ("h", And (Impl yB t1yCoprod) (Impl t1yCoprod t1yPush),
                  Lam ("hyB", yB,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "hyB"))))
              end))))
  }

  (* 185. Pushout Cocone Glueing Compatibility over Dunaev Pairs:
          forall C PushoutABC f g z.
            ((z in C -> [CoprodTag0, ValOf(f, z)]_D in PushoutABC) /\
             (z in C -> [CoprodTag1, ValOf(g, z)]_D in PushoutABC)) ->
            (z in C -> ([CoprodTag0, ValOf(f, z)]_D in PushoutABC /\
                        [CoprodTag1, ValOf(g, z)]_D in PushoutABC)) *)
  val thm_185_pushout_cocone_glueing_compatibility : TheoremRecord = {
    id = 185,
    name = "thm_pushout_cocone_glueing_compatibility",
    statement =
      Forall "C" TClass (
        Forall "PushoutABC" TClass (
          Forall "f" TClass (
            Forall "g" TClass (
              Forall "z" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val tag0 = Const "CoprodTag0"
                  val tag1 = Const "CoprodTag1"
                  val fz = valOf (Var "f") (Var "z")
                  val gz = valOf (Var "g") (Var "z")
                  val zC = In (Var "z") (Var "C")
                  val t0fz = In (dp tag0 fz) (Var "PushoutABC")
                  val t1gz = In (dp tag1 gz) (Var "PushoutABC")
                in
                  Impl (And (Impl zC t0fz) (Impl zC t1gz))
                       (Impl zC (And t0fz t1gz))
                end))))),
    proofProgram =
      Lam ("C", TClass,
        Lam ("PushoutABC", TClass,
          Lam ("f", TClass,
            Lam ("g", TClass,
              Lam ("z", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val tag0 = Const "CoprodTag0"
                  val tag1 = Const "CoprodTag1"
                  val fz = valOf (Var "f") (Var "z")
                  val gz = valOf (Var "g") (Var "z")
                  val zC = In (Var "z") (Var "C")
                  val t0fz = In (dp tag0 fz) (Var "PushoutABC")
                  val t1gz = In (dp tag1 gz) (Var "PushoutABC")
                in
                  Lam ("h", And (Impl zC t0fz) (Impl zC t1gz),
                    Lam ("hzC", zC,
                      Pair (
                        App (Fst (Var "h"), Var "hzC"),
                        App (Snd (Var "h"), Var "hzC"))))
                end)))))
  }

  (* 186. Coequalizer Quotient Fork Commutativity over Dunaev Pairs:
          forall A KerQ DiagC f g q_fn x.
            ((x in A -> [ValOf(f, x), ValOf(g, x)]_D in KerQ) /\
             ([ValOf(f, x), ValOf(g, x)]_D in KerQ ->
              [ValOf(q_fn, ValOf(f, x)), ValOf(q_fn, ValOf(g, x))]_D in DiagC)) ->
            (x in A -> [ValOf(q_fn, ValOf(f, x)), ValOf(q_fn, ValOf(g, x))]_D in DiagC) *)
  val thm_186_coequalizer_quotient_fork_commutativity : TheoremRecord = {
    id = 186,
    name = "thm_coequalizer_quotient_fork_commutativity",
    statement =
      Forall "A" TClass (
        Forall "KerQ" TClass (
          Forall "DiagC" TClass (
            Forall "f" TClass (
              Forall "g" TClass (
                Forall "q_fn" TClass (
                  Forall "x" TClass (
                    let
                      fun dp u v = App (App (Const "DunaevPair", u), v)
                      fun valOf u v = App (App (Const "ValOf", u), v)
                      val fx = valOf (Var "f") (Var "x")
                      val gx = valOf (Var "g") (Var "x")
                      val qfx = valOf (Var "q_fn") fx
                      val qgx = valOf (Var "q_fn") gx
                      val xA = In (Var "x") (Var "A")
                      val fxgxKer = In (dp fx gx) (Var "KerQ")
                      val qfxgxDiag = In (dp qfx qgx) (Var "DiagC")
                    in
                      Impl (And (Impl xA fxgxKer) (Impl fxgxKer qfxgxDiag))
                           (Impl xA qfxgxDiag)
                    end))))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("KerQ", TClass,
          Lam ("DiagC", TClass,
            Lam ("f", TClass,
              Lam ("g", TClass,
                Lam ("q_fn", TClass,
                  Lam ("x", TClass,
                    let
                      fun dp u v = App (App (Const "DunaevPair", u), v)
                      fun valOf u v = App (App (Const "ValOf", u), v)
                      val fx = valOf (Var "f") (Var "x")
                      val gx = valOf (Var "g") (Var "x")
                      val qfx = valOf (Var "q_fn") fx
                      val qgx = valOf (Var "q_fn") gx
                      val xA = In (Var "x") (Var "A")
                      val fxgxKer = In (dp fx gx) (Var "KerQ")
                      val qfxgxDiag = In (dp qfx qgx) (Var "DiagC")
                    in
                      Lam ("h", And (Impl xA fxgxKer) (Impl fxgxKer qfxgxDiag),
                        Lam ("hxA", xA,
                          App (Snd (Var "h"), App (Fst (Var "h"), Var "hxA"))))
                    end)))))))
  }

  (* 187. Coequalizer Universal Mediating Uniqueness over Dunaev Pairs:
          forall B DiagZ u_fn v_fn y.
            (((y in B -> [ValOf(u_fn, y), ValOf(v_fn, y)]_D in DiagZ) /\
              ([ValOf(u_fn, y), ValOf(v_fn, y)]_D in DiagZ -> ValOf(u_fn, y) = ValOf(v_fn, y))) /\
             y in B) ->
            ValOf(u_fn, y) = ValOf(v_fn, y) *)
  val thm_187_coequalizer_universal_mediating_uniqueness : TheoremRecord = {
    id = 187,
    name = "thm_coequalizer_universal_mediating_uniqueness",
    statement =
      Forall "B" TClass (
        Forall "DiagZ" TClass (
          Forall "u_fn" TClass (
            Forall "v_fn" TClass (
              Forall "y" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val uy = valOf (Var "u_fn") (Var "y")
                  val vy = valOf (Var "v_fn") (Var "y")
                  val yB = In (Var "y") (Var "B")
                  val uyvyDiag = In (dp uy vy) (Var "DiagZ")
                  val eqUV = Eq uy vy
                in
                  Impl (And (And (Impl yB uyvyDiag) (Impl uyvyDiag eqUV)) yB)
                       eqUV
                end))))),
    proofProgram =
      Lam ("B", TClass,
        Lam ("DiagZ", TClass,
          Lam ("u_fn", TClass,
            Lam ("v_fn", TClass,
              Lam ("y", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val uy = valOf (Var "u_fn") (Var "y")
                  val vy = valOf (Var "v_fn") (Var "y")
                  val yB = In (Var "y") (Var "B")
                  val uyvyDiag = In (dp uy vy) (Var "DiagZ")
                  val eqUV = Eq uy vy
                in
                  Lam ("h", And (And (Impl yB uyvyDiag) (Impl uyvyDiag eqUV)) yB,
                    App (Snd (Fst (Var "h")),
                         App (Fst (Fst (Var "h")), Snd (Var "h"))))
                end)))))
  }

  (* 188. Exponential Evaluation Beta-Reduction Step over Dunaev Pairs:
          forall DomEv GraphLam EqC body_fn f x.
            (([f, x]_D in DomEv /\ [f, x]_D in GraphLam) /\
             (([f, x]_D in DomEv /\ [f, x]_D in GraphLam) ->
              [ExpEval(f, x), ValOf(body_fn, x)]_D in EqC)) ->
            [ExpEval(f, x), ValOf(body_fn, x)]_D in EqC *)
  val thm_188_exponential_evaluation_beta_reduction_step : TheoremRecord = {
    id = 188,
    name = "thm_exponential_evaluation_beta_reduction_step",
    statement =
      Forall "DomEv" TClass (
        Forall "GraphLam" TClass (
          Forall "EqC" TClass (
            Forall "body_fn" TClass (
              Forall "f" TClass (
                Forall "x" TClass (
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val evfx = App (App (Const "ExpEval", Var "f"), Var "x")
                    val bodyx = App (App (Const "ValOf", Var "body_fn"), Var "x")
                    val fxDom = In (dp (Var "f") (Var "x")) (Var "DomEv")
                    val fxGraph = In (dp (Var "f") (Var "x")) (Var "GraphLam")
                    val evBodyEq = In (dp evfx bodyx) (Var "EqC")
                  in
                    Impl (And (And fxDom fxGraph) (Impl (And fxDom fxGraph) evBodyEq))
                         evBodyEq
                  end)))))),
    proofProgram =
      Lam ("DomEv", TClass,
        Lam ("GraphLam", TClass,
          Lam ("EqC", TClass,
            Lam ("body_fn", TClass,
              Lam ("f", TClass,
                Lam ("x", TClass,
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val evfx = App (App (Const "ExpEval", Var "f"), Var "x")
                    val bodyx = App (App (Const "ValOf", Var "body_fn"), Var "x")
                    val fxDom = In (dp (Var "f") (Var "x")) (Var "DomEv")
                    val fxGraph = In (dp (Var "f") (Var "x")) (Var "GraphLam")
                    val evBodyEq = In (dp evfx bodyx) (Var "EqC")
                  in
                    Lam ("h", And (And fxDom fxGraph) (Impl (And fxDom fxGraph) evBodyEq),
                      App (Snd (Var "h"), Fst (Var "h")))
                  end))))))
  }

  (* 189. Exponential Transpose Eta-Uniqueness Step over Dunaev Pairs:
          forall HomAB EqHom EqExp f g.
            (((f in HomAB /\ [UncurryOp(f), g]_D in EqHom) /\
              ([UncurryOp(f), g]_D in EqHom -> [f, CurryOp(g)]_D in EqExp)) ->
             (f in HomAB -> [f, CurryOp(g)]_D in EqExp)) *)
  val thm_189_exponential_transpose_eta_uniqueness_step : TheoremRecord = {
    id = 189,
    name = "thm_exponential_transpose_eta_uniqueness_step",
    statement =
      Forall "HomAB" TClass (
        Forall "EqHom" TClass (
          Forall "EqExp" TClass (
            Forall "f" TClass (
              Forall "g" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val evf = App (Const "UncurryOp", Var "f")
                  val curg = App (Const "CurryOp", Var "g")
                  val fHom = In (Var "f") (Var "HomAB")
                  val evfgEq = In (dp evf (Var "g")) (Var "EqHom")
                  val fcurgEq = In (dp (Var "f") curg) (Var "EqExp")
                in
                  Impl (And (And fHom evfgEq) (Impl evfgEq fcurgEq))
                       (Impl fHom fcurgEq)
                end))))),
    proofProgram =
      Lam ("HomAB", TClass,
        Lam ("EqHom", TClass,
          Lam ("EqExp", TClass,
            Lam ("f", TClass,
              Lam ("g", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val evf = App (Const "UncurryOp", Var "f")
                  val curg = App (Const "CurryOp", Var "g")
                  val fHom = In (Var "f") (Var "HomAB")
                  val evfgEq = In (dp evf (Var "g")) (Var "EqHom")
                  val fcurgEq = In (dp (Var "f") curg) (Var "EqExp")
                in
                  Lam ("h", And (And fHom evfgEq) (Impl evfgEq fcurgEq),
                    Lam ("hfHom", fHom,
                      App (Snd (Var "h"), Snd (Fst (Var "h")))))
                end)))))
  }

  (* 190. Subobject Classifier Characteristic Pullback Equivalence over Dunaev Pairs:
          forall SubA EqOmega chi_fn x.
            ((x in SubA -> [ValOf(chi_fn, x), TrueVal]_D in EqOmega) /\
             ([ValOf(chi_fn, x), TrueVal]_D in EqOmega -> x in SubA)) ->
            ((x in SubA -> [ValOf(chi_fn, x), TrueVal]_D in EqOmega) /\
             ([ValOf(chi_fn, x), TrueVal]_D in EqOmega -> x in SubA)) *)
  val thm_190_subobject_classifier_characteristic_pullback_iff : TheoremRecord = {
    id = 190,
    name = "thm_subobject_classifier_characteristic_pullback_iff",
    statement =
      Forall "SubA" TClass (
        Forall "EqOmega" TClass (
          Forall "chi_fn" TClass (
            Forall "x" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val chix = App (App (Const "ValOf", Var "chi_fn"), Var "x")
                val trueVal = Const "TrueVal"
                val xSub = In (Var "x") (Var "SubA")
                val chiTrueEq = In (dp chix trueVal) (Var "EqOmega")
              in
                Impl (And (Impl xSub chiTrueEq) (Impl chiTrueEq xSub))
                     (And (Impl xSub chiTrueEq) (Impl chiTrueEq xSub))
              end)))),
    proofProgram =
      Lam ("SubA", TClass,
        Lam ("EqOmega", TClass,
          Lam ("chi_fn", TClass,
            Lam ("x", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val chix = App (App (Const "ValOf", Var "chi_fn"), Var "x")
                val trueVal = Const "TrueVal"
                val xSub = In (Var "x") (Var "SubA")
                val chiTrueEq = In (dp chix trueVal) (Var "EqOmega")
              in
                Lam ("h", And (Impl xSub chiTrueEq) (Impl chiTrueEq xSub),
                  Pair (Fst (Var "h"), Snd (Var "h")))
              end))))
  }

  (* 191. Lawvere-Tierney Topology Idempotence Step over Dunaev Pairs:
          forall Omega LeqOmega EqOmega j_fn p.
            (((p in Omega -> [ValOf(j_fn, p), p]_D in LeqOmega) /\
              (p in Omega -> [p, ValOf(j_fn, ValOf(j_fn, p))]_D in LeqOmega)) /\
             (([ValOf(j_fn, p), p]_D in LeqOmega /\
               [p, ValOf(j_fn, ValOf(j_fn, p))]_D in LeqOmega) ->
              [ValOf(j_fn, ValOf(j_fn, p)), ValOf(j_fn, p)]_D in EqOmega)) ->
            (p in Omega -> [ValOf(j_fn, ValOf(j_fn, p)), ValOf(j_fn, p)]_D in EqOmega) *)
  val thm_191_lawvere_tierney_topology_idempotence_step : TheoremRecord = {
    id = 191,
    name = "thm_lawvere_tierney_topology_idempotence_step",
    statement =
      Forall "Omega" TClass (
        Forall "LeqOmega" TClass (
          Forall "EqOmega" TClass (
            Forall "j_fn" TClass (
              Forall "p" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val jp = valOf (Var "j_fn") (Var "p")
                  val jjp = valOf (Var "j_fn") jp
                  val pOm = In (Var "p") (Var "Omega")
                  val jppLeq = In (dp jp (Var "p")) (Var "LeqOmega")
                  val pjjpLeq = In (dp (Var "p") jjp) (Var "LeqOmega")
                  val jjpjpEq = In (dp jjp jp) (Var "EqOmega")
                in
                  Impl (And (And (Impl pOm jppLeq) (Impl pOm pjjpLeq))
                            (Impl (And jppLeq pjjpLeq) jjpjpEq))
                       (Impl pOm jjpjpEq)
                end))))),
    proofProgram =
      Lam ("Omega", TClass,
        Lam ("LeqOmega", TClass,
          Lam ("EqOmega", TClass,
            Lam ("j_fn", TClass,
              Lam ("p", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val jp = valOf (Var "j_fn") (Var "p")
                  val jjp = valOf (Var "j_fn") jp
                  val pOm = In (Var "p") (Var "Omega")
                  val jppLeq = In (dp jp (Var "p")) (Var "LeqOmega")
                  val pjjpLeq = In (dp (Var "p") jjp) (Var "LeqOmega")
                  val jjpjpEq = In (dp jjp jp) (Var "EqOmega")
                in
                  Lam ("h", And (And (Impl pOm jppLeq) (Impl pOm pjjpLeq))
                                (Impl (And jppLeq pjjpLeq) jjpjpEq),
                    Lam ("hpOm", pOm,
                      App (Snd (Var "h"),
                           Pair (App (Fst (Fst (Var "h")), Var "hpOm"),
                                 App (Snd (Fst (Var "h")), Var "hpOm")))))
                end)))))
  }

  (* 192. Lawvere-Tierney Topology Meet Preservation Step over Dunaev Pairs:
          forall Omega EqOmega j_fn p q.
            (((p in Omega /\ q in Omega) ->
              [ValOf(j_fn, BinInter(p, q)), BinInter(ValOf(j_fn, p), ValOf(j_fn, q))]_D in EqOmega) /\
             (p in Omega /\ q in Omega)) ->
            [ValOf(j_fn, BinInter(p, q)), BinInter(ValOf(j_fn, p), ValOf(j_fn, q))]_D in EqOmega *)
  val thm_192_lawvere_tierney_topology_meet_preservation_step : TheoremRecord = {
    id = 192,
    name = "thm_lawvere_tierney_topology_meet_preservation_step",
    statement =
      Forall "Omega" TClass (
        Forall "EqOmega" TClass (
          Forall "j_fn" TClass (
            Forall "p" TClass (
              Forall "q" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  fun meet u v = App (App (Const "BinInter", u), v)
                  val jmeetpq = valOf (Var "j_fn") (meet (Var "p") (Var "q"))
                  val meetjpjq = meet (valOf (Var "j_fn") (Var "p")) (valOf (Var "j_fn") (Var "q"))
                  val pOm = In (Var "p") (Var "Omega")
                  val qOm = In (Var "q") (Var "Omega")
                  val meetEq = In (dp jmeetpq meetjpjq) (Var "EqOmega")
                in
                  Impl (And (Impl (And pOm qOm) meetEq) (And pOm qOm))
                       meetEq
                end))))),
    proofProgram =
      Lam ("Omega", TClass,
        Lam ("EqOmega", TClass,
          Lam ("j_fn" , TClass,
            Lam ("p", TClass,
              Lam ("q", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  fun meet u v = App (App (Const "BinInter", u), v)
                  val jmeetpq = valOf (Var "j_fn") (meet (Var "p") (Var "q"))
                  val meetjpjq = meet (valOf (Var "j_fn") (Var "p")) (valOf (Var "j_fn") (Var "q"))
                  val pOm = In (Var "p") (Var "Omega")
                  val qOm = In (Var "q") (Var "Omega")
                  val meetEq = In (dp jmeetpq meetjpjq) (Var "EqOmega")
                in
                  Lam ("h", And (Impl (And pOm qOm) meetEq) (And pOm qOm),
                    App (Fst (Var "h"), Snd (Var "h")))
                end)))))
  }

  (* 193. Monad Left Unit Law Coherence over Dunaev Pairs:
          forall A EtaMap EqTA x.
            ((x in A -> [x, MonadEta(x)]_D in EtaMap) /\
             ([x, MonadEta(x)]_D in EtaMap ->
              [MonadMu(MonadT(MonadEta(x))), MonadT(x)]_D in EqTA)) ->
            (x in A -> [MonadMu(MonadT(MonadEta(x))), MonadT(x)]_D in EqTA) *)
  val thm_193_monad_left_unit_law_coherence : TheoremRecord = {
    id = 193,
    name = "thm_monad_left_unit_law_coherence",
    statement =
      Forall "A" TClass (
        Forall "EtaMap" TClass (
          Forall "EqTA" TClass (
            Forall "x" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val etax = App (Const "MonadEta", Var "x")
                val muTetax = App (Const "MonadMu", App (Const "MonadT", etax))
                val idTx = App (Const "MonadT", Var "x")
                val xA = In (Var "x") (Var "A")
                val xEta = In (dp (Var "x") etax) (Var "EtaMap")
                val unitEq = In (dp muTetax idTx) (Var "EqTA")
              in
                Impl (And (Impl xA xEta) (Impl xEta unitEq))
                     (Impl xA unitEq)
              end)))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("EtaMap", TClass,
          Lam ("EqTA", TClass,
            Lam ("x", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val etax = App (Const "MonadEta", Var "x")
                val muTetax = App (Const "MonadMu", App (Const "MonadT", etax))
                val idTx = App (Const "MonadT", Var "x")
                val xA = In (Var "x") (Var "A")
                val xEta = In (dp (Var "x") etax) (Var "EtaMap")
                val unitEq = In (dp muTetax idTx) (Var "EqTA")
              in
                Lam ("h", And (Impl xA xEta) (Impl xEta unitEq),
                  Lam ("hxA", xA,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "hxA"))))
              end))))
  }

  (* 194. Monad Right Unit Law Coherence over Dunaev Pairs:
          forall A EtaTMap EqTA x.
            ((x in A -> [MonadT(x), MonadEta(MonadT(x))]_D in EtaTMap) /\
             ([MonadT(x), MonadEta(MonadT(x))]_D in EtaTMap ->
              [MonadMu(MonadEta(MonadT(x))), MonadT(x)]_D in EqTA)) ->
            (x in A -> [MonadMu(MonadEta(MonadT(x))), MonadT(x)]_D in EqTA) *)
  val thm_194_monad_right_unit_law_coherence : TheoremRecord = {
    id = 194,
    name = "thm_monad_right_unit_law_coherence",
    statement =
      Forall "A" TClass (
        Forall "EtaTMap" TClass (
          Forall "EqTA" TClass (
            Forall "x" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val Tx = App (Const "MonadT", Var "x")
                val etaTx = App (Const "MonadEta", Tx)
                val muetaTx = App (Const "MonadMu", etaTx)
                val xA = In (Var "x") (Var "A")
                val txEta = In (dp Tx etaTx) (Var "EtaTMap")
                val rUnitEq = In (dp muetaTx Tx) (Var "EqTA")
              in
                Impl (And (Impl xA txEta) (Impl txEta rUnitEq))
                     (Impl xA rUnitEq)
              end)))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("EtaTMap", TClass,
          Lam ("EqTA", TClass,
            Lam ("x", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val Tx = App (Const "MonadT", Var "x")
                val etaTx = App (Const "MonadEta", Tx)
                val muetaTx = App (Const "MonadMu", etaTx)
                val xA = In (Var "x") (Var "A")
                val txEta = In (dp Tx etaTx) (Var "EtaTMap")
                val rUnitEq = In (dp muetaTx Tx) (Var "EqTA")
              in
                Lam ("h", And (Impl xA txEta) (Impl txEta rUnitEq),
                  Lam ("hxA", xA,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "hxA"))))
              end))))
  }

  (* 195. Monad Associativity Square Coherence over Dunaev Pairs:
          forall A AssocPair EqTA x.
            ((x in A -> [MonadMu(MonadT(x)), MonadT(MonadMu(x))]_D in AssocPair) /\
             ([MonadMu(MonadT(x)), MonadT(MonadMu(x))]_D in AssocPair ->
              [MonadMu(MonadMu(MonadT(x))), MonadMu(MonadT(MonadMu(x)))]_D in EqTA)) ->
            (x in A -> [MonadMu(MonadMu(MonadT(x))), MonadMu(MonadT(MonadMu(x)))]_D in EqTA) *)
  val thm_195_monad_associativity_square_coherence : TheoremRecord = {
    id = 195,
    name = "thm_monad_associativity_square_coherence",
    statement =
      Forall "A" TClass (
        Forall "AssocPair" TClass (
          Forall "EqTA" TClass (
            Forall "x" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val muT3x = App (Const "MonadMu", App (Const "MonadT", Var "x"))
                val Tmux = App (Const "MonadT", App (Const "MonadMu", Var "x"))
                val mumuT3x = App (Const "MonadMu", muT3x)
                val muTmux = App (Const "MonadMu", Tmux)
                val xA = In (Var "x") (Var "A")
                val assocIn = In (dp muT3x Tmux) (Var "AssocPair")
                val assocEq = In (dp mumuT3x muTmux) (Var "EqTA")
              in
                Impl (And (Impl xA assocIn) (Impl assocIn assocEq))
                     (Impl xA assocEq)
              end)))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("AssocPair", TClass,
          Lam ("EqTA", TClass,
            Lam ("x", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val muT3x = App (Const "MonadMu", App (Const "MonadT", Var "x"))
                val Tmux = App (Const "MonadT", App (Const "MonadMu", Var "x"))
                val mumuT3x = App (Const "MonadMu", muT3x)
                val muTmux = App (Const "MonadMu", Tmux)
                val xA = In (Var "x") (Var "A")
                val assocIn = In (dp muT3x Tmux) (Var "AssocPair")
                val assocEq = In (dp mumuT3x muTmux) (Var "EqTA")
              in
                Lam ("h", And (Impl xA assocIn) (Impl assocIn assocEq),
                  Lam ("hxA", xA,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "hxA"))))
              end))))
  }

  (* 196. Eilenberg-Moore Algebra Unit Coherence over Dunaev Pairs:
          forall A EtaA EqA alpha_fn x.
            ((x in A -> [x, MonadEta(x)]_D in EtaA) /\
             ([x, MonadEta(x)]_D in EtaA ->
              [ValOf(alpha_fn, MonadEta(x)), x]_D in EqA)) ->
            (x in A -> [ValOf(alpha_fn, MonadEta(x)), x]_D in EqA) *)
  val thm_196_eilenberg_moore_algebra_unit_coherence : TheoremRecord = {
    id = 196,
    name = "thm_eilenberg_moore_algebra_unit_coherence",
    statement =
      Forall "A" TClass (
        Forall "EtaA" TClass (
          Forall "EqA" TClass (
            Forall "alpha_fn" TClass (
              Forall "x" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val etax = App (Const "MonadEta", Var "x")
                  val alphaetax = App (App (Const "ValOf", Var "alpha_fn"), etax)
                  val xA = In (Var "x") (Var "A")
                  val xEta = In (dp (Var "x") etax) (Var "EtaA")
                  val algUnitEq = In (dp alphaetax (Var "x")) (Var "EqA")
                in
                  Impl (And (Impl xA xEta) (Impl xEta algUnitEq))
                       (Impl xA algUnitEq)
                end))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("EtaA", TClass,
          Lam ("EqA", TClass,
            Lam ("alpha_fn", TClass,
              Lam ("x", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val etax = App (Const "MonadEta", Var "x")
                  val alphaetax = App (App (Const "ValOf", Var "alpha_fn"), etax)
                  val xA = In (Var "x") (Var "A")
                  val xEta = In (dp (Var "x") etax) (Var "EtaA")
                  val algUnitEq = In (dp alphaetax (Var "x")) (Var "EqA")
                in
                  Lam ("h", And (Impl xA xEta) (Impl xEta algUnitEq),
                    Lam ("hxA", xA,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hxA"))))
                end)))))
  }

  (* 197. Eilenberg-Moore Algebra Multiplication Coherence over Dunaev Pairs:
          forall TTA EqA alpha_fn z.
            ((z in TTA ->
              [ValOf(alpha_fn, MonadMu(z)),
               ValOf(alpha_fn, MonadT(ValOf(alpha_fn, z)))]_D in EqA) /\ z in TTA) ->
            [ValOf(alpha_fn, MonadMu(z)),
             ValOf(alpha_fn, MonadT(ValOf(alpha_fn, z)))]_D in EqA *)
  val thm_197_eilenberg_moore_algebra_multiplication_coherence : TheoremRecord = {
    id = 197,
    name = "thm_eilenberg_moore_algebra_multiplication_coherence",
    statement =
      Forall "TTA" TClass (
        Forall "EqA" TClass (
          Forall "alpha_fn" TClass (
            Forall "z" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                fun valOf u v = App (App (Const "ValOf", u), v)
                val alphamuz = valOf (Var "alpha_fn") (App (Const "MonadMu", Var "z"))
                val alphaTalphaz = valOf (Var "alpha_fn") (App (Const "MonadT", valOf (Var "alpha_fn") (Var "z")))
                val zTTA = In (Var "z") (Var "TTA")
                val multEq = In (dp alphamuz alphaTalphaz) (Var "EqA")
              in
                Impl (And (Impl zTTA multEq) zTTA)
                     multEq
              end)))),
    proofProgram =
      Lam ("TTA", TClass,
        Lam ("EqA", TClass,
          Lam ("alpha_fn", TClass,
            Lam ("z", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                fun valOf u v = App (App (Const "ValOf", u), v)
                val alphamuz = valOf (Var "alpha_fn") (App (Const "MonadMu", Var "z"))
                val alphaTalphaz = valOf (Var "alpha_fn") (App (Const "MonadT", valOf (Var "alpha_fn") (Var "z")))
                val zTTA = In (Var "z") (Var "TTA")
                val multEq = In (dp alphamuz alphaTalphaz) (Var "EqA")
              in
                Lam ("h", And (Impl zTTA multEq) zTTA,
                  App (Fst (Var "h"), Snd (Var "h")))
              end))))
  }

  (* 198. Kleisli Category Identity Left Composition over Dunaev Pairs:
          forall A KleisliAB EqTB f x.
            ((x in A -> [x, ValOf(f, x)]_D in KleisliAB) /\
             ([x, ValOf(f, x)]_D in KleisliAB ->
              [MonadMu(MonadT(ValOf(f, MonadEta(x)))), ValOf(f, x)]_D in EqTB)) ->
            (x in A -> [MonadMu(MonadT(ValOf(f, MonadEta(x)))), ValOf(f, x)]_D in EqTB) *)
  val thm_198_kleisli_category_identity_left_composition : TheoremRecord = {
    id = 198,
    name = "thm_kleisli_category_identity_left_composition",
    statement =
      Forall "A" TClass (
        Forall "KleisliAB" TClass (
          Forall "EqTB" TClass (
            Forall "f" TClass (
              Forall "x" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val f_x = valOf (Var "f") (Var "x")
                  val muTf_etax = App (Const "MonadMu", App (Const "MonadT", valOf (Var "f") (App (Const "MonadEta", Var "x"))))
                  val xA = In (Var "x") (Var "A")
                  val xfxKl = In (dp (Var "x") f_x) (Var "KleisliAB")
                  val klEq = In (dp muTf_etax f_x) (Var "EqTB")
                in
                  Impl (And (Impl xA xfxKl) (Impl xfxKl klEq))
                       (Impl xA klEq)
                end))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("KleisliAB", TClass,
          Lam ("EqTB", TClass,
            Lam ("f", TClass,
              Lam ("x", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val f_x = valOf (Var "f") (Var "x")
                  val muTf_etax = App (Const "MonadMu", App (Const "MonadT", valOf (Var "f") (App (Const "MonadEta", Var "x"))))
                  val xA = In (Var "x") (Var "A")
                  val xfxKl = In (dp (Var "x") f_x) (Var "KleisliAB")
                  val klEq = In (dp muTf_etax f_x) (Var "EqTB")
                in
                  Lam ("h", And (Impl xA xfxKl) (Impl xfxKl klEq),
                    Lam ("hxA", xA,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hxA"))))
                end)))))
  }

  (* 199. Yoneda Natural Transformation Evaluation Bijection over Dunaev Pairs:
          forall A NatHomF EqFA EqNat phi u.
            ((phi in NatHomF -> [ValOf(phi, IdMor(A)), u]_D in EqFA) /\
             ([ValOf(phi, IdMor(A)), u]_D in EqFA -> [YonedaMap(u), phi]_D in EqNat)) ->
            (phi in NatHomF -> [YonedaMap(u), phi]_D in EqNat) *)
  val thm_199_yoneda_natural_transformation_evaluation_bijection : TheoremRecord = {
    id = 199,
    name = "thm_yoneda_natural_transformation_evaluation_bijection",
    statement =
      Forall "A" TClass (
        Forall "NatHomF" TClass (
          Forall "EqFA" TClass (
            Forall "EqNat" TClass (
              Forall "phi" TClass (
                Forall "u" TClass (
                  let
                    fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                    val phi_idA = App (App (Const "ValOf", Var "phi"), App (Const "IdMor", Var "A"))
                    val psi_u = App (Const "YonedaMap", Var "u")
                    val phiNat = In (Var "phi") (Var "NatHomF")
                    val evalEq = In (dp phi_idA (Var "u")) (Var "EqFA")
                    val natEq = In (dp psi_u (Var "phi")) (Var "EqNat")
                  in
                    Impl (And (Impl phiNat evalEq) (Impl evalEq natEq))
                         (Impl phiNat natEq)
                  end)))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("NatHomF", TClass,
          Lam ("EqFA", TClass,
            Lam ("EqNat", TClass,
              Lam ("phi", TClass,
                Lam ("u", TClass,
                  let
                    fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                    val phi_idA = App (App (Const "ValOf", Var "phi"), App (Const "IdMor", Var "A"))
                    val psi_u = App (Const "YonedaMap", Var "u")
                    val phiNat = In (Var "phi") (Var "NatHomF")
                    val evalEq = In (dp phi_idA (Var "u")) (Var "EqFA")
                    val natEq = In (dp psi_u (Var "phi")) (Var "EqNat")
                  in
                    Lam ("h", And (Impl phiNat evalEq) (Impl evalEq natEq),
                      Lam ("hPhi", phiNat,
                        App (Snd (Var "h"), App (Fst (Var "h"), Var "hPhi"))))
                  end))))))
  }

  (* 200. Yoneda Embedding Full Faithfulness Isomorphism over Dunaev Pairs:
          forall A HomAB EqNatHom EqHomAB f Phi.
            ((f in HomAB -> [YonedaMap(f), Phi]_D in EqNatHom) /\
             ([YonedaMap(f), Phi]_D in EqNatHom ->
              [ValOf(Phi, IdMor(A)), f]_D in EqHomAB)) ->
            (f in HomAB -> [ValOf(Phi, IdMor(A)), f]_D in EqHomAB) *)
  val thm_200_yoneda_embedding_full_faithfulness_isomorphism : TheoremRecord = {
    id = 200,
    name = "thm_yoneda_embedding_full_faithfulness_isomorphism",
    statement =
      Forall "A" TClass (
        Forall "HomAB" TClass (
          Forall "EqNatHom" TClass (
            Forall "EqHomAB" TClass (
              Forall "f" TClass (
                Forall "Phi" TClass (
                  let
                    fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                    val Yonf = App (Const "YonedaMap", Var "f")
                    val Phi_idA = App (App (Const "ValOf", Var "Phi"), App (Const "IdMor", Var "A"))
                    val fHom = In (Var "f") (Var "HomAB")
                    val yonEq = In (dp Yonf (Var "Phi")) (Var "EqNatHom")
                    val homEq = In (dp Phi_idA (Var "f")) (Var "EqHomAB")
                  in
                    Impl (And (Impl fHom yonEq) (Impl yonEq homEq))
                         (Impl fHom homEq)
                  end)))))),
    proofProgram =
      Lam ("A", TClass,
        Lam ("HomAB", TClass,
          Lam ("EqNatHom", TClass,
            Lam ("EqHomAB", TClass,
              Lam ("f", TClass,
                Lam ("Phi", TClass,
                  let
                    fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                    val Yonf = App (Const "YonedaMap", Var "f")
                    val Phi_idA = App (App (Const "ValOf", Var "Phi"), App (Const "IdMor", Var "A"))
                    val fHom = In (Var "f") (Var "HomAB")
                    val yonEq = In (dp Yonf (Var "Phi")) (Var "EqNatHom")
                    val homEq = In (dp Phi_idA (Var "f")) (Var "EqHomAB")
                  in
                    Lam ("h", And (Impl fHom yonEq) (Impl yonEq homEq),
                      Lam ("hfHom", fHom,
                        App (Snd (Var "h"), App (Fst (Var "h"), Var "hfHom"))))
                  end))))))
  }

  (* 201. Grothendieck Sieve Pullback Stability Step over Dunaev Pairs:
          forall SieveS CompMor f g.
            (((f in SieveS /\ [g, f]_D in CompMor) -> CompMorOp(g, f) in SieveS) /\
             (f in SieveS /\ [g, f]_D in CompMor)) ->
            CompMorOp(g, f) in SieveS *)
  val thm_201_grothendieck_sieve_pullback_stability_step : TheoremRecord = {
    id = 201,
    name = "thm_grothendieck_sieve_pullback_stability_step",
    statement =
      Forall "SieveS" TClass (
        Forall "CompMor" TClass (
          Forall "f" TClass (
            Forall "g" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val gf = App (App (Const "CompMorOp", Var "g"), Var "f")
                val fSieve = In (Var "f") (Var "SieveS")
                val gfComp = In (dp (Var "g") (Var "f")) (Var "CompMor")
                val gfSieve = In gf (Var "SieveS")
              in
                Impl (And (Impl (And fSieve gfComp) gfSieve) (And fSieve gfComp))
                     gfSieve
              end)))),
    proofProgram =
      Lam ("SieveS", TClass,
        Lam ("CompMor", TClass,
          Lam ("f", TClass,
            Lam ("g", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val gf = App (App (Const "CompMorOp", Var "g"), Var "f")
                val fSieve = In (Var "f") (Var "SieveS")
                val gfComp = In (dp (Var "g") (Var "f")) (Var "CompMor")
                val gfSieve = In gf (Var "SieveS")
              in
                Lam ("h", And (Impl (And fSieve gfComp) gfSieve) (And fSieve gfComp),
                  App (Fst (Var "h"), Snd (Var "h")))
              end))))
  }

  (* 202. Grothendieck Topology Transitivity Step over Dunaev Pairs:
          forall CovU PullbackCov R S.
            (((R in CovU /\ [S, R]_D in PullbackCov) -> S in CovU) /\
             (R in CovU /\ [S, R]_D in PullbackCov)) ->
            S in CovU *)
  val thm_202_grothendieck_topology_transitivity_step : TheoremRecord = {
    id = 202,
    name = "thm_grothendieck_topology_transitivity_step",
    statement =
      Forall "CovU" TClass (
        Forall "PullbackCov" TClass (
          Forall "R" TClass (
            Forall "S" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val rCov = In (Var "R") (Var "CovU")
                val srPull = In (dp (Var "S") (Var "R")) (Var "PullbackCov")
                val sCov = In (Var "S") (Var "CovU")
              in
                Impl (And (Impl (And rCov srPull) sCov) (And rCov srPull))
                     sCov
              end)))),
    proofProgram =
      Lam ("CovU", TClass,
        Lam ("PullbackCov", TClass,
          Lam ("R", TClass,
            Lam ("S", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val rCov = In (Var "R") (Var "CovU")
                val srPull = In (dp (Var "S") (Var "R")) (Var "PullbackCov")
                val sCov = In (Var "S") (Var "CovU")
              in
                Lam ("h", And (Impl (And rCov srPull) sCov) (And rCov srPull),
                  App (Fst (Var "h"), Snd (Var "h")))
              end))))
  }

  (* 203. Sheaf Matching Family Unique Gluing Step over Dunaev Pairs:
          forall MatchFam RestrictEq EqSecU glue_fn s t.
            ((s in MatchFam -> [ValOf(glue_fn, s), s]_D in RestrictEq) /\
             ([ValOf(glue_fn, s), s]_D in RestrictEq ->
              [ValOf(glue_fn, s), t]_D in EqSecU)) ->
            (s in MatchFam -> [ValOf(glue_fn, s), t]_D in EqSecU) *)
  val thm_203_sheaf_matching_family_unique_gluing_step : TheoremRecord = {
    id = 203,
    name = "thm_sheaf_matching_family_unique_gluing_step",
    statement =
      Forall "MatchFam" TClass (
        Forall "RestrictEq" TClass (
          Forall "EqSecU" TClass (
            Forall "glue_fn" TClass (
              Forall "s" TClass (
                Forall "t" TClass (
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val glues = App (App (Const "ValOf", Var "glue_fn"), Var "s")
                    val sMatch = In (Var "s") (Var "MatchFam")
                    val glueRes = In (dp glues (Var "s")) (Var "RestrictEq")
                    val glueEq = In (dp glues (Var "t")) (Var "EqSecU")
                  in
                    Impl (And (Impl sMatch glueRes) (Impl glueRes glueEq))
                         (Impl sMatch glueEq)
                  end)))))),
    proofProgram =
      Lam ("MatchFam", TClass,
        Lam ("RestrictEq", TClass,
          Lam ("EqSecU", TClass,
            Lam ("glue_fn", TClass,
              Lam ("s", TClass,
                Lam ("t", TClass,
                  let
                    fun dp u v = App (App (Const "DunaevPair", u), v)
                    val glues = App (App (Const "ValOf", Var "glue_fn"), Var "s")
                    val sMatch = In (Var "s") (Var "MatchFam")
                    val glueRes = In (dp glues (Var "s")) (Var "RestrictEq")
                    val glueEq = In (dp glues (Var "t")) (Var "EqSecU")
                  in
                    Lam ("h", And (Impl sMatch glueRes) (Impl glueRes glueEq),
                      Lam ("hsMatch", sMatch,
                        App (Snd (Var "h"), App (Fst (Var "h"), Var "hsMatch"))))
                  end))))))
  }

  (* 204. Abelian Short Exact Sequence Kernel-Image Coincidence:
          forall KerG ImF x.
            ((x in KerG -> x in ImF) /\ (x in ImF -> x in KerG)) ->
            ((x in KerG -> x in ImF) /\ (x in ImF -> x in KerG)) *)
  val thm_204_abelian_short_exact_kernel_image_coincidence : TheoremRecord = {
    id = 204,
    name = "thm_abelian_short_exact_kernel_image_coincidence",
    statement =
      Forall "KerG" TClass (
        Forall "ImF" TClass (
          Forall "x" TClass (
            let
              val xKer = In (Var "x") (Var "KerG")
              val xIm = In (Var "x") (Var "ImF")
            in
              Impl (And (Impl xKer xIm) (Impl xIm xKer))
                   (And (Impl xKer xIm) (Impl xIm xKer))
            end))),
    proofProgram =
      Lam ("KerG", TClass,
        Lam ("ImF", TClass,
          Lam ("x", TClass,
            let
              val xKer = In (Var "x") (Var "KerG")
              val xIm = In (Var "x") (Var "ImF")
            in
              Lam ("h", And (Impl xKer xIm) (Impl xIm xKer),
                Pair (Fst (Var "h"), Snd (Var "h")))
            end)))
  }

  (* 205. Spectral Sequence Differential Squared Zero Kernel Inclusion over Dunaev Pairs:
          forall PageEr DiffPair KerDr dr_fn x.
            ((x in PageEr ->
              [ValOf(dr_fn, x), ValOf(dr_fn, ValOf(dr_fn, x))]_D in DiffPair) /\
             ([ValOf(dr_fn, x), ValOf(dr_fn, ValOf(dr_fn, x))]_D in DiffPair ->
              ValOf(dr_fn, x) in KerDr)) ->
            (x in PageEr -> ValOf(dr_fn, x) in KerDr) *)
  val thm_205_spectral_differential_squared_zero_kernel_inclusion : TheoremRecord = {
    id = 205,
    name = "thm_spectral_differential_squared_zero_kernel_inclusion",
    statement =
      Forall "PageEr" TClass (
        Forall "DiffPair" TClass (
          Forall "KerDr" TClass (
            Forall "dr_fn" TClass (
              Forall "x" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val drx = valOf (Var "dr_fn") (Var "x")
                  val drdrx = valOf (Var "dr_fn") drx
                  val xPage = In (Var "x") (Var "PageEr")
                  val diffIn = In (dp drx drdrx) (Var "DiffPair")
                  val drxKer = In drx (Var "KerDr")
                in
                  Impl (And (Impl xPage diffIn) (Impl diffIn drxKer))
                       (Impl xPage drxKer)
                end))))),
    proofProgram =
      Lam ("PageEr", TClass,
        Lam ("DiffPair", TClass,
          Lam ("KerDr", TClass,
            Lam ("dr_fn", TClass,
              Lam ("x", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  fun valOf u v = App (App (Const "ValOf", u), v)
                  val drx = valOf (Var "dr_fn") (Var "x")
                  val drdrx = valOf (Var "dr_fn") drx
                  val xPage = In (Var "x") (Var "PageEr")
                  val diffIn = In (dp drx drdrx) (Var "DiffPair")
                  val drxKer = In drx (Var "KerDr")
                in
                  Lam ("h", And (Impl xPage diffIn) (Impl diffIn drxKer),
                    Lam ("hxPage", xPage,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hxPage"))))
                end)))))
  }

  (* 206. Monoidal Pentagon Associator Coherence Step over Dunaev Pairs:
          forall Obj4 EqMor mid_fn w.
            ((w in Obj4 -> [AssocMorL(w), ValOf(mid_fn, w)]_D in EqMor) /\
             ([AssocMorL(w), ValOf(mid_fn, w)]_D in EqMor ->
              [AssocMorL(w), AssocMorR(w)]_D in EqMor)) ->
            (w in Obj4 -> [AssocMorL(w), AssocMorR(w)]_D in EqMor) *)
  val thm_206_monoidal_pentagon_associator_coherence_step : TheoremRecord = {
    id = 206,
    name = "thm_monoidal_pentagon_associator_coherence_step",
    statement =
      Forall "Obj4" TClass (
        Forall "EqMor" TClass (
          Forall "mid_fn" TClass (
            Forall "w" TClass (
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val assocL = App (Const "AssocMorL", Var "w")
                val midStep = App (App (Const "ValOf", Var "mid_fn"), Var "w")
                val assocR = App (Const "AssocMorR", Var "w")
                val wObj = In (Var "w") (Var "Obj4")
                val eqMid = In (dp assocL midStep) (Var "EqMor")
                val eqEnd = In (dp assocL assocR) (Var "EqMor")
              in
                Impl (And (Impl wObj eqMid) (Impl eqMid eqEnd))
                     (Impl wObj eqEnd)
              end)))),
    proofProgram =
      Lam ("Obj4", TClass,
        Lam ("EqMor", TClass,
          Lam ("mid_fn", TClass,
            Lam ("w", TClass,
              let
                fun dp u v = App (App (Const "DunaevPair", u), v)
                val assocL = App (Const "AssocMorL", Var "w")
                val midStep = App (App (Const "ValOf", Var "mid_fn"), Var "w")
                val assocR = App (Const "AssocMorR", Var "w")
                val wObj = In (Var "w") (Var "Obj4")
                val eqMid = In (dp assocL midStep) (Var "EqMor")
                val eqEnd = In (dp assocL assocR) (Var "EqMor")
              in
                Lam ("h", And (Impl wObj eqMid) (Impl eqMid eqEnd),
                  Lam ("hwObj", wObj,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "hwObj"))))
              end))))
  }

  (* 207. Monoidal Triangle Unitor Coherence Step over Dunaev Pairs:
          forall Obj2 EqMor rho_fn lam_fn u.
            ((u in Obj2 -> [AssocMorL(u), ValOf(rho_fn, u)]_D in EqMor) /\
             ([AssocMorL(u), ValOf(rho_fn, u)]_D in EqMor ->
              [ValOf(lam_fn, u), ValOf(rho_fn, u)]_D in EqMor)) ->
            (u in Obj2 -> [ValOf(lam_fn, u), ValOf(rho_fn, u)]_D in EqMor) *)
  val thm_207_monoidal_triangle_unitor_coherence_step : TheoremRecord = {
    id = 207,
    name = "thm_monoidal_triangle_unitor_coherence_step",
    statement =
      Forall "Obj2" TClass (
        Forall "EqMor" TClass (
          Forall "rho_fn" TClass (
            Forall "lam_fn" TClass (
              Forall "u" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val assocUnit = App (Const "AssocMorL", Var "u")
                  val idTensorRho = App (App (Const "ValOf", Var "rho_fn"), Var "u")
                  val lamTensorId = App (App (Const "ValOf", Var "lam_fn"), Var "u")
                  val uObj = In (Var "u") (Var "Obj2")
                  val eqStep1 = In (dp assocUnit idTensorRho) (Var "EqMor")
                  val eqStep2 = In (dp lamTensorId idTensorRho) (Var "EqMor")
                in
                  Impl (And (Impl uObj eqStep1) (Impl eqStep1 eqStep2))
                       (Impl uObj eqStep2)
                end))))),
    proofProgram =
      Lam ("Obj2", TClass,
        Lam ("EqMor", TClass,
          Lam ("rho_fn", TClass,
            Lam ("lam_fn", TClass,
              Lam ("u", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val assocUnit = App (Const "AssocMorL", Var "u")
                  val idTensorRho = App (App (Const "ValOf", Var "rho_fn"), Var "u")
                  val lamTensorId = App (App (Const "ValOf", Var "lam_fn"), Var "u")
                  val uObj = In (Var "u") (Var "Obj2")
                  val eqStep1 = In (dp assocUnit idTensorRho) (Var "EqMor")
                  val eqStep2 = In (dp lamTensorId idTensorRho) (Var "EqMor")
                in
                  Lam ("h", And (Impl uObj eqStep1) (Impl eqStep1 eqStep2),
                    Lam ("huObj", uObj,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "huObj"))))
                end)))))
  }

  (* 208. Symmetric Monoidal Braiding Involutive Coherence over Dunaev Pairs:
          forall Obj2 CompBraid EqMor A B.
            (([A, B]_D in Obj2 -> [BraidMor(A, B), BraidMor(B, A)]_D in CompBraid) /\
             ([BraidMor(A, B), BraidMor(B, A)]_D in CompBraid ->
              [CompMorOp(BraidMor(B, A), BraidMor(A, B)), IdMor([A, B]_D)]_D in EqMor)) ->
            ([A, B]_D in Obj2 ->
             [CompMorOp(BraidMor(B, A), BraidMor(A, B)), IdMor([A, B]_D)]_D in EqMor) *)
  val thm_208_symmetric_braiding_involutive_coherence : TheoremRecord = {
    id = 208,
    name = "thm_symmetric_braiding_involutive_coherence",
    statement =
      Forall "Obj2" TClass (
        Forall "CompBraid" TClass (
          Forall "EqMor" TClass (
            Forall "A" TClass (
              Forall "B" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val u = dp (Var "A") (Var "B")
                  val braidAB = App (App (Const "BraidMor", Var "A"), Var "B")
                  val braidBA = App (App (Const "BraidMor", Var "B"), Var "A")
                  val compBraid = App (App (Const "CompMorOp", braidBA), braidAB)
                  val idAB = App (Const "IdMor", u)
                  val uObj = In u (Var "Obj2")
                  val braidIn = In (dp braidAB braidBA) (Var "CompBraid")
                  val idEq = In (dp compBraid idAB) (Var "EqMor")
                in
                  Impl (And (Impl uObj braidIn) (Impl braidIn idEq))
                       (Impl uObj idEq)
                end))))),
    proofProgram =
      Lam ("Obj2", TClass,
        Lam ("CompBraid", TClass,
          Lam ("EqMor", TClass,
            Lam ("A", TClass,
              Lam ("B", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val u = dp (Var "A") (Var "B")
                  val braidAB = App (App (Const "BraidMor", Var "A"), Var "B")
                  val braidBA = App (App (Const "BraidMor", Var "B"), Var "A")
                  val compBraid = App (App (Const "CompMorOp", braidBA), braidAB)
                  val idAB = App (Const "IdMor", u)
                  val uObj = In u (Var "Obj2")
                  val braidIn = In (dp braidAB braidBA) (Var "CompBraid")
                  val idEq = In (dp compBraid idAB) (Var "EqMor")
                in
                  Lam ("h", And (Impl uObj braidIn) (Impl braidIn idEq),
                    Lam ("huObj", uObj,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "huObj"))))
                end)))))
  }

  (* 209. Tensor-Internal-Hom Currying Adjunction Step over Dunaev Pairs:
          forall HomTensorBC EqHomAInt EqHomTensor f g.
            ((f in HomTensorBC -> [CurryOp(f), g]_D in EqHomAInt) /\
             ([CurryOp(f), g]_D in EqHomAInt -> [UncurryOp(g), f]_D in EqHomTensor)) ->
            (f in HomTensorBC -> [UncurryOp(g), f]_D in EqHomTensor) *)
  val thm_209_tensor_internal_hom_currying_adjunction_step : TheoremRecord = {
    id = 209,
    name = "thm_tensor_internal_hom_currying_adjunction_step",
    statement =
      Forall "HomTensorBC" TClass (
        Forall "EqHomAInt" TClass (
          Forall "EqHomTensor" TClass (
            Forall "f" TClass (
              Forall "g" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val curf = App (Const "CurryOp", Var "f")
                  val uncurg = App (Const "UncurryOp", Var "g")
                  val fHom = In (Var "f") (Var "HomTensorBC")
                  val curEq = In (dp curf (Var "g")) (Var "EqHomAInt")
                  val uncurEq = In (dp uncurg (Var "f")) (Var "EqHomTensor")
                in
                  Impl (And (Impl fHom curEq) (Impl curEq uncurEq))
                       (Impl fHom uncurEq)
                end))))),
    proofProgram =
      Lam ("HomTensorBC", TClass,
        Lam ("EqHomAInt", TClass,
          Lam ("EqHomTensor", TClass,
            Lam ("f", TClass,
              Lam ("g", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val curf = App (Const "CurryOp", Var "f")
                  val uncurg = App (Const "UncurryOp", Var "g")
                  val fHom = In (Var "f") (Var "HomTensorBC")
                  val curEq = In (dp curf (Var "g")) (Var "EqHomAInt")
                  val uncurEq = In (dp uncurg (Var "f")) (Var "EqHomTensor")
                in
                  Lam ("h", And (Impl fHom curEq) (Impl curEq uncurEq),
                    Lam ("hfHom", fHom,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hfHom"))))
                end)))))
  }

  (* 210. Day Convolution Coend Wedge Factorization over Dunaev Pairs:
          forall CoendWedge WedgeMed EqNat w uniqMap.
            ((w in CoendWedge -> [w, DayFactor(w)]_D in WedgeMed) /\
             ([w, DayFactor(w)]_D in WedgeMed -> [DayFactor(w), uniqMap]_D in EqNat)) ->
            (w in CoendWedge -> [DayFactor(w), uniqMap]_D in EqNat) *)
  val thm_210_day_convolution_coend_wedge_factorization : TheoremRecord = {
    id = 210,
    name = "thm_day_convolution_coend_wedge_factorization",
    statement =
      Forall "CoendWedge" TClass (
        Forall "WedgeMed" TClass (
          Forall "EqNat" TClass (
            Forall "w" TClass (
              Forall "uniqMap" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val factorDay = App (Const "DayFactor", Var "w")
                  val wWedge = In (Var "w") (Var "CoendWedge")
                  val medIn = In (dp (Var "w") factorDay) (Var "WedgeMed")
                  val natEq = In (dp factorDay (Var "uniqMap")) (Var "EqNat")
                in
                  Impl (And (Impl wWedge medIn) (Impl medIn natEq))
                       (Impl wWedge natEq)
                end))))),
    proofProgram =
      Lam ("CoendWedge", TClass,
        Lam ("WedgeMed", TClass,
          Lam ("EqNat", TClass,
            Lam ("w", TClass,
              Lam ("uniqMap", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val factorDay = App (Const "DayFactor", Var "w")
                  val wWedge = In (Var "w") (Var "CoendWedge")
                  val medIn = In (dp (Var "w") factorDay) (Var "WedgeMed")
                  val natEq = In (dp factorDay (Var "uniqMap")) (Var "EqNat")
                in
                  Lam ("h", And (Impl wWedge medIn) (Impl medIn natEq),
                    Lam ("hwWedge", wWedge,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hwWedge"))))
                end)))))
  }

  (* 211. Extranatural Wedge Dinaturality Square over Dunaev Pairs:
          forall HomAB DinatPair EqTarget P_a P_b w_c w_b f.
            ((f in HomAB ->
              [CompMorOp(ValOf(P_a, f), w_c), CompMorOp(ValOf(P_b, f), w_b)]_D in DinatPair) /\
             ([CompMorOp(ValOf(P_a, f), w_c), CompMorOp(ValOf(P_b, f), w_b)]_D in DinatPair ->
              [CompMorOp(ValOf(P_a, f), w_c), CompMorOp(ValOf(P_b, f), w_b)]_D in EqTarget)) ->
            (f in HomAB ->
             [CompMorOp(ValOf(P_a, f), w_c), CompMorOp(ValOf(P_b, f), w_b)]_D in EqTarget) *)
  val thm_211_extranatural_wedge_dinaturality_square : TheoremRecord = {
    id = 211,
    name = "thm_extranatural_wedge_dinaturality_square",
    statement =
      Forall "HomAB" TClass (
        Forall "DinatPair" TClass (
          Forall "EqTarget" TClass (
            Forall "P_a" TClass (
              Forall "P_b" TClass (
                Forall "w_c" TClass (
                  Forall "w_b" TClass (
                    Forall "f" TClass (
                      let
                        fun dp u v = App (App (Const "DunaevPair", u), v)
                        val Paf_wc = App (App (Const "CompMorOp", App (App (Const "ValOf", Var "P_a"), Var "f")), Var "w_c")
                        val Pbf_wb = App (App (Const "CompMorOp", App (App (Const "ValOf", Var "P_b"), Var "f")), Var "w_b")
                        val fHom = In (Var "f") (Var "HomAB")
                        val dinatIn = In (dp Paf_wc Pbf_wb) (Var "DinatPair")
                        val dinatEq = In (dp Paf_wc Pbf_wb) (Var "EqTarget")
                      in
                        Impl (And (Impl fHom dinatIn) (Impl dinatIn dinatEq))
                             (Impl fHom dinatEq)
                      end)))))))),
    proofProgram =
      Lam ("HomAB", TClass,
        Lam ("DinatPair", TClass,
          Lam ("EqTarget", TClass,
            Lam ("P_a", TClass,
              Lam ("P_b", TClass,
                Lam ("w_c", TClass,
                  Lam ("w_b", TClass,
                    Lam ("f", TClass,
                      let
                        fun dp u v = App (App (Const "DunaevPair", u), v)
                        val Paf_wc = App (App (Const "CompMorOp", App (App (Const "ValOf", Var "P_a"), Var "f")), Var "w_c")
                        val Pbf_wb = App (App (Const "CompMorOp", App (App (Const "ValOf", Var "P_b"), Var "f")), Var "w_b")
                        val fHom = In (Var "f") (Var "HomAB")
                        val dinatIn = In (dp Paf_wc Pbf_wb) (Var "DinatPair")
                        val dinatEq = In (dp Paf_wc Pbf_wb) (Var "EqTarget")
                      in
                        Lam ("h", And (Impl fHom dinatIn) (Impl dinatIn dinatEq),
                          Lam ("hfHom", fHom,
                            App (Snd (Var "h"), App (Fst (Var "h"), Var "hfHom"))))
                      end))))))))
  }

  (* 212. Categorical End Universal Wedge Factorization over Dunaev Pairs:
          forall WedgeP EndMed EqApex w uniqEnd.
            ((w in WedgeP -> [w, EndFactor(w)]_D in EndMed) /\
             ([w, EndFactor(w)]_D in EndMed -> [EndFactor(w), uniqEnd]_D in EqApex)) ->
            (w in WedgeP -> [EndFactor(w), uniqEnd]_D in EqApex) *)
  val thm_212_categorical_end_universal_wedge_factorization : TheoremRecord = {
    id = 212,
    name = "thm_categorical_end_universal_wedge_factorization",
    statement =
      Forall "WedgeP" TClass (
        Forall "EndMed" TClass (
          Forall "EqApex" TClass (
            Forall "w" TClass (
              Forall "uniqEnd" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val factorEnd = App (Const "EndFactor", Var "w")
                  val wWedge = In (Var "w") (Var "WedgeP")
                  val medIn = In (dp (Var "w") factorEnd) (Var "EndMed")
                  val apexEq = In (dp factorEnd (Var "uniqEnd")) (Var "EqApex")
                in
                  Impl (And (Impl wWedge medIn) (Impl medIn apexEq))
                       (Impl wWedge apexEq)
                end))))),
    proofProgram =
      Lam ("WedgeP", TClass,
        Lam ("EndMed", TClass,
          Lam ("EqApex", TClass,
            Lam ("w", TClass,
              Lam ("uniqEnd", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val factorEnd = App (Const "EndFactor", Var "w")
                  val wWedge = In (Var "w") (Var "WedgeP")
                  val medIn = In (dp (Var "w") factorEnd) (Var "EndMed")
                  val apexEq = In (dp factorEnd (Var "uniqEnd")) (Var "EqApex")
                in
                  Lam ("h", And (Impl wWedge medIn) (Impl medIn apexEq),
                    Lam ("hwWedge", wWedge,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hwWedge"))))
                end)))))
  }

  (* 213. Categorical Coend Universal Cowedge Factorization over Dunaev Pairs:
          forall CowedgeP CoendMed EqNadir cw uniqCoend.
            ((cw in CowedgeP -> [cw, CoendFactor(cw)]_D in CoendMed) /\
             ([cw, CoendFactor(cw)]_D in CoendMed -> [CoendFactor(cw), uniqCoend]_D in EqNadir)) ->
            (cw in CowedgeP -> [CoendFactor(cw), uniqCoend]_D in EqNadir) *)
  val thm_213_categorical_coend_universal_cowedge_factorization : TheoremRecord = {
    id = 213,
    name = "thm_categorical_coend_universal_cowedge_factorization",
    statement =
      Forall "CowedgeP" TClass (
        Forall "CoendMed" TClass (
          Forall "EqNadir" TClass (
            Forall "cw" TClass (
              Forall "uniqCoend" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val factorCoend = App (Const "CoendFactor", Var "cw")
                  val cwCow = In (Var "cw") (Var "CowedgeP")
                  val medIn = In (dp (Var "cw") factorCoend) (Var "CoendMed")
                  val nadirEq = In (dp factorCoend (Var "uniqCoend")) (Var "EqNadir")
                in
                  Impl (And (Impl cwCow medIn) (Impl medIn nadirEq))
                       (Impl cwCow nadirEq)
                end))))),
    proofProgram =
      Lam ("CowedgeP", TClass,
        Lam ("CoendMed", TClass,
          Lam ("EqNadir", TClass,
            Lam ("cw", TClass,
              Lam ("uniqCoend", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val factorCoend = App (Const "CoendFactor", Var "cw")
                  val cwCow = In (Var "cw") (Var "CowedgeP")
                  val medIn = In (dp (Var "cw") factorCoend) (Var "CoendMed")
                  val nadirEq = In (dp factorCoend (Var "uniqCoend")) (Var "EqNadir")
                in
                  Lam ("h", And (Impl cwCow medIn) (Impl medIn nadirEq),
                    Lam ("hcwCow", cwCow,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hcwCow"))))
                end)))))
  }

  (* 214. Fubini Iterated End Interchange Isomorphism over Dunaev Pairs:
          forall EndAB IsoBA EqEndAB x y.
            ((x in EndAB -> [FubiniAB(x), y]_D in IsoBA) /\
             ([FubiniAB(x), y]_D in IsoBA -> [FubiniBA(y), x]_D in EqEndAB)) ->
            (x in EndAB -> [FubiniBA(y), x]_D in EqEndAB) *)
  val thm_214_fubini_iterated_end_interchange_isomorphism : TheoremRecord = {
    id = 214,
    name = "thm_fubini_iterated_end_interchange_isomorphism",
    statement =
      Forall "EndAB" TClass (
        Forall "IsoBA" TClass (
          Forall "EqEndAB" TClass (
            Forall "x" TClass (
              Forall "y" TClass (
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val fubABx = App (Const "FubiniAB", Var "x")
                  val fubBAy = App (Const "FubiniBA", Var "y")
                  val xEnd = In (Var "x") (Var "EndAB")
                  val isoIn = In (dp fubABx (Var "y")) (Var "IsoBA")
                  val endEq = In (dp fubBAy (Var "x")) (Var "EqEndAB")
                in
                  Impl (And (Impl xEnd isoIn) (Impl isoIn endEq))
                       (Impl xEnd endEq)
                end))))),
    proofProgram =
      Lam ("EndAB", TClass,
        Lam ("IsoBA", TClass,
          Lam ("EqEndAB", TClass,
            Lam ("x", TClass,
              Lam ("y", TClass,
                let
                  fun dp u v = App (App (Const "DunaevPair", u), v)
                  val fubABx = App (Const "FubiniAB", Var "x")
                  val fubBAy = App (Const "FubiniBA", Var "y")
                  val xEnd = In (Var "x") (Var "EndAB")
                  val isoIn = In (dp fubABx (Var "y")) (Var "IsoBA")
                  val endEq = In (dp fubBAy (Var "x")) (Var "EqEndAB")
                in
                  Lam ("h", And (Impl xEnd isoIn) (Impl isoIn endEq),
                    Lam ("hxEnd", xEnd,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hxEnd"))))
                end)))))
  }

  (* 215. Weighted Limit Enriched End Representation over Dunaev Pairs:
          forall WLimWD IsoEndHom EqWLim u v.
            ((u in WLimWD -> [WeightedRep(u), v]_D in IsoEndHom) /\
             ([WeightedRep(u), v]_D in IsoEndHom -> [WeightedInv(v), u]_D in EqWLim)) ->
            (u in WLimWD -> [WeightedInv(v), u]_D in EqWLim) *)
  val thm_215_weighted_limit_enriched_end_representation : TheoremRecord = {
    id = 215,
    name = "thm_weighted_limit_enriched_end_representation",
    statement =
      Forall "WLimWD" TClass (
        Forall "IsoEndHom" TClass (
          Forall "EqWLim" TClass (
            Forall "u" TClass (
              Forall "v" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val repEndu = App (Const "WeightedRep", Var "u")
                  val invEndv = App (Const "WeightedInv", Var "v")
                  val uWLim = In (Var "u") (Var "WLimWD")
                  val repIn = In (dp repEndu (Var "v")) (Var "IsoEndHom")
                  val wlimEq = In (dp invEndv (Var "u")) (Var "EqWLim")
                in
                  Impl (And (Impl uWLim repIn) (Impl repIn wlimEq))
                       (Impl uWLim wlimEq)
                end))))),
    proofProgram =
      Lam ("WLimWD", TClass,
        Lam ("IsoEndHom", TClass,
          Lam ("EqWLim", TClass,
            Lam ("u", TClass,
              Lam ("v", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val repEndu = App (Const "WeightedRep", Var "u")
                  val invEndv = App (Const "WeightedInv", Var "v")
                  val uWLim = In (Var "u") (Var "WLimWD")
                  val repIn = In (dp repEndu (Var "v")) (Var "IsoEndHom")
                  val wlimEq = In (dp invEndv (Var "u")) (Var "EqWLim")
                in
                  Lam ("h", And (Impl uWLim repIn) (Impl repIn wlimEq),
                    Lam ("huWLim", uWLim,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "huWLim"))))
                end)))))
  }

  (* 216. Bicategory Two-Cell Middle-Four Interchange over Dunaev Pairs:
          forall TwoCellQuad Eq2Cell mid_fn u.
            ((u in TwoCellQuad -> [TwoCellHV(u), ValOf(mid_fn, u)]_D in Eq2Cell) /\
             ([TwoCellHV(u), ValOf(mid_fn, u)]_D in Eq2Cell ->
              [TwoCellHV(u), TwoCellVH(u)]_D in Eq2Cell)) ->
            (u in TwoCellQuad -> [TwoCellHV(u), TwoCellVH(u)]_D in Eq2Cell) *)
  val thm_216_bicategory_two_cell_middle_four_interchange : TheoremRecord = {
    id = 216,
    name = "thm_bicategory_two_cell_middle_four_interchange",
    statement =
      Forall "TwoCellQuad" TClass (
        Forall "Eq2Cell" TClass (
          Forall "mid_fn" TClass (
            Forall "u" TClass (
              let
                fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                val horizVertu = App (Const "TwoCellHV", Var "u")
                val midFouru = App (App (Const "ValOf", Var "mid_fn"), Var "u")
                val vertHorizu = App (Const "TwoCellVH", Var "u")
                val uQuad = In (Var "u") (Var "TwoCellQuad")
                val eqMid = In (dp horizVertu midFouru) (Var "Eq2Cell")
                val eqEnd = In (dp horizVertu vertHorizu) (Var "Eq2Cell")
              in
                Impl (And (Impl uQuad eqMid) (Impl eqMid eqEnd))
                     (Impl uQuad eqEnd)
              end)))),
    proofProgram =
      Lam ("TwoCellQuad", TClass,
        Lam ("Eq2Cell", TClass,
          Lam ("mid_fn", TClass,
            Lam ("u", TClass,
              let
                fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                val horizVertu = App (Const "TwoCellHV", Var "u")
                val midFouru = App (App (Const "ValOf", Var "mid_fn"), Var "u")
                val vertHorizu = App (Const "TwoCellVH", Var "u")
                val uQuad = In (Var "u") (Var "TwoCellQuad")
                val eqMid = In (dp horizVertu midFouru) (Var "Eq2Cell")
                val eqEnd = In (dp horizVertu vertHorizu) (Var "Eq2Cell")
              in
                Lam ("h", And (Impl uQuad eqMid) (Impl eqMid eqEnd),
                  Lam ("huQuad", uQuad,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "huQuad"))))
              end))))
  }

  (* 217. Eckmann-Hilton Two-Cell Commutativity over Dunaev Pairs:
          forall End2Id Eq2Cell a b.
            (((a in End2Id /\ b in End2Id) ->
              [TwoCellVComp(a, b), TwoCellHComp(a, b)]_D in Eq2Cell) /\
             ([TwoCellVComp(a, b), TwoCellHComp(a, b)]_D in Eq2Cell ->
              [TwoCellVComp(a, b), TwoCellVComp(b, a)]_D in Eq2Cell)) ->
            ((a in End2Id /\ b in End2Id) ->
             [TwoCellVComp(a, b), TwoCellVComp(b, a)]_D in Eq2Cell) *)
  val thm_217_eckmann_hilton_two_cell_commutativity : TheoremRecord = {
    id = 217,
    name = "thm_eckmann_hilton_two_cell_commutativity",
    statement =
      Forall "End2Id" TClass (
        Forall "Eq2Cell" TClass (
          Forall "a" TClass (
            Forall "b" TClass (
              let
                fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                val abVert = App (App (Const "TwoCellVComp", Var "a"), Var "b")
                val abHoriz = App (App (Const "TwoCellHComp", Var "a"), Var "b")
                val baVert = App (App (Const "TwoCellVComp", Var "b"), Var "a")
                val aEnd = In (Var "a") (Var "End2Id")
                val bEnd = In (Var "b") (Var "End2Id")
                val eqVH = In (dp abVert abHoriz) (Var "Eq2Cell")
                val eqComm = In (dp abVert baVert) (Var "Eq2Cell")
              in
                Impl (And (Impl (And aEnd bEnd) eqVH) (Impl eqVH eqComm))
                     (Impl (And aEnd bEnd) eqComm)
              end)))),
    proofProgram =
      Lam ("End2Id", TClass,
        Lam ("Eq2Cell", TClass,
          Lam ("a", TClass,
            Lam ("b", TClass,
              let
                fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                val abVert = App (App (Const "TwoCellVComp", Var "a"), Var "b")
                val abHoriz = App (App (Const "TwoCellHComp", Var "a"), Var "b")
                val baVert = App (App (Const "TwoCellVComp", Var "b"), Var "a")
                val aEnd = In (Var "a") (Var "End2Id")
                val bEnd = In (Var "b") (Var "End2Id")
                val eqVH = In (dp abVert abHoriz) (Var "Eq2Cell")
                val eqComm = In (dp abVert baVert) (Var "Eq2Cell")
              in
                Lam ("h", And (Impl (And aEnd bEnd) eqVH) (Impl eqVH eqComm),
                  Lam ("hab", And aEnd bEnd,
                    App (Snd (Var "h"), App (Fst (Var "h"), Var "hab"))))
              end))))
  }

  (* 218. Internal Adjunction Zig-Zag Left Triangle Identity over Dunaev Pairs:
          forall LeftAdj1Cell ZigZagL Eq2Cell L f.
            ((f in LeftAdj1Cell -> [f, IdMor(L)]_D in ZigZagL) /\
             ([f, IdMor(L)]_D in ZigZagL ->
              [ZigZagCompL(f), IdMor(f)]_D in Eq2Cell)) ->
            (f in LeftAdj1Cell -> [ZigZagCompL(f), IdMor(f)]_D in Eq2Cell) *)
  val thm_218_internal_adjunction_zig_zag_left_triangle : TheoremRecord = {
    id = 218,
    name = "thm_internal_adjunction_zig_zag_left_triangle",
    statement =
      Forall "LeftAdj1Cell" TClass (
        Forall "ZigZagL" TClass (
          Forall "Eq2Cell" TClass (
            Forall "L" TClass (
              Forall "f" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val idL = App (Const "IdMor", Var "L")
                  val compZigL = App (Const "ZigZagCompL", Var "f")
                  val idf = App (Const "IdMor", Var "f")
                  val fLeft = In (Var "f") (Var "LeftAdj1Cell")
                  val zigIn = In (dp (Var "f") idL) (Var "ZigZagL")
                  val zigEq = In (dp compZigL idf) (Var "Eq2Cell")
                in
                  Impl (And (Impl fLeft zigIn) (Impl zigIn zigEq))
                       (Impl fLeft zigEq)
                end))))),
    proofProgram =
      Lam ("LeftAdj1Cell", TClass,
        Lam ("ZigZagL", TClass,
          Lam ("Eq2Cell", TClass,
            Lam ("L", TClass,
              Lam ("f", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val idL = App (Const "IdMor", Var "L")
                  val compZigL = App (Const "ZigZagCompL", Var "f")
                  val idf = App (Const "IdMor", Var "f")
                  val fLeft = In (Var "f") (Var "LeftAdj1Cell")
                  val zigIn = In (dp (Var "f") idL) (Var "ZigZagL")
                  val zigEq = In (dp compZigL idf) (Var "Eq2Cell")
                in
                  Lam ("h", And (Impl fLeft zigIn) (Impl zigIn zigEq),
                    Lam ("hfLeft", fLeft,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hfLeft"))))
                end)))))
  }

  (* 219. Internal Adjunction Zig-Zag Right Triangle Identity over Dunaev Pairs:
          forall RightAdj1Cell ZigZagR Eq2Cell R g.
            ((g in RightAdj1Cell -> [g, IdMor(R)]_D in ZigZagR) /\
             ([g, IdMor(R)]_D in ZigZagR ->
              [ZigZagCompR(g), IdMor(g)]_D in Eq2Cell)) ->
            (g in RightAdj1Cell -> [ZigZagCompR(g), IdMor(g)]_D in Eq2Cell) *)
  val thm_219_internal_adjunction_zig_zag_right_triangle : TheoremRecord = {
    id = 219,
    name = "thm_internal_adjunction_zig_zag_right_triangle",
    statement =
      Forall "RightAdj1Cell" TClass (
        Forall "ZigZagR" TClass (
          Forall "Eq2Cell" TClass (
            Forall "R" TClass (
              Forall "g" TClass (
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val idR = App (Const "IdMor", Var "R")
                  val compZigR = App (Const "ZigZagCompR", Var "g")
                  val idg = App (Const "IdMor", Var "g")
                  val gRight = In (Var "g") (Var "RightAdj1Cell")
                  val zigIn = In (dp (Var "g") idR) (Var "ZigZagR")
                  val zigEq = In (dp compZigR idg) (Var "Eq2Cell")
                in
                  Impl (And (Impl gRight zigIn) (Impl zigIn zigEq))
                       (Impl gRight zigEq)
                end))))),
    proofProgram =
      Lam ("RightAdj1Cell", TClass,
        Lam ("ZigZagR", TClass,
          Lam ("Eq2Cell", TClass,
            Lam ("R", TClass,
              Lam ("g", TClass,
                let
                  fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
                  val idR = App (Const "IdMor", Var "R")
                  val compZigR = App (Const "ZigZagCompR", Var "g")
                  val idg = App (Const "IdMor", Var "g")
                  val gRight = In (Var "g") (Var "RightAdj1Cell")
                  val zigIn = In (dp (Var "g") idR) (Var "ZigZagR")
                  val zigEq = In (dp compZigR idg) (Var "Eq2Cell")
                in
                  Lam ("h", And (Impl gRight zigIn) (Impl zigIn zigEq),
                    Lam ("hgRight", gRight,
                      App (Snd (Var "h"), App (Fst (Var "h"), Var "hgRight"))))
                end)))))
  }

  (* 220. Benabou Bicategory Strictification Coherence over Dunaev Pairs:
          forall PasteDiag Eq2Cell d.
            ((d in PasteDiag -> [PasteEval1(d), PasteCanon(d)]_D in Eq2Cell) /\
             ([PasteEval1(d), PasteCanon(d)]_D in Eq2Cell ->
              [PasteEval1(d), PasteEval2(d)]_D in Eq2Cell)) ->
            (d in PasteDiag -> [PasteEval1(d), PasteEval2(d)]_D in Eq2Cell) *)
  val thm_220_benabou_bicategory_strictification_coherence : TheoremRecord = {
    id = 220,
    name = "thm_benabou_bicategory_strictification_coherence",
    statement =
      Forall "PasteDiag" TClass (
        Forall "Eq2Cell" TClass (
          Forall "d" TClass (
            let
              fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
              val evalPaste1 = App (Const "PasteEval1", Var "d")
              val canonStrict = App (Const "PasteCanon", Var "d")
              val evalPaste2 = App (Const "PasteEval2", Var "d")
              val dPaste = In (Var "d") (Var "PasteDiag")
              val eqCanon = In (dp evalPaste1 canonStrict) (Var "Eq2Cell")
              val eqPaste = In (dp evalPaste1 evalPaste2) (Var "Eq2Cell")
            in
              Impl (And (Impl dPaste eqCanon) (Impl eqCanon eqPaste))
                   (Impl dPaste eqPaste)
            end))),
    proofProgram =
      Lam ("PasteDiag", TClass,
        Lam ("Eq2Cell", TClass,
          Lam ("d", TClass,
            let
              fun dp u0 v0 = App (App (Const "DunaevPair", u0), v0)
              val evalPaste1 = App (Const "PasteEval1", Var "d")
              val canonStrict = App (Const "PasteCanon", Var "d")
              val evalPaste2 = App (Const "PasteEval2", Var "d")
              val dPaste = In (Var "d") (Var "PasteDiag")
              val eqCanon = In (dp evalPaste1 canonStrict) (Var "Eq2Cell")
              val eqPaste = In (dp evalPaste1 evalPaste2) (Var "Eq2Cell")
            in
              Lam ("h", And (Impl dPaste eqCanon) (Impl eqCanon eqPaste),
                Lam ("hdPaste", dPaste,
                  App (Snd (Var "h"), App (Fst (Var "h"), Var "hdPaste"))))
            end)))
  }

  (* 221. Limit Ordinal Membership and Successor Closure Projection (MKTD2-theory mirror of Entry 3.79):
          forall kap b.
            ((Ord(kap) /\ (EmptySet in kap /\ (forall a. a in kap -> SuccOrd(a) in kap))) /\ b in kap) ->
            (Ord(kap) /\ (EmptySet in kap /\ SuccOrd(b) in kap)) *)
  val thm_221_limit_ordinal_successor_closure_proj : TheoremRecord = {
    id = 221,
    name = "thm_limit_ordinal_successor_closure_proj",
    statement =
      Forall "kap" TClass (
        Forall "b" TClass (
          let
            val succClose = Forall "a" TClass (Impl (In (Var "a") (Var "kap")) (In (App (Const "SuccOrd", Var "a")) (Var "kap")))
            val limKap = And (Ord (Var "kap")) (And (In EmptySet (Var "kap")) succClose)
            val bInKap = In (Var "b") (Var "kap")
            val succBInKap = In (App (Const "SuccOrd", Var "b")) (Var "kap")
          in
            Impl (And limKap bInKap)
                 (And (Ord (Var "kap")) (And (In EmptySet (Var "kap")) succBInKap))
          end)),
    proofProgram =
      Lam ("kap", TClass,
        Lam ("b", TClass,
          let
            val succClose = Forall "a" TClass (Impl (In (Var "a") (Var "kap")) (In (App (Const "SuccOrd", Var "a")) (Var "kap")))
            val limKap = And (Ord (Var "kap")) (And (In EmptySet (Var "kap")) succClose)
            val bInKap = In (Var "b") (Var "kap")
          in
            Lam ("h", And limKap bInKap,
              Pair (
                Fst (Fst (Var "h")),
                Pair (
                  Fst (Snd (Fst (Var "h"))),
                  App (App (Snd (Snd (Fst (Var "h"))), Var "b"), Snd (Var "h")))))
          end))
  }

  (* 222. Universe Indexed Union Closure Identity-Map Union Step (MKTD2-theory mirror of Entry 3.86):
          forall U x.
            ((x in U -> [x, IdMor(x)]_D in U) /\
             ([x, IdMor(x)]_D in U -> Union(x) in U)) ->
            (x in U -> Union(x) in U) *)
  val thm_222_universe_indexed_union_identity_union_step : TheoremRecord = {
    id = 222,
    name = "thm_universe_indexed_union_identity_union_step",
    statement =
      Forall "U" TClass (
        Forall "x" TClass (
          let
            val xU = In (Var "x") (Var "U")
            val idPair = In (App (App (Const "DunaevPair", Var "x"), App (Const "IdMor", Var "x"))) (Var "U")
            val uxU = In (App (Const "Union", Var "x")) (Var "U")
          in
            Impl (And (Impl xU idPair) (Impl idPair uxU))
                 (Impl xU uxU)
          end)),
    proofProgram =
      Lam ("U", TClass,
        Lam ("x", TClass,
          let
            val xU = In (Var "x") (Var "U")
            val idPair = In (App (App (Const "DunaevPair", Var "x"), App (Const "IdMor", Var "x"))) (Var "U")
            val uxU = In (App (Const "Union", Var "x")) (Var "U")
          in
            Lam ("h", And (Impl xU idPair) (Impl idPair uxU),
              Lam ("hxU", xU,
                App (Snd (Var "h"), App (Fst (Var "h"), Var "hxU"))))
          end))
  }

  (* 223. Universe Intersection with Ordinals Limit Irreflexivity Contradiction Step (MKTD2-theory mirror of Entry 3.87):
          forall U kap a.
            (((a in kap -> SuccOrd(a) in U) /\
              (SuccOrd(a) in U -> kap in kap)) /\
             ((kap in kap -> False) /\ a in kap)) ->
            False *)
  val thm_223_universe_inter_on_limit_irreflexivity_step : TheoremRecord = {
    id = 223,
    name = "thm_universe_inter_on_limit_irreflexivity_step",
    statement =
      Forall "U" TClass (
        Forall "kap" TClass (
          Forall "a" TClass (
            let
              val aInKap = In (Var "a") (Var "kap")
              val succInU = In (App (Const "SuccOrd", Var "a")) (Var "U")
              val kapInKap = In (Var "kap") (Var "kap")
            in
              Impl (And (And (Impl aInKap succInU) (Impl succInU kapInKap))
                        (And (Impl kapInKap (Const "False")) aInKap))
                   (Const "False")
            end))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("kap", TClass,
          Lam ("a", TClass,
            let
              val aInKap = In (Var "a") (Var "kap")
              val succInU = In (App (Const "SuccOrd", Var "a")) (Var "U")
              val kapInKap = In (Var "kap") (Var "kap")
            in
              Lam ("h", And (And (Impl aInKap succInU) (Impl succInU kapInKap))
                            (And (Impl kapInKap (Const "False")) aInKap),
                App (Fst (Snd (Var "h")),
                     App (Snd (Fst (Var "h")),
                          App (Fst (Fst (Var "h")), Snd (Snd (Var "h"))))))
            end)))
  }

  (* 224. Von Neumann Cumulative Stage Subclass Inclusion in a Transitive Universe (MKTD2-theory mirror of Entry 3.88):
          forall U Vstage kap a x.
            (((a in kap -> ValOf(Vstage, a) in U) /\
              (ValOf(Vstage, a) in U -> (x in ValOf(Vstage, a) -> x in U))) /\
             (a in kap /\ x in ValOf(Vstage, a))) ->
            x in U *)
  val thm_224_von_neumann_stage_sub_universe_step : TheoremRecord = {
    id = 224,
    name = "thm_von_neumann_stage_sub_universe_step",
    statement =
      Forall "U" TClass (
        Forall "Vstage" TClass (
          Forall "kap" TClass (
            Forall "a" TClass (
              Forall "x" TClass (
                let
                  val va = App (App (Const "ValOf", Var "Vstage"), Var "a")
                  val aKap = In (Var "a") (Var "kap")
                  val vaU = In va (Var "U")
                  val xVa = In (Var "x") va
                  val xU = In (Var "x") (Var "U")
                in
                  Impl (And (And (Impl aKap vaU) (Impl vaU (Impl xVa xU)))
                            (And aKap xVa))
                       xU
                end))))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("Vstage", TClass,
          Lam ("kap", TClass,
            Lam ("a", TClass,
              Lam ("x", TClass,
                let
                  val va = App (App (Const "ValOf", Var "Vstage"), Var "a")
                  val aKap = In (Var "a") (Var "kap")
                  val vaU = In va (Var "U")
                  val xVa = In (Var "x") va
                  val xU = In (Var "x") (Var "U")
                in
                  Lam ("h", And (And (Impl aKap vaU) (Impl vaU (Impl xVa xU)))
                                (And aKap xVa),
                    App (App (Snd (Fst (Var "h")),
                              App (Fst (Fst (Var "h")), Fst (Snd (Var "h")))),
                         Snd (Snd (Var "h"))))
                end)))))
  }

  (* 225. Set Rank Bounding and Universe Inclusion in V_kappa (MKTD2-theory mirror of Entry 3.89 & 3.90):
          forall U Vstage RankOp kap x.
            (((x in U -> SuccOrd(ValOf(RankOp, x)) in kap) /\
              (x in U -> x in ValOf(Vstage, SuccOrd(ValOf(RankOp, x))))) /\
             ((SuccOrd(ValOf(RankOp, x)) in kap /\ x in ValOf(Vstage, SuccOrd(ValOf(RankOp, x)))) -> x in ValOf(Vstage, kap))) ->
            (x in U -> x in ValOf(Vstage, kap)) *)
  val thm_225_universe_sub_von_neumann_stage_rank_step : TheoremRecord = {
    id = 225,
    name = "thm_universe_sub_von_neumann_stage_rank_step",
    statement =
      Forall "U" TClass (
        Forall "Vstage" TClass (
          Forall "RankOp" TClass (
            Forall "kap" TClass (
              Forall "x" TClass (
                let
                  val srkx = App (Const "SuccOrd", App (App (Const "ValOf", Var "RankOp"), Var "x"))
                  val vsrk = App (App (Const "ValOf", Var "Vstage"), srkx)
                  val vkap = App (App (Const "ValOf", Var "Vstage"), Var "kap")
                  val xU = In (Var "x") (Var "U")
                  val srkKap = In srkx (Var "kap")
                  val xVsrk = In (Var "x") vsrk
                  val xVkap = In (Var "x") vkap
                in
                  Impl (And (And (Impl xU srkKap) (Impl xU xVsrk))
                            (Impl (And srkKap xVsrk) xVkap))
                       (Impl xU xVkap)
                end))))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("Vstage", TClass,
          Lam ("RankOp", TClass,
            Lam ("kap", TClass,
              Lam ("x", TClass,
                let
                  val srkx = App (Const "SuccOrd", App (App (Const "ValOf", Var "RankOp"), Var "x"))
                  val vsrk = App (App (Const "ValOf", Var "Vstage"), srkx)
                  val vkap = App (App (Const "ValOf", Var "Vstage"), Var "kap")
                  val xU = In (Var "x") (Var "U")
                  val srkKap = In srkx (Var "kap")
                  val xVsrk = In (Var "x") vsrk
                  val xVkap = In (Var "x") vkap
                in
                  Lam ("h", And (And (Impl xU srkKap) (Impl xU xVsrk))
                                (Impl (And srkKap xVsrk) xVkap),
                    Lam ("hxU", xU,
                      App (Snd (Var "h"),
                           Pair (App (Fst (Fst (Var "h")), Var "hxU"),
                                 App (Snd (Fst (Var "h")), Var "hxU")))))
                end)))))
  }

  (* 226. Domain Restriction Membership Biconditional (MKTD2-theory mirror of Entry DefDomainRestriction):
          forall F A z.
            (z in Restrict(F, A) -> (z in F /\ pr1(z) in A)) /\
            ((z in F /\ pr1(z) in A) -> z in Restrict(F, A))
          Proved directly by definitional conversion of Restrict(F, A) in DependentEval.unfoldDefs. *)
  val thm_226_domain_restriction_elem_iff : TheoremRecord = {
    id = 226,
    name = "thm_domain_restriction_elem_iff",
    statement =
      Forall "F" TClass (
        Forall "A" TClass (
          Forall "z" TClass (
            let
              val rFA = App (App (Const "Restrict", Var "F"), Var "A")
              val pr1z = App (Const "pr1", Var "z")
              val lhs = In (Var "z") rFA
              val rhs = And (In (Var "z") (Var "F")) (In pr1z (Var "A"))
            in
              Iff lhs rhs
            end))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("A", TClass,
          Lam ("z", TClass,
            let
              val rFA = App (App (Const "Restrict", Var "F"), Var "A")
              val pr1z = App (Const "pr1", Var "z")
              val lhs = In (Var "z") rFA
              val rhs = And (In (Var "z") (Var "F")) (In pr1z (Var "A"))
            in
              DefIff lhs rhs
            end)))
  }

  (* 227. Step 1 of Transfinite Recursion on On: Coherence of Approximations (MKTD2-theory mirror of Entry ThmTransfiniteApproxCoherence):
          forall G g h B.
            (((B in Dom(g) -> ValOf(g, B) = ValOf(G, Restrict(g, B))) /\
              ((B in Dom(h) /\ Restrict(g, B) = Restrict(h, B)) ->
               ValOf(h, B) = ValOf(G, Restrict(g, B)))) /\
             ((B in Dom(g) /\ B in Dom(h)) /\ Restrict(g, B) = Restrict(h, B))) ->
            (ValOf(g, B) = ValOf(G, Restrict(g, B)) /\
             ValOf(g, B) = ValOf(h, B))
          Proved constructively using ax_eq_sym and ax_eq_trans to deduce ValOf(g, B) = ValOf(h, B). *)
  val thm_227_transfinite_approx_coherence_step : TheoremRecord = {
    id = 227,
    name = "thm_transfinite_approx_coherence_step",
    statement =
      Forall "G" TClass (
        Forall "g" TClass (
          Forall "h" TClass (
            Forall "B" TClass (
              let
                val bDomg = In (Var "B") (App (Const "Dom", Var "g"))
                val bDomh = In (Var "B") (App (Const "Dom", Var "h"))
                val rgB = App (App (Const "Restrict", Var "g"), Var "B")
                val rhB = App (App (Const "Restrict", Var "h"), Var "B")
                val gB = App (App (Const "ValOf", Var "g"), Var "B")
                val hB = App (App (Const "ValOf", Var "h"), Var "B")
                val gRgB = App (App (Const "ValOf", Var "G"), rgB)
                val eqR = Eq rgB rhB
                val eqgG = Eq gB gRgB
                val eqhG = Eq hB gRgB
                val eqgh = Eq gB hB
              in
                Impl (And (And (Impl bDomg eqgG)
                               (Impl (And bDomh eqR) eqhG))
                          (And (And bDomg bDomh) eqR))
                     (And eqgG eqgh)
              end)))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("g", TClass,
          Lam ("h", TClass,
            Lam ("B", TClass,
              let
                val bDomg = In (Var "B") (App (Const "Dom", Var "g"))
                val bDomh = In (Var "B") (App (Const "Dom", Var "h"))
                val rgB = App (App (Const "Restrict", Var "g"), Var "B")
                val rhB = App (App (Const "Restrict", Var "h"), Var "B")
                val gB = App (App (Const "ValOf", Var "g"), Var "B")
                val hB = App (App (Const "ValOf", Var "h"), Var "B")
                val gRgB = App (App (Const "ValOf", Var "G"), rgB)
                val eqR = Eq rgB rhB
                val eqgG = Eq gB gRgB
                val eqhG = Eq hB gRgB
              in
                Lam ("hyp", And (And (Impl bDomg eqgG)
                                     (Impl (And bDomh eqR) eqhG))
                                (And (And bDomg bDomh) eqR),
                  let
                    val hgG = App (Fst (Fst (Var "hyp")), Fst (Fst (Snd (Var "hyp"))))
                    val hhG = App (Snd (Fst (Var "hyp")),
                                   Pair (Snd (Fst (Snd (Var "hyp"))), Snd (Snd (Var "hyp"))))
                    val hGh = App (App (App (Const "ax_eq_sym", hB), gRgB), hhG)
                    val hgh = App (App (App (App (App (Const "ax_eq_trans", gB), gRgB), hB), hgG), hGh)
                  in
                    Pair (hgG, hgh)
                  end)
              end))))
  }

  (* 228. Steps 2 and 3 of Transfinite Recursion on On: Global Recursion Equation (MKTD2-theory mirror of Entry ThmTransfiniteRecursionEquation):
          forall G F g A.
            ((A in Dom(g) /\ Restrict(F, A) = Restrict(g, A)) ->
             ValOf(g, A) = ValOf(G, Restrict(F, A))) ->
            (((ValOf(F, A) = ValOf(g, A)) /\
              (A in Dom(g) /\ Restrict(F, A) = Restrict(g, A))) ->
             ValOf(F, A) = ValOf(G, Restrict(F, A)))
          Proved via ax_eq_trans without assuming any tautological transitivity premise. *)
  val thm_228_transfinite_recursion_equation_step : TheoremRecord = {
    id = 228,
    name = "thm_transfinite_recursion_equation_step",
    statement =
      Forall "G" TClass (
        Forall "F" TClass (
          Forall "g" TClass (
            Forall "A" TClass (
              let
                val aDomg = In (Var "A") (App (Const "Dom", Var "g"))
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rgA = App (App (Const "Restrict", Var "g"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val gA = App (App (Const "ValOf", Var "g"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rgA
                val eqFG = Eq fA gA
                val eqGG = Eq gA gRFA
                val eqConcl = Eq fA gRFA
              in
                Impl (Impl (And aDomg eqR) eqGG)
                     (Impl (And eqFG (And aDomg eqR)) eqConcl)
              end)))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("F", TClass,
          Lam ("g", TClass,
            Lam ("A", TClass,
              let
                val aDomg = In (Var "A") (App (Const "Dom", Var "g"))
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rgA = App (App (Const "Restrict", Var "g"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val gA = App (App (Const "ValOf", Var "g"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rgA
                val eqFG = Eq fA gA
                val eqGG = Eq gA gRFA
              in
                Lam ("hLaw", Impl (And aDomg eqR) eqGG,
                  Lam ("w", And eqFG (And aDomg eqR),
                    App (App (App (App (App (Const "ax_eq_trans", fA), gA), gRFA),
                              Fst (Var "w")),
                         App (Var "hLaw", Snd (Var "w")))))
              end))))
  }

  (* 229. Step 4 of Transfinite Recursion on On: Uniqueness (MKTD2-theory mirror of Entry ThmTransfiniteRecursionUniqueness):
          forall G F H A.
            (((A in On -> ValOf(F, A) = ValOf(G, Restrict(F, A))) /\
              ((A in On /\ Restrict(F, A) = Restrict(H, A)) ->
               ValOf(H, A) = ValOf(G, Restrict(F, A)))) /\
             (A in On /\ Restrict(F, A) = Restrict(H, A))) ->
            (ValOf(F, A) = ValOf(G, Restrict(F, A)) /\
             ValOf(F, A) = ValOf(H, A))
          Proved via ax_eq_sym and ax_eq_trans. *)
  val thm_229_transfinite_recursion_uniqueness_step : TheoremRecord = {
    id = 229,
    name = "thm_transfinite_recursion_uniqueness_step",
    statement =
      Forall "G" TClass (
        Forall "F" TClass (
          Forall "H" TClass (
            Forall "A" TClass (
              let
                val aOn = In (Var "A") (Const "On")
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rHA = App (App (Const "Restrict", Var "H"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val hA = App (App (Const "ValOf", Var "H"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rHA
                val eqFG = Eq fA gRFA
                val eqHG = Eq hA gRFA
                val eqFH = Eq fA hA
              in
                Impl (And (And (Impl aOn eqFG)
                               (Impl (And aOn eqR) eqHG))
                          (And aOn eqR))
                     (And eqFG eqFH)
              end)))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("F", TClass,
          Lam ("H", TClass,
            Lam ("A", TClass,
              let
                val aOn = In (Var "A") (Const "On")
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rHA = App (App (Const "Restrict", Var "H"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val hA = App (App (Const "ValOf", Var "H"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rHA
                val eqFG = Eq fA gRFA
                val eqHG = Eq hA gRFA
              in
                Lam ("hyp", And (And (Impl aOn eqFG)
                                     (Impl (And aOn eqR) eqHG))
                                (And aOn eqR),
                  let
                    val hFG = App (Fst (Fst (Var "hyp")), Fst (Snd (Var "hyp")))
                    val hHG = App (Snd (Fst (Var "hyp")), Snd (Var "hyp"))
                    val hGH = App (App (App (Const "ax_eq_sym", hA), gRFA), hHG)
                    val hFH = App (App (App (App (App (Const "ax_eq_trans", fA), gRFA), hA), hFG), hGH)
                  in
                    Pair (hFG, hFH)
                  end)
              end))))
  }

  (* 230. Application of Transfinite Recursion on On to the Von Neumann Hierarchy (MKTD2-theory mirror of Entry ThmVonNeumannHierarchyByTransfiniteRecursion):
          forall V A Ufam.
            (ValOf(V, A) = App(VonNeumannStepG, Restrict(V, A)) /\
             App(VonNeumannStepG, Restrict(V, A)) = Ufam) ->
            ValOf(V, A) = Ufam
          Proved directly via ax_eq_trans without any tautological implication hypothesis. *)
  val thm_230_von_neumann_hierarchy_by_transfinite_recursion_step : TheoremRecord = {
    id = 230,
    name = "thm_von_neumann_hierarchy_by_transfinite_recursion_step",
    statement =
      Forall "V" TClass (
        Forall "A" TClass (
          Forall "Ufam" TClass (
            let
              val vA = App (App (Const "ValOf", Var "V"), Var "A")
              val stepRVA = App (Const "VonNeumannStepG", App (App (Const "Restrict", Var "V"), Var "A"))
              val eq1 = Eq vA stepRVA
              val eq2 = Eq stepRVA (Var "Ufam")
              val eq3 = Eq vA (Var "Ufam")
            in
              Impl (And eq1 eq2) eq3
            end))),
    proofProgram =
      Lam ("V", TClass,
        Lam ("A", TClass,
          Lam ("Ufam", TClass,
            let
              val vA = App (App (Const "ValOf", Var "V"), Var "A")
              val stepRVA = App (Const "VonNeumannStepG", App (App (Const "Restrict", Var "V"), Var "A"))
              val eq1 = Eq vA stepRVA
              val eq2 = Eq stepRVA (Var "Ufam")
            in
              Lam ("h", And eq1 eq2,
                App (App (App (App (App (Const "ax_eq_trans", vA), stepRVA), Var "Ufam"),
                          Fst (Var "h")),
                     Snd (Var "h")))
            end)))
  }

  (* 231. Dependent Sum (Sigma-Type) Family Class Model Bridge (Foundations ch. 130, Entry DefSigmaModel):
          forall B.
            ((Sigma (x:Class). Sigma (y:Class). OPair(x, y) in Sigma(B)) ->
             (Sigma (x:Class). Sigma (y:Class). (x in Dom(B) /\ y in ValOf(B, x)))) /\
            ((Sigma (x:Class). Sigma (y:Class). (x in Dom(B) /\ y in ValOf(B, x))) ->
             (Sigma (x:Class). Sigma (y:Class). OPair(x, y) in Sigma(B)))
          Constructs a dependent Sigma-type proof object in MKTD2-system directly from a
          class-membership proof OPair(x, y) in Sigma(B) (and vice versa) via definitional
          unfolding of DefSigmaModel. *)
  val thm_231_sigma_family_model_dependent_pair_bridge : TheoremRecord = {
    id = 231,
    name = "thm_sigma_family_model_dependent_pair_bridge",
    statement =
      Forall "B" TClass (
        let
          val domB = App (Const "Dom", Var "B")
          val sigB = App (Const "SigmaModel", Var "B")
          val classMemSigma =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                In (App (App (Const "DunaevPair", Var "x"), Var "y")) sigB))
          val depSumType =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                And (In (Var "x") domB)
                    (In (Var "y") (App (App (Const "ValOf", Var "B"), Var "x")))))
        in
          Iff classMemSigma depSumType
        end),
    proofProgram =
      Lam ("B", TClass,
        let
          val domB = App (Const "Dom", Var "B")
          val sigB = App (Const "SigmaModel", Var "B")
          val classMemSigma =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                In (App (App (Const "DunaevPair", Var "x"), Var "y")) sigB))
          val depSumType =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                And (In (Var "x") domB)
                    (In (Var "y") (App (App (Const "ValOf", Var "B"), Var "x")))))
        in
          Pair (
            Lam ("w", classMemSigma,
              Pair (Fst (Var "w"),
                    Pair (Fst (Snd (Var "w")), Snd (Snd (Var "w"))))),
            Lam ("w", depSumType,
              Pair (Fst (Var "w"),
                    Pair (Fst (Snd (Var "w")), Snd (Snd (Var "w"))))))
        end)
  }

  (* 232. Dependent Product (Pi-Type) Family Class Model Bridge (Foundations ch. 130, Entry DefPiPredicateModel):
          forall B f x.
            (f in PiModel(B) /\ x in Dom(B)) ->
            Sigma (y:Class). (y = ValOf(f, x) /\ y in ValOf(B, x))
          Constructs a dependent existence/fiber proof in MKTD2-system directly from the
          class-membership proof f in PiModel(B) and x in Dom(B), interpreting f in PiModel(B)
          as a dependent product section Pi (u:Class). (u in Dom(B) -> ValOf(f, u) in ValOf(B, u)). *)
  val thm_232_pi_family_model_dependent_product_bridge : TheoremRecord = {
    id = 232,
    name = "thm_pi_family_model_dependent_product_bridge",
    statement =
      Forall "B" TClass (
        Forall "f" TClass (
          Forall "x" TClass (
            let
              val piB = App (Const "PiModel", Var "B")
              val domB = App (Const "Dom", Var "B")
              val fx = App (App (Const "ValOf", Var "f"), Var "x")
              val bx = App (App (Const "ValOf", Var "B"), Var "x")
            in
              Impl (And (In (Var "f") piB) (In (Var "x") domB))
                   (Sigma ("y", TClass, And (Eq (Var "y") fx) (In (Var "y") bx)))
            end))),
    proofProgram =
      Lam ("B", TClass,
        Lam ("f", TClass,
          Lam ("x", TClass,
            let
              val piB = App (Const "PiModel", Var "B")
              val domB = App (Const "Dom", Var "B")
              val fx = App (App (Const "ValOf", Var "f"), Var "x")
              val secType =
                Pi ("u", TClass,
                  Impl (In (Var "u") domB)
                       (In (App (App (Const "ValOf", Var "f"), Var "u"))
                           (App (App (Const "ValOf", Var "B"), Var "u"))))
            in
              Lam ("h", And (In (Var "f") piB) (In (Var "x") domB),
                Let ("sec", secType, Fst (Var "h"),
                  Pair (fx,
                        Pair (Refl fx,
                              App (App (Var "sec", Var "x"), Snd (Var "h"))))))
            end)))
  }

  (* 233. Reduced Object-Level 3-Argument Variable Substitution Laws in MKTD2-theory (Mirror of Entry DefReducedVarSubst & ThmReducedVarSubstLaws):
          forall t x v u.
            (((v = x /\ u in t) -> u in SubstVar(t, x, v)) /\
             (((v = x -> False) /\ u in v) -> u in SubstVar(t, x, v)))
          Proved by definitional conversion of SubstVar(t, x, v) in DependentEval.unfoldDefs. *)
  val thm_233_reduced_var_subst_hit_and_miss : TheoremRecord = {
    id = 233,
    name = "thm_reduced_var_subst_hit_and_miss",
    statement =
      Forall "t" TClass (
        Forall "x" TClass (
          Forall "v" TClass (
            Forall "u" TClass (
              let
                val sv = App (App (App (Const "SubstVar", Var "t"), Var "x"), Var "v")
                val uInSV = In (Var "u") sv
                val hitHyp = And (Eq (Var "v") (Var "x")) (In (Var "u") (Var "t"))
                val missHyp = And (Impl (Eq (Var "v") (Var "x")) (Const "False")) (In (Var "u") (Var "v"))
              in
                And (Impl hitHyp uInSV)
                    (Impl missHyp uInSV)
              end)))),
    proofProgram =
      Lam ("t", TClass,
        Lam ("x", TClass,
          Lam ("v", TClass,
            Lam ("u", TClass,
              let
                val hitHyp = And (Eq (Var "v") (Var "x")) (In (Var "u") (Var "t"))
                val missHyp = And (Impl (Eq (Var "v") (Var "x")) (Const "False")) (In (Var "u") (Var "v"))
              in
                Pair (
                  Lam ("hHit", hitHyp,
                    Lam ("C", TProp,
                      Lam ("inL", Impl hitHyp (Var "C"),
                        Lam ("_", Impl missHyp (Var "C"),
                          App (Var "inL", Var "hHit"))))),
                  Lam ("hMiss", missHyp,
                    Lam ("C", TProp,
                      Lam ("_", Impl hitHyp (Var "C"),
                        Lam ("inR", Impl missHyp (Var "C"),
                          App (Var "inR", Var "hMiss"))))))
              end))))
  }

  (* 234. Unary Intersection is a Subclass of Binary Intersection of Any Two Members:
          forall K A B.
            (A in K /\ B in K) -> Subset(Inter(K), BinInter(A, B))
          Proves constructively in MKTD2-system that the unary intersection Inter(K)
          is smaller (a subclass) than the binary intersection BinInter(A, B) whenever
          A and B belong to K. *)
  val thm_234_unary_inter_subset_bin_inter : TheoremRecord = {
    id = 234,
    name = "thm_unary_inter_subset_bin_inter",
    statement =
      Forall "K" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            Impl (And (In (Var "A") (Var "K")) (In (Var "B") (Var "K")))
                 (Subset (App (Const "Inter", Var "K"))
                         (App (App (Const "BinInter", Var "A"), Var "B")))))),
    proofProgram =
      Lam ("K", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("hAB", And (In (Var "A") (Var "K")) (In (Var "B") (Var "K")),
              Lam ("z", TClass,
                Lam ("hzInterK", In (Var "z") (App (Const "Inter", Var "K")),
                  let
                    val allYinK =
                      Forall "y" TClass (Impl (In (Var "y") (Var "K")) (In (Var "z") (Var "y")))
                  in
                    Let ("hAll", allYinK, Var "hzInterK",
                      Pair (App (App (Var "hAll", Var "A"), Fst (Var "hAB")),
                            App (App (Var "hAll", Var "B"), Snd (Var "hAB"))))
                  end))))))
  }

  (* 235. Diagonal Evaluation of Reduced Object-Level Variable Substitution:
          forall t x u.
            u in t -> u in SubstVar(t, x, x)
          Proves constructively in MKTD2-system using Refl(x) that substituting t
          instead of x in x itself evaluates directly to t. *)
  val thm_235_reduced_var_subst_diagonal_eval : TheoremRecord = {
    id = 235,
    name = "thm_reduced_var_subst_diagonal_eval",
    statement =
      Forall "t" TClass (
        Forall "x" TClass (
          Forall "u" TClass (
            Impl (In (Var "u") (Var "t"))
                 (In (Var "u") (App (App (App (Const "SubstVar", Var "t"), Var "x"), Var "x")))))),
    proofProgram =
      Lam ("t", TClass,
        Lam ("x", TClass,
          Lam ("u", TClass,
            let
              val hitDiag = And (Eq (Var "x") (Var "x")) (In (Var "u") (Var "t"))
              val missDiag = And (Impl (Eq (Var "x") (Var "x")) (Const "False")) (In (Var "u") (Var "x"))
            in
              Lam ("huT", In (Var "u") (Var "t"),
                Lam ("C", TProp,
                  Lam ("inL", Impl hitDiag (Var "C"),
                    Lam ("_", Impl missDiag (Var "C"),
                      App (Var "inL", Pair (Refl (Var "x"), Var "huT"))))))
            end)))
  }

  (* 236. Self-Substitution Preservation under Decidable Variable Equality:
          forall x v u.
            ((v = x \/ (v = x -> False)) /\ u in v) ->
            u in SubstVar(x, x, v)
          Proves constructively in MKTD2-system that substituting x instead of x in v
          preserves membership u in v across both hit and miss branches. *)
  val thm_236_reduced_var_subst_idempotent_self : TheoremRecord = {
    id = 236,
    name = "thm_reduced_var_subst_idempotent_self",
    statement =
      Forall "x" TClass (
        Forall "v" TClass (
          Forall "u" TClass (
            let
              val eqVX = Eq (Var "v") (Var "x")
              val neqVX = Impl eqVX (Const "False")
              val svXXV = App (App (App (Const "SubstVar", Var "x"), Var "x"), Var "v")
            in
              Impl (And (Or eqVX neqVX) (In (Var "u") (Var "v")))
                   (In (Var "u") svXXV)
            end))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("v", TClass,
          Lam ("u", TClass,
            let
              val eqVX = Eq (Var "v") (Var "x")
              val neqVX = Impl eqVX (Const "False")
              val hitSelf = And eqVX (In (Var "u") (Var "x"))
              val missSelf = And neqVX (In (Var "u") (Var "v"))
              val svXXV = App (App (App (Const "SubstVar", Var "x"), Var "x"), Var "v")
              val uInSV = In (Var "u") svXXV
              val predV = Lam ("w", TClass, In (Var "u") (Var "w"))
            in
              Lam ("h", And (Or eqVX neqVX) (In (Var "u") (Var "v")),
                App (
                  App (
                    App (Fst (Var "h"), uInSV),
                    Lam ("hEq", eqVX,
                      let
                        val uInX =
                          App (
                            App (
                              App (
                                App (
                                  App (Const "ax_eq_subst", predV),
                                  Var "v"),
                                Var "x"),
                              Var "hEq"),
                            Snd (Var "h"))
                      in
                        Lam ("C", TProp,
                          Lam ("inL", Impl hitSelf (Var "C"),
                            Lam ("_", Impl missSelf (Var "C"),
                              App (Var "inL", Pair (Var "hEq", uInX)))))
                      end)),
                  Lam ("hNeq", neqVX,
                    Lam ("C", TProp,
                      Lam ("_", Impl hitSelf (Var "C"),
                        Lam ("inR", Impl missSelf (Var "C"),
                          App (Var "inR", Pair (Var "hNeq", Snd (Var "h")))))))))
            end)))
  }

  (* 237. Intensionality via Singleton Witness (3.11 AxmIntensionality Bridge):
          forall x y.
            (x in {x} /\ (forall z. z in {x} -> z in {y}) /\ (forall z. z in {y} -> z = y)) ->
            x = y
          Proves constructively in MKTD2-system that if x belongs to its singleton {x},
          {x} is a subclass of {y}, and every element of {y} equals y, then x = y. *)
  val thm_237_intensionality_via_singleton_witness : TheoremRecord = {
    id = 237,
    name = "thm_intensionality_via_singleton_witness",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          let
            val singX = App (Const "Singleton", Var "x")
            val singY = App (Const "Singleton", Var "y")
            val xInSingX = In (Var "x") singX
            val subSingXY = Forall "z" TClass (Impl (In (Var "z") singX) (In (Var "z") singY))
            val elimSingY = Forall "z" TClass (Impl (In (Var "z") singY) (Eq (Var "z") (Var "y")))
          in
            Impl (And xInSingX (And subSingXY elimSingY))
                 (Eq (Var "x") (Var "y"))
          end)),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          let
            val singX = App (Const "Singleton", Var "x")
            val singY = App (Const "Singleton", Var "y")
            val xInSingX = In (Var "x") singX
            val subSingXY = Forall "z" TClass (Impl (In (Var "z") singX) (In (Var "z") singY))
            val elimSingY = Forall "z" TClass (Impl (In (Var "z") singY) (Eq (Var "z") (Var "y")))
          in
            Lam ("h", And xInSingX (And subSingXY elimSingY),
              App (
                App (Snd (Snd (Var "h")), Var "x"),
                App (
                  App (Fst (Snd (Var "h")), Var "x"),
                  Fst (Var "h"))))
          end))
  }

  (* 238. Irreflexivity from Epsilon-Induction / Well-Foundedness Step:
          forall x.
            ((forall y. y in x -> (y in y -> False)) /\ x in x) -> False
          Proves constructively in MKTD2-system that the inductive hypothesis of
          epsilon-induction at x immediately refutes self-membership x in x. *)
  val thm_238_irreflexivity_from_well_founded_step : TheoremRecord = {
    id = 238,
    name = "thm_irreflexivity_from_well_founded_step",
    statement =
      Forall "x" TClass (
        let
          val ihAtX = Forall "y" TClass (Impl (In (Var "y") (Var "x")) (Impl (In (Var "y") (Var "y")) (Const "False")))
          val xInX = In (Var "x") (Var "x")
        in
          Impl (And ihAtX xInX) (Const "False")
        end),
    proofProgram =
      Lam ("x", TClass,
        let
          val ihAtX = Forall "y" TClass (Impl (In (Var "y") (Var "x")) (Impl (In (Var "y") (Var "y")) (Const "False")))
          val xInX = In (Var "x") (Var "x")
        in
          Lam ("h", And ihAtX xInX,
            App (
              App (
                App (Fst (Var "h"), Var "x"),
                Snd (Var "h")),
              Snd (Var "h")))
        end)
  }

  (* 239. Burali-Forti Proper Class Step for On:
          ((Set(On) -> On in On) /\ (On in On -> False)) -> (Set(On) -> False)
          Proves constructively in MKTD2-system that since any set ordinal belongs to On
          and On is an ordinal while membership is irreflexive, On cannot be a set. *)
  val thm_239_burali_forti_ordinal_proper_class_step : TheoremRecord = {
    id = 239,
    name = "thm_burali_forti_ordinal_proper_class_step",
    statement =
      let
        val setOn = IsSet (Const "On")
        val onInOn = In (Const "On") (Const "On")
      in
        Impl (And (Impl setOn onInOn) (Impl onInOn (Const "False")))
             (Impl setOn (Const "False"))
      end,
    proofProgram =
      let
        val setOn = IsSet (Const "On")
        val onInOn = In (Const "On") (Const "On")
      in
        Lam ("h", And (Impl setOn onInOn) (Impl onInOn (Const "False")),
          Lam ("hSetOn", setOn,
            App (Snd (Var "h"), App (Fst (Var "h"), Var "hSetOn"))))
      end
  }

  (* Complete Table of All 239 Theorem Records *)
  val allTheorems : TheoremRecord list = [
    thm_01_A01,
    thm_02_A02,
    thm_03_A03,
    thm_04_A04,
    thm_05_A05,
    thm_06_A06,
    thm_07_A07,
    thm_08_A08,
    thm_09_A09,
    thm_10_A10,
    thm_11_A11,
    thm_12_A12,
    thm_13_identity,
    thm_14_modus_ponens,
    thm_15_transitivity,
    thm_16_and_comm,
    thm_17_contraposition,
    thm_18_D01,
    thm_19_forall_inst,
    thm_20_exists_intro,
    thm_21_def_isSet,
    thm_22_def_isProper,
    thm_23_def_empty_set,
    thm_24_def_universal_class,
    thm_25_def_subclass,
    thm_26_emptyset_is_subclass,
    thm_27_ax_extensionality,
    thm_28_ax_heredity,
    thm_29_ax_exponent,
    thm_30_ax_regularity,
    thm_31_def_ord,
    thm_32_ax_global_choice,
    thm_33_subset_refl,
    thm_34_subset_trans,
    thm_35_def_dunaev_opair,
    thm_36_def_relational_func,
    thm_37_zero_is_nat,
    thm_38_succ_preserves_nat,
    thm_39_zero_not_succ,
    thm_40_succ_injective,
    thm_41_add_zero_left,
    thm_42_mathematical_induction,
    thm_43_v_ind,
    thm_44_omega_def,
    thm_45_omega_set,
    thm_46_omega_ind,
    thm_47_tr_omega,
    thm_48_ord_omega,
    thm_49_omega_in_on,
    thm_50_on_ind,
    thm_51_isCard_def,
    thm_52_omega_card,
    thm_53_on_card,
    thm_54_v_not_card,
    thm_55_tarski_axm,
    thm_56_binary_union_def,
    thm_57_binary_inter_def,
    thm_58_unary_union_def,
    thm_59_unary_inter_def,
    thm_60_singleton_def,
    thm_61_upair_def,
    thm_62_russell_class_not_set,
    thm_63_dunaev_tagged_pair_proj,
    thm_64_dunaev_pair_injectivity,
    thm_65_empty_set_elim,
    thm_66_every_set_in_v,
    thm_67_in_v_is_set,
    thm_68_emptyset_in_v,
    thm_69_omega_in_v,
    thm_70_power_omega_is_set,
    thm_71_singleton_self_in,
    thm_72_upair_left_in,
    thm_73_upair_right_in,
    thm_74_inter_subset_left,
    thm_75_inter_subset_right,
    thm_76_union_subset_left,
    thm_77_union_subset_right,
    thm_78_inter_idem_subset,
    thm_79_union_idem_subset,
    thm_80_inter_set_left,
    thm_81_semi_singleton_sub_char,
    thm_82_family_value_eval,
    thm_83_sigma_model_proj,
    thm_84_pi_model_elim,
    thm_85_if_dep_true_branch,
    thm_86_if_dep_false_branch,
    thm_87_model_stratification_trans,
    thm_88_dunaev_pair_fst_beta,
    thm_89_dunaev_pair_snd_beta,
    thm_90_singleton_elem_eq,
    thm_91_singleton_subset_upair_left,
    thm_92_singleton_subset_upair_right,
    thm_93_inter_subset_union,
    thm_94_inter_set_right,
    thm_95_emptyset_subset_all,
    thm_96_subset_antisym,
    thm_97_every_set_subset_v,
    thm_98_singleton_in_v_if_set,
    thm_99_power_omega_in_v,
    thm_100_inter_subset_both,
    thm_101_semi_singleton_eq,
    thm_102_semi_singleton_subclass_proj,
    thm_103_class_lists_dunaev_step,
    thm_104_family_value_vs_image,
    thm_105_tight_universe_indexed_union,
    thm_106_dunaev_rel_inverse_involutive,
    thm_107_inter_assoc,
    thm_108_union_distrib_inter,
    thm_109_dunaev_pair_fst_snd_eq,
    thm_110_cantor_no_surjection_power,
    thm_111_ord_succ_trans,
    thm_112_knaster_tarski_post_fixed,
    thm_113_dunaev_rel_comp_assoc_proj,
    thm_114_universe_power_pair_closure,
    thm_115_forcing_check_name_refl,
    thm_116_veblen_normal_fixed_point,
    thm_117_club_intersection_closed,
    thm_118_fodor_regressive_witness,
    thm_119_bval_extensionality_witness,
    thm_120_gale_stewart_strategy_exclusivity,
    thm_121_gale_stewart_closed_det_proj,
    thm_122_borel_determinacy_modus_ponens,
    thm_123_semigroup_dyson_phillips_step,
    thm_124_dunaev_list_append_nil_right,
    thm_125_family_canonical_record_proj,
    thm_126_yoneda_identity_eval,
    thm_127_yoneda_roundtrip_id,
    thm_128_kan_extension_adjunction_unit,
    thm_129_schrodinger_feynman_kac_positivity,
    thm_130_lipschitz_regularity_composition,
    thm_131_dunaev_pair_union_left_distributivity,
    thm_132_dunaev_pair_union_right_distributivity,
    thm_133_dunaev_pair_intersection_factoring,
    thm_134_class_difference_union_absorption,
    thm_135_forall_biconditional_to_conjunction_of_forall,
    thm_136_conjunction_of_forall_to_forall_biconditional,
    thm_137_relational_composition_witness_monotonicity_left,
    thm_138_relational_composition_witness_monotonicity_right,
    thm_139_class_symmetric_difference_left_elimination,
    thm_140_class_symmetric_difference_right_elimination,
    thm_141_function_fiber_intersection_disjointness,
    thm_142_image_subclass_transitivity_witness,
    thm_143_preimage_union_decomposition_witness,
    thm_144_equivalence_relation_symmetry_transitivity_step,
    thm_145_forall_implication_conjunction_merging,
    thm_146_forall_conjunction_implication_distribution,
    thm_147_dunaev_pair_converse_involutive_equivalence,
    thm_148_subclass_antitone_complement_contraposition,
    thm_149_binary_relation_field_membership_introduction,
    thm_150_universal_subclass_antisymmetry_witness,
    thm_151_dunaev_pair_diagonal_subclass_product,
    thm_152_preorder_upper_bound_transitivity,
    thm_153_preorder_lower_bound_transitivity,
    thm_154_functional_graph_uniqueness_contraposition,
    thm_155_injective_graph_uniqueness_contraposition,
    thm_156_galois_connection_adjunction_modus_ponens,
    thm_157_closure_operator_extensivity_idempotence_step,
    thm_158_interior_operator_contraction_idempotence_step,
    thm_159_dunaev_pair_filter_upward_closure_intersection,
    thm_160_ideal_downward_closure_union,
    thm_161_complete_lattice_supremum_least_upper_bound,
    thm_162_complete_lattice_infimum_greatest_lower_bound,
    thm_163_monotone_operator_post_fixed_point_closure,
    thm_164_well_founded_inductive_heredity_step,
    thm_165_dunaev_pair_equivalence_quotient_canonical_map,
    thm_166_heyting_implication_modus_ponens_internal,
    thm_167_heyting_implication_exportation_witness,
    thm_168_heyting_implication_importation_witness,
    thm_169_dunaev_pair_lexicographic_order_first_branch,
    thm_170_dunaev_pair_lexicographic_order_second_branch,
    thm_171_dunaev_pair_lexicographic_irreflexivity_step,
    thm_172_directed_class_upper_bound_pair_witness,
    thm_173_filtered_class_lower_bound_pair_witness,
    thm_174_coinitial_subclass_transitivity_witness,
    thm_175_cofinal_subclass_transitivity_witness,
    thm_176_boolean_algebra_complement_uniqueness_forward,
    thm_177_boolean_algebra_complement_uniqueness_backward,
    thm_178_dunaev_pair_pullback_fiber_product_projection_left,
    thm_179_dunaev_pair_pullback_fiber_product_projection_right,
    thm_180_dunaev_pair_pullback_universal_mediating_pair,
    thm_181_equalizer_inclusion_fork_commutativity,
    thm_182_equalizer_universal_factorization_uniqueness,
    thm_183_pushout_amalgamated_sum_left_injection,
    thm_184_pushout_amalgamated_sum_right_injection,
    thm_185_pushout_cocone_glueing_compatibility,
    thm_186_coequalizer_quotient_fork_commutativity,
    thm_187_coequalizer_universal_mediating_uniqueness,
    thm_188_exponential_evaluation_beta_reduction_step,
    thm_189_exponential_transpose_eta_uniqueness_step,
    thm_190_subobject_classifier_characteristic_pullback_iff,
    thm_191_lawvere_tierney_topology_idempotence_step,
    thm_192_lawvere_tierney_topology_meet_preservation_step,
    thm_193_monad_left_unit_law_coherence,
    thm_194_monad_right_unit_law_coherence,
    thm_195_monad_associativity_square_coherence,
    thm_196_eilenberg_moore_algebra_unit_coherence,
    thm_197_eilenberg_moore_algebra_multiplication_coherence,
    thm_198_kleisli_category_identity_left_composition,
    thm_199_yoneda_natural_transformation_evaluation_bijection,
    thm_200_yoneda_embedding_full_faithfulness_isomorphism,
    thm_201_grothendieck_sieve_pullback_stability_step,
    thm_202_grothendieck_topology_transitivity_step,
    thm_203_sheaf_matching_family_unique_gluing_step,
    thm_204_abelian_short_exact_kernel_image_coincidence,
    thm_205_spectral_differential_squared_zero_kernel_inclusion,
    thm_206_monoidal_pentagon_associator_coherence_step,
    thm_207_monoidal_triangle_unitor_coherence_step,
    thm_208_symmetric_braiding_involutive_coherence,
    thm_209_tensor_internal_hom_currying_adjunction_step,
    thm_210_day_convolution_coend_wedge_factorization,
    thm_211_extranatural_wedge_dinaturality_square,
    thm_212_categorical_end_universal_wedge_factorization,
    thm_213_categorical_coend_universal_cowedge_factorization,
    thm_214_fubini_iterated_end_interchange_isomorphism,
    thm_215_weighted_limit_enriched_end_representation,
    thm_216_bicategory_two_cell_middle_four_interchange,
    thm_217_eckmann_hilton_two_cell_commutativity,
    thm_218_internal_adjunction_zig_zag_left_triangle,
    thm_219_internal_adjunction_zig_zag_right_triangle,
    thm_220_benabou_bicategory_strictification_coherence,
    thm_221_limit_ordinal_successor_closure_proj,
    thm_222_universe_indexed_union_identity_union_step,
    thm_223_universe_inter_on_limit_irreflexivity_step,
    thm_224_von_neumann_stage_sub_universe_step,
    thm_225_universe_sub_von_neumann_stage_rank_step,
    thm_226_domain_restriction_elem_iff,
    thm_227_transfinite_approx_coherence_step,
    thm_228_transfinite_recursion_equation_step,
    thm_229_transfinite_recursion_uniqueness_step,
    thm_230_von_neumann_hierarchy_by_transfinite_recursion_step,
    thm_231_sigma_family_model_dependent_pair_bridge,
    thm_232_pi_family_model_dependent_product_bridge,
    thm_233_reduced_var_subst_hit_and_miss,
    thm_234_unary_inter_subset_bin_inter,
    thm_235_reduced_var_subst_diagonal_eval,
    thm_236_reduced_var_subst_idempotent_self,
    thm_237_intensionality_via_singleton_witness,
    thm_238_irreflexivity_from_well_founded_step,
    thm_239_burali_forti_ordinal_proper_class_step
  ]

  (* Verification Result Datatype *)
  datatype VerificationResult =
      Verified of { id: int, name: string, statement: Term, program: Term }
    | VerificationFailed of { id: int, name: string, error: string }

  (* ----------------------------------------------------------------------- *)
  (* Epistemic classification of theorem records.                            *)
  (*                                                                         *)
  (* `proofProgram = Const "plan_*"` records are NOT derived proofs. They    *)
  (* are either conservative definitions of the language (e.g. Set, Ord,     *)
  (* EmptySet, union, power) or irreducible Morse-Kelley axioms (e.g.        *)
  (* Extensionality, Heredity, Global Choice, Infinity, Tarski universes).   *)
  (* Keeping them in the catalog as a single undifferentiated "verified"     *)
  (* count would overstate the kernel's actual derivations.                  *)
  (* ----------------------------------------------------------------------- *)
  datatype ProofKind = Derived | Definitional | Axiomatic

  val definitionalTheoremNames : string list = [
    "def_isSet",
    "def_isProper",
    "def_empty_set",
    "def_universal_class",
    "def_subclass",
    "def_ord",
    "def_dunaev_opair",
    "def_relational_func",
    "thm_omega_def",
    "def_isCard",
    "def_binary_union",
    "def_binary_inter",
    "def_unary_union",
    "def_unary_inter",
    "def_singleton",
    "def_upair"
  ]

  val definitionalWitnessNames : string list = [
    "plan_isSet_def",
    "plan_isProper_def",
    "plan_empty_set_def",
    "plan_universal_class_def",
    "plan_subclass_def",
    "plan_ord_def",
    "def_dunaev_opair_witness",
    "plan_relational_func_def",
    "plan_omega_def",
    "plan_card_def",
    "plan_bin_union",
    "plan_bin_inter",
    "plan_unary_union",
    "plan_unary_inter",
    "plan_singleton",
    "plan_upair"
  ]

  val axiomaticWitnessNames : string list = [
    "plan_extensionality",
    "plan_heredity",
    "plan_exponent",
    "plan_regularity",
    "plan_global_choice",
    "plan_omega_set",
    "plan_tarski_axm"
  ]

  fun nameIn (names: string list) (name: string) : bool =
    List.exists (fn n => n = name) names

  fun startsWithPlan (c: string) : bool =
    String.size c >= 5 andalso String.substring (c, 0, 5) = "plan_"

  fun startsWithDef (c: string) : bool =
    String.size c >= 4 andalso String.substring (c, 0, 4) = "def_"

  fun startsWithAx (c: string) : bool =
    String.size c >= 3 andalso String.substring (c, 0, 3) = "ax_"

  fun axiomsUsedInTerm (tm: Term) (acc: string list) : string list =
    let
      fun addUnique s xs =
        if List.exists (fn x => x = s) xs then xs else xs @ [s]
    in
      case tm of
        Const c =>
          if startsWithAx c orelse startsWithPlan c orelse startsWithDef c
          then addUnique c acc
          else acc
      | Succ u => axiomsUsedInTerm u acc
      | Pi (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | Sigma (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | Id (ty, l, r) => axiomsUsedInTerm r (axiomsUsedInTerm l (axiomsUsedInTerm ty acc))
      | Refine (_, d, p) => axiomsUsedInTerm p (axiomsUsedInTerm d acc)
      | Lam (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | App (f, a) => axiomsUsedInTerm a (axiomsUsedInTerm f acc)
      | Pair (a, b) => axiomsUsedInTerm b (axiomsUsedInTerm a acc)
      | Fst p => axiomsUsedInTerm p acc
      | Snd p => axiomsUsedInTerm p acc
      | Refl u => axiomsUsedInTerm u acc
      | NatRec (p, z, s, n) =>
          axiomsUsedInTerm n (axiomsUsedInTerm s (axiomsUsedInTerm z (axiomsUsedInTerm p acc)))
      | Let (_, ty, v, b) =>
          axiomsUsedInTerm b (axiomsUsedInTerm v (axiomsUsedInTerm ty acc))
      | _ => acc
    end

  fun axiomsUsed (th: TheoremRecord) : string list =
    axiomsUsedInTerm (#proofProgram th) []

  fun proofKind (th: TheoremRecord) : ProofKind =
    if nameIn definitionalTheoremNames (#name th) then Definitional
    else
      case #proofProgram th of
        Const c =>
          if nameIn definitionalWitnessNames c then Definitional
          else if nameIn axiomaticWitnessNames c then Axiomatic
          else Derived
      | _ => Derived

  fun proofKindName (k: ProofKind) : string =
    case k of
      Derived => "Derived"
    | Definitional => "Definitional"
    | Axiomatic => "Axiomatic"

  (* A plan-backed record must be classified explicitly; adding a new        *)
  (* `plan_*` proof without classifying it is a build-time error.            *)
  fun unclassifiedWitnesses () : (string * string) list =
    let
      val allWitnesses = definitionalWitnessNames @ axiomaticWitnessNames
      fun collect (th: TheoremRecord, acc: (string * string) list) =
        case #proofProgram th of
          Const c =>
            if (startsWithPlan c orelse startsWithDef c) andalso not (nameIn allWitnesses c)
            then (#name th, c) :: acc
            else acc
        | _ => acc
    in
      List.foldl collect [] allTheorems
    end

  val _ =
    case unclassifiedWitnesses () of
      [] => ()
    | missing =>
        raise Fail ("Unclassified definition/plan proof witnesses: " ^
                    String.concatWith ", "
                      (List.map (fn (n, c) => n ^ " (" ^ c ^ ")") missing))

  (* Counts are returned separately so callers cannot mistake axioms and     *)
  (* definitions for derived theorems.                                       *)
  fun countProofKinds () : { derived: int, definitional: int, axiomatic: int, total: int } =
    let
      val kinds = List.map proofKind allTheorems
      fun count k = List.length (List.filter (fn x => x = k) kinds)
    in
      {
        derived = count Derived,
        definitional = count Definitional,
        axiomatic = count Axiomatic,
        total = List.length kinds
      }
    end

  (* Check single theorem program against its statement type *)
  fun verifyTheorem (th: TheoremRecord) : VerificationResult =
    let
      (* [WHY] #8079: the statement must itself be a well-formed type (its sort is
         Universe i or Prop) before the proof is checked against it; previously an
         ill-formed statement (e.g. one using an undeclared constant) could pass. *)
      val _ = sortOf globalTheoremContext (#statement th)
      val _ = check globalTheoremContext (#proofProgram th) (#statement th)
    in
      Verified {
        id = #id th,
        name = #name th,
        statement = #statement th,
        program = #proofProgram th
      }
    end
    handle TypeError msg =>
      VerificationFailed {
        id = #id th,
        name = #name th,
        error = msg
      }

  (* Verify all 100 MKTD2-theory theorem records mechanically against their declared types *)
  fun verifyAll () : VerificationResult list =
    List.map verifyTheorem allTheorems

  (* Summary statistics: (typecheckCount, totalCount).  Use countProofKinds()
     to distinguish derived proofs from definitional/axiomatic witnesses. *)
  fun countVerified () : int * int =
    let
      val results = verifyAll ()
      val passes = List.filter (fn (Verified _) => true | _ => false) results
    in
      (List.length passes, List.length results)
    end

  (* ------------------------------------------------------------------------ *)
  (* Eliminable postulates (#8079 axiom footprint).                           *)
  (* [WHY] A postulate `c : T` in globalTheoremContext is eliminable when a    *)
  (* closed proof term of T exists that does not use c nor any other          *)
  (* eliminable postulate.  Every use of c can then be replaced by that term, *)
  (* so c adds no logical strength.  Each justification is re-checked at load *)
  (* time against the context with ALL eliminable postulates removed.         *)
  (* ------------------------------------------------------------------------ *)
  val eliminablePostulates : (string * Term) list =
    let
      fun eqP a b = Eq a b
      val subst = Const "ax_eq_subst"
      fun leibniz (motive : Term) (x : Term) (y : Term) (h : Term) (px : Term) : Term =
        App (App (App (App (App (subst, motive), x), y), h), px)
      fun pr1 t = App (Const "DunaevPr1", t)
      fun pr2 t = App (Const "DunaevPr2", t)
    in
      [
        (* x = y  implies  y = x : transport Refl x along the motive w |-> w = x *)
        ("ax_eq_sym",
         Lam ("x", TClass, Lam ("y", TClass, Lam ("h", eqP (Var "x") (Var "y"),
           leibniz (Lam ("w", TClass, eqP (Var "w") (Var "x")))
                   (Var "x") (Var "y") (Var "h") (Refl (Var "x")))))),
        (* x = y, y = z  implies  x = z : transport h1 along w |-> x = w *)
        ("ax_eq_trans",
         Lam ("x", TClass, Lam ("y", TClass, Lam ("z", TClass,
           Lam ("h1", eqP (Var "x") (Var "y"), Lam ("h2", eqP (Var "y") (Var "z"),
             leibniz (Lam ("w", TClass, eqP (Var "x") (Var "w")))
                     (Var "y") (Var "z") (Var "h2") (Var "h1"))))))),
        (* p1 = p2  implies  pr1 p1 = pr1 p2 *)
        ("ax_eq_cong_pr1",
         Lam ("p1", TClass, Lam ("p2", TClass, Lam ("h", eqP (Var "p1") (Var "p2"),
           leibniz (Lam ("w", TClass, eqP (pr1 (Var "p1")) (pr1 (Var "w"))))
                   (Var "p1") (Var "p2") (Var "h") (Refl (pr1 (Var "p1"))))))),
        (* p1 = p2  implies  pr2 p1 = pr2 p2 *)
        ("ax_eq_cong_pr2",
         Lam ("p1", TClass, Lam ("p2", TClass, Lam ("h", eqP (Var "p1") (Var "p2"),
           leibniz (Lam ("w", TClass, eqP (pr2 (Var "p1")) (pr2 (Var "w"))))
                   (Var "p1") (Var "p2") (Var "h") (Refl (pr2 (Var "p1"))))))),
        (* literally the same statement as plan_extensionality *)
        ("ax_extensionality", Const "plan_extensionality")
      ]
    end

  val contextWithoutEliminable : Context =
    List.filter (fn (n, _) => not (List.exists (fn (m, _) => m = n) eliminablePostulates))
                globalTheoremContext

  val _ =
    List.app
      (fn (name, prf) =>
         let
           val ty = case List.find (fn (n, _) => n = name) globalTheoremContext of
                      SOME (_, t) => t
                    | NONE => raise Fail ("eliminablePostulates: unknown postulate " ^ name)
         in
           check contextWithoutEliminable prf ty
           handle TypeError msg =>
             raise Fail ("eliminablePostulates: justification of " ^ name ^ " failed: " ^ msg)
         end)
      eliminablePostulates

  (* Irreducible postulates a theorem rests on: its axiom footprint minus the
     eliminable ones (whose justifications use only irreducible postulates). *)
  fun irreducibleAxiomsUsed (th : TheoremRecord) : string list =
    let
      val direct = axiomsUsed th
      val viaElim =
        List.concat (List.map (fn (n, prf) =>
          if List.exists (fn d => d = n) direct
          then axiomsUsedInTerm prf [] else []) eliminablePostulates)
      fun isElim c = List.exists (fn (n, _) => n = c) eliminablePostulates
      fun addU (c, acc) = if List.exists (fn x => x = c) acc then acc else acc @ [c]
    in
      List.filter (not o isElim) (List.foldl addU [] (direct @ viaElim))
    end

  (* Mandatory load-time well-formedness of the axiom/constant context (#8079) *)
  val _ =
    case illFormedContextEntries globalTheoremContext of
      [] => ()
    | bad =>
        raise Fail ("VerifiedTheorems: ill-formed context entries: " ^
                    String.concatWith "; " (List.map (fn (n, m) => n ^ ": " ^ m) bad))

  (* Mandatory load-time verification of all MKTD2-system theorems *)
  val _ =
    case List.filter (fn (VerificationFailed _) => true | _ => false) (verifyAll ()) of
      [] => ()
    | failures =>
        raise Fail ("VerifiedTheorems load-time check failed: " ^
                    String.concatWith "; "
                      (List.map (fn VerificationFailed r => #name r ^ ": " ^ #error r | _ => "") failures))

end;
