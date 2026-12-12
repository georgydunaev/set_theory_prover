(**
  set_theory_prover/program/mktd3/verified_theorems.ML
  Verified Mathematical Theorems and Proof Programs in Obelisk Dependent Language
  (MKTD3-framework / MKTD3-system / MKTD3-prover / MKTD3-theory).

  FOUNDATIONAL TRUTH SOURCE (MKTD1-system & MKTD3-system Alignment):
    - Primary Mathematical Definitions (MKTD1-theory): program/types/foundations.ML (Georgy Dunaev, Jul 28 2026)
    - Sequent Calculus & Inference Rules (MKTD1-system): program/newchecker.ML (Georgy Dunaev, Mar 13 2026)
    - Dependent Type Kernel (MKTD3-system): program/mktd3/dependent_eval.ML, program/mktd3/dependent_typechecker.ML

  INVARIANT:
    "Every theorem should have at least a mock (or a plan) of proof which your
     new ai-developed checker will verify. It is not okay to say that something
     is verified, unless you have a program with such type."

    Every theorem in this MKTD3-theory index is paired with an explicit proof
    program (term) that strictly type-checks against its theorem type using
    DependentTypeChecker in MKTD3-system.

    EPISTEMIC NOTE: a record whose whole proof is one postulate (`Const "pst_*"` or `Const "axm_*"`,
    `Const "def_*"`) is not a derivation. `proofKind` classifies it as either
    Definitional (conservative definitions of Set, Proper, EmptySet, V, Ord, union, ...)
    or Axiomatic (the class-theory axioms of mktdAxiomTable: Extensionality, Heredity,
    Power, Regularity, Infinity, Tarski universes, Global Choice).
    `countProofKinds()` reports the three counts separately, and the module refuses
    to load an unclassified one or any `plan_` postulate (#8114).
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
  (* [WHY] #8096 step 3: impredicative existential (DependentEval.existsP), a proposition like
     Or. ExIntro / ExElim are its introduction and elimination. *)
  fun Exists x sort body = DependentEval.existsP (x, sort, body)
  (* the proof of True (True := Pi P:Prop. P -> P, definitionTable) *)
  val TrueIntro = Lam ("P", TProp, Lam ("h", Var "P", Var "h"))
  (* ExIntro (x, sort, body) w prf : Exists x sort body, given prf : body[w/x] *)
  fun ExIntro (x, sort, body) (w: Term) (prf: Term) : Term =
    let
      val used = x :: DependentEval.freeVars sort @ DependentEval.freeVars body @
                 DependentEval.freeVars w @ DependentEval.freeVars prf
      val c = DependentEval.fresh "C" (x :: DependentEval.freeVars sort @ DependentEval.freeVars body)
      val k = DependentEval.fresh "k" (c :: used)
    in
      Lam (c, TProp, Lam (k, Pi (x, sort, Pi ("_", body, Var c)), App (App (Var k, w), prf)))
    end
  (* ExElim h goal (x, sort, body) hx inner : goal, where h : Exists x sort body and
     inner : goal under x : sort, hx : body *)
  fun ExElim (h: Term) (goal: Term) (x, sort, body) (hx: string) (inner: Term) : Term =
    App (App (h, goal), Lam (x, sort, Lam (hx, body, inner)))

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
  (* A <--> B: the defined type Iff (DependentEval.definitionTable), i.e. (A -> B) x (B -> A) *)
  fun Iff a b = App (App (Const "Iff", a), b)
  (* [WHY] Iff is a type former on Prop. Two large types (e.g. strong Sigma over Class, M4) have
     no Iff; their mutual implication is the explicit pair, written out by IffLarge. *)
  fun IffLarge a b = And (Impl a b) (Impl b a)
  fun NatAdd (a: Term) (b: Term) : Term =
    NatRec (Lam ("_", TNat, TNat), b, Lam ("_", TNat, Lam ("ih", TNat, Succ (Var "ih"))), a)
  fun DefIff (lhs: Term) (rhs: Term) : Term =
    Pair (
      Lam ("h", lhs, Let ("res", rhs, Var "h", Var "res")),
      Lam ("h", rhs, Let ("res", lhs, Var "h", Var "res")))

  (* Derived closed equality proofs. Old pst_eq_* names (ax_ until 2026-12-05) are lookup labels only:
     they are absent from globalTheoremContext and never become trusted constants. *)
  val derivedEqualityTypes : Context = [
    ("pst_eq_subst", Forall "P" (Pi ("_", TClass, TProp)) (Forall "x" TClass (Forall "y" TClass (Impl (Eq (Var "x") (Var "y")) (Impl (App (Var "P", Var "x")) (App (Var "P", Var "y"))))))),
    ("pst_eq_sym", Forall "x" TClass (Forall "y" TClass (Impl (Eq (Var "x") (Var "y")) (Eq (Var "y") (Var "x"))))),
    ("pst_eq_trans", Forall "x" TClass (Forall "y" TClass (Forall "z" TClass (Impl (Eq (Var "x") (Var "y")) (Impl (Eq (Var "y") (Var "z")) (Eq (Var "x") (Var "z"))))))),
    ("pst_eq_cong_pr1", Forall "p1" TClass (Forall "p2" TClass (Impl (Eq (Var "p1") (Var "p2")) (Eq (App (Const "DunaevPr1", Var "p1")) (App (Const "DunaevPr1", Var "p2")))))),
    ("pst_eq_cong_pr2", Forall "p1" TClass (Forall "p2" TClass (Impl (Eq (Var "p1") (Var "p2")) (Eq (App (Const "DunaevPr2", Var "p1")) (App (Const "DunaevPr2", Var "p2"))))))
  ]

  val derivedEqualityProofs : (string * Term) list =
    let
      fun eqP a b = Eq a b
      fun leibniz (motive : Term) (x : Term) (y : Term) (h : Term) (px : Term) : Term =
        Transport (TClass, motive, x, y, h, px)
      fun pr1 t = App (Const "DunaevPr1", t)
      fun pr2 t = App (Const "DunaevPr2", t)
    in
      [
        ("pst_eq_subst",
         Lam ("P", Pi ("_", TClass, TProp),
           Lam ("x", TClass, Lam ("y", TClass,
             Lam ("h", eqP (Var "x") (Var "y"),
               Lam ("px", App (Var "P", Var "x"),
                 leibniz (Var "P") (Var "x") (Var "y") (Var "h") (Var "px"))))))),
        (* x = y  implies  y = x : transport Refl x along the motive w |-> w = x *)
        ("pst_eq_sym",
         Lam ("x", TClass, Lam ("y", TClass, Lam ("h", eqP (Var "x") (Var "y"),
           leibniz (Lam ("w", TClass, eqP (Var "w") (Var "x")))
                   (Var "x") (Var "y") (Var "h") (Refl (Var "x")))))),
        (* x = y, y = z  implies  x = z : transport h1 along w |-> x = w *)
        ("pst_eq_trans",
         Lam ("x", TClass, Lam ("y", TClass, Lam ("z", TClass,
           Lam ("h1", eqP (Var "x") (Var "y"), Lam ("h2", eqP (Var "y") (Var "z"),
             leibniz (Lam ("w", TClass, eqP (Var "x") (Var "w")))
                     (Var "y") (Var "z") (Var "h2") (Var "h1"))))))),
        (* p1 = p2  implies  pr1 p1 = pr1 p2 *)
        ("pst_eq_cong_pr1",
         Lam ("p1", TClass, Lam ("p2", TClass, Lam ("h", eqP (Var "p1") (Var "p2"),
           leibniz (Lam ("w", TClass, eqP (pr1 (Var "p1")) (pr1 (Var "w"))))
                   (Var "p1") (Var "p2") (Var "h") (Refl (pr1 (Var "p1"))))))),
        (* p1 = p2  implies  pr2 p1 = pr2 p2 *)
        ("pst_eq_cong_pr2",
         Lam ("p1", TClass, Lam ("p2", TClass, Lam ("h", eqP (Var "p1") (Var "p2"),
           leibniz (Lam ("w", TClass, eqP (pr2 (Var "p1")) (pr2 (Var "w"))))
                   (Var "p1") (Var "p2") (Var "h") (Refl (pr2 (Var "p1")))))))
      ]
    end

  fun equalityProof name =
    case List.find (fn (n, _) => n = name) derivedEqualityProofs of
      SOME (_, proof) => proof
    | NONE => raise Fail ("Unknown derived equality lemma: " ^ name)

  (* Typing context establishing foundational constants and axiomatic witnesses *)
  val globalTheoremContext : Context = [
    ("Nat", Universe 0),
    ("Prop", Universe 0),
    ("SetSort", Universe 0),
    ("Class", Universe 1),
    (* [WHY] Prop is the sort of propositions, not a type of truth values: atoms are
       Prop-valued (In x y : Prop), and True / False are the only truth constants (top and
       bottom).  The lower-case true / false, used only to write atoms as Id(Prop, a, true),
       were removed on 2026-11-24 (docs/models/mktd3_model.tex, M1). *)
    ("True", TProp),
    ("False", TProp),
    ("EmptySet", TClass),
    ("V", TClass),
    ("omega", TClass),
    ("In", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("Subset", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("Iff", Pi ("_", TProp, Pi ("_", TProp, TProp))),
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
    ("TaggedElement", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("Mark", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("DOPair", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("set1", TClass),
    ("set2", TClass),
    ("pr", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("DunaevPr1", Pi ("_", TClass, TClass)),
    ("DunaevPr2", Pi ("_", TClass, TClass)),

    (* Foundational axioms and irreducible MK/NBG axiomatic witnesses aligned with foundations.ML & newchecker.ML *)
    ("pst_false_elim", Pi ("P", TProp, Pi ("_", Const "False", Var "P"))),
    ("pst_dneg_elim", Pi ("P", TProp, Pi ("_", Impl (Impl (Var "P") (Const "False")) (Const "False"), Var "P"))),
    ("pst_peirce", Pi ("P", TProp, Pi ("Q", TProp, Pi ("_", Impl (Impl (Var "P") (Var "Q")) (Var "P"), Var "P")))),
    (* [WHY] #8226 (operator 2026-12-09): with W-types, Nat, List and Tree are definitions; their
       induction principles need function extensionality (a node is sup(a, s) for every family
       s) and the uniqueness of the proof of True (the unit label). Both hold in the set model:
       Pi types are sets of functions (graphs), and Prop = {false, true}. *)
    ("pst_funext",
      Pi ("A", Universe 0, Pi ("B", Pi ("_", Var "A", Universe 0),
        Pi ("f", Pi ("x", Var "A", App (Var "B", Var "x")), Pi ("g", Pi ("x", Var "A", App (Var "B", Var "x")),
          Pi ("_", Pi ("x", Var "A", Id (App (Var "B", Var "x"), App (Var "f", Var "x"), App (Var "g", Var "x"))),
            Id (Pi ("x", Var "A", App (Var "B", Var "x")), Var "f", Var "g"))))))),
    (* [WHY] #8233 (operator 2026-12-10): pst_funext ranges over LargeType 0 and is not strict
       (R1), so MKTD2 cannot use it. This is the same law for functions with a small domain (the
       values may be large: ListWS A has a type parameter A); the MKTD2 proofs of W induction
       (thm_natws_induction and its siblings) use it. It holds in the model of MKTD2: such a
       function is a family with a set domain, and families with equal values are equal
       (extensionality of classes). *)
    ("pst_funext_small",
      Pi ("A", SmallUniverse 0, Pi ("B", Pi ("_", Var "A", Universe 0),
        Pi ("f", Pi ("x", Var "A", App (Var "B", Var "x")), Pi ("g", Pi ("x", Var "A", App (Var "B", Var "x")),
          Pi ("_", Pi ("x", Var "A", Id (App (Var "B", Var "x"), App (Var "f", Var "x"), App (Var "g", Var "x"))),
            Id (Pi ("x", Var "A", App (Var "B", Var "x")), Var "f", Var "g"))))))),
    ("pst_proof_irrelevance",
      Pi ("P", TProp, Pi ("p", Var "P", Pi ("q", Var "P", Id (Var "P", Var "p", Var "q"))))),
    ("pst_empty_no_elements", Pi ("z", TClass, Pi ("_", In (Var "z") EmptySet, Const "False"))),
    ("axm_heredity", Forall "A" TClass (Forall "B" TClass (Impl (And (Subset (Var "A") (Var "B")) (IsSet (Var "B"))) (IsSet (Var "A"))))),
    ("axm_exponent", Forall "x" TClass (Impl (IsSet (Var "x")) (IsSet (Power (Var "x"))))),
    ("axm_regularity", Forall "X" TClass (Impl (Subset (Power (Var "X")) (Var "X")) (Subset UnivV (Var "X")))),
    ("axm_global_choice", Forall "A" TClass (Impl (Exists "x" TClass (In (Var "x") (Var "A"))) (In (App (Const "choice", Var "A")) (Var "A")))),
    ("axm_omega_set", IsSet Omega),
    ("pst_on_intro", Forall "x" TClass (Impl (And (IsSet (Var "x")) (Ord (Var "x"))) (In (Var "x") (Const "On")))),
    ("SuccOrd", Pi ("_", TClass, TClass)),
    ("pst_empty_set", IsSet EmptySet),
    ("pst_empty_ord", Ord EmptySet),
    ("pst_ord_succ_set", Forall "a" TClass (Impl (IsSet (Var "a")) (IsSet (App (Const "SuccOrd", Var "a"))))),
    ("pst_ord_succ_ord", Forall "a" TClass (Impl (And (IsSet (Var "a")) (Ord (Var "a"))) (Ord (App (Const "SuccOrd", Var "a"))))),
    ("pst_on_elim", Forall "x" TClass (Impl (In (Var "x") (Const "On")) (And (IsSet (Var "x")) (Ord (Var "x"))))),
    ("pst_peano_zero_not_succ", Pi ("n", TNat, Pi ("h", Id (TNat, Succ (Var "n"), NatLit 0), Const "False"))),
    ("pst_peano_succ_inj", Pi ("n", TNat, Pi ("m", TNat, Pi ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")), Id (TNat, Var "n", Var "m"))))),
    ("Card", Pi ("_", TClass, TProp)),
    ("CardOf", Pi ("_", TClass, TClass)),
    ("ClassMap", Pi ("_", TClass, Pi ("_", TClass, Pi ("_", TClass, TProp)))),
    ("AtMostOne", Pi ("_", Pi ("_", TClass, TProp), TProp)),
    ("Injective", Pi ("_", TClass, TProp)),
    ("ClassInjection", Pi ("_", TClass, TProp)),
    ("CardLessEq", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("ClassPreuniverse", Pi ("_", TClass, TProp)),
    ("LimitOrd", Pi ("_", TClass, TProp)),
    ("NonemptyLimitOrd", Pi ("_", TClass, TProp)),
    ("ClassUniverse", Pi ("_", TClass, TProp)),
    ("Hereditary", Pi ("_", TClass, TProp)),
    ("Powerful", Pi ("_", TClass, TProp)),
    ("Pairful", Pi ("_", TClass, TProp)),
    ("Tight", Pi ("_", TClass, TProp)),
    ("CardLess", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("Universe", Pi ("_", TClass, TProp)),
    ("BinUnion", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("BinInter", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("Union", Pi ("_", TClass, TClass)),
    ("Inter", Pi ("_", TClass, TClass)),
    ("Singleton", Pi ("_", TClass, TClass)),
    ("Kappa", Pi ("_", Pi ("_", TClass, TProp), TClass)),  (* class comprehension; membership: definitionTable *)
    ("Model", Pi ("_", TClass, TClass)),
    ("mu_A", Pi ("_", TClass, TClass)),
    ("ValOf", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("ClassFunction", Pi ("_", TClass, TProp)),
    ("IdentityClassFunction", TClass),
    ("IndexedUnionClosed", Pi ("_", TClass, TProp)),
    ("FamEqOver", Pi ("_", TClass, Pi ("_", TClass, Pi ("_", TClass, TProp)))),
    ("FamInOver", Pi ("_", TClass, Pi ("_", TClass, Pi ("_", TClass, TProp)))),
    ("FamEq", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("FamIn", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("Image", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("RelConverse", Pi ("_", TClass, TClass)),
    ("Dom", Pi ("_", TClass, TClass)),
    ("Ran", Pi ("_", TClass, TClass)),
    ("IdMor", Pi ("_", TClass, TClass)),
    ("axm_extensionality", Forall "X" TClass (Forall "Y" TClass (Impl (Forall "z" TClass (Iff (In (Var "z") (Var "X")) (In (Var "z") (Var "Y"))))
                                                                     (Eq (Var "X") (Var "Y"))))),
    ("pst_ind_intro", Forall "X" TClass (Impl (And (In EmptySet (Var "X"))
                                                  (Forall "y" TClass (Impl (In (Var "y") (Var "X"))
                                                                           (In (App (Const "SuccOrd", Var "y")) (Var "X")))))
                                             (Ind (Var "X")))),
    ("pst_ind_elim", Forall "Q" TClass (Impl (Ind (Var "Q"))
                                            (And (In EmptySet (Var "Q"))
                                                 (Forall "y" TClass (Impl (In (Var "y") (Var "Q"))
                                                                          (In (App (Const "SuccOrd", Var "y")) (Var "Q"))))))),
    ("pst_omega_elements_trans", Forall "B" TClass (Impl (In (Var "B") Omega) (Trans (Var "B")))),
    ("pst_omega_trans_from_ind", Impl (Ind Omega) (Impl (Forall "B" TClass (Impl (In (Var "B") Omega) (Trans (Var "B")))) (Trans Omega))),
    ("pst_cardof_omega", Eq (App (Const "CardOf", Omega)) Omega),
    ("pst_cardof_on", Eq (App (Const "CardOf", Const "On")) (Const "On")),
    ("pst_cardof_never_v", Forall "K" TClass (Impl (Eq (App (Const "CardOf", Var "K")) UnivV) (Const "False"))),
    ("pst_dunaev_pr1", Forall "A" TClass (Forall "B" TClass (Eq (App (Const "DunaevPr1", App (App (Const "DOPair", Var "A"), Var "B"))) (Var "A")))),
    ("pst_dunaev_pr2", Forall "A" TClass (Forall "B" TClass (Eq (App (Const "DunaevPr2", App (App (Const "DOPair", Var "A"), Var "B"))) (Var "B")))),
    (* [WHY] The dependent-sum model is SigmaModel (not Sigma, the type former), and its
       elements are Dunaev pairs, as in MKTD1 thm_sigma_model (FACTBOOK 7).  An opaque
       constant OPair stood here; it shared its name with the Kuratowski helper OPair. *)
    ("SigmaModel", Pi ("_", TClass, TClass)),
    ("PiModel", Pi ("_", TClass, TClass)),
    ("PiGraph", Pi ("_", TClass, TClass)),  (* #8157: function-graph product, definitionTable *)
    ("Restrict", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("VonNeumannStepG", Pi ("_", TClass, TClass)),
    ("SubstVar", Pi ("_", TClass, Pi ("_", TClass, Pi ("_", TClass, TClass)))),
    ("axm_pair_set", Forall "A" TClass (Forall "B" TClass (Impl (And (IsSet (Var "A")) (IsSet (Var "B"))) (IsSet (UPair (Var "A") (Var "B")))))),
    ("axm_union_set", Forall "x" TClass (Impl (IsSet (Var "x")) (IsSet (App (Const "Union", Var "x"))))),
    ("axm_tarski_universes", Forall "X" TClass (Impl (IsSet (Var "X")) (Exists "U" TClass (And (App (Const "Universe", Var "U")) (In (Var "X") (Var "U"))))))
  ] @
  (* the defined data constants (DefTerm, #8226) are declared with their types; their bodies are
     checked against these types at load time *)
  List.mapPartial (fn DependentEval.DefTerm (c, ty, _) => SOME (c, ty) | _ => NONE) DependentEval.definitionTable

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
          App (App (Const "pst_peano_zero_not_succ", Var "n"), Var "h")))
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
            App (App (App (Const "pst_peano_succ_inj", Var "n"), Var "m"), Var "h"))))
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

  (* 43. Universal Class is Inductive: Ind(V) -- Derived by Argon from UnivV char + pst_empty_set + pst_ord_succ_set *)
  val thm_43_v_ind : TheoremRecord = {
    id = 43,
    name = "thm_v_ind",
    statement = Ind UnivV,
    proofProgram =
      let
        (* vChar : forall z:Class. (z in V -> Set(z)) /\ (Set(z) -> z in V) *)
        val vChar = App (Fst (App (#proofProgram def_24_universal_class, UnivV)), Refl UnivV)
        val emptyInV = App (Snd (App (vChar, EmptySet)), Const "pst_empty_set")
        val stepInV =
          Lam ("y", TClass,
            Lam ("hyInV", In (Var "y") UnivV,
              let
                val hySet = App (Fst (App (vChar, Var "y")), Var "hyInV")
                val hSuccSet = App (App (Const "pst_ord_succ_set", Var "y"), hySet)
              in
                App (Snd (App (vChar, App (Const "SuccOrd", Var "y"))), hSuccSet)
              end))
      in
        App (App (Const "pst_ind_intro", UnivV), Pair (emptyInV, stepInV))
      end
  }

  (* 44. Intersection of Inductive Classes is Omega: Omega def *)
  val def_44_omega : TheoremRecord = {
    id = 44,
    name = "def_omega",
    statement = Forall "x" TClass (Iff (In (Var "x") Omega) (Forall "Q" TClass (Impl (Ind (Var "Q")) (In (Var "x") (Var "Q"))))),
    proofProgram =
      Lam ("x", TClass,
        DefIff (In (Var "x") Omega)
               (Forall "Q" TClass (Impl (Ind (Var "Q")) (In (Var "x") (Var "Q")))))
  }

  (* 45. Axiom of Infinity: Set(Omega) *)
  val thm_45_omega_set : TheoremRecord = {
    id = 45,
    name = "axm_omega_set",
    statement = IsSet Omega,
    proofProgram = Const "axm_omega_set"
  }

  (* 46. Omega is Inductive: Ind(Omega) -- Constructively derived by Argon from def_44_omega + pst_ind_elim + pst_ind_intro *)
  val thm_46_omega_ind : TheoremRecord = {
    id = 46,
    name = "thm_omega_ind",
    statement = Ind Omega,
    proofProgram =
      let
        val emptyInOmega =
          App (Snd (App (#proofProgram def_44_omega, EmptySet)),
            Lam ("Q", TClass,
              Lam ("hIndQ", Ind (Var "Q"),
                Fst (App (App (Const "pst_ind_elim", Var "Q"), Var "hIndQ")))))
        val stepInOmega =
          Lam ("y", TClass,
            Lam ("hyInOmega", In (Var "y") Omega,
              App (Snd (App (#proofProgram def_44_omega, App (Const "SuccOrd", Var "y"))),
                Lam ("Q", TClass,
                  Lam ("hIndQ", Ind (Var "Q"),
                    let
                      val hyInQ = App (App (Fst (App (#proofProgram def_44_omega, Var "y")), Var "hyInOmega"), Var "Q")
                      val hyInQProof = App (hyInQ, Var "hIndQ")
                      val hStepQ = Snd (App (App (Const "pst_ind_elim", Var "Q"), Var "hIndQ"))
                    in
                      App (App (hStepQ, Var "y"), hyInQProof)
                    end)))))
      in
        App (App (Const "pst_ind_intro", Omega), Pair (emptyInOmega, stepInOmega))
      end
  }

  (* 47. Transitivity of Omega: Trans(Omega) -- Constructively derived by Argon from thm_46_omega_ind + pst_omega_elements_trans *)
  val thm_47_tr_omega : TheoremRecord = {
    id = 47,
    name = "thm_tr_omega",
    statement = Trans Omega,
    proofProgram =
      App (App (Const "pst_omega_trans_from_ind", #proofProgram thm_46_omega_ind),
        Const "pst_omega_elements_trans")
  }

  (* 48. Omega is an Ordinal: Ord(Omega) -- Derived by Argon from def_ord + Trans(Omega) + elements transitive *)
  val thm_48_ord_omega : TheoremRecord = {
    id = 48,
    name = "thm_ord_omega",
    statement = Ord Omega,
    proofProgram =
      App (Snd (App (#proofProgram def_31_ord, Omega)),
        Pair (#proofProgram thm_47_tr_omega, Const "pst_omega_elements_trans"))
  }

  (* 49. Omega in On: Omega in On -- Derived from Set(Omega) and Ord(Omega) *)
  val thm_49_omega_in_on : TheoremRecord = {
    id = 49,
    name = "thm_omega_in_on",
    statement = In Omega (Const "On"),
    proofProgram =
      App (App (Const "pst_on_intro", Omega),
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
          App (App (Const "pst_on_intro", EmptySet),
            Pair (Const "pst_empty_set", Const "pst_empty_ord"))
        val succInOn =
          Lam ("a", TClass,
            Lam ("hIn", In (Var "a") (Const "On"),
              let
                val hAnd = App (App (Const "pst_on_elim", Var "a"), Var "hIn")
                val hSet = Fst hAnd
                val hSuccSet = App (App (Const "pst_ord_succ_set", Var "a"), hSet)
                val hSuccOrd = App (App (Const "pst_ord_succ_ord", Var "a"), hAnd)
                val hSuccPair = Pair (hSuccSet, hSuccOrd)
              in
                App (App (Const "pst_on_intro", App (Const "SuccOrd", Var "a")), hSuccPair)
              end))
      in
        Pair (emptyInOn, succInOn)
      end
  }

  (* 51. Cardinal Definition: Card(C) <-> exists K. |K| = C *)
  val def_51_is_card : TheoremRecord = {
    id = 51,
    name = "def_is_card",
    statement = Forall "C" TClass (Iff (App (Const "Card", Var "C")) (Exists "K" TClass (Eq (App (Const "CardOf", Var "K")) (Var "C")))),
    proofProgram =
      Lam ("C", TClass,
        DefIff (App (Const "Card", Var "C"))
               (Exists "K" TClass (Eq (App (Const "CardOf", Var "K")) (Var "C"))))
  }

  (* 52. Omega is Cardinal: Card(Omega) -- Derived by Argon from def_is_card + pst_cardof_omega *)
  val thm_52_omega_card : TheoremRecord = {
    id = 52,
    name = "thm_omega_card",
    statement = App (Const "Card", Omega),
    proofProgram =
      App (Snd (App (#proofProgram def_51_is_card, Omega)),
        ExIntro ("K", TClass, Eq (App (Const "CardOf", Var "K")) Omega) Omega (Const "pst_cardof_omega"))
  }

  (* 53. Use V as the witness for Card(On). If an injection f sent V into a
     set a, separate from a the outputs of inputs that omit their own output.
     This diagonal is a set. Its image under f gives a contradiction. *)
  val thm_53_on_card : TheoremRecord =
    let
      val on = Const "On"
      val bot = Const "False"
      fun apps f args = List.foldl (fn (x, g) => App (g, x)) f args
      fun asType ty body = Let ("typed%", ty, body, Var "typed%")
      fun comprehension x body = App (Const "Kappa", Lam (x, TClass, body))
      fun neg p = Impl p bot
      fun memberSet x a h = ExIntro ("container%", TClass, In x (Var "container%")) a h
      val a = Var "a%"
      val f = Var "f%"
      val z = Var "z%"
      val s = Var "s%"
      fun edge u v = In (apps (Const "DOPair") [u,v]) f
      fun totalAt u v = And (In v a) (edge u v)
      val mapF = apps (Const "ClassMap") [f,UnivV,a]
      val graph = And mapF (App (Const "Injective", f))
      val le = apps (Const "CardLessEq") [UnivV,a]
      val eligible = comprehension "a%" (And (In a on) le)
      fun omitted u v = And (edge u v) (neg (In v u))
      fun diagonalBody v = And (In v a) (Exists "s%" TClass (omitted s v))
      fun diagonalMember v = And (IsSet v) (diagonalBody v)
      val diagonal = comprehension "z%" (diagonalBody z)
      val diagonalSub = Lam ("z%", TClass, Lam ("hz%", In z diagonal,
                          Fst (Snd (asType (diagonalMember z) (Var "hz%")))))
      val diagonalSet = apps (Const "axm_heredity")
                          [diagonal,a,Pair (diagonalSub, Var "setA%")]
      val diagonalInV = asType (And (IsSet diagonal) (Const "True")) (Pair (diagonalSet, TrueIntro))
      val output = Var "output%"
      val zInA = Fst output
      val edgeDZ = Snd output
      val injective = asType (injectiveBody f) (Snd (Var "graph%"))
      val preimages = Pi ("x%", TClass, Pi ("u%", TClass,
                        Impl (edge (Var "x%") z) (Impl (edge (Var "u%") z) (Eq (Var "x%") (Var "u%")))))
      val sourceEq = apps (asType preimages (App (injective, z))) [diagonal,s,edgeDZ,Fst (Var "omits%")]
      val zInS = Transport (TClass, Lam ("w%", TClass, In z (Var "w%")),
                           diagonal, s, sourceEq, Var "inside%")
      val outside = Lam ("inside%", In z diagonal,
        ExElim (Snd (Snd (asType (diagonalMember z) (Var "inside%")))) bot
          ("s%", TClass, omitted s z) "omits%" (App (Snd (Var "omits%"), zInS)))
      val inside = asType (In z diagonal) (asType (diagonalMember z)
        (Pair (memberSet z a zInA, Pair (zInA,
          ExIntro ("s%", TClass, omitted s z) diagonal (Pair (edgeDZ, Var "outside%"))))))
      val contradiction = ExElim (apps (Snd (Snd (asType (classMapBody f UnivV a) (Fst (Var "graph%"))))) [diagonal,diagonalInV])
        bot ("z%", TClass, totalAt diagonal z) "output%"
        (Let ("outside%", neg (In z diagonal), outside, App (Var "outside%", inside)))
      val memberEligible = And (IsSet a) (And (In a on) le)
      val emptyFamily = Lam ("a%", TClass, Lam ("ha%", In a eligible,
        Let ("elig%", memberEligible, Var "ha%",
          Let ("setA%", IsSet a, Fst (Var "elig%"),
            ExElim (asType (Exists "f%" TClass graph) (Snd (Snd (Var "elig%")))) bot
              ("f%", TClass, graph) "graph%" contradiction))))
      val cardV = App (Const "CardOf", UnivV)
      val inter = App (Const "Inter", eligible)
      val forward = Lam ("h%", In z cardV, Fst (asType (And (In z on) (In z inter)) (Var "h%")))
      val allMembers = Lam ("a%", TClass, Lam ("ha%", In a eligible,
        apps (Const "pst_false_elim") [In z a, apps (Var "emptyFamily%") [a,Var "ha%"]]))
      val backward = Lam ("h%", In z on, asType (And (In z on) (In z inter))
        (Pair (Var "h%", asType (And (IsSet z) (Forall "a%" TClass (Impl (In a eligible) (In z a))))
          (Pair (memberSet z on (Var "h%"), allMembers)))))
      val cardEq = Let ("emptyFamily%", Forall "a%" TClass (neg (In a eligible)), emptyFamily,
        apps (Const "axm_extensionality") [cardV,on,Lam ("z%", TClass, Pair (forward,backward))])
    in
      {id = 53, name = "thm_on_card", statement = App (Const "Card", on),
       proofProgram = App (Snd (App (#proofProgram def_51_is_card, on)),
         ExIntro ("K", TClass, Eq (App (Const "CardOf", Var "K")) on) UnivV cardEq)}
    end

  (* 54. Universal Class Not Cardinal: ~Card(V) -- Derived by Argon from def_is_card + pst_cardof_never_v *)
  val thm_54_v_not_card : TheoremRecord = {
    id = 54,
    name = "thm_v_not_card",
    statement = Impl (App (Const "Card", UnivV)) (Const "False"),
    proofProgram =
      Lam ("hCardV", App (Const "Card", UnivV),
        let
          val hEx = App (Fst (App (#proofProgram def_51_is_card, UnivV)), Var "hCardV")
        in
          ExElim hEx (Const "False") ("K", TClass, Eq (App (Const "CardOf", Var "K")) UnivV) "hEqV"
            (App (App (Const "pst_cardof_never_v", Var "K"), Var "hEqV"))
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
                    App (App (App (Snd member, target), fromFibre), fromAbsent)))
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

  val thm_221_limit_ordinal_successor_closure_proj : TheoremRecord =
    let val a = Var "A" and b = Var "b"
        val limit = App (Const "LimitOrd", a)
        val parts = Let ("h", And (Ord a) (successorClosure a), Var "limit", Var "h")
        val conclusion = In (App (Const "SuccOrd", b)) a
    in {id = 221, name = "thm_limit_ordinal_successor_closure_proj",
        statement = Forall "A" TClass (Impl limit (Forall "b" TClass (Impl (In b a) conclusion))),
        proofProgram = Lam ("A", TClass, Lam ("limit", limit, Snd parts))} end

  (* 223. Universe Intersection with Ordinals Limit Irreflexivity Contradiction Step (MKTD3-theory mirror of Entry thm_universe_inter_on_is_limit_ordinal):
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

  (* 224. Von Neumann Cumulative Stage Subclass Inclusion in a Transitive Universe (MKTD3-theory mirror of Entry thm_von_neumann_stage_sub_universe):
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

  (* 226. Domain Restriction Membership Biconditional (MKTD3-theory mirror of Entry def_domain_restriction):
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
              val pr1z = App (Const "DunaevPr1", Var "z")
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
              val pr1z = App (Const "DunaevPr1", Var "z")
              val lhs = In (Var "z") rFA
              val rhs = And (In (Var "z") (Var "F")) (In pr1z (Var "A"))
            in
              DefIff lhs rhs
            end)))
  }

  (* 227. Step 1 of Transfinite Recursion on On: Coherence of Approximations (MKTD3-theory mirror of Entry thm_transfinite_approx_coherence):
          forall G g h B.
            (((B in Dom(g) -> ValOf(g, B) = ValOf(G, Restrict(g, B))) /\
              ((B in Dom(h) /\ Restrict(g, B) = Restrict(h, B)) ->
               ValOf(h, B) = ValOf(G, Restrict(g, B)))) /\
             ((B in Dom(g) /\ B in Dom(h)) /\ Restrict(g, B) = Restrict(h, B))) ->
            (ValOf(g, B) = ValOf(G, Restrict(g, B)) /\
             ValOf(g, B) = ValOf(h, B))
          Proved constructively using pst_eq_sym and pst_eq_trans to deduce ValOf(g, B) = ValOf(h, B). *)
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
                    val hGh = App (App (App (equalityProof "pst_eq_sym", hB), gRgB), hhG)
                    val hgh = App (App (App (App (App (equalityProof "pst_eq_trans", gB), gRgB), hB), hgG), hGh)
                  in
                    Pair (hgG, hgh)
                  end)
              end))))
  }

  (* 228. Steps 2 and 3 of Transfinite Recursion on On: Global Recursion Equation (MKTD3-theory mirror of Entry thm_transfinite_recursion_equation):
          forall G F g A.
            ((A in Dom(g) /\ Restrict(F, A) = Restrict(g, A)) ->
             ValOf(g, A) = ValOf(G, Restrict(F, A))) ->
            (((ValOf(F, A) = ValOf(g, A)) /\
              (A in Dom(g) /\ Restrict(F, A) = Restrict(g, A))) ->
             ValOf(F, A) = ValOf(G, Restrict(F, A)))
          Proved via pst_eq_trans without assuming any tautological transitivity premise. *)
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
                    App (App (App (App (App (equalityProof "pst_eq_trans", fA), gA), gRFA),
                              Fst (Var "w")),
                         App (Var "hLaw", Snd (Var "w")))))
              end))))
  }

  (* 229. Step 4 of Transfinite Recursion on On: Uniqueness (MKTD3-theory mirror of Entry thm_transfinite_recursion_uniqueness):
          forall G F H A.
            (((A in On -> ValOf(F, A) = ValOf(G, Restrict(F, A))) /\
              ((A in On /\ Restrict(F, A) = Restrict(H, A)) ->
               ValOf(H, A) = ValOf(G, Restrict(F, A)))) /\
             (A in On /\ Restrict(F, A) = Restrict(H, A))) ->
            (ValOf(F, A) = ValOf(G, Restrict(F, A)) /\
             ValOf(F, A) = ValOf(H, A))
          Proved via pst_eq_sym and pst_eq_trans. *)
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
                    val hGH = App (App (App (equalityProof "pst_eq_sym", hA), gRFA), hHG)
                    val hFH = App (App (App (App (App (equalityProof "pst_eq_trans", fA), gRFA), hA), hFG), hGH)
                  in
                    Pair (hFG, hFH)
                  end)
              end))))
  }

  (* 230. Application of Transfinite Recursion on On to the Von Neumann Hierarchy (MKTD3-theory mirror of Entry thm_von_neumann_hierarchy_by_transfinite_recursion):
          forall V A Ufam.
            (ValOf(V, A) = App(VonNeumannStepG, Restrict(V, A)) /\
             App(VonNeumannStepG, Restrict(V, A)) = Ufam) ->
            ValOf(V, A) = Ufam
          Proved directly via pst_eq_trans without any tautological implication hypothesis. *)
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
                App (App (App (App (App (equalityProof "pst_eq_trans", vA), stepRVA), Var "Ufam"),
                          Fst (Var "h")),
                     Snd (Var "h")))
            end)))
  }

  (* 231. Dependent Sum (Sigma-Type) Family Class Model Bridge (Foundations ch. 130, Entry thm_sigma_model):
          forall F.
            ((Sigma (x:Class). Sigma (y:Class). OPair(x, y) in Sigma(F)) ->
             (Sigma (x:Class). Sigma (y:Class). (x in Dom(F) /\ y in ValOf(F, x)))) /\
            ((Sigma (x:Class). Sigma (y:Class). (x in Dom(F) /\ y in ValOf(F, x))) ->
             (Sigma (x:Class). Sigma (y:Class). OPair(x, y) in Sigma(F)))
          [WHY] M4 (#8137): the strong Sigma is intended here; the statement is about the
          dependent pair itself and the proof projects both witnesses (Fst).
          Constructs a dependent Sigma-type proof object in MKTD3-system directly from a
          class-membership proof OPair(x, y) in Sigma(F) (and vice versa) via definitional
          unfolding of thm_sigma_model. *)
  val thm_231_sigma_family_model_dependent_pair_bridge : TheoremRecord = {
    id = 231,
    name = "thm_sigma_family_model_dependent_pair_bridge",
    statement =
      Forall "F" TClass (
        let
          val domB = App (Const "Dom", Var "F")
          val sigB = App (Const "SigmaModel", Var "F")
          val classMemSigma =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                In (App (App (Const "DOPair", Var "x"), Var "y")) sigB))
          val depSumType =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                And (In (Var "x") domB)
                    (In (Var "y") (App (App (Const "ValOf", Var "F"), Var "x")))))
        in
          IffLarge classMemSigma depSumType
        end),
    proofProgram =
      Lam ("F", TClass,
        let
          val domB = App (Const "Dom", Var "F")
          val sigB = App (Const "SigmaModel", Var "F")
          val classMemSigma =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                In (App (App (Const "DOPair", Var "x"), Var "y")) sigB))
          val depSumType =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                And (In (Var "x") domB)
                    (In (Var "y") (App (App (Const "ValOf", Var "F"), Var "x")))))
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

  (* Pointwise section predicate bridge for the dependent-product model.
          [WHY] PiModel here is the historical pointwise predicate on sets,
          not MKTD1 def_dependent_product's pure function-graph carrier:

          forall F f x.
            (f in PiModel(F) /\ x in Dom(F)) ->
            exists (y:Class). (y = ValOf(f, x) /\ y in ValOf(F, x))
          [WHY] M4 (#8137): a proposition, so the weak existential; no proof projects y.
          Constructs a dependent existence/fiber proof in MKTD3-system directly from the
          class-membership proof f in PiModel(F) and x in Dom(F), interpreting f in PiModel(F)
          as sethood of f together with the dependent product section
          Pi (u:Class). (u in Dom(F) -> ValOf(f, u) in ValOf(F, u)). *)
  val thm_232_pi_family_model_dependent_product_bridge : TheoremRecord = {
    id = 232,
    name = "thm_pi_family_model_dependent_product_bridge",
    statement =
      Forall "F" TClass (
        Forall "f" TClass (
          Forall "x" TClass (
            let
              val piB = App (Const "PiModel", Var "F")
              val domB = App (Const "Dom", Var "F")
              val fx = App (App (Const "ValOf", Var "f"), Var "x")
              val bx = App (App (Const "ValOf", Var "F"), Var "x")
            in
              Impl (And (In (Var "f") piB) (In (Var "x") domB))
                   (Exists "y" TClass (And (Eq (Var "y") fx) (In (Var "y") bx)))
            end))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("f", TClass,
          Lam ("x", TClass,
            let
              val piB = App (Const "PiModel", Var "F")
              val domB = App (Const "Dom", Var "F")
              val fx = App (App (Const "ValOf", Var "f"), Var "x")
              val secType =
                Pi ("u", TClass,
                  Impl (In (Var "u") domB)
                       (In (App (App (Const "ValOf", Var "f"), Var "u"))
                           (App (App (Const "ValOf", Var "F"), Var "u"))))
            in
              Lam ("h", And (In (Var "f") piB) (In (Var "x") domB),
                Let ("sec", secType,
                  Let ("member", And (IsSet (Var "f")) secType, Fst (Var "h"), Snd (Var "member")),
                  ExIntro ("y", TClass, And (Eq (Var "y") fx) (In (Var "y") (App (App (Const "ValOf", Var "F"), Var "x"))))
                    fx (Pair (Refl fx, App (App (Var "sec", Var "x"), Snd (Var "h"))))))
            end)))
  }

  (* 233. Reduced Object-Level 3-Argument Variable Substitution Laws in MKTD3-theory (Mirror of Entry def_reduced_var_subst & thm_reduced_var_subst_laws):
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
          Proves constructively in MKTD3-system that the unary intersection Inter(K)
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
                    Let ("hAll", allYinK,
                      Let ("guarded", And (IsSet (Var "z")) allYinK, Var "hzInterK", Snd (Var "guarded")),
                      Pair (App (App (Var "hAll", Var "A"), Fst (Var "hAB")),
                            App (App (Var "hAll", Var "B"), Snd (Var "hAB"))))
                  end))))))
  }

  (* 235. Diagonal Evaluation of Reduced Object-Level Variable Substitution:
          forall t x u.
            u in t -> u in SubstVar(t, x, x)
          Proves constructively in MKTD3-system using Refl(x) that substituting t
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
          Proves constructively in MKTD3-system that substituting x instead of x in v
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
                                  App (equalityProof "pst_eq_subst", predV),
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

  (* 237. Intensionality via Singleton Witness (thm_intensionality Bridge):
          forall x y.
            (x in {x} /\ (forall z. z in {x} -> z in {y}) /\ (forall z. z in {y} -> z = y)) ->
            x = y
          Proves constructively in MKTD3-system that if x belongs to its singleton {x},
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
          Proves constructively in MKTD3-system that the inductive hypothesis of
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
          Proves constructively in MKTD3-system that since any set ordinal belongs to On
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

  (* [WHY] #8157: Fst/Snd do not unfold a membership definition; a hypothesis
     h : f in PiGraph(B) is first ascribed its unfolded type by a typed let (as def_universal_class does
     for V), after which its four components can be projected. *)
  fun piGraphUnfolded (b : Term) (f : Term) : Term =
    let
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val pure = Forall "p" TClass (Impl (In (Var "p") f)
        (Exists "x" TClass (Exists "y" TClass
          (And (Id (TClass, Var "p", dp (Var "x") (Var "y")))
               (And (In (Var "x") (dom b)) (In (Var "y") (valOf b (Var "x"))))))))
      val total = Forall "x" TClass (Impl (In (Var "x") (dom b))
        (Exists "y" TClass (In (dp (Var "x") (Var "y")) f)))
    in
      And (IsSet f) (And pure (And total (App (Const "Func", f))))
    end
  fun asPiGraph (b : Term) (f : Term) (h : Term) : Term =
    Let ("_pg", piGraphUnfolded b f, h, Var "_pg")

  (* The empty graph is a section exactly when the index domain is empty.
     Totality forces a graph entry for every index, even on an empty fibre. *)
  val thm_315_pigraph_empty_domain : TheoremRecord =
    let
      val b = Var "F"
      fun dom t = App (Const "Dom", t)
      fun valOf f x = App (App (Const "ValOf", f), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val domain = dom b
      val emptyDomain = Eq domain EmptySet
      val section = In EmptySet (App (Const "PiGraph", b))
      fun noElem z h = App (App (Const "pst_empty_no_elements", z), h)
      fun exFalso prop h = App (App (Const "pst_false_elim", prop), h)
      val pureGoal =
        Exists "x" TClass (Exists "y" TClass
          (And (Id (TClass, Var "p", dp (Var "x") (Var "y")))
               (And (In (Var "x") (dom b)) (In (Var "y") (valOf b (Var "x"))))))
      val totalGoal = Exists "y" TClass (In (dp (Var "x") (Var "y")) EmptySet)
      val x = Var "x"
      val impossiblePair = ExElim (App (App (Var "total", x), Var "hx"))
        (In x EmptySet) ("y", TClass, In (dp x (Var "y")) EmptySet) "entry"
        (exFalso (In x EmptySet) (noElem (dp x (Var "y")) (Var "entry")))
      val totalType = Forall "x" TClass (Impl (In x domain) totalGoal)
      val forward = Lam ("section", section,
        Let ("total", totalType, Fst (Snd (Snd (asPiGraph b EmptySet (Var "section")))),
          App (App (App (Const "axm_extensionality", domain), EmptySet),
            Lam ("x", TClass, Pair (Lam ("hx", In x domain, impossiblePair),
              Lam ("hx", In x EmptySet, exFalso (In x domain) (noElem x (Var "hx"))))))))
      val inEmpty = Transport (TClass, Lam ("D", TClass, In x (Var "D")),
                               domain, EmptySet, Var "empty", Var "hx")
      val backward = Lam ("empty", emptyDomain,
            Pair (Const "pst_empty_set",
              Pair (Lam ("p", TClass, Lam ("hp", In (Var "p") EmptySet,
                      exFalso pureGoal (noElem (Var "p") (Var "hp")))),
                Pair (Lam ("x", TClass, Lam ("hx", In (Var "x") (dom b),
                        exFalso totalGoal (noElem x inEmpty))),
                  (* Func(EmptySet): forall x y z. ((x,y) in 0 /\ (x,z) in 0) -> y = z *)
                  Lam ("x", TClass, Lam ("y", TClass, Lam ("z", TClass,
                    Lam ("h", And (In (dp (Var "x") (Var "y")) EmptySet)
                                  (In (dp (Var "x") (Var "z")) EmptySet),
                      exFalso (Id (TClass, Var "y", Var "z"))
                        (noElem (dp (Var "x") (Var "y")) (Fst (Var "h")))))))))))
    in {
      id = 315,
      name = "thm_pigraph_empty_domain",
      statement = Forall "F" TClass (Iff section emptyDomain),
      proofProgram = Lam ("F", TClass, Pair (forward, backward))
    } end

  (* 316. #8157 PiGraph elimination: a member of PiGraph(F) is a set and single-valued.
          forall F f. f in PiGraph(F) -> (Set(f) /\ Func(f)) *)
  val thm_316_pigraph_set_func : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val memb = In (Var "f") (App (Const "PiGraph", Var "F"))
    in {
      id = 316,
      name = "thm_pigraph_set_func",
      statement =
        Forall "F" TClass (Forall "f" TClass
          (Impl memb (And (IsSet (Var "f")) (App (Const "Func", Var "f"))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("h", memb,
          Pair (Fst hPG, Snd (Snd (Snd hPG))))))
    } end

  (* 317. #8157 PiGraph application (totality): every x in Dom(F) has a value in f.
          forall F f x. f in PiGraph(F) -> x in Dom(F) -> exists y. (x, y)_D in f *)
  val thm_317_pigraph_total : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val memb = In (Var "f") (App (Const "PiGraph", Var "F"))
      val inDom = In (Var "x") (App (Const "Dom", Var "F"))
      val hasVal = Exists "y" TClass
        (In (App (App (Const "DOPair", Var "x"), Var "y")) (Var "f"))
    in {
      id = 317,
      name = "thm_pigraph_total",
      statement =
        Forall "F" TClass (Forall "f" TClass (Forall "x" TClass
          (Impl memb (Impl inDom hasVal)))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("x", TClass,
          Lam ("h", memb, Lam ("hx", inDom,
            App (App (Fst (Snd (Snd hPG)), Var "x"), Var "hx"))))))
    } end

  (* 318. #8157 PiGraph introduction: a set graph that is pure (all members Dunaev pairs (x, y)
          with x in Dom(F), y in F(x)), total on Dom(F) and single-valued belongs to PiGraph(F). *)
  val thm_318_pigraph_intro : TheoremRecord =
    let
      val b = Var "F"
      val f = Var "f"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val pure = Forall "p" TClass (Impl (In (Var "p") f)
        (Exists "x" TClass (Exists "y" TClass
          (And (Id (TClass, Var "p", dp (Var "x") (Var "y")))
               (And (In (Var "x") (dom b)) (In (Var "y") (valOf b (Var "x"))))))))
      val total = Forall "x" TClass (Impl (In (Var "x") (dom b))
        (Exists "y" TClass (In (dp (Var "x") (Var "y")) f)))
      val func = App (Const "Func", f)
    in {
      id = 318,
      name = "thm_pigraph_intro",
      statement =
        Forall "F" TClass (Forall "f" TClass
          (Impl (IsSet f) (Impl pure (Impl total (Impl func
            (In f (App (Const "PiGraph", b)))))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass,
          Lam ("hs", IsSet f, Lam ("hp", pure, Lam ("ht", total, Lam ("hf", func,
            Pair (Var "hs", Pair (Var "hp", Pair (Var "ht", Var "hf")))))))))
    } end

  (* 319. #8157 PiGraph value law: a pair (a, b)_D in a member f of PiGraph(F) has a in Dom(F)
          and b in F(a).  Purity gives (a, b)_D = (x1, y1)_D with x1 in Dom(F), y1 in F(x1);
          injectivity (thm_dunaev_pair_injectivity) and transport carry this back to a and b. *)
  val thm_319_pigraph_value : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val bB = Var "F"
      val f = Var "f"
      val a = Var "a"
      val b = Var "b"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x y = App (App (Const "DOPair", x), y)
      val memb = In f (App (Const "PiGraph", bB))
      val goal = And (In a (dom bB)) (In b (valOf bB a))
      fun body x1 y1 = And (Id (TClass, dp a b, dp x1 y1))
                           (And (In x1 (dom bB)) (In y1 (valOf bB x1)))
      val x1 = Var "x1"
      val y1 = Var "y1"
      val sym = equalityProof "pst_eq_sym"
      val inj = App (App (App (App (App (#proofProgram thm_64_dunaev_pair_injectivity, a), b), x1), y1),
                     Fst (Var "e2"))
      val ax = App (App (App (sym, a), x1), Fst inj)      (* x1 = a *)
      val by = App (App (App (sym, b), y1), Snd inj)      (* y1 = b *)
      val aInDom =
        Transport (TClass, Lam ("w", TClass, In (Var "w") (dom bB)), x1, a, ax, Fst (Snd (Var "e2")))
      val bInVx1 =
        Transport (TClass, Lam ("w", TClass, In (Var "w") (valOf bB x1)), y1, b, by, Snd (Snd (Var "e2")))
      val bInVa =
        Transport (TClass, Lam ("w", TClass, In b (valOf bB (Var "w"))), x1, a, ax, bInVx1)
      val pureAt = App (App (Fst (Snd hPG), dp a b), Var "hab")
    in {
      id = 319,
      name = "thm_pigraph_value",
      statement =
        Forall "F" TClass (Forall "f" TClass (Forall "a" TClass (Forall "b" TClass
          (Impl memb (Impl (In (dp a b) f) goal))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("a", TClass, Lam ("b", TClass,
          Lam ("h", memb, Lam ("hab", In (dp a b) f,
            App (App (pureAt, goal),
              Lam ("x1", TClass, Lam ("e1", Exists "y" TClass (body x1 (Var "y")),
                App (App (Var "e1", goal),
                  Lam ("y1", TClass, Lam ("e2", body x1 y1,
                    Pair (aInDom, bInVa)))))))))))))
    } end

  (* A represented value of a single-valued graph agrees with evaluation. *)
  val thm_value_of_graph_pair : TheoremRecord =
    let
      val f = Var "F" and u = Var "u" and y = Var "y" and z = Var "z"
      fun dp x1 y1 = App (App (Const "DOPair", x1), y1)
      fun valOf g x = App (App (Const "ValOf", g), x)
      val funcType = Forall "x" TClass (Forall "y" TClass (Forall "z" TClass
        (Impl (And (In (dp (Var "x") (Var "y")) f) (In (dp (Var "x") (Var "z")) f))
              (Id (TClass, Var "y", Var "z")))))
      val func = Let ("_fn", funcType, Var "single", Var "_fn")
      (* the two disjuncts of z in ValOf(f, u) *)
      val caseA = Exists "s" TClass (And (In (dp u (Var "s")) f) (In z (Var "s")))
      val hasVal = Exists "s" TClass (In (dp u (Var "s")) f)
      val caseB = Impl hasVal (Const "False")
      val case1 =
        Lam ("ex1", caseA,
          App (App (Var "ex1", In z y),
            Lam ("s", TClass, Lam ("hs", And (In (dp u (Var "s")) f) (In z (Var "s")),
              Transport (TClass, Lam ("w", TClass, In z (Var "w")), Var "s", y,
                App (App (App (App (func, u), Var "s"), y), Pair (Fst (Var "hs"), Var "hy")),
                Snd (Var "hs"))))))
      val exUY =
        Let ("_e", hasVal,
          Lam ("C", TProp, Lam ("k", Pi ("s", TClass, Pi ("_", In (dp u (Var "s")) f, Var "C")),
            App (App (Var "k", y), Var "hy"))),
          Var "_e")
      val case2 =
        Lam ("nex", caseB, App (App (Const "pst_false_elim", In z y), App (Var "nex", exUY)))
      (* z in ValOf(f, u) ascribed its unfolded type (Set(z) and the two cases), as asPiGraph *)
      val hzU = Let ("_hz", And (IsSet z) (Or caseA caseB), Var "hz", Var "_hz")
      val dir1 = Lam ("hz", In z (valOf f u), App (App (App (Snd hzU, In z y), case1), case2))
      val setZ =
        Let ("_s", Exists "Y" TClass (In z (Var "Y")),
          Lam ("C", TProp, Lam ("k", Pi ("Y", TClass, Pi ("_", In z (Var "Y"), Var "C")),
            App (App (Var "k", y), Var "hzy"))),
          Var "_s")
      val exA =
        Lam ("C2", TProp, Lam ("k", Pi ("s", TClass, Pi ("_", And (In (dp u (Var "s")) f) (In z (Var "s")), Var "C2")),
          App (App (Var "k", y), Pair (Var "hy", Var "hzy"))))
      val orLeft =
        Lam ("C", TProp, Lam ("l", Pi ("_", caseA, Var "C"), Lam ("r", Pi ("_", caseB, Var "C"),
          App (Var "l", exA))))
      val dir2 = Lam ("hzy", In z y, Pair (setZ, orLeft))
      val eqVY = App (App (App (Const "axm_extensionality", valOf f u), y),
                      Lam ("z", TClass, Pair (dir1, dir2)))
      val edge = In (dp u y) f
      fun bind k body = k ("F", TClass, k ("u", TClass, k ("y", TClass, body)))
    in {id = 358, name = "thm_value_of_graph_pair",
        statement = bind Pi (Impl (Func f) (Impl edge (Eq (valOf f u) y))),
        proofProgram = bind Lam (Lam ("single", Func f, Lam ("hy", edge, eqVY)))} end

  (* 320. #8157 bridge: the function-graph product lies in the pointwise product,
          forall F f. f in PiGraph(F) -> f in PiModel(F).
          For u in Dom(F), totality gives y with (u, y)_D in f; single-valuedness and
          extensionality give ValOf(f, u) = y; thm_pigraph_value gives y in F(u). (The converse fails:
          on an empty domain PiModel admits every set, thm_pigraph_empty_domain's remark.) *)
  val thm_320_pigraph_sub_pimodel : TheoremRecord =
    let
      val hPG = asPiGraph (Var "F") (Var "f") (Var "h")
      val bB = Var "F"
      val f = Var "f"
      val u = Var "u"
      val y = Var "y"
      val z = Var "z"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x1 y1 = App (App (Const "DOPair", x1), y1)
      val sym = equalityProof "pst_eq_sym"
      val memb = In f (App (Const "PiGraph", bB))
      val gu = In (valOf f u) (valOf bB u)
      val eqVY = App (App (App (App (App (#proofProgram thm_value_of_graph_pair, f), u), y),
                               Snd (Snd (Snd hPG))), Var "hy")
      val eqYV = App (App (App (sym, valOf f u), y), eqVY)
      val valLaw = App (App (App (App (App (App (#proofProgram thm_319_pigraph_value, bB), f), u), y),
                             Var "h"), Var "hy")
      val mainY = Transport (TClass, Lam ("w", TClass, In (Var "w") (valOf bB u)), y, valOf f u,
                             eqYV, Snd valLaw)
      val tot = App (App (Fst (Snd (Snd hPG)), u), Var "hu")
    in {
      id = 320,
      name = "thm_pigraph_sub_pimodel",
      statement =
        Forall "F" TClass (Forall "f" TClass (Impl memb (In f (App (Const "PiModel", bB))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("h", memb,
          Pair (Fst hPG,
            Lam ("u", TClass, Lam ("hu", In u (dom bB),
              App (App (tot, gu), Lam ("y", TClass, Lam ("hy", In (dp u y) f, mainY)))))))))
    } end

  (* A pair from either graph supplies an input and output. Totality supplies an edge
     in the other graph. FamEq on the domain of g and the value law identify the outputs. *)
  val thm_321_pigraph_ext : TheoremRecord =
    let
      val bB = Var "F"
      fun dom t = App (Const "Dom", t)
      fun valOf g x = App (App (Const "ValOf", g), x)
      fun dp x1 y1 = App (App (Const "DOPair", x1), y1)
      val sym = equalityProof "pst_eq_sym"
      fun memb t = In t (App (Const "PiGraph", bB))
      val f = Var "f" and g = Var "g"
      val hyp = App (App (Const "FamEq", f), g)
      val p = Var "p"
      val x = Var "x"
      val y = Var "y"
      val y2 = Var "y2"
      fun body xx yy = And (Id (TClass, p, dp xx yy))
                           (And (In xx (dom bB)) (In yy (valOf bB xx)))
      (* p in src -> p in dst; hSrc, hDst: membership proofs of src, dst in PiGraph(F);
         eqOf inSrc inDst: a proof of Eq y y2 from (x,y) in src and (x,y2) in dst *)
      fun direction src dst hSrc hDst eqOf =
        let
          val pureAt = App (App (Fst (Snd (asPiGraph bB src (Var hSrc))), p), Var "hp")
          val inSrc = Transport (TClass, Lam ("w", TClass, In (Var "w") src), p, dp x y,
                                 Fst (Var "e2"), Var "hp")
          val eqYY2 = eqOf inSrc (Var "hy2")
          val pXY2 = Transport (TClass, Lam ("w", TClass, Id (TClass, p, dp x (Var "w"))), y, y2,
                                eqYY2, Fst (Var "e2"))
          val result = Transport (TClass, Lam ("w", TClass, In (Var "w") dst), dp x y2, p,
                                  App (App (App (sym, p), dp x y2), pXY2), Var "hy2")
          val tot = App (App (Fst (Snd (Snd (asPiGraph bB dst (Var hDst)))), x), Fst (Snd (Var "e2")))
        in
          Lam ("hp", In p src,
            App (App (pureAt, In p dst),
              Lam ("x", TClass, Lam ("e1", Exists "y" TClass (body x (Var "y")),
                App (App (Var "e1", In p dst),
                  Lam ("y", TClass, Lam ("e2", body x y,
                    App (App (tot, In p dst),
                      Lam ("y2", TClass, Lam ("hy2", In (dp x y2) dst, result))))))))))
        end
      val onDomain = Let ("h", familyEqualityOver f g (dom g), Var "hH", Var "h")
      fun atEdge graph hg y edge =
        App (App (App (App (App (#proofProgram thm_value_of_graph_pair, graph), x), y),
                            Snd (Snd (Snd (asPiGraph bB graph (Var hg))))), edge)
      fun hApp a b inF inG =
        let val setX = ExIntro ("A", TClass, In x (Var "A")) (dom bB) (Fst (Snd (Var "e2")))
            val inDomG = Let ("domain", In x (dom g),
              Pair (setX, ExIntro ("v", TClass, In (dp x (Var "v")) g) b inG), Var "domain")
            val equality = App (App (onDomain, x), inDomG)
            val fx = valOf f x and gx = valOf g x
            val lhs = App (App (App (sym, fx), a), atEdge f "hf" a inF)
            fun trans i j k ij jk = App (App (App (App (App (equalityProof "pst_eq_trans", i), j), k), ij), jk)
        in trans a fx b lhs (trans fx gx b equality (atEdge g "hg" b inG)) end
      val d1 = direction (Var "f") (Var "g") "hf" "hg" (fn inF => fn inG => hApp y y2 inF inG)
      val d2 = direction (Var "g") (Var "f") "hg" "hf"
                 (fn inG => fn inF => App (App (App (sym, y2), y), hApp y2 y inF inG))
    in {
      id = 321,
      name = "thm_pigraph_ext",
      statement =
        Forall "F" TClass (Forall "f" TClass (Forall "g" TClass
          (Impl (memb (Var "f")) (Impl (memb (Var "g")) (Impl hyp (Eq (Var "f") (Var "g"))))))),
      proofProgram =
        Lam ("F", TClass, Lam ("f", TClass, Lam ("g", TClass,
          Lam ("hf", memb (Var "f"), Lam ("hg", memb (Var "g"), Lam ("hH", hyp,
            App (App (App (Const "axm_extensionality", Var "f"), Var "g"),
              Lam ("p", TClass, Pair (d1, d2)))))))))
    } end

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
      App (App (App (ov, goal), Lam (na, ta, fa)), Lam (nb, tb, fb))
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

  (* [WHY] #8226: the Peano laws and induction for the W-encoded natural numbers NatW
     (DependentEval.wDefinitions). zero <> succ and succ injective use no postulate: IsZeroW and
     PredW compute. Induction needs pst_funext (a node is sup(x, s) for every family s) and
     pst_proof_irrelevance (the label tt is the only element of Unit); this is the known gap
     between W-types and inductive types in intensional type theory (Dybjer 1997). *)
  local
    val unitT = Const "Unit"
    val boolT = Const "Bool"
    val emptyT = Const "Empty"
    val natT = Const "NatW"
    val arity = Const "NatArity"
    val tt = Const "Tt"
    val zero = Const "ZeroW"
    fun succ n = App (Const "SuccW", n)
    fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
    val trueT = Pi ("w_P", TProp, Pi ("_", Var "w_P", Var "w_P"))
    val falseT = Pi ("w_P", TProp, Var "w_P")
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun kTy lab cod = Pi ("w_y", App (arity, lab), cod)
    val n = Var "n"
    val m = Var "m"
    val unitEtaTy = Pi ("u", unitT, Id (unitT, tt, Var "u"))
    val unitEta =
      Lam ("u", unitT, SumRec (Const "True", Const "False", Lam ("w_u2", unitT, Id (unitT, tt, Var "w_u2")),
        Lam ("w_p", Const "True",
          Transport (Const "True", Lam ("w_p2", Const "True", Id (unitT, tt, InL (Const "True", Const "False", Var "w_p2"))),
                     trueI, Var "w_p", apps (Const "pst_proof_irrelevance") [Const "True", trueI, Var "w_p"], Refl tt)),
        Lam ("w_q", falseT, App (Var "w_q", Id (unitT, tt, InR (Const "True", Const "False", Var "w_q")))),
        Var "u"))
    fun eta u = App (unitEta, u)
    fun funext (a, f, g, h) = apps (Const "pst_funext") [a, Lam ("w_fx", a, natT), f, g, h]
    val P = Var "P"
    fun Pof t = App (P, t)
    val sucTy = Pi ("n", natT, Pi ("_", Pof n, Pof (succ n)))
    fun node lab s = Sup (boolT, arity, lab, s)
    fun inl u = InL (unitT, unitT, u)
    fun inr u = InR (unitT, unitT, u)
    fun kOf lab = Pi ("w_y", App (arity, lab), Pof (App (Var "s", Var "w_y")))
    fun motiveFor x2 = Pi ("s", kTy x2 natT, Pi ("k", kOf x2, Pof (node x2 (Var "s"))))
    val z0 = Lam ("w_e", emptyT, apps (Const "EmptyElim") [natT, Var "w_e"])
    val zeroCase =
      Lam ("u", unitT, Lam ("s", kTy (inl (Var "u")) natT, Lam ("k", kOf (inl (Var "u")),
        let
          (* ex falso into a proposition: EmptyElim targets Type 0, and Prop is not in Type 0 *)
          val goal = Id (natT, App (z0, Var "w_e"), App (Var "s", Var "w_e"))
          val pointwise = Lam ("w_e", emptyT,
                            WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e2", emptyT, goal),
                                  Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
                                    Lam ("w_ak", Pi ("w_ay", unitT, goal), App (Var "w_ak", tt)))), Var "w_e"))
          val toS = Transport (Pi ("_", emptyT, natT),
                      Lam ("w_f", Pi ("_", emptyT, natT), Id (natT, zero, node (inl tt) (Var "w_f"))),
                      z0, Var "s", funext (emptyT, z0, Var "s", pointwise), Refl zero)
          val toU = Transport (unitT, Lam ("w_u3", unitT, Id (natT, zero, node (inl (Var "w_u3")) (Var "s"))),
                      tt, Var "u", eta (Var "u"), toS)
        in Transport (natT, P, zero, node (inl (Var "u")) (Var "s"), toU, Var "pz") end)))
    val succCase =
      Lam ("u", unitT, Lam ("s", kTy (inr (Var "u")) natT, Lam ("k", kOf (inr (Var "u")),
        let
          val st = App (Var "s", tt)
          val const = Lam ("w_y", unitT, st)
          val pointwise = Lam ("w_y", unitT,
                            Transport (unitT, Lam ("w_y2", unitT, Id (natT, st, App (Var "s", Var "w_y2"))),
                                       tt, Var "w_y", eta (Var "w_y"), Refl st))
          val toS = Transport (Pi ("_", unitT, natT),
                      Lam ("w_f", Pi ("_", unitT, natT), Id (natT, succ st, node (inr tt) (Var "w_f"))),
                      const, Var "s", funext (unitT, const, Var "s", pointwise), Refl (succ st))
          val toU = Transport (unitT, Lam ("w_u3", unitT, Id (natT, succ st, node (inr (Var "w_u3")) (Var "s"))),
                      tt, Var "u", eta (Var "u"), toS)
        in Transport (natT, P, succ st, node (inr (Var "u")) (Var "s"), toU, apps (Var "ps") [st, App (Var "k", tt)]) end)))
  in
    (* 300. every element of Unit is tt *)
    val thm_300_unit_eta : TheoremRecord = {
      id = 300, name = "thm_unit_eta", statement = unitEtaTy, proofProgram = unitEta
    }
    (* 301. Peano: 0 is not a successor, for NatW; IsZeroW computes, no postulate *)
    val thm_301_natw_zero_not_succ : TheoremRecord = {
      id = 301, name = "thm_natw_zero_not_succ",
      statement = Pi ("n", natT, Pi ("h", Id (natT, succ n, zero), Const "False")),
      proofProgram =
        Lam ("n", natT, Lam ("h", Id (natT, succ n, zero),
          App (Transport (natT, Lam ("w_q", natT, Pi ("_", App (Const "IsZeroW", Var "w_q"), App (Const "IsZeroW", succ n))),
                          succ n, zero, Var "h", Lam ("w_z", App (Const "IsZeroW", succ n), Var "w_z")),
               trueI)))
    }
    (* 302. Peano: the successor of NatW is injective; PredW computes, no postulate *)
    val thm_302_natw_succ_inj : TheoremRecord = {
      id = 302, name = "thm_natw_succ_inj",
      statement = Pi ("n", natT, Pi ("m", natT, Pi ("h", Id (natT, succ n, succ m), Id (natT, n, m)))),
      proofProgram =
        Lam ("n", natT, Lam ("m", natT, Lam ("h", Id (natT, succ n, succ m),
          Transport (natT, Lam ("w_q", natT, Id (natT, n, App (Const "PredW", Var "w_q"))), succ n, succ m, Var "h", Refl n))))
    }
    (* 303. induction on NatW into Prop, from wrec, pst_funext and pst_proof_irrelevance *)
    val thm_303_natw_induction : TheoremRecord = {
      id = 303, name = "thm_natw_induction",
      statement = Pi ("P", Pi ("_", natT, TProp), Pi ("pz", Pof zero, Pi ("ps", sucTy, Pi ("n", natT, Pof n)))),
      proofProgram =
        Lam ("P", Pi ("_", natT, TProp), Lam ("pz", Pof zero, Lam ("ps", sucTy, Lam ("n", natT,
          WRec (boolT, arity, P,
            Lam ("x", boolT, Lam ("s", kTy (Var "x") natT, Lam ("k", kOf (Var "x"),
              apps (SumRec (unitT, unitT, Lam ("w_x2", boolT, motiveFor (Var "w_x2")), zeroCase, succCase, Var "x"))
                   [Var "s", Var "k"]))),
            n)))))
    }
  end

  (* [WHY] #8226: Nat and NatW are isomorphic. Both round trips compute on constructors, so each
     is an induction whose step is congruence (transport). *)
  local
    val natW = Const "NatW"
    fun toW t = App (Const "NatToW", t)
    fun fromW t = App (Const "NatFromW", t)
  in
    val thm_313_nat_to_natw_round_trip : TheoremRecord = {
      id = 313, name = "thm_nat_to_natw_round_trip",
      statement = Pi ("n", TNat, Id (TNat, fromW (toW (Var "n")), Var "n")),
      proofProgram =
        Lam ("n", TNat, NatRec (Lam ("w_m", TNat, Id (TNat, fromW (toW (Var "w_m")), Var "w_m")), Refl (NatLit 0),
          Lam ("w_k", TNat, Lam ("w_ih", Id (TNat, fromW (toW (Var "w_k")), Var "w_k"),
            Transport (TNat, Lam ("w_q", TNat, Id (TNat, Succ (fromW (toW (Var "w_k"))), Succ (Var "w_q"))),
                       fromW (toW (Var "w_k")), Var "w_k", Var "w_ih", Refl (Succ (fromW (toW (Var "w_k"))))))),
          Var "n"))
    }
    val thm_314_natw_to_nat_round_trip : TheoremRecord =
      let
        val motive = Lam ("w_m", natW, Id (natW, toW (fromW (Var "w_m")), Var "w_m"))
        val step =
          Lam ("w_k", natW, Lam ("w_ih", Id (natW, toW (fromW (Var "w_k")), Var "w_k"),
            Transport (natW, Lam ("w_q", natW, Id (natW, App (Const "SuccW", toW (fromW (Var "w_k"))), App (Const "SuccW", Var "w_q"))),
                       toW (fromW (Var "w_k")), Var "w_k", Var "w_ih", Refl (App (Const "SuccW", toW (fromW (Var "w_k")))))))
      in {
        id = 314, name = "thm_natw_to_nat_round_trip",
        statement = Pi ("n", natW, Id (natW, toW (fromW (Var "n")), Var "n")),
        proofProgram =
          Lam ("n", natW, App (App (App (App (#proofProgram thm_303_natw_induction, motive), Refl (Const "ZeroW")), step), Var "n"))
      } end
  end

  (* [WHY] #8226: constructor laws of the W-encoded lists ListW (DependentEval.listDefinitions);
     IsNilW, HeadOrW and TailW compute, so no postulate is used. *)
  local
    val A = Var "A"
    val listT = App (Const "ListW", A)
    val nilA = App (Const "NilW", A)
    fun cons h t = App (App (App (Const "ConsW", A), h), t)
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun forallA body = Pi ("A", Universe 0, body)
    fun lamA body = Lam ("A", Universe 0, body)
    val (a, b, l, k) = (Var "a", Var "b", Var "l", Var "k")
    val eqTy = Id (listT, cons a l, cons b k)
    fun binders body = Pi ("a", A, Pi ("l", listT, Pi ("b", A, Pi ("k", listT, Pi ("h", eqTy, body)))))
    fun lams body = Lam ("a", A, Lam ("l", listT, Lam ("b", A, Lam ("k", listT, Lam ("h", eqTy, body)))))
    fun along motive start = Transport (listT, Lam ("w_q", listT, motive (Var "w_q")), cons a l, cons b k, Var "h", start)
  in
    (* 304. a cons is not nil *)
    val thm_304_listw_cons_not_nil : TheoremRecord = {
      id = 304, name = "thm_listw_cons_not_nil",
      statement = forallA (Pi ("a", A, Pi ("l", listT, Pi ("h", Id (listT, cons a l, nilA), Const "False")))),
      proofProgram =
        lamA (Lam ("a", A, Lam ("l", listT, Lam ("h", Id (listT, cons a l, nilA),
          App (Transport (listT,
                 Lam ("w_q", listT, Pi ("_", App (App (Const "IsNilW", A), Var "w_q"), App (App (Const "IsNilW", A), cons a l))),
                 cons a l, nilA, Var "h", Lam ("w_z", App (App (Const "IsNilW", A), cons a l), Var "w_z")),
               trueI)))))
    }
    (* 305. equal conses have equal heads *)
    val thm_305_listw_cons_inj_head : TheoremRecord = {
      id = 305, name = "thm_listw_cons_inj_head",
      statement = forallA (binders (Id (A, a, b))),
      proofProgram = lamA (lams (along (fn q => Id (A, a, App (App (App (Const "HeadOrW", A), a), q))) (Refl a)))
    }
    (* 307. induction on ListW A into Prop, from wrec, pst_funext and pst_proof_irrelevance *)
    val thm_307_listw_induction : TheoremRecord =
      let
        val unitT = Const "Unit"
        val emptyT = Const "Empty"
        val tt = Const "Tt"
        val labT = TSum (unitT, A)
        val ar = App (Const "ListArity", A)
        fun node lab sv = Sup (labT, ar, lab, sv)
        fun kTy lab cod = Pi ("w_y", App (ar, lab), cod)
        fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
        val P = Var "P"
        fun Pof t = App (P, t)
        fun kOf lab = Pi ("w_y", App (ar, lab), Pof (App (Var "s", Var "w_y")))
        fun motiveFor x2 = Pi ("s", kTy x2 listT, Pi ("k", kOf x2, Pof (node x2 (Var "s"))))
        val trueC = Const "True"
        val falseT = Pi ("w_P", TProp, Var "w_P")
        val unitEta =   (* as thm_unit_eta *)
          Lam ("u", unitT, SumRec (trueC, Const "False", Lam ("w_u2", unitT, Id (unitT, tt, Var "w_u2")),
            Lam ("w_p", trueC,
              Transport (trueC, Lam ("w_p2", trueC, Id (unitT, tt, InL (trueC, Const "False", Var "w_p2"))),
                         trueI, Var "w_p", apps (Const "pst_proof_irrelevance") [trueC, trueI, Var "w_p"], Refl tt)),
            Lam ("w_q", falseT, App (Var "w_q", Id (unitT, tt, InR (trueC, Const "False", Var "w_q")))),
            Var "u"))
        fun funext (dom, f, g, h) = apps (Const "pst_funext") [dom, Lam ("w_fx", dom, listT), f, g, h]
        val z0 = Lam ("w_e", emptyT, apps (Const "EmptyElim") [listT, Var "w_e"])
        val nilCase =
          Lam ("u", unitT, Lam ("s", kTy (InL (unitT, A, Var "u")) listT, Lam ("k", kOf (InL (unitT, A, Var "u")),
            let
              val goal = Id (listT, App (z0, Var "w_e"), App (Var "s", Var "w_e"))
              val pointwise = Lam ("w_e", emptyT,
                                WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e2", emptyT, goal),
                                      Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
                                        Lam ("w_ak", Pi ("w_ay", unitT, goal), App (Var "w_ak", tt)))), Var "w_e"))
              val toS = Transport (Pi ("_", emptyT, listT),
                          Lam ("w_f", Pi ("_", emptyT, listT), Id (listT, nilA, node (InL (unitT, A, tt)) (Var "w_f"))),
                          z0, Var "s", funext (emptyT, z0, Var "s", pointwise), Refl nilA)
              val toU = Transport (unitT, Lam ("w_u3", unitT, Id (listT, nilA, node (InL (unitT, A, Var "w_u3")) (Var "s"))),
                          tt, Var "u", App (unitEta, Var "u"), toS)
            in Transport (listT, P, nilA, node (InL (unitT, A, Var "u")) (Var "s"), toU, Var "pn") end)))
        val consCase =
          Lam ("h", A, Lam ("s", kTy (InR (unitT, A, Var "h")) listT, Lam ("k", kOf (InR (unitT, A, Var "h")),
            let
              val st = App (Var "s", tt)
              val const = Lam ("w_y", unitT, st)
              val pointwise = Lam ("w_y", unitT,
                                Transport (unitT, Lam ("w_y2", unitT, Id (listT, st, App (Var "s", Var "w_y2"))),
                                           tt, Var "w_y", App (unitEta, Var "w_y"), Refl st))
              val toS = Transport (Pi ("_", unitT, listT),
                          Lam ("w_f", Pi ("_", unitT, listT), Id (listT, cons (Var "h") st, node (InR (unitT, A, Var "h")) (Var "w_f"))),
                          const, Var "s", funext (unitT, const, Var "s", pointwise), Refl (cons (Var "h") st))
            in Transport (listT, P, cons (Var "h") st, node (InR (unitT, A, Var "h")) (Var "s"), toS,
                          apps (Var "pc") [Var "h", st, App (Var "k", tt)]) end)))
        val consTy = Pi ("h", A, Pi ("t", listT, Pi ("_", Pof (Var "t"), Pof (cons (Var "h") (Var "t")))))
      in {
        id = 307, name = "thm_listw_induction",
        statement = forallA (Pi ("P", Pi ("_", listT, TProp), Pi ("pn", Pof nilA, Pi ("pc", consTy, Pi ("l", listT, Pof l))))),
        proofProgram =
          lamA (Lam ("P", Pi ("_", listT, TProp), Lam ("pn", Pof nilA, Lam ("pc", consTy, Lam ("l", listT,
            WRec (labT, ar, P,
              Lam ("x", labT, Lam ("s", kTy (Var "x") listT, Lam ("k", kOf (Var "x"),
                apps (SumRec (unitT, A, Lam ("w_x2", labT, motiveFor (Var "w_x2")), nilCase, consCase, Var "x"))
                     [Var "s", Var "k"]))),
              l))))))
      } end
    (* 306. equal conses have equal tails *)
    val thm_306_listw_cons_inj_tail : TheoremRecord = {
      id = 306, name = "thm_listw_cons_inj_tail",
      statement = forallA (binders (Id (listT, l, k))),
      proofProgram = lamA (lams (along (fn q => Id (listT, l, App (App (Const "TailW", A), q))) (Refl l)))
    }
  end

  (* [WHY] #8226: constructor laws of the W-encoded binary trees TreeW
     (DependentEval.treeDefinitions); IsLeafW, LabelOrW, LeftW and RightW compute, no postulate. *)
  local
    val A = Var "A"
    val treeT = App (Const "TreeW", A)
    fun leaf a = App (App (Const "LeafW", A), a)
    fun branch l r = App (App (App (Const "BranchW", A), l), r)
    fun op1 c t = App (App (Const c, A), t)
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun forallA body = Pi ("A", Universe 0, body)
    fun lamA body = Lam ("A", Universe 0, body)
    val (a, b, l, r, l2, r2) = (Var "a", Var "b", Var "l", Var "r", Var "l2", Var "r2")
    fun along ty x y motive start = Transport (ty, Lam ("w_q", ty, motive (Var "w_q")), x, y, Var "h", start)
    val brEq = Id (treeT, branch l r, branch l2 r2)
    fun brBinders body = Pi ("l", treeT, Pi ("r", treeT, Pi ("l2", treeT, Pi ("r2", treeT, Pi ("h", brEq, body)))))
    fun brLams body = Lam ("l", treeT, Lam ("r", treeT, Lam ("l2", treeT, Lam ("r2", treeT, Lam ("h", brEq, body)))))
  in
    (* 308. a leaf is not a branch *)
    val thm_308_treew_leaf_not_branch : TheoremRecord = {
      id = 308, name = "thm_treew_leaf_not_branch",
      statement = forallA (Pi ("a", A, Pi ("l", treeT, Pi ("r", treeT, Pi ("h", Id (treeT, branch l r, leaf a), Const "False"))))),
      proofProgram =
        lamA (Lam ("a", A, Lam ("l", treeT, Lam ("r", treeT, Lam ("h", Id (treeT, branch l r, leaf a),
          App (along treeT (branch l r) (leaf a)
                 (fn q => Pi ("_", op1 "IsLeafW" q, op1 "IsLeafW" (branch l r)))
                 (Lam ("w_z", op1 "IsLeafW" (branch l r), Var "w_z")),
               trueI))))))
    }
    (* 309. leaves with equal trees have equal labels *)
    val thm_309_treew_leaf_inj : TheoremRecord = {
      id = 309, name = "thm_treew_leaf_inj",
      statement = forallA (Pi ("a", A, Pi ("b", A, Pi ("h", Id (treeT, leaf a, leaf b), Id (A, a, b))))),
      proofProgram =
        lamA (Lam ("a", A, Lam ("b", A, Lam ("h", Id (treeT, leaf a, leaf b),
          along treeT (leaf a) (leaf b) (fn q => Id (A, a, App (App (App (Const "LabelOrW", A), a), q))) (Refl a)))))
    }
    (* 312. induction on TreeW A into Prop, from wrec, pst_funext and pst_proof_irrelevance *)
    val thm_312_treew_induction : TheoremRecord =
      let
        val unitT = Const "Unit"
        val emptyT = Const "Empty"
        val boolT = Const "Bool"
        val tt = Const "Tt"
        val labT = TSum (A, unitT)
        val ar = App (Const "TreeArity", A)
        fun node lab sv = Sup (labT, ar, lab, sv)
        fun kTy lab cod = Pi ("w_y", App (ar, lab), cod)
        fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
        val P = Var "P"
        fun Pof t = App (P, t)
        fun kOf lab = Pi ("w_y", App (ar, lab), Pof (App (Var "s", Var "w_y")))
        fun motiveFor x2 = Pi ("s", kTy x2 treeT, Pi ("k", kOf x2, Pof (node x2 (Var "s"))))
        val trueC = Const "True"
        val falseT = Pi ("w_P", TProp, Var "w_P")
        val unitEta =   (* as thm_unit_eta *)
          Lam ("u", unitT, SumRec (trueC, Const "False", Lam ("w_u2", unitT, Id (unitT, tt, Var "w_u2")),
            Lam ("w_p", trueC,
              Transport (trueC, Lam ("w_p2", trueC, Id (unitT, tt, InL (trueC, Const "False", Var "w_p2"))),
                         trueI, Var "w_p", apps (Const "pst_proof_irrelevance") [trueC, trueI, Var "w_p"], Refl tt)),
            Lam ("w_q", falseT, App (Var "w_q", Id (unitT, tt, InR (trueC, Const "False", Var "w_q")))),
            Var "u"))
        fun funext (dom, f, g, h) = apps (Const "pst_funext") [dom, Lam ("w_fx", dom, treeT), f, g, h]
        val z0 = Lam ("w_e", emptyT, apps (Const "EmptyElim") [treeT, Var "w_e"])
        val leafCase =
          Lam ("a", A, Lam ("s", kTy (InL (A, unitT, Var "a")) treeT, Lam ("k", kOf (InL (A, unitT, Var "a")),
            let
              val goal = Id (treeT, App (z0, Var "w_e"), App (Var "s", Var "w_e"))
              val pointwise = Lam ("w_e", emptyT,
                                WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e2", emptyT, goal),
                                      Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
                                        Lam ("w_ak", Pi ("w_ay", unitT, goal), App (Var "w_ak", tt)))), Var "w_e"))
              val toS = Transport (Pi ("_", emptyT, treeT),
                          Lam ("w_f", Pi ("_", emptyT, treeT), Id (treeT, leaf (Var "a"), node (InL (A, unitT, Var "a")) (Var "w_f"))),
                          z0, Var "s", funext (emptyT, z0, Var "s", pointwise), Refl (leaf (Var "a")))
            in Transport (treeT, P, leaf (Var "a"), node (InL (A, unitT, Var "a")) (Var "s"), toS, App (Var "pl", Var "a")) end)))
        val branchCase =
          Lam ("u", unitT, Lam ("s", kTy (InR (A, unitT, Var "u")) treeT, Lam ("k", kOf (InR (A, unitT, Var "u")),
            let
              val inlB = InL (unitT, unitT, tt)
              val inrB = InR (unitT, unitT, tt)
              val sl = App (Var "s", inlB)
              val sr = App (Var "s", inrB)
              val pick = Lam ("w_b", boolT, SumRec (unitT, unitT, Lam ("w_b2", boolT, treeT),
                                                    Lam ("w_u", unitT, sl), Lam ("w_u", unitT, sr), Var "w_b"))
              fun side inj sx = Lam ("w_v", unitT,
                Transport (unitT, Lam ("w_v2", unitT, Id (treeT, sx, App (Var "s", inj (Var "w_v2")))),
                           tt, Var "w_v", App (unitEta, Var "w_v"), Refl sx))
              val pointwise = Lam ("w_b", boolT,
                SumRec (unitT, unitT, Lam ("w_b3", boolT, Id (treeT, App (pick, Var "w_b3"), App (Var "s", Var "w_b3"))),
                        side (fn v => InL (unitT, unitT, v)) sl, side (fn v => InR (unitT, unitT, v)) sr, Var "w_b"))
              val toS = Transport (Pi ("_", boolT, treeT),
                          Lam ("w_f", Pi ("_", boolT, treeT), Id (treeT, branch sl sr, node (InR (A, unitT, tt)) (Var "w_f"))),
                          pick, Var "s", funext (boolT, pick, Var "s", pointwise), Refl (branch sl sr))
              val toU = Transport (unitT, Lam ("w_u3", unitT, Id (treeT, branch sl sr, node (InR (A, unitT, Var "w_u3")) (Var "s"))),
                          tt, Var "u", App (unitEta, Var "u"), toS)
            in Transport (treeT, P, branch sl sr, node (InR (A, unitT, Var "u")) (Var "s"), toU,
                          apps (Var "pb") [sl, sr, App (Var "k", inlB), App (Var "k", inrB)]) end)))
        val leafTy = Pi ("a", A, Pof (leaf (Var "a")))
        val branchTy = Pi ("l", treeT, Pi ("r", treeT, Pi ("_", Pof l, Pi ("_", Pof r, Pof (branch l r)))))
      in {
        id = 312, name = "thm_treew_induction",
        statement = forallA (Pi ("P", Pi ("_", treeT, TProp), Pi ("pl", leafTy, Pi ("pb", branchTy, Pi ("t", treeT, Pof (Var "t")))))),
        proofProgram =
          lamA (Lam ("P", Pi ("_", treeT, TProp), Lam ("pl", leafTy, Lam ("pb", branchTy, Lam ("t", treeT,
            WRec (labT, ar, P,
              Lam ("x", labT, Lam ("s", kTy (Var "x") treeT, Lam ("k", kOf (Var "x"),
                apps (SumRec (A, unitT, Lam ("w_x2", labT, motiveFor (Var "w_x2")), leafCase, branchCase, Var "x"))
                     [Var "s", Var "k"]))),
              Var "t"))))))
      } end
    (* 310, 311. equal branches have equal left and equal right subtrees *)
    val thm_310_treew_branch_inj_left : TheoremRecord = {
      id = 310, name = "thm_treew_branch_inj_left",
      statement = forallA (brBinders (Id (treeT, l, l2))),
      proofProgram = lamA (brLams (along treeT (branch l r) (branch l2 r2) (fn q => Id (treeT, l, op1 "LeftW" q)) (Refl l)))
    }
    val thm_311_treew_branch_inj_right : TheoremRecord = {
      id = 311, name = "thm_treew_branch_inj_right",
      statement = forallA (brBinders (Id (treeT, r, r2))),
      proofProgram = lamA (brLams (along treeT (branch l r) (branch l2 r2) (fn q => Id (treeT, r, op1 "RightW" q)) (Refl r)))
    }
  end

  (* [WHY] #8227 (operator 2026-12-09: "justify, keep"): the primitive List and Tree are
     isomorphic to ListW and TreeW. Every round trip computes on constructors, so each proof is
     an induction whose step is congruence (one transport per recursive argument). *)
  local
    val A = Var "A"
    fun forallA body = Pi ("A", Universe 0, body)
    fun lamA body = Lam ("A", Universe 0, body)
    fun c2 name x = App (App (Const name, A), x)
    fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
    (* from e : Id(ty, a, b) and a goal Id(ty2, f a, f b): congruence by transport *)
    fun cong ty ty2 f a b e = Transport (ty, Lam ("w_q", ty, Id (ty2, f a, f (Var "w_q"))), a, b, e, Refl (f a))
    (* list *)
    val listT = TList A
    val listW = App (Const "ListW", A)
    fun lRound l = c2 "ListFromW" (c2 "ListToW" l)
    fun wRoundL l = c2 "ListToW" (c2 "ListFromW" l)
    (* tree *)
    val treeT = TTree A
    val treeW = App (Const "TreeW", A)
    fun tRound t = c2 "TreeFromW" (c2 "TreeToW" t)
    fun wRoundT t = c2 "TreeToW" (c2 "TreeFromW" t)
    fun consW h t = App (App (App (Const "ConsW", A), h), t)
    fun branchW l r = App (App (App (Const "BranchW", A), l), r)
  in
    val thm_324_list_to_listw_round_trip : TheoremRecord = {
      id = 324, name = "thm_list_to_listw_round_trip",
      statement = forallA (Pi ("l", listT, Id (listT, lRound (Var "l"), Var "l"))),
      proofProgram = lamA (Lam ("l", listT,
        ListRec (A, Lam ("w_m", listT, Id (listT, lRound (Var "w_m"), Var "w_m")), Refl (Nil A),
          Lam ("w_h", A, Lam ("w_t", listT, Lam ("w_ih", Id (listT, lRound (Var "w_t"), Var "w_t"),
            cong listT listT (fn x => Cons (A, Var "w_h", x)) (lRound (Var "w_t")) (Var "w_t") (Var "w_ih")))),
          Var "l")))
    }
    val thm_325_listw_to_list_round_trip : TheoremRecord =
      let
        val motive = Lam ("w_m", listW, Id (listW, wRoundL (Var "w_m"), Var "w_m"))
        val step = Lam ("w_h", A, Lam ("w_t", listW, Lam ("w_ih", Id (listW, wRoundL (Var "w_t"), Var "w_t"),
          cong listW listW (fn x => consW (Var "w_h") x) (wRoundL (Var "w_t")) (Var "w_t") (Var "w_ih"))))
      in {
        id = 325, name = "thm_listw_to_list_round_trip",
        statement = forallA (Pi ("l", listW, Id (listW, wRoundL (Var "l"), Var "l"))),
        proofProgram = lamA (Lam ("l", listW,
          apps (#proofProgram thm_307_listw_induction) [A, motive, Refl (App (Const "NilW", A)), step, Var "l"]))
      } end
    val thm_326_tree_to_treew_round_trip : TheoremRecord =
      let
        fun eqT t = Id (treeT, tRound t, t)
        (* both subtrees: first rewrite the left, then the right *)
        val step = Lam ("w_l", treeT, Lam ("w_r", treeT, Lam ("w_il", eqT (Var "w_l"), Lam ("w_ir", eqT (Var "w_r"),
          Transport (treeT, Lam ("w_q", treeT, Id (treeT, Branch (A, tRound (Var "w_l"), tRound (Var "w_r")), Branch (A, Var "w_l", Var "w_q"))),
                     tRound (Var "w_r"), Var "w_r", Var "w_ir",
                     cong treeT treeT (fn x => Branch (A, x, tRound (Var "w_r"))) (tRound (Var "w_l")) (Var "w_l") (Var "w_il"))))))
      in {
        id = 326, name = "thm_tree_to_treew_round_trip",
        statement = forallA (Pi ("t", treeT, eqT (Var "t"))),
        proofProgram = lamA (Lam ("t", treeT,
          TreeRec (A, Lam ("w_m", treeT, eqT (Var "w_m")), Lam ("w_a", A, Refl (Leaf (A, Var "w_a"))), step, Var "t")))
      } end
    val thm_327_treew_to_tree_round_trip : TheoremRecord =
      let
        fun eqW t = Id (treeW, wRoundT t, t)
        val step = Lam ("w_l", treeW, Lam ("w_r", treeW, Lam ("w_il", eqW (Var "w_l"), Lam ("w_ir", eqW (Var "w_r"),
          Transport (treeW, Lam ("w_q", treeW, Id (treeW, branchW (wRoundT (Var "w_l")) (wRoundT (Var "w_r")), branchW (Var "w_l") (Var "w_q"))),
                     wRoundT (Var "w_r"), Var "w_r", Var "w_ir",
                     cong treeW treeW (fn x => branchW x (wRoundT (Var "w_r"))) (wRoundT (Var "w_l")) (Var "w_l") (Var "w_il"))))))
      in {
        id = 327, name = "thm_treew_to_tree_round_trip",
        statement = forallA (Pi ("t", treeW, eqW (Var "t"))),
        proofProgram = lamA (Lam ("t", treeW,
          apps (#proofProgram thm_312_treew_induction)
            [A, Lam ("w_m", treeW, eqW (Var "w_m")), Lam ("w_a", A, Refl (App (App (Const "LeafW", A), Var "w_a"))), step, Var "t"]))
      } end
  end

  (* [WHY] #8228, FACTBOOK 6a: small types (SmallType n, model U_n). The second record proves the
     same statement through the large polymorphic identity, so the checker's one-way subsumption
     (a small type where a large sort is expected) is exercised at load time. *)
  local
    val S0 = SmallUniverse 0
    val smallIdTy = Pi ("X", S0, Pi ("_", Var "X", Var "X"))
    val largeId = Lam ("Y", Universe 0, Lam ("y", Var "Y", Var "y"))
  in
    (* 328. the identity on every small type *)
    val thm_328_small_identity : TheoremRecord = {
      id = 328, name = "thm_small_identity", statement = smallIdTy,
      proofProgram = Lam ("X", S0, Lam ("x", Var "X", Var "x"))
    }
    (* 329. the same, by instantiating the large identity at a small type *)
    val thm_329_small_identity_by_large : TheoremRecord = {
      id = 329, name = "thm_small_identity_by_large", statement = smallIdTy,
      proofProgram = Lam ("X", S0, App (largeId, Var "X"))
    }
  end

  local
    val u = Var "U"
    fun pred name = App (Const name, u)
    fun definition id name lhs rhs : TheoremRecord = {
      id = id, name = name,
      statement = Forall "U" TClass (Iff lhs rhs),
      proofProgram = Lam ("U", TClass, DefIff lhs rhs)
    }
  in
    val def_class_preuniverse = definition 343 "def_class_preuniverse" (pred "ClassPreuniverse") (preuniverseBody u)
    val def_limit_ordinal = definition 344 "def_limit_ordinal" (pred "LimitOrd") (And (Ord u) (successorClosure u))
    val def_nonempty_limit_ordinal_class = definition 345 "def_nonempty_limit_ordinal_class" (pred "NonemptyLimitOrd")
      (And (pred "LimitOrd") (Impl (Eq u EmptySet) (Const "False")))
    val def_class_universe = definition 290 "def_class_universe" (pred "ClassUniverse")
      (And (In Omega u) (pred "ClassPreuniverse"))
    val def_universe = definition 291 "def_universe" (pred "Universe")
      (And (pred "ClassUniverse") (IsSet u))
  end

  local
    fun definition id name params head body : TheoremRecord =
      let val lhs = List.foldl (fn (x, f) => App (f, Var x)) (Const head) params
          fun bind constructor term = List.foldr (fn (x,b) => constructor (x,TClass,b)) term params
      in {id = id, name = name, statement = bind Pi (Iff lhs body),
          proofProgram = bind Lam (DefIff lhs body)} end
    val a = Var "A" and b = Var "B" and f = Var "F"
    val n = Var "n"
    val element = Var "a"
    val tag = taggedElement element n
    val marked = App (App (Const "Mark", a), n)
    val graph = Var "L"
    val projectorTag = Var "s"
    val projected = taggedProjection projectorTag graph
    fun bindProjection constructor body =
      constructor ("s", TClass, constructor ("L", TClass, body))
    fun projection id name symbol tag : TheoremRecord =
      let val coordinate = App (Const symbol, graph)
      in {id = id, name = name, statement = Pi ("L", TClass, Eq coordinate (taggedProjection tag graph)),
          proofProgram = Lam ("L", TClass, Refl coordinate)} end
    fun numeral id name symbol body : TheoremRecord =
      {id = id, name = name, statement = Eq (Const symbol) body, proofProgram = Refl (Const symbol)}
  in
    val def_set1 = numeral 341 "def_set1" "set1" set1Body
    val def_set2 = numeral 342 "def_set2" "set2" set2Body
    val def_tagged_element : TheoremRecord = {id = 337, name = "def_tagged_element",
      statement = Pi ("a", TClass, Pi ("n", TClass, Eq tag (taggedElementBody element n))),
      proofProgram = Lam ("a", TClass, Lam ("n", TClass, Refl tag))}
    val def_class_function = definition 362 "def_class_function" ["F"] "ClassFunction" (classFunctionBody f)
    val def_identity_class_function : TheoremRecord =
      {id = 363, name = "def_identity_class_function",
       statement = Eq (Const "IdentityClassFunction") identityClassBody,
       proofProgram = Refl (Const "IdentityClassFunction")}
    val def_indexed_union_closed = definition 364 "def_indexed_union_closed" ["U"] "IndexedUnionClosed"
      (indexedUnionBody (Var "U"))
    val def_family_equality_over = definition 353 "def_family_equality_over" ["F","G","A"] "FamEqOver"
      (familyEqualityOver f (Var "G") a)
    val def_family_membership_over = definition 354 "def_family_membership_over" ["F","G","A"] "FamInOver"
      (familyMembershipOver f (Var "G") a)
    val def_family_equality = definition 355 "def_family_equality" ["F","G"] "FamEq"
      (familyOver "FamEqOver" f (Var "G") (App (Const "Dom", Var "G")))
    val def_family_membership = definition 356 "def_family_membership" ["F","G"] "FamIn"
      (familyOver "FamInOver" f (Var "G") (App (Const "Dom", Var "G")))
    val def_pointwise_product : TheoremRecord =
      let val member = In (Var "f") (App (Const "PiModel", f))
          val rhs = And (IsSet (Var "f")) (App (App (Const "FamIn", Var "f"), f))
          fun bind k body = k ("F", TClass, k ("f", TClass, body))
      in {id = 357, name = "def_pointwise_product", statement = bind Pi (Iff member rhs),
          proofProgram = bind Lam (DefIff member rhs)} end
    val def_relational_image : TheoremRecord = {id = 346, name = "def_relational_image",
      statement = Forall "F" TClass (Forall "A" TClass (Eq (App (App (Const "Image", f), a)) (relationalImageBody f a))),
      proofProgram = Lam ("F", TClass, Lam ("A", TClass, Refl (App (App (Const "Image", f), a))))}
    val def_mark : TheoremRecord = {id = 333, name = "def_mark",
      statement = Pi ("A", TClass, Pi ("n", TClass, Eq marked (markBody a n))),
      proofProgram = Lam ("A", TClass, Lam ("n", TClass, Refl marked))}
    val def_tagged_projection : TheoremRecord = {id = 340, name = "def_tagged_projection",
      statement = bindProjection Pi (Eq projected (taggedProjectionBody projectorTag graph)),
      proofProgram = bindProjection Lam (Refl projected)}
    val def_first_projection = projection 338 "def_first_projection" "DunaevPr1" (Const "set1")
    val def_second_projection = projection 339 "def_second_projection" "DunaevPr2" (Const "set2")
    val def_class_map = definition 334 "def_class_map" ["F","A","B"] "ClassMap" (classMapBody f a b)
    val def_at_most_one : TheoremRecord =
      let val p = Var "P" and pTy = Pi ("_", TClass, TProp)
          val lhs = App (Const "AtMostOne", p) and rhs = atMostOneBody p
      in {id = 365, name = "def_at_most_one", statement = Pi ("P", pTy, Iff lhs rhs),
          proofProgram = Lam ("P", pTy, DefIff lhs rhs)} end
    val def_injective = definition 335 "def_injective" ["F"] "Injective" (injectiveBody f)
    val def_class_injection = definition 366 "def_class_injection" ["F"] "ClassInjection" (classInjectionBody f)
    val def_card_less_eq = definition 336 "def_card_less_eq" ["A","B"] "CardLessEq" (cardLessEqBody a b)
  end

  local
    val u = Var "U" and b = Var "b"
    fun pre u = App (Const "ClassPreuniverse", u)
    fun limit u = App (Const "LimitOrd", u)
    fun succ x = App (Const "SuccOrd", x)
    fun asType ty proof = Let ("p%", ty, proof, Var "p%")
    fun pairfulLaw u =
      Forall "x" TClass (Forall "y" TClass
        (Impl (And (In (Var "x") u) (In (Var "y") u)) (In (UPair (Var "x") (Var "y")) u)))
    fun memberSubset a b proof = App (Fst (App (App (#proofProgram def_25_subclass, a), b)), proof)
    fun omegaInd () = App (App (Const "pst_ind_elim", Omega), #proofProgram thm_46_omega_ind)
    val noZero = Const "pst_empty_no_elements"
  in
    val thm_class_preuniverse_pair_closed : TheoremRecord =
      let val closure = asType (preuniverseBody u) (Var "pre")
      in {id = 349, name = "thm_class_preuniverse_pair_closed",
          statement = Forall "U" TClass (Impl (pre u) (pairfulLaw u)),
          proofProgram = Lam ("U", TClass, Lam ("pre", pre u, Fst (Snd (Snd (Snd closure)))))} end

    val thm_empty_limit_ordinal : TheoremRecord =
      let val contradiction = App (App (noZero, b), Var "hb")
          val closure = Lam ("b", TClass, Lam ("hb", In b EmptySet,
            App (App (Const "pst_false_elim", In (succ b) EmptySet), contradiction)))
      in {id = 350, name = "thm_empty_limit_ordinal", statement = limit EmptySet,
          proofProgram = Pair (Const "pst_empty_ord", closure)} end

    val thm_omega_nonempty_limit_ordinal : TheoremRecord =
      let val eq = Eq Omega EmptySet
          val zeroInOmega = Fst (omegaInd ())
          val inEmpty = Transport (TClass, Lam ("c", TClass, In EmptySet (Var "c")),
                                    Omega, EmptySet, Var "equal", zeroInOmega)
      in {id = 351, name = "thm_omega_nonempty_limit_ordinal",
          statement = App (Const "NonemptyLimitOrd", Omega),
          proofProgram = Pair (Pair (#proofProgram thm_48_ord_omega, Snd (omegaInd ())),
            Lam ("equal", eq, App (App (noZero, EmptySet), inEmpty)))} end

    (* If omega were pairful, {1,1} would belong to omega and hence be transitive.
       Then 0 in 1 in {1,1} would give 0 = 1. Here 1 is the successor of 0. *)
    val thm_omega_not_class_preuniverse : TheoremRecord =
      let
        val zero = EmptySet
        val one = succ zero
        val pair = UPair one one
        val ind = omegaInd ()
        val zeroIn = Fst ind
        val oneIn = App (App (Snd ind, zero), zeroIn)
        val oneSet = ExIntro ("A", TClass, In one (Var "A")) Omega oneIn
        val pairful = asType (pairfulLaw Omega)
          (App (App (#proofProgram thm_class_preuniverse_pair_closed, Omega), Var "pre"))
        val pairIn = App (App (App (pairful, one), one), Pair (oneIn, oneIn))
        val membersTrans = Snd (App (Fst (App (#proofProgram def_31_ord, Omega)),
                                             #proofProgram thm_48_ord_omega))
        val pairTrans = asType (Forall "b" TClass (Impl (In b pair) (Subset b pair)))
                               (App (App (membersTrans, pair), pairIn))
        val oneInPair = App (App (App (#proofProgram thm_72_upair_left_in, one), one), oneSet)
        val oneSubset = App (App (pairTrans, one), oneInPair)
        val single = App (Const "Singleton", zero)
        val sub = App (App (#proofProgram thm_77_union_subset_right, zero), single)
        val selfIn = App (App (#proofProgram thm_71_singleton_self_in, zero), Const "pst_empty_set")
        val zeroInOne = App (App (memberSubset single one sub, zero), selfIn)
        val zeroInPair = App (App (memberSubset one pair oneSubset, zero), zeroInOne)
        val choices = Snd (App (Fst (App (App (App (#proofProgram def_61_upair, one), one), zero)), zeroInPair))
        val eqProof = App (App (App (choices, Eq zero one), Lam ("h", Eq zero one, Var "h")),
                           Lam ("h", Eq zero one, Var "h"))
        val oneEqZero = App (App (App (equalityProof "pst_eq_sym", zero), one), eqProof)
        val zeroInZero = Transport (TClass, Lam ("c", TClass, In zero (Var "c")),
                                    one, zero, oneEqZero, zeroInOne)
      in {id = 352, name = "thm_omega_not_class_preuniverse",
          statement = Impl (pre Omega) (Const "False"),
          proofProgram = Lam ("pre", pre Omega, App (App (noZero, zero), zeroInZero))} end
  end

  (* Complete table of the theorem records (count: docs/MKTD3_AXIOM_FOOTPRINT.txt) *)
  (* [WHY] #8231 (operator 2026-12-09): induction for the strict W data of MKTD2
     (DependentEval.strictWDefinitions), derived from the MKTD3 records by renaming the W
     constants and pst_funext (pst_funext_small, #8233); the proofs are the same terms over small arities. *)
  local
    (* #8233: the strict proofs use pst_funext_small; the arities are small, so it applies *)
    val smallFunext = DependentSyntax.mapTerm (fn Const "pst_funext" => SOME (Const "pst_funext_small") | _ => NONE)
    fun strictW (th : TheoremRecord) id name : TheoremRecord =
      { id = id, name = name, statement = DependentEval.strictWRename (#statement th),
        proofProgram = smallFunext (DependentEval.strictWRename (#proofProgram th)) }
  in
    val thm_330_natws_induction = strictW thm_303_natw_induction 330 "thm_natws_induction"
    val thm_331_listws_induction = strictW thm_307_listw_induction 331 "thm_listws_induction"
    val thm_332_treews_induction = strictW thm_312_treew_induction 332 "thm_treews_induction"
  end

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
    def_21_is_set,
    def_22_is_proper,
    def_23_empty_set,
    def_24_universal_class,
    def_25_subclass,
    thm_26_emptyset_is_subclass,
    axm_27_extensionality,
    axm_28_heredity,
    axm_29_exponent,
    axm_30_regularity,
    def_31_ord,
    axm_32_global_choice,
    thm_33_subset_refl,
    thm_34_subset_trans,
    def_35_dunaev_opair,
    def_36_relational_func,
    thm_37_zero_is_nat,
    thm_38_succ_preserves_nat,
    thm_39_zero_not_succ,
    thm_40_succ_injective,
    thm_41_add_zero_left,
    thm_42_mathematical_induction,
    thm_43_v_ind,
    def_44_omega,
    thm_45_omega_set,
    thm_46_omega_ind,
    thm_47_tr_omega,
    thm_48_ord_omega,
    thm_49_omega_in_on,
    thm_50_on_ind,
    def_51_is_card,
    thm_52_omega_card,
    thm_53_on_card,
    thm_54_v_not_card,
    axm_55_tarski_universes,
    def_56_binary_union,
    def_57_binary_inter,
    def_58_unary_union,
    def_59_unary_inter,
    def_60_singleton,
    def_61_upair,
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
    thm_image_of_singleton,
    thm_union_singleton,
    thm_104_family_value_vs_image,
    thm_indexed_union_closed_elim,
    thm_106_dunaev_rel_inverse_involutive,
    thm_107_inter_assoc,
    thm_108_union_distrib_inter,
    thm_109_dunaev_pair_fst_snd_eq,
    thm_110_cantor_no_surjection_power,
    thm_111_ord_succ_trans,
    thm_112_knaster_tarski_post_fixed,
    thm_113_dunaev_rel_comp_assoc_proj,
    thm_114_universe_power_pair_closure,
    thm_dunaev_pair_refl_conj,
    thm_eq_sym_with_ord,
    thm_union_in_inter_of_union_closed,
    thm_eq_sym_with_pair_member,
    thm_subclass_union_empty,
    thm_subclass_transfer_pair_member,
    thm_eq_sym_mutual_inverse_values,
    thm_closed_under_composite_value,
    thm_reflexive_pair_on_members,
    thm_221_limit_ordinal_successor_closure_proj,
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
    thm_239_burali_forti_ordinal_proper_class_step,
    thm_exists_exists_swap,
    thm_not_and_to_impl_not,
    thm_and_modus_ponens_exists,
    thm_forall_impl_apply,
    thm_binary_rule_apply,
    thm_and_modus_ponens,
    thm_and_impl_carry,
    thm_or_and_distrib_right,
    thm_and_or_distrib_left,
    thm_and_interchange,
    thm_or_both_cases_left,
    thm_forall_iff_split,
    thm_forall_iff_join,
    thm_and_map_left,
    thm_and_map_right,
    thm_xor_elim_left,
    thm_xor_elim_right,
    thm_modus_ponens_absurd,
    thm_and_map_both,
    thm_impl_then_and_rule,
    thm_forall_impl_and_intro,
    thm_forall_impl_trans_through_and,
    thm_impl_trans_and,
    thm_modus_tollens_absurd,
    thm_impl_and_to_two_ors,
    thm_impl_back_and_forth,
    thm_transitive_common_upper_bound,
    thm_transitive_common_lower_bound,
    thm_not_conclusion_to_not_and,
    thm_impl_chain_apply,
    thm_or_elim_common_goal,
    thm_impl_and_intro,
    thm_and_rule_then_rule,
    thm_member_forall_apply,
    thm_impl_trans_keep_premise,
    thm_apply_hypothesis,
    thm_impl_and_apply_swap,
    thm_modus_ponens_then_impl,
    thm_curry,
    thm_uncurry,
    thm_or_both_refuted,
    thm_disjunctive_syllogism_under_impl,
    thm_and3_drop_middle,
    thm_and3_drop_first,
    thm_impl_and3_intro,
    thm_impl_and_proj_right,
    thm_impl_trans_three,
    thm_and_right_impl,
    thm_impl_and_intro_then_rule,
    thm_modus_ponens_and,
    thm_315_pigraph_empty_domain,
    thm_316_pigraph_set_func,
    thm_317_pigraph_total,
    thm_318_pigraph_intro,
    thm_value_of_graph_pair,
    thm_319_pigraph_value,
    thm_320_pigraph_sub_pimodel,
    thm_321_pigraph_ext,
    thm_binary_union_set, thm_mark_set, thm_dunaev_pair_set,
    thm_322_dunaev_pr1_derived,
    thm_323_dunaev_pr2_derived,
    thm_300_unit_eta,
    thm_301_natw_zero_not_succ,
    thm_302_natw_succ_inj,
    thm_303_natw_induction,
    thm_304_listw_cons_not_nil,
    thm_305_listw_cons_inj_head,
    thm_306_listw_cons_inj_tail,
    thm_307_listw_induction,
    thm_308_treew_leaf_not_branch,
    thm_309_treew_leaf_inj,
    thm_310_treew_branch_inj_left,
    thm_311_treew_branch_inj_right,
    thm_312_treew_induction,
    thm_313_nat_to_natw_round_trip,
    thm_314_natw_to_nat_round_trip,
    thm_324_list_to_listw_round_trip,
    thm_325_listw_to_list_round_trip,
    thm_326_tree_to_treew_round_trip,
    thm_327_treew_to_tree_round_trip,
    thm_328_small_identity,
    thm_329_small_identity_by_large,
    thm_330_natws_induction,
    thm_331_listws_induction,
    thm_332_treews_induction,
    def_class_function, def_identity_class_function, def_indexed_union_closed,
    def_family_equality_over, def_family_membership_over, def_family_equality, def_family_membership,
    def_pointwise_product, def_relational_image,
    thm_class_preuniverse_pair_closed,
    thm_empty_limit_ordinal,
    thm_omega_nonempty_limit_ordinal,
    thm_omega_not_class_preuniverse,
    def_class_preuniverse,
    def_limit_ordinal,
    def_nonempty_limit_ordinal_class,
    def_class_universe,
    def_universe,
    def_set1,
    def_set2,
    def_tagged_element,
    def_mark,
    def_tagged_projection,
    def_first_projection,
    def_second_projection,
    def_class_map,
    def_at_most_one,
    def_injective,
    def_class_injection,
    def_card_less_eq
  ]

  (* #8213: a record number names one record (entry and outline enumeration must be unambiguous) *)
  val _ =
    let
      fun dup [] = NONE
        | dup ((th : TheoremRecord) :: r) =
            (case List.find (fn (o' : TheoremRecord) => #id o' = #id th) r of
               SOME o' => SOME (#id th, #name th, #name o')
             | NONE => dup r)
    in
      case dup allTheorems of
        NONE => ()
      | SOME (i, a, b) => raise Fail ("record number " ^ Int.toString i ^ " is used by " ^ a ^ " and " ^ b)
    end

  (* Verification Result Datatype *)
  datatype VerificationResult =
      Verified of { id: int, name: string, statement: Term, program: Term }
    | VerificationFailed of { id: int, name: string, error: string }

  (* ----------------------------------------------------------------------- *)
  (* Epistemic classification of theorem records.                            *)
  (*                                                                         *)
  (* Records whose whole proof is one postulate are NOT derived proofs. They *)
  (* are either conservative definitions of the language (e.g. Set, Ord,     *)
  (* EmptySet, union, power) or class-theory axioms (mktdAxiomTable).                *)
  (* Keeping them in the index as a single undifferentiated "verified"     *)
  (* count would overstate the kernel's actual derivations.                  *)
  (* ----------------------------------------------------------------------- *)
  datatype ProofKind = Derived | Definitional | Axiomatic

  val definitionalTheoremNames : string list = [
    "def_class_function", "def_identity_class_function", "def_indexed_union_closed",
    "def_family_equality_over", "def_family_membership_over", "def_family_equality", "def_family_membership",
    "def_pointwise_product", "def_relational_image",
    "def_class_preuniverse",
    "def_limit_ordinal",
    "def_nonempty_limit_ordinal_class",
    "def_class_universe",
    "def_universe",
    "def_set1",
    "def_set2",
    "def_tagged_element",
    "def_mark",
    "def_tagged_projection",
    "def_first_projection",
    "def_second_projection",
    "def_class_map",
    "def_at_most_one",
    "def_injective",
    "def_class_injection",
    "def_card_less_eq",
    "def_is_set",
    "def_is_proper",
    "def_empty_set",
    "def_universal_class",
    "def_subclass",
    "def_ord",
    "def_dunaev_opair",
    "def_relational_func",
    "def_omega",
    "def_is_card",
    "def_binary_union",
    "def_binary_inter",
    "def_unary_union",
    "def_unary_inter",
    "def_singleton",
    "def_upair"
  ]

  val definitionalWitnessNames : string list = [
    "def_dunaev_opair_witness"
  ]

  (* [WHY] #8114: the class-theory axioms postulated in MKTD3, written once. Each postulate has the
     name of the record that states it; the second column is the MKTD1 index entry with the
     same content; all belong to the core (MK with global choice and Tarski's axiom,
     docs/extensions.txt). The laws of logic (pst_false_elim, pst_dneg_elim, pst_peirce) and the
     facts about particular classes (pst_cardof_*, pst_on_*, pst_ind_*, ...) are not in this table;
     they are classified by the footprint report (docs/MKTD3_AXIOM_FOOTPRINT.txt). *)
  val mktdAxiomTable : (string * string * string) list = [
    ("axm_extensionality", "thm_extensionality", (nameMKTD1 ^ " proves it; " ^ nameMKTD3 ^ " postulates it")),
    ("axm_heredity", "axm_heredity", "axiom in both"),
    ("axm_exponent", "axm_exponent", "axiom in both"),
    ("axm_regularity", "axm_regularity", "axiom in both"),
    ("axm_omega_set", "axm_omega_is_set", "axiom in both"),
    ("axm_pair_set", "axm_pair_set", "axiom in both"),
    ("axm_union_set", "thm_union", (nameMKTD3 ^ " postulates it; " ^ nameMKTD1 ^ " proves it from TarskiAx")),
    ("axm_tarski_universes", "axm_tarski_universes", "axiom in both"),
    ("axm_global_choice", "axm_global_choice", (nameMKTD1 ^ " states it for the binder epsilon, " ^ nameMKTD3 ^ " for the constant choice"))
  ]

  val axiomaticWitnessNames : string list = List.map #1 mktdAxiomTable

  (* [WHY] #8114: every primitive axiom rule of the MKTD1 kernel (a row of Thm.rule_extension in
     newchecker/07_theorems.ML whose constructor ends in Ax_prf) with its MKTD3 counterpart: an
     class-theory axiom of mktdAxiomTable, a definition, or "none" and the reason. Both directions are
     checked by tests/test_mktd_axiom_table.py (gate step 5e). *)
  val mktd1AxiomRules : (string * string) list = [
    ("ComprAx", "definition: In_Kappa of DependentEval.definitionTable (members of {x | phi} are the sets satisfying phi)"),
    ("EpsIndAx", "axm_regularity"),
    ("PowSetAx", "axm_exponent"),
    ("HeredityAx", "axm_heredity"),
    ("OmegaSetAx", "axm_omega_set"),
    ("TarskiAx", "axm_tarski_universes"),
    ("EpsChoiceAx", "axm_global_choice"),
    ("EpsClassAx", "none: extension 'Class epsilon'"),
    ("LeftInSoundAx", "logic: the identity type Id and its transport"),
    ("RightInSoundAx", "logic: the identity type Id and its transport"),
    ("SizeLimAx", ("none: " ^ nameMKTD3 ^ " does not postulate limitation of size; no " ^ nameMKTD3 ^ " theorem needs it")),
    ("PairSetAx", "axm_pair_set"),
    ("CardLessOrderAx", ("none: extension 'Cardinal order axiom' (docs/extensions.txt 3.0; " ^ nameMKTD1 ^ " entry axm_card_less_order)")),
    ("SigmaAx", "none: extension 'Four let and substitution constructs'"),
    ("SigmaClassAx", "none: extension 'Four let and substitution constructs'"),
    ("ZetaAx", "none: extension 'Four let and substitution constructs'"),
    ("ZetaClassAx", "none: extension 'Four let and substitution constructs'")
  ]

  fun nameIn (names: string list) (name: string) : bool =
    List.exists (fn n => n = name) names

  fun startsWithPlan (c: string) : bool =
    String.size c >= 5 andalso String.substring (c, 0, 5) = "plan_"

  fun startsWithDef (c: string) : bool =
    String.size c >= 4 andalso String.substring (c, 0, 4) = "def_"

  (* [WHY] Operator 2026-12-05: a postulated constant is pst_<name> (context postulate) or
     axm_<name> (the postulate of an axiomatic record); until then ax_<name>. *)
  fun startsWithAx (c: string) : bool =
    String.isPrefix "pst_" c orelse String.isPrefix "axm_" c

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
      | Lam (_, d, b) => axiomsUsedInTerm b (axiomsUsedInTerm d acc)
      | App (f, a) => axiomsUsedInTerm a (axiomsUsedInTerm f acc)
      | Pair (a, b) => axiomsUsedInTerm b (axiomsUsedInTerm a acc)
      | Fst p => axiomsUsedInTerm p acc
      | Snd p => axiomsUsedInTerm p acc
      | Transport (a, p, x, y, e, px) =>
          List.foldl (fn (t, used) => axiomsUsedInTerm t used) acc [a, p, x, y, e, px]
      | TSum (a, b) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b]
      | InL (a, b, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x]
      | InR (a, b, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x]
      | SumRec (a, b, p, l, r, v) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, p, l, r, v]
      | TW (a, b) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b]
      | Sup (a, b, x, s) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, x, s]
      | WRec (a, b, p, e, t) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, b, p, e, t]
      | TTree a => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a]
      | Leaf (a, x) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, x]
      | Branch (a, l, r) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, l, r]
      | TreeRec (a, p, l, b, t) => List.foldl (fn (u, used) => axiomsUsedInTerm u used) acc [a, p, l, b, t]
      | TList a => axiomsUsedInTerm a acc
      | Nil a => axiomsUsedInTerm a acc
      | Cons (a, h, t) => List.foldl (fn (x, used) => axiomsUsedInTerm x used) acc [a, h, t]
      | ListRec (a, p, b, s, t) => List.foldl (fn (x, used) => axiomsUsedInTerm x used) acc [a, p, b, s, t]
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

  (* A record whose whole proof is one postulate (ax_..., def_...) must be classified explicitly;
     otherwise it would count as Derived. Adding one without classifying it is a build-time error. *)
  fun unclassifiedWitnesses () : (string * string) list =
    let
      val allWitnesses = definitionalWitnessNames @ axiomaticWitnessNames
      fun collect (th: TheoremRecord, acc: (string * string) list) =
        case #proofProgram th of
          Const c =>
            if (startsWithPlan c orelse startsWithDef c orelse startsWithAx c)
               andalso not (nameIn allWitnesses c)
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
        raise Fail ("Unclassified postulate proof witnesses: " ^
                    String.concatWith ", "
                      (List.map (fn (n, c) => n ^ " (" ^ c ^ ")") missing))

  (* [WHY] #8114 step 3: placeholder names hid which class-theory axiom a postulate is. *)
  val _ =
    case List.filter (fn (n, _) => startsWithPlan n) globalTheoremContext of
      [] => ()
    | bad => raise Fail ("plan_ postulates are not allowed; name the axiom (mktdAxiomTable): " ^
                         String.concatWith ", " (List.map #1 bad))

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

  (* Verify every MKTD3-theory theorem record against its declared type *)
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
  (* [WHY] #8114: each postulate here has a closed proof from the remaining context, so it adds
     no strength; the proofs use the definitions of DependentEval.definitionTable. *)
  local
    val emptyNoElements =
      Lam ("z", TClass, Lam ("h", In (Var "z") EmptySet,
        Let ("h2", And (IsSet (Var "z")) (Const "False"), Var "h", Snd (Var "h2"))))
    fun absurd z h p = App (App (Const "pst_false_elim", p), App (App (emptyNoElements, z), h))
    fun fromEmpty p = Lam ("B", TClass, Lam ("h", In (Var "B") EmptySet, absurd (Var "B") (Var "h") (p (Var "B"))))
    val emptySubOmega = Lam ("z", TClass, Lam ("h", In (Var "z") EmptySet, absurd (Var "z") (Var "h") (In (Var "z") Omega)))
    val indBody = And (In EmptySet (Var "X"))
                      (Forall "y" TClass (Impl (In (Var "y") (Var "X")) (In (App (Const "SuccOrd", Var "y")) (Var "X"))))
    val emptySetProof = App (App (App (Const "axm_heredity", EmptySet), Omega), Pair (emptySubOmega, Const "axm_omega_set"))
    val transEmpty = fromEmpty (fn b => Subset b EmptySet)

    (* [WHY] #8114: the checker unfolds a definition when it checks a term against a type, but an
       eliminator (Fst, Snd, application) needs the unfolded shape syntactically; asT states it. *)
    fun asT ty t = Let ("asT", ty, t, Var "asT")
    fun so y = App (Const "SuccOrd", y)
    fun subTy x y = Pi ("z", TClass, Impl (In (Var "z") x) (In (Var "z") y))
    fun transTy x = Pi ("B", TClass, Impl (In (Var "B") x) (Subset (Var "B") x))
    fun orInl a b t =
      case Or a b of
        Pi (c, _, _) => Lam (c, TProp, Lam ("l%", Impl a (Var c), Lam ("r%", Impl b (Var c), App (Var "l%", t))))
      | _ => raise Fail "orInl"
    fun eqSym x y h = App (App (App (equalityProof "pst_eq_sym", x), y), h)
    (* pst_eq_subst P x y (h : x = y) (px : P x) : P y *)
    fun transport p x y h px = App (App (App (App (App (equalityProof "pst_eq_subst", p), x), y), h), px)
    fun mkSucc y = so y
    (* cases on hB : B in a u {a}: inA (B in a) or isA (B = a) *)
    fun succCases (b, a, hB, goal) inA isA =
      App (App (App (asT (Or (In b a) (In b (App (Const "Singleton", a)))) hB, goal), inA),
        Lam ("hsg%", In b (App (Const "Singleton", a)),
          App (isA, Snd (asT (And (IsSet a) (Eq b a)) (Var "hsg%")))))
    (* a subset of a u {a} *)
    fun subSucc a =
      Lam ("z", TClass, Lam ("hz%", In (Var "z") a,
        asT (In (Var "z") (mkSucc a))
          (asT (Or (In (Var "z") a) (In (Var "z") (App (Const "Singleton", a)))) (orInl (In (Var "z") a) (In (Var "z") (App (Const "Singleton", a))) (Var "hz%")))))
    fun compose x y w s1 s2 =
      Lam ("z", TClass, Lam ("hz%", In (Var "z") x,
        App (App (asT (subTy y w) s2, Var "z"), App (App (asT (subTy x y) s1, Var "z"), Var "hz%"))))
    (* Trans a  ==>  Trans (a u {a}) *)
    fun transSucc a ta =
      Lam ("B", TClass, Lam ("hB%", In (Var "B") (mkSucc a),
        succCases (Var "B", a, Var "hB%", Subset (Var "B") (mkSucc a))
          (Lam ("hBa%", In (Var "B") a,
             compose (Var "B") a (mkSucc a) (App (App (asT (transTy a) ta, Var "B"), Var "hBa%")) (subSucc a)))
          (Lam ("e%", Eq (Var "B") a,
             transport (Lam ("w", TClass, Subset (Var "w") (mkSucc a))) a (Var "B")
                       (eqSym (Var "B") a (Var "e%")) (subSucc a)))))
    val ordSuccOrd =
      Lam ("a", TClass, Lam ("h%", And (IsSet (Var "a")) (Ord (Var "a")),
        Let ("ho%", And (Trans (Var "a")) (Forall "B" TClass (Impl (In (Var "B") (Var "a")) (Trans (Var "B")))), Snd (Var "h%"),
          asT (Ord (mkSucc (Var "a")))
            (Pair (transSucc (Var "a") (Fst (Var "ho%")),
                   Lam ("C", TClass, Lam ("hC%", In (Var "C") (mkSucc (Var "a")),
                     succCases (Var "C", Var "a", Var "hC%", Trans (Var "C"))
                       (Lam ("hCa%", In (Var "C") (Var "a"), App (App (Snd (Var "ho%"), Var "C"), Var "hCa%")))
                       (Lam ("e%", Eq (Var "C") (Var "a"),
                          transport (Lam ("w", TClass, Trans (Var "w"))) (Var "a") (Var "C")
                                    (eqSym (Var "C") (Var "a") (Var "e%")) (Fst (Var "ho%")))))))))))
    (* Set(a) ==> Set(a u {a}): {a} is a subclass of the set {a, a}; a u {a} is a subclass of the
       set U{a, {a}} (pairing, union, heredity; MKTD1 PairSetAx, thm_union). *)
    val ordSuccSet =
      let
        val a = Var "a"
        val sg = App (Const "Singleton", a)
        val pr = UPair a sg
        fun her x y sub sety = App (App (App (Const "axm_heredity", x), y), Pair (sub, sety))
        fun pairSet x y hx hy = App (App (App (Const "axm_pair_set", x), y), Pair (hx, hy))
        fun inUPair z x y = And (IsSet z) (Or (Eq z x) (Eq z y))
        fun orInr a' b' t =
          case Or a' b' of
            Pi (c, _, _) => Lam (c, TProp, Lam ("l%", Impl a' (Var c), Lam ("r%", Impl b' (Var c), App (Var "r%", t))))
          | _ => raise Fail "orInr"
        val sgSubPair =
          Lam ("z", TClass, Lam ("hz%", In (Var "z") sg,
            Let ("hz2%", And (IsSet a) (Eq (Var "z") a), Var "hz%",
              asT (In (Var "z") (UPair a a)) (asT (inUPair (Var "z") a a)
                (Pair (transport (Lam ("w", TClass, IsSet (Var "w"))) a (Var "z")
                                 (eqSym (Var "z") a (Snd (Var "hz2%"))) (Var "hs%"),
                       orInl (Eq (Var "z") a) (Eq (Var "z") a) (Snd (Var "hz2%"))))))))
        val sgSet = her sg (UPair a a) sgSubPair (pairSet a a (Var "hs%") (Var "hs%"))
        val unionTy = fn z => Exists "y" TClass (And (In (Var "y") pr) (In z (Var "y")))
        val aInPr = asT (In a pr) (asT (inUPair a a sg) (Pair (Var "hs%", orInl (Eq a a) (Eq a sg) (Refl a))))
        val sgInPr = asT (In sg pr) (asT (inUPair sg a sg) (Pair (sgSet, orInr (Eq sg a) (Eq sg sg) (Refl sg))))
        val succSubUnion =
          Lam ("z", TClass, Lam ("hz%", In (Var "z") (mkSucc a),
            asT (In (Var "z") (App (Const "Union", pr))) (
              succCases (Var "z", a, Var "hz%", unionTy (Var "z"))
                (Lam ("hza%", In (Var "z") a,
                   ExIntro ("y", TClass, And (In (Var "y") pr) (In (Var "z") (Var "y"))) a (Pair (aInPr, Var "hza%"))))
                (Lam ("e%", Eq (Var "z") a,
                   ExIntro ("y", TClass, And (In (Var "y") pr) (In (Var "z") (Var "y"))) sg
                     (Pair (sgInPr, asT (In (Var "z") sg) (asT (And (IsSet a) (Eq (Var "z") a)) (Pair (Var "hs%", Var "e%"))))))))))
        val unionSet = App (App (Const "axm_union_set", pr), pairSet a sg (Var "hs%") sgSet)
      in
        Lam ("a", TClass, Lam ("hs%", IsSet a, her (mkSucc a) (App (Const "Union", pr)) succSubUnion unionSet))
      end
    (* |K| is never V: |K| is a subclass of On, but {{0}} is a set that is not an ordinal
       ({0} in {{0}} would give 0 in {{0}}, so 0 = {0}, so 0 in 0). *)
    val cardOfNeverV =
      let
        val e0 = EmptySet
        val s1 = UPair e0 e0
        val w = UPair s1 s1
        fun inUPair z x y = And (IsSet z) (Or (Eq z x) (Eq z y))
        fun pairSet x y hx hy = App (App (App (Const "axm_pair_set", x), y), Pair (hx, hy))
        val setS1 = pairSet e0 e0 emptySetProof emptySetProof
        val setW = pairSet s1 s1 setS1 setS1
        val wInV = asT (In w UnivV) (asT (And (IsSet w) (Const "True")) (Pair (setW, TrueIntro)))
        val s1InW = asT (inUPair s1 s1 s1) (Pair (setS1, orInl (Eq s1 s1) (Eq s1 s1) (Refl s1)))
        val e0InS1 = asT (In e0 s1) (asT (inUPair e0 e0 e0) (Pair (emptySetProof, orInl (Eq e0 e0) (Eq e0 e0) (Refl e0))))
        val card = App (Const "CardOf", Var "K")
        val interPart = App (Const "Inter", App (Const "Kappa", Lam ("a", TClass,
                          And (In (Var "a") (Const "On")) (App (App (Const "CardLessEq", Var "K"), Var "a")))))
        fun absurdFrom e = (* e : 0 = {0} *)
          App (App (emptyNoElements, e0),
            transport (Lam ("X", TClass, In e0 (Var "X"))) s1 e0 (eqSym e0 s1 e) e0InS1)
      in
        Lam ("K", TClass, Lam ("h%", Eq card UnivV,
          Let ("wc%", And (In w (Const "On")) (In w interPart),
            transport (Lam ("X", TClass, In w (Var "X"))) UnivV card (eqSym card UnivV (Var "h%")) wInV,
            Let ("ow%", And (Trans w) (Forall "B" TClass (Impl (In (Var "B") w) (Trans (Var "B")))),
              Snd (asT (And (IsSet w) (Ord w)) (Fst (Var "wc%"))),
              Let ("e0w%", inUPair e0 s1 s1,
                App (App (asT (subTy s1 w) (App (App (asT (transTy w) (Fst (Var "ow%")), s1), s1InW)), e0), e0InS1),
                App (App (App (asT (Or (Eq e0 s1) (Eq e0 s1)) (Snd (Var "e0w%")), Const "False"),
                          Lam ("e1%", Eq e0 s1, absurdFrom (Var "e1%"))),
                     Lam ("e2%", Eq e0 s1, absurdFrom (Var "e2%"))))))))
      end
    fun kappa x body = App (Const "Kappa", Lam (x, TClass, body))
    fun indTy q = And (In EmptySet q) (Forall "y" TClass (Impl (In (Var "y") q) (In (mkSucc (Var "y")) q)))
    fun omegaTy b = Pi ("Q", TClass, Impl (Ind (Var "Q")) (In b (Var "Q")))
    (* every element of omega is transitive: induction over {x | Trans x} *)
    val omegaElementsTrans =
      let
        val q = kappa "x" (Trans (Var "x"))
        val step =
          Lam ("y", TClass, Lam ("hy%", In (Var "y") q,
            Let ("hy2%", And (IsSet (Var "y")) (Trans (Var "y")), Var "hy%",
              asT (In (mkSucc (Var "y")) q)
                (asT (And (IsSet (mkSucc (Var "y"))) (Trans (mkSucc (Var "y"))))
                  (Pair (App (App (ordSuccSet, Var "y"), Fst (Var "hy2%")),
                         transSucc (Var "y") (Snd (Var "hy2%"))))))))
        val indQ = asT (Ind q) (asT (indTy q) (Pair (asT (In EmptySet q) (asT (And (IsSet EmptySet) (Trans EmptySet)) (Pair (emptySetProof, transEmpty))), step)))
      in
        Lam ("B", TClass, Lam ("hB%", In (Var "B") Omega,
          Snd (asT (And (IsSet (Var "B")) (Trans (Var "B")))
                 (App (App (asT (omegaTy (Var "B")) (Var "hB%"), q), indQ)))))
      end
    (* Ind omega ==> ... ==> Trans omega: induction over {x | x in omega and x subset omega} *)
    val omegaTransFromInd =
      let
        val q = kappa "x" (And (In (Var "x") Omega) (Subset (Var "x") Omega))
        fun qTy x = And (IsSet x) (And (In x Omega) (Subset x Omega))
        val io = asT (indTy Omega) (Var "hi%")
        val emptyIn = asT (In EmptySet q) (asT (qTy EmptySet)
                        (Pair (emptySetProof, Pair (Fst io, emptySubOmega))))
        val step =
          Lam ("y", TClass, Lam ("hy%", In (Var "y") q,
            Let ("hy2%", qTy (Var "y"), Var "hy%",
              let
                val yInO = Fst (Snd (Var "hy2%"))
                val ySubO = Snd (Snd (Var "hy2%"))
                val succSub =
                  Lam ("z", TClass, Lam ("hz%", In (Var "z") (mkSucc (Var "y")),
                    succCases (Var "z", Var "y", Var "hz%", In (Var "z") Omega)
                      (Lam ("hzy%", In (Var "z") (Var "y"), App (App (asT (subTy (Var "y") Omega) ySubO, Var "z"), Var "hzy%")))
                      (Lam ("e%", Eq (Var "z") (Var "y"),
                         transport (Lam ("w", TClass, In (Var "w") Omega)) (Var "y") (Var "z")
                                   (eqSym (Var "z") (Var "y") (Var "e%")) yInO))))
              in
                asT (In (mkSucc (Var "y")) q) (asT (qTy (mkSucc (Var "y")))
                  (Pair (App (App (ordSuccSet, Var "y"), Fst (Var "hy2%")),
                         Pair (App (App (Snd io, Var "y"), yInO), succSub))))
              end)))
        val indQ = asT (Ind q) (asT (indTy q) (Pair (emptyIn, step)))
      in
        Lam ("hi%", Ind Omega, Lam ("_", Forall "B" TClass (Impl (In (Var "B") Omega) (Trans (Var "B"))),
          asT (Trans Omega) (Lam ("B", TClass, Lam ("hB%", In (Var "B") Omega,
            Snd (Snd (asT (qTy (Var "B")) (App (App (asT (omegaTy (Var "B")) (Var "hB%"), q), indQ)))))))))
      end
    (* [WHY] #8114: thm_dunaev_pr1_derived and thm_dunaev_pr2_derived derive pst_dunaev_pr1/pr2 but cite the eliminable postulates
       pst_empty_set / pst_empty_no_elements; a justification is checked without the eliminable
       postulates, so those constants are replaced by their (closed) justification terms. *)
    fun inlineConsts (binds : (string * Term) list) (t : Term) : Term =
      let
        val f = inlineConsts binds
      in
        case t of
          Const c => (case List.find (fn (n, _) => n = c) binds of SOME (_, r) => r | NONE => t)
        | Succ n => Succ (f n)
        | Pi (x, a, b) => Pi (x, f a, f b)
        | Sigma (x, a, b) => Sigma (x, f a, f b)
        | Id (a, u, w) => Id (f a, f u, f w)
        | Lam (x, a, b) => Lam (x, f a, f b)
        | App (e1, e2) => App (f e1, f e2)
        | Pair (e1, e2) => Pair (f e1, f e2)
        | Fst e => Fst (f e)
        | Snd e => Snd (f e)
        | Transport (a, q, x, y, e, px) => Transport (f a, f q, f x, f y, f e, f px)
        | Refl e => Refl (f e)
        | Let (x, ty, e1, e2) => Let (x, f ty, f e1, f e2)
        | _ => t
      end
    val inlineEmpty = inlineConsts [("pst_empty_set", emptySetProof),
                                    ("pst_empty_no_elements", emptyNoElements)]
  in
    val successorTransitivityProof = Lam ("a", TClass, Lam ("h", Trans (Var "a"),
      transSucc (Var "a") (Var "h")))

    (* [WHY] ex falso is eliminable and its justification uses no postulate, so the other
       justifications may cite it: it is replaced by its proof before they are checked *)
    (* [WHY] #8226: NatRec eliminates into Type, so IsZero and Pred are definable on the primitive
       Nat and the two Peano laws hold by computation (as for NatW). *)
    fun isZeroNat t = NatRec (Lam ("w_m", TNat, TProp), Const "True", Lam ("w_n", TNat, Lam ("w_ih", TProp, Const "False")), t)
    fun predNat t = NatRec (Lam ("w_m", TNat, TNat), NatLit 0, Lam ("w_n", TNat, Lam ("w_ih", TNat, Var "w_n")), t)
    val peanoZeroNotSucc =
      Lam ("n", TNat, Lam ("h", Id (TNat, Succ (Var "n"), NatLit 0),
        App (Transport (TNat, Lam ("w_q", TNat, Pi ("_", isZeroNat (Var "w_q"), isZeroNat (Succ (Var "n")))),
                        Succ (Var "n"), NatLit 0, Var "h", Lam ("w_z", isZeroNat (Succ (Var "n")), Var "w_z")),
             Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h")))))
    val peanoSuccInj =
      Lam ("n", TNat, Lam ("m", TNat, Lam ("h", Id (TNat, Succ (Var "n"), Succ (Var "m")),
        Transport (TNat, Lam ("w_q", TNat, Id (TNat, Var "n", predNat (Var "w_q"))),
                   Succ (Var "n"), Succ (Var "m"), Var "h", Refl (Var "n")))))
    val inlineFalseElim =
      inlineConsts [("pst_false_elim", Lam ("P", TProp, Lam ("h", Pi ("Q", TProp, Var "Q"), App (Var "h", Var "P"))))]
    val eliminablePostulates : (string * Term) list = [
      (* h is annotated with the definiens of False: application does not unfold definitions,
         conversion against the declared type does *)
      ("pst_false_elim", Lam ("P", TProp, Lam ("h", Pi ("Q", TProp, Var "Q"), App (Var "h", Var "P")))),
      ("pst_peano_zero_not_succ", peanoZeroNotSucc),
      ("pst_peano_succ_inj", peanoSuccInj),
      ("pst_empty_no_elements", emptyNoElements),
      ("pst_empty_set", emptySetProof),
      ("pst_empty_ord", Pair (transEmpty, fromEmpty Trans)),
      ("pst_on_intro", Lam ("x", TClass, Lam ("h", And (IsSet (Var "x")) (Ord (Var "x")), Var "h"))),
      ("pst_on_elim", Lam ("x", TClass, Lam ("h", In (Var "x") (Const "On"), Var "h"))),
      ("pst_ind_intro", Lam ("X", TClass, Lam ("h", indBody, Var "h"))),
      ("pst_ind_elim", Lam ("Q", TClass, Lam ("h", Ind (Var "Q"), Var "h"))),
      ("pst_ord_succ_set", ordSuccSet),
      ("pst_ord_succ_ord", ordSuccOrd),
      ("pst_cardof_never_v", cardOfNeverV),
      ("pst_omega_elements_trans", omegaElementsTrans),
      ("pst_omega_trans_from_ind", omegaTransFromInd),
      ("pst_dunaev_pr1", inlineEmpty (#proofProgram thm_322_dunaev_pr1_derived)),
      ("pst_dunaev_pr2", inlineEmpty (#proofProgram thm_323_dunaev_pr2_derived))
    ]
  end

  (* [WHY] #8114: every other postulate of MKTD3, classified once. Kinds:
       "logic"   - a law of classical logic (MKTD1: the propositional axioms A0-A13);
       "type theory" - a principle of the type theory that holds in its set model (#8226);
       "theorem" - a theorem of MKTD1, assumed in MKTD3 until it is derived there; the note names
                   the MKTD1 entry that proves it, or says why the MKTD3 form differs.
     Together with mktdAxiomTable and eliminablePostulates this covers every pst_ and axm_ postulate of
     globalTheoremContext; the load-time check below refuses an unclassified one. *)
  val mktd3PostulateTable : (string * string * string) list = [
    ("pst_dneg_elim", "logic", ("double negation elimination (" ^ nameMKTD1 ^ " axm_prop_excluded_middle)")),
    ("pst_peirce", "logic", "Peirce's law"),
    ("pst_funext", "type theory", "function extensionality (" ^ DependentSyntax.largeTypeWord ^ "_0); holds in the set model, where a function is its graph"),
    ("pst_funext_small", "type theory", "function extensionality for a domain in " ^ DependentSyntax.smallTypeWord ^ "_0, the strict form of pst_funext used by " ^ nameMKTD2 ^ "; holds in the model of " ^ nameMKTD2 ^ ", where such a function is a family with a set domain"),
    ("pst_proof_irrelevance", "type theory", "any two proofs of a proposition are equal; holds in the set model, where Prop = {false, true}"),
    ("pst_cardof_omega", "theorem", ("|omega| = omega under " ^ nameMKTD1 ^ " def_cardinality; the " ^ nameMKTD1 ^ " core proves this equality (lem_omega_card_eq); in " ^ nameMKTD3 ^ " CardOf (def_cardinality) and the order CardLessEq (def_card_less_eq) are defined; the derivation is open")),
    ("pst_cardof_on", "theorem", ("|On| = On under " ^ nameMKTD1 ^ " def_cardinality (no ordinal dominates On); in " ^ nameMKTD3 ^ " the equality is open; thm_on_card proves Card(On) separately using V as its witness")),
    ("pst_hf_class_preuniverse", "theorem", ("HF = VStageGraph(omega) is a class-preuniverse; needs VStageLaws(VStageGraph), i.e. VStageGraph a total stage function at omega, which is not yet a theorem -- thm_v_stage_graph_sub_witness only gives VStageGraph c= every qualifying V")),
    ("pst_hf_not_class_universe", "theorem", ("HF = VStageGraph(omega) is not a class-universe, since omega not in HF; needs VStageGraph total at omega so HF = V_omega rather than degenerating to eSets"))
  ]

  fun postulateClass (c : string) : string option =
    if nameIn axiomaticWitnessNames c then SOME "class-theory axiom"
    else if List.exists (fn (n, _) => n = c) eliminablePostulates then SOME "eliminable"
    else case List.find (fn (n, _, _) => n = c) mktd3PostulateTable of
           SOME (_, k, _) => SOME k
         | NONE => NONE

  val _ =
    case List.filter (fn (n, _) => startsWithAx n andalso postulateClass n = NONE) globalTheoremContext of
      [] => ()
    | bad => raise Fail (("Unclassified " ^ nameMKTD3 ^ " postulates (add them to mktdAxiomTable or mktd3PostulateTable): ") ^
                         String.concatWith ", " (List.map #1 bad))

  (* Equality lemmas are checked without declarations for their old axiom names. *)
  val _ = List.app (fn (name, body) =>
    case List.find (fn (n, _) => n = name) derivedEqualityTypes of
      SOME (_, ty) => check globalTheoremContext body ty
    | NONE => raise Fail ("Missing equality lemma type: " ^ name)) derivedEqualityProofs

  (* ------------------------------------------------------------------------ *)
  (* Selected checking (tools/check_selected.sh; hook in dependent_syntax.ML). *)
  (* [WHY] Operator 2026-12-05: checking a list of records loads and checks    *)
  (* only what the list uses: the selected records, the definitions whose     *)
  (* heads occur in them (closed under definition bodies) and the eliminable   *)
  (* postulates they mention. Conversion still sees the whole definitionTable, *)
  (* so a selected proof is checked exactly as in the full load. With the hook *)
  (* NONE (every other loader) everything below is checked as before.          *)
  (* ------------------------------------------------------------------------ *)
  val selectionActive : bool = Option.isSome (!mktd3CheckSelection)
  fun selectedName (n : string) : bool =
    case !mktd3CheckSelection of NONE => true | SOME w => w n
  val selectedRecords : TheoremRecord list =
    List.filter (fn (r : TheoremRecord) => selectedName (#name r)) allTheorems
  val usedConstants : string list =
    let
      fun addU (x, acc) = if List.exists (fn y => y = x) acc then acc else x :: acc
      val direct =
        List.foldl (fn (r : TheoremRecord, acc) =>
            List.foldl addU acc (DependentEval.constsOf (#statement r) @
                                 DependentEval.constsOf (#proofProgram r)))
          [] selectedRecords
      fun bodyConsts c =
        List.concat (List.map (fn d => if DependentEval.definitionHead d = c
                                       then DependentEval.constsOf (DependentEval.definitionBody d)
                                       else []) DependentEval.definitionTable)
      fun close seen [] = seen
        | close seen (c :: rest) =
            if List.exists (fn y => y = c) seen then close seen rest
            else close (c :: seen) (bodyConsts c @ rest)
    in
      close [] direct
    end
  fun usesConst (c : string) : bool =
    not selectionActive orelse List.exists (fn y => y = c) usedConstants
  val checkedDefinitions =
    List.filter (fn d => usesConst (DependentEval.definitionHead d) orelse
                         (selectionActive andalso selectedName (DependentEval.definitionName d)))
      DependentEval.definitionTable
  val checkedEliminable : (string * Term) list =
    List.filter (fn (n, _) => usesConst n) eliminablePostulates
  val _ =
    if selectionActive then
      print (("[check-selection] " ^ nameMKTD3 ^ ": ") ^ Int.toString (List.length selectedRecords) ^
             " records, " ^ Int.toString (List.length checkedDefinitions) ^ " definitions, " ^
             Int.toString (List.length checkedEliminable) ^ " eliminable postulates\n")
    else ()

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
           check contextWithoutEliminable (inlineFalseElim prf) ty
           handle TypeError msg =>
             raise Fail ("eliminablePostulates: justification of " ^ name ^ " failed: " ^ msg)
         end)
      checkedEliminable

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

  (* Mandatory load-time check of the registered definitions (#8096 step 2): with every
     parameter (and the member) a class, or of its listed type (DefMemberTyped, DefType), each
     body must be a proposition. *)
  val _ =
    List.app (fn d =>
      let
        fun classes ps = List.map (fn p => (p, TClass)) ps
        fun params n = List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
        val (body, pctx) =
          case d of
            DependentEval.DefPred (_, n, b) => (b, classes (params n))
          | DependentEval.DefMember (_, n, b) => (b, classes ("%0" :: params n))
          | DependentEval.DefPairMember (_, n, b) => (b, classes (["%x", "%y"] @ params n))
          | DependentEval.DefMemberTyped (_, tys, b) =>
              (b, ("%0", TClass) :: ListPair.zip (params (List.length tys), tys))
          | DependentEval.DefClass (_, b) => (b, [])
          | DependentEval.DefOperator (_, n, b) => (b, classes (params n))
          | DependentEval.DefType (_, tys, b) => (b, ListPair.zip (params (List.length tys), tys))
          | DependentEval.DefTerm (_, _, b) => (b, [])
        val ctx = pctx @ globalTheoremContext
      in
        (case d of
           DependentEval.DefClass (_, b) =>
             (check ctx b TClass handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | DependentEval.DefTerm (_, ty, b) =>
             (check ctx b ty handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | DependentEval.DefOperator (_, _, b) =>
             (check ctx b TClass handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m))
         | _ =>
             case (sortOf ctx body handle TypeError m => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": " ^ m)) of
               TProp => ()
             | _ => raise Fail ("definition " ^ DependentEval.definitionName d ^ " is not a proposition"))
      end) checkedDefinitions

  (* [WHY] M1 (operator 2026-12-03, ticket #8133): the definitions are declared constants with
     checked bodies.  Besides the typing above: each definition has its own name; a body uses no
     free variable except its template parameters; and no definition depends on itself, directly
     or through other definitions (the heads are partly ordered), so unfolding terminates and
     every definition is an abbreviation. *)
  val _ =
    let
      val defs = DependentEval.definitionTable
      val names = List.map DependentEval.definitionName defs
      fun dup [] = NONE
        | dup (n :: r) = if List.exists (fn m => m = n) r then SOME n else dup r
      val _ = case dup names of SOME n => raise Fail ("definition " ^ n ^ " is declared twice") | NONE => ()
      val _ =
        List.app (fn d =>
          case List.filter (fn x => not (List.exists (fn p => p = x) (DependentEval.definitionParams d)))
                 (DependentEval.freeVars (DependentEval.definitionBody d)) of
            [] => ()
          | x :: _ => raise Fail ("definition " ^ DependentEval.definitionName d ^ ": free variable " ^ x)) defs
      val heads = List.map DependentEval.definitionHead defs
      fun uses h =
        List.concat (List.map (fn d => if DependentEval.definitionHead d = h
                                       then DependentEval.constsOf (DependentEval.definitionBody d) else []) defs)
      fun visit path h =
        if List.exists (fn p => p = h) path then
          raise Fail ("definitions are circular: " ^ String.concatWith " -> " (List.rev (h :: path)))
        else
          List.app (fn c => if List.exists (fn k => k = c) heads then visit (h :: path) c else ()) (uses h)
    in
      List.app (visit []) heads
    end

  (* #8193: every membership definition is false for a proper-class member (see
     DependentEval.properClassFalse and the MKTD3 model article). *)
  val _ =
    List.app (fn d => case DependentEval.membershipGuardViolation d of
                        NONE => () | SOME reason => raise Fail reason)
      DependentEval.definitionTable

  (* Mandatory load-time verification of all MKTD3-system theorems; in selected checking one
     PASS/FAIL line per selected record and no exception, so every selected record is reported. *)
  val _ =
    if selectionActive then
      (List.app (fn r =>
         case verifyTheorem r of
           Verified _ => print ("[check-selection] PASS record " ^ #name r ^ "\n")
         | VerificationFailed e => print ("[check-selection] FAIL record " ^ #name r ^ ": " ^ #error e ^ "\n"))
         selectedRecords;
       List.app (fn d => if selectedName (DependentEval.definitionName d)
                         then print ("[check-selection] PASS definition " ^ DependentEval.definitionName d ^ "\n")
                         else ())
         checkedDefinitions)
    else
    case List.filter (fn (VerificationFailed _) => true | _ => false) (verifyAll ()) of
      [] => ()
    | failures =>
        raise Fail ("VerifiedTheorems load-time check failed: " ^
                    String.concatWith "; "
                      (List.map (fn VerificationFailed r => #name r ^ ": " ^ #error r | _ => "") failures))

end;
