(**
  set_theory_prover/program/demo_types.ML
  Axioms, Definitions, and Theorems from the Obelisk Demonstration as Types.

  Source: Demonstration of the "Obelisk" proof assistant
          Variant: higher-order logic
          Author: Georgy Dunaev
          Date: Tue Sep 29 10:46:56 2026
          program/types/demo.ML & program/types/foundations.ML

  In the Obelisk Dependent Functional Language, all formal statements from the
  demonstration are encoded as TYPES OF OBJECTS. A proof or axiom is an object
  whose type is the mathematical statement.
**)

(* [WHY] Requires dependent_syntax.ML, dependent_eval.ML and dependent_typechecker.ML to be
   loaded first (all loaders do).  Loading them again here created a second, incompatible
   DependentSyntax.Term, so demo statements could not be checked in the library context. *)

structure DemoTypes =
struct

  open DependentSyntax
  open DependentEval
  open DependentTypeChecker

  (* Helper constructors *)
  fun Impl a b = Pi ("_", a, b)
  fun And a b = Sigma ("_", a, b)
  fun Forall x sort body = Pi (x, sort, body)
  fun Exists x sort body = Sigma (x, sort, body)
  (* [WHY] Exists is the strong sum; over a large carrier (TClass : Universe 1) it is not a
     Prop, so e.g. "Set X <-> exists Y, X in Y" was not a proposition.  ExistsP is the weak,
     Prop-valued existential (impredicative encoding, capture-free motive). *)
  fun ExistsP x sort body =
    let val c = DependentEval.fresh "C" (x :: DependentEval.freeVars body @ DependentEval.freeVars sort)
    in Pi (c, TProp, Pi ("_", Pi (x, sort, Pi ("_", body, Var c)), Var c)) end

  fun App2 f x y = App (App (f, x), y)
  fun In x y = App2 (Const "In") x y
  fun Eq x y = Id (TClass, x, y)
  fun Subset x y = App2 (Const "Subset") x y
  fun IsSet x = App (Const "Set", x)
  fun IsProper x = App (Const "Proper", x)
  fun Power x = App (Const "Power", x)
  fun Ord x = App (Const "Ord", x)
  fun Trans x = App (Const "Trans", x)
  fun Iff a b = And (Impl a b) (Impl b a)
  val EmptySet = Const "EmptySet"
  val UnivV = Const "V"

  (* ========================================================================= *)
  (* 1. PROPOSITIONAL LOGIC AXIOMS AS TYPES (A01 - A12)                        *)
  (* ========================================================================= *)

  (* A01: A -> (B -> A) *)
  fun type_A01 (A: Term) (B: Term) : Term =
    Impl A (Impl B A)

  (* A02: (A -> B -> C) -> (A -> B) -> (A -> C) *)
  fun type_A02 (A: Term) (B: Term) (C: Term) : Term =
    Impl (Impl A (Impl B C)) (Impl (Impl A B) (Impl A C))

  (* A03: (A /\ B) -> A *)
  fun type_A03 (A: Term) (B: Term) : Term =
    Impl (And A B) A

  (* A04: (A /\ B) -> B *)
  fun type_A04 (A: Term) (B: Term) : Term =
    Impl (And A B) B

  (* A05: A -> B -> (A /\ B) *)
  fun type_A05 (A: Term) (B: Term) : Term =
    Impl A (Impl B (And A B))

  (* A06: A -> (A \/ B) *)
  fun type_A06 (A: Term) (B: Term) : Term =
    Impl A (Pi ("C", TProp, Impl (Impl A (Var "C")) (Impl (Impl B (Var "C")) (Var "C"))))

  (* A07: B -> (A \/ B) *)
  fun type_A07 (A: Term) (B: Term) : Term =
    Impl B (Pi ("C", TProp, Impl (Impl A (Var "C")) (Impl (Impl B (Var "C")) (Var "C"))))

  (* A08: (A -> C) -> (B -> C) -> (A \/ B) -> C *)
  fun type_A08 (A: Term) (B: Term) (C: Term) : Term =
    Impl (Impl A C) (Impl (Impl B C) (Impl (Pi ("D", TProp, Impl (Impl A (Var "D")) (Impl (Impl B (Var "D")) (Var "D")))) C))

  (* A09: (A -> B) -> (A -> ~B) -> ~A *)
  fun type_A09 (A: Term) (B: Term) : Term =
    Impl (Impl A B) (Impl (Impl A (Impl B (Const "False"))) (Impl A (Const "False")))

  (* A10: ~~A -> A (Double Negation Elimination) *)
  fun type_A10 (A: Term) : Term =
    Impl (Impl (Impl A (Const "False")) (Const "False")) A

  (* A11: False -> A (Ex Falso Quodlibet) *)
  fun type_A11 (A: Term) : Term =
    Impl (Const "False") A

  (* A12: ((A -> B) -> A) -> A (Peirce's Law) *)
  fun type_A12 (A: Term) (B: Term) : Term =
    Impl (Impl (Impl A B) A) A

  (* ========================================================================= *)
  (* 2. PREDICATE LOGIC AXIOM AS TYPE (D1)                                     *)
  (* ========================================================================= *)

  (* D01: (forall x. A -> B(x)) -> (A -> forall x. B(x)) where x not in FV(A) *)
  fun type_D01 (A: Term) (B_body: Term) : Term =
    Impl (Forall "x" TClass (Impl A B_body)) (Impl A (Forall "x" TClass B_body))

  (* ========================================================================= *)
  (* 3. CLASS & SET THEORY AXIOMS AND DEFINITIONS AS TYPES                     *)
  (* ========================================================================= *)

  (* isSet Definition: forall X. Set(X) <-> exists Y. X in Y *)
  val type_isSet_def : Term =
    Forall "X" TClass (
      And (Impl (IsSet (Var "X")) (ExistsP "Y" TClass (In (Var "X") (Var "Y"))))
          (Impl (ExistsP "Y" TClass (In (Var "X") (Var "Y"))) (IsSet (Var "X")))
    )

  (* isProper Definition: forall K. Proper(K) <-> ~ Set(K) *)
  val type_isProper_def : Term =
    Forall "K" TClass (
      And (Impl (IsProper (Var "K")) (Impl (IsSet (Var "K")) (Const "False")))
          (Impl (Impl (IsSet (Var "K")) (Const "False")) (IsProper (Var "K")))
    )

  (* empty_set Definition: forall X. X = EmptySet <-> forall z. ~ (z in X) *)
  val type_empty_set_def : Term =
    Forall "X" TClass (
      And (Impl (Eq (Var "X") EmptySet) (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False"))))
          (Impl (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (Const "False"))) (Eq (Var "X") EmptySet))
    )

  (* universal_class Definition: forall X. X = V <-> forall z. z in X <-> Set(z) *)
  val type_universal_class_def : Term =
    Forall "X" TClass (
      And (Impl (Eq (Var "X") UnivV) (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (IsSet (Var "z")))
                                                               (Impl (IsSet (Var "z")) (In (Var "z") (Var "X"))))))
          (Impl (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (IsSet (Var "z")))
                                         (Impl (IsSet (Var "z")) (In (Var "z") (Var "X")))))
                (Eq (Var "X") UnivV))
    )

  (* subclass Definition: forall X Y. X subset Y <-> forall z. z in X -> z in Y *)
  val type_subclass_def : Term =
    Forall "X" TClass (
      Forall "Y" TClass (
        And (Impl (Subset (Var "X") (Var "Y")) (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))))
            (Impl (Forall "z" TClass (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))) (Subset (Var "X") (Var "Y")))
      )
    )

  (* Theorem: Empty set is a subset of every class *)
  val type_emptyset_is_subclass_thm : Term =
    Forall "X" TClass (Subset EmptySet (Var "X"))

  (* Axiom of Extensionality: forall X Y. (forall z. z in X <-> z in Y) -> X = Y *)
  val type_extensionality_axm : Term =
    Forall "X" TClass (
      Forall "Y" TClass (
        Impl (Forall "z" TClass (And (Impl (In (Var "z") (Var "X")) (In (Var "z") (Var "Y")))
                                     (Impl (In (Var "z") (Var "Y")) (In (Var "z") (Var "X")))))
             (Eq (Var "X") (Var "Y"))
      )
    )

  (* Heredity Axiom (foundations.ML:2023): forall A B. A subset B /\ Set(B) -> Set(A) *)
  val type_heredity_axm : Term =
    Forall "A" TClass (
      Forall "B" TClass (
        Impl (And (Subset (Var "A") (Var "B")) (IsSet (Var "B")))
             (IsSet (Var "A"))
      )
    )

  (* Power Set / Exponent Axiom: forall x. Set(x) -> Set(Power(x)) *)
  val type_exponent_axm : Term =
    Forall "x" TClass (
      Impl (IsSet (Var "x"))
           (IsSet (Power (Var "x")))
    )

  (* Regularity / Foundation Axiom: forall X. Power(X) subset X -> V subset X *)
  val type_regularity_axm : Term =
    Forall "X" TClass (
      Impl (Subset (Power (Var "X")) (Var "X"))
           (Subset UnivV (Var "X"))
    )

  (* Von Neumann Ordinal Definition: forall A. Ord(A) <-> Trans(A) /\ forall B in A. Trans(B) *)
  val type_ord_def : Term =
    Forall "A" TClass (
      And (Impl (Ord (Var "A"))
                (And (Trans (Var "A"))
                     (Forall "B" TClass (Impl (In (Var "B") (Var "A"))
                                              (Trans (Var "B"))))))
          (Impl (And (Trans (Var "A"))
                     (Forall "B" TClass (Impl (In (Var "B") (Var "A"))
                                              (Trans (Var "B")))))
                (Ord (Var "A")))
    )

  (* Global Choice Axiom for Classes: forall A. NonEmpty(A) -> c(A) in A *)
  val type_global_choice_axm : Term =
    Forall "A" TClass (
      Impl (Exists "x" TClass (In (Var "x") (Var "A")))
           (In (App (Const "choice", Var "A")) (Var "A"))
    )

  (* Ordered Pair Definitions: Kuratowski for set-level encodings, Dunaev for
     arbitrary classes. The general `Pair` constructor is Dunaev-tagged. *)
  fun UPair a b = App (App (Const "UPair", a), b)
  (* Set-level helper only; the general class pair below is Dunaev-tagged. *)
  fun OPair a b = UPair (UPair a a) (UPair a b)
  fun DunaevPair a b = App (App (Const "DunaevPair", a), b)

  (* Dunaev Tagged Ordered Pair: forall a b. (a, b) = [a, b]_D *)
  val type_dunaev_opair_def : Term =
    Forall "a" TClass (
      Forall "b" TClass (
        Eq (App (App (Const "Pair", Var "a"), Var "b"))
           (DunaevPair (Var "a") (Var "b"))
      )
    )

  (* Relational Function Definition (Question #7 Resolution):
     A class F is functional iff Dunaev pairs with equal first components have
     equal second components:
     forall F. Func(F) <-> (forall x y z. [x, y]_D in F /\ [x, z]_D in F -> y = z)
  *)
  val type_relational_func_def : Term =
    Forall "F" TClass (
      Iff (App (Const "Func", Var "F"))
          (Forall "x" TClass (
            Forall "y" TClass (
              Forall "z" TClass (
                Impl (And (In (DunaevPair (Var "x") (Var "y")) (Var "F"))
                          (In (DunaevPair (Var "x") (Var "z")) (Var "F")))
                     (Eq (Var "y") (Var "z"))
              )
            )
          ))
    )

  (* ========================================================================= *)
  (* 4. CONDITIONAL CLASS AND CONDITIONAL PROPOSITION                          *)
  (* ========================================================================= *)
  (* [WHY] The previous version used a symbol Sem applied both to propositions and to
     classes (no single type), and Refine (a TYPE) as if it were class comprehension
     {x | p} (a class TERM); neither statement type-checked.  MKTD2 has no syntax layer,
     so the conditionals are stated directly as typed constants (demoContext), and the
     class conditional is characterised by membership. *)
  fun App3 f x y z = App (App (App (f, x), y), z)
  fun Neg a = Impl a (Const "False")
  (* [WHY] The motive variable must not capture a free variable of a or b: with the fixed
     name "C", (z in A) \/ (z in C) quantified the class variable C away (#bridge cross-check
     failure for thm_union_distrib_inter and the two Dunaev distributivity statements). *)
  fun Or a b =
    let val c = DependentEval.fresh "C" (DependentEval.freeVars a @ DependentEval.freeVars b)
    in Pi (c, TProp, Impl (Impl a (Var c)) (Impl (Impl b (Var c)) (Var c))) end
  fun mkCIf cond thn els = App3 (Const "CIf") cond thn els
  fun mkFIf cond thn els = App3 (Const "FIf") cond thn els

  (* x in CIf(P, A, B) <-> (P /\ x in A) \/ (~P /\ x in B) *)
  val type_cif_semantics_def : Term =
    Forall "P" TProp (Forall "A" TClass (Forall "B" TClass (Forall "x" TClass (
      Iff (In (Var "x") (mkCIf (Var "P") (Var "A") (Var "B")))
          (Or (And (Var "P") (In (Var "x") (Var "A")))
              (And (Neg (Var "P")) (In (Var "x") (Var "B"))))))))

  (* FIf(P, Q, R) <-> (P -> Q) /\ (~P -> R) *)
  val type_fif_semantics_def : Term =
    Forall "P" TProp (Forall "Q" TProp (Forall "R" TProp (
      Iff (mkFIf (Var "P") (Var "Q") (Var "R"))
          (And (Impl (Var "P") (Var "Q")) (Impl (Neg (Var "P")) (Var "R"))))))

  (* Constants used by the demonstration beyond VerifiedTheorems.globalTheoremContext:
     the propositional parameters A, B, C of the Hilbert axioms and the two conditionals. *)
  val demoContext : (string * Term) list = [
    ("A", TProp), ("B", TProp), ("C", TProp),
    ("CIf", Pi ("_", TProp, Pi ("_", TClass, Pi ("_", TClass, TClass)))),
    ("FIf", Pi ("_", TProp, Pi ("_", TProp, Pi ("_", TProp, TProp))))
  ]

  (* Table of all demonstration types *)
  val allDemoStatements : (string * Term) list = [
    ("ax_A01", type_A01 (Const "A") (Const "B")),
    ("ax_A02", type_A02 (Const "A") (Const "B") (Const "C")),
    ("ax_A03", type_A03 (Const "A") (Const "B")),
    ("ax_A04", type_A04 (Const "A") (Const "B")),
    ("ax_A05", type_A05 (Const "A") (Const "B")),
    ("ax_A06", type_A06 (Const "A") (Const "B")),
    ("ax_A07", type_A07 (Const "A") (Const "B")),
    ("ax_A08", type_A08 (Const "A") (Const "B") (Const "C")),
    ("ax_A09", type_A09 (Const "A") (Const "B")),
    ("ax_A10", type_A10 (Const "A")),
    ("ax_A11", type_A11 (Const "A")),
    ("ax_A12", type_A12 (Const "A") (Const "B")),
    ("def_isSet", type_isSet_def),
    ("def_isProper", type_isProper_def),
    ("def_empty_set", type_empty_set_def),
    ("def_universal_class", type_universal_class_def),
    ("def_subclass", type_subclass_def),
    ("thm_emptyset_is_subclass", type_emptyset_is_subclass_thm),
    ("ax_extensionality", type_extensionality_axm),
    ("ax_heredity", type_heredity_axm),
    ("ax_exponent", type_exponent_axm),
    ("ax_regularity", type_regularity_axm),
    ("def_ord", type_ord_def),
    ("ax_global_choice", type_global_choice_axm),
    ("def_dunaev_opair", type_dunaev_opair_def),
    ("def_relational_func", type_relational_func_def),
    ("def_cif_semantics", type_cif_semantics_def),
    ("def_fif_semantics", type_fif_semantics_def)
  ]

  (* Every demonstration statement must be a proposition in the given base context
     (VerifiedTheorems.globalTheoremContext) extended by demoContext.  Returns the names of
     statements that are not; checked by tools/verify_kernels.sh step 3. *)
  fun illTypedStatements (base : (string * Term) list) : string list =
    let val ctx = base @ demoContext
    in List.mapPartial
         (fn (n, t) => (DependentTypeChecker.check ctx t TProp; NONE)
                       handle DependentTypeChecker.TypeError m => SOME (n ^ ": " ^ m))
         allDemoStatements
    end

end;
