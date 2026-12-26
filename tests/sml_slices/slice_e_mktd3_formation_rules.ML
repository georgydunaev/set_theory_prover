(**
  set_theory_prover/tests/sml_slices/slice_e_mktd3_formation_rules.ML
  MKTD3-system formation-rule soundness slice (GitLab #8079).

  Run from the repository root:
    poly -q --use tests/sml_slices/slice_e_mktd3_formation_rules.ML </dev/null
  Exits with status 1 (uncaught Fail) if any assertion fails.

  Pedestal Invariant 5: exact structural assertions (`= SOME expected`), no
  substring matching.
**)

val _ = PolyML.use "program/shared/libs/unicodedefs.ML"; PolyML.use "program/shared/libs/system_names.ML"; val _ = PolyML.use "program/mktd3/pedestal/dependent_syntax.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_substitution.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_reduction.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_definitions.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_eval.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_typechecker.ML";

structure SliceE_MKTD3Formation =
struct
  open DependentSyntax

  (* SOME sort/type if accepted, NONE if rejected with TypeError *)
  fun inferOpt (t : Term) : Term option =
    SOME (DependentTypeChecker.infer [] t)
    handle DependentTypeChecker.TypeError _ => NONE

  val triv = Id (TNat, NatLit 0, NatLit 0)   (* the proposition 0 = 0 *)

  (* (name, term, expected result of infer) *)
  val cases : (string * Term * Term option) list = [
    (* The raw int payload must not enlarge the model's natural index domains. *)
    ("negative natural literal",       NatLit (~1),                      NONE),
    ("negative universe index",        Universe (~1),                    NONE),
    ("negative natural under successor", Succ (NatLit (~1)),             NONE),
    ("negative universe as Pi domain", Pi ("x", Universe (~1), TNat),     NONE),
    ("natural literal zero",           NatLit 0,                         SOME TNat),
    ("natural literal positive",       NatLit 3,                         SOME TNat),
    ("universe zero",                  Universe 0,                       SOME (Universe 1)),
    ("primitive set sort",             TSet,                             SOME (Universe 0)),
    (* Negative: non-types used as types must be rejected *)
    ("Pi with numeral domain",        Pi ("x", NatLit 0, TNat),          NONE),
    ("Pi with numeral codomain",      Pi ("x", TNat, NatLit 1),          NONE),
    ("Sigma with numeral codomain",   Sigma ("x", TNat, NatLit 3),       NONE),
    ("Lam with numeral domain",       Lam ("x", NatLit 0, Var "x"),      NONE),
    ("Id over a numeral",             Id (NatLit 0, NatLit 0, NatLit 0), NONE),
    ("Let with numeral type",         Let ("x", NatLit 0, NatLit 0, Var "x"), NONE),
    (* Universe levels: no Type:Type.  [WHY] These two checks were about the refinement type,
       retired in M3 (2026-12-03, #8135); the same property is checked for the binders that remain. *)
    ("Sigma over Universe 0 stays in Universe 1",
                                      Sigma ("x", Universe 0, triv),     SOME (Universe 1)),
    ("Pi from Universe 0 stays in Universe 1",
                                      Pi ("x", Universe 0, TNat),        SOME (Universe 1)),
    (* Positive: propositions *)
    ("Pi into Prop is a Prop (impredicative)",
                                      Pi ("P", TProp, Var "P"),          SOME TProp),
    ("Universal over classes is a Prop",
                                      Pi ("x", TClass, triv),            SOME TProp),
    ("Conjunction of Props is a Prop",
                                      Sigma ("p", triv, triv),           SOME TProp),
    (* Strong Sigma over a large carrier must NOT be a Prop *)
    ("Strong Sigma over classes is large",
                                      Sigma ("x", TClass, triv),         SOME (Universe 1)),
    ("Function space Nat to Nat",     Pi ("x", TNat, TNat),              SOME (Universe 0)),
    ("Universe 0 : Universe 1",       Universe 0,                        SOME (Universe 1)),
    (* let: the bound variable must not escape into the inferred type *)
    ("Let: result type is B[t/x], x does not escape",
                                      Let ("x", TNat, NatLit 0, Refl (Var "x")),
                                      SOME (Id (TNat, NatLit 0, NatLit 0)))
  ]

  (* Exercise the checking judgment as well as inference. A conversion bug
     could accept a universe at its own level despite inferring its successor. *)
  fun checksAtOwnLevel i =
    (DependentTypeChecker.check [] (Universe i) (Universe i); true)
    handle DependentTypeChecker.TypeError _ => false

  (* Context well-formedness is a telescope: earlier entries only, no duplicates. *)
  val telescopeChecks = [
    ("Universe self-typing rejected at levels 0 and 1",
     not (checksAtOwnLevel 0) andalso not (checksAtOwnLevel 1)),
    ("Context: backward reference accepted",
     null (DependentTypeChecker.illFormedContextEntries [("B", Universe 0), ("a", Var "B")])),
    ("Context: forward reference rejected",
     not (null (DependentTypeChecker.illFormedContextEntries [("a", Var "B"), ("B", Universe 0)]))),
    ("Context: self reference rejected",
     not (null (DependentTypeChecker.illFormedContextEntries [("B", Var "B")]))),
    ("Const is not shadowed by a local binder: (fn (V:Nat) => V-constant) 0 : Class",
     (DependentTypeChecker.infer [("V", TClass)] (App (Lam ("V", TNat, Const "V"), NatLit 0)) = TClass)
     handle _ => false),
    ("SOUNDNESS: (fn x => refl x) is NOT a proof of (forall y, x = y) for an outer x",
     ((DependentTypeChecker.check [("x", TClass)] (Lam ("x", TClass, Refl (Var "x")))
         (Pi ("y", TClass, Id (TClass, Var "x", Var "y"))); false)
      handle DependentTypeChecker.TypeError _ => true)),
    ("SOUNDNESS: fn x => fn x => refl x is NOT a proof of forall x y, x = y",
     ((DependentTypeChecker.check [] (Lam ("x", TClass, Lam ("x", TClass, Refl (Var "x"))))
         (Pi ("x", TClass, Pi ("y", TClass, Id (TClass, Var "x", Var "y")))); false)
      handle DependentTypeChecker.TypeError _ => true)),
    ("Context: duplicate name rejected",
     not (null (DependentTypeChecker.illFormedContextEntries [("B", Universe 0), ("B", Universe 0)])))
  ]

  fun run () : bool =
    let
      fun one (name, t, expected) =
        let
          val got = inferOpt t
          val ok = (got = expected)
          val _ = print ((if ok then "[PASS] " else "[FAIL] ") ^ name ^ "\n")
        in ok end
      fun oneB (name, ok) =
        (print ((if ok then "[PASS] " else "[FAIL] ") ^ name ^ "\n"); ok)
      val results = List.map one cases @ List.map oneB telescopeChecks
      val passed = List.length (List.filter (fn b => b) results)
      val _ = print ("slice_e: " ^ Int.toString passed ^ "/" ^
                     Int.toString (List.length results) ^ " passed\n")
    in
      passed = List.length results
    end
end;

val _ = if SliceE_MKTD3Formation.run () then ()
        else raise Fail "slice_e_mktd3_formation_rules: assertion failure";
