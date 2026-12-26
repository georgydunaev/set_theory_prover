(* Class membership cannot introduce proper classes as members. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
(* PiModel, Dom and ValOf are defined in membership.mktd3 *)
use "program/mktd3/library/verified_theorems.ML";
structure SliceS =
struct
  open DependentSyntax
  open DependentEval
  open DependentTypeChecker
  fun member x y = App (App (Const "In", x), y)
  fun isSet x = App (Const "isSet", x)
  fun upair x y = App (App (Const "UPair", x), y)
  fun rejects f = (f (); false) handle TypeError _ => true
  val a = Var "A"
  val b = Var "B"
  val z = Var "z"
  val ctx = [("In", Pi ("x", TClass, Pi ("A", TClass, TProp))),
             ("isSet", Pi ("A", TClass, TProp)),
             ("UPair", Pi ("A", TClass, Pi ("B", TClass, TClass))),
             ("Inter", Pi ("A", TClass, TClass)),
             ("PiModel", Pi ("A", TClass, TClass)),
             ("Dom", Pi ("A", TClass, TClass)),
             ("ValOf", Pi ("A", TClass, Pi ("B", TClass, TClass)))]
  fun leftProof a b =
    Lam ("P", TProp, Lam ("left", Pi ("_", Id (TClass, a, a), Var "P"),
      Lam ("right", Pi ("_", Id (TClass, a, b), Var "P"), App (Var "left", Refl a))))
  val allSetProof = Lam ("A", TClass, Lam ("C", TProp,
    Lam ("k", Pi ("Y", TClass, Pi ("_", member a (Var "Y"), Var "C")),
      App (App (Var "k", upair a a), leftProof a a))))
  val localCtx = [("A", TClass), ("B", TClass), ("z", TClass), ("sz", isSet z)] @ ctx
  fun unfolded t = case lookupDefinition t of SOME u => u | NONE => raise Fail "no definition"
  fun hasGuard t = case unfolded t of
    Sigma (_, guard, _) => guard = isSet z | _ => false
  val inter = member z (App (Const "Inter", a))
  val product = member z (App (Const "PiModel", a))
  val interCondition = Pi ("y", TClass, Pi ("_", member (Var "y") a, member z (Var "y")))
  val productCondition = Pi ("u", TClass,
    Pi ("_", member (Var "u") (App (Const "Dom", a)),
      member (App (App (Const "ValOf", z), Var "u")) (App (App (Const "ValOf", a), Var "u"))))
  val results = [
    ("pair definition cannot prove all classes are sets", rejects (fn () =>
      check ctx allSetProof (Pi ("A", TClass, isSet a)))),
    ("unguarded pair introduction rejected", rejects (fn () =>
      check localCtx (leftProof a b) (member a (upair a b)))),
    ("set element enters pair without sethood of the other component",
      (check (("sa", isSet a) :: localCtx) (Pair (Var "sa", leftProof a b)) (member a (upair a b)); true)),
    ("UPair guards its candidate member", hasGuard (member z (upair a b))),
    ("Inter guards its candidate member", hasGuard inter),
    ("PiModel guards its candidate member", hasGuard product),
    ("intersection condition alone is insufficient", rejects (fn () =>
      check (("condition", interCondition) :: localCtx) (Var "condition") inter)),
    ("guarded intersection introduction accepted",
      (check (("condition", interCondition) :: localCtx) (Pair (Var "sz", Var "condition")) inter; true)),
    ("product section alone is insufficient", rejects (fn () =>
      check (("condition", productCondition) :: localCtx) (Var "condition") product)),
    ("guarded product introduction accepted",
      (check (("condition", productCondition) :: localCtx) (Pair (Var "sz", Var "condition")) product; true)),
    (* #8193: every membership definition is false for a proper-class member *)
    ("every registered membership definition passes the proper-class guard check",
      List.all (fn d => membershipGuardViolation d = NONE) (definitionTable ())),
    ("unguarded membership definition rejected",
      membershipGuardViolation (DefMember ("Bad", 0, Const "True")) <> NONE),
    ("equality without sethood of the other side rejected",
      membershipGuardViolation (DefMember ("Bad", 1, Id (TClass, Var "%0", Var "%1"))) <> NONE),
    ("guard on a parameter instead of the member rejected",
      membershipGuardViolation (DefMember ("Bad", 1, Sigma ("_", isSet (Var "%1"), Const "True"))) <> NONE),
    ("disjunction with one unguarded side rejected",
      membershipGuardViolation (DefMember ("Bad", 1,
        Pi ("C", TProp, Pi ("_", Pi ("_", isSet (Var "%0"), Var "C"),
          Pi ("_", Pi ("_", Const "True", Var "C"), Var "C"))))) <> NONE),
    ("pair membership needs both components guarded",
      membershipGuardViolation (DefPairMember ("Bad", 1, member (Var "%x") (Var "%1"))) <> NONE)
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_s: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "membership guard regressions"
end;
