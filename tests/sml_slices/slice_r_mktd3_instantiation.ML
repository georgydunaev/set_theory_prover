(* Definition placeholders must never rewrite variables inside user arguments. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
(* Subset is defined in set_axioms.mktd3 *)
use "program/mktd3/library/verified_theorems.ML";
structure SliceR =
struct
  open DependentSyntax
  open DependentEval
  fun member x y = App (App (Const "In", x), y)
  fun subset x y = App (App (Const "Subclass", x), y)
  fun rejects f = (f (); false) handle DependentTypeChecker.TypeError _ => true
  val context = [("In", Pi ("x", TClass, Pi ("A", TClass, TProp))),
                 ("Subclass", Pi ("A", TClass, Pi ("B", TClass, TProp)))]
  val proof = Lam ("%2", TClass, Lam ("B", TClass,
    Lam ("z", TClass, Lam ("h", member (Var "z") (Var "B"), Var "h"))))
  val claim = Pi ("%2", TClass, Pi ("B", TClass, subset (Var "%2") (Var "B")))
  val reflexiveClaim = Pi ("%2", TClass, Pi ("B", TClass, subset (Var "B") (Var "B")))
  val subsetExpected = Pi ("z", TClass,
    Pi ("_", member (Var "z") (Var "%2"), member (Var "z") (Var "B")))
  val memberExpected = Sigma ("_", App (Const "isSet", Var "A"), Id (TClass, Var "%1", Var "A"))
  val results = [
    ("earlier arguments retain later placeholder names",
      instantiate (Pair (Var "%1", Var "%2")) [("%1", Var "%2"), ("%2", Var "B")] =
      Pair (Var "%2", Var "B")),
    ("swapping parameters is simultaneous",
      instantiate (Pair (Var "%1", Var "%2")) [("%1", Var "%2"), ("%2", Var "%1")] =
      Pair (Var "%2", Var "%1")),
    ("replacements avoid capture beneath binders",
      alphaEq (instantiate (Lam ("x", TClass, Var "%1")) [("%1", Var "x")])
              (Lam ("fresh", TClass, Var "x"))),
    ("bound template names are not replaced",
      instantiate (Lam ("%1", TClass, Var "%1")) [("%1", Var "x")] =
      Lam ("%1", TClass, Var "%1")),
    ("temporary names avoid user names",
      instantiate (Pair (Var "%1", Var "%inst")) [("%1", Var "%inst1")] =
      Pair (Var "%inst1", Var "%inst")),
    ("empty substitution is identity", instantiate proof [] = proof),
    ("subset unfolding preserves its first argument",
      case lookupDefinition (subset (Var "%2") (Var "B")) of
        SOME t => alphaEq t subsetExpected | NONE => false),
    ("membership unfolding preserves its candidate member",
      case lookupDefinition (member (Var "%1") (App (Const "Singleton", Var "A"))) of
        SOME t => alphaEq t memberExpected | NONE => false),
    ("arbitrary subset theorem rejected", rejects (fn () => DependentTypeChecker.check context proof claim)),
    ("reflexive subset theorem still accepted",
      (DependentTypeChecker.check context proof reflexiveClaim; true))
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_r: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "definition instantiation regressions"
end;
