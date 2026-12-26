use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
structure SliceAL =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val zeroEq = Id (TNat, NatLit 0, NatLit 0)
  val localProof = Let ("n", TNat, NatLit 0,
    Let ("p", Id (TNat, Var "n", NatLit 0), Refl (NatLit 0), Var "p"))
  val dependentPair = Sigma ("n", TNat, Id (TNat, Var "n", NatLit 0))
  val pairUse = Let ("p", dependentPair, Pair (NatLit 0, Refl (NatLit 0)), Snd (Var "p"))
  val hidden = Let ("n", TNat, NatLit 0, Let ("n", TNat, NatLit 1, Refl (Var "n")))
  val capture = Lam ("n", TNat, Let ("x", TNat, Var "n", Lam ("n", TNat, Refl (Var "x"))))
  val captureTy = Pi ("a", TNat, Pi ("b", TNat, Id (TNat, Var "a", Var "a")))
  fun rejects f = (f (); false) handle TypeError _ => true
  val checks = [
    ("infer uses local defining equality", conv [] (infer [] localProof) zeroEq),
    ("check uses local defining equality", (check [] localProof zeroEq; true)),
    ("normal form preserves type", (check [] (normalize [] localProof) (infer [] localProof); true)),
    ("dependent pair ascription retained", conv [] (infer [] pairUse) zeroEq),
    ("local type alias transparent", infer [] (Let ("A", Universe 0, TNat, Let ("x", Var "A", NatLit 0, Var "x"))) = TNat),
    ("shadowing gives inner value", conv [] (infer [] hidden) (Id (TNat, NatLit 1, NatLit 1))),
    ("substitution avoids capture", (check [] capture captureTy; true)),
    ("outer expected type cannot be captured", rejects (fn () => check [] capture
      (Pi ("a", TNat, Pi ("b", TNat, Id (TNat, Var "a", Var "b")))))),
    ("unused bad value is still checked", rejects (fn () => ignore (infer [] (Let ("x", TNat, TNat, NatLit 0))))),
    ("unused non-type is rejected", rejects (fn () => check [] (Let ("x", NatLit 0, NatLit 0, NatLit 1)) TNat)),
    ("false local equality rejected", rejects (fn () => check []
      (Let ("n", TNat, NatLit 1, Refl (Var "n"))) zeroEq)),
    ("fresh identity binder preserves free variables", (check [("_letValue", TNat)]
      (Let ("p", Id (TNat, Var "_letValue", Var "_letValue"), Refl (Var "_letValue"), Var "p"))
      (Id (TNat, Var "_letValue", Var "_letValue")); true))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_al FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_al: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "transparent let regressions"
end;
