(* Guarded family evaluation must distinguish a missing fibre from an empty value. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/library/verified_theorems.ML";
structure SliceAC =
struct
  open DependentSyntax
  open VerifiedTheorems
  val f = Var "F"
  val x = Var "x"
  val z = Var "z"
  val s = Var "s"
  fun pair a b = App (App (Const "DOPair", a), b)
  val fibre = In (pair x s) f
  val present = Exists "s" TClass fibre
  val absent = Impl present (Const "False")
  val contributes = And fibre (In z s)
  val represented = Exists "s" TClass contributes
  val value = App (App (Const "ValOf", f), x)
  val valueMember = In z value
  val ctx = [("F", TClass), ("x", TClass), ("z", TClass), ("s", TClass),
    ("setx", IsSet x), ("setz", IsSet z)] @ globalTheoremContext
  val representedCtx = [("pair", fibre), ("elem", In z s)] @ ctx
  val absentCtx = ("absent", absent) :: ctx
  fun left a b proof = orIntro a b true proof
  fun right a b proof = orIntro a b false proof
  val absentMember = Pair (Var "setz", right represented absent (Var "absent"))
  val representedMember = Pair (Var "setz", left represented absent
    (ExIntro ("s", TClass, contributes) s (Pair (Var "pair", Var "elem"))))
  val domainMember = Pair (Var "setx", ExIntro ("s", TClass, fibre) s (Var "pair"))
  fun accepts context proof ty = (DependentTypeChecker.check context proof ty; true)
  fun rejects proof ty = (DependentTypeChecker.check absentCtx proof ty; false)
    handle DependentTypeChecker.TypeError _ => true
  val noElements = Forall "s" TClass (Impl fibre (Impl (In z s) (Const "False")))
  val noValue = Lam ("h", valueMember,
    Let ("member", And (IsSet z) (Or represented absent), Var "h",
    orElim represented absent (Snd (Var "member")) (Const "False")
      (Lam ("a", represented,
        ExElim (Var "a") (Const "False") ("s", TClass, contributes) "b"
          (App (App (App (Var "none", s), Fst (Var "b")), Snd (Var "b")))))
      (Lam ("a", absent, App (Var "a", Var "present")))))
  val checks = [
    ("represented fibre gives its union members", accepts representedCtx representedMember valueMember),
    ("absent fibre gives V membership for a set", accepts absentCtx absentMember valueMember),
    ("pair witness puts a set argument in domain", accepts representedCtx domainMember (In x (App (Const "Dom", f)))),
    ("missing fibre cannot drop the membership set guard", rejects (right represented absent (Var "absent")) valueMember),
    ("off-domain value is not the empty-class default", rejects absentMember (In z EmptySet)),
    ("represented empty fibres have no value members",
      accepts (("none", noElements) :: ("present", present) :: ctx) noValue (Impl valueMember (Const "False")))
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) checks
  val passed = List.length (List.filter #2 checks)
  val _ = print ("slice_ac: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "guarded family values"
end;
