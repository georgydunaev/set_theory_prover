use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/library/verified_theorems.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
structure SliceAE =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val p = Lam ("n", TNat, Id (TNat, Var "n", Var "n"))
  val t = Transport (TNat, p, NatLit 0, NatLit 0, Refl (NatLit 0), Refl (NatLit 0))
  fun rejects term = (ignore (infer [] term); false) handle TypeError _ => true
  val neutral = Transport (TNat, p, Var "x", Var "y", Var "e", Var "px")
  val ctx = [("x", TNat), ("y", TNat), ("e", Id (TNat, Var "x", Var "y")), ("px", Id (TNat, Var "x", Var "x"))]
  val parsed = DependentParser.parseTerm (DependentLexer.tokenize (termToString t))
  val capture = subst "x" (Var "n") (Transport (TNat, Lam ("n", TNat, Id (TNat, Var "x", Var "n")), Var "x", Var "x", Var "e", Var "px"))
  val names = List.map #1 VerifiedTheorems.derivedEqualityProofs
  val checks = [
    ("formation and result", conv [] (infer [] t) (Id (TNat, NatLit 0, NatLit 0))),
    ("reflexivity computes", eval [] t = Refl (NatLit 0)),
    ("neutral evidence retained", eval [] neutral = neutral),
    ("neutral dependent result", conv [] (infer ctx neutral) (Id (TNat, Var "y", Var "y"))),
    ("wrong equality rejected", rejects (Transport (TNat, p, NatLit 0, NatLit 1, Refl (NatLit 0), Refl (NatLit 0)))),
    ("wrong source proof rejected", rejects (Transport (TNat, p, NatLit 0, NatLit 0, Refl (NatLit 0), Refl (NatLit 1)))),
    ("wrong endpoint type rejected", rejects (Transport (TNat, p, TNat, TNat, Refl TNat, Refl TNat))),
    ("large elimination rejected", rejects (Transport (TNat, Lam ("n", TNat, TNat), NatLit 0, NatLit 0, Refl (NatLit 0), NatLit 0))),
    ("invalid carrier rejected", rejects (Transport (NatLit 0, p, NatLit 0, NatLit 0, Refl (NatLit 0), Refl (NatLit 0)))),
    ("ODL round trip", #1 parsed = t andalso #2 parsed = [DependentLexer.EOF]),
    ("capture avoided in motive", List.exists (fn x => x = "n") (freeVars capture)),
    ("alpha respects evidence", not (alphaEq neutral (subst "e" (Var "f") neutral))),
    ("all fields audited", constsOf (Transport (Const "A", Const "P", Const "x", Const "y", Const "e", Const "px")) = ["A", "P", "x", "y", "e", "px"]),
    ("five assumptions removed", List.length names = 5 andalso not (List.exists (fn (n, _) => List.exists (fn m => m = n) names) VerifiedTheorems.globalTheoremContext)),
    ("derived proofs carry no equality assumptions", List.all (fn (_, body) => not (List.exists (fn n => List.exists (fn m => m = n) names) (constsOf body))) VerifiedTheorems.derivedEqualityProofs),
    ("library checks", let val (n, total) = VerifiedTheorems.countVerified () in n = total end)
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ae FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ae: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "transport regression"
end;
