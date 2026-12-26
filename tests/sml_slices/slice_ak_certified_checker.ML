use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_computation.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
use "program/mktd3/odl/odl_module.ML";
structure SliceAK =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  fun read path = let val input = TextIO.openIn path in TextIO.inputAll input before TextIO.closeIn input end
  val source = String.concatWith "\n" (List.map (fn name => read ("examples/bootstrap/" ^ name ^ ".odl"))
    ["typed_propositional_checker", "certified_equality", "certified_propositional_checker"])
  val extra = "\nval unequalNats : Sum Nat (Id Nat 2 3) = natEquality 2 3;\n" ^
    "val unequalTrees : Sum Nat (Id Formula a b) = treeEquality a b;\n" ^
    "val differentShapes : Sum Nat (Id Formula a (implies a a)) = treeEquality a (implies a a);\n" ^
    "val wrongBranch : Sum Nat (Id Formula (implies a a) (implies a b)) = treeEquality (implies a a) (implies a b);\n" ^
    "val failedMP : Nat = certificateStatus (Valid a) (certifiedCheck (pMP (pK a b) (pK b a)) a);\n" ^
    "val propagatedFailure : Nat = certificateStatus (Valid a) (certifiedCheck (pMP (pMP (pK a b) (pK b a)) identityProof) a);\n" ^
    "val kCertificate : Sum Nat (Valid (implies a (implies b a))) = certifiedCheck (pK a b) (implies a (implies b a));\n" ^
    "val sCertificate : Sum Nat (Valid (implies (implies a (implies b a)) (implies (implies a b) (implies a a)))) = certifiedCheck (pS a b a) (implies (implies a (implies b a)) (implies (implies a b) (implies a a)));\n"
  (* Loading checks generic definitions at their polymorphic dependent types,
     not just the concrete instances inspected below. *)
  val m = ODLModule.loadSource (source ^ extra)
  fun value name = #normal (ODLModule.inspect 2000000 m name)
  fun isFailure (InL _) = true | isFailure _ = false
  fun isSuccess (InR _) = true | isSuccess _ = false
  val identity = value "certifiedIdentity"
  val expected = Pi ("v", Pi ("n", TNat, TProp), Pi ("x", App (Var "v", NatLit 0), App (Var "v", NatLit 0)))
  val identityProof = case identity of InR (_,_,p) => p | _ => raise Fail "Identity rejected"
  val checks = [
    ("identity accepted", value "certifiedAccepted" = NatLit 1),
    ("wrong requested goal rejected", value "certifiedRejected" = NatLit 0),
    ("universal proof type independently rechecked", (check [] identityProof expected; true)),
    ("identity computes to expected lambda", alphaEq identityProof
      (Lam ("v", Pi ("n", TNat, TProp), Lam ("x", App (Var "v", NatLit 0), Var "x")))),
    ("certificate is closed", null (freeVars identityProof) andalso null (constsOf identityProof)),
    ("equal naturals produce evidence", isSuccess (value "equalityExample")),
    ("equal trees produce evidence", isSuccess (value "treeEqualityExample")),
    ("unequal naturals fail", isFailure (value "unequalNats")),
    ("unequal leaves fail", isFailure (value "unequalTrees")),
    ("unequal shapes fail", isFailure (value "differentShapes")),
    ("unequal right branches fail", isFailure (value "wrongBranch")),
    ("invalid MP fails", value "failedMP" = NatLit 0),
    ("failure propagates", value "propagatedFailure" = NatLit 0),
    ("K certificate", isSuccess (value "kCertificate")),
    ("S certificate", isSuccess (value "sCertificate")),
    ("invalid universal proof rejected", ((ignore (ODLModule.loadSource (source ^
      "\nval invalid : Valid a = fn (v : Nat -> Prop) => refl 0;")); false) handle TypeError _ => true)),
    ("invalid equality evidence rejected", ((ignore (ODLModule.loadSource (source ^
      "\nval invalid : Sum Nat (Id Nat 0 1) = inr Nat (Id Nat 0 1) (refl 0);")); false) handle TypeError _ => true))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ak FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ak: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "certified checker regressions"
end;
