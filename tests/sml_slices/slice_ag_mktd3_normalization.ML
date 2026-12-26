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
structure SliceAG =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val redex = App (Lam ("x", TNat, Succ (Var "x")), NatLit 1)
  val lambda = Lam ("n", TNat, App (Lam ("m", TNat, Succ (Var "m")), Var "n"))
  val expected = Lam ("n", TNat, Succ (Var "n"))
  val identity = Lam ("x", TNat, Var "x")
  val omega = Lam ("x", TNat, App (Var "x", Var "x"))
  val divergent = App (omega, omega)
  fun fuel f = (f (); false) handle EvalFuelExhausted _ => true
  fun reject f = (f (); false) handle TypeError _ => true
  val input = TextIO.openIn "examples/bootstrap/computational_witness.odl"
  val source = TextIO.inputAll input before TextIO.closeIn input
  val m = ODLModule.loadSource source
  val out = ODLModule.inspect 20000 m "witness"
  val funout = ODLModule.inspect 20000 m "successorFunction"
  val proofout = ODLModule.inspect 20000 m "correctness"
  val pairout = ODLModule.inspect 20000 m "result"
  val opaque = DependentComputation.inspect 20000 [("unknown", TNat)] (Const "unknown")
  val neutral = NatRec (Lam ("n", TNat, TNat), redex,
    Lam ("n", TNat, Lam ("ih", TNat, Succ (Var "ih"))), Var "k")
  val capture = normalize [("y", Var "x")] (Lam ("x", TNat, Var "y"))
  val existential = existsP ("n", TNat, Id (TNat, Var "n", Var "n"))
  val fixtures = [redex, lambda, Refl redex, Pair (redex, Refl redex),
    App (identity, redex), Let ("a", TNat, redex, Succ (Var "a"))]
  fun preserved t = (check [] (normalize [] t) (infer [] t); true) handle _ => false
  val diagonal = App (Const "Kappa", Lam ("x", TClass,
    App (App (Const "In", Var "x"), Var "x")))
  val membership = App (App (Const "In", diagonal), diagonal)
  val checks = [
    ("self-exposing membership comparison does not saturate", not (convFuel 1000 [] membership (Const "False"))),
    ("one unfolding still compares successfully", conv [] membership (unfoldDefs membership)),
    ("beta under lambda", normalize [] lambda = expected),
    ("beta under equality proof", normalize [] (Refl redex) = Refl (NatLit 2)),
    ("beta under Pi", normalize [] (Pi ("x", TNat, Id (TNat, redex, redex))) = Pi ("x", TNat, Id (TNat, NatLit 2, NatLit 2))),
    ("beta under Sigma", normalize [] (Sigma ("x", TNat, Id (TNat, redex, Var "x"))) = Sigma ("x", TNat, Id (TNat, NatLit 2, Var "x"))),
    ("function eta", normalize [] (Lam ("x", TNat, App (Var "f", Var "x"))) = Var "f"),
    ("eta side condition", case normalize [] (Lam ("x", TNat, App (App (Var "f", Var "x"), Var "x"))) of Lam _ => true | _ => false),
    ("capture avoiding environment", alphaEq capture (Lam ("z", TNat, Var "x")) andalso freeVars capture = ["x"]),
    ("bound variable shadows environment", alphaEq (normalize [("x", NatLit 9)] identity) identity),
    ("constant namespace survives binder", alphaEq (normalize [("x", NatLit 9)] (Lam ("x", TNat, Const "x"))) (Lam ("z", TNat, NatLit 9))),
    ("beta capture avoidance", alphaEq (normalize [] (App (Lam ("x", TNat, Lam ("y", TNat, Var "x")), Var "y"))) (Lam ("z", TNat, Var "y"))),
    ("neutral recursor children normalize", case normalize [] neutral of NatRec (_, NatLit 2, _, Var "k") => true | _ => false),
    ("normalizer idempotence", List.all (fn t => normalize [] (normalize [] t) = normalize [] t) fixtures),
    ("subject reduction fixtures", List.all preserved fixtures),
    ("raw looping term exhausts", fuel (fn () => ignore (normalizeFuel 100 [] (App (omega, omega))))),
    ("normal order discards unused beta argument", normalizeFuel 100 [] (App (Lam ("x", TNat, NatLit 7), divergent)) = NatLit 7),
    ("normal order discards unused let value", normalizeFuel 100 [] (Let ("x", TNat, divergent, NatLit 7)) = NatLit 7),
    ("normal order projects before traversing pair", normalizeFuel 100 [] (Fst (Pair (NatLit 7, divergent))) = NatLit 7),
    ("normal order selects recursor base first", normalizeFuel 100 [] (NatRec (Lam ("n", TNat, TNat), NatLit 7, divergent, NatLit 0)) = NatLit 7),
    ("cyclic environment exhausts", fuel (fn () => ignore (normalizeFuel 100 [("x", Var "x")] (Var "x")))),
    ("zero fuel is explicit failure", fuel (fn () => ignore (normalizeFuel 0 [] (NatLit 0)))),
    ("conversion normalizes functions", conv [] lambda expected),
    ("conversion distinguishes numerals", not (conv [] (NatLit 0) (NatLit 1))),
    ("conversion exhaustion is not false", fuel (fn () => ignore (convFuel 1 [] redex (NatLit 2)))),
    ("strong Sigma witness computes", #normal out = NatLit 5 andalso #kind out = DependentComputation.Numeral),
    ("proof remains a proof", #normal proofout = Refl (NatLit 5) andalso #kind proofout = DependentComputation.ProofForm),
    ("function is inspected beneath binder", #normal funout = expected andalso #kind funout = DependentComputation.Function),
    ("dependent pair annotation retained", #ty pairout = Sigma ("m", TNat, Id (TNat, Var "m", NatLit 5))),
    ("opaque Nat is not a numeral", #kind opaque = DependentComputation.Neutral andalso #constants opaque = ["unknown"]),
    ("Prop existential has no witness projection", reject (fn () => ignore (infer [] (Lam ("h", existential, Fst (Var "h"))))))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ag FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ag: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "normalization regressions"
end;
