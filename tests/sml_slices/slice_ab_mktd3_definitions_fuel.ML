(**
  set_theory_prover/tests/sml_slices/slice_ab_mktd3_definitions_fuel.ML
  MKTD3: M1 (the pair is a registered definition, not a rewrite of eval; ticket #8133) and
  M5 (running out of evaluation steps is an error; ticket #8136).
  The load-time checks of the definitions (types, names, free variables, no cycles) run when
  verified_theorems.ML loads (gate step 3).
**)
val _ = PolyML.use "program/shared/libs/unicodedefs.ML"; PolyML.use "program/shared/libs/system_names.ML"; val _ = PolyML.use "program/mktd3/pedestal/dependent_syntax.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_substitution.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_reduction.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_definitions.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_eval.ML";
(* the pair is defined in set_axioms.mktd3 *)
val _ = PolyML.use "program/mktd3/pedestal/dependent_typechecker.ML"; val _ = PolyML.use "program/mktd3/library/verified_theorems.ML";

structure SliceAB =
struct
  open DependentSyntax
  open DependentEval
  val a = Var "a"
  val b = Var "b"
  val pr = App (App (Const "Pair", a), b)
  val dpr = App (App (Const "DOPair", a), b)
  val omega_comb = Lam ("x", TClass, App (Var "x", Var "x"))
  val loop = App (omega_comb, omega_comb)
  fun raises_fuel f = (f (); false) handle EvalFuelExhausted _ => true
  val _ = definitionsUsed := []
  val conv_ok = conv [] pr dpr
  val checks = [
    ("eval no longer rewrites the pair", eval [] pr = pr),
    ("the pair unfolds by its definition", lookupDefinition pr = SOME dpr),
    ("conversion relates the pair and the Dunaev pair", conv_ok),
    ("the pair definition is recorded in the footprint", List.exists (fn n => n = "Pair") (!definitionsUsed)),
    ("Pair is declared exactly once", List.length (List.filter (fn d => definitionName d = "Pair") (definitionTable ())) = 1),
    ("running out of steps raises EvalFuelExhausted", raises_fuel (fn () => evalFuel 50 [] loop)),
    ("the default evaluation also raises on a loop", raises_fuel (fn () => eval [] loop)),
    ("a terminating term evaluates within the steps", eval [] (App (Lam ("x", TClass, Var "x"), a)) = a)
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ab FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ab: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
end;
