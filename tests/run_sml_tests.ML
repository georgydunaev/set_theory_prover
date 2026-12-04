(**
  set_theory_prover/tests/run_sml_tests.ML
  Standalone Standard ML Native Test Suite.

  Target: Poly/ML and CakeML.
  Dual CakeML & Poly/ML Compatibility Mandate (User Directive #16).
  Zero emojis, zero non-ASCII string literals.

  Executes pure SML validation suites directly without Python wrapper overhead.
**)

val _ = PolyML.use "program/experiments/unification.ML";
val _ = PolyML.use "program/experiments/subsumption.ML";
val _ = PolyML.use "program/experiments/resolution_prover.ML";
val _ = PolyML.use "program/experiments/tableaux_prover.ML";
val _ = PolyML.use "program/experiments/tptp_translator.ML";

structure SMLTestSuite =
struct

  fun runAll () : bool =
    let
      val _ = print "--> Running SML Unification Suite...\n"
      val t1 = Unification.Fn ("f", [Unification.Var "x", Unification.Const "a"])
      val t2 = Unification.Fn ("f", [Unification.Const "b", Unification.Var "y"])
      val unif_ok = Option.isSome (Unification.unify t1 t2)
      val _ = if unif_ok then print "[PASS] Unification verified\n"
              else print "[FAIL] Unification failed\n"

      val _ = print "--> Running SML Subsumption Suite...\n"
      val c1 = [Subsumption.Pos ("p", [Unification.Var "x"])]
      val c2 = [Subsumption.Pos ("p", [Unification.Const "a"]), Subsumption.Neg ("q", [])]
      val sub_ok = Subsumption.subsumes c1 c2
      val _ = if sub_ok then print "[PASS] Subsumption verified\n"
              else print "[FAIL] Subsumption failed\n"

      val _ = print "--> Running SML Resolution Prover Suite...\n"
      val res_ok = ResolutionProver.runSelfTest ()
      val _ = if res_ok then print "[PASS] Resolution Prover verified\n"
              else print "[FAIL] Resolution Prover failed\n"

      val _ = print "--> Running SML Analytic Tableaux Suite...\n"
      val tab_ok = TableauxProver.runSelfTest ()
      val _ = if tab_ok then print "[PASS] Tableaux Prover verified\n"
              else print "[FAIL] Tableaux Prover failed\n"

      val _ = print "--> Running SML TPTP Translator Suite...\n"
      val tptp_ok = TPTPTranslator.runSelfTest ()
      val _ = if tptp_ok then print "[PASS] TPTP Translator verified\n"
              else print "[FAIL] TPTP Translator failed\n"

      val all_pass = unif_ok andalso sub_ok andalso res_ok andalso tab_ok andalso tptp_ok
    in
      if all_pass then
        (print "==> ALL SML NATIVE SUITES PASSED CLEANLY (5/5).\n"; true)
      else
        (print "==> SML TEST SUITE FAILURES DETECTED.\n"; false)
    end

end;

val suite_ok = SMLTestSuite.runAll ();
val _ = if suite_ok then () else OS.Process.exit OS.Process.failure;
