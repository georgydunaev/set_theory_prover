(**
  set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML
  Executable Entry Point for Variant 2: The Higher-Order Rocq-Style
  Formulas-as-Types Proof Assistant (NBGCompiler + NBGSurfaceCompiler +
  VerifiedTheorems + Bidirectional Bridge to Variant 1).

  PORTABILITY: Strict 7-bit ASCII Standard ML (CakeML + Poly/ML compatible).
**)

val _ =
  if OS.FileSys.access ("program/dependent_syntax.ML", []) then
    (PolyML.use "program/dependent_syntax.ML";
     PolyML.use "program/dependent_eval.ML";
     PolyML.use "program/dependent_typechecker.ML";
     PolyML.use "program/verified_theorems.ML";
     PolyML.use "program/nbg_compiler.ML";
     PolyML.use "program/nbg_surface_compiler.ML";
     PolyML.use "program/variant_bridge.ML")
  else
    (PolyML.use "/botworkspace/set_theory_prover/program/dependent_syntax.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/dependent_eval.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/dependent_typechecker.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/verified_theorems.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/nbg_compiler.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/nbg_surface_compiler.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/variant_bridge.ML");

structure HigherOrderAssistantMain =
struct

  open NBGCompiler
  open VariantBridge

  fun run () : unit =
    let
      val _ = print "======================================================================\n"
      val _ = print "[MKTD2-system SESSION]\n"
      val _ = print "  Core: Propositions-as-Types (Pi, Sigma, Arrow, Product, Sum)\n"
      val _ = print "  Surface: ProofsOf(<| phi |>), (t : T) Inline Typing, Robust LaTeX\n"
      val _ = print "  Bridge: translation of statements to MKTD1 (Stmt, Enc, ProofsOf)\n"
      val _ = print "======================================================================\n\n"

      (* 1. Verify DependentTypeChecker catalog (80 theorems in VerifiedTheorems) *)
      val depCount = List.length VerifiedTheorems.allTheorems
      val _ = print ("[PASS] Loaded " ^ Int.toString depCount ^
                     " MKTD2 theorem records (each type-checked at load time by VerifiedTheorems).\n")

      (* 2. Compile & Verify Enriched ProofsOf(<| phi |>) Surface File *)
      val surfacePath = "/botworkspace/set_theory_prover/variants/variant2_higher_order/verified_proofs_of.nbg"
      val surfaceOk =
        case NBGSurfaceCompiler.compileFile surfacePath of
          NBGSurfaceCompiler.SurfaceCompileSuccess { verifiedTheorems, ... } =>
            let
              val n = List.length verifiedTheorems
              val _ = print ("[PASS] Compiled & Kernel-Verified " ^ Int.toString n ^
                             " ProofsOf(<| phi |>) Theorems from verified_proofs_of.nbg.\n")
            in
              n >= 5
            end
        | NBGSurfaceCompiler.SurfaceCompileFailure msg =>
            (print ("[FAIL] verified_proofs_of.nbg compilation failed: " ^ msg ^ "\n"); false)

      (* 3. Verify NBGCompiler Higher-Order Proof Programs & Bidirectional Translation *)
      val _ = print "\n----------------------------------------------------------------------\n"
      val _ = print "Sample translation (MKTD2 to MKTD1 and back):\n"
      val _ = print "----------------------------------------------------------------------\n"
      val russellV1 = translateExprV2ToV1Anatomy "russell_proper" NBG_Predicative [] proofRussellProper
      val (v2Name, v2Ty, _, roundTripOk) = translateAnatomyV1ToV2 russellV1
      val _ = print ("  [Variant 2 Type] " ^ v2Name ^ " : " ^ typeToString v2Ty ^ "\n")
      val _ = print ("  [Variant 2 Proof] " ^ exprToString proofRussellProper ^ "\n")
      val _ = print ("  [Translated Variant 1 7-Part Anatomy]:\n")
      val _ = List.app (fn l => print ("    " ^ l ^ "\n")) (renderV1Anatomy defaultDisplayConfig russellV1)
      val _ = print ("  [Round-Trip V1 -> V2 Kernel Re-Verification]: " ^ (if roundTripOk then "PASS" else "FAIL") ^ "\n\n")

      val (passed, total, allOk) = verifyAllBridgedTheorems ()
      val _ = print "----------------------------------------------------------------------\n"
      (* [WHY] The status word must come from the check, not be printed unconditionally. *)
      val _ = print ((if allOk then "[PASS] " else "[FAIL] ") ^ "Checked " ^ Int.toString passed ^ " / " ^ Int.toString total ^
                     " MKTD2 proof programs through the MKTD1 bridge.\n")
      val _ = print "======================================================================\n"
    in
      if allOk andalso surfaceOk andalso roundTripOk andalso (depCount >= 80) then ()
      else raise Fail "Variant 2 verification failed!"
    end

end;

val _ = HigherOrderAssistantMain.run ();
