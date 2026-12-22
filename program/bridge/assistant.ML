(**
  set_theory_prover/program/bridge/assistant.ML
  Executable Entry Point for MKTD3: The Higher-Order Rocq-Style
  Formulas-as-Types Proof Assistant (NBGCompiler + NBGSurfaceCompiler +
  VerifiedTheorems + Bidirectional Bridge to MKTD1).

  PORTABILITY: Strict 7-bit ASCII Standard ML (CakeML + Poly/ML compatible).
**)

val _ =
  if OS.FileSys.access ("program/mktd3/kernel/dependent_syntax.ML", []) then
    (PolyML.use "program/shared/libs/unicodedefs.ML"; PolyML.use "program/shared/libs/system_names.ML"; PolyML.use "program/mktd3/kernel/dependent_syntax.ML";
     PolyML.use "program/mktd3/kernel/dependent_substitution.ML";
     PolyML.use "program/mktd3/kernel/dependent_reduction.ML";
     PolyML.use "program/mktd3/kernel/dependent_definitions.ML";
     PolyML.use "program/mktd3/kernel/dependent_eval.ML";
     PolyML.use "program/mktd3/kernel/dependent_typechecker.ML";
     PolyML.use "program/mktd3/library/verified_theorems.ML";
     PolyML.use "program/mktd3/nbg/nbg_compiler.ML";
     PolyML.use "program/mktd3/nbg/nbg_surface_compiler.ML";
     PolyML.use "program/bridge/variant_bridge.ML";
     PolyML.use "program/mktd3/nbg/nbg_kernel_bridge.ML")
  else
    (PolyML.use "/botworkspace/set_theory_prover/program/shared/libs/unicodedefs.ML"; PolyML.use "/botworkspace/set_theory_prover/program/shared/libs/system_names.ML"; PolyML.use "/botworkspace/set_theory_prover/program/mktd3/kernel/dependent_syntax.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/kernel/dependent_substitution.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/kernel/dependent_reduction.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/kernel/dependent_definitions.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/kernel/dependent_eval.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/kernel/dependent_typechecker.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/library/verified_theorems.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/nbg/nbg_compiler.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/nbg/nbg_surface_compiler.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/bridge/variant_bridge.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/mktd3/nbg/nbg_kernel_bridge.ML");

structure HigherOrderAssistantMain =
struct

  open NBGCompiler
  open VariantBridge

  open NBGKernelBridge

  fun run () : unit =
    let
      val _ = print "======================================================================\n"
      val _ = print ("[" ^ nameMKTD3 ^ "-system SESSION]\n")
      val _ = print "  Core: Propositions-as-Types (Pi, Sigma, Arrow, Product, Sum)\n"
      val _ = print "  Primary Kernel: DependentTypeChecker.check (program/mktd3/library/verified_theorems.ML)\n"
      val _ = print "  Surface & Bridge Checker: NBGCompiler.typeCheck (.mktd3 + VariantBridge)\n"
      val _ = print ("  Bridge: translation of statements to " ^ nameMKTD1 ^ " (Stmt, Enc, ProofsOf)\n")
      val _ = print "======================================================================\n\n"

      (* 1. Verify DependentTypeChecker index (VerifiedTheorems) *)
      val depCount = List.length VerifiedTheorems.allTheorems
      val _ = print ("[PASS] Loaded " ^ Int.toString depCount ^
                     (" " ^ nameMKTD3 ^ " theorem records (each type-checked at load time by VerifiedTheorems / DependentTypeChecker.check).\n"))

      (* 2. Compile & Verify Enriched ProofsOf(<| phi |>) Surface File *)
      (* [WHY] Use the same checkout selection as the module loader above: a
         repository-root invocation must not read examples from another checkout. *)
      val surfacePath =
        if OS.FileSys.access ("program/mktd3/kernel/dependent_syntax.ML", []) then
          "program/mktd3/examples/verified_proofs_of.mktd3"
        else
          "/botworkspace/set_theory_prover/program/mktd3/examples/verified_proofs_of.mktd3"
      val (surfaceOk, surfaceCrossOk) =
        case NBGSurfaceCompiler.compileFile surfacePath of
          NBGSurfaceCompiler.SurfaceCompileSuccess { verifiedTheorems, ... } =>
            let
              val n = List.length verifiedTheorems
              val crossOk = List.all (fn r => checkNBGTypeInDependentKernel (#formula r)) verifiedTheorems
              val _ = print ("[PASS] Compiled & Kernel-Verified " ^ Int.toString n ^
                             " ProofsOf(<| phi |>) Theorems from verified_proofs_of.mktd3.\n")
              val _ = print ("       (NBGCompiler.typeCheck + DependentTypeChecker cross-check: " ^
                             (if crossOk then "PASS" else "FAIL") ^ ")\n")
            in
              (n >= 5, crossOk)
            end
        | NBGSurfaceCompiler.SurfaceCompileFailure msg =>
            (print ("[FAIL] verified_proofs_of.mktd3 compilation failed: " ^ msg ^ "\n"); (false, false))

      (* 3. Verify NBGCompiler Higher-Order Proof Programs & Bidirectional Translation *)
      val _ = print "\n----------------------------------------------------------------------\n"
      val _ = print ("Sample translation (" ^ nameMKTD3 ^ " to " ^ nameMKTD1 ^ " and back):\n")
      val _ = print "----------------------------------------------------------------------\n"
      val russellV1 = translateExprV2ToV1Anatomy "russell_proper" NBG_Predicative [] proofRussellProper
      val (v2Name, v2Ty, _, roundTripOk) = translateAnatomyV1ToV2 russellV1
      val _ = print (("  [" ^ nameMKTD3 ^ " Type] ") ^ v2Name ^ " : " ^ typeToString v2Ty ^ "\n")
      val _ = print (("  [" ^ nameMKTD3 ^ " Proof] ") ^ exprToString proofRussellProper ^ "\n")
      val _ = print (("  [Translated " ^ nameMKTD1 ^ " 7-Part Anatomy]:\n"))
      val _ = List.app (fn l => print ("    " ^ l ^ "\n")) (renderV1Anatomy defaultDisplayConfig russellV1)
      val _ = print ("  [Round-Trip V1 -> V2 Kernel Re-Verification]: " ^ (if roundTripOk then "PASS" else "FAIL") ^ "\n\n")

      val (passed, total, allOk) = verifyAllBridgedTheorems ()
      val bridgedAnatomies = buildAllBridgedTheorems ()
      val bridgedCrossCount =
        List.foldl (fn (a, acc) =>
          let val (_, ty, _, _) = translateAnatomyV1ToV2 a in
            if checkNBGTypeInDependentKernel ty then acc + 1 else acc
          end) 0 bridgedAnatomies
      val bridgedCrossOk = (bridgedCrossCount = List.length bridgedAnatomies)
      val _ = print "----------------------------------------------------------------------\n"
      (* [WHY] The status word must come from the check, not be printed unconditionally. *)
      val _ = print ((if allOk then "[PASS] " else "[FAIL] ") ^ "Checked " ^ Int.toString passed ^ " / " ^ Int.toString total ^
                     (" " ^ nameMKTD3 ^ " proof programs through the " ^ nameMKTD1 ^ " bridge (NBGCompiler.typeCheck).\n"))
      val _ = print ((if bridgedCrossOk then "[PASS] " else "[FAIL] ") ^ "Cross-checked " ^
                     Int.toString bridgedCrossCount ^ " / " ^ Int.toString (List.length bridgedAnatomies) ^
                     " NBGCompiler bridged theorem types as well-formed TProp in DependentTypeChecker.\n")
      val surfaceDeclarations = NBGSurfaceCompiler.extractCheckedTheorems surfacePath
      val elabResults =
        List.map (fn (n, l, p) => (n, elaborateAndCheck (n, l, p))) bridgedProofPrograms @
        elaborateDeclarations surfaceDeclarations
      val elabOk = List.length (List.filter (fn (_, r) => r = NONE) elabResults)
      val elabAllOk = (elabOk = List.length elabResults)
      val _ = print ((if elabAllOk then "[PASS] " else "[FAIL] ") ^ "Elaborated into DependentSyntax and checked by DependentTypeChecker: " ^
                     Int.toString elabOk ^ " / " ^ Int.toString (List.length elabResults) ^
                     " .mktd3 and bridged proofs (#8096 step 1).\n")
      val _ = List.app (fn (n, SOME m) => print ("       not yet: " ^ n ^ ": " ^
                                                  m ^ "\n")
                         | _ => ()) elabResults
      val _ = print "======================================================================\n"
    in
      if elabAllOk andalso allOk andalso surfaceOk andalso surfaceCrossOk andalso bridgedCrossOk andalso roundTripOk andalso (depCount >= 80) then ()
      else raise Fail (nameMKTD3 ^ " verification failed!")
    end

end;

val _ = HigherOrderAssistantMain.run ();
