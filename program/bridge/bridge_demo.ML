(**
  set_theory_prover/program/bridge/bridge_demo.ML
  Executable Entry Point for MKTD1: The MKTD1-prover
  with Enriched Types (Fm, Ctx, Theory, Stmt, Prf, Class, Set, Bool),
  Decoupled Operators (Enc, Dec, Emb vs <|...|> and [|...|]),
  Dual Semantics of typetheory.ML, 7-Part Option B Theorem Anatomy,
  and Architectural Hypothesis Suite (H1-H5).

  PORTABILITY: Strict 7-bit ASCII Standard ML (CakeML + Poly/ML compatible).
**)

val _ =
  if OS.FileSys.access ("program/mktd3/surface/proof_expressions.ML", []) then
    (PolyML.use "program/shared/libs/unicodedefs.ML"; PolyML.use "program/shared/libs/system_names.ML"; PolyML.use "program/mktd3/surface/proof_expressions.ML";
     PolyML.use "program/bridge/variant_bridge.ML")
  else
    (PolyML.use "/botworkspace/set_theory_prover/program/shared/libs/unicodedefs.ML"; PolyML.use "/botworkspace/set_theory_prover/program/shared/libs/system_names.ML"; PolyML.use "/botworkspace/set_theory_prover/program/mktd3/surface/proof_expressions.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/bridge/variant_bridge.ML");

structure FirstOrderAssistantMain =
struct

  open VariantBridge

  fun printLines (lines: string list) : unit =
    List.app (fn l => print ("  " ^ l ^ "\n")) lines

  fun run () : unit =
    let
      val _ = print "======================================================================\n"
      val _ = print ("[" ^ nameMKTD1 ^ "-system SESSION]\n")
      val _ = print ("  Core: " ^ nameMKTD1 ^ "-theory statements about classes + typed syntax\n")
      val _ = print "  Operators: <|...|>, [|...|] (Quotation) | Enc, Dec, Emb (Bridge)\n"
      val _ = print "======================================================================\n\n"

      (* 1. Verify Dual Semantics of typetheory.ML *)
      val dualOk = DualSemantics.verifyDualSemanticsBridge ()
      val _ =
        if dualOk then
          print ("[PASS] Dual Semantics of typetheory.ML verified:\n" ^
                 "       - Syntactic Semantics: Enc(s), ProofsOf(Enc(s)), Theorems\n" ^
                 "       - Semantic Predicate Semantics: Emb(Class)(V) = \\top, Emb(Set)(x) = Set(x)\n" ^
                 "       - Decoupling Guard: Set(Enc(s)) = true, Set([|X|]) = false (proper-class safe)\n\n")
        else
          raise Fail "Dual Semantics verification failed!"

      (* 2. Verify all 5 Architectural Hypotheses (H1-H5) *)
      val hyps = ArchitecturalHypotheses.runAllHypotheses ()
      val _ = print "----------------------------------------------------------------------\n"
      val _ = print "Architectural Hypothesis Suite (H1 - H5):\n"
      val _ = print "----------------------------------------------------------------------\n"
      val _ = List.app (fn (name, ok) =>
        print ("  [" ^ (if ok then "PASS" else "FAIL") ^ "] " ^ name ^ "\n")
      ) hyps
      val _ = print "\n"

      (* 3. Verify and display the 7 Canonical Axiom Schemata *)
      val axioms = buildAllCanonicalAxioms ()
      val _ = print "----------------------------------------------------------------------\n"
      val _ = print ("Canonical Axiom Schemata (" ^ Int.toString (List.length axioms) ^
                     " schemata: A1..A5, Extensionality, Comprehension):\n")
      val _ = print "----------------------------------------------------------------------\n"
      val _ = printLines (renderV1Anatomy defaultDisplayConfig axiomA1Anatomy)
      val _ = print "\n"

      (* 4. Print 7-Part Anatomy of Closed Theorem thm_russell_not_set *)
      val _ = print "----------------------------------------------------------------------\n"
      val _ = print "Closed Theorem thm_russell_not_set (7-Part Option B Anatomy):\n"
      val _ = print "----------------------------------------------------------------------\n"
      val _ = printLines (renderV1Anatomy defaultDisplayConfig thmRussellClosedAnatomy)
      val _ = print "\n"

      (* 5. Verify all 23 Bridged NBG/MK Theorems in MKTD1 *)
      val (passed, total, allOk) = verifyAllBridgedTheorems ()
      val _ = print ("----------------------------------------------------------------------\n")
      (* [WHY] The status word must come from the check, not be printed unconditionally. *)
      val _ = print ((if allOk then "[PASS] " else "[FAIL] ") ^ "Checked " ^ Int.toString (List.length axioms) ^
                     " canonical axiom schemata and " ^
                     Int.toString passed ^ " / " ^ Int.toString total ^
                     (" bridged NBG/MK theorems in " ^ nameMKTD1 ^ " 7-part anatomy.\n"))
      val _ = print ("======================================================================\n")
    in
      if allOk andalso ArchitecturalHypotheses.allHypothesesHold () then ()
      else raise Fail (nameMKTD1 ^ " verification failed!")
    end

end;

val _ = FirstOrderAssistantMain.run ();
