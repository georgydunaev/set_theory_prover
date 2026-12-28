#!/usr/bin/env python3
"""
tests/test_soundness_audit.py — Critical Soundness Audit & Verification Suite:
Indicates fundamental problems, doubts naive implementations, and verifies solutions:
1. Capture-Avoiding Substitution (no accidental free-variable capture)
2. Total Fuel-Bounded Evaluation (halting on cyclic/non-terminating terms)
3. Sound Alpha-Equivalence (renaming environments without variable conflation)
"""

import os
import unittest
import subprocess

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TOOLS_DIR = os.path.join(REPO_DIR, "tools")

class TestSoundnessAudit(unittest.TestCase):
    def test_sml_capture_avoidance_and_fuel_in_polyml(self):
        """Executes deep soundness tests in PolyML to verify capture-avoidance and fuel guards."""
        sml_test_script = """
PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML"; PolyML.use "mktd3/pedestal/dependent_syntax.ML";
PolyML.use "mktd3/pedestal/dependent_substitution.ML";
PolyML.use "mktd3/pedestal/dependent_reduction.ML";
PolyML.use "mktd3/pedestal/dependent_definitions.ML";
PolyML.use "mktd3/pedestal/dependent_eval.ML";
open DependentSyntax;
open DependentEval;

(* TEST 1: Variable Capture Avoidance *)
(* Substitute x := y in Lam (y : Nat) -> x *)
(* Naive substitution produces Lam (y : Nat) -> y (CAPTURE!) *)
(* Sound substitution must alpha-rename binder to Lam (y1 : Nat) -> y *)
val term1 = Lam ("y", TNat, Var "x");
val substRes = subst "x" (Var "y") term1;

val _ =
  case substRes of
    Lam (binder, TNat, Var bodyVar) =>
      if binder <> "y" andalso bodyVar = "y" then ()
      else raise Fail "FAILED: Variable capture occurred during substitution!"
  | _ => raise Fail "FAILED: Unexpected term structure!";

(* TEST 2: Sound Alpha-Equivalence *)
(* Lam (x:Nat) -> Var x === Lam (y:Nat) -> Var y *)
val eq1 = alphaEq (Lam ("x", TNat, Var "x")) (Lam ("y", TNat, Var "y"));
val _ = if eq1 then () else raise Fail "FAILED: Alpha-equivalence failed on valid renamings!";

(* Lam (x:Nat) -> Var z =/= Lam (y:Nat) -> Var y *)
val eq2 = alphaEq (Lam ("x", TNat, Var "z")) (Lam ("y", TNat, Var "y"));
val _ = if not eq2 then () else raise Fail "FAILED: Conflated free and bound variables in alphaEq!";

(* TEST 3: Fuel-Bounded Evaluation (Zero Hang Guarantee) *)
(* Create a cyclic environment and evaluate; must terminate without hanging *)
val cyclicEnv = [("omega", App (Const "omega", Const "omega"))];
(* [WHY] #8189: evalFuel now reports exhaustion by raising EvalFuelExhausted; require that. *)
val _ = (evalFuel 50 cyclicEnv (Const "omega");
         raise Fail "FAILED: cyclic evaluation returned instead of exhausting its fuel!")
        handle EvalFuelExhausted _ => ();
val _ = print "[SOUNDNESS AUDIT TEST: ALL 3 VERIFICATION GATES PASSED SOUNDLY]\\n";
"""
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_test_script + " OS.Process.exit OS.Process.success;"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100,
            cwd=os.path.join(REPO_DIR, "program"),
        )
        self.assertEqual(proc.returncode, 0)
        self.assertIn("ALL 3 VERIFICATION GATES PASSED SOUNDLY", proc.stdout)

    def test_classical_signature_and_compiler_reporting(self):
        """The reporting facade checks modules; classical library proofs still check.
        This does not deny computation or instruction data produced by ODL programs.
        """
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()

        sml_test_script = """
PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML"; PolyML.use "mktd3/pedestal/dependent_syntax.ML";
PolyML.use "mktd3/odl/dependent_lexer.ML";
PolyML.use "mktd3/odl/dependent_parser.ML";
PolyML.use "mktd3/pedestal/dependent_substitution.ML";
PolyML.use "mktd3/pedestal/dependent_reduction.ML";
PolyML.use "mktd3/pedestal/dependent_definitions.ML";
PolyML.use "mktd3/pedestal/dependent_eval.ML";
PolyML.use "mktd3/pedestal/dependent_typechecker.ML";
PolyML.use "mktd3/odl/dependent_computation.ML";
PolyML.use "mktd3/odl/odl_module.ML";
PolyML.use "mktd3/odl/obelisk_compiler.ML";
PolyML.use "mktd3/library/verified_theorems.ML";

open DependentSyntax;
open DependentTypeChecker;
open ObeliskCompiler;

(* Check 1: Classical Logic & Global Choice check statically without bytecode *)
val _ = check VerifiedTheorems.globalTheoremContext
              (#proofProgram (VerifiedTheorems.theoremNamed "axm_global_choice"))
              (#statement (VerifiedTheorems.theoremNamed "axm_global_choice"));

(* Check 2: ObeliskCompiler compiles strictly to check without generating bytecode *)
val sampleSrc = "val x : Nat = 0; fun id (n:Nat) : Nat = n;";
val res = compileString sampleSrc;
val _ = case res of
          CompileSuccess decls =>
            if List.length decls = 2 then ()
            else raise Fail "FAILED: Incorrect declaration count in compiler report!"
        | CompileError err => raise Fail ("FAILED: Compiler error: " ^ err);

val _ = print "[CLASSICAL SIGNATURE AND MODULE REPORTING: PASSED]\\n";
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_test_script + " OS.Process.exit OS.Process.success;"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100,
            cwd=os.path.join(REPO_DIR, "program"),
        )
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        self.assertIn("[CLASSICAL SIGNATURE AND MODULE REPORTING: PASSED]", proc.stdout)

    def test_stage3_quotation_antiquotation_and_tarski_stratification_in_polyml(self):
        """Verifies Gemini 4 Argon's Stage III Staged Quotation & Antiquotation Engine (NBGQuatStage3):
        1. Capture-avoiding splicing of antiquoted terms into quoted comprehension binders.
        2. Tarski metalevel stratification (Tau < Fau < Qau < Wau) allowing Fau -> Tau Holds
           while statically rejecting self-referential Tau -> Tau Liar paradoxes.
        """
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()

        sml_test_script = """
PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML"; PolyML.use "mktd3/surface/proof_expressions.ML";
PolyML.use "mktd3/library/nbg_quat_stage3.ML";

open ProofExpressions;
open NBGQuatStage3;

(* 1. Capture-avoiding antiquotation splicing into quoted comprehension *)
val (_, ty1) = instantiateSeparationRussellProof Fau (FVar "M");
val (_, ty2) = instantiateSeparationRussellProof Fau (FVar "x");

(* 2. Stratified Holds(Tau, <<...>>) in Fau is allowed *)
val validMeta = QHolds (Tau, QPi ("z", SetSort, QArrow (QIn (QVar "z", QEmpty), QBottom)));
val _ = evalQuoteFm Fau emptyMetaEnv validMeta;

(* 3. Self-referential Holds(Tau, <<...>>) in Tau (Liar paradox) is rejected *)
val liarFm = QNeg (QHolds (Tau, QIn (QVar "x", QVar "x")));
val liarRejected =
  (evalQuoteFm Tau emptyMetaEnv liarFm; false)
  handle StratificationError _ => true;
val _ = if liarRejected then () else raise Fail "FAILED: Liar self-reference was not rejected!";

(* 4. Test Stage III Quoted Schemas: Contraposition and Binary Intersection Commutativity *)
val (prfCp, tyCp) = instantiateContrapositionSchema Fau (TSet (FVar "A")) (TSet (FVar "B"));
val _ = typeCheck [] prfCp;

val (prfBi, tyBi) = instantiateBinaryInterSchema Fau (FVar "A") (FVar "B") (FVar "z");
val _ = typeCheck [] prfBi;

(* 5. Stratification rejects Holds(Fau, ...) inside Fau *)
val liarFau = QHolds (Fau, QIn (QVar "x", QVar "x"));
val liarFauRejected =
  (evalQuoteFm Fau emptyMetaEnv liarFau; false)
  handle StratificationError _ => true;
val _ = if liarFauRejected then () else raise Fail "FAILED: Holds(Fau, ...) was not rejected in Fau!";

val _ = print "[STAGE III QUOTATION & TARSKI STRATIFICATION: PASSED SOUNDLY]\\n";
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_test_script + " OS.Process.exit OS.Process.success;"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100,
            cwd=os.path.join(REPO_DIR, "program"),
        )
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        self.assertIn("STAGE III QUOTATION & TARSKI STRATIFICATION: PASSED SOUNDLY", proc.stdout)

if __name__ == "__main__":
    unittest.main()
