#!/usr/bin/env python3
r"""
tests/test_dunaev_pairs_algebra.py: MKTD3 Dunaev-pair library checks (ticket 617: Cartesian
product, converse, pair congruence) and the Russell proper-class theorem.
The Dunaev pair itself is entry def_dunaev_ordered_pair; its projections are the pedestal theorems thm_dunaev_first_projection and thm_dunaev_second_projection.
"""

import os
import unittest
import subprocess

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TOOLS_DIR = os.path.join(REPO_DIR, "tools")


class TestDOPairsAlgebra(unittest.TestCase):
    def test_ticket_617_dunaev_cartesian_and_congruence(self):
        """Verifies Ticket 617: Dunaev Cartesian Product, Converse, and Pair Congruence in ProofExpressions."""
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        sml_script = """
PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML"; PolyML.use "mktd3/surface/proof_expressions.ML";
PolyML.use "mktd3/surface/proof_expression_tactics.ML";

open ProofExpressions;
open ProofExpressionTactics;

val cart = mkDunaevCartesian (FVar "A", FVar "B");
val conv = mkConverseRel (FVar "R");

(* Class comprehension MUST use ClassSort variables, never SetSort *)
val _ = case cart of
    CKappa (_, TSigma (_, ClassSort, TSigma (_, ClassSort, _))) => ()
  | _ => raise Fail "Cartesian must use ClassSort variables in comprehension!";
val _ = case conv of
    CKappa (_, TSigma (_, ClassSort, TSigma (_, ClassSort, _))) => ()
  | _ => raise Fail "Converse must use ClassSort variables in comprehension!";

val ty = typeCheck [] proofDOPairCongruence;
val _ = case ty of
    TPi ("A1", ClassSort, _) => ()
  | _ => raise Fail ("proofDOPairCongruence unexpected type: " ^ typeToString ty);

print "[TICKET 617 PASSED]\\n";
OS.Process.exit OS.Process.success;
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_script],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100,
            cwd=os.path.join(REPO_DIR, "program"),
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("[TICKET 617 PASSED]", proc.stdout)

    def test_session5_russell_paradox_proper_class_theorem(self):
        """Verifies Session 5 Milestone: Autonomous formal proof of Russell's non-set paradox in NBG."""
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        sml_script = """
PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML"; PolyML.use "mktd3/surface/proof_expressions.ML";
open ProofExpressions;

val ty = typeCheck [] proofRussellProper;
val _ = case ty of
    TPi ("r", ClassSort, TArrow (TEq (FVar "r", _), TArrow (TSet (FVar "r"), TBottom))) => ()
  | _ => raise Fail ("proofRussellProper unexpected type: " ^ typeToString ty);

print "[SESSION 5 RUSSELL THEOREM VERIFIED IN POLY/ML]\\n";
OS.Process.exit OS.Process.success;
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_script],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100,
            cwd=os.path.join(REPO_DIR, "program"),
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("[SESSION 5 RUSSELL THEOREM VERIFIED IN POLY/ML]", proc.stdout)





if __name__ == "__main__":
    unittest.main()
