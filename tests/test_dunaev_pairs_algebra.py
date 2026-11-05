#!/usr/bin/env python3
r"""
tests/test_dunaev_pairs_algebra.py — Algebraic & Rank Verification for Dunaev Tagged Pairs

Verifies in Native Poly/ML 5.7.1:
1. Minimal Rank Elevation: rank([A, B]_D) = 1 + max(rank A, rank B)
   (Contrasting Kuratowski pairs which spuriously inflate rank by +2)
2. Algebraic Projections: fst([A, B]_D) = A, snd([A, B]_D) = B, proj_i(k-tuple)
3. Structural Injectivity: pairEq([A1, B1]_D, [A2, B2]_D) <=> A1 = A2 /\ B1 = B2
4. Non-Emptiness on Empty Sets: [{}, {}]_D has rank 1 > 0
"""

import os
import unittest
import subprocess

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TOOLS_DIR = os.path.join(REPO_DIR, "tools")


class TestDunaevPairsAlgebra(unittest.TestCase):
    def test_dunaev_pairs_rank_and_projections_in_polyml(self):
        sml_test = """
PolyML.use "/botworkspace/set_theory_prover/program/dunaev_pairs.ML";
open DunaevPairs;

(* 1. Test Base Ranks *)
val _ = if rank EmptySet = 0 then () else raise Fail "EmptySet rank != 0";
val _ = if rank (SVar "x") = 1 then () else raise Fail "SVar rank != 1";

(* 2. Test Minimal Rank Growth (+1 vs Kuratowski +2) *)
val p0 = TaggedPair (TagPair, EmptySet, EmptySet);
val _ = if rank p0 = 1 then () else raise Fail "Pair of empty sets rank != 1";

val p1 = TaggedPair (TagPair, p0, EmptySet);
val _ = if rank p1 = 2 then () else raise Fail "Nested pair rank != 2";

(* 3. Test Projections *)
val a = SVar "alpha";
val b = SVar "beta";
val pairAB = TaggedPair (TagPair, a, b);

val _ = if fst pairAB = a then () else raise Fail "fst projection failed";
val _ = if snd pairAB = b then () else raise Fail "snd projection failed";
val _ = if proj pairAB 0 = a then () else raise Fail "proj 0 failed";
val _ = if proj pairAB 1 = b then () else raise Fail "proj 1 failed";

(* 4. Test K-Tuples (Triples) *)
val c = SVar "gamma";
val triple = TaggedTuple (TagTriple, [a, b, c]);
val _ = if rank triple = 2 then () else raise Fail "Triple rank != 2";
val _ = if proj triple 0 = a then () else raise Fail "Triple proj 0 failed";
val _ = if proj triple 1 = b then () else raise Fail "Triple proj 1 failed";
val _ = if proj triple 2 = c then () else raise Fail "Triple proj 2 failed";

(* 5. Test Structural Injectivity *)
val pairAB2 = TaggedPair (TagPair, a, b);
val pairAC = TaggedPair (TagPair, a, c);

val _ = if pairEq (pairAB, pairAB2) then () else raise Fail "pairEq reflexive failed";
val _ = if not (pairEq (pairAB, pairAC)) then () else raise Fail "pairEq sound rejection failed";

print "[DUNAEV PAIRS ALGEBRA: ALL 5 GATES PASSED]\\n";
"""
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_test + " OS.Process.exit OS.Process.success;"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("ALL 5 GATES PASSED", proc.stdout)

    def test_dunaev_tagged_pairs_kernel_proofs_in_polyml(self):
        """Verifies the constructive Obelisk kernel derivations in dunaev_tagged_pairs_proof.ML."""
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        sml_script = """
PolyML.use "/botworkspace/set_theory_prover/program/dependent_syntax.ML";
PolyML.use "/botworkspace/set_theory_prover/program/dependent_eval.ML";
PolyML.use "/botworkspace/set_theory_prover/program/dependent_typechecker.ML";
PolyML.use "/botworkspace/set_theory_prover/program/dunaev_tagged_pairs_proof.ML";
DunaevTaggedPairProofs.runVerification ();
OS.Process.exit OS.Process.success;
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_script],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10
        )
        self.assertEqual(proc.returncode, 0, f"PolyML kernel proof check failed:\nSTDOUT: {proc.stdout}\nSTDERR: {proc.stderr}")
        self.assertIn("Dunaev Tagged Pair Theorems Formally Verified", proc.stdout)

    def test_ticket_617_dunaev_cartesian_and_congruence(self):
        """Verifies Ticket 617: Dunaev Cartesian Product, Converse, and Pair Congruence in NBGCompiler."""
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        sml_script = """
PolyML.use "/botworkspace/set_theory_prover/program/nbg_compiler.ML";
PolyML.use "/botworkspace/set_theory_prover/program/nbg_tactics.ML";

open NBGCompiler;
open NBGTactics;

val cart = mkDunaevCartesian (FVar "A", FVar "B");
val conv = mkConverseRel (FVar "R");

(* Class comprehension MUST use ClassSort variables, never SetSort *)
val _ = case cart of
    CKappa (_, TSigma (_, ClassSort, TSigma (_, ClassSort, _))) => ()
  | _ => raise Fail "Cartesian must use ClassSort variables in comprehension!";
val _ = case conv of
    CKappa (_, TSigma (_, ClassSort, TSigma (_, ClassSort, _))) => ()
  | _ => raise Fail "Converse must use ClassSort variables in comprehension!";

val ty = typeCheck [] proofDunaevPairCongruence;
val _ = case ty of
    TPi ("A1", ClassSort, _) => ()
  | _ => raise Fail ("proofDunaevPairCongruence unexpected type: " ^ typeToString ty);

print "[TICKET 617 PASSED]\\n";
OS.Process.exit OS.Process.success;
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_script],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10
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
PolyML.use "/botworkspace/set_theory_prover/program/nbg_compiler.ML";
open NBGCompiler;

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
            timeout=10
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("[SESSION 5 RUSSELL THEOREM VERIFIED IN POLY/ML]", proc.stdout)





if __name__ == "__main__":
    unittest.main()
