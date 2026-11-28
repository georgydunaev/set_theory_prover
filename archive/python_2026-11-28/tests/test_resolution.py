#!/usr/bin/env python3
"""
set_theory_prover/tests/test_resolution.py — Unit test suite for resolution engine
Verifies correctness, refutation soundness, and contradiction detection
across both Python prototype and native Standard ML engine (resolution_prover.ML).
"""

import os
import subprocess
import sys
import unittest
from pathlib import Path

# Add tools to sys.path
REPO_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_DIR / "tools"))
from resolution_prover import prove_by_resolution

class TestResolution(unittest.TestCase):

    def test_modus_ponens(self):
        # (P -> Q) & P => Q
        # Negated: (~P | Q) & P & ~Q
        clauses = [{"~P", "Q"}, {"P"}, {"~Q"}]
        proved, steps = prove_by_resolution(clauses)
        self.assertTrue(proved, "Modus Ponens refutation failed")
        self.assertGreater(len(steps), 0)

    def test_transitivity(self):
        # (A -> B) & (B -> C) & A & ~C => Contradiction
        clauses = [{"~A", "B"}, {"~B", "C"}, {"A"}, {"~C"}]
        proved, steps = prove_by_resolution(clauses)
        self.assertTrue(proved, "Transitivity refutation failed")
        self.assertGreater(len(steps), 0)

    def test_satisfiable_no_refutation(self):
        # P & Q (satisfiable, cannot derive empty clause)
        clauses = [{"P"}, {"Q"}]
        proved, _ = prove_by_resolution(clauses)
        self.assertFalse(proved, "Satisfiable formula incorrectly refuted")

    def test_sml_native_resolution_prover(self):
        """Verifies native Standard ML resolution prover (program/resolution_prover.ML) under Poly/ML."""
        sml_path = REPO_DIR / "program" / "resolution_prover.ML"
        self.assertTrue(sml_path.exists(), f"File {sml_path} does not exist")
        eval_expr = 'val ok = ResolutionProver.runSelfTest (); val _ = if ok then print "SML_RES_OK\\n" else (print "SML_RES_FAIL\\n"; OS.Process.exit OS.Process.failure);'
        proc = subprocess.run(
            ["poly", "-q", "--use", str(sml_path), "--eval", eval_expr],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            cwd=str(REPO_DIR / "program"),
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("SML_RES_OK", proc.stdout)

if __name__ == "__main__":
    unittest.main()
