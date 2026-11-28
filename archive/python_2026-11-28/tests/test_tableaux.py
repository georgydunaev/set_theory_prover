#!/usr/bin/env python3
"""
set_theory_prover/tests/test_tableaux.py — Unit test suite for analytic tableaux engine
Verifies branch closure, refutation soundness, and sequent proof search
across both Python prototype (tableaux_prover.py) and native Standard ML engine (tableaux_prover.ML).
"""

import os
import subprocess
import sys
import unittest
from pathlib import Path

REPO_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_DIR / "tools"))
from tableaux_prover import solve_propositional

class TestTableaux(unittest.TestCase):

    def test_identity_sequent(self):
        closed, msg = solve_propositional(["A"], ["A"])
        self.assertTrue(closed, "Identity sequent A |- A failed to close")

    def test_distinct_atoms_open(self):
        closed, msg = solve_propositional(["A"], ["B"])
        self.assertFalse(closed, "Invalid sequent A |- B incorrectly closed")

    def test_sml_native_tableaux_prover(self):
        """Verifies native Standard ML analytic tableaux prover (program/tableaux_prover.ML) under Poly/ML."""
        sml_path = REPO_DIR / "program" / "tableaux_prover.ML"
        self.assertTrue(sml_path.exists(), f"File {sml_path} does not exist")
        eval_expr = 'val ok = TableauxProver.runSelfTest (); val _ = if ok then print "SML_TAB_OK\\n" else (print "SML_TAB_FAIL\\n"; OS.Process.exit OS.Process.failure);'
        proc = subprocess.run(
            ["poly", "-q", "--use", str(sml_path), "--eval", eval_expr],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            cwd=str(REPO_DIR / "program"),
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("SML_TAB_OK", proc.stdout)

if __name__ == "__main__":
    unittest.main()
