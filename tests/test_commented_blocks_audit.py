#!/usr/bin/env python3
"""Evaluate Hilbert combinators in isolation."""

import os
import unittest
import subprocess

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")


class TestCommentedBlocksAudit(unittest.TestCase):
    def test_hilbert_vs_gentzen_calculus_distinction_in_polyml(self):
        """
        Isolated evaluation: Verifies that Hilbert combinators (K=A1, S=A2) can be
        expressed in Poly/ML as terms without polluting the active sequent pedestal.
        """
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        sml_test = """
(* Minimal Hilbert Axiom terms evaluation in Poly/ML *)
datatype PropTerm = PVar of string | PImpl of PropTerm * PropTerm | PBot;

fun A1 a b = PImpl (a, PImpl (b, a));
fun A2 a b c = PImpl (PImpl (a, PImpl (b, c)), PImpl (PImpl (a, b), PImpl (a, c)));

val p = PVar "P";
val q = PVar "Q";
val k_term = A1 p q;

val _ = case k_term of
    PImpl (PVar "P", PImpl (PVar "Q", PVar "P")) => ()
  | _ => raise Fail "Hilbert A1 term mismatch";

print "[HILBERT ISOLATED HARNESS: PASS]\\n";
OS.Process.exit OS.Process.success;
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", sml_test],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("[HILBERT ISOLATED HARNESS: PASS]", proc.stdout)


if __name__ == "__main__":
    unittest.main()
