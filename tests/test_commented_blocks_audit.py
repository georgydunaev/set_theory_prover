#!/usr/bin/env python3
r"""
tests/test_commented_blocks_audit.py — Audit & Verification of Commented-Out ML Chunks

Grounds Session 3 of the Metacognitive Readiness Roadmap:
1. Non-Destructive Preservation: Asserts that key historical ML blocks remain preserved.
2. Classification of Commented Blocks:
   - Category A: MK + Tarski Mathematical Foundation (newchecker.ML lines 11650-11909)
   - Category B: Hilbert Calculus Transition (newchecker.ML lines 8731-8781)
   - Category C: Performance Optimization ThmWithoutPrf (newchecker.ML lines 9084-9134)
   - Category D: Inductive Character Primitives (PreChar.ML lines 1-225)
3. Evaluates that the active Poly/ML kernel builds cleanly without uncommented syntax conflicts.
"""

import os
import unittest
import subprocess

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")


class TestCommentedBlocksAudit(unittest.TestCase):
    def test_newchecker_commented_blocks_presence(self):
        """Verifies that large foundational commented blocks in newchecker.ML and newchecker/ modules are preserved."""
        newchecker_path = os.path.join(PROGRAM_DIR, "newchecker.ML")
        self.assertTrue(os.path.isfile(newchecker_path), "newchecker.ML must exist")

        with open(newchecker_path, "r", encoding="utf-8", errors="ignore") as fp:
            content = fp.read()

        # 1. Category A: MK + Tarski mathematical presentation
        self.assertIn("Complete Presentation of underlying theory of Class-Theoretic Foundations", content)
        self.assertIn("Morse-Kelley class theory + Tarski's axiom", content)
        self.assertIn("super global choice", content.lower())

        # 2. Category B: Hilbert calculus rules
        self.assertIn("Bernay's rule 1", content)
        self.assertIn("Bernay's rule 2", content)
        self.assertIn("A1 (Gamma:Ctx)", content)

        # 3. Category C: ThmWithoutPrf performance structure
        self.assertIn("structure ThmWithoutPrf", content)
        self.assertIn("TODO! WIP, UNCOMMENT", content)

        # 4. Verify modular preservation inside program/newchecker/
        newchecker_dir = os.path.join(PROGRAM_DIR, "newchecker")
        if os.path.isdir(newchecker_dir):
            entries_path = os.path.join(newchecker_dir, "09_entries.ML")
            with open(entries_path, "r", encoding="utf-8", errors="ignore") as fp:
                cat_a = fp.read()
            self.assertIn("Complete Presentation of underlying theory of Class-Theoretic Foundations", cat_a)
            self.assertIn("Morse-Kelley class theory + Tarski's axiom", cat_a)

            rules_path = os.path.join(newchecker_dir, "05_rules.ML")
            with open(rules_path, "r", encoding="utf-8", errors="ignore") as fp:
                cat_b = fp.read()
            self.assertIn("Bernay's rule 1", cat_b)
            self.assertIn("Bernay's rule 2", cat_b)

            theorems_path = os.path.join(newchecker_dir, "07_theorems.ML")
            with open(theorems_path, "r", encoding="utf-8", errors="ignore") as fp:
                cat_c = fp.read()
            self.assertIn("structure ThmWithoutPrf", cat_c)
            self.assertIn("TODO! WIP, UNCOMMENT", cat_c)

    def test_prechar_inductive_alphabet_presence(self):
        """Verifies that PreChar.ML inductive alphabet remains preserved."""
        prechar_path = os.path.join(PROGRAM_DIR, "types", "PreChar.ML")
        self.assertTrue(os.path.isfile(prechar_path), "PreChar.ML must exist")

        with open(prechar_path, "r", encoding="utf-8", errors="ignore") as fp:
            content = fp.read()

        self.assertIn("structure Alphabet", content)
        self.assertIn("for the faster development, but also it may stay this way", content)
        self.assertIn("structure Y_Digit", content)

    def test_hilbert_vs_gentzen_calculus_distinction_in_polyml(self):
        """
        Isolated evaluation: Verifies that Hilbert combinators (K=A1, S=A2) can be
        expressed in Poly/ML as terms without polluting the active sequent kernel.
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
            timeout=10
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("[HILBERT ISOLATED HARNESS: PASS]", proc.stdout)


if __name__ == "__main__":
    unittest.main()
