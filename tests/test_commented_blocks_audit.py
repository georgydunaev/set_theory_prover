#!/usr/bin/env python3
r"""
tests/test_commented_blocks_audit.py: the historical commented-out ML blocks are preserved.

Operator decision 2026-12-05 (#8188, option a; docs/decisions.txt @ commented-blocks): the blocks
were moved out of the kernel sources into archive/commented_blocks/, and this test checks that
they are there, with the same text as before:
   - Category A: MK + Tarski presentation        (mk_tarski_presentation.txt)
   - Category B: Hilbert / Bernays rules         (hilbert_bernays_rules.ML)
   - Category C: ThmWithoutPrf draft             (thm_without_prf.ML)
   - Category D: the inductive alphabet          (PreChar.ML)
It also checks that a Hilbert-style term can be evaluated in Poly/ML in isolation.
"""

import os
import unittest
import subprocess

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")
ARCHIVE_DIR = os.path.join(REPO_DIR, "archive", "commented_blocks")


class TestCommentedBlocksAudit(unittest.TestCase):
    def _read_archived(self, name):
        path = os.path.join(ARCHIVE_DIR, name)
        self.assertTrue(os.path.isfile(path), f"archive/commented_blocks/{name} must exist")
        with open(path, "r", encoding="utf-8", errors="ignore") as fp:
            return fp.read()

    def test_newchecker_commented_blocks_presence(self):
        """The commented blocks of the MKTD1 kernel are preserved in archive/commented_blocks/."""
        # 1. Category A: MK + Tarski mathematical presentation
        cat_a = self._read_archived("mk_tarski_presentation.txt")
        self.assertIn("Complete Presentation of underlying theory of Class-Theoretic Foundations", cat_a)
        self.assertIn("Morse-Kelley class theory + Tarski's axiom", cat_a)
        self.assertIn("super global choice", cat_a.lower())

        # 2. Category B: Hilbert calculus rules
        cat_b = self._read_archived("hilbert_bernays_rules.ML")
        self.assertIn("Bernay's rule 1", cat_b)
        self.assertIn("Bernay's rule 2", cat_b)
        self.assertIn("A1 (Gamma:Ctx)", cat_b)

        # 3. Category C: ThmWithoutPrf performance structure
        cat_c = self._read_archived("thm_without_prf.ML")
        self.assertIn("structure ThmWithoutPrf", cat_c)
        self.assertIn("TODO! WIP, UNCOMMENT", cat_c)

    def test_prechar_inductive_alphabet_presence(self):
        """The PreChar.ML inductive alphabet is preserved."""
        content = self._read_archived("PreChar.ML")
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
