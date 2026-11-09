#!/usr/bin/env python3
"""
Unit tests for TPTP CNF Translator.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
from first_order_unification import Var, Const, Fn
from clause_subsumption import Literal, Clause
from tptp_cnf_translator import clause_to_tptp, parse_tptp_cnf_line, term_to_tptp, literal_to_tptp

class TestTPTPTranslator(unittest.TestCase):
    def test_term_to_tptp(self):
        self.assertEqual(term_to_tptp(Var("x")), "X")
        self.assertEqual(term_to_tptp(Const("c")), "c")
        self.assertEqual(term_to_tptp(Fn("f", [Var("x"), Const("c")])), "f(X, c)")

    def test_literal_to_tptp(self):
        lit_pos = Literal("p", [Var("x")])
        lit_neg = Literal("q", [Const("a")], positive=False)
        self.assertEqual(literal_to_tptp(lit_pos), "p(X)")
        self.assertEqual(literal_to_tptp(lit_neg), "~q(a)")

    def test_clause_to_tptp(self):
        cl = Clause([Literal("p", [Var("x")]), Literal("q", [Const("a")], positive=False)])
        tptp_str = clause_to_tptp(cl, name="c1", role="axiom")
        self.assertEqual(tptp_str, "cnf(c1, axiom, (p(X) | ~q(a))).")

    def test_parse_tptp_line(self):
        line = "cnf(clause_1, hypothesis, (p(X) | ~q(a)))."
        res = parse_tptp_cnf_line(line)
        self.assertIsNotNone(res)
        name, role, clause = res
        self.assertEqual(name, "clause_1")
        self.assertEqual(role, "hypothesis")
        self.assertEqual(len(clause.literals), 2)
        self.assertEqual(clause.literals[0].predicate, "p")
        self.assertTrue(clause.literals[0].positive)
        self.assertEqual(clause.literals[1].predicate, "q")
        self.assertFalse(clause.literals[1].positive)

    def test_empty_clause_tptp(self):
        empty = Clause([])
        tptp_str = clause_to_tptp(empty, name="refutation", role="negated_conjecture")
        self.assertEqual(tptp_str, "cnf(refutation, negated_conjecture, ($false)).")
        
        parsed = parse_tptp_cnf_line("cnf(c_empty, plain, ($false)).")
        self.assertIsNotNone(parsed)
        self.assertEqual(len(parsed[2].literals), 0)

    def test_sml_native_tptp_translator(self):
        """Verifies native Standard ML TPTP translator (program/tptp_translator.ML) under Poly/ML."""
        import subprocess
        repo_dir = Path(__file__).resolve().parent.parent
        sml_path = repo_dir / "program" / "tptp_translator.ML"
        unif_path = repo_dir / "program" / "unification.ML"
        sub_path = repo_dir / "program" / "subsumption.ML"
        eval_expr = 'val ok = TPTPTranslator.runSelfTest (); val _ = if ok then print "SML_TPTP_OK\\n" else (print "SML_TPTP_FAIL\\n"; OS.Process.exit OS.Process.failure);'
        proc = subprocess.run(
            ["poly", "-q", "--use", str(unif_path), "--use", str(sub_path), "--use", str(sml_path), "--eval", eval_expr],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            cwd=str(repo_dir / "program"),
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed: {proc.stderr}")
        self.assertIn("SML_TPTP_OK", proc.stdout)

if __name__ == "__main__":
    unittest.main()
