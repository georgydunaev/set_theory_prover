#!/usr/bin/env python3
"""
tests/test_dedukti_validator.py — Unit tests for Dedukti/Lambdapi export & validator (TKT-023).
"""

import os
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if REPO_DIR not in sys.path:
    sys.path.insert(0, REPO_DIR)

from tools.validate_dedukti_export import (
    validate_lp_content,
    validate_lp_file,
)


class TestDeduktiExportValidator(unittest.TestCase):
    def test_obelisk_theorems_lp_is_valid_and_complete(self):
        lp_path = os.path.join(REPO_DIR, "export", "obelisk_theorems.lp")
        res = validate_lp_file(lp_path)
        self.assertTrue(res["valid"], f"Validation errors in obelisk_theorems.lp: {res['errors']}")
        self.assertGreaterEqual(res["symbol_count"], 80)
        self.assertGreaterEqual(res["def_count"], 87)  # 75 MK + 12 Ordinal theorems

    def test_nbg_compiler_certificates_lp_is_valid(self):
        for fname, min_defs in (("nbg_propositions_as_types.lp", 20), ("nbg_advanced_theorems.lp", 5)):
            lp_path = os.path.join(REPO_DIR, "export", fname)
            res = validate_lp_file(lp_path)
            self.assertTrue(
                res["valid"], f"Validation errors in {fname}: {res['errors']}"
            )
            self.assertGreaterEqual(res["symbol_count"], 15)
            self.assertGreaterEqual(res["def_count"], min_defs)

    def test_detects_duplicate_symbols_and_undeclared_identifiers(self):
        bad_lp = """
        symbol Prop : TYPE;
        symbol Class : TYPE;
        symbol Prop : TYPE;
        def bad_thm : Prop := undeclared_axiom;
        """
        res = validate_lp_content(bad_lp, source_name="bad.lp")
        self.assertFalse(res["valid"])
        joined = "\n".join(res["errors"])
        self.assertIn("Duplicate declaration of 'Prop'", joined)
        self.assertIn("Undeclared identifier 'undeclared_axiom'", joined)

    def test_detects_unbalanced_parentheses_and_arity_mismatch(self):
        bad_arity_lp = """
        symbol Prop : TYPE;
        symbol Class : TYPE;
        symbol Set : TYPE;
        def broken : Prop := (Prop;
        """
        res = validate_lp_content(bad_arity_lp, source_name="bad_arity.lp")
        self.assertFalse(res["valid"])
        joined = "\n".join(res["errors"])
        self.assertIn("Unclosed parentheses", joined)
        self.assertIn("Arity mismatch for 'Set'", joined)


if __name__ == "__main__":
    unittest.main()
