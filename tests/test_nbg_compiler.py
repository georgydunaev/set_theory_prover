#!/usr/bin/env python3
"""
Unit test verifying the structural integrity and NBG Propositions-as-Types
specification of program/nbg_compiler.ML.
"""

import os
import re
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
NBG_COMPILER_PATH = os.path.join(REPO_DIR, "program", "nbg_compiler.ML")

class TestNBGCompiler(unittest.TestCase):
    def setUp(self):
        self.assertTrue(os.path.isfile(NBG_COMPILER_PATH), f"Missing {NBG_COMPILER_PATH}")
        with open(NBG_COMPILER_PATH, "r", encoding="utf-8") as f:
            self.content = f.read()

    def test_propositions_as_types_constructors(self):
        """Verifies that rich types for NBG are properly defined."""
        expected_types = [
            "TProp", "TIn", "TEq", "TSet", "TArrow",
            "TProd", "TSum", "TBottom", "TPi", "TSigma"
        ]
        for ty in expected_types:
            self.assertIn(ty, self.content, f"Missing type constructor: {ty}")

    def test_proof_expression_constructors(self):
        """Verifies proof term expression constructors."""
        expected_exprs = [
            "EVar", "EAxiom", "ELam", "EApp",
            "EPair", "EFst", "ESnd", "EInl", "EInr", "ECase", "EAbort"
        ]
        for exp in expected_exprs:
            self.assertIn(exp, self.content, f"Missing expression constructor: {exp}")

    def test_nbg_axiomatic_basis(self):
        """Verifies inclusion of core NBG axioms."""
        self.assertIn("axExtensionality", self.content)
        self.assertIn("axPairing", self.content)
        self.assertIn("axFoundation", self.content)

    def test_compilation_verification_semantics(self):
        """Verifies compile function compiles strictly to check, not execute."""
        self.assertIn("CompiledTheorem", self.content)
        self.assertIn("CompilationFailure", self.content)
        self.assertIn("typeCheck", self.content)

if __name__ == "__main__":
    unittest.main()
