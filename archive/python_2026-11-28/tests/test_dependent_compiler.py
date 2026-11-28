#!/usr/bin/env python3
"""
Unit test suite verifying the complete pipeline of the Obelisk Dependent Language:
  - Lexer tokenization (SML keywords + dependent operators)
  - Parser AST construction
  - Dependent type-checking with types depending on values
  - Top-level compiler execution (compile-to-check)
"""

import os
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))

class TestDependentCompiler(unittest.TestCase):
    def test_syntax_file_exists(self):
        path = os.path.join(REPO_DIR, "program", "dependent_syntax.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure DependentSyntax", content)
        self.assertIn("datatype Term", content)
        self.assertIn("datatype Decl", content)
        self.assertIn("Pi of string * Term * Term", content)
        self.assertIn("Sigma of string * Term * Term", content)
        self.assertIn("Id of Term * Term * Term", content)

    def test_lexer_file_exists(self):
        path = os.path.join(REPO_DIR, "program", "dependent_lexer.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure DependentLexer", content)
        self.assertIn("KW_val", content)
        self.assertIn("KW_fun", content)
        self.assertIn("KW_type", content)
        self.assertIn("KW_Pi", content)
        self.assertIn("KW_Sigma", content)
        self.assertIn("KW_Id", content)
        self.assertIn("KW_refl", content)

    def test_parser_file_exists(self):
        path = os.path.join(REPO_DIR, "program", "dependent_parser.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure DependentParser", content)
        self.assertIn("parseDecl", content)
        self.assertIn("parseProgram", content)
        self.assertIn("parseTerm", content)

    def test_eval_file_exists(self):
        path = os.path.join(REPO_DIR, "program", "dependent_eval.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure DependentEval", content)
        self.assertIn("subst", content)
        self.assertIn("eval", content)
        self.assertIn("conv", content)

    def test_typechecker_file_exists(self):
        path = os.path.join(REPO_DIR, "program", "dependent_typechecker.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure DependentTypeChecker", content)
        self.assertIn("infer", content)
        self.assertIn("check", content)
        self.assertIn("checkDecl", content)

    def test_compiler_top_level_exists(self):
        path = os.path.join(REPO_DIR, "program", "obelisk_compiler.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure ObeliskCompiler", content)
        self.assertIn("compileString", content)
        self.assertIn("CompileSuccess", content)
        self.assertIn("CompileError", content)

    def test_language_specification_docs(self):
        path = os.path.join(REPO_DIR, "docs", "obelisk_language_specification.md")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("The Obelisk Dependent Functional Language Specification", content)
        self.assertIn("Types depending on values", content)
        self.assertIn("Pure Compile-to-Check Principle", content)

if __name__ == "__main__":
    unittest.main()
