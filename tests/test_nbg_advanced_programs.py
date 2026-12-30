#!/usr/bin/env python3
"""
Unit test suite verifying examples/nbg_advanced_theorems.mktd3.
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-631).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402

EXAMPLES_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "examples")


class TestNBGAdvancedPrograms(unittest.TestCase):
    def test_compile_advanced_theorems(self):
        nbg_library.run(self, ["mktd3/surface/proof_expression_reader.ML"], f"""
        open ProofExpressionReader;

        val filePath = "{os.path.join(EXAMPLES_DIR, 'nbg_advanced_theorems.mktd3')}";
        val res = compileSurfaceFile filePath;
        val _ = case res of
                  SurfaceCompileSuccess r =>
                    if List.length (#verifiedTheorems r) >= 5 then ()
                    else OS.Process.exit OS.Process.failure
                | SurfaceCompileFailure _ => OS.Process.exit OS.Process.failure;
        """)


if __name__ == "__main__":
    unittest.main()
