#!/usr/bin/env python3
"""
tests/test_unfolding.py — Verification of Monolithic PolyML Unfolding Pipeline.
Ensures that Obelisk programs and proof systems can unfold into a single monolithic
Standard ML source file that PolyML compiles without dependencies or hangs.
"""

import os
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))

from unfold_obelisk_to_polyml import generate_monolithic_polyml, compile_and_test_unfolded

class TestObeliskUnfolding(unittest.TestCase):
    def test_generate_and_compile_monolithic(self):
        output_file = os.path.join(REPO_DIR, "dist", "obelisk_unfolded.ML")
        generated_path = generate_monolithic_polyml(output_file)
        self.assertTrue(os.path.isfile(generated_path))

        with open(generated_path, "r", encoding="utf-8") as f:
            lines = f.readlines()
        self.assertGreater(len(lines), 2500)

        # Monolithic file must contain all core structures
        content = "".join(lines)
        self.assertIn("structure DependentSyntax", content)
        self.assertIn("structure DependentTypeChecker", content)
        self.assertIn("structure NatProver", content)
        self.assertIn("structure VerifiedTheorems", content)
        self.assertIn("structure ObeliskMonolithicMain", content)

        # Verify compilation in PolyML without hangs
        success = compile_and_test_unfolded(generated_path, timeout_sec=15)
        self.assertTrue(success)

if __name__ == "__main__":
    unittest.main()
