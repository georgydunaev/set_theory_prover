#!/usr/bin/env python3
"""
tests/test_unfolding.py — Verification of Monolithic PolyML Unfolding Pipeline.
Ensures that Obelisk programs and proof systems can unfold into a single monolithic
Standard ML source file that PolyML compiles without dependencies or hangs.
"""

import os
import sys
import unittest
import tempfile

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))

from unfold_obelisk_to_polyml import generate_monolithic_polyml, compile_and_test_unfolded

class TestObeliskUnfolding(unittest.TestCase):
    def test_committed_monolithic_exists_and_valid(self):
        """Verifies that the tracked monolithic distribution file exists and is valid."""
        committed_file = os.path.join(REPO_DIR, "dist", "obelisk_unfolded.ML")
        self.assertTrue(os.path.isfile(committed_file), f"Tracked file missing: {committed_file}")
        with open(committed_file, "r", encoding="utf-8") as f:
            lines = f.readlines()
        self.assertGreater(len(lines), 2500)

        content = "".join(lines)
        self.assertIn("structure DependentSyntax", content)
        self.assertIn("structure DependentTypeChecker", content)
        self.assertIn("structure NatProver", content)
        self.assertIn("structure VerifiedTheorems", content)
        self.assertIn("structure ObeliskMonolithicMain", content)

    def test_generate_and_compile_monolithic(self):
        """Verifies dynamic unfolding and compilation without mutating tracked repository files."""
        fd, tmp_path = tempfile.mkstemp(prefix="obelisk_unfolded_", suffix=".ML")
        os.close(fd)
        try:
            generated_path = generate_monolithic_polyml(tmp_path)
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
            success = compile_and_test_unfolded(generated_path, timeout_sec=60)
            self.assertTrue(success)
        finally:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)

if __name__ == "__main__":
    unittest.main()
