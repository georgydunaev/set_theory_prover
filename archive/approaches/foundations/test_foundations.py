#!/usr/bin/env python3
"""
Unit test for Approaches / Foundations (User Directive #15).
Verifies that PolyML compiles the foundations approach entry point cleanly.
"""
import os
import subprocess
import unittest

PROGRAM_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

class TestFoundationsApproach(unittest.TestCase):
    def test_foundations_poly_compile(self):
        entry_file = "approaches/foundations/entry.ML"
        entry_path = os.path.join(PROGRAM_DIR, entry_file)
        self.assertTrue(os.path.isfile(entry_path), f"Missing {entry_path}")

        cmd = ["poly", "-q", "--use", entry_file]
        proc = subprocess.run(
            cmd,
            input="val _ = OS.Process.exit OS.Process.success;\n",
            capture_output=True,
            text=True,
            cwd=PROGRAM_DIR,
            timeout=60
        )
        self.assertEqual(
            proc.returncode, 0,
            f"PolyML compilation failed with returncode {proc.returncode}:\n{proc.stderr}\n{proc.stdout}"
        )
        self.assertIn("Successfully verified Foundations", proc.stdout)

if __name__ == "__main__":
    unittest.main()
