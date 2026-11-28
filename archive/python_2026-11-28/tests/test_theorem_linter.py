#!/usr/bin/env python3
"""
Unit tests for Theorem Namespace & Duplicate Identifier Linter (TKT-021).
"""

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if REPO_DIR not in sys.path:
    sys.path.insert(0, REPO_DIR)

from tools.lint_theorem_names import (
    DEFAULT_PROGRAM_DIR,
    DEFAULT_REPORT_PATH,
    lint_directory,
    scan_ml_source,
)


class TestTheoremNamespaceLinter(unittest.TestCase):
    def test_program_directory_passes_with_zero_false_positives(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            report_path = Path(tmpdir) / "theorem_lint_report.json"
            report = lint_directory(program_dir=DEFAULT_PROGRAM_DIR, output_path=report_path)
            self.assertTrue(
                report["passed"],
                f"Expected zero collisions/duplicates in program/, got: "
                f"duplicates={report['duplicates']}, collisions={report['constructor_collisions']}",
            )
            self.assertGreaterEqual(report["total_theorem_bindings"], 45)
            self.assertTrue(report_path.exists())
            parsed = json.loads(report_path.read_text(encoding="utf-8"))
            self.assertEqual(parsed["duplicate_count"], 0)
            self.assertEqual(parsed["constructor_collision_count"], 0)

        # Also update the canonical dist/theorem_lint_report.json
        lint_directory(program_dir=DEFAULT_PROGRAM_DIR, output_path=DEFAULT_REPORT_PATH)
        self.assertTrue(DEFAULT_REPORT_PATH.exists())

    def test_detects_sml_constructor_collision(self):
        bad_sml = """
structure BadTheorems = struct
  val SOME = 42
  val proofGood = 1
end
"""
        res = scan_ml_source(bad_sml, "program/bad.ML")
        self.assertEqual(len(res["constructor_collisions"]), 1)
        self.assertEqual(res["constructor_collisions"][0]["name"], "SOME")

    def test_detects_duplicate_top_level_theorem_binding(self):
        dup_sml = """
structure DupTheorems = struct
  val proofAlpha = 1
  val proofBeta = 2
  val proofAlpha = 3
end
"""
        res = scan_ml_source(dup_sml, "program/dup.ML")
        self.assertEqual(len(res["duplicates"]), 1)
        self.assertEqual(res["duplicates"][0]["name"], "proofAlpha")
        self.assertEqual(res["duplicates"][0]["first_line"], 3)
        self.assertEqual(res["duplicates"][0]["line"], 5)


if __name__ == "__main__":
    unittest.main()
