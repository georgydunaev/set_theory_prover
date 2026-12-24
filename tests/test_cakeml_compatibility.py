#!/usr/bin/env python3
"""
tests/test_cakeml_compatibility.py — CakeML & Poly/ML Dual-Compiler Compatibility Test Suite.
Verifies that all foundational ML source files adhere to the strict pure SML'97
standards required by both Poly/ML (v5.7.1+) and CakeML (v2000+).
"""

import json
import os
import re
import sys
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
from workspace_paths import sibling  # noqa: E402
SITE_GENERATED = os.path.join(sibling("obeliskproofassistant.github.io"), "generated")
# Written by program/site/export_certificates_and_bundles.ML (tools/regen_site_detached.sh).
UNFOLDED_ML = os.path.join(SITE_GENERATED, "export", "obelisk_unfolded.ML")
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
from run_ml_safe import get_poly_bin, run_ml_safe
POLY_BIN = get_poly_bin()

class TestCakeMLPolyMLCompatibility(unittest.TestCase):

    def test_monolithic_unfolded_no_polyml_use(self):
        """The CakeML target generated/export/obelisk_unfolded.ML must contain no PolyML.use pragma."""
        self.assertTrue(os.path.isfile(UNFOLDED_ML))
        with open(UNFOLDED_ML, "r", encoding="utf-8") as f:
            content = f.read()

        # Check no active PolyML.use
        active_uses = re.findall(r'^\s*PolyML\.use\s+"[^"]+"', content, re.MULTILINE)
        self.assertEqual(len(active_uses), 0,
            f"generated/export/obelisk_unfolded.ML must be self-contained for CakeML, but found active PolyML.use: {active_uses}")

    def test_polyml_compiles_unfolded_cleanly(self):
        """Verifies that PolyML evaluates the CakeML monolithic compilation unit without errors."""
        if POLY_BIN is None:
            self.skipTest("Poly/ML is unavailable")
        result = run_ml_safe(UNFOLDED_ML, timeout_sec=100)
        self.assertEqual(result["status"], "PASS", result)

    def test_dual_notation_in_database(self):
        """The published theory database has the sections and entry counts of program/mktd1/library/order_sec*.txt.

        [WHY] #8527: the order files are read at the commit the database was generated from (BUILD.json). The site is
        generated after a push, so a commit that adds an entry differs from the published database until then."""
        db_path = os.path.join(SITE_GENERATED, "theory_db.json")
        self.assertTrue(os.path.isfile(db_path))
        with open(db_path, "r", encoding="utf-8") as f:
            db = json.load(f)
        with open(os.path.join(SITE_GENERATED, "BUILD.json"), "r", encoding="utf-8") as f:
            commit = json.load(f)["commit"]

        def git(*args):
            return subprocess.run(["git", "-C", REPO_DIR, *args], check=True, capture_output=True, text=True).stdout

        files = git("ls-tree", "--name-only", commit, "program/mktd1/library/").split()
        order_files = [f for f in files if re.fullmatch(r"order_sec\d+\.txt", os.path.basename(f))]
        self.assertTrue(order_files, f"no order files at commit {commit}")
        expected_count = 0
        for path in order_files:
            expected_count += sum(1 for ln in git("show", f"{commit}:{path}").splitlines()
                                  if ln.strip() and not ln.strip().startswith("#"))

        self.assertIn("sections", db)
        self.assertEqual(len(db["sections"]), len(order_files))
        self.assertEqual(db["entry_count"], expected_count)
        self.assertEqual(len(db["entries"]), expected_count)

if __name__ == "__main__":
    unittest.main()
