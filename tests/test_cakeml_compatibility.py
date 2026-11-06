#!/usr/bin/env python3
"""
tests/test_cakeml_compatibility.py — CakeML & Poly/ML Dual-Compiler Compatibility Test Suite.
Verifies that all foundational ML source files adhere to the strict pure SML'97
standards required by both Poly/ML (v5.7.1+) and CakeML (v2000+).
"""

import os
import re
import sys
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
DIST_DIR = os.path.join(REPO_DIR, "dist")
UNFOLDED_ML = os.path.join(DIST_DIR, "obelisk_unfolded.ML")
POLY_BIN = "/botworkspace/installed/poly"

class TestCakeMLPolyMLCompatibility(unittest.TestCase):

    def test_zero_raw_non_ascii_in_core_ml(self):
        """Enforces that core ML modules have zero raw non-ASCII bytes in strings."""
        core_files = [
            os.path.join(PROGRAM_DIR, "dependent_syntax.ML"),
            os.path.join(PROGRAM_DIR, "dependent_typechecker.ML"),
            os.path.join(PROGRAM_DIR, "nbg_compiler.ML"),
            os.path.join(PROGRAM_DIR, "nbg_surface_compiler.ML"),
            os.path.join(PROGRAM_DIR, "html_generator.ML")
        ]
        for fpath in core_files:
            if not os.path.exists(fpath):
                continue
            with open(fpath, "rb") as f:
                content = f.read()
            # Scan for unprintable / raw non-ASCII characters outside standard SML escape sequences
            non_ascii = [b for b in content if b > 127]
            self.assertEqual(len(non_ascii), 0,
                f"File {fpath} contains {len(non_ascii)} raw non-ASCII bytes. CakeML and PolyML 5.7.1 require strict ASCII escapes.")

    def test_monolithic_unfolded_no_polyml_use(self):
        """CakeML target dist/obelisk_unfolded.ML must contain zero PolyML.use pragmas."""
        if not os.path.exists(UNFOLDED_ML):
            # Generate it if missing
            sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
            from unfold_obelisk_to_polyml import generate_monolithic_polyml
            generate_monolithic_polyml(UNFOLDED_ML)

        self.assertTrue(os.path.isfile(UNFOLDED_ML))
        with open(UNFOLDED_ML, "r", encoding="utf-8") as f:
            content = f.read()

        # Check no active PolyML.use
        active_uses = re.findall(r'^\s*PolyML\.use\s+"[^"]+"', content, re.MULTILINE)
        self.assertEqual(len(active_uses), 0,
            f"dist/obelisk_unfolded.ML must be self-contained for CakeML, but found active PolyML.use: {active_uses}")

    def test_polyml_compiles_unfolded_cleanly(self):
        """Verifies that PolyML evaluates the CakeML monolithic compilation unit without errors."""
        self.assertTrue(os.path.isfile(POLY_BIN), f"PolyML binary not found at {POLY_BIN}")
        cmd = [POLY_BIN, "-q", "--use", UNFOLDED_ML]
        proc = subprocess.run(cmd, input="OS.Process.exit(OS.Process.success);\n",
                              capture_output=True, text=True, timeout=30)
        self.assertEqual(proc.returncode, 0, f"PolyML failed to compile {UNFOLDED_ML}:\n{proc.stderr}")
        self.assertNotIn("Static Errors", proc.stdout)

    def test_dual_notation_in_database(self):
        """Verifies that theory database sections and entry counts match program/types/order_sec*.txt."""
        db_path = os.path.join(REPO_DIR, "data", "theory_db_raw.json")
        if not os.path.isfile(db_path):
            db_path = os.path.join(REPO_DIR, "data", "theory_database.json")
        self.assertTrue(os.path.isfile(db_path))
        import json
        with open(db_path, "r", encoding="utf-8") as f:
            db = json.load(f)

        types_dir = os.path.join(PROGRAM_DIR, "types")
        order_files = sorted(f for f in os.listdir(types_dir) if re.fullmatch(r"order_sec\d+\.txt", f))
        expected_count = 0
        for fname in order_files:
            with open(os.path.join(types_dir, fname), "r", encoding="utf-8") as tf:
                expected_count += sum(1 for ln in tf if ln.strip() and not ln.strip().startswith("#"))

        self.assertIn("sections", db)
        self.assertEqual(len(db["sections"]), len(order_files))
        self.assertEqual(db["entry_count"], expected_count)
        self.assertEqual(len(db["entries"]), expected_count)

if __name__ == "__main__":
    unittest.main()
