#!/usr/bin/env python3
"""
Unit test suite for tools/check_cakeml_subset.py (Ticket TKT-026).
"""

import json
import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TOOLS_DIR = os.path.join(REPO_DIR, "tools")
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import check_cakeml_subset as linter


class TestCakeMLSubsetLinter(unittest.TestCase):
    def test_pedestal_ml_files_are_cakeml_compatible(self):
        """Every module of the bundle passes, and the linter finds all of them in the list of the exporter (GitHub #141)."""
        report = linter.run_cakeml_linter()
        self.assertTrue(report["compatible"], f"Unexpected CakeML violations: {report}")
        self.assertEqual(report["total_violations"], 0)
        files = {result["file"] for result in report["results"]}
        self.assertGreaterEqual(files, {"dependent_typechecker.ML", "library_base.ML", "unicodedefs.ML", "ast_formatter.ML"})
        self.assertEqual(report["files_checked"], len(linter.bundle_modules()))

    def test_detects_forbidden_ffi_and_unsafe_constructs(self):
        """Unsafe., Foreign., Socket., Posix., Unix., Windows., CInterface. must be flagged outside comments."""
        bad_src = """
        (* Safe comment mentioning Unsafe.cast and Posix.FileSys *)
        structure BadModule =
        struct
          val x = ref 10
          val y = Unsafe.cast x
          val z = Foreign.call "libc"
          val s = Socket.close ()
          val p = Posix.ProcEnv.getpid ()
          val u = Unix.execute ("/bin/ls", [])
          val w = Windows.findFirstFile "C:\\\\*"
          val c = CInterface.call ()
          val m = ML90.makestring 42
          val sig = Signals.setHandler (1, 0)
        end;
        """
        res = linter.analyze_ml_source(bad_src, filename="bad_module.ML")
        self.assertFalse(res["compatible"])
        constructs = {v["construct"] for v in res["violations"]}
        self.assertIn("Unsafe.", constructs)
        self.assertIn("Foreign.", constructs)
        self.assertIn("Socket.", constructs)
        self.assertIn("Posix.", constructs)
        self.assertIn("Unix.", constructs)
        self.assertIn("Windows.", constructs)
        self.assertIn("CInterface.", constructs)
        self.assertIn("ML90.", constructs)
        self.assertIn("Signals.", constructs)
        self.assertEqual(res["stats"]["local_refs"], 1)

    def test_cli_json_output(self):
        """Running check_cakeml_subset.py --json must emit valid JSON with exit code 0."""
        script = os.path.join(TOOLS_DIR, "check_cakeml_subset.py")
        proc = subprocess.run(
            [sys.executable, script, "--json"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertTrue(data["compatible"])
        self.assertEqual(data["total_violations"], 0)


if __name__ == "__main__":
    unittest.main()
