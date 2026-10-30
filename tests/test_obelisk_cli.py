#!/usr/bin/env python3
"""
Unit test suite verifying the rewritten Unified Obelisk CLI (`obelisk_cli.py` / `./obelisk`)
backed by native Poly/ML 5.7.1 (Ticket TKT-634).
"""

import json
import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OBELISK_CLI = os.path.join(REPO_DIR, "obelisk_cli.py")
NBG_PROGRAMS = os.path.join(REPO_DIR, "examples", "nbg_verified_programs.nbg")


class TestObeliskCLI(unittest.TestCase):
    def test_cli_list_json(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "list", "--json"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertGreaterEqual(len(data["nbg_propositions_as_types"]), 20)
        self.assertGreaterEqual(len(data["stage3_quotation_schemas"]), 7)

    def test_cli_theorem_inspection_and_normalization(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "proofNoSelfMembership", "--normalize", "--emit-lp", "--json"],
            capture_output=True,
            text=True,
            timeout=20,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["theorem"], "proofNoSelfMembership")
        self.assertTrue(data["subject_reduction"])
        self.assertIn("nbg_ax_foundation", data["lambdapi_term"])

    def test_cli_compile_surface_nbg(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "compile", NBG_PROGRAMS, "--json"],
            capture_output=True,
            text=True,
            timeout=20,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["status"], "PASS")
        self.assertEqual(data["count"], 16)

    def test_cli_quote_stage3_and_stratification_rejection(self):
        proc_ok = subprocess.run(
            [sys.executable, OBELISK_CLI, "quote", "separation_russell", "--ambient", "Fau"],
            capture_output=True,
            text=True,
            timeout=20,
        )
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        self.assertIn("[STAGE III VERIFIED]", proc_ok.stdout)

        proc_fail = subprocess.run(
            [sys.executable, OBELISK_CLI, "quote", "separation_russell", "--ambient", "Tau"],
            capture_output=True,
            text=True,
            timeout=20,
        )
        self.assertNotEqual(proc_fail.returncode, 0)
        self.assertIn("STRATIFICATION", proc_fail.stderr)

    def test_cli_status_and_version(self):
        proc_ver = subprocess.run(
            [sys.executable, OBELISK_CLI, "--version"],
            capture_output=True,
            text=True,
            timeout=10,
        )
        self.assertEqual(proc_ver.returncode, 0)
        self.assertIn("Obelisk Proof Assistant", proc_ver.stdout)

        proc_stat = subprocess.run(
            [sys.executable, OBELISK_CLI, "status", "--json"],
            capture_output=True,
            text=True,
            timeout=10,
        )
        self.assertEqual(proc_stat.returncode, 0)
        data = json.loads(proc_stat.stdout)
        self.assertIn("polyml", data)
        self.assertGreaterEqual(data["theorems_certified"], 30)
        self.assertEqual(data["stage3_schemas"], 7)

    def test_cli_fuzzy_theorem_resolution(self):
        # Querying 'cantor' should resolve to 'proofCantorDiagonal'
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "cantor"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(proc.returncode, 0)
        self.assertIn("proofCantorDiagonal", proc.stdout)

    def test_cli_welcome_and_verify_alias(self):
        proc_none = subprocess.run(
            [sys.executable, OBELISK_CLI],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10,
        )
        self.assertEqual(proc_none.returncode, 0)
        self.assertIn("Core Commands:", proc_none.stdout)

        proc_ver = subprocess.run(
            [sys.executable, OBELISK_CLI, "verify", NBG_PROGRAMS, "--json"],
            capture_output=True,
            text=True,
            timeout=20,
        )
        self.assertEqual(proc_ver.returncode, 0)
        data = json.loads(proc_ver.stdout)
        self.assertEqual(data["status"], "PASS")


if __name__ == "__main__":
    unittest.main()
