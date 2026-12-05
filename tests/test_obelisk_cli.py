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
import tempfile
from pathlib import Path

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OBELISK_CLI = os.path.join(REPO_DIR, "obelisk_cli.py")
NBG_PROGRAMS = os.path.join(REPO_DIR, "variants", "variant2_higher_order", "verified_proofs_of.nbg")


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
        self.assertGreaterEqual(len(data["nbg_propositions_as_types"]), 30)
        self.assertGreaterEqual(len(data["stage3_quotation_schemas"]), 7)

    def test_cli_theorem_inspection_and_normalization(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "proofEqSym", "--normalize", "--emit-lp", "--json"],
            capture_output=True,
            text=True,
            timeout=20,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["theorem"], "proofEqSym")
        self.assertTrue(data["subject_reduction"])
        self.assertTrue(data["lambdapi_term"])
        self.assertEqual(data["checker"], "DependentTypeChecker")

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
        self.assertEqual(data["count"], 5)
        self.assertEqual(data["checker"], "DependentTypeChecker")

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

    def test_cli_rejects_frontend_only_proofs(self):
        cases = [
            (["theorem", "proofOrdinalTrichotomy", "--json"], "Unknown constant: pst_ordinal_trichotomy"),
            (["compile", os.path.join(REPO_DIR, "examples", "nbg_verified_programs.nbg"), "--json"], "if_dep"),
        ]
        for args, reason in cases:
            with self.subTest(args=args):
                proc = subprocess.run([sys.executable, OBELISK_CLI, *args], capture_output=True, text=True, timeout=20)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("MKTD2 kernel rejected", proc.stderr)
                self.assertIn(reason, proc.stderr)
                self.assertNotIn('"status": "PASS"', proc.stdout)

    def test_cli_foundation_proof_reaches_kernel(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "proofNoSelfMembership", "--normalize", "--json"],
            capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["checker"], "DependentTypeChecker")
        self.assertTrue(data["subject_reduction"])

    def test_cli_actual_dependent_catalog_name(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "thm_a01", "--json"],
            capture_output=True, text=True, timeout=20,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(json.loads(proc.stdout)["theorem"], "thm_a01")

    def test_cli_quoted_unicode_paths_and_formula_aliases(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'proof "é\\.nbg'
            output = Path(tmp) / 'proof "é\\.lp'
            source.write_text("formula Identity = Top -> Top;\n"
                              "theorem first : (Identity) = fn (h : Top) => h;\n"
                              "theorem second : (Identity) = first;\n", encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, OBELISK_CLI, "compile", str(source), "--emit-lp", str(output), "--json"],
                capture_output=True, text=True, timeout=20, cwd=tmp,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["count"], 2)
            self.assertIn("def second", output.read_text())

    def test_cli_does_not_accept_early_successful_exit(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "early.ML"
            source.write_text("val _ = OS.Process.exit OS.Process.success;\n")
            proc = subprocess.run([sys.executable, OBELISK_CLI, "compile", str(source)],
                                  capture_output=True, text=True, timeout=10)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("before verification completed", proc.stderr)

    def test_cli_odl_checks_declarations_and_emits_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'identity "λ.odl'
            source.write_text("val identity : Nat -> Nat = fn (x : Nat) => x;\n")
            proc = subprocess.run([sys.executable, OBELISK_CLI, "compile", str(source), "--json"],
                                  capture_output=True, text=True, timeout=10)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["declarations"][0]["name"], "identity")
            source.write_text("val wrong : Nat = fn (x : Nat) => x;\n")
            proc = subprocess.run([sys.executable, OBELISK_CLI, "compile", str(source), "--json"],
                                  capture_output=True, text=True, timeout=10)
            self.assertNotEqual(proc.returncode, 0)
            self.assertNotIn('"status": "PASS"', proc.stdout)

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
        self.assertGreaterEqual(data["theorems_catalogued"], 30)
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

    def test_demo_uses_supported_kernel_checked_examples(self):
        proc = subprocess.run([sys.executable, OBELISK_CLI, "demo"],
                              capture_output=True, text=True, timeout=30)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("SELECTED THEOREM, SURFACE PROGRAM AND QUOTATION CHECKS PASSED", proc.stdout)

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
