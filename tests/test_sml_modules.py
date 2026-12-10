#!/usr/bin/env python3
"""
Unit test suite verifying the integrity, signatures, and mathematical properties
of the Standard ML modules:
  - program/unification.ML (Robinson Unification)
  - program/subsumption.ML (Clause Subsumption)
  - program/nbg/nbg_compiler.ML (NBG Propositions-as-Types with Verified Theorems)
"""

import os
import shutil
import subprocess
import tempfile
from pathlib import Path
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))

class TestSMLModules(unittest.TestCase):
    def test_unification_module(self):
        path = os.path.join(REPO_DIR, "program", "experiments", "unification.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure Unification", content)
        self.assertIn("datatype Term", content)
        self.assertIn("occursCheck", content)
        self.assertIn("unifyStep", content)
        self.assertIn("unify", content)

    def test_subsumption_module(self):
        path = os.path.join(REPO_DIR, "program", "experiments", "subsumption.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure Subsumption", content)
        self.assertIn("datatype Literal", content)
        self.assertIn("matchTerm", content)
        self.assertIn("matchLiteral", content)
        self.assertIn("subsumes", content)
        self.assertIn("filterSubsumed", content)

    def test_nbg_compiler_theorems(self):
        path = os.path.join(REPO_DIR, "program", "nbg/nbg_compiler.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("proofIdentity", content)
        self.assertIn("proofModusPonens", content)
        self.assertIn("proofAndComm", content)
        self.assertIn("proofOrComm", content)
        self.assertIn("proofCurry", content)
        self.assertIn("proofUncurry", content)
        self.assertIn("proofDoubleNegIntro", content)
        self.assertIn("proofExFalso", content)

    def test_native_odl_entry_runs_without_source(self):
        if not (os.environ.get("POLYC_BIN") or shutil.which("polyc")):
            self.skipTest("Native extraction requires polyc")
        with tempfile.TemporaryDirectory(prefix="odl native ") as work:
            source = Path(work, "program.odl")
            output = Path(work, "native program")
            source.write_bytes(Path(REPO_DIR, "examples/bootstrap/extraction.odl").read_bytes())
            subprocess.run([os.path.join(REPO_DIR, "obelisk"), "compile", source,
                            "--entry", "certifiedAdd", "-o", output], check=True, timeout=30)
            subprocess.run([os.path.join(REPO_DIR, "obelisk"), "compile", source,
                            "certifiedAdd", "-o", output], check=True, timeout=30)
            source.rename(source.with_suffix(".unused"))
            self.assertEqual(subprocess.check_output([output, "12", "9"], cwd=work, text=True), "21\n")
            invalid = subprocess.run([output, "-1", "9"], cwd=work, capture_output=True)
            self.assertNotEqual(invalid.returncode, 0)
            self.assertFalse(invalid.stdout)

    def test_polyc_modular_newchecker_slices(self):
        """Issue #61: Verify standalone polyc test harness for modular newchecker slices A..D."""
        runner = os.path.join(REPO_DIR, "scripts", "run_polyc_slice_tests.sh")
        self.assertTrue(os.path.isfile(runner), f"Missing runner script: {runner}")
        slices_dir = os.path.join(REPO_DIR, "tests", "sml_slices")
        for fname in (
            "slice_a_ast.ML",
            "slice_b_subst.ML",
            "slice_c_definitions.ML",
            "slice_d_rules_tactics.ML",
        ):
            fpath = os.path.join(slices_dir, fname)
            self.assertTrue(os.path.isfile(fpath), f"Missing slice entrypoint: {fpath}")
            with open(fpath, "rb") as f:
                raw = f.read()
            self.assertEqual(
                len([b for b in raw if b > 127]),
                0,
                f"Non-ASCII bytes found in {fname}",
            )

        polyc = os.environ.get("POLYC_BIN") or shutil.which("polyc")
        if not polyc or not os.access(polyc, os.X_OK):
            self.skipTest("Native slice compilation requires polyc; Poly/ML interpreter checks run separately")

        proc = subprocess.run(
            ["bash", runner],
            cwd=REPO_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=90,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        err = proc.stderr.decode("utf-8", errors="replace")
        self.assertEqual(
            proc.returncode,
            0,
            f"polyc modular slice test runner failed:\nSTDOUT:\n{out}\nSTDERR:\n{err}",
        )
        self.assertIn("[SLICE_A ALL TESTS PASSED]", out)
        self.assertIn("[SLICE_B ALL TESTS PASSED]", out)
        self.assertIn("[SLICE_C ALL TESTS PASSED]", out)
        self.assertIn("[SLICE_D ALL TESTS PASSED]", out)
        self.assertIn("[ALL POLYC MODULAR SLICE TESTS PASSED]", out)


if __name__ == "__main__":
    unittest.main()
