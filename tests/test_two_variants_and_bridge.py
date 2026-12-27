#!/usr/bin/env python3
"""
Unit tests for the two proof assistants (MKTD1A: classical sequent calculus
and MKTD3: dependent type theory, formulas as types), the Dual Semantics of typetheory.ML,
the Decoupled Operators (Enc, Emb vs <|...|>, [|...|]), and the Bidirectional
Translation Bridge (program/bridge/variant_bridge.ML).
"""

import os
import subprocess
import re
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
BRIDGE_ML = os.path.join(REPO_DIR, "program", "bridge/variant_bridge.ML")
ASSISTANT_ML = os.path.join(REPO_DIR, "program", "bridge/assistant.ML")


class TestTwoVariantsAndBridge(unittest.TestCase):

    def test_entry_points_exist(self):
        # [WHY] The layout and the READMEs are checked by tests/test_program_layout.py; this
        # test only needs the files it runs.
        for path in (os.path.join(REPO_DIR, "program", "bridge", "bridge_demo.ML"),
                     ASSISTANT_ML, BRIDGE_ML):
            self.assertTrue(os.path.isfile(path), f"Missing required file: {path}")

    def test_variant1_MKTD1A_assistant_polyml(self):
        v1_ml = os.path.join(REPO_DIR, "program", "bridge", "bridge_demo.ML")
        proc = subprocess.run(
            ["poly", "-q", "--error-exit", "--use", v1_ml],
            input=b"",
            cwd=REPO_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=100,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        err = proc.stderr.decode("utf-8", errors="replace")
        self.assertEqual(proc.returncode, 0, f"MKTD1A failed:\n{out}\n{err}")
        self.assertIn("[PASS] Dual Semantics of typetheory.ML verified", out)
        self.assertIn("(fm_A1((alpha:Fm), (beta:Fm)):Fm)", out)
        self.assertIn("(fm_russell_not_set:Fm)", out)
        self.assertIn("ProofsOf(Enc(thm_russell_not_set))", out)
        self.assertIn("(Enc(thm_russell_not_set) \\in Theorems)", out)
        self.assertIn("[PASS] H1_DecoupledBracketsSafety", out)
        self.assertIn("[PASS] H5_SemanticPredicateNoParadox", out)
        # counts come from the run; require PASS and passed == total (no frozen numbers)
        m = re.search(r"\[(PASS|FAIL)\] Checked (\d+) canonical axiom schemata and (\d+) / (\d+) bridged", out)
        self.assertIsNotNone(m, out[-2000:])
        self.assertEqual(m.group(1), "PASS")
        self.assertEqual(m.group(3), m.group(4))

    def test_variant2_higher_order_assistant_polyml(self):
        v2_ml = ASSISTANT_ML
        proc = subprocess.run(
            ["poly", "-q", "--error-exit", "--use", v2_ml],
            input=b"",
            cwd=REPO_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=100,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        err = proc.stderr.decode("utf-8", errors="replace")
        self.assertEqual(proc.returncode, 0, f"MKTD3 failed:\n{out}\n{err}")
        self.assertRegex(out, r"\[PASS\] Loaded \d+ MKTD3 theorem records")
        self.assertIn("[PASS] Compiled & Pedestal-Verified 5 ProofsOf(<| phi |>) Theorems from verified_proofs_of.mktd3.", out)
        self.assertIn("[Round-Trip V1 -> V2 Pedestal Re-Verification]: PASS", out)
        m = re.search(r"\[(PASS|FAIL)\] Checked (\d+) / (\d+) MKTD3 proof programs", out)
        self.assertIsNotNone(m, out[-2000:])
        self.assertEqual(m.group(1), "PASS")
        self.assertEqual(m.group(2), m.group(3))

    def test_opaque_ppedestaldef_and_grothendieck_universe_bridge(self):
        """Issue #62: Verify PPedestalDef_prf unfolding and Grothendieck Universe bidirectional bridge."""
        v1_ml = os.path.join(REPO_DIR, "program", "bridge", "bridge_demo.ML")
        proc = subprocess.run(
            ["poly", "-q", "--error-exit", "--use", v1_ml],
            input=b"",
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=100,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        self.assertEqual(proc.returncode, 0)
        self.assertIn("[PASS] H6_UniverseAndPPedestalDefBridge", out)
        with open(BRIDGE_ML, "r", encoding="utf-8") as f:
            bridge_src = f.read()
        for pred_def in (
            "def_transitive_class",
            "def_hereditary_class",
            "def_powerful_class",
            "def_pairful_class",
            "def_tight_class",
            "def_class_universe",
            "def_universe",
            "universal_class_is_class_universe",
        ):
            self.assertIn(pred_def, bridge_src)

    def test_strict_mktd1_mktd3_nomenclature_in_generators(self):
        """Issue #58: Verify active SML generators use strict MKTD1A and MKTD3 taxonomy."""
        gen_files = [
            os.path.join(REPO_DIR, "program", "mktd1/site/export_MKTD1A.ML"),
            os.path.join(REPO_DIR, "program", "mktd1/site/MKTD1A_html_generator.ML"),
            os.path.join(REPO_DIR, "program", "mktd3/surface/proof_expressions.ML"),
            os.path.join(REPO_DIR, "program", "mktd1/main/all.ML"),
            os.path.join(REPO_DIR, "program", "mktd1/site/symbol_pages.ML"),
            BRIDGE_ML,
        ]
        for path in gen_files:
            with open(path, "r", encoding="utf-8") as f:
                content = f.read()
            self.assertTrue(
                "MKTD1A" in content or "MKTD3" in content,
                f"Expected explicit MKTD1A/MKTD3 taxonomy in {path}",
            )

    def test_sml_certificate_and_unfolded_bundle_exporter(self):
        """Issue #60: Verify SML exporter for the unfolded bundle."""
        exporter_ml = os.path.join(REPO_DIR, "program", "site/export_certificates_and_bundles.ML")
        self.assertTrue(os.path.isfile(exporter_ml), f"Missing {exporter_ml}")
        with open(exporter_ml, "rb") as f:
            raw = f.read()
        self.assertEqual(len([b for b in raw if b > 127]), 0)
        text = raw.decode("ascii")
        self.assertIn("AUTO-GENERATED FILE", text)
        self.assertIn("obelisk_unfolded.ML", text)


if __name__ == "__main__":
    unittest.main()
