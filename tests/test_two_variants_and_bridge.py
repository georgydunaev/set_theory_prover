#!/usr/bin/env python3
"""
Unit tests for the two proof assistants (MKTD1: classical sequent calculus
and MKTD3: dependent type theory, formulas as types), the Dual Semantics of typetheory.ML,
the Decoupled Operators (Enc, Emb vs <|...|>, [|...|]), and the Bidirectional
Translation Bridge (program/variant_bridge.ML).
"""

import os
import subprocess
import re
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
V1_DIR = os.path.join(REPO_DIR, "variants", "variant1_MKTD1")
V2_DIR = os.path.join(REPO_DIR, "variants", "variant2_higher_order")
BRIDGE_ML = os.path.join(REPO_DIR, "program", "variant_bridge.ML")


class TestTwoVariantsAndBridge(unittest.TestCase):

    def test_variant_folders_and_readmes_exist(self):
        v1_readme = os.path.join(V1_DIR, "README.md")
        v2_readme = os.path.join(V2_DIR, "README.md")
        v1_ml = os.path.join(V1_DIR, "MKTD1_assistant.ML")
        v2_ml = os.path.join(V2_DIR, "higher_order_assistant.ML")

        for path in (v1_readme, v2_readme, v1_ml, v2_ml, BRIDGE_ML):
            self.assertTrue(os.path.isfile(path), f"Missing required file: {path}")

        with open(v1_readme, "r", encoding="utf-8") as f:
            v1_text = f.read()
        self.assertIn("Enc(s)", v1_text)
        # The decoding object VDec, and with it the operator Dec(c, T), left the language (#8242).
        self.assertNotIn("Dec(c, T)", v1_text)
        self.assertIn("Emb(T)", v1_text)
        self.assertIn("ProofsOf", v1_text)
        self.assertIn("Theorems", v1_text)
        self.assertIn("typetheory.ML", v1_text)

        with open(v2_readme, "r", encoding="utf-8") as f:
            v2_text = f.read()
        self.assertIn("Formulas-as-Types", v2_text)
        self.assertIn("ProofsOf", v2_text)
        self.assertIn("translateExprV2ToV1Anatomy", v2_text)
        self.assertIn("translateAnatomyV1ToV2", v2_text)

    def test_strict_ascii_in_ml_files(self):
        ml_files = [
            BRIDGE_ML,
            os.path.join(V1_DIR, "MKTD1_assistant.ML"),
            os.path.join(V2_DIR, "higher_order_assistant.ML"),
        ]
        for path in ml_files:
            with open(path, "rb") as f:
                data = f.read()
            non_ascii = [b for b in data if b > 127]
            self.assertEqual(
                len(non_ascii),
                0,
                f"Found non-ASCII bytes in SML file {path} (violates CakeML/PolyML portability)",
            )

    def test_variant1_MKTD1_assistant_polyml(self):
        v1_ml = os.path.join(V1_DIR, "MKTD1_assistant.ML")
        proc = subprocess.run(
            ["poly", "-q", "--use", v1_ml],
            input=b"",
            cwd=REPO_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=20,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        err = proc.stderr.decode("utf-8", errors="replace")
        self.assertEqual(proc.returncode, 0, f"MKTD1 failed:\n{out}\n{err}")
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
        v2_ml = os.path.join(V2_DIR, "higher_order_assistant.ML")
        proc = subprocess.run(
            ["poly", "-q", "--use", v2_ml],
            input=b"",
            cwd=REPO_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=20,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        err = proc.stderr.decode("utf-8", errors="replace")
        self.assertEqual(proc.returncode, 0, f"MKTD3 failed:\n{out}\n{err}")
        self.assertRegex(out, r"\[PASS\] Loaded \d+ MKTD3 theorem records")
        self.assertIn("[PASS] Compiled & Kernel-Verified 5 ProofsOf(<| phi |>) Theorems from verified_proofs_of.nbg.", out)
        self.assertIn("[Round-Trip V1 -> V2 Kernel Re-Verification]: PASS", out)
        m = re.search(r"\[(PASS|FAIL)\] Checked (\d+) / (\d+) MKTD3 proof programs", out)
        self.assertIsNotNone(m, out[-2000:])
        self.assertEqual(m.group(1), "PASS")
        self.assertEqual(m.group(2), m.group(3))

    def test_opaque_pkerneldef_and_grothendieck_universe_bridge(self):
        """Issue #62: Verify PKernelDef_prf unfolding and Grothendieck Universe bidirectional bridge."""
        v1_ml = os.path.join(V1_DIR, "MKTD1_assistant.ML")
        proc = subprocess.run(
            ["poly", "-q", "--use", v1_ml],
            input=b"",
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=25,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        self.assertEqual(proc.returncode, 0)
        self.assertIn("[PASS] H6_UniverseAndPKernelDefBridge", out)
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
        """Issue #58: Verify active SML generators use strict MKTD1 and MKTD3 taxonomy."""
        gen_files = [
            os.path.join(REPO_DIR, "program", "site/export_MKTD1.ML"),
            os.path.join(REPO_DIR, "program", "site/MKTD1_html_generator.ML"),
            os.path.join(REPO_DIR, "program", "nbg/nbg_compiler.ML"),
            os.path.join(REPO_DIR, "program", "newchecker.ML"),
            os.path.join(REPO_DIR, "program", "site/symbol_pages.ML"),
            BRIDGE_ML,
        ]
        for path in gen_files:
            with open(path, "r", encoding="utf-8") as f:
                content = f.read()
            self.assertTrue(
                "MKTD1" in content or "MKTD3" in content,
                f"Expected explicit MKTD1/MKTD3 taxonomy in {path}",
            )

    def test_sml_certificate_and_unfolded_bundle_exporter(self):
        """Issue #60: Verify SML exporter for Dedukti/Lambdapi proof certificates and unfolded bundle."""
        exporter_ml = os.path.join(REPO_DIR, "program", "site/export_certificates_and_bundles.ML")
        self.assertTrue(os.path.isfile(exporter_ml), f"Missing {exporter_ml}")
        with open(exporter_ml, "rb") as f:
            raw = f.read()
        self.assertEqual(len([b for b in raw if b > 127]), 0)
        text = raw.decode("ascii")
        self.assertIn("AUTO-GENERATED FILE", text)
        self.assertIn("nbg_propositions_as_types.lp", text)
        self.assertIn("obelisk_unfolded.ML", text)


if __name__ == "__main__":
    unittest.main()
