"""The portable ML bundle must fail when a selected proof check fails."""

import contextlib
import io
from unittest.mock import patch
from pathlib import Path
import tempfile
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import unfold_obelisk_to_polyml as unfold
from tools.run_ml_safe import get_poly_bin, run_ml_safe


class TestUnfoldVerification(unittest.TestCase):
    def test_static_compilation_is_not_execution(self):
        result = {"status": "PASS", "engine": "SML#", "file": "bundle.ML", "time_ms": 1}
        with patch("tools.run_ml_safe.run_ml_safe", return_value=result), contextlib.redirect_stdout(io.StringIO()):
            self.assertFalse(unfold.compile_and_test_unfolded("bundle.ML"))

    def test_self_contained_bundle_and_failed_checks(self):
        if not get_poly_bin():
            self.skipTest("Poly/ML unavailable")
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / 'bundle "λ.ML'
            unfold.generate_monolithic_polyml(str(target))
            source = target.read_text()
            result = run_ml_safe(str(target), timeout_sec=60)
            self.assertEqual(result["status"], "PASS", result)
            self.assertIn("Verified 5 NBG Surface", result["output"])
            # Exercise error paths in the real driver, preserving the compiled
            # modules and changing only the result of the selected check.
            failures = [
                ("val natResults = NatProver.proveAll ()",
                 'val natResults = [NatProver.ProverFailure "injected failure"]',
                 "injected failure"),
                ("val (ordPassed, ordTotal, ordFails) = OrdinalTheorems.runVerification ()",
                 'val (ordPassed, ordTotal, ordFails) = (1, 1, [("aux", "failed")])',
                 "Ordinal theorem verification failed"),
                ("val surfaceResults = NBGKernelBridge.elaborateDeclarations nbgSurfaceThms",
                 'val surfaceResults = [("bad", SOME "injected kernel rejection")]',
                 "injected kernel rejection"),
            ]
            for before, after, message in failures:
                with self.subTest(message=message):
                    self.assertIn(before, source)
                    target.write_text(after.join(source.rsplit(before, 1)))
                    result = run_ml_safe(str(target), timeout_sec=60)
                    self.assertEqual(result["status"], "FAIL", result)
                    self.assertIn(message, result["message"])


if __name__ == "__main__":
    unittest.main()
