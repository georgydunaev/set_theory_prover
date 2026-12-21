"""Compiler absence, malformed files and early exits must not produce PASS."""

import contextlib
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import run_ml_safe as runner


class TestSafeMLRunner(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.source = Path(self.tmp.name) / 'source "λ\\.ML'
        self.source.write_text('val _ = print "finished";\n')

    def test_no_compiler_never_passes_even_for_an_existing_file(self):
        self.source.write_text("this is not Standard ML")
        with patch.object(runner, "get_poly_bin", return_value=None), patch.object(
            runner, "get_smlsharp_bin", return_value=None
        ):
            result = runner.run_ml_safe(str(self.source))
        self.assertEqual(result["status"], "UNAVAILABLE")
        self.assertIn("not checked", result["message"])

    def test_path_compiler_takes_precedence_over_legacy_installation(self):
        with patch.object(runner.shutil, "which", return_value="/selected/bin/poly"), patch.object(
            runner.os.path, "isfile", return_value=True
        ), patch.object(runner.os, "access", return_value=True), patch.object(
            runner, "_ensure_local_poly"
        ) as bootstrap:
            self.assertEqual(runner.get_poly_bin(), "/selected/bin/poly")
        bootstrap.assert_not_called()

    def test_missing_path_compiler_retains_legacy_fallback(self):
        with patch.object(runner.shutil, "which", return_value=None), patch.object(
            runner.os.path, "isfile", return_value=True
        ), patch.object(runner.os, "access", return_value=True):
            self.assertEqual(runner.get_poly_bin(), "/botworkspace/installed/poly")

    def test_nonexecutable_candidates_are_not_selected(self):
        with patch.object(runner.shutil, "which", return_value="/selected/bin/poly"), patch.object(
            runner.os.path, "isfile", return_value=True
        ), patch.object(runner.os, "access", return_value=False), patch.object(
            runner, "_ensure_local_poly", return_value=None
        ) as bootstrap:
            self.assertIsNone(runner.get_poly_bin())
        bootstrap.assert_called_once_with()

    def test_missing_master_loader_is_an_error(self):
        with patch.object(runner, "PROGRAM_DIR", self.tmp.name), contextlib.redirect_stdout(io.StringIO()):
            self.assertFalse(runner.check_all_modules())

    def test_stalled_bootstrap_reports_failure_without_publishing_wrapper(self):
        with contextlib.ExitStack() as stack:
            stack.enter_context(patch.object(runner.shutil, "which", return_value=None))
            stack.enter_context(patch.object(runner.os.path, "isfile", side_effect=lambda p: p == str(self.source)))
            stack.enter_context(patch.object(runner.os.path, "isdir", return_value=True))
            stack.enter_context(patch.object(runner.os, "makedirs"))
            stack.enter_context(patch.object(runner.os, "listdir", return_value=["poly.deb"]))
            extract = stack.enter_context(patch.object(runner.subprocess, "run",
                side_effect=subprocess.TimeoutExpired(["dpkg-deb"], 15)))
            publish = stack.enter_context(patch.object(runner.os, "replace"))
            write = stack.enter_context(patch("builtins.open"))
            result = runner.run_ml_safe(str(self.source))
        self.assertEqual(result["status"], "ERROR")
        self.assertIn("Poly/ML setup failed", result["message"])
        self.assertGreater(extract.call_args.kwargs["timeout"], 0)
        self.assertLessEqual(extract.call_args.kwargs["timeout"], runner.POLY_SETUP_TIMEOUT_SEC)
        publish.assert_not_called()
        write.assert_not_called()

    def test_bootstrap_archives_share_a_budget(self):
        with contextlib.ExitStack() as stack:
            stack.enter_context(patch.object(runner.os.path, "isfile", return_value=False))
            stack.enter_context(patch.object(runner.os.path, "isdir", return_value=True))
            stack.enter_context(patch.object(runner.os, "makedirs"))
            stack.enter_context(patch.object(runner.os, "listdir", return_value=["a.deb", "b.deb"]))
            stack.enter_context(patch.object(runner.time, "monotonic", side_effect=[100, 102, 116]))
            extract = stack.enter_context(patch.object(runner.subprocess, "run"))
            publish = stack.enter_context(patch.object(runner.os, "replace"))
            with self.assertRaisesRegex(RuntimeError, "setup budget exhausted"):
                runner._ensure_local_poly()
        extract.assert_called_once()
        self.assertEqual(extract.call_args.kwargs["timeout"], 13)
        publish.assert_not_called()

    def test_timeout_is_reported(self):
        with patch.object(runner, "get_poly_bin", return_value="poly"), patch.object(
            runner.subprocess, "run", side_effect=subprocess.TimeoutExpired(["poly"], 2)
        ):
            result = runner.run_ml_safe(str(self.source), timeout_sec=2)
        self.assertEqual(result["status"], "TIMEOUT")

    def test_nonpositive_timeout_is_rejected(self):
        for timeout in (0, -1):
            self.assertEqual(runner.run_ml_safe(str(self.source), timeout_sec=timeout)["status"], "ERROR")

    def test_native_compiler_paths_completion_and_errors(self):
        if not runner.get_poly_bin():
            self.skipTest("Poly/ML is unavailable")
        result = runner.run_ml_safe(str(self.source))
        self.assertEqual(result["status"], "PASS", result)
        self.assertIn("finished", result["output"])
        self.assertNotIn("OBELISK_ML_COMPLETE_", result["output"])
        self.source.write_text("val _ = OS.Process.exit OS.Process.success;\n")
        result = runner.run_ml_safe(str(self.source))
        self.assertEqual(result["status"], "FAIL", result)
        self.assertIn("before compilation completed", result["message"])
        self.source.write_text('val wrong : int = "not an int";\n')
        self.assertEqual(runner.run_ml_safe(str(self.source))["status"], "FAIL")


class TestPolyCallsOfTests(unittest.TestCase):
    def test_every_poly_session_stops_at_an_exception(self):
        """Without --error-exit a session goes on after an exception and ends with 0: a rejected proof looks accepted."""
        found = []
        for path in sorted(Path(__file__).parent.glob("*.py")):
            for call in re.findall(r'\[[^\[\]]*"-q"[^\[\]]*\]', path.read_text(encoding="utf-8")):
                if "poly" in call.lower() and "--error-exit" not in call:
                    found.append(f"{path.name}: {call}")
        self.assertEqual(found, [])


if __name__ == "__main__":
    unittest.main()
